import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part000
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part003
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part006
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part007
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part008
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part016
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part017
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part018
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part025
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part026
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part027
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_PlanarOzMDefs
open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

 
def OzekiIIaProp (Q : PGraph V) : Prop :=
  ∀ ⦃u0 v0 : V⦄ ⦃i k j : ℕ⦄, Q.adj u0 v0 → i < k → k < j → Q.SegInj u0 v0 i j →
    ∃ l, Q.IsPathFT l (Q.faceSeq u0 v0 k) (Q.faceSeq u0 v0 j) ∧ Q.faceSeq u0 v0 i ∉ l ∧
      Q.IsTutte (insert (Q.faceSeq u0 v0 i) l.toFinset) ∧
      Q.Controls (insert (Q.faceSeq u0 v0 i) l.toFinset) (Q.faceSeg u0 v0 i j)

 
def OzekiIIbProp (Q : PGraph V) : Prop :=
  ∀ ⦃u0 v0 z₁ z₂ : V⦄ ⦃i j : ℕ⦄, Q.adj u0 v0 → i < j → Q.SegInj u0 v0 i j →
    Q.OnFace u0 v0 z₁ → Q.OnFace u0 v0 z₂ → z₁ ∉ Q.faceSeg u0 v0 i j → z₂ ∉ Q.faceSeg u0 v0 i j →
    ∃ l, Q.IsPathFT l (Q.faceSeq u0 v0 i) (Q.faceSeq u0 v0 j) ∧ z₁ ∉ l ∧ z₂ ∉ l ∧
      Q.IsTutte (l.toFinset ∪ {z₁, z₂}) ∧
      Q.Controls (l.toFinset ∪ {z₁, z₂}) (Q.faceSeg u0 v0 i j)

 
def IHyp : Prop :=
  ∀ Q : PGraph V, Q.verts.card < P.verts.card → OzekiGProp Q ∧ OzekiIIaProp Q ∧ OzekiIIbProp Q

 

structure OzB where
  u0 : V
  v0 : V
  n : ℕ
  hC : P.IsFaceCycle u0 v0 n
  m : ℕ
  ty : ℕ
  hty : m + 2 ≤ ty
  htyn : ty < n
  TH : List V
  hTH : P.IsPathFT TH (P.faceSeq u0 v0 (m + 1)) (P.faceSeq u0 v0 ty)
  hTHA : ∀ z ∈ TH, z ∉ P.outerSeg u0 v0 m
  h2 : P.TwoConnected
  hyx : ¬ (n = m + 3 ∧ ty = m + 2)

namespace OzB

variable {P} (B : P.OzB)

 
noncomputable def c (t : ℕ) : V := P.faceSeq B.u0 B.v0 t

 
noncomputable def y : V := B.c B.ty

 
noncomputable def A : Finset V := P.outerSeg B.u0 B.v0 B.m

 
noncomputable def Tset : Finset V := B.TH.toFinset

 
noncomputable def S0 : Finset V := B.A ∪ B.Tset

 
def OnC (z : V) : Prop := P.OnFace B.u0 B.v0 z

 
noncomputable def Cseg (p q : ℕ) : Finset V := (Finset.Icc p q).image B.c

 
def IvOf (u : V) (p q : ℕ) : Prop :=
  p < q ∧ q ≤ B.m ∧ B.c p ∈ P.att B.S0 u ∧ B.c q ∈ P.att B.S0 u ∧
    ∀ t ≤ B.m, B.c t ∈ P.att B.S0 u → p ≤ t ∧ t ≤ q

 
noncomputable def W (p q : ℕ) : Finset V :=
  B.Cseg p q ∪ P.verts.filter (fun v => ∃ u ∈ P.verts \ B.S0, ∃ p' q', B.IvOf u p' q' ∧
    p ≤ p' ∧ q' ≤ q ∧ (v ∈ P.comp B.S0 u ∨ v ∈ P.att B.S0 u))

 
def MaxIv (p q : ℕ) : Prop :=
  (∃ u ∈ P.verts \ B.S0, B.IvOf u p q) ∧
    ∀ u ∈ P.verts \ B.S0, ∀ p' q', B.IvOf u p' q' → p' ≤ p → q ≤ q' → p' = p ∧ q' = q

 
noncomputable def SI (p q : ℕ) : Finset V := B.W p q ∩ B.Tset

 
noncomputable def Bstar (p q : ℕ) (hW : B.W p q ⊆ P.verts) : PGraph V :=
  P.restrict (P.indData (B.W p q) hW)

end OzB

 


structure OzS where
  B : P.OzB
  tw : ℕ
  htw1 : B.m + 1 ≤ tw
  htw2 : tw < B.n
  htw3 : B.c tw ∈ B.TH
  hmax : ∀ t, tw < t → t < B.n → ∀ l : List V, P.IsPathFT l (B.c (B.m + 1)) B.y →
    (∀ z ∈ l, z ∉ B.A) → B.c t ∉ l
  hT3 : ∀ u ∈ P.verts \ B.S0, (P.att B.S0 u ∩ B.Tset).card ≤ 3
  hT2 : ∀ u ∈ P.verts \ B.S0,
    (∃ v ∈ P.comp B.S0 u, B.OnC v ∨ ∃ a ∈ B.A, P.adj v a) → (P.att B.S0 u ∩ B.Tset).card ≤ 2

end PGraph

end GNW
end Source_PlanarOzMDefs

section Source_TorusHomology
open Equiv Function


namespace GNW

namespace TorusHomologyAux

 
lemma sameCycle_const_of_invariant {X : Type*} {π : Perm X} {v : X → ℤ} (hv : ∀ x, v (π x) = v x)
    {x y : X} (h : π.SameCycle x y) : v x = v y := by
  obtain ⟨i, rfl⟩ := h
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, hv]
    exact ih
  | pred i ih =>
    have hinv : ∀ y, v (π⁻¹ y) = v y := fun y => by
      rw [← hv (π⁻¹ y)]; simp
    rw [show -(i : ℤ) - 1 = -1 + -(i : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, hinv]
    exact ih

 
def flipV (u : ℤ × ℤ) : ℤ × ℤ := (u.1, -u.2)

 
def flipHom : ℤ × ℤ →+ ℤ × ℤ where
  toFun := flipV
  map_zero' := by simp [flipV]
  map_add' x y := by
    simp only [flipV, Prod.fst_add, Prod.snd_add]
    ext <;> simp; ring

@[simp] lemma flipHom_apply (u : ℤ × ℤ) : flipHom u = flipV u := rfl

@[simp] lemma flipV_flipV (u : ℤ × ℤ) : flipV (flipV u) = u := by simp [flipV]

lemma det_flipV (x y : ℤ × ℤ) : det (flipV x) (flipV y) = - det x y := by
  simp only [det, flipV]; ring

lemma flipV_ne_zero {u : ℤ × ℤ} (hu : u ≠ 0) : flipV u ≠ 0 := by
  intro h; apply hu
  rw [← flipV_flipV u, h]
  ext <;> simp [flipV]

end TorusHomologyAux

open TorusHomologyAux

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

 

namespace VFCurve

variable {n : ℕ} (S : M.VFCurve n)

 
def radSum {A : Type*} [AddCommGroup A] (g : D → A) : A := ∑ i, (g (S.outC i) - g (S.inC i))

 
lemma crossingN_eq_radSum {f Q : D → ℤ} (hQ : ∀ c, Q (M.σ c) = Q c + f (M.σ c)) :
    S.crossingN f = S.radSum Q := by
  unfold crossingN radSum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [S.sum_sector, ← S.pow_sectorLen i, potential_pow' hQ]
  ring

lemma sum_inC_succ {A : Type*} [AddCommMonoid A] (g : D → A) :
    ∑ i, g (S.inC (i + 1)) = ∑ i, g (S.inC i) :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 1))) (fun i => g (S.inC i))

 
lemma radSum_vert_face (a : M.Vertex → ℤ) (b : M.Face → ℤ) :
    S.radSum (fun d => a (M.vert d) + b (M.cornerFace d)) = 0 := by
  unfold radSum
  have hv : ∀ i, M.vert (S.outC i) = M.vert (S.inC i) := fun i =>
    ((M.vert_eq_iff _ _).2 (S.same_vertex i)).symm
  calc ∑ i, ((a (M.vert (S.outC i)) + b (M.cornerFace (S.outC i))) -
          (a (M.vert (S.inC i)) + b (M.cornerFace (S.inC i))))
      = ∑ i, (b (M.cornerFace (S.inC (i + 1))) - b (M.cornerFace (S.inC i))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hv i, S.same_face i]; ring
    _ = 0 := by
        rw [Finset.sum_sub_distrib, S.sum_inC_succ (fun d => b (M.cornerFace d)), sub_self]

end VFCurve

namespace TorusCoords

variable (τ : M.TorusCoords) {n : ℕ}

 
lemma curveCls_eq_radSum (S : M.VFCurve n) {G : D → ℤ × ℤ}
    (hG : ∀ d, G (M.φ d) = G d + τ.ω d) :
    τ.curveCls S = S.radSum (fun d => -G (M.σ d)) := by
  unfold curveCls segDisp VFCurve.radSum
  have h1 : ∀ i, ∑ j ∈ Finset.range (S.segLen i), τ.ω ((M.φ ^ j) (M.σ (S.outC i))) =
      G (M.σ (S.inC (i + 1))) - G (M.σ (S.outC i)) := by
    intro i
    rw [← S.pow_segLen i, potential_pow hG]
    abel
  simp only [h1]
  rw [Finset.sum_sub_distrib, S.sum_inC_succ (fun d => G (M.σ d)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  abel

 

 
def RD (s : ℤ) : Prop :=
  ∀ G : D → ℤ × ℤ, (∀ d, G (M.φ d) = G d + τ.ω d) → ∀ m : D → ℤ, M.BalancedN m → ∀ Q : D → ℤ,
    (∀ c, Q (M.σ c) = Q c + M.flowN m (M.σ c)) →
    ∃ (a : M.Vertex → ℤ) (b : M.Face → ℤ), ∀ d,
      Q d + s * det (τ.pairN m) (G (M.σ d)) + a (M.vert d) = b (M.cornerFace d)

variable {τ}

 
lemma RD.crossingN {s : ℤ} (hRD : τ.RD s) {m : D → ℤ} (hm : M.BalancedN m)
    (S : M.VFCurve n) :
    S.crossingN (M.flowN m) = s * det (τ.pairN m) (τ.curveCls S) := by
  obtain ⟨Q, hQ⟩ := M.exists_sigmaPotential hm
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  obtain ⟨a, b, hab⟩ := hRD G hG m hm Q hQ
  rw [S.crossingN_eq_radSum hQ, τ.curveCls_eq_radSum S hG]
  set p := τ.pairN m
  have hQ' : ∀ d, Q d = (-a (M.vert d) + b (M.cornerFace d)) - s * det p (G (M.σ d)) := by
    intro d; have := hab d; linarith
  have h0 : ∑ i, ((-a (M.vert (S.outC i)) + b (M.cornerFace (S.outC i))) -
      (-a (M.vert (S.inC i)) + b (M.cornerFace (S.inC i)))) = 0 :=
    S.radSum_vert_face (fun v => -a v) b
  unfold VFCurve.radSum
  simp only [hQ']
  rw [det_sum_right, Finset.mul_sum]
  have e : ∀ i, ((-a (M.vert (S.outC i)) + b (M.cornerFace (S.outC i))) -
        s * det p (G (M.σ (S.outC i)))) -
      ((-a (M.vert (S.inC i)) + b (M.cornerFace (S.inC i))) - s * det p (G (M.σ (S.inC i)))) =
      ((-a (M.vert (S.outC i)) + b (M.cornerFace (S.outC i))) -
        (-a (M.vert (S.inC i)) + b (M.cornerFace (S.inC i)))) +
      s * det p (-G (M.σ (S.outC i)) - -G (M.σ (S.inC i))) := by
    intro i
    rw [det_sub_right, det_neg_right, det_neg_right]
    ring
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, h0, zero_add]

 

variable (τ)

 
def flip : M.TorusCoords where
  ω d := flipV (τ.ω d)
  ω_α d := by
    rw [τ.ω_α]; simp [flipV]
  ω_face F := by
    show ∑ d ∈ _, flipHom (τ.ω d) = 0
    rw [← map_sum, τ.ω_face, map_zero]

@[simp] lemma flip_ω (d : D) : τ.flip.ω d = flipV (τ.ω d) := rfl

lemma flip_pairN (m : D → ℤ) : τ.flip.pairN m = flipV (τ.pairN m) := by
  unfold pairN
  simp only [flip_ω]
  rw [← flipHom_apply, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_zsmul, flipHom_apply]

lemma flip_cls (C : Finset D) : τ.flip.cls C = flipV (τ.cls C) := by
  rw [cls_eq_pairN, cls_eq_pairN, flip_pairN]

lemma flip_curveCls (S : M.VFCurve n) : τ.flip.curveCls S = flipV (τ.curveCls S) := by
  unfold curveCls segDisp
  simp only [flip_ω]
  rw [← flipHom_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  rfl

variable {τ}

lemma RD.flip {s : ℤ} (hRD : τ.RD s) : τ.flip.RD (-s) := by
  intro G' hG' m hm Q hQ
  have hG : ∀ d, flipV (G' (M.φ d)) = flipV (G' d) + τ.ω d := by
    intro d
    rw [hG', ← flipHom_apply, map_add, flipHom_apply, flipHom_apply, flip_ω, flipV_flipV]
  obtain ⟨a, b, hab⟩ := hRD (fun d => flipV (G' d)) hG m hm Q hQ
  refine ⟨a, b, fun d => ?_⟩
  rw [← hab d, τ.flip_pairN]
  have : det (τ.pairN m) (flipV (G' (M.σ d))) = - det (flipV (τ.pairN m)) (G' (M.σ d)) := by
    rw [← det_flipV, flipV_flipV]
  simp only [this]
  ring

 

variable (τ)

 
def CrossingFormula : Prop :=
  ∀ n (S : M.VFCurve n) (C : Finset D), M.Balanced C → S.crossing C = det (τ.cls C) (τ.curveCls S)

 
def CurveSurj : Prop :=
  ∀ Y : ℤ × ℤ, Y ≠ 0 → ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = Y

 

def HasHeights : Prop :=
  ∀ C : Finset D, M.Balanced C → ∃ h : τ.cover.Face → ℤ,
    (∀ p : D × ℤ × ℤ, h (τ.cover.cornerFace (M.σ p.1, p.2)) =
      h (τ.cover.cornerFace p) + M.flow C (M.σ p.1)) ∧
    ∀ (F : τ.cover.Face) (w : ℤ × ℤ), h (τ.shiftFace w F) = h F + det (τ.cls C) w

 
def IsGood : Prop := τ.CrossingFormula ∧ τ.CurveSurj ∧ τ.HasHeights

variable {τ}

lemma RD.crossingFormula (hRD : τ.RD 1) : τ.CrossingFormula := by
  intro n S C hC
  rw [S.crossing_eq_crossingN, M.flow_eq_flowN,
    hRD.crossingN ((M.balanced_iff_balancedN C).1 hC) S, cls_eq_pairN, one_mul]

lemma RD.hasHeights (hRD : τ.RD 1) : τ.HasHeights := by
  intro C hC
  have hm : M.BalancedN (ind C) := (M.balanced_iff_balancedN C).1 hC
  obtain ⟨Q, hQ⟩ := M.exists_sigmaPotential hm
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  obtain ⟨a, b, hab⟩ := hRD G hG (ind C) hm Q hQ
  set p := τ.pairN (ind C) with hp
  let v : D × ℤ × ℤ → ℤ := fun q => b (M.face q.1) + det p (q.2 - G q.1)
  have hv : ∀ q, v (τ.cover.φ q) = v q := by
    rintro ⟨e, z⟩
    simp only [v, cover_φ_apply, M.face_φ, hG]
    congr 2
    abel
  let h : τ.cover.Face → ℤ := Quotient.lift v (fun q q' hqq => sameCycle_const_of_invariant hv hqq)
  refine ⟨h, ?_, ?_⟩
  · rintro ⟨d, z⟩
    show v (τ.cover.σ (M.σ d, z)) = v (τ.cover.σ (d, z)) + M.flow C (M.σ d)
    simp only [v, cover_σ_apply]
    have e1 := hab d
    have e2 := hab (M.σ d)
    rw [M.vert_σ] at e2
    have e3 := hQ d
    unfold cornerFace at e1 e2
    rw [det_sub_right, det_sub_right, M.flow_eq_flowN]
    linarith
  · intro F w
    induction F using Quotient.inductionOn with
    | h q =>
      rcases q with ⟨e, z⟩
      show v (shift w (e, z)) = v (e, z) + det (τ.cls C) w
      rw [τ.cls_eq_pairN, ← hp]
      simp only [v, shift_apply]
      rw [show z + w - G e = (z - G e) + w by abel, det_add_right]
      ring

 
lemma curveSurj_of_basis (B : τ.Basis) (hW : τ.WalkSurj) {s : ℤ} (hs0 : s ≠ 0)
    (hRD : τ.RD s) : τ.CurveSurj := by
  intro Y hY
  have ht : ((s * Y.2, -(s * Y.1)) : ℤ × ℤ) ≠ 0 := by
    intro h
    apply hY
    have h1 : s * Y.2 = 0 := congrArg Prod.fst h
    have h2 : -(s * Y.1) = 0 := congrArg Prod.snd h
    have a1 : Y.2 = 0 := (mul_eq_zero.1 h1).resolve_left hs0
    have a2 : Y.1 = 0 := (mul_eq_zero.1 (neg_eq_zero.1 h2)).resolve_left hs0
    exact Prod.ext a2 a1
  obtain ⟨n, S, hS⟩ := hW _ ht
  refine ⟨n, S, ?_⟩
  have hx := hS B.nx
  have hy := hS B.ny
  rw [hRD.crossingN B.nx_bal S, B.pair_x] at hx
  rw [hRD.crossingN B.ny_bal S, B.pair_y] at hy
  simp only [det] at hx hy
  have a1 : (τ.curveCls S).2 = Y.2 := by
    apply mul_left_cancel₀ hs0
    linear_combination hx
  have a2 : (τ.curveCls S).1 = Y.1 := by
    apply mul_left_cancel₀ hs0
    linear_combination -hy
  exact Prod.ext a2 a1

lemma flip_curveSurj (h : τ.CurveSurj) : τ.flip.CurveSurj := by
  intro Y hY
  obtain ⟨n, S, hS⟩ := h (flipV Y) (flipV_ne_zero hY)
  exact ⟨n, S, by rw [flip_curveCls, hS, flipV_flipV]⟩

lemma flip_zeroClassBd (h : τ.ZeroClassBd) : τ.flip.ZeroClassBd := by
  intro n hn h0
  apply h n hn
  rw [flip_pairN] at h0
  rw [← flipV_flipV (τ.pairN n), h0]
  ext <;> simp [flipV]

 
theorem exists_good_zero (h : M.IsTorus) [Nonempty D] :
    ∃ τ : M.TorusCoords, τ.IsGood ∧ τ.ZeroClassBd := by
  obtain ⟨τ, ⟨B⟩, hW, hZ⟩ := M.exists_torusCoords_basis h
  obtain ⟨s, hs⟩ := B.exists_radial
  have hRD : τ.RD s := hs
  obtain ⟨n, S, hS⟩ := hW (1, 0) (by simp)
  have hcf := hRD.crossingN B.nx_bal S
  rw [hS B.nx, B.pair_x] at hcf
  simp only [det] at hcf
  have hs1 : s * (τ.curveCls S).2 = 1 := by linear_combination -hcf
  have hs1' : s = 1 ∨ s = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hs1
  have hs0 : s ≠ 0 := by rcases hs1' with rfl | rfl <;> norm_num
  have hsurj := curveSurj_of_basis B hW hs0 hRD
  rcases hs1' with rfl | rfl
  · exact ⟨τ, ⟨hRD.crossingFormula, hsurj, hRD.hasHeights⟩, hZ⟩
  · have hRD' : τ.flip.RD 1 := by simpa using hRD.flip
    exact ⟨τ.flip, ⟨hRD'.crossingFormula, flip_curveSurj hsurj, hRD'.hasHeights⟩,
      flip_zeroClassBd hZ⟩

 
theorem exists_good (h : M.IsTorus) [Nonempty D] : ∃ τ : M.TorusCoords, τ.IsGood := by
  obtain ⟨τ, hτ, -⟩ := exists_good_zero h
  exact ⟨τ, hτ⟩

 
theorem exists_height (hτ : τ.IsGood) (C : Finset D) (hC : M.Balanced C) :
    ∃ h : τ.cover.Face → ℤ,
      (∀ p : D × ℤ × ℤ, h (τ.cover.cornerFace (M.σ p.1, p.2)) =
        h (τ.cover.cornerFace p) + M.flow C (M.σ p.1)) ∧
      ∀ (F : τ.cover.Face) (w : ℤ × ℤ), h (τ.shiftFace w F) = h F + det (τ.cls C) w :=
  hτ.2.2 C hC

 
theorem flowN_eq_faceBd (hZ : τ.ZeroClassBd) (n : D → ℤ) (hn : M.BalancedN n)
    (h0 : τ.pairN n = 0) :
    ∃ b : M.Face → ℤ, ∀ d, M.flowN n d = b (M.face d) - b (M.face (M.α d)) :=
  hZ n hn h0

 
theorem flow_eq_faceBd (hZ : τ.ZeroClassBd) (C : Finset D) (hC : M.Balanced C)
    (h0 : τ.cls C = 0) :
    ∃ b : M.Face → ℤ, ∀ d, M.flow C d = b (M.face d) - b (M.face (M.α d)) := by
  rw [cls_eq_pairN] at h0
  exact hZ (ind C) ((M.balanced_iff_balancedN C).1 hC) h0

end TorusCoords

variable (M)

 

theorem exists_torusCoords (h : M.IsTorus) [Nonempty D] : ∃ τ : M.TorusCoords,
    (∀ n (S : M.VFCurve n) (C : Finset D), M.Balanced C →
      S.crossing C = det (τ.cls C) (τ.curveCls S)) ∧
    (∀ Y : ℤ × ℤ, Y ≠ 0 → ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = Y) := by
  obtain ⟨τ, hτ⟩ := TorusCoords.exists_good h
  exact ⟨τ, hτ.1, hτ.2.1⟩

 
theorem exists_torusCoords_height (h : M.IsTorus) [Nonempty D] : ∃ τ : M.TorusCoords,
    (∀ n (S : M.VFCurve n) (C : Finset D), M.Balanced C →
      S.crossing C = det (τ.cls C) (τ.curveCls S)) ∧
    (∀ Y : ℤ × ℤ, Y ≠ 0 → ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = Y) ∧
    (∀ C : Finset D, M.Balanced C → ∃ hgt : τ.cover.Face → ℤ,
      (∀ p : D × ℤ × ℤ, hgt (τ.cover.cornerFace (M.σ p.1, p.2)) =
        hgt (τ.cover.cornerFace p) + M.flow C (M.σ p.1)) ∧
      ∀ (F : τ.cover.Face) (w : ℤ × ℤ), hgt (τ.shiftFace w F) = hgt F + det (τ.cls C) w) := by
  obtain ⟨τ, hτ⟩ := TorusCoords.exists_good h
  exact ⟨τ, hτ.1, hτ.2.1, hτ.2.2⟩

 
theorem exists_torusCoords_full (h : M.IsTorus) [Nonempty D] : ∃ τ : M.TorusCoords,
    (∀ n (S : M.VFCurve n) (C : Finset D), M.Balanced C →
      S.crossing C = det (τ.cls C) (τ.curveCls S)) ∧
    (∀ Y : ℤ × ℤ, Y ≠ 0 → ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = Y) ∧
    (∀ C : Finset D, M.Balanced C → ∃ hgt : τ.cover.Face → ℤ,
      (∀ p : D × ℤ × ℤ, hgt (τ.cover.cornerFace (M.σ p.1, p.2)) =
        hgt (τ.cover.cornerFace p) + M.flow C (M.σ p.1)) ∧
      ∀ (F : τ.cover.Face) (w : ℤ × ℤ), hgt (τ.shiftFace w F) = hgt F + det (τ.cls C) w) ∧
    (∀ C : Finset D, M.Balanced C → τ.cls C = 0 →
      ∃ b : M.Face → ℤ, ∀ d, M.flow C d = b (M.face d) - b (M.face (M.α d))) ∧
    (∀ n : D → ℤ, M.BalancedN n → τ.pairN n = 0 →
      ∃ b : M.Face → ℤ, ∀ d, M.flowN n d = b (M.face d) - b (M.face (M.α d))) := by
  obtain ⟨τ, hτ, hZ⟩ := TorusCoords.exists_good_zero h
  exact ⟨τ, hτ.1, hτ.2.1, hτ.2.2, fun C hC h0 => TorusCoords.flow_eq_faceBd hZ C hC h0, hZ⟩

end CMap

end GNW
end Source_TorusHomology

section Source_TorusFiveDiscFar
open Classical

namespace GNW.Five

open GNW

universe u

namespace CoverFrame

variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0} (Fr : CoverFrame Rg G)

lemma prv_add (g : Rg.X) (v : ℤ × ℤ) : Rg.prv (Rg.add g v) = Rg.add (Rg.prv g) v := by
  apply Rg.next.injective
  rw [RowGraph.next_prv, Rg.next_add, RowGraph.next_prv]

lemma add_injective (v : ℤ × ℤ) : Function.Injective (fun g : Rg.X => Rg.add g v) := by
  intro a b h
  have := congrArg (fun x => Rg.add x (-v)) h
  simpa only [Rew.shift_cancel] using this

lemma adj_add {u w : Rg.X} (h : Fr.adj u w) (v : ℤ × ℤ) : Fr.adj (Rg.add u v) (Rg.add w v) := by
  rw [Fr.adj_iff] at h ⊢
  refine ⟨fun e => h.1 (add_injective v e), ?_⟩
  rw [prv_add]
  exact Rg.arc_add _ _ _ h.2

lemma adj_ne {u w : Rg.X} (h : Fr.adj u w) : u ≠ w := ((Fr.adj_iff u w).1 h).1

lemma adj_row {u w : Rg.X} (h : Fr.adj u w) :
    Rg.row w ≤ Rg.row u + 1 ∧ Rg.row u ≤ Rg.row w + 1 := by
  have := Rg.arc_row _ _ ((Fr.adj_iff u w).1 h).2
  rw [RowGraph.row_prv] at this
  exact this

lemma adj_prv (u : Rg.X) : Fr.adj u (Rg.prv u) := by
  have := Fr.adj_next (Rg.prv u)
  rw [RowGraph.next_prv] at this
  exact Fr.adj_symm _ _ this

 

lemma ivt {g g' : Rg.X} (hr : Rg.Reach g g') {r : ℤ} (h1 : Rg.row g ≤ r) (h2 : r < Rg.row g') :
    ∃ x y, Rg.arc x y ∧ Rg.row x = r ∧ Rg.row y = r + 1 := by
  induction hr with
  | refl => omega
  | tail _ hbc ih =>
    rename_i b c _
    by_cases hb : r < Rg.row b
    · exact ih hb
    · have := Rg.arc_row _ _ hbc
      exact ⟨b, c, hbc, by omega, by omega⟩

omit Fr in
lemma row_add_smul (g : Rg.X) (a : ℤ) (v : ℤ × ℤ) :
    Rg.row (Rg.add g (a • v)) = Rg.row g + a * det Rg.Acls v := by
  rw [Rg.row_add, Rew.det_zsmul_r]

 
lemma exists_up (i : ℤ) : ∃ a b, Rg.row a = i ∧ Rg.row b = i + 1 ∧ Fr.adj a b := by
  obtain ⟨g, hg⟩ := Rg.cycΓ
  have hN := Rew.N_pos Rg
  set N := det Rg.Acls Rg.Γ with hNdef
  set q := (i - Rg.row g) / N with hq
  have hrq := row_add_smul g q Rg.Γ
  have h2 := row_add_smul g (q + 1) Rg.Γ
  have hreach : Rg.Reach (Rg.add g (q • Rg.Γ)) (Rg.add g ((q + 1) • Rg.Γ)) := by
    have := Rew.reach_shift hg (q • Rg.Γ)
    refine Rew.reach_congr this rfl ?_
    rw [Rg.action_add, add_smul, one_smul, add_comm]
  have hlo : q * N ≤ i - Rg.row g := by
    rw [hq]; exact Int.ediv_mul_le _ (by omega)
  have hhi : i - Rg.row g < (q + 1) * N := by
    rw [hq]; exact Int.lt_ediv_add_one_mul_self _ hN
  obtain ⟨x, y, hxy, hx, hy⟩ := ivt hreach (r := i) (by rw [hrq]; linarith)
    (by rw [h2]; linarith)
  refine ⟨Rg.next x, y, by rw [Rg.row_next, hx], hy, ?_⟩
  rw [Fr.adj_iff, RowGraph.prv_next]
  refine ⟨fun e => ?_, hxy⟩
  have := congrArg Rg.row e
  rw [Rg.row_next] at this
  omega

 

 
noncomputable def Lw (g : Rg.X) : ℕ := Classical.choose (Fr.shift g)

lemma Lw_pos (g : Rg.X) : 0 < Fr.Lw g := (Classical.choose_spec (Fr.shift g)).1

lemma add_w₀ (g : Rg.X) : Rg.add g Fr.w₀ = (Rg.next ^ (Fr.Lw g : ℤ)) g := by
  rw [zpow_natCast]; exact (Classical.choose_spec (Fr.shift g)).2.symm

lemma Lw_add (g : Rg.X) (v : ℤ × ℤ) : Fr.Lw (Rg.add g v) = Fr.Lw g := by
  have h1 := Fr.add_w₀ (Rg.add g v)
  have h2 : (Rg.next ^ (Fr.Lw g : ℤ)) (Rg.add g v) = Rg.add (Rg.add g v) Fr.w₀ := by
    rw [RowGraph.zpow_add_shift, ← Fr.add_w₀, Rew.shift_comm]
  have := RowGraph.zpow_inj (h1.symm.trans h2.symm)
  exact_mod_cast this

lemma det_w₀ : det Rg.Acls Fr.w₀ = 0 := by
  obtain ⟨g, -⟩ := Rg.cycΓ
  have h := Rg.row_add g Fr.w₀
  rw [Fr.add_w₀, RowGraph.row_zpow'] at h
  omega

lemma add_smul_w₀ (g : Rg.X) (m : ℤ) : Rg.add g (m • Fr.w₀) = (Rg.next ^ (m * Fr.Lw g)) g := by
  induction m using Int.induction_on with
  | zero => simp [Rg.action_zero]
  | succ i ih =>
    rw [add_smul, one_smul, ← Rg.action_add, Fr.add_w₀ (Rg.add g ((i : ℤ) • Fr.w₀)), Fr.Lw_add, ih,
      ← RowGraph.zpow_add_apply]
    congr 2
    ring
  | pred i ih =>
    set y := Rg.add g ((-(i : ℤ) - 1) • Fr.w₀) with hy
    have h1 : Rg.add y Fr.w₀ = Rg.add g ((-(i : ℤ)) • Fr.w₀) := by
      rw [hy, Rg.action_add, sub_smul, one_smul, sub_add_cancel]
    have h2 := Fr.add_w₀ y
    rw [hy, Fr.Lw_add, ← hy, h1, ih] at h2
    have h3 : y = (Rg.next ^ (-(Fr.Lw g : ℤ))) ((Rg.next ^ (Fr.Lw g : ℤ)) y) := by
      rw [← RowGraph.zpow_add_apply, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
    rw [h3, ← h2, ← RowGraph.zpow_add_apply]
    congr 2
    ring

lemma dist_add_smul_w₀ {a A : Rg.X} (hr : Rg.row a = Rg.row A) (m : ℤ) :
    Rg.dist (Rg.add a (m • Fr.w₀)) A = Rg.dist a A - m * Fr.Lw a := by
  rw [Fr.add_smul_w₀]
  have h0 := RowGraph.dist_add (g := (Rg.next ^ (m * Fr.Lw a)) a) (h := a) (h' := A)
    (by rw [RowGraph.row_zpow']) hr
  have h1 : Rg.dist ((Rg.next ^ (m * Fr.Lw a)) a) a = -(m * Fr.Lw a) := by
    rw [RowGraph.dist_antisymm (g := a) (by rw [RowGraph.row_zpow']), RowGraph.dist_zpow]
  rw [h1] at h0
  linarith

lemma row_add_smul_w₀ (a : Rg.X) (m : ℤ) : Rg.row (Rg.add a (m • Fr.w₀)) = Rg.row a := by
  rw [Fr.add_smul_w₀, RowGraph.row_zpow']

 
lemma exists_far_left (i : ℤ) (A B : Rg.X) :
    ∃ ab : Rg.X × Rg.X, Rg.row ab.1 = i ∧ Rg.row ab.2 = i + 1 ∧ Fr.adj ab.1 ab.2 ∧
      (Rg.row A = i → 0 ≤ Rg.dist ab.1 A) ∧ (Rg.row B = i + 1 → 0 < Rg.dist ab.2 B) := by
  obtain ⟨a, b, ha, hb, hab⟩ := Fr.exists_up i
  set m : ℤ := -(|Rg.dist a A| + |Rg.dist b B| + 1) with hm
  refine ⟨(Rg.add a (m • Fr.w₀), Rg.add b (m • Fr.w₀)), by rw [Fr.row_add_smul_w₀, ha],
    by rw [Fr.row_add_smul_w₀, hb], Fr.adj_add hab _, fun hA => ?_, fun hB => ?_⟩
  · rw [Fr.dist_add_smul_w₀ (ha.trans hA.symm)]
    have h1 := Fr.Lw_pos a
    have h2 : m * (Fr.Lw a : ℤ) ≤ m := by
      have : (1 : ℤ) ≤ Fr.Lw a := by exact_mod_cast h1
      nlinarith [abs_nonneg (Rg.dist a A), abs_nonneg (Rg.dist b B)]
    have := neg_abs_le (Rg.dist a A)
    linarith [abs_nonneg (Rg.dist b B)]
  · rw [Fr.dist_add_smul_w₀ (hb.trans hB.symm)]
    have h1 := Fr.Lw_pos b
    have h2 : m * (Fr.Lw b : ℤ) ≤ m := by
      have : (1 : ℤ) ≤ Fr.Lw b := by exact_mod_cast h1
      nlinarith [abs_nonneg (Rg.dist a A), abs_nonneg (Rg.dist b B)]
    have := neg_abs_le (Rg.dist b B)
    linarith [abs_nonneg (Rg.dist a A)]

 
lemma exists_far_right (i : ℤ) (A B : Rg.X) :
    ∃ ab : Rg.X × Rg.X, Rg.row ab.1 = i ∧ Rg.row ab.2 = i + 1 ∧ Fr.adj ab.1 ab.2 ∧
      (Rg.row A = i → 0 ≤ Rg.dist A ab.1) ∧ (Rg.row B = i + 1 → 0 < Rg.dist B ab.2) := by
  obtain ⟨a, b, ha, hb, hab⟩ := Fr.exists_up i
  set m : ℤ := |Rg.dist a A| + |Rg.dist b B| + 1 with hm
  refine ⟨(Rg.add a (m • Fr.w₀), Rg.add b (m • Fr.w₀)), by rw [Fr.row_add_smul_w₀, ha],
    by rw [Fr.row_add_smul_w₀, hb], Fr.adj_add hab _, fun hA => ?_, fun hB => ?_⟩
  · have hr : Rg.row (Rg.add a (m • Fr.w₀)) = Rg.row A := by rw [Fr.row_add_smul_w₀, ha, hA]
    rw [RowGraph.dist_antisymm hr, Fr.dist_add_smul_w₀ (ha.trans hA.symm)]
    have h1 := Fr.Lw_pos a
    have h2 : m ≤ m * (Fr.Lw a : ℤ) := by
      have : (1 : ℤ) ≤ Fr.Lw a := by exact_mod_cast h1
      nlinarith [abs_nonneg (Rg.dist a A), abs_nonneg (Rg.dist b B)]
    have := le_abs_self (Rg.dist a A)
    linarith [abs_nonneg (Rg.dist b B)]
  · have hr : Rg.row (Rg.add b (m • Fr.w₀)) = Rg.row B := by rw [Fr.row_add_smul_w₀, hb, hB]
    rw [RowGraph.dist_antisymm hr, Fr.dist_add_smul_w₀ (hb.trans hB.symm)]
    have h1 := Fr.Lw_pos b
    have h2 : m ≤ m * (Fr.Lw b : ℤ) := by
      have : (1 : ℤ) ≤ Fr.Lw b := by exact_mod_cast h1
      nlinarith [abs_nonneg (Rg.dist a A), abs_nonneg (Rg.dist b B)]
    have := le_abs_self (Rg.dist b B)
    linarith [abs_nonneg (Rg.dist a A)]

end CoverFrame

end GNW.Five
end Source_TorusFiveDiscFar
