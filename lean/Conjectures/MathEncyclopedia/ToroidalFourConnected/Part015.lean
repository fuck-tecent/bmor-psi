import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part000
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part005
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part006
import Mathlib.Tactic.Linarith

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_EmbeddingBridgeCover
open Equiv Function

namespace GNW.Bridge


 
lemma two_mul_natCard_edgeSet {V : Type*} [Finite V] (G : SimpleGraph V) :
    2 * Nat.card G.edgeSet = Nat.card G.Dart := by
  classical
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card (α := G.Dart), G.dart_card_eq_twice_card_edges,
    SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]

 
lemma two_mul_euler {V : Type*} [Finite V] {G : SimpleGraph V} (ρ : G.RotationSystem) :
    2 * ρ.euler = 2 * (Nat.card V : ℤ) - Nat.card G.Dart + 2 * ρ.numFaces := by
  have h := two_mul_natCard_edgeSet G
  unfold SimpleGraph.RotationSystem.euler
  have h' : (2 : ℤ) * (Nat.card G.edgeSet : ℤ) = (Nat.card G.Dart : ℤ) := by exact_mod_cast h
  linarith

lemma numFaces_eq {V : Type*} {G : SimpleGraph V} (ρ : G.RotationSystem) :
    ρ.numFaces = numCycles ρ.toCMap.φ := rfl

variable {D : Type*} [Fintype D] [DecidableEq D]
variable {V : Type*} [Finite V] {G : SimpleGraph V}

 
theorem exists_rotation_of_cover (M : CMap D) (κ : D → G.Dart)
    (hα : ∀ x, κ (M.α x) = (κ x).symm)
    (hσ : ∀ x y, M.σ.SameCycle x y ↔ (κ x).fst = (κ y).fst)
    (hsurj : Surjective κ) :
    ∃ ρ : G.RotationSystem,
      2 * numCycles M.φ + Nat.card G.Dart ≤ 2 * ρ.numFaces + Nat.card D := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hloop : ∀ x, ¬ M.σ.SameCycle x (M.α x) := by
    intro x hx
    rw [hσ, hα, SimpleGraph.Dart.symm_toProd] at hx
    exact (κ x).adj.ne hx
  
  choose xs hxs using hsurj
  let idx : G.Dart → ℕ := fun e => (Fintype.equivFin G.Dart e : ℕ)
  have hidx : Injective idx := fun a b h => (Fintype.equivFin G.Dart).injective (Fin.ext h)
  let s : G.Dart → D := fun e => if idx e < idx e.symm then xs e else M.α (xs e.symm)
  have hκs : ∀ e, κ (s e) = e := by
    intro e
    by_cases h : idx e < idx e.symm
    · simp only [s, h, ↓reduceIte, hxs]
    · simp only [s, h, ↓reduceIte, hα, hxs, SimpleGraph.Dart.symm_symm]
  have hsinj : Injective s := fun a b h => by rw [← hκs a, ← hκs b, h]
  have hsymm : ∀ e, s e.symm = M.α (s e) := by
    intro e
    have hne : idx e ≠ idx e.symm := fun h => (SimpleGraph.Dart.symm_ne e) (hidx h).symm
    have hss : e.symm.symm = e := SimpleGraph.Dart.symm_symm e
    show (if idx e.symm < idx e.symm.symm then xs e.symm else M.α (xs e.symm.symm)) =
      M.α (if idx e < idx e.symm then xs e else M.α (xs e.symm))
    rw [hss]
    by_cases h : idx e < idx e.symm
    · have h' : ¬ idx e.symm < idx e := by omega
      simp only [h, h', ↓reduceIte]
    · have h' : idx e.symm < idx e := by omega
      simp only [h, h', ↓reduceIte, M.α_α]
  
  set T : Finset D := Finset.univ.filter (fun x => x ∉ Set.range s) with hTdef
  have hmemT : ∀ x, x ∈ T ↔ x ∉ Set.range s := by intro x; simp [hTdef]
  have hT : ∀ x ∈ T, M.α x ∈ T := by
    intro x hx
    rw [hmemT] at hx ⊢
    rintro ⟨e, he⟩
    apply hx
    refine ⟨e.symm, ?_⟩
    rw [hsymm, he, M.α_α]
  obtain ⟨σT, αT, h⟩ := M.exists_isRestrict hloop T hT
  have hns : ∀ e, s e ∉ T := fun e he => (hmemT _).1 he ⟨e, rfl⟩
  have hrange : ∀ (f : Perm D), (∀ x ∈ T, f x = x) → ∀ e, f (s e) ∈ Set.range s := by
    intro f hf e
    by_contra hc
    have hT' : f (s e) ∈ T := (hmemT _).2 hc
    have := hf _ hT'
    exact hns e (f.injective this ▸ hT')
  have hσTfix : ∀ x ∈ T, σT x = x := h.σ_fixed
  have hσTfix' : ∀ x ∈ T, σT⁻¹ x = x := by
    intro x hx
    have := hσTfix x hx
    rw [Perm.inv_eq_iff_eq]; exact this.symm
  let f1 : G.Dart → G.Dart := fun e => κ (σT (s e))
  let f2 : G.Dart → G.Dart := fun e => κ (σT⁻¹ (s e))
  have hf1 : ∀ e, s (f1 e) = σT (s e) := by
    intro e
    obtain ⟨e', he'⟩ := hrange σT hσTfix e
    simp only [f1, ← he', hκs]
  have hf2 : ∀ e, s (f2 e) = σT⁻¹ (s e) := by
    intro e
    obtain ⟨e', he'⟩ := hrange σT⁻¹ hσTfix' e
    simp only [f2, ← he', hκs]
  let σ' : Perm G.Dart :=
    { toFun := f1
      invFun := f2
      left_inv := fun e => hsinj (by rw [hf2, hf1]; simp)
      right_inv := fun e => hsinj (by rw [hf1, hf2]; simp) }
  have hcomm : ∀ e, s (σ' e) = σT (s e) := hf1
  let ρ : G.RotationSystem :=
    { σ := σ'
      fst_σ := fun e => by
        have h1 : σT.SameCycle (s e) (σT (s e)) :=
          Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
        have h2 := h.sameCycle_le _ _ h1
        rw [← hcomm, hσ, hκs, hκs] at h2
        exact h2.symm
      sameCycle := fun e f hef => by
        have h1 : M.σ.SameCycle (s e) (s f) := by rw [hσ, hκs, hκs]; exact hef
        have h2 := h.sameCycle_ge _ _ (hns e) (hns f) h1
        exact (sameCycle_semiconj_iff hsinj hcomm e f).1 h2 }
  refine ⟨ρ, ?_⟩
  have hfaces : numCycles (σT * αT) =
      numCycles ρ.toCMap.φ + Nat.card {x : D // ¬ x ∈ Set.range s} := by
    refine numCycles_semiconj hsinj (fun b => ?_) (fun x => x ∈ Set.range s) (fun x => ?_)
      (fun x hx => ?_)
    · show s (σ' (b.symm)) = σT (αT (s b))
      rw [hcomm, h.α_apply, if_neg (hns b), hsymm]
    · exact Iff.rfl
    · have hxT : x ∈ T := (hmemT x).2 hx
      rw [Perm.mul_apply, h.α_apply, if_pos hxT, h.σ_fixed x hxT]
  have hTcard : Nat.card {x : D // ¬ x ∈ Set.range s} = T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hDcard : Nat.card D = Nat.card G.Dart + T.card := by
    have h1 : Nat.card (Set.range s) = Nat.card G.Dart :=
      (Nat.card_congr (Equiv.ofInjective s hsinj)).symm
    have h2 : Nat.card (Set.range s) + Nat.card {x : D // ¬ x ∈ Set.range s} = Nat.card D := by
      have e := Nat.card_congr (Equiv.sumCompl (fun x : D => x ∈ Set.range s))
      rw [Nat.card_sum] at e
      exact e
    omega
  have hc := h.card_le
  rw [numFaces_eq]
  omega

 
theorem exists_rotation_euler_of_cover (M : CMap D) (κ : D → G.Dart)
    (hα : ∀ x, κ (M.α x) = (κ x).symm)
    (hσ : ∀ x y, M.σ.SameCycle x y ↔ (κ x).fst = (κ y).fst)
    (hsurj : Surjective κ) :
    ∃ ρ : G.RotationSystem,
      2 * (Nat.card V : ℤ) + 2 * numCycles M.φ - Nat.card D ≤ 2 * ρ.euler := by
  obtain ⟨ρ, hρ⟩ := exists_rotation_of_cover M κ hα hσ hsurj
  refine ⟨ρ, ?_⟩
  rw [two_mul_euler]
  have : (2 * numCycles M.φ + Nat.card G.Dart : ℤ) ≤ 2 * ρ.numFaces + Nat.card D := by
    exact_mod_cast hρ
  linarith

end GNW.Bridge
end Source_EmbeddingBridgeCover

section Source_PlanarMirror
open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

lemma mirror_dartSeq_succ (u v : V) (k : ℕ) :
    P.mirror.dartSeq u v (k + 1) =
      ((P.mirror.dartSeq u v k).2, P.rotInv (P.mirror.dartSeq u v k).2 (P.mirror.dartSeq u v k).1) :=
  rfl

lemma dartSeq_succ' (u v : V) (k : ℕ) :
    P.dartSeq u v (k + 1) = ((P.dartSeq u v k).2, P.rot (P.dartSeq u v k).2 (P.dartSeq u v k).1) :=
  rfl

 
lemma mirror_dartSeq_rev {a b : V} (hba : P.adj b a) (n : ℕ) :
    ∀ k, k ≤ n → P.mirror.dartSeq (P.dartSeq b a n).2 (P.dartSeq b a n).1 k =
      ((P.dartSeq b a (n - k)).2, (P.dartSeq b a (n - k)).1) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [P.mirror_dartSeq_succ, ih (by omega)]
    obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
    rw [hm, P.dartSeq_succ' b a m, show n - (k + 1) = m by omega]
    have hadj := P.dartSeq_adj hba m
    simp only
    rw [P.rotInv_rot (P.adj_symm hadj)]

 
theorem mirror_dartOnFace {u v a b : V} (huv : P.adj u v) (hab : P.adj a b) :
    P.mirror.DartOnFace u v a b ↔ P.DartOnFace b a v u := by
  constructor
  · rintro ⟨n, hn⟩
    have key : ∀ k, P.DartOnFace (P.mirror.dartSeq u v k).2 (P.mirror.dartSeq u v k).1 v u := by
      intro k
      induction k with
      | zero => exact P.dartOnFace_refl v u
      | succ k ih =>
        rw [P.mirror_dartSeq_succ]
        have hpq : P.adj (P.mirror.dartSeq u v k).1 (P.mirror.dartSeq u v k).2 :=
          P.mirror.dartSeq_adj huv k
        have hw := P.rotInv_spec (P.adj_symm hpq)
        refine P.dartOnFace_trans ?_ ih
        refine ⟨1, ?_⟩
        simp only [dartSeq]
        rw [hw.2]
    have := key n
    rw [hn] at this
    exact this
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have := P.mirror_dartSeq_rev (P.adj_symm hab) n n le_rfl
    rw [hn, Nat.sub_self] at this
    exact this

 
theorem mirror_onFace {u v x : V} (huv : P.adj u v) :
    P.mirror.OnFace u v x ↔ P.OnFace v u x := by
  constructor
  · rintro ⟨n, rfl⟩
    have hxy : P.adj (P.mirror.dartSeq u v n).1 (P.mirror.dartSeq u v n).2 :=
      P.mirror.dartSeq_adj huv n
    have h1 : P.mirror.DartOnFace u v (P.mirror.dartSeq u v n).1 (P.mirror.dartSeq u v n).2 := ⟨n, rfl⟩
    have h2 := (P.mirror_dartOnFace huv hxy).1 h1
    obtain ⟨m, hm⟩ := P.dartOnFace_symm (P.adj_symm hxy) h2
    refine ⟨m + 1, ?_⟩
    show (P.dartSeq v u (m + 1)).1 = _
    rw [P.dartSeq_succ', hm]
    rfl
  · rintro ⟨m, rfl⟩
    rcases m with _ | m
    · exact ⟨1, rfl⟩
    · have hd : P.adj (P.dartSeq v u m).1 (P.dartSeq v u m).2 := P.dartSeq_adj (P.adj_symm huv) m
      have h1 : P.DartOnFace v u (P.dartSeq v u m).1 (P.dartSeq v u m).2 := ⟨m, rfl⟩
      have h2 := P.dartOnFace_symm (P.adj_symm huv) h1
      have h3 := (P.mirror_dartOnFace huv (P.adj_symm hd)).2 h2
      obtain ⟨k, hk⟩ := h3
      refine ⟨k, ?_⟩
      show (P.mirror.dartSeq u v k).1 = (P.dartSeq v u (m + 1)).1
      rw [hk, P.dartSeq_succ']

end PGraph

end GNW
end Source_PlanarMirror

section Source_DiscFourTri
open Classical

namespace GNW

namespace PGraph

variable {V : Type*}

 

 
noncomputable def dftIns (P : PGraph V) (a b a' b' : V) (hab : a ≠ b) (hnadj : ¬ P.adj a b)
    (ha : P.adj a a') (hb : P.adj b b') (hface : P.DartOnFace a' a b' b) : PGraph V where
  verts := P.verts
  adj := P.insAdj a b
  adj_symm := fun h => insAdj_symm h
  adj_irrefl := insAdj_irrefl hab
  adj_mem := fun {u v} h => by
    rcases h with h | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact P.adj_mem h
    · exact h1 ▸ P.adj_mem ha
    · exact h1 ▸ P.adj_mem hb
  rot := P.insRot a b a' b'
  rot_adj := fun h => insRot_adj hab ha hb h
  rot_inj := fun hu hw h => insRot_inj hab hnadj ha hb hu hw h
  rot_orbit := fun hu hw => insRot_orbit hab hnadj ha hb hu hw
  jordan := fun E hEs hEa hEv => insertEdge_jordan hab hnadj ha hb hface E hEs hEa hEv

section dftIns

variable (P : PGraph V) {a b a' b' : V} (hab : a ≠ b) (hnadj : ¬ P.adj a b)
    (ha : P.adj a a') (hb : P.adj b b') (hface : P.DartOnFace a' a b' b)
include hab hnadj ha hb hface

@[simp] lemma dftIns_verts : (P.dftIns a b a' b' hab hnadj ha hb hface).verts = P.verts := rfl
@[simp] lemma dftIns_adj : (P.dftIns a b a' b' hab hnadj ha hb hface).adj = P.insAdj a b := rfl
@[simp] lemma dftIns_rot :
    (P.dftIns a b a' b' hab hnadj ha hb hface).rot = P.insRot a b a' b' := rfl

 
lemma dft_exists_ins : ∃ Q : PGraph V, Q.verts = P.verts ∧ Q.adj = P.insAdj a b ∧
    Q.rot = P.insRot a b a' b' :=
  ⟨P.dftIns a b a' b' hab hnadj ha hb hface, rfl, rfl, rfl⟩

end dftIns

 

lemma dft_insSeq {P Q : PGraph V} {a b a' b' : V} (hQ : Q.rot = P.insRot a b a' b')
    (hab : a ≠ b) (hnadj : ¬ P.adj a b) (hb : P.adj b b') {m : ℕ}
    (hm : P.dartSeq b' b m = (a', a))
    (hmin : ∀ t, 0 < t → t < m → P.dartSeq b' b t ≠ (a', a)) :
    ∀ t, 1 ≤ t → t ≤ m → Q.dartSeq a b t = P.dartSeq b' b t := by
  have hab' : a ≠ b' := by rintro rfl; exact hnadj (P.adj_symm hb)
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro _ htm
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0
      show (b, Q.rot b a) = (b, P.rot b b')
      rw [hQ, insRot_b_a hab hab']
    · rw [Q.ins_dartSeq_succ, P.ins_dartSeq_succ, ih (by omega) (by omega), hQ,
        insSeg_rot hab hnadj hb hm hmin hpos (by omega)]

 
lemma dft_onFace_enter (H : PGraph V) {a b x : V} (hab : H.adj a b) (h : H.OnFace a b x) :
    ∃ w, H.adj w x ∧ H.DartOnFace a b w x := by
  obtain ⟨n, hn⟩ := h
  have key : ∃ k, (H.dartSeq a b k).2 = x := by
    rcases n with _ | n
    · obtain ⟨q, hq0, hq⟩ := H.ins_dartSeq_period hab
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      refine ⟨q', ?_⟩
      have : (H.dartSeq a b (q' + 1)).1 = a := by rw [hq]
      rw [← hn]; exact this
    · exact ⟨n, hn⟩
  obtain ⟨k, hk⟩ := key
  refine ⟨(H.dartSeq a b k).1, ?_, k, Prod.ext rfl hk⟩
  have := H.ins_dartSeq_adj hab k
  rw [hk] at this
  exact this

lemma dft_tri_iff {R : V → V → Prop} {x1 x2 x3 u v : V} (h12 : x1 ≠ x2) (h13 : x1 ≠ x3)
    (h23 : x2 ≠ x3) :
    (((R u v ∨ (u = x1 ∧ v = x2) ∨ (u = x2 ∧ v = x1)) ∨ (u = x3 ∧ v = x1) ∨ (u = x1 ∧ v = x3)) ∨
      (u = x2 ∧ v = x3) ∨ (u = x3 ∧ v = x2)) ↔
      (R u v ∨ (u ≠ v ∧ (u = x1 ∨ u = x2 ∨ u = x3) ∧ (v = x1 ∨ v = x2 ∨ v = x3))) := by
  constructor
  · rintro (((h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl h
    all_goals
      right
      refine ⟨?_, by simp, by simp⟩
      first
        | exact h12 | exact h12.symm | exact h13 | exact h13.symm | exact h23 | exact h23.symm
  · rintro (h | ⟨hne, hu, hv⟩)
    · exact Or.inl (Or.inl (Or.inl h))
    · rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | simp

 

theorem dft_core (H : PGraph V) {w1 x1 w2 x2 w3 x3 : V} (hw1 : H.adj w1 x1) {p j k : ℕ}
    (hp : H.dartSeq w1 x1 p = (w1, x1))
    (hpmin : ∀ t, 0 < t → t < p → H.dartSeq w1 x1 t ≠ (w1, x1))
    (hj0 : 0 < j) (hjk : j < k) (hkp : k < p)
    (hj : H.dartSeq w1 x1 j = (w2, x2)) (hk : H.dartSeq w1 x1 k = (w3, x3))
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (n12 : ¬ H.adj x1 x2) (n13 : ¬ H.adj x1 x3) (n23 : ¬ H.adj x2 x3) :
    ∃ H' : PGraph V, H'.verts = H.verts ∧ ∀ u v, H'.adj u v ↔
      (H.adj u v ∨ (u ≠ v ∧ (u = x1 ∨ u = x2 ∨ u = x3) ∧ (v = x1 ∨ v = x2 ∨ v = x3))) := by
  have hw2 : H.adj w2 x2 := by
    have := H.ins_dartSeq_adj hw1 j; rw [hj] at this; exact this
  have hw3 : H.adj w3 x3 := by
    have := H.ins_dartSeq_adj hw1 k; rw [hk] at this; exact this
  
  have hf1 : H.DartOnFace w1 x1 w2 x2 := ⟨j, hj⟩
  obtain ⟨H1, hv1, ha1, hr1⟩ :=
    H.dft_exists_ins h12 n12 (H.adj_symm hw1) (H.adj_symm hw2) hf1
  have hA1 : ∀ u v, H1.adj u v ↔ H.adj u v ∨ (u = x1 ∧ v = x2) ∨ (u = x2 ∧ v = x1) :=
    fun u v => Iff.of_eq (congrFun (congrFun ha1 u) v)
  have hm1 : H.dartSeq w2 x2 (p - j) = (w1, x1) := by
    have := H.ins_dartSeq_add w1 x1 j (p - j)
    rw [hj, Nat.add_sub_cancel' (by omega : j ≤ p), hp] at this
    exact this.symm
  have hmin1 : ∀ t, 0 < t → t < p - j → H.dartSeq w2 x2 t ≠ (w1, x1) := by
    intro t ht0 htp e
    apply hpmin (j + t) (by omega) (by omega)
    rw [H.ins_dartSeq_add, hj]; exact e
  have hseq1 := dft_insSeq hr1 h12 n12 (H.adj_symm hw2) hm1 hmin1
  have hd3 : H1.dartSeq x1 x2 (k - j) = (w3, x3) := by
    rw [hseq1 (k - j) (by omega) (by omega)]
    have := H.ins_dartSeq_add w1 x1 j (k - j)
    rw [hj, Nat.add_sub_cancel' hjk.le, hk] at this
    exact this.symm
  have hd1 : H1.dartSeq x1 x2 (p - j) = (w1, x1) := by
    rw [hseq1 (p - j) (by omega) le_rfl, hm1]
  have hf2 : H1.DartOnFace w3 x3 w1 x1 := by
    refine ⟨p - k, ?_⟩
    have := H1.ins_dartSeq_add x1 x2 (k - j) (p - k)
    rw [hd3, show k - j + (p - k) = p - j by omega, hd1] at this
    exact this.symm
  
  have n31 : ¬ H1.adj x3 x1 := by
    rw [hA1]
    rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
    · exact n13 (H.adj_symm h)
    · exact h13 h.symm
    · exact h23 h.symm
  have hx1w1 : H1.adj x1 w1 := (hA1 _ _).2 (Or.inl (H.adj_symm hw1))
  have hx3w3 : H1.adj x3 w3 := (hA1 _ _).2 (Or.inl (H.adj_symm hw3))
  obtain ⟨H2, hv2, ha2, hr2⟩ := H1.dft_exists_ins (Ne.symm h13) n31 hx3w3 hx1w1 hf2
  have hA2 : ∀ u v, H2.adj u v ↔ H1.adj u v ∨ (u = x3 ∧ v = x1) ∨ (u = x1 ∧ v = x3) :=
    fun u v => Iff.of_eq (congrFun (congrFun ha2 u) v)
  have hstep : H1.dartSeq w1 x1 1 = (x1, x2) := by
    show (x1, H1.rot x1 w1) = (x1, x2)
    rw [hr1, insRot_a_a']
  have hex2 : ∃ m, 0 < m ∧ H1.dartSeq w1 x1 m = (w3, x3) := by
    refine ⟨1 + (k - j), by omega, ?_⟩
    rw [H1.ins_dartSeq_add, hstep]; exact hd3
  obtain ⟨m2, ⟨hm20, hm2⟩, hmin2⟩ : ∃ m, (0 < m ∧ H1.dartSeq w1 x1 m = (w3, x3)) ∧
      ∀ t, 0 < t → t < m → H1.dartSeq w1 x1 t ≠ (w3, x3) :=
    ⟨Nat.find hex2, Nat.find_spec hex2, fun t ht0 htm e => Nat.find_min hex2 htm ⟨ht0, e⟩⟩
  have hseq2 := dft_insSeq hr2 (Ne.symm h13) n31 hx1w1 hm2 hmin2
  have hf3 : H2.DartOnFace x1 x2 w3 x3 := by
    refine ⟨m2 - 1, ?_⟩
    have := H2.ins_dartSeq_add x3 x1 1 (m2 - 1)
    rw [hseq2 1 le_rfl (by omega), hstep, show 1 + (m2 - 1) = m2 by omega,
      hseq2 m2 (by omega) le_rfl, hm2] at this
    exact this.symm
  
  have n23' : ¬ H2.adj x2 x3 := by
    rw [hA2, hA1]
    rintro ((h | ⟨h, -⟩ | ⟨-, h⟩) | ⟨h, -⟩ | ⟨h, -⟩)
    · exact n23 h
    · exact h12 h.symm
    · exact h13 h.symm
    · exact h23 h
    · exact h12 h.symm
  have hx2x1 : H2.adj x2 x1 := (hA2 _ _).2 (Or.inl ((hA1 _ _).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  have hx3w3' : H2.adj x3 w3 := (hA2 _ _).2 (Or.inl hx3w3)
  obtain ⟨H3, hv3, ha3, -⟩ := H2.dft_exists_ins h23 n23' hx2x1 hx3w3' hf3
  refine ⟨H3, hv3.trans (hv2.trans hv1), fun u v => ?_⟩
  refine (Iff.of_eq (congrFun (congrFun ha3 u) v)).trans ?_
  show H2.adj u v ∨ (u = x2 ∧ v = x3) ∨ (u = x3 ∧ v = x2) ↔ _
  rw [hA2, hA1]
  exact dft_tri_iff h12 h13 h23

 
theorem exists_addTriangle (H : PGraph V) {a b x1 x2 x3 : V} (hab : H.adj a b)
    (h1 : H.OnFace a b x1) (h2 : H.OnFace a b x2) (h3 : H.OnFace a b x3)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (n12 : ¬ H.adj x1 x2) (n13 : ¬ H.adj x1 x3) (n23 : ¬ H.adj x2 x3) :
    ∃ H' : PGraph V, H'.verts = H.verts ∧ ∀ u v, H'.adj u v ↔
      (H.adj u v ∨ (u ≠ v ∧ (u = x1 ∨ u = x2 ∨ u = x3) ∧ (v = x1 ∨ v = x2 ∨ v = x3))) := by
  obtain ⟨w1, hw1, f1⟩ := dft_onFace_enter H hab h1
  obtain ⟨w2, -, f2⟩ := dft_onFace_enter H hab h2
  obtain ⟨w3, -, f3⟩ := dft_onFace_enter H hab h3
  obtain ⟨j0, hj0⟩ := H.ins_dartOnFace_trans (H.ins_dartOnFace_symm hab f1) f2
  obtain ⟨k0, hk0⟩ := H.ins_dartOnFace_trans (H.ins_dartOnFace_symm hab f1) f3
  have hex := H.ins_dartSeq_period hw1
  obtain ⟨p, ⟨hp0, hp⟩, hpmin⟩ : ∃ p, (0 < p ∧ H.dartSeq w1 x1 p = (w1, x1)) ∧
      ∀ t, 0 < t → t < p → H.dartSeq w1 x1 t ≠ (w1, x1) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun t ht0 htp e => Nat.find_min hex htp ⟨ht0, e⟩⟩
  have hj : H.dartSeq w1 x1 (j0 % p) = (w2, x2) := (H.ins_dartSeq_mod hp j0).symm.trans hj0
  have hk : H.dartSeq w1 x1 (k0 % p) = (w3, x3) := (H.ins_dartSeq_mod hp k0).symm.trans hk0
  have hjp : j0 % p < p := Nat.mod_lt _ hp0
  have hkp : k0 % p < p := Nat.mod_lt _ hp0
  have hjne : j0 % p ≠ 0 := by
    intro e
    rw [e] at hj
    exact h12 (Prod.mk.inj (show (w1, x1) = (w2, x2) from hj)).2
  have hkne : k0 % p ≠ 0 := by
    intro e
    rw [e] at hk
    exact h13 (Prod.mk.inj (show (w1, x1) = (w3, x3) from hk)).2
  have hjk : j0 % p ≠ k0 % p := by
    intro e
    rw [e, hk] at hj
    exact h23 (Prod.mk.inj hj).2.symm
  rcases lt_or_gt_of_ne hjk with hlt | hlt
  · exact dft_core H hw1 hp hpmin (Nat.pos_of_ne_zero hjne) hlt hkp hj hk h12 h13 h23 n12 n13 n23
  · obtain ⟨H', hv, hadj⟩ := dft_core H hw1 hp hpmin (Nat.pos_of_ne_zero hkne) hlt hjp hk hj
      h13 h12 h23.symm n13 n12 (fun h => n23 (H.adj_symm h))
    exact ⟨H', hv, fun u v => (hadj u v).trans (by tauto)⟩

end PGraph

end GNW
end Source_DiscFourTri
