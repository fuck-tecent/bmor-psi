import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part018
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part030
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part043
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part049
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part052
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusFiveDiscCoversShape
open Classical

namespace GNW.Five

open GNW

universe u

variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0}

namespace Shape

variable {Fr : CoverFrame Rg G} (Sh : Shape Fr)

lemma term_p {i : ℤ} (h1 : Sh.r₁ ≤ i) (h2 : i < Sh.r₁ + Sh.h) :
    ∃ j < Sh.nT, Sh.term j = Sh.p i := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = i - Sh.r₁ := ⟨(i - Sh.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hb := Sh.bN_le
  have ht := Sh.tN_le
  have hj : d + Sh.bN < Sh.nL := by unfold nL; omega
  refine ⟨d + Sh.bN, by unfold nT; omega, ?_⟩
  have he := (Sh.eIdx_left hj).1
  unfold term
  rw [if_pos hj, he, show d + Sh.bN + 1 - Sh.bN = d + 1 by omega]
  unfold mid
  rw [show Sh.r₁ - 1 + ((d + 1 : ℕ) : ℤ) = i by push_cast; omega]
  exact Sh.refL_p h1 h2

lemma term_q {i : ℤ} (h1 : Sh.r₁ ≤ i) (h2 : i < Sh.r₁ + Sh.h) :
    ∃ j < Sh.nT, Sh.term j = Sh.q i := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = i - Sh.r₁ := ⟨(i - Sh.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hdh : d < Sh.h := by omega
  have hnT : Sh.nT = Sh.nL + Sh.h := rfl
  have hj1 : Sh.nL ≤ Sh.nT - (d + 1) := by unfold nT; omega
  have hj2 : Sh.nT - (d + 1) < Sh.nT := by unfold nT; have := Sh.hh; omega
  refine ⟨Sh.nT - (d + 1), hj2, ?_⟩
  have he := (Sh.eIdx_right hj1 hj2).1
  unfold term
  rw [if_neg (by omega), he, show Sh.nT - (Sh.nT - (d + 1)) = d + 1 by omega]
  unfold mid
  rw [show Sh.r₁ - 1 + ((d + 1 : ℕ) : ℤ) = i by push_cast; omega]
  exact Sh.refR_q h1 h2

lemma term_eb (hbe : Sh.be = true) : ∃ j < Sh.nT, Sh.term j = Sh.eb := by
  have hb : Sh.bN = 1 := by unfold bN; rw [hbe]; rfl
  have hj : 0 < Sh.nL := by unfold nL; omega
  refine ⟨0, by unfold nT; omega, ?_⟩
  have he := (Sh.eIdx_left hj).1
  unfold term
  rw [if_pos hj, he, hb]
  unfold mid
  rw [show Sh.r₁ - 1 + ((0 + 1 - 1 : ℕ) : ℤ) = Sh.r₁ - 1 by simp]
  exact Sh.refL_eb

lemma term_et (hte : Sh.te = true) : ∃ j < Sh.nT, Sh.term j = Sh.et := by
  have ht : Sh.tN = 1 := by unfold tN; rw [hte]; rfl
  have hb := Sh.bN_le
  have hj : Sh.bN + Sh.h < Sh.nL := by unfold nL; omega
  refine ⟨Sh.bN + Sh.h, by unfold nT; omega, ?_⟩
  have he := (Sh.eIdx_left hj).1
  unfold term
  rw [if_pos hj, he, show Sh.bN + Sh.h + 1 - Sh.bN = Sh.h + 1 by omega]
  unfold mid
  rw [show Sh.r₁ - 1 + ((Sh.h + 1 : ℕ) : ℤ) = Sh.r₁ + Sh.h by push_cast; ring]
  exact Sh.refL_et

end Shape

 
lemma linkage_t_mem_S {V : Type*} {n : ℕ} {D : PDisc V n} {π : Pairing n} (L : D.Linkage π)
    (j : Fin n) : D.t j ∈ L.S := by
  have hh := (L.isPath j).2.1
  have hm : D.t j ∈ L.path j := List.mem_of_mem_head? hh
  unfold PDisc.Linkage.S PDisc.Linkage.sel
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, List.mem_toFinset.2 hm⟩)

namespace CoverFrame

variable (Fr : CoverFrame Rg G)

 

theorem shape_spans {Pm Qm : Rg.X} (hRP : Rg.RewiringPoints Pm Qm) (hG : G.IsKVertexConnected 4)
    {gs ge : Rg.X} (hgs : (gs = Rg.next Pm ∧ ge = Rg.next Qm) ∨ (gs = Pm ∧ ge = Qm))
    (JR : Rg.JRows gs ge) (Sh : Shape Fr) (hr₁ : Sh.r₁ = JR.r₁) (hh : Sh.h = JR.h)
    (hp : Sh.p = JR.p) (hq : Sh.q = JR.q) (hall : ∀ z w, JR.Inner z → Fr.adj z w → w ∈ Sh.R)
    (D : PDisc Rg.X Sh.nT) (hDv : D.Γ.verts = insert D.ω Sh.R)
    (hDadj : ∀ u w, u ∈ Sh.R → w ∈ Sh.R → (D.Γ.adj u w ↔ Fr.adj u w))
    (hDt : ∀ j : Fin Sh.nT, D.t j = Sh.term j) {π : Pairing Sh.nT} (L : D.Linkage π)
    (hT : L.IsTutte) : ∀ v ∈ D.Γ.verts, v ∈ L.S := by
  
  have hterm : ∀ x, (∃ j < Sh.nT, Sh.term j = x) → x ∈ L.S := by
    rintro x ⟨j, hj, rfl⟩
    have := linkage_t_mem_S L ⟨j, hj⟩
    rwa [hDt] at this
  
  have hR : ∀ v ∈ D.Γ.verts, v ∉ L.S → v ∈ Sh.R := by
    intro v hv hvS
    rw [hDv, Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · exact absurd (Finset.mem_insert_self _ _) hvS
    · exact hv
  have hinner : ∀ v ∈ D.Γ.verts, v ∉ L.S → JR.Inner v := by
    intro v hv hvS
    rcases (Sh.hR v).1 (hR v hv hvS) with ⟨hbe, rfl⟩ | ⟨hte, rfl⟩ | ⟨h1, h2, h3, h4⟩
    · exact absurd (hterm _ (Sh.term_eb hbe)) hvS
    · exact absurd (hterm _ (Sh.term_et hte)) hvS
    · have hpr := Sh.hp _ h1 h2
      have hqr := Sh.hq _ h1 h2
      have e3 : Rg.dist (Sh.p (Rg.row v)) v ≠ 0 := by
        intro h0
        have := RowGraph.eq_of_dist hpr h0
        exact hvS (hterm _ ⟨_, (Sh.term_p h1 h2).choose_spec.1,
          (Sh.term_p h1 h2).choose_spec.2.trans this⟩)
      have e4 : Rg.dist v (Sh.q (Rg.row v)) ≠ 0 := by
        intro h0
        have := RowGraph.eq_of_dist hqr.symm h0
        exact hvS (hterm _ ⟨_, (Sh.term_q h1 h2).choose_spec.1,
          (Sh.term_q h1 h2).choose_spec.2.trans this.symm⟩)
      rw [hr₁] at h1
      rw [hr₁, hh] at h2
      rw [hp] at h3 e3
      rw [hq] at h4 e4
      exact ⟨h1, h2, by omega, by omega⟩
  have hin : ∀ v ∈ D.Γ.verts, v ∉ L.S → Rg.Inner Pm Qm v := by
    intro v hv hvS
    obtain ⟨h1, h2⟩ := JR.inner_mem (hinner v hv hvS)
    rcases hgs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  refine Fr.covers_spans hRP hG L hT hin (fun v hv hvS w hvw => ?_)
  exact (hDadj v w (hR v hv hvS) (hall v w (hinner v hv hvS) hvw)).2 hvw

end CoverFrame

namespace RowGraph.JDisc

variable {Fr : CoverFrame Rg G} {Pm Qm : Rg.X}

 
theorem spans_plus (hRP : Rg.RewiringPoints Pm Qm) (hG : G.IsKVertexConnected 4)
    {JR : Rg.JRows (Rg.next Pm) (Rg.next Qm)} (JD : JDisc Fr JR) {π : Pairing JD.Sh.nT}
    (L : JD.D.Linkage π) (hT : L.IsTutte) : ∀ v ∈ JD.D.Γ.verts, v ∈ L.S :=
  Fr.shape_spans hRP hG (Or.inl ⟨rfl, rfl⟩) JR JD.Sh JD.r₁_eq JD.h_eq JD.p_eq JD.q_eq
    JD.inner_adj JD.D JD.verts JD.adj JD.t_eq L hT

 
theorem spans_minus (hRP : Rg.RewiringPoints Pm Qm) (hG : G.IsKVertexConnected 4)
    {JR : Rg.JRows Pm Qm} (JD : JDisc Fr JR) {π : Pairing JD.Sh.nT}
    (L : JD.D.Linkage π) (hT : L.IsTutte) : ∀ v ∈ JD.D.Γ.verts, v ∈ L.S :=
  Fr.shape_spans hRP hG (Or.inr ⟨rfl, rfl⟩) JR JD.Sh JD.r₁_eq JD.h_eq JD.p_eq JD.q_eq
    JD.inner_adj JD.D JD.verts JD.adj JD.t_eq L hT

end RowGraph.JDisc

end GNW.Five
end Source_TorusFiveDiscCoversShape

section Source_TorusFiveDiscGlueCover
open Classical

namespace GNW.Five

open GNW GNW.FiveGlue

universe u

 
lemma perm_orbit_symm {V : Type*} [Fintype V] [DecidableEq V] (A : Equiv.Perm V) {a b : V} {n : ℕ}
    (h : (A ^ n) a = b) : ∃ n' : ℕ, (A ^ n') b = a := by
  refine ⟨orderOf A * n - n, ?_⟩
  have hO := orderOf_pos A
  rw [← h, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left n hO),
    pow_mul, pow_orderOf_eq_one, one_pow, Equiv.Perm.one_apply]

namespace CoverFrame

variable {Rg : RowGraph.{u}} {V0 : Type*} [Fintype V0] [DecidableEq V0] {G : SimpleGraph V0}
  (Fr : CoverFrame Rg G)

 
noncomputable def lift (v : V0) : Rg.X := Classical.choose (Fr.proj_surj v)

lemma proj_lift (v : V0) : Fr.proj (Fr.lift v) = v := Classical.choose_spec (Fr.proj_surj v)

 
noncomputable def succA (v : V0) : V0 := Fr.proj (Rg.next (Fr.lift v))

 
noncomputable def predA (v : V0) : V0 := Fr.proj (Rg.prv (Fr.lift v))

lemma proj_next (z : Rg.X) : Fr.proj (Rg.next z) = Fr.succA (Fr.proj z) := by
  unfold succA
  obtain ⟨w, hw⟩ := Fr.proj_eq z (Fr.lift (Fr.proj z)) (Fr.proj_lift _).symm
  rw [hw, Rg.next_add, Fr.proj_add]

lemma proj_prv' (z : Rg.X) : Fr.proj (Rg.prv z) = Fr.predA (Fr.proj z) := by
  unfold predA
  obtain ⟨w, hw⟩ := Fr.proj_eq z (Fr.lift (Fr.proj z)) (Fr.proj_lift _).symm
  rw [hw, prv_add, Fr.proj_add]

 
noncomputable def permA : Equiv.Perm V0 where
  toFun := Fr.succA
  invFun := Fr.predA
  left_inv v := by
    show Fr.predA (Fr.succA v) = v
    rw [succA, ← Fr.proj_prv', RowGraph.prv_next, Fr.proj_lift]
  right_inv v := by
    show Fr.succA (Fr.predA v) = v
    rw [predA, ← Fr.proj_next, RowGraph.next_prv, Fr.proj_lift]

lemma permA_apply (v : V0) : Fr.permA v = Fr.succA v := rfl

lemma permA_adj (v : V0) : G.Adj v (Fr.permA v) := by
  rw [permA_apply]
  conv_lhs => rw [← Fr.proj_lift v]
  exact Fr.proj_adj _ _ (Fr.adj_next _)

lemma permA_pow_proj (n : ℕ) (z : Rg.X) :
    (Fr.permA ^ n) (Fr.proj z) = Fr.proj ((Rg.next ^ (n : ℤ)) z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, permA_apply, ← Fr.proj_next,
      show ((n + 1 : ℕ) : ℤ) = 1 + n by push_cast; ring, RowGraph.zpow_add_apply, zpow_one]

 
lemma orbit_of_row {a b : Rg.X} (h : Rg.row a = Rg.row b) :
    ∃ n : ℕ, (Fr.permA ^ n) (Fr.proj a) = Fr.proj b := by
  obtain ⟨j, hj⟩ := Rg.same_row a b h
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · exact ⟨n, by rw [Fr.permA_pow_proj, hj]⟩
  · have : (Rg.next ^ (n : ℤ)) b = a := by
      rw [← hj, ← RowGraph.zpow_add_apply, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply]
    exact perm_orbit_symm Fr.permA (show (Fr.permA ^ n) (Fr.proj b) = Fr.proj a by
      rw [Fr.permA_pow_proj, this])

 
lemma gc_dvd_row_of_proj {a b : Rg.X} (h : Fr.proj a = Fr.proj b) :
    (Rg.k : ℤ) ∣ Rg.row b - Rg.row a := by
  obtain ⟨w, rfl⟩ := Fr.proj_eq a b h
  rw [Rg.row_add, add_sub_cancel_left]
  exact Fr.Acls_dvd w

include Fr in
 
lemma exists_shift_row (g : Rg.X) {r : ℤ} (h : (Rg.k : ℤ) ∣ r - Rg.row g) :
    ∃ w, Rg.row (Rg.add g w) = r := by
  obtain ⟨w₁, hw₁⟩ := Fr.shiftk
  obtain ⟨c, hc⟩ := h
  refine ⟨c • w₁, ?_⟩
  rw [Rg.row_add, Rew.det_zsmul_r, hw₁]
  linarith

end CoverFrame

namespace RowGraph

variable {Rg : RowGraph.{u}}

 
lemma next_mul_shift {p : Rg.X} {D : ℤ} {w : ℤ × ℤ} (h : (Rg.next ^ D) p = Rg.add p w) (a : ℤ) :
    (Rg.next ^ (D * a)) p = Rg.add p (a • w) := by
  have hneg : (Rg.next ^ (-D)) p = Rg.add p (-w) := by
    have h1 : (Rg.next ^ D) (Rg.add p (-w)) = p := by
      rw [zpow_add_shift, h, Rg.action_add, add_neg_cancel, Rg.action_zero]
    calc (Rg.next ^ (-D)) p = (Rg.next ^ (-D)) ((Rg.next ^ D) (Rg.add p (-w))) := by rw [h1]
      _ = Rg.add p (-w) := by
        rw [← zpow_add_apply, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
  induction a using Int.induction_on with
  | zero => simp [Rg.action_zero]
  | succ i ih =>
    rw [mul_add, mul_one, add_comm, zpow_add_apply, ih, zpow_add_shift, h, Rg.action_add, add_smul,
      one_smul, add_comm w]
  | pred i ih =>
    rw [show D * (-(i : ℤ) - 1) = -D + D * (-(i : ℤ)) by ring, zpow_add_apply, ih, zpow_add_shift,
      hneg, Rg.action_add, sub_smul, one_smul]
    congr 1
    abel

namespace JRows

variable {gs ge : Rg.X} (JR : Rg.JRows gs ge)

lemma row_fin (i : Fin JR.h) : JR.r₁ ≤ JR.r₁ + i ∧ JR.r₁ + i < JR.r₁ + JR.h := by
  have := i.isLt; constructor <;> omega

 
lemma gap_mem {r : ℤ} (h1 : JR.r₁ ≤ r) (h2 : r < JR.r₁ + JR.h) {j : ℤ} (hj0 : 0 ≤ j)
    (hj : j < Rg.dist (JR.p r) (JR.q r)) : (Rg.next ^ j) (JR.p r) ∈ Rg.Jset gs ge := by
  have hp := JR.hp r h1 h2
  have hq := JR.hq r h1 h2
  have hrow : Rg.row ((Rg.next ^ j) (JR.p r)) = r := by rw [row_zpow', hp]
  rw [JR.mem, hrow]
  have e1 := dist_zpow (JR.p r) j
  have e2 := dist_add (g := JR.p r) (h := (Rg.next ^ j) (JR.p r)) (h' := JR.q r)
    (hp.trans hrow.symm) (hrow.trans hq.symm)
  exact ⟨h1, h2, by omega, by omega⟩

 
lemma inner_eq {u : Rg.X} (hu : JR.Inner u) :
    ∃ j : ℤ, 0 < j ∧ j < Rg.dist (JR.p (Rg.row u)) (JR.q (Rg.row u)) ∧
      (Rg.next ^ j) (JR.p (Rg.row u)) = u := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  have hp := JR.hp _ h1 h2
  have hq := JR.hq _ h1 h2
  have e := dist_add (g := JR.p (Rg.row u)) (h := u) (h' := JR.q (Rg.row u)) hp hq.symm
  exact ⟨_, h3, by omega, dist_spec hp⟩

end JRows

end RowGraph

 

namespace CoverFrame

variable {Rg : RowGraph.{u}} {V0 : Type*} [Fintype V0] [DecidableEq V0] {G : SimpleGraph V0}
  (Fr : CoverFrame Rg G)

 
lemma no_wrap {gsA geA gsB geB : Rg.X} (JRA : Rg.JRows gsA geA) {r : ℤ} (h1 : JRA.r₁ ≤ r)
    (h2 : r < JRA.r₁ + JRA.h) {g' : Rg.X} (hg' : g' ∈ Rg.Jset gsB geB)
    (hrow : (Rg.k : ℤ) ∣ Rg.row g' - r)
    (hU : ∀ w : ℤ × ℤ, w ≠ 0 → ∀ g ∈ Rg.Jset gsA geA, Rg.add g w ∉ Rg.Jset gsB geB)
    (hdisj : ∀ g ∈ Rg.Jset gsA geA, g ∉ Rg.Jset gsB geB) :
    Fr.proj (JRA.p r) ≠ Fr.proj (JRA.q r) := by
  intro heq
  have hp := JRA.hp r h1 h2
  have hq := JRA.hq r h1 h2
  have hD := JRA.hpq r h1 h2
  set D := Rg.dist (JRA.p r) (JRA.q r) with hDdef
  obtain ⟨w, hw⟩ := Fr.proj_eq _ _ heq
  have hper : (Rg.next ^ D) (JRA.p r) = Rg.add (JRA.p r) w := by
    rw [← hw]; exact RowGraph.dist_spec (hp.trans hq.symm)
  
  obtain ⟨w', hw'⟩ := exists_shift_row Fr g' (r := r) (by
    have := dvd_neg.2 hrow; rwa [neg_sub] at this)
  obtain ⟨t, ht⟩ := Rg.same_row (JRA.p r) (Rg.add g' w') (by rw [hp, hw'])
  
  set a := t / D
  set b := t % D
  have hb0 : 0 ≤ b := Int.emod_nonneg _ (by omega)
  have hbD : b < D := Int.emod_lt_of_pos _ hD
  have htab : t = b + D * a := by linarith [Int.emod_add_mul_ediv t D]
  have hg0 : (Rg.next ^ b) (JRA.p r) ∈ Rg.Jset gsA geA := JRA.gap_mem h1 h2 hb0 hbD
  have key : Rg.add g' w' = Rg.add ((Rg.next ^ b) (JRA.p r)) (a • w) := by
    rw [← ht, htab, RowGraph.zpow_add_apply, RowGraph.next_mul_shift hper,
      RowGraph.zpow_add_shift]
  have hg'eq : g' = Rg.add ((Rg.next ^ b) (JRA.p r)) (a • w - w') := by
    have := congrArg (fun x => Rg.add x (-w')) key
    simp only [Rg.action_add] at this
    rw [add_neg_cancel, Rg.action_zero] at this
    rw [this, sub_eq_add_neg]
  by_cases hw0 : a • w - w' = 0
  · rw [hw0, Rg.action_zero] at hg'eq
    exact hdisj _ hg0 (hg'eq ▸ hg')
  · exact hU _ hw0 _ hg0 (hg'eq ▸ hg')

end CoverFrame

 

namespace GlueCover

variable {Rg : RowGraph.{u}} {V0 : Type*} [Fintype V0] [DecidableEq V0] {G : SimpleGraph V0}

 
def CEnds {ι : Type} (st en : ι → Rg.X) (c : ι) (a b : Rg.X) : Prop :=
  (st c = a ∧ en c = b) ∨ (st c = b ∧ en c = a)

 

def slotV {gs ge : Rg.X} (JR : Rg.JRows gs ge) (xv : Rg.X) : Option (Fin JR.h × Bool) → Rg.X
  | none => xv
  | some (i, b) => if b then JR.q (JR.r₁ + i) else JR.p (JR.r₁ + i)

 


structure DLinks (Fr : CoverFrame Rg G) {gs ge : Rg.X} (JR : Rg.JRows gs ge)
    (a : Fin JR.h × Bool) (xv : Rg.X) where
  ι : Type
  [fι : Fintype ι]
  path : ι → List Rg.X
  st : ι → Rg.X
  en : ι → Rg.X
  chain : ∀ c, (path c).IsChain Fr.adj
  nodup : ∀ c, (path c).Nodup
  head : ∀ c, (path c).head? = some (st c)
  last : ∀ c, (path c).getLast? = some (en c)
  seg : ∀ c u, u ∈ path c → JR.Seg u
  inner : ∀ c u, u ∈ path c → u ≠ st c → u ≠ en c → JR.Inner u
  disj : ∀ c c' u, c ≠ c' → u ∈ path c → u ∈ path c' → u = st c ∨ u = en c
  cover : ∀ u, JR.Inner u → ∃ c, u ∈ path c
  slot : ι × Bool → Option (Fin JR.h × Bool)
  slot_vert : ∀ cb, (if cb.2 then en cb.1 else st cb.1) = slotV JR xv (slot cb)
  slot_inj : Function.Injective slot
  slot_range : ∀ o, (∃ cb, slot cb = o) ↔ o ≠ some a
  ends : ∀ c, ∃ i i' : Fin JR.h, CEnds st en c (JR.p (JR.r₁ + i)) (JR.q (JR.r₁ + i')) ∧
    (i' = i ∨ i'.val + 1 = i.val)

instance {Fr : CoverFrame Rg G} {gs ge : Rg.X} {JR : Rg.JRows gs ge} {a : Fin JR.h × Bool} {xv : Rg.X} (D : DLinks Fr JR a xv) : Fintype D.ι := D.fι

section Seg

variable {Pm Qm : Rg.X} (JRp : Rg.JRows (Rg.next Pm) (Rg.next Qm)) (JRm : Rg.JRows Pm Qm)

 
abbrev Sg := Fin JRp.h ⊕ Fin JRm.h

def pOf : Sg JRp JRm → Rg.X
  | .inl i => JRp.p (JRp.r₁ + i)
  | .inr i => JRm.p (JRm.r₁ + i)

def qOf : Sg JRp JRm → Rg.X
  | .inl i => JRp.q (JRp.r₁ + i)
  | .inr i => JRm.q (JRm.r₁ + i)

def rowOf : Sg JRp JRm → ℤ
  | .inl i => JRp.r₁ + i
  | .inr i => JRm.r₁ + i

 
def JOf : Sg JRp JRm → Set Rg.X
  | .inl _ => Rg.Jset (Rg.next Pm) (Rg.next Qm)
  | .inr _ => Rg.Jset Pm Qm

noncomputable def lenOf (s : Sg JRp JRm) : ℕ := (Rg.dist (pOf JRp JRm s) (qOf JRp JRm s)).toNat

lemma row_pOf (s : Sg JRp JRm) : Rg.row (pOf JRp JRm s) = rowOf JRp JRm s := by
  rcases s with i | i
  · exact JRp.hp _ (JRp.row_fin i).1 (JRp.row_fin i).2
  · exact JRm.hp _ (JRm.row_fin i).1 (JRm.row_fin i).2

lemma row_qOf (s : Sg JRp JRm) : Rg.row (qOf JRp JRm s) = rowOf JRp JRm s := by
  rcases s with i | i
  · exact JRp.hq _ (JRp.row_fin i).1 (JRp.row_fin i).2
  · exact JRm.hq _ (JRm.row_fin i).1 (JRm.row_fin i).2

lemma dist_pos (s : Sg JRp JRm) : 0 < Rg.dist (pOf JRp JRm s) (qOf JRp JRm s) := by
  rcases s with i | i
  · exact JRp.hpq _ (JRp.row_fin i).1 (JRp.row_fin i).2
  · exact JRm.hpq _ (JRm.row_fin i).1 (JRm.row_fin i).2

lemma lenOf_eq (s : Sg JRp JRm) : (lenOf JRp JRm s : ℤ) = Rg.dist (pOf JRp JRm s) (qOf JRp JRm s) :=
  Int.toNat_of_nonneg (dist_pos JRp JRm s).le

lemma lenOf_pos (s : Sg JRp JRm) : 0 < lenOf JRp JRm s := by
  have := lenOf_eq JRp JRm s; have := dist_pos JRp JRm s; omega

lemma next_len (s : Sg JRp JRm) : (Rg.next ^ (lenOf JRp JRm s : ℤ)) (pOf JRp JRm s) = qOf JRp JRm s := by
  rw [lenOf_eq]
  exact RowGraph.dist_spec ((row_pOf JRp JRm s).trans (row_qOf JRp JRm s).symm)

lemma gap_in (s : Sg JRp JRm) {j : ℤ} (hj0 : 0 ≤ j) (hj : j < lenOf JRp JRm s) :
    (Rg.next ^ j) (pOf JRp JRm s) ∈ JOf JRp JRm s := by
  rw [lenOf_eq] at hj
  rcases s with i | i
  · exact JRp.gap_mem (JRp.row_fin i).1 (JRp.row_fin i).2 hj0 hj
  · exact JRm.gap_mem (JRm.row_fin i).1 (JRm.row_fin i).2 hj0 hj

lemma row_gap (s : Sg JRp JRm) (j : ℤ) : Rg.row ((Rg.next ^ j) (pOf JRp JRm s)) = rowOf JRp JRm s := by
  rw [RowGraph.row_zpow', row_pOf]

end Seg

section Build

variable (Fr : CoverFrame Rg G) {Pm Qm : Rg.X} (hRP : Rg.RewiringPoints Pm Qm)
  (JRp : Rg.JRows (Rg.next Pm) (Rg.next Qm)) (JRm : Rg.JRows Pm Qm)

lemma JOf_U {s : Sg JRp JRm} {g : Rg.X} (h : g ∈ JOf JRp JRm s) :
    g ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm) ∨ g ∈ Rg.Jset Pm Qm := by
  rcases s with i | i
  · exact Or.inl h
  · exact Or.inr h

include hRP in
 
lemma U_disj {w : ℤ × ℤ} (hw : w ≠ 0) {g : Rg.X}
    (hg : g ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm) ∨ g ∈ Rg.Jset Pm Qm)
    (hg' : Rg.add g w ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm) ∨ Rg.add g w ∈ Rg.Jset Pm Qm) : False :=
  hRP.2.2.2.2.2.2.1 w hw g hg hg'

include hRP in
 
lemma edge_inj (s s' : Sg JRp JRm) (j j' : ℕ) (hj : j < lenOf JRp JRm s)
    (hj' : j' < lenOf JRp JRm s')
    (h : (Fr.permA ^ j) (Fr.proj (pOf JRp JRm s)) = (Fr.permA ^ j') (Fr.proj (pOf JRp JRm s'))) :
    s = s' ∧ j = j' := by
  rw [Fr.permA_pow_proj, Fr.permA_pow_proj] at h
  have hg := gap_in JRp JRm s (j := j) (by positivity) (by exact_mod_cast hj)
  have hg' := gap_in JRp JRm s' (j := j') (by positivity) (by exact_mod_cast hj')
  obtain ⟨w, hw⟩ := Fr.proj_eq _ _ h
  by_cases hw0 : w = 0
  · rw [hw0, Rg.action_zero] at hw
    have hrow := congrArg Rg.row hw
    rw [row_gap, row_gap] at hrow
    rcases s with i | i <;> rcases s' with i' | i'
    · have hii : ((i' : ℕ) : ℤ) = (i : ℕ) := by simp only [rowOf] at hrow; omega
      obtain rfl : i' = i := Fin.ext (by exact_mod_cast hii)
      refine ⟨rfl, ?_⟩
      have := RowGraph.zpow_inj hw
      exact_mod_cast this.symm
    · exact (RowGraph.Jset_pm_disj hRP hg (hw ▸ hg')).elim
    · exact (RowGraph.Jset_pm_disj hRP (hw ▸ hg') hg).elim
    · have hii : ((i' : ℕ) : ℤ) = (i : ℕ) := by simp only [rowOf] at hrow; omega
      obtain rfl : i' = i := Fin.ext (by exact_mod_cast hii)
      refine ⟨rfl, ?_⟩
      have := RowGraph.zpow_inj hw
      exact_mod_cast this.symm
  · exact (U_disj hRP hw0 (JOf_U JRp JRm hg) (hw ▸ JOf_U JRp JRm hg')).elim

lemma send_proj (s : Sg JRp JRm) :
    (Fr.permA ^ lenOf JRp JRm s) (Fr.proj (pOf JRp JRm s)) = Fr.proj (qOf JRp JRm s) := by
  rw [Fr.permA_pow_proj, next_len]

 
def idxOf {gs ge : Rg.X} (JR : Rg.JRows gs ge) (r : ℤ) : Fin JR.h :=
  ⟨(r - JR.r₁).toNat % JR.h, Nat.mod_lt _ (by have := JR.hh; omega)⟩

lemma idxOf_eq {gs ge : Rg.X} (JR : Rg.JRows gs ge) {r : ℤ} (h1 : JR.r₁ ≤ r) (h2 : r < JR.r₁ + JR.h) :
    JR.r₁ + ((idxOf JR r : ℕ) : ℤ) = r := by
  unfold idxOf
  simp only
  rw [Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg (by omega)]
  ring

lemma idxOf_self {gs ge : Rg.X} (JR : Rg.JRows gs ge) (x : Fin JR.h) :
    idxOf JR (JR.r₁ + x) = x := by
  apply Fin.ext
  unfold idxOf
  simp only [add_sub_cancel_left, Int.toNat_natCast]
  exact Nat.mod_eq_of_lt x.isLt

end Build

 

section OneDisc

variable (Fr : CoverFrame Rg G) {gs ge : Rg.X} {JR : Rg.JRows gs ge} {a : Fin JR.h × Bool}
  {xv : Rg.X} (L : DLinks Fr JR a xv)

lemma inner_of_gap (JR : Rg.JRows gs ge) {r : ℤ} (h1 : JR.r₁ ≤ r)
    (h2 : r < JR.r₁ + JR.h) {j : ℤ} (hj0 : 0 < j) (hj : j < Rg.dist (JR.p r) (JR.q r)) :
    JR.Inner ((Rg.next ^ j) (JR.p r)) := by
  have hp := JR.hp r h1 h2
  have hq := JR.hq r h1 h2
  have hrow : Rg.row ((Rg.next ^ j) (JR.p r)) = r := by rw [RowGraph.row_zpow', hp]
  have e1 := RowGraph.dist_zpow (JR.p r) j
  have e2 := RowGraph.dist_add (g := JR.p r) (h := (Rg.next ^ j) (JR.p r)) (h' := JR.q r)
    (hp.trans hrow.symm) (hrow.trans hq.symm)
  unfold RowGraph.JRows.Inner
  rw [hrow]
  exact ⟨h1, h2, by omega, by omega⟩

 
lemma stne (hnw : ∀ r, JR.r₁ ≤ r → r < JR.r₁ + JR.h → Fr.proj (JR.p r) ≠ Fr.proj (JR.q r))
    (c : L.ι) : Fr.proj (L.st c) ≠ Fr.proj (L.en c) := by
  obtain ⟨i, i', hce, hii⟩ := L.ends c
  have hf := JR.row_fin i
  have hf' := JR.row_fin i'
  have key : Fr.proj (JR.p (JR.r₁ + i)) ≠ Fr.proj (JR.q (JR.r₁ + i')) := by
    rcases hii with rfl | hii
    · exact hnw _ hf.1 hf.2
    · intro h
      have hd := Fr.gc_dvd_row_of_proj h
      rw [JR.hp _ hf.1 hf.2, JR.hq _ hf'.1 hf'.2] at hd
      have e : JR.r₁ + ((i' : ℕ) : ℤ) - (JR.r₁ + ((i : ℕ) : ℤ)) = -1 := by omega
      rw [e] at hd
      have h1 : (Rg.k : ℤ) ∣ 1 := dvd_neg.1 hd
      have := Int.eq_one_of_dvd_one (by positivity) h1
      have := Rg.hk2
      omega
  rcases hce with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact key
  · rw [h1, h2]; exact fun h => key h.symm

 
lemma inj (hnw : ∀ r, JR.r₁ ≤ r → r < JR.r₁ + JR.h → Fr.proj (JR.p r) ≠ Fr.proj (JR.q r))
    (hPS : ∀ z u, JR.Inner z → JR.Seg u → Fr.proj u = Fr.proj z → u = z) (c : L.ι)
    {x y : Rg.X} (hx : x ∈ L.path c) (hy : y ∈ L.path c) (h : Fr.proj x = Fr.proj y) : x = y := by
  by_cases hxe : x = L.st c ∨ x = L.en c
  · by_cases hye : y = L.st c ∨ y = L.en c
    · rcases hxe with rfl | rfl <;> rcases hye with rfl | rfl
      · rfl
      · exact absurd h (stne Fr L hnw c)
      · exact absurd h.symm (stne Fr L hnw c)
      · rfl
    · push Not at hye
      exact hPS y x (L.inner c y hy hye.1 hye.2) (L.seg c x hx) h
  · push Not at hxe
    exact (hPS x y (L.inner c x hx hxe.1 hxe.2) (L.seg c y hy) h.symm).symm

lemma hdp (hnw : ∀ r, JR.r₁ ≤ r → r < JR.r₁ + JR.h → Fr.proj (JR.p r) ≠ Fr.proj (JR.q r))
    (hPS : ∀ z u, JR.Inner z → JR.Seg u → Fr.proj u = Fr.proj z → u = z) (c : L.ι) :
    ((L.path c).map Fr.proj).IsChain G.Adj ∧ ((L.path c).map Fr.proj).Nodup ∧
      ((L.path c).map Fr.proj).head? = some (Fr.proj (L.st c)) ∧
      ((L.path c).map Fr.proj).getLast? = some (Fr.proj (L.en c)) ∧
      Fr.proj (L.st c) ≠ Fr.proj (L.en c) := by
  refine ⟨?_, ?_, ?_, ?_, stne Fr L hnw c⟩
  · exact (List.isChain_map Fr.proj).2 ((L.chain c).imp fun a b h => Fr.proj_adj a b h)
  · exact List.Nodup.map_on (fun x hx y hy h => inj Fr L hnw hPS c hx hy h) (L.nodup c)
  · rw [List.head?_map, L.head c]; rfl
  · rw [List.getLast?_map, L.last c]; rfl

 
lemma int_of {c : L.ι} {v : V0} (hv : v ∈ (L.path c).map Fr.proj) (h1 : v ≠ Fr.proj (L.st c))
    (h2 : v ≠ Fr.proj (L.en c)) :
    ∃ r j, JR.r₁ ≤ r ∧ r < JR.r₁ + JR.h ∧ 0 < j ∧ j < Rg.dist (JR.p r) (JR.q r) ∧
      Fr.proj ((Rg.next ^ j) (JR.p r)) = v := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
  have hin := L.inner c u hu (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e]))
  obtain ⟨j, hj0, hj, hju⟩ := JR.inner_eq hin
  exact ⟨_, j, hin.1, hin.2.1, hj0, hj, by rw [hju]⟩

end OneDisc

 

section Glue

variable {Pm Qm : Rg.X} (JRp : Rg.JRows (Rg.next Pm) (Rg.next Qm)) (JRm : Rg.JRows Pm Qm)

 
def fP (aM : Fin JRm.h × Bool) : Option (Fin JRp.h × Bool) → Sg JRp JRm × Bool
  | some x => (.inl x.1, x.2)
  | none => (.inr aM.1, aM.2)

 
def fM (aP : Fin JRp.h × Bool) : Option (Fin JRm.h × Bool) → Sg JRp JRm × Bool
  | some x => (.inr x.1, x.2)
  | none => (.inl aP.1, aP.2)

lemma fP_inj (aM : Fin JRm.h × Bool) {o₁ o₂ : Option (Fin JRp.h × Bool)}
    (h : fP JRp JRm aM o₁ = fP JRp JRm aM o₂) : o₁ = o₂ := by
  rcases o₁ with _ | ⟨i₁, b₁⟩ <;> rcases o₂ with _ | ⟨i₂, b₂⟩ <;> simp_all [fP]

lemma fM_inj (aP : Fin JRp.h × Bool) {o₁ o₂ : Option (Fin JRm.h × Bool)}
    (h : fM JRp JRm aP o₁ = fM JRp JRm aP o₂) : o₁ = o₂ := by
  rcases o₁ with _ | ⟨i₁, b₁⟩ <;> rcases o₂ with _ | ⟨i₂, b₂⟩ <;> simp_all [fM]

lemma fP_fM (aP : Fin JRp.h × Bool) (aM : Fin JRm.h × Bool) {o₁ : Option (Fin JRp.h × Bool)}
    {o₂ : Option (Fin JRm.h × Bool)} (h : fP JRp JRm aM o₁ = fM JRp JRm aP o₂) :
    o₁ = some aP ∨ o₂ = some aM := by
  rcases o₁ with _ | ⟨i₁, b₁⟩ <;> rcases o₂ with _ | ⟨i₂, b₂⟩
  · simp [fP, fM] at h
  · right
    simp only [fP, fM, Prod.mk.injEq, Sum.inr.injEq] at h
    exact congrArg some (Prod.ext h.1.symm h.2.symm)
  · left
    simp only [fP, fM, Prod.mk.injEq, Sum.inl.injEq] at h
    exact congrArg some (Prod.ext h.1 h.2)
  · simp [fP, fM] at h

variable (Fr : CoverFrame Rg G) (hRP : Rg.RewiringPoints Pm Qm)
  (hrp : JRp.r₁ ≤ Rg.row Pm ∧ Rg.row Qm < JRp.r₁ + JRp.h)
  (hrm : JRm.r₁ ≤ Rg.row Pm ∧ Rg.row Qm < JRm.r₁ + JRm.h)
  {aP : Fin JRp.h × Bool} {aM : Fin JRm.h × Bool} {xvP xvM : Rg.X}
  (Lp : DLinks Fr JRp aP xvP) (Lm : DLinks Fr JRm aM xvM)

include hRP in
 
lemma exists_cong {gs ge : Rg.X} (JR : Rg.JRows gs ge)
    (hr : JR.r₁ ≤ Rg.row Pm ∧ Rg.row Qm < JR.r₁ + JR.h) (r : ℤ) :
    ∃ g ∈ Rg.Jset gs ge, (Rg.k : ℤ) ∣ Rg.row g - r := by
  have hQ := hRP.1
  have hk : (0 : ℤ) < Rg.k := by have := Rg.hk2; omega
  set e := (r - Rg.row Pm) % (Rg.k : ℤ) with he
  have he0 : 0 ≤ e := Int.emod_nonneg _ (by omega)
  have hek : e < Rg.k := Int.emod_lt_of_pos _ hk
  have h1 : JR.r₁ ≤ Rg.row Pm + e := by omega
  have h2 : Rg.row Pm + e < JR.r₁ + JR.h := by omega
  refine ⟨JR.p (Rg.row Pm + e), JR.p_mem h1 h2, ?_⟩
  rw [JR.hp _ h1 h2]
  refine ⟨-((r - Rg.row Pm) / Rg.k), ?_⟩
  have := Int.emod_add_mul_ediv (r - Rg.row Pm) (Rg.k : ℤ)
  rw [← he] at this
  linarith

include hRP hrm in
lemma nowrapP {r : ℤ} (h1 : JRp.r₁ ≤ r) (h2 : r < JRp.r₁ + JRp.h) :
    Fr.proj (JRp.p r) ≠ Fr.proj (JRp.q r) := by
  obtain ⟨g', hg', hdvd⟩ := exists_cong hRP JRm hrm r
  exact Fr.no_wrap JRp h1 h2 hg' hdvd (fun w hw g hg hg2 => U_disj hRP hw (Or.inl hg) (Or.inr hg2))
    (fun g hg hg2 => RowGraph.Jset_pm_disj hRP hg hg2)

include hRP hrp in
lemma nowrapM {r : ℤ} (h1 : JRm.r₁ ≤ r) (h2 : r < JRm.r₁ + JRm.h) :
    Fr.proj (JRm.p r) ≠ Fr.proj (JRm.q r) := by
  obtain ⟨g', hg', hdvd⟩ := exists_cong hRP JRp hrp r
  exact Fr.no_wrap JRm h1 h2 hg' hdvd (fun w hw g hg hg2 => U_disj hRP hw (Or.inr hg) (Or.inl hg2))
    (fun g hg hg2 => RowGraph.Jset_pm_disj hRP hg2 hg)

 
def dpOf : Lp.ι ⊕ Lm.ι → List V0
  | .inl c => (Lp.path c).map Fr.proj
  | .inr c => (Lm.path c).map Fr.proj

def dstOf : Lp.ι ⊕ Lm.ι → V0
  | .inl c => Fr.proj (Lp.st c)
  | .inr c => Fr.proj (Lm.st c)

def denOf : Lp.ι ⊕ Lm.ι → V0
  | .inl c => Fr.proj (Lp.en c)
  | .inr c => Fr.proj (Lm.en c)

include hRP hrp hrm in
lemma hdpG (c : Lp.ι ⊕ Lm.ι) :
    (dpOf JRp JRm Fr Lp Lm c).IsChain G.Adj ∧ (dpOf JRp JRm Fr Lp Lm c).Nodup ∧
      (dpOf JRp JRm Fr Lp Lm c).head? = some (dstOf JRp JRm Fr Lp Lm c) ∧
      (dpOf JRp JRm Fr Lp Lm c).getLast? = some (denOf JRp JRm Fr Lp Lm c) ∧
      dstOf JRp JRm Fr Lp Lm c ≠ denOf JRp JRm Fr Lp Lm c := by
  rcases c with c | c
  · exact hdp Fr Lp (fun r h1 h2 => nowrapP JRp JRm Fr hRP hrm h1 h2)
      (fun z u hz hu h => (RowGraph.proj_inner_seg Fr hRP JRp JRm (z := z) (u := u)).1
        (Or.inl hz) (Or.inl hu) h) c
  · exact hdp Fr Lm (fun r h1 h2 => nowrapM JRp JRm Fr hRP hrp h1 h2)
      (fun z u hz hu h => (RowGraph.proj_inner_seg Fr hRP JRp JRm (z := z) (u := u)).1
        (Or.inr hz) (Or.inr hu) h) c

lemma hintG (c : Lp.ι ⊕ Lm.ι) (v : V0) (hv : v ∈ dpOf JRp JRm Fr Lp Lm c)
    (h1 : v ≠ dstOf JRp JRm Fr Lp Lm c) (h2 : v ≠ denOf JRp JRm Fr Lp Lm c) :
    ∃ s j, 0 < j ∧ j < lenOf JRp JRm s ∧ (Fr.permA ^ j) (Fr.proj (pOf JRp JRm s)) = v := by
  rcases c with c | c
  · obtain ⟨r, j, hr1, hr2, hj0, hj, hjv⟩ := int_of Fr Lp hv h1 h2
    have he := idxOf_eq JRp hr1 hr2
    refine ⟨.inl (idxOf JRp r), j.toNat, by omega, ?_, ?_⟩
    · have := lenOf_eq JRp JRm (.inl (idxOf JRp r))
      simp only [pOf, qOf, he] at this
      omega
    · rw [Fr.permA_pow_proj, Int.toNat_of_nonneg hj0.le]
      simp only [pOf, he]
      exact hjv
  · obtain ⟨r, j, hr1, hr2, hj0, hj, hjv⟩ := int_of Fr Lm hv h1 h2
    have he := idxOf_eq JRm hr1 hr2
    refine ⟨.inr (idxOf JRm r), j.toNat, by omega, ?_, ?_⟩
    · have := lenOf_eq JRp JRm (.inr (idxOf JRm r))
      simp only [pOf, qOf, he] at this
      omega
    · rw [Fr.permA_pow_proj, Int.toNat_of_nonneg hj0.le]
      simp only [pOf, he]
      exact hjv

include hRP in
lemma hexclG (c c' : Lp.ι ⊕ Lm.ι) (v : V0) (hcc : c ≠ c') (hv : v ∈ dpOf JRp JRm Fr Lp Lm c)
    (hv' : v ∈ dpOf JRp JRm Fr Lp Lm c') :
    v = dstOf JRp JRm Fr Lp Lm c ∨ v = denOf JRp JRm Fr Lp Lm c := by
  have PS := fun z u => RowGraph.proj_inner_seg Fr hRP JRp JRm (z := z) (u := u)
  rcases c with c | c <;> rcases c' with c' | c' <;>
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv <;> obtain ⟨u', hu', hu'u⟩ := List.mem_map.1 hv'
  · by_cases hue : u = Lp.st c ∨ u = Lp.en c
    · rcases hue with h | h
      · exact Or.inl (by simp only [dstOf, h])
      · exact Or.inr (by simp only [denOf, h])
    push Not at hue
    have hin := Lp.inner c u hu hue.1 hue.2
    have e := (PS u u').1 (Or.inl hin) (Or.inl (Lp.seg c' u' hu')) hu'u
    subst e
    rcases Lp.disj c c' u' (fun h => hcc (congrArg Sum.inl h)) hu hu' with h | h
    · exact Or.inl (by simp only [dstOf, h])
    · exact Or.inr (by simp only [denOf, h])
  · by_cases hue : u = Lp.st c ∨ u = Lp.en c
    · rcases hue with h | h
      · exact Or.inl (by simp only [dstOf, h])
      · exact Or.inr (by simp only [denOf, h])
    push Not at hue
    have hin := Lp.inner c u hu hue.1 hue.2
    exact ((PS u u').2.1 hin (Lm.seg c' u' hu') hu'u).elim
  · by_cases hue : u = Lm.st c ∨ u = Lm.en c
    · rcases hue with h | h
      · exact Or.inl (by simp only [dstOf, h])
      · exact Or.inr (by simp only [denOf, h])
    push Not at hue
    have hin := Lm.inner c u hu hue.1 hue.2
    exact ((PS u u').2.2 hin (Lp.seg c' u' hu') hu'u).elim
  · by_cases hue : u = Lm.st c ∨ u = Lm.en c
    · rcases hue with h | h
      · exact Or.inl (by simp only [dstOf, h])
      · exact Or.inr (by simp only [denOf, h])
    push Not at hue
    have hin := Lm.inner c u hu hue.1 hue.2
    have e := (PS u u').1 (Or.inr hin) (Or.inr (Lm.seg c' u' hu')) hu'u
    subst e
    rcases Lm.disj c c' u' (fun h => hcc (congrArg Sum.inr h)) hu hu' with h | h
    · exact Or.inl (by simp only [dstOf, h])
    · exact Or.inr (by simp only [denOf, h])

lemma hcovG (s : Sg JRp JRm) (j : ℕ) (hj0 : 0 < j) (hj : j < lenOf JRp JRm s) :
    ∃ c, (Fr.permA ^ j) (Fr.proj (pOf JRp JRm s)) ∈ dpOf JRp JRm Fr Lp Lm c := by
  have hl := lenOf_eq JRp JRm s
  rw [Fr.permA_pow_proj]
  rcases s with i | i
  · have hf := JRp.row_fin i
    have hin := (GNW.Five.GlueCover.inner_of_gap JRp) hf.1 hf.2 (j := j) (by exact_mod_cast hj0)
      (by simp only [pOf, qOf] at hl; omega)
    obtain ⟨c, hc⟩ := Lp.cover _ hin
    exact ⟨.inl c, List.mem_map.2 ⟨_, hc, rfl⟩⟩
  · have hf := JRm.row_fin i
    have hin := (GNW.Five.GlueCover.inner_of_gap JRm) hf.1 hf.2 (j := j) (by exact_mod_cast hj0)
      (by simp only [pOf, qOf] at hl; omega)
    obtain ⟨c, hc⟩ := Lm.cover _ hin
    exact ⟨.inr c, List.mem_map.2 ⟨_, hc, rfl⟩⟩

 
def fB : (Lp.ι ⊕ Lm.ι) × Bool → Sg JRp JRm × Bool
  | (.inl c, b) => fP JRp JRm aM (Lp.slot (c, b))
  | (.inr c, b) => fM JRp JRm aP (Lm.slot (c, b))

lemma fB_bij : Function.Bijective (fB JRp JRm Fr Lp Lm) := by
  constructor
  · rintro ⟨c₁ | c₁, b₁⟩ ⟨c₂ | c₂, b₂⟩ h <;> simp only [fB] at h
    · have := Lp.slot_inj (fP_inj JRp JRm aM h)
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2]
    · exfalso
      rcases fP_fM JRp JRm aP aM h with h' | h'
      · exact (Lp.slot_range _).1 ⟨_, h'⟩ rfl
      · exact (Lm.slot_range _).1 ⟨_, h'⟩ rfl
    · exfalso
      rcases fP_fM JRp JRm aP aM h.symm with h' | h'
      · exact (Lp.slot_range _).1 ⟨_, h'⟩ rfl
      · exact (Lm.slot_range _).1 ⟨_, h'⟩ rfl
    · have := Lm.slot_inj (fM_inj JRp JRm aP h)
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2]
  · rintro ⟨i | i, b⟩
    · by_cases hab : (i, b) = aP
      · obtain ⟨cb, hcb⟩ := (Lm.slot_range none).2 (by simp)
        refine ⟨(.inr cb.1, cb.2), ?_⟩
        simp only [fB, Prod.mk.eta, hcb, fM]
        rw [← hab]
      · obtain ⟨cb, hcb⟩ := (Lp.slot_range (some (i, b))).2 (by simpa using hab)
        refine ⟨(.inl cb.1, cb.2), ?_⟩
        simp only [fB, Prod.mk.eta, hcb, fP]
    · by_cases hab : (i, b) = aM
      · obtain ⟨cb, hcb⟩ := (Lp.slot_range none).2 (by simp)
        refine ⟨(.inl cb.1, cb.2), ?_⟩
        simp only [fB, Prod.mk.eta, hcb, fP]
        rw [← hab]
      · obtain ⟨cb, hcb⟩ := (Lm.slot_range (some (i, b))).2 (by simpa using hab)
        refine ⟨(.inr cb.1, cb.2), ?_⟩
        simp only [fB, Prod.mk.eta, hcb, fM]

lemma G_vert (s : Sg JRp JRm) (b : Bool) :
    (if b then (Fr.permA ^ lenOf JRp JRm s) (Fr.proj (pOf JRp JRm s)) else Fr.proj (pOf JRp JRm s)) =
      Fr.proj (if b then qOf JRp JRm s else pOf JRp JRm s) := by
  cases b
  · simp
  · simp only [if_true]; exact send_proj Fr JRp JRm s

lemma slotP_eq (hxP : slotV JRm xvM (some aM) = xvP) (o : Option (Fin JRp.h × Bool)) :
    Fr.proj (slotV JRp xvP o) = Fr.proj (if (fP JRp JRm aM o).2 then qOf JRp JRm (fP JRp JRm aM o).1
      else pOf JRp JRm (fP JRp JRm aM o).1) := by
  rcases o with _ | ⟨i, b'⟩
  · simp only [fP]
    rw [← hxP]
    rcases aM with ⟨i, b'⟩
    cases b' <;> rfl
  · simp only [fP]
    cases b' <;> rfl

lemma slotM_eq (hxM : slotV JRp xvP (some aP) = xvM) (o : Option (Fin JRm.h × Bool)) :
    Fr.proj (slotV JRm xvM o) = Fr.proj (if (fM JRp JRm aP o).2 then qOf JRp JRm (fM JRp JRm aP o).1
      else pOf JRp JRm (fM JRp JRm aP o).1) := by
  rcases o with _ | ⟨i, b'⟩
  · simp only [fM]
    rw [← hxM]
    rcases aP with ⟨i, b'⟩
    cases b' <;> rfl
  · simp only [fM]
    cases b' <;> rfl

lemma hcompG (hxP : slotV JRm xvM (some aM) = xvP) (hxM : slotV JRp xvP (some aP) = xvM)
    (cb : (Lp.ι ⊕ Lm.ι) × Bool) :
    (if cb.2 then denOf JRp JRm Fr Lp Lm cb.1 else dstOf JRp JRm Fr Lp Lm cb.1) =
      (if (fB JRp JRm Fr Lp Lm cb).2 then
        (Fr.permA ^ lenOf JRp JRm (fB JRp JRm Fr Lp Lm cb).1)
          (Fr.proj (pOf JRp JRm (fB JRp JRm Fr Lp Lm cb).1))
      else Fr.proj (pOf JRp JRm (fB JRp JRm Fr Lp Lm cb).1)) := by
  rw [G_vert]
  obtain ⟨c | c, b⟩ := cb
  · have hL : (if b then denOf JRp JRm Fr Lp Lm (.inl c) else dstOf JRp JRm Fr Lp Lm (.inl c)) =
        Fr.proj (slotV JRp xvP (Lp.slot (c, b))) := by
      rw [← Lp.slot_vert (c, b)]; cases b <;> rfl
    dsimp only
    rw [hL]
    exact slotP_eq JRp JRm Fr hxP _
  · have hL : (if b then denOf JRp JRm Fr Lp Lm (.inr c) else dstOf JRp JRm Fr Lp Lm (.inr c)) =
        Fr.proj (slotV JRm xvM (Lm.slot (c, b))) := by
      rw [← Lm.slot_vert (c, b)]; cases b <;> rfl
    dsimp only
    rw [hL]
    exact slotM_eq JRp JRm Fr hxM _

 

 
def DpOf (i : ℕ) : Sg JRp JRm := .inl (idxOf JRp (Rg.row Pm + i))

 
def DmOf (i : ℕ) : Sg JRp JRm := .inr (idxOf JRm (Rg.row Pm + i))

include hRP hrp in
lemma rangeP {i : ℕ} (hi : i ≤ Rg.k - 1) :
    JRp.r₁ ≤ Rg.row Pm + i ∧ Rg.row Pm + i < JRp.r₁ + JRp.h := by
  have := hRP.1; have := Rg.hk2; constructor <;> omega

include hRP hrm in
lemma rangeM {i : ℕ} (hi : i ≤ Rg.k - 1) :
    JRm.r₁ ≤ Rg.row Pm + i ∧ Rg.row Pm + i < JRm.r₁ + JRm.h := by
  have := hRP.1; have := Rg.hk2; constructor <;> omega

include hRP hrp in
lemma pOf_Dp {i : ℕ} (hi : i ≤ Rg.k - 1) : pOf JRp JRm (DpOf JRp JRm i) = JRp.p (Rg.row Pm + i) := by
  have h := rangeP JRp hRP hrp hi
  show JRp.p (JRp.r₁ + _) = _
  rw [idxOf_eq JRp h.1 h.2]

include hRP hrp in
lemma qOf_Dp {i : ℕ} (hi : i ≤ Rg.k - 1) : qOf JRp JRm (DpOf JRp JRm i) = JRp.q (Rg.row Pm + i) := by
  have h := rangeP JRp hRP hrp hi
  show JRp.q (JRp.r₁ + _) = _
  rw [idxOf_eq JRp h.1 h.2]

include hRP hrm in
lemma pOf_Dm {i : ℕ} (hi : i ≤ Rg.k - 1) : pOf JRp JRm (DmOf JRp JRm i) = JRm.p (Rg.row Pm + i) := by
  have h := rangeM JRm hRP hrm hi
  show JRm.p (JRm.r₁ + _) = _
  rw [idxOf_eq JRm h.1 h.2]

include hRP hrm in
lemma qOf_Dm {i : ℕ} (hi : i ≤ Rg.k - 1) : qOf JRp JRm (DmOf JRp JRm i) = JRm.q (Rg.row Pm + i) := by
  have h := rangeM JRm hRP hrm hi
  show JRm.q (JRm.r₁ + _) = _
  rw [idxOf_eq JRm h.1 h.2]

include hRP hrp hrm in
lemma horbG (i : ℕ) (hi : i ≤ Rg.k - 1) :
    ∃ n : ℕ, (Fr.permA ^ n) (Fr.proj (pOf JRp JRm (DpOf JRp JRm i))) =
      Fr.proj (pOf JRp JRm (DmOf JRp JRm i)) := by
  rw [pOf_Dp JRp JRm hRP hrp hi, pOf_Dm JRp JRm hRP hrm hi]
  have h1 := rangeP JRp hRP hrp hi
  have h2 := rangeM JRm hRP hrm hi
  exact Fr.orbit_of_row (by rw [JRp.hp _ h1.1 h1.2, JRm.hp _ h2.1 h2.2])

 
lemma eq_of_dvd_lt {i i' : ℕ} (hi : i ≤ Rg.k - 1) (hi' : i' ≤ Rg.k - 1)
    (h : (Rg.k : ℤ) ∣ (Rg.row Pm + i') - (Rg.row Pm + i)) : i = i' := by
  have h' : (Rg.k : ℤ) ∣ ((i' : ℤ) - i) := by
    have e : (Rg.row Pm + (i' : ℤ)) - (Rg.row Pm + i) = (i' : ℤ) - i := by ring
    rwa [e] at h
  have := Rg.hk2
  have habs : |((i' : ℤ) - i)| < Rg.k := by
    rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd h' habs
  omega

include hRP hrp hrm in
lemma hsepG (i : ℕ) (hi : i ≤ Rg.k - 1) (i' : ℕ) (hi' : i' ≤ Rg.k - 1) (hne : i ≠ i') (n : ℕ) :
    (Fr.permA ^ n) (Fr.proj (pOf JRp JRm (DpOf JRp JRm i))) ≠ Fr.proj (pOf JRp JRm (DpOf JRp JRm i')) ∧
    (Fr.permA ^ n) (Fr.proj (pOf JRp JRm (DpOf JRp JRm i))) ≠
      Fr.proj (pOf JRp JRm (DmOf JRp JRm i')) := by
  have h1 := rangeP JRp hRP hrp hi
  have h1' := rangeP JRp hRP hrp hi'
  have h2' := rangeM JRm hRP hrm hi'
  rw [Fr.permA_pow_proj, pOf_Dp JRp JRm hRP hrp hi, pOf_Dp JRp JRm hRP hrp hi',
    pOf_Dm JRp JRm hRP hrm hi']
  constructor
  · intro h
    have hd := Fr.gc_dvd_row_of_proj h
    rw [RowGraph.row_zpow', JRp.hp _ h1.1 h1.2, JRp.hp _ h1'.1 h1'.2] at hd
    exact hne (eq_of_dvd_lt hi hi' hd)
  · intro h
    have hd := Fr.gc_dvd_row_of_proj h
    rw [RowGraph.row_zpow', JRp.hp _ h1.1 h1.2, JRm.hp _ h2'.1 h2'.2] at hd
    exact hne (eq_of_dvd_lt hi hi' hd)

include hRP hrp in
lemma hallG (v : V0) : ∃ i ≤ Rg.k - 1, ∃ n : ℕ,
    (Fr.permA ^ n) v = Fr.proj (pOf JRp JRm (DpOf JRp JRm i)) := by
  set z := Fr.lift v
  have hk : (0 : ℤ) < Rg.k := by have := Rg.hk2; omega
  set e := (Rg.row z - Rg.row Pm) % (Rg.k : ℤ) with he
  have he0 : 0 ≤ e := Int.emod_nonneg _ (by omega)
  have hek : e < Rg.k := Int.emod_lt_of_pos _ hk
  have hi : e.toNat ≤ Rg.k - 1 := by omega
  obtain ⟨w, hw⟩ := Fr.exists_shift_row z (r := Rg.row Pm + e) (by
    refine ⟨-((Rg.row z - Rg.row Pm) / Rg.k), ?_⟩
    have := Int.emod_add_mul_ediv (Rg.row z - Rg.row Pm) (Rg.k : ℤ)
    rw [← he] at this
    linarith)
  have h1 := rangeP JRp hRP hrp hi
  have hrow : Rg.row (Rg.add z w) = Rg.row (JRp.p (Rg.row Pm + (e.toNat : ℕ))) := by
    rw [hw, JRp.hp _ h1.1 h1.2, Int.toNat_of_nonneg he0]
  obtain ⟨n, hn⟩ := Fr.orbit_of_row hrow
  refine ⟨e.toNat, hi, n, ?_⟩
  rw [pOf_Dp JRp JRm hRP hrp hi, ← hn, Fr.proj_add, Fr.proj_lift]

lemma ends_of_cends {c : Lp.ι} {a b : Rg.X} (h : CEnds Lp.st Lp.en c a b) :
    EndsAt (dstOf JRp JRm Fr Lp Lm) (denOf JRp JRm Fr Lp Lm) (.inl c) (Fr.proj a) (Fr.proj b) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by simp only [dstOf, h1], by simp only [denOf, h2]⟩
  · exact Or.inr ⟨by simp only [dstOf, h1], by simp only [denOf, h2]⟩

lemma ends_of_cendsM {c : Lm.ι} {a b : Rg.X} (h : CEnds Lm.st Lm.en c a b) :
    EndsAt (dstOf JRp JRm Fr Lp Lm) (denOf JRp JRm Fr Lp Lm) (.inr c) (Fr.proj a) (Fr.proj b) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by simp only [dstOf, h1], by simp only [denOf, h2]⟩
  · exact Or.inr ⟨by simp only [dstOf, h1], by simp only [denOf, h2]⟩

include hRP hrp hrm in
 



theorem isHamiltonian_of_links (hV : 2 < Fintype.card V0)
    (hxP : slotV JRm xvM (some aM) = xvP) (hxM : slotV JRp xvP (some aP) = xvM)
    (hplusP : ∀ i < Rg.k - 1, ∃ c, CEnds Lp.st Lp.en c (JRp.p (Rg.row Pm + i + 1))
      (JRp.q (Rg.row Pm + i)))
    (hminusM : ∀ i < Rg.k - 1, ∃ c, CEnds Lm.st Lm.en c (JRm.p (Rg.row Pm + i + 1))
      (JRm.q (Rg.row Pm + i)))
    (hzeroM : ∃ c, CEnds Lm.st Lm.en c (JRm.p (Rg.row Pm)) (JRm.q (Rg.row Pm)))
    (hstrP : ∀ r, JRp.r₁ ≤ r → r < JRp.r₁ + JRp.h → (r < Rg.row Pm ∨ Rg.row Qm < r) →
      ∃ c, CEnds Lp.st Lp.en c (JRp.p r) (JRp.q r))
    (hstrM : ∀ r, JRm.r₁ ≤ r → r < JRm.r₁ + JRm.h → (r < Rg.row Pm ∨ Rg.row Qm < r) →
      ∃ c, CEnds Lm.st Lm.en c (JRm.p r) (JRm.q r)) :
    G.IsHamiltonian := by
  have hQ := hRP.1
  have hcast : ∀ i : ℕ, Rg.row Pm + ((i + 1 : ℕ) : ℤ) = Rg.row Pm + i + 1 := fun i => by
    push_cast; ring
  let D : GlueData G :=
    { A := Fr.permA
      hA := Fr.permA_adj
      σ := Sg JRp JRm
      sst := fun s => Fr.proj (pOf JRp JRm s)
      slen := lenOf JRp JRm
      slen_pos := lenOf_pos JRp JRm
      edge_inj := edge_inj Fr hRP JRp JRm
      π := Lp.ι ⊕ Lm.ι
      dp := dpOf JRp JRm Fr Lp Lm
      dst := dstOf JRp JRm Fr Lp Lm
      den := denOf JRp JRm Fr Lp Lm
      hdp := hdpG JRp JRm Fr hRP hrp hrm Lp Lm
      hint := hintG JRp JRm Fr Lp Lm
      hexcl := fun c c' v h => hexclG JRp JRm Fr hRP Lp Lm c c' v h
      hcov := hcovG JRp JRm Fr Lp Lm
      hcount := hcount_of_bij Fr.permA _ _ _ _ (fun c => (hdpG JRp JRm Fr hRP hrp hrm Lp Lm c).2.2.2.2)
        (fB JRp JRm Fr Lp Lm) (fB_bij JRp JRm Fr Lp Lm) (hcompG JRp JRm Fr Lp Lm hxP hxM)
      m := Rg.k - 1
      Dp := DpOf JRp JRm
      Dm := DmOf JRp JRm
      hDne := fun _ _ => Sum.inl_ne_inr
      horb := horbG JRp JRm Fr hRP hrp hrm
      hsep := hsepG JRp JRm Fr hRP hrp hrm
      hall := hallG JRp JRm Fr hRP hrp
      hplus := fun i hi => by
        obtain ⟨c, hc⟩ := hplusP i hi
        refine ⟨.inl c, ?_⟩
        show EndsAt _ _ _ (Fr.proj (pOf JRp JRm (DpOf JRp JRm (i + 1))))
          ((Fr.permA ^ lenOf JRp JRm (DpOf JRp JRm i)) (Fr.proj (pOf JRp JRm (DpOf JRp JRm i))))
        rw [send_proj, pOf_Dp JRp JRm hRP hrp (by omega), qOf_Dp JRp JRm hRP hrp (by omega), hcast]
        exact ends_of_cends JRp JRm Fr Lp Lm hc
      hminus := fun i hi => by
        obtain ⟨c, hc⟩ := hminusM i hi
        refine ⟨.inr c, ?_⟩
        show EndsAt _ _ _ (Fr.proj (pOf JRp JRm (DmOf JRp JRm (i + 1))))
          ((Fr.permA ^ lenOf JRp JRm (DmOf JRp JRm i)) (Fr.proj (pOf JRp JRm (DmOf JRp JRm i))))
        rw [send_proj, pOf_Dm JRp JRm hRP hrm (by omega), qOf_Dm JRp JRm hRP hrm (by omega), hcast]
        exact ends_of_cendsM JRp JRm Fr Lp Lm hc
      hzero := by
        obtain ⟨c, hc⟩ := hzeroM
        refine ⟨.inr c, ?_⟩
        show EndsAt _ _ _ (Fr.proj (pOf JRp JRm (DmOf JRp JRm 0)))
          ((Fr.permA ^ lenOf JRp JRm (DmOf JRp JRm 0)) (Fr.proj (pOf JRp JRm (DmOf JRp JRm 0))))
        rw [send_proj, pOf_Dm JRp JRm hRP hrm (by omega), qOf_Dm JRp JRm hRP hrm (by omega)]
        simpa using ends_of_cendsM JRp JRm Fr Lp Lm hc
      hextra := fun s hs => by
        show ∃ c, EndsAt _ _ c (Fr.proj (pOf JRp JRm s))
          ((Fr.permA ^ lenOf JRp JRm s) (Fr.proj (pOf JRp JRm s)))
        rw [send_proj]
        rcases s with x | x
        · have hf := JRp.row_fin x
          have hout : JRp.r₁ + (x : ℕ) < Rg.row Pm ∨ Rg.row Qm < JRp.r₁ + (x : ℕ) := by
            by_contra hin
            push Not at hin
            have hi : (JRp.r₁ + (x : ℕ) - Rg.row Pm).toNat ≤ Rg.k - 1 := by omega
            apply (hs _ hi).1
            show Sum.inl x = Sum.inl (idxOf JRp (Rg.row Pm + _))
            rw [Int.toNat_of_nonneg (by omega), add_sub_cancel, idxOf_self]
          obtain ⟨c, hc⟩ := hstrP _ hf.1 hf.2 hout
          exact ⟨.inl c, ends_of_cends JRp JRm Fr Lp Lm hc⟩
        · have hf := JRm.row_fin x
          have hout : JRm.r₁ + (x : ℕ) < Rg.row Pm ∨ Rg.row Qm < JRm.r₁ + (x : ℕ) := by
            by_contra hin
            push Not at hin
            have hi : (JRm.r₁ + (x : ℕ) - Rg.row Pm).toNat ≤ Rg.k - 1 := by omega
            apply (hs _ hi).2
            show Sum.inr x = Sum.inr (idxOf JRm (Rg.row Pm + _))
            rw [Int.toNat_of_nonneg (by omega), add_sub_cancel, idxOf_self]
          obtain ⟨c, hc⟩ := hstrM _ hf.1 hf.2 hout
          exact ⟨.inr c, ends_of_cendsM JRp JRm Fr Lp Lm hc⟩ }
  exact D.isHamiltonian hV

end Glue

end GlueCover

end GNW.Five
end Source_TorusFiveDiscGlueCover

section Source_TorusTightCurvePf
open Equiv Function

namespace GNW.CMap.TorusCoords.TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)

private lemma curvePf_det_smul (x y : ℤ × ℤ) (t : ℤ) : det x (t • y) = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private lemma curvePf_det_smul_left (x y : ℤ × ℤ) (t : ℤ) : det (t • x) y = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

 

theorem exists_curve_X_pf : ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = T.Y ∧
    ((n + 1 : ℕ) : ℤ) = det (τ.cls T.A) T.Y ∧
    (∀ i, ∃ o z, T.IsX o z ∧ S.vertex i = M.vert o) ∧
    (∀ o z, T.IsX o z → ∃ i, S.vertex i = M.vert o) := by
  
  have hX : ∀ v : ℤ, ∃ q : D × ℤ × ℤ, T.IsX q.1 q.2 ∧ T.lev q.1 q.2 = v :=
    fun v => (T.existsUnique_X v).exists
  choose q hqX hqL using hX
  
  have hper : ∀ s : ℤ, q (s + det (τ.cls T.A) T.Y) = ((q s).1, (q s).2 + T.Y) := by
    intro s
    refine (T.existsUnique_X (s + det (τ.cls T.A) T.Y)).unique ⟨hqX _, hqL _⟩ ⟨?_, ?_⟩
    · exact T.isX_shiftY.2 (hqX s)
    · show T.lev (q s).1 ((q s).2 + T.Y) = s + det (τ.cls T.A) T.Y
      rw [T.lev_shift, hqL s]
  
  choose c c' hcv hcH hc'v hc'H hface hcG using
    fun s : ℤ => T.exists_strip (hqX s) (hqL s) (hqX (s + 1)) (hqL (s + 1))
  
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le T.hN.le
  have hm1 : 1 ≤ m := by have := T.hN; omega
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hqN : q ((n : ℤ) + 1) = ((q 0).1, (q 0).2 + T.Y) := by
    have e : (n : ℤ) + 1 = 0 + det (τ.cls T.A) T.Y := by omega
    rw [e, hper 0]
  
  have hin : ∀ i : Fin (n + 1),
      M.vert (c' (((i - 1 : Fin (n + 1)) : ℕ) : ℤ)) = M.vert (q ((i : ℕ) : ℤ)).1 ∧
      T.H (c' (((i - 1 : Fin (n + 1)) : ℕ) : ℤ), (q ((i : ℕ) : ℤ)).2) = ((i : ℕ) : ℤ) := by
    intro i
    rw [Fin.coe_sub_one]
    split_ifs with h0
    · subst h0
      have h3 := hc'v (n : ℤ)
      have h4 := hc'H (n : ℤ)
      rw [hqN] at h3 h4
      dsimp only at h3 h4
      rw [T.H_shift] at h4
      simp only [Fin.val_zero, Nat.cast_zero]
      refine ⟨h3, ?_⟩
      omega
    · have hi : (i : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
      have e : (((i : ℕ) - 1 : ℕ) : ℤ) + 1 = ((i : ℕ) : ℤ) := by omega
      have h3 := hc'v (((i : ℕ) - 1 : ℕ) : ℤ)
      have h4 := hc'H (((i : ℕ) - 1 : ℕ) : ℤ)
      rw [e] at h3 h4
      exact ⟨h3, h4⟩
  
  have hterm : ∀ s : ℤ, T.G (M.σ (c' s)) - T.G (M.σ (c s)) = (q (s + 1)).2 - (q s).2 := by
    intro s
    have e := hcG s
    calc T.G (M.σ (c' s)) - T.G (M.σ (c s))
        = ((q s).2 - T.G (M.σ (c s))) - ((q s).2 - T.G (M.σ (c' s))) := by abel
      _ = ((q (s + 1)).2 - T.G (M.σ (c' s))) - ((q s).2 - T.G (M.σ (c' s))) := by rw [e]
      _ = (q (s + 1)).2 - (q s).2 := by abel
  have hsum : ∑ i : Fin (n + 1), ((q (((i : ℕ) : ℤ) + 1)).2 - (q ((i : ℕ) : ℤ)).2) =
      (q ((n : ℤ) + 1)).2 - (q 0).2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (q ((k : ℤ) + 1)).2 - (q (k : ℤ)).2) (n + 1)]
    have h2 := Finset.sum_range_sub (fun k : ℕ => (q (k : ℤ)).2) (n + 1)
    push_cast at h2
    exact h2
  
  let S : M.VFCurve n :=
    { inC := fun i => c' (((i - 1 : Fin (n + 1)) : ℕ) : ℤ)
      outC := fun i => c ((i : ℕ) : ℤ)
      same_vertex := fun i => (M.vert_eq_iff _ _).1 ((hin i).1.trans (hcv _).symm)
      ne := fun i h => by
        have h' : c' (((i - 1 : Fin (n + 1)) : ℕ) : ℤ) = c ((i : ℕ) : ℤ) := h
        have h1 := (hin i).2
        have h2 := hcH ((i : ℕ) : ℤ)
        rw [h'] at h1
        omega
      same_face := fun i => by
        show M.face (M.σ (c ((i : ℕ) : ℤ))) =
          M.face (M.σ (c' (((i + 1 - 1 : Fin (n + 1)) : ℕ) : ℤ)))
        rw [add_sub_cancel_right]
        exact hface _ }
  refine ⟨n, S, ?_, hm.symm, fun i => ⟨(q ((i : ℕ) : ℤ)).1, (q ((i : ℕ) : ℤ)).2,
    hqX _, (hin i).1⟩, ?_⟩
  swap
  · intro o z hx
    set N : ℤ := det (τ.cls T.A) T.Y with hNdef
    have hNpos : 0 < N := T.hN
    set v := T.lev o z with hv
    set r := v % N with hr
    set t := v / N with ht
    have hr0 : 0 ≤ r := Int.emod_nonneg _ hNpos.ne'
    have hrN : r < N := Int.emod_lt_of_pos _ hNpos
    have hvrt : v = r + N * t := (Int.emod_add_mul_ediv v N).symm
    have hqr : q r = (o, z + (-t) • T.Y) := by
      refine (T.existsUnique_X r).unique ⟨hqX r, hqL r⟩ ⟨?_, ?_⟩
      · obtain ⟨hoA, hlo, hhi⟩ := hx
        refine ⟨hoA, ?_, ?_⟩
        · show T.lo (o, z + (-t) • T.Y) ≤ 0
          rw [T.lo_shift, curvePf_det_smul_left, det_self, mul_zero, add_zero]; exact hlo
        · show 0 < T.hi (o, z + (-t) • T.Y)
          rw [T.hi_shift, curvePf_det_smul_left, det_self, mul_zero, add_zero]; exact hhi
      · show T.lev o (z + (-t) • T.Y) = r
        rw [T.lev_shift, curvePf_det_smul, ← hv, ← hNdef]
        linarith
    obtain ⟨rn, hrn⟩ := Int.eq_ofNat_of_zero_le hr0
    have hrn' : rn < n + 1 := by omega
    refine ⟨⟨rn, hrn'⟩, ?_⟩
    show M.vert (S.inC ⟨rn, hrn'⟩) = M.vert o
    rw [(hin ⟨rn, hrn'⟩).1]
    show M.vert (q ((rn : ℕ) : ℤ)).1 = M.vert o
    rw [← hrn, hqr]
  rw [τ.curveCls_eq_sumG S T.hG]
  calc ∑ i : Fin (n + 1), (T.G (M.σ (S.inC (i + 1))) - T.G (M.σ (S.outC i)))
      = ∑ i : Fin (n + 1), ((q (((i : ℕ) : ℤ) + 1)).2 - (q ((i : ℕ) : ℤ)).2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        show T.G (M.σ (c' (((i + 1 - 1 : Fin (n + 1)) : ℕ) : ℤ))) - T.G (M.σ (c ((i : ℕ) : ℤ))) = _
        rw [add_sub_cancel_right]
        exact hterm _
    _ = (q ((n : ℤ) + 1)).2 - (q 0).2 := hsum
    _ = T.Y := by rw [hqN]; exact add_sub_cancel_left _ _

 
theorem exists_curve_pf : ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = T.Y ∧
    ((n + 1 : ℕ) : ℤ) = det (τ.cls T.A) T.Y := by
  obtain ⟨n, S, h1, h2, -, -⟩ := T.exists_curve_X_pf
  exact ⟨n, S, h1, h2⟩

end GNW.CMap.TorusCoords.TightSetup
end Source_TorusTightCurvePf
