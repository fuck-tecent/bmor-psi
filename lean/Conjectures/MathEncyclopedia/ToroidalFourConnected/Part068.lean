import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part007
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part065
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part066
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusSixLevel
open Equiv Function


namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

lemma det_smul_right' (x y : ℤ × ℤ) (t : ℤ) : det x (t • y) = t * det x y := by
  unfold det
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma det_Na_sub_a {a Γ : ℤ × ℤ} {N : ℤ} (h : det a Γ = 1) : det (N • a - Γ) a = 1 := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨g1, g2⟩ := Γ
  simp only [det, Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul] at h ⊢
  linear_combination h

lemma det_Na_sub_Γ {a Γ : ℤ × ℤ} {N : ℤ} (h : det a Γ = 1) : det (N • a - Γ) Γ = N := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨g1, g2⟩ := Γ
  simp only [det, Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul] at h ⊢
  linear_combination N * h

namespace SixData

variable (E : SixData τ)

 

theorem exists_levelCycle (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) (hM : M.IsTorus) :
    ∃ (Q : Finset D) (hQ : τ.cover.Face → ℤ),
      M.IsFamily Q ∧ M.famCycles Q = {Q} ∧ PosCross E.S Q ∧ τ.IsHeight Q hQ ∧
      (∀ k, hQ (τ.lGap E.S k).1 = k) ∧ (∀ k, hQ (τ.rGap E.S E.a k).1 = k + 1) ∧
      ∀ p : D × ℤ × ℤ, p.1 ∈ Q → τ.InStrip E.S (τ.sface E.S p) →
        τ.hR E.S E.a (τ.sface E.S p) = hQ (τ.sface E.S p).1 ∧
        τ.hR E.S E.a (τ.sface E.S (τ.cover.α p)) = hQ (τ.sface E.S (τ.cover.α p)).1 := by
  choose m e he using fun r : ℤ => exists_dpath (E.sv_ne r) (E.flow_Lay_sum hτ hZ r)
  have hQf := isFamily_Q hτ hZ he
  have hpos := posCross_Q hτ hZ he
  obtain ⟨ψ, hψ, hψL⟩ : ∃ ψ : τ.cover.Face → ℤ, τ.IsHeight (E.Qset m e) ψ ∧
      ∀ k, ψ (τ.lGap E.S k).1 = k := by
    obtain ⟨ψ₀, hrot, hshift⟩ := exists_height hτ (E.Qset m e) hQf.balanced
    have hψ₀ : τ.IsHeight (E.Qset m e) ψ₀ := ⟨hrot, hshift⟩
    refine ⟨fun F => ψ₀ F + -ψ₀ (τ.lGap E.S 0).1, hψ₀.add_const _, ?_⟩
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih =>
      have := hψ₀.lGap_succ E.hS hpos i
      simp only at ih ⊢
      rw [this]
      linarith
    | pred i ih =>
      have := hψ₀.lGap_succ E.hS hpos (-(i : ℤ) - 1)
      rw [sub_add_cancel] at this
      simp only at ih ⊢
      linarith
  have hcls := cls_Q hτ hZ he hψ hψL
  have hdetA : det (τ.cls (E.Qset m e)) E.a = 1 := by
    rw [hcls]; exact det_Na_sub_a E.ha
  have hdetΓ : det (τ.cls (E.Qset m e)) (τ.curveCls E.S) = (E.n : ℤ) + 1 := by
    rw [hcls]; exact det_Na_sub_Γ E.ha
  refine ⟨E.Qset m e, ψ, hQf, famCycles_Q hτ hZ he, hpos, hψ, hψL, ?_, ?_⟩
  · intro k
    rw [hψ.rGap, hψL, hdetA]
  · intro p hpQ hpin
    obtain ⟨i, hi, t, ht, hpe⟩ := mem_Qset.1 hpQ
    have hpD : τ.InStripD E.S p := inStripD_of_inStrip E.hS hpin
    obtain ⟨hL, h1, h2, h3, h4⟩ := lift_spec hτ hZ he hψ hψL hi t ht
    have hpD' : τ.InStripD E.S (e i t, p.2) := by rw [hpe]; exact hpD
    obtain ⟨k, hk⟩ := E.eq_shift_dart hτ hZ hL hpD'
    have hp : p = (e i t, E.lpos e i t + k • τ.curveCls E.S) := Prod.ext hpe.symm hk
    have hshF : ∀ q : D × ℤ × ℤ, ψ (τ.cover.face (q.1, q.2 + k • τ.curveCls E.S)) =
        ψ (τ.cover.face q) + k * ((E.n : ℤ) + 1) := by
      intro q
      have e1 : τ.cover.face (q.1, q.2 + k • τ.curveCls E.S) =
          τ.shiftFace (k • τ.curveCls E.S) (τ.cover.face q) := by
        rw [shiftFace_face]; rfl
      rw [e1, hψ.shift, det_smul_right', hdetΓ]
    subst hp
    constructor
    · show E.ht _ = ψ (τ.cover.face _)
      rw [E.ht_shift_dart hτ hL k, hshF (e i t, E.lpos e i t), h1, h3]
    · show E.ht _ = ψ (τ.cover.face _)
      have e2 : τ.cover.α (e i t, E.lpos e i t + k • τ.curveCls E.S) =
          ((τ.cover.α (e i t, E.lpos e i t)).1,
            (τ.cover.α (e i t, E.lpos e i t)).2 + k • τ.curveCls E.S) := by
        simp only [cover_α_apply, Prod.mk.injEq, true_and]
        exact add_right_comm _ _ _
      rw [E.ht_shift_dart_α hτ hL k, e2, hshF, h2, h4]

end SixData

end GNW.CMap.TorusCoords
end Source_TorusSixLevel

section Source_TorusFiveDiscConcretePlanar
open Equiv Function Classical


namespace GNW.CMap.TorusCoords.FiveData

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)

 
theorem cf_planar {d₁ d₂ : G.Dart} {v₁ v₂ : ℤ × ℤ} (hdet : det v₁ v₂ ≠ 0)
    (h₁ : Relation.ReflTransGen (FiveDisc.cstep τ) (d₁, 0) (d₁, v₁))
    (h₂ : Relation.ReflTransGen (FiveDisc.cstep τ) (d₂, 0) (d₂, v₂))
    (S : Finset F.coverRowGraph.X) (E : F.coverRowGraph.X → F.coverRowGraph.X → Prop)
    (hEadj : ∀ u w, E u w → u ≠ w ∧ F.coverRowGraph.arc (F.coverRowGraph.prv u) w)
    (hEs : ∀ u w, E u w → E w u) (hES : ∀ u w, E u w → u ∈ S)
    (hconn : ∀ u ∈ S, ∀ w ∈ S, Relation.ReflTransGen E u w) (hne : ∃ u w, E u w) :
    ∃ Q : PGraph F.coverRowGraph.X, Q.verts = S ∧ ∀ u w, Q.adj u w ↔ E u w := by
  classical
  
  let ι : F.coverRowGraph.X → ρ.toCMap.Vertex × ℤ × ℤ := fun g =>
    (ρ.toCMap.vert (g : F.setup.Gap).1.1, (g : F.setup.Gap).1.2)
  let f : ρ.toCMap.Vertex × ℤ × ℤ → F.coverRowGraph.X := fun p => (F.cfGap p.1 p.2 : F.setup.Gap)
  have hfι : ∀ g, f (ι g) = g := fun g => F.cfGap_eq (g : F.setup.Gap)
  have hιf : ∀ p, ι (f p) = p := fun p => Prod.ext (F.vert_cfOut p.1) rfl
  have hf_inj : Function.Injective f := fun p p' h => by
    rw [← hιf p, ← hιf p', h]
  
  let P : G.Dart × ℤ × ℤ → Prop := fun q => ∃ u ∈ S, ∃ w ∈ S, E u w ∧
    FiveDisc.cvert ρ.toCMap q = ι u ∧ f (FiveDisc.cvert ρ.toCMap (FiveDisc.cα τ q)) = w
  let K : Finset (G.Dart × ℤ × ℤ) :=
    ((Finset.univ : Finset G.Dart) ×ˢ
      (S.image fun g : F.coverRowGraph.X => (g : F.setup.Gap).1.2)).filter P
  have hK : ∀ q, q ∈ K ↔ P q := by
    intro q
    rw [Finset.mem_filter]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    obtain ⟨u, hu, -, -, -, hq, -⟩ := h
    exact Finset.mem_product.2 ⟨Finset.mem_univ _,
      Finset.mem_image.2 ⟨u, hu, (congrArg Prod.snd hq).symm⟩⟩
  
  have K1 : ∀ u w, E u w → ∃ q ∈ K, FiveDisc.cvert ρ.toCMap q = ι u ∧
      f (FiveDisc.cvert ρ.toCMap (FiveDisc.cα τ q)) = w := by
    intro u w h
    obtain ⟨e, he, hw⟩ := (F.cf_adj_iff u w).1 (hEadj u w h)
    have h1 : FiveDisc.cvert ρ.toCMap (e, (u : F.setup.Gap).1.2) = ι u := Prod.ext he rfl
    have h2 : f (FiveDisc.cvert ρ.toCMap (FiveDisc.cα τ (e, (u : F.setup.Gap).1.2))) = w := by
      apply Subtype.ext
      show (F.cfOut (ρ.toCMap.vert (ρ.toCMap.α e)), (u : F.setup.Gap).1.2 + τ.ω e) =
        (w : F.setup.Gap).1
      rw [hw]
      rfl
    exact ⟨(e, (u : F.setup.Gap).1.2), (hK _).2 ⟨u, hES u w h, w, hES w u (hEs u w h), h, h1, h2⟩,
      h1, h2⟩
  
  have K2 : ∀ q ∈ K, FiveDisc.cα τ q ∈ K := by
    intro q hq
    obtain ⟨u, hu, w, hw, h, hq1, hq2⟩ := (hK q).1 hq
    refine (hK _).2 ⟨w, hw, u, hu, hEs u w h, ?_, ?_⟩
    · rw [← hq2, hιf]
    · rw [FiveDisc.cα_cα, hq1, hfι]
  have K3 : ∀ q ∈ K, FiveDisc.cvert ρ.toCMap (FiveDisc.cα τ q) =
      ι (f (FiveDisc.cvert ρ.toCMap (FiveDisc.cα τ q))) := fun q _ => (hιf _).symm
  
  obtain ⟨u₀, w₀, h₀⟩ := hne
  obtain ⟨q₀, hq₀, -, -⟩ := K1 u₀ w₀ h₀
  have hKconn : ∀ q ∈ K, ∀ q' ∈ K, Relation.ReflTransGen (fun a b => b ∈ K ∧
      (FiveDisc.cvert ρ.toCMap a = FiveDisc.cvert ρ.toCMap b ∨ b = FiveDisc.cα τ a)) q q' := by
    intro q hq q' hq'
    obtain ⟨u, hu, -, -, -, hq1, -⟩ := (hK q).1 hq
    obtain ⟨u', hu', -, -, -, hq1', -⟩ := (hK q').1 hq'
    have key : ∀ x, Relation.ReflTransGen E u x → ∀ q'' ∈ K,
        FiveDisc.cvert ρ.toCMap q'' = ι x → Relation.ReflTransGen (fun a b => b ∈ K ∧
          (FiveDisc.cvert ρ.toCMap a = FiveDisc.cvert ρ.toCMap b ∨ b = FiveDisc.cα τ a)) q q'' := by
      intro x hx
      induction hx with
      | refl =>
        intro q'' hq'' h''
        exact Relation.ReflTransGen.single ⟨hq'', Or.inl (hq1.trans h''.symm)⟩
      | @tail y x _ hyx ih =>
        intro q'' hq'' h''
        obtain ⟨r, hr, hr1, hr2⟩ := K1 y x hyx
        have hr' := ih r hr hr1
        have hcr : FiveDisc.cvert ρ.toCMap (FiveDisc.cα τ r) = ι x := by
          rw [K3 r hr, hr2]
        exact (hr'.tail ⟨K2 r hr, Or.inr rfl⟩).tail ⟨hq'', Or.inl (hcr.trans h''.symm)⟩
    exact key u' (hconn u hu u' hu') q' hq' hq1'
  obtain ⟨Pg, hPv, hPadj⟩ := FiveDisc.exists_coverPGraph τ F.hT (cf_isSimple (ρ := ρ)) hdet h₁ h₂
    K ⟨q₀, hq₀⟩ K2 hKconn
  refine ⟨Pg.mapOn f hf_inj.injOn, ?_, ?_⟩
  · 
    rw [PGraph.mapOn_verts, hPv]
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨p, ⟨q, hq, rfl⟩, rfl⟩
      obtain ⟨u, hu, -, -, -, hq1, -⟩ := (hK q).1 hq
      rw [hq1, hfι]
      exact hu
    · intro hx
      have hedge : ∃ y, E x y := by
        rcases (hconn u₀ (hES u₀ w₀ h₀) x hx).cases_tail with h | ⟨y, -, hyx⟩
        · exact ⟨w₀, h ▸ h₀⟩
        · exact ⟨y, hEs y x hyx⟩
      obtain ⟨y, hxy⟩ := hedge
      obtain ⟨q, hq, hq1, -⟩ := K1 x y hxy
      exact ⟨FiveDisc.cvert ρ.toCMap q, ⟨q, hq, rfl⟩, by rw [hq1, hfι]⟩
  · 
    intro a b
    rw [PGraph.mapOn_adj]
    constructor
    · rintro ⟨x, y, rfl, rfl, hxy⟩
      obtain ⟨q, hq, rfl, rfl⟩ := (hPadj _ _).1 hxy
      obtain ⟨u, -, w, -, h, hq1, hq2⟩ := (hK q).1 hq
      rw [hq1, hfι, hq2]
      exact h
    · intro h
      obtain ⟨q, hq, hq1, hq2⟩ := K1 a b h
      refine ⟨FiveDisc.cvert ρ.toCMap q, FiveDisc.cvert ρ.toCMap (FiveDisc.cα τ q), ?_, hq2,
        (hPadj _ _).2 ⟨q, hq, rfl, rfl⟩⟩
      rw [hq1, hfι]

end GNW.CMap.TorusCoords.FiveData
end Source_TorusFiveDiscConcretePlanar

section Source_TorusFiveShortCurve
open Equiv Function


namespace GNW.CMap.TorusCoords.TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

 
def FsHs (M : CMap D) (G : D → ℤ × ℤ) (c : D) (z : ℤ × ℤ) (c' : D) (z' : ℤ × ℤ) : Prop :=
  M.cornerFace c = M.cornerFace c' ∧ z - G (M.σ c) = z' - G (M.σ c')

lemma FsHs.shift {G : D → ℤ × ℤ} {c c' : D} {z z' : ℤ × ℤ} (h : FsHs M G c z c' z')
    (w : ℤ × ℤ) : FsHs M G c (z + w) c' (z' + w) :=
  ⟨h.1, by rw [add_sub_right_comm, h.2, add_sub_right_comm]⟩

 

lemma fs_per_int {α : Type*} (f : ℤ → α) (p : ℤ) (hf : ∀ r, f (r + p) = f r) :
    ∀ q r, f (r + q * p) = f r := by
  intro q
  induction q using Int.induction_on with
  | zero => intro r; simp
  | succ q ih =>
    intro r
    rw [add_mul, one_mul, ← add_assoc, hf, ih]
  | pred q ih =>
    intro r
    have := hf (r + (-(q : ℤ) - 1) * p)
    rw [add_assoc, show (-(q : ℤ) - 1) * p + p = -(q : ℤ) * p by ring, ih] at this
    exact this.symm

lemma fs_per_int_add (f : ℤ → ℤ × ℤ) (p : ℤ) (Y : ℤ × ℤ) (hf : ∀ r, f (r + p) = f r + Y) :
    ∀ q r, f (r + q * p) = f r + q • Y := by
  intro q
  induction q using Int.induction_on with
  | zero => intro r; simp
  | succ q ih =>
    intro r
    rw [add_mul, one_mul, ← add_assoc, hf, ih, add_smul, one_smul, add_assoc]
  | pred q ih =>
    intro r
    have := hf (r + (-(q : ℤ) - 1) * p)
    rw [add_assoc, show (-(q : ℤ) - 1) * p + p = -(q : ℤ) * p by ring, ih] at this
    rw [sub_smul, one_smul]
    have h2 : f (r + (-(q : ℤ) - 1) * p) = f r + -(q : ℤ) • Y - Y := by rw [this]; abel
    rw [h2]; abel

lemma fs_fin_succ_val {m : ℕ} (j : Fin (m + 1)) :
    (((j + 1 : Fin (m + 1)) : ℕ) : ℤ) = (j : ℤ) + 1 ∨
      ((((j + 1 : Fin (m + 1)) : ℕ) : ℤ) = 0 ∧ (j : ℤ) + 1 = (m : ℤ) + 1) := by
  rw [Fin.val_add_one]
  split_ifs with h
  · right
    refine ⟨rfl, ?_⟩
    rw [h, Fin.val_last]
  · left
    simp

 

 
theorem fs_curve_of_rows (U : τ.TightSetup) (m : ℕ) (Yc : ℤ × ℤ) (r₀ : ℤ)
    (o : ℤ → D) (z : ℤ → ℤ × ℤ) (ci co : ℤ → D)
    (hpo : ∀ r, o (r + ((m : ℤ) + 1)) = o r)
    (hpz : ∀ r, z (r + ((m : ℤ) + 1)) = z r + Yc)
    (hpi : ∀ r, ci (r + ((m : ℤ) + 1)) = ci r)
    (hpc : ∀ r, co (r + ((m : ℤ) + 1)) = co r)
    (hmem : ∀ r, o r ∈ U.A) (hrow : ∀ r, U.lev (o r) (z r) = r)
    (hvi : ∀ r, M.vert (ci r) = M.vert (o r)) (hvo : ∀ r, M.vert (co r) = M.vert (o r))
    (hne : ∀ r, ci r ≠ co r)
    (hhs : ∀ r, FsHs M U.G (co r) (z r) (ci (r + 1)) (z (r + 1))) :
    ∃ S : M.VFCurve m, ∃ Λ : U.FsLift S, τ.curveCls S = Yc ∧ (∀ r, Λ.o r = o r) ∧
      (∀ r, Λ.pos r = z r) ∧ (∀ r, S.inC (Λ.idx r) = ci r ∧ S.outC (Λ.idx r) = co r) := by
  have hpi' := fs_per_int ci _ hpi
  have hpc' := fs_per_int co _ hpc
  have hpo' := fs_per_int o _ hpo
  have hpz' := fs_per_int_add z _ Yc hpz
  
  have hnext : ∀ j : Fin (m + 1), ci (r₀ + (((j + 1 : Fin (m + 1)) : ℕ) : ℤ)) =
      ci (r₀ + (j : ℤ) + 1) := by
    intro j
    rcases fs_fin_succ_val j with h | ⟨h1, h2⟩
    · rw [h, add_assoc]
    · rw [h1, add_zero, add_assoc, h2]
      have := hpi r₀
      exact this.symm
  let S : M.VFCurve m :=
    { inC := fun j => ci (r₀ + (j : ℤ))
      outC := fun j => co (r₀ + (j : ℤ))
      same_vertex := fun j => (M.vert_eq_iff _ _).1 ((hvi _).trans (hvo _).symm)
      ne := fun j => hne _
      same_face := fun j => by
        show M.cornerFace (co (r₀ + (j : ℤ))) = M.cornerFace (ci (r₀ + (((j + 1 : Fin (m + 1)) : ℕ) : ℤ)))
        rw [hnext]
        exact (hhs _).1 }
  have hseg : ∀ j : Fin (m + 1), τ.segDisp S j = z (r₀ + (j : ℤ) + 1) - z (r₀ + (j : ℤ)) := by
    intro j
    have e1 : τ.segDisp S j = U.G (M.σ (S.inC (j + 1))) - U.G (M.σ (S.outC j)) := by
      unfold TorusCoords.segDisp
      rw [← S.pow_segLen j, potential_pow U.hG]
      abel
    rw [e1]
    show U.G (M.σ (ci (r₀ + (((j + 1 : Fin (m + 1)) : ℕ) : ℤ)))) - U.G (M.σ (co (r₀ + (j : ℤ)))) = _
    rw [hnext]
    have h := (hhs (r₀ + (j : ℤ))).2
    calc U.G (M.σ (ci (r₀ + (j : ℤ) + 1))) - U.G (M.σ (co (r₀ + (j : ℤ))))
        = (z (r₀ + (j : ℤ)) - U.G (M.σ (co (r₀ + (j : ℤ))))) -
            (z (r₀ + (j : ℤ)) - U.G (M.σ (ci (r₀ + (j : ℤ) + 1)))) := by abel
      _ = (z (r₀ + (j : ℤ) + 1) - U.G (M.σ (ci (r₀ + (j : ℤ) + 1)))) -
            (z (r₀ + (j : ℤ)) - U.G (M.σ (ci (r₀ + (j : ℤ) + 1)))) := by rw [h]
      _ = _ := by abel
  
  have hdec : ∀ r : ℤ, r = r₀ + ((sIdx m (r - r₀) : ℕ) : ℤ) + ((r - r₀) / ((m : ℤ) + 1)) *
      ((m : ℤ) + 1) := by
    intro r
    have := fs_sIdx_decomp m (r - r₀)
    linarith
  let Λ : U.FsLift S :=
    { idx := fun r => sIdx m (r - r₀)
      pos := z
      o := o
      o_mem := hmem
      o_vert := fun r => by
        show M.vert (o r) = M.vert (ci (r₀ + ((sIdx m (r - r₀) : ℕ) : ℤ)))
        rw [hvi]
        conv_lhs => rw [hdec r]
        rw [hpo']
      idx_succ := fun r => by
        show sIdx m (r + 1 - r₀) = sIdx m (r - r₀) + 1
        rw [show r + 1 - r₀ = (r - r₀) + 1 by ring, fs_sIdx_succ]
      pos_succ := fun r => by
        show z (r + 1) = z r + τ.segDisp S (sIdx m (r - r₀))
        rw [hseg]
        set q := (r - r₀) / ((m : ℤ) + 1)
        set j := ((sIdx m (r - r₀) : ℕ) : ℤ)
        have e1 : r = r₀ + j + q * ((m : ℤ) + 1) := hdec r
        have e2 : r + 1 = r₀ + j + 1 + q * ((m : ℤ) + 1) := by linarith
        rw [e2, hpz', e1, hpz']
        abel
      row := hrow }
  refine ⟨S, Λ, ?_, fun r => rfl, fun r => rfl, fun r => ⟨?_, ?_⟩⟩
  · rw [show τ.curveCls S = ∑ j, τ.segDisp S j from rfl, Finset.sum_congr rfl fun j _ => hseg j,
      Fin.sum_univ_eq_sum_range (fun k : ℕ => z (r₀ + (k : ℤ) + 1) - z (r₀ + (k : ℤ))) (m + 1)]
    have h2 := Finset.sum_range_sub (fun k : ℕ => z (r₀ + (k : ℤ))) (m + 1)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc] at h2
    rw [h2, add_assoc, hpz r₀]
    abel
  · show ci (r₀ + ((sIdx m (r - r₀) : ℕ) : ℤ)) = ci r
    conv_rhs => rw [hdec r]
    rw [hpi']
  · show co (r₀ + ((sIdx m (r - r₀) : ℕ) : ℤ)) = co r
    conv_rhs => rw [hdec r]
    rw [hpc']

 

 
def fsExt {α : Type*} (β : ℤ) (r₀ : ℤ) (f : ℤ → α) (r : ℤ) : α := f (r₀ + (r - r₀) % β)

 
def fsExtZ (β : ℤ) (r₀ : ℤ) (Yc : ℤ × ℤ) (f : ℤ → ℤ × ℤ) (r : ℤ) : ℤ × ℤ :=
  f (r₀ + (r - r₀) % β) + ((r - r₀) / β) • Yc

lemma fsExt_per {α : Type*} {β : ℤ} (r₀ : ℤ) (f : ℤ → α) (r : ℤ) :
    fsExt β r₀ f (r + β) = fsExt β r₀ f r := by
  unfold fsExt
  rw [show r + β - r₀ = (r - r₀) + 1 * β by ring, Int.add_mul_emod_self_right]

lemma fsExtZ_per {β : ℤ} (hβ : 0 < β) (r₀ : ℤ) (Yc : ℤ × ℤ) (f : ℤ → ℤ × ℤ) (r : ℤ) :
    fsExtZ β r₀ Yc f (r + β) = fsExtZ β r₀ Yc f r + Yc := by
  unfold fsExtZ
  rw [show r + β - r₀ = (r - r₀) + 1 * β by ring, Int.add_mul_emod_self_right,
    Int.add_mul_ediv_right _ _ hβ.ne', add_smul, one_smul, add_assoc]

lemma fsExt_base {α : Type*} {β : ℤ} {r₀ : ℤ} (f : ℤ → α) {r : ℤ} (h1 : r₀ ≤ r) (h2 : r < r₀ + β) :
    fsExt β r₀ f r = f r := by
  unfold fsExt
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  congr 1
  ring

lemma fsExtZ_base {β : ℤ} {r₀ : ℤ} (Yc : ℤ × ℤ) (f : ℤ → ℤ × ℤ) {r : ℤ} (h1 : r₀ ≤ r)
    (h2 : r < r₀ + β) : fsExtZ β r₀ Yc f r = f r := by
  unfold fsExtZ
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
    zero_smul, add_zero]
  congr 1
  ring

 
lemma fsExt_hs {β : ℤ} (hβ : 0 < β) (r₀ : ℤ) (Yc : ℤ × ℤ) (G : D → ℤ × ℤ) (z : ℤ → ℤ × ℤ)
    (ci co : ℤ → D)
    (hbase : ∀ r, r₀ ≤ r → r + 1 < r₀ + β → FsHs M G (co r) (z r) (ci (r + 1)) (z (r + 1)))
    (hwrap : FsHs M G (co (r₀ + β - 1)) (z (r₀ + β - 1)) (ci r₀) (z r₀ + Yc)) (r : ℤ) :
    FsHs M G (fsExt β r₀ co r) (fsExtZ β r₀ Yc z r) (fsExt β r₀ ci (r + 1))
      (fsExtZ β r₀ Yc z (r + 1)) := by
  unfold fsExt fsExtZ
  set j := (r - r₀) % β with hj
  set q := (r - r₀) / β with hq
  have hj0 : 0 ≤ j := Int.emod_nonneg _ hβ.ne'
  have hjβ : j < β := Int.emod_lt_of_pos _ hβ
  have hdec : r - r₀ = j + q * β := by
    have := Int.emod_add_mul_ediv (r - r₀) β
    rw [← hj, ← hq] at this
    linarith [mul_comm β q]
  by_cases hlast : j + 1 < β
  · have e1 : (r + 1 - r₀) % β = j + 1 := by
      rw [show r + 1 - r₀ = (j + 1) + q * β by linarith, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by omega) hlast]
    have e2 : (r + 1 - r₀) / β = q := by
      rw [show r + 1 - r₀ = (j + 1) + q * β by linarith, Int.add_mul_ediv_right _ _ hβ.ne',
        Int.ediv_eq_zero_of_lt (by omega) hlast, zero_add]
    rw [e1, e2, show r₀ + (j + 1) = r₀ + j + 1 by ring]
    exact (hbase (r₀ + j) (by omega) (by omega)).shift _
  · have hjl : j = β - 1 := by omega
    have e1 : (r + 1 - r₀) % β = 0 := by
      rw [show r + 1 - r₀ = (q + 1) * β by rw [add_mul, one_mul]; linarith,
        Int.mul_emod_left]
    have e2 : (r + 1 - r₀) / β = q + 1 := by
      rw [show r + 1 - r₀ = (q + 1) * β by rw [add_mul, one_mul]; linarith,
        Int.mul_ediv_cancel _ hβ.ne']
    rw [e1, e2, add_zero, hjl, add_smul, one_smul, ← add_assoc,
      show r₀ + (β - 1) = r₀ + β - 1 by ring]
    have := hwrap.shift (q • Yc)
    rw [add_right_comm] at this
    exact this

 

lemma fs_segDisp_eq (U : τ.TightSetup) {n : ℕ} (S : M.VFCurve n) (i : Fin (n + 1)) :
    τ.segDisp S i = U.G (M.σ (S.inC (i + 1))) - U.G (M.σ (S.outC i)) := by
  unfold TorusCoords.segDisp
  rw [← S.pow_segLen i, potential_pow U.hG]
  abel

lemma fs_ofNat_succ (n t : ℕ) : Fin.ofNat (n + 1) (t + 1) = Fin.ofNat (n + 1) t + 1 := by
  apply Fin.ext
  rw [Fin.val_add]
  exact Nat.add_mod t 1 (n + 1)

namespace FsLift

variable {U : τ.TightSetup} {n : ℕ} {S : M.VFCurve n} (Λ : U.FsLift S)

 
lemma hs (r : ℤ) :
    FsHs M U.G (S.outC (Λ.idx r)) (Λ.pos r) (S.inC (Λ.idx (r + 1))) (Λ.pos (r + 1)) := by
  refine ⟨?_, ?_⟩
  · rw [Λ.idx_succ]; exact S.same_face _
  · rw [Λ.pos_succ, fs_segDisp_eq U S, Λ.idx_succ]
    abel

lemma idx_add (r : ℤ) : ∀ t : ℕ, Λ.idx (r + t) = Λ.idx r + Fin.ofNat (n + 1) t
  | 0 => by
    have e : Fin.ofNat (n + 1) 0 = 0 := Fin.ext (by simp)
    simp [e]
  | t + 1 => by
    rw [Nat.cast_succ, ← add_assoc, Λ.idx_succ, idx_add r t, fs_ofNat_succ, add_assoc]

lemma idx_period (r : ℤ) : Λ.idx (r + ((n : ℤ) + 1)) = Λ.idx r := by
  have h := Λ.idx_add r (n + 1)
  have e : Fin.ofNat (n + 1) (n + 1) = 0 := Fin.ext (by simp)
  rw [e, add_zero] at h
  have e2 : r + ((n : ℤ) + 1) = r + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e2, h]

lemma pos_add (r : ℤ) : ∀ t : ℕ, Λ.pos (r + t) =
    Λ.pos r + ∑ j ∈ Finset.range t, τ.segDisp S (Λ.idx (r + j))
  | 0 => by simp
  | t + 1 => by
    rw [Nat.cast_succ, ← add_assoc, Λ.pos_succ, pos_add r t, Finset.sum_range_succ, add_assoc]

lemma pos_period (r : ℤ) : Λ.pos (r + ((n : ℤ) + 1)) = Λ.pos r + τ.curveCls S := by
  have h := Λ.pos_add r (n + 1)
  have e2 : r + ((n : ℤ) + 1) = r + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e2, h]
  congr 1
  show ∑ j ∈ Finset.range (n + 1), τ.segDisp S (Λ.idx (r + j)) = ∑ i, τ.segDisp S i
  rw [Finset.sum_range (fun j => τ.segDisp S (Λ.idx (r + j)))]
  have e : ∀ j : Fin (n + 1), Λ.idx (r + ((j : ℕ) : ℤ)) = Λ.idx r + j := fun j => by
    rw [Λ.idx_add r j]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
  simp_rw [e]
  exact Equiv.sum_comp (Equiv.addLeft (Λ.idx r)) (fun i => τ.segDisp S i)

lemma o_period (r : ℤ) :
    Λ.o (r + ((n : ℤ) + 1)) = Λ.o r := by
  apply U.hA.out_unique (Λ.o_mem _) (Λ.o_mem _)
  rw [Λ.o_vert, Λ.o_vert, Λ.idx_period]

end FsLift

end GNW.CMap.TorusCoords.TightSetup
end Source_TorusFiveShortCurve
