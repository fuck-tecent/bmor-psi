import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part002
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part047
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part052
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part061
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part090
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part095
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusFiveRedBlue
namespace GNW.CMap.TorusCoords.FiveData

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)

 
def StripWalkLe {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (X Y : τ.SFace S0) (len : ℤ) : Prop :=
  ∃ p : (τ.stripGraph S0).Walk X Y, (p.length : ℤ) ≤ len

 
noncomputable def RGap {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (j : ℤ) : τ.SFace S0 :=
  τ.rGap S0 F.T (j - det (τ.cls F.A) F.T)

 
def IsRed {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (u v : ℤ) : Prop :=
  u ≤ v ∧ v - u + 1 < (n0 + 1 : ℤ) ∧ StripWalkLe S0 (τ.lGap S0 u) (F.RGap S0 v) (v - u + 1)

 
def IsBlue {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (a b : ℤ) : Prop :=
  a ≤ b ∧ b - a + 1 < (n0 + 1 : ℤ) ∧ StripWalkLe S0 (τ.lGap S0 b) (F.RGap S0 (a - 1)) (b - a + 1)

 

section Shift

variable {F}

lemma stripWalkLe_sshift {n0 : ℕ} {S0 : ρ.toCMap.VFCurve n0} {X Y : τ.SFace S0} {len : ℤ}
    (w : ℤ × ℤ) (h : StripWalkLe S0 X Y len) :
    StripWalkLe S0 (τ.sshift S0 w X) (τ.sshift S0 w Y) len := by
  obtain ⟨p, hp⟩ := h
  let q : (τ.stripGraph S0).Walk (τ.sshift S0 w X) (τ.sshift S0 w Y) :=
    p.map (sshiftHom (τ := τ) (S := S0) w)
  have e : q.length = p.length := SimpleGraph.Walk.length_map _ _
  exact ⟨q, by rw [e]; exact hp⟩

lemma lGap_sub' {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (k : ℤ) :
    τ.lGap S0 (k - (n0 + 1)) = τ.sshift S0 (-τ.curveCls S0) (τ.lGap S0 k) := by
  have h := lGap_add (τ := τ) (S := S0) (k - (n0 + 1))
  rw [sub_add_cancel] at h
  rw [h, strip_sshift_neg]

lemma rGap_sub' {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (T : ℤ × ℤ) (k : ℤ) :
    τ.rGap S0 T (k - (n0 + 1)) = τ.sshift S0 (-τ.curveCls S0) (τ.rGap S0 T k) := by
  have h := rGap_add (τ := τ) (S := S0) T (k - (n0 + 1))
  rw [sub_add_cancel] at h
  rw [h, strip_sshift_neg]

lemma RGap_add {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (j : ℤ) :
    F.RGap S0 (j + (n0 + 1)) = τ.sshift S0 (τ.curveCls S0) (F.RGap S0 j) := by
  unfold RGap
  rw [show j + ((n0 : ℤ) + 1) - det (τ.cls F.A) F.T =
    (j - det (τ.cls F.A) F.T) + (n0 + 1) by ring, rGap_add]

lemma RGap_sub {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (j : ℤ) :
    F.RGap S0 (j - (n0 + 1)) = τ.sshift S0 (-τ.curveCls S0) (F.RGap S0 j) := by
  unfold RGap
  rw [show j - ((n0 : ℤ) + 1) - det (τ.cls F.A) F.T =
    (j - det (τ.cls F.A) F.T) - (n0 + 1) by ring, rGap_sub']

lemma isRed_add {n0 : ℕ} {S0 : ρ.toCMap.VFCurve n0} {u v : ℤ} (h : F.IsRed S0 u v) :
    F.IsRed S0 (u + (n0 + 1)) (v + (n0 + 1)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by linarith, by linarith, ?_⟩
  rw [lGap_add, RGap_add, show v + ((n0 : ℤ) + 1) - (u + (n0 + 1)) + 1 = v - u + 1 by ring]
  exact stripWalkLe_sshift _ h3

lemma isRed_sub {n0 : ℕ} {S0 : ρ.toCMap.VFCurve n0} {u v : ℤ} (h : F.IsRed S0 u v) :
    F.IsRed S0 (u - (n0 + 1)) (v - (n0 + 1)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by linarith, by linarith, ?_⟩
  rw [lGap_sub', RGap_sub, show v - ((n0 : ℤ) + 1) - (u - (n0 + 1)) + 1 = v - u + 1 by ring]
  exact stripWalkLe_sshift _ h3

lemma isBlue_add {n0 : ℕ} {S0 : ρ.toCMap.VFCurve n0} {a b : ℤ} (h : F.IsBlue S0 a b) :
    F.IsBlue S0 (a + (n0 + 1)) (b + (n0 + 1)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by linarith, by linarith, ?_⟩
  rw [lGap_add, show a + ((n0 : ℤ) + 1) - 1 = (a - 1) + (n0 + 1) by ring, RGap_add,
    show b + ((n0 : ℤ) + 1) - (a + (n0 + 1)) + 1 = b - a + 1 by ring]
  exact stripWalkLe_sshift _ h3

lemma isBlue_sub {n0 : ℕ} {S0 : ρ.toCMap.VFCurve n0} {a b : ℤ} (h : F.IsBlue S0 a b) :
    F.IsBlue S0 (a - (n0 + 1)) (b - (n0 + 1)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by linarith, by linarith, ?_⟩
  rw [lGap_sub', show a - ((n0 : ℤ) + 1) - 1 = (a - 1) - (n0 + 1) by ring, RGap_sub,
    show b - ((n0 : ℤ) + 1) - (a - (n0 + 1)) + 1 = b - a + 1 by ring]
  exact stripWalkLe_sshift _ h3

end Shift

 

 
lemma kℓ_le : (F.k : ℤ) * F.ℓ ≤ det (τ.cls F.A) (τ.curveCls F.S) := by
  have hN : 0 < det (τ.cls F.A) (τ.curveCls F.S) := by rw [← F.hSA]; positivity
  exact kℓ_le_N (XA := τ.cls F.A) (XB := τ.cls F.B) (a := F.a) (b := F.b)
    (by rw [cls_eq_card_smul F.hA F.hcA, F.hk]) (by rw [cls_eq_card_smul F.hB F.hcB, F.hℓ])
    F.hd F.hTΓ F.hSB hN

 
theorem redBlue_of_facts {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0)
    (hS0N : ((n0 + 1 : ℕ) : ℤ) = det (τ.cls F.A) (τ.curveCls F.S))
    (fact1 : ∀ x a b, F.IsBlue S0 a b → x + ((F.k : ℤ) - 1) < a → b < x + (n0 + 1) →
      ∃ u v, F.IsRed S0 u v ∧ TorusInterval.InMod (n0 + 1) u v x (x + ((F.k : ℤ) - 1) - 1))
    (fact2 : ∀ y u v, F.IsRed S0 u v → y + ((F.ℓ : ℤ) - 1) - 1 < u → v < y - 1 + (n0 + 1) →
      ∃ a b, F.IsBlue S0 a b ∧ TorusInterval.InMod (n0 + 1) a b y (y + ((F.ℓ : ℤ) - 1) - 1))
    (R₀ : ∃ u v, F.IsRed S0 u v ∧ v - u + 1 ≤ (F.k : ℤ) - 1) :
    (∀ x : ℤ, ∃ u v, F.IsRed S0 u v ∧ x ≤ u ∧ v ≤ x + ((F.k : ℤ) - 1) - 1) ∧
    (∀ y : ℤ, ∃ a b, F.IsBlue S0 a b ∧ y ≤ a ∧ b ≤ y + ((F.ℓ : ℤ) - 1) - 1) := by
  have hk : (2 : ℤ) ≤ F.k := by exact_mod_cast F.hk2
  have hl : (2 : ℤ) ≤ F.ℓ := by exact_mod_cast F.hℓ2
  have hkl := F.kℓ_le
  push_cast at hS0N
  rw [← hS0N] at hkl
  exact TorusInterval.red_blue_everywhere (n0 + 1) ((F.k : ℤ) - 1) ((F.ℓ : ℤ) - 1)
    (F.IsRed S0) (F.IsBlue S0) (by linarith) (by linarith)
    (by nlinarith [mul_nonneg (show (0 : ℤ) ≤ F.k - 2 by linarith) (show (0 : ℤ) ≤ F.ℓ - 2 by linarith)])
    (fun u v h => h.1) (fun u v h => isRed_add h) (fun u v h => isRed_sub h)
    (fun a b h => isBlue_add h) (fun a b h => isBlue_sub h) fact1 fact2 R₀

 

 
theorem red0 (hH : ¬ G.IsHamiltonian) {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (hS0 : S0.IsSimple)
    (hS0N : ((n0 + 1 : ℕ) : ℤ) = det (τ.cls F.A) (τ.curveCls F.S))
    (hS0Γ : τ.curveCls S0 = τ.curveCls F.S) :
    ∃ u v, F.IsRed S0 u v ∧ v - u + 1 ≤ (F.k : ℤ) - 1 := by
  classical
  have hMs := (GNW.CMap.toCMap_isSimple ρ)
  have hSN : ((n0 + 1 : ℕ) : ℤ) = det (τ.cls F.A) (τ.curveCls S0) := by rw [hS0Γ]; exact hS0N
  have hZ : S0.cut.IsSphere := cut_isSphere_of_tight F.hT F.hτ F.hA hS0 hSN
  have hcross : det (τ.curveCls F.S') (τ.curveCls S0) ≠ 0 := by rw [hS0Γ]; exact F.hδ
  obtain ⟨CA, hpos, hCA⟩ :=
    exists_cylArc_short F.hT F.hτ F.hA S0 hS0 hSN F.S' F.hS' F.hS'A hcross
  have hn0 : (n0 : ℤ) = F.n := by
    have h1 := F.hSA
    rw [← hS0N] at h1
    have h2 : F.n + 1 = n0 + 1 := by exact_mod_cast h1
    omega
  have ha0 : (CA.a0 : ℤ) ≤ n0 + 1 - F.k := by
    have := F.hshort (CA.a0 : ℤ) (by positivity) (by rwa [hS0Γ] at hCA)
    rw [hn0]; exact this
  have hk2 : (2 : ℤ) ≤ F.k := by exact_mod_cast F.hk2
  obtain ⟨CD⟩ := CA.exists_cylDisc hS0
  have hKk := CD.Kk_eq hS0
  have hSB0 : det (τ.cls F.B) (τ.curveCls S0) = det (τ.cls F.A) (τ.curveCls S0) := by
    rw [hS0Γ]; exact F.hSB
  have hd0 : τ.cls F.A - τ.cls F.B = τ.curveCls S0 := by rw [hS0Γ]; exact F.hd
  have hT0 : det F.T (τ.curveCls S0) = 1 := by rw [hS0Γ]; exact F.hTΓ
  obtain ⟨L, c, hLs, hRs⟩ :=
    CD.exists_align F.hτ F.hZ hS0 hMs hZ F.hA F.hB hSN hSB0 hd0 hT0 hpos
  by_contra hno
  push Not at hno
  apply hH
  refine fold_core F.h4 F.hnp ρ F.hT F.hτ F.hA F.hcA F.hk S0 hS0 hSN CA hpos CD hZ
    (s := CA.a0 + 1) (e := CA.a0 + F.k) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) ?_
  intro i j hi hj hsi hij hje
  have hi' : i - 1 < CD.m' + 1 := hi
  have hj' : 2 * CD.Kk + CD.e1 - 1 - j < CD.m' + 1 := hj
  show (j : ℤ) - i + 2 ≤ (CD.K hMs hZ).faceDist
    ((CD.K hMs hZ).gap (⟨i - 1, hi'⟩ : Fin (CD.m' + 1)))
    ((CD.K hMs hZ).gap (⟨2 * CD.Kk + CD.e1 - 1 - j, hj'⟩ : Fin (CD.m' + 1)))
  by_contra hlt
  push Not at hlt
  obtain ⟨w, hw⟩ := CD.exists_strip_walk_faceDist L hS0 hMs hZ
    ((CD.K hMs hZ).gap (⟨i - 1, hi'⟩ : Fin (CD.m' + 1)))
    ((CD.K hMs hZ).gap (⟨2 * CD.Kk + CD.e1 - 1 - j, hj'⟩ : Fin (CD.m' + 1)))
  have eL := hLs i hi' (by omega) (by omega)
  have eR := hRs j hj' (by omega) (by omega)
  let w' : (τ.stripGraph S0).Walk (τ.lGap S0 (c + i)) (F.RGap S0 (c + j)) := w.copy eL eR
  have hlen : w'.length = w.length := SimpleGraph.Walk.length_copy _ _ _
  have hred : F.IsRed S0 (c + i) (c + j) := by
    refine ⟨by omega, by omega, w', ?_⟩
    rw [hlen]
    omega
  have := hno _ _ hred
  omega

end GNW.CMap.TorusCoords.FiveData
end Source_TorusFiveRedBlue

section Source_TorusSix
namespace GNW.CMap.TorusCoords

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

 

theorem six_hamiltonian (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    (hZ : τ.ZeroClassBd)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple) (hN : 1 ≤ n)
    {A B : Finset G.Dart} (hA : ρ.toCMap.IsFamily A) (hB : ρ.toCMap.IsFamily B)
    (hAk : (ρ.toCMap.famCycles A).card = n + 1) (hBk : (ρ.toCMap.famCycles B).card = n + 1)
    (hAc : ∀ C ∈ ρ.toCMap.famCycles A, det (τ.cls C) (τ.curveCls S) = 1)
    (hBc : ∀ C ∈ ρ.toCMap.famCycles B, det (τ.cls C) (τ.curveCls S) = 1)
    (hne : τ.cls A ≠ τ.cls B) :
    G.IsHamiltonian := by
  obtain ⟨E⟩ := SixData.exists_of hτ S hS hN hA hB hAk hBk hAc hBc hne
  refine six_hamiltonian_core h4 hnp ρ hT hτ hZ E fun CA hbL _ => ?_
  obtain ⟨CD⟩ := CA.exists_cylDisc E.hS
  exact ⟨CD, CD.layout_of_ee hbL CD.hN CD.c_eq⟩

end GNW.CMap.TorusCoords
end Source_TorusSix

section Source_TorusFiveRedBlueGen
namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

 
def IsRedG (τ : M.TorusCoords) (A : Finset D) (T : ℤ × ℤ) {n : ℕ} (S : M.VFCurve n) (u v : ℤ) :
    Prop :=
  u ≤ v ∧ v - u + 1 < (n + 1 : ℤ) ∧
    ∃ p : (τ.stripGraph S).Walk (τ.lGap S u) (τ.rGap S T (v - det (τ.cls A) T)),
      (p.length : ℤ) ≤ v - u + 1

 
def IsBlueG (τ : M.TorusCoords) (A : Finset D) (T : ℤ × ℤ) {n : ℕ} (S : M.VFCurve n) (a b : ℤ) :
    Prop :=
  a ≤ b ∧ b - a + 1 < (n + 1 : ℤ) ∧
    ∃ p : (τ.stripGraph S).Walk (τ.lGap S b) (τ.rGap S T (a - 1 - det (τ.cls A) T)),
      (p.length : ℤ) ≤ b - a + 1

 
def Fact1 (τ : M.TorusCoords) (A : Finset D) (T : ℤ × ℤ) {n : ℕ} (S : M.VFCurve n) (k : ℕ) :
    Prop :=
  ∀ x a b, τ.IsBlueG A T S a b → x + ((k : ℤ) - 1) < a → b < x + (n + 1) →
    ∃ u v, τ.IsRedG A T S u v ∧ TorusInterval.InMod (n + 1) u v x (x + ((k : ℤ) - 1) - 1)

namespace FiveData

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)

lemma isRed_iff {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (u v : ℤ) :
    F.IsRed S0 u v ↔ τ.IsRedG F.A F.T S0 u v := Iff.rfl

lemma isBlue_iff {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (a b : ℤ) :
    F.IsBlue S0 a b ↔ τ.IsBlueG F.A F.T S0 a b := by
  unfold IsBlue IsBlueG StripWalkLe RGap
  rw [show a - 1 - det (τ.cls F.A) F.T = a - 1 - det (τ.cls F.A) F.T from rfl]

end FiveData

end GNW.CMap.TorusCoords
end Source_TorusFiveRedBlueGen
