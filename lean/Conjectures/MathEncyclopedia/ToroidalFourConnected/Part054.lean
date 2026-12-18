import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part049
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part051
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusCylDiscDefs
open Equiv Function Fin.NatCast


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ}

namespace VFCurve

variable (S : M.VFCurve n)

 
def holeC (o : Bool) (p : Fin (n + 1)) (t : ℕ) : D :=
  if o then S.outC (p - (t : Fin (n + 1))) else S.inC (p + 1 + (t : Fin (n + 1)))

 
def hole (o : Bool) : S.cut.Face := if o then S.hOut else S.hIn

end VFCurve

namespace CylArc

variable {S : M.VFCurve n} (CA : CylArc S)

 
def IsCutC (x : D) : Prop :=
  (∃ i, x = S.inC i ∨ x = S.outC i) ∨ ∃ k, x = CA.arc.inC k ∨ x = CA.arc.outC k

 
def IsArcC (x : D) : Prop := ∃ k, x = CA.arc.inC k ∨ x = CA.arc.outC k

open Classical in
 
noncomputable def eS : ℕ := if ∃ i, CA.arc.inC 0 = S.inC i ∨ CA.arc.inC 0 = S.outC i then 1 else 0

open Classical in
 
noncomputable def eE : ℕ :=
  if ∃ i, CA.arc.outC (Fin.last CA.m) = S.inC i ∨ CA.arc.outC (Fin.last CA.m) = S.outC i then 1
  else 0

open Classical in
 
noncomputable def oL : Bool := decide (CA.bL = S.hOut)

open Classical in
 
noncomputable def pL : Fin (n + 1) :=
  if h : ∃ p, M.cornerFace (CA.arc.inC 0) = S.face p then Classical.choose h else 0

open Classical in
 
noncomputable def pR : Fin (n + 1) :=
  if h : ∃ p, M.cornerFace (CA.arc.outC (Fin.last CA.m)) = S.face p then Classical.choose h else 0

 
noncomputable def lenL : ℕ := n + 1 - CA.eS

 
noncomputable def lenR : ℕ := n + 1 - CA.eE

 
noncomputable def N : ℕ := 2 * (CA.m + 1) + CA.lenL + CA.lenR

 

noncomputable def w (s : ℕ) : D :=
  if s ≤ CA.m then CA.arc.outC (s : Fin (CA.m + 1))
  else if s ≤ CA.m + CA.lenR then S.holeC (!CA.oL) CA.pR (CA.m + CA.lenR - s + CA.eE)
  else if s ≤ 2 * CA.m + 1 + CA.lenR then
    CA.arc.inC ((2 * CA.m + 1 + CA.lenR - s : ℕ) : Fin (CA.m + 1))
  else S.holeC CA.oL CA.pL (CA.N - 1 - s + CA.eS)

 
noncomputable def Kk : ℕ := CA.lenL + (CA.m + 1 - CA.eE)

 
noncomputable def r0 : ℕ := if CA.oL then CA.N - CA.lenL else CA.eS

 
noncomputable def ee (j : ℕ) : D := CA.w ((CA.r0 + j) % CA.N)

 
def WalkTo (d y : D) : Prop :=
  ∃ t : ℕ, (CA.disc.φ ^ t) d = M.α y ∧ ∀ k < t, ¬ CA.IsCutC (M.α ((CA.disc.φ ^ k) d))

 
def Next (x y : D) : Prop := CA.WalkTo (CA.disc.σ x) y

 
def UO (k : Fin (CA.m + 1)) : Prop := ∃ i, S.cut.vert (CA.arc.inC k) = S.cut.vert (S.outC i)

 
def UI (k : Fin (CA.m + 1)) : Prop := ∃ i, S.cut.vert (CA.arc.inC k) = S.cut.vert (S.inC i)

 
def HighPart (x : D) : Prop :=
  (∀ d, CA.disc.vert d = CA.disc.vert x → CA.High d) ∧
    ∀ d, M.vert d = M.vert x → CA.High d → CA.disc.vert d = CA.disc.vert x

 
def LowPart (x : D) : Prop :=
  (∀ d, CA.disc.vert d = CA.disc.vert x → CA.Low d) ∧
    ∀ d, M.vert d = M.vert x → CA.Low d → CA.disc.vert d = CA.disc.vert x

 
def MixedPart (x : D) : Prop :=
  ∀ d, CA.disc.vert d = CA.disc.vert x → ¬ CA.High d ∧ ¬ CA.Low d

end CylArc

end GNW.CMap
end Source_TorusCylDiscDefs

section Source_TorusSixDataAlg
open Equiv Function


namespace GNW

lemma sixa_det_smul_left (t : ℤ) (x y : ℤ × ℤ) : det (t • x) y = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma sixa_det_smul_right (t : ℤ) (x y : ℤ × ℤ) : det x (t • y) = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma sixa_det_comm (x y : ℤ × ℤ) : det y x = - det x y := by
  unfold det; ring

 
lemma sixa_eq_smul_of_det {a w g : ℤ × ℤ} (h1 : det a g = 1) (h0 : det w g = 0) :
    w = det a w • g := by
  unfold det at h1 h0 ⊢
  ext
  · simp only [Prod.smul_fst, smul_eq_mul]
    linear_combination a.1 * h0 - w.1 * h1
  · simp only [Prod.smul_snd, smul_eq_mul]
    linear_combination a.2 * h0 - w.2 * h1

 
lemma sixa_eq_of_det {x y g : ℤ × ℤ} (hx : det x g = 1) (hy : det y g = 1) (hxy : det x y = 0) :
    x = y := by
  unfold det at hx hy hxy
  ext
  · linear_combination y.1 * hx - x.1 * hy - g.1 * hxy
  · linear_combination y.2 * hx - x.2 * hy - g.2 * hxy

namespace CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

 
theorem sixa_cls_eq_card_smul {A : Finset D} (hA : M.IsFamily A) {a : ℤ × ℤ}
    (hAa : ∀ C ∈ M.famCycles A, τ.cls C = a) :
    τ.cls A = ((M.famCycles A).card : ℤ) • a := by
  rw [cls_eq_sum_famCycles hA, Finset.sum_congr rfl hAa, Finset.sum_const, natCast_zsmul]

 
theorem sixa_cls_eq_of_famCycles (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    {g : ℤ × ℤ} (hAc : ∀ C ∈ M.famCycles A, det (τ.cls C) g = 1) {C C' : Finset D}
    (hC : C ∈ M.famCycles A) (hC' : C' ∈ M.famCycles A) : τ.cls C = τ.cls C' := by
  by_cases hne : C = C'
  · rw [hne]
  exact sixa_eq_of_det (hAc C hC) (hAc C' hC')
    (det_cls_eq_zero_of_disjoint hτ (hA.mem_famCycles hC).1.1 (hA.mem_famCycles hC').1.1
      (hA.famCycles_vertex_disjoint hC hC' hne))

 
theorem sixa_exists_famCycles_cls (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    {g : ℤ × ℤ} {n : ℕ} (hAk : (M.famCycles A).card = n + 1)
    (hAc : ∀ C ∈ M.famCycles A, det (τ.cls C) g = 1) :
    ∃ a : ℤ × ℤ, (∀ C ∈ M.famCycles A, τ.cls C = a) ∧ det a g = 1 := by
  obtain ⟨C0, hC0⟩ : (M.famCycles A).Nonempty := by
    rw [← Finset.card_pos, hAk]; exact Nat.succ_pos n
  exact ⟨τ.cls C0, fun C hC => sixa_cls_eq_of_famCycles hτ hA hAc hC hC0, hAc C0 hC0⟩

 
theorem sixa_sum_sector_flow_of_tight (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    {n : ℕ} (S : M.VFCurve n) (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (i : Fin (n + 1)) : ∑ d ∈ S.sector i, M.flow A d = 1 := by
  classical
  have hsec : ∀ j, ∀ d ∈ S.sector j, M.vert d = S.vertex j := by
    intro j d hd
    unfold VFCurve.sector at hd
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hd
    exact (M.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))
  set a : Fin (n + 1) → ℕ := fun j => ((S.sector j).filter (· ∈ A)).card with ha
  set b : Fin (n + 1) → ℕ := fun j => ((S.sector j).filter (fun d => M.α d ∈ A)).card with hb
  have hflow : ∀ j, ∑ d ∈ S.sector j, M.flow A d = (a j : ℤ) - b j := by
    intro j
    simp only [CMap.flow, Finset.sum_sub_distrib, Finset.sum_boole, ha, hb]
  have ha1 : ∀ j, a j ≤ 1 := by
    intro j
    refine le_trans (Finset.card_le_card ?_) (hA.out_le (S.vertex j))
    intro d hd
    rw [Finset.mem_filter] at hd ⊢
    exact ⟨hd.2, hsec j d hd.1⟩
  have hsum : ∑ j, ((a j : ℤ) - b j) = n + 1 := by
    have h1 := hτ.1 n S A hA.balanced
    unfold VFCurve.crossing at h1
    simp only [hflow] at h1
    rw [h1, ← hSN]; push_cast; ring
  have hone : ∀ j, (a j : ℤ) - b j = 1 := by
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ 1 - ((a j : ℤ) - b j) := by
      intro j _; have := ha1 j; omega
    have hz : ∑ j, (1 - ((a j : ℤ) - b j)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum]; simp
    intro j
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz j (Finset.mem_univ _)
    linarith
  exact (hflow i).trans (hone i)

end CMap.TorusCoords

end GNW
end Source_TorusSixDataAlg

section Source_TorusSixDataRGap
open Equiv Function


namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords} {n : ℕ}
  {S : M.VFCurve n}

 
lemma srg_cycle_vert (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (htight : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) {a : ℤ × ℤ}
    (hAa : ∀ C ∈ M.famCycles A, τ.cls C = a) (ha : det a (τ.curveCls S) = 1)
    {i : Fin (n + 1)} {d0 : D} (hd0A : d0 ∈ A) (hd0 : d0 ∈ S.sector i)
    {e : D} (he : e ∈ M.famCycle A d0) {j : Fin (n + 1)} (hej : M.vert e = S.vertex j) :
    e = d0 := by
  classical
  have hCmem : M.famCycle A d0 ∈ M.famCycles A := IsFamily.mem_famCycles_iff.2 ⟨d0, hd0A, rfl⟩
  obtain ⟨hCcyc, hCA⟩ := hA.mem_famCycles hCmem
  have hCbal : M.Balanced (M.famCycle A d0) := hCcyc.isFamily.balanced
  have hcross : S.crossing (M.famCycle A d0) = 1 := by
    rw [hτ.1 n S _ hCbal, hAa _ hCmem, ha]
  have hloc := tight_local hτ hA S htight
  have hflow : ∀ i', ∀ d ∈ S.sector i', M.flow (M.famCycle A d0) d =
      if d ∈ M.famCycle A d0 then 1 else 0 := by
    intro i' d hd
    have hα : M.α d ∉ M.famCycle A d0 := by
      intro hαC
      refine (hloc i').2.2 (M.α d) (hCA hαC) ?_ (by rw [M.α_α']; exact hd)
      rw [CMap.head, M.α_α']
      exact VFCurve.mem_sector_vert hd
    simp [CMap.flow, hα]
  have hnn : ∀ i', ∀ x ∈ S.sector i', 0 ≤ M.flow (M.famCycle A d0) x := by
    intro i' x hx
    rw [hflow i' x hx]
    split_ifs <;> norm_num
  have hfnn : ∀ i', 0 ≤ ∑ d ∈ S.sector i', M.flow (M.famCycle A d0) d := fun i' =>
    Finset.sum_nonneg (hnn i')
  have hfpos : ∀ i', ∀ d ∈ S.sector i', d ∈ M.famCycle A d0 →
      1 ≤ ∑ x ∈ S.sector i', M.flow (M.famCycle A d0) x := by
    intro i' d hd hdC
    have h1 := Finset.single_le_sum (f := M.flow (M.famCycle A d0)) (hnn i') hd
    rw [hflow i' d hd] at h1
    simpa [hdC] using h1
  have heA : e ∈ A := hCA he
  have hej' : e ∈ S.sector j := (hloc j).2.1 e heA hej
  by_contra hne
  have hij : i ≠ j := by
    rintro rfl
    exact hne (hA.out_unique heA hd0A (hej.trans (VFCurve.mem_sector_vert hd0).symm))
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun i' => ∑ x ∈ S.sector i', M.flow (M.famCycle A d0) x)
    (Finset.subset_univ ({i, j} : Finset (Fin (n + 1)))) (fun x _ _ => hfnn x)
  rw [Finset.sum_pair hij] at h2
  have h2' : (∑ x ∈ S.sector i, M.flow (M.famCycle A d0) x) +
      ∑ x ∈ S.sector j, M.flow (M.famCycle A d0) x ≤ S.crossing (M.famCycle A d0) := h2
  have h3 := hfpos i d0 hd0 (IsFamily.self_mem_famCycle hd0A)
  have h4 := hfpos j e hej' he
  omega

 
theorem srg_inStripD_rGap (hτ : τ.IsGood) (hS : S.IsSimple) {A : Finset D} (hA : M.IsFamily A)
    (htight : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) {a : ℤ × ℤ}
    (hAa : ∀ C ∈ M.famCycles A, τ.cls C = a) (ha : det a (τ.curveCls S) = 1) (k : ℤ) :
    τ.InStripD S (M.σ (S.outC (sIdx n k)), τ.sPos S k + a) := by
  classical
  have hloc := tight_local hτ hA S htight
  obtain ⟨d0, hd0A, hd0⟩ := (hloc (sIdx n k)).1
  
  have hL : τ.InStripD S (τ.cover.α (S.outC (sIdx n k), τ.sPos S k)) :=
    sr_cylReach_lgap hS (τ.sPos_succ S) k
  have hstart : τ.InStripD S (d0, τ.sPos S k) := by
    have h1 := hL.α
    rw [τ.cover.α_α] at h1
    exact h1.cylReach (cylReach_of_sameSV ⟨rfl, (S.cut.vert_eq_iff _ _).1
      ((VFCurve.cut_vert_eq_outC_iff hS _ d0).2 hd0).symm⟩)
  
  have hper : d0 ∈ periodicPts (M.famNext A) := by
    obtain ⟨N, hN, hperN⟩ := hA.famNext_exists_period
    exact ⟨N, hN, hperN d0 hd0A⟩
  have hLpos : 0 < minimalPeriod (M.famNext A) d0 := minimalPeriod_pos_of_mem_periodicPts hper
  obtain ⟨L', hL'⟩ : ∃ L', minimalPeriod (M.famNext A) d0 = L' + 1 :=
    ⟨minimalPeriod (M.famNext A) d0 - 1, by omega⟩
  have hmemC : ∀ j, (M.famNext A)^[j] d0 ∈ M.famCycle A d0 := fun j =>
    IsFamily.mem_famCycle.2 ⟨hA.famNext_iterate_mem hd0A j, j, rfl⟩
  
  have hoff : ∀ j, 0 < j → j ≤ L' → ∀ i', M.vert ((M.famNext A)^[j] d0) ≠ S.vertex i' := by
    intro j hj0 hjL i' hv
    have h1 := srg_cycle_vert hτ hA htight hAa ha hd0A hd0 (hmemC j) hv
    have h2 : j = 0 := iterate_injOn_Iio_minimalPeriod (f := M.famNext A) (x := d0)
      (show j ∈ Set.Iio (minimalPeriod (M.famNext A) d0) by rw [Set.mem_Iio]; omega)
      (show 0 ∈ Set.Iio (minimalPeriod (M.famNext A) d0) by rw [Set.mem_Iio]; omega) h1
    omega
  
  have hwalk : ∀ j, j ≤ L' → τ.InStripD S (M.α ((M.famNext A)^[j] d0),
      τ.sPos S k + ∑ t ∈ Finset.range (j + 1), τ.ω ((M.famNext A)^[t] d0)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h1 := hstart.α
      simpa using h1
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have hv := hoff (j + 1) (by omega) hj
      have hvj : M.vert (M.α ((M.famNext A)^[j] d0)) = M.vert ((M.famNext A)^[j + 1] d0) := by
        rw [Function.iterate_succ_apply']
        exact (hA.vert_famNext (hA.famNext_iterate_mem hd0A j)).symm
      have hsame : S.cut.vert (M.α ((M.famNext A)^[j] d0)) =
          S.cut.vert ((M.famNext A)^[j + 1] d0) :=
        (VFCurve.cut_vert_eq_iff_of_not (fun i' h => hv i' (hvj.symm.trans h)) _).2 hvj
      have h2 := (h1.cylReach (cylReach_of_sameSV (q := ((M.famNext A)^[j + 1] d0,
        τ.sPos S k + ∑ t ∈ Finset.range (j + 1), τ.ω ((M.famNext A)^[t] d0)))
        ⟨rfl, (S.cut.vert_eq_iff _ _).1 hsame⟩)).α
      have e : (M.α ((M.famNext A)^[j + 1] d0),
          τ.sPos S k + ∑ t ∈ Finset.range (j + 1 + 1), τ.ω ((M.famNext A)^[t] d0)) =
          τ.cover.α ((M.famNext A)^[j + 1] d0,
            τ.sPos S k + ∑ t ∈ Finset.range (j + 1), τ.ω ((M.famNext A)^[t] d0)) := by
        simp only [cover_α_apply]
        rw [Finset.sum_range_succ _ (j + 1), add_assoc]
      rw [e]
      exact h2
  
  have hCimage : M.famCycle A d0 =
      (Finset.range (minimalPeriod (M.famNext A) d0)).image (fun j => (M.famNext A)^[j] d0) := by
    ext x
    rw [IsFamily.mem_famCycle, Finset.mem_image]
    constructor
    · rintro ⟨_, m, rfl⟩
      exact ⟨m % _, Finset.mem_range.2 (Nat.mod_lt _ hLpos), iterate_mod_minimalPeriod_eq⟩
    · rintro ⟨j, _, rfl⟩
      exact ⟨hA.famNext_iterate_mem hd0A j, j, rfl⟩
  have hsumC : ∑ t ∈ Finset.range (L' + 1), τ.ω ((M.famNext A)^[t] d0) = a := by
    rw [← hAa (M.famCycle A d0) (IsFamily.mem_famCycles_iff.2 ⟨d0, hd0A, rfl⟩), ← hL']
    unfold cls
    rw [hCimage, Finset.sum_image]
    intro x hx y hy hxy
    exact iterate_injOn_Iio_minimalPeriod (by simpa using hx) (by simpa using hy) hxy
  have hend := hwalk L' le_rfl
  rw [hsumC] at hend
  
  obtain ⟨e, he⟩ : ∃ e, e = (M.famNext A)^[L'] d0 := ⟨_, rfl⟩
  rw [← he] at hend
  have heA : e ∈ A := he ▸ hA.famNext_iterate_mem hd0A L'
  have hfe : M.famNext A e = d0 := by
    have h1 : (M.famNext A)^[L' + 1] d0 = d0 := by rw [← hL']; exact iterate_minimalPeriod
    rw [he]
    exact (Function.iterate_succ_apply' (M.famNext A) L' d0).symm.trans h1
  have hhead : M.head e = S.vertex (sIdx n k) := by
    rw [← hA.vert_famNext heA, hfe]
    exact VFCurve.mem_sector_vert hd0
  have hnot : M.α e ∉ S.sector (sIdx n k) := (hloc _).2.2 e heA hhead
  have hcut : S.cut.vert (M.α e) = S.cut.vert (M.σ (S.outC (sIdx n k))) := by
    rw [(VFCurve.cut_vert_eq_inC_iff hS _ (M.α e)).2 ⟨hhead, hnot⟩, ← VFCurve.cut_σ_inC hS]
    exact (S.cut.vert_σ _).symm
  exact hend.cylReach (cylReach_of_sameSV ⟨rfl, (S.cut.vert_eq_iff _ _).1 hcut⟩)

end GNW.CMap.TorusCoords
end Source_TorusSixDataRGap
