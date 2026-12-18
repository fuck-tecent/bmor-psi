import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part023
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part049
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part092
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part093
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusFiveRedBlueLift
open Equiv Function


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

 

lemma rbl_sum_ω (τ : M.TorusCoords) : ∑ d, τ.ω d = 0 := by
  have h : ∑ d, τ.ω d = ∑ d, τ.ω (M.α d) := (Equiv.sum_comp M.α _).symm
  simp only [τ.ω_α, Finset.sum_neg_distrib] at h
  ext
  · have := congrArg Prod.fst h
    simp only [Prod.fst_neg] at this
    simp only [Prod.fst_zero]
    linarith
  · have := congrArg Prod.snd h
    simp only [Prod.snd_neg] at this
    simp only [Prod.snd_zero]
    linarith

namespace CylArc

variable (CA : CylArc S)

 
structure DPos (τ : M.TorusCoords) where
  P : CA.disc.Vertex → ℤ × ℤ
  hP : ∀ d, τ.ω d = P (CA.disc.head d) - P (CA.disc.vert d)

variable {CA}

namespace DPos

variable {τ : M.TorusCoords} (L : CA.DPos τ)

 
def pt (d : D) : D × ℤ × ℤ := (d, L.P (CA.disc.vert d))

lemma pt_fst (d : D) : (L.pt d).1 = d := rfl

lemma P_head (d : D) : L.P (CA.disc.vert (M.α d)) = L.P (CA.disc.vert d) + τ.ω d := by
  have h := L.hP d
  have e : CA.disc.head d = CA.disc.vert (M.α d) := rfl
  rw [e] at h
  rw [h]; abel

lemma cover_α_pt (d : D) : τ.cover.α (L.pt d) = L.pt (M.α d) := by
  rw [τ.cover_α_apply]
  simp only [pt]
  rw [L.P_head]

lemma pt_of_vert {d d' : D} (h : CA.disc.vert d = CA.disc.vert d') : (L.pt d).2 = (L.pt d').2 := by
  simp only [pt, h]

lemma sameSV {d d' : D} (h : CA.disc.vert d = CA.disc.vert d') :
    TorusCoords.SameSV S (L.pt d) (L.pt d') :=
  ⟨L.pt_of_vert h, S.cut.sameCycle_of_splitCorners CA.arc.pairs (VFArc.pairsAtVertices CA.arc)
    ((CA.disc.vert_eq_iff _ _).1 h)⟩

 
def shift (w : ℤ × ℤ) : CA.DPos τ where
  P v := L.P v + w
  hP d := by rw [L.hP d]; abel

lemma shift_pt (w : ℤ × ℤ) (d : D) : (L.shift w).pt d = (d, L.P (CA.disc.vert d) + w) := rfl

 
theorem inStripD_pt (hZ : S.cut.IsSphere) {d₀ : D} (h₀ : τ.InStripD S (L.pt d₀)) (d : D) :
    τ.InStripD S (L.pt d) := by
  have hc := (CA.disc_isSphere hZ).1 d₀ d
  induction hc with
  | refl => exact h₀
  | tail _ hxy ih =>
    rename_i x y _
    rcases hxy with rfl | rfl
    · exact ih.cylReach (TorusCoords.cylReach_of_sameSV (L.sameSV (CA.disc.vert_σ x).symm))
    · have := ih.α
      rwa [L.cover_α_pt] at this

end DPos

 
theorem exists_dPos (CD : CylDisc CA) (hZ : S.cut.IsSphere) (τ : M.TorusCoords) :
    Nonempty (CA.DPos τ) := by
  classical
  have hF : ∀ F : CA.disc.Face, F ≠ CD.B →
      ∑ d ∈ Finset.univ.filter (fun d => CA.disc.face d = F), τ.ω d = 0 := by
    intro F hFB
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective F
    have hz : CA.disc.face z ≠ CD.B := hFB
    have e : Finset.univ.filter (fun d => CA.disc.face d = CA.disc.face z) =
        Finset.univ.filter (fun d => M.face d = M.face z) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact CD.face z hz w
    show ∑ d ∈ Finset.univ.filter (fun d => CA.disc.face d = CA.disc.face z), τ.ω d = 0
    rw [e]
    exact τ.ω_face (M.face z)
  have hall : ∀ F : CA.disc.Face,
      ∑ d ∈ Finset.univ.filter (fun d => CA.disc.face d = F), τ.ω d = 0 := by
    intro F
    by_cases hFB : F = CD.B
    · subst hFB
      have : Fintype CA.disc.Face := Fintype.ofFinite _
      have h1 := Finset.sum_fiberwise (Finset.univ : Finset D) CA.disc.face τ.ω
      rw [rbl_sum_ω τ, Finset.sum_eq_single CD.B (fun F _ hFne => hF F hFne)
        (fun h => absurd (Finset.mem_univ _) h)] at h1
      exact h1
    · exact hF F hFB
  obtain ⟨P, hP⟩ := (CA.disc_isSphere hZ).exists_vertexPotential₂ τ.ω (fun d => τ.ω_α d) hall
  exact ⟨⟨P, hP⟩⟩

end CylArc

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

 
lemma cutCorner_mem (hS : S.IsSimple) {x : D}
    (hx : (∃ i, x = S.inC i ∨ x = S.outC i) ∨ ∃ k, x = CA.arc.inC k ∨ x = CA.arc.outC k) :
    ∃ j, CD.c j = x := by
  obtain ⟨-, hE2, hE2', -, -⟩ := CD.order hS
  rcases hx with ⟨i, rfl | rfl⟩ | ⟨k, rfl | rfl⟩
  · exact (hE2' i).1
  · exact (hE2' i).2
  · exact (hE2 k).1
  · exact (hE2 k).2

 
lemma cut_σ_eq (hS : S.IsSimple) {x : D} (hx : ∀ j, CD.c j ≠ x) : S.cut.σ x = M.σ x :=
  VFCurve.cut_σ_of_ne fun i =>
    ⟨fun h => let ⟨j, hj⟩ := CD.cutCorner_mem hS (Or.inl ⟨i, Or.inl h⟩); hx j hj,
     fun h => let ⟨j, hj⟩ := CD.cutCorner_mem hS (Or.inl ⟨i, Or.inr h⟩); hx j hj⟩

 
lemma disc_σ_eq (hS : S.IsSimple) {x : D} (hx : ∀ j, CD.c j ≠ x) : CA.disc.σ x = M.σ x := by
  have h1 : CA.disc.σ x = S.cut.σ x := VFArc.cut_σ_of_ne (A := CA.arc) fun k =>
    ⟨fun h => let ⟨j, hj⟩ := CD.cutCorner_mem hS (Or.inr ⟨k, Or.inl h⟩); hx j hj,
     fun h => let ⟨j, hj⟩ := CD.cutCorner_mem hS (Or.inr ⟨k, Or.inr h⟩); hx j hj⟩
  rw [h1, CD.cut_σ_eq hS hx]

variable {τ : M.TorusCoords} (L : CA.DPos τ)

 
lemma sface_pt_φ (hS : S.IsSimple) {x : D} (hx : ∀ j, x ≠ M.α (CD.c j)) :
    τ.sface S (L.pt (CA.disc.φ x)) = τ.sface S (L.pt x) := by
  have hαx : ∀ j, CD.c j ≠ M.α x := fun j h => hx j (by rw [h, M.α_α'])
  have h1 : CA.disc.σ (M.α x) = M.σ (M.α x) := CD.disc_σ_eq hS hαx
  have h2 : S.cut.σ (M.α x) = M.σ (M.α x) := CD.cut_σ_eq hS hαx
  have hφ : CA.disc.φ x = M.φ x := by
    rw [φ_apply, φ_apply]
    exact h1
  have hpt : L.pt (CA.disc.φ x) = τ.cover.φ (L.pt x) := by
    rw [τ.cover_φ_apply]
    simp only [CylArc.DPos.pt]
    rw [hφ]
    congr 1
    have e : CA.disc.vert (M.φ x) = CA.disc.vert (M.α x) := by
      rw [← hφ, φ_apply]
      exact CA.disc.vert_σ _
    rw [e, L.P_head]
  rw [hpt]
  show (τ.cover.face (τ.cover.φ (L.pt x)), S.cut.face (τ.cover.φ (L.pt x)).1) =
    (τ.cover.face (L.pt x), S.cut.face (L.pt x).1)
  rw [τ.cover.face_φ]
  congr 1
  have e : (τ.cover.φ (L.pt x)).1 = S.cut.φ x := by
    rw [τ.cover_φ_apply, φ_apply]
    show M.φ x = S.cut.σ (M.α x)
    rw [h2]; rfl
  rw [e, S.cut.face_φ]
  rfl

 
lemma sface_pt_firstHitAt (hS : S.IsSimple) {x : D} {j : Fin (CD.m' + 1)} {nn : ℕ}
    (h : CA.disc.FirstHitAt CD.c x j nn) :
    τ.sface S (L.pt (M.α (CD.c j))) = τ.sface S (L.pt x) := by
  obtain ⟨hend, hmin⟩ := h
  have key : ∀ k ≤ nn, τ.sface S (L.pt ((CA.disc.φ ^ k) x)) = τ.sface S (L.pt x) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [pow_succ', Perm.mul_apply, CD.sface_pt_φ L hS (fun j' => hmin k (by omega) j')]
      exact ih (by omega)
  have := key nn le_rfl
  rw [hend] at this
  exact this

 
noncomputable def liftD : D ⊕ (Fin (CD.m' + 1) × Bool) → τ.SFace S
  | Sum.inl d => τ.sface S (L.pt d)
  | Sum.inr (i, false) => τ.sface S (L.pt (CA.disc.σ (CD.c (i - 1))))
  | Sum.inr (i, true) => τ.sface S (L.pt (CA.disc.σ (CD.c i)))

lemma liftD_φ (hS : S.IsSimple) (y : D ⊕ (Fin (CD.m' + 1) × Bool)) :
    CD.liftD L ((CA.disc.addApex CD.m' CD.c).φ y) = CD.liftD L y := by
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  rcases y with d | ⟨i, _ | _⟩
  · by_cases hd : ∃ i, d = M.α (CD.c i)
    · obtain ⟨i, rfl⟩ := hd
      rw [show M.α (CD.c i) = CA.disc.α (CD.c i) from rfl, addApex_φ_inl_αc CA.disc hc i]
      show τ.sface S (L.pt (CA.disc.σ (CD.c (i - 1)))) = τ.sface S (L.pt (M.α (CD.c i)))
      obtain ⟨nn, hnn⟩ := CD.hseg (i - 1)
      rw [sub_add_cancel] at hnn
      exact (CD.sface_pt_firstHitAt L hS hnn).symm
    · push Not at hd
      rw [addApex_φ_inl_of CA.disc (fun i h => hd i h)]
      exact CD.sface_pt_φ L hS hd
  · rw [addApex_φ_inr_false CA.disc]
    rfl
  · rw [addApex_φ_inr_true CA.disc hc]
    rfl

 
noncomputable def faceLift (hS : S.IsSimple) : (CA.disc.addApex CD.m' CD.c).Face → τ.SFace S :=
  Quotient.lift (CD.liftD L) (fun _ _ hab => TorusCoords.strip_sameCycle_inv (CD.liftD_φ L hS) hab)

lemma faceLift_face (hS : S.IsSimple) (y : D ⊕ (Fin (CD.m' + 1) × Bool)) :
    CD.faceLift L hS ((CA.disc.addApex CD.m' CD.c).face y) = CD.liftD L y := rfl

 
lemma faceLift_corner (hS : S.IsSimple) (y : D ⊕ (Fin (CD.m' + 1) × Bool))
    (hy : (CA.disc.addApex CD.m' CD.c).vert y ≠ CA.disc.apexVertex CD.m' CD.c) :
    ∃ x : D, (CA.disc.addApex CD.m' CD.c).vert y = CA.disc.apexIncl CD.c (CA.disc.vert x) ∧
      τ.SAt S (CD.faceLift L hS ((CA.disc.addApex CD.m' CD.c).cornerFace y)) (L.pt x) := by
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  rcases y with d | ⟨i, _ | _⟩
  · refine ⟨d, addApex_vert_inl CA.disc hc d, Or.inr ?_⟩
    rw [cornerFace_eq, addApex_α_inl, faceLift_face]
    show τ.sface S (L.pt (M.α d)) = τ.sface S (τ.cover.α (L.pt d))
    rw [L.cover_α_pt]
  · refine ⟨CA.disc.σ (CD.c i), ?_, Or.inl ?_⟩
    · rw [addApex_vert_inr_false CA.disc hc, addApex_vert_inl CA.disc hc, CA.disc.vert_σ]
    · rw [cornerFace, addApex_σ_inr_false CA.disc hc, faceLift_face]
      rfl
  · exact absurd (addApex_vert_inr_true CA.disc i) hy

 
theorem faceLift_adj (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    {F F' : (CA.disc.addApex CD.m' CD.c).Face} (h : (CD.K hMs hZ).faceGraph.Adj F F') :
    CD.faceLift L hS F = CD.faceLift L hS F' ∨
      (τ.stripGraph S).Adj (CD.faceLift L hS F) (CD.faceLift L hS F') := by
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  obtain ⟨-, c₁, c₂, hv, hω, rfl, rfl⟩ := h
  have hω₁ : (CA.disc.addApex CD.m' CD.c).vert c₁ ≠ CA.disc.apexVertex CD.m' CD.c := hω
  have hω₂ : (CA.disc.addApex CD.m' CD.c).vert c₂ ≠ CA.disc.apexVertex CD.m' CD.c := by
    rw [← hv]; exact hω
  obtain ⟨x₁, hx₁, hX₁⟩ := CD.faceLift_corner L hS c₁ hω₁
  obtain ⟨x₂, hx₂, hX₂⟩ := CD.faceLift_corner L hS c₂ hω₂
  have hxx : CA.disc.vert x₁ = CA.disc.vert x₂ :=
    CA.disc.apexIncl_injective hc (hx₁.symm.trans (hv.trans hx₂))
  by_cases heq : CD.faceLift L hS ((CA.disc.addApex CD.m' CD.c).cornerFace c₁) =
      CD.faceLift L hS ((CA.disc.addApex CD.m' CD.c).cornerFace c₂)
  · exact Or.inl heq
  · exact Or.inr ⟨heq, L.pt x₁, L.pt x₂, L.sameSV hxx, hX₁, hX₂⟩

 
theorem exists_strip_walk (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    {F F' : (CA.disc.addApex CD.m' CD.c).Face} (w : (CD.K hMs hZ).faceGraph.Walk F F') :
    ∃ w' : (τ.stripGraph S).Walk (CD.faceLift L hS F) (CD.faceLift L hS F'),
      w'.length ≤ w.length := by
  induction w with
  | nil => exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
  | cons hadj _ ih =>
    obtain ⟨w', hw'⟩ := ih
    rcases CD.faceLift_adj L hS hMs hZ hadj with heq | hadj'
    · refine ⟨w'.copy heq.symm rfl, ?_⟩
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons]
      omega
    · refine ⟨SimpleGraph.Walk.cons hadj' w', ?_⟩
      rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons]
      omega

 
theorem exists_strip_walk_faceDist (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (F F' : (CA.disc.addApex CD.m' CD.c).Face) :
    ∃ w' : (τ.stripGraph S).Walk (CD.faceLift L hS F) (CD.faceLift L hS F'),
      w'.length ≤ (CD.K hMs hZ).faceDist F F' := by
  obtain ⟨w, hw⟩ := (CD.K hMs hZ).faceGraph_connected.exists_walk_length_eq_dist F F'
  obtain ⟨w', hw'⟩ := CD.exists_strip_walk L hS hMs hZ w
  exact ⟨w', hw'.trans (le_of_eq hw)⟩

 
theorem faceLift_gap (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (j : Fin (CD.m' + 1)) :
    CD.faceLift L hS ((CD.K hMs hZ).gap j) = τ.sface S (L.pt (CA.disc.σ (CD.c (-j - 1)))) := by
  show CD.faceLift L hS ((CA.disc.addApex CD.m' CD.c).cornerFace
    ((CA.disc.apexDisc (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB CD.hseg).tDart j)) = _
  rw [apexDisc_cornerFace_tDart, faceLift_face]
  rfl

 
theorem faceLift_gap' (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (j : Fin (CD.m' + 1)) :
    CD.faceLift L hS ((CD.K hMs hZ).gap j) = τ.sface S (τ.cover.α (L.pt (CD.c (-j)))) := by
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  have e1 : (CD.K hMs hZ).gap j = (CA.disc.addApex CD.m' CD.c).face (Sum.inr (-j - 1, true)) :=
    apexDisc_cornerFace_tDart CA.disc (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB
      CD.hseg j
  have e2 : (CA.disc.addApex CD.m' CD.c).face (Sum.inr (-j - 1, true)) =
      (CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α (CD.c (-j)))) := by
    have h1 := (CA.disc.addApex CD.m' CD.c).face_φ (Sum.inr (-j, false))
    rw [addApex_φ_inr_false CA.disc] at h1
    have h2 := (CA.disc.addApex CD.m' CD.c).face_φ (Sum.inl (M.α (CD.c (-j))))
    rw [show M.α (CD.c (-j)) = CA.disc.α (CD.c (-j)) from rfl, addApex_φ_inl_αc CA.disc hc] at h2
    rw [h1]
    exact h2
  rw [e1, e2, faceLift_face]
  show τ.sface S (L.pt (M.α (CD.c (-j)))) = _
  rw [L.cover_α_pt]

end CylDisc

end GNW.CMap
end Source_TorusFiveRedBlueLift

section Source_TorusFiveRedBlueCyl
open Equiv Function


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

section CylPot

variable {τ : M.TorusCoords}

 
theorem rbc_cylPot (hZ : S.cut.IsSphere) (hτ : τ.IsGood) (hS : S.IsSimple)
    {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    {d : ℤ} (hd : τ.cls A - τ.cls B = d • τ.curveCls S) :
    ∃ g : S.cut.Face → ℤ,
      (∀ x, g (S.cut.cornerFace (S.cut.σ x)) =
        g (S.cut.cornerFace x) + (M.flow A (S.cut.σ x) - M.flow B (S.cut.σ x))) ∧
      g S.hOut - g S.hIn = d := by
  classical
  have hSNB : ((n + 1 : ℕ) : ℤ) = det (τ.cls B) (τ.curveCls S) := hSN.trans hSB.symm
  obtain ⟨nAB, hnAB⟩ : ∃ nAB : D → ℤ, ∀ x, nAB x = ind A x - ind B x := ⟨_, fun _ => rfl⟩
  have hflowAB : ∀ x, M.flowN nAB x = M.flow A x - M.flow B x := by
    intro x
    simp only [CMap.flowN, hnAB, CMap.flow, CMap.ind]
    ring
  have hbal : S.cut.BalancedN nAB := by
    intro v
    obtain ⟨d0, rfl⟩ := S.cut.vert_surjective v
    have hF : ∀ x, S.cut.flowN nAB x = M.flow A x - M.flow B x := fun x => hflowAB x
    simp only [hF, Finset.sum_sub_distrib]
    by_cases hv : ∃ i, M.vert d0 = S.vertex i
    · obtain ⟨i, hi⟩ := hv
      have hsA := hb_sum_sector hτ hA hSN i
      have hsB := hb_sum_sector hτ hB hSNB i
      have hvA := hb_sum_vertex hA (S.vertex i)
      have hvB := hb_sum_vertex hB (S.vertex i)
      by_cases hs : d0 ∈ S.sector i
      · have e : Finset.univ.filter (fun x => S.cut.vert x = S.cut.vert d0) = S.sector i := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(VFCurve.cut_vert_eq_outC_iff hS i d0).2 hs]
          exact VFCurve.cut_vert_eq_outC_iff hS i x
        rw [e, hsA, hsB, sub_self]
      · have e : Finset.univ.filter (fun x => S.cut.vert x = S.cut.vert d0) =
            (Finset.univ.filter fun x => M.vert x = S.vertex i).filter
              (fun x => x ∉ S.sector i) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(VFCurve.cut_vert_eq_inC_iff hS i d0).2 ⟨hi, hs⟩]
          exact VFCurve.cut_vert_eq_inC_iff hS i x
        have hsec : (Finset.univ.filter fun x => M.vert x = S.vertex i).filter
            (fun x => x ∈ S.sector i) = S.sector i := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨VFCurve.mem_sector_vert h, h⟩⟩
        have hsplit : ∀ C : Finset D,
            ∑ x ∈ (Finset.univ.filter fun x => M.vert x = S.vertex i).filter
              (fun x => x ∉ S.sector i), M.flow C x =
            ∑ x ∈ Finset.univ.filter (fun x => M.vert x = S.vertex i), M.flow C x -
              ∑ x ∈ S.sector i, M.flow C x := by
          intro C
          rw [← Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter fun x => M.vert x = S.vertex i) (fun x => x ∈ S.sector i), hsec]
          ring
        rw [e, hsplit, hsplit, hvA, hvB, hsA, hsB]
        ring
    · push Not at hv
      have e : Finset.univ.filter (fun x => S.cut.vert x = S.cut.vert d0) =
          Finset.univ.filter (fun x => M.vert x = M.vert d0) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [eq_comm, VFCurve.cut_vert_eq_iff_of_not hv x, eq_comm]
      rw [e, hb_sum_vertex hA, hb_sum_vertex hB, sub_self]
  obtain ⟨g, hg⟩ := S.cut.exists_facePot_of_sphere hZ hbal
  have hg2 : ∀ x, g (S.cut.face (M.α x)) = g (S.cut.face x) + M.flowN nAB x :=
    (facePot_iff g (S.cut.flowN nAB)).1 hg
  refine ⟨g, fun x => (hg x).trans (congrArg (g (S.cut.cornerFace x) + ·) (hflowAB (S.cut.σ x))), ?_⟩
  have hpair := VFCurve.pairN_eq_of_cut_pot S τ hS nAB g hg2
  have hpAB : τ.pairN nAB = τ.cls A - τ.cls B := by
    rw [τ.cls_eq_pairN, τ.cls_eq_pairN]
    unfold TorusCoords.pairN
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [hnAB, sub_smul]
  rw [hpAB, hd] at hpair
  have hC : τ.curveCls S ≠ 0 := by
    intro h
    rw [h] at hSN
    simp only [det, Prod.snd_zero, Prod.fst_zero, mul_zero, sub_zero] at hSN
    omega
  have h0 : (d - (g (S.cut.cornerFace (S.outC 0)) - g (S.cut.cornerFace (S.inC 0)))) •
      τ.curveCls S = 0 := by
    rw [sub_smul, hpair, sub_self]
  rcases smul_eq_zero.1 h0 with h | h
  · show g (S.cut.cornerFace (S.outC 0)) - g (S.cut.cornerFace (S.inC 0)) = d
    linarith
  · exact absurd h hC

 
theorem rbc_bL (hZ : S.cut.IsSphere) (hτ : τ.IsGood) (hS : S.IsSimple)
    {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    {d : ℤ} (hd : τ.cls A - τ.cls B = d • τ.curveCls S) (hd0 : 0 < d)
    (CA : CylArc S) (hpos : CA.APos A) : CA.bL = S.hIn := by
  have hSNB : ((n + 1 : ℕ) : ℤ) = det (τ.cls B) (τ.curveCls S) := hSN.trans hSB.symm
  obtain ⟨g, hgc, hgd⟩ := rbc_cylPot hZ hτ hS hA hB hSN hSB hd
  have hmono : ∀ k : Fin (CA.m + 1),
      g (S.cut.cornerFace (CA.arc.inC 0)) ≤ g (S.cut.cornerFace (CA.arc.outC k)) := by
    intro k
    induction k using Fin.induction with
    | zero => exact hb_arc_step hτ hS CA hA hB hSN hSNB hpos g hgc 0
    | succ i ih =>
      have h2 := hb_arc_step hτ hS CA hA hB hSN hSNB hpos g hgc i.succ
      rw [← CA.arc.same_face i] at h2
      linarith
  have hLR : g CA.bL ≤ g CA.bR := by
    have h := hmono (Fin.last CA.m)
    rwa [CA.arc.start, CA.arc.stop] at h
  rcases CA.holes with ⟨hL, hR⟩ | ⟨hL, -⟩
  · exfalso
    rw [hL, hR] at hLR
    linarith
  · exact hL

end CylPot

 

namespace TorusCoords

variable {τ : M.TorusCoords}

 
lemma rbc_face_σ {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ) (w : D) (z : ℤ × ℤ) :
    ψ (τ.cover.face (M.σ w, z)) = ψ (τ.cover.face (w, z)) + M.flow C w := by
  have h := hC.rot (M.σ.symm w, z)
  simp only [Equiv.apply_symm_apply] at h
  have e1 : τ.cover.cornerFace (w, z) = τ.cover.face (M.σ w, z) := rfl
  have e2 : τ.cover.cornerFace (M.σ.symm w, z) = τ.cover.face (w, z) := by
    show τ.cover.face (τ.cover.σ (M.σ.symm w, z)) = _
    rw [cover_σ_apply, Equiv.apply_symm_apply]
  rw [e1, e2] at h
  exact h

 
lemma rbc_face_α {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ) (p : D × ℤ × ℤ) :
    ψ (τ.cover.face (τ.cover.α p)) = ψ (τ.cover.face p) + M.flow C p.1 := by
  rw [← τ.cover.cornerFace_eq]
  show ψ (τ.cover.face (τ.cover.σ p)) = _
  rw [cover_σ_apply]
  exact rbc_face_σ hC p.1 p.2

 
lemma rbc_sector {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ)
    (hpos : PosCross S C) (i : Fin (n + 1)) (z : ℤ × ℤ) :
    ψ (τ.cover.face (M.σ (S.outC i), z)) = ψ (τ.cover.face (M.σ (S.inC i), z)) + 1 := by
  rw [← S.pow_sectorLen i]
  have hP : ψ (τ.cover.cornerFace ((M.σ ^ S.sectorLen i) (S.inC i), z)) =
      ψ (τ.cover.cornerFace (S.inC i, z)) +
      ∑ j ∈ Finset.range (S.sectorLen i), M.flow C ((M.σ ^ (j + 1)) (S.inC i)) :=
    potential_pow' (π := M.σ) (G := fun c => ψ (τ.cover.cornerFace (c, z)))
      (h := M.flow C) (fun c => hC.rot (c, z)) _ _
  rw [← S.sum_sector (M.flow C) i, hpos i] at hP
  exact hP

variable {A B : Finset D} {ψA ψB : τ.cover.Face → ℤ} {g : S.cut.Face → ℤ}

 
def rbcG (ψA ψB : τ.cover.Face → ℤ) (g : S.cut.Face → ℤ) (p : D × ℤ × ℤ) : ℤ :=
  ψA (τ.cover.face p) - ψB (τ.cover.face p) - g (S.cut.face p.1)

lemma rbcG_α (hA : τ.IsHeight A ψA) (hB : τ.IsHeight B ψB)
    (hg : ∀ x, g (S.cut.cornerFace (S.cut.σ x)) =
      g (S.cut.cornerFace x) + (M.flow A (S.cut.σ x) - M.flow B (S.cut.σ x)))
    (p : D × ℤ × ℤ) : rbcG (S := S) ψA ψB g (τ.cover.α p) = rbcG (S := S) ψA ψB g p := by
  have hg2 : ∀ x, g (S.cut.face (M.α x)) = g (S.cut.face x) + (M.flow A x - M.flow B x) :=
    (facePot_iff g (fun x => M.flow A x - M.flow B x)).1 hg
  unfold rbcG
  rw [rbc_face_α hA, rbc_face_α hB, cover_α_apply, hg2]
  ring

lemma rbcG_σ (hS : S.IsSimple) (hA : τ.IsHeight A ψA) (hB : τ.IsHeight B ψB)
    (hpA : PosCross S A) (hpB : PosCross S B)
    (hg : ∀ x, g (S.cut.cornerFace (S.cut.σ x)) =
      g (S.cut.cornerFace x) + (M.flow A (S.cut.σ x) - M.flow B (S.cut.σ x)))
    (x : D) (z : ℤ × ℤ) :
    rbcG (S := S) ψA ψB g (S.cut.σ x, z) = rbcG (S := S) ψA ψB g (x, z) := by
  have hg' : ∀ w, g (S.cut.face (S.cut.σ w)) = g (S.cut.face w) + (M.flow A w - M.flow B w) := by
    intro w
    have h := hg (S.cut.σ.symm w)
    rw [Equiv.apply_symm_apply] at h
    have e1 : S.cut.cornerFace w = S.cut.face (S.cut.σ w) := rfl
    have e2 : S.cut.cornerFace (S.cut.σ.symm w) = S.cut.face w := by
      show S.cut.face (S.cut.σ (S.cut.σ.symm w)) = _
      rw [Equiv.apply_symm_apply]
    rw [e1, e2] at h
    exact h
  unfold rbcG
  rw [hg']
  by_cases hx : ∃ i, x = S.inC i ∨ x = S.outC i
  · obtain ⟨i, rfl | rfl⟩ := hx
    · rw [VFCurve.cut_σ_inC hS]
      have hAs := rbc_sector hA hpA i z
      have hBs := rbc_sector hB hpB i z
      have hA1 := rbc_face_σ hA (S.inC i) z
      have hB1 := rbc_face_σ hB (S.inC i) z
      show ψA (τ.cover.face (M.σ (S.outC i), z)) - ψB (τ.cover.face (M.σ (S.outC i), z)) -
        (g (S.cut.face (S.inC i)) + (M.flow A (S.inC i) - M.flow B (S.inC i))) =
        ψA (τ.cover.face (S.inC i, z)) - ψB (τ.cover.face (S.inC i, z)) - g (S.cut.face (S.inC i))
      linarith
    · rw [VFCurve.cut_σ_outC hS]
      have hAs := rbc_sector hA hpA i z
      have hBs := rbc_sector hB hpB i z
      have hA1 := rbc_face_σ hA (S.outC i) z
      have hB1 := rbc_face_σ hB (S.outC i) z
      show ψA (τ.cover.face (M.σ (S.inC i), z)) - ψB (τ.cover.face (M.σ (S.inC i), z)) -
        (g (S.cut.face (S.outC i)) + (M.flow A (S.outC i) - M.flow B (S.outC i))) =
        ψA (τ.cover.face (S.outC i, z)) - ψB (τ.cover.face (S.outC i, z)) - g (S.cut.face (S.outC i))
      linarith
  · push Not at hx
    rw [VFCurve.cut_σ_of_ne (fun i => hx i)]
    have hA1 := rbc_face_σ hA x z
    have hB1 := rbc_face_σ hB x z
    show ψA (τ.cover.face (M.σ x, z)) - ψB (τ.cover.face (M.σ x, z)) -
      (g (S.cut.face x) + (M.flow A x - M.flow B x)) =
      ψA (τ.cover.face (x, z)) - ψB (τ.cover.face (x, z)) - g (S.cut.face x)
    linarith

 
theorem rbcG_cylReach (hS : S.IsSimple) (hA : τ.IsHeight A ψA) (hB : τ.IsHeight B ψB)
    (hpA : PosCross S A) (hpB : PosCross S B)
    (hg : ∀ x, g (S.cut.cornerFace (S.cut.σ x)) =
      g (S.cut.cornerFace x) + (M.flow A (S.cut.σ x) - M.flow B (S.cut.σ x)))
    {p q : D × ℤ × ℤ} (h : τ.CylReach S p q) :
    rbcG (S := S) ψA ψB g q = rbcG (S := S) ψA ψB g p := by
  induction h with
  | refl => rfl
  | tail _ hst ih =>
    rename_i y w _
    rcases hst with rfl | rfl
    · rw [rbcG_σ hS hA hB hpA hpB hg]; exact ih
    · rw [rbcG_α hA hB hg]; exact ih

end TorusCoords

end GNW.CMap
end Source_TorusFiveRedBlueCyl

section Source_TorusSixDisc
open Equiv Function
end Source_TorusSixDisc
