import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part073
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part074
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusSixArcFace
open Equiv Function


namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

namespace SixData

variable {E : SixData τ}

namespace ArcCtx

variable (C : E.ArcCtx)
include C

 
lemma q_α {q : D × ℤ × ℤ} (hq : q.1 ∈ C.Q) :
    C.hQ (τ.sface E.S (τ.cover.α q)).1 = C.hQ (τ.sface E.S q).1 + 1 := by
  obtain ⟨d, z⟩ := q
  have hd : d ∈ C.Q := hq
  have h : C.hQ (τ.cover.cornerFace (M.σ (M.σ.symm d), z)) =
      C.hQ (τ.cover.cornerFace (M.σ.symm d, z)) + M.flow C.Q (M.σ (M.σ.symm d)) :=
    C.hQh.rot (M.σ.symm d, z)
  rw [Equiv.apply_symm_apply] at h
  have e1 : τ.cover.cornerFace (d, z) = (τ.sface E.S (τ.cover.α (d, z))).1 :=
    τ.cover.cornerFace_eq (d, z)
  have e2 : τ.cover.cornerFace (M.σ.symm d, z) = (τ.sface E.S (d, z)).1 := by
    show τ.cover.face (M.σ (M.σ.symm d), z) = τ.cover.face (d, z)
    rw [Equiv.apply_symm_apply]
  have e3 : M.flow C.Q d = 1 := by
    simp [CMap.flow, hd, C.hQf.α_not_mem d hd]
  rw [e1, e2, e3] at h
  exact h

 
lemma avail_start {r : D × ℤ × ℤ} (hr : τ.InStripD E.S r) {i : Fin (E.n + 1)}
    (hi : r.1 ∈ E.S.sector i) (hrQ : r.1 ∈ C.Q)
    (hP : τ.gR E.S E.a (τ.sface E.S (τ.cover.α r)) = τ.hR E.S E.a (τ.sface E.S (τ.cover.α r))) :
    ∃ (F X₁ : τ.SFace E.S) (u : D × ℤ × ℤ), τ.InStrip E.S F ∧
      τ.gR E.S E.a F = τ.fL E.S F ∧ C.hQ F.1 = τ.fL E.S F ∧ τ.AtV E.S F u ∧ τ.AtV E.S X₁ u ∧
      τ.fL E.S X₁ = τ.fL E.S F - 1 ∧ ∀ Y, τ.AtV E.S Y u → τ.fL E.S F ≤ τ.gR E.S E.a Y := by
  obtain ⟨k, hscf, -, hv⟩ := C.lcopy_vals hr hi
  have hHu : τ.AtV E.S (τ.sface E.S (τ.cover.α r)) r := ⟨r, sameSV_refl r, Or.inr rfl⟩
  have hLu : τ.AtV E.S (τ.sface E.S r) r := atV_sface r
  have hX : τ.AtV E.S (τ.lGap E.S k) r := by
    have h1 : τ.AtV E.S (τ.scf E.S (E.S.outC i, r.2)) (E.S.outC i, r.2) := atV_scf _
    rw [hscf] at h1
    exact AtV.congr (u := (E.S.outC i, r.2))
      (sameSV_of_cut_vert rfl ((VFCurve.cut_vert_eq_outC_iff E.hS i r.1).2 hi).symm) h1
  obtain ⟨hfH, hgH, hqH⟩ := hv _ hHu
  obtain ⟨-, -, hqL⟩ := hv _ hLu
  have hα := C.q_α hrQ
  have hlev := (C.hQlev r hrQ (hr.inStrip E.hS)).2
  have hmin := min_le_left (τ.fL E.S (τ.sface E.S (τ.cover.α r)))
    (τ.gR E.S E.a (τ.sface E.S (τ.cover.α r)))
  change τ.gR E.S E.a _ = min _ _ at hP
  change min _ _ = _ at hlev
  rw [← hP] at hlev hmin
  have hq1 : C.hQ (τ.sface E.S (τ.cover.α r)).1 = k + 1 := by
    rcases hqH with h | h <;> rcases hqL with h' | h' <;> omega
  have hf : τ.fL E.S (τ.sface E.S (τ.cover.α r)) = k + 1 := by
    rcases hfH with h | h <;> omega
  refine ⟨τ.sface E.S (τ.cover.α r), τ.lGap E.S k, r, hr.α.inStrip E.hS, by omega, by omega, hHu,
    hX, ?_, fun Y hY => ?_⟩
  · rw [C.f_lGap]; omega
  · have := (hv Y hY).2.1
    omega

 
lemma avail_stop {r : D × ℤ × ℤ} (hr : τ.InStripD E.S r) (hrQ : r.1 ∈ C.Q) {i : Fin (E.n + 1)}
    (hi : M.head r.1 = E.S.vertex i) :
    τ.gR E.S E.a (τ.sface E.S (τ.cover.α r)) = τ.hR E.S E.a (τ.sface E.S (τ.cover.α r)) := by
  have hn : (τ.cover.α r).1 ∉ E.S.sector i :=
    (C.hQf.of_flow_sum_one (K := E.S.sector i) (v := E.S.vertex i)
      (fun d hd => VFCurve.mem_sector_vert hd) (C.hQpos i)).2 _ hrQ hi
  have hv' : M.vert (τ.cover.α r).1 = E.S.vertex i := hi
  obtain ⟨k, -, -, hv⟩ := C.rcopy_vals hr.α hv' hn
  obtain ⟨hg, hf, -⟩ := hv _ (atV_sface (τ.cover.α r))
  have hle : τ.gR E.S E.a (τ.sface E.S (τ.cover.α r)) ≤ τ.fL E.S (τ.sface E.S (τ.cover.α r)) := by
    rcases hg with h | h <;> omega
  show _ = min _ _
  rw [min_eq_right hle]

 
lemma avail_step {a u : D × ℤ × ℤ} (ha : τ.InStripD E.S a) (haQ : a.1 ∈ C.Q)
    (hu : τ.InStripD E.S u) (huQ : u.1 ∈ C.Q) (hau : SameSV E.S (τ.cover.α a) u)
    (hPa : τ.gR E.S E.a (τ.sface E.S (τ.cover.α a)) ≠ τ.hR E.S E.a (τ.sface E.S (τ.cover.α a)))
    (hPu : τ.gR E.S E.a (τ.sface E.S (τ.cover.α u)) = τ.hR E.S E.a (τ.sface E.S (τ.cover.α u))) :
    ∃ (F X₁ : τ.SFace E.S) (u : D × ℤ × ℤ), τ.InStrip E.S F ∧
      τ.gR E.S E.a F = τ.fL E.S F ∧ C.hQ F.1 = τ.fL E.S F ∧ τ.AtV E.S F u ∧ τ.AtV E.S X₁ u ∧
      τ.fL E.S X₁ = τ.fL E.S F - 1 ∧ ∀ Y, τ.AtV E.S Y u → τ.fL E.S F ≤ τ.gR E.S E.a Y := by
  have hH'u : τ.AtV E.S (τ.sface E.S (τ.cover.α a)) u := AtV.congr hau (atV_sface _)
  have hL'u : τ.AtV E.S (τ.sface E.S a) u := AtV.congr hau (atV_sface_α a)
  have hHu : τ.AtV E.S (τ.sface E.S (τ.cover.α u)) u := ⟨u, sameSV_refl u, Or.inr rfl⟩
  have hH's : τ.InStrip E.S (τ.sface E.S (τ.cover.α a)) := ha.α.inStrip E.hS
  have hL's : τ.InStrip E.S (τ.sface E.S a) := ha.inStrip E.hS
  obtain ⟨hlevL, hlevH⟩ := C.hQlev a haQ hL's
  have hlevU := (C.hQlev u huQ (hu.inStrip E.hS)).2
  have hα := C.q_α haQ
  have hfg : τ.fL E.S (τ.sface E.S (τ.cover.α a)) < τ.gR E.S E.a (τ.sface E.S (τ.cover.α a)) := by
    by_contra hc
    push Not at hc
    exact hPa (min_eq_right hc).symm
  have hhH' : τ.hR E.S E.a (τ.sface E.S (τ.cover.α a)) = τ.fL E.S (τ.sface E.S (τ.cover.α a)) :=
    min_eq_left hfg.le
  rw [hhH'] at hlevH
  have hgY : ∀ Y, τ.AtV E.S Y u → τ.fL E.S (τ.sface E.S (τ.cover.α a)) ≤ τ.gR E.S E.a Y := by
    intro Y hY
    obtain ⟨h1, h2⟩ := abs_le.1 (C.g_atV hH's hH'u hY)
    omega
  have hL' : τ.fL E.S (τ.sface E.S a) = τ.fL E.S (τ.sface E.S (τ.cover.α a)) - 1 := by
    have hgL := hgY _ hL'u
    change min (τ.fL E.S (τ.sface E.S a)) (τ.gR E.S E.a (τ.sface E.S a)) = _ at hlevL
    rcases min_choice (τ.fL E.S (τ.sface E.S a)) (τ.gR E.S E.a (τ.sface E.S a)) with h | h <;>
      rw [h] at hlevL <;> omega
  have hgH := hgY _ hHu
  obtain ⟨hf1, hf2⟩ := abs_le.1 (C.f_atV hL's hL'u hHu)
  have hmH := min_le_left (τ.fL E.S (τ.sface E.S (τ.cover.α u)))
    (τ.gR E.S E.a (τ.sface E.S (τ.cover.α u)))
  change _ = min _ _ at hPu
  change min _ _ = _ at hlevU
  rw [← hPu] at hmH hlevU
  refine ⟨τ.sface E.S (τ.cover.α u), τ.sface E.S a, u, hu.α.inStrip E.hS, by omega, by omega, hHu,
    hL'u, by omega, fun Y hY => ?_⟩
  have := hgY Y hY
  omega

 
theorem exists_avail : ∃ (F X₁ : τ.SFace E.S) (u : D × ℤ × ℤ), τ.InStrip E.S F ∧
    τ.gR E.S E.a F = τ.fL E.S F ∧ C.hQ F.1 = τ.fL E.S F ∧ τ.AtV E.S F u ∧ τ.AtV E.S X₁ u ∧
    τ.fL E.S X₁ = τ.fL E.S F - 1 ∧ ∀ Y, τ.AtV E.S Y u → τ.fL E.S F ≤ τ.gR E.S E.a Y := by
  
  obtain ⟨o₀, ho₀s, ho₀Q⟩ : ∃ o ∈ E.S.sector (sIdx E.n 0), o ∈ C.Q := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ d ∈ E.S.sector (sIdx E.n 0), M.flow C.Q d = 1 := C.hQpos (sIdx E.n 0)
    have h2 : ∑ d ∈ E.S.sector (sIdx E.n 0), M.flow C.Q d ≤
        ∑ d ∈ E.S.sector (sIdx E.n 0), (0 : ℤ) :=
      Finset.sum_le_sum fun d hd => by
        have hd' := hcon d hd
        unfold CMap.flow
        split_ifs <;> simp_all
    rw [Finset.sum_const_zero] at h2
    omega
  
  obtain ⟨p, hp0, hpS⟩ : ∃ p : ℕ → D × ℤ × ℤ, p 0 = (o₀, τ.sPos E.S 0) ∧
      ∀ k, p (k + 1) = (M.famNext C.Q (p k).1, (τ.cover.α (p k)).2) :=
    ⟨fun k => (fun q : D × ℤ × ℤ => (M.famNext C.Q q.1, (τ.cover.α q).2))^[k]
      (o₀, τ.sPos E.S 0), rfl, fun k => Function.iterate_succ_apply' _ _ _⟩
  have hpQ : ∀ k, (p k).1 ∈ C.Q := by
    intro k
    induction k with
    | zero => rw [hp0]; exact ho₀Q
    | succ k ih => rw [hpS]; exact C.hQf.famNext_mem ih
  have hp1 : ∀ k, (p k).1 = (M.famNext C.Q)^[k] o₀ := by
    intro k
    induction k with
    | zero => rw [hp0]; rfl
    | succ k ih => rw [hpS, Function.iterate_succ_apply', ← ih]
  
  have hex : ∃ k, ∃ i, M.head (p k).1 = E.S.vertex i := by
    obtain ⟨N, hN0, hN⟩ := C.hQf.famNext_exists_period
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    refine ⟨N', sIdx E.n 0, ?_⟩
    have h1 := hN o₀ ho₀Q
    rw [Function.iterate_succ_apply', ← hp1] at h1
    rw [← C.hQf.vert_famNext (hpQ N'), h1]
    exact VFCurve.mem_sector_vert ho₀s
  obtain ⟨K, ⟨iK, hiK⟩, hKmin⟩ : ∃ K, (∃ i, M.head (p K).1 = E.S.vertex i) ∧
      ∀ j < K, ¬ ∃ i, M.head (p j).1 = E.S.vertex i := by
    classical
    exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hstep : ∀ j < K, SameSV E.S (τ.cover.α (p j)) (p (j + 1)) := by
    intro j hj
    have hn : ∀ i, M.vert (M.α (p j).1) ≠ E.S.vertex i := fun i h => hKmin j hj ⟨i, h⟩
    rw [hpS]
    exact sameSV_of_cut_vert rfl
      ((VFCurve.cut_vert_eq_iff_of_not hn _).2 (C.hQf.vert_famNext (hpQ j)).symm)
  
  have hD0 : τ.InStripD E.S (p 0) := by
    have h0 : τ.InStripD E.S (τ.sBase E.S) := Relation.ReflTransGen.refl
    have h1 : τ.InStripD E.S (τ.cover.α (τ.cover.α (E.S.outC (sIdx E.n 0), τ.sPos E.S 0))) :=
      h0.α
    rw [τ.cover.α_α] at h1
    rw [hp0]
    exact h1.cylReach (cylReach_of_sameSV (sameSV_of_cut_vert rfl
      ((VFCurve.cut_vert_eq_outC_iff E.hS (sIdx E.n 0) o₀).2 ho₀s).symm))
  have hD : ∀ k ≤ K, τ.InStripD E.S (p k) := by
    intro k
    induction k with
    | zero => intro _; exact hD0
    | succ k ih =>
      intro hk
      exact (ih (by omega)).α.cylReach (cylReach_of_sameSV (hstep k (by omega)))
  
  have hPK := C.avail_stop (hD K le_rfl) (hpQ K) hiK
  obtain ⟨k0, hk0, hk0min⟩ : ∃ k0, τ.gR E.S E.a (τ.sface E.S (τ.cover.α (p k0))) =
      τ.hR E.S E.a (τ.sface E.S (τ.cover.α (p k0))) ∧ ∀ j < k0,
      τ.gR E.S E.a (τ.sface E.S (τ.cover.α (p j))) ≠
        τ.hR E.S E.a (τ.sface E.S (τ.cover.α (p j))) := by
    classical
    have hex' : ∃ k, τ.gR E.S E.a (τ.sface E.S (τ.cover.α (p k))) =
        τ.hR E.S E.a (τ.sface E.S (τ.cover.α (p k))) := ⟨K, hPK⟩
    exact ⟨Nat.find hex', Nat.find_spec hex', fun j hj => Nat.find_min hex' hj⟩
  have hk0K : k0 ≤ K := by
    by_contra h
    exact hk0min K (by omega) hPK
  rcases Nat.eq_zero_or_pos k0 with h0 | hpos
  · subst h0
    have h0D := hD0
    rw [hp0] at h0D hk0
    exact C.avail_start h0D ho₀s ho₀Q hk0
  · obtain ⟨j, rfl⟩ : ∃ j, k0 = j + 1 := ⟨k0 - 1, by omega⟩
    exact C.avail_step (hD j (by omega)) (hpQ j) (hD (j + 1) hk0K) (hpQ (j + 1))
      (hstep j (by omega)) (hk0min j (by omega)) hk0

end ArcCtx

end SixData

end GNW.CMap.TorusCoords
end Source_TorusSixArcFace

section Source_TorusSixArcProj
open Equiv Function


namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

 

section ProjAux

variable {n : ℕ} {S : M.VFCurve n}

 
lemma proj_lGap_snd (hS : S.IsSimple) (k : ℤ) : (τ.lGap S k).2 = S.hOut := by
  show S.cut.face (M.α (S.outC (sIdx n k))) = S.cut.cornerFace (S.outC 0)
  rw [← VFCurve.cut_cornerFace_outC hS (sIdx n k) 0, CMap.cornerFace_eq, VFCurve.cut_α]

 
lemma proj_rGap_snd (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) : (τ.rGap S T k).2 = S.hIn := by
  show S.cut.face (M.σ (S.outC (sIdx n k))) = S.cut.cornerFace (S.inC 0)
  rw [← VFCurve.cut_cornerFace_inC hS (sIdx n k) 0, VFCurve.cut_cornerFace_inC_eq_face hS]

 
lemma proj_corner (hS : S.IsSimple) {X : τ.SFace S} {u : D × ℤ × ℤ}
    (hX : X.2 ≠ S.hOut ∧ X.2 ≠ S.hIn) (h : τ.AtV S X u) :
    ∃ q, SameSV S u q ∧ τ.scf S q = X ∧ τ.ccf S q = X := by
  obtain ⟨q, hq, hXq⟩ := h.cases
  have h2 : X.2 = S.cut.cornerFace q.1 := by
    rcases hXq with rfl | rfl
    · exact scf_snd q
    · exact ccf_snd q
  have hnc : ∀ i, q.1 ≠ S.inC i ∧ q.1 ≠ S.outC i := fun i =>
    ⟨fun hqi => hX.2 (by rw [h2, hqi]; exact VFCurve.cut_cornerFace_inC hS i 0),
      fun hqo => hX.1 (by rw [h2, hqo]; exact VFCurve.cut_cornerFace_outC hS i 0)⟩
  have he : τ.scf S q = τ.ccf S q := scf_eq_ccf hnc
  rcases hXq with rfl | rfl
  · exact ⟨q, hq, rfl, he.symm⟩
  · exact ⟨q, hq, he, rfl⟩

 
lemma proj_corner_of_not (X : τ.SFace S) {u : D × ℤ × ℤ} (hu : ∀ i, M.vert u.1 ≠ S.vertex i)
    (h : τ.AtV S X u) : ∃ q, SameSV S u q ∧ τ.scf S q = X ∧ τ.ccf S q = X := by
  obtain ⟨q, hq, hXq⟩ := h.cases
  have hqv : ∀ i, M.vert q.1 ≠ S.vertex i := fun i => by rw [← hq.vert]; exact hu i
  have he : τ.scf S q = τ.ccf S q := scf_eq_ccf (VFCurve.not_corner_of_vert_ne_all hqv)
  rcases hXq with rfl | rfl
  · exact ⟨q, hq, rfl, he.symm⟩
  · exact ⟨q, hq, he, rfl⟩

end ProjAux

 
lemma proj_up {Q K : Finset D} (hQ : M.IsFamily Q) {v : M.Vertex} (hK : ∀ d ∈ K, M.vert d = v)
    (h : ∑ d ∈ K, M.flow Q d = 1) : (∃ o ∈ Q, o ∈ K) ∧ ∀ e ∈ Q, M.α e ∉ K := by
  rw [flow_sum_eq_card_sub] at h
  have h1 := hQ.card_filter_out_le hK
  have hb : (K.filter fun d => M.α d ∈ Q).card = 0 := by omega
  obtain ⟨o, ho⟩ := Finset.card_pos.1 (by omega : 0 < (K.filter (· ∈ Q)).card)
  rw [Finset.mem_filter] at ho
  refine ⟨⟨o, ho.2, ho.1⟩, fun e he hαe => ?_⟩
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hb
  exact hb hαe (by rw [M.α_α']; exact he)

 
lemma proj_down {Q K : Finset D} (hQ : M.IsFamily Q) {v : M.Vertex} (hK : ∀ d ∈ K, M.vert d = v)
    (h : ∑ d ∈ K, M.flow Q d = -1) : (∀ o ∈ Q, o ∉ K) ∧ ∃ e ∈ Q, M.α e ∈ K := by
  rw [flow_sum_eq_card_sub] at h
  have h2 := hQ.card_filter_in_le hK
  have ha : (K.filter (· ∈ Q)).card = 0 := by omega
  obtain ⟨d, hd⟩ := Finset.card_pos.1 (by omega : 0 < (K.filter fun d => M.α d ∈ Q).card)
  rw [Finset.mem_filter] at hd
  refine ⟨fun o ho hoK => ?_, ⟨M.α d, hd.2, by rw [M.α_α']; exact hd.1⟩⟩
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at ha
  exact ha hoK ho

namespace SixData

variable {E : SixData τ}

namespace ArcCtx

variable (C : E.ArcCtx)
include C

 
theorem sum_flow_sector {P O : D × ℤ × ℤ} (hPO : SameSV E.S P O)
    (h : (∀ i, M.vert P.1 ≠ E.S.vertex i) ∨
      (∃ i, P.1 = E.S.outC i ∧ O.1 ∈ E.S.sector i) ∨
      (∃ i, O.1 = E.S.inC i ∧ M.vert P.1 = E.S.vertex i ∧ P.1 ∉ E.S.sector i ∧ P.1 ≠ E.S.inC i)) :
    ∑ d ∈ E.S.cut.sectorOf P.1 O.1, M.flow C.Q d =
      C.hQ (τ.ccf E.S O).1 - C.hQ (τ.scf E.S P).1 := by
  have hv : M.vert P.1 = M.vert O.1 := hPO.vert
  have hrot : ∀ c, C.hQ (τ.cover.cornerFace (M.σ c, P.2)) =
      C.hQ (τ.cover.cornerFace (c, P.2)) + M.flow C.Q (M.σ c) := fun c => C.hQh.rot (c, P.2)
  have hsum : ∀ {x y : D}, M.σ.SameCycle x y → ∑ d ∈ M.sectorOf x y, M.flow C.Q d =
      C.hQ (τ.cover.cornerFace (y, P.2)) - C.hQ (τ.cover.cornerFace (x, P.2)) := fun hxy =>
    M.sum_sectorOf_eq (f := M.flow C.Q) (Q := fun c => C.hQ (τ.cover.cornerFace (c, P.2))) hrot hxy
  have hO : (τ.ccf E.S O).1 = τ.cover.cornerFace (O.1, P.2) := by
    rw [ccf_fst]
    exact congrArg τ.cover.cornerFace (Prod.ext rfl hPO.1.symm)
  have hP : ∀ c, E.S.cut.σ P.1 = M.σ c → (τ.scf E.S P).1 = τ.cover.cornerFace (c, P.2) := by
    intro c hc
    show τ.cover.face (E.S.cut.σ P.1, P.2) = τ.cover.face (M.σ c, P.2)
    rw [hc]
  rw [hO]
  rcases h with hnot | ⟨i, hpo, ho⟩ | ⟨i, hoi, hpv, hps, hpi⟩
  · rw [VFCurve.cut_sectorOf_of_not hnot hv, hsum ((M.vert_eq_iff _ _).1 hv),
      hP P.1 (VFCurve.cut_σ_of_ne (VFCurve.not_corner_of_vert_ne_all hnot))]
  · have hc : E.S.cut.σ P.1 = M.σ (E.S.inC i) := by rw [hpo]; exact VFCurve.cut_σ_outC E.hS i
    rw [hpo, VFCurve.cut_sectorOf_outC_left E.hS i ho,
      hsum ((M.vert_eq_iff (E.S.inC i) O.1).1 (VFCurve.mem_sector_vert ho).symm), hP _ hc]
  · have hc : E.S.cut.σ P.1 = M.σ P.1 :=
      VFCurve.cut_σ_of_ne (VFCurve.not_corner_of_inC_part E.hS hpv hps hpi)
    rw [hoi, VFCurve.cut_sectorOf_inC_right E.hS i hpv hps hpi,
      hsum ((M.vert_eq_iff P.1 (E.S.inC i)).1 hpv), hP _ hc]

end ArcCtx

namespace StripArc

variable {C : E.ArcCtx}

lemma proj_one_le (A : E.StripArc C) : 1 ≤ A.m := by
  have := A.hp
  omega

 
lemma proj_snd_ne (A : E.StripArc C) {k : ℕ} (hk : k ≤ A.m) : (A.Z k).2 ≠ (A.Z (k + 1)).2 := by
  intro h
  have hm1 := A.proj_one_le
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · obtain ⟨j, hj⟩ := A.start
    have h1 : (A.Z 1).2 = E.S.hOut := by
      rw [show (A.Z 1).2 = (A.Z 0).2 from h.symm, hj, proj_lGap_snd E.hS]
    exact (A.hole 1 le_rfl hm1).1 h1
  · rcases Nat.lt_or_ge k A.m with hkm | hkm
    · have := A.face_inj k (k + 1) hk0 hk (by omega) (by omega) h
      omega
    · obtain rfl : k = A.m := le_antisymm hk hkm
      obtain ⟨j, hj⟩ := A.stop
      have h1 : (A.Z A.m).2 = E.S.hIn := by rw [h, hj, proj_rGap_snd E.hS]
      exact (A.hole A.m hm1 le_rfl).2 h1

 

lemma proj_corners (A : E.StripArc C) {k : ℕ} (hk : k ≤ A.m) :
    ∃ P O : D × ℤ × ℤ, SameSV E.S (A.V k) P ∧ SameSV E.S (A.V k) O ∧
      τ.scf E.S P = A.Z k ∧ τ.ccf E.S O = A.Z (k + 1) ∧
      ∑ d ∈ E.S.cut.sectorOf P.1 O.1, M.flow C.Q d = C.hQ (A.Z (k + 1)).1 - C.hQ (A.Z k).1 ∧
      (k = 0 → ∀ i, M.vert P.1 = E.S.vertex i → P.1 = E.S.outC i) ∧
      (k = A.m → ∀ i, M.vert O.1 = E.S.vertex i → O.1 = E.S.inC i) := by
  have hm1 := A.proj_one_le
  by_cases hv : ∀ i, M.vert (A.V k).1 ≠ E.S.vertex i
  · 
    obtain ⟨P, hP, hPZ, -⟩ := proj_corner_of_not (A.Z k) hv (A.atL k hk)
    obtain ⟨O, hO, -, hOZ⟩ := proj_corner_of_not (A.Z (k + 1)) hv (A.atR k hk)
    have hPv : ∀ i, M.vert P.1 ≠ E.S.vertex i := fun i => by rw [← hP.vert]; exact hv i
    refine ⟨P, O, hP, hO, hPZ, hOZ, ?_, fun _ i hi => absurd hi (hPv i),
      fun _ i hi => absurd (hO.vert.trans hi) (hv i)⟩
    have := C.sum_flow_sector (hP.symm.trans hO) (Or.inl hPv)
    rw [hOZ, hPZ] at this
    exact this
  push Not at hv
  obtain ⟨i, hi⟩ := hv
  have hk0m : k = 0 ∨ k = A.m := by
    by_contra hc
    push Not at hc
    exact A.inner k (Nat.pos_of_ne_zero hc.1) (lt_of_le_of_ne hk hc.2) i hi
  rcases hk0m with rfl | rfl
  · 
    have hsec := A.startS i hi
    have hr : τ.InStripD E.S (A.V 0) :=
      AtV.inStripD E.hS (A.inStrip 0 (Nat.zero_le _)) (A.atL 0 (Nat.zero_le _))
    have hP : SameSV E.S (A.V 0) (E.S.outC i, (A.V 0).2) :=
      sameSV_of_cut_vert rfl ((VFCurve.cut_vert_eq_outC_iff E.hS i _).2 hsec)
    obtain ⟨O, hO, -, hOZ⟩ := proj_corner E.hS (A.hole 1 le_rfl hm1) (A.atR 0 (Nat.zero_le _))
    obtain ⟨k0, hs0, -, hvals⟩ := C.lcopy_vals hr hsec
    obtain ⟨j, hj⟩ := A.start
    have h0 := (hvals (A.Z 0) (A.atL 0 (Nat.zero_le _))).2.2
    have h1 := (hvals (A.Z 1) (A.atR 0 (Nat.zero_le _))).2.2
    have hup : C.hQ (A.Z 1).1 = C.hQ (A.Z 0).1 + 1 := A.up 0 (Nat.zero_le _)
    have hZ0 : C.hQ (A.Z 0).1 = j := by rw [hj]; exact C.hQL j
    have hjk : j = k0 := by omega
    have hPZ : τ.scf E.S (E.S.outC i, (A.V 0).2) = A.Z 0 := by rw [hs0, hj, hjk]
    have hOs : O.1 ∈ E.S.sector i :=
      (VFCurve.cut_vert_eq_outC_iff E.hS i _).1
        (hO.cut_vert.symm.trans ((VFCurve.cut_vert_eq_outC_iff E.hS i _).2 hsec))
    refine ⟨(E.S.outC i, (A.V 0).2), O, hP, hO, hPZ, hOZ, ?_, fun _ i' hi' => ?_,
      fun h => absurd h (by omega)⟩
    · have := C.sum_flow_sector (hP.symm.trans hO) (Or.inr (Or.inl ⟨i, rfl, hOs⟩))
      rw [hOZ, hPZ] at this
      exact this
    · have : i = i' := E.hS.1 ((VFCurve.vert_outC E.S i).symm.trans hi')
      subst this
      rfl
  · 
    have hsec := A.stopS i hi
    have hr : τ.InStripD E.S (A.V A.m) :=
      AtV.inStripD E.hS (A.inStrip A.m (Nat.le_succ _)) (A.atL A.m le_rfl)
    have hcut : E.S.cut.vert (A.V A.m).1 = E.S.cut.vert (E.S.inC i) :=
      (VFCurve.cut_vert_eq_inC_iff E.hS i _).2 ⟨hi, hsec⟩
    have hO : SameSV E.S (A.V A.m) (E.S.inC i, (A.V A.m).2) := sameSV_of_cut_vert rfl hcut
    obtain ⟨P, hP, hPZ, -⟩ := proj_corner E.hS (A.hole A.m hm1 le_rfl) (A.atL A.m le_rfl)
    obtain ⟨k0, -, hc0, hvals⟩ := C.rcopy_vals hr hi hsec
    obtain ⟨j, hj⟩ := A.stop
    have h0 := (hvals (A.Z A.m) (A.atL A.m le_rfl)).2.2
    have h1 := (hvals (A.Z (A.m + 1)) (A.atR A.m le_rfl)).2.2
    have hdn := A.down A.m A.hp le_rfl
    have hZ : C.hQ (A.Z (A.m + 1)).1 = j + 1 := by rw [hj]; exact C.hQR j
    have hjk : j = k0 := by omega
    have hOZ : τ.ccf E.S (E.S.inC i, (A.V A.m).2) = A.Z (A.m + 1) := by rw [hc0, hj, hjk]
    have hPc := (VFCurve.cut_vert_eq_inC_iff E.hS i P.1).1 (hP.cut_vert.symm.trans hcut)
    have hPi : P.1 ≠ E.S.inC i := by
      intro h
      apply (A.hole A.m hm1 le_rfl).2
      rw [← hPZ, scf_snd, h]
      exact VFCurve.cut_cornerFace_inC E.hS i 0
    refine ⟨P, (E.S.inC i, (A.V A.m).2), hP, hO, hPZ, hOZ, ?_, fun h => absurd h.symm (by omega),
      fun _ i' hi' => ?_⟩
    · have := C.sum_flow_sector (hP.symm.trans hO) (Or.inr (Or.inr ⟨i, rfl, hPc.1, hPc.2, hPi⟩))
      rw [hOZ, hPZ] at this
      exact this
    · have : i = i' := E.hS.1 (show E.S.vertex i = E.S.vertex i' from hi')
      subst this
      rfl

 
theorem exists_cylArc (A : E.StripArc C) :
    ∃ CA : CylArc E.S, CA.bL = E.S.hOut ∧ CA.bR = E.S.hIn ∧
      ∃ p : ℕ, p < CA.m ∧ (∀ k : Fin (CA.m + 1), k.val ≤ p → CA.QUp C.Q k) ∧
        ∀ k : Fin (CA.m + 1), p < k.val → CA.QDown C.Q k := by
  have hm1 := A.proj_one_le
  choose P O hP hO hPZ hOZ hsum hstart hstop using
    fun k : Fin (A.m + 1) => A.proj_corners (Nat.lt_succ_iff.1 k.2)
  have hin : ∀ k : Fin (A.m + 1), E.S.cut.cornerFace (P k).1 = (A.Z k).2 := fun k => by
    rw [← hPZ k]
    exact (scf_snd _).symm
  have hout : ∀ k : Fin (A.m + 1), E.S.cut.cornerFace (O k).1 = (A.Z (k + 1)).2 := fun k => by
    rw [← hOZ k]
    exact (ccf_snd _).symm
  have hZ0 : (A.Z 0).2 = E.S.hOut := by
    obtain ⟨j, hj⟩ := A.start
    rw [hj, proj_lGap_snd E.hS]
  have hZm : (A.Z (A.m + 1)).2 = E.S.hIn := by
    obtain ⟨j, hj⟩ := A.stop
    rw [hj, proj_rGap_snd E.hS]
  have hinner : ∀ i : Fin A.m, E.S.cut.cornerFace (O i.castSucc).1 = (A.Z (i + 1)).2 :=
    fun i => hout i.castSucc
  let arc : E.S.cut.VFArc E.S.hOut E.S.hIn A.m :=
    { inC := fun k => (P k).1
      outC := fun k => (O k).1
      same_vertex := fun k => ((hP k).symm.trans (hO k)).2
      ne := fun k h => A.proj_snd_ne (Nat.lt_succ_iff.1 k.2)
        ((hin k).symm.trans ((congrArg E.S.cut.cornerFace h).trans (hout k)))
      start := (hin 0).trans hZ0
      stop := (hout (Fin.last A.m)).trans hZm
      same_face := fun i => (hinner i).trans (hin i.succ).symm }
  have hsimple : arc.IsSimple := by
    refine ⟨fun k k' h => ?_, fun i i' h => ?_, fun i => ?_, ?_⟩
    · apply Fin.ext
      exact A.vert_inj k k' (Nat.lt_succ_iff.1 k.2) (Nat.lt_succ_iff.1 k'.2)
        ((hP k).cut_vert.trans (h.trans (hP k').cut_vert.symm))
    · apply Fin.ext
      have hi := i.2
      have hi' := i'.2
      have := A.face_inj (i + 1) (i' + 1) (by omega) (by omega) (by omega) (by omega)
        ((hinner i).symm.trans (h.trans (hinner i')))
      omega
    · have hi := i.2
      have := A.hole (i + 1) (by omega) (by omega)
      exact ⟨fun h => this.1 ((hinner i).symm.trans h), fun h => this.2 ((hinner i).symm.trans h)⟩
    · exact fun h => VFCurve.cut_cornerFace_inC_ne_outC E.hS 0 0 h.symm
  refine ⟨⟨A.m, E.S.hOut, E.S.hIn, arc, hsimple, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_⟩, rfl, rfl, A.p,
    A.hp, ?_, ?_⟩
  · intro k hk0 hkm i h
    exact A.inner k hk0 hkm i ((hP k).vert.trans h)
  · intro i h
    exact Or.inr (Or.inl (hstart 0 rfl i h))
  · intro i h
    exact Or.inl (hstop (Fin.last A.m) rfl i h)
  · intro k hk
    have hs : ∑ d ∈ E.S.cut.sectorOf (P k).1 (O k).1, M.flow C.Q d = 1 := by
      rw [hsum k, A.up k hk]
      ring
    exact proj_up C.hQf (fun d hd => VFCurve.vert_eq_of_cut_vert_eq (E.S.cut.vert_of_mem_sectorOf hd))
      hs
  · intro k hk
    have hs : ∑ d ∈ E.S.cut.sectorOf (P k).1 (O k).1, M.flow C.Q d = -1 := by
      rw [hsum k, A.down k hk (Nat.lt_succ_iff.1 k.2)]
      ring
    exact proj_down C.hQf
      (fun d hd => VFCurve.vert_eq_of_cut_vert_eq (E.S.cut.vert_of_mem_sectorOf hd)) hs

end StripArc

end SixData

end GNW.CMap.TorusCoords
end Source_TorusSixArcProj

section Source_TorusSixArcStripCfg
open Equiv Function


namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

namespace SixData

variable {E : SixData τ}

namespace ArcCtx

 
structure Cfg (C : E.ArcCtx) where
  F : τ.SFace E.S
  hF : τ.InStrip E.S F
  hFg : τ.gR E.S E.a F = τ.fL E.S F
  hFq : C.hQ F.1 = τ.fL E.S F
  L : τ.Arm E.S (τ.fL E.S) (fun Z => ∃ k, Z = τ.lGap E.S k) F
  R : τ.Arm E.S (τ.gR E.S E.a) (fun Z => ∃ k, Z = τ.rGap E.S E.a k) F
  hL : 1 ≤ L.len
  free : ∀ Z, τ.AtV E.S Z (L.v 0) → τ.fL E.S F ≤ τ.gR E.S E.a Z

namespace Cfg

variable {C : E.ArcCtx} (X : C.Cfg)

 
def IsMin : Prop := ∀ Y : C.Cfg, X.L.len + X.R.len ≤ Y.L.len + Y.R.len

 
def withL (L' : τ.Arm E.S (τ.fL E.S) (fun Z => ∃ k, Z = τ.lGap E.S k) X.F) (hL' : 1 ≤ L'.len)
    (hv : L'.v 0 = X.L.v 0) : C.Cfg where
  F := X.F
  hF := X.hF
  hFg := X.hFg
  hFq := X.hFq
  L := L'
  R := X.R
  hL := hL'
  free := by rw [hv]; exact X.free

 
def withR (R' : τ.Arm E.S (τ.gR E.S E.a) (fun Z => ∃ k, Z = τ.rGap E.S E.a k) X.F) : C.Cfg where
  F := X.F
  hF := X.hF
  hFg := X.hFg
  hFq := X.hFq
  L := X.L
  R := R'
  hL := X.hL
  free := X.free

variable {X}

lemma IsMin.L_le (hX : X.IsMin)
    (L' : τ.Arm E.S (τ.fL E.S) (fun Z => ∃ k, Z = τ.lGap E.S k) X.F) (hL' : 1 ≤ L'.len)
    (hv : L'.v 0 = X.L.v 0) : X.L.len ≤ L'.len := by
  have := hX (X.withL L' hL' hv)
  simp only [withL] at this
  omega

lemma IsMin.R_le (hX : X.IsMin)
    (R' : τ.Arm E.S (τ.gR E.S E.a) (fun Z => ∃ k, Z = τ.rGap E.S E.a k) X.F) :
    X.R.len ≤ R'.len := by
  have := hX (X.withR R')
  simp only [withR] at this
  omega

variable (X)

 

lemma L_inStrip {i : ℕ} (hi : i ≤ X.L.len) : τ.InStrip E.S (X.L.P i) := X.L.inStrip X.hF i hi

lemma R_inStrip {j : ℕ} (hj : j ≤ X.R.len) : τ.InStrip E.S (X.R.P j) := X.R.inStrip X.hF j hj

lemma L_f {i : ℕ} (hi : i ≤ X.L.len) : τ.fL E.S (X.L.P i) = τ.fL E.S X.F - i := X.L.val i hi

lemma R_g {j : ℕ} (hj : j ≤ X.R.len) : τ.gR E.S E.a (X.R.P j) = τ.fL E.S X.F - j := by
  rw [X.R.val j hj, X.hFg]

 
lemma L_g {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ X.L.len) :
    τ.fL E.S X.F - i + 1 ≤ τ.gR E.S E.a (X.L.P i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have := X.free _ (X.L.atR 0 X.hL)
      push_cast
      linarith
    · have ih' := ih hpos (by omega)
      have hs := C.g_atV (X.L_inStrip (i := i) (by omega)) (X.L.atL i (by omega))
        (X.L.atR i (by omega))
      rw [abs_le] at hs
      push_cast
      linarith [hs.1, hs.2]

 
lemma R_f {j : ℕ} (hj : j ≤ X.R.len) : τ.fL E.S X.F - j ≤ τ.fL E.S (X.R.P j) := by
  have := X.R.bound X.hF (ψ := τ.fL E.S) (fun _ _ _ hX hXu hYu => C.f_atV hX hXu hYu) j hj
  rw [abs_le] at this
  linarith [this.1]

lemma L_q {i : ℕ} (hi : i ≤ X.L.len) : C.hQ (X.L.P i).1 = τ.fL E.S X.F - i := by
  have h1 := X.L.bound X.hF (ψ := fun Z => C.hQ Z.1) (fun _ _ _ _ hXu hYu => C.q_atV hXu hYu) i hi
  have h2 := C.q_le_h (X.L_inStrip hi)
  have h3 : τ.hR E.S E.a (X.L.P i) ≤ τ.fL E.S (X.L.P i) := min_le_left _ _
  rw [X.L_f hi] at h3
  rw [abs_le] at h1
  rw [X.hFq] at h1
  linarith [h1.1]

lemma R_q {j : ℕ} (hj : j ≤ X.R.len) : C.hQ (X.R.P j).1 = τ.fL E.S X.F - j := by
  have h1 := X.R.bound X.hF (ψ := fun Z => C.hQ Z.1) (fun _ _ _ _ hXu hYu => C.q_atV hXu hYu) j hj
  have h2 := C.q_le_h (X.R_inStrip hj)
  have h3 : τ.hR E.S E.a (X.R.P j) ≤ τ.gR E.S E.a (X.R.P j) := min_le_right _ _
  rw [X.R_g hj] at h3
  rw [abs_le] at h1
  rw [X.hFq] at h1
  linarith [h1.1]

lemma L_h {i : ℕ} (hi : i ≤ X.L.len) : τ.hR E.S E.a (X.L.P i) = τ.fL E.S X.F - i := by
  have h2 := C.q_le_h (X.L_inStrip hi)
  have h3 : τ.hR E.S E.a (X.L.P i) ≤ τ.fL E.S (X.L.P i) := min_le_left _ _
  rw [X.L_f hi] at h3
  rw [X.L_q hi] at h2
  linarith

lemma R_h {j : ℕ} (hj : j ≤ X.R.len) : τ.hR E.S E.a (X.R.P j) = τ.fL E.S X.F - j := by
  have h2 := C.q_le_h (X.R_inStrip hj)
  have h3 : τ.hR E.S E.a (X.R.P j) ≤ τ.gR E.S E.a (X.R.P j) := min_le_right _ _
  rw [X.R_g hj] at h3
  rw [X.R_q hj] at h2
  linarith

 
lemma F_ne_lGap (k : ℤ) : X.F ≠ τ.lGap E.S k := by
  intro h
  have h1 := C.g_lGap k
  have h2 := X.hFg
  rw [h, C.f_lGap] at h2
  linarith

 
lemma F_ne_rGap (k : ℤ) : X.F ≠ τ.rGap E.S E.a k := by
  intro h
  have h1 := C.f_rGap k
  have h2 := X.hFg
  rw [h, C.g_rGap] at h2
  linarith

lemma R_len_pos : 1 ≤ X.R.len := by
  by_contra h0
  have h0 : X.R.len = 0 := by omega
  obtain ⟨k, hk⟩ := X.R.last
  rw [h0, X.R.P0] at hk
  exact X.F_ne_rGap k hk

end Cfg

end ArcCtx

end SixData

end GNW.CMap.TorusCoords
end Source_TorusSixArcStripCfg
