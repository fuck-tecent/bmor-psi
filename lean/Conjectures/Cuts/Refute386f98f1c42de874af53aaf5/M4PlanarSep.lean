import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.Core
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4PlanarSep.Euler
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4PlanarSep.LiptonTarjan

/-!
# Module M4a: Planar Dart-Map Euler Formula & Lipton-Tarjan Separator Theorem

Owner: Builder C.
Provides:
1. `dartMap_euler_le`: Euler inequality `V - E + F ≤ 2 * C` for every finite dart map.
2. `lipton_tarjan_separator`: `2 * sqrt 2 * sqrt V` separator leaving components `≤ 2V/3`.
3. `recursive_planar_separation`: recursive `K0`-clustering deleting at most `Csep * V / sqrt K0`
   vertices and leaving all components of size at most `K0`.
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4PlanarSep

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

/-- Euler inequality for every finite combinatorial dart map. -/
theorem dartMap_euler_le (M : DartMap) :
    (Fintype.card M.V : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ) ≤
      2 * (M.numComponents : ℤ) :=
  dartMap_euler_le_internal M

/-- Lipton-Tarjan `2 * sqrt 2 * sqrt n` planar separator theorem for planar dart maps. -/
theorem lipton_tarjan_separator (M : DartMap) (hP : M.IsPlanar)
    (hpos : 0 < Fintype.card M.V) :
    ∃ S : Finset M.V,
      (S.card : ℝ) ≤ 2 * Real.sqrt 2 * Real.sqrt (Fintype.card M.V : ℝ) ∧
      ∀ C : Finset M.V, M.IsComponentAfterDelete S C →
        (C.card : ℝ) ≤ (2 : ℝ) / 3 * (Fintype.card M.V : ℝ) :=
  lipton_tarjan_separator_internal M hP hpos

section RecursiveSeparation

private lemma sameCompAfterDelete_symm (M : DartMap) (S : Finset M.V) {u v : M.V}
    (h : M.SameCompAfterDelete S u v) : M.SameCompAfterDelete S v u := by
  refine ⟨h.2.1, h.1, ?_⟩
  have hr := h.2.2
  clear h
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single ⟨hstep.2.1, hstep.1, dm_adj_symm M hstep.2.2⟩) ih

private lemma sameCompAfterDelete_trans (M : DartMap) (S : Finset M.V) {u v w : M.V}
    (h1 : M.SameCompAfterDelete S u v) (h2 : M.SameCompAfterDelete S v w) :
    M.SameCompAfterDelete S u w :=
  ⟨h1.1, h2.2.1, Relation.ReflTransGen.trans h1.2.2 h2.2.2⟩

private lemma one_sub_sqrt_two_thirds_pos : (0 : ℝ) < 1 - Real.sqrt ((2 : ℝ) / 3) := by
  have hlt : Real.sqrt ((2 : ℝ) / 3) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma Csep_pos : (0 : ℝ) < Csep := by
  dsimp only [Csep]
  exact div_pos (by positivity) one_sub_sqrt_two_thirds_pos

private lemma Csep_mul_denom :
    Csep * (1 - Real.sqrt ((2 : ℝ) / 3)) = 2 * Real.sqrt 2 := by
  dsimp only [Csep]
  exact div_mul_cancel₀ _ (ne_of_gt one_sub_sqrt_two_thirds_pos)

/-- Per-vertex deletion-budget potential for recursive planar separation at cluster cap `K0`. -/
private noncomputable def sepPhi (K0 n : ℕ) : ℝ :=
  if n ≤ K0 then 0
  else Csep / Real.sqrt (K0 : ℝ) - Csep * Real.sqrt ((2 : ℝ) / 3) / Real.sqrt (n : ℝ)

private lemma sepPhi_le_top (K0 n : ℕ) :
    sepPhi K0 n ≤ Csep / Real.sqrt (K0 : ℝ) := by
  dsimp only [sepPhi]
  split_ifs
  · exact div_nonneg (le_of_lt Csep_pos) (Real.sqrt_nonneg _)
  · have hnn : 0 ≤ Csep * Real.sqrt ((2 : ℝ) / 3) / Real.sqrt (n : ℝ) :=
      div_nonneg (mul_nonneg (le_of_lt Csep_pos) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    linarith

private lemma sepPhi_sub_step_eq (K0 n : ℕ) (hlt : K0 < n) :
    sepPhi K0 n - 2 * Real.sqrt 2 / Real.sqrt (n : ℝ) =
      Csep / Real.sqrt (K0 : ℝ) - Csep / Real.sqrt (n : ℝ) := by
  have hsum : Csep * Real.sqrt ((2 : ℝ) / 3) + 2 * Real.sqrt 2 = Csep := by
    linarith [Csep_mul_denom]
  have hnot : ¬ n ≤ K0 := by omega
  calc sepPhi K0 n - 2 * Real.sqrt 2 / Real.sqrt (n : ℝ)
      = Csep / Real.sqrt (K0 : ℝ) -
          (Csep * Real.sqrt ((2 : ℝ) / 3) + 2 * Real.sqrt 2) / Real.sqrt (n : ℝ) := by
        simp only [sepPhi, hnot, ↓reduceIte]
        ring
    _ = Csep / Real.sqrt (K0 : ℝ) - Csep / Real.sqrt (n : ℝ) := by rw [hsum]

private lemma sepPhi_sub_step_nonneg (K0 n : ℕ) (hK0 : 1 ≤ K0) (hlt : K0 < n) :
    0 ≤ sepPhi K0 n - 2 * Real.sqrt 2 / Real.sqrt (n : ℝ) := by
  rw [sepPhi_sub_step_eq K0 n hlt]
  have hK_pos : (0 : ℝ) < Real.sqrt (K0 : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < K0))
  have hle_sq : Real.sqrt (K0 : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (by omega : K0 ≤ n))
  have hdiv : Csep / Real.sqrt (n : ℝ) ≤ Csep / Real.sqrt (K0 : ℝ) :=
    div_le_div_of_nonneg_left (le_of_lt Csep_pos) hK_pos hle_sq
  linarith

private lemma sepPhi_child_le (K0 n m : ℕ) (hK0 : 1 ≤ K0) (hlt : K0 < n)
    (hm_le : (m : ℝ) ≤ (2 : ℝ) / 3 * (n : ℝ)) :
    sepPhi K0 m ≤ sepPhi K0 n - 2 * Real.sqrt 2 / Real.sqrt (n : ℝ) := by
  by_cases hmK : m ≤ K0
  · simp only [sepPhi, hmK, ↓reduceIte]
    exact sepPhi_sub_step_nonneg K0 n hK0 hlt
  · rw [sepPhi_sub_step_eq K0 n hlt]
    have hn_pos : (0 : ℝ) < Real.sqrt (n : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    have hm_pos : (0 : ℝ) < Real.sqrt (m : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m))
    have hsqrt_m : Real.sqrt (m : ℝ) ≤ Real.sqrt ((2 : ℝ) / 3) * Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      exact Real.sqrt_le_sqrt hm_le
    have hdiv : Csep / Real.sqrt (n : ℝ) ≤
        Csep * Real.sqrt ((2 : ℝ) / 3) / Real.sqrt (m : ℝ) := by
      rw [div_le_div_iff₀ hn_pos hm_pos]
      nlinarith [Csep_pos, hsqrt_m]
    simp only [sepPhi, hmK, ↓reduceIte]
    linarith

private theorem recursive_planar_separation_phi (K0 : ℕ) (hK0 : 1 ≤ K0) :
    ∀ (n : ℕ) (M : DartMap), M.IsPlanar → Fintype.card M.V = n →
      ∃ S : Finset M.V,
        (S.card : ℝ) ≤ (n : ℝ) * sepPhi K0 n ∧
        ∀ C : Finset M.V, M.IsComponentAfterDelete S C → C.card ≤ K0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M hP hn_card
    classical
    by_cases hsmall : n ≤ K0
    · refine ⟨∅, ?_, ?_⟩
      · simp only [Finset.card_empty, Nat.cast_zero, sepPhi, hsmall, ↓reduceIte, mul_zero, le_refl]
      · intro C _
        have hle : C.card ≤ n := by rw [← hn_card]; exact Finset.card_le_univ C
        omega
    · have hK_lt : K0 < n := by omega
      have hpos : 0 < Fintype.card M.V := by omega
      obtain ⟨S₀, hS₀_card, hS₀_comp⟩ := lipton_tarjan_separator_internal M hP hpos
      rw [hn_card] at hS₀_card
      let compOf (v : M.V) : Finset M.V :=
        Finset.univ.filter (fun w => M.SameCompAfterDelete S₀ v w)
      let Comps : Finset (Finset M.V) := (Finset.univ \ S₀).image compOf
      have hComps_isComp : ∀ C ∈ Comps, M.IsComponentAfterDelete S₀ C := by
        intro C hC
        rcases Finset.mem_image.mp hC with ⟨u, hu, rfl⟩
        have hu_notS : u ∉ S₀ := (Finset.mem_sdiff.mp hu).2
        have hu_self : M.SameCompAfterDelete S₀ u u :=
          ⟨hu_notS, hu_notS, Relation.ReflTransGen.refl⟩
        have hu_mem : u ∈ compOf u := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_self⟩
        refine ⟨⟨u, hu_mem⟩, u, hu_mem, fun v => ?_⟩
        simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
      have hComps_disj : Set.PairwiseDisjoint (Comps : Set (Finset M.V)) id := by
        intro C₁ hC₁ C₂ hC₂ hne
        dsimp only [Function.onFun, id]
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rcases Finset.mem_image.mp hC₁ with ⟨u₁, _, rfl⟩
        rcases Finset.mem_image.mp hC₂ with ⟨u₂, _, rfl⟩
        have h1 : M.SameCompAfterDelete S₀ u₁ v := (Finset.mem_filter.mp hv1).2
        have h2 : M.SameCompAfterDelete S₀ u₂ v := (Finset.mem_filter.mp hv2).2
        have h12 : M.SameCompAfterDelete S₀ u₁ u₂ :=
          sameCompAfterDelete_trans M S₀ h1 (sameCompAfterDelete_symm M S₀ h2)
        apply hne
        ext w
        simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hw => sameCompAfterDelete_trans M S₀ (sameCompAfterDelete_symm M S₀ h12) hw,
          fun hw => sameCompAfterDelete_trans M S₀ h12 hw⟩
      have hComps_sum_le : ∑ C ∈ Comps, C.card ≤ n := by
        have hbi : ∑ C ∈ Comps, C.card = (Comps.biUnion id).card :=
          (Finset.card_biUnion hComps_disj).symm
        rw [hbi, ← hn_card]
        exact Finset.card_le_univ _
      -- Apply the induction hypothesis to the induced planar submap of each component `C ∈ Comps`.
      have hsub : ∀ C : Finset M.V, C ∈ Comps →
          ∃ T : Finset M.V,
            (T.card : ℝ) ≤ (C.card : ℝ) * sepPhi K0 C.card ∧
            ∀ (S' : Finset M.V), T ⊆ S' →
              ∀ D : Finset M.V, M.IsComponentAfterDelete S' D → D ⊆ C → D.card ≤ K0 := by
        intro C hC_mem
        have hC_comp : M.IsComponentAfterDelete S₀ C := hComps_isComp C hC_mem
        have hC_le_23 : (C.card : ℝ) ≤ (2 : ℝ) / 3 * (n : ℝ) := by
          have := hS₀_comp C hC_comp
          rwa [hn_card] at this
        have hC_lt : C.card < n := by
          have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hlt_r : (C.card : ℝ) < (n : ℝ) := by linarith
          exact_mod_cast hlt_r
        obtain ⟨M_C, eC, hP_C, hadj_C⟩ := exists_induced_planar_submap M hP C
        have hMC_card : Fintype.card M_C.V = C.card := by
          rw [Fintype.card_congr eC, Fintype.card_coe]
        obtain ⟨S_C, hSC_card, hSC_comp⟩ := ih C.card hC_lt M_C hP_C hMC_card
        let T : Finset M.V := S_C.image (fun x => (eC x).1)
        refine ⟨T, ?_, ?_⟩
        · have hle : (T.card : ℝ) ≤ (S_C.card : ℝ) := by exact_mod_cast Finset.card_image_le
          exact le_trans hle hSC_card
        · intro S' hTS' D hD hDC
          rcases hD with ⟨_, u, huD, hiffD⟩
          have hnot_SC : ∀ (v : M.V) (hv : v ∈ D), eC.symm ⟨v, hDC hv⟩ ∉ S_C := by
            intro v hvD hmem
            have hv_notS' : v ∉ S' := ((hiffD v).mp hvD).2.1
            apply hv_notS'
            apply hTS'
            refine Finset.mem_image.mpr ⟨eC.symm ⟨v, hDC hvD⟩, hmem, ?_⟩
            rw [eC.apply_symm_apply]
          let u' : M_C.V := eC.symm ⟨u, hDC huD⟩
          let D' : Finset M_C.V :=
            Finset.univ.filter (fun x => M_C.SameCompAfterDelete S_C u' x)
          have hu'_self : M_C.SameCompAfterDelete S_C u' u' :=
            ⟨hnot_SC u huD, hnot_SC u huD, Relation.ReflTransGen.refl⟩
          have hD'_comp : M_C.IsComponentAfterDelete S_C D' := by
            have hu'_mem : u' ∈ D' := Finset.mem_filter.mpr ⟨Finset.mem_univ u', hu'_self⟩
            refine ⟨⟨u', hu'_mem⟩, u', hu'_mem, fun x => ?_⟩
            simp only [D', Finset.mem_filter, Finset.mem_univ, true_and]
          have hD_into : ∀ v : M.V, ∀ hv : v ∈ D, eC.symm ⟨v, hDC hv⟩ ∈ D' := by
            intro v hvD
            simp only [D', Finset.mem_filter, Finset.mem_univ, true_and]
            have hreach := ((hiffD v).mp hvD).2.2
            have hlift : ∀ w : M.V, Relation.ReflTransGen (M.AdjAvoid S') u w →
                ∀ hw : w ∈ D, M_C.SameCompAfterDelete S_C u' (eC.symm ⟨w, hDC hw⟩) := by
              intro w hw_reach
              induction hw_reach with
              | refl =>
                intro hw
                exact ⟨hnot_SC u huD, hnot_SC u hw, Relation.ReflTransGen.refl⟩
              | @tail a b hreach_a hstep ih_r =>
                intro hb
                have haD : a ∈ D := (hiffD a).mpr ⟨((hiffD u).mp huD).1, hstep.1, hreach_a⟩
                have ih_a := ih_r haD
                have hadj_ab : M_C.Adj (eC.symm ⟨a, hDC haD⟩) (eC.symm ⟨b, hDC hb⟩) := by
                  rw [hadj_C]
                  simpa using hstep.2.2
                have hstep_C : M_C.AdjAvoid S_C (eC.symm ⟨a, hDC haD⟩) (eC.symm ⟨b, hDC hb⟩) :=
                  ⟨hnot_SC a haD, hnot_SC b hb, hadj_ab⟩
                exact ⟨ih_a.1, hnot_SC b hb, Relation.ReflTransGen.tail ih_a.2.2 hstep_C⟩
            exact hlift v hreach hvD
          have hcard_le : D.card ≤ D'.card := by
            have h1 : D.card = D.attach.card := Finset.card_attach.symm
            rw [h1]
            refine Finset.card_le_card_of_injOn (fun v => eC.symm ⟨v.1, hDC v.2⟩) ?_ ?_
            · intro v _
              exact hD_into v.1 v.2
            · intro a _ b _ h
              have heq := eC.symm.injective h
              exact Subtype.ext (congrArg (fun x : {w : M.V // w ∈ C} => x.1) heq)
          exact le_trans hcard_le (hSC_comp D' hD'_comp)
      let fT (C : Finset M.V) : Finset M.V :=
        if h : C ∈ Comps then Classical.choose (hsub C h) else ∅
      let S : Finset M.V := S₀ ∪ Comps.biUnion fT
      refine ⟨S, ?_, ?_⟩
      · have hS_card_nat : S.card ≤ S₀.card + ∑ C ∈ Comps, (fT C).card :=
          le_trans (Finset.card_union_le S₀ (Comps.biUnion fT))
            (Nat.add_le_add_left Finset.card_biUnion_le _)
        have hS_card_r : (S.card : ℝ) ≤ (S₀.card : ℝ) + ∑ C ∈ Comps, ((fT C).card : ℝ) := by
          exact_mod_cast hS_card_nat
        have hsum_fT : ∑ C ∈ Comps, ((fT C).card : ℝ) ≤
            ∑ C ∈ Comps, (C.card : ℝ) * (sepPhi K0 n - 2 * Real.sqrt 2 / Real.sqrt (n : ℝ)) := by
          refine Finset.sum_le_sum (fun C hC => ?_)
          have hspec := Classical.choose_spec (hsub C hC)
          have hfT_eq : fT C = Classical.choose (hsub C hC) := by simp only [fT, hC, ↓reduceDIte]
          rw [hfT_eq]
          have hC_le_23 : (C.card : ℝ) ≤ (2 : ℝ) / 3 * (n : ℝ) := by
            have := hS₀_comp C (hComps_isComp C hC)
            rwa [hn_card] at this
          have hphi_le := sepPhi_child_le K0 n C.card hK0 hK_lt hC_le_23
          exact le_trans hspec.1 (mul_le_mul_of_nonneg_left hphi_le (Nat.cast_nonneg _))
        have hsum_pull :
            ∑ C ∈ Comps, (C.card : ℝ) * (sepPhi K0 n - 2 * Real.sqrt 2 / Real.sqrt (n : ℝ)) =
            (∑ C ∈ Comps, (C.card : ℝ)) * (sepPhi K0 n - 2 * Real.sqrt 2 / Real.sqrt (n : ℝ)) :=
          (Finset.sum_mul _ _ _).symm
        have hsum_C_le : ∑ C ∈ Comps, (C.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hComps_sum_le
        have hfac_nn : 0 ≤ sepPhi K0 n - 2 * Real.sqrt 2 / Real.sqrt (n : ℝ) :=
          sepPhi_sub_step_nonneg K0 n hK0 hK_lt
        have hn_sqrt_pos : (0 : ℝ) < Real.sqrt (n : ℝ) :=
          Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
        have hmul_div : (n : ℝ) * (2 * Real.sqrt 2 / Real.sqrt (n : ℝ)) =
            2 * Real.sqrt 2 * Real.sqrt (n : ℝ) := by
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg n)
          have hne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt hn_sqrt_pos
          calc (n : ℝ) * (2 * Real.sqrt 2 / Real.sqrt (n : ℝ))
              = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
                  (2 * Real.sqrt 2 / Real.sqrt (n : ℝ)) := by rw [hsq]
            _ = 2 * Real.sqrt 2 * Real.sqrt (n : ℝ) *
                  (Real.sqrt (n : ℝ) / Real.sqrt (n : ℝ)) := by ring
            _ = 2 * Real.sqrt 2 * Real.sqrt (n : ℝ) := by rw [div_self hne, mul_one]
        have hbound_tail :
            (∑ C ∈ Comps, (C.card : ℝ)) * (sepPhi K0 n - 2 * Real.sqrt 2 / Real.sqrt (n : ℝ)) ≤
            (n : ℝ) * (sepPhi K0 n - 2 * Real.sqrt 2 / Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hsum_C_le hfac_nn
        have hmul_sub :
            (n : ℝ) * (sepPhi K0 n - 2 * Real.sqrt 2 / Real.sqrt (n : ℝ)) =
            (n : ℝ) * sepPhi K0 n - 2 * Real.sqrt 2 * Real.sqrt (n : ℝ) := by
          rw [mul_sub, hmul_div]
        linarith
      · intro D hD
        rcases hD with ⟨hD_ne, u, huD, hiffD⟩
        have hu_notS : u ∉ S := ((hiffD u).mp huD).1
        have hu_notS₀ : u ∉ S₀ := fun h => hu_notS (Finset.mem_union_left _ h)
        let C₀ : Finset M.V := compOf u
        have hC₀_mem : C₀ ∈ Comps :=
          Finset.mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_notS₀⟩, rfl⟩
        have hD_sub_C₀ : D ⊆ C₀ := by
          intro v hvD
          have hv_sc := (hiffD v).mp hvD
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, hu_notS₀,
            fun h => hv_sc.2.1 (Finset.mem_union_left _ h), ?_⟩
          have hreach := hv_sc.2.2
          clear hvD hv_sc
          induction hreach with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih_r =>
            exact Relation.ReflTransGen.tail ih_r
              ⟨fun h => hstep.1 (Finset.mem_union_left _ h),
               fun h => hstep.2.1 (Finset.mem_union_left _ h), hstep.2.2⟩
        have hfT_sub : Classical.choose (hsub C₀ hC₀_mem) ⊆ S := by
          intro v hv
          apply Finset.mem_union_right
          refine Finset.mem_biUnion.mpr ⟨C₀, hC₀_mem, ?_⟩
          simp only [fT, hC₀_mem, ↓reduceDIte]
          exact hv
        exact (Classical.choose_spec (hsub C₀ hC₀_mem)).2 S hfT_sub D
          ⟨hD_ne, u, huD, hiffD⟩ hD_sub_C₀

end RecursiveSeparation

/-- Recursive planar separation into clusters of size at most `K0`. -/
theorem recursive_planar_separation (M : DartMap) (hP : M.IsPlanar)
    (K0 : ℕ) (hK0 : 1 ≤ K0) :
    ∃ S : Finset M.V,
      (S.card : ℝ) ≤ Csep * (Fintype.card M.V : ℝ) / Real.sqrt (K0 : ℝ) ∧
      ∀ C : Finset M.V, M.IsComponentAfterDelete S C → C.card ≤ K0 := by
  obtain ⟨S, hS_card, hS_comp⟩ :=
    recursive_planar_separation_phi K0 hK0 (Fintype.card M.V) M hP rfl
  refine ⟨S, ?_, hS_comp⟩
  have hle : (Fintype.card M.V : ℝ) * sepPhi K0 (Fintype.card M.V) ≤
      (Fintype.card M.V : ℝ) * (Csep / Real.sqrt (K0 : ℝ)) :=
    mul_le_mul_of_nonneg_left (sepPhi_le_top K0 (Fintype.card M.V)) (Nat.cast_nonneg _)
  have heq : (Fintype.card M.V : ℝ) * (Csep / Real.sqrt (K0 : ℝ)) =
      Csep * (Fintype.card M.V : ℝ) / Real.sqrt (K0 : ℝ) := by ring
  linarith

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4PlanarSep
