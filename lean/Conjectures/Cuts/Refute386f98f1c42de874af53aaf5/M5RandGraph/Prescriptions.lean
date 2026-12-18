import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M5RandGraph.GirthExists

/-!
# Conditioned Prescription Bounds Under Girth Conditioning

Helper module for `M5RandGraph`:
- One-step switching double-counting inequality on `GirthConfigs D r L`
- Telescoping product inequality for any finset `S` of prescriptions
- Corollary (a): uniform `(2 / (pMin * n_r)) ^ |S|` bound for expansion
- Corollary (b): `conditioned_prescriptions_aux` proving `exp(η * L) * ∏ e.partSize⁻¹`
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M5RandGraph

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section OneStepSwitching

/-- One-step switching double-counting inequality on `GirthConfigs D r L`:
    adding one prescription `e ∉ S` shrinks the count by at least `e.partSize - S.card - N_n`. -/
theorem card_girth_insert_mul_le (D : TwoPartDesign) (r L : ℕ)
    (S : Finset (Prescription D r)) (e : Prescription D r) (he : e ∉ S)
    [DecidablePred (fun Φ : ConfigSpace D r => e.holds Φ ∧ ∀ e' ∈ S, e'.holds Φ)]
    [DecidablePred (fun Φ : ConfigSpace D r => ∀ e' ∈ S, e'.holds Φ)] :
    ((GirthConfigs D r L).filter (fun Φ => e.holds Φ ∧ ∀ e' ∈ S, e'.holds Φ)).card *
      (e.partSize - S.card - switchBadBound D L) ≤
      ((GirthConfigs D r L).filter (fun Φ => ∀ e' ∈ S, e'.holds Φ)).card := by
  let _ : DecidableEq (Prescription D r) := Classical.decEq _
  let Ω := GirthConfigs D r L
  let Ω_Se := Ω.filter (fun Φ => e.holds Φ ∧ ∀ e' ∈ S, e'.holds Φ)
  let Ω_S := Ω.filter (fun Φ => ∀ e' ∈ S, e'.holds Φ)
  cases e with
  | inA s x y =>
    let goodA : ConfigSpace D r → Finset (VA_at D r (s, true)) := fun Φ =>
      let Γ := configGraph D r Φ
      let B := graphBall Γ (2 * L) (Sum.inl x.1) ∪ graphBall Γ (2 * L) (Sum.inl y.1)
      Finset.univ.filter (fun x' =>
        Prescription.inA s x' (Φ.matchA s x') ∉ S ∧
        Sum.inl x'.1 ∉ B ∧ Sum.inl (Φ.matchA s x').1 ∉ B)
    have hgood_card : ∀ Φ ∈ Ω_Se,
        Fintype.card (VA_at D r (s, true)) - S.card - switchBadBound D L ≤ (goodA Φ).card := by
      intro Φ _
      let Γ := configGraph D r Φ
      let B := graphBall Γ (2 * L) (Sum.inl x.1) ∪ graphBall Γ (2 * L) (Sum.inl y.1)
      let inS : Finset (VA_at D r (s, true)) :=
        Finset.univ.filter (fun x' => Prescription.inA s x' (Φ.matchA s x') ∈ S)
      let near : Finset (VA_at D r (s, true)) :=
        let _ := Classical.decPred (fun x' : VA_at D r (s, true) =>
          Sum.inl x'.1 ∈ B ∨ Sum.inl (Φ.matchA s x').1 ∈ B)
        Finset.univ.filter (fun x' => Sum.inl x'.1 ∈ B ∨ Sum.inl (Φ.matchA s x').1 ∈ B)
      have hinS : inS.card ≤ S.card := by
        refine Finset.card_le_card_of_injOn (fun x' => Prescription.inA s x' (Φ.matchA s x')) ?_ ?_
        · intro x' hx'
          simp only [Finset.mem_coe, inS, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
          exact hx'
        · intro a _ b _ hab
          cases hab
          rfl
      have hnear : near.card ≤ switchBadBound D L := card_near_A D r L Φ s x.1 y.1
      have hcover : (Finset.univ : Finset (VA_at D r (s, true))) ⊆ goodA Φ ∪ (inS ∪ near) := by
        intro x' _
        rw [Finset.mem_union, Finset.mem_union]
        by_cases h1 : Prescription.inA s x' (Φ.matchA s x') ∈ S
        · exact Or.inr (Or.inl (by simp [inS, h1]))
        · by_cases h2 : Sum.inl x'.1 ∈ B ∨ Sum.inl (Φ.matchA s x').1 ∈ B
          · exact Or.inr (Or.inr (by simp [near, h2]))
          · rw [not_or] at h2
            left
            simp only [goodA, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨h1, h2.1, h2.2⟩
      have hcov_card := Finset.card_le_card hcover
      rw [Finset.card_univ] at hcov_card
      have hu1 := Finset.card_union_le (goodA Φ) (inS ∪ near)
      have hu2 := Finset.card_union_le inS near
      omega
    let sw : (Σ _ : ConfigSpace D r, VA_at D r (s, true)) → ConfigSpace D r :=
      fun p => switchA p.1 s x p.2
    have hmaps : Set.MapsTo sw ↑(Ω_Se.sigma goodA) ↑Ω_S := by
      rintro ⟨Φ, x'⟩ hp
      simp only [Finset.mem_coe, Finset.mem_sigma] at hp
      rcases hp with ⟨hΦ, hx'⟩
      have hΦ_girth : GirthGe (configGraph D r Φ) L := by
        have hmem := (Finset.mem_filter.mp hΦ).1
        simp only [Ω, GirthConfigs, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem
      have hΦ_e : Φ.matchA s x = y := (Finset.mem_filter.mp hΦ).2.1
      have hΦ_S : ∀ e' ∈ S, e'.holds Φ := (Finset.mem_filter.mp hΦ).2.2
      simp only [goodA, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
      rcases hx' with ⟨hx'_notS, hx'_notB1, hx'_notB2⟩
      have hdist : let Γ := configGraph D r Φ
          let B := graphBall Γ (2 * L) (Sum.inl x.1) ∪
            graphBall Γ (2 * L) (Sum.inl (Φ.matchA s x).1)
          Sum.inl x'.1 ∉ B ∧ Sum.inl (Φ.matchA s x').1 ∉ B := by
        rw [hΦ_e]
        exact ⟨hx'_notB1, hx'_notB2⟩
      have hsw_girth : GirthGe (configGraph D r (switchA Φ s x x')) L :=
        switchA_girthGe D r L Φ hΦ_girth s x x' hdist
      simp only [Finset.mem_coe, Ω_S, Ω, GirthConfigs, Finset.mem_filter, Finset.mem_univ,
        true_and, sw]
      refine ⟨hsw_girth, ?_⟩
      intro e' he'
      have hholds := hΦ_S e' he'
      cases e' with
      | inB s' z w =>
        simpa [Prescription.holds, switchA_matchB] using hholds
      | inA s' z w =>
        by_cases hs : s' = s
        · rcases hs with rfl
          have hz_ne_x : z ≠ x := by
            intro hzx
            subst hzx
            have hwy : w = y := hholds.symm.trans hΦ_e
            subst hwy
            exact he he'
          have hz_ne_x' : z ≠ x' := by
            intro hzx'
            subst hzx'
            have hweq : w = Φ.matchA s' z := hholds.symm
            subst hweq
            exact hx'_notS he'
          simp only [Prescription.holds, switchA_matchA_self, Equiv.trans_apply,
            Equiv.swap_apply_of_ne_of_ne hz_ne_x hz_ne_x']
          exact hholds
        · simp only [Prescription.holds, switchA_matchA_ne _ _ _ hs]
          exact hholds
    have hinj : Set.InjOn sw ↑(Ω_Se.sigma goodA) := by
      rintro ⟨Φ₁, x₁'⟩ hp₁ ⟨Φ₂, x₂'⟩ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
      have h1_e : Φ₁.matchA s x = y := (Finset.mem_filter.mp hp₁.1).2.1
      have h2_e : Φ₂.matchA s x = y := (Finset.mem_filter.mp hp₂.1).2.1
      have hx₁_ne : x₁' ≠ x := by
        intro h
        subst h
        have hnotB := (Finset.mem_filter.mp hp₁.2).2.2.1
        apply hnotB
        rw [Finset.mem_union, mem_graphBall]
        exact Or.inl (reachableIn_refl _ _ _)
      have hx₂_ne : x₂' ≠ x := by
        intro h
        subst h
        have hnotB := (Finset.mem_filter.mp hp₂.2).2.2.1
        apply hnotB
        rw [Finset.mem_union, mem_graphBall]
        exact Or.inl (reachableIn_refl _ _ _)
      have himg₁ : (switchA Φ₁ s x x₁').matchA s x₁' = y := by
        simp [switchA_matchA_self, h1_e]
      have himg₂ : (switchA Φ₂ s x x₂').matchA s x₂' = y := by
        simp [switchA_matchA_self, h2_e]
      dsimp only [sw] at heq
      have hx'_eq : x₁' = x₂' := by
        have hval : (switchA Φ₁ s x x₁').matchA s x₁' = (switchA Φ₁ s x x₁').matchA s x₂' := by
          rw [himg₁, heq, himg₂]
        exact ((switchA Φ₁ s x x₁').matchA s).injective hval
      subst hx'_eq
      have hΦ_eq : Φ₁ = Φ₂ := by
        calc Φ₁ = switchA (switchA Φ₁ s x x₁') s x x₁' := (switchA_invol Φ₁ s x x₁').symm
          _ = switchA (switchA Φ₂ s x x₁') s x x₁' := by rw [heq]
          _ = Φ₂ := switchA_invol Φ₂ s x x₁'
      subst hΦ_eq
      rfl
    have hcard_le := Finset.card_le_card_of_injOn sw hmaps hinj
    rw [Finset.card_sigma] at hcard_le
    have hsum_ge : Ω_Se.card * (Fintype.card (VA_at D r (s, true)) - S.card - switchBadBound D L) ≤
        ∑ Φ ∈ Ω_Se, (goodA Φ).card := by
      calc Ω_Se.card * (Fintype.card (VA_at D r (s, true)) - S.card - switchBadBound D L)
          = ∑ _Φ ∈ Ω_Se, (Fintype.card (VA_at D r (s, true)) - S.card - switchBadBound D L) := by
              simp
        _ ≤ ∑ Φ ∈ Ω_Se, (goodA Φ).card := Finset.sum_le_sum hgood_card
    exact le_trans hsum_ge hcard_le
  | inB s x y =>
    let goodB : ConfigSpace D r → Finset (VB_at D r (s, true)) := fun Φ =>
      let Γ := configGraph D r Φ
      let B := graphBall Γ (2 * L) (Sum.inr x.1) ∪ graphBall Γ (2 * L) (Sum.inr y.1)
      Finset.univ.filter (fun x' =>
        Prescription.inB s x' (Φ.matchB s x') ∉ S ∧
        Sum.inr x'.1 ∉ B ∧ Sum.inr (Φ.matchB s x').1 ∉ B)
    have hgood_card : ∀ Φ ∈ Ω_Se,
        Fintype.card (VB_at D r (s, true)) - S.card - switchBadBound D L ≤ (goodB Φ).card := by
      intro Φ _
      let Γ := configGraph D r Φ
      let B := graphBall Γ (2 * L) (Sum.inr x.1) ∪ graphBall Γ (2 * L) (Sum.inr y.1)
      let inS : Finset (VB_at D r (s, true)) :=
        Finset.univ.filter (fun x' => Prescription.inB s x' (Φ.matchB s x') ∈ S)
      let near : Finset (VB_at D r (s, true)) :=
        let _ := Classical.decPred (fun x' : VB_at D r (s, true) =>
          Sum.inr x'.1 ∈ B ∨ Sum.inr (Φ.matchB s x').1 ∈ B)
        Finset.univ.filter (fun x' => Sum.inr x'.1 ∈ B ∨ Sum.inr (Φ.matchB s x').1 ∈ B)
      have hinS : inS.card ≤ S.card := by
        refine Finset.card_le_card_of_injOn (fun x' => Prescription.inB s x' (Φ.matchB s x')) ?_ ?_
        · intro x' hx'
          simp only [Finset.mem_coe, inS, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
          exact hx'
        · intro a _ b _ hab
          cases hab
          rfl
      have hnear : near.card ≤ switchBadBound D L := card_near_B D r L Φ s x.1 y.1
      have hcover : (Finset.univ : Finset (VB_at D r (s, true))) ⊆ goodB Φ ∪ (inS ∪ near) := by
        intro x' _
        rw [Finset.mem_union, Finset.mem_union]
        by_cases h1 : Prescription.inB s x' (Φ.matchB s x') ∈ S
        · exact Or.inr (Or.inl (by simp [inS, h1]))
        · by_cases h2 : Sum.inr x'.1 ∈ B ∨ Sum.inr (Φ.matchB s x').1 ∈ B
          · exact Or.inr (Or.inr (by simp [near, h2]))
          · rw [not_or] at h2
            left
            simp only [goodB, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨h1, h2.1, h2.2⟩
      have hcov_card := Finset.card_le_card hcover
      rw [Finset.card_univ] at hcov_card
      have hu1 := Finset.card_union_le (goodB Φ) (inS ∪ near)
      have hu2 := Finset.card_union_le inS near
      omega
    let sw : (Σ _ : ConfigSpace D r, VB_at D r (s, true)) → ConfigSpace D r :=
      fun p => switchB p.1 s x p.2
    have hmaps : Set.MapsTo sw ↑(Ω_Se.sigma goodB) ↑Ω_S := by
      rintro ⟨Φ, x'⟩ hp
      simp only [Finset.mem_coe, Finset.mem_sigma] at hp
      rcases hp with ⟨hΦ, hx'⟩
      have hΦ_girth : GirthGe (configGraph D r Φ) L := by
        have hmem := (Finset.mem_filter.mp hΦ).1
        simp only [Ω, GirthConfigs, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem
      have hΦ_e : Φ.matchB s x = y := (Finset.mem_filter.mp hΦ).2.1
      have hΦ_S : ∀ e' ∈ S, e'.holds Φ := (Finset.mem_filter.mp hΦ).2.2
      simp only [goodB, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
      rcases hx' with ⟨hx'_notS, hx'_notB1, hx'_notB2⟩
      have hdist : let Γ := configGraph D r Φ
          let B := graphBall Γ (2 * L) (Sum.inr x.1) ∪
            graphBall Γ (2 * L) (Sum.inr (Φ.matchB s x).1)
          Sum.inr x'.1 ∉ B ∧ Sum.inr (Φ.matchB s x').1 ∉ B := by
        rw [hΦ_e]
        exact ⟨hx'_notB1, hx'_notB2⟩
      have hsw_girth : GirthGe (configGraph D r (switchB Φ s x x')) L :=
        switchB_girthGe D r L Φ hΦ_girth s x x' hdist
      simp only [Finset.mem_coe, Ω_S, Ω, GirthConfigs, Finset.mem_filter, Finset.mem_univ,
        true_and, sw]
      refine ⟨hsw_girth, ?_⟩
      intro e' he'
      have hholds := hΦ_S e' he'
      cases e' with
      | inA s' z w =>
        simpa [Prescription.holds, switchB_matchA] using hholds
      | inB s' z w =>
        by_cases hs : s' = s
        · rcases hs with rfl
          have hz_ne_x : z ≠ x := by
            intro hzx
            subst hzx
            have hwy : w = y := hholds.symm.trans hΦ_e
            subst hwy
            exact he he'
          have hz_ne_x' : z ≠ x' := by
            intro hzx'
            subst hzx'
            have hweq : w = Φ.matchB s' z := hholds.symm
            subst hweq
            exact hx'_notS he'
          simp only [Prescription.holds, switchB_matchB_self, Equiv.trans_apply,
            Equiv.swap_apply_of_ne_of_ne hz_ne_x hz_ne_x']
          exact hholds
        · simp only [Prescription.holds, switchB_matchB_ne _ _ _ hs]
          exact hholds
    have hinj : Set.InjOn sw ↑(Ω_Se.sigma goodB) := by
      rintro ⟨Φ₁, x₁'⟩ hp₁ ⟨Φ₂, x₂'⟩ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
      have h1_e : Φ₁.matchB s x = y := (Finset.mem_filter.mp hp₁.1).2.1
      have h2_e : Φ₂.matchB s x = y := (Finset.mem_filter.mp hp₂.1).2.1
      have hx₁_ne : x₁' ≠ x := by
        intro h
        subst h
        have hnotB := (Finset.mem_filter.mp hp₁.2).2.2.1
        apply hnotB
        rw [Finset.mem_union, mem_graphBall]
        exact Or.inl (reachableIn_refl _ _ _)
      have hx₂_ne : x₂' ≠ x := by
        intro h
        subst h
        have hnotB := (Finset.mem_filter.mp hp₂.2).2.2.1
        apply hnotB
        rw [Finset.mem_union, mem_graphBall]
        exact Or.inl (reachableIn_refl _ _ _)
      have himg₁ : (switchB Φ₁ s x x₁').matchB s x₁' = y := by
        simp [switchB_matchB_self, h1_e]
      have himg₂ : (switchB Φ₂ s x x₂').matchB s x₂' = y := by
        simp [switchB_matchB_self, h2_e]
      dsimp only [sw] at heq
      have hx'_eq : x₁' = x₂' := by
        have hval : (switchB Φ₁ s x x₁').matchB s x₁' = (switchB Φ₁ s x x₁').matchB s x₂' := by
          rw [himg₁, heq, himg₂]
        exact ((switchB Φ₁ s x x₁').matchB s).injective hval
      subst hx'_eq
      have hΦ_eq : Φ₁ = Φ₂ := by
        calc Φ₁ = switchB (switchB Φ₁ s x x₁') s x x₁' := (switchB_invol Φ₁ s x x₁').symm
          _ = switchB (switchB Φ₂ s x x₁') s x x₁' := by rw [heq]
          _ = Φ₂ := switchB_invol Φ₂ s x x₁'
      subst hΦ_eq
      rfl
    have hcard_le := Finset.card_le_card_of_injOn sw hmaps hinj
    rw [Finset.card_sigma] at hcard_le
    have hsum_ge : Ω_Se.card * (Fintype.card (VB_at D r (s, true)) - S.card - switchBadBound D L) ≤
        ∑ Φ ∈ Ω_Se, (goodB Φ).card := by
      calc Ω_Se.card * (Fintype.card (VB_at D r (s, true)) - S.card - switchBadBound D L)
          = ∑ _Φ ∈ Ω_Se, (Fintype.card (VB_at D r (s, true)) - S.card - switchBadBound D L) := by
              simp
        _ ≤ ∑ Φ ∈ Ω_Se, (goodB Φ).card := Finset.sum_le_sum hgood_card
    exact le_trans hsum_ge hcard_le

end OneStepSwitching

section TelescopingAndCorollaries

/-- Telescoping conditioned prescription inequality for a finset `S` of cardinality `≤ M`. -/
theorem card_girth_filter_prescriptions_mul_le (D : TwoPartDesign) (r L M : ℕ)
    (S : Finset (Prescription D r)) (hM : S.card ≤ M)
    [DecidablePred (fun Φ : ConfigSpace D r => ∀ e ∈ S, e.holds Φ)] :
    (((GirthConfigs D r L).filter (fun Φ => ∀ e ∈ S, e.holds Φ)).card : ℝ) *
      ∏ e ∈ S, ((e.partSize - M - switchBadBound D L : ℕ) : ℝ) ≤
      ((GirthConfigs D r L).card : ℝ) := by
  have hnat : ∀ (S : Finset (Prescription D r)), S.card ≤ M →
      ∀ [DecidablePred (fun Φ : ConfigSpace D r => ∀ e ∈ S, e.holds Φ)],
      ((GirthConfigs D r L).filter (fun Φ => ∀ e ∈ S, e.holds Φ)).card *
        ∏ e ∈ S, (e.partSize - M - switchBadBound D L) ≤
        (GirthConfigs D r L).card := by
    let _ : DecidableEq (Prescription D r) := Classical.decEq _
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _ _
      simp
    | @insert e S he ih =>
      intro hM' decIns
      have hS_le : S.card ≤ M := by
        rw [Finset.card_insert_of_notMem he] at hM'
        omega
      let _ : DecidablePred (fun Φ : ConfigSpace D r => ∀ e' ∈ S, e'.holds Φ) :=
        Classical.decPred _
      let _ : DecidablePred (fun Φ : ConfigSpace D r => e.holds Φ ∧ ∀ e' ∈ S, e'.holds Φ) :=
        Classical.decPred _
      have hfilter_eq :
          (GirthConfigs D r L).filter (fun Φ => ∀ e' ∈ insert e S, e'.holds Φ) =
            (GirthConfigs D r L).filter (fun Φ => e.holds Φ ∧ ∀ e' ∈ S, e'.holds Φ) := by
        ext Φ
        simp only [Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]
      have hstep := card_girth_insert_mul_le D r L S e he
      have hsub_le : e.partSize - M - switchBadBound D L ≤
          e.partSize - S.card - switchBadBound D L := by omega
      have hstep' : ((GirthConfigs D r L).filter (fun Φ => ∀ e' ∈ insert e S, e'.holds Φ)).card *
          (e.partSize - M - switchBadBound D L) ≤
          ((GirthConfigs D r L).filter (fun Φ => ∀ e' ∈ S, e'.holds Φ)).card := by
        rw [hfilter_eq]
        exact le_trans (Nat.mul_le_mul_left _ hsub_le) hstep
      rw [Finset.prod_insert he]
      calc ((GirthConfigs D r L).filter (fun Φ => ∀ e' ∈ insert e S, e'.holds Φ)).card *
            ((e.partSize - M - switchBadBound D L) *
              ∏ e' ∈ S, (e'.partSize - M - switchBadBound D L))
          = (((GirthConfigs D r L).filter (fun Φ => ∀ e' ∈ insert e S, e'.holds Φ)).card *
              (e.partSize - M - switchBadBound D L)) *
              ∏ e' ∈ S, (e'.partSize - M - switchBadBound D L) := by ring
        _ ≤ ((GirthConfigs D r L).filter (fun Φ => ∀ e' ∈ S, e'.holds Φ)).card *
              ∏ e' ∈ S, (e'.partSize - M - switchBadBound D L) :=
            Nat.mul_le_mul_right _ hstep'
        _ ≤ (GirthConfigs D r L).card := ih hS_le
  have h := hnat S hM
  have hcast : ((((GirthConfigs D r L).filter (fun Φ => ∀ e ∈ S, e.holds Φ)).card *
      ∏ e ∈ S, (e.partSize - M - switchBadBound D L) : ℕ) : ℝ) ≤
      ((GirthConfigs D r L).card : ℝ) := by exact_mod_cast h
  simpa [Nat.cast_mul, Nat.cast_prod] using hcast

/-- Corollary (a): uniform `(2 / (pMin * n_r)) ^ |S|` conditioned prescription bound
    whenever `|S| + N_n ≤ pMin * n_r / 2`. -/
theorem card_girth_filter_prescriptions_le_pow (D : TwoPartDesign) (r L : ℕ)
    (hn : 1 ≤ D.n r)
    (S : Finset (Prescription D r))
    (hS : (S.card : ℝ) + (switchBadBound D L : ℝ) ≤ D.pMin * (D.n r : ℝ) / 2)
    [DecidablePred (fun Φ : ConfigSpace D r => ∀ e ∈ S, e.holds Φ)] :
    (((GirthConfigs D r L).filter (fun Φ => ∀ e ∈ S, e.holds Φ)).card : ℝ) ≤
      ((GirthConfigs D r L).card : ℝ) * (2 / (D.pMin * (D.n r : ℝ))) ^ S.card := by
  have hn_pos : 0 < (D.n r : ℝ) := by exact_mod_cast (by omega : 0 < D.n r)
  have hbase_pos : 0 < D.pMin * (D.n r : ℝ) / 2 := by
    have := D.hpMin_pos
    positivity
  have hprod_ge : (D.pMin * (D.n r : ℝ) / 2) ^ S.card ≤
      ∏ e ∈ S, ((e.partSize - S.card - switchBadBound D L : ℕ) : ℝ) := by
    calc (D.pMin * (D.n r : ℝ) / 2) ^ S.card
        = ∏ _e ∈ S, (D.pMin * (D.n r : ℝ) / 2) := (Finset.prod_const _).symm
      _ ≤ ∏ e ∈ S, ((e.partSize - S.card - switchBadBound D L : ℕ) : ℝ) := by
          apply real_prod_le_prod
          · intro _ _; exact le_of_lt hbase_pos
          · intro e _
            have hp := pMin_mul_n_le_partSize D r e
            have hle_nat : S.card + switchBadBound D L ≤ e.partSize := by
              have : ((S.card + switchBadBound D L : ℕ) : ℝ) ≤ (e.partSize : ℝ) := by
                push_cast
                linarith
              exact_mod_cast this
            have hsub_eq : e.partSize - S.card - switchBadBound D L =
                e.partSize - (S.card + switchBadBound D L) := by omega
            rw [hsub_eq, Nat.cast_sub hle_nat]
            push_cast
            linarith
  have hmul := card_girth_filter_prescriptions_mul_le D r L S.card S le_rfl
  have hmul2 : (((GirthConfigs D r L).filter (fun Φ => ∀ e ∈ S, e.holds Φ)).card : ℝ) *
      (D.pMin * (D.n r : ℝ) / 2) ^ S.card ≤ ((GirthConfigs D r L).card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hprod_ge (Nat.cast_nonneg _)) hmul
  have hinv : (2 / (D.pMin * (D.n r : ℝ))) ^ S.card = ((D.pMin * (D.n r : ℝ) / 2) ^ S.card)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hinv]
  exact (le_mul_inv_iff₀ (pow_pos hbase_pos S.card)).mpr hmul2

/-- Corollary (b): conditioned prescription bound under the uniform measure on `Ω_r^c`. -/
theorem conditioned_prescriptions_aux (D : TwoPartDesign) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < cStar D)
    (C' : ℝ) (hC' : 0 < C') (η : ℝ) (hη : 0 < η) :
    ∃ R : ℕ, ∀ r ≥ R,
      let L := girthScale D r c
      ∀ S : Finset (Prescription D r), (S.card : ℝ) ≤ C' * (L : ℝ) →
        letI := Classical.decPred (fun Φ : ConfigSpace D r => ∀ e ∈ S, e.holds Φ)
        (((GirthConfigs D r L).filter (fun Φ => ∀ e ∈ S, e.holds Φ)).card : ℝ) ≤
          ((GirthConfigs D r L).card : ℝ) * Real.exp (η * (L : ℝ)) *
            ∏ e ∈ S, ((e.partSize : ℝ)⁻¹) := by
  let δ : ℝ := 1 - Real.exp (-(η / C'))
  have hδ : 0 < δ := by
    dsimp only [δ]
    have hneg : -(η / C') < 0 := by
      have : 0 < η / C' := div_pos hη hC'
      linarith
    have hlt1 : Real.exp (-(η / C')) < 1 := by
      simpa using Real.exp_lt_exp.mpr hneg
    linarith
  have hp_pos : 0 < D.pMin := D.hpMin_pos
  rcases exists_large_n D 1 with ⟨R0, hR0⟩
  rcases exists_girthScale_mul_lt D c hc0 C' hC' (δ * D.pMin / 2) (by positivity) with ⟨R1, hR1⟩
  rcases exists_switchBadBound_lt D c hc0 hc1 (δ * D.pMin / 2) (by positivity) with ⟨R2, hR2⟩
  refine ⟨max R0 (max R1 R2), fun r hr => ?_⟩
  have hr0 : R0 ≤ r := le_trans (le_max_left _ _) hr
  have hr1 : R1 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hr
  have hr2 : R2 ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hr
  intro L S hS_le
  let _ : DecidablePred (fun Φ : ConfigSpace D r => ∀ e ∈ S, e.holds Φ) := Classical.decPred _
  have hn_ge1 : (1 : ℝ) ≤ (D.n r : ℝ) := hR0 r hr0
  have hCL_lt : C' * (L : ℝ) < (δ * D.pMin / 2) * (D.n r : ℝ) := hR1 r hr1
  have hbad_lt : (switchBadBound D L : ℝ) < (δ * D.pMin / 2) * (D.n r : ℝ) := hR2 r hr2
  have hsum_lt : (S.card : ℝ) + (switchBadBound D L : ℝ) < δ * D.pMin * (D.n r : ℝ) := by
    linarith
  have hprod_pos : 0 < ∏ e ∈ S, (e.partSize : ℝ) := by
    apply Finset.prod_pos
    intro e _
    have hp := pMin_mul_n_le_partSize D r e
    nlinarith
  have hprod_ge : Real.exp (-η * (L : ℝ)) * ∏ e ∈ S, (e.partSize : ℝ) ≤
      ∏ e ∈ S, ((e.partSize - S.card - switchBadBound D L : ℕ) : ℝ) := by
    have h1 : Real.exp (-η * (L : ℝ)) ≤ Real.exp (-(η / C') * (S.card : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hdiv : 0 < η / C' := div_pos hη hC'
      have hmul := mul_le_mul_of_nonneg_left hS_le (le_of_lt hdiv)
      have hsimp : η / C' * (C' * (L : ℝ)) = η * (L : ℝ) := by field_simp
      linarith
    have h2 : Real.exp (-(η / C') * (S.card : ℝ)) * ∏ e ∈ S, (e.partSize : ℝ) =
        ∏ e ∈ S, (Real.exp (-(η / C')) * (e.partSize : ℝ)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_nat_mul]
      congr 2
      ring
    have h3 : ∏ e ∈ S, (Real.exp (-(η / C')) * (e.partSize : ℝ)) ≤
        ∏ e ∈ S, ((e.partSize - S.card - switchBadBound D L : ℕ) : ℝ) := by
      apply real_prod_le_prod
      · intro e _
        exact mul_nonneg (le_of_lt (Real.exp_pos _)) (Nat.cast_nonneg _)
      · intro e _
        have hp := pMin_mul_n_le_partSize D r e
        have hδ_lt1 : δ < 1 := by
          dsimp only [δ]
          linarith [Real.exp_pos (-(η / C'))]
        have hle_nat : S.card + switchBadBound D L ≤ e.partSize := by
          have : ((S.card + switchBadBound D L : ℕ) : ℝ) ≤ (e.partSize : ℝ) := by
            push_cast
            nlinarith
          exact_mod_cast this
        have hsub_eq : e.partSize - S.card - switchBadBound D L =
            e.partSize - (S.card + switchBadBound D L) := by omega
        rw [hsub_eq, Nat.cast_sub hle_nat]
        push_cast
        have h1mδ : 1 - δ = Real.exp (-(η / C')) := by dsimp only [δ]; ring
        have hδe : δ * D.pMin * (D.n r : ℝ) ≤ δ * (e.partSize : ℝ) := by nlinarith
        nlinarith
    calc Real.exp (-η * (L : ℝ)) * ∏ e ∈ S, (e.partSize : ℝ)
        ≤ Real.exp (-(η / C') * (S.card : ℝ)) * ∏ e ∈ S, (e.partSize : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt hprod_pos)
      _ = ∏ e ∈ S, (Real.exp (-(η / C')) * (e.partSize : ℝ)) := h2
      _ ≤ ∏ e ∈ S, ((e.partSize - S.card - switchBadBound D L : ℕ) : ℝ) := h3
  have hmul := card_girth_filter_prescriptions_mul_le D r L S.card S le_rfl
  have hmul2 : (((GirthConfigs D r L).filter (fun Φ => ∀ e ∈ S, e.holds Φ)).card : ℝ) *
      (Real.exp (-η * (L : ℝ)) * ∏ e ∈ S, (e.partSize : ℝ)) ≤
      ((GirthConfigs D r L).card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hprod_ge (Nat.cast_nonneg _)) hmul
  have hden_pos : 0 < Real.exp (-η * (L : ℝ)) * ∏ e ∈ S, (e.partSize : ℝ) :=
    mul_pos (Real.exp_pos _) hprod_pos
  have hdiv := (le_mul_inv_iff₀ hden_pos).mpr hmul2
  have hinv_eq : (Real.exp (-η * (L : ℝ)) * ∏ e ∈ S, (e.partSize : ℝ))⁻¹ =
      Real.exp (η * (L : ℝ)) * ∏ e ∈ S, ((e.partSize : ℝ)⁻¹) := by
    rw [mul_inv, ← Real.exp_neg, neg_mul, neg_neg, Finset.prod_inv_distrib]
  rw [hinv_eq] at hdiv
  linarith

end TelescopingAndCorollaries

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M5RandGraph
