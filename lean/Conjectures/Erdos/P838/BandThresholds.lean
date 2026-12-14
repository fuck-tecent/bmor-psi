import Conjectures.Erdos.P838.BandData

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838

def thresholdProfiles {ι : Type*} [Fintype ι] (S : Finset Pt) (q : ι → ℝ × ℝ) :
    Finset (Finset ι) :=
  S.image (fun p => univ.filter (fun i => (q i).2 < score p (q i).1))

theorem thresholdProfiles_shatters_card {ι : Type*} [Fintype ι] (S : Finset Pt)
    (q : ι → ℝ × ℝ) {W : Finset ι} (hW : (thresholdProfiles S q).Shatters W) :
    W.card ≤ 2 := by
  by_contra! h
  have hne : W.Nonempty := card_pos.mp (by omega)
  obtain ⟨a, ha, hmin⟩ := W.exists_min_image (fun i => (q i).1) hne
  obtain ⟨c, hc, hmax⟩ := W.exists_max_image (fun i => (q i).1) hne
  have hb : ∃ b ∈ W, b ≠ a ∧ b ≠ c := by
    by_contra! hb
    have hsub : W ⊆ {a,c} := by
      intro j hj
      by_cases hja : j = a
      · simp [hja]
      · simp [hb j hj hja]
    exact h.not_ge ((card_le_card hsub).trans card_le_two)
  obtain ⟨b, hb, hba, hbc⟩ := hb
  obtain ⟨F, hF, hF_W⟩ := hW.exists_inter_eq_singleton hb
  obtain ⟨G, hG, hG_W⟩ := hW (erase_subset b W)
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hF
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hG
  have hF : ∀ i ∈ W, (q i).2 < score p (q i).1 ↔ i = b := by
    intro i hi
    have hh := congrArg (fun D : Finset ι => i ∈ D) hF_W
    simpa [hi] using Iff.of_eq hh
  have hG : ∀ i ∈ W, (q i).2 < score r (q i).1 ↔ i ≠ b := by
    intro i hi
    have hh := congrArg (fun D : Finset ι => i ∈ D) hG_W
    simpa [hi] using Iff.of_eq hh
  have hpb := (hF b hb).mpr rfl
  have hrb := le_of_not_gt (fun hh => (hG b hb).mp hh rfl)
  unfold score at hpb hrb
  rcases le_total (x p) (x r) with hpr | hrp
  · have hpa := le_of_not_gt (fun hh => hba.symm ((hF a ha).mp hh))
    have hra := (hG a ha).mpr hba.symm
    have hh := mul_nonneg (sub_nonneg.mpr (hmin b hb)) (sub_nonneg.mpr hpr)
    unfold score at hpa hra
    linarith
  · have hpc := le_of_not_gt (fun hh => hbc.symm ((hF c hc).mp hh))
    have hrc := (hG c hc).mpr hbc.symm
    have hh := mul_nonneg (sub_nonneg.mpr (hmax b hb)) (sub_nonneg.mpr hrp)
    unfold score at hpc hrc
    linarith

theorem thresholdProfiles_card_le {ι : Type*} [Fintype ι] (S : Finset Pt) (q : ι → ℝ × ℝ) :
    (thresholdProfiles S q).card ≤ (Fintype.card ι + 1)^2 := by
  let F := thresholdProfiles S q
  have hv : F.vcDim ≤ 2 := by
    unfold Finset.vcDim
    apply Finset.sup_le
    exact fun W hW => thresholdProfiles_shatters_card S q (mem_shatterer.mp hW)
  calc
    F.card ≤ F.shatterer.card := card_le_card_shatterer _
    _ ≤ ∑ j ∈ Iic F.vcDim, (Fintype.card ι).choose j := card_shatterer_le_sum_vcDim
    _ ≤ ∑ j ∈ Iic 2, (Fintype.card ι).choose j :=
      sum_le_sum_of_subset (Iic_subset_Iic.mpr hv)
    _ = 1 + Fintype.card ι + (Fintype.card ι).choose 2 := by
      rw [show Iic (2 : ℕ) = range 3 by ext; simp; omega]
      simp [sum_range_succ]
    _ ≤ (Fintype.card ι + 1)^2 := by
      nlinarith [Nat.choose_le_pow (Fintype.card ι) 2]

theorem CoherentCut.extend_prefix {S A B : Finset Pt} (C : CoherentCut S) (hS : Regular S)
    (hAS : A ⊆ S) (hBS : B ⊆ S) (hAB : ∀ a ∈ A, ∀ b ∈ B, C.before a b) :
    ∃ t c : ℝ, (∀ a ∈ A, c < score a t) ∧ (∀ b ∈ B, score b t < c) ∧
      (∀ p ∈ S, score p t ≠ c) := by
  by_cases hA : A.Nonempty
  · obtain ⟨a, ha, hmax⟩ := A.exists_max_image C.rank hA
    let U := S.filter (fun p => C.rank p ≤ C.rank a)
    have hAU : A ⊆ U := fun p hp => mem_filter.mpr ⟨hAS hp, hmax p hp⟩
    have hBU : B ⊆ S \ U := by
      intro b hb
      exact mem_sdiff.mpr ⟨hBS hb, fun h => ((C.rank_iff hS (hAS ha) (hBS hb)).mpr
        (hAB a ha b hb)).not_ge (mem_filter.mp h).2⟩
    have hCross : ∀ p ∈ U, ∀ r ∈ S \ U, C.before p r := by
      intro p hp r hr
      have ⟨hpS, hpR⟩ := mem_filter.mp hp
      have ⟨hrS, hrN⟩ := mem_sdiff.mp hr
      have ht : C.rank a < C.rank r := lt_of_not_ge (fun h => hrN (mem_filter.mpr ⟨hrS, h⟩))
      exact (C.rank_iff hS hpS hrS).mp (hpR.trans_lt ht)
    obtain ⟨t, c, hU, hV⟩ := C.exists_separating_line hS (filter_subset _ _) (sdiff_subset) hCross
    refine ⟨t, c, fun p hp => hU p (hAU hp), fun p hp => hV p (hBU hp), fun p hp => ?_⟩
    by_cases hpU : p ∈ U
    · exact ne_of_gt (hU p hpU)
    · exact ne_of_lt (hV p (mem_sdiff.mpr ⟨hp, hpU⟩))
  · obtain ⟨t, c, _, hB⟩ := C.exists_separating_line hS (empty_subset S) (Subset.rfl : S ⊆ S)
      (fun p hp => (notMem_empty p hp).elim)
    exact ⟨t, c, fun a ha => (hA ⟨a, ha⟩).elim, fun p hp => hB p (hBS hp),
      fun p hp => ne_of_lt (hB p hp)⟩

theorem exists_extended_threshold_profiles {ι : Type*} [Fintype ι] (S : Finset Pt) (hS : Regular S)
    (C : ι → CoherentCut S) (A B : ι → Finset Pt)
    (hA : ∀ i, A i ⊆ S) (hB : ∀ i, B i ⊆ S)
    (hAB : ∀ i, ∀ a ∈ A i, ∀ b ∈ B i, (C i).before a b) :
    ∃ f : Pt → Finset ι,
      (S.image f).card ≤ (Fintype.card ι + 1)^2 ∧
      ∀ i, (∀ a ∈ A i, i ∈ f a) ∧ (∀ b ∈ B i, i ∉ f b) := by
  have h := fun i => (C i).extend_prefix hS (hA i) (hB i) (hAB i)
  choose t c hAbove hBelow hAvoid using h
  let q := fun i => (t i, c i)
  let f := fun p => univ.filter (fun i => c i < score p (t i))
  refine ⟨f, thresholdProfiles_card_le S q, fun i => ⟨?_, ?_⟩⟩
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _, hAbove i a ha⟩
  · intro b hb h
    exact (hBelow i b hb).not_gt (mem_filter.mp h).2

end Erdos838
