import Conjectures.Erdos.P838.BandThresholds
import Conjectures.Erdos.P838.BandSparseProb

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838

open Poset

def rankBin {α : Type*} (s : Finset α) (μ u : α → ℝ) (R : ℕ) (a : α) : ℕ :=
  Poset.gridBin R (Poset.midrank s μ u a)

theorem rankBin_lt {α : Type*} {s : Finset α} {μ u : α → ℝ} (hμ : Poset.IsLaw s μ)
    {R : ℕ} (hR : 0 < R) {a : α} (ha : a ∈ s) :
    rankBin s μ u R a < R :=
  Poset.gridBin_lt hR ⟨(Poset.midrank_pos_lt_one hμ u ha).1.le, (Poset.midrank_pos_lt_one hμ u ha).2⟩

theorem rankBin_order {α : Type*} {s : Finset α} {μ u : α → ℝ} (hμ : Poset.IsLaw s μ)
    (hu : Set.InjOn u (s : Set α)) (R : ℕ) {a b : α} (ha : a ∈ s) (hb : b ∈ s)
    (h : rankBin s μ u R a < rankBin s μ u R b) : u a < u b := by
  apply (Poset.midrank_lt_iff hμ ha hb hu).mp
  exact lt_of_not_ge (fun h' => h.not_ge ((Poset.gridBin_monotone R) h'))

theorem mass_le_of_two_in_rankBin {α : Type*} {s : Finset α} {μ u : α → ℝ} (hμ : Poset.IsLaw s μ)
    (hu : Set.InjOn u (s : Set α)) {R : ℕ} (hR : 0 < R) {a b : α} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) (htie : rankBin s μ u R a = rankBin s μ u R b) :
    μ a ≤ 2 / R ∧ μ b ≤ 2 / R := by
  let t := Poset.midrank s μ u
  have hRr : 0 < (R : ℝ) := by exact_mod_cast hR
  have haB := Poset.gridBin_bounds hR (Poset.midrank_pos_lt_one hμ u ha).1.le
  have hbB := Poset.gridBin_bounds hR (Poset.midrank_pos_lt_one hμ u hb).1.le
  change (rankBin s μ u R a : ℝ)/R ≤ t a ∧ t a < ((rankBin s μ u R a : ℝ)+1)/R at haB
  change (rankBin s μ u R b : ℝ)/R ≤ t b ∧ t b < ((rankBin s μ u R b : ℝ)+1)/R at hbB
  rw [← htie] at hbB
  have hwidth : ((rankBin s μ u R a : ℝ)+1)/R - (rankBin s μ u R a : ℝ)/R = 1/R := by ring
  have hGap : (μ a + μ b) / 2 < 1/R := by
    rcases lt_or_gt_of_ne (fun h => hab (hu ha hb h)) with H | H
    · have hh := Poset.prefixMass_add_le_of_lt hμ u ha H
      dsimp [t, Poset.midrank] at haB hbB
      linarith
    · have hh := Poset.prefixMass_add_le_of_lt hμ u hb H
      dsimp [t, Poset.midrank] at haB hbB
      linarith
  have he : (2 : ℝ)/R = 2 * (1/R) := by ring
  constructor <;> linarith [hμ.pos a ha, hμ.pos b hb]

theorem pairMass_distinct_rankBin_tie_le {α : Type*} {s : Finset α} {μ u : α → ℝ} (hμ : Poset.IsLaw s μ)
    (hu : Set.InjOn u (s : Set α)) {R : ℕ} (hR : 0 < R) :
    Poset.pairMass s μ (fun a b => a ≠ b ∧ rankBin s μ u R a = rankBin s μ u R b) ≤ 3 / R := by
  have hRr : 0 < (R : ℝ) := by exact_mod_cast hR
  let f := rankBin s μ u R
  let t := Poset.midrank s μ u
  have H : ∀ a ∈ s,
      Poset.degreeMass s μ (fun a b => a ≠ b ∧ f a = f b) a ≤ 3/R := by
    intro a ha
    let U := s.filter (fun b => f b = f a)
    let V := @Finset.filter α (fun b => a ≠ b ∧ f a = f b)
      (fun b => Classical.propDecidable (a ≠ b ∧ f a = f b)) s
    have hV (b : α) : b ∈ V ↔ b ∈ s ∧ a ≠ b ∧ f a = f b :=
      @Finset.mem_filter α (fun b => a ≠ b ∧ f a = f b)
        (fun b => Classical.propDecidable (a ≠ b ∧ f a = f b)) s b
    change (∑ b ∈ V, μ b) ≤ _
    by_cases he : ∃ b ∈ s, a ≠ b ∧ f a = f b
    · obtain ⟨b, hb, hab, hT⟩ := he
      have hμU : ∀ i ∈ U, μ i ≤ 2/R := by
        intro i hi
        obtain ⟨his, hif⟩ := mem_filter.mp hi
        by_cases hia : i = a
        · exact hia.symm ▸ (mass_le_of_two_in_rankBin hμ hu hR ha hb hab hT).1
        · exact (mass_le_of_two_in_rankBin hμ hu hR his ha hia hif).1
      let lo := (f a : ℝ)/R
      let hi := ((f a : ℝ)+1)/R
      have hsep : (U : Set α).Pairwise (fun i j => prefixMass s μ u i + μ i ≤ prefixMass s μ u j ∨
          prefixMass s μ u j + μ j ≤ prefixMass s μ u i) := by
        intro i hi j hj hne
        have his : i ∈ s := (mem_filter.mp hi).1
        have hjs : j ∈ s := (mem_filter.mp hj).1
        rcases lt_or_gt_of_ne (fun hh => hne (hu his hjs hh)) with h | h
        · exact Or.inl (Poset.prefixMass_add_le_of_lt hμ u his h)
        · exact Or.inr (Poset.prefixMass_add_le_of_lt hμ u hjs h)
      have hWidth : hi - lo = 1/R := by dsimp [hi,lo]; ring
      have hBounds (i : α) (hi' : i ∈ U) :
          lo - 1/R ≤ prefixMass s μ u i ∧ prefixMass s μ u i + μ i ≤ hi + 1/R := by
        obtain ⟨his, hf⟩ := mem_filter.mp hi'
        have hh := Poset.gridBin_bounds hR (Poset.midrank_pos_lt_one hμ u his).1.le
        change (f i : ℝ)/R ≤ t i ∧ t i < ((f i : ℝ)+1)/R at hh
        rw [hf] at hh
        change lo ≤ t i ∧ t i < hi at hh
        dsimp [t, Poset.midrank] at hh
        have h2 : (2 : ℝ)/R = 2*(1/R) := by ring
        exact ⟨by linarith [hh.1, hμU i hi'], by linarith [hh.2, hμU i hi']⟩
      have hU := (Poset.packed_intervals (fun i hi => hμ.pos i (mem_filter.mp hi).1) hsep
        (show lo - 1/R ≤ hi + 1/R by linarith [div_nonneg zero_le_one hRr.le, hWidth]) hBounds).1
      have hSum : (∑ i ∈ U, μ i) ≤ 3/R := by
        have hh : (3 : ℝ)/R = 3*(1/R) := by ring
        linarith
      refine le_trans ?_ hSum
      apply sum_le_sum_of_subset_of_nonneg _ (fun i hi _ => (hμ.pos i (mem_filter.mp hi).1).le)
      intro i hi
      exact mem_filter.mpr ⟨(hV i |>.mp hi).1, (hV i |>.mp hi).2.2.symm⟩
    · have H' : V = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_
        exact fun b hb => he ⟨b, (hV b |>.mp hb).1, (hV b |>.mp hb).2⟩
      rw [H', sum_empty]
      positivity
  rw [Poset.pairMass_as_degree]
  calc
    _ ≤ ∑ a ∈ s, μ a * (3/R) := sum_le_sum fun a ha =>
      mul_le_mul_of_nonneg_left (H a ha) (hμ.pos a ha).le
    _ = _ := by rw [← sum_mul, hμ.total, one_mul]

theorem BandData.rank_injOn {P S : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w)
    {j : ℕ} (hj : j ≤ bandCount P step) :
    Set.InjOn (d.rank j) (S : Set Pt) := by
  intro a ha b hb h
  by_contra hab
  have ha' : a ∈ S := ha
  have hb' : b ∈ S := hb
  rcases (d.cut j hj).before_total d.regularS ha' hb' hab with hh | hh
  · have hh' := ((d.cut j hj).rank_iff d.regularS ha' hb').mpr hh
    exact hh'.ne (by simpa [BandData.rank, hj] using h)
  · have hh' := ((d.cut j hj).rank_iff d.regularS hb' ha').mpr hh
    exact hh'.ne (by simpa [BandData.rank, hj] using h.symm)

theorem BandData.exists_sparse_profile {P S s : Finset Pt} {step ell w : ℝ}
    (d : BandData P S step ell w) (hs : s ⊆ S) {μ : Pt → ℝ} (hμ : Poset.IsLaw s μ)
    {R : ℕ} (hR : 0 < R) :
    ∃ f : Pt → Finset (Fin (bandCount P step + 1) × Fin R),
      (s.image f).card ≤ ((bandCount P step + 1)*R + 1)^2 ∧
      ∀ a ∈ s, ∀ b ∈ s, f a = f b ↔ ∀ i : Fin (bandCount P step + 1),
        rankBin s μ (d.rank i) R a = rankBin s μ (d.rank i) R b := by
  let q := bandCount P step
  let I := Fin (q+1) × Fin R
  let bin : Fin (q+1) → Pt → ℕ := fun i => rankBin s μ (d.rank i) R
  let C : I → CoherentCut S := fun i => d.cut i.1 (Nat.le_of_lt_succ i.1.isLt)
  let A : I → Finset Pt := fun i => s.filter (fun a => bin i.1 a ≤ i.2)
  let B : I → Finset Pt := fun i => s.filter (fun a => i.2 < bin i.1 a)
  have hA : ∀ i, A i ⊆ s := fun i => filter_subset _ _
  have hB : ∀ i, B i ⊆ s := fun i => filter_subset _ _
  have hAB : ∀ i, ∀ a ∈ A i, ∀ b ∈ B i, (C i).before a b := by
    intro ⟨i,k⟩ a ha b hb
    have hj := Nat.le_of_lt_succ i.isLt
    have ab : bin i a < bin i b := (mem_filter.mp ha).2.trans_lt (mem_filter.mp hb).2
    have hOrd : d.rank i a < d.rank i b :=
      rankBin_order hμ ((d.rank_injOn hj).mono hs) R (hA _ ha) (hB _ hb) ab
    apply ((C (i,k)).rank_iff d.regularS (hs (hA _ ha)) (hs (hB _ hb))).mp
    have hJ : i.val ≤ bandCount P step := hj
    simpa [C, BandData.rank, hJ] using hOrd
  obtain ⟨f, hf, hBits⟩ := exists_extended_threshold_profiles S d.regularS C A B
    (fun i => (hA i).trans hs) (fun i => (hB i).trans hs) hAB
  have hBit : ∀ (i : I), ∀ a ∈ s, i ∈ f a ↔ bin i.1 a ≤ i.2 := by
    intro i a ha
    constructor
    · exact fun h => le_of_not_gt (fun h' => (hBits i).2 a (mem_filter.mpr ⟨ha,h'⟩) h)
    · exact fun h => (hBits i).1 a (mem_filter.mpr ⟨ha,h⟩)
  have hCard : (s.image f).card ≤ ((q+1)*R+1)^2 := by
    refine (card_le_card (image_subset_image hs)).trans ?_
    have hi : Fintype.card I = (q+1)*R := by simp [I]
    rw [hi] at hf
    convert hf using 2
    ext i
    simp [Finset.mem_image]
  refine ⟨f, hCard, fun a ha b hb => ?_⟩
  constructor
  · intro h i
    have H : ∀ a ∈ s, ∀ b ∈ s, f a = f b → bin i a ≤ bin i b := by
      intro a ha b hb hh
      let k : Fin R := ⟨bin i b, rankBin_lt hμ hR hb⟩
      have hMem : (i,k) ∈ f b := (hBit (i,k) b hb).mpr le_rfl
      rw [← hh] at hMem
      exact (hBit (i,k) a ha).mp hMem
    exact (H a ha b hb h).antisymm (H b hb a ha h.symm)
  · intro h
    ext i
    have hh : bin i.1 a = bin i.1 b := h i.1
    rw [hBit i a ha, hBit i b hb, hh]

end Erdos838
