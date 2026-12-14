import Conjectures.Erdos.P838.BandSparse
import Conjectures.Erdos.P838.PosetDense

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838

abbrev CutBit := ℕ × (Pt → ℝ)

def BandData.isBit {P S : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w) (b : CutBit) : Prop :=
  b.1 < bandCount P step ∧
  (∀ a ∈ S, b.2 a = 0 ∨ b.2 a = 1) ∧
  ((∀ a ∈ S, ∀ c ∈ S, d.rank b.1 a < d.rank b.1 c → b.2 a ≤ b.2 c) ∨
   (∀ a ∈ S, ∀ c ∈ S, d.rank (b.1+1) a < d.rank (b.1+1) c → b.2 a ≤ b.2 c))

theorem card_image_le_of_distinguish {α β γ : Type*} (s : Finset α) (f : α → β) (g : α → γ)
    (hg : ∀ a ∈ s, ∀ b ∈ s, g a = g b → f a = f b) :
    (s.image f).card ≤ (s.image g).card := by
  have hex : ∀ b ∈ s.image f, ∃ a ∈ s, f a = b := fun b => mem_image.mp
  by_cases hS : s.Nonempty
  · let e : β → α := fun b => if h : b ∈ s.image f then (hex b h).choose else hS.choose
    have he : ∀ b ∈ s.image f, e b ∈ s ∧ f (e b) = b := by
      intro b hb
      simpa only [e,dite_eq_left hb] using (hex b hb).choose_spec
    refine card_le_card_of_injOn (g ∘ e)
      (fun b hb => mem_image_of_mem _ (he b hb).1) ?_
    intro a ha b hb h
    exact (he a ha).2.symm.trans ((hg _ (he a ha).1 _ (he b hb).1 h).trans (he b hb).2)
  · simp [not_nonempty_iff_eq_empty.mp hS]

theorem BandData.bit_profile_card {P S s : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w)
    (hs : s ⊆ S) (J : Finset CutBit) (hJ : ∀ b ∈ J, d.isBit b) {α : Type*} (W : Pt → α)
    (hW : ∀ a ∈ s, ∀ b ∈ s, W a ≠ W b → ∃ c ∈ J, c.2 a ≠ c.2 b) :
    (s.image W).card ≤ (J.card+1)^2 := by
  let I := {b // b ∈ J}
  let A : I → Finset Pt := fun b => s.filter (fun a => b.val.2 a = 0)
  let B : I → Finset Pt := fun b => s.filter (fun a => b.val.2 a = 1)
  let k : I → ℕ := fun b => if ∀ a ∈ S, ∀ c ∈ S, d.rank b.val.1 a < d.rank b.val.1 c →
    b.val.2 a ≤ b.val.2 c then b.val.1 else b.val.1+1
  have hk : ∀ b, k b ≤ bandCount P step := by
    intro b
    have h := (hJ b.val b.property).1
    unfold k
    split_ifs <;> omega
  let C : I → CoherentCut S := fun b => d.cut (k b) (hk b)
  have hOrder (b : I) : ∀ a ∈ S, ∀ c ∈ S, d.rank (k b) a < d.rank (k b) c → b.val.2 a ≤ b.val.2 c := by
    unfold k
    split_ifs with h
    · exact h
    · exact (hJ b.val b.property).2.2.resolve_left h
  have hA : ∀ b, A b ⊆ S := fun _ => (filter_subset _ _).trans hs
  have hB : ∀ b, B b ⊆ S := fun _ => (filter_subset _ _).trans hs
  have hAB : ∀ b, ∀ a ∈ A b, ∀ c ∈ B b, (C b).before a c := by
    intro b a ha c hc
    have ha0 := (mem_filter.mp ha).2
    have hc1 := (mem_filter.mp hc).2
    have haS := hA b ha
    have hcS := hB b hc
    have hneq : a ≠ c := by rintro rfl; linarith
    refine ((C b).before_total d.regularS haS hcS hneq).resolve_right ?_
    intro h
    have hh := ((C b).rank_iff d.regularS hcS haS).mpr h
    have hRank : d.rank (k b) c < d.rank (k b) a := by
      simpa [BandData.rank, hk b, C] using hh
    have hUni := hOrder b c hcS a haS hRank
    linarith
  obtain ⟨F,hF,hBits⟩ := exists_extended_threshold_profiles S d.regularS C A B hA hB hAB
  have hDist : ∀ a ∈ s, ∀ c ∈ s, F a = F c → W a = W c := by
    intro a ha c hc he
    by_contra hw
    obtain ⟨b,hb,hd⟩ := hW a ha c hc hw
    let i : I := ⟨b,hb⟩
    have hA' := (hJ b hb).2.1 a (hs ha)
    have hC' := (hJ b hb).2.1 c (hs hc)
    rcases hA' with h₀ | h₁ <;> rcases hC' with h₂ | h₃
    · exact hd (h₀.trans h₂.symm)
    · have h := (hBits i).1 a (mem_filter.mpr ⟨ha,h₀⟩)
      rw [he] at h
      exact (hBits i).2 c (mem_filter.mpr ⟨hc,h₃⟩) h
    · have h := (hBits i).1 c (mem_filter.mpr ⟨hc,h₂⟩)
      rw [← he] at h
      exact (hBits i).2 a (mem_filter.mpr ⟨ha,h₁⟩) h
    · exact hd (h₁.trans h₃.symm)
  refine (card_image_le_of_distinguish s W F hDist).trans ?_
  have hf' := hF
  have hEq : Fintype.card I = J.card := Fintype.card_coe J
  rw [hEq] at hf'
  have hCard : (S.image F).card ≤ (J.card+1)^2 := by
    convert hf' using 2
    ext i
    simp [Finset.mem_image]
  have hCardS : (s.image F).card ≤ (J.card+1)^2 :=
    (card_le_card (image_subset_image hs)).trans hCard
  convert hCardS using 2
  ext i
  simp [Finset.mem_image]

def globalRankThreshold {P S s : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w)
    (μ : Pt → ℝ) (p m k : ℕ) (a : Pt) : ℝ :=
  if ∃ z ∈ s, d.rank p z ≤ d.rank p a ∧ k < rankBin s μ (d.rank p) m z then 1 else 0

theorem globalRankThreshold_mono {P S s : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w)
    (μ : Pt → ℝ) (p m k : ℕ) {a b : Pt} (hab : d.rank p a < d.rank p b) :
    globalRankThreshold (s := s) d μ p m k a ≤ globalRankThreshold (s := s) d μ p m k b := by
  unfold globalRankThreshold
  split_ifs with ha hb hb
  · rfl
  · exact (hb (by obtain ⟨z,hz,hza,hk⟩ := ha; exact ⟨z,hz,hza.trans hab.le,hk⟩)).elim
  · norm_num
  · rfl

theorem globalRankThreshold_eq {P S s : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w)
    (hs : s ⊆ S) {μ : Pt → ℝ} (hμ : Poset.IsLaw s μ) {p : ℕ} (hp : p ≤ bandCount P step)
    (m k : ℕ) {a : Pt} (ha : a ∈ s) :
    globalRankThreshold (s := s) d μ p m k a = (if k < rankBin s μ (d.rank p) m a then 1 else 0) := by
  unfold globalRankThreshold
  congr 1
  apply propext
  constructor
  · rintro ⟨z,hz,hza,hk⟩
    rcases lt_or_eq_of_le hza with hlt | heq
    · exact hk.trans_le (Poset.gridBin_monotone m (Poset.midrank_lt_of_lt hμ hz ha hlt).le)
    · obtain rfl := d.rank_injOn hp (hs hz) (hs ha) heq
      exact hk
  · exact fun h => ⟨a,ha,le_rfl,h⟩

def rankThreshold {α : Type*} (s : Finset α) (μ u : α → ℝ) (m k : ℕ) (a : α) : ℝ :=
  if k < rankBin s μ u m a then 1 else 0

theorem rankThreshold_mono {α : Type*} {s : Finset α} {μ u : α → ℝ} (hμ : Poset.IsLaw s μ)
    (m k : ℕ) {a b : α} (ha : a ∈ s) (hb : b ∈ s) (hab : u a < u b) :
    rankThreshold s μ u m k a ≤ rankThreshold s μ u m k b := by
  have hh : rankBin s μ u m a ≤ rankBin s μ u m b :=
    Poset.gridBin_monotone m (Poset.midrank_lt_of_lt hμ ha hb hab).le
  unfold rankThreshold
  by_cases h : k < rankBin s μ u m a
  · simp [h,h.trans_le hh]
  · simp only [ite_eq_right h]
    split_ifs <;> norm_num

theorem distinguish_rankBins {α : Type*} {s : Finset α} {μ u : α → ℝ} (hμ : Poset.IsLaw s μ)
    {m : ℕ} (hm : 0 < m) {a b : α} (ha : a ∈ s) (hb : b ∈ s) :
    rankBin s μ u m a ≠ rankBin s μ u m b ↔
      ∃ k ∈ range m, rankThreshold s μ u m k a ≠ rankThreshold s μ u m k b := by
  constructor
  · intro h
    rcases lt_or_gt_of_ne h with hab | hba
    · exact ⟨rankBin s μ u m a, mem_range.mpr (rankBin_lt hμ hm ha), by simp [rankThreshold,hab]⟩
    · exact ⟨rankBin s μ u m b, mem_range.mpr (rankBin_lt hμ hm hb), by simp [rankThreshold,hba]⟩
  · rintro ⟨k,_,h⟩ he
    exact h (by unfold rankThreshold; rw [he])

theorem card_cells_le {α : Type*} {s : Finset α} {μ u v : α → ℝ} (hμ : Poset.IsLaw s μ)
    {m : ℕ} (hm : 0 < m) : (s.image (Poset.cellAt s μ u v m)).card ≤ m^2 := by
  have h : s.image (Poset.cellAt s μ u v m) ⊆ range m ×ˢ range m := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_range.mpr (rankBin_lt hμ hm ha), mem_range.mpr (rankBin_lt hμ hm ha)⟩
  simpa [pow_two] using card_le_card h

theorem BandData.exists_cellBits {P S s : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w)
    (hs : s ⊆ S) {μ : Pt → ℝ} (hμ : Poset.IsLaw s μ) {r m : ℕ} (hr : r < bandCount P step) (hm : 0 < m) :
    let f := Poset.cellAt s μ (d.rank r) (d.rank (r+1)) m
    ∃ J : Finset CutBit, J.card ≤ 2*m ∧ (∀ b ∈ J, d.isBit b ∧ b.1 = r) ∧
      (∀ a ∈ s, ∀ b ∈ s, f a ≠ f b ↔ ∃ c ∈ J, c.2 a ≠ c.2 b) ∧ (s.image f).card ≤ m^2 := by
  dsimp only
  let b₀ := fun k => (r, globalRankThreshold (s := s) d μ r m k)
  let b₁ := fun k => (r, globalRankThreshold (s := s) d μ (r+1) m k)
  let J := (range m).image b₀ ∪ (range m).image b₁
  have hJ : J.card ≤ 2*m := by
    refine (card_union_le _ _).trans ?_
    simpa [two_mul] using Nat.add_le_add
      (card_image_le (s := range m) (f := b₀)) (card_image_le (s := range m) (f := b₁))
  have hBit (p k : ℕ) : ∀ a ∈ S, globalRankThreshold (s := s) d μ p m k a = 0 ∨
      globalRankThreshold (s := s) d μ p m k a = 1 := by
    intro a ha
    unfold globalRankThreshold
    split_ifs <;> simp
  have hMono (p k : ℕ) : ∀ a ∈ S, ∀ c ∈ S, d.rank p a < d.rank p c →
      globalRankThreshold (s := s) d μ p m k a ≤ globalRankThreshold (s := s) d μ p m k c :=
    fun a ha c hc h => globalRankThreshold_mono d μ p m k h
  have hEq (p : ℕ) (hp : p ≤ bandCount P step) (k : ℕ) {a : Pt} (ha : a ∈ s) :
      globalRankThreshold (s := s) d μ p m k a = rankThreshold s μ (d.rank p) m k a :=
    globalRankThreshold_eq d hs hμ hp m k ha
  refine ⟨J, hJ, ?_, ?_, card_cells_le hμ hm⟩
  · intro b hb
    rcases mem_union.mp hb with h | h
    · obtain ⟨k,_,rfl⟩ := mem_image.mp h
      exact ⟨⟨hr,hBit _ _,Or.inl (hMono _ _)⟩,rfl⟩
    · obtain ⟨k,_,rfl⟩ := mem_image.mp h
      exact ⟨⟨hr,hBit _ _,Or.inr (hMono _ _)⟩,rfl⟩
  · intro a ha b hb
    have h₀ := distinguish_rankBins (u := d.rank r) hμ hm ha hb
    have h₁ := distinguish_rankBins (u := d.rank (r+1)) hμ hm ha hb
    constructor
    · intro h
      by_cases hF : rankBin s μ (d.rank r) m a = rankBin s μ (d.rank r) m b
      · have hS : rankBin s μ (d.rank (r+1)) m a ≠ rankBin s μ (d.rank (r+1)) m b :=
          fun he => h (Prod.ext hF he)
        obtain ⟨k,hk,he⟩ := h₁.mp hS
        exact ⟨b₁ k,mem_union_right _ (mem_image_of_mem _ hk),by dsimp [b₁]; rwa [hEq _ hr k ha, hEq _ hr k hb]⟩
      · obtain ⟨k,hk,he⟩ := h₀.mp hF
        exact ⟨b₀ k,mem_union_left _ (mem_image_of_mem _ hk),by dsimp [b₀]; rwa [hEq _ hr.le k ha, hEq _ hr.le k hb]⟩
    · rintro ⟨c,hc,hNE⟩ he
      rcases mem_union.mp hc with h | h
      · obtain ⟨k,hk,rfl⟩ := mem_image.mp h
        dsimp [b₀] at hNE
        rw [hEq _ hr.le k ha, hEq _ hr.le k hb] at hNE
        exact (h₀.mpr ⟨k,hk,hNE⟩) (congrArg Prod.fst he)
      · obtain ⟨k,hk,rfl⟩ := mem_image.mp h
        dsimp [b₁] at hNE
        rw [hEq _ hr k ha, hEq _ hr k hb] at hNE
        exact (h₁.mpr ⟨k,hk,hNE⟩) (congrArg Prod.snd he)

end Erdos838
