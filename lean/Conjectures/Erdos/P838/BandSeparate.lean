import Conjectures.Erdos.P838.BandCuts

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838

theorem CoherentCut.exists_separating_time {S A B : Finset Pt} (C : CoherentCut S) (hS : Regular S)
    (hAS : A ⊆ S) (hBS : B ⊆ S) (hAB : ∀ a ∈ A, ∀ b ∈ B, C.before a b) :
    ∃ t : ℝ, ∀ a ∈ A, ∀ b ∈ B, score b t < score a t := by
  let lo := ((A ×ˢ B).filter (fun z => x z.2 < x z.1)).image (fun z => time true z.2 z.1)
  let hi := ((A ×ˢ B).filter (fun z => x z.1 < x z.2)).image (fun z => time true z.1 z.2)
  have hlt : ∀ l ∈ lo, ∀ r ∈ hi, l < r := by
    intro l hl r hr
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hl
    obtain ⟨⟨c, d⟩, hcd, rfl⟩ := mem_image.mp hr
    have hab' := (mem_filter.mp hab).2
    have hcd' := (mem_filter.mp hcd).2
    obtain ⟨ha, hb⟩ := mem_product.mp (mem_filter.mp hab).1
    obtain ⟨hc, hd⟩ := mem_product.mp (mem_filter.mp hcd).1
    let t := time true b a
    by_contra! hbad
    have h₁ : score a t ≤ score b t :=
      le_of_not_gt (fun h => (lt_irrefl t) ((score_right_iff hab' t).mp h))
    have h₂ : score c t ≤ score d t :=
      le_of_not_gt (fun h => hbad.not_gt ((score_left_iff hcd' t).mp h))
    have haT : t < C.cutTime a := (score_right_iff hab' _).mp (hAB a ha b hb).1
    have hbT : t < C.cutTime b := (score_right_iff hab' _).mp (hAB a ha b hb).2
    have hcT : C.cutTime c < t := ((score_left_iff hcd' _).mp (hAB c hc d hd).1).trans_le hbad
    have hdT : C.cutTime d < t := ((score_left_iff hcd' _).mp (hAB c hc d hd).2).trans_le hbad
    have h₃ := score_between hdT.le haT.le (hAB a ha d hd).2 (hAB a ha d hd).1
    have h₄ := score_between hcT.le hbT.le (hAB c hc b hb).1 (hAB c hc b hb).2
    linarith
  obtain ⟨t, htlo, hthi⟩ := exists_cut_between lo hi hlt
  refine ⟨t, fun a ha b hb => ?_⟩
  have hmem : (a,b) ∈ A ×ˢ B := mem_product.mpr ⟨ha, hb⟩
  rcases lt_trichotomy (x a) (x b) with h | h | h
  · exact (score_left_iff h _).mpr (hthi _ (mem_image.mpr ⟨(a,b), mem_filter.mpr ⟨hmem, h⟩, rfl⟩))
  · obtain rfl := hS.inj (hAS ha) (hBS hb) h
    exact (C.before_irrefl _ (hAB a ha a hb)).elim
  · exact (score_right_iff h _).mpr (htlo _ (mem_image.mpr ⟨(a,b), mem_filter.mpr ⟨hmem, h⟩, rfl⟩))

theorem CoherentCut.exists_separating_line {S A B : Finset Pt} (C : CoherentCut S) (hS : Regular S)
    (hAS : A ⊆ S) (hBS : B ⊆ S) (hAB : ∀ a ∈ A, ∀ b ∈ B, C.before a b) :
    ∃ t c : ℝ, (∀ a ∈ A, c < score a t) ∧ ∀ b ∈ B, score b t < c := by
  obtain ⟨t, ht⟩ := C.exists_separating_time hS hAS hBS hAB
  obtain ⟨c, hB, hA⟩ := exists_cut_between (B.image (fun b => score b t)) (A.image (fun a => score a t))
    (by
      intro l hl r hr
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hl
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr
      exact ht a ha b hb)
  exact ⟨t, c, fun a ha => hA _ (mem_image_of_mem _ ha), fun b hb => hB _ (mem_image_of_mem _ hb)⟩

end Erdos838
