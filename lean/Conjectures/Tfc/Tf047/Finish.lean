import Conjectures.Tfc.Tf047.Selection
import Conjectures.Tfc.Tf047.Entry
import Conjectures.Tfc.Tf047.Uniform
import Conjectures.Tfc.Tf047.UniClip
open TfcTf000 TfcTf000.AlphaZero MeasureTheory Filter Topology Set
noncomputable section
namespace TF47

theorem finish : Endgame := by
  intro N s C a hq F R hf hr tr K hc hK
  let : Nonempty (Fin N) := ⟨⟨0,by have := s.hN; omega⟩⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space N) (show (0:ℝ) ≤ 1 by norm_num)
  have hn (r : ℝ) (h : 0 ≤ r) : ‖r • e‖ = r := by
    rw [norm_smul,Real.norm_of_nonneg h,he,mul_one]
  have heq i r (h : 0 ≤ r) : F i r = a.ρ i (r • e) := by
    simpa only [hn r h] using hf i (r • e)
  have hm i : AntitoneOn (F i) (Ici 0) := by
    intro x hx y hy hxy
    rw [heq i x hx,heq i y hy]
    exact a.anti i _ _ (by rw [hn x hx,hn y hy]; exact hxy)
  let I := fun i (t : ℝ) => F i (max (R i-Real.exp (-t/s.α i)) 0)
  let O := fun i (t : ℝ) => F i (max (R i+Real.exp (-t/s.α i)) 0)
  have hd (i : ℕ) (x y : ℝ) (h : x ≤ y) :
      Real.exp (-y/s.α i) ≤ Real.exp (-x/s.α i) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg h) (s.ha i).le)
  have hi i : AntitoneOn (I i) (Ioi 0) := by
    intro x _ y _ h
    exact hm i (mem_Ici.mpr (le_max_right _ _)) (mem_Ici.mpr (le_max_right _ _))
      (max_le_max (sub_le_sub_left (hd i x y h) _) le_rfl)
  have ho i : MonotoneOn (O i) (Ioi 0) := by
    intro x _ y _ h
    exact hm i (mem_Ici.mpr (le_max_right _ _)) (mem_Ici.mpr (le_max_right _ _))
      (max_le_max (add_le_add le_rfl (hd i x y h)) le_rfl)
  have hb : ∀ᶠ i in atTop, ∀ t, 0<t → I i t ∈ Icc 0 2 ∧ O i t ∈ Icc 0 2 := by
    filter_upwards [a.peakLimit.eventually (gt_mem_nhds one_lt_two)] with i h t _
    have h1 (r : ℝ) : F i (max r 0) ∈ Icc 0 2 := by
      rw [heq i _ (le_max_right _ _)]
      exact ⟨(a.pos i _).le,(a.anti i 0 _ (by simp)).trans h.le⟩
    exact ⟨h1 _,h1 _⟩
  have te := s.ta.mul_const (Real.log 2)
  rw [zero_mul] at te
  apply unclip F R s.α s.ha s.ta (unitRadius_pos N) tr K hc hK
  refine uniformEventually I O pin pout (Eventually.of_forall hi) (Eventually.of_forall ho) hb
    (fun i => mul_pos (s.ha i) (Real.log_pos one_lt_two)) te pin_cont.continuousOn
    pout_cont.continuousOn ?_ K hc hK
  intro φ t T u v hφ ht tt il iu ol ou
  refine sample selectBranches (a.subseq φ hφ) (fun i => hq (φ i)) (F ∘ φ) (R ∘ φ)
    (fun i => hf (φ i)) (fun i => hm (φ i)) e he ?_ (tr.comp hφ.tendsto_atTop)
    t T u v ht tt il iu ol ou
  filter_upwards [hφ.tendsto_atTop.eventually hr] with i h
  exact ⟨h.1,(h.2 _ h.1.le).mpr rfl⟩
end TF47
