import Conjectures.Goldbach.Ogp12FactorWeighted.FwGSize

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace Difference
open Finset
noncomputable section

open Conjectures.Goldbach.Ogp12FiWeighted_aux
variable {S T : Finset Pt} {x y : Pt}

def tile (d a : ℤ) := 2 * a / d

lemma tile_mem {d a : ℤ} (hd : 0 < d) (ha : |a| ≤ d) :
    tile d a ∈ Icc (-2 : ℤ) 2 := by
  rw [mem_Icc,tile]
  rw [abs_le] at ha
  constructor
  · rw [Int.le_ediv_iff_mul_le hd]; linarith
  · rw [← Int.lt_add_one_iff,Int.ediv_lt_iff_lt_mul hd]; linarith

lemma tile_close {d a b : ℤ} (hd : 0 < d) (h : tile d a = tile d b) :
    2 * |a-b| ≤ d := by
  have he := Int.emod_add_ediv_mul (2*a) d
  unfold tile at h
  rw [h] at he
  have he' := Int.emod_add_ediv_mul (2*b) d
  rw [← abs_of_pos (by decide : (0 : ℤ) < 2), ← abs_mul, abs_le]
  constructor <;> linarith [Int.emod_lt_of_pos (2*a) hd,Int.emod_lt_of_pos (2*b) hd,
    Int.emod_nonneg (2*a) hd.ne',Int.emod_nonneg (2*b) hd.ne']

def patch (x y w : Pt) := (tile (wedge x y) (wedge x w), tile (wedge x y) (wedge y w))

lemma patch_dense (h : Frame S x y) (ht : T ⊆ S) (hne : T.Nonempty) :
    ∃ W ⊆ T, T.card ≤ 25 * W.card ∧
      ∀ w ∈ diffs W, 2 * |wedge x w| ≤ wedge x y ∧ 2 * |wedge y w| ≤ wedge x y := by
  let f := patch x y
  have hi : T.image f ⊆ Icc (-2 : ℤ) 2 ×ˢ Icc (-2 : ℤ) 2 := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨tile_mem h.pos (h.top x h.left w (ht hw)),
      tile_mem h.pos (h.top y h.right w (ht hw))⟩
  have hc : (T.image f).card ≤ 25 := (card_le_card hi).trans (by
    rw [card_product,Int.card_Icc]; decide)
  obtain ⟨z,_,hm⟩ := exists_max_image (T.image f)
    (fun a => (T.filter fun w => f w = a).card) (hne.image f)
  refine ⟨T.filter fun w => f w = z,filter_subset _ _,
    (card_le_mul_card_image (f := f) T _ hm).trans ?_,?_⟩
  · rw [mul_comm 25]
    exact Nat.mul_le_mul_left _ hc
  · intro w hw
    obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hw
    obtain ⟨hu,hv,_⟩ := mem_offDiag.mp huv
    have he : patch x y u = patch x y v := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
    have hw (a : Pt) : wedge a (dif (u,v)) = wedge a u - wedge a v := by
      simp only [wedge,dif,Prod.fst_sub,Prod.snd_sub];ring
    rw [hw,hw]
    exact ⟨tile_close h.pos (congrArg Prod.fst he),tile_close h.pos (congrArg Prod.snd he)⟩

lemma small_wedge {u v : Pt} (hp : 0 < wedge x y)
    (hu : 2 * |wedge x u| ≤ wedge x y ∧ 2 * |wedge y u| ≤ wedge x y)
    (hv : |wedge x v| ≤ wedge x y ∧ |wedge y v| ≤ wedge x y) :
    |wedge u v| ≤ wedge x y := by
  have hid : wedge x y * wedge u v = wedge x u * wedge y v - wedge y u * wedge x v := by
    unfold wedge; ring
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← abs_of_pos hp, ← abs_mul, hid]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hp]
  have h₁ := mul_le_mul_of_nonneg_left hv.2 (abs_nonneg (wedge x u))
  have h₂ := mul_le_mul_of_nonneg_left hv.1 (abs_nonneg (wedge y u))
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hu.1 hp.le,mul_le_mul_of_nonneg_right hu.2 hp.le]

theorem enlarge_frame (h : Frame S x y) (ht : T ⊆ S) (hne : T.Nonempty) :
    ∃ W ⊆ T, T.card ≤ 25 * W.card ∧ Frame (S ∪ diffs W) x y := by
  obtain ⟨W,hw,hc,hs⟩ := patch_dense h ht hne
  have hh (v : Pt) (hv : v ∈ S ∪ diffs W) :
      |wedge x v| ≤ wedge x y ∧ |wedge y v| ≤ wedge x y := by
    rcases mem_union.mp hv with hv|hv
    · exact ⟨h.top x h.left v hv,h.top y h.right v hv⟩
    · obtain ⟨h₁,h₂⟩ := hs v hv
      have hx := h.pos
      constructor <;> omega
  refine ⟨W,hw,hc,mem_union_left _ h.left,mem_union_left _ h.right,h.prim,h.pos,?_⟩
  intro u hu v hv
  rcases mem_union.mp hu with hu|hu'
  · rcases mem_union.mp hv with hv|hv'
    · exact h.top u hu v hv
    · rw [wedge_reverse,abs_neg]
      exact small_wedge h.pos (hs v hv') (hh u (mem_union_left _ hu))
  · exact small_wedge h.pos (hs u hu') (hh v hv)

end
end Difference
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
