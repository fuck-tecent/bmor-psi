import Conjectures.MolsTen.UuTargetKleinFour.Color
import Conjectures.MolsTen.UuTargetKleinFour.Wheel
import Conjectures.MolsTen.UuTargetKleinFour.Witness

namespace KTen.Front

theorem witness_exists (f t g : Packed) (c : ColMap) (a : Ax)
    (hp : Paint (decode f) (readT t) c)
    (hg : IsoOk (coord f (a+1)) (coord f (a+2)) g) :
    ∃ i : Nat, Witness g (coord t a) i (c a) := by
  obtain ⟨d,hd,he⟩ := Color.lift_onto hg (c a) (hp.bound a) (hp.missing a) (hp.proper a)
  let canonicalPaint := fun e : Edge => d e.1 e.2
  have hd' : EdgePaint g.1 canonicalPaint := by
    refine ⟨fun e => hd.bound _ _, fun e => hd.miss _ _,?_⟩
    intro e u hl hv h
    rcases e with ⟨x,y⟩
    rcases u with ⟨r,s⟩
    change x = r ∨ y = s at h
    rcases h with rfl|rfl
    · exact Prod.ext rfl (hd.row x y s hl hv)
    · exact Prod.ext (hd.col x r y hl hv) rfl
  obtain ⟨i,j,l,n,r,hq,hc,hr⟩ := color_sound g.1 canonicalPaint hg.shape hd'
  obtain ⟨v,hv,hw⟩ := wheel_sound _ _ _ _ _ hg.shape hq
  have hbits (m : Mark) (e : Edge) :
      c a e = m.val ↔ (pm g.1 (r m)).testBit (index (key g e)) = true := by
    rw [← he e]
    exact hc.2.2 m _ _
  have eq : chosen g (coord t a) v = r := by
    funext m
    unfold chosen wire
    rw [read_slot,canon_index]
    exact hw _ (hr m) _ (index_lt _) ((hbits m _).mp (hp.tint a m))
  refine ⟨v, hg.shape, hv, ?_,?_, hp.bound a,?_⟩
  · rw [eq]
    exact hc.2.1
  · rw [eq]
    exact hc.1
  · rw [eq]
    exact hbits

end KTen.Front

