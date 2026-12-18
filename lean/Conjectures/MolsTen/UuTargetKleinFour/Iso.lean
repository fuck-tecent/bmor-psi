import Conjectures.MolsTen.UuTargetKleinFour.Far
import Conjectures.MolsTen.UuTargetKleinFour.IsoModel
import Conjectures.MolsTen.UuTargetKleinFour.IsoFormula
import Conjectures.MolsTen.UuTargetKleinFour.IsoChecks0
import Conjectures.MolsTen.UuTargetKleinFour.IsoChecks1
import Conjectures.MolsTen.UuTargetKleinFour.IsoChecks2

namespace KTen
namespace Iso

theorem marker_iff (x y a b : Un) :
    (marker x y).testBit (6*a.val+b.val) = true ↔ a = x ∧ b = y := by
  change (1 <<< (6*x.val+y.val) : Nat).testBit (6*a.val+b.val) = true ↔ _
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem board_iff (r c : Nat) (g : Packed) (x y : Un) :
    (board r c g).testBit (6*x.val+y.val) = true ↔
    ∃ p : Place, x = remap g.2.1 (unpack r p) ∧ y = remap g.2.2 (unpack c p) := by
  rw [board,Far.bit_iff]
  constructor
  · rintro ⟨p,_,h⟩
    exact ⟨p,(marker_iff _ _ _ _).mp h⟩
  · rintro ⟨p,h⟩
    exact ⟨p,List.mem_finRange p,(marker_iff _ _ _ _).mpr h⟩

theorem target_iff : ∀ (k : Mark) (x y : Un),
    (target k.val).testBit (6*x.val+y.val) = true ↔ VoidEdge k.val x y := by
  unfold VoidEdge
  decide +kernel

theorem valid_sound {r c : Nat} {g : Packed} (h : valid r c g = true) :
    IsoOk r c g := by
  rw [valid,Bool.and_eq_true] at h
  have hk : g.1 < 4 := Nat.lt_succ_of_le (Nat.ble_eq.mp h.1)
  have he := Nat.beq_eq.mp h.2
  have image (x y : Un) : VoidEdge g.1 x y ↔
      ∃ p, x = remap g.2.1 (unpack r p) ∧ y = remap g.2.2 (unpack c p) := by
    exact (target_iff ⟨g.1,hk⟩ x y).symm.trans
      (by change (target g.1).testBit (6*x.val+y.val) = true ↔ _; rw [← he,board_iff])
  have diag (x : Un) := (image x x).mp (Or.inl rfl)
  have hr : Function.Surjective (remap g.2.1) := by
    intro x
    obtain ⟨p,hp,_⟩ := diag x
    exact ⟨unpack r p,hp.symm⟩
  have hc : Function.Surjective (remap g.2.2) := by
    intro x
    obtain ⟨p,_,hp⟩ := diag x
    exact ⟨unpack c p,hp.symm⟩
  have hr' := Finite.injective_iff_surjective.mpr hr
  have hc' := Finite.injective_iff_surjective.mpr hc
  refine ⟨hk,⟨hr',hr⟩,⟨hc',hc⟩,?_⟩
  intro x y
  rw [image]
  constructor
  · rintro ⟨p,hx,hy⟩
    exact ⟨p,hr' hx,hc' hy⟩
  · rintro ⟨p,rfl,rfl⟩
    exact ⟨p,rfl,rfl⟩

theorem key_eq (i : Nat) (hi : i < 425) :
    Far.edgeKey i = Far.mask (unpack (farAxis i)) := by
  have he : Far.entry i ∈ Far.axes.map Far.entry :=
    List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  rw [← Far.certify] at he
  obtain ⟨f,_,hf⟩ := List.mem_map.mp he
  have hd : Far.digits f = farAxis i := congrArg Prod.fst hf
  have hm : Far.mask f = Far.edgeKey i := congrArg (fun t => t.2.1) hf
  have hu : unpack (farAxis i) = f := by
    funext p
    rw [← hd,unpack,Far.digit_at]
    exact Fin.ext (Nat.mod_eq_of_lt (f p).isLt)
  rw [hu,hm]

theorem check_sound (verified : runRows Far.axes = true) (i j : Nat)
    (hi : i < 425) (hj : j < 425)
    (hp : Function.Injective (fun p : Place => (unpack (farAxis i) p, unpack (farAxis j) p))) :
    IsoOk (farAxis i) (farAxis j) (iso i j) := by
  have hb := List.all_eq_true.mp (List.all_eq_true.mp verified i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj)
  have h : Nat.land (Far.edgeKey i) (Far.edgeKey j) = 0 := by
    rw [key_eq i hi,key_eq j hj]
    exact Far.mask_disjoint hp
  rw [pair,ite_eq_left (Nat.beq_eq.mpr h)] at hb
  exact valid_sound hb



theorem combine (a : Nat) (h : block a = true)
    (t : runRows (Far.axes.drop (a+25)) = true) :
    runRows (Far.axes.drop a) = true := by
  have ht : runRows ((Far.axes.drop a).drop 25) = true := by
    rwa [List.drop_drop]
  change runRows ((Far.axes.drop a).take 25) = true at h
  calc
    _ = runRows (((Far.axes.drop a).take 25) ++ ((Far.axes.drop a).drop 25)) :=
      congrArg runRows (List.take_append_drop 25 (Far.axes.drop a)).symm
    _ = true := by
      unfold runRows at *
      rw [List.all_append,h,ht]
      rfl




theorem full : runRows Far.axes = true := by
  apply combine 0 check00
  apply combine 25 check01
  apply combine 50 check02
  apply combine 75 check03
  apply combine 100 check04
  apply combine 125 check05
  apply combine 150 check06
  apply combine 175 check07
  apply combine 200 check08
  apply combine 225 check09
  apply combine 250 check10
  apply combine 275 check11
  apply combine 300 check12
  apply combine 325 check13
  apply combine 350 check14
  apply combine 375 check15
  apply combine 400 check16
  decide +kernel

end Iso

theorem iso_sound (i j : Nat) (hi : i < 425) (hj : j < 425)
    (hp : Function.Injective (fun p : Place => (unpack (farAxis i) p, unpack (farAxis j) p))) :
    IsoOk (farAxis i) (farAxis j) (iso i j) :=
  Iso.check_sound Iso.full i j hi hj hp

end KTen
