import Conjectures.MolsTen.UuTargetKleinFour.Compute
import Conjectures.MolsTen.UuTargetKleinFour.CheckTopSound
import Conjectures.MolsTen.UuTargetKleinFour.Lift
import Conjectures.MolsTen.UuTargetKleinFour.Transport
import Conjectures.MolsTen.UuTargetKleinFour.Iso
import Conjectures.MolsTen.UuTargetKleinFour.Far
import Conjectures.MolsTen.UuTargetKleinFour.Top

namespace KTen.Batch

theorem compatible (w : Packed) (hb : ∀ a, coord w a < 425)
    (hf : Legal (decode (farPack w))) (a : Ax) :
    IsoOk (coord (farPack w) (a+1)) (coord (farPack w) (a+2)) (graphs w a) := by
  fin_cases a
  · exact iso_sound w.2.1 w.2.2 (hb 1) (hb 2) (hf.2.2 1 2 (by decide))
  · exact iso_sound w.2.2 w.1 (hb 2) (hb 0) (hf.2.2 2 0 (by decide))
  · exact iso_sound w.1 w.2.1 (hb 0) (hb 1) (hf.2.2 0 1 (by decide))

theorem finish (verified : Region 0 131) :
    ¬ ∃ L : Ax → Lab × Lab → Lab, IsArray L ∧ Fixed L := by
  rintro ⟨L,ha,hk⟩
  obtain ⟨f,hf,hg⟩ := lift L ha hk
  obtain ⟨i,hi,j,hj,w,hw,hb,he⟩ := far_complete_ids f hf
  obtain ⟨hu,t,c,m,hp,hm,hl⟩ := transport f _ hf he hg
  obtain ⟨u,ht,rfl⟩ := tops_complete _ t c hu hp
  have ok : Front.checkTop (farPack w) u (graphs w) = true :=
    List.all_eq_true.mp (done verified i j hi hj w hw) u ht
  exact Front.checkTop_sound (farPack w) u (graphs w) c m hu hp hm hl (compatible w hb hu) ok

end KTen.Batch


namespace KTen.Support

theorem joined_sound (i j k x y z : Nat) (c : ColMap) (m : MMap)
    (hf : Legal (decode (farPack (i,j,k)))) (hp : Paint (decode (farPack (i,j,k))) (readT (x,y,z)) c)
    (hm : Middle (decode (farPack (i,j,k))) (readT (x,y,z)) c m)
    (hl : Low (readT (x,y,z)) c m)
    (hb : ∀ a, coord (i,j,k) a < 425) (ht : joined i j k x y z = true) : False :=
  Front.joined_sound_core i j k x y z c m hf hp hm hl (Batch.compatible (i,j,k) hb hf) ht

end KTen.Support


namespace KTen.SupportBatch

theorem finish (verified : Region 0 131) :
    ¬ ∃ L : Ax → Lab × Lab → Lab, IsArray L ∧ Fixed L := by
  rintro ⟨L,ha,hk⟩
  obtain ⟨f,hf,hg⟩ := lift L ha hk
  obtain ⟨i,hi,j,hj,w,hw,hb,he⟩ := far_complete_ids f hf
  obtain ⟨hu,t,c,m,hp,hm,hl⟩ := transport f _ hf he hg
  obtain ⟨u,ht,rfl⟩ := tops_complete _ t c hu hp
  rcases w with ⟨wi,wj,wk⟩
  rcases u with ⟨x,y,z⟩
  have checked : run (wi,wj,wk) = true := done verified i j hi hj (wi,wj,wk) hw
  have ok : Support.joined wi wj wk x y z = true := by
    unfold run at checked
    exact List.all_eq_true.mp checked (x,y,z) ht
  exact Support.joined_sound wi wj wk x y z c m hu hp hm hl hb ok

end KTen.SupportBatch
