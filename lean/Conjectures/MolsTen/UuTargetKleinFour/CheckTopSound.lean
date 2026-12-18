import Conjectures.MolsTen.UuTargetKleinFour.SupportCore
import Conjectures.MolsTen.UuTargetKleinFour.SparseSound
import Conjectures.MolsTen.UuTargetKleinFour.PlaneSound
import Conjectures.MolsTen.UuTargetKleinFour.WitnessExist
import Conjectures.MolsTen.UuTargetKleinFour.Split
import Conjectures.MolsTen.UuTargetKleinFour.Verify
import Conjectures.MolsTen.UuTargetKleinFour.Close
import Conjectures.MolsTen.UuTargetKleinFour.CarrierSound

namespace KTen.Front

private theorem live_at (f t : Packed) (c : ColMap) (m : MMap) (a : Ax)
    (hf : Legal (decode f)) (hm : Middle (decode f) (readT t) c m) (h : Mark) :
    ∃ v, v < 36 ∧ Meet f m a h v := by
  obtain ⟨x,y,z,hx,hy,hz,l,n,r⟩ := split_sound f (readT t) c m hf hm h
  fin_cases a
  · exact ⟨6*x+y,by omega,l⟩
  · exact ⟨6*y+z,by omega,n⟩
  · exact ⟨6*x+z,by omega,r⟩

private theorem pack_live (f t : Packed) (graphs : Ax → Packed) (c : ColMap) (m : MMap)
    (hf : Legal (decode f)) (hp : Paint (decode f) (readT t) c)
    (hm : Middle (decode f) (readT t) c m)
    (hg : ∀ a, IsoOk (coord f (a+1)) (coord f (a+2)) (graphs a)) (a : Ax) :
    ∃ i v : Nat,
      ((poolAt f t graphs a).map Prod.snd)[i]? = some v ∧
      edgeAt (fromPool (graphs a) (coord t a) (poolAt f t graphs a) i) = c a ∧
      ∀ h : Mark, ∀ u : Nat, u < 36 → Meet f m a h u →
        v.testBit (36*h.val+u) = true := by
  obtain ⟨j,hw⟩ := witness_exists f t (graphs a) c a hp (hg a)
  let v := Carrier.entry f t (graphs a) a j
  have hl : ∀ h : Mark, ∃ u, u < 36 ∧ v.testBit (36*h.val+u) = true := by
    intro h
    obtain ⟨u,hu,he⟩ := live_at f t c m a hf hm h
    exact ⟨u,hu,Carrier.entry_hit f t (graphs a) c m a j hw hp (hg a) hm h u hu he⟩
  have hv : (j,v) ∈ poolAt f t graphs a := Carrier.front_mem f t (graphs a) c a j hw hp (hg a) hl
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hv
  refine ⟨i,v,?_,?_,Carrier.entry_hit f t (graphs a) c m a j hw hp (hg a) hm⟩
  · rw [List.getElem?_map,hi]; rfl
  · unfold fromPool
    rw [hi]
    exact Quick.quick_sound (graphs a) (coord t a) j (c a) hw (hg a).cols

private theorem test_at (f : Packed) (m : MMap) (a : Ax) (v : Nat)
    (hit : ∀ h : Mark, ∀ u : Nat, u < 36 → Meet f m a h u →
      v.testBit (36*h.val+u) = true) (r x y : Nat) (hr : r < 4)
    (hx : x < 6) (hy : y < 6) (h : Meet f m a ⟨r,hr⟩ (6*x+y)) :
    v.testBit (36*r+6*x+y) = true := by
  rw [Nat.add_assoc]
  exact hit ⟨r,hr⟩ (6*x+y) (by omega) h

private theorem no_pattern (f t : Packed) (graphs : Ax → Packed) (c : ColMap) (m : MMap)
    (ps : Ax → List (Nat × Nat))
    (hf : Legal (decode f)) (_hp : Paint (decode f) (readT t) c)
    (hm : Middle (decode f) (readT t) c m) (hl : Low (readT t) c m)
    (bounds : ∀ a, ∀ v ∈ (ps a).map Prod.snd, v < 2^144)
    (live : ∀ a, ∃ i v : Nat,
      ((ps a).map Prod.snd)[i]? = some v ∧
      edgeAt (fromPool (graphs a) (coord t a) (ps a) i) = c a ∧
      ∀ h : Mark, ∀ u : Nat, u < 36 → Meet f m a h u →
        v.testBit (36*h.val+u) = true)
    (ht : Fast.staged ((ps 0).map Prod.snd) ((ps 1).map Prod.snd) ((ps 2).map Prod.snd)
      (inspectAt f t (graphs 0) (graphs 1) (graphs 2) (ps 0) (ps 1) (ps 2)) = true) : False := by
  obtain ⟨i,x,hi,ei,xi⟩ := live 0
  obtain ⟨j,y,hj,ej,yj⟩ := live 1
  obtain ⟨k,z,hk,ek,zk⟩ := live 2
  have tri : ∀ r : Nat, r < 4 → ∃ a b w : Nat, a < 6 ∧ b < 6 ∧ w < 6 ∧
      x.testBit (36*r+6*a+b) = true ∧ y.testBit (36*r+6*b+w) = true ∧
      z.testBit (36*r+6*a+w) = true := by
    intro r hr
    obtain ⟨u,v,w,hu,hv,hw,l₀,l₁,l₂⟩ := split_sound f (readT t) c m hf hm ⟨r,hr⟩
    exact ⟨u,v,w,hu,hv,hw,test_at f m 0 x xi r u v hr hu hv l₀,
      test_at f m 1 y yj r v w hr hv hw l₁,test_at f m 2 z zk r u w hr hu hw l₂⟩
  let p := fromPool (graphs 0) t.1 (ps 0) i
  let q := fromPool (graphs 1) t.2.1 (ps 1) j
  let s := fromPool (graphs 2) t.2.2 (ps 2) k
  have hc := Fast.staged_good ((ps 0).map Prod.snd) ((ps 1).map Prod.snd)
    ((ps 2).map Prod.snd) i j k x y z (bounds 0) (bounds 1) (bounds 2) hi hj hk tri ht
  change RunnerS.close f t (p,q,s) (relAt (ps 0) i,relAt (ps 1) j,relAt (ps 2) k) = true at hc
  unfold relAt at hc
  rw [hi,hj,hk] at hc
  exact RunnerS.tail f t m c p q s x y z hf hm hl ei ej ek xi yj zk hc

theorem checkTop_sound (f t : Packed) (graphs : Ax → Packed) (c : ColMap) (m : MMap)
    (hf : Legal (decode f)) (hp : Paint (decode f) (readT t) c)
    (hm : Middle (decode f) (readT t) c m) (hl : Low (readT t) c m)
    (hg : ∀ a, IsoOk (coord f (a+1)) (coord f (a+2)) (graphs a))
    (ht : checkTop f t graphs = true) : False := by
  exact no_pattern f t graphs c m (poolAt f t graphs) hf hp hm hl
    (fun a => Carrier.front_bound f t (graphs a) a) (pack_live f t graphs c m hf hp hm hg) ht

end KTen.Front

namespace KTen.Front

private theorem present_at (f t : Packed) (graphs : Ax → Packed) (c : ColMap) (m : MMap)
    (hf : Legal (decode f)) (hp : Paint (decode f) (readT t) c)
    (hm : Middle (decode f) (readT t) c m)
    (hg : ∀ a, IsoOk (coord f (a+1)) (coord f (a+2)) (graphs a))
    (a : Ax) (p : Nat × Nat) (hv : Dense.Visible p)
    (he : Dense.view p = poolAt f t graphs a) :
    ∃ j v : Nat, Support.Present p j v ∧
      edgeAt (Quick.quick (graphs a) (coord t a) j) = c a ∧
      ∀ h : Mark, ∀ u : Nat, u < 36 → Meet f m a h u →
        v.testBit (36*h.val+u) = true := by
  obtain ⟨i,v,hi,ei,vi⟩ := pack_live f t graphs c m hf hp hm hg a
  rw [List.getElem?_map] at hi
  unfold fromPool at ei
  cases q : (poolAt f t graphs a)[i]? with
  | none => rw [q] at hi; contradiction
  | some w =>
    rcases w with ⟨j,x⟩
    rw [q] at hi ei
    have eq : x = v := Option.some.inj hi
    subst x
    have q' : (j,v) ∈ Dense.view p := by
      rw [he]
      exact List.mem_iff_getElem?.mpr ⟨i,q⟩
    exact ⟨j,v,(Support.view_iff p hv j v).mp q',ei,vi⟩

private theorem restore_at (f t : Packed) (graphs : Ax → Packed) (c : ColMap) (m : MMap)
    (a : Ax) (p : Nat × Nat) (hv : Dense.Visible p) (j v : Nat) (hp : Support.Present p j v)
    (ej : edgeAt (Quick.quick (graphs a) (coord t a) j) = c a)
    (vj : ∀ h : Mark, ∀ u : Nat, u < 36 → Meet f m a h u → v.testBit (36*h.val+u) = true) :
    ∃ i x : Nat,
      ((Dense.view p).map Prod.snd)[i]? = some x ∧
      edgeAt (fromPool (graphs a) (coord t a) (Dense.view p) i) = c a ∧
      ∀ h : Mark, ∀ u : Nat, u < 36 → Meet f m a h u →
        x.testBit (36*h.val+u) = true := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ((Support.view_iff p hv j v).mpr hp)
  refine ⟨i,v,?_,?_,vj⟩
  · rw [List.getElem?_map,hi]; rfl
  · unfold fromPool
    rw [hi]
    exact ej

set_option maxHeartbeats 4000000 in
theorem joined_sound_core (i j k x y z : Nat) (c : ColMap) (m : MMap)
    (hf : Legal (decode (farPack (i,j,k)))) (hp : Paint (decode (farPack (i,j,k))) (readT (x,y,z)) c)
    (hm : Middle (decode (farPack (i,j,k))) (readT (x,y,z)) c m)
    (hl : Low (readT (x,y,z)) c m)
    (hg : ∀ a, IsoOk (coord (farPack (i,j,k)) (a+1)) (coord (farPack (i,j,k)) (a+2))
      (Batch.graphs (i,j,k) a))
    (ht : Support.joined i j k x y z = true) : False := by
  let f := farPack (i,j,k)
  let t : Packed := (x,y,z)
  let gs := Batch.graphs (i,j,k)
  let a := Dense.bound j k x 0
  let b := Dense.bound k i y 0
  let d := Dense.bound i j z 1
  have va := Dense.visible j k x 0
  have vb := Dense.visible k i y 0
  have vd := Dense.visible i j z 1
  obtain ⟨ia,u,pa,ea,ua⟩ := present_at f t gs c m hf hp hm hg 0 a va (Dense.view_eq j k x 0)
  obtain ⟨ib,v,pb,eb,vb'⟩ := present_at f t gs c m hf hp hm hg 1 b vb (Dense.view_eq k i y 0)
  obtain ⟨id,w,pd,ed,wd⟩ := present_at f t gs c m hf hp hm hg 2 d vd (Dense.view_eq i j z 1)
  have tri : Support.Links u v w := by
    intro r hr
    obtain ⟨l,n,s,hl',hn,hs,l₀,l₁,l₂⟩ := split_sound f (readT t) c m hf hm ⟨r,hr⟩
    exact ⟨l,n,s,hl',hn,hs,test_at f m 0 u ua r l n hr hl' hn l₀,
      test_at f m 1 v vb' r n s hr hn hs l₁,test_at f m 2 w wd r l s hr hl' hs l₂⟩
  let d' := Support.select d (Support.compose (Support.union a) (Support.union b))
  let a' := Support.select a (Support.compose (Support.union d') (Support.flip (Support.union b)))
  let b' := Support.select b (Support.compose (Support.flip (Support.union a)) (Support.union d'))
  have va' : Dense.Visible a' := Support.select_visible a _ va
  have vb'' : Dense.Visible b' := Support.select_visible b _ vb
  have vd' : Dense.Visible d' := Support.select_visible d _ vd
  have kept : Support.Present a' ia u ∧ Support.Present b' ib v ∧ Support.Present d' id w :=
    Support.tri_kept a b d ia ib id u v w va vb vd pa pb pd tri
  change Support.check f t (gs 0) (gs 1) (gs 2) a b d = true at ht
  rw [Support.check_through f t (gs 0) (gs 1) (gs 2) a b d ia ib id u v w va vb vd pa pb pd tri] at ht
  change Support.finish f t (gs 0) (gs 1) (gs 2) a' b' d' = true at ht
  unfold Support.finish at ht
  rw [Dense.dense_eq a' b' d' va' vb'' vd'] at ht
  let ps : Ax → List (Nat × Nat) := ![Dense.view a', Dense.view b', Dense.view d']
  refine no_pattern f t gs c m ps hf hp hm hl ?_ ?_ ht
  · intro r
    fin_cases r
    · exact (Dense.compress_eq a' va').2
    · exact (Dense.compress_eq b' vb'').2
    · exact (Dense.compress_eq d' vd').2
  · intro r
    fin_cases r
    · exact restore_at f t gs c m 0 a' va' ia u kept.1 ea ua
    · exact restore_at f t gs c m 1 b' vb'' ib v kept.2.1 eb vb'
    · exact restore_at f t gs c m 2 d' vd' id w kept.2.2 ed wd

end KTen.Front

