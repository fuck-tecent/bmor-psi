import Conjectures.MolsTen.UuTargetKleinZero.Far
import Conjectures.MolsTen.UuTargetKleinZero.Lift
import Conjectures.MolsTen.UuTargetKleinZero.Close
import Conjectures.MolsTen.UuTargetKleinZero.Carrier

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.MolsTen.UuTargetKleinThree and UuTargetKleinFour
by makai891124-prog in goldbach-proofs. The first coordinate has repeated
top colours in this case. Its two remaining matchings must both be tested.
-/

namespace KZero.Proof
open KTen KTen.Front KZero.Palette KZero.Eval

theorem check0_through (f t g0 g1 g2 : Packed) (a b c : Nat × Nat) (i j k x y z : Nat)
    (ha : KTen.Dense.Visible a) (hb : KTen.Dense.Visible b) (hc : KTen.Dense.Visible c)
    (pa : KTen.Support.Present a i x) (pb : KTen.Support.Present b j y) (pc : KTen.Support.Present c k z)
    (ht : KTen.Support.Links x y z) :
    let u := KTen.Support.union a
    let v := KTen.Support.union b
    let c' := KTen.Support.select c (KTen.Support.compose u v)
    let w := KTen.Support.union c'
    let a' := KTen.Support.select a (KTen.Support.compose w (KTen.Support.flip v))
    let b' := KTen.Support.select b (KTen.Support.compose (KTen.Support.flip u) w)
    check0 f t g0 g1 g2 a b c = finish0 f t g0 g1 g2 a' b' c' := by
  have h := KTen.Support.tri_kept a b c i j k x y z ha hb hc pa pb pc ht
  dsimp only at h ⊢
  unfold check0
  simp only [pa.beq_zero, pb.beq_zero, pc.beq_zero, h.1.beq_zero, h.2.1.beq_zero, h.2.2.beq_zero,
    Bool.false_or, Bool.cond_false]

private theorem live0_at (f t : Packed) (c : ColMap) (m : MMap) (a : Ax)
    (hf : Legal (decode f)) (hm : Middle0 (decode f) (readT t) c m) (h : Mark) :
    ∃ v, v < 36 ∧ Meet f m a h v := by
  obtain ⟨x, y, z, hx, hy, hz, l, n, r⟩ := split0_sound f (readT t) c m hf hm h
  fin_cases a
  · exact ⟨6*x+y, by omega, l⟩
  · exact ⟨6*y+z, by omega, n⟩
  · exact ⟨6*x+z, by omega, r⟩


theorem live (f t g : Packed) (c : ColMap) (m : MMap) (a : Ax)
    (hf : Legal (decode f)) (hp : Paint0 (decode f) (readT t) c)
    (hm : Middle0 (decode f) (readT t) c m)
    (hg : IsoOk (coord f (a+1)) (coord f (a+2)) g)
    (ho : a = 0 → Ordered g (c 0)) :
    ∃ i v : Nat, KTen.Support.Present (Pool.stored f t g a) i v ∧ Cert t g c a i ∧
      ∀ h : Mark, ∀ u : Nat, u < 36 → Meet f m a h u →
        v.testBit (36*h.val+u) = true := by
  obtain ⟨i,hw⟩ := get_cert a hp hg ho
  let v := Pool.entry0 f t g a i
  have hit := Pool.entry0_hit f t g c m a i hw hm
  have hl : ∀ h : Mark, ∃ u, u < 36 ∧ v.testBit (36*h.val+u) = true := by
    intro h
    obtain ⟨u,hu,he⟩ := live0_at f t c m a hf hm h
    exact ⟨u,hu,hit h u hu he⟩
  exact ⟨i,v,Pool.present f t g c a i hw hp hl,hw,hit⟩

theorem inspect_false {f t g0 g1 g2 : Packed} {c : ColMap} {m : MMap}
    {i j k x y z : Nat} {xs ys zs : List (Nat × Nat)}
    (hm : Middle0 (decode f) (readT t) c m) (hl : Low0 (readT t) c m)
    (wi : Cert t g0 c 0 i) (wj : Cert t g1 c 1 j) (wk : Cert t g2 c 2 k)
    (hu : Close.Routes f m (x,y,z)) (r s p : Nat)
    (hr : xs[r]? = some (i,x)) (hs : ys[s]? = some (j,y)) (hp : zs[p]? = some (k,z)) :
    inspectAt0 f t g0 g1 g2 xs ys zs (r,s,p) = false := by
  have hy := wj.read
  have hz := wk.read
  rw [ink,ite_eq_right (by decide : (1 : Ax) ≠ 0),show coord t 1 = t.2.1 from rfl] at hy
  rw [ink,ite_eq_right (by decide : (2 : Ax) ≠ 0),show coord t 2 = t.2.2 from rfl] at hz
  unfold inspectAt0
  simp only [KTen.Batch.forceN_eq,fromPool,relAt,List.getElem?_map,hr,hs,hp,
    Option.map_some,Option.getD_some]
  exact Close.via_false wi hm hl hy hz hu

theorem finish_bad {f t g0 g1 g2 : Packed} {c : ColMap} {m : MMap}
    {i j k x y z : Nat} {a b d : Nat × Nat}
    (hm : Middle0 (decode f) (readT t) c m) (hl : Low0 (readT t) c m)
    (wi : Cert t g0 c 0 i) (wj : Cert t g1 c 1 j) (wk : Cert t g2 c 2 k)
    (hu : Close.Routes f m (x,y,z))
    (va : Dense.Visible a) (vb : Dense.Visible b) (vd : Dense.Visible d)
    (pa : KTen.Support.Present a i x) (pb : KTen.Support.Present b j y) (pd : KTen.Support.Present d k z)
    (ht : finish0 f t g0 g1 g2 a b d = true) : False := by
  obtain ⟨r,hr⟩ := List.mem_iff_getElem?.mp ((KTen.Support.view_iff a va i x).mpr pa)
  obtain ⟨s,hs⟩ := List.mem_iff_getElem?.mp ((KTen.Support.view_iff b vb j y).mpr pb)
  obtain ⟨p,hp⟩ := List.mem_iff_getElem?.mp ((KTen.Support.view_iff d vd k z).mpr pd)
  have hx : (Dense.samples a)[r]? = some x := by rw [Dense.samples,List.getElem?_map,hr]; rfl
  have hy : (Dense.samples b)[s]? = some y := by rw [Dense.samples,List.getElem?_map,hs]; rfl
  have hz : (Dense.samples d)[p]? = some z := by rw [Dense.samples,List.getElem?_map,hp]; rfl
  rw [finish0,Dense.dense_eq a b d va vb vd] at ht
  have hv := Fast.staged_good (Dense.samples a) (Dense.samples b) (Dense.samples d) r s p x y z
    (Dense.compress_eq a va).2 (Dense.compress_eq b vb).2 (Dense.compress_eq d vd).2
    hx hy hz (Close.links_of hu) ht
  rw [inspect_false hm hl wi wj wk hu r s p hr hs hp] at hv
  contradiction

theorem check_bad {f t g0 g1 g2 : Packed} {c : ColMap} {m : MMap}
    {i j k x y z : Nat} {a b d : Nat × Nat}
    (hm : Middle0 (decode f) (readT t) c m) (hl : Low0 (readT t) c m)
    (wi : Cert t g0 c 0 i) (wj : Cert t g1 c 1 j) (wk : Cert t g2 c 2 k)
    (hu : Close.Routes f m (x,y,z))
    (va : Dense.Visible a) (vb : Dense.Visible b) (vd : Dense.Visible d)
    (pa : KTen.Support.Present a i x) (pb : KTen.Support.Present b j y) (pd : KTen.Support.Present d k z)
    (ht : check0 f t g0 g1 g2 a b d = true) : False := by
  have tri := Close.links_of hu
  have kept := KTen.Support.tri_kept a b d i j k x y z va vb vd pa pb pd tri
  rw [check0_through f t g0 g1 g2 a b d i j k x y z va vb vd pa pb pd tri] at ht
  exact finish_bad hm hl wi wj wk hu (KTen.Support.select_visible a _ va)
    (KTen.Support.select_visible b _ vb) (KTen.Support.select_visible d _ vd)
    kept.1 kept.2.1 kept.2.2 ht

theorem joined_bad (i j k x y z : Nat) (c : ColMap) (m : MMap)
    (hf : Legal (decode (farPack (i,j,k))))
    (hp : Paint0 (decode (farPack (i,j,k))) (readT (x,y,z)) c)
    (hm : Middle0 (decode (farPack (i,j,k))) (readT (x,y,z)) c m)
    (hl : Low0 (readT (x,y,z)) c m)
    (hb : ∀ a, coord (i,j,k) a < 425) (ht : joined0 i j k x y z = true) : False := by
  let f := farPack (i,j,k)
  let t : Packed := (x,y,z)
  let gs := KTen.Batch.graphs (i,j,k)
  have hg := KTen.Batch.compatible (i,j,k) hb hf
  obtain ⟨c',m',hp',hm',hl',ho⟩ := orient hp hm hl (hg 0)
  obtain ⟨ia,u,pa,ea,ua⟩ := live f t (gs 0) c' m' 0 hf hp' hm' (hg 0) (fun _ => ho)
  obtain ⟨ib,v,pb,eb,ub⟩ := live f t (gs 1) c' m' 1 hf hp' hm' (hg 1) (fun h => (absurd h (by decide)))
  obtain ⟨id,w,pd,ed,ud⟩ := live f t (gs 2) c' m' 2 hf hp' hm' (hg 2) (fun h => (absurd h (by decide)))
  have hr : RunnerS.Supports f m' (u,v,w) := by
    intro a
    fin_cases a
    · exact ua
    · exact ub
    · exact ud
  have hu := Close.routes hf hm' hr
  exact check_bad hm' hl' ea eb ed hu (Pool.visible j k x 0) (Pool.visible k i y 1)
    (Pool.visible i j z 2) pa pb pd ht

end KZero.Proof

namespace KZero.Batch
open KTen

theorem finish (verified : Region 0 131) :
    ¬ ∃ L : Ax → Lab × Lab → Lab, IsArray L ∧ Fixed0 L := by
  rintro ⟨L, ha, hk⟩
  obtain ⟨f,hf,hg⟩ := KZero.lift L ha hk
  obtain ⟨i,hi,j,hj,w,hw,hb,hu,t,c,m,hp,hm,hl⟩ := Table.far_complete hf hg
  obtain ⟨u,ht,rfl⟩ := tops_complete0 _ t c hu hp
  rcases w with ⟨wi,wj,wk⟩
  rcases u with ⟨x,y,z⟩
  have checked := done verified i j hi hj (wi,wj,wk) hw
  unfold Eval.check at checked
  simp only [KTen.Batch.forceN_eq,Eval.raw,Reject.upper_eq,Speed.upper_eq] at checked
  have ok := List.all_eq_true.mp checked (x,y,z) ht
  have hs : Eval.separate x = true := separate_ok hp
  simp only [Eval.one,KTen.Batch.forceN_eq,hs,Bool.cond_true] at ok
  exact Proof.joined_bad wi wj wk x y z c m hu hp hm hl hb ok

end KZero.Batch
