import Conjectures.MolsTen.UuTargetKleinThree.Lift
import Conjectures.MolsTen.UuTargetKleinThree.Far
import Conjectures.MolsTen.UuTargetKleinThree.Carrier
import Conjectures.MolsTen.UuTargetKleinThree.Close
import Conjectures.MolsTen.UuTargetKleinFour.Assemble

namespace KThree.Dense3
open KTen KTen.Front KTen.Front.Carrier KTen.Gate KTen.Fast

def tableCore3 (x y trans k r s a b c d : Nat) : Nat × Nat :=
  let w := carrier k
  let a₀ := w.getD a 0
  let a₁ := w.getD b 0
  let a₂ := w.getD c 0
  let a₃ := w.getD d 0
  let cd := KThree.Carrier.mega3 x y r s (pads trans) a₀ a₁ a₂ a₃
  let compatible := decidePairs a₀ a₁ a₂ b c d
  let alive := Nat.shiftRight (swar (rep 36 896) cd) 35
  (cd, Nat.land alive compatible)

def stored3 (x y t trans k r s : Nat) : Nat × Nat :=
  strict (canonical r s (slot t 0)) fun a =>
  strict (canonical r s (slot t 1)) fun b =>
  strict (canonical r s (slot t 2)) fun c =>
  strict (canonical r s (slot t 3)) fun d =>
  tableCore3 x y trans k r s a b c d

def bound3 (i j t trans : Nat) : Nat × Nat :=
  let g := iso i j
  stored3 (farAxis i) (farAxis j) t trans g.1 g.2.1 g.2.2

def rawPair3 (i j t trans : Nat) : List (Nat × Nat) :=
  let g := iso i j
  KThree.Carrier.poolF3 (farAxis i) (farAxis j) t trans g.1 g.2.1 g.2.2

private theorem mask_good3 (a b c x y z : Nat) :
    ∀ i, (decidePairs a b c x y z).testBit i = true → (rep 144 224).testBit i = true := by
  intro i h
  unfold decidePairs at h
  dsimp only at h
  rw [Nat.xor_eq, Nat.testBit_xor, Nat.land_eq, Nat.testBit_and] at h
  cases ht : (rep 144 224).testBit i with
  | false => rw [ht] at h; contradiction
  | true => rfl

private theorem strict_reduce3 {α : Type} (x : Nat) (f : Nat → α) : strict x f = f x := by
  cases x <;> rfl

theorem visible3 (i j t u : Nat) : KTen.Dense.Visible (bound3 i j t u) := by
  unfold bound3 stored3
  simp only [strict_reduce3]
  intro k hk
  unfold tableCore3 at hk
  dsimp only at hk
  rw [Nat.land_eq, Nat.testBit_and, Bool.and_eq_true_iff] at hk
  exact mask_good3 _ _ _ _ _ _ k hk.2

theorem view3_eq (i j t u : Nat) : KTen.Dense.view (bound3 i j t u) = rawPair3 i j t u := by
  unfold bound3 rawPair3 stored3 KThree.Carrier.poolF3
  simp only [strict_reduce3]
  rfl

end KThree.Dense3

namespace KThree.Support3
open KTen KTen.Front

def poolAt3 (f t : Packed) (graphs : Ax → Packed) (a : Ax) : List (Nat × Nat) :=
  let g := graphs a
  KThree.Carrier.poolF3 (coord f (a+1)) (coord f (a+2)) (coord t a) (dir a) g.1 g.2.1 g.2.2

def inspectAt3 (f t g0 g1 g2 : Packed) (xs ys zs : List (Nat × Nat)) (u : Packed) : Bool :=
  KThree.RunnerS3.close3 f t
    (fromPool g0 t.1 xs u.1, fromPool g1 t.2.1 ys u.2.1, fromPool g2 t.2.2 zs u.2.2)
    (relAt xs u.1, relAt ys u.2.1, relAt zs u.2.2)

def finish3 (f t g0 g1 g2 : Packed) (a b c : Nat × Nat) : Bool :=
  KTen.Dense.dense a b c (inspectAt3 f t g0 g1 g2 (KTen.Dense.view a) (KTen.Dense.view b) (KTen.Dense.view c))

def check3 (f t g0 g1 g2 : Packed) (a b c : Nat × Nat) : Bool :=
  bif Nat.beq a.2 0 || Nat.beq b.2 0 || Nat.beq c.2 0 then true else
    let x := KTen.Support.union a
    let y := KTen.Support.union b
    let c' := KTen.Support.select c (KTen.Support.compose x y)
    bif Nat.beq c'.2 0 then true else
      let z := KTen.Support.union c'
      let a' := KTen.Support.select a (KTen.Support.compose z (KTen.Support.flip y))
      bif Nat.beq a'.2 0 then true else
        let b' := KTen.Support.select b (KTen.Support.compose (KTen.Support.flip x) z)
        bif Nat.beq b'.2 0 then true else finish3 f t g0 g1 g2 a' b' c'

def joined3 (i j k x y z : Nat) : Bool :=
  check3 (farAxis i, farAxis j, farAxis k) (x, y, z) (iso j k) (iso k i) (iso i j)
    (Dense3.bound3 j k x 0) (Dense3.bound3 k i y 0) (Dense3.bound3 i j z 1)

theorem check3_through (f t g0 g1 g2 : Packed) (a b c : Nat × Nat) (i j k x y z : Nat)
    (ha : KTen.Dense.Visible a) (hb : KTen.Dense.Visible b) (hc : KTen.Dense.Visible c)
    (pa : KTen.Support.Present a i x) (pb : KTen.Support.Present b j y) (pc : KTen.Support.Present c k z)
    (ht : KTen.Support.Links x y z) :
    let u := KTen.Support.union a
    let v := KTen.Support.union b
    let c' := KTen.Support.select c (KTen.Support.compose u v)
    let w := KTen.Support.union c'
    let a' := KTen.Support.select a (KTen.Support.compose w (KTen.Support.flip v))
    let b' := KTen.Support.select b (KTen.Support.compose (KTen.Support.flip u) w)
    check3 f t g0 g1 g2 a b c = finish3 f t g0 g1 g2 a' b' c' := by
  have h := KTen.Support.tri_kept a b c i j k x y z ha hb hc pa pb pc ht
  dsimp only at h ⊢
  unfold check3
  simp only [pa.beq_zero, pb.beq_zero, pc.beq_zero, h.1.beq_zero, h.2.1.beq_zero, h.2.2.beq_zero,
    Bool.false_or, Bool.cond_false]

private theorem live3_at (f t : Packed) (c : ColMap) (m : MMap) (a : Ax)
    (hf : Legal (decode f)) (hm : Middle3 (decode f) (readT t) c m) (h : Mark) :
    ∃ v, v < 36 ∧ Meet f m a h v := by
  obtain ⟨x, y, z, hx, hy, hz, l, n, r⟩ := split3_sound f (readT t) c m hf hm h
  fin_cases a
  · exact ⟨6*x+y, by omega, l⟩
  · exact ⟨6*y+z, by omega, n⟩
  · exact ⟨6*x+z, by omega, r⟩

private theorem pack3_live (f t : Packed) (graphs : Ax → Packed) (c : ColMap) (m : MMap)
    (hf : Legal (decode f)) (hp : Paint (decode f) (readT t) c)
    (hm : Middle3 (decode f) (readT t) c m)
    (hg : ∀ a, IsoOk (coord f (a+1)) (coord f (a+2)) (graphs a)) (a : Ax) :
    ∃ i v : Nat,
      ((poolAt3 f t graphs a).map Prod.snd)[i]? = some v ∧
      edgeAt (fromPool (graphs a) (coord t a) (poolAt3 f t graphs a) i) = c a ∧
      ∀ h : Mark, ∀ u : Nat, u < 36 → Meet f m a h u →
        v.testBit (36*h.val+u) = true := by
  obtain ⟨j, hw⟩ := witness_exists f t (graphs a) c a hp (hg a)
  let v := KThree.Carrier.entry3 f t (graphs a) a j
  have hl : ∀ h : Mark, ∃ u, u < 36 ∧ v.testBit (36*h.val+u) = true := by
    intro h
    obtain ⟨u, hu, he⟩ := live3_at f t c m a hf hm h
    exact ⟨u, hu, KThree.Carrier.entry3_hit f t (graphs a) c m a j hw hp (hg a) hm h u hu he⟩
  have hv : (j, v) ∈ poolAt3 f t graphs a :=
    KThree.Carrier.front3_mem f t (graphs a) c a j hw hp (hg a) hl
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
  refine ⟨i, v, ?_, ?_, KThree.Carrier.entry3_hit f t (graphs a) c m a j hw hp (hg a) hm⟩
  · rw [List.getElem?_map, hi]; rfl
  · unfold fromPool
    rw [hi]
    exact Quick.quick_sound (graphs a) (coord t a) j (c a) hw (hg a).cols

private theorem test3_at (f : Packed) (m : MMap) (a : Ax) (v : Nat)
    (hit : ∀ h : Mark, ∀ u : Nat, u < 36 → Meet f m a h u →
      v.testBit (36*h.val+u) = true) (r x y : Nat) (hr : r < 4)
    (_hx : x < 6) (_hy : y < 6) (h : Meet f m a ⟨r, hr⟩ (6*x+y)) :
    v.testBit (36*r+6*x+y) = true := by
  rw [Nat.add_assoc]
  exact hit ⟨r, hr⟩ (6*x+y) (by omega) h

private theorem no_pattern3 (f t : Packed) (graphs : Ax → Packed) (c : ColMap) (m : MMap)
    (ps : Ax → List (Nat × Nat))
    (hf : Legal (decode f)) (_hp : Paint (decode f) (readT t) c)
    (hm : Middle3 (decode f) (readT t) c m) (hl : Low3 (readT t) c m)
    (bounds : ∀ a, ∀ v ∈ (ps a).map Prod.snd, v < 2^144)
    (live : ∀ a, ∃ i v : Nat,
      ((ps a).map Prod.snd)[i]? = some v ∧
      edgeAt (fromPool (graphs a) (coord t a) (ps a) i) = c a ∧
      ∀ h : Mark, ∀ u : Nat, u < 36 → Meet f m a h u →
        v.testBit (36*h.val+u) = true)
    (ht : Fast.staged ((ps 0).map Prod.snd) ((ps 1).map Prod.snd) ((ps 2).map Prod.snd)
      (inspectAt3 f t (graphs 0) (graphs 1) (graphs 2) (ps 0) (ps 1) (ps 2)) = true) : False := by
  obtain ⟨i, x, hi, ei, xi⟩ := live 0
  obtain ⟨j, y, hj, ej, yj⟩ := live 1
  obtain ⟨k, z, hk, ek, zk⟩ := live 2
  have tri : ∀ r : Nat, r < 4 → ∃ a b w : Nat, a < 6 ∧ b < 6 ∧ w < 6 ∧
      x.testBit (36*r+6*a+b) = true ∧ y.testBit (36*r+6*b+w) = true ∧
      z.testBit (36*r+6*a+w) = true := by
    intro r hr
    obtain ⟨u, v, w, hu, hv, hw, l₀, l₁, l₂⟩ := split3_sound f (readT t) c m hf hm ⟨r, hr⟩
    exact ⟨u, v, w, hu, hv, hw, test3_at f m 0 x xi r u v hr hu hv l₀,
      test3_at f m 1 y yj r v w hr hv hw l₁, test3_at f m 2 z zk r u w hr hu hw l₂⟩
  let p := fromPool (graphs 0) t.1 (ps 0) i
  let q := fromPool (graphs 1) t.2.1 (ps 1) j
  let s := fromPool (graphs 2) t.2.2 (ps 2) k
  have hc := Fast.staged_good ((ps 0).map Prod.snd) ((ps 1).map Prod.snd)
    ((ps 2).map Prod.snd) i j k x y z (bounds 0) (bounds 1) (bounds 2) hi hj hk tri ht
  change KThree.RunnerS3.close3 f t (p, q, s) (relAt (ps 0) i, relAt (ps 1) j, relAt (ps 2) k) = true at hc
  unfold relAt at hc
  rw [hi, hj, hk] at hc
  exact KThree.RunnerS3.tail3 f t m c p q s x y z hf hm hl ei ej ek xi yj zk hc

private theorem present3_at (f t : Packed) (graphs : Ax → Packed) (c : ColMap) (m : MMap)
    (hf : Legal (decode f)) (hp : Paint (decode f) (readT t) c)
    (hm : Middle3 (decode f) (readT t) c m)
    (hg : ∀ a, IsoOk (coord f (a+1)) (coord f (a+2)) (graphs a))
    (a : Ax) (p : Nat × Nat) (hv : KTen.Dense.Visible p)
    (he : KTen.Dense.view p = poolAt3 f t graphs a) :
    ∃ j v : Nat, KTen.Support.Present p j v ∧
      edgeAt (Quick.quick (graphs a) (coord t a) j) = c a ∧
      ∀ h : Mark, ∀ u : Nat, u < 36 → Meet f m a h u →
        v.testBit (36*h.val+u) = true := by
  obtain ⟨i, v, hi, ei, vi⟩ := pack3_live f t graphs c m hf hp hm hg a
  rw [List.getElem?_map] at hi
  unfold fromPool at ei
  cases q : (poolAt3 f t graphs a)[i]? with
  | none => rw [q] at hi; contradiction
  | some w =>
    rcases w with ⟨j, x⟩
    rw [q] at hi ei
    have eq : x = v := Option.some.inj hi
    subst x
    have q' : (j, v) ∈ KTen.Dense.view p := by
      rw [he]
      exact List.mem_iff_getElem?.mpr ⟨i, q⟩
    exact ⟨j, v, (KTen.Support.view_iff p hv j v).mp q', ei, vi⟩

private theorem restore3_at (f t : Packed) (graphs : Ax → Packed) (c : ColMap) (m : MMap)
    (a : Ax) (p : Nat × Nat) (hv : KTen.Dense.Visible p) (j v : Nat) (hp : KTen.Support.Present p j v)
    (ej : edgeAt (Quick.quick (graphs a) (coord t a) j) = c a)
    (vj : ∀ h : Mark, ∀ u : Nat, u < 36 → Meet f m a h u → v.testBit (36*h.val+u) = true) :
    ∃ i x : Nat,
      ((KTen.Dense.view p).map Prod.snd)[i]? = some x ∧
      edgeAt (fromPool (graphs a) (coord t a) (KTen.Dense.view p) i) = c a ∧
      ∀ h : Mark, ∀ u : Nat, u < 36 → Meet f m a h u →
        x.testBit (36*h.val+u) = true := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ((KTen.Support.view_iff p hv j v).mpr hp)
  refine ⟨i, v, ?_, ?_, vj⟩
  · rw [List.getElem?_map, hi]; rfl
  · unfold fromPool
    rw [hi]
    exact ej

set_option maxHeartbeats 4000000 in
theorem joined3_sound_core (i j k x y z : Nat) (c : ColMap) (m : MMap)
    (hf : Legal (decode (farPack (i, j, k)))) (hp : Paint (decode (farPack (i, j, k))) (readT (x, y, z)) c)
    (hm : Middle3 (decode (farPack (i, j, k))) (readT (x, y, z)) c m)
    (hl : Low3 (readT (x, y, z)) c m)
    (hg : ∀ a, IsoOk (coord (farPack (i, j, k)) (a+1)) (coord (farPack (i, j, k)) (a+2))
      (KTen.Batch.graphs (i, j, k) a))
    (ht : joined3 i j k x y z = true) : False := by
  let f := farPack (i, j, k)
  let t : Packed := (x, y, z)
  let gs := KTen.Batch.graphs (i, j, k)
  let a := Dense3.bound3 j k x 0
  let b := Dense3.bound3 k i y 0
  let d := Dense3.bound3 i j z 1
  have va := Dense3.visible3 j k x 0
  have vb := Dense3.visible3 k i y 0
  have vd := Dense3.visible3 i j z 1
  obtain ⟨ia, u, pa, ea, ua⟩ := present3_at f t gs c m hf hp hm hg 0 a va (Dense3.view3_eq j k x 0)
  obtain ⟨ib, v, pb, eb, vb'⟩ := present3_at f t gs c m hf hp hm hg 1 b vb (Dense3.view3_eq k i y 0)
  obtain ⟨id, w, pd, ed, wd⟩ := present3_at f t gs c m hf hp hm hg 2 d vd (Dense3.view3_eq i j z 1)
  have tri : KTen.Support.Links u v w := by
    intro r hr
    obtain ⟨l, n, s, hl', hn, hs, l₀, l₁, l₂⟩ := split3_sound f (readT t) c m hf hm ⟨r, hr⟩
    exact ⟨l, n, s, hl', hn, hs, test3_at f m 0 u ua r l n hr hl' hn l₀,
      test3_at f m 1 v vb' r n s hr hn hs l₁, test3_at f m 2 w wd r l s hr hl' hs l₂⟩
  let d' := KTen.Support.select d (KTen.Support.compose (KTen.Support.union a) (KTen.Support.union b))
  let a' := KTen.Support.select a (KTen.Support.compose (KTen.Support.union d') (KTen.Support.flip (KTen.Support.union b)))
  let b' := KTen.Support.select b (KTen.Support.compose (KTen.Support.flip (KTen.Support.union a)) (KTen.Support.union d'))
  have va' : KTen.Dense.Visible a' := KTen.Support.select_visible a _ va
  have vb'' : KTen.Dense.Visible b' := KTen.Support.select_visible b _ vb
  have vd' : KTen.Dense.Visible d' := KTen.Support.select_visible d _ vd
  have kept : KTen.Support.Present a' ia u ∧ KTen.Support.Present b' ib v ∧ KTen.Support.Present d' id w :=
    KTen.Support.tri_kept a b d ia ib id u v w va vb vd pa pb pd tri
  change check3 f t (gs 0) (gs 1) (gs 2) a b d = true at ht
  rw [check3_through f t (gs 0) (gs 1) (gs 2) a b d ia ib id u v w va vb vd pa pb pd tri] at ht
  change finish3 f t (gs 0) (gs 1) (gs 2) a' b' d' = true at ht
  unfold finish3 at ht
  rw [KTen.Dense.dense_eq a' b' d' va' vb'' vd'] at ht
  let ps : Ax → List (Nat × Nat) := ![KTen.Dense.view a', KTen.Dense.view b', KTen.Dense.view d']
  refine no_pattern3 f t gs c m ps hf hp hm hl ?_ ?_ ht
  · intro r
    fin_cases r
    · exact (KTen.Dense.compress_eq a' va').2
    · exact (KTen.Dense.compress_eq b' vb'').2
    · exact (KTen.Dense.compress_eq d' vd').2
  · intro r
    fin_cases r
    · exact restore3_at f t gs c m 0 a' va' ia u kept.1 ea ua
    · exact restore3_at f t gs c m 1 b' vb'' ib v kept.2.1 eb vb'
    · exact restore3_at f t gs c m 2 d' vd' id w kept.2.2 ed wd

theorem joined3_sound (i j k x y z : Nat) (c : ColMap) (m : MMap)
    (hf : Legal (decode (farPack (i, j, k)))) (hp : Paint (decode (farPack (i, j, k))) (readT (x, y, z)) c)
    (hm : Middle3 (decode (farPack (i, j, k))) (readT (x, y, z)) c m)
    (hl : Low3 (readT (x, y, z)) c m)
    (hb : ∀ a, coord (i, j, k) a < 425) (ht : joined3 i j k x y z = true) : False :=
  joined3_sound_core i j k x y z c m hf hp hm hl (KTen.Batch.compatible (i, j, k) hb hf) ht

end KThree.Support3

namespace KThree.SupportBatch3
open KTen

def run (w : Packed) : Bool :=
  (tops (farPack w)).all fun t =>
    Support3.joined3 w.1 w.2.1 w.2.2 t.1 t.2.1 t.2.2

def cut (i j pos width : Nat) : Bool :=
  (((farBatchIds3 i j).drop pos).take width).all run

def rest (i j pos : Nat) : Bool :=
  ((farBatchIds3 i j).drop pos).all run

def many (i a n : Nat) : Bool :=
  (List.range' a n).all fun j => rest i j 0

def Rows (i a b : Nat) : Prop :=
  ∀ j, a ≤ j → j < b → rest i j 0 = true

theorem bind {i j p n : Nat} (h : cut i j p n = true) (t : rest i j (p+n) = true) :
    rest i j p = true := by
  have hm := List.take_append_drop n ((farBatchIds3 i j).drop p)
  have he := congrArg (fun z : List Packed => z.all run) hm
  change ((((farBatchIds3 i j).drop p).take n) ++ (((farBatchIds3 i j).drop p).drop n)).all run =
    ((farBatchIds3 i j).drop p).all run at he
  rw [List.all_append, List.drop_drop] at he
  unfold cut at h
  unfold rest at t ⊢
  rw [← he, h, t]
  rfl

theorem single {i j : Nat} (h : rest i j 0 = true) : Rows i j (j+1) := by
  intro r hr hs
  rw [show r = j by omega]
  exact h

theorem block {i a n : Nat} (h : many i a n = true) : Rows i a (a+n) := by
  intro j hj hk
  exact List.all_eq_true.mp h j (List.mem_range'_1.mpr ⟨hj, hk⟩)

theorem join {i a b c : Nat} (h : Rows i a b) (g : Rows i b c) : Rows i a c := by
  intro j ha hc
  rcases Nat.lt_or_ge j b with hb | hb
  · exact h j ha hb
  · exact g j hb hc

def Group (i : Nat) : Prop := Rows i 0 (farRows3 i)

theorem group3 {i n : Nat} (hi : i < 237) (nRows : IndexCache3.rowSize3 i = n) (h : Rows i 0 n) : Group i := by
  rw [IndexCache3.rowSize3_eq i hi] at nRows
  unfold Group
  rwa [nRows]

theorem blank3 {i : Nat} (hi : i < 237) (e : IndexCache3.rowSize3 i = 0) : Group i := by
  rw [IndexCache3.rowSize3_eq i hi] at e
  intro j _ hj
  omega

def Region (a b : Nat) : Prop := ∀ i, a ≤ i → i < b → Group i

theorem reg {i : Nat} (h : Group i) : Region i (i+1) := by
  intro j ha hb
  rw [show j = i by omega]
  exact h

theorem union {a b c : Nat} (h : Region a b) (g : Region b c) : Region a c := by
  intro i ha hc
  rcases Nat.lt_or_ge i b with hb | hb
  · exact h i ha hb
  · exact g i hb hc

theorem total : farCount3 = 237 := by
  unfold farCount3
  rw [← IndexCache3.certifyFirst3]
  simp [IndexCache3.firstList3]

def one (i j k : Nat) (t : Packed) : Bool :=
  KTen.Batch.forceN t.1 fun x =>
    KTen.Batch.forceN t.2.1 fun y =>
      KTen.Batch.forceN t.2.2 fun z =>
        Support3.joined3 i j k x y z

def raw (i j k : Nat) : Bool :=
  (Reject.upper i j k).all (one i j k)

def check (w : Packed) : Bool :=
  KTen.Batch.forceN w.1 fun i =>
    KTen.Batch.forceN w.2.1 fun j =>
      KTen.Batch.forceN w.2.2 fun k => raw i j k

theorem check_eq (w : Packed) : check w = run w := by
  rcases w with ⟨i, j, k⟩
  unfold check
  simp only [KTen.Batch.forceN_eq]
  unfold raw run
  rw [Reject.upper_eq, Speed.upper_eq]
  have ho : one i j k = fun t => Support3.joined3 i j k t.1 t.2.1 t.2.2 := by
    funext t
    simp only [one, KTen.Batch.forceN_eq]
  rw [ho]
  rfl

def load (i j p n : Nat) : Bool :=
  (((IndexCache3.cachedBatchIds3 i j).drop p).take n).all check

def tail (i j p : Nat) : Bool :=
  ((IndexCache3.cachedBatchIds3 i j).drop p).all check

def batch (i a n : Nat) : Bool :=
  (List.range' a n).all fun j => tail i j 0

theorem loaded {i j p n : Nat} (h : load i j p n = true) : cut i j p n = true := by
  unfold load at h
  simp only [IndexCache3.cachedBatch3_eq, funext check_eq] at h
  exact h

theorem completed {i j p : Nat} (h : tail i j p = true) : rest i j p = true := by
  unfold tail at h
  simp only [IndexCache3.cachedBatch3_eq, funext check_eq] at h
  exact h

theorem batched {i a n : Nat} (h : batch i a n = true) : many i a n = true := by
  unfold batch tail at h
  simp only [IndexCache3.cachedBatch3_eq, funext check_eq] at h
  exact h

theorem done (h : Region 0 237) (i j : Nat) (hi : i < farCount3) (hj : j < farRows3 i)
    (w : Packed) (hw : w ∈ farBatchIds3 i j) : run w = true := by
  rw [total] at hi
  have h0 := h i (Nat.zero_le _) hi j (Nat.zero_le _) hj
  unfold rest at h0
  rw [List.drop_zero] at h0
  exact List.all_eq_true.mp h0 w hw

theorem finish (verified : Region 0 237) :
    ¬ ∃ L : Ax → Lab × Lab → Lab, IsArray L ∧ Fixed3 L := by
  rintro ⟨L, ha, hk⟩
  obtain ⟨f, hf, hg⟩ := lift L ha hk
  obtain ⟨i, hi, j, hj, w, hw, hb, he⟩ := far3_complete_ids f hf
  obtain ⟨hu, t, c, m, hp, hm, hl⟩ := transport3 f _ hf he hg
  obtain ⟨u, ht, rfl⟩ := tops_complete _ t c hu hp
  rcases w with ⟨wi, wj, wk⟩
  rcases u with ⟨x, y, z⟩
  have checked : run (wi, wj, wk) = true := done verified i j hi hj (wi, wj, wk) hw
  have ok : Support3.joined3 wi wj wk x y z = true := by
    unfold run at checked
    exact List.all_eq_true.mp checked (x, y, z) ht
  exact Support3.joined3_sound wi wj wk x y z c m hu hp hm hl hb ok

end KThree.SupportBatch3
