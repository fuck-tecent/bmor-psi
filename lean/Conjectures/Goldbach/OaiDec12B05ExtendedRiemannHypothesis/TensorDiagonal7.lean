import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Dimension.Constructions
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorDiagonal6
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorDiagonalHostPacket

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/Transcendence/Tensor/Diagonal/DiskRouting.lean -/
section

/- # Routing boundary flows and a minor sparsity estimate

For the sparsity estimate see the last two sections.

Every connected port map, irrespective of genus, allows routing arbitrary
zero-sum flows on its exposed stubs in *some* boundary order, achieving the
corresponding area exactly. The routing can be taken linear.

We simply merge the cyclic words at vertices along a spanning tree, using
the rotation given by port order, and setting non-tree edges to zero. -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

variable {V : Type} {G : Map V}

/- Bundle two scalar flows. -/
abbrev pair {α : Type} (x y : α → ℚ) (a : α) : Plane := (x a,y a)

theorem Flow.pair {l : List (Dart V)} {x y : Dart V → ℚ}
    (hx : G.Flow l x) (hy : G.Flow l y) : G.Flow l (Map.pair x y) := by
  constructor
  · intro v
    ext <;> simp [Map.pair, Prod.fst_sum, Prod.snd_sum, hx.sum, hy.sum]
  · intro d hd
    simp [Map.pair, hx.neg d hd, hy.neg d hd]

theorem list_sum_pair {α : Type} (l : List α) (x y : α → ℚ) :
    (l.map (pair x y)).sum = ((l.map x).sum, (l.map y).sum) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; rfl

structure Routing (G : Map V) (l : List (Dart V)) where
  route : (Dart V → ℚ) →ₗ[ℚ] (Dart V → ℚ)
  agree (x : Dart V → ℚ) (d : Dart V) (hd : d ∈ l) : route x d = x d

  flow (x : Dart V → ℚ) (hb : (l.map x).sum = 0) : G.Flow l (route x)
  area_eq (x y : Dart V → ℚ) (hx : (l.map x).sum = 0) (hy : (l.map y).sum = 0) :
    totalArea (pair (route x) (route y)) = area (l.map (pair x y))

private theorem exists_assign {α : Type} {l : List α} (hl : l.Nodup)
    (u : List Plane) (hu : u.length = l.length) : ∃ f, l.map f = u := by
  classical
  induction l generalizing u with
  | nil => cases u <;> simp_all
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hl
    cases u with
    | nil => simp at hu
    | cons p u =>
      obtain ⟨f,rfl⟩ := ih hl u (by simpa using hu)
      refine ⟨fun b => if b = a then p else f b, ?_⟩
      rw [List.map_cons, ite_eq_left rfl]
      exact congrArg _ (List.map_congr_left fun b hb => ite_eq_right (by rintro rfl; contradiction))

theorem Routing.openLift {l : List (Dart V)} (r : G.Routing l) (hl : l.Nodup) :
    G.OpenLift l := by
  intro u hu hb
  obtain ⟨f,rfl⟩ := exists_assign hl u hu
  let x d := (f d).1
  let y d := (f d).2
  change (l.map (pair x y)).sum = 0 at hb
  rw [list_sum_pair] at hb
  have hx : (l.map x).sum = 0 := congrArg Prod.fst hb
  have hy : (l.map y).sum = 0 := congrArg Prod.snd hb
  exact ⟨_, (r.flow x hx).pair (r.flow y hy),
    List.map_congr_left fun d hd => Prod.ext (r.agree x d hd) (r.agree y d hd),
    r.area_eq _ _ hx hy⟩

namespace Route

abbrev Endo (V : Type) := (Dart V → ℚ) →ₗ[ℚ] (Dart V → ℚ)

structure Partial (G : Map V) (s : Finset V) (l : List (Dart V)) (R : Endo V) : Prop where
  nodup : l.Nodup
  inside (d) : d ∈ l → d.1 ∈ s
  used (d : Dart V) : d.1 ∈ s → d ∉ l → (G.flip d).1 ∈ s ∧ G.flip d ≠ d
  agree (x) (d : Dart V) : d.1 ∉ s ∨ d ∈ l → R x d = x d
  neg (x) (d) : x (G.flip d) = - x d → R x (G.flip d) = - R x d
  sum (x) : (l.map x).sum = 0 → ∀ v ∈ s, ∑ p, R x (v,p) = 0
  areas (x y) (hx : (l.map x).sum = 0) (hy : (l.map y).sum = 0) :
    ∑ v ∈ s, vertexArea (pair (R x) (R y)) v = area (l.map (pair x y))

private theorem partial_empty (G : Map V) : Partial G ∅ [] .id where
  nodup := by simp
  inside := by simp
  used := by simp
  agree _ _ _ := rfl
  neg _ _ h := h
  sum := by simp
  areas := by simp

private theorem partial_singleton (G : Map V) (v : V) :
    Partial G {v} (List.ofFn fun p => (v,p)) .id where
  nodup := List.nodup_ofFn.mpr fun _ _ => congrArg Prod.snd
  inside := by
    intro d hd
    obtain ⟨p,rfl⟩ := List.mem_ofFn.mp hd
    exact Finset.mem_singleton_self _
  used := by
    rintro ⟨u,p⟩ h hp
    have : u = v := Finset.mem_singleton.mp h
    subst u
    exact (hp (List.mem_ofFn.mpr ⟨p,rfl⟩)).elim
  agree _ _ _ := rfl
  neg _ _ h := h
  sum x hx := by
    rw [List.map_ofFn, List.sum_ofFn] at hx
    simpa using hx
  areas x y _ _ := by rw [Finset.sum_singleton]; rfl

variable {s : Finset V} {R : Endo V}

/- Rotate the boundary to start at the edge used to merge. -/
private theorem Partial.rotate {l k : List (Dart V)}
    (h : Partial G s (l ++ k) R) : Partial G s (k ++ l) R := by
  have p : (k ++ l).Perm (l ++ k) := List.perm_append_comm
  refine ⟨p.symm.nodup h.nodup, fun d hd => h.inside d (p.mem_iff.mp hd),
    fun d i o => h.used d i (mt p.mem_iff.mpr o),
    fun x d hd => h.agree x d (hd.imp_right p.mem_iff.mp),
    h.neg, fun x hx => h.sum x ((p.map x).sum_eq.symm.trans hx), ?_⟩

  intro x y hx hy
  replace hx := (p.map x).sum_eq.symm.trans hx
  replace hy := (p.map y).sum_eq.symm.trans hy
  rw [h.areas x y hx hy, List.map_append, List.map_append]
  apply area_cycle
  rw [← List.sum_append, ← List.map_append, list_sum_pair, hx, hy]
  rfl

private theorem Partial.front {l : List (Dart V)} (h : Partial G s l R)
    (d : Dart V) (hs : d.1 ∈ s) (hcross : (G.flip d).1 ∉ s) :
    ∃ k, Partial G s (d::k) R := by
  have hd : d ∈ l := by
    by_contra hnot
    exact hcross (h.used d hs hnot).1
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hd
  exact ⟨_, h.rotate⟩

section Merge

variable [DecidableEq V]

private def setEdge (d e : Dart V) (l : List (Dart V)) : Endo V where
  toFun x a :=
    if a = d then -(l.map x).sum else if a = e then (l.map x).sum else x a
  map_add' x y := by
    have h : (l.map (x+y)).sum = (l.map x).sum + (l.map y).sum := List.sum_map_add
    funext a
    simp only [Pi.add_apply, h]
    split
    · abel
    · split <;> rfl
  map_smul' c x := by
    have h : (l.map (c • x)).sum = c • (l.map x).sum := List.sum_map_mul_left ..
    funext a
    simp only [Pi.smul_apply, h, RingHom.id_apply]
    split
    · rw [smul_neg]
    · split <;> rfl

private theorem Partial.insert (d e : Dart V) (hflip : G.flip d = e)
    (hout : e.1 ∉ s)
    (l k : List (Dart V))
    (hs : Partial G s (d::l) R)
    (he : Partial G {e.1} (e::k) .id) :
    Partial G (insert e.1 s) (l ++ k) (R.comp (setEdge d e l)) := by
  have hd : d.1 ∈ s := hs.inside d (by simp)
  have hne : e ≠ d := by rintro rfl; contradiction
  have hflip' : G.flip e = d := by rw [← hflip, flip_flip]
  obtain ⟨hdl,hnl⟩ := List.nodup_cons.mp hs.nodup
  obtain ⟨hek,hnk⟩ := List.nodup_cons.mp he.nodup
  have lin (a) (ha : a ∈ l) := hs.inside a (List.mem_cons_of_mem _ ha)
  have kin (a) (ha : a ∈ k) : a.1 = e.1 :=
    Finset.mem_singleton.mp (he.inside a (List.mem_cons_of_mem _ ha))
  have kout (a) (ha : a ∈ k) : a.1 ∉ s := by rwa [kin a ha]
  let z := setEdge d e l
  have ze x a : z x a =
      if a = d then -(l.map x).sum else if a = e then (l.map x).sum else x a := rfl
  have zl x a (ha : a ∈ l) : z x a = x a := by
    rw [ze, ite_eq_right (by rintro rfl; contradiction), ite_eq_right]
    rintro rfl
    exact hout (lin _ ha)
  have zk x a (ha : a ∈ k) : z x a = x a := by
    rw [ze, ite_eq_right (by rintro rfl; exact kout _ ha hd), ite_eq_right (by rintro rfl; contradiction)]

  let u := R.comp z
  have zld x : ((d::l).map (z x)).sum = 0 := by
    rw [List.map_cons, List.sum_cons, List.map_congr_left (zl x), ze,
      ite_eq_left rfl, neg_add_cancel]
  have uk x a (ha : a ∈ k) : u x a = x a :=
    (hs.agree _ _ (.inl (kout _ ha))).trans (zk _ _ ha)
  have uke x (hb : ((l++k).map x).sum = 0) : ((e::k).map (u x)).sum = 0 := by
    have ue : u x e = (l.map x).sum :=
      (hs.agree (z x) e (.inl hout)).trans (by rw [ze, ite_eq_right hne, ite_eq_left rfl])
    simpa [List.map_congr_left (uk x), ue] using hb
  constructor
  · exact List.nodup_append.mpr ⟨hnl,hnk,fun a ha b hb eq => kout a (eq ▸ hb) (lin a ha)⟩
  · intro a ha
    rcases List.mem_append.mp ha with hl|hk
    · exact Finset.mem_insert_of_mem (lin _ hl)
    · simp [kin _ hk]
  · intro a ha hm
    by_cases had : a = d
    · subst a
      simpa [hflip] using hne
    by_cases hae : a = e
    · subst a
      exact ⟨by rw [hflip']; exact Finset.mem_insert_of_mem hd, hflip'.symm ▸ hne.symm⟩
    simp only [List.mem_append, not_or] at hm
    rcases Finset.mem_insert.mp ha with ha|ha
    · obtain ⟨i,j⟩ := he.used a (Finset.mem_singleton.mpr ha) (by simp [hae, hm.2])
      exact ⟨by simp [Finset.mem_singleton.mp i], j⟩

    · obtain ⟨i,j⟩ := hs.used a ha (by simp [had, hm.1])
      exact ⟨Finset.mem_insert_of_mem i, j⟩
  · rintro x a (ha|ha)
    · simp only [Finset.mem_insert, not_or] at ha
      exact (hs.agree (z x) a (.inl ha.2)).trans
        (by rw [ze, ite_eq_right (by rintro rfl; exact ha.2 hd), ite_eq_right (by rintro rfl; exact ha.1 rfl)])
    · rcases List.mem_append.mp ha with hl|hk
      · exact (hs.agree _ _ (.inr (by simp [hl]))).trans (zl _ _ hl)
      · exact uk _ _ hk
  · intro x a hx
    refine hs.neg (z x) a ?_
    rw [ze, ze]
    by_cases had : a = d
    · subst a
      simp [hflip,hne]
    by_cases hae : a = e
    · subst a
      simp [hflip',hne]
    have nd : G.flip a ≠ d := fun h => hae (G.involutive.injective (h.trans hflip'.symm))
    have ne : G.flip a ≠ e := fun h => had (G.involutive.injective (h.trans hflip.symm))
    simp [had,hae,nd,ne,hx]
  · intro x hx v hv
    rcases Finset.mem_insert.mp hv with rfl|h
    · exact he.sum _ (uke _ hx) _ (Finset.mem_singleton_self _)
    · exact hs.sum _ (zld _) _ h

  · intro x y hx hy
    rw [Finset.sum_insert hout, add_comm]
    have al := hs.areas _ _ (zld x) (zld y)
    have ak := he.areas _ _ (uke x hx) (uke y hy)
    have drop {p : Dart V} {L : List (Dart V)} {X Y : Dart V → ℚ}
        (hX : ((p::L).map X).sum = 0) (hY : ((p::L).map Y).sum = 0)
        (eX : ∀ a ∈ L, X a = x a) (eY : ∀ a ∈ L, Y a = y a) :
        area ((p::L).map (pair X Y)) = area (L.map (pair x y)) := by
      have h : ((p::L).map (pair X Y)).sum = 0 := by rw [list_sum_pair,hX,hY]; rfl
      rw [List.map_cons,List.sum_cons] at h
      rw [List.map_cons, area_cons_closed _ _ h,
        List.map_congr_left (g := pair x y) (fun a ha => Prod.ext (eX a ha) (eY a ha))]
    rw [drop (zld x) (zld y) (zl x) (zl y)] at al
    rw [drop (uke x hx) (uke y hy) (uk x) (uk y), Finset.sum_singleton] at ak
    rw [List.map_append, area_append_closed]
    · exact congrArg₂ _ al ak
    · rw [← List.sum_append, ← List.map_append, list_sum_pair, hx, hy]
      rfl

end Merge

private theorem partial_univ [Fintype V] (conn : G.Preconn) :
    ∃ l R, Partial G Finset.univ l R := by
  classical
  cases isEmpty_or_nonempty V
  · rw [Finset.univ_eq_empty]
    exact ⟨_,_,partial_empty G⟩
  let v : V := Classical.ofNonempty
  let T := Finset.univ.filter fun s => v ∈ s ∧ ∃ l R, Partial G s l R
  have ne : T.Nonempty := ⟨{v}, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.mem_singleton_self _, _,_,partial_singleton G v⟩⟩
  obtain ⟨s,hs,hmax⟩ := T.exists_max_image Finset.card ne
  obtain ⟨hv,l,R,hp⟩ := (Finset.mem_filter.mp hs).2
  have all : s = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro w
    refine (conn v w).induct (P := (· ∈ s)) hv ?_
    intro u i hu
    by_contra hout
    let d := (u,i)
    let e := G.flip d
    obtain ⟨l, hl⟩ := hp.front d hu hout
    have hx : (G.flip e).1 ∉ ({e.1} : Finset V) := by
      rw [show G.flip e = d from G.flip_flip d, Finset.mem_singleton]
      exact fun h => hout (h ▸ hu)
    obtain ⟨k,hk⟩ := (partial_singleton G e.1).front e (Finset.mem_singleton_self _) hx
    have h := hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_insert_of_mem hv, _,_, Partial.insert d e rfl hout l k hl hk⟩)
    rw [Finset.card_insert_of_notMem hout] at h
    omega
  exact ⟨l,R,all ▸ hp⟩

end Route

theorem sum_map_ite_filter {α M : Type} [AddMonoid M]
    (p : α → Prop) [DecidablePred p] (l : List α) (f : α → M) :
    (l.map (fun a => if p a then f a else 0)).sum =
      ((l.filter (p ·)).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem area_map_ite_filter {α : Type}
    (p : α → Prop) [DecidablePred p] (l : List α) (f : α → Plane) :
    area (l.map (fun a => if p a then f a else 0)) =
      area ((l.filter (p ·)).map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, area_cons, ih, sum_map_ite_filter]
    by_cases h : p a <;> simp [h,area_cons]

namespace Route

private def wipe (p : Dart V → Prop) [DecidablePred p] : Endo V where
  toFun x d := if p d then x d else 0
  map_add' x y := by funext d; by_cases h : p d <;> simp [h]
  map_smul' c x := by funext d; by_cases h : p d <;> simp [h]

end Route

theorem exists_routing [Finite V] (conn : G.Preconn)
    (p : Dart V → Prop) (fixed : ∀ d, p d → G.flip d = d) :
    ∃ l, l.Nodup ∧ (∀ d, d ∈ l ↔ p d) ∧ Nonempty (G.Routing l) := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨l,R,h⟩ := Route.partial_univ conn
  let l' := l.filter (p ·)
  have mem d : d ∈ l' ↔ p d := by
    simp only [l', List.mem_filter, decide_eq_true_eq]
    refine ⟨And.right, fun pd => ⟨?_, pd⟩⟩
    by_contra hd
    exact (h.used d (Finset.mem_univ _) hd).2 (fixed d pd)
  let Z := Route.wipe p
  have Z_def x d : Z x d = if p d then x d else 0 := rfl
  have sumZ x : (l.map (Z x)).sum = (l'.map x).sum := sum_map_ite_filter p l x
  refine ⟨l', h.nodup.filter _, mem, ⟨R.comp Z, ?_, ?_, ?_⟩⟩
  · intro x d hd
    exact (h.agree _ _ (.inr (List.mem_filter.mp hd).1)).trans (ite_eq_left ((mem d).mp hd))
  · intro x hb
    constructor
    · intro v
      exact h.sum (Z x) ((sumZ x).trans hb) _ (Finset.mem_univ _)
    · intro d hd
      have ne := mt (mem d).mpr hd
      have nf : ¬p (G.flip d) := by
        intro hf
        have : d = G.flip d := (G.flip_flip d).symm.trans (fixed _ hf)
        exact ne (by rwa [this])
      exact h.neg _ _ (by rw [Z_def, Z_def, ite_eq_right ne, ite_eq_right nf, neg_zero])

  · intro x y hx hy
    rw [totalArea_eq]
    refine (h.areas _ _ ((sumZ x).trans hx) ((sumZ y).trans hy)).trans ?_
    rw [show pair (Z x) (Z y) = (fun d => if p d then pair x y d else 0) by
      funext d
      unfold pair
      rw [Z_def,Z_def]
      split <;> rfl]
    exact area_map_ite_filter p l _

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

theorem HasOpenLift.assemblyStep : HasOpenLift where
  order G h S fixed := by
    obtain ⟨l,hl,mem,⟨r⟩⟩ := Map.exists_routing h S fixed
    refine ⟨l.length, l.get, hl.injective_get, ?_, ?_⟩
    · intro d
      rw [← mem]
      exact (List.mem_iff_get).symm
    · rw [List.ofFn_get]
      exact r.openLift hl

end OAI.NumberTheory.Transcendence.Tensor.Diagonal

/- ## Contraction lemma

For the sparse-minor bound we need a linear version of patch replacement,
where each patch is collapsed to a single high-valence vertex. A low rank
bound (`Limited`) passes to the contracted graph with an appropriate choice
of cyclic words. -/

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

variable {V I : Type}

def Skew (x : I → I → ℚ) : Prop := ∀ i j, x j i = -(x i j)
def Balanced (l : I → List I) (x : I → I → ℚ) : Prop :=
  ∀ i, ((l i).map (x i)).sum = 0

def LowRank [Fintype I] (l : I → List I) (k : ℕ) : Prop :=
  ∃ r : (I → I → ℚ) →ₗ[ℚ] (Fin k → ℚ), ∀ (x y : I → I → ℚ),
    Skew x → Skew y → Balanced l x → Balanced l y → r x = 0 →
    ∑ i, area ((l i).map (pair (x i) (y i))) = 0

private theorem representatives [Finite V] (G : Map V) (p : V → I) (s : Finset I) :
    ∃ use : Dart V → Prop,
      (∀ d, use d → (p d.1, p (G.flip d).1) ∈ G.arcs p s) ∧
      (∀ d, use d → use (G.flip d)) ∧
      (∀ i j, (i, j) ∈ G.arcs p s →
        ∃! d, use d ∧ p d.1 = i ∧ p (G.flip d).1 = j) := by
  classical
  let := Fintype.ofFinite (Dart V)

  let f := Fintype.equivFin (Finset (Dart V))
  let cost (d : Dart V) := f {d,G.flip d}
  have sym d : cost (G.flip d) = cost d := by simp [cost, Finset.pair_comm]
  let src (d : Dart V) := p d.1
  let tgt (d : Dart V) := src (G.flip d)
  refine ⟨fun d => (src d,tgt d) ∈ G.arcs p s ∧
    ∀ e, src e = src d → tgt e = tgt d → cost d ≤ cost e,
    fun _ h => h.1, ?_, ?_⟩
  · rintro d ⟨ha,hm⟩
    constructor
    · obtain ⟨i,j,n,_⟩ := (mem_arcs ..).mp ha
      rw [show tgt (G.flip d) = src d by simp [tgt]]
      exact (mem_arcs ..).mpr ⟨j,i,n.symm,G.flip d,rfl,by simp [src]⟩
    · intro e h₁ h₂
      rw [sym, ← sym e]
      exact hm _ (by simpa [tgt] using h₂) (by simpa [tgt] using h₁)
  · intro i j hij
    obtain ⟨_,_,nne,h⟩ := (mem_arcs ..).mp hij
    change i ≠ j at nne
    obtain ⟨d,hd,hm⟩ :=
      (Finset.univ.filter (fun d => src d = i ∧ tgt d = j)).exists_min_image cost
        (by simpa [Finset.Nonempty, src, tgt] using h)
    obtain ⟨_,rfl,rfl⟩ := Finset.mem_filter.mp hd

    have hm' e (a : src e = src d) (b : tgt e = tgt d) :=
      hm e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,b⟩)
    refine ⟨d, ⟨⟨hij,hm'⟩,rfl,rfl⟩, ?_⟩
    rintro e ⟨⟨_,he⟩,a,b⟩
    have eq := f.injective (le_antisymm (hm' _ a b) (he _ a.symm b.symm))
    have : e ∈ ({d,G.flip d} : Finset (Dart V)) := by rw [eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.resolve_right fun he => nne (a.symm.trans (congrArg src he))

theorem contraction [Finite V] [Fintype I] {G : Map V} {k : ℕ} (hg : G.Limited k)
    (p : V → I) (hp : G.Part p) (s : Finset I) :
    ∃ l : I → List I, (∀ i, (l i).Nodup) ∧
      (∀ i j, j ∈ l i ↔ (i,j) ∈ G.arcs p s) ∧ LowRank l k := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨use,hu,hflip,he⟩ := representatives G p s
  let W i := {v // p v = i}
  let H i : Map (W i) := G.induce (p · = i)
  let emb (i) : Dart (W i) → Dart V := onDart Subtype.val
  let tgt (i) (d : Dart (W i)) := p (G.flip (emb i d)).1
  have src (i) (d) : p (emb i d).1 = i := d.1.property
  have arc (i d) (hd : use (emb i d)) : (i, tgt i d) ∈ G.arcs p s := by
    have := hu _ hd
    rwa [src] at this
  have ne (i d) (hd : use (emb i d)) : tgt i d ≠ i :=
    ((mem_arcs ..).mp (arc _ _ hd)).2.2.1.symm
  have fixed (i d) (nd : tgt i d ≠ i) : (H i).flip d = d :=
    G.induce_flip_of_neg _ _ nd
  choose b nod mem routing using fun i =>
    exists_routing (hp i) (fun d => use (emb i d)) (fun d hd => fixed i d (ne i d hd))

  let l i := (b i).map (tgt i)
  refine ⟨l, ?_, ?_, ?_⟩
  · intro i
    apply (nod i).map_on
    intro d hd e he' eq
    have de := (mem i d).mp hd
    have same := (he _ _ (arc i d de)).unique
      (show use (emb i d) ∧ _ from ⟨de,src i d,rfl⟩)
      (show use (emb i e) ∧ _ from ⟨(mem i e).mp he',src i e,eq.symm⟩)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst same)) (congrArg (fun d : Dart V => d.2) same)
  · intro i j
    constructor
    · intro h
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
      exact arc _ _ ((mem _ _).mp hd)
    · intro h
      obtain ⟨d,⟨hd,eq,eq'⟩,_⟩ := he i j h
      exact List.mem_map.mpr ⟨(⟨d.1,eq⟩, d.2), (mem _ _).mpr hd, eq'⟩
  let r (i) : (H i).Routing (b i) := (routing i).some
  let inpt (i) (x : I → I → ℚ) (d) := x i (tgt i d)
  let piece (i) : (I → I → ℚ) →ₗ[ℚ] Dart (W i) → ℚ := {
    toFun := fun x => (r i).route (inpt i x)
    map_add' := fun x y => (r i).route.map_add (inpt i x) (inpt i y)
    map_smul' := fun c x => (r i).route.map_smul c (inpt i x)
  }

  let mk (d : Dart V) : Dart (W (p d.1)) := (⟨_,rfl⟩,d.2)
  let liftX : (I → I → ℚ) →ₗ[ℚ] Dart V → ℚ := {
    toFun := fun x d => piece _ x (mk d)
    map_add' := fun x y => funext fun d => congrFun ((piece _).map_add x y) (mk d)
    map_smul' := fun c x => funext fun d => congrFun ((piece _).map_smul c x) (mk d)
  }
  have restrict x i d : liftX x (emb i d) = piece i x d := by
    obtain ⟨⟨v,hv⟩,q⟩ := d
    subst i
    rfl
  have bal (x) (hx : Balanced l x) (i) : ((b i).map (inpt i x)).sum = 0 := by
    simpa only [l,List.map_map,Function.comp_def,inpt] using hx i
  have flow (x) (sk : Skew x) (hx : Balanced l x) : G.Flow [] (liftX x) := by
    have localFlow i : (H i).Flow (b i) (piece i x) := (r i).flow _ (bal _ hx _)
    have value d (hd : use d) : liftX x d = x (p d.1) (p (G.flip d).1) :=
      (r _).agree (inpt _ x) (mk d) ((mem _ _).mpr hd)
    have zer d (hd : ¬use d) (cut : p (G.flip d).1 ≠ p d.1) : liftX x d = 0 :=
      (localFlow _).zero (mk d) (mt (mem _ _).mp hd) (fixed _ _ cut)

    constructor
    · exact fun v => (localFlow _).sum ⟨v,rfl⟩
    · intro d _
      by_cases hd : use d
      · rw [value _ (hflip d hd), value d hd, flip_flip]
        exact sk _ _
      by_cases cut : p (G.flip d).1 ≠ p d.1
      · have hf : ¬use (G.flip d) := fun h => hd (by simpa using hflip _ h)
        rw [zer _ hf (by simpa using cut.symm), zer _ hd cut, neg_zero]
      have eq : emb _ ((H _).flip (mk d)) = G.flip d := by
        unfold H
        rw [G.induce_flip_of_pos _ _ (not_not.mp cut)]
      rw [← eq, restrict]
      exact (localFlow _).neg (mk d) (mt (mem _ _).mp hd)
  obtain ⟨test,htest⟩ := hg
  refine ⟨test.comp liftX, ?_⟩
  intro x y sx sy hx hy ker
  rw [← htest _ ((flow x sx hx).pair (flow y sy hy)) ker, totalArea_eq,
    ← Fintype.sum_fiberwise p]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = totalArea (pair (piece i x) (piece i y)) := by
      rw [show l i = (b i).map (tgt i) from rfl, List.map_map]
      exact ((r i).area_eq _ _ (bal _ hx i) (bal _ hy i)).symm
    _ = totalArea ((pair (liftX x) (liftX y)) ∘ emb i) := by
      congr 1
      funext d
      simp [pair,restrict]
    _ = _ := totalArea_eq _

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

/- ## Simple minor edge bound

Here we give a direct proof, bypassing Euler's formula.

Take independent uniform colors (red, green, blue) at vertices. In each red
vertex list, group the neighbors two at a time. A green-blue pair is a slot.
Given parameters, one scalar per slot, we send the first flow (x-coordinate)
along red-green edges corresponding to slots, and the second flow along
red-blue edges, using the slot parameter in both cases.

Crucially, total signed area is **positive definite** in the parameters:
at each red vertex each slot contributes a square and different slots don't
interact. At every other vertex one of the flows is absent, so area is zero.

Thus the linear constraints for balancing and testing the flows must be
injective: if they vanish we'd have total area zero. This bounds the number
of slots by 2·(number of relevant vertices) + k, controlling total list
length after averaging over colors. -/

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

variable {I : Type}

private def slots (c : I → Fin 3) (i : I) : List I → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l =>
    slots c i l + if c i = 0 ∧ c a = 1 ∧ c b = 2 then 1 else 0

private theorem slots_vanish (c : I → Fin 3) (i : I) (h : c i ≠ 0) :
    ∀ l, slots c i l = 0
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by simp [slots, h, slots_vanish c i h l]

section

variable [Fintype I] [DecidableEq I]
open Finset

private theorem colors_count (i a b : I) (ia : i ≠ a) (ib : i ≠ b) (ab : a ≠ b) :
    Fintype.card (I → Fin 3) ≤
      27 * (∑ c : I → Fin 3, if c i = 0 ∧ c a = 1 ∧ c b = 2 then 1 else 0) := by
  let success (c : I → Fin 3) := c i = 0 ∧ c a = 1 ∧ c b = 2
  let force (c : I → Fin 3) (j : I) :=
    if j = i then 0 else if j = a then 1 else if j = b then 2 else c j
  have forced c : success (force c) := by
    simp [success,force,ia.symm,ib.symm,ab.symm]
  let f (c : I → Fin 3) : (Fin 3 × Fin 3 × Fin 3) × Subtype success :=
    ((c i,c a,c b),⟨force c, forced c⟩)
  have inj : Function.Injective f := by
    intro c d h
    obtain ⟨⟨hi,ha,hb⟩,he⟩ :
        (c i = d i ∧ c a = d a ∧ c b = d b) ∧ force c = force d := by
      simpa [f] using h
    funext j
    by_cases ji : j = i
    · rwa [ji]
    by_cases ja : j = a
    · rwa [ja]
    by_cases jb : j = b
    · rwa [jb]
    simpa [force,ji,ja,jb] using congrFun he j
  simpa [Fintype.card_subtype, success] using Fintype.card_le_of_injective f inj

private theorem slots_many (i : I) : ∀ l : List I, l.Nodup → i ∉ l →
    Fintype.card (I → Fin 3) * l.length ≤
      54 * (∑ c : I → Fin 3, slots c i l) + Fintype.card (I → Fin 3)
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: l, nod, hi => by
    simp only [List.nodup_cons, List.mem_cons, not_or] at nod hi
    have prev := slots_many i l nod.2.2 hi.2.2
    simp only [List.length_cons, slots, sum_add_distrib]
    linarith [colors_count i a b hi.1 hi.2.1 nod.1.1]

end

private structure RowOk (c : I → Fin 3) (l : List I) {n : ℕ}
    (r : (Fin n → ℚ) →ₗ[ℚ] (I → Plane)) : Prop where
  green t j : c j ≠ 1 → (r t j).1 = 0
  blue t j : c j ≠ 2 → (r t j).2 = 0
  outside t j : j ∉ l → r t j = 0
  diagonal t : (l.map (r t)).sum.1 = (l.map (r t)).sum.2
  area_sq t : area (l.map (r t)) = ∑ k, t k ^ 2

private theorem RowOk.skip {c : I → Fin 3} {l : List I} {n : ℕ}
    {r : (Fin n → ℚ) →ₗ[ℚ] (I → Plane)}
    (h : RowOk c l r) (a : I) (ha : a ∉ l) : RowOk c (a::l) r where
  green := h.green
  blue := h.blue
  outside t j hj := h.outside t j (fun h' => hj (.tail a h'))
  diagonal t := by simpa [h.outside t a ha] using h.diagonal t
  area_sq t := by simpa [h.outside t a ha] using h.area_sq t

private theorem row_push {c : I → Fin 3} {l : List I} {n : ℕ}
    {r : (Fin n → ℚ) →ₗ[ℚ] (I → Plane)}
    (h : RowOk c l r) (a b : I) (ha : a ∉ l) (hb : b ∉ l)
    (g : c a = 1) (bl : c b = 2) :
    ∃ r' : (Fin (n+1) → ℚ) →ₗ[ℚ] (I → Plane), RowOk c (a::b::l) r' := by
  classical
  have ab : a ≠ b := by rintro rfl; simp [g] at bl
  let tail : (Fin (n+1) → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    ⟨⟨fun t k => t k.succ, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let r' : (Fin (n+1) → ℚ) →ₗ[ℚ] (I → Plane) := {
    toFun := fun t j =>
      if j = a then (t 0,0) else if j = b then (0,t 0) else r (tail t) j

    map_add' := by
      intro t u
      funext j
      by_cases ja : j = a <;> by_cases jb : j = b <;> simp [ja,jb,ab.symm,Prod.mk_add_mk]
    map_smul' := by
      intro z t
      funext j
      by_cases ja : j = a <;> by_cases jb : j = b <;> simp [ja,jb,Prod.smul_mk]
  }
  have at_j t j : r' t j =
      if j = a then (t 0,0) else if j = b then (0,t 0) else r (tail t) j := rfl
  have map_eq t : (a::b::l).map (r' t) = (t 0,0) :: (0,t 0) :: l.map (r (tail t)) := by
    have : l.map (r' t) = l.map (r (tail t)) :=
      List.map_congr_left fun j hj => by
        rw [at_j, ite_eq_right (by rintro rfl; contradiction), ite_eq_right (by rintro rfl; contradiction)]
    simp [at_j,ab.symm,this]
  refine ⟨r', ?_, ?_, ?_, ?_, ?_⟩
  · intro t j hj
    rw [at_j, ite_eq_right (by rintro rfl; contradiction)]
    split
    · rfl
    · exact h.green _ _ hj
  · intro t j hj
    rw [at_j, ite_eq_right (show j ≠ b by rintro rfl; contradiction)]
    split
    · rfl
    · exact h.blue _ _ hj
  · intro t j hj
    simp only [List.mem_cons, not_or] at hj
    simp [at_j,hj.1,hj.2.1,h.outside _ _ hj.2.2]
  · intro t
    rw [map_eq]
    simp [h.diagonal]

  · intro t
    rw [map_eq, area_cons, area_cons, h.area_sq, Fin.sum_univ_succ]
    have : ∀ j, t (Fin.succ j) = tail t j := fun _ => rfl
    simp [this, wedge, h.diagonal]
    ring

private theorem rows (c : I → Fin 3) (i : I) : ∀ l : List I, l.Nodup →
    ∃ r : (Fin (slots c i l) → ℚ) →ₗ[ℚ] (I → Plane), RowOk c l r
  | [], _ => by
    rw [slots]
    exact ⟨0, by simp, by simp, by simp, by simp, by simp⟩
  | [_], _ => by
    rw [slots]
    exact ⟨0, by simp, by simp, by simp, by simp, by simp⟩
  | a::b::l, nod => by
    obtain ⟨ha,hb,nod⟩ : a ∉ b::l ∧ b ∉ l ∧ l.Nodup :=
      ⟨(List.nodup_cons.mp nod).1,List.nodup_cons.mp (List.nodup_cons.mp nod).2⟩
    obtain ⟨r,h⟩ := rows c i l nod
    rw [slots]
    by_cases success : c i = 0 ∧ c a = 1 ∧ c b = 2
    · rw [ite_eq_left success]
      exact row_push h _ _ (fun h => ha (.tail _ h)) hb success.2.1 success.2.2
    · rw [ite_eq_right success]
      exact ⟨r,(h.skip b hb).skip a ha⟩

private theorem area_axis {x y : I → ℚ} (l : List I) (h : x = 0 ∨ y = 0) :
    area (l.map (pair x y)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, area_cons, ih, list_sum_pair]
    rcases h with rfl|rfl <;> simp [wedge,Pi.zero_def]

private def checks (s : Finset I) (l : I → List I) :
    (I → I → ℚ) →ₗ[ℚ] (↥s → ℚ) where
  toFun x i := ((l i).map (x i)).sum
  map_add' _ _ := funext fun _ => List.sum_map_add
  map_smul' _ _ := funext fun _ => List.sum_map_mul_left ..

variable [Fintype I]

private theorem slot_bound (s : Finset I) (l : I → List I) (hn : ∀ i, (l i).Nodup)
    (off : ∀ i ∉ s, l i = []) (k : ℕ) (low : LowRank l k) (c : I → Fin 3) :
    ∑ i, slots c i (l i) ≤ s.card + s.card + k := by
  classical
  obtain ⟨test,htest⟩ := low
  choose r hr using fun i => rows c i (l i) (hn i)
  let D := (i : I) → Fin (slots c i (l i)) → ℚ
  let w (i j : I) : D →ₗ[ℚ] Plane :=
    (LinearMap.proj j).comp ((r i).comp (LinearMap.proj i))

  let X : D →ₗ[ℚ] (I → I → ℚ) :=
    LinearMap.pi fun i => LinearMap.pi fun j => (LinearMap.fst ..).comp (w i j - w j i)
  let Y : D →ₗ[ℚ] (I → I → ℚ) :=
    LinearMap.pi fun i => LinearMap.pi fun j => (LinearMap.snd ..).comp (w i j - w j i)
  let check := (((checks s l).comp X).prod ((checks s l).comp Y)).prod (test.comp X)
  suffices inj : Function.Injective check by
    have := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi] at this
    unfold D at this
    rw [Module.finrank_pi_fintype] at this
    simpa using this
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro t ht
  have bal x (h : checks s l x = 0) : Balanced l x := by
    intro i
    by_cases hi : i ∈ s
    · exact congrFun h ⟨i,hi⟩
    · rw [off i hi]; rfl
  have xij i j : X t i j = (r i (t i) j).1 - (r j (t j) i).1 := rfl
  have yij i j : Y t i j = (r i (t i) j).2 - (r j (t j) i).2 := rfl
  change ((checks s l (X t), checks s l (Y t)), test (X t)) = ((0,0),0) at ht
  simp only [Prod.mk.injEq] at ht
  have he := htest (X t) (Y t)
    (fun i j => by simp [xij]) (fun i j => by simp [yij])
    (bal _ ht.1.1) (bal _ ht.1.2) ht.2

  have ar i : area ((l i).map (pair (X t i) (Y t i))) = ∑ j, t i j ^ 2 := by
    by_cases hi : c i = 0
    · have eq : pair (X t i) (Y t i) = r i (t i) := by
        funext j
        unfold pair
        rw [xij,yij,(hr j).green _ _ (by simp [hi]),(hr j).blue _ _ (by simp [hi])]
        simp
      rw [eq, (hr i).area_sq]
    · have ti : t i = 0 := by
        funext j
        have := j.isLt
        have := slots_vanish c i hi (l i)
        omega
      rw [area_axis]
      · simp [ti]
      · by_cases g : c i = 1
        · right
          funext j
          simp [yij, ti, (hr j).blue _ _ (show c i ≠ 2 by simp [g])]
        · left
          funext j
          simp [xij, ti, (hr j).green _ _ g]
  simp_rw [ar] at he
  funext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))).mp he i (Finset.mem_univ _)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _)).mp hi j (Finset.mem_univ _))

open Finset

theorem length_bound (s : Finset I) (l : I → List I) (hn : ∀ i, (l i).Nodup)
    (hloop : ∀ i, i ∉ l i)
    (off : ∀ i ∉ s, l i = []) (k : ℕ) (low : LowRank l k) :
    ∑ i, (l i).length ≤ 200*(s.card + k) := by
  classical
  rw [← sum_subset (s.subset_univ) (f := fun i => (l i).length)
    (fun i _ hi => by simp [off i hi])]
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := I → Fin 3))
  have lo := sum_le_sum (s := s) fun i _ => slots_many i _ (hn i) (hloop i)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_comm, sum_const, smul_eq_mul] at lo
  have hi := sum_le_sum (s := univ) fun c _ =>
    (sum_le_sum_of_subset s.subset_univ).trans (slot_bound s l hn off k low c)
  rw [sum_const, card_univ, smul_eq_mul] at hi
  linarith [Nat.zero_le (Fintype.card (I → Fin 3) * k),
    Nat.zero_le (Fintype.card (I → Fin 3) * s.card)]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Finset Map

theorem SparseGenus.assemblyStep : SparseGenus where
  sparse := by
    intro V _ G k hg I _ p hp s
    classical
    let := Fintype.ofFinite I
    obtain ⟨l,nod,mem,low⟩ := Minor.contraction hg p hp s
    have hloop i : i ∉ l i := by simp [mem]
    have off i (hi : i ∉ s) : l i = [] := by
      simp [List.eq_nil_iff_forall_not_mem, mem, hi]
    apply le_trans _ (Minor.length_bound s l nod hloop off k low)
    apply le_of_eq
    calc
      _ = ∑ x : I × I, if x ∈ G.arcs p s then 1 else 0 := by rw [sum_ite_mem]; simp
      _ = ∑ i : I, (l i).length := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_boole, show univ.filter (fun j => (i,j) ∈ G.arcs p s) = (l i).toFinset by
            ext j; simpa only [mem_filter, mem_univ, true_and, List.mem_toFinset] using (mem i j).symm,
          List.toFinset_card_of_nodup (nod i), Nat.cast_id]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal

end
end

end

/- OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchFinish.lean -/
section

/- # Finishing the patch argument

Clip exponents: for an accurate approximation containing narrow
terms with uncontrolled exponents, simply keep terms in a window.
The residual admits a split into two corrections, each supported on a
short exponent band at an edge of the window. Use wider disks and the
generic decoder lemma to write those corrections exactly. Finally,
extend from the bounded signal alphabet by zero.

This finishes the proof of `CrossingImpliesPatch`. -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Patch

/- Scalar clipping lemma. -/
theorem clip {I : Type} [Fintype I]
    (x : ℤ) (e : I → ℤ) (f : I → ℝ) {b w : ℕ}
    (hx : |x| ≤ 2^b) (ha : ∀ i, Above (e i) (f i)) (hb : ∀ i, Below (e i+b) (f i))
    (hc : Fintype.card I ≤ 2^w)
    (l h m : ℕ) (hm : b+w+2 ≤ m)
    (approx : Almost (l+h) x (∑ i, f i)) :
    ∃ y z : ℤ, |y| ≤ 2^m ∧ |z| ≤ 2^m ∧
      (x : ℝ) =
        (∑ i : {i // -(l:ℤ) ≤ e i ∧ e i ≤ h}, f i) +
        ((2:ℝ)^(-(l:ℤ)) * y + (2:ℝ)^(h:ℤ) * z) := by
  let mid := ∑ i : {i // -(l:ℤ) ≤ e i ∧ e i ≤ h}, f i
  let low (i) := if e i < -(l:ℤ) then f i else 0
  let high (i) := if (h:ℤ) < e i then f i else 0
  have sum_eq : ∑ i, f i = mid + (∑ i, low i) + ∑ i, high i := by
    have eq : mid = ∑ i, if -(l:ℤ) ≤ e i ∧ e i ≤ h then f i else 0 :=
      Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
        (fun i hi => ite_eq_right (fun z => hi ⟨⟨_,z⟩,rfl⟩))
        (fun i => (ite_eq_left i.property).symm)
    rw [eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold low high
    split_ifs <;> first | omega | simp
  have ma : Above (-(l:ℤ)) mid := Above.sum (fun i => (ha i).mono i.property.1)
  have mb : Below ((w:ℤ)+((h:ℤ)+b)) mid :=
    Below.sum (fun (i : {i // -(l:ℤ) ≤ e i ∧ e i ≤ h}) => (hb i).mono (add_le_add i.property.2 le_rfl))
      ((Fintype.card_subtype_le _).trans hc)
  rw [sum_eq] at approx
  obtain ⟨u,ua,ub⟩ := approx
  let hi := u + ∑ i, high i
  let lo := (x:ℝ) - mid - hi
  have hia : Above (h:ℤ) hi := (ua.mono (by omega)).add (Above.sum (fun i => by
    unfold high
    split
    · exact (ha i).mono (by omega)
    · exact Above.zero _))
  have loa : Above (-(l:ℤ)) lo :=
    (((Above.int x).mono (by omega)).sub ma).sub (hia.mono (by omega))
  have lob : Below ((w:ℤ)+(-(l:ℤ)+b)+1) lo := by
    rw [show lo = ((x:ℝ)-(mid + (∑ i, low i) + ∑ i, high i)-u) + ∑ i, low i
        by unfold lo hi; ring]
    refine Below.add (ub.mono (by omega)) (Below.sum (fun i => ?_) hc)
    unfold low
    split
    · exact (hb i).mono (by omega)
    · exact Below.zero _
  have hib : Below ((w:ℤ)+((h:ℤ)+b)+1+1) hi := by
    rw [show hi = ((x:ℝ)-mid)-lo by unfold lo; ring]
    exact (((Below.int hx).mono (by omega)).sub mb).sub (lob.mono (by omega))
  obtain ⟨y,by',ey⟩ := strip (n := m) loa (lob.mono (by omega))
  obtain ⟨z,bz,ez⟩ := strip (n := m) hia (hib.mono (by omega))
  refine ⟨y,z,by',bz,?_⟩
  change _ = mid + _
  rw [← ey, ← ez]
  unfold lo
  ring

variable {K M L H w s : ℕ}

theorem edge_expansion (hs : 0 < s) (hsK : s ≤ 4*K)
    (τ : Bdy w s → ℤ) (b : ∀ x, |τ x| ≤ 2^(M*w))
    (e : ℤ) (he : e = -((L*w : ℕ) : ℤ) ∨ e = ((H*w : ℕ) : ℤ)) :
    ∃ t : Fin (M*w+1) → Piece s,
      (∀ i, (t i).Bounds K M L H w) ∧
      ∀ x, (2:ℝ)^e * τ x = ∑ i, (t i).term x := by
  obtain ⟨t,tw,te,eq⟩ := (thin_wide τ hs).expand e _ b
  have widen : 3*(2*w*s)+2*w ≤ 1000*(K+1)*w := by
    have : w*s ≤ 4*(K*w) := calc
      _ ≤ w*(4*K) := Nat.mul_le_mul_left _ hsK
      _ = _ := by ring
    rw [mul_assoc 2, mul_assoc 1000, add_mul,one_mul]
    omega
  refine ⟨t,fun i => ?_,eq⟩
  have ilo : 0 ≤ (i.val:ℤ) := by omega
  have ihi : (i.val:ℤ) ≤ (M:ℤ)*w := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have lo : 0 ≤ (L:ℤ)*w := by exact_mod_cast Nat.zero_le _
  have hi : 0 ≤ (H:ℤ)*w := by exact_mod_cast Nat.zero_le _
  simp only [Nat.cast_mul] at he
  refine ⟨?_, ?_, (tw i).mono widen, ?_⟩
  · rw [te, neg_mul]; omega
  · rw [te, add_mul]; omega
  · rw [te, add_mul, neg_mul]
    intro h₁ h₂
    exfalso
    omega

theorem Polygon.Approx.exact_expansion {N : ℕ} {P : Polygon N w s}
    (ha : P.Approx ((L+H)*w) w)
    (hp : P.Small K) (hs : 0 < s) (hsK : s ≤ 4*K)
    (hm : 12000*K*w+w+2 ≤ M*w) :
    ∃ (J : Type) (_ : Fintype J) (u : J → Piece s),
      Fintype.card J ≤ 2^w + 2*(M*w+1) ∧
      (∀ i, (u i).Bounds K M L H w) ∧
      ∀ x, (P.eval x : ℝ) = ∑ i, (u i).term x := by
  rw [add_mul] at ha
  obtain ⟨I,_,t,hc,ht,eq⟩ := ha
  have hx (x) : |P.eval x| ≤ 2^(12000*K*w) :=
    (hp.eval_bound x).trans (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right _ (by omega)))
  have hb i (x : Bdy w s) :
      Below ((t i).e + ((12000*K*w : ℕ) : ℤ)) ((t i).term x) := by
    refine (Below.pow (t i).e).mul (Below.int ?_)
    refine (Map.abs_partition_le _ _ _ _ (ht i)).trans (pow_le_pow_right₀ (by decide) ?_)
    rw [Nat.card_fin]
    have hn : (t i).n ≤ 12*K := (t i).size.trans (by omega)
    exact (Nat.mul_le_mul_left (1000*w) hn).trans (by exact le_of_eq (by ring))
  choose y z hy hz dec using fun x =>
    clip (P.eval x) (fun i => (t i).e) (fun i => (t i).term x) (hx x)
      (fun i => ⟨_,rfl⟩) (fun i => hb i x) hc (L*w) (H*w) (M*w) hm (eq x)
  obtain ⟨a,ba,ey⟩ := edge_expansion (L := L) (H := H) hs hsK y hy _ (.inl rfl)
  obtain ⟨b,bb,ez⟩ := edge_expansion (L := L) (H := H) hs hsK z hz _ (.inr rfl)
  let R := {i : I // -((L*w : ℕ) : ℤ) ≤ (t i).e ∧ (t i).e ≤ ((H*w : ℕ) : ℤ)}
  refine ⟨_, inferInstance, Sum.elim (fun i : R => t i) (Sum.elim a b), ?_, ?_, ?_⟩
  · rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,two_mul]
    exact add_le_add ((Fintype.card_subtype_le _).trans hc) le_rfl
  · rintro (i|i|i)
    · change (t i).Bounds ..
      have mem := i.property
      simp only [Nat.cast_mul] at mem
      refine ⟨by rw [neg_mul]; exact mem.1, mem.2.trans ?_, (ht i).mono ?_, fun _ _ => ht i⟩
      · exact_mod_cast Nat.mul_le_mul_right w (Nat.le_add_right H M)
      · exact Nat.mul_le_mul_right _ (by omega)
    · exact ba i
    · exact bb i
  · intro x
    rw [dec, ey, ez, Fintype.sum_sum_type,Fintype.sum_sum_type]
    rfl

section mask
variable {V : Type} (w : ℕ) (r : V → LocalRule) (leg : Fin s → Dart V)

def Keeps (v : V) (a : (r v).state) : Prop :=
  ∀ p, (v,p) ∈ Set.range leg → Fits w ((r v).msg a p)

open Classical in
def mask (v : V) : LocalRule :=
  { r v with wt := fun a => if Keeps w r leg v a then (r v).wt a else 0 }

theorem mask_small (v : V) {d : ℕ} (h : (r v).Small d) :
    (mask w r leg v).Small d := by
  refine ⟨h.card,h.fst,h.snd,fun a => ?_⟩
  dsimp [mask]
  split
  · exact h.wt _
  · simp

theorem mask_id (h : ∀ v, (r v).Small w) :
    mask w r leg = r := by
  have key (v a) : Keeps w r leg v a := fun p _ => ⟨(h v).fst a p, (h v).snd a p⟩
  funext v
  simp [mask,key]

def Legal (x : Fin s → ℕ × ℕ) : Prop := ∀ i, Fits w (x i)

theorem to_bdy (x : Fin s → ℕ × ℕ) (hx : Legal w x) :
    ∃ y : Bdy w s, x = encode y :=
  ⟨fun i => (⟨_,(hx i).1⟩, ⟨_,(hx i).2⟩), rfl⟩

open Classical in
theorem partition_mask [Finite V] (G : Map V) (x : Fin s → ℕ × ℕ) :
    G.partition (mask w r leg) leg x =
      if Legal w x then G.partition r leg x else 0 := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite (∀ v, (r v).state)
  change (∑ᶠ a : ∀ v, (r v).state,
    if G.Matched leg x (LocalRule.messages r a)
    then ∏ᶠ v, (mask w r leg v).wt (a v)
    else 0) = _
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]
  by_cases hx : Legal w x
  · rw [ite_eq_left hx, Map.partition_eq]
    apply Finset.sum_congr rfl
    intro a _
    split
    next ha =>
      refine Finset.prod_congr rfl (fun v _ => ite_eq_left ?_)
      rintro p ⟨i,hi⟩
      change Fits w (LocalRule.messages r a (v,p))
      rw [← hi, ha.leg]
      exact hx i
    next => rfl
  · rw [ite_eq_right hx]
    obtain ⟨i,hi⟩ := not_forall.mp hx
    apply Finset.sum_eq_zero
    intro a _
    split
    next ha =>
      refine Finset.prod_eq_zero (Finset.mem_univ (leg i).1) (ite_eq_right ?_)
      intro h
      apply hi
      rw [← ha.leg]
      exact h (leg i).2 ⟨i,rfl⟩
    next => rfl

def Piece.masked (t : Piece s) : Piece s :=
  { t with rule := mask w t.rule t.leg }

theorem Piece.Bounds.masked {t : Piece s} (h : t.Bounds K M L H w) :
    (t.masked w).Bounds K M L H w :=
  ⟨h.lower,h.upper,fun v => mask_small _ _ _ _ (h.wide v),
   fun a b v => mask_small _ _ _ _ (h.narrow a b v)⟩

end mask

end Patch

open Patch Filter

theorem CrossingImpliesPatch.assemblyStep : CrossingImpliesPatch := by
  classical
  intro cross K
  let M := 12000*K + 3
  refine ⟨M, by omega, fun L H _ _ => ?_⟩
  filter_upwards [Polygon.straighten cross (4*K) K (L+H), eventually_ge_atTop 1,
    eventually_exp (2*M) 2 1 (by decide)] with w straighten hw grow
  intro V _ hK G r hr s hs leg hinj _
  have hsK := leg_bound hK hinj
  have hm : 12000*K*w+w+2 ≤ M*w := by
    unfold M
    rw [add_mul]
    omega
  obtain ⟨P,hp,pe⟩ := initial hK G r hr leg hinj
  obtain ⟨J,_,u,hc,hu,eq⟩ := (straighten s hs hsK P hp).exact_expansion hp hs hsK hm
  let σ := (Fintype.equivFin J).symm
  refine ⟨_, fun i => (u (σ i)).masked w, hc.trans ?_, fun i => (hu _).masked w, fun x => ?_⟩
  · rw [Nat.div_one, mul_assoc] at grow
    calc
      _ ≤ 2^w + 2^w := by omega
      _ = 2^(w+1) := by rw [pow_succ, mul_two]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  · conv => lhs; rw [← mask_id w r leg hr]
    simp only [Piece.masked, Piece.eval, partition_mask]
    by_cases hx : Legal w x
    · simp only [ite_eq_left hx]
      obtain ⟨y,rfl⟩ := to_bdy w x hx
      rw [← pe, eq]
      exact (σ.sum_comp (fun i => (u i).term y)).symm
    · simp [hx]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal

end

end

/- OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoomHost.lean -/
section

/- # Local descriptions after wiring the kits

Small kits give fast looms (no knowledge of the internal construction
of the kits needed). We check local operations on bits:

* Any function of O(1) tile records can be done by table lookup.
* Headers are longer; the preamble test is a conjunction over positions.
* For linkage across a cable we also check the correct neighboring pid.
  It's fine to try all *axes*, not all *slots*. The raw slot index doesn't
  actually have to be extracted.
* Arithmetic on clipping parameters only needs modest bit budgets. -/

section
noncomputable section

private abbrev gradeIndexPhaseALoomHost0 : ℕ := 100000000000000000000

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Bus

variable {s : Scale}

/- The required Kit size bounds. -/
structure Small (B : Bus s) : Prop where
  dim : Nat.card B.D ≤ s.B 1
  rows : Nat.card B.kit.R ≤ 2^(s.B 200)
  charge (r : B.kit.R) (d : B.D) : |B.kit.charge r d| ≤ 2^(s.B 1)
  slope (d : B.D) : |B.gate.slope d| ≤ 1
  limit (d : B.D) : |B.gate.limit d| ≤ s.D

variable {B : Bus s}

open Codec

abbrev recordCodec (B : Bus s) : Codec B.Record :=
  s.headerCodec.prod (tiny _)

namespace Small

theorem tile_len (h : B.Small) : (tiny B.kit.R).len ≤ s.B 200 := by
  rw [len_tiny, Nat.clog_le_iff_le_pow (by decide)]
  exact h.rows

set_option maxRecDepth 10000 in
theorem narrow (h : B.Small) : (tiny B.kit.R).len ≤ max 4 (s.mesoWidth) :=
  le_trans (by exact (@Nat.le_trans ((tiny B.kit.R).len) (@BoundCore.v s (@BoundCore.G.mk 0 200 0 1)) s.mesoWidth
      (@BoundCore.R_trans true ((tiny B.kit.R).len) (s.B 200) (@BoundCore.v s (@BoundCore.G.mk 0 200 0 1)) (tile_len h)
      (@BoundCore.R_of_eq true (s.B 200) (@BoundCore.v s (@BoundCore.G.mk 0 200 0 1)) (@BoundCore.v_B s 200))) (@Nat.le_trans
      (@BoundCore.v s (@BoundCore.G.mk 0 200 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000 0 1)) s.mesoWidth (@Nat.le_of_lt
      (@BoundCore.v s (@BoundCore.G.mk 0 200 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000 0 1)) (@BoundCore.lt_of_dom s
      (@BoundCore.G.mk 0 200 0 1) (@BoundCore.G.mk 0 1000 0 1) rfl)) (@BoundCore.R_of_eq false (s.B 1000) (@BoundCore.v s
      (@BoundCore.G.mk 0 1000 0 1)) (@BoundCore.v_B s 1000))))) (le_max_right _ (s.mesoWidth))

variable {σ : Type} {S : Signals σ}

set_option maxRecDepth 10000 in
theorem preamble (h : B.Small) {r : σ → B.Record} (hr : B.recordCodec.Easy (s.mesoWidth) S 0 r) :
    Test (s.mesoWidth) S (s.B (10^9)) (fun x => B.Preamble (r x)) := by
  have first (a) : Bit (s.mesoWidth) S 0 (fun x => s.headerBit (r x).1 a) := hr.fst _
  let check (a) := (hr.snd.gate_test h.narrow (fun t => B.kit.terminal t = some (s.early a))).imp
    ((hr.snd.gate h.narrow B.kit.bit).eq (first a))
  have hl : s.headerLen ≤ 3*s.L+2 := s.header_len
  exact (Test.all check).mono (by
    rw [Nat.card_fin, Nat.mul_zero]
    exact (@Nat.le_trans (s.headerLen * (0 + 1 + (0 + 1 + 0 + 1) + 1 + 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000 0 20)) (s.B (10 ^ 9)) (@BoundCore.R_mul s true s.headerLen (0 + 1 + (0 + 1 + 0 + 1) + 1 + 1)
        (@BoundCore.G.mk 0 1000000 0 4) (@BoundCore.G.mk 0 0 0 5) (@BoundCore.R_trans true s.headerLen (3 * s.L + 2)
        (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 4)) hl (@BoundCore.R_add s true (3 * s.L) 2
        (@BoundCore.G.mk 0 1000000 0 3) 3 1 (@BoundCore.R_mul s true 3 s.L (@BoundCore.G.mk 0 0 0 3)
        (@BoundCore.G.mk 0 1000000 0 1) (@BoundCore.R_of_eq true 3 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3))
        (@BoundCore.v_lit s 3)) (@BoundCore.R_of_eq true (s.B 1000000) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1))
        (@BoundCore.v_B s 1000000))) (@BoundCore.R_trans true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.R_of_eq true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2))
        (@BoundCore.v_lit s 2)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 2)
        (@BoundCore.G.mk 0 1000000 0 1) rfl))))) (@BoundCore.R_add s true (0 + 1 + (0 + 1 + 0 + 1) + 1) 1
        (@BoundCore.G.mk 0 0 0 4) 4 1 (@BoundCore.R_add s true (0 + 1 + (0 + 1 + 0 + 1)) 1 (@BoundCore.G.mk 0 0 0 3) 3 1
        (@BoundCore.R_add s true (0 + 1) (0 + 1 + 0 + 1) (@BoundCore.G.mk 0 0 0 1) 1 2 (@BoundCore.R_add s true 0 1
        (@BoundCore.G.mk 0 0 0 0) 0 1 (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0))
        (@BoundCore.v_lit s 0)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)))
        (@BoundCore.R_add s true (0 + 1 + 0) 1 (@BoundCore.G.mk 0 0 0 1) 1 1 (@BoundCore.R_add s true (0 + 1) 0
        (@BoundCore.G.mk 0 0 0 1) 1 0 (@BoundCore.R_add s true 0 1 (@BoundCore.G.mk 0 0 0 0) 0 1 (@BoundCore.R_of_eq true 0
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1))) (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0))
        (@BoundCore.v_lit s 0))) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1))))
        (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1))) (@BoundCore.R_of_eq true 1
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)))) (@Nat.le_trans (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000 0 20)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1)) (s.B (10 ^ 9)) (@Nat.le_of_lt
        (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 20)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1000000 0 20) (@BoundCore.G.mk 0 1000000000 0 1) rfl))
        (@BoundCore.R_of_eq false (s.B (10 ^ 9)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1))
        (@BoundCore.v_B s 1000000000)))))

set_option maxRecDepth 10000 in
theorem link (h : B.Small) {d d' : σ → Dart B.Record}
    (hd : (B.recordCodec.prod port).Easy (s.mesoWidth) S 0 d)
    (hd' : (B.recordCodec.prod port).Easy (s.mesoWidth) S 0 d') :
    Test (s.mesoWidth) S (s.B (10^10)) (fun x => B.Linked (d x) (d' x)) := by
  have tiles := (hd.fst.snd.prod hd.snd).prod (hd'.fst.snd.prod hd'.snd)
  have hr := hd.fst.fst
  have hr' := hd'.fst.fst
  have gate (p : Dart B.kit.R × Dart B.kit.R → Prop) :
      Test (s.mesoWidth) S 1 (fun x => p (B.forget (d x), B.forget (d' x))) :=
    (tiles.gate_test (by
      apply le_trans _ (le_max_right _ _)
      simp only [len_prod, len_port]
      change (tiny B.kit.R).len + 2 + ((tiny B.kit.R).len + 2) ≤ (s.mesoWidth)
      exact (@Nat.le_trans ((tiny B.kit.R).len + 2 + ((tiny B.kit.R).len + 2)) (@BoundCore.v s
          (@BoundCore.G.mk 0 200 0 4)) s.mesoWidth (@BoundCore.R_add s true ((tiny B.kit.R).len + 2) ((tiny B.kit.R).len + 2)
          (@BoundCore.G.mk 0 200 0 2) 2 2 (@BoundCore.R_add s true ((tiny B.kit.R).len) 2 (@BoundCore.G.mk 0 200 0 1) 1 1
          (@BoundCore.R_trans true ((tiny B.kit.R).len) (s.B 200) (@BoundCore.v s (@BoundCore.G.mk 0 200 0 1)) (tile_len h)
          (@BoundCore.R_of_eq true (s.B 200) (@BoundCore.v s (@BoundCore.G.mk 0 200 0 1)) (@BoundCore.v_B s 200)))
          (@BoundCore.R_trans true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 200 0 1))
          (@BoundCore.R_of_eq true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2)) (@Nat.le_of_lt
          (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 200 0 1)) (@BoundCore.lt_of_dom s
          (@BoundCore.G.mk 0 0 0 2) (@BoundCore.G.mk 0 200 0 1) rfl)))) (@BoundCore.R_add s true ((tiny B.kit.R).len) 2
          (@BoundCore.G.mk 0 200 0 1) 1 1 (@BoundCore.R_trans true ((tiny B.kit.R).len) (s.B 200) (@BoundCore.v s
          (@BoundCore.G.mk 0 200 0 1)) (tile_len h) (@BoundCore.R_of_eq true (s.B 200) (@BoundCore.v s
          (@BoundCore.G.mk 0 200 0 1)) (@BoundCore.v_B s 200))) (@BoundCore.R_trans true 2 (@BoundCore.v s
          (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 200 0 1)) (@BoundCore.R_of_eq true 2 (@BoundCore.v s
          (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2))
          (@BoundCore.v s (@BoundCore.G.mk 0 200 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 2)
          (@BoundCore.G.mk 0 200 0 1) rfl))))) (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0 200 0 4)) (@BoundCore.v s
          (@BoundCore.G.mk 0 1000 0 1)) s.mesoWidth (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 200 0 4)) (@BoundCore.v s
          (@BoundCore.G.mk 0 1000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 200 0 4) (@BoundCore.G.mk 0 1000 0 1) rfl))
          (@BoundCore.R_of_eq false (s.B 1000) (@BoundCore.v s (@BoundCore.G.mk 0 1000 0 1))
          (@BoundCore.v_B s 1000))))) p).mono (by simp)
  have outer (i) :=
    (gate (fun a => B.Bridge a.1 a.2 i)).and
      ((hr'.fst.eq (s.easy_neighbor hr.fst i)).and (hr'.snd.snd.eq hr.snd.snd))
  have inner := (gate (fun a => B.Internal a.1 a.2)).and (hr'.eq hr)
  exact (inner.or (Test.ex outer)).mono (by
    rw [Nat.card_fin]
    exact (@Nat.le_trans (1 + s.headerCodec.len * (0 + 0 + 2) + 1 + s.L * (1 + (s.pidCodec.len * (0 +
        (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2) + 1) + 1 + 1) + 1) (@BoundCore.v s
        (@BoundCore.G.mk 0 2000000 0 15)) (s.B (10 ^ 10)) (@BoundCore.R_add s true (1 + s.headerCodec.len *
        (0 + 0 + 2) + 1 + s.L * (1 + (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2) + 1) + 1 + 1)) 1
        (@BoundCore.G.mk 0 2000000 0 14) 14 1 (@BoundCore.R_add s true (1 + s.headerCodec.len * (0 + 0 + 2) + 1) (s.L * (1 +
        (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2) + 1) + 1 + 1)) (@BoundCore.G.mk 0 2000000 0 1) 1 13
        (@BoundCore.R_trans true (1 + s.headerCodec.len * (0 + 0 + 2) + 1) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 10))
        (@BoundCore.v s (@BoundCore.G.mk 0 2000000 0 1)) (@BoundCore.R_add s true (1 + s.headerCodec.len * (0 + 0 + 2)) 1
        (@BoundCore.G.mk 0 1000000 0 9) 9 1 (@BoundCore.R_add s true 1 (s.headerCodec.len * (0 + 0 + 2))
        (@BoundCore.G.mk 0 1000000 0 1) 1 8 (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 1000000 0 1) rfl)))
        (@BoundCore.R_mul s true s.headerCodec.len (0 + 0 + 2) (@BoundCore.G.mk 0 1000000 0 4) (@BoundCore.G.mk 0 0 0 2)
        (@BoundCore.R_trans true s.headerCodec.len (3 * s.L + 2) (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000 0 4)) (Scale.header_len s) (@BoundCore.R_add s true (3 * s.L) 2
        (@BoundCore.G.mk 0 1000000 0 3) 3 1 (@BoundCore.R_mul s true 3 s.L (@BoundCore.G.mk 0 0 0 3)
        (@BoundCore.G.mk 0 1000000 0 1) (@BoundCore.R_of_eq true 3 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3))
        (@BoundCore.v_lit s 3)) (@BoundCore.R_of_eq true (s.B 1000000) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1))
        (@BoundCore.v_B s 1000000))) (@BoundCore.R_trans true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.R_of_eq true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2))
        (@BoundCore.v_lit s 2)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 2)
        (@BoundCore.G.mk 0 1000000 0 1) rfl))))) (@BoundCore.R_add s true (0 + 0) 2 (@BoundCore.G.mk 0 0 0 0) 0 2
        (@BoundCore.R_add s true 0 0 (@BoundCore.G.mk 0 0 0 0) 0 0 (@BoundCore.R_of_eq true 0 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)) (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0))
        (@BoundCore.v_lit s 0))) (@BoundCore.R_of_eq true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2)))))
        (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1))
        (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s
        (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 1000000 0 1) rfl)))) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000 0 10)) (@BoundCore.v s (@BoundCore.G.mk 0 2000000 0 1)) (@BoundCore.lt_of_dom s
        (@BoundCore.G.mk 0 1000000 0 10) (@BoundCore.G.mk 0 2000000 0 1) rfl)))
        (@BoundCore.R_mul s true s.L (1 + (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2) + 1) + 1 + 1)
        (@BoundCore.G.mk 0 1000000 0 1) (@BoundCore.G.mk 0 1000000 0 13) (@BoundCore.R_of_eq true (s.B 1000000) (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.v_B s 1000000)) (@BoundCore.R_add s true (1 + (s.pidCodec.len * (0 +
        (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2) + 1) + 1) 1 (@BoundCore.G.mk 0 1000000 0 12) 12 1
        (@BoundCore.R_add s true (1 + (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2) + 1)) 1
        (@BoundCore.G.mk 0 1000000 0 11) 11 1 (@BoundCore.R_add s true 1 (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len *
        (0 + 0 + 2) + 1) (@BoundCore.G.mk 0 1000000 0 1) 1 10 (@BoundCore.R_trans true 1 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
        (@BoundCore.G.mk 0 1000000 0 1) rfl))) (@BoundCore.R_add s true (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len *
        (0 + 0 + 2)) 1 (@BoundCore.G.mk 0 1000000 0 9) 9 1 (@BoundCore.R_add s true (s.pidCodec.len * (0 + (0 + 1) + 2))
        (s.pinCodec.len * (0 + 0 + 2)) (@BoundCore.G.mk 0 1000000 0 3) 3 6 (@BoundCore.R_mul s true s.pidCodec.len (0 +
        (0 + 1) + 2) (@BoundCore.G.mk 0 1000000 0 1) (@BoundCore.G.mk 0 0 0 3) (@BoundCore.R_trans true s.pidCodec.len s.L
        (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (Eq.le (Scale.pid_len s)) (@BoundCore.R_of_eq true (s.B 1000000)
        (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.v_B s 1000000))) (@BoundCore.R_add s true (0 + (0 + 1)) 2
        (@BoundCore.G.mk 0 0 0 1) 1 2 (@BoundCore.R_add s true 0 (0 + 1) (@BoundCore.G.mk 0 0 0 0) 0 1 (@BoundCore.R_of_eq true 0
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)) (@BoundCore.R_add s true 0 1
        (@BoundCore.G.mk 0 0 0 0) 0 1 (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0))
        (@BoundCore.v_lit s 0)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1))))
        (@BoundCore.R_of_eq true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2))))
        (@BoundCore.R_mul s true s.pinCodec.len (0 + 0 + 2) (@BoundCore.G.mk 0 1000000 0 3) (@BoundCore.G.mk 0 0 0 2)
        (@BoundCore.R_trans true s.pinCodec.len (2 * s.L + 1) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 3)) (Scale.pin_len s)
        (@BoundCore.R_add s true (2 * s.L) 1 (@BoundCore.G.mk 0 1000000 0 2) 2 1 (@BoundCore.R_mul s true 2 s.L
        (@BoundCore.G.mk 0 0 0 2) (@BoundCore.G.mk 0 1000000 0 1) (@BoundCore.R_of_eq true 2 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2)) (@BoundCore.R_of_eq true (s.B 1000000) (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.v_B s 1000000))) (@BoundCore.R_trans true 1 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
        (@BoundCore.G.mk 0 1000000 0 1) rfl))))) (@BoundCore.R_add s true (0 + 0) 2 (@BoundCore.G.mk 0 0 0 0) 0 2
        (@BoundCore.R_add s true 0 0 (@BoundCore.G.mk 0 0 0 0) 0 0 (@BoundCore.R_of_eq true 0 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)) (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0))
        (@BoundCore.v_lit s 0))) (@BoundCore.R_of_eq true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2)))))
        (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1))
        (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s
        (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 1000000 0 1) rfl))))) (@BoundCore.R_trans true 1 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
        (@BoundCore.G.mk 0 1000000 0 1) rfl)))) (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
        (@BoundCore.G.mk 0 1000000 0 1) rfl)))))) (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v s (@BoundCore.G.mk 0 2000000 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 2000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
        (@BoundCore.G.mk 0 2000000 0 1) rfl)))) (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0 2000000 0 15)) (@BoundCore.v s
        (@BoundCore.G.mk 0 10000000000 0 1)) (s.B (10 ^ 10)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 2000000 0 15))
        (@BoundCore.v s (@BoundCore.G.mk 0 10000000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 2000000 0 15)
        (@BoundCore.G.mk 0 10000000000 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 10)) (@BoundCore.v s
        (@BoundCore.G.mk 0 10000000000 0 1)) (@BoundCore.v_B s 10000000000)))))

set_option maxRecDepth 10000 in
theorem test (h : B.Small) :
    Test (s.mesoWidth) B.recordCodec.env.src (s.loomBudget) B.loom.test := by
  have hr : B.recordCodec.env.Easy (s.mesoWidth) B.recordCodec.env.src 0 id := .id _
  exact ((h.preamble hr.self).and
    (Test.all fun i => h.link (hr.self.prod (.const i)) (hr.nbr i))).mono (by
      rw [Nat.card_fin]; exact (@Nat.le_trans (s.B (10 ^ 9) + 4 * (s.B (10 ^ 10) + 1) + 1) (@BoundCore.v s
          (@BoundCore.G.mk 0 10000000000 0 10)) s.loomBudget (@BoundCore.R_add s true (s.B (10 ^ 9) + 4 * (s.B (10 ^ 10) + 1)) 1
          (@BoundCore.G.mk 0 10000000000 0 9) 9 1 (@BoundCore.R_add s true (s.B (10 ^ 9)) (4 * (s.B (10 ^ 10) + 1))
          (@BoundCore.G.mk 0 10000000000 0 1) 1 8 (@BoundCore.R_trans true (s.B (10 ^ 9)) (@BoundCore.v s
          (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 10000000000 0 1))
          (@BoundCore.R_of_eq true (s.B (10 ^ 9)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1))
          (@BoundCore.v_B s 1000000000)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.v s
          (@BoundCore.G.mk 0 10000000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1000000000 0 1)
          (@BoundCore.G.mk 0 10000000000 0 1) rfl))) (@BoundCore.R_mul s true 4 (s.B (10 ^ 10) + 1) (@BoundCore.G.mk 0 0 0 4)
          (@BoundCore.G.mk 0 10000000000 0 2) (@BoundCore.R_of_eq true 4 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 4))
          (@BoundCore.v_lit s 4)) (@BoundCore.R_add s true (s.B (10 ^ 10)) 1 (@BoundCore.G.mk 0 10000000000 0 1) 1 1
          (@BoundCore.R_of_eq true (s.B (10 ^ 10)) (@BoundCore.v s (@BoundCore.G.mk 0 10000000000 0 1))
          (@BoundCore.v_B s 10000000000)) (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
          (@BoundCore.G.mk 0 10000000000 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
          (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
          (@BoundCore.G.mk 0 10000000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
          (@BoundCore.G.mk 0 10000000000 0 1) rfl)))))) (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
          (@BoundCore.v s (@BoundCore.G.mk 0 10000000000 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s
          (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
          (@BoundCore.v s (@BoundCore.G.mk 0 10000000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
          (@BoundCore.G.mk 0 10000000000 0 1) rfl)))) (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0 10000000000 0 10))
          (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseALoomHost0 0 1)) s.loomBudget (@Nat.le_of_lt (@BoundCore.v s
          (@BoundCore.G.mk 0 10000000000 0 10)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseALoomHost0 0 1))
          (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 10000000000 0 10) (@BoundCore.G.mk 0 gradeIndexPhaseALoomHost0 0 1) rfl))
          (@BoundCore.R_of_eq false (s.B (10 ^ 20)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseALoomHost0 0 1))
          (@BoundCore.v_B s gradeIndexPhaseALoomHost0)))))

theorem pin_bound (i : s.Pin) : (i.val : ℤ).natAbs ≤ s.D := by
  simpa using Nat.le_of_lt_succ i.isLt

theorem step_bound (h : B.Small) (i : s.Pin) (d : B.D) :
    (B.gate.slope d * s.shift i).natAbs ≤ s.D := by
  rw [Int.natAbs_mul, Scale.shift, Int.natAbs_neg]
  have h₁ : (B.gate.slope d).natAbs ≤ 1 := by
    apply Int.ofNat_le.mp; simpa using h.slope d
  exact (Nat.mul_le_mul h₁ (pin_bound i)).trans_eq (Nat.one_mul _)

theorem offset_bound (h : B.Small) (i : s.Pin) (d : B.D) :
    (B.offset i d).natAbs ≤ s.D + s.D := by
  have h₂ : (B.gate.limit d).natAbs ≤ s.D := by
    apply Int.ofNat_le.mp; simpa using h.limit d
  exact (Int.natAbs_sub_le ..).trans (Nat.add_le_add (h.step_bound i d) h₂)

theorem charge_tile (h : B.Small) (t : B.kit.R) (d : B.D) :
    (B.kit.charge t d).natAbs ≤ 2^(s.B 1) := by
  have : ((B.kit.charge t d).natAbs : ℤ) ≤ ((2^(s.B 1) : ℕ) : ℤ) := by
    simpa using h.charge t d
  exact Int.ofNat_le.mp this

set_option maxRecDepth 10000 in
theorem exp_bound (h : B.Small) (r : B.Record) :
    (B.loom.exp r).natAbs ≤ 2^(s.B (10^9)) := by
  have hs : (B.bonus s.shift r).natAbs ≤ s.D := by
    rw [bonus]
    split
    · rw [Scale.shift, Int.natAbs_neg]
      exact pin_bound _
    · exact Nat.zero_le _
  exact (Int.natAbs_add_le ..).trans
    ((Nat.add_le_add hs (h.charge_tile ..)).trans (by exact (@Nat.le_trans (s.D + 2 ^ s.B 1) (@Nat.pow 2 (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000 0 3))) (2 ^ s.B (10 ^ 9)) (@BoundCore.R_trans true (s.D + 2 ^ s.B 1) (@Nat.pow 2 (@Nat.add
        (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2)) 1)) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 3)))
        (@BoundCore.L_add s.D (2 ^ s.B 1) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2)) (@BoundCore.L_pow s true s.N 2
        (@BoundCore.G.mk 0 1000000 0 1) (@BoundCore.G.mk 0 0 0 2) (@BoundCore.R_of_eq true s.N (@Nat.pow 2 (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000 0 1))) (@BoundCore.L_N s)) (@BoundCore.R_of_eq true 2 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2))) (@BoundCore.R_trans true (2 ^ s.B 1) (@Nat.pow 2 (@BoundCore.v s
        (@BoundCore.G.mk 0 1 0 1))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2)))
        (@BoundCore.L_pow s true 2 (s.B 1) (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 1 0 1) (@BoundCore.L_lit_hi s 2 1 rfl)
        (@BoundCore.R_of_eq true (s.B 1) (@BoundCore.v s (@BoundCore.G.mk 0 1 0 1)) (@BoundCore.v_B s 1))) (@Nat.le_of_lt
        (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1 0 1))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2)))
        (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 0 1 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1 0 1) (@BoundCore.G.mk 0 1000000 0 2) rfl))))) (@BoundCore.R_two true
        (@Nat.add (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2)) 1) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 3))
        (@BoundCore.R_add s true (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2)) 1
        (@BoundCore.G.mk 0 1000000 0 2) 2 1 (Nat.le_refl (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }))
        (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1))
        (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s
        (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 1000000 0 1) rfl)))))) (@Nat.le_trans (@Nat.pow 2 (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000 0 3))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1))) (2 ^ s.B (10 ^ 9))
        (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 3))) (@Nat.pow 2 (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000000 0 1))) (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 3)) (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1000000 0 3)
        (@BoundCore.G.mk 0 1000000000 0 1) rfl))) (@BoundCore.L_pow s false 2 (s.B (10 ^ 9)) (@BoundCore.G.mk 0 0 0 1)
        (@BoundCore.G.mk 0 1000000000 0 1) (@BoundCore.L_lit_lo s 2 1 rfl) (@BoundCore.R_of_eq false (s.B (10 ^ 9))
        (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.v_B s 1000000000)))))))

set_option maxRecDepth 10000 in
theorem charge_bound (h : B.Small) (r : B.Record) (d : B.D) :
    (B.loom.charge r d).natAbs ≤ 2^(s.B (10^9)) := by
  have hs : (B.bonus B.offset r d).natAbs ≤ s.D+s.D := by
    rw [bonus]
    split
    · exact h.offset_bound ..
    · exact Nat.zero_le _
  exact (Int.natAbs_add_le ..).trans
    ((Nat.add_le_add (h.charge_tile ..) hs).trans (by exact (@Nat.le_trans (2 ^ s.B 1 + (s.D + s.D)) (@Nat.pow 2 (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000 0 4))) (2 ^ s.B (10 ^ 9)) (@BoundCore.R_trans true (2 ^ s.B 1 + (s.D + s.D)) (@Nat.pow 2
        (@Nat.add (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 3)) 1)) (@Nat.pow 2 (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000 0 4))) (@BoundCore.L_add (2 ^ s.B 1) (s.D + s.D) (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000 0 3)) (@BoundCore.R_trans true (2 ^ s.B 1) (@Nat.pow 2 (@BoundCore.v s
        (@BoundCore.G.mk 0 1 0 1))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 3)))
        (@BoundCore.L_pow s true 2 (s.B 1) (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 1 0 1) (@BoundCore.L_lit_hi s 2 1 rfl)
        (@BoundCore.R_of_eq true (s.B 1) (@BoundCore.v s (@BoundCore.G.mk 0 1 0 1)) (@BoundCore.v_B s 1))) (@Nat.le_of_lt
        (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1 0 1))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 3)))
        (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 0 1 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 3))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1 0 1) (@BoundCore.G.mk 0 1000000 0 3) rfl))))
        (@BoundCore.R_trans true (s.D + s.D) (@Nat.pow 2 (@Nat.add (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2)) 1))
        (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 3))) (@BoundCore.L_add s.D s.D (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000 0 2)) (@BoundCore.L_pow s true s.N 2 (@BoundCore.G.mk 0 1000000 0 1) (@BoundCore.G.mk 0 0 0 2)
        (@BoundCore.R_of_eq true s.N (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1))) (@BoundCore.L_N s))
        (@BoundCore.R_of_eq true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2)))
        (@BoundCore.L_pow s true s.N 2 (@BoundCore.G.mk 0 1000000 0 1) (@BoundCore.G.mk 0 0 0 2) (@BoundCore.R_of_eq true s.N
        (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1))) (@BoundCore.L_N s)) (@BoundCore.R_of_eq true 2
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2)))) (@BoundCore.R_two true (@Nat.add (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000 0 2)) 1) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 3)) (@BoundCore.R_add s true
        (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2)) 1 (@BoundCore.G.mk 0 1000000 0 2) 2 1 (Nat.le_refl
        (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 })) (@BoundCore.R_trans true 1 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
        (@BoundCore.G.mk 0 1000000 0 1) rfl))))))) (@BoundCore.R_two true (@Nat.add (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000 0 3)) 1) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 4)) (@BoundCore.R_add s true
        (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 3)) 1 (@BoundCore.G.mk 0 1000000 0 3) 3 1 (Nat.le_refl
        (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 3 })) (@BoundCore.R_trans true 1 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
        (@BoundCore.G.mk 0 1000000 0 1) rfl)))))) (@Nat.le_trans (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 4)))
        (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1))) (2 ^ s.B (10 ^ 9)) (@Nat.le_of_lt (@Nat.pow 2
        (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 4))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1)))
        (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 4)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1000000 0 4) (@BoundCore.G.mk 0 1000000000 0 1) rfl)))
        (@BoundCore.L_pow s false 2 (s.B (10 ^ 9)) (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 1000000000 0 1)
        (@BoundCore.L_lit_lo s 2 1 rfl) (@BoundCore.R_of_eq false (s.B (10 ^ 9)) (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.v_B s 1000000000)))))))

set_option maxRecDepth 10000 in
theorem fast (h : B.Small) : B.loom.Fast B.recordCodec := by
  let src := B.recordCodec.src
  have r : B.recordCodec.Easy (s.mesoWidth) src 0 id := .id _
  have mark : Bit (s.mesoWidth) src 1 (fun t => B.marked t.2) :=
    (r.snd.gate h.narrow B.marked).mono (by rw [Nat.mul_zero])
  have anchor : Test (s.mesoWidth) src (s.B (10^9)) (fun t => B.marked t.2 ∧ t.1.1 = s.origin) :=
    (mark.test.and (r.fst.fst.eq_const s.origin)).mono (by
      rw [s.pid_len]
      exact (@Nat.le_trans (1 + s.L * (0 + 2) + 1) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 4)) (s.B (10 ^ 9))
          (@BoundCore.R_add s true (1 + s.L * (0 + 2)) 1 (@BoundCore.G.mk 0 1000000 0 3) 3 1
          (@BoundCore.R_add s true 1 (s.L * (0 + 2)) (@BoundCore.G.mk 0 1000000 0 1) 1 2 (@BoundCore.R_trans true 1
          (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.R_of_eq true 1
          (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s
          (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s
          (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 1000000 0 1) rfl))) (@BoundCore.R_mul s true s.L (0 + 2)
          (@BoundCore.G.mk 0 1000000 0 1) (@BoundCore.G.mk 0 0 0 2) (@BoundCore.R_of_eq true (s.B 1000000) (@BoundCore.v s
          (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.v_B s 1000000)) (@BoundCore.R_add s true 0 2 (@BoundCore.G.mk 0 0 0 0) 0 2
          (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0))
          (@BoundCore.R_of_eq true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2)))))
          (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1))
          (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
          (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s
          (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 1000000 0 1) rfl)))) (@Nat.le_trans (@BoundCore.v s
          (@BoundCore.G.mk 0 1000000 0 4)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1)) (s.B (10 ^ 9)) (@Nat.le_of_lt
          (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 4)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1))
          (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1000000 0 4) (@BoundCore.G.mk 0 1000000000 0 1) rfl))
          (@BoundCore.R_of_eq false (s.B (10 ^ 9)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1))
          (@BoundCore.v_B s 1000000000)))))
  have shift : Digits (s.mesoWidth) src (s.B (10^10)) (fun t => s.shift t.1.2.2) :=
    (r.fst.snd.snd.fin_val.cast.neg (s.B (10^9))
      (fun _ => (pin_bound _).trans (by exact (@Nat.le_trans s.D (@Nat.pow 2 (@BoundCore.v s
          (@BoundCore.G.mk 0 1000000 0 2))) (2 ^ s.B (10 ^ 9)) (@BoundCore.L_pow s true s.N 2 (@BoundCore.G.mk 0 1000000 0 1)
          (@BoundCore.G.mk 0 0 0 2) (@BoundCore.R_of_eq true s.N (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)))
          (@BoundCore.L_N s)) (@BoundCore.R_of_eq true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2)))
          (@Nat.le_trans (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2))) (@Nat.pow 2 (@BoundCore.v s
          (@BoundCore.G.mk 0 1000000000 0 1))) (2 ^ s.B (10 ^ 9)) (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s
          (@BoundCore.G.mk 0 1000000 0 2))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1))) (@BoundCore.two_lt
          (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1))
          (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1000000 0 2) (@BoundCore.G.mk 0 1000000000 0 1) rfl)))
          (@BoundCore.L_pow s false 2 (s.B (10 ^ 9)) (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 1000000000 0 1)
          (@BoundCore.L_lit_lo s 2 1 rfl) (@BoundCore.R_of_eq false (s.B (10 ^ 9)) (@BoundCore.v s
          (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.v_B s 1000000000)))))))).mono (by exact
          (@Nat.le_trans ((s.B (10 ^ 9) + 2) * (0 + 3)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 6)) (s.B (10 ^ 10))
          (@BoundCore.R_mul s true (s.B (10 ^ 9) + 2) (0 + 3) (@BoundCore.G.mk 0 1000000000 0 2) (@BoundCore.G.mk 0 0 0 3)
          (@BoundCore.R_add s true (s.B (10 ^ 9)) 2 (@BoundCore.G.mk 0 1000000000 0 1) 1 1
          (@BoundCore.R_of_eq true (s.B (10 ^ 9)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1))
          (@BoundCore.v_B s 1000000000)) (@BoundCore.R_trans true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s
          (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.R_of_eq true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2))
          (@BoundCore.v_lit s 2)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s
          (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 2)
          (@BoundCore.G.mk 0 1000000000 0 1) rfl)))) (@BoundCore.R_add s true 0 3 (@BoundCore.G.mk 0 0 0 0) 0 3
          (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0))
          (@BoundCore.R_of_eq true 3 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v_lit s 3)))) (@Nat.le_trans
          (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 6)) (@BoundCore.v s
          (@BoundCore.G.mk 0 10000000000 0 1)) (s.B (10 ^ 10)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 6))
          (@BoundCore.v s (@BoundCore.G.mk 0 10000000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1000000000 0 6)
          (@BoundCore.G.mk 0 10000000000 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 10)) (@BoundCore.v s
          (@BoundCore.G.mk 0 10000000000 0 1)) (@BoundCore.v_B s 10000000000)))))
  have offset (d : B.D) : Digits (s.mesoWidth) src (s.B (10^12)) (fun t => B.offset t.1.2.2 d) := by
    have a : Digits (s.mesoWidth) src 0 (fun _ => B.gate.slope d) := .const _
    have b : Digits (s.mesoWidth) src 0 (fun _ => B.gate.limit d) := .const _
    have c := a.mul shift (s.B (10^9)) (fun _ => (h.step_bound _ d).trans (by exact (@Nat.le_trans s.D (@Nat.pow 2
        (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2))) (2 ^ s.B (10 ^ 9)) (@BoundCore.L_pow s true s.N 2
        (@BoundCore.G.mk 0 1000000 0 1) (@BoundCore.G.mk 0 0 0 2) (@BoundCore.R_of_eq true s.N (@Nat.pow 2 (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000 0 1))) (@BoundCore.L_N s)) (@BoundCore.R_of_eq true 2 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2))) (@Nat.le_trans (@Nat.pow 2 (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000 0 2))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1))) (2 ^ s.B (10 ^ 9))
        (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2))) (@Nat.pow 2 (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000000 0 1))) (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2)) (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1000000 0 2)
        (@BoundCore.G.mk 0 1000000000 0 1) rfl))) (@BoundCore.L_pow s false 2 (s.B (10 ^ 9)) (@BoundCore.G.mk 0 0 0 1)
        (@BoundCore.G.mk 0 1000000000 0 1) (@BoundCore.L_lit_lo s 2 1 rfl) (@BoundCore.R_of_eq false (s.B (10 ^ 9))
        (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.v_B s 1000000000)))))))
    exact (c.sub b (s.B (10^9)) (fun _ => (h.offset_bound _ d).trans (by exact (@Nat.le_trans (s.D + s.D) (@Nat.pow 2
        (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 3))) (2 ^ s.B (10 ^ 9)) (@BoundCore.R_trans true (s.D + s.D) (@Nat.pow 2
        (@Nat.add (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2)) 1)) (@Nat.pow 2 (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000 0 3))) (@BoundCore.L_add s.D s.D (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2))
        (@BoundCore.L_pow s true s.N 2 (@BoundCore.G.mk 0 1000000 0 1) (@BoundCore.G.mk 0 0 0 2) (@BoundCore.R_of_eq true s.N
        (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1))) (@BoundCore.L_N s)) (@BoundCore.R_of_eq true 2
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2))) (@BoundCore.L_pow s true s.N 2
        (@BoundCore.G.mk 0 1000000 0 1) (@BoundCore.G.mk 0 0 0 2) (@BoundCore.R_of_eq true s.N (@Nat.pow 2 (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000 0 1))) (@BoundCore.L_N s)) (@BoundCore.R_of_eq true 2 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2)))) (@BoundCore.R_two true (@Nat.add (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000 0 2)) 1) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 3)) (@BoundCore.R_add s true
        (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2)) 1 (@BoundCore.G.mk 0 1000000 0 2) 2 1 (Nat.le_refl
        (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 })) (@BoundCore.R_trans true 1 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
        (@BoundCore.G.mk 0 1000000 0 1) rfl)))))) (@Nat.le_trans (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 3)))
        (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1))) (2 ^ s.B (10 ^ 9)) (@Nat.le_of_lt (@Nat.pow 2
        (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 3))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1)))
        (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1000000 0 3) (@BoundCore.G.mk 0 1000000000 0 1) rfl)))
        (@BoundCore.L_pow s false 2 (s.B (10 ^ 9)) (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 1000000000 0 1)
        (@BoundCore.L_lit_lo s 2 1 rfl) (@BoundCore.R_of_eq false (s.B (10 ^ 9)) (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.v_B s 1000000000)))))))).mono
      (by exact (@Nat.le_trans ((s.B (10 ^ 9) + 2) * ((s.B (10 ^ 9) + 2) * (0 + s.B (10 ^ 10) + 3 * (s.B (10 ^ 9) + 2)) + 0 + 3))
          (@BoundCore.v s (@BoundCore.G.mk 0 12000000000 0 10)) (s.B (10 ^ 12))
          (@BoundCore.R_mul s true (s.B (10 ^ 9) + 2) ((s.B (10 ^ 9) + 2) * (0 + s.B (10 ^ 10) + 3 * (s.B (10 ^ 9) + 2)) + 0 + 3)
          (@BoundCore.G.mk 0 1000000000 0 2) (@BoundCore.G.mk 0 11000000000 0 5) (@BoundCore.R_add s true (s.B (10 ^ 9)) 2
          (@BoundCore.G.mk 0 1000000000 0 1) 1 1 (@BoundCore.R_of_eq true (s.B (10 ^ 9)) (@BoundCore.v s
          (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.v_B s 1000000000)) (@BoundCore.R_trans true 2 (@BoundCore.v s
          (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.R_of_eq true 2
          (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2)) (@Nat.le_of_lt (@BoundCore.v s
          (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.lt_of_dom s
          (@BoundCore.G.mk 0 0 0 2) (@BoundCore.G.mk 0 1000000000 0 1) rfl))))
          (@BoundCore.R_add s true ((s.B (10 ^ 9) + 2) * (0 + s.B (10 ^ 10) + 3 * (s.B (10 ^ 9) + 2)) + 0) 3
          (@BoundCore.G.mk 0 11000000000 0 4) 4 1 (@BoundCore.R_add s true ((s.B (10 ^ 9) + 2) * (0 + s.B (10 ^ 10) + 3 * (s.B
          (10 ^ 9) + 2))) 0 (@BoundCore.G.mk 0 11000000000 0 4) 4 0 (@BoundCore.R_mul s true (s.B (10 ^ 9) + 2) (0 + s.B
          (10 ^ 10) + 3 * (s.B (10 ^ 9) + 2)) (@BoundCore.G.mk 0 1000000000 0 2) (@BoundCore.G.mk 0 10000000000 0 2)
          (@BoundCore.R_add s true (s.B (10 ^ 9)) 2 (@BoundCore.G.mk 0 1000000000 0 1) 1 1
          (@BoundCore.R_of_eq true (s.B (10 ^ 9)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1))
          (@BoundCore.v_B s 1000000000)) (@BoundCore.R_trans true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s
          (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.R_of_eq true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2))
          (@BoundCore.v_lit s 2)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s
          (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 2)
          (@BoundCore.G.mk 0 1000000000 0 1) rfl)))) (@BoundCore.R_add s true (0 + s.B (10 ^ 10)) (3 * (s.B (10 ^ 9) + 2))
          (@BoundCore.G.mk 0 10000000000 0 1) 1 1 (@BoundCore.R_add s true 0 (s.B (10 ^ 10))
          (@BoundCore.G.mk 0 10000000000 0 0) 0 1 (@BoundCore.R_trans true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0))
          (@BoundCore.v s (@BoundCore.G.mk 0 10000000000 0 0)) (@BoundCore.R_of_eq true 0 (@BoundCore.v s
          (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)) (@BoundCore.le_of_zeros s (@BoundCore.G.mk 0 0 0 0)
          (@BoundCore.G.mk 0 10000000000 0 0))) (@BoundCore.R_of_eq true (s.B (10 ^ 10)) (@BoundCore.v s
          (@BoundCore.G.mk 0 10000000000 0 1)) (@BoundCore.v_B s 10000000000))) (@BoundCore.R_trans true (3 * (s.B (10 ^ 9) + 2))
          (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 6)) (@BoundCore.v s (@BoundCore.G.mk 0 10000000000 0 1))
          (@BoundCore.R_mul s true 3 (s.B (10 ^ 9) + 2) (@BoundCore.G.mk 0 0 0 3) (@BoundCore.G.mk 0 1000000000 0 2)
          (@BoundCore.R_of_eq true 3 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v_lit s 3))
          (@BoundCore.R_add s true (s.B (10 ^ 9)) 2 (@BoundCore.G.mk 0 1000000000 0 1) 1 1
          (@BoundCore.R_of_eq true (s.B (10 ^ 9)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1))
          (@BoundCore.v_B s 1000000000)) (@BoundCore.R_trans true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s
          (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.R_of_eq true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2))
          (@BoundCore.v_lit s 2)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s
          (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 2)
          (@BoundCore.G.mk 0 1000000000 0 1) rfl))))) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 6))
          (@BoundCore.v s (@BoundCore.G.mk 0 10000000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1000000000 0 6)
          (@BoundCore.G.mk 0 10000000000 0 1) rfl))))) (@BoundCore.R_trans true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0))
          (@BoundCore.v s (@BoundCore.G.mk 0 11000000000 0 0)) (@BoundCore.R_of_eq true 0 (@BoundCore.v s
          (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)) (@BoundCore.le_of_zeros s (@BoundCore.G.mk 0 0 0 0)
          (@BoundCore.G.mk 0 11000000000 0 0)))) (@BoundCore.R_trans true 3 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3))
          (@BoundCore.v s (@BoundCore.G.mk 0 11000000000 0 1)) (@BoundCore.R_of_eq true 3 (@BoundCore.v s
          (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v_lit s 3)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3))
          (@BoundCore.v s (@BoundCore.G.mk 0 11000000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 3)
          (@BoundCore.G.mk 0 11000000000 0 1) rfl))))) (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0 12000000000 0 10))
          (@BoundCore.v s (@BoundCore.G.mk 0 1000000000000 0 1)) (s.B (10 ^ 12)) (@Nat.le_of_lt (@BoundCore.v s
          (@BoundCore.G.mk 0 12000000000 0 10)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000000 0 1)) (@BoundCore.lt_of_dom s
          (@BoundCore.G.mk 0 12000000000 0 10) (@BoundCore.G.mk 0 1000000000000 0 1) rfl))
          (@BoundCore.R_of_eq false (s.B (10 ^ 12)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000000 0 1))
          (@BoundCore.v_B s 1000000000000)))))
  have zero : Digits (s.mesoWidth) src 0 (fun _ => 0) := .const _
  have tile (d : B.D) : Digits (s.mesoWidth) src 1 (fun t => B.kit.charge t.2 d) :=
    (r.snd.gate_digits h.narrow (fun v => B.kit.charge v d)).mono (by rw [Nat.mul_zero])
  have le : 2^(s.B (10^9)) ≤ 2^(s.loomBudget) := by exact (@Nat.le_trans (2 ^ s.B (10 ^ 9)) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000000 0 1))) (2 ^ s.loomBudget) (@BoundCore.L_pow s true 2 (s.B (10 ^ 9)) (@BoundCore.G.mk 0 0 0 1)
      (@BoundCore.G.mk 0 1000000000 0 1) (@BoundCore.L_lit_hi s 2 1 rfl) (@BoundCore.R_of_eq true (s.B (10 ^ 9)) (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.v_B s 1000000000))) (@Nat.le_trans (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000000 0 1))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseALoomHost0 0 1)))
      (2 ^ s.loomBudget) (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1))) (@Nat.pow 2
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseALoomHost0 0 1))) (@BoundCore.two_lt (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseALoomHost0 0 1))
      (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1000000000 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseALoomHost0 0 1) rfl)))
      (@BoundCore.L_pow s false 2 s.loomBudget (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseALoomHost0 0 1)
      (@BoundCore.L_lit_lo s 2 1 rfl) (@BoundCore.R_of_eq false (s.B (10 ^ 20)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseALoomHost0 0 1)) (@BoundCore.v_B s gradeIndexPhaseALoomHost0)))))
  refine {
    dim := h.dim
    row_fast := (s.fast_headerCodec.prod (fast_short h.narrow)).mono
      (by exact (@Nat.le_trans (s.B (10 ^ 9) + ((tiny B.kit.R).len + 1) + 1) (@BoundCore.v s
          (@BoundCore.G.mk 0 1000000000 0 3)) s.loomBudget (@BoundCore.R_add s true (s.B (10 ^ 9) + ((tiny B.kit.R).len + 1)) 1
          (@BoundCore.G.mk 0 1000000000 0 2) 2 1 (@BoundCore.R_add s true (s.B (10 ^ 9)) ((tiny B.kit.R).len + 1)
          (@BoundCore.G.mk 0 1000000000 0 1) 1 1 (@BoundCore.R_of_eq true (s.B (10 ^ 9)) (@BoundCore.v s
          (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.v_B s 1000000000)) (@BoundCore.R_trans true ((tiny B.kit.R).len + 1)
          (@BoundCore.v s (@BoundCore.G.mk 0 200 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1))
          (@BoundCore.R_add s true ((tiny B.kit.R).len) 1 (@BoundCore.G.mk 0 200 0 1) 1 1
          (@BoundCore.R_trans true ((tiny B.kit.R).len) (s.B 200) (@BoundCore.v s (@BoundCore.G.mk 0 200 0 1)) (tile_len h)
          (@BoundCore.R_of_eq true (s.B 200) (@BoundCore.v s (@BoundCore.G.mk 0 200 0 1)) (@BoundCore.v_B s 200)))
          (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 200 0 1))
          (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
          (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 200 0 1)) (@BoundCore.lt_of_dom s
          (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 200 0 1) rfl)))) (@Nat.le_of_lt (@BoundCore.v s
          (@BoundCore.G.mk 0 200 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.lt_of_dom s
          (@BoundCore.G.mk 0 200 0 2) (@BoundCore.G.mk 0 1000000000 0 1) rfl)))) (@BoundCore.R_trans true 1 (@BoundCore.v s
          (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.R_of_eq true 1
          (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s
          (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.lt_of_dom s
          (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 1000000000 0 1) rfl)))) (@Nat.le_trans (@BoundCore.v s
          (@BoundCore.G.mk 0 1000000000 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseALoomHost0 0 1)) s.loomBudget
          (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 3)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexPhaseALoomHost0 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1000000000 0 3)
          (@BoundCore.G.mk 0 gradeIndexPhaseALoomHost0 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 20)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexPhaseALoomHost0 0 1)) (@BoundCore.v_B s gradeIndexPhaseALoomHost0)))))
    test := h.test
    mark := mark.mono (s.B_pos _)
    label := (r.fst.fst.prod r.fst.snd.fst).mono (Nat.zero_le _)
    weight := (r.snd.gate_digits h.narrow B.kit.wt).mono (by rw [Nat.mul_zero]; exact (@Nat.le_trans (0 + 1) (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) s.loomBudget (@BoundCore.R_add s true 0 1 (@BoundCore.G.mk 0 0 0 0) 0 1
        (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)) (@BoundCore.R_of_eq true 1
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1))) (@Nat.le_trans (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseALoomHost0 0 1)) s.loomBudget (@Nat.le_of_lt
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseALoomHost0 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseALoomHost0 0 1) rfl))
        (@BoundCore.R_of_eq false (s.B (10 ^ 20)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseALoomHost0 0 1))
        (@BoundCore.v_B s gradeIndexPhaseALoomHost0)))))
    exp := ((Digits.ite anchor shift zero).add (tile B.gate.τ) (s.B (10^9)) h.exp_bound).mono (by exact
        (@Nat.le_trans ((s.B (10 ^ 9) + 2) * (s.B (10 ^ 9) + s.B (10 ^ 10) + 0 + 1 + 1 + 2)) (@BoundCore.v s
        (@BoundCore.G.mk 0 11000000000 0 10)) s.loomBudget (@BoundCore.R_mul s true (s.B (10 ^ 9) + 2) (s.B (10 ^ 9) + s.B
        (10 ^ 10) + 0 + 1 + 1 + 2) (@BoundCore.G.mk 0 1000000000 0 2) (@BoundCore.G.mk 0 10000000000 0 5)
        (@BoundCore.R_add s true (s.B (10 ^ 9)) 2 (@BoundCore.G.mk 0 1000000000 0 1) 1 1 (@BoundCore.R_of_eq true (s.B (10 ^ 9))
        (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.v_B s 1000000000)) (@BoundCore.R_trans true 2
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.R_of_eq true 2
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2)) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.lt_of_dom s
        (@BoundCore.G.mk 0 0 0 2) (@BoundCore.G.mk 0 1000000000 0 1) rfl))))
        (@BoundCore.R_add s true (s.B (10 ^ 9) + s.B (10 ^ 10) + 0 + 1 + 1) 2 (@BoundCore.G.mk 0 10000000000 0 4) 4 1
        (@BoundCore.R_add s true (s.B (10 ^ 9) + s.B (10 ^ 10) + 0 + 1) 1 (@BoundCore.G.mk 0 10000000000 0 3) 3 1
        (@BoundCore.R_add s true (s.B (10 ^ 9) + s.B (10 ^ 10) + 0) 1 (@BoundCore.G.mk 0 10000000000 0 2) 2 1
        (@BoundCore.R_add s true (s.B (10 ^ 9) + s.B (10 ^ 10)) 0 (@BoundCore.G.mk 0 10000000000 0 2) 2 0
        (@BoundCore.R_add s true (s.B (10 ^ 9)) (s.B (10 ^ 10)) (@BoundCore.G.mk 0 10000000000 0 1) 1 1
        (@BoundCore.R_trans true (s.B (10 ^ 9)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 10000000000 0 1)) (@BoundCore.R_of_eq true (s.B (10 ^ 9)) (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.v_B s 1000000000)) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 10000000000 0 1)) (@BoundCore.lt_of_dom s
        (@BoundCore.G.mk 0 1000000000 0 1) (@BoundCore.G.mk 0 10000000000 0 1) rfl))) (@BoundCore.R_of_eq true (s.B (10 ^ 10))
        (@BoundCore.v s (@BoundCore.G.mk 0 10000000000 0 1)) (@BoundCore.v_B s 10000000000))) (@BoundCore.R_trans true 0
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v s (@BoundCore.G.mk 0 10000000000 0 0))
        (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)) (@BoundCore.le_of_zeros s
        (@BoundCore.G.mk 0 0 0 0) (@BoundCore.G.mk 0 10000000000 0 0)))) (@BoundCore.R_trans true 1 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 10000000000 0 1)) (@BoundCore.R_of_eq true 1
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 10000000000 0 1)) (@BoundCore.lt_of_dom s
        (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 10000000000 0 1) rfl)))) (@BoundCore.R_trans true 1 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 10000000000 0 1)) (@BoundCore.R_of_eq true 1
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 10000000000 0 1)) (@BoundCore.lt_of_dom s
        (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 10000000000 0 1) rfl)))) (@BoundCore.R_trans true 2 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 10000000000 0 1)) (@BoundCore.R_of_eq true 2
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2)) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 10000000000 0 1)) (@BoundCore.lt_of_dom s
        (@BoundCore.G.mk 0 0 0 2) (@BoundCore.G.mk 0 10000000000 0 1) rfl))))) (@Nat.le_trans (@BoundCore.v s
        (@BoundCore.G.mk 0 11000000000 0 10)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseALoomHost0 0 1)) s.loomBudget
        (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 11000000000 0 10)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseALoomHost0 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 11000000000 0 10)
        (@BoundCore.G.mk 0 gradeIndexPhaseALoomHost0 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 20)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseALoomHost0 0 1)) (@BoundCore.v_B s gradeIndexPhaseALoomHost0)))))
    exp_small := fun t => (h.exp_bound t).trans le
    charge := fun d => ?_
    charge_small := fun t d => (h.charge_bound t d).trans le
  }
  have bonus : Digits (s.mesoWidth) src ((s.B (10^9))+(s.B (10^12))+0+1) (fun t => B.bonus B.offset t d) :=
    (Digits.ite anchor (offset d) zero).congr (by intro t; rw [Bus.bonus]; split <;> rfl)
  exact ((tile d).add bonus (s.B (10^9)) (fun t => h.charge_bound t d)).mono (by exact
      (@Nat.le_trans ((s.B (10 ^ 9) + 2) * (1 + (s.B (10 ^ 9) + s.B (10 ^ 12) + 0 + 1) + 2)) (@BoundCore.v s
      (@BoundCore.G.mk 0 1001000000000 0 10)) s.loomBudget (@BoundCore.R_mul s true (s.B (10 ^ 9) + 2) (1 + (s.B (10 ^ 9) + s.B
      (10 ^ 12) + 0 + 1) + 2) (@BoundCore.G.mk 0 1000000000 0 2) (@BoundCore.G.mk 0 1000000000000 0 5)
      (@BoundCore.R_add s true (s.B (10 ^ 9)) 2 (@BoundCore.G.mk 0 1000000000 0 1) 1 1 (@BoundCore.R_of_eq true (s.B (10 ^ 9))
      (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.v_B s 1000000000)) (@BoundCore.R_trans true 2
      (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.R_of_eq true 2
      (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2)) (@Nat.le_of_lt (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.lt_of_dom s
      (@BoundCore.G.mk 0 0 0 2) (@BoundCore.G.mk 0 1000000000 0 1) rfl)))) (@BoundCore.R_add s true (1 + (s.B (10 ^ 9) + s.B
      (10 ^ 12) + 0 + 1)) 2 (@BoundCore.G.mk 0 1000000000000 0 4) 4 1 (@BoundCore.R_add s true 1 (s.B (10 ^ 9) + s.B
      (10 ^ 12) + 0 + 1) (@BoundCore.G.mk 0 1000000000000 0 1) 1 3 (@BoundCore.R_trans true 1 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000000 0 1)) (@BoundCore.R_of_eq true 1
      (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000000 0 1)) (@BoundCore.lt_of_dom s
      (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 1000000000000 0 1) rfl)))
      (@BoundCore.R_add s true (s.B (10 ^ 9) + s.B (10 ^ 12) + 0) 1 (@BoundCore.G.mk 0 1000000000000 0 2) 2 1
      (@BoundCore.R_add s true (s.B (10 ^ 9) + s.B (10 ^ 12)) 0 (@BoundCore.G.mk 0 1000000000000 0 2) 2 0
      (@BoundCore.R_add s true (s.B (10 ^ 9)) (s.B (10 ^ 12)) (@BoundCore.G.mk 0 1000000000000 0 1) 1 1
      (@BoundCore.R_trans true (s.B (10 ^ 9)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000000000 0 1)) (@BoundCore.R_of_eq true (s.B (10 ^ 9)) (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.v_B s 1000000000)) (@Nat.le_of_lt (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000000 0 1)) (@BoundCore.lt_of_dom s
      (@BoundCore.G.mk 0 1000000000 0 1) (@BoundCore.G.mk 0 1000000000000 0 1) rfl))) (@BoundCore.R_of_eq true (s.B (10 ^ 12))
      (@BoundCore.v s (@BoundCore.G.mk 0 1000000000000 0 1)) (@BoundCore.v_B s 1000000000000))) (@BoundCore.R_trans true 0
      (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000000 0 0))
      (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)) (@BoundCore.le_of_zeros s
      (@BoundCore.G.mk 0 0 0 0) (@BoundCore.G.mk 0 1000000000000 0 0)))) (@BoundCore.R_trans true 1 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000000 0 1)) (@BoundCore.R_of_eq true 1
      (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000000 0 1)) (@BoundCore.lt_of_dom s
      (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 1000000000000 0 1) rfl))))) (@BoundCore.R_trans true 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000000 0 1)) (@BoundCore.R_of_eq true 2
      (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2)) (@Nat.le_of_lt (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000000 0 1)) (@BoundCore.lt_of_dom s
      (@BoundCore.G.mk 0 0 0 2) (@BoundCore.G.mk 0 1000000000000 0 1) rfl))))) (@Nat.le_trans (@BoundCore.v s
      (@BoundCore.G.mk 0 1001000000000 0 10)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseALoomHost0 0 1)) s.loomBudget
      (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 1001000000000 0 10)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseALoomHost0 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1001000000000 0 10)
      (@BoundCore.G.mk 0 gradeIndexPhaseALoomHost0 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 20)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseALoomHost0 0 1)) (@BoundCore.v_B s gradeIndexPhaseALoomHost0)))))

end Small
end Bus

end OAI.NumberTheory.Transcendence.Tensor.Diagonal

end
end

end
