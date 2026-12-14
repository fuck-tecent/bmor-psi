import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.MinMax
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part007DSLLogic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part017MesoSpec
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part026SoupCalculus

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
section

/-!
# Routing boundary flows and a minor sparsity estimate

For the sparsity estimate see the last two sections.

Every connected port map, irrespective of genus, allows routing arbitrary
zero-sum flows on its exposed stubs in *some* boundary order, achieving the
corresponding area exactly. The routing can be taken linear.

We simply merge the cyclic words at vertices along a spanning tree, using
the rotation given by port order, and setting non-tree edges to zero.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

variable {V : Type} {G : Map V}

/-- Bundle two scalar flows. -/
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

/-- A incomplete merger of vertices on `s`. The boundary list `l` still
includes both darts of any internal edges not used for merging. -/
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

/-- Rotate the boundary to start at the edge used to merge. -/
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

/-! ## Contraction lemma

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

/-! ## Simple minor edge bound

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
length after averaging over colors.
-/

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

-- OAI.NumberTheory.Transcendence.Shared.Batcher
section

/-!
# Bitonic sorting

Modified port of parts of OAI/Computability/VPVNP/RAMSort*.lean from
OpenAI's November release under Apache License 2.0 (see LICENSE).
Corresponding files identified by section names
(e.g. section Network is from RAMSortNetwork.lean).
Changes include module mode, namespace, and combining files.
We also include an explicit layer API at the end.
-/

section

namespace OAI.NumberTheory.Transcendence.Batcher

/-!
# Batcher's bitonic sorting network

Lemma 10.1 of *VP and VNP differ over every field* sorts records by phases.
A phase on a block of size `2^(b+1)` compares its two halves at stride
`2^b`, then continues the merge in parallel in the two halves. The phase
begins with an ascending left half and a descending right half.
-/

section Network

/-- A contiguous block of records in the network. -/
abbrev Wires (b : ℕ) (α : Type*) := Fin (2 ^ b) → α

private theorem double_width (b : ℕ) : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by
  rw [Nat.pow_succ, Nat.mul_two]

/-- Read the first half of a block. -/
def lo {b : ℕ} {α : Type*} (x : Wires (b + 1) α) (i : Fin (2 ^ b)) : α :=
  x ⟨i, by rw [double_width]; omega⟩

/-- Read the second half of a block. -/
def hi {b : ℕ} {α : Type*} (x : Wires (b + 1) α) (i : Fin (2 ^ b)) : α :=
  x ⟨i + 2 ^ b, by rw [double_width]; omega⟩

/-- Write the two halves of a block. -/
def join {b : ℕ} {α : Type*} (x y : Wires b α) (i : Fin (2 ^ (b + 1))) : α :=
  if h : (i : ℕ) < 2 ^ b then x ⟨i, h⟩
  else y ⟨i - 2 ^ b, by have := double_width b; have := i.isLt; omega⟩

@[simp] theorem lo_join {b : ℕ} {α : Type*} (x y : Wires b α) :
    lo (join x y) = x := by funext i; simp [lo, join, i.isLt]

@[simp] theorem hi_join {b : ℕ} {α : Type*} (x y : Wires b α) :
    hi (join x y) = y := by funext i; simp [hi, join]

@[simp] theorem join_lo_hi {b : ℕ} {α : Type*} (x : Wires (b + 1) α) :
    join (lo x) (hi x) = x := by
  funext i
  simp only [join, lo, hi]
  split <;> congr 1
  apply Fin.ext
  change i.val - 2 ^ b + 2 ^ b = i.val
  omega

/-- Equality of blocks can be checked separately on each half. -/
theorem eq_of_halves {b : ℕ} {α : Type*} {x y : Wires (b + 1) α}
    (h₀ : lo x = lo y) (h₁ : hi x = hi y) : x = y := by
  rw [← join_lo_hi x, ← join_lo_hi y, h₀, h₁]

variable {α : Type*} [LinearOrder α]

/-- Value written at the smaller index of a comparator. -/
def lower (up : Bool) (x y : α) : α := if up then min x y else max x y

/-- Value written at the larger index of a comparator. -/
def upper (up : Bool) (x y : α) : α := if up then max x y else min x y

/-- One merge phase. The two recursive calls are parallel disjoint blocks. -/
def merge : (b : ℕ) → Bool → Wires b α → Wires b α
  | 0, _, x => x
  | b + 1, up, x =>
    join (merge b up (fun i ↦ lower up (lo x i) (hi x i)))
      (merge b up (fun i ↦ upper up (lo x i) (hi x i)))

/-- Sort a block, with ascending order requested by `true`. -/
def sort : (b : ℕ) → Bool → Wires b α → Wires b α
  | 0, _, x => x
  | b + 1, up, x => merge (b + 1) up (join (sort b true (lo x)) (sort b false (hi x)))

section Map

variable {β : Type*} [LinearOrder β]

omit [LinearOrder α] [LinearOrder β] in
private theorem map_join {b : ℕ} (f : α → β) (x y : Wires b α) :
    f ∘ join x y = join (f ∘ x) (f ∘ y) := by
  funext i
  simp only [Function.comp_apply, join]
  split <;> rfl

/-- Thresholding commutes with every comparator, and hence with a full merge. -/
theorem merge_map (f : α → β) (hf : Monotone f) (b : ℕ) (up : Bool) (x : Wires b α) :
    f ∘ merge b up x = merge b up (f ∘ x) := by
  induction b generalizing up with
  | zero => rfl
  | succ b ih =>
    simp only [merge, map_join, ih]
    congr 1 <;> congr 1 <;> funext i <;>
      cases up <;> simp [lower, upper, lo, hi, hf.map_min, hf.map_max]

/-- A monotone map can be pushed from the output to the input of the network. -/
theorem sort_map (f : α → β) (hf : Monotone f) (b : ℕ) (up : Bool) (x : Wires b α) :
    f ∘ sort b up x = sort b up (f ∘ x) := by
  induction b generalizing up with
  | zero => rfl
  | succ b ih =>
    simp only [sort, merge_map f hf, map_join, ih]
    rfl

end Map

end Network

/-!
# Record multiplicities in the bitonic network

Each comparator outputs its two inputs in one of the two orders. Consequently the
list of records in a whole block is permuted by the network, including repeated records.
-/

section Perm

variable {α : Type*}

/-- In wire order, joining two contiguous blocks concatenates their record lists. -/
theorem ofFn_join {b : ℕ} (x y : Wires b α) :
    List.ofFn (join x y) = List.ofFn x ++ List.ofFn y := by
  apply List.ext_getElem
  · rw [List.length_append, List.length_ofFn, List.length_ofFn, List.length_ofFn,
      Nat.pow_succ, Nat.mul_two]
  intro i hi hj
  rw [List.getElem_append]
  simp [List.getElem_ofFn, join]

private theorem ofFn_halves {b : ℕ} (x : Wires (b + 1) α) :
    List.ofFn (lo x) ++ List.ofFn (hi x) = List.ofFn x := by
  rw [← ofFn_join, join_lo_hi]

variable [LinearOrder α]

/-- A single parallel comparison layer preserves all input records. -/
theorem compare_perm {n : ℕ} (up : Bool) (x y : Fin n → α) :
    (List.ofFn (fun i ↦ lower up (x i) (y i)) ++ List.ofFn (fun i ↦ upper up (x i) (y i))).Perm
      (List.ofFn x ++ List.ofFn y) := by
  apply List.perm_iff_count.mpr
  intro a
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (fun i ↦ x i.succ) (fun i ↦ y i.succ)
    simp only [List.count_append] at ih
    simp only [List.count_append, List.ofFn_succ, List.count_cons]
    let wt (z : α) : ℕ := if z == a then 1 else 0
    have heads : wt (lower up (x 0) (y 0)) + wt (upper up (x 0) (y 0)) = wt (x 0) + wt (y 0) := by
      rcases le_total (x 0) (y 0) with h | h
      · cases up <;> simp [lower, upper, min_eq_left h, max_eq_right h, Nat.add_comm]
      · cases up <;> simp [lower, upper, min_eq_right h, max_eq_left h, Nat.add_comm]
    dsimp [wt] at heads
    omega

/-- A merge phase preserves the multiset of records of the input block. -/
theorem merge_perm (b : ℕ) (up : Bool) (x : Wires b α) :
    (List.ofFn (merge b up x)).Perm (List.ofFn x) := by
  induction b with
  | zero => exact List.Perm.refl _
  | succ b ih =>
    rw [merge, ofFn_join, ← ofFn_halves x]
    exact ((ih _).append (ih _)).trans (compare_perm up (lo x) (hi x))

/-- The full network preserves every record and its multiplicity. -/
theorem sort_perm (b : ℕ) (up : Bool) (x : Wires b α) :
    (List.ofFn (sort b up x)).Perm (List.ofFn x) := by
  induction b generalizing up with
  | zero => exact List.Perm.refl _
  | succ b ih =>
    rw [sort]
    refine (merge_perm _ _ _).trans ?_
    rw [ofFn_join, ← ofFn_halves x]
    exact (ih true _).append (ih false _)

end Perm

/-!
# Boolean bitonic sequences

A cyclic block of consecutive ones describes the thresholded input to a
bitonic merge. Comparing opposite positions splits the block into two
shorter blocks, independently of its starting position.
-/

section Pulse

/-- A periodic sequence whose first `ones` positions after shifting are true. -/
def pulse (width shift ones i : ℕ) : Bool := decide ((i + shift) % width < ones)

private theorem opposite_residues (x : ℕ) {n : ℕ} (hn : 0 < n) :
    (x % (2 * n) = x % n ∧ (x + n) % (2 * n) = x % n + n) ∨
    (x % (2 * n) = x % n + n ∧ (x + n) % (2 * n) = x % n) := by
  let r := x % (2 * n)
  have hr : r < 2 * n := Nat.mod_lt _ (by omega)
  have hsmall : r % n = x % n := Nat.mod_mod_of_dvd _ ⟨2, Nat.mul_comm ..⟩
  have hopp : (r + n) % (2 * n) = (x + n) % (2 * n) := Nat.mod_add_mod ..
  change (r = _ ∧ _) ∨ (r = _ ∧ _)
  rw [← hsmall, ← hopp]
  by_cases h : r < n
  · left
    rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show r + n < 2 * n by omega)]
    exact ⟨rfl, rfl⟩
  · right
    have h₁ : r % n = r - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h₂ : (r + n) % (2 * n) = r - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [h₁, h₂]
    omega

/-- The smaller Boolean output at each opposite pair is a pulse with the
excess over half the original width. -/
theorem pulse_and {n : ℕ} (hn : 0 < n) (shift ones i : ℕ) :
    (pulse (2 * n) shift ones i && pulse (2 * n) shift ones (i + n)) =
      pulse n shift (ones - n) i := by
  simp only [pulse, ← Bool.decide_and, decide_eq_decide]
  rw [show i + n + shift = i + shift + n by omega]
  rcases opposite_residues (i + shift) hn with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rw [h₁, h₂] <;> omega

/-- The larger Boolean output at each opposite pair is a pulse capped at
half the original width. -/
theorem pulse_or {n : ℕ} (hn : 0 < n) (shift ones i : ℕ) :
    (pulse (2 * n) shift ones i || pulse (2 * n) shift ones (i + n)) =
      pulse n shift (min ones n) i := by
  simp only [pulse, ← Bool.decide_or, decide_eq_decide]
  rw [show i + n + shift = i + shift + n by omega]
  have hlt := Nat.mod_lt (i + shift) hn
  rcases opposite_residues (i + shift) hn with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rw [h₁, h₂] <;> omega

/-- A rising segment at cut `a` followed by a falling segment at cut `b`
forms one cyclic pulse of length `n - a + b`. -/
theorem pulse_of_segments {n a b i : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hi : i < 2 * n) :
    pulse (2 * n) (2 * n - a) (n - a + b) i =
      if i < n then decide (a ≤ i) else decide (i - n < b) := by
  unfold pulse
  by_cases h : i < a
  · rw [ite_eq_left (show i < n by omega), Nat.mod_eq_of_lt (by omega), decide_eq_decide]
    omega
  · have hm : (i + (2 * n - a)) % (2 * n) = i - a := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hm]
    split <;> rw [decide_eq_decide] <;> omega

end Pulse

/-!
# Correctness of the bitonic record sort

At any threshold a bitonic block has one cyclic interval of ones. Opposite
comparisons produce a smaller and a larger pulse. Recursing sorts these into
the two halves of the correct output, whose one counts are determined by
truncating the old one count at half the block size. Thresholding then lifts
the Boolean result to any linearly ordered record type.
-/

section Correct

private theorem width_succ (b : ℕ) : 2 ^ (b + 1) = 2 * 2 ^ b := by
  rw [Nat.pow_succ, Nat.mul_comm]

private def pulseBlock (b s k : ℕ) : Wires b Bool := fun i ↦ pulse (2 ^ b) s k i

/-- The Boolean block with `k` ones in the specified order. -/
def orderedBits (b : ℕ) (up : Bool) (k : ℕ) : Wires b Bool :=
  fun i ↦ if up then decide (2 ^ b - k ≤ i.val) else decide (i.val < k)

private theorem min_bool (x y : Bool) : min x y = (x && y) := by cases x <;> cases y <;> rfl
private theorem max_bool (x y : Bool) : max x y = (x || y) := by cases x <;> cases y <;> rfl

private theorem splitMin (b s k : ℕ) :
    (fun i ↦ min (lo (pulseBlock (b+1) s k) i) (hi (pulseBlock (b+1) s k) i)) =
      pulseBlock b s (k - 2 ^ b) := by
  funext i
  change min (pulse (2 ^ (b+1)) s k i.val) (pulse (2 ^ (b+1)) s k (i.val + 2^b)) = _
  rw [min_bool, width_succ, pulse_and (Nat.pow_pos (by decide))]
  rfl

private theorem splitMax (b s k : ℕ) :
    (fun i ↦ max (lo (pulseBlock (b+1) s k) i) (hi (pulseBlock (b+1) s k) i)) =
      pulseBlock b s (min k (2 ^ b)) := by
  funext i
  change max (pulse (2 ^ (b+1)) s k i.val) (pulse (2 ^ (b+1)) s k (i.val + 2^b)) = _
  rw [max_bool, width_succ, pulse_or (Nat.pow_pos (by decide))]
  rfl

private theorem merge_pulse (b : ℕ) (up : Bool) (s k : ℕ) (hk : k ≤ 2 ^ b) :
    merge b up (pulseBlock b s k) = orderedBits b up k := by
  induction b generalizing k up with
  | zero =>
    funext i
    have hi : i.val = 0 := by have := i.isLt; simp at this; omega
    cases up <;> simp [merge, orderedBits, pulseBlock, pulse] <;> omega
  | succ b ih =>
    have hwidth := width_succ b
    have hsmall : k - 2 ^ b ≤ 2 ^ b := by omega
    have hlarge : min k (2 ^ b) ≤ 2 ^ b := min_le_right ..
    cases up <;> simp only [merge, lower, upper, Bool.false_eq_true, ite_false, ite_true,
      splitMin, splitMax, ih _ _ hsmall, ih _ _ hlarge]
    all_goals
      apply eq_of_halves <;> simp only [lo_join, hi_join]
      all_goals
        funext i
        have := i.isLt
        simp only [orderedBits, lo, hi, Bool.false_eq_true, ite_false, ite_true, decide_eq_decide]
        omega

private theorem bits_join_pulse (b k t : ℕ) (hk : k ≤ 2 ^ b) (ht : t ≤ 2 ^ b) :
    join (orderedBits b true k) (orderedBits b false t) =
      pulseBlock (b+1) (2 * 2 ^ b - (2 ^ b - k)) (k + t) := by
  funext i
  have hi := i.isLt
  have hw := width_succ b
  have hseg := pulse_of_segments (n := 2 ^ b) (a := 2 ^ b - k) (b := t)
    (Nat.sub_le ..) ht (i := i.val) (by omega)
  have hc : 2 ^ b - (2 ^ b - k) = k := by omega
  rw [hc] at hseg
  simp only [pulseBlock, hw, hseg, join, orderedBits, ite_true, Bool.false_eq_true, ite_false]
  split <;> rfl

/-- The network sorts every Boolean block into a single run of zeros and a
single run of ones in the requested order. -/
theorem sort_bits (b : ℕ) (up : Bool) (x : Wires b Bool) :
    ∃ k ≤ 2 ^ b, sort b up x = orderedBits b up k := by
  induction b generalizing up with
  | zero =>
    refine ⟨if x 0 then 1 else 0, ?_, ?_⟩
    · split <;> decide
    · funext i
      have hi : i = 0 := Fin.ext (by have := i.isLt; simp at this; omega)
      rw [hi]
      cases h : x 0 <;> cases up <;> simp [sort, orderedBits, h]
  | succ b ih =>
    obtain ⟨k, hk, h₀⟩ := ih true (lo x)
    obtain ⟨t, ht, h₁⟩ := ih false (hi x)
    have hkt : k + t ≤ 2 ^ (b + 1) := by have := width_succ b; omega
    refine ⟨k + t, hkt, ?_⟩
    rw [sort, h₀, h₁, bits_join_pulse b k t hk ht, merge_pulse _ _ _ _ hkt]

private theorem cut_mono {α : Type*} [LinearOrder α] (a : α) :
    Monotone (fun x ↦ decide (a ≤ x)) := by
  intro x y h
  exact Bool.le_iff_imp.mpr (by simpa using fun hax : a ≤ x ↦ hax.trans h)

/-- Batcher's ascending network sorts the entire block. -/
theorem sort_monotone {α : Type*} [LinearOrder α] (b : ℕ) (x : Wires b α) :
    Monotone (sort b true x) := by
  intro i j hij
  let cut := fun a : α ↦ decide (sort b true x i ≤ a)
  have hmap := sort_map cut (cut_mono _) b true x
  obtain ⟨k, _, hbits⟩ := sort_bits b true (cut ∘ x)
  rw [hbits] at hmap
  have hi := congrFun hmap i
  have hj := congrFun hmap j
  simp [cut, orderedBits] at hi hj
  exact hj.mpr (hi.trans (Nat.add_le_add_right hij k))

/-- Odd-numbered intermediate blocks are sorted in descending order. -/
theorem sort_antitone {α : Type*} [LinearOrder α] (b : ℕ) (x : Wires b α) :
    Antitone (sort b false x) := by
  intro i j hij
  let cut := fun a : α ↦ decide (sort b false x j ≤ a)
  have hmap := sort_map cut (cut_mono _) b false x
  obtain ⟨k, _, hbits⟩ := sort_bits b false (cut ∘ x)
  rw [hbits] at hmap
  have hi := congrFun hmap i
  have hj := congrFun hmap j
  simp [cut, orderedBits] at hi hj
  exact hi.mpr (lt_of_le_of_lt hij hj)

end Correct

/-!
# Routing comparator layers between sites

In Lemma 10.1 of *VP and VNP differ over every field*, every site holds a block of
`2^h = 4H` consecutive positions. A comparator at stride `2^j` pairs positions whose
indices differ in bit `j`. When `j < h` this changes only the offset inside the block.
Otherwise every record in the block goes to the same other site with its offset preserved.
-/

section Routing

/-- The comparator partner of an array index in a layer with stride `2^j`. -/
def partner (j x : ℕ) : ℕ := x ^^^ 2 ^ j

@[simp] theorem partner_partner (j x : ℕ) : partner j (partner j x) = x :=
  Nat.xor_xor_cancel_right x (2 ^ j)

theorem partner_ne (j x : ℕ) : partner j x ≠ x := by
  intro heq
  have h := congrArg (fun y ↦ x ^^^ y) heq
  simp [partner] at h

/-- A comparator partner is a valid position in the same power-of-two array. -/
theorem partner_lt {b j x : ℕ} (hx : x < 2 ^ b) (hj : j < b) : partner j x < 2 ^ b :=
  Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) hj)

private theorem partner_split (j site h : ℕ) {off : ℕ} (ho : off < 2 ^ h) :
    partner j (site * 2 ^ h + off) =
      (site ^^^ 2 ^ j / 2 ^ h) * 2 ^ h + (off ^^^ 2 ^ j % 2 ^ h) := by
  have hdiv : (site * 2 ^ h + off) / 2 ^ h = site := by
    rw [Nat.mul_comm site, Nat.mul_add_div (Nat.two_pow_pos h), Nat.div_eq_of_lt ho,
      Nat.add_zero]
  rw [← Nat.div_add_mod' (partner j (site * 2 ^ h + off)) (2 ^ h)]
  simp only [partner, Nat.xor_div_two_pow, Nat.xor_mod_two_pow, hdiv, Nat.mul_add_mod_of_lt ho]

/-- The low bit belongs to the offset, so every comparator is internal to its site. -/
theorem partner_local (site : ℕ) {h j off : ℕ} (ho : off < 2 ^ h) (hj : j < h) :
    partner j (site * 2 ^ h + off) = site * 2 ^ h + partner j off := by
  have hstride : 2 ^ j < 2 ^ h := Nat.pow_lt_pow_right (by decide) hj
  rw [partner_split j site h ho]
  simp [Nat.div_eq_of_lt hstride, Nat.mod_eq_of_lt hstride, partner]

/-- A high bit changes the site and leaves every within-site offset unchanged. -/
theorem partner_cross (site : ℕ) {h j off : ℕ} (ho : off < 2 ^ h) (hj : h ≤ j) :
    partner j (site * 2 ^ h + off) = partner (j - h) site * 2 ^ h + off := by
  have hm : (2 ^ j : ℕ) % 2 ^ h = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hj)
  rw [partner_split j site h ho]
  simp [Nat.pow_div hj (by decide : 0 < (2 : ℕ)), hm, partner]

/-- The partner of a lower-half index lies at the same offset in the upper half. -/
theorem partner_lo {j i : ℕ} (hi : i < 2 ^ j) : partner j i = i + 2 ^ j := by
  simpa [partner, Nat.add_comm] using (partner_cross 0 hi (le_refl j))

/-- The reverse comparison sends the upper-half index back to its lower-half mate. -/
theorem partner_hi {j i : ℕ} (hi : i < 2 ^ j) : partner j (i + 2 ^ j) = i := by
  rw [← partner_lo hi, partner_partner]

end Routing

/-!
# Addressed layers of the bitonic sorting network

Lemma 10.1 uses one XOR mask at every site of a layer. The layer definitions
below act on records indexed by natural numbers. Their restrictions to aligned
finite blocks agree with the recursive bitonic network. In particular the
result at each index of a finite array is independent of all records outside it.
-/

section Layers

variable {α : Type*}

/-- Read an aligned block of `2^k` records from the global array. -/
def block (k site : ℕ) (x : ℕ → α) : Wires k α := fun i ↦ x (site * 2 ^ k + i)

private theorem leftBase (k site : ℕ) : (2 * site) * 2 ^ k = site * 2 ^ (k + 1) := by
  rw [Nat.pow_succ]
  ac_rfl

private theorem rightBase (k site : ℕ) :
    (2 * site + 1) * 2 ^ k = site * 2 ^ (k + 1) + 2 ^ k := by
  rw [Nat.add_mul, Nat.one_mul, leftBase]

@[simp] theorem lo_block (k site : ℕ) (x : ℕ → α) :
    lo (block (k + 1) site x) = block k (2 * site) x := by
  funext i
  simp [lo, block, leftBase]

@[simp] theorem hi_block (k site : ℕ) (x : ℕ → α) :
    hi (block (k + 1) site x) = block k (2 * site + 1) x := by
  funext i
  simp only [hi, block, rightBase]
  congr 1
  omega

variable [LinearOrder α]

/-- A layer with stride `2^j`. The direction function is shared by the
positions of each block being merged. -/
def comparatorLayer (j : ℕ) (direction : ℕ → Bool) (x : ℕ → α) (i : ℕ) : α :=
  let p := partner j i
  if i < p then lower (direction i) (x i) (x p) else upper (direction i) (x p) (x i)

/-- Strides in a phase are applied from `2^(k-1)` down to one. -/
def runStrides : ℕ → (ℕ → Bool) → (ℕ → α) → (ℕ → α)
  | 0, _, x => x
  | k + 1, direction, x => runStrides k direction (comparatorLayer k direction x)

private theorem stride_left (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α)
    (up : Bool) (hd : ∀ i < 2 ^ (k + 1), direction (site * 2 ^ (k + 1) + i) = up) :
    block k (2 * site) (comparatorLayer k direction x) =
      fun i ↦ lower up (lo (block (k + 1) site x) i) (hi (block (k + 1) site x) i) := by
  funext i
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
  have hpos : i.val < 2 ^ (k + 1) := by rw [hpow]; omega
  simp only [block, lo, hi, leftBase, comparatorLayer]
  rw [partner_local site hpos (Nat.lt_succ_self k), partner_lo i.isLt, hd i hpos]
  rw [ite_eq_left (by have := Nat.two_pow_pos k; omega)]

private theorem stride_right (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α)
    (up : Bool) (hd : ∀ i < 2 ^ (k + 1), direction (site * 2 ^ (k + 1) + i) = up) :
    block k (2 * site + 1) (comparatorLayer k direction x) =
      fun i ↦ upper up (lo (block (k + 1) site x) i) (hi (block (k + 1) site x) i) := by
  funext i
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
  have hpos : i.val + 2 ^ k < 2 ^ (k + 1) := by rw [hpow]; omega
  simp only [block, lo, hi, rightBase, comparatorLayer]
  rw [show site * 2 ^ (k + 1) + 2 ^ k + i.val = site * 2 ^ (k + 1) + (i.val + 2 ^ k) by omega,
    partner_local site hpos (Nat.lt_succ_self k), partner_hi i.isLt, hd _ hpos,
    ite_eq_right (by omega)]

/-- A phase of addressed layers acts on every aligned block exactly as
`merge`, when that block has the indicated common direction. -/
theorem block_runStrides (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α) (up : Bool)
    (hd : ∀ i < 2 ^ k, direction (site * 2 ^ k + i) = up) :
    block k site (runStrides k direction x) = merge k up (block k site x) := by
  induction k generalizing site x with
  | zero => rfl
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    apply eq_of_halves
    · simp only [runStrides, lo_block, merge, lo_join]
      rw [ih, stride_left k site direction x up hd]
      · simp only [lo_block]
      intro i hi
      rw [leftBase]
      apply hd
      omega
    · simp only [runStrides, hi_block, merge, hi_join]
      rw [ih, stride_right k site direction x up hd]
      · simp only [hi_block]
      intro i hi
      rw [rightBase, Nat.add_assoc]
      apply hd
      omega

/-- Even-numbered blocks in phase `a` are ascending. -/
def phaseDirection (a i : ℕ) : Bool := decide ((i / 2 ^ a) % 2 = 0)

@[simp] theorem phaseDirection_block (a site : ℕ) {i : ℕ} (hi : i < 2 ^ a) :
    phaseDirection a (site * 2 ^ a + i) = decide (site % 2 = 0) := by
  simp [phaseDirection, Nat.mul_comm site, Nat.mul_add_div (Nat.two_pow_pos a), Nat.div_eq_of_lt hi]

/-- Execute phases one through `a`, choosing the comparator directions
from the global block numbers. -/
def runPhases : ℕ → (ℕ → α) → (ℕ → α)
  | 0, x => x
  | a + 1, x => runStrides (a + 1) (phaseDirection (a + 1)) (runPhases a x)

/-- Every phase produces a recursively sorted block, ascending for even
block numbers and descending for odd ones. -/
theorem block_runPhases (a site : ℕ) (x : ℕ → α) :
    block a site (runPhases a x) = sort a (decide (site % 2 = 0)) (block a site x) := by
  induction a generalizing site with
  | zero => rfl
  | succ a ih =>
    rw [runPhases, block_runStrides _ _ _ _ _ (fun _ h ↦ phaseDirection_block _ _ h), sort]
    congr 1
    apply eq_of_halves <;> simp [ih]

end Layers

/-! ## Explicit-layer API -/

theorem phaseDirection_eq (a i : ℕ) : phaseDirection a i = !(i.testBit a) := by
  simp [phaseDirection, Nat.testBit_eq_decide_div_mod_eq, ← decide_not]

theorem lt_partner_iff (j i : ℕ) : i < partner j i ↔ i.testBit j = false := by
  have h : (partner j i).testBit j = !(i.testBit j) := by
    simp [partner]
  have h' (k : ℕ) (hk : j < k) : i.testBit k = (partner j i).testBit k := by
    simp [partner, hk.ne]
  constructor
  · intro hi
    by_contra! hj
    simp at hj
    exact hi.asymm (Nat.lt_of_testBit j (by simp [h, hj]) hj (fun k hk => (h' k hk).symm))
  · intro hj
    exact Nat.lt_of_testBit j hj (by simp [h, hj]) h'

variable {α : Type*} [LinearOrder α]

theorem comparatorLayer_eq (j a : ℕ) (x : ℕ → α) (i : ℕ) :
    comparatorLayer j (phaseDirection a) x i =
      if i.testBit j = i.testBit a then min (x i) (x (partner j i))
      else max (x i) (x (partner j i)) := by
  unfold comparatorLayer
  simp only [phaseDirection_eq, lt_partner_iff, lower, upper]
  cases i.testBit j <;> cases i.testBit a <;> simp [min_comm, max_comm]

structure Layer (b : ℕ) where
  j : Fin b
  a : ℕ

variable {b : ℕ}

def xorBit (j : Fin b) (i : Fin (2 ^ b)) : Fin (2 ^ b) :=
  ⟨partner j i, partner_lt i.isLt j.isLt⟩

def Layer.minSel (l : Layer b) (i : ℕ) : Bool :=
  (i.testBit l.j == i.testBit l.a)

def advance (x : Wires b α) (l : Layer b) : Wires b α :=
  fun i =>
    let a := x i
    let b := x (xorBit l.j i)
    if l.minSel i then min a b else max a b

def firstBlock (b : ℕ) {σ : Type*} (x : ℕ → σ) : Wires b σ := fun i => x i

theorem advance_firstBlock (l : Layer b) (x : ℕ → α) :
    advance (firstBlock b x) l =
      firstBlock b (comparatorLayer l.j (phaseDirection l.a) x) := by
  funext i
  simp [advance, firstBlock, Layer.minSel, comparatorLayer_eq, xorBit]

def strides (b a : ℕ) : (k : ℕ) → k ≤ b → List (Layer b)
  | 0, _ => []
  | k+1, h => ⟨⟨k,h⟩,a⟩ :: strides b a k (by omega)

@[simp] theorem length_strides (a k : ℕ) (h : k ≤ b) :
    (strides b a k h).length = k := by
  induction k <;> simp [strides, *]

theorem strides_fold (a k : ℕ) (h : k ≤ b) (x : ℕ → α) :
    (strides b a k h).foldl advance (firstBlock b x) =
      firstBlock b (runStrides k (phaseDirection a) x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [strides, List.foldl_cons, advance_firstBlock, ih]
    rfl

def phases (b : ℕ) : (a : ℕ) → a ≤ b → List (Layer b)
  | 0, _ => []
  | a+1, h => phases b a (by omega) ++ strides b (a+1) (a+1) h

theorem length_phases (a : ℕ) (h : a ≤ b) :
    (phases b a h).length ≤ a ^ 2 := by
  induction a with
  | zero => simp [phases]
  | succ a ih =>
    rw [phases,List.length_append,length_strides]
    apply (Nat.add_le_add_right (ih (by omega)) _).trans
    rw [pow_two,pow_two,Nat.add_mul,Nat.one_mul,Nat.mul_add]
    omega

theorem phases_fold (a : ℕ) (h : a ≤ b) (x : ℕ → α) :
    (phases b a h).foldl advance (firstBlock b x) = firstBlock b (runPhases a x) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [phases, List.foldl_append, ih, strides_fold]
    rfl

def layers (b : ℕ) : List (Layer b) := phases b b le_rfl

theorem length_layers (b : ℕ) : (layers b).length ≤ b ^ 2 := length_phases _ _

theorem layers_fold (x : Wires b α) :
    (layers b).foldl advance x = sort b true x := by
  let y (i : ℕ) := if h : i < 2 ^ b then x ⟨i,h⟩ else x 0
  have hx : x = firstBlock b y := by funext i; simp [firstBlock,y,i.isLt]
  rw [hx, layers, phases_fold]
  have hb (z : ℕ → α) : block b 0 z = firstBlock b z := by
    funext i; simp [block,firstBlock]
  simpa [hb] using block_runPhases b 0 y

def logbook (x : Wires b α) (i : Fin ((layers b).length + 1)) : Wires b α :=
  ((layers b).take i).foldl advance x

@[simp] theorem logbook_first (x : Wires b α) : logbook x 0 = x := by simp [logbook]

@[simp] theorem logbook_last (x : Wires b α) :
    logbook x (Fin.last _) = sort b true x := by simp [logbook, layers_fold]

theorem logbook_succ (x : Wires b α) (i : Fin (layers b).length) :
    logbook x i.succ = advance (logbook x i.castSucc) ((layers b).get i) := by
  simp only [logbook, Fin.val_succ, Fin.val_castSucc,
    List.take_succ_eq_append_getElem i.isLt, List.foldl_append]
  rfl

theorem eq_logbook_iff (x : Wires b α) (w : Fin ((layers b).length + 1) → Wires b α) :
    w = logbook x ↔ w 0 = x ∧
      ∀ i : Fin (layers b).length, w i.succ = advance (w i.castSucc) ((layers b).get i) := by
  constructor
  · rintro rfl
    exact ⟨logbook_first x, logbook_succ x⟩
  · rintro ⟨h₀,h⟩
    funext j
    induction j using Fin.induction with
    | zero => simp [h₀]
    | succ i ih => rw [h,logbook_succ,ih]

end OAI.NumberTheory.Transcendence.Batcher

end
end

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostNetwork
section

/-!
# Distributed verification of traces

We are constructing the diagonalizing host. The state guessed at each
processor will include blocks of records; the global specifications
include sorting and scanning copies of the distributed records. We need
the host tensors to check these specs from data in their immediate
neighborhoods, at bounded costs, and with unique trace witnesses.

Here we formalize this for **networks**. Each layer is given by
an update rule on each entry which can peek at the partner (index
toggling one bit). Records are distributed in blocks at processors
of the hypercube, so layer correctness is checkable locally.

Our networks:

* distributed Batcher sorting from the VP vs VNP release;
* cyclic shift to access predecessor (so we can verify a recurrence
  in a scan of the array).

Thus the traces and their verification can be very simple: logarithmic
or squared-logarithmic layers and direct checks of each update.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

open Codec Batcher
variable {s : Scale} {α : Type} {b h : ℕ}

/-! ## Layout -/

abbrev Pos (b : ℕ) := Fin (2 ^ b)

abbrev Block (h : ℕ) (α : Type) := Pos h → α

abbrev blockCodec (h : ℕ) (c : Codec α) : Codec (Block h α) :=
  pi fun _ => c

theorem testBit_hi (i : Pos b) {j : ℕ} (hj : b ≤ j) : i.val.testBit j = false :=
  Nat.testBit_lt_two_pow (i.isLt.trans_le <| Nat.pow_le_pow_right (by decide) hj)

theorem pos_ext {i i' : Pos b} (e : ∀ j, j < b → i.val.testBit j = i'.val.testBit j) : i = i' :=
  Fin.ext (Nat.eq_of_testBit_eq (fun j => (lt_or_ge j b).elim (e j)
    fun hj => by rw [testBit_hi i hj, testBit_hi i' hj]))

def bitEquiv (b : ℕ) : Pos b ≃ (Fin b → Bool) :=
  Equiv.ofBijective (fun i j => i.val.testBit j.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => pos_ext (fun j hj => congrFun e ⟨j, hj⟩), by simp [Pos]⟩)

def site (s : Scale) : s.pid ≃ Pos s.L := (bitEquiv _).symm

theorem site_testBit (p : s.pid) (j : ℕ) (hj : j < s.L) :
    (site s p).val.testBit j = p ⟨j, hj⟩ :=
  congrFun ((site s).symm_apply_apply p) ⟨j, hj⟩

theorem xorBit_bit (j : Fin b) (i : Pos b) (t : ℕ) :
    (xorBit j i).val.testBit t = (i.val.testBit t ^^ decide (j.val = t)) := by
  simp [xorBit, partner, Nat.testBit_two_pow]

theorem site_neighbor (p : s.pid) (j : Fin s.L) :
    site s (s.neighbor p j) = xorBit j (site s p) := by
  apply pos_ext
  intro t ht
  rw [xorBit_bit, site_testBit _ _ ht, site_testBit _ _ ht]
  rcases j with ⟨j, hj⟩
  by_cases h : j = t
  · subst j; simp [Scale.neighbor]
  · simp [Scale.neighbor, Ne.symm h, h]

def slot (s : Scale) (h : ℕ) : (s.pid × Pos h) ≃ Pos (s.L+h) :=
  (((site s).prodCongr (.refl _)).trans finProdFinEquiv).trans (finCongr (pow_add ..).symm)

theorem slot_val (p : s.pid) (i : Pos h) :
    (slot s h (p, i)).val = (site s p).val * 2^h + i.val := by
  rw [mul_comm, add_comm _ i.val]
  rfl

def flatten (s : Scale) (h : ℕ) : (s.pid → Block h α) ≃ Block (s.L+h) α :=
  (Equiv.curry ..).symm.trans ((slot s h).arrowCongr (.refl _))

theorem flatten_slot (x : s.pid → Block h α) (p : s.pid) (i : Pos h) :
    flatten s h x (slot s h (p, i)) = x p i :=
  congrFun (congrFun ((flatten s h).symm_apply_apply x) p) i

variable {σ : Type} {w k : ℕ} {S : Signals σ}

theorem bit_slot {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p) (i : Pos h) (j : ℕ) :
    Bit w S k (fun x => (slot s h (p x, i)).val.testBit j) := by
  simp only [slot_val, mul_comm _ (2^h), Nat.testBit_two_pow_mul_add _ i.isLt]
  by_cases hj : j < h
  · simp only [ite_eq_left hj]; exact Bit.const _
  · simp only [ite_eq_right hj]
    by_cases hj' : j-h < s.L
    · simp only [site_testBit _ _ hj']
      exact hp _
    · simp only [testBit_hi _ (le_of_not_gt hj')]
      exact Bit.const _

abbrev Dir (s : Scale) := Option (Fin s.L)

/-- Direction `none` looks at own processor. -/
def look (p : s.pid) : Dir s → s.pid := fun d => Option.elim d p (s.neighbor p)

theorem look_none (p : s.pid) : look p none = p := rfl

abbrev star (x : s.pid → α) (p : s.pid) : Dir s → α := x ∘ look p

def partnerIndex (s : Scale) (h : ℕ) (j : Fin (s.L+h)) (i : Pos h) : Dir s × Pos h :=
  if hj : j.val < h then (none, xorBit ⟨_, hj⟩ i)
  else (some ⟨j.val-h, by omega⟩, i)

theorem xorBit_slot (p : s.pid) (i : Pos h) (j : Fin (s.L+h)) :
    xorBit j (slot s h (p, i)) =
      slot s h (look p (partnerIndex s h j i).1, (partnerIndex s h j i).2) := by
  apply Fin.ext
  change partner _ _ = _
  rw [slot_val, slot_val]
  unfold partnerIndex
  split
  · rename_i hj
    exact partner_local _ i.isLt hj
  · rename_i hj
    simp only [look, Option.elim_some, site_neighbor]
    exact partner_cross _ i.isLt (le_of_not_gt hj)

theorem test_all_fin {n : ℕ} {R : Fin n → σ → Prop} (h : ∀ i, Test w S k (R i)) :
    Test w S (n*(k+1)) (fun x => ∀ i, R i x) := by
  simpa only [Nat.card_fin] using Test.all h

theorem fast_pi_fin {c : Codec α} (n : ℕ) (h : c.Fast w k) :
    (pi (fun _ : Fin n => c)).Fast w (n * (k+1)) := by
  simpa only [Nat.card_fin] using Fast.pi (fun _ : Fin n => h)

/-! ## Networks -/

structure Net (b : ℕ) (α : Type) where
  depth : ℕ
  dir : Fin depth → Fin b
  upd : Fin depth → Pos b → α → α → α
  run : Block b α → Fin (depth+1) → Block b α
  zero (x) : run x 0 = x
  succ (x) (t : Fin depth) (i : Pos b) :
    run x t.succ i = upd t i (run x t.castSucc i) (run x t.castSucc (xorBit (dir t) i))

namespace Net

def output (N : Net b α) (x : Block b α) : Block b α :=
  N.run x (Fin.last _)

variable (N : Net (s.L+h) α)

abbrev Trace := Fin (N.depth+1) → Block h α

abbrev traceCodec (c : Codec α) : Codec N.Trace :=
  pi (fun _ => blockCodec h c)

/-- The mathematically correct trace. -/
def trace (x : s.pid → Block h α) (p : s.pid) : N.Trace :=
  fun t i => N.run (flatten s h x) t (slot s h (p, i))

/-- Owner `p` starts with block `x`. `v` is a neighborhood of traces. -/
def Check (p : s.pid) (x : Block h α) (v : Dir s → N.Trace) : Prop :=
  (∀ i, v none 0 i = x i) ∧
    ∀ (t : Fin N.depth) (i : Pos h),
      let a := partnerIndex s h (N.dir t) i
      v none t.succ i =
        N.upd t (slot s h (p, i)) (v none t.castSucc i) (v a.1 t.castSucc a.2)

theorem trace_check (x : s.pid → Block h α) (p : s.pid) :
    N.Check p (x p) (star (N.trace x) p) := by
  constructor
  · intro i
    change N.run _ 0 (slot s h (p, i)) = _
    rw [N.zero, flatten_slot]
  · intro t i
    dsimp only [star, Function.comp_apply, look_none, trace]
    rw [N.succ, xorBit_slot]

theorem check_iff (x : s.pid → Block h α) (v : s.pid → N.Trace) :
    (∀ p, N.Check p (x p) (star v p)) ↔ v = N.trace x := by
  refine ⟨fun hv => ?_, by rintro rfl; exact N.trace_check _⟩
  funext p t i
  induction t using Fin.induction generalizing p i with
  | zero =>
      exact ((hv p).1 i).trans ((N.trace_check x p).1 i).symm
  | succ t ih =>
      refine ((hv p).2 t i).trans (Eq.trans ?_ ((N.trace_check x p).2 t i).symm)
      exact congrArg₂ _ (ih _ _) (ih _ _)

def last (v : N.Trace) : Block h α := v (Fin.last _)

theorem last_trace (x : s.pid → Block h α) (p : s.pid) (i : Pos h) :
    N.last (N.trace x p) i = N.output (flatten s h x) (slot s h (p, i)) := rfl

/-! ### Verification costs

With accessor costs bounded by `k` and update result bit costs bounded by `j`
(under these costs), the following suffices to check correctness.
-/

def testCost (c : Codec α) (k j : ℕ) :=
  2^h * (c.len * (k+k+2) + 1) + N.depth * (2^h * (c.len * (k+j+2)+1) + 1) + 1

variable {c : Codec α}

theorem fast_trace (hc : c.Fast w k) :
    (N.traceCodec c).Fast w ((N.depth+1) * (2^h * (k+1) + 1)) :=
  fast_pi_fin _ (fast_pi_fin _ hc)

/-- Cheap update rule (at processor `p`). -/
def Quick (c : Codec α) (w : ℕ) (S : Signals σ) (p : σ → s.pid) (k j : ℕ) : Prop :=
  ∀ t i (f g : σ → α), c.Easy w S k f → c.Easy w S k g →
    c.Easy w S j (fun x => N.upd t (slot s h (p x, i)) (f x) (g x))

theorem test {p : σ → s.pid} {x : σ → Block h α} {v : σ → Dir s → N.Trace} {j : ℕ}
    (hu : N.Quick c w S p k j)
    (hx : (blockCodec h c).Easy w S k x)
    (hv : ∀ d, (N.traceCodec c).Easy w S k (fun a => v a d)) :
    Test w S (N.testCost c k j) (fun a => N.Check (p a) (x a) (v a)) := by
  have he (d t i) : c.Easy w S k (fun a => v a d t i) := ((hv d).apply t).apply i
  exact (test_all_fin fun i => (he none 0 i).eq (hx.apply i)).and (test_all_fin fun t =>
    test_all_fin fun i => (he _ _ _).eq (hu t i _ _ (he _ _ _) (he _ _ _)))

end Net

/-! ## Sorting -/

def sorter (b : ℕ) (α : Type) [LinearOrder α] : Net b α where
  depth := (layers b).length
  dir t := ((layers b).get t).j
  upd t i x y := if ((layers b).get t).minSel i then min x y else max x y
  run := logbook
  zero := logbook_first
  succ x t i := congrFun (logbook_succ x t) i

section
variable [LinearOrder α]

private theorem sorter_output (x : Block b α) :
    (sorter b α).output x = sort b true x :=
  logbook_last x

theorem sorter_depth (b : ℕ) (α : Type) [LinearOrder α] :
    (sorter b α).depth ≤ b ^ 2 :=
  length_layers _

theorem sorter_monotone (x : Block b α) : Monotone ((sorter b α).output x) := by
  rw [sorter_output]
  exact sort_monotone ..

theorem sorter_sum {A : Type*} [AddCommMonoid A] (x : Block b α) (f : α → A) :
    ∑ i, f ((sorter b α).output x i) = ∑ i, f (x i) := by
  rw [sorter_output]
  simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using ((sort_perm b true x).map f).sum_eq

theorem sorter_eq_iff (x : Block b α) : (sorter b α).output x = x ↔ Monotone x := by
  refine ⟨fun h => h ▸ sorter_monotone x, fun hx => ?_⟩
  rw [sorter_output]
  exact List.ofFn_injective ((sort_perm b true x).eq_of_pairwise' (r := (· ≤ ·))
    (List.pairwise_ofFn.mpr (fun _ _ h => sort_monotone _ _ h.le))
    (List.pairwise_ofFn.mpr (fun _ _ h => hx h.le)))

theorem sorter_quick {p : σ → s.pid} {c : Codec α} {j : ℕ}
    (hp : s.pidCodec.Easy w S k p)
    (hle : ∀ (x y : σ → α), c.Easy w S k x → c.Easy w S k y →
      Test w S j (fun a => x a ≤ y a)) :
    (sorter (s.L+h) α).Quick c w S p k (4*k+j+3) := by
  intro t i f g hf hg
  let l := (layers (s.L+h)).get t
  have hm : Test w S (k+k+1) (fun a => l.minSel (slot s h (p a, i)) = true) :=
    ((bit_slot hp i l.j).eq (bit_slot hp i l.a)).congr (by simp [Layer.minSel])
  have ht := hm.iff (hle _ _ hf hg)
  classical
  refine ((Easy.ite ht hf hg).mono (by omega)).congr ?_
  intro a
  change _ = (if l.minSel _ then min _ _ else max _ _)
  by_cases hl : f a ≤ g a
  · simp [hl]
  · simp [hl, min_eq_right (not_le.mp hl).le, max_eq_left (not_le.mp hl).le]
    cases l.minSel _ <;> simp

/-- Local certificate that a distributed array is sorted. -/
def CheckSorted (p : s.pid) (x : Block h α) (v : Dir s → (sorter (s.L+h) α).Trace) : Prop :=
  (sorter (s.L+h) α).Check p x v ∧ ∀ i, (sorter (s.L+h) α).last (v none) i = x i

theorem checkSorted_iff (x : s.pid → Block h α) (v : s.pid → (sorter (s.L+h) α).Trace) :
    (∀ p, CheckSorted p (x p) (star v p)) ↔
      v = (sorter (s.L+h) α).trace x ∧ Monotone (flatten s h x) := by
  unfold CheckSorted
  rw [forall_and, Net.check_iff, ← sorter_eq_iff]
  apply and_congr_right
  rintro rfl
  simp only [star, Function.comp_apply, look_none, Net.last_trace]
  constructor
  · intro h'
    funext j
    obtain ⟨⟨p, i⟩, rfl⟩ := (slot s h).surjective j
    rw [h', flatten_slot]
  · intro e p i
    rw [e, flatten_slot]

theorem test_sorted {p : σ → s.pid} {x : σ → Block h α}
    {v : σ → Dir s → (sorter (s.L+h) α).Trace} {c : Codec α} {j : ℕ}
    (hu : (sorter (s.L+h) α).Quick c w S p k j)
    (hx : (blockCodec h c).Easy w S k x)
    (hv : ∀ d, ((sorter (s.L+h) α).traceCodec c).Easy w S k (fun a => v a d)) :
    Test w S ((sorter (s.L+h) α).testCost c k j + 2^h * (c.len * (k+k+2)+1)+1)
      (fun a => CheckSorted (p a) (x a) (v a)) :=
  (Net.test _ hu hx hv).and (test_all_fin fun i =>
    (((hv none).apply (Fin.last _)).apply i).eq (hx.apply i))

end

/-! ## Cyclic shift -/

/-- Predecessor with wraparound. -/
def prev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n - 1 else i.val - 1, by split <;> omega⟩

namespace Shift

open Classical

/-- A borrow enters bit `j` when all lower bits are zero. -/
private def Owe (x j : ℕ) : Prop := ∀ t < j, x.testBit t = false

private theorem owe_succ (x j : ℕ) :
    Owe x (j+1) ↔ x % 2 = 0 ∧ Owe (x/2) j := by
  constructor
  · intro h
    have := h 0 (by omega)
    rw [Nat.testBit_zero, decide_eq_false_iff_not] at this
    exact ⟨by omega, fun t ht => by rw [← Nat.testBit_add_one]; exact h _ (by omega)⟩
  · rintro ⟨hx, h⟩ (_|t) ht
    · simp [Nat.testBit_zero, hx]
    · rw [Nat.testBit_add_one]
      exact h _ (by omega)

private theorem borrow {x : ℕ} (hx : 0 < x) (j : ℕ) :
    (x-1).testBit j = (x.testBit j ^^ decide (Owe x j)) := by
  induction j generalizing x with
  | zero =>
      by_cases e : x % 2 = 1
      · simp [Owe, Nat.testBit_zero, e, show (x-1) % 2 = 0 by omega]
      · simp [Owe, Nat.testBit_zero, e, show (x-1) % 2 = 1 by omega]
  | succ j ih =>
      simp only [owe_succ, Nat.testBit_add_one]
      by_cases e : x % 2 = 0
      · rw [show (x-1)/2 = x/2 - 1 by omega]
        simpa [e] using (ih (x := x/2) (by omega))
      · rw [show (x-1)/2 = x/2 by omega]
        simp [e]

private theorem owe_xor_iff (i : Pos b) (t : Fin b) {j : ℕ} (hj : j ≤ t.val) :
    Owe (xorBit t i) j ↔ Owe i j := by
  unfold Owe
  refine forall_congr' fun a => imp_congr_right fun ha => ?_
  simp [xorBit_bit, (ha.trans_le hj).ne']

private def source (t : ℕ) (i : Pos b) : Pos b :=
  (bitEquiv b).symm fun j => i.val.testBit j.val ^^ decide (j.val < t ∧ Owe i j.val)

private theorem source_test (t : ℕ) (i : Pos b) {j : ℕ} (hj : j < b) :
    (source t i).val.testBit j = (i.val.testBit j ^^ decide (j < t ∧ Owe i j)) :=
  congrFun ((bitEquiv b).apply_symm_apply _) ⟨j, hj⟩

private theorem source_zero (i : Pos b) : source 0 i = i := by
  apply pos_ext; intro j hj
  simp [source_test _ _ hj]

private theorem source_last (i : Pos b) : source b i = prev i := by
  apply pos_ext
  intro j hj
  by_cases hi : i.val = 0
  · simp [source_test _ _ hj, hj, prev, hi, Owe, Nat.testBit_two_pow_sub_one]
  · simpa [source_test _ _ hj, hj, prev, hi] using (borrow (Nat.pos_of_ne_zero hi) j).symm

private theorem source_succ (t : Fin b) (i : Pos b) :
    source (t.val+1) i = if Owe i t then source t (xorBit t i) else source t i := by
  split
  · rename_i hi
    apply pos_ext; intro j hj
    rw [source_test _ _ hj, source_test _ _ hj, xorBit_bit]
    rcases lt_trichotomy j t.val with h|h|h
    · simp [h, h.ne', show j < t.val+1 by omega, owe_xor_iff i t h.le]
    · subst j; simp [hi]
    · simp [h.ne, not_lt_of_ge h.le, show ¬ j < t.val+1 by omega]
  · rename_i hi
    apply pos_ext; intro j hj
    rw [source_test _ _ hj, source_test _ _ hj]
    by_cases h : j = t.val
    · subst j; simp [hi]
    · simp only [show (j < t.val+1) = (j < t.val) by exact propext (by omega)]

end Shift

open Shift

open Classical in
def shift (b : ℕ) (α : Type) : Net b α where
  depth := b
  dir t := t
  upd t i a y := if Owe i t then y else a
  run x t i := x (source t i)
  zero x := by funext i; simp [source_zero]
  succ x t i := by
    change x (source (t.val+1) i) = _
    rw [source_succ, apply_ite x]
    rfl

theorem shift_depth (b : ℕ) (α : Type) : (shift b α).depth = b := by unfold shift; rfl

theorem shift_output (x : Block b α) (i : Pos b) :
    (shift b α).output x i = x (prev i) :=
  congrArg x (source_last i)

private theorem test_owe {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p)
    (i : Pos h) (t : ℕ) :
    Test w S (t*(k+2)) (fun a => Owe (slot s h (p a, i)) t) := by
  have hm (j : Fin t) := (bit_slot hp i j.val).eq (Bit.const (k := 0) false)
  apply (test_all_fin hm).congr
  intro a
  exact ⟨fun e j hj => e ⟨j, hj⟩, fun e j => e _ j.isLt⟩

theorem shift_quick {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p) (c : Codec α) :
    (shift (s.L+h) α).Quick c w S p k ((s.L+h)*(k+2)+k+k+1) := by
  classical
  intro t i f g hf hg
  exact Easy.ite ((test_owe hp i t.val).mono (Nat.mul_le_mul_right _ t.isLt.le)) hg hf

theorem test_slot_zero {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p) (i : Pos h) :
    Test w S ((s.L+h)*(k+2)) (fun a => (slot s h (p a, i)).val = 0) := by
  refine (test_owe hp i _).congr (fun a => ⟨fun h' => congrArg Fin.val (pos_ext (i' := 0) ?_), ?_⟩)
  · intro j hj
    rw [h' j hj]
    exact (Nat.zero_testBit _).symm
  · intro e _ _
    rw [e, Nat.zero_testBit]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLRealize
section

/-!
# Bit bookkeeping: exposing bounded local equations

To turn the witness bits into a graph, expose a derivation as a finite
family of (possibly wide) local constraints with unique solution at
each given input.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}

variable {J : Type}

namespace WirePlan

/-- A constant, an input, or an auxiliary bit. -/
abbrev Ref (I : Type) (k : ℕ) := Bool ⊕ I ⊕ Fin k

def read (u : I → Bool) (t : Fin k → Bool) : Ref I k → Bool :=
  Sum.elim id (Sum.elim u t)

end WirePlan

open WirePlan (Ref read)

/-- Explicit shape of bit constraints, with trace (values of all the
auxiliary bits). -/
structure WirePlan (I J : Type) (w k : ℕ) where
  arg : Fin k → Fin (max 4 w) → Ref I k
  op : Fin k → (Fin (max 4 w) → Bool) → Bool
  out : J → Ref I k
  trace : (I → Bool) → Fin k → Bool
  trace_iff (u : I → Bool) (t : Fin k → Bool) :
    t = trace u ↔ ∀ i, t i = op i (fun j => read u t (arg i j))

namespace WirePlan

def eval (P : WirePlan I J w k) (u : I → Bool) (j : J) : Bool :=
  read u (P.trace u) (P.out j)

private def fromIn (k : ℕ) : Bool ⊕ I → Ref I k := Sum.map id Sum.inl

private theorem read_fromIn (u : I → Bool) (t : Fin k → Bool) (a : Bool ⊕ I) :
    read u t (fromIn k a) = Sum.elim id u a := by cases a <;> rfl

private theorem blank (w k : ℕ) (outs : J → Bool ⊕ I) :
    ∃ P : WirePlan I J w k, ∀ u j, P.eval u j = Sum.elim id u (outs j) :=
  ⟨{ arg := fun _ _ => .inl false
     op := fun _ _ => false
     out := fun j => fromIn k (outs j)
     trace := fun _ _ => false
     trace_iff := fun _ _ => funext_iff }, fun _ _ => read_fromIn ..⟩

private def extend (b : Bool) (u : I → Bool) : Option I → Bool :=
  (·.elim b u)

private def shift : Ref (Option I) k → Ref I (k+1)
  | .inl b => .inl b
  | .inr (.inl none) => .inr (.inr 0)
  | .inr (.inl (some i)) => .inr (.inl i)
  | .inr (.inr g) => .inr (.inr g.succ)

private theorem read_shift (u : I → Bool) (t : Fin (k+1) → Bool) (a : Ref (Option I) k) :
    read u t (shift a) = read (extend (t 0) u) (Fin.tail t) a := by
  rcases a with (_|((_|_)|_)) <;> rfl

private theorem cons (A : Fin (max 4 w) → Bool ⊕ I)
    (f : (Fin (max 4 w) → Bool) → Bool)
    (P : WirePlan (Option I) J w k) :
    ∃ Q : WirePlan I J w (k+1), ∀ u,
      Q.eval u = P.eval (extend (f (fun i => Sum.elim id u (A i))) u) := by
  let b (u : I → Bool) := f (fun i => Sum.elim id u (A i))
  let v (u : I → Bool) := extend (b u) u
  let tr (u : I → Bool) : Fin (k+1) → Bool := Fin.cons (b u) (P.trace (v u))
  refine ⟨{ arg := Fin.cons (fun i => fromIn _ (A i)) (fun g i => shift (P.arg g i))
            op := Fin.cons f P.op
            out := fun j => shift (P.out j)
            trace := tr
            trace_iff := ?_ }, ?_⟩
  swap
  · intro u
    funext j
    change read u (tr u) (shift (P.out j)) = read (v u) (P.trace (v u)) (P.out j)
    simp [tr, read_shift, v]
  · intro u t
    rw [Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, read_fromIn, read_shift]
    change t = tr u ↔ t 0 = b u ∧ ∀ i, Fin.tail t i = _
    rw [← P.trace_iff]
    constructor
    · rintro rfl
      simp [tr, v]
    · rintro ⟨h0,h⟩
      calc
        _ = Fin.cons (t 0) (Fin.tail t) := (Fin.cons_self_tail t).symm
        _ = _ := by rw [h,h0]

private theorem from_available {x : σ → I → Bool} {a : σ → Bool}
    (hs : S ⊆ Set.range (fun i s => x s i)) (ha : a ∈ available S) :
    ∃ r, ∀ s, Sum.elim id (x s) r = a s := by
  rcases ha with (ha|⟨b,rfl⟩)
  · obtain ⟨i,rfl⟩ := hs ha
    exact ⟨.inr i, fun _ => rfl⟩
  · exact ⟨.inl b, fun _ => rfl⟩

end WirePlan

open WirePlan in
theorem Makes.realize_from {D : Signals σ} (h : Makes w S k D)
    (x : σ → I → Bool) (hx : S ⊆ Set.range (fun i s => x s i))
    (y : σ → J → Bool) (hy : ∀ j, (y · j) ∈ D) :
    ∃ P : WirePlan I J w k, ∀ s, P.eval (x s) = y s := by
  induction h generalizing I with
  | @stop _ k _ hd =>
    choose r hr using fun j => from_available hx (hd (hy j))
    obtain ⟨P,hP⟩ := blank w k r
    exact ⟨P, fun s => funext (fun j => (hP _ j).trans (hr j s))⟩
  | @step S _ _ n hn A hA f _ ih =>
    let b (s : σ) := f (A · s)
    let v (s : σ) := WirePlan.extend (b s) (x s)
    have hv : insert b S ⊆ Set.range (fun i s => v s i) := by
      rintro a (rfl|ha)
      · exact ⟨none,rfl⟩
      · obtain ⟨i,rfl⟩ := hx ha
        exact ⟨some i,rfl⟩
    obtain ⟨P,hP⟩ := ih v hv hy
    choose r hr using fun i => from_available hx (hA i)
    let R : Fin (max 4 w) → Bool ⊕ I :=
      Function.extend (Fin.castLEEmb hn) r (fun _ => .inl false)
    let F (u : Fin (max 4 w) → Bool) := f (fun i => u (Fin.castLEEmb hn i))
    obtain ⟨Q,hQ⟩ := WirePlan.cons R F P
    refine ⟨Q, fun s => ?_⟩
    have hb : F (fun i => Sum.elim id (x s) (R i)) = b s :=
      congrArg f (funext (fun i => by
        dsimp only
        rw [show R (Fin.castLEEmb hn i) = r i from (Fin.castLEEmb hn).injective.extend_apply ..]
        exact hr i s))
    rw [hQ, hb]
    exact hP s

theorem Makes.realize {y : (I → Bool) → J → Bool}
    (h : Makes w (coords I) k (Set.range (fun j u => y u j))) :
    ∃ P : WirePlan I J w k, P.eval = y := by
  obtain ⟨P,hP⟩ := h.realize_from id Set.Subset.rfl y (fun j => ⟨j,rfl⟩)
  exact ⟨P, funext hP⟩

namespace Codec.Fast

/-- Install local equations for a function; includes wellformedness check. -/
theorem realize {c : Codec α} (h : c.Fast w k)
    (y : α → J → Bool) (hy : Makes w c.src l (Set.range (fun j a => y a j)))
    (hm : k+l ≤ m) :
    ∃ P : WirePlan c.idx (Option J) w m,
      (∀ u, P.eval u none = true ↔ u ∈ Set.range c.val) ∧
      ∀ a j, P.eval (c.val a) (some j) = y a j := by
  obtain ⟨D,hD,hsub⟩ := hy.extend (coords_pull_val c).symm.subset
  choose v hv he using fun j => hsub (Set.mem_range_self j)
  let z (u : c.idx → Bool) : Option J → Bool :=
    (·.elim (decide (u ∈ Set.range c.val)) (fun j => v j u))
  have hz : Makes w (coords c.idx) m (Set.range (fun j u => z u j)) := by
    apply ((Makes.union h.test.bit hD).mono hm).sub
    rintro _ ⟨(_|j),rfl⟩
    · left; exact Set.mem_singleton _
    · exact .inr (hv _)
  obtain ⟨P,hP⟩ := hz.realize
  refine ⟨P, ?_⟩
  rw [hP]
  exact ⟨by simp [z], fun a j => congrFun (he j) a⟩

theorem realize_easy {c : Codec α} (h : c.Fast w k)
    {d : Codec β} {y : α → β} (hy : d.Easy w c.src l y)
    (hm : k+d.len*l ≤ m) :
    ∃ P : WirePlan c.idx (Option d.idx) w m,
      (∀ u, P.eval u none = true ↔ u ∈ Set.range c.val) ∧
      ∀ a j, P.eval (c.val a) (some j) = d.val (y a) j :=
  h.realize (fun a => d.val (y a)) hy.make hm

end Codec.Fast

/-! ### Grid constraints

For the Slab construction we turn the finite system of constraints into
a horizontal/vertical word system, still with unique trace. Each row carries
one bit (like the horizontal lines of a crossover grid), and each column,
a word. Consistency tests can happen at every intersection.

Compare `OAI/LinearAlgebra/SpectralBooks/GridPin`, e.g. GridPinTables,
for crossings carrying bits and implementing bipartite constraints/relations
for independent sets. We use the same layout with wider alphabets, and split
off this description layer from geometry.
-/

variable {b n : ℕ}

/-- Horizontal line bits parametrize the witnesses injectively. Vertical
lines carry words so that the intersection conditions suffice to enforce
everything. The weight can be read on any vertical line and the jth label
bit on the jth vertical line. -/
structure RealizationLoom {α : Type} {b : ℕ} (lab : α → Fin b → Bool)
    (wt : α → ℤ) (n m : ℕ) where
  le : b ≤ m+1
  Word : Type
  [finite : Finite Word]
  ok : Fin (n+1) → Fin (m+1) → Bool → Word → Prop
  bit : Word → Bool
  score : Word → ℤ
  small : ∀ v, (score v).natAbs ≤ 1
  row : α → Fin (n+1) → Bool
  col : α → Fin (m+1) → Word
  inj : Function.Injective row
  valid : ∀ a i j, ok i j (row a i) (col a j)
  onto : ∀ u v, (∀ i j, ok i j (u i) (v j)) → ∃ a, row a = u ∧ col a = v
  score_col : ∀ a j, score (col a j) = wt a
  bit_col : ∀ a j, bit (col a (Fin.castLE le j)) = lab a j

instance {α : Type} {b : ℕ} {lab : α → Fin b → Bool} {wt : α → ℤ} {n m : ℕ} (t : RealizationLoom lab wt n m) : Finite t.Word := RealizationLoom.finite t

namespace WirePlan

private abbrev Slot (w : ℕ) :=
  Option (Fin 2 ⊕ Unit ⊕ Unit ⊕ Fin (max 4 w))
private abbrev Word (w : ℕ) := Slot w → Bool

variable (P : WirePlan I (Option (Fin 2 ⊕ Fin b)) w (m+1))

private abbrev smallQ (i : Fin 2) : Slot w := some (.inl i)
private abbrev bitQ : Slot w := some (.inr (.inl ()))
private abbrev rowQ : Slot w := some (.inr (.inr (.inl ())))
private abbrev argQ (i : Fin (max 4 w)) : Slot w := some (.inr (.inr (.inr i)))

private def query (j : Fin (m+1)) : Slot w → Ref I (m+1)
  | none => P.out none
  | some (.inl i) => P.out (some (.inl i))
  | some (.inr (.inl _)) =>
      if h : j.val < b then P.out (some (.inr ⟨j,h⟩)) else .inl false
  | some (.inr (.inr (.inl _))) => .inr (.inr j)
  | some (.inr (.inr (.inr k))) => P.arg j k

private def rows (u : I → Bool) : Ref I (m+1) → Bool := read u (P.trace u)
private def cols (u : I → Bool) (j : Fin (m+1)) : Word w :=
  fun s => rows P u (query P j s)

private def ok (i : Ref I (m+1)) (j : Fin (m+1)) (h : Bool) (v : Word w) : Prop :=
  (∀ d, i = .inl d → h = d) ∧
  (∀ s, i = query P j s → h = v s) ∧
  v none = true ∧ v rowQ = P.op j (v <| argQ ·)

private theorem valid (u : I → Bool) (hu : P.eval u none = true) (i j) :
    ok P i j (rows P u i) (cols P u j) :=
  ⟨by rintro _ rfl; rfl, by rintro _ rfl; rfl, hu, ((P.trace_iff u _).mp rfl) j⟩

private theorem onto (r v) (h : ∀ i j, ok P i j (r i) (v j)) :
    ∃ u, P.eval u none = true ∧ rows P u = r ∧ cols P u = v := by
  let u (i : I) := r (.inr (.inl i))
  let t (j : Fin (m+1)) := r (.inr (.inr j))
  have hr : read u t = r := by
    funext i
    rcases i with (d|(_|_))
    · exact ((h (.inl d) 0).1 d rfl).symm
    · rfl
    · rfl
  have hv (j s) : read u t (query P j s) = v j s := by
    rw [hr]
    exact (h _ j).2.1 s rfl
  have ht : t = P.trace u := by
    apply (P.trace_iff _ _).mpr
    intro j
    exact (hv j rowQ).trans ((h (.inl false) j).2.2.2.trans
      (congrArg _ (funext (fun i => (hv j (argQ i)).symm))))
  rw [ht] at hr hv
  exact ⟨u,(hv 0 none).trans (h (.inl false) 0).2.2.1,hr,funext (fun j => funext (hv j))⟩

private theorem rows_inj : Function.Injective (rows P) :=
  fun _ _ h => funext (fun i => congrFun h (.inr (.inl i)))

private def score (v : Word w) : ℤ :=
  if v (smallQ 1) then -1 else if v (smallQ 0) then 1 else 0

private theorem small (v : Word w) : (score v).natAbs ≤ 1 := by
  unfold score
  split
  · decide
  split <;> decide

private theorem score_of (v : Word w) (z : ℤ) (hz : z.natAbs ≤ 1)
    (hv : ∀ i : Fin 2, v (smallQ i) = z.testBit i.val) :
    score v = z := by
  rw [score, hv, hv]
  have : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases this with (rfl|rfl|rfl) <;> decide

private theorem score_cols (u : I → Bool) (z : ℤ) (hz : z.natAbs ≤ 1)
    (h : ∀ i : Fin 2, P.eval u (some (.inl i)) = z.testBit i.val) (j) :
    score (cols P u j) = z :=
  score_of _ _ hz h

private theorem bit_cols (u : I → Bool) (hb : b ≤ m+1) (j : Fin b) :
    cols P u (Fin.castLE hb j) bitQ = P.eval u (some (.inr j)) := by
  rw [cols]
  simp [query, j.isLt]
  rfl

private theorem card_word (w : ℕ) :
    Nat.card (Word w) ≤ 2^(max 4 w + 5) := by
  simp [Word, Slot, Nat.card_eq_fintype_card]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end WirePlan

open WirePlan in
theorem Codec.Fast.loom {c : Codec α} (h : c.Fast w k)
    {lab : α → Fin b → Bool} (hl : (Codec.word (Fin b)).Easy w c.src k lab)
    {wt : α → ℤ} (hw : Digits w c.src k wt) (hs : ∀ a, (wt a).natAbs ≤ 1)
    (hb : b ≤ m+1) (hm : k + (2+b)*k ≤ m+1) :
    ∃ L : RealizationLoom lab wt (2+c.len+m) m,
      Nat.card L.Word ≤ 2^(max 4 w + 5) := by
  let y (a : α) : Fin 2 ⊕ Fin b → Bool :=
    Sum.elim (fun i => (wt a).testBit i) (lab a)
  have hy (j) : Bit w c.src k (y · j) := by
    cases j with
    | inl i => exact hw i
    | inr i => exact hl i
  obtain ⟨P,hP,hout⟩ := h.realize y (Makes.range hy)
    (m:=m+1) (by simpa [Nat.card_sum] using hm)
  let e : Fin (2+c.len+m+1) ≃ Ref c.idx (m+1) :=
    (Finite.equivFinOfCardEq (by simp [Ref, Nat.card_sum, len, add_assoc])).symm
  refine ⟨{
    le := hb
    Word := Word w
    ok := fun i => ok P (e i)
    bit := (· bitQ)
    score := score
    small := small
    row := fun a i => rows P (c.val a) (e i)
    col := fun a => cols P (c.val a)
    inj := ?_
    valid := fun a i j => valid P _ ((hP _).mpr ⟨a,rfl⟩) _ j
    onto := ?_
    score_col := fun a => score_cols P _ _ (hs a) (fun i => hout a (.inl i))
    bit_col := fun a j => (bit_cols P _ hb j).trans (hout a (.inr j))
  }, card_word _⟩
  · intro a b he
    apply c.inj
    apply rows_inj P
    funext i
    obtain ⟨i,rfl⟩ := e.surjective i
    exact congrFun he i
  · intro r v hv
    obtain ⟨u,hu,hr,hc⟩ := onto P (r ∘ e.symm) v (by
      intro i j
      obtain ⟨i,rfl⟩ := e.surjective i
      simpa using hv i j)
    obtain ⟨a,rfl⟩ := (hP _).mp hu
    exact ⟨a, by simp [hr], hc⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLGrid
section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

namespace LoomGrid

variable {n m b : ℕ}

abbrev V (n m : ℕ) := Fin (n+1) × Fin (m+1)

/-- Horizontal and vertical edges. -/
def turn : Dart (V n m) → Dart (V n m)
  | ((i,j),0) => Fin.cases ((0,j),0) (fun i => ((i.castSucc,j),2)) i
  | ((i,j),1) => Fin.lastCases ((i,Fin.last m),1) (fun j => ((i,j.succ),3)) j
  | ((i,j),2) => Fin.lastCases ((Fin.last n,j),2) (fun i => ((i.succ,j),0)) i
  | ((i,j),3) => Fin.cases ((i,0),3) (fun j => ((i,j.castSucc),1)) j

@[simp] theorem turn_up_end (j : Fin (m+1)) :
    turn (n:=n) (m:=m) ((0,j),0) = ((0,j),0) := by simp [turn]

@[simp] theorem turn_up (i : Fin n) (j : Fin (m+1)) :
    turn ((i.succ,j),0) = ((i.castSucc,j),2) := by simp [turn]

@[simp] theorem turn_right_end (i : Fin (n+1)) :
    turn (n:=n) (m:=m) ((i,Fin.last m),1) = ((i,Fin.last m),1) := by simp [turn]

@[simp] theorem turn_right (j : Fin m) (i : Fin (n+1)) :
    turn ((i,j.castSucc),1) = ((i,j.succ),3) := by simp [turn]

@[simp] theorem turn_down_end (j : Fin (m+1)) :
    turn (n:=n) (m:=m) ((Fin.last n,j),2) = ((Fin.last n,j),2) := by simp [turn]

@[simp] theorem turn_down (i : Fin n) (j : Fin (m+1)) :
    turn ((i.castSucc,j),2) = ((i.succ,j),0) := by simp [turn]

@[simp] theorem turn_left_end (i : Fin (n+1)) :
    turn (n:=n) (m:=m) ((i,0),3) = ((i,0),3) := by simp [turn]

@[simp] theorem turn_left (j : Fin m) (i : Fin (n+1)) :
    turn ((i,j.succ),3) = ((i,j.castSucc),1) := by simp [turn]

def grid (n m : ℕ) : Map (V n m) where
  flip := turn
  involutive := by
    rintro ⟨⟨i,j⟩,p⟩
    fin_cases p
    · cases i using Fin.cases <;> simp
    · cases j using Fin.lastCases <;> simp
    · cases i using Fin.lastCases <;> simp
    · cases j using Fin.cases <;> simp

@[simp] theorem flip : (grid n m).flip = turn := rfl

theorem connected : (grid n m).Preconn := by
  have h (i j) : (grid n m).Reach (0,0) (i,j) := by
    induction i using Fin.induction with
    | zero =>
      induction j using Fin.induction with
      | zero => exact Relation.ReflTransGen.refl
      | succ j ih =>
        apply ih.trans
        simpa using (grid n m).reach_flip ((0,j.castSucc),1)
    | succ i ih =>
      apply ih.trans
      simpa using (grid n m).reach_flip ((i.castSucc,j),2)
  exact fun (i,j) (i',j') => (h i j).symm.trans (h i' j')

/-! ### Disk calculation by sweeping rows -/

section

open Map

theorem cell_glue (u r d l : Plane) (closed : u + r + d + l = 0)
    (X : List Plane) (h : X.sum = r) :
    (u :: (X ++ [d])).sum + l = 0 ∧
    area [u,r,d,l] + area X = area (u :: (X ++ [d])) := by
  refine ⟨by simpa [h, ← add_assoc], ?_⟩
  change area ([u,r,d] ++ [l]) + _ = _
  rw [area_append_closed _ _ (by simpa [← add_assoc])]
  simp [area_cons, area_append, h, add_comm, add_left_comm]

theorem row_sweep (u r d l : Fin (m+1) → Plane)
    (closed : ∀ j, u j + r j + d j + l j = 0)
    (adjacent : ∀ j : Fin m, l j.succ = - r j.castSucc)
    (right : r (Fin.last m) = 0) :
    (List.ofFn u ++ (List.ofFn d).reverse).sum + l 0 = 0 ∧
    ∑ j, area [u j,r j,d j,l j] = area (List.ofFn u ++ (List.ofFn d).reverse) := by
  induction m with
  | zero =>
    simpa [List.ofFn_succ] using cell_glue _ _ _ _ (closed 0) [] right.symm
  | succ m ih =>
    obtain ⟨hs,ha⟩ := ih (u <| Fin.succ ·) (r <| Fin.succ ·) (d <| Fin.succ ·) (l <| Fin.succ ·)
      (fun j => closed _) (fun j => adjacent j.succ) right
    rw [adjacent, Fin.castSucc_zero, ← sub_eq_add_neg, sub_eq_zero] at hs
    rw [List.ofFn_succ, List.ofFn_succ (f:=d), List.reverse_cons, List.cons_append,
      ← List.append_assoc, Fin.sum_univ_succ, ha]
    exact cell_glue _ _ _ _ (closed 0) _ hs

theorem area_prefix {t : ℕ} (f : Fin t → Plane) (hb : b ≤ t)
    (h : ∀ j, b ≤ j.val → f j = 0) :
    area (List.ofFn f) = area (List.ofFn (fun j => f (Fin.castLE hb j))) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hb
  have he : List.ofFn (fun j => f (Fin.natAdd b j)) = List.replicate k 0 := by
    refine List.eq_replicate_iff.mpr ⟨by simp, ?_⟩
    rintro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact h _ (Nat.le_add_right ..)
  rw [List.ofFn_add, he, area_append]
  simp

def start (hb : b ≤ m+1) (k : Fin b) : V n m :=
  (0, Fin.castLE hb k)

theorem disk (hb : b ≤ m+1) :
    (grid n m).Disk (List.ofFn fun k : Fin b => (start hb k,0)) := by
  intro u hu
  let A (i) (p) := area (List.ofFn fun j => u ((i,j),p))
  have off (i j) {p : Port} (hp : p ≠ 0) :
      ((i,j),p) ∉ List.ofFn (fun k => (start (n:=n) hb k,0)) := by
    simp [Ne.symm hp]
  have hrow (i) : ∑ j, vertexArea u (i,j) = A i 0 - A i 2 := by
    have left := hu.zero ((i,0),3) (off _ _ (by decide)) (by simp)
    have right := hu.zero ((i,Fin.last m),1) (off _ _ (by decide)) (by simp)
    obtain ⟨hs,ha⟩ := row_sweep
      (fun j => u ((i,j),0)) (fun j => u ((i,j),1))
      (fun j => u ((i,j),2)) (fun j => u ((i,j),3))
      (fun j => by simpa [Fin.sum_univ_four] using hu.sum (i,j))
      (fun j => by simpa using hu.neg ((i,j.castSucc),1) (off _ _ (by decide))) right
    rw [left, add_zero, List.sum_append] at hs
    rw [area_append_closed _ _ hs, area_reverse] at ha
    rw [sub_eq_add_neg]
    exact ha
  have hstep (i : Fin n) : A i.succ 0 = A i.castSucc 2 := by
    unfold A
    rw [← area_map_neg (List.ofFn fun j => u ((i.castSucc,j),2)), List.map_ofFn]
    exact congrArg (area ∘ List.ofFn) (funext (fun j => by
      simpa using hu.neg ((i.castSucc,j),2) (off _ _ (by decide))))
  have hlast : A (Fin.last n) 2 = 0 := by
    unfold A
    rw [area_prefix _ (Nat.zero_le _) (fun j _ =>
      hu.zero _ (off _ _ (by decide)) (by simp))]
    simp
  rw [totalArea_eq, Fintype.sum_prod_type, List.map_ofFn]
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc (fun i => A i 2), hlast, add_zero]
  simp_rw [hstep]
  rw [add_sub_cancel_right]
  apply area_prefix _ hb
  intro j hj
  apply hu.zero _ _ (by simp)
  intro he
  obtain ⟨k,he⟩ := List.mem_ofFn.mp he
  have hj' : Fin.castLE hb k = j := congrArg (fun x => x.1.2) he
  subst j
  exact Nat.not_lt_of_ge hj k.isLt

end

def terminal (b : ℕ) (v : V n m) : Option (Fin b) :=
  if h : v.1 = 0 ∧ v.2.val < b then some ⟨v.2,h.2⟩ else none

theorem terminal_iff (hb : b ≤ m+1) (v : V n m) (k : Fin b) :
    terminal b v = some k ↔ v = start hb k := by
  constructor
  · unfold terminal
    split
    · rintro h
      obtain rfl := Option.some.inj h
      exact Prod.ext (by rename_i h'; exact h'.1) rfl
    · simp
  · rintro rfl
    simp [terminal, start]

theorem panel (hb : b ≤ m+1) : (grid n m).Panel (terminal b) where
  preconn := connected
  each k := by simp [terminal_iff hb]
  stub := by
    rintro ⟨i,j⟩ h
    simp [terminal] at h
    simp [h.1]
  disk_of r hr := by
    rw [show r = start hb from funext (fun k => (terminal_iff hb _ _).mp (hr k))]
    exact disk hb

/-! ### Installing a loom -/

variable {α : Type} {lab : α → Fin b → Bool} {wt : α → ℤ}
  (L : RealizationLoom lab wt n m)

abbrev State (v : V n m) :=
  {q : Bool × L.Word // L.ok v.1 v.2 q.1 q.2}

def name {X : Type} [Finite X] (x : X) : ℕ := Finite.equivFin X x

theorem name_lt {X : Type} [Finite X] (x : X) : name x < Nat.card X :=
  (Finite.equivFin X x).isLt

theorem name_inj {X : Type} [Finite X] : Function.Injective (name (X:=X)) :=
  Fin.val_injective.comp (Finite.equivFin X).injective

/-- Carry column word on vertical edges, row bit on horizontal edges. -/
def label {v : V n m} (s : State L v) (p : Port) : ℕ :=
  if p = 0 ∨ p = 2 then name s.val.2 else name s.val.1

def rule (v : V n m) : LocalRule where
  state := State L v
  msg := fun s p => (label L s p, label L s p)
  wt := fun s => if v = (0,0) then L.score s.val.2 else 1

def slab : Slab b where
  V := V n m
  G := grid n m
  terminal := terminal b
  panel := panel L.le
  rule := rule L
  bit := fun _ s => L.bit s.val.2

def run (a : α) : ∀ v, State L v :=
  fun v => ⟨(L.row a v.1, L.col a v.2), L.valid a _ _⟩

theorem run_inj : Function.Injective (run L) := by
  intro a b h
  apply L.inj
  funext i
  exact congrArg (fun s => s.val.1) (congrFun h (i,0))

def valid (u : ∀ v, State L v) : Prop :=
  (grid n m).Match (LocalRule.messages (rule L) u)

theorem valid_run (a : α) : valid L (run L a) := by
  rintro ⟨⟨i,j⟩,p⟩
  rw [flip]
  fin_cases p
  · cases i using Fin.cases <;> simp only [Fin.reduceFinMk, turn_up, turn_up_end] <;> rfl
  · cases j using Fin.lastCases <;> simp only [Fin.reduceFinMk, turn_right, turn_right_end] <;> rfl
  · cases i using Fin.lastCases <;> simp only [Fin.reduceFinMk, turn_down, turn_down_end] <;> rfl
  · cases j using Fin.cases <;> simp only [Fin.reduceFinMk, turn_left, turn_left_end] <;> rfl

theorem range_of_valid {u : ∀ v, State L v} (h : valid L u) :
    u ∈ Set.range (run L) := by
  let x i := (u (i,0)).val.1
  let y j := (u (0,j)).val.2
  have hx (i j) : (u (i,j)).val.1 = x i := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      rw [← ih]
      apply name_inj
      have he := h ((i,j.castSucc),1)
      rw [flip, turn_right] at he
      exact congrArg Prod.fst he
  have hy (i j) : (u (i,j)).val.2 = y j := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [← ih]
      apply name_inj
      have he := h ((i.castSucc,j),2)
      rw [flip, turn_down] at he
      exact congrArg Prod.fst he
  obtain ⟨a,hx',hy'⟩ := L.onto x y (by
    intro i j
    rw [← hx i j, ← hy i j]
    exact (u (i,j)).property)
  exact ⟨a, funext (fun (i,j) => Subtype.ext (Prod.ext
    ((congrFun hx' i).trans (hx i j).symm)
    ((congrFun hy' j).trans (hy i j).symm)))⟩

theorem term_run (x : Fin b → Bool) (a : α) :
    (∀ v k, (slab L).terminal v = some k → (slab L).bit v (run L a v) = x k)
    ↔ lab a = x := by
  change (∀ v : V n m, ∀ k, terminal b v = some k → L.bit (L.col a v.2) = x k) ↔ _
  simp_rw [terminal_iff L.le]
  exact ⟨fun h => funext (fun k => (L.bit_col a k).symm.trans (h _ k rfl)),
    by rintro rfl v k rfl; exact L.bit_col a k⟩

theorem weight_run (a : α) :
    ∏ᶠ v, ((slab L).rule v).wt (run L a v) = wt a := by
  change ∏ᶠ v : V n m, (if v = (0,0) then L.score (L.col a v.2) else 1) = _
  rw [finprod_eq_single _ (0,0) (fun _ hv => ite_eq_right hv), ite_eq_left rfl]
  exact L.score_col a _

theorem push_sum {X Y : Type} {f : X → ℤ} {g : Y → ℤ}
    {e : Y → X} (he : Function.Injective e)
    (hz : ∀ x, x ∉ Set.range e → f x = 0)
    (hv : ∀ y, f (e y) = g y) :
    ∑ᶠ x, f x = ∑ᶠ y, g y := by
  rw [← funext hv, ← finsum_mem_range he, finsum_mem_def]
  refine finsum_congr (fun x => ?_)
  by_cases h : x ∈ Set.range e <;> simp [h, hz]

theorem value (x : Fin b → Bool) :
    (slab L).value x = ∑ᶠ a, if lab a = x then wt a else 0 := by
  rw [Slab.value]
  apply push_sum (run_inj L)
  · exact fun u hu => ite_eq_right (fun h => hu (range_of_valid L h.1))
  · intro a
    rw [term_run L x a, weight_run L a]
    simp only [show (slab L).G.Match (LocalRule.messages (slab L).rule (run L a)) from valid_run L a,
      true_and]

theorem small {w : ℕ} (h : Nat.card L.Word ≤ 2^w) :
    (slab L).Small ((n+1)*(m+1)) (w+1) where
  size := by
    change Nat.card (V n m) ≤ _
    simp [V]
  small (v : V n m) := by
    have hl (s : State L v) (p : Port) : label L s p < 2^(w+1) := by
      unfold label
      split
      · exact (name_lt _).trans_le (h.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      · exact (name_lt _).trans_le (by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ w+1 by omega)
          simpa [Nat.card_eq_fintype_card] using this)
    refine ⟨?_, hl, hl, ?_⟩
    · calc
        Nat.card (State L v) ≤ Nat.card (Bool × L.Word) :=
          Nat.card_le_card_of_injective _ Subtype.val_injective
        _ = 2 * Nat.card L.Word := by rw [Nat.card_prod]; simp [Nat.card_eq_fintype_card]
        _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ h
    · intro (s : State L v)
      change |if v = (0,0) then L.score s.val.2 else 1| ≤ 1
      split
      · have := L.small s.val.2
        rw [abs_le]
        omega
      · simp

end LoomGrid

open LoomGrid in
/-- The slab for a fast weighted enumeration. Width tracks bit locality,
not total derivation size. -/
theorem Codec.Fast.slab {α : Type} {c : Codec α} {w k b : ℕ} (h : c.Fast w k)
    {lab : α → Fin b → Bool} (hl : (Codec.word (Fin b)).Easy w c.src k lab)
    {wt : α → ℤ} (hw : Digits w c.src k wt) (hs : ∀ a, |wt a| ≤ 1) :
    ∃ s : Slab b, s.Small ((b+k+6)^4) (w+10) ∧
      ∀ x, s.value x = ∑ᶠ a, if lab a = x then wt a else 0 := by
  have hs' (a) : (wt a).natAbs ≤ 1 := by
    have := abs_le.mp (hs a)
    omega
  let m := (2+b+1)*(k+1)
  have hb : b ≤ m+1 := by unfold m; rw [Nat.mul_succ]; omega
  have hm : k + (2+b)*k ≤ m+1 := by unfold m; rw [Nat.mul_succ, Nat.succ_mul (2+b)]; omega
  obtain ⟨L,hL⟩ := h.loom hl hw hs' hb hm
  refine ⟨_, (small L hL).mono ?_ (by omega), value L⟩
  have hn : 2+c.len+m+1 ≤ (b+k+6)^2 :=
    calc
      _ ≤ (2+b+2)*(k+2) := by
        have := h.len_le
        unfold m
        rw [Nat.mul_succ _ (k+1), Nat.succ_mul (2+b+1)]
        omega
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  rw [show 4 = 2+2 from rfl, pow_add]
  exact Nat.mul_le_mul hn (by omega)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal

end
end
