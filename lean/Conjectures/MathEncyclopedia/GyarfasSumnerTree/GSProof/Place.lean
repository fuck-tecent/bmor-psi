import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Post
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Uniform
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Canonical

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS

theorem place {W : Type} {T : SimpleGraph W} (a l d h : ℕ) :
    ∃ n, ∀ (f : Frame T a) e (w : Profiles.Layers f e l 0 n) c, Profiles.Uniform w true c →
    ∃ (t : Addr d h → ℕ) (p : Addr d h → f.g.V), (∀ x, t x < n) ∧
    (∀ x y, (∃ i, x.val = i :: y.val) → t x < t y) ∧
    (∀ x y, x.val.length = y.val.length → x.val.reverse < y.val.reverse → t x < t y) ∧
    (∀ x y u v : Addr d h, (∃ i, x.val = i :: u.val) → (∃ j, y.val = j :: v.val) →
      u.val.length = v.val.length → t x < t y → t y < t u → u = v) ∧
    (∀ x y u, (∃ i, x.val = i :: u.val) → y.val.length = u.val.length → t y < t u → t y < t x) ∧
    (∀ x y u v : Addr d h, (∃ i, x.val = i :: u.val) → (∃ j, u.val = j :: v.val) →
      y.val.length = v.val.length → t y < t v → t y < t x) ∧
    (∀ x y, t x = t y → x = y) ∧
    (∀ x, p x ∈ w.A (t x)) ∧
    (∀ x y, (∃ i, x.val = i :: y.val) → p x = w.g (t x) (t y) (p y)) ∧
    TreeHomogeneous f p := by
  classical
  obtain ⟨M,thin⟩ := Thinning.pairs (Prop × Prop × Prop × Prop × Prop) d h
  obtain ⟨n,t,bounded,child,lex,interval,early1,early2,inj⟩ := postorder M h
  refine ⟨n,?_⟩
  intro f e w c hc
  let root : Addr M h := ⟨[],by simp⟩
  obtain ⟨z,hz⟩ := w.exists_pt _ (bounded root)
  let assign : (L : List (Fin M)) → L.length ≤ h → f.g.V :=
    List.rec (motive := fun L : List (Fin M) => L.length ≤ h → f.g.V)
      (fun _ => z) (fun i L p hL =>
        w.g (t ⟨i::L,hL⟩) (t ⟨L,by simp at hL;omega⟩) (p (by simp at hL;omega)))
  let p : Addr M h → f.g.V := fun x => assign x.val x.property
  have cons : ∀ x y : Addr M h, (∃ i, x.val = i :: y.val) → p x = w.g (t x) (t y) (p y) := by
    rintro ⟨L,hL⟩ ⟨K,hK⟩ ⟨i,hi⟩
    change L = i::K at hi
    subst L
    rfl
  have mem (x : Addr M h) : p x ∈ w.A (t x) := by
    rcases x with ⟨L,hL⟩
    induction L with
    | nil => exact hz
    | cons i L ih =>
      let x : Addr M h := ⟨i::L,hL⟩
      let y : Addr M h := ⟨L,by simp at hL;omega⟩
      have xy := child x y ⟨i,rfl⟩
      change p x ∈ w.A (t x)
      rw [cons x y ⟨i,rfl⟩]
      exact w.sub _ _ xy (bounded y) (w.covered _ _ xy (bounded y)
        (hc.1 _ _ xy (bounded y)) (p y) (ih y.property)).1
  obtain ⟨q,depth,ord,reg⟩ := thin M le_rfl (fun x y => tag f (p x) (p y))
  have pull (x y : Addr d h) (xy : ∃ i, x.val = i :: y.val) :
      ∃ i, (q x).val = i :: (q y).val := by
    have adj : (Full M h).Adj (q x) (q y) := q.map_rel_iff.mpr (Or.inl xy)
    rcases adj with ok | ⟨j,bad⟩
    · exact ok
    obtain ⟨i,hi⟩ := xy
    have len := congrArg List.length bad
    rw [List.length_cons,depth,depth,hi,List.length_cons] at len
    omega
  have same (x y : Addr d h) (eq : x.val.length = y.val.length) :
      (q x).val.length = (q y).val.length := by rw [depth,depth,eq]
  exact ⟨fun x => t (q x), fun x => p (q x),
    fun x => bounded (q x),
    fun x y xy => child _ _ (pull x y xy),
    fun x y len xy => lex _ _ (same x y len) (ord x y xy),
    fun x y u v xu yv len xy yu => q.injective
      (interval _ _ _ _ (pull x u xu) (pull y v yv) (same u v len) xy yu),
    fun x y u xu len yu => early1 _ _ _ (pull x u xu) (same y u len) yu,
    fun x y u v xu uv len yv => early2 _ _ _ _ (pull x u xu) (pull u v uv) (same y v len) yv,
    fun _ _ eq => q.injective (inj _ _ eq),
    fun x => mem (q x),
    fun x y xy => cons _ _ (pull x y xy),
    reg⟩

end GS
