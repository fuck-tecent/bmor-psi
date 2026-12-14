import Conjectures.Goldbach.Ogp13AlgebraicDecomposition.SzArithmetic

namespace Od13
open Primrec AP.Q

private theorem pick {X Y : Type} [Primcodable X] [Primcodable Y]
    (P : X → Y → Prop) (hp : PrimrecRel P) (he : ∀ x, ∃ y, P x y) :
    ∃ g : X → Y, Computable g ∧ ∀ x, P x (g x) := by
  classical
  let t (x : X) (n : ℕ) := (Encodable.decode (α := Y) n).bind
    (fun y => if P x y then some y else none)
  have ht : Primrec₂ t := by
    have h : Primrec (fun z : (X × ℕ) × Y => if P z.1.1 z.2 then some z.2 else none) :=
      Primrec.ite (hp.comp (fst.comp fst) snd) (option_some.comp snd) (const none)
    exact Primrec.option_bind (Primrec.decode.comp snd) h.to₂
  have hdom (x : X) : (Nat.rfindOpt (t x)).Dom := by
    obtain ⟨y,hy⟩ := he x
    apply Nat.rfindOpt_dom.mpr
    exact ⟨Encodable.encode y, y, by simp [t, Encodable.encodek, hy]⟩
  let g := fun x => (Nat.rfindOpt (t x)).get (hdom x)
  have hmem (x : X) : g x ∈ Nat.rfindOpt (t x) := Part.get_mem (hdom x)
  refine ⟨g, (Partrec.rfindOpt ht.to_comp).of_eq_tot hmem, ?_⟩
  intro x
  obtain ⟨n,hn⟩ := Nat.rfindOpt_spec (hmem x)
  unfold t at hn
  cases hd : (Encodable.decode (α := Y) n) with
  | none => simp [hd] at hn
  | some y =>
    by_cases hp' : P x y
    · have e : g x = y := by simpa [hd,hp',eq_comm] using hn
      rw [e]
      exact hp'
    · simp [hd,hp'] at hn

private theorem dot_pr {X : Type} [Primcodable X] (y : X → ℕ → ℤ) (hy : Primrec₂ y) :
    Primrec₂ (fun z : (X × List ℤ) × ℕ => fun k : ℕ =>
       ∑ i ∈ Finset.range k, z.1.2.getD i 0 * y z.1.1 (z.2+i)) := by
  have h : Primrec₂ (fun (z : (X × List ℤ) × ℕ) (p : ℕ × ℤ) =>
      p.2 + z.1.2.getD p.1 0 * y z.1.1 (z.2+p.1)) :=
    (pr_zadd.comp (snd.comp snd) (pr_zmul.comp
      ((list_getD 0).comp (snd.comp (fst.comp fst)) (fst.comp snd))
      (hy.comp (fst.comp (fst.comp fst)) (nat_add.comp (snd.comp fst) (fst.comp snd))))).to₂
  refine (nat_rec (const (0 : ℤ)) h).of_eq fun z k => ?_
  induction k with
  | zero => simp
  | succ k ih => simp only [ih, Finset.sum_range_succ]

theorem search {X : Type} [Primcodable X] (m : X → ℕ) (hm : Primrec m)
    (y : X → ℕ → ℤ) (hy : Primrec₂ y)
    (hex : ∀ x, ∃ c : List ℤ, c.length = m x ∧ ∀ n,
      y x (n+c.length) = ∑ i ∈ Finset.range c.length, c.getD i 0 * y x (n+i)) :
    ∃ f : X → List ℤ × List ℤ, Computable f ∧ ∀ x,
      (f x).1.length = m x ∧ (f x).2.length = m x ∧
      (∀ i < m x, y x i = (f x).2.getD i 0) ∧
      (∀ n < m x, y x (n+(f x).1.length) =
        ∑ i ∈ Finset.range (f x).1.length, (f x).1.getD i 0 * y x (n+i)) := by
  let P (x : X) (c : List ℤ) := c.length = m x ∧
    ∀ n < m x, y x (n+c.length) = ∑ i ∈ Finset.range c.length, c.getD i 0 * y x (n+i)
  have hrec : PrimrecRel (fun (z : X × List ℤ) (n : ℕ) =>
      y z.1 (n+z.2.length) =
        ∑ i ∈ Finset.range z.2.length, z.2.getD i 0 * y z.1 (n+i)) :=
    Primrec.eq.comp (hy.comp (fst.comp fst) (nat_add.comp snd (list_length.comp (snd.comp fst))))
      ((dot_pr y hy).comp Primrec.id (list_length.comp (snd.comp fst)))
  have hp : PrimrecRel P := by
    refine (Primrec.eq.comp (list_length.comp snd) (hm.comp fst)).and ?_
    exact (hrec.swap.forall_mem_list.comp (list_range.comp (hm.comp fst)) Primrec.id).of_eq
      (fun z => by simp [Function.swap])
  obtain ⟨g,hg,hg'⟩ := pick P hp (fun x => by
    obtain ⟨c,hc,hx⟩ := hex x
    exact ⟨c,hc,fun n _ => hx n⟩)
  let u := fun x => (List.range (m x)).map (y x)
  have hu : Primrec u := list_map (list_range.comp hm) hy
  refine ⟨fun x => (g x,u x), hg.pair hu.to_comp, fun x => ⟨(hg' x).1, by simp [u], ?_, (hg' x).2⟩⟩
  intro i hi
  simp [u, List.getD, hi]

end Od13
