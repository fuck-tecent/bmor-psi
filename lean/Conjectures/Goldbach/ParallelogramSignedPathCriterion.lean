import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.ParallelogramSignedPathCriterion : (by
  classical
  exact
    let edge := fun u v : ℕ × Bool =>
      u.2 ≠ v.2 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ p ∧
        ((u.1 = p+q ∧ v.1 = p-q) ∨ (v.1 = p+q ∧ u.1 = p-q))
    let path := Relation.ReflTransGen edge
    ∀ m : ℕ, 2 ≤ m →
      ((∀ f : ℕ → ℤ, (∀ p : ℕ, p.Prime → f p = (p:ℤ)^2) →
        (∀ k < m, f (2*k) = ((2*k:ℕ):ℤ)^2) →
        (∀ p q : ℕ, p.Prime → q.Prime → q ≤ p →
          f (p+q) + f (p-q) = 2*f p + 2*f q) →
        f (2*m) = ((2*m:ℕ):ℤ)^2) ↔
      (path (2*m,false) (2*m,true) ∨
        ∃ n : ℕ, ∃ b : Bool, path (2*m,false) (n,b) ∧
          (n.Prime ∨ ∃ k < m, n = 2*k)))) := by
  classical
  intro edge path m hm
  have sq (p q : ℕ) (h : q ≤ p) :
      ((↑(p+q : ℕ) : ℤ)^2 + (↑(p-q : ℕ) : ℤ)^2) = 2*(p:ℤ)^2 + 2*(q:ℤ)^2 := by
    rw [Nat.cast_add, Nat.cast_sub h]
    ring
  constructor
  · intro H
    by_contra bad
    have no := mt Or.inl bad
    have avoid := mt Or.inr bad
    let r := fun n b => path (2*m,false) (n,b)
    let d := fun n => (if r n false then (1:ℤ) else 0) - (if r n true then (1:ℤ) else 0)
    have zero (n : ℕ) (hn : n.Prime ∨ ∃ k < m, n = 2*k) : d n = 0 := by
      have nr (b : Bool) : ¬ r n b := fun h => avoid ⟨n,b,h,hn⟩
      simp [d, nr]
    let f := fun n : ℕ => (n:ℤ)^2 + d n
    have fp (p : ℕ) (hp : p.Prime) : f p = (p:ℤ)^2 := by
      simp [f, zero p (.inl hp)]
    have he := H f fp (fun k hk => by simp [f, zero (2*k) (.inr ⟨k,hk,rfl⟩)]) (by
      intro p q hp hq h
      rw [fp p hp, fp q hq]
      have sw (a b : Bool) (ab : a ≠ b) : r (p+q) a ↔ r (p-q) b :=
        ⟨fun t => Relation.ReflTransGen.tail t
          (show edge (p+q,a) (p-q,b) from ⟨ab,p,q,hp,hq,h,.inl ⟨rfl,rfl⟩⟩),
         fun t => Relation.ReflTransGen.tail t
          (show edge (p-q,b) (p+q,a) from ⟨ab.symm,p,q,hp,hq,h,.inr ⟨rfl,rfl⟩⟩)⟩
      simp only [f,d,sw false true (by decide),sw true false (by decide)]
      linear_combination sq p q h)
    have yes : r (2*m) false := Relation.ReflTransGen.refl
    have nt : ¬ r (2*m) true := no
    simp [f,d,yes,nt] at he
  · intro H f fp fk fe
    let d := fun n : ℕ => f n - (n:ℤ)^2
    have inv (x : ℕ × Bool) (t : path (2*m,false) x) :
        d x.1 = if x.2 then -d (2*m) else d (2*m) := by
      change Relation.ReflTransGen edge _ _ at t
      induction t with
      | refl => rfl
      | @tail u v t e ih =>
        obtain ⟨ne,p,q,hp,hq,h,alt⟩ := e
        have eq : d (p+q) + d (p-q) = 0 := by
          have a := fe p q hp hq h
          rw [fp p hp, fp q hq] at a
          unfold d
          linear_combination a - sq p q h
        have z : d u.1 + d v.1 = 0 := by
          rcases alt with ⟨a,b⟩ | ⟨a,b⟩
          · rwa [a,b]
          · rwa [a,b,add_comm]
        cases hu : u.2 <;> cases hv : v.2 <;> simp [hu,hv] at ne ih ⊢ <;> omega
    suffices d (2*m) = 0 from sub_eq_zero.mp this
    rcases H with t | ⟨n,b,t,hn⟩
    · have a : d (2*m) = -d (2*m) := inv _ t
      omega
    · have z : d n = 0 := by
        rcases hn with hp | ⟨k,hk,rfl⟩
        · exact sub_eq_zero.mpr (fp n hp)
        · exact sub_eq_zero.mpr (fk k hk)
      have a := inv _ t
      cases b <;> simp [z] at a <;> omega
