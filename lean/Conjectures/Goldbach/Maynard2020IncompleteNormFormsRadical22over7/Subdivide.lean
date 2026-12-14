import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.BooleanCells

namespace RadicalSieve.Mesh
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

def extendRecord (l k : ℕ) := l ||| 2^k

theorem extend_marks {L : ℕ → Bool} {k l h : ℕ} (hm : marks m l h L) :
    (L k = true → marks m (extendRecord l k) h L) ∧
    (L k = false → marks m l (extendRecord h k) L) := by
  constructor
  · intro hk j hj
    refine ⟨?_,(hm j hj).2⟩
    intro ht
    rw [extendRecord,Nat.testBit_or,Bool.or_eq_true] at ht
    rcases ht with ht|ht
    · exact (hm j hj).1 ht
    by_cases h' : k=j
    · rwa [← h']
    simp [Nat.testBit_two_pow_of_ne h'] at ht
  · intro hk j hj
    refine ⟨(hm j hj).1,?_⟩
    intro ht
    rw [extendRecord,Nat.testBit_or,Bool.or_eq_true] at ht
    rcases ht with ht|ht
    · exact (hm j hj).2 ht
    by_cases h' : k=j
    · rwa [← h']
    simp [Nat.testBit_two_pow_of_ne h'] at ht

def state (R : List Row) (l h : ℕ) (x : Fin m → ℕ) (y : ℝ) :=
  (∑ i, x i = whole*stepCount) ∧ (∀ i, 0<x i) ∧ stage R x ∧ admissible x y l h

theorem fork_state {R : List Row} {l h k : ℕ} {x : Fin m → ℕ} {y : ℝ}
    (h₁ : state R l h x y) (hk : k<2^m) :
    state (branchRow k true :: R) (extendRecord l k) h x y ∨
      state (branchRow k false :: R) l (extendRecord h k) x y := by
  obtain ⟨hx,hg,hs,L,hm,hr,he⟩ := h₁
  have h' := hr k hk
  cases e : L k
  · rw [e] at h'
    refine Or.inr ⟨hx,hg,?_,L,(extend_marks hm).2 e,hr,he⟩
    exact fun r hh => (List.mem_cons.mp hh).elim (fun hh => hh.symm ▸ h') (hs r)
  · rw [e] at h'
    refine Or.inl ⟨hx,hg,?_,L,(extend_marks hm).1 e,hr,he⟩
    exact fun r hh => (List.mem_cons.mp hh).elim (fun hh => hh.symm ▸ h') (hs r)

def twoWays (m : ℕ) (p q : Row) :=
  allN m (fun i => decide (p.rhs + q.rhs ≤ whole*(p.coef i+q.coef i)))

theorem part_state {R : List Row} {l h : ℕ} {x : Fin m → ℕ} {y : ℝ} {p q : Row}
    (h₁ : state R l h x y) (hc : twoWays m p q = true) :
    state (p :: R) l h x y ∨ state (q :: R) l h x y := by
  obtain ⟨hx,hg,hs,ha⟩ := h₁
  have h : accepts p x ∨ accepts q x := by
    have ht : (p.rhs+q.rhs)*(∑ i, x i) ≤ whole*(value p x+value q x) := by
      rw [value,value, ← sum_add_distrib,mul_sum,mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← add_mul,← mul_assoc]
      exact Nat.mul_le_mul_right _ (of_decide_eq_true (allN_spec hc j))
    rw [hx,mul_left_comm] at ht
    have hu := Nat.le_of_mul_le_mul_left ht (show 0<whole by decide)
    rw [add_mul] at hu
    unfold accepts
    omega
  rcases h with h|h
  · exact Or.inl ⟨hx,hg,fun r hh => (List.mem_cons.mp hh).elim
      (fun he => he.symm ▸ h) (hs r),ha⟩
  · exact Or.inr ⟨hx,hg,fun r hh => (List.mem_cons.mp hh).elim
      (fun he => he.symm ▸ h) (hs r),ha⟩

def covers (m : ℕ) (R : List Row) (l h b : ℕ) :=
  ∀ (s : Finset (Fin m → ℕ)) (f : (Fin m → ℕ) → ℝ),
    (∀ x ∈ s, state R l h x (f x)) → budget s f b

theorem covers_union {R R' R'' : List Row} {l h l' h' l'' h'' b c : ℕ}
    (hs : ∀ (x : Fin m → ℕ) (y : ℝ), state R l h x y →
      state R' l' h' x y ∨ state R'' l'' h'' x y)
    (hp : covers m R' l' h' b) (hq : covers m R'' l'' h'' c) :
    covers m R l h (b+c) := by
  intro s f ht
  let S := fun x => state R' l' h' x (f x)
  have h₁ := hp (s.filter S) f fun x hx => (mem_filter.mp hx).2
  have h₂ := hq (s.filter (fun x => ¬ S x)) f fun x hx =>
    (hs x _ (ht x (mem_filter.mp hx).1)).resolve_left (mem_filter.mp hx).2
  unfold budget at *
  rw [Nat.cast_add, ← sum_filter_add_sum_filter_not s S, mul_add]
  exact add_le_add h₁ h₂

end
end RadicalSieve.Mesh
