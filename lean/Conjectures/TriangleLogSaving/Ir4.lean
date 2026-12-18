import Mathlib
namespace IRLift
open Finset

lemma avoid (S : Finset ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i ≤ 2*S.card, ∀ j ≤ 2*S.card, f i = f j → i = j)
    (hg : ∀ i ≤ 2*S.card, ∀ j ≤ 2*S.card, g i = g j → i = j) :
    ∃ i ≤ 2*S.card, f i ∉ S ∧ g i ∉ S := by
  let I := range (2*S.card+1)
  have bound (a : ℕ → ℕ) (ha : ∀ i ≤ 2*S.card, ∀ j ≤ 2*S.card, a i = a j → i = j) :
      (I.filter fun i => a i ∈ S).card ≤ S.card := by
    apply card_le_card_of_injOn a
    · exact fun i hi => (mem_filter.mp hi).2
    · intro i hi j hj e
      exact ha i (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1))
        j (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)) e
  by_contra! bad
  have sub : I ⊆ (I.filter fun i => f i ∈ S) ∪ (I.filter fun i => g i ∈ S) := by
    intro i hi
    by_cases e : f i ∈ S
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hi,e⟩))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨hi,bad i (Nat.le_of_lt_succ (mem_range.mp hi)) e⟩))
  have h := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (bound f hf) (bound g hg)))
  simp only [I,card_range] at h
  omega

lemma spread (F : ℕ → ℝ) (N : ℕ) (r : ℝ)
    (step : ∀ i, i+1 ≤ N → |F (i+1)-F i| ≤ r)
    (i d : ℕ) (hi : i+d ≤ N) : |F (i+d)-F i| ≤ d*r := by
  induction d with
  | zero => simp
  | succ d ih =>
    refine (abs_sub_le _ (F (i+d)) _).trans ?_
    push_cast
    rw [add_mul,one_mul,add_comm ((d:ℝ)*r)]
    exact add_le_add (step (i+d) hi) (ih (by omega))

lemma bend (D : ℕ → ℝ) (N : ℕ) (B : ℝ)
    (h : ∀ k : ℕ, k+2 ≤ N → |D (k+2)-2*D (k+1)+D k| ≤ 1/B^2)
    (i d : ℕ) (hi : i+d+d ≤ N) (hd : (d:ℝ)*5 ≤ B) (hb : 16 ≤ B) :
    |D (i+d+d)-2*D (i+d)+D i| ≤ 1/10 := by
  let F := fun k => D (k+1)-D k
  have step : ∀ k, k+1 ≤ N-1 → |F (k+1)-F k| ≤ 1/B^2 := by
    intro k hk
    unfold F
    rw [show D (k+1+1)-D (k+1)-(D (k+1)-D k) = D (k+2)-2*D (k+1)+D k by ring]
    exact h k (by omega)
  let G := fun k => D (k+d)-D k
  have step' : ∀ k, k+1 ≤ N-d → |G (k+1)-G k| ≤ d*(1/B^2) := by
    intro k hk
    have t := spread F (N-1) _ step k d (by omega)
    unfold G
    rw [show k+1+d=k+d+1 by omega]
    unfold F at t
    convert t using 2
    ring
  have t := spread G (N-d) _ step' i d (by omega)
  unfold G at t
  rw [show D (i+d+d)-2*D (i+d)+D i = D (i+d+d)-D (i+d)-(D (i+d)-D i) by ring]
  refine t.trans ?_
  have bp : 0 < B := by linarith
  field_simp
  nlinarith [pow_le_pow_left₀ (by positivity) hd 2]

end IRLift


theorem Conjectures.TriangleLogSaving.Ir4 : (∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (B : ℝ) (D : ℕ → ℝ) (S : Finset ℕ),
 16 ≤ B → B ≤ (N:ℝ) →
 (∀ k : ℕ, k+1 ≤ N → |D (k+1)-D k| ≤ 3) →
 (∀ k : ℕ, k+2 ≤ N → |D (k+2)-2*D (k+1)+D k| ≤ 1/B^2) →
 (∀ k : ℕ, k ≤ N → k ∉ S → ∃ n : ℤ, |D k-2*Real.pi*n| ≤ 1/10) →
 (S.card:ℝ) < c*B →
 ∃ n : ℤ, ∀ k : ℕ, k ≤ N → k ∉ S → |D k-2*Real.pi*n| ≤ 1/10) := by
  refine ⟨1/10,by norm_num,?_⟩
  intro N B D S hb hn h1 h2 good small
  have size : 8*S.card ≤ N := by
    have : (8:ℝ)*S.card ≤ N := by linarith
    exact_mod_cast this
  have fit (d : ℕ) (hd : d ≤ 2*S.card) : (d:ℝ)*5 ≤ B := by
    have : (d:ℝ) ≤ 2*S.card := by exact_mod_cast hd
    linarith
  have localize (k : ℕ) (hk : k ≤ N) : ∃ n : ℤ, |D k-2*Real.pi*n| ≤ 1/2 := by
    by_cases room : k+4*S.card ≤ N
    · obtain ⟨d,hd,u,v⟩ := IRLift.avoid S (fun i => k+i) (fun i => k+i+i)
        (by intros; omega) (by intros; omega)
      obtain ⟨m,hm⟩ := good (k+d) (by omega) u
      obtain ⟨n,h⟩ := good (k+d+d) (by omega) v
      have t := IRLift.bend D N B h2 k d (by omega) (fit d hd) hb
      refine ⟨2*m-n,?_⟩
      push_cast
      rw [abs_le]
      constructor <;> linarith [abs_le.mp hm,abs_le.mp h,abs_le.mp t]
    · obtain ⟨d,hd,u,v⟩ := IRLift.avoid S (fun i => k-i) (fun i => k-i-i)
        (by intros; omega) (by intros; omega)
      obtain ⟨m,hm⟩ := good (k-d) (by omega) u
      obtain ⟨n,h⟩ := good (k-d-d) (by omega) v
      have t := IRLift.bend D N B h2 (k-d-d) d (by omega) (fit d hd) hb
      rw [show k-d-d+d=k-d by omega,show k-d+d=k by omega] at t
      refine ⟨2*m-n,?_⟩
      push_cast
      rw [abs_le]
      constructor <;> linarith [abs_le.mp hm,abs_le.mp h,abs_le.mp t]
  have unique (x y : ℝ) (m n : ℤ) (hx : |x-2*Real.pi*m| ≤ 1/2)
      (hy : |y-2*Real.pi*n| ≤ 1/2) (e : |x-y| ≤ 3) : m = n := by
    have sep (a b : ℤ) (lt : a < b) : 6 < 2*Real.pi*b-2*Real.pi*a := by
      have ge : (a:ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
      nlinarith [Real.pi_gt_three]
    rcases lt_trichotomy m n with h|h|h
    · linarith [sep m n h,abs_le.mp hx,abs_le.mp hy,abs_le.mp e]
    · exact h
    · linarith [sep n m h,abs_le.mp hx,abs_le.mp hy,abs_le.mp e]
  obtain ⟨n,h⟩ := localize 0 (by omega)
  have allk (k : ℕ) (hk : k ≤ N) : |D k-2*Real.pi*n| ≤ 1/2 := by
    induction k with
    | zero => exact h
    | succ k ih =>
      obtain ⟨m,hm⟩ := localize (k+1) hk
      rw [← unique _ _ m n hm (ih (by omega)) (h1 k hk)]
      exact hm
  refine ⟨n,?_⟩
  intro k hk hS
  obtain ⟨m,hm⟩ := good k hk hS
  rw [← unique (D k) (D k) m n (by linarith) (allk k hk) (by norm_num)]
  exact hm


