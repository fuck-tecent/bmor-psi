import Mathlib

namespace QDX3

open Finset

section generic
variable {α : Type*} [Fintype α]

lemma sum_cons (k : ℕ) (F : (Fin (k+1) → α) → ℝ) :
    ∑ z, F z = ∑ a, ∑ t : Fin k → α, F (Fin.cons a t) := by
  rw [← (Fin.consEquiv (fun _ => α)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma sum_prod_eq (w : α → ℝ) (b : ℕ) :
    ∑ z : Fin b → α, ∏ i, w (z i) = (∑ a, w a) ^ b := by
  rw [← Fintype.prod_sum (fun (_ : Fin b) (a : α) => w a)]
  simp

lemma var_lemma (w ψ : α → ℝ) (μ : ℝ) (hw : ∑ a, w a = 1)
    (hμ : ∑ a, w a * (ψ a - μ) = 0) (b : ℕ) :
    ∑ z : Fin b → α, (∏ i, w (z i)) * (∑ i, (ψ (z i) - μ)) ^ 2
      = b * ∑ a, w a * (ψ a - μ) ^ 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_cons]
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have h1 := sum_prod_eq w b
    rw [hw, one_pow] at h1
    have e : ∀ a, ∑ t : Fin b → α, w a * (∏ i, w (t i)) *
        ((ψ a - μ) + ∑ i, (ψ (t i) - μ)) ^ 2
        = w a * (ψ a - μ) ^ 2 * (∑ t : Fin b → α, ∏ i, w (t i))
          + (w a * (ψ a - μ)) * (2 * ∑ t : Fin b → α, (∏ i, w (t i)) * ∑ i, (ψ (t i) - μ))
          + w a * (∑ t : Fin b → α, (∏ i, w (t i)) * (∑ i, (ψ (t i) - μ)) ^ 2) := by
      intro a
      rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl; intro t _; ring
    simp only [e, sum_add_distrib, ← sum_mul, h1, ih, hμ, hw]
    push_cast; ring

lemma hybrid {β : Type*} (u v : α → ℝ) (hu : ∀ a, 0 ≤ u a) (hv : ∀ a, 0 ≤ v a)
    (hsu : ∑ a, u a = 1) (hsv : ∑ a, v a = 1) (π : α → β) (ε : ℝ)
    (hε : ∀ G : β → ℝ, (∀ y, 0 ≤ G y ∧ G y ≤ 1) → |∑ a, (u a - v a) * G (π a)| ≤ ε)
    (b : ℕ) : ∀ F : (Fin b → β) → ℝ, (∀ y, 0 ≤ F y ∧ F y ≤ 1) →
      |∑ z : Fin b → α, (∏ i, u (z i) - ∏ i, v (z i)) * F (fun i => π (z i))| ≤ b * ε := by
  induction b with
  | zero => intro F _; simp
  | succ b ih =>
    intro F hF
    rw [sum_cons]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hc : ∀ a (t : Fin b → α), (fun i => π ((Fin.cons a t : Fin (b+1) → α) i))
        = (Fin.cons (π a) (fun i => π (t i)) : Fin (b+1) → β) := by
      intro a t; funext i; refine Fin.cases ?_ ?_ i <;> simp
    simp only [hc]
    have e : ∀ a (t : Fin b → α), (u a * ∏ i, u (t i) - v a * ∏ i, v (t i)) *
        F (Fin.cons (π a) (fun i => π (t i)) : Fin (b+1) → β)
        = (u a - v a) * ((∏ i, v (t i)) * F (Fin.cons (π a) (fun i => π (t i)) : Fin (b+1) → β))
          + u a * ((∏ i, u (t i) - ∏ i, v (t i)) *
            F (Fin.cons (π a) (fun i => π (t i)) : Fin (b+1) → β)) := by
      intros; ring
    simp only [e, sum_add_distrib]
    have h1 : |∑ a, ∑ t : Fin b → α, (u a - v a) * ((∏ i, v (t i)) *
        F (Fin.cons (π a) (fun i => π (t i)) : Fin (b+1) → β))| ≤ ε := by
      rw [sum_comm]
      have : ∀ t : Fin b → α, ∑ a, (u a - v a) * ((∏ i, v (t i)) *
          F (Fin.cons (π a) (fun i => π (t i)) : Fin (b+1) → β))
          = (∏ i, v (t i)) * ∑ a, (u a - v a) *
            F (Fin.cons (π a) (fun i => π (t i)) : Fin (b+1) → β) := by
        intro t; rw [mul_sum]; apply sum_congr rfl; intros; ring
      simp only [this]
      calc _ ≤ ∑ t : Fin b → α, |(∏ i, v (t i)) * ∑ a, (u a - v a) *
              F (Fin.cons (π a) (fun i => π (t i)) : Fin (b+1) → β)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ t : Fin b → α, (∏ i, v (t i)) * ε := by
          apply sum_le_sum; intro t _
          rw [abs_mul, abs_of_nonneg (prod_nonneg fun i _ => hv _)]
          apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => hv _)
          exact hε (fun y => F (Fin.cons y (fun i => π (t i)) : Fin (b+1) → β)) (fun y => hF _)
        _ = ε := by rw [← sum_mul, sum_prod_eq, hsv, one_pow, one_mul]
    have h2 : |∑ a, ∑ t : Fin b → α, u a * ((∏ i, u (t i) - ∏ i, v (t i)) *
        F (Fin.cons (π a) (fun i => π (t i)) : Fin (b+1) → β))| ≤ b * ε := by
      calc _ ≤ ∑ a, |∑ t : Fin b → α, u a * ((∏ i, u (t i) - ∏ i, v (t i)) *
              F (Fin.cons (π a) (fun i => π (t i)) : Fin (b+1) → β))| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ a, u a * (b * ε) := by
          apply sum_le_sum; intro a _
          rw [← mul_sum, abs_mul, abs_of_nonneg (hu a)]
          apply mul_le_mul_of_nonneg_left _ (hu a)
          exact ih (fun s => F (Fin.cons (π a) s : Fin (b+1) → β)) (fun y => hF _)
        _ = b * ε := by rw [← sum_mul, hsu, one_mul]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ ε + b * ε := add_le_add h1 h2
      _ = ((b+1:ℕ):ℝ) * ε := by push_cast; ring

end generic


section counting

def cnt {n : ℕ} (v : Fin n → Bool) : ℕ := ∑ l, if v l then 1 else 0

lemma cnt_cons {n : ℕ} (b : Bool) (v : Fin n → Bool) :
    cnt (Fin.cons b v : Fin (n+1) → Bool) = (if b then 1 else 0) + cnt v := by
  simp only [cnt, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

lemma pascal_sum (n : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ range (n+2), ((n+1).choose x : ℝ) * f x
      = ∑ x ∈ range (n+1), (n.choose x : ℝ) * (f x + f (x+1)) := by
  rw [sum_range_succ' _ (n+1)]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, sum_add_distrib, Nat.choose_zero_right,
    mul_add]
  have h1 : ∑ x ∈ range (n+1), (n.choose x : ℝ) * f x
      = ∑ x ∈ range (n+1), (n.choose (x+1) : ℝ) * f (x+1) + f 0 := by
    rw [sum_range_succ', sum_range_succ (fun x => (n.choose (x+1) : ℝ) * f (x+1)) n]
    simp [Nat.choose_succ_self]
  rw [h1]; push_cast; ring

lemma S1 (n : ℕ) : ∀ f : ℕ → ℝ, ∑ v : Fin n → Bool, f (cnt v)
    = ∑ x ∈ range (n+1), (n.choose x : ℝ) * f x := by
  induction n with
  | zero => intro f; simp [cnt]
  | succ n ih =>
    intro f
    rw [sum_cons, pascal_sum, Fintype.sum_bool]
    simp only [cnt_cons, ite_true, ite_false, zero_add, Bool.false_eq_true]
    rw [ih, ih (fun x => f (1 + x)), ← sum_add_distrib]
    apply sum_congr rfl; intro x _; rw [add_comm 1 x]; ring

lemma count_eq (n x : ℕ) :
    ∑ v : Fin n → Bool, (if cnt v = x then (1:ℝ) else 0) = (n.choose x : ℝ) := by
  rw [S1 n (fun u => if u = x then (1:ℝ) else 0)]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range]
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma count_eq' (n x : ℕ) :
    ∑ v : Fin n → Bool, (if cnt v + 1 = x then (1:ℝ) else 0)
      = if x = 0 then 0 else (n.choose (x-1) : ℝ) := by
  rw [S1 n (fun u => if u + 1 = x then (1:ℝ) else 0)]
  rcases Nat.eq_zero_or_pos x with hx | hx
  · subst hx; simp
  · rw [if_neg (by omega)]
    have : ∀ u, (u + 1 = x) ↔ (u = x - 1) := fun u => by omega
    simp only [this, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range]
    split_ifs with h
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma GC {V : Type*} [Fintype V] (k N : ℕ) (c : V → ℕ) (hc : ∀ v, c v < N)
    (Ψ : (Fin k → ℕ) → ℝ) :
    ∑ ω : Fin k → V, Ψ (fun j => c (ω j)) = ∑ z : Fin k → Fin N,
      (∏ j, ∑ v, if c v = (z j : ℕ) then (1:ℝ) else 0) * Ψ (fun j => (z j : ℕ)) := by
  have step1 : ∀ ω : Fin k → V, Ψ (fun j => c (ω j)) = ∑ z : Fin k → Fin N,
      (∏ j, if c (ω j) = (z j : ℕ) then (1:ℝ) else 0) * Ψ (fun j => (z j : ℕ)) := by
    intro ω
    rw [Finset.sum_eq_single (fun j => (⟨c (ω j), hc _⟩ : Fin N))]
    · simp
    · intro z _ hz
      have : ¬ ∀ j, c (ω j) = (z j : ℕ) := fun h => hz (funext fun j => Fin.ext (h j).symm)
      rw [Fintype.prod_boole, if_neg this, zero_mul]
    · simp
  simp_rw [step1]
  rw [sum_comm]
  apply sum_congr rfl; intro z _
  rw [← sum_mul, Fintype.prod_sum]

end counting

section twist

def sg (b : Bool) : ℝ := if b then -1 else 1
def bv (b : Bool) : ℤ := if b then 1 else 0
def col {k : ℕ} (c : Fin k → Bool) : Fin k → ℤ := fun j => bv (c j)

noncomputable def T {k : ℕ} (i0 : Fin k) (F : (Fin k → ℤ) → ℝ) (y : Fin k → ℤ) : ℝ :=
  ((2:ℝ)^k)⁻¹ * ∑ c : Fin k → Bool, sg (c i0) * F (y + col c)

lemma T_iter {k : ℕ} (i0 : Fin k) (n : ℕ) : ∀ (F : (Fin k → ℤ) → ℝ) (y : Fin k → ℤ),
    (T i0)^[n] F y = ((2:ℝ)^k)⁻¹ ^ n * ∑ ω : Fin n → Fin k → Bool,
      (∏ l, sg (ω l i0)) * F (y + ∑ l, col (ω l)) := by
  induction n with
  | zero => intro F y; simp
  | succ n ih =>
    intro F y
    rw [Function.iterate_succ_apply']
    simp only [T, ih]
    rw [sum_cons]
    simp only [mul_sum]
    apply sum_congr rfl; intro c _
    apply sum_congr rfl; intro ω _
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [add_assoc]; ring

lemma sum_col {k n : ℕ} (ω : Fin n → Fin k → Bool) :
    ∑ l, col (ω l) = fun j => ((cnt (fun l => ω l j) : ℕ) : ℤ) := by
  funext j
  simp only [Finset.sum_apply, col, bv, cnt]
  push_cast; rfl

lemma prod_sg {n : ℕ} (v : Fin n → Bool) : ∏ l, sg (v l) = (-1:ℝ) ^ (cnt v) := by
  rw [cnt, ← prod_pow_eq_pow_sum]
  apply prod_congr rfl; intro l _
  cases v l <;> simp [sg]

lemma T_link {k : ℕ} (i0 : Fin k) (n N : ℕ) (hN : n < N) (F : (Fin k → ℤ) → ℝ)
    (y : Fin k → ℤ) :
    (T i0)^[n] F y = ((2:ℝ)^k)⁻¹ ^ n * ∑ z : Fin k → Fin N, (∏ j, (n.choose (z j) : ℝ)) *
      ((-1:ℝ) ^ ((z i0 : ℕ)) * F (y + fun j => ((z j : ℕ) : ℤ))) := by
  rw [T_iter]
  congr 1
  have e1 : ∀ ω : Fin n → Fin k → Bool, (∏ l, sg (ω l i0)) * F (y + ∑ l, col (ω l))
      = (fun z : Fin k → ℕ => (-1:ℝ) ^ (z i0) * F (y + fun j => ((z j : ℕ) : ℤ)))
          (fun j => cnt (fun l => ω l j)) := by
    intro ω; simp only [sum_col, prod_sg]
  simp_rw [e1]
  rw [← (Equiv.piComm (fun (_ : Fin n) (_ : Fin k) => Bool)).symm.sum_comp]
  have hc : ∀ v : Fin n → Bool, cnt v < N := by
    intro v
    have : cnt v ≤ n := by
      unfold cnt
      calc (∑ l, if v l then 1 else 0) ≤ ∑ _l : Fin n, 1 := sum_le_sum (fun l _ => by split_ifs <;> simp)
        _ = n := by simp
    omega
  have := GC k N (cnt (n := n)) hc (fun z : Fin k → ℕ => (-1:ℝ) ^ (z i0) * F (y + fun j => ((z j : ℕ) : ℤ)))
  simp only [count_eq] at this
  convert this using 2 with x
  rfl

end twist

section cosprod

lemma cosprod (m : ℕ) (P : Fin (m+1) → ℝ) (c : Fin (m+1) → ℝ)
    (hs : ∀ t : ℝ, ∑ i, P i * Real.sin (t * c i) = 0) (k : ℕ) : ∀ (a : Fin k → ℝ),
      (∑ g : Fin k → Fin (m+1), (∏ j, P (g j)) * Real.cos (∑ j, a j * c (g j))
        = ∏ j, ∑ i, P i * Real.cos (a j * c i)) ∧
      (∑ g : Fin k → Fin (m+1), (∏ j, P (g j)) * Real.sin (∑ j, a j * c (g j)) = 0) := by
  induction k with
  | zero => intro a; simp
  | succ k ih =>
    intro a
    obtain ⟨ih1, ih2⟩ := ih (fun j => a j.succ)
    rw [sum_cons, sum_cons]
    simp only [Fin.prod_univ_succ (n := k), Fin.sum_univ_succ (n := k), Fin.cons_zero,
      Fin.cons_succ, Real.cos_add, Real.sin_add]
    have hs0 := hs (a 0)
    constructor
    · have : ∀ x : Fin (m+1), ∑ t : Fin k → Fin (m+1), P x * (∏ j, P (t j)) *
          (Real.cos (a 0 * c x) * Real.cos (∑ j : Fin k, a j.succ * c (t j))
            - Real.sin (a 0 * c x) * Real.sin (∑ j : Fin k, a j.succ * c (t j)))
          = P x * Real.cos (a 0 * c x) * (∏ j : Fin k, ∑ i, P i * Real.cos (a j.succ * c i))
            - P x * Real.sin (a 0 * c x) * 0 := by
        intro x; rw [← ih1, ← ih2, mul_sum, mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl; intros; ring
      simp only [this, mul_zero, sub_zero, ← sum_mul]
    · have : ∀ x : Fin (m+1), ∑ t : Fin k → Fin (m+1), P x * (∏ j, P (t j)) *
          (Real.sin (a 0 * c x) * Real.cos (∑ j : Fin k, a j.succ * c (t j))
            + Real.cos (a 0 * c x) * Real.sin (∑ j : Fin k, a j.succ * c (t j)))
          = P x * Real.sin (a 0 * c x) * (∏ j : Fin k, ∑ i, P i * Real.cos (a j.succ * c i))
            + P x * Real.cos (a 0 * c x) * 0 := by
        intro x; rw [← ih1, ← ih2, mul_sum, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl; intros; ring
      simp only [this, mul_zero, add_zero, ← sum_mul, hs0, zero_mul]

end cosprod


section block

def diagInv {k : ℕ} (F : (Fin k → ℤ) → ℝ) : Prop := ∀ y, F (y + fun _ => 1) = F y

lemma T_bound {k : ℕ} (i0 : Fin k) (F : (Fin k → ℤ) → ℝ) (M : ℝ) (hF : ∀ y, |F y| ≤ M)
    (y : Fin k → ℤ) : |T i0 F y| ≤ M := by
  unfold T
  have h2 : (0:ℝ) < 2^k := by positivity
  rw [abs_mul, abs_of_pos (inv_pos.mpr h2)]
  calc (2^k:ℝ)⁻¹ * |∑ c : Fin k → Bool, sg (c i0) * F (y + col c)|
      ≤ (2^k:ℝ)⁻¹ * ∑ _c : Fin k → Bool, M := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr h2.le)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
        rw [abs_mul]
        have : |sg (c i0)| = 1 := by unfold sg; split_ifs <;> simp
        rw [this, one_mul]; exact hF _
    _ = M := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; field_simp

lemma T_diag {k : ℕ} (i0 : Fin k) (F : (Fin k → ℤ) → ℝ) (hF : diagInv F) : diagInv (T i0 F) := by
  intro y
  unfold T
  congr 1; apply sum_congr rfl; intro c _
  rw [add_right_comm, hF]

lemma iter_diag {k : ℕ} (i0 : Fin k) (n : ℕ) : ∀ F : (Fin k → ℤ) → ℝ, diagInv F →
    diagInv ((T i0)^[n] F) := by
  induction n with
  | zero => intro F h; simpa using h
  | succ n ih => intro F h; rw [Function.iterate_succ_apply']; exact T_diag i0 _ (ih F h)

lemma iter_bound {k : ℕ} (i0 : Fin k) (n : ℕ) : ∀ (F : (Fin k → ℤ) → ℝ) (M : ℝ),
    (∀ y, |F y| ≤ M) → ∀ y, |(T i0)^[n] F y| ≤ M := by
  induction n with
  | zero => intro F M h; simpa using h
  | succ n ih =>
    intro F M h y; rw [Function.iterate_succ_apply']; exact T_bound i0 _ M (ih F M h) y

lemma T_link' {k : ℕ} (i0 : Fin k) (n N : ℕ) (hN : n + 1 < N) (F : (Fin k → ℤ) → ℝ)
    (hd : diagInv F) (y : Fin k → ℤ) :
    (T i0)^[n] F y = ((2:ℝ)^k)⁻¹ ^ n * ∑ z : Fin k → Fin N,
      (∏ j, (if (z j : ℕ) = 0 then (0:ℝ) else (n.choose ((z j : ℕ) - 1) : ℝ))) *
      (-((-1:ℝ) ^ ((z i0 : ℕ)) * F (y + fun j => ((z j : ℕ) : ℤ)))) := by
  rw [T_iter]
  congr 1
  have e1 : ∀ ω : Fin n → Fin k → Bool, (∏ l, sg (ω l i0)) * F (y + ∑ l, col (ω l))
      = (fun z : Fin k → ℕ => -((-1:ℝ) ^ (z i0) * F (y + fun j => ((z j : ℕ) : ℤ))))
          (fun j => cnt (fun l => ω l j) + 1) := by
    intro ω
    simp only [sum_col, prod_sg]
    have : (y + fun j => (((cnt fun l => ω l j) + 1 : ℕ) : ℤ))
        = (y + fun j => ((cnt fun l => ω l j : ℕ) : ℤ)) + fun _ => 1 := by
      funext j; simp only [Pi.add_apply]; push_cast; ring
    rw [this, hd, pow_succ]; ring
  simp_rw [e1]
  rw [← (Equiv.piComm (fun (_ : Fin n) (_ : Fin k) => Bool)).symm.sum_comp]
  have hc : ∀ v : Fin n → Bool, cnt v + 1 < N := by
    intro v
    have : cnt v ≤ n := by
      unfold cnt
      calc (∑ l, if v l then 1 else 0) ≤ ∑ _l : Fin n, 1 := sum_le_sum (fun l _ => by split_ifs <;> simp)
        _ = n := by simp
    omega
  have := GC k N (fun v : Fin n → Bool => cnt v + 1) hc
    (fun z : Fin k → ℕ => -((-1:ℝ) ^ (z i0) * F (y + fun j => ((z j : ℕ) : ℤ))))
  simp only [count_eq'] at this
  convert this using 2 with x
  rfl

lemma hell (k N : ℕ) (α α' : Fin N → ℝ) (h0 : ∀ x, 0 ≤ α x) (h0' : ∀ x, 0 ≤ α' x)
    (h1 : ∑ x, α x = 1) (h1' : ∑ x, α' x = 1) (δ : ℝ)
    (hδ : 1 - δ ≤ ∑ x, √(α x) * √(α' x)) :
    (∑ z : Fin k → Fin N, |∏ j, α (z j) - ∏ j, α' (z j)|) ^ 2 ≤ 8 * k * δ := by
  set β := ∑ x, √(α x) * √(α' x) with hβ
  have hβ0 : 0 ≤ β := sum_nonneg fun x _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hβ1 : β ≤ 1 := by
    have : ∀ x, √(α x) * √(α' x) ≤ (α x + α' x) / 2 := by
      intro x
      have := Real.sq_sqrt (h0 x); have := Real.sq_sqrt (h0' x)
      nlinarith [sq_nonneg (√(α x) - √(α' x))]
    calc β ≤ ∑ x, (α x + α' x) / 2 := sum_le_sum fun x _ => this x
      _ = 1 := by rw [← sum_div, sum_add_distrib, h1, h1']; norm_num
  have sa : ∀ z : Fin k → Fin N, √(∏ j, α (z j)) = ∏ j, √(α (z j)) :=
    fun z => Real.sqrt_prod _ (fun j _ => h0 _)
  have sb : ∀ z : Fin k → Fin N, √(∏ j, α' (z j)) = ∏ j, √(α' (z j)) :=
    fun z => Real.sqrt_prod _ (fun j _ => h0' _)
  have pa : ∀ z : Fin k → Fin N, 0 ≤ ∏ j, α (z j) := fun z => prod_nonneg fun j _ => h0 _
  have pb : ∀ z : Fin k → Fin N, 0 ≤ ∏ j, α' (z j) := fun z => prod_nonneg fun j _ => h0' _
  have SA : ∑ z : Fin k → Fin N, ∏ j, α (z j) = 1 := by rw [sum_prod_eq, h1, one_pow]
  have SB : ∑ z : Fin k → Fin N, ∏ j, α' (z j) = 1 := by rw [sum_prod_eq, h1', one_pow]
  have BC : ∑ z : Fin k → Fin N, √(∏ j, α (z j)) * √(∏ j, α' (z j)) = β ^ k := by
    simp only [sa, sb, ← prod_mul_distrib]
    exact sum_prod_eq (fun x => √(α x) * √(α' x)) k
  have key : ∀ z : Fin k → Fin N, |∏ j, α (z j) - ∏ j, α' (z j)|
      = |√(∏ j, α (z j)) - √(∏ j, α' (z j))| * (√(∏ j, α (z j)) + √(∏ j, α' (z j))) := by
    intro z
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg (∏ j, α (z j)))
      (Real.sqrt_nonneg (∏ j, α' (z j)))), ← abs_mul]
    congr 1
    have := Real.sq_sqrt (pa z); have := Real.sq_sqrt (pb z)
    nlinarith
  simp only [key]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  have e1 : ∑ z : Fin k → Fin N, |√(∏ j, α (z j)) - √(∏ j, α' (z j))| ^ 2 = 2 - 2 * β ^ k := by
    have : ∀ z : Fin k → Fin N, |√(∏ j, α (z j)) - √(∏ j, α' (z j))| ^ 2
        = ∏ j, α (z j) + ∏ j, α' (z j) - 2 * (√(∏ j, α (z j)) * √(∏ j, α' (z j))) := by
      intro z; rw [sq_abs]
      have := Real.sq_sqrt (pa z); have := Real.sq_sqrt (pb z); nlinarith
    simp only [this, sum_sub_distrib, sum_add_distrib, ← mul_sum, SA, SB, BC]; ring
  have e2 : ∑ z : Fin k → Fin N, (√(∏ j, α (z j)) + √(∏ j, α' (z j))) ^ 2 = 2 + 2 * β ^ k := by
    have : ∀ z : Fin k → Fin N, (√(∏ j, α (z j)) + √(∏ j, α' (z j))) ^ 2
        = ∏ j, α (z j) + ∏ j, α' (z j) + 2 * (√(∏ j, α (z j)) * √(∏ j, α' (z j))) := by
      intro z
      have := Real.sq_sqrt (pa z); have := Real.sq_sqrt (pb z); nlinarith
    simp only [this, sum_add_distrib, ← mul_sum, SA, SB, BC]; ring
  rw [e1, e2]
  have hbk1 : β ^ k ≤ 1 := pow_le_one₀ hβ0 hβ1
  have hbk0 : 0 ≤ β ^ k := pow_nonneg hβ0 k
  have bern : 1 + (k:ℝ) * (β - 1) ≤ (1 + (β - 1)) ^ k := one_add_mul_le_pow (by linarith) k
  simp only [add_sub_cancel] at bern
  nlinarith

end block


section binom

lemma var_binom (n : ℕ) :
    ∑ x ∈ range (n+1), (n.choose x : ℝ) * ((n:ℝ) - 2 * x) ^ 2 = (n:ℝ) * 2 ^ n := by
  rw [← S1 n (fun x => ((n:ℝ) - 2 * x) ^ 2)]
  have hv := var_lemma (α := Bool) (fun _ => (1/2:ℝ)) sg 0
    (by norm_num [Fintype.sum_bool]) (by simp [Fintype.sum_bool, sg]) n
  simp only [sub_zero, prod_const, card_univ, Fintype.card_fin, Fintype.sum_bool, sg,
    ite_true, Bool.false_eq_true, ite_false] at hv
  have e : ∀ v : Fin n → Bool, ((n:ℝ) - 2 * (cnt v : ℕ)) = ∑ l, (if v l then (-1:ℝ) else 1) := by
    intro v
    have : ∑ l, (if v l then (-1:ℝ) else 1) = ∑ l : Fin n, ((1:ℝ) - 2 * (if v l then 1 else 0)) := by
      apply sum_congr rfl; intro l _; split_ifs <;> norm_num
    rw [this, sum_sub_distrib, ← mul_sum]; simp [cnt]
  simp only [e]
  rw [← mul_sum] at hv
  have h2 : ((1:ℝ)/2) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
  calc ∑ v : Fin n → Bool, (∑ l, if v l then (-1:ℝ) else 1) ^ 2
      = 2 ^ n * (((1:ℝ)/2) ^ n * ∑ v : Fin n → Bool, (∑ l, if v l then (-1:ℝ) else 1) ^ 2) := by
        rw [← mul_assoc, mul_comm ((2:ℝ)^n), h2, one_mul]
    _ = n * 2 ^ n := by rw [hv]; norm_num; ring

noncomputable def al (L : ℕ) (x : Fin (L+2)) : ℝ := (L.choose x : ℝ) / 2 ^ L
noncomputable def al' (L : ℕ) (x : Fin (L+2)) : ℝ :=
  (if (x : ℕ) = 0 then (0:ℝ) else (L.choose ((x : ℕ) - 1) : ℝ)) / 2 ^ L

lemma al_sum (L : ℕ) : ∑ x, al L x = 1 := by
  unfold al
  rw [← sum_div, Fin.sum_univ_eq_sum_range (fun x => (L.choose x : ℝ)) (L+2), sum_range_succ]
  rw [Nat.choose_succ_self]
  have := Nat.sum_range_choose L
  have h : (∑ x ∈ range (L+1), (L.choose x : ℝ)) = 2 ^ L := by exact_mod_cast this
  rw [h]; field_simp; simp

lemma al'_sum (L : ℕ) : ∑ x, al' L x = 1 := by
  unfold al'
  rw [← sum_div, Fin.sum_univ_eq_sum_range
    (fun x => if x = 0 then (0:ℝ) else (L.choose (x - 1) : ℝ)) (L+2), sum_range_succ']
  simp only [Nat.add_sub_cancel, add_eq_zero, one_ne_zero, and_false, ite_false, ite_true, add_zero]
  have := Nat.sum_range_choose L
  have h : (∑ x ∈ range (L+1), (L.choose x : ℝ)) = 2 ^ L := by exact_mod_cast this
  rw [h]; field_simp

lemma coord (L : ℕ) : 1 - 1 / ((L:ℝ) + 1) ≤ ∑ x, √(al L x) * √(al' L x) := by
  have h0 : ∀ x, 0 ≤ al L x := fun x => by unfold al; positivity
  have h0' : ∀ x, 0 ≤ al' L x := fun x => by unfold al'; split_ifs <;> positivity
  have hL1 : (0:ℝ) < (L:ℝ) + 1 := by positivity
  have h2L : (0:ℝ) < 2 ^ L := by positivity
  have pt : ∀ x : Fin (L+2), (√(al L x) - √(al' L x)) ^ 2
      ≤ ((L+1).choose x : ℝ) * (((L:ℝ) + 1) - 2 * (x : ℕ)) ^ 2 / (((L:ℝ) + 1) ^ 2 * 2 ^ L) := by
    intro x
    have hx : (x : ℕ) ≤ L + 1 := by omega
    set A : ℝ := (L.choose x : ℝ) with hA
    set B : ℝ := (if (x : ℕ) = 0 then (0:ℝ) else (L.choose ((x : ℕ) - 1) : ℝ)) with hB
    set S : ℝ := ((L+1).choose x : ℝ) with hS
    have hSpos : 0 < S := by rw [hS]; exact_mod_cast Nat.choose_pos hx
    have hAB : A + B = S := by
      rw [hA, hB, hS]
      rcases Nat.eq_zero_or_pos (x : ℕ) with h | h
      · rw [h]; simp
      · obtain ⟨x', hx'⟩ : ∃ x', (x : ℕ) = x' + 1 := ⟨(x : ℕ) - 1, by omega⟩
        rw [hx', if_neg (by omega), Nat.add_sub_cancel, Nat.choose_succ_succ]
        push_cast; ring
    have hAL : A * ((L:ℝ) + 1) = S * (((L:ℝ) + 1) - (x : ℕ)) := by
      rw [hA, hS]
      have := Nat.choose_mul_succ_eq L x
      have h' : ((L.choose x * (L + 1) : ℕ) : ℝ) = (((L + 1).choose x * (L + 1 - x) : ℕ) : ℝ) := by
        rw [this]
      push_cast [Nat.cast_sub hx] at h'
      linarith
    have hBL : B * ((L:ℝ) + 1) = S * (x : ℕ) := by
      rw [hB, hS]
      rcases Nat.eq_zero_or_pos (x : ℕ) with h | h
      · rw [h]; simp
      · obtain ⟨x', hx'⟩ : ∃ x', (x : ℕ) = x' + 1 := ⟨(x : ℕ) - 1, by omega⟩
        rw [hx', if_neg (by omega), Nat.add_sub_cancel]
        have := Nat.add_one_mul_choose_eq L x'
        have h' : (((L + 1) * L.choose x' : ℕ) : ℝ) = (((L + 1).choose (x' + 1) * (x' + 1) : ℕ) : ℝ) := by
          rw [this]
        push_cast at h' ⊢
        linarith
    have hD : (A - B) * ((L:ℝ) + 1) = S * (((L:ℝ) + 1) - 2 * (x : ℕ)) := by
      rw [sub_mul, hAL, hBL]; ring
    have hal : al L x = A / 2 ^ L := rfl
    have hal' : al' L x = B / 2 ^ L := rfl
    set u := √(al L x)
    set v := √(al' L x)
    have hu : 0 ≤ u := Real.sqrt_nonneg _
    have hv : 0 ≤ v := Real.sqrt_nonneg _
    have hu2 : u ^ 2 = A / 2 ^ L := by rw [Real.sq_sqrt (h0 x)]; exact hal
    have hv2 : v ^ 2 = B / 2 ^ L := by rw [Real.sq_sqrt (h0' x)]; exact hal'
    have h1 : (u - v) ^ 2 * (u ^ 2 + v ^ 2) ≤ (u ^ 2 - v ^ 2) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg (u - v)) (mul_nonneg hu hv)]
    rw [hu2, hv2, ← add_div, hAB, ← sub_div, div_pow] at h1
    have h3 : (u - v) ^ 2 * S ≤ (A - B) ^ 2 / 2 ^ L := by
      have e : (u - v) ^ 2 * (S / 2 ^ L) * 2 ^ L = (u - v) ^ 2 * S := by field_simp
      have e' : (A - B) ^ 2 / (2 ^ L) ^ 2 * 2 ^ L = (A - B) ^ 2 / 2 ^ L := by
        field_simp
      rw [← e, ← e']
      exact mul_le_mul_of_nonneg_right h1 h2L.le
    have hAB2 : (A - B) = S * (((L:ℝ) + 1) - 2 * (x : ℕ)) / ((L:ℝ) + 1) := by
      rw [eq_div_iff hL1.ne']; exact hD
    rw [hAB2, div_pow, mul_pow] at h3
    rw [le_div_iff₀ (by positivity)]
    have h4 : (u - v) ^ 2 * S * (((L:ℝ) + 1) ^ 2 * 2 ^ L)
        ≤ S ^ 2 * (((L:ℝ) + 1) - 2 * (x : ℕ)) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h3 (by positivity : (0:ℝ) ≤ ((L:ℝ) + 1) ^ 2 * 2 ^ L)
      convert this using 1
      field_simp
    have h5 : S * ((u - v) ^ 2 * (((L:ℝ) + 1) ^ 2 * 2 ^ L))
        ≤ S * (S * (((L:ℝ) + 1) - 2 * (x : ℕ)) ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left h5 hSpos
  have hsq : ∑ x : Fin (L+2), (√(al L x) - √(al' L x)) ^ 2
      = 2 - 2 * ∑ x, √(al L x) * √(al' L x) := by
    have : ∀ x : Fin (L+2), (√(al L x) - √(al' L x)) ^ 2
        = al L x + al' L x - 2 * (√(al L x) * √(al' L x)) := by
      intro x; have := Real.sq_sqrt (h0 x); have := Real.sq_sqrt (h0' x); nlinarith
    simp only [this, sum_sub_distrib, sum_add_distrib, ← mul_sum, al_sum, al'_sum]; ring
  have hR : ∑ x : Fin (L+2), ((L+1).choose x : ℝ) * (((L:ℝ) + 1) - 2 * (x : ℕ)) ^ 2
      / (((L:ℝ) + 1) ^ 2 * 2 ^ L) = 2 / ((L:ℝ) + 1) := by
    rw [← sum_div, Fin.sum_univ_eq_sum_range
      (fun x => ((L+1).choose x : ℝ) * (((L:ℝ) + 1) - 2 * x) ^ 2) (L+2)]
    have := var_binom (L+1)
    push_cast at this
    rw [this]; field_simp; ring
  have := sum_le_sum (fun x (_ : x ∈ (univ : Finset (Fin (L+2)))) => pt x)
  rw [hsq, hR] at this
  have e : 1 - 1 / ((L:ℝ) + 1) = (2 - 2 / ((L:ℝ) + 1)) / 2 := by ring
  rw [e]; linarith

lemma block {k : ℕ} (i0 : Fin k) (L : ℕ) (hL : 8 * k ≤ L + 1) (F : (Fin k → ℤ) → ℝ)
    (hd : diagInv F) (M : ℝ) (hM : ∀ y, |F y| ≤ M) (y : Fin k → ℤ) :
    |(T i0)^[L] F y| ≤ M / 2 := by
  have e1 := T_link i0 L (L+2) (by omega) F y
  have e2 := T_link' i0 L (L+2) (by omega) F hd y
  set Q := (T i0)^[L] F y
  set W : (Fin k → Fin (L+2)) → ℝ := fun z => (-1:ℝ) ^ ((z i0 : ℕ)) * F (y + fun j => ((z j : ℕ) : ℤ))
  have hW : ∀ z, |W z| ≤ M := by
    intro z; simp only [W, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hM _
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM y)
  have hc : ((2:ℝ)^k)⁻¹ ^ L = (∏ _j : Fin k, (2:ℝ) ^ L)⁻¹ := by
    rw [prod_const, card_univ, Fintype.card_fin, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  have e3 : 2 * Q = ∑ z : Fin k → Fin (L+2), (∏ j, al L (z j) - ∏ j, al' L (z j)) * W z := by
    have : 2 * Q = Q + Q := by ring
    rw [this]
    nth_rewrite 1 [e1]; rw [e2]
    rw [hc, ← mul_add, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl; intro z _
    simp only [al, al', prod_div_distrib]
    simp only [W]; field_simp; ring
  have hS : ∑ z : Fin k → Fin (L+2), |∏ j, al L (z j) - ∏ j, al' L (z j)| ≤ 1 := by
    have h0 : ∀ x, 0 ≤ al L x := fun x => by unfold al; positivity
    have h0' : ∀ x, 0 ≤ al' L x := fun x => by unfold al'; split_ifs <;> positivity
    have hh := hell k (L+2) (al L) (al' L) h0 h0' (al_sum L) (al'_sum L) (1 / ((L:ℝ) + 1))
      (coord L)
    have hk : 8 * (k:ℝ) * (1 / ((L:ℝ) + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; exact_mod_cast hL
    have hnn : 0 ≤ ∑ z : Fin k → Fin (L+2), |∏ j, al L (z j) - ∏ j, al' L (z j)| :=
      sum_nonneg fun z _ => abs_nonneg _
    nlinarith
  have : |2 * Q| ≤ M := by
    rw [e3]
    calc _ ≤ ∑ z : Fin k → Fin (L+2), |(∏ j, al L (z j) - ∏ j, al' L (z j)) * W z| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ z : Fin k → Fin (L+2), |∏ j, al L (z j) - ∏ j, al' L (z j)| * M := by
          apply sum_le_sum; intro z _; rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hW z) (abs_nonneg _)
      _ ≤ 1 * M := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hS hM0
      _ = M := one_mul M
  rw [abs_mul, abs_two] at this
  linarith

lemma block_iter {k : ℕ} (i0 : Fin k) (L : ℕ) (hL : 8 * k ≤ L + 1) (n : ℕ) :
    ∀ (F : (Fin k → ℤ) → ℝ), diagInv F → ∀ M : ℝ, (∀ y, |F y| ≤ M) →
      ∀ y, |(T i0)^[n * L] F y| ≤ M / 2 ^ n := by
  induction n with
  | zero => intro F _ M h y; simpa using h y
  | succ n ih =>
    intro F hd M h y
    rw [Nat.succ_mul, add_comm, Function.iterate_add_apply]
    have := block i0 L hL ((T i0)^[n * L] F) (iter_diag i0 _ F hd) (M / 2 ^ n) (ih F hd M h) y
    rw [pow_succ, ← div_div]; exact this

end binom


section lower

open scoped Classical

lemma neg_one_pow_cases (a : ℕ) : (-1:ℝ) ^ a = if a % 2 = 0 then 1 else -1 := by
  rw [neg_one_pow_eq_pow_mod_two]
  split_ifs with h
  · rw [h]; simp
  · have : a % 2 = 1 := by omega
    rw [this]; simp

def par {k : ℕ} (i0 : Fin k) (y : Fin k → ℤ) : Prop := ∀ j, (y j - y i0) % 2 = 0

lemma coset {k : ℕ} (i0 : Fin k) (H : (Fin k → ℤ) → ℝ)
    (hH : ∀ y, |H y| ≤ if par i0 y then 1 else 0) (y : Fin k → ℤ) :
    |T i0 H y| ≤ 2 / 2 ^ k := by
  unfold T
  have h2 : (0:ℝ) < 2^k := by positivity
  rw [abs_mul, abs_of_pos (inv_pos.mpr h2)]
  have hc : (univ.filter (fun c : Fin k → Bool => par i0 (y + col c))).card ≤ 2 := by
    have := Finset.card_le_card_of_injOn (s := univ.filter (fun c : Fin k → Bool => par i0 (y + col c)))
      (t := (univ : Finset Bool)) (fun c => c i0) (by intro a _; simp) (by
        intro c hc c' hc' he
        simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hc hc'
        have he' : c i0 = c' i0 := he
        funext j
        have h1 := hc j; have h2 := hc' j
        simp only [Pi.add_apply, col] at h1 h2
        rw [← he'] at h2
        have b1 : bv (c j) = 0 ∨ bv (c j) = 1 := by unfold bv; split_ifs <;> simp
        have b2 : bv (c' j) = 0 ∨ bv (c' j) = 1 := by unfold bv; split_ifs <;> simp
        have hb : bv (c j) = bv (c' j) := by omega
        cases hcj : c j <;> cases hcj' : c' j <;> rw [hcj, hcj'] at hb <;> simp [bv] at hb ⊢)
    simpa using this
  calc (2^k:ℝ)⁻¹ * |∑ c : Fin k → Bool, sg (c i0) * H (y + col c)|
      ≤ (2^k:ℝ)⁻¹ * ∑ c : Fin k → Bool, (if par i0 (y + col c) then (1:ℝ) else 0) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr h2.le)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
        rw [abs_mul]
        have : |sg (c i0)| = 1 := by unfold sg; split_ifs <;> simp
        rw [this, one_mul]; exact hH _
    _ ≤ (2^k:ℝ)⁻¹ * 2 := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr h2.le)
        rw [sum_boole]; exact_mod_cast hc
    _ = 2 / 2 ^ k := by ring

noncomputable def P0 (m : ℕ) (i : Fin (m+1)) : ℝ :=
  (m.choose i : ℝ) * (1 + (-1:ℝ) ^ (i : ℕ)) / 2 ^ m
noncomputable def Q0 (m : ℕ) (i : Fin (m+1)) : ℝ :=
  (m.choose i : ℝ) * (1 - (-1:ℝ) ^ (i : ℕ)) / 2 ^ m

lemma lower_single {k : ℕ} (i0 : Fin k) (m L n r : ℕ) (hm : m = r + (n * L + 1))
    (hL : 8 * k ≤ L + 1) (G : (Fin k → ℤ) → ℝ) (hG : ∀ y, 0 ≤ G y ∧ G y ≤ 1) :
    |∑ g : Fin k → Fin (m+1), (∏ j, P0 m (g j) - ∏ j, Q0 m (g j)) *
      G (fun j => ((g j : ℕ) : ℤ) - ((g i0 : ℕ) : ℤ))| ≤ 2 / 2 ^ n := by
  set H : (Fin k → ℤ) → ℝ := fun y => if par i0 y then G (fun j => y j - y i0) else 0 with hHdef
  have hHd : diagInv H := by
    intro y
    have e2 : (fun j => (y + (fun _ => (1:ℤ)) : Fin k → ℤ) j - (y + (fun _ => (1:ℤ)) : Fin k → ℤ) i0)
        = fun j => y j - y i0 := by
      funext j; simp only [Pi.add_apply]; ring
    have e3 : par i0 (y + fun _ => 1) ↔ par i0 y := by
      unfold par; simp only [Pi.add_apply]
      constructor <;> intro h j <;> have := h j <;> omega
    simp only [hHdef, e2]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (e3.mp h1) h2
    · exact absurd (e3.mpr h2) h1
    · rfl
  have hH1 : ∀ y, |H y| ≤ if par i0 y then 1 else 0 := by
    intro y; simp only [hHdef]
    split_ifs
    · rw [abs_of_nonneg (hG _).1]; exact (hG _).2
    · simp
  have hpt : ∀ g : Fin k → Fin (m+1), (∏ j, P0 m (g j) - ∏ j, Q0 m (g j)) *
      G (fun j => ((g j : ℕ) : ℤ) - ((g i0 : ℕ) : ℤ))
      = 2 ^ k * ((∏ j, (m.choose (g j) : ℝ)) / (2 ^ m) ^ k *
          ((-1:ℝ) ^ ((g i0 : ℕ)) * H (0 + fun j => ((g j : ℕ) : ℤ)))) := by
    intro g
    have hP : ∏ j, P0 m (g j) = (∏ j, (m.choose (g j) : ℝ)) / (2 ^ m) ^ k *
        ∏ j, (1 + (-1:ℝ) ^ ((g j : ℕ))) := by
      simp only [P0, prod_div_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      ring
    have hQ : ∏ j, Q0 m (g j) = (∏ j, (m.choose (g j) : ℝ)) / (2 ^ m) ^ k *
        ∏ j, (1 - (-1:ℝ) ^ ((g j : ℕ))) := by
      simp only [Q0, prod_div_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      ring
    rw [hP, hQ, ← mul_sub]
    simp only [zero_add, hHdef]
    have hk : 0 < k := Fin.pos i0
    by_cases hp : par i0 (fun j => ((g j : ℕ) : ℤ))
    · rw [if_pos hp]
      have hpar : ∀ j, (g j : ℕ) % 2 = (g i0 : ℕ) % 2 := by
        intro j; have := hp j; simp only at this; omega
      have hs : ∀ j, (-1:ℝ) ^ ((g j : ℕ)) = (-1:ℝ) ^ ((g i0 : ℕ)) := by
        intro j; rw [neg_one_pow_cases, neg_one_pow_cases, hpar j]
      simp only [hs, prod_const, card_univ, Fintype.card_fin]
      rw [neg_one_pow_cases]
      split_ifs
      · norm_num; rw [zero_pow (by omega)]; ring
      · norm_num; rw [zero_pow (by omega)]; ring
    · rw [if_neg hp]
      simp only [par, not_forall] at hp
      obtain ⟨j, hj⟩ := hp
      have hpj : (g j : ℕ) % 2 ≠ (g i0 : ℕ) % 2 := by intro h; apply hj; omega
      have e1 : ∏ j, (1 + (-1:ℝ) ^ ((g j : ℕ))) = 0 := by
        rcases Nat.mod_two_eq_zero_or_one (g i0 : ℕ) with h | h
        · apply prod_eq_zero (mem_univ j); rw [neg_one_pow_cases, if_neg (by omega)]; ring
        · apply prod_eq_zero (mem_univ i0); rw [neg_one_pow_cases, if_neg (by omega)]; ring
      have e2 : ∏ j, (1 - (-1:ℝ) ^ ((g j : ℕ))) = 0 := by
        rcases Nat.mod_two_eq_zero_or_one (g i0 : ℕ) with h | h
        · apply prod_eq_zero (mem_univ i0); rw [neg_one_pow_cases, if_pos h]; ring
        · apply prod_eq_zero (mem_univ j); rw [neg_one_pow_cases, if_pos (by omega)]; ring
      rw [e1, e2]; ring
  simp only [hpt]
  rw [← mul_sum]
  have hlink := T_link i0 m (m+1) (by omega) H 0
  have hc : ((2:ℝ)^k)⁻¹ ^ m = (((2:ℝ) ^ m) ^ k)⁻¹ := by
    rw [inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  have hsum : ∑ g : Fin k → Fin (m+1), (∏ j, (m.choose (g j) : ℝ)) / (2 ^ m) ^ k *
      ((-1:ℝ) ^ ((g i0 : ℕ)) * H (0 + fun j => ((g j : ℕ) : ℤ))) = (T i0)^[m] H 0 := by
    rw [hlink, mul_sum]
    apply sum_congr rfl; intro g _
    rw [hc, div_eq_mul_inv]; ring
  rw [hsum]
  -- bound the iterate
  have hTH : ∀ y, |T i0 H y| ≤ 2 / 2 ^ k := coset i0 H hH1
  have hTHd : diagInv (T i0 H) := T_diag i0 H hHd
  have hB := block_iter i0 L hL n (T i0 H) hTHd (2 / 2 ^ k) hTH
  have hR := iter_bound i0 r ((T i0)^[n * L] (T i0 H)) ((2 / 2 ^ k) / 2 ^ n) hB 0
  have hsplit : (T i0)^[m] H 0 = (T i0)^[r] ((T i0)^[n * L] (T i0 H)) 0 := by
    rw [hm, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
  rw [hsplit, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ k)]
  calc (2:ℝ) ^ k * |(T i0)^[r] ((T i0)^[n * L] (T i0 H)) 0|
      ≤ 2 ^ k * ((2 / 2 ^ k) / 2 ^ n) := mul_le_mul_of_nonneg_left hR (by positivity)
    _ = 2 / 2 ^ n := by field_simp

end lower


section okP0

lemma tot (m : ℕ) : ∑ i : Fin (m+1), (m.choose i : ℝ) = 2 ^ m := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (m.choose i : ℝ)) (m+1)]
  exact_mod_cast Nat.sum_range_choose m

lemma alt (m : ℕ) (hm : 1 ≤ m) : ∑ i : Fin (m+1), (m.choose i : ℝ) * (-1:ℝ) ^ (i : ℕ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (m.choose i : ℝ) * (-1:ℝ) ^ i) (m+1)]
  have h := add_pow (-1:ℝ) 1 m
  rw [neg_add_cancel, zero_pow (by omega)] at h
  have h2 : ∑ i ∈ range (m+1), (m.choose i : ℝ) * (-1:ℝ) ^ i
      = ∑ k ∈ range (m+1), (-1:ℝ) ^ k * 1 ^ (m - k) * (m.choose k : ℝ) :=
    sum_congr rfl (fun i _ => by rw [one_pow]; ring)
  rw [h2, ← h]

lemma var_m (m : ℕ) :
    ∑ i : Fin (m+1), (m.choose i : ℝ) * (((i : ℕ) : ℝ) - (m:ℝ)/2) ^ 2 = (m:ℝ) * 2 ^ m / 4 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (m.choose i : ℝ) * ((i:ℝ) - (m:ℝ)/2) ^ 2) (m+1)]
  have h := var_binom m
  have e : ∀ i ∈ range (m+1), (m.choose i : ℝ) * ((i:ℝ) - (m:ℝ)/2) ^ 2
      = (m.choose i : ℝ) * ((m:ℝ) - 2 * i) ^ 2 / 4 := fun i _ => by ring
  rw [sum_congr rfl e, ← sum_div, h]

lemma neg_one_rev (m : ℕ) (hm : Even m) (i : Fin (m+1)) :
    (-1:ℝ) ^ ((Fin.rev i : Fin (m+1)) : ℕ) = (-1:ℝ) ^ (i : ℕ) := by
  rw [neg_one_pow_cases, neg_one_pow_cases, Fin.val_rev]
  obtain ⟨t, ht⟩ := hm
  have : (m + 1 - ((i : ℕ) + 1)) % 2 = (i : ℕ) % 2 := by have := i.isLt; omega
  rw [this]

lemma choose_rev (m : ℕ) (i : Fin (m+1)) :
    m.choose ((Fin.rev i : Fin (m+1)) : ℕ) = m.choose i := by
  rw [Fin.val_rev]
  have hi := i.isLt
  rw [show m + 1 - ((i : ℕ) + 1) = m - i by omega, Nat.choose_symm (by omega)]

lemma P0_ok (m : ℕ) (hm : Even m) (hm1 : 1 ≤ m) :
    (∀ i, 0 ≤ P0 m i ∧ P0 m i = P0 m (Fin.rev i) ∧ (P0 m i ≠ 0 → i.val % 2 = 0)) ∧
    (∑ i, P0 m i) = 1 ∧ (∑ i, P0 m i * ((i.val:ℝ) - (m:ℝ)/2) ^ 2) ≤ (m:ℝ) := by
  refine ⟨fun i => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · unfold P0; rw [neg_one_pow_cases]; split_ifs <;> norm_num <;> positivity
  · unfold P0; rw [choose_rev, neg_one_rev m hm]
  · intro h; by_contra h'; apply h; unfold P0; rw [neg_one_pow_cases, if_neg h']; ring
  · unfold P0; rw [← sum_div]
    simp only [mul_add, mul_one, sum_add_distrib, tot, alt m hm1]; field_simp; simp
  · calc ∑ i, P0 m i * ((i.val:ℝ) - (m:ℝ)/2) ^ 2
        ≤ ∑ i : Fin (m+1), (2 / 2 ^ m) * ((m.choose i : ℝ) * (((i : ℕ) : ℝ) - (m:ℝ)/2) ^ 2) := by
          apply sum_le_sum; intro i _; unfold P0
          have h1 : (1 + (-1:ℝ) ^ (i:ℕ)) ≤ 2 := by rw [neg_one_pow_cases]; split_ifs <;> norm_num
          have h2 : 0 ≤ (m.choose i : ℝ) * (((i : ℕ) : ℝ) - (m:ℝ)/2) ^ 2 := by positivity
          have e1 : (m.choose i : ℝ) * (1 + (-1:ℝ) ^ (i:ℕ)) / 2 ^ m * (((i : ℕ) : ℝ) - (m:ℝ)/2) ^ 2
              = ((1 + (-1:ℝ) ^ (i:ℕ)) * ((m.choose i : ℝ) * (((i : ℕ) : ℝ) - (m:ℝ)/2) ^ 2)) / 2 ^ m := by
            ring
          have e2 : (2 / 2 ^ m) * ((m.choose i : ℝ) * (((i : ℕ) : ℝ) - (m:ℝ)/2) ^ 2)
              = (2 * ((m.choose i : ℝ) * (((i : ℕ) : ℝ) - (m:ℝ)/2) ^ 2)) / 2 ^ m := by ring
          rw [e1, e2]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h2) (by positivity)
      _ = (m:ℝ) / 2 := by rw [← mul_sum, var_m]; field_simp; ring
      _ ≤ (m:ℝ) := by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]

lemma Q0_ok (m : ℕ) (hm : Even m) (hm1 : 1 ≤ m) :
    (∀ i, 0 ≤ Q0 m i ∧ Q0 m i = Q0 m (Fin.rev i) ∧ (Q0 m i ≠ 0 → i.val % 2 = 1)) ∧
    (∑ i, Q0 m i) = 1 ∧ (∑ i, Q0 m i * ((i.val:ℝ) - (m:ℝ)/2) ^ 2) ≤ (m:ℝ) := by
  refine ⟨fun i => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · unfold Q0; rw [neg_one_pow_cases]; split_ifs <;> norm_num <;> positivity
  · unfold Q0; rw [choose_rev, neg_one_rev m hm]
  · intro h; by_contra h'; apply h; unfold Q0; rw [neg_one_pow_cases, if_pos (by omega)]; ring
  · unfold Q0; rw [← sum_div]
    simp only [mul_sub, mul_one, sum_sub_distrib, tot, alt m hm1]; field_simp; simp
  · calc ∑ i, Q0 m i * ((i.val:ℝ) - (m:ℝ)/2) ^ 2
        ≤ ∑ i : Fin (m+1), (2 / 2 ^ m) * ((m.choose i : ℝ) * (((i : ℕ) : ℝ) - (m:ℝ)/2) ^ 2) := by
          apply sum_le_sum; intro i _; unfold Q0
          have h1 : (1 - (-1:ℝ) ^ (i:ℕ)) ≤ 2 := by rw [neg_one_pow_cases]; split_ifs <;> norm_num
          have h2 : 0 ≤ (m.choose i : ℝ) * (((i : ℕ) : ℝ) - (m:ℝ)/2) ^ 2 := by positivity
          have e1 : (m.choose i : ℝ) * (1 - (-1:ℝ) ^ (i:ℕ)) / 2 ^ m * (((i : ℕ) : ℝ) - (m:ℝ)/2) ^ 2
              = ((1 - (-1:ℝ) ^ (i:ℕ)) * ((m.choose i : ℝ) * (((i : ℕ) : ℝ) - (m:ℝ)/2) ^ 2)) / 2 ^ m := by
            ring
          have e2 : (2 / 2 ^ m) * ((m.choose i : ℝ) * (((i : ℕ) : ℝ) - (m:ℝ)/2) ^ 2)
              = (2 * ((m.choose i : ℝ) * (((i : ℕ) : ℝ) - (m:ℝ)/2) ^ 2)) / 2 ^ m := by ring
          rw [e1, e2]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h2) (by positivity)
      _ = (m:ℝ) / 2 := by rw [← mul_sum, var_m]; field_simp; ring
      _ ≤ (m:ℝ) := by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]

end okP0

section upper

lemma cheb {α : Type*} [Fintype α] (wP wQ : α → ℝ) (hP0 : ∀ a, 0 ≤ wP a) (hQ0 : ∀ a, 0 ≤ wQ a)
    (hP1 : ∑ a, wP a = 1) (hQ1 : ∑ a, wQ a = 1) (ψ : α → ℝ) (hψ : ∀ a, |ψ a| ≤ 1)
    (b : ℕ) (hb : 1 ≤ b) (hpos : 0 < ∑ a, wP a * ψ a - ∑ a, wQ a * ψ a)
    (hΔ : 16 ≤ b * (∑ a, wP a * ψ a - ∑ a, wQ a * ψ a) ^ 2) :
    1/2 ≤ ∑ z : Fin b → α, (if b * ((∑ a, wP a * ψ a + ∑ a, wQ a * ψ a) / 2) < ∑ i, ψ (z i)
          then ∏ i, wP (z i) else 0)
        - ∑ z : Fin b → α, (if b * ((∑ a, wP a * ψ a + ∑ a, wQ a * ψ a) / 2) < ∑ i, ψ (z i)
          then ∏ i, wQ (z i) else 0) := by
  set μP := ∑ a, wP a * ψ a with hμPdef
  set μQ := ∑ a, wQ a * ψ a with hμQdef
  have hbpos : (0:ℝ) < b := by exact_mod_cast hb
  have hsq : ∀ a, ψ a ^ 2 ≤ 1 := fun a => by
    have := abs_le.mp (hψ a); nlinarith
  have V : ∀ (w : α → ℝ), (∀ a, 0 ≤ w a) → ∑ a, w a = 1 →
      ∑ a, w a * (ψ a - ∑ a, w a * ψ a) ^ 2 ≤ 1 := by
    intro w hw0 hw1
    set μ := ∑ a, w a * ψ a
    have e : ∑ a, w a * (ψ a - μ) ^ 2 = ∑ a, w a * ψ a ^ 2 - μ ^ 2 := by
      have : ∀ a, w a * (ψ a - μ) ^ 2 = w a * ψ a ^ 2 - 2 * μ * (w a * ψ a) + μ ^ 2 * w a :=
        fun a => by ring
      simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hw1]; ring
    rw [e]
    have : ∑ a, w a * ψ a ^ 2 ≤ ∑ a, w a :=
      sum_le_sum fun a _ => by nlinarith [hw0 a, hsq a]
    nlinarith [sq_nonneg μ]
  have hμ : ∀ (w : α → ℝ), ∑ a, w a = 1 → ∑ a, w a * (ψ a - ∑ a, w a * ψ a) = 0 := by
    intro w hw1
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw1, one_mul, sub_self]
  have varP := var_lemma wP ψ μP hP1 (hμ wP hP1) b
  have varQ := var_lemma wQ ψ μQ hQ1 (hμ wQ hQ1) b
  have VP := V wP hP0 hP1
  have VQ := V wQ hQ0 hQ1
  have hT : ∀ (μ : ℝ) (z : Fin b → α), ∑ i, ψ (z i) = ∑ i, (ψ (z i) - μ) + b * μ := by
    intro μ z; rw [sum_sub_distrib]; simp
  set Δ := μP - μQ
  set D := (b * Δ / 2) ^ 2 with hDdef
  have hD : 0 < D := by positivity
  set τ := (μP + μQ) / 2
  have WP : ∀ z : Fin b → α, 0 ≤ ∏ i, wP (z i) := fun z => prod_nonneg fun i _ => hP0 _
  have WQ : ∀ z : Fin b → α, 0 ≤ ∏ i, wQ (z i) := fun z => prod_nonneg fun i _ => hQ0 _
  have hsplit : ∑ z : Fin b → α, (if b * τ < ∑ i, ψ (z i) then ∏ i, wP (z i) else 0)
      = 1 - ∑ z : Fin b → α, (if b * τ < ∑ i, ψ (z i) then 0 else ∏ i, wP (z i)) := by
    rw [eq_sub_iff_add_eq, ← sum_add_distrib]
    have : ∀ z : Fin b → α, ((if b * τ < ∑ i, ψ (z i) then ∏ i, wP (z i) else 0)
        + if b * τ < ∑ i, ψ (z i) then 0 else ∏ i, wP (z i)) = ∏ i, wP (z i) := by
      intro z; split_ifs <;> ring
    simp only [this]; rw [sum_prod_eq, hP1, one_pow]
  have lowP : ∑ z : Fin b → α, (if b * τ < ∑ i, ψ (z i) then 0 else ∏ i, wP (z i)) ≤ b / D := by
    calc _ ≤ ∑ z : Fin b → α, (∏ i, wP (z i)) * (∑ i, (ψ (z i) - μP)) ^ 2 / D := by
          apply sum_le_sum; intro z _
          split_ifs with h
          · exact div_nonneg (mul_nonneg (WP z) (sq_nonneg _)) hD.le
          · rw [le_div_iff₀ hD]
            have h1 := hT μP z
            have h2 : ∑ i, (ψ (z i) - μP) ≤ -(b * Δ / 2) := by
              have : ∑ i, ψ (z i) ≤ b * τ := not_lt.mp h
              simp only [τ, Δ] at this ⊢; nlinarith
            have h3 : D ≤ (∑ i, (ψ (z i) - μP)) ^ 2 := by
              rw [hDdef]; have : 0 ≤ b * Δ / 2 := by positivity
              nlinarith
            nlinarith [WP z]
      _ = (b * ∑ a, wP a * (ψ a - μP) ^ 2) / D := by rw [← sum_div, varP]
      _ ≤ b / D := by
          apply div_le_div_of_nonneg_right _ hD.le
          nlinarith
  have upQ : ∑ z : Fin b → α, (if b * τ < ∑ i, ψ (z i) then ∏ i, wQ (z i) else 0) ≤ b / D := by
    calc _ ≤ ∑ z : Fin b → α, (∏ i, wQ (z i)) * (∑ i, (ψ (z i) - μQ)) ^ 2 / D := by
          apply sum_le_sum; intro z _
          split_ifs with h
          · rw [le_div_iff₀ hD]
            have h1 := hT μQ z
            have h2 : b * Δ / 2 ≤ ∑ i, (ψ (z i) - μQ) := by
              simp only [τ, Δ] at h ⊢; nlinarith
            have h3 : D ≤ (∑ i, (ψ (z i) - μQ)) ^ 2 := by
              rw [hDdef]; have : 0 ≤ b * Δ / 2 := by positivity
              nlinarith
            nlinarith [WQ z]
          · exact div_nonneg (mul_nonneg (WQ z) (sq_nonneg _)) hD.le
      _ = (b * ∑ a, wQ a * (ψ a - μQ) ^ 2) / D := by rw [← sum_div, varQ]
      _ ≤ b / D := by
          apply div_le_div_of_nonneg_right _ hD.le
          nlinarith
  have hbD : (b:ℝ) / D ≤ 1 / 4 := by
    rw [div_le_iff₀ hD, hDdef]
    nlinarith
  rw [hsplit]; linarith

lemma exp_le_one_sub (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1/2) : Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h2 : Real.exp (-2 * x) * Real.exp (2 * x) = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-2 * x)
  nlinarith

lemma pow_lower (F x : ℝ) (k' : ℕ) (hx0 : 0 ≤ x) (hx : x ≤ 1/2) (hF : 1 - x ≤ F) :
    Real.exp (-2 * x * k') ≤ F ^ k' := by
  have h := exp_le_one_sub x hx0 hx
  have e : Real.exp (-2 * x * k') = Real.exp (-2 * x) ^ k' := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [e]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (h.trans hF) k'

lemma F_lower (m : ℕ) (P : Fin (m+1) → ℝ) (hP0 : ∀ i, 0 ≤ P i) (hP1 : ∑ i, P i = 1)
    (hvar : ∑ i, P i * ((i.val:ℝ) - (m:ℝ)/2) ^ 2 ≤ (m:ℝ)) (θ : ℝ) :
    1 - θ ^ 2 * m / 2 ≤ ∑ i, P i * Real.cos (θ * ((i.val:ℝ) - (m:ℝ)/2)) := by
  have : ∀ i, P i * (1 - (θ * ((i.val:ℝ) - (m:ℝ)/2)) ^ 2 / 2)
      ≤ P i * Real.cos (θ * ((i.val:ℝ) - (m:ℝ)/2)) :=
    fun i => mul_le_mul_of_nonneg_left Real.one_sub_sq_div_two_le_cos (hP0 i)
  have h2 := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin (m+1)))) => this i)
  have e : ∑ i, P i * (1 - (θ * ((i.val:ℝ) - (m:ℝ)/2)) ^ 2 / 2)
      = ∑ i, P i - θ ^ 2 / 2 * ∑ i, P i * ((i.val:ℝ) - (m:ℝ)/2) ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intros; ring
  rw [e, hP1] at h2
  have : θ ^ 2 / 2 * ∑ i, P i * ((i.val:ℝ) - (m:ℝ)/2) ^ 2 ≤ θ ^ 2 / 2 * m :=
    mul_le_mul_of_nonneg_left hvar (by positivity)
  linarith

lemma upper_single (m t k' : ℕ) (hmt : m = 2 * t) (P : Fin (m+1) → ℝ) (b0 : ℕ)
    (hP : ∀ i, 0 ≤ P i ∧ P i = P (Fin.rev i) ∧ (P i ≠ 0 → i.val % 2 = b0))
    (hP1 : ∑ i, P i = 1) (θ : ℝ) (hθ : (k':ℝ) * θ = Real.pi) :
    ∑ g : Fin (k'+1) → Fin (m+1), (∏ j, P (g j)) * ((-1:ℝ) ^ t *
      Real.cos (θ * ∑ j, ((((g j : ℕ) : ℤ) - ((g 0 : ℕ) : ℤ) : ℤ) : ℝ)))
      = (∑ i, P i * (-1:ℝ) ^ (i : ℕ)) *
        (∑ i, P i * Real.cos (θ * ((i.val:ℝ) - (m:ℝ)/2))) ^ k' := by
  set c : Fin (m+1) → ℝ := fun i => (i.val:ℝ) - (m:ℝ)/2 with hc
  have hs : ∀ τ : ℝ, ∑ i, P i * Real.sin (τ * c i) = 0 := by
    intro τ
    have h1 : ∑ i, P i * Real.sin (τ * c i) = ∑ i, P (Fin.revPerm i) * Real.sin (τ * c (Fin.revPerm i)) :=
      (Equiv.sum_comp Fin.revPerm (fun i => P i * Real.sin (τ * c i))).symm
    have h2 : ∀ i, P (Fin.revPerm i) * Real.sin (τ * c (Fin.revPerm i)) = -(P i * Real.sin (τ * c i)) := by
      intro i
      rw [Fin.revPerm_apply, ← (hP i).2.1]
      have : c (Fin.rev i) = - c i := by
        simp only [hc, Fin.val_rev]
        have := i.isLt
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this, mul_neg, Real.sin_neg]; ring
    rw [h1]; simp only [h2, sum_neg_distrib]
    linarith [h1, show ∑ i, P (Fin.revPerm i) * Real.sin (τ * c (Fin.revPerm i))
      = -∑ i, P i * Real.sin (τ * c i) by simp only [h2, sum_neg_distrib]]
  set a : Fin (k'+1) → ℝ := fun j => if j = 0 then θ - ((k':ℝ) + 1) * θ else θ with ha
  have cp := (cosprod m P c hs (k'+1) a).1
  have key : ∀ g : Fin (k'+1) → Fin (m+1),
      θ * ∑ j, ((((g j : ℕ) : ℤ) - ((g 0 : ℕ) : ℤ) : ℤ) : ℝ) = ∑ j, a j * c (g j) := by
    intro g
    simp only [ha, hc, Fin.sum_univ_succ (n := k'), ite_true, Fin.succ_ne_zero, ite_false]
    push_cast
    have h1 : ∑ i : Fin k', ((((g i.succ : ℕ)) : ℝ) - (m:ℝ)/2)
        = ∑ i : Fin k', (((g i.succ : ℕ)) : ℝ) - k' * ((m:ℝ)/2) := by
      rw [sum_sub_distrib]; simp
    have h2 : ∑ i : Fin k', ((((g i.succ : ℕ)) : ℝ) - ((g 0 : ℕ) : ℝ))
        = ∑ i : Fin k', (((g i.succ : ℕ)) : ℝ) - k' * ((g 0 : ℕ) : ℝ) := by
      rw [sum_sub_distrib]; simp
    rw [← mul_sum, h1, h2]; ring
  simp only [key]
  have e1 : ∑ g : Fin (k'+1) → Fin (m+1), (∏ j, P (g j)) * ((-1:ℝ) ^ t * Real.cos (∑ j, a j * c (g j)))
      = (-1:ℝ) ^ t * ∑ g : Fin (k'+1) → Fin (m+1), (∏ j, P (g j)) * Real.cos (∑ j, a j * c (g j)) := by
    rw [mul_sum]; apply sum_congr rfl; intros; ring
  rw [e1, cp, Fin.prod_univ_succ]
  have ha0 : a 0 = -Real.pi := by simp only [ha, ite_true]; linarith
  have has : ∀ j : Fin k', a j.succ = θ := fun j => by simp [ha, Fin.succ_ne_zero]
  simp only [has, prod_const, card_univ, Fintype.card_fin, ha0]
  have hcos : ∀ i : Fin (m+1), Real.cos (-Real.pi * c i) = (-1:ℝ) ^ t * (-1:ℝ) ^ (i : ℕ) := by
    intro i
    have : -Real.pi * c i = (t:ℝ) * Real.pi - ((i:ℕ):ℝ) * Real.pi := by
      simp only [hc, hmt]; push_cast; ring
    rw [this, Real.cos_nat_mul_pi_sub, Real.cos_nat_mul_pi]
  simp only [hcos]
  have e2 : ∑ i, P i * ((-1:ℝ) ^ t * (-1:ℝ) ^ (i : ℕ)) = (-1:ℝ) ^ t * ∑ i, P i * (-1:ℝ) ^ (i : ℕ) := by
    rw [mul_sum]; apply sum_congr rfl; intros; ring
  rw [e2]
  have : ((-1:ℝ) ^ t) * ((-1:ℝ) ^ t) = 1 := by rw [← mul_pow]; norm_num
  simp only [hc]
  linear_combination (∑ i, P i * (-1:ℝ) ^ (i : ℕ)) *
    (∑ i, P i * Real.cos (θ * ((i.val:ℝ) - (m:ℝ)/2))) ^ k' * this

lemma alt_P (m : ℕ) (P : Fin (m+1) → ℝ) (b0 : ℕ) (hb0 : b0 < 2)
    (hP : ∀ i, (P i ≠ 0 → i.val % 2 = b0)) (hP1 : ∑ i, P i = 1) :
    ∑ i, P i * (-1:ℝ) ^ (i : ℕ) = (-1:ℝ) ^ b0 := by
  have : ∀ i, P i * (-1:ℝ) ^ (i : ℕ) = (-1:ℝ) ^ b0 * P i := by
    intro i
    by_cases h : P i = 0
    · rw [h]; ring
    · rw [neg_one_pow_eq_pow_mod_two, hP i h, mul_comm]
  simp only [this, ← mul_sum, hP1, mul_one]

end upper


section arith

lemma upper_arith (m k' : ℝ) (hk' : 63 ≤ k') (hm : 64 ≤ m) (hk64 : 64 * m ≤ (k' + 1) * (k' + 1)) :
    (Real.pi / k') ^ 2 * m / 2 ≤ 1 / 2 ∧
      -(20 * m / (k' + 1)) ≤ -2 * ((Real.pi / k') ^ 2 * m / 2) * k' := by
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hk0 : 0 < k' := by linarith
  have hpi2 : Real.pi ^ 2 ≤ 10 := by nlinarith
  constructor
  · have e : (Real.pi / k') ^ 2 * m / 2 = Real.pi ^ 2 * m / (2 * k' ^ 2) := by
      field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hkk : (k' + 1) * (k' + 1) ≤ 2 * k' ^ 2 := by nlinarith
    have h1 : Real.pi ^ 2 * m ≤ 10 * m := mul_le_mul_of_nonneg_right hpi2 (by linarith)
    nlinarith
  · have e : 2 * ((Real.pi / k') ^ 2 * m / 2) * k' = Real.pi ^ 2 * m / k' := by
      field_simp
    have : Real.pi ^ 2 * m / k' ≤ 20 * m / (k' + 1) := by
      rw [div_le_div_iff₀ hk0 (by linarith)]
      have h1 : Real.pi ^ 2 * (m * (k' + 1)) ≤ 10 * (m * (k' + 1)) :=
        mul_le_mul_of_nonneg_right hpi2 (by positivity)
      nlinarith
    linarith

lemma h16_lemma (E Δ b : ℝ) (hE : 0 < E) (hbE : 4 * E ^ 2 ≤ b) (hΔ : 2 * E⁻¹ ≤ Δ) :
    16 ≤ b * Δ ^ 2 := by
  have h0 : 0 ≤ 2 * E⁻¹ := by positivity
  have h1 : (2 * E⁻¹) ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ h0 hΔ 2
  have h2 : (4 * E ^ 2) * (2 * E⁻¹) ^ 2 = 16 := by field_simp; ring
  have h3 : (4 * E ^ 2) * (2 * E⁻¹) ^ 2 ≤ b * Δ ^ 2 :=
    mul_le_mul hbE h1 (by positivity) (by linarith [sq_nonneg E])
  linarith

lemma abs_psi (t : ℕ) (x : ℝ) : |(-1:ℝ) ^ t * Real.cos x| ≤ 1 := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact Real.abs_cos_le_one _

lemma upper_log (b E mk : ℝ) (hb0 : 0 ≤ b) (hb : b < 4 * E ^ 2 + 1)
    (hE : E = Real.exp (20 * mk)) (hmk : 1 ≤ mk) : Real.log (1 + b) ≤ 45 * mk := by
  have hE1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by linarith)
  have hE2 : 1 ≤ E ^ 2 := one_le_pow₀ hE1
  have hlog : Real.log (1 + b) ≤ Real.log (6 * E ^ 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog2 : Real.log (6 * E ^ 2) = Real.log 6 + 2 * (20 * mk) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hE, Real.log_exp]; push_cast; ring
  have hlog6 : Real.log 6 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6); linarith
  linarith

lemma two_pow_le (b : ℝ) (n : ℕ) (h1 : 1 / 2 ≤ b * (2 / 2 ^ n)) : (2:ℝ) ^ n ≤ 4 * b := by
  have hp : (0:ℝ) < 2 ^ n := by positivity
  have : (1:ℝ) / 2 * 2 ^ n ≤ b * (2 / 2 ^ n) * 2 ^ n := mul_le_mul_of_nonneg_right h1 hp.le
  have e : b * (2 / 2 ^ n) * 2 ^ n = 2 * b := by field_simp
  linarith

lemma ratio_lt (m r n K : ℝ) (hK : 1 ≤ K) (hm : m = r + (n * (8 * K) + 1)) (hr : r < 8 * K)
    (hn : 0 ≤ n) : m / K < 8 * n + 9 := by
  have hK0 : 0 < K := by linarith
  rw [div_lt_iff₀ hK0]
  nlinarith

lemma lower_final (tt b : ℝ) (n : ℕ) (hb : 1 ≤ b) (h2n : (2:ℝ) ^ n ≤ 4 * b)
    (ht : tt < 8 * n + 9) : tt / 128 ≤ Real.log (1 + b) := by
  have hlog2 := Real.log_two_gt_d9
  have hl1 : Real.log 2 ≤ Real.log (1 + b) := Real.log_le_log (by norm_num) (by linarith)
  have hl2 : (n:ℝ) * Real.log 2 ≤ 2 * Real.log 2 + Real.log (1 + b) := by
    have : Real.log ((2:ℝ) ^ n) ≤ Real.log (4 * (1 + b)) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)] at this
    have h4 : Real.log (4:ℝ) = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    linarith
  by_cases hcase : tt ≤ 88
  · linarith
  · push_neg at hcase
    have hn : (tt - 25) / 8 ≤ (n:ℝ) - 2 := by linarith
    have : (tt - 25) / 8 * 0.6931471803 ≤ ((n:ℝ) - 2) * Real.log 2 := by
      apply mul_le_mul hn hlog2.le (by norm_num) (by linarith)
    linarith

end arith


section mainsec
open scoped Classical

def okP (m : ℕ) (P : Fin (m+1) → ℝ) (b : ℕ) : Prop :=
  (∀ i, 0 ≤ P i ∧ P i = P (Fin.rev i) ∧ (P i ≠ 0 → i.val % 2 = b)) ∧
  (∑ i, P i) = 1 ∧ (∑ i, P i * ((i.val:ℝ)-(m:ℝ)/2)^2) ≤ (m:ℝ)

noncomputable def obsP (m k b : ℕ) (P : Fin (m+1) → ℝ) (A : Set (Fin b → Fin k → ℤ)) : ℝ :=
  ∑ x : Fin b → Fin k → Fin (m+1),
   if (fun i j => ((x i j).val:ℤ)-(x i ⟨0, Nat.zero_lt_of_lt j.isLt⟩).val) ∈ A then
    ∏ i, ∏ j, P (x i j) else 0

lemma obs_eq (m k' b : ℕ) (P Q : Fin (m+1) → ℝ) (A : Set (Fin b → Fin (k'+1) → ℤ)) :
    obsP m (k'+1) b P A - obsP m (k'+1) b Q A = ∑ z : Fin b → Fin (k'+1) → Fin (m+1),
      (∏ i, (fun g : Fin (k'+1) → Fin (m+1) => ∏ j, P (g j)) (z i)
        - ∏ i, (fun g : Fin (k'+1) → Fin (m+1) => ∏ j, Q (g j)) (z i)) *
      (fun D : Fin b → Fin (k'+1) → ℤ => if D ∈ A then (1:ℝ) else 0)
        (fun i => (fun g : Fin (k'+1) → Fin (m+1) =>
          fun j => ((g j : ℕ) : ℤ) - ((g 0 : ℕ) : ℤ)) (z i)) := by
  unfold obsP
  rw [← sum_sub_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  by_cases h : (fun i => fun j : Fin (k'+1) => ((x i j : ℕ) : ℤ) - ((x i 0 : ℕ) : ℤ)) ∈ A
  · have h' : (fun i j => ((x i j).val:ℤ)-(x i ⟨0, Nat.zero_lt_of_lt j.isLt⟩).val) ∈ A := h
    simp only [h, h', if_true, mul_one]
  · have h' : (fun i j => ((x i j).val:ℤ)-(x i ⟨0, Nat.zero_lt_of_lt j.isLt⟩).val) ∉ A := h
    simp only [h, h', if_false, mul_zero, sub_zero]

lemma upper_main (m k : ℕ) (hm4 : 4 ≤ m) (hme : Even m) (hk64 : 64 * m ≤ k * k) (hkm : k ≤ m) :
    ∃ b : ℕ, 1 ≤ b ∧ (∀ P Q, okP m P 0 → okP m Q 1 →
      ∃ A, |obsP m k b P A - obsP m k b Q A| ≥ 1/2) ∧ Real.log (1+(b:ℝ)) ≤ 45*m/k := by
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk64; omega)
  have hk64' : 64 ≤ k :=
    Nat.le_of_mul_le_mul_right (le_trans (Nat.mul_le_mul_left 64 hkm) hk64) hk0
  have hm64 : 64 ≤ m := le_trans hk64' hkm
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨t, ht⟩ := hme
  have hmt : m = 2 * t := by omega
  have hmR : (64:ℝ) ≤ m := by exact_mod_cast hm64
  have hk'R : (63:ℝ) ≤ (k':ℝ) := by exact_mod_cast (show 63 ≤ k' by omega)
  have hkmR : (k':ℝ) + 1 ≤ m := by exact_mod_cast hkm
  have hk64R : 64 * (m:ℝ) ≤ ((k':ℝ) + 1) * ((k':ℝ) + 1) := by exact_mod_cast hk64
  have hcast : (((k' + 1 : ℕ)) : ℝ) = (k':ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hk'pos : (0:ℝ) < k' := by linarith
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = Real.pi / k' := ⟨_, rfl⟩
  have hθ : (k':ℝ) * θ = Real.pi := by rw [hθdef]; field_simp
  obtain ⟨hx, hexp⟩ := upper_arith (m:ℝ) (k':ℝ) hk'R hmR hk64R
  rw [← hθdef] at hx hexp
  obtain ⟨mk, hmk⟩ : ∃ mk : ℝ, mk = (m:ℝ) / ((k':ℝ) + 1) := ⟨_, rfl⟩
  have hmk1 : 1 ≤ mk := by rw [hmk, le_div_iff₀ (by linarith)]; linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (20 * mk) := ⟨_, rfl⟩
  have hEpos : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hE1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by linarith)
  have hEinv : Real.exp (-(20 * m / ((k':ℝ) + 1))) = E⁻¹ := by
    rw [Real.exp_neg, hE, hmk, mul_div_assoc]
  have hexp' : E⁻¹ ≤ Real.exp (-2 * (θ ^ 2 * m / 2) * k') := by
    rw [← hEinv]; exact Real.exp_le_exp.mpr hexp
  obtain ⟨b, hbdef⟩ : ∃ b : ℕ, b = ⌈4 * E ^ 2⌉₊ := ⟨_, rfl⟩
  have hbE : 4 * E ^ 2 ≤ (b:ℝ) := by rw [hbdef]; exact Nat.le_ceil _
  have hbE' : (b:ℝ) < 4 * E ^ 2 + 1 := by rw [hbdef]; exact Nat.ceil_lt_add_one (by positivity)
  have hb1 : 1 ≤ b := by
    have : (1:ℝ) ≤ b := by nlinarith
    exact_mod_cast this
  refine ⟨b, hb1, ?_, ?_⟩
  swap
  · rw [show (45:ℝ) * m / ((k':ℝ) + 1) = 45 * mk by rw [hmk]; ring]
    exact upper_log (b:ℝ) E mk (by positivity) hbE' hE hmk1
  intro P Q hP hQ
  obtain ⟨hP0, hP1, hPv⟩ := hP
  obtain ⟨hQ0, hQ1, hQv⟩ := hQ
  have uP := upper_single m t k' hmt P 0 hP0 hP1 θ hθ
  have uQ := upper_single m t k' hmt Q 1 hQ0 hQ1 θ hθ
  rw [alt_P m P 0 (by norm_num) (fun i => (hP0 i).2.2) hP1, pow_zero, one_mul] at uP
  rw [alt_P m Q 1 (by norm_num) (fun i => (hQ0 i).2.2) hQ1, pow_one, neg_one_mul] at uQ
  have hFP := pow_lower _ _ k' (by positivity) hx (F_lower m P (fun i => (hP0 i).1) hP1 hPv θ)
  have hFQ := pow_lower _ _ k' (by positivity) hx (F_lower m Q (fun i => (hQ0 i).1) hQ1 hQv θ)
  have hΔ : 2 * E⁻¹ ≤ ∑ g : Fin (k'+1) → Fin (m+1), (∏ j, P (g j)) * ((-1:ℝ) ^ t *
      Real.cos (θ * ∑ j, ((((g j : ℕ) : ℤ) - ((g 0 : ℕ) : ℤ) : ℤ) : ℝ)))
      - ∑ g : Fin (k'+1) → Fin (m+1), (∏ j, Q (g j)) * ((-1:ℝ) ^ t *
      Real.cos (θ * ∑ j, ((((g j : ℕ) : ℤ) - ((g 0 : ℕ) : ℤ) : ℤ) : ℝ))) := by
    rw [uP, uQ]; linarith
  have hΔpos := lt_of_lt_of_le (by positivity) hΔ
  have h16 := h16_lemma E _ (b:ℝ) hEpos hbE hΔ
  have hwP0 : ∀ g : Fin (k'+1) → Fin (m+1), 0 ≤ ∏ j, P (g j) :=
    fun g => prod_nonneg fun j _ => (hP0 _).1
  have hwQ0 : ∀ g : Fin (k'+1) → Fin (m+1), 0 ≤ ∏ j, Q (g j) :=
    fun g => prod_nonneg fun j _ => (hQ0 _).1
  have hwP1 : ∑ g : Fin (k'+1) → Fin (m+1), ∏ j, P (g j) = 1 := by
    rw [sum_prod_eq, hP1, one_pow]
  have hwQ1 : ∑ g : Fin (k'+1) → Fin (m+1), ∏ j, Q (g j) = 1 := by
    rw [sum_prod_eq, hQ1, one_pow]
  have hcheb := cheb (fun g : Fin (k'+1) → Fin (m+1) => ∏ j, P (g j))
    (fun g : Fin (k'+1) → Fin (m+1) => ∏ j, Q (g j)) hwP0 hwQ0 hwP1 hwQ1
    (fun g : Fin (k'+1) → Fin (m+1) => (-1:ℝ) ^ t *
      Real.cos (θ * ∑ j, ((((g j : ℕ) : ℤ) - ((g 0 : ℕ) : ℤ) : ℤ) : ℝ)))
    (fun g => abs_psi t _) b hb1 hΔpos h16
  refine ⟨{D | (b:ℝ) * ((∑ g : Fin (k'+1) → Fin (m+1), (∏ j, P (g j)) * ((-1:ℝ) ^ t *
      Real.cos (θ * ∑ j, ((((g j : ℕ) : ℤ) - ((g 0 : ℕ) : ℤ) : ℤ) : ℝ)))
      + ∑ g : Fin (k'+1) → Fin (m+1), (∏ j, Q (g j)) * ((-1:ℝ) ^ t *
      Real.cos (θ * ∑ j, ((((g j : ℕ) : ℤ) - ((g 0 : ℕ) : ℤ) : ℤ) : ℝ)))) / 2)
      < ∑ i, (-1:ℝ) ^ t * Real.cos (θ * ∑ j, ((D i j : ℤ) : ℝ))}, ?_⟩
  rw [ge_iff_le, obs_eq]
  refine le_trans hcheb (le_trans (le_of_eq ?_) (le_abs_self _))
  rw [← sum_sub_distrib]
  refine sum_congr rfl (fun z _ => ?_)
  dsimp only
  simp only [Set.mem_setOf_eq]
  split_ifs <;> ring

lemma lower_main (m k : ℕ) (hm4 : 4 ≤ m) (hme : Even m) (hk64 : 64 * m ≤ k * k) (hkm : k ≤ m) :
    ∀ b : ℕ, 1 ≤ b → (∀ P Q, okP m P 0 → okP m Q 1 →
      ∃ A, |obsP m k b P A - obsP m k b Q A| ≥ 1/2) → 1/128 * m / k ≤ Real.log (1+(b:ℝ)) := by
  intro b hb hsep
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk64; omega)
  have hk64' : 64 ≤ k :=
    Nat.le_of_mul_le_mul_right (le_trans (Nat.mul_le_mul_left 64 hkm) hk64) hk0
  have hm64 : 64 ≤ m := le_trans hk64' hkm
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨A, hA⟩ := hsep (P0 m) (Q0 m) (P0_ok m hme (by omega)) (Q0_ok m hme (by omega))
  have hL0 : 0 < 8 * (k' + 1) := by omega
  obtain ⟨n, r, hnr, hrL⟩ : ∃ n r, m - 1 = n * (8 * (k' + 1)) + r ∧ r < 8 * (k' + 1) :=
    ⟨(m - 1) / (8 * (k' + 1)), (m - 1) % (8 * (k' + 1)),
      (Nat.div_add_mod' _ _).symm, Nat.mod_lt _ hL0⟩
  have hmL : m = r + (n * (8 * (k' + 1)) + 1) := by omega
  obtain ⟨hP0, hP1, -⟩ := P0_ok m hme (by omega)
  obtain ⟨hQ0, hQ1, -⟩ := Q0_ok m hme (by omega)
  have hwP0 : ∀ g : Fin (k'+1) → Fin (m+1), 0 ≤ ∏ j, P0 m (g j) :=
    fun g => prod_nonneg fun j _ => (hP0 _).1
  have hwQ0 : ∀ g : Fin (k'+1) → Fin (m+1), 0 ≤ ∏ j, Q0 m (g j) :=
    fun g => prod_nonneg fun j _ => (hQ0 _).1
  have hwP1 : ∑ g : Fin (k'+1) → Fin (m+1), ∏ j, P0 m (g j) = 1 := by
    rw [sum_prod_eq, hP1, one_pow]
  have hwQ1 : ∑ g : Fin (k'+1) → Fin (m+1), ∏ j, Q0 m (g j) = 1 := by
    rw [sum_prod_eq, hQ1, one_pow]
  have hyb := hybrid (fun g : Fin (k'+1) → Fin (m+1) => ∏ j, P0 m (g j))
    (fun g : Fin (k'+1) → Fin (m+1) => ∏ j, Q0 m (g j)) hwP0 hwQ0 hwP1 hwQ1
    (fun g : Fin (k'+1) → Fin (m+1) => fun j => ((g j : ℕ) : ℤ) - ((g 0 : ℕ) : ℤ))
    (2 / 2 ^ n) (fun G hG => lower_single 0 m (8 * (k' + 1)) n r hmL (by omega) G hG) b
    (fun D => if D ∈ A then (1:ℝ) else 0) (fun y => by split_ifs <;> norm_num)
  have h1' : |obsP m (k'+1) b (P0 m) A - obsP m (k'+1) b (Q0 m) A| ≤ b * (2 / 2 ^ n) := by
    rw [obs_eq]; exact hyb
  have h1 : (1:ℝ) / 2 ≤ b * (2 / 2 ^ n) := le_trans hA h1'
  have h2n := two_pow_le (b:ℝ) n h1
  have hmLR : (m:ℝ) = r + (n * (8 * ((k':ℝ) + 1)) + 1) := by exact_mod_cast hmL
  have hrLR : (r:ℝ) < 8 * ((k':ℝ) + 1) := by exact_mod_cast hrL
  have ht := ratio_lt (m:ℝ) (r:ℝ) (n:ℝ) ((k':ℝ) + 1) (by linarith [(Nat.cast_nonneg k' : (0:ℝ) ≤ k')]) hmLR hrLR (by positivity)
  have hcast : (((k' + 1 : ℕ)) : ℝ) = (k':ℝ) + 1 := by push_cast; ring
  rw [hcast, show (1:ℝ) / 128 * m / ((k':ℝ) + 1) = (m / ((k':ℝ) + 1)) / 128 by ring]
  exact lower_final _ (b:ℝ) n (by exact_mod_cast hb) h2n ht

end mainsec

end QDX3

theorem Conjectures.TriangleLogSaving.X03 : (
open scoped Classical in
∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ m₀ : ℕ, 4 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → Even m →
let ok := fun (P : Fin (m+1) → ℝ) (b : ℕ) =>
 (∀ i, 0 ≤ P i ∧ P i = P (Fin.rev i) ∧ (P i ≠ 0 → i.val % 2 = b)) ∧
 (∑ i, P i) = 1 ∧ (∑ i, P i * ((i.val:ℝ)-(m:ℝ)/2)^2) ≤ (m:ℝ)
∀ k : ℕ, 64*m ≤ k*k → k ≤ m →
 let obs := fun (b : ℕ) (P : Fin (m+1) → ℝ) (A : Set (Fin b → Fin k → ℤ)) =>
  ∑ x : Fin b → Fin k → Fin (m+1),
   if (fun i j => ((x i j).val:ℤ)-(x i ⟨0, Nat.zero_lt_of_lt j.isLt⟩).val) ∈ A then
    ∏ i, ∏ j, P (x i j) else 0
 let sep := fun b => ∀ P Q, ok P 0 → ok Q 1 → ∃ A, |obs b P A - obs b Q A| ≥ 1/2
 (∃ b, 1 ≤ b ∧ sep b ∧ Real.log (1+(b:ℝ)) ≤ C*m/k) ∧
 ∀ b, 1 ≤ b → sep b → c*m/k ≤ Real.log (1+(b:ℝ))
) := by
  refine ⟨1/128, 45, by norm_num, by norm_num, 4, le_refl _, ?_⟩
  intro m hm4 hmeven ok k hk64 hkm obs sep
  exact ⟨QDX3.upper_main m k hm4 hmeven hk64 hkm, QDX3.lower_main m k hm4 hmeven hk64 hkm⟩

