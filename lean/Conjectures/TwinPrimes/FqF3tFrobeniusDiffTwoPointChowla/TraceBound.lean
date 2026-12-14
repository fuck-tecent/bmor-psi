import Conjectures.TwinPrimes.FqF3tFrobeniusDiffTwoPointChowla.Comparison

/-
The adjacency operator is symmetric. Repeated Cauchy–Schwarz bounds its bilinear form by a
high even moment. Bound the trace on a ball by the closed walk estimate.
-/

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

def opposite (a : Move) : Move := (a.1, !a.2)

theorem opposite_twice (a : Move) : opposite (opposite a) = a := by
  simp only [opposite, Bool.not_not]

def dirac (x y : Poly) := flag (y = x)

theorem dirac_le (x y : Poly) : |dirac x y| ≤ 1 := by
  rw [dirac, abs_of_nonneg (flag_pos _)]
  exact flag_le _

theorem left_dirac (n : ℕ) {x : Poly} (hx : x ∈ MD n) (f : Poly → ℝ) :
    avg n (fun y => dirac x y * f y) = ((3 : ℝ)^n)⁻¹ * f x := by
  unfold avg dirac
  rw [flag_sum, filter_eq' _ x, ite_eq_left hx, sum_singleton]

theorem right_dirac (n : ℕ) {x : Poly} (hx : x ∈ MD n) (f : Poly → ℝ) :
    avg n (fun y => f y * dirac x y) = ((3 : ℝ)^n)⁻¹ * f x := by
  rw [← left_dirac n hx f]
  exact avg_congr fun y _ => mul_comm _ _

namespace Network

structure Symmetry (G : Network) (n r : ℕ) : Prop where
  size : r ≤ n
  shift : ∀ p ∈ G.primes, ∀ a ∈ G.choices, G.jump p a ∈ ball r
  divides_jump : ∀ p ∈ G.primes, ∀ a ∈ G.choices, p ∣ G.jump p a
  reversal : ∀ a ∈ G.choices, opposite a ∈ G.choices
  neg : ∀ p ∈ G.primes, ∀ a ∈ G.choices, G.jump p (opposite a) = -G.jump p a
  swap : ∀ p ∈ G.primes, ∀ a ∈ G.choices, ∀ s t, G.gate p a s t ↔ G.gate p (opposite a) t s

variable (G : Network)

def weight (p : Poly) (a : Move) (x : Poly) :=
  flag (G.useEdge p a G.aux x) * fluct p 0 x

def act (f : Poly → ℝ) (x : Poly) :=
  ∑ p ∈ G.primes, ∑ a ∈ G.choices, G.weight p a x * f (x + G.jump p a)

def power : ℕ → (Poly → ℝ) → Poly → ℝ
| 0, f => f
| k+1, f => G.act (power k f)

theorem power_add (j k : ℕ) (f : Poly → ℝ) : G.power (j+k) f = G.power j (G.power k f) := by
  induction j with
  | zero => rw [zero_add, power]
  | succ j ih => rw [Nat.succ_add, power, ih, power]

theorem walk_eq (k : ℕ) (x z : Poly) (f : Poly → ℝ) :
    walk (G.board x) (fun w => f (x + w)) k z x = G.power k f (x + z) := by
  induction k generalizing z with
  | zero => rw [walk, power]
  | succ k ih =>
    rw [G.walk_step, power, act]
    refine sum_congr rfl fun p _ => sum_congr rfl fun a _ => ?_
    rw [ih, weight, add_assoc, ← mul_assoc]
    simp only [fluct, hit, add_zero]

theorem trace_eq (m : ℕ) (x : Poly) :
    G.power m (dirac x) x = walk (G.board x) (dirac 0) m 0 x := by
  have he : (fun w => dirac x (x + w)) = dirac 0 := by
    funext w
    simp only [dirac, add_eq_left]
  have := G.walk_eq m x 0 (dirac x)
  rwa [he, add_zero, eq_comm] at this

variable {G} {n r : ℕ}

theorem Symmetry.invert (h : G.Symmetry n r) {p : Poly} (hp : p ∈ G.primes)
    {a : Move} (ha : a ∈ G.choices) (x : Poly) :
    G.weight p (opposite a) (x + G.jump p a) = G.weight p a x := by
  have hd : p ∣ (x + G.jump p a) - x := by rw [add_sub_cancel_left]; exact h.divides_jump p hp a ha
  rw [weight, weight, useEdge, useEdge, h.neg p hp a ha, add_neg_cancel_right,
    local_fluct p 0 _ _ hd, h.swap p hp a ha]

theorem Symmetry.adjoint (h : G.Symmetry n r) (f g : Poly → ℝ) :
    avg n (fun x => f x * G.act g x) = avg n (fun x => G.act f x * g x) := by
  let L := fun p a x => f x * (G.weight p a x * g (x + G.jump p a))
  let R := fun p a x => G.weight p a x * f (x + G.jump p a) * g x
  simp only [act, mul_sum, sum_mul]
  rw [avg_sum n G.primes (fun p x => ∑ a ∈ G.choices, L p a x),
    avg_sum n G.primes (fun p x => ∑ a ∈ G.choices, R p a x)]
  refine sum_congr rfl fun p hp => ?_
  rw [avg_sum n _ (L p), avg_sum n _ (R p)]
  refine sum_nbij' opposite opposite h.reversal h.reversal (fun a _ => opposite_twice a)
    (fun a _ => opposite_twice a) fun a ha => ?_
  have hd : (G.jump p a).degree < (n : WithBot ℕ) :=
    (mem_ball.mp (h.shift p hp a ha)).trans_le (WithBot.coe_le_coe.mpr h.size)
  rw [← avg_shift hd (R p (opposite a))]
  refine avg_congr fun x _ => ?_
  dsimp [L,R]
  rw [h.invert hp ha, h.neg p hp a ha, add_neg_cancel_right]
  ring

theorem Symmetry.adjoint_power (h : G.Symmetry n r) (k : ℕ) (f g : Poly → ℝ) :
    avg n (fun x => f x * G.power k g x) = avg n (fun x => G.power k f x * g x) := by
  induction k generalizing f with
  | zero => rw [power, power]
  | succ k ih =>
    rw [power, h.adjoint, ih]
    have he : G.power k (G.act f) = G.power (k+1) f := by
      rw [G.power_add, power, power]
    rw [he]

theorem Symmetry.symmetric (h : G.Symmetry n r) (k : ℕ) {x y : Poly} (hx : x ∈ MD n)
    (hy : y ∈ MD n) : G.power k (dirac x) y = G.power k (dirac y) x := by
  have he := h.adjoint_power k (dirac y) (dirac x)
  rw [left_dirac n hy, right_dirac n hx] at he
  exact mul_left_cancel₀ (by positivity) he

end Network

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

theorem zero_ball (r : ℕ) : (0 : Poly) ∈ ball r := by
  rw [mem_ball, degree_zero]
  exact WithBot.bot_lt_coe _

theorem plus_ball {z w : Poly} {r : ℕ} (hz : z ∈ ball r) (hw : w ∈ ball r) :
    z + w ∈ ball r := mem_ball.mpr (degree_add_le _ _ |>.trans_lt
      (max_lt (mem_ball.mp hz) (mem_ball.mp hw)))

theorem ball_size (r : ℕ) : (ball r).card = 3^r := by
  rw [ball, card_image_of_injective _ (fun _ _ he => sub_left_injective he), card_MD, ZMod.card]

namespace Network

variable {G : Network} {n r : ℕ}

theorem Symmetry.expand (h : G.Symmetry n r) (k : ℕ) (x : Poly) (f : Poly → ℝ)
    {z : Poly} (hz : z ∈ ball r) :
    G.power k f (x + z) = ∑ d ∈ ball r, G.power k (dirac (x+d)) (x+z) * f (x+d) := by
  induction k generalizing z with
  | zero =>
    simp only [power, dirac, add_right_inj]
    rw [flag_sum _ (fun d => z = d) (fun d => f (x + d)), filter_eq _ z,
      ite_eq_left hz, sum_singleton]
  | succ k ih =>
    simp only [power, act, sum_mul, add_assoc]
    rw [sum_comm (s := ball r)]
    refine sum_congr rfl fun p hp => ?_
    rw [sum_comm (s := ball r)]
    refine sum_congr rfl fun a ha => ?_
    rw [ih (plus_ball hz (h.shift p hp a ha)), mul_sum]
    exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem Symmetry.at_zero (h : G.Symmetry n r) (k : ℕ) (x : Poly) (f : Poly → ℝ) :
    G.power k f x = ∑ d ∈ ball r, G.power k (dirac (x+d)) x * f (x+d) := by
  simpa only [add_zero] using h.expand k x f (zero_ball r)

theorem Symmetry.diagonal (h : G.Symmetry n r) (k : ℕ) {x : Poly} (hx : x ∈ MD n) :
    G.power (k+k) (dirac x) x = ∑ d ∈ ball r, (G.power k (dirac (x+d)) x) ^ 2 := by
  rw [power_add, h.at_zero]
  refine sum_congr rfl fun d hd => ?_
  have hy : x + d ∈ MD n := add_short hx ((mem_ball.mp hd).trans_le (WithBot.coe_le_coe.mpr h.size))
  rw [h.symmetric k hx hy, sq]

theorem Symmetry.cs (h : G.Symmetry n r) (k : ℕ) {x : Poly} (hx : x ∈ MD n)
    {f : Poly → ℝ} (hf : ∀ y, |f y| ≤ 1) :
    (G.power k f x) ^ 2 ≤ (3 : ℝ)^r * G.power (k+k) (dirac x) x := by
  let w := fun d => G.power k (dirac (x+d)) x
  have h₁ : ∑ d ∈ ball r, f (x+d)^2 ≤ (3 : ℝ)^r := by
    apply le_trans (b := ∑ _d ∈ ball r, (1 : ℝ) ^ 2)
    · exact sum_le_sum fun d _ => (sq_le_sq.mpr (by rw [abs_one]; exact hf _))
    simp only [sum_const, one_pow, nsmul_eq_mul, mul_one, ball_size,
      Nat.cast_pow, Nat.cast_ofNat, le_refl]
  rw [h.at_zero, h.diagonal k hx, mul_comm ((3 : ℝ) ^ r)]
  exact (sum_mul_sq_le_sq_mul_sq (ball r) w (fun d => f (x+d))).trans
    (mul_le_mul_of_nonneg_left h₁ (sum_nonneg fun _ _ => sq_nonneg _))

def momentForm (G : Network) (n k : ℕ) (f : Poly → ℝ) :=
  avg n (fun x => f x * G.power k f x)

theorem Symmetry.even (h : G.Symmetry n r) (k : ℕ) (f : Poly → ℝ) :
    G.momentForm n (k+k) f = avg n (fun x => G.power k f x ^ 2) := by
  rw [momentForm, power_add, h.adjoint_power]
  simp only [sq]

theorem Symmetry.high (h : G.Symmetry n r) (k : ℕ) {f : Poly → ℝ} (hf : ∀ y, |f y| ≤ 1) :
    |G.momentForm n (k+k) f| ≤ (3 : ℝ)^r * avg n (fun x => G.power (k+k) (dirac x) x) := by
  rw [h.even, abs_of_nonneg (avg_nonneg fun _ _ => sq_nonneg _), ← avg_smul]
  exact avg_le fun _ hx => h.cs k hx hf

theorem Symmetry.raise (h : G.Symmetry n r) (k : ℕ) {f : Poly → ℝ} {U : ℝ}
    (hu : avg n (fun x => f x ^ 2) ≤ U) :
    |G.momentForm n 1 f| ^ (2^k) * U ≤ U ^ (2^k) * |G.momentForm n (2^k) f| := by
  have hu₀ : 0 ≤ U := (avg_nonneg fun _ _ => sq_nonneg _).trans hu
  induction k with
  | zero => simp only [pow_zero, pow_one, mul_comm, le_refl]
  | succ k ih =>
    have hh : |G.momentForm n (2^k) f| ^ 2 ≤ U * |G.momentForm n (2^k + 2^k) f| := by
      rw [sq_abs, h.even, abs_of_nonneg (avg_nonneg fun _ _ => sq_nonneg _)]
      exact (avg_cs n f (G.power (2^k) f)).trans
        (mul_le_mul_of_nonneg_right hu (avg_nonneg fun _ _ => sq_nonneg _))
    rcases eq_or_lt_of_le hu₀ with he|he
    · rw [← he, mul_zero]
      positivity
    apply le_of_mul_le_mul_right _ he
    rw [pow_succ (2 : ℕ)]
    calc
      _ = (|G.momentForm n 1 f| ^ (2^k) * U) ^ 2 := by rw [pow_mul, mul_pow, sq U, mul_assoc]
      _ ≤ (U ^ (2^k) * |G.momentForm n (2^k) f|) ^ 2 := by gcongr
      _ ≤ (U ^ (2^k))^2 * (U * |G.momentForm n (2^k + 2^k) f|) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)
      _ = _ := by rw [pow_mul, mul_two]; ring

end Network

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

namespace Network

structure Control (G : Network) (n r m B : ℕ) (D R : ℝ) (P : Poly → Prop) : Prop where
  symmetry : G.Symmetry n r
  sep : G.Separated n m B
  bound : ∀ x, Tight (G.board x) n m D R
  size : r ≤ m
  large : 1 ≤ D
  eligible : ∀ p ∈ G.primes, ∀ a ∈ G.choices, ∀ x, G.useEdge p a G.aux x → P x

variable {G : Network} {n r m B : ℕ} {D R : ℝ} {P : Poly → Prop}

def budget (n m : ℕ) (P : Poly → Prop) := avg n (fun x => flag (P x)) + ((3 : ℝ)^m)⁻¹

theorem budget_pos (n m : ℕ) (P : Poly → Prop) : 0 < budget n m P :=
  by exact add_pos_of_nonneg_of_pos (avg_nonneg fun _ _ => flag_pos _) (by positivity)

theorem Control.trace (h : G.Control n r m B D R P) (hm : 0 < m) :
    avg n (fun x => G.power m (dirac x) x) ≤ budget n m P * (16 * D * R) ^ m := by
  have hR := (h.bound 0).large
  have hD := h.large
  have h₁ : 1 ≤ (16 * D * R)^m :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by norm_num) hD) hR)
  have ht (x : Poly) : avg n (walk (G.board x) (dirac 0) m 0) ≤ flag (P x) * (16 * D * R)^m := by
    by_cases hx : P x
    · rw [flag_yes hx, one_mul]
      exact (le_abs_self _).trans ((h.bound x).walk_bound (dirac_le 0) 0)
    have he (p : Poly) (hp : p ∈ G.primes) : (G.board x).row 0 p = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨ha,he⟩ := mem_filter.mp ha
      rw [add_zero] at he
      exact hx (h.eligible _ hp _ ha _ he)
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hz (y : Poly) : walk (G.board x) (dirac 0) m 0 y = 0 := by
      rw [hk, walk]
      exact sum_eq_zero fun p hp => by rw [he p hp, sum_empty]
    rw [funext hz, avg_const, flag_no hx, zero_mul]
  simp only [trace_eq]
  have he := le_of_abs_le (walk_decouple h.sep (dirac_le 0) hm)
  unfold budget
  rw [add_mul, ← avg_mul]
  exact (sub_le_iff_le_add'.mp he).trans
    (add_le_add (avg_le fun x _ => ht x) (le_mul_of_one_le_right (by positivity) h₁))

theorem Control.high (h : G.Control n r m B D R P) {j : ℕ} (hm : m = j+j) (hm₀ : 0 < m)
    {f : Poly → ℝ} (hf : ∀ y, |f y| ≤ 1) :
    |G.momentForm n m f| ≤ budget n m P * (48 * D * R) ^ m := by
  have he := h.symmetry.high j hf
  rw [← hm] at he
  have hR := (h.bound 0).large
  have hD := h.large
  have hU := budget_pos n m P
  exact he.trans (calc
    _ ≤ (3 : ℝ)^r * (budget n m P * (16 * D * R) ^ m) :=
      mul_le_mul_of_nonneg_left (h.trace hm₀) (by positivity)
    _ ≤ (3 : ℝ)^m * (budget n m P * (16 * D * R) ^ m) := by
      gcongr
      · norm_num
      · exact h.size
    _ = _ := by rw [mul_left_comm, ← mul_pow]; ring)

theorem Control.norm (h : G.Control n r m B D R P) {k : ℕ} (hm : m = 2^(k+1))
    {f : Poly → ℝ} (hf : ∀ y, |f y| ≤ 1) (hs : ∀ y, ¬P y → f y = 0) :
    |G.momentForm n 1 f| ≤ budget n m P * (48 * D * R) := by
  have hu : avg n (fun x => f x ^ 2) ≤ budget n m P := by
    unfold budget
    apply le_add_of_le_of_nonneg _ (by positivity)
    refine avg_le fun x _ => ?_
    by_cases hx : P x
    · rw [flag_yes hx]
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hf x)
    rw [flag_no hx, hs x hx, zero_pow (by decide : 2 ≠ 0)]
  have hU := budget_pos n m P
  have hR := (h.bound 0).large
  have hD := h.large
  have hm₀ : 0 < m := by rw [hm]; positivity
  have he := h.symmetry.raise (k+1) hu
  rw [← hm] at he
  apply le_of_pow_le_pow_left₀ hm₀.ne' (by positivity)
  apply le_of_mul_le_mul_right _ hU
  exact he.trans (calc
    _ ≤ budget n m P ^ m * (budget n m P * (48 * D * R)^m) :=
      mul_le_mul_of_nonneg_left (h.high (by rw [hm, pow_succ, mul_two]) hm₀ hf) (by positivity)
    _ = _ := by rw [mul_pow]; ring)

theorem Control.form (h : G.Control n r m B D R P) {k : ℕ} (hm : m = 2^(k+1))
    {f : Poly → ℝ} (hf : ∀ y, |f y| ≤ 1) :
    |avg n (fun x => f x * G.act f x)| ≤ budget n m P * (48 * D * R) := by
  let g := fun x => flag (P x) * f x
  have hg (y : Poly) : |g y| ≤ 1 := by
    rw [show g y = flag (P y) * f y from rfl, abs_mul, abs_of_nonneg (flag_pos _)]
    exact (mul_le_of_le_one_right (flag_pos _) (hf _)).trans (flag_le _)
  have hs (y : Poly) (hy : ¬P y) : g y = 0 := by rw [show g y = flag (P y) * f y from rfl, flag_no hy, zero_mul]
  have he : avg n (fun x => f x * G.act f x) = G.momentForm n 1 g := by
    rw [momentForm, power, power]
    refine avg_congr fun x _ => ?_
    simp only [act, mul_sum]
    refine sum_congr rfl fun p hp => sum_congr rfl fun a ha => ?_
    by_cases h₀ : G.useEdge p a G.aux x
    · have h₁ : G.useEdge p (opposite a) G.aux (x + G.jump p a) := by
        rw [useEdge, h.symmetry.neg p hp a ha, add_neg_cancel_right, ← h.symmetry.swap p hp a ha]
        exact h₀
      simp only [g, flag_yes (h.eligible p hp a ha x h₀),
        flag_yes (h.eligible p hp _ (h.symmetry.reversal _ ha) _ h₁),one_mul]
    simp only [weight, flag_no h₀, zero_mul, mul_zero]
  rw [he]
  exact h.norm hm hg hs

end Network

end

end F3Chowla

end
