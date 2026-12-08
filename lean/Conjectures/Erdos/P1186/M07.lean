import Conjectures.Erdos.P1186.M07A

/- M07: PART 2 OF M07 FAR-CUT FRAMEWORK (SPLIT FOR POLICY V3.2 <= 128 KIB/FILE).
   UPSTREAM CREDITS, FULL APACHE-2.0, MIT, CC BY 4.0, AND NOTICES IN CONJECTURES/ERDOS/P1186.LEAN. -/

namespace Erdos1186Port.FarNight2

open Finset
def dotL : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dotL as bs
  | _, _ => 0

theorem dotL_comm : ∀ a b : List ℤ, dotL a b = dotL b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
      simp only [dotL]
      rw [dotL_comm as bs, mul_comm]

theorem dotL_eq_sum : ∀ (a b : List ℤ) (n : ℕ), a.length ≤ n →
    dotL a b = ∑ k ∈ range n, a.getD k 0 * b.getD k 0
  | [], b, n, _ => by
      cases b <;> simp [dotL]
  | x :: as, b, n, h => by
      cases n with
      | zero => simp at h
      | succ m =>
        cases b with
        | nil => simp [dotL]
        | cons y bs =>
          have ih := dotL_eq_sum as bs m (by simpa using h)
          rw [Finset.sum_range_succ']
          simp [dotL, ih]
          ring
theorem psd_of_dom (L : ℕ) (E : ℕ → ℕ → ℝ) (hsym : ∀ i j, E i j = E j i)
    (hdom : ∀ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, |E i j| ≤ 2 * E i i) (x : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, E i j * x i * x j := by
  have key : ∀ i j, 0 ≤ E i j * x i * x j + |E i j| / 2 * (x i ^ 2 + x j ^ 2)
      - (if i = j then (E i i + |E i i|) * x i ^ 2 else 0) := by
    intro i j
    by_cases h : i = j
    · subst h
      simp
      ring_nf
      exact le_refl _
    · simp only [h, if_false, sub_zero]
      rcases abs_cases (E i j) with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]
        nlinarith [sq_nonneg (x i + x j), abs_nonneg (E i j)]
      · rw [h1]
        have := abs_nonneg (E i j)
        rw [h1] at this
        nlinarith [sq_nonneg (x i - x j)]
  have h1 : 0 ≤ ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, (E i j * x i * x j + |E i j| / 2 * (x i ^ 2 + x j ^ 2)
      - (if i = j then (E i i + |E i i|) * x i ^ 2 else 0)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => key i j
  
  have hA : ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, |E i j| / 2 * x i ^ 2 =
      ∑ i ∈ Icc 1 L, (∑ j ∈ Icc 1 L, |E i j|) / 2 * x i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul, ← Finset.sum_div]
  have hB : ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, |E i j| / 2 * x j ^ 2 =
      ∑ i ∈ Icc 1 L, (∑ j ∈ Icc 1 L, |E i j|) / 2 * x i ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul, ← Finset.sum_div]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym]
  have hC : ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, (if i = j then (E i i + |E i i|) * x i ^ 2 else 0) =
      ∑ i ∈ Icc 1 L, (E i i + |E i i|) * x i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_ite_eq]
    simp [hi]
  have hsplit : ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, (E i j * x i * x j + |E i j| / 2 * (x i ^ 2 + x j ^ 2)
      - (if i = j then (E i i + |E i i|) * x i ^ 2 else 0)) =
      (∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, E i j * x i * x j)
      + (∑ i ∈ Icc 1 L, (∑ j ∈ Icc 1 L, |E i j|) / 2 * x i ^ 2) * 2
      - ∑ i ∈ Icc 1 L, (E i i + |E i i|) * x i ^ 2 := by
    have e1 : ∀ i j, E i j * x i * x j + |E i j| / 2 * (x i ^ 2 + x j ^ 2)
        - (if i = j then (E i i + |E i i|) * x i ^ 2 else 0)
        = E i j * x i * x j + (|E i j| / 2 * x i ^ 2 + |E i j| / 2 * x j ^ 2)
          - (if i = j then (E i i + |E i i|) * x i ^ 2 else 0) := fun i j => by ring
    simp only [e1, Finset.sum_sub_distrib, Finset.sum_add_distrib, hA, hB, hC]
    ring
  rw [hsplit] at h1
  have h2 : ∑ i ∈ Icc 1 L, (∑ j ∈ Icc 1 L, |E i j|) / 2 * x i ^ 2 ≤
      ∑ i ∈ Icc 1 L, E i i * x i ^ 2 := by
    apply Finset.sum_le_sum
    intro i hi
    have := hdom i hi
    have hx := sq_nonneg (x i)
    nlinarith
  have h3 : 0 ≤ ∑ i ∈ Icc 1 L, (|E i i| - E i i) * x i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [le_abs_self (E i i)]) (sq_nonneg _)
  have h4 : ∑ i ∈ Icc 1 L, (E i i + |E i i|) * x i ^ 2 =
      ∑ i ∈ Icc 1 L, E i i * x i ^ 2 + ∑ i ∈ Icc 1 L, |E i i| * x i ^ 2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h5 : ∑ i ∈ Icc 1 L, (|E i i| - E i i) * x i ^ 2 =
      ∑ i ∈ Icc 1 L, |E i i| * x i ^ 2 - ∑ i ∈ Icc 1 L, E i i * x i ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith

theorem gram_nonneg (L n : ℕ) (c : ℕ → ℕ → ℝ) (x : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, (∑ k ∈ range n, c i k * c j k) * x i * x j := by
  have e : ∀ i j, (∑ k ∈ range n, c i k * c j k) * x i * x j =
      ∑ k ∈ range n, (c i k * x i) * (c j k * x j) := by
    intro i j
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have : ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, (∑ k ∈ range n, c i k * c j k) * x i * x j =
      ∑ k ∈ range n, (∑ i ∈ Icc 1 L, c i k * x i) ^ 2 := by
    simp only [e, sq, Finset.sum_mul_sum]
    calc _ = ∑ i ∈ Icc 1 L, ∑ k ∈ range n, ∑ j ∈ Icc 1 L, (c i k * x i) * (c j k * x j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [this]
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

end Erdos1186Port.FarNight2

section

namespace Erdos1186Port.FarEx

open Finset Erdos1186Port.FarDay Erdos1186Port.FarNight2 Erdos1186Port.FarNight2M2

def dec (W r j : ℕ) : ℤ := (((r / 2 ^ (W * j)) % 2 ^ W : ℕ) : ℤ) - ((2 ^ (W - 1) : ℕ) : ℤ)

def tb (W : ℕ) (rows : List ℕ) (i j : ℕ) : ℤ := dec W (rows.getD i 0) j

def vc (W : ℕ) (v : ℕ) (i : ℕ) : ℤ := dec W v i

theorem sum_Icc_one {β : Type*} [AddCommMonoid β] (L : ℕ) (f : ℕ → β) :
    ∑ a ∈ Icc 1 L, f a = ∑ t ∈ range L, f (1 + t) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]

noncomputable def evq (n : ℕ) (c0 : ℤ) (l : ℕ → ℤ) (q : ℕ → ℕ → ℤ) (y : ℕ → ℝ) : ℝ :=
  (c0 : ℝ) + ∑ i ∈ range n, (l i : ℝ) * y i + ∑ i ∈ range n, ∑ j ∈ range n, (q i j : ℝ) * (y i * y j)

theorem evq_add (n : ℕ) (c0 c0' : ℤ) (l l' : ℕ → ℤ) (q q' : ℕ → ℕ → ℤ) (y : ℕ → ℝ) :
    evq n (c0 + c0') (fun i => l i + l' i) (fun i j => q i j + q' i j) y
      = evq n c0 l q y + evq n c0' l' q' y := by
  unfold evq
  push_cast
  simp only [add_mul, Finset.sum_add_distrib]
  ring

theorem evq_neg (n : ℕ) (c0 : ℤ) (l : ℕ → ℤ) (q : ℕ → ℕ → ℤ) (y : ℕ → ℝ) :
    evq n (-c0) (fun i => -l i) (fun i j => -q i j) y = -evq n c0 l q y := by
  unfold evq
  push_cast
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

theorem evq_smul (n : ℕ) (u c0 : ℤ) (l : ℕ → ℤ) (q : ℕ → ℕ → ℤ) (y : ℕ → ℝ) :
    (u : ℝ) * evq n c0 l q y = evq n (u * c0) (fun i => u * l i) (fun i j => u * q i j) y := by
  unfold evq
  have h1 : (u : ℝ) * ∑ i ∈ range n, (l i : ℝ) * y i = ∑ i ∈ range n, ((u * l i : ℤ) : ℝ) * y i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  have h2 : (u : ℝ) * ∑ i ∈ range n, ∑ j ∈ range n, (q i j : ℝ) * (y i * y j)
      = ∑ i ∈ range n, ∑ j ∈ range n, ((u * q i j : ℤ) : ℝ) * (y i * y j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  rw [mul_add, mul_add, h1, h2]
  push_cast
  ring

theorem sum_sym (n : ℕ) (q q' : ℕ → ℕ → ℤ) (y : ℕ → ℝ)
    (hq : ∀ i < n, ∀ j < n, q i j + q j i = q' i j + q' j i) :
    ∑ i ∈ range n, ∑ j ∈ range n, (q i j : ℝ) * (y i * y j)
      = ∑ i ∈ range n, ∑ j ∈ range n, (q' i j : ℝ) * (y i * y j) := by
  have e1 : ∑ i ∈ range n, ∑ j ∈ range n, (q i j : ℝ) * (y i * y j)
      = ∑ i ∈ range n, ∑ j ∈ range n, (q j i : ℝ) * (y i * y j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have e2 : ∑ i ∈ range n, ∑ j ∈ range n, (q' i j : ℝ) * (y i * y j)
      = ∑ i ∈ range n, ∑ j ∈ range n, (q' j i : ℝ) * (y i * y j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have e3 : ∑ i ∈ range n, ∑ j ∈ range n, ((q i j : ℝ) + (q j i : ℝ)) * (y i * y j)
      = ∑ i ∈ range n, ∑ j ∈ range n, ((q' i j : ℝ) + (q' j i : ℝ)) * (y i * y j) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    have := hq i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
    have : ((q i j : ℝ) + (q j i : ℝ)) = ((q' i j : ℝ) + (q' j i : ℝ)) := by exact_mod_cast this
    rw [this]
  simp only [add_mul, Finset.sum_add_distrib] at e3
  linarith

theorem evq_congr (n : ℕ) (c0 c0' : ℤ) (l l' : ℕ → ℤ) (q q' : ℕ → ℕ → ℤ) (y : ℕ → ℝ)
    (h0 : c0 = c0') (hl : ∀ i < n, l i = l' i) (hq : ∀ i < n, ∀ j < n, q i j + q j i = q' i j + q' j i) :
    evq n c0 l q y = evq n c0' l' q' y := by
  unfold evq
  rw [h0, sum_sym n q q' y hq]
  have : ∑ i ∈ range n, (l i : ℝ) * y i = ∑ i ∈ range n, (l' i : ℝ) * y i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hl i (Finset.mem_range.mp hi)]
  rw [this]

theorem sum_Icc_split {β : Type*} [AddCommMonoid β] (n : ℕ) (F : ℕ → β) :
    ∑ a ∈ Icc 1 (n + 1), F a = F 1 + ∑ i ∈ range n, F (i + 2) := by
  rw [sum_Icc_one, Finset.sum_range_succ', add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show 1 + (i + 1) = i + 2 by omega]

theorem gram_ev (n : ℕ) (M : ℕ → ℕ → ℤ) (x y : ℕ → ℝ) (h1 : x 1 = 1) (h2 : ∀ i, x (i + 2) = y i) :
    ∑ a ∈ Icc 1 (n + 1), ∑ b ∈ Icc 1 (n + 1), (M a b : ℝ) * x a * x b =
      evq n (M 1 1) (fun i => M 1 (i + 2) + M (i + 2) 1) (fun i j => M (i + 2) (j + 2)) y := by
  have hs : ∀ a : ℕ, ∑ b ∈ Icc 1 (n + 1), (M a b : ℝ) * x a * x b
      = (M a 1 : ℝ) * x a * x 1 + ∑ j ∈ range n, (M a (j + 2) : ℝ) * x a * x (j + 2) :=
    fun a => sum_Icc_split n (fun b => (M a b : ℝ) * x a * x b)
  simp only [hs]
  rw [sum_Icc_split n (fun a => (M a 1 : ℝ) * x a * x 1 + ∑ j ∈ range n, (M a (j + 2) : ℝ) * x a * x (j + 2))]
  simp only [h1, h2]
  unfold evq
  push_cast
  simp only [Finset.sum_add_distrib, add_mul, mul_one, mul_assoc]
  ring

def A4v (G : Grid) (i j : ℕ) : ℕ :=
  if 1 ≤ 2 * ((G.lo j : ℤ) + 1) - G.hi i - 1 ∧ 2 * (G.hi j : ℤ) - ((G.lo i : ℤ) + 1) - 1 ≤ 1094 then
    4 * G.len i * G.len j
  else if 2 * (G.hi j : ℤ) - ((G.lo i : ℤ) + 1) - 1 ≤ -2 ∨ 1097 ≤ 2 * ((G.lo j : ℤ) + 1) - G.hi i - 1 then 0
  else G.A4 i j

theorem A4v_eq (G : Grid) (i j : ℕ) : A4v G i j = G.A4 i j := by
  unfold A4v
  split_ifs with h1 h2
  · unfold Grid.A4
    have hk : ∀ p ∈ Ioc (G.lo i) (G.hi i), ∀ q ∈ Ioc (G.lo j) (G.hi j), K4 1096 p q = 4 := by
      intro p hp q hq
      rw [Finset.mem_Ioc] at hp hq
      unfold K4
      rw [if_pos]
      push_cast
      omega
    rw [Finset.sum_congr rfl (fun p hp => Finset.sum_congr rfl (hk p hp))]
    simp only [Finset.sum_const, Nat.card_Ioc, smul_eq_mul]
    unfold Grid.len
    ring
  · unfold Grid.A4
    have hk : ∀ p ∈ Ioc (G.lo i) (G.hi i), ∀ q ∈ Ioc (G.lo j) (G.hi j), K4 1096 p q = 0 := by
      intro p hp q hq
      rw [Finset.mem_Ioc] at hp hq
      unfold K4
      rw [if_neg, if_neg, if_neg]
      · push_cast
        omega
      · push_cast
        omega
      · push_cast
        omega
    rw [Finset.sum_congr rfl (fun p hp => Finset.sum_congr rfl (hk p hp))]
    simp
  · rfl

def Qn : ℤ := 1099511627776

def Dz : ℤ := Qn * 360364800

def sgnP (G : Grid) (i j : ℕ) : ℤ := if G.sgn i * G.sgn j = 1 then 1 else -1

def Kp (G : Grid) (θ : ℤ) (i j : ℕ) : ℤ := 300 * (Qn - θ) * (G.len i : ℤ) * (G.len j : ℤ)

def cp (G : Grid) (θ : ℤ) (i j : ℕ) : ℤ :=
  if G.sgn i * G.sgn j = 1 then 75 * (Qn - θ) * (4 * (G.len i : ℤ) * (G.len j : ℤ) - (A4v G i j : ℤ))
  else 75 * θ * (A4v G i j : ℤ)

theorem pterm_scaled (G : Grid) (i j : ℕ) (θ : ℤ) (h0 : 0 ≤ θ) (h1 : θ ≤ Qn) (yi yj : ℝ) :
    ((sgnP G i j * Kp G θ i j : ℤ) : ℝ) * (yi * yj) - (cp G θ i j : ℝ)
      ≤ (Dz : ℝ) * G.pterm i j yi yj := by
  have hA := A4v_eq G i j
  unfold Grid.pterm sgnP Kp cp Grid.wt
  rw [hA]
  simp only [Qn, Dz] at *
  have hθ0 : (0 : ℝ) ≤ (θ : ℝ) := by exact_mod_cast h0
  have hθ1 : (θ : ℝ) ≤ 1099511627776 := by exact_mod_cast h1
  push_cast
  set a : ℝ := (G.len i : ℝ) with ha
  set b : ℝ := (G.len j : ℝ) with hb
  set A : ℝ := (G.A4 i j : ℝ) with hAd
  by_cases hs : G.sgn i * G.sgn j = 1
  · simp only [hs, if_true]
    set u : ℝ := a / 1096 * (b / 1096) * yi * yj - (a / 1096 * (b / 1096) - A / (4 * 1096 ^ 2)) with hu
    have hm1 : u ≤ max 0 u := le_max_right _ _
    have hm2 : 0 ≤ max 0 u := le_max_left _ _
    have key : (1099511627776 * 360364800 : ℝ) * ((1 - (θ : ℝ) / 1099511627776) * u)
        = 1 * (300 * (1099511627776 - (θ : ℝ)) * a * b) * (yi * yj)
          - 75 * (1099511627776 - (θ : ℝ)) * (4 * a * b - A) := by
      rw [hu]
      field_simp
      ring
    have hq : 0 ≤ 1 - (θ : ℝ) / 1099511627776 := by
      rw [sub_nonneg, div_le_one (by norm_num)]; exact hθ1
    have ht : 0 ≤ (θ : ℝ) / 1099511627776 := by positivity
    have hle : (1 - (θ : ℝ) / 1099511627776) * u ≤ max 0 u := by
      nlinarith [mul_nonneg hq (sub_nonneg.mpr hm1), mul_nonneg ht hm2]
    have hD : (0 : ℝ) ≤ 1099511627776 * 360364800 := by norm_num
    have hh := mul_le_mul_of_nonneg_left hle hD
    rw [← key]
    linarith
  · simp only [hs, if_false]
    set P : ℝ := a / 1096 * (b / 1096) * yi * yj with hP
    set Ain : ℝ := A / (4 * 1096 ^ 2) with hAin
    have hm1 : -Ain ≤ max (-Ain) (-P) := le_max_left _ _
    have hm2 : -P ≤ max (-Ain) (-P) := le_max_right _ _
    have key : (1099511627776 * 360364800 : ℝ) * ((θ : ℝ) / 1099511627776 * (-Ain)
          + (1 - (θ : ℝ) / 1099511627776) * (-P))
        = (-1 * (300 * (1099511627776 - (θ : ℝ)) * a * b)) * (yi * yj) - 75 * (θ : ℝ) * A := by
      rw [hP, hAin]
      field_simp
      ring
    have hq : 0 ≤ 1 - (θ : ℝ) / 1099511627776 := by
      rw [sub_nonneg, div_le_one (by norm_num)]; exact hθ1
    have ht : 0 ≤ (θ : ℝ) / 1099511627776 := by positivity
    have hle : (θ : ℝ) / 1099511627776 * (-Ain) + (1 - (θ : ℝ) / 1099511627776) * (-P)
        ≤ max (-Ain) (-P) := by
      nlinarith [mul_nonneg ht (sub_nonneg.mpr hm1), mul_nonneg hq (sub_nonneg.mpr hm2)]
    have hD : (0 : ℝ) ≤ 1099511627776 * 360364800 := by norm_num
    have hh := mul_le_mul_of_nonneg_left hle hD
    rw [← key]
    linarith

end Erdos1186Port.FarEx

end

section

namespace Erdos1186Port.FarEx

open Finset Erdos1186Port.FarDay Erdos1186Port.FarNight2 Erdos1186Port.FarNight2M2

noncomputable def afn (n : ℕ) (c : ℤ) (e : ℕ → ℤ) (y : ℕ → ℝ) : ℝ := (c : ℝ) + ∑ k ∈ range n, (e k : ℝ) * y k

theorem afn_mul (n : ℕ) (c d : ℤ) (e f : ℕ → ℤ) (y : ℕ → ℝ) :
    afn n c e y * afn n d f y = evq n (c * d) (fun i => c * f i + d * e i) (fun i j => e i * f j) y := by
  unfold afn evq
  have h1 : ∑ i ∈ range n, (((c * f i + d * e i : ℤ) : ℝ)) * y i
      = (c : ℝ) * ∑ i ∈ range n, (f i : ℝ) * y i + (d : ℝ) * ∑ i ∈ range n, (e i : ℝ) * y i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  have h2 : (∑ i ∈ range n, (e i : ℝ) * y i) * ∑ j ∈ range n, (f j : ℝ) * y j
      = ∑ i ∈ range n, ∑ j ∈ range n, ((e i * f j : ℤ) : ℝ) * (y i * y j) := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  rw [h1, ← h2]
  push_cast
  ring

theorem sum2_aff (n : ℕ) (u t u' t' : ℤ) (C : ℕ → ℕ → ℤ) (y : ℕ → ℝ) :
    ∑ i ∈ range n, ∑ j ∈ range n, (C i j : ℝ) * (((u : ℝ) + t * y i) * ((u' : ℝ) + t' * y j))
      = evq n (u * u' * ∑ i ∈ range n, ∑ j ∈ range n, C i j)
          (fun a => u * t' * (∑ i ∈ range n, C i a) + t * u' * (∑ j ∈ range n, C a j))
          (fun i j => t * t' * C i j) y := by
  unfold evq
  have key : ∀ i j, (C i j : ℝ) * (((u : ℝ) + t * y i) * ((u' : ℝ) + t' * y j))
      = ((u * u' : ℤ) : ℝ) * (C i j : ℝ) + ((u * t' : ℤ) : ℝ) * (C i j : ℝ) * y j
        + ((t * u' : ℤ) : ℝ) * (C i j : ℝ) * y i + ((t * t' * C i j : ℤ) : ℝ) * (y i * y j) := by
    intro i j
    push_cast
    ring
  simp only [key, Finset.sum_add_distrib]
  have e1 : ∑ i ∈ range n, ∑ j ∈ range n, ((u * u' : ℤ) : ℝ) * (C i j : ℝ)
      = ((u * u' * ∑ i ∈ range n, ∑ j ∈ range n, C i j : ℤ) : ℝ) := by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  have e2 : ∑ i ∈ range n, ∑ j ∈ range n, ((u * t' : ℤ) : ℝ) * (C i j : ℝ) * y j
      = ∑ a ∈ range n, ((u * t' * ∑ i ∈ range n, C i a : ℤ) : ℝ) * y a := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
  have e3 : ∑ i ∈ range n, ∑ j ∈ range n, ((t * u' : ℤ) : ℝ) * (C i j : ℝ) * y i
      = ∑ a ∈ range n, ((t * u' * ∑ j ∈ range n, C a j : ℤ) : ℝ) * y a := by
    apply Finset.sum_congr rfl
    intro a _
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [e1, e2, e3]
  push_cast
  simp only [add_mul, Finset.sum_add_distrib]
  ring

structure FD where
  n : ℕ
  Yv : ℕ → ℤ
  Ov : ℕ → ℤ
  A1 : ℕ → ℤ
  A2 : ℕ → ℤ
  A3 : ℕ → ℤ
  A4 : ℕ → ℤ
  YY : ℕ → ℕ → ℤ
  OO : ℕ → ℕ → ℤ
  YO : ℕ → ℕ → ℤ
  pp : ℤ
  rr : ℤ
  ss : ℤ
  om : ℕ → ℤ
  Lo : ℤ
  Hi : ℤ

def Rr : ℤ := 21920
def Uu : ℤ := 21920 * 21920

namespace FD

noncomputable def FSr (d : FD) (m lo hi : ℝ) (y : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range d.n, ((d.Yv i : ℝ) * y i + (d.Ov i : ℝ) * (1 - y i)))
  + ((d.pp : ℝ) * (m - lo) + (d.rr : ℝ) * (hi - m))
  + ∑ i ∈ range d.n, ∑ j ∈ range d.n, ((d.YY i j : ℝ) * (y i * y j)
      + (d.OO i j : ℝ) * ((1 - y i) * (1 - y j)) + (d.YO i j : ℝ) * (y i * (1 - y j)))
  + ∑ i ∈ range d.n, ((d.A1 i : ℝ) * (y i * (m - lo)) + (d.A2 i : ℝ) * ((1 - y i) * (m - lo))
      + (d.A3 i : ℝ) * (y i * (hi - m)) + (d.A4 i : ℝ) * ((1 - y i) * (hi - m)))
  + (d.ss : ℝ) * ((m - lo) * (hi - m))

structure Nonneg (d : FD) : Prop where
  Yv : ∀ i < d.n, 0 ≤ d.Yv i
  Ov : ∀ i < d.n, 0 ≤ d.Ov i
  A1 : ∀ i < d.n, 0 ≤ d.A1 i
  A2 : ∀ i < d.n, 0 ≤ d.A2 i
  A3 : ∀ i < d.n, 0 ≤ d.A3 i
  A4 : ∀ i < d.n, 0 ≤ d.A4 i
  YY : ∀ i < d.n, ∀ j < d.n, 0 ≤ d.YY i j
  OO : ∀ i < d.n, ∀ j < d.n, 0 ≤ d.OO i j
  YO : ∀ i < d.n, ∀ j < d.n, 0 ≤ d.YO i j
  pp : 0 ≤ d.pp
  rr : 0 ≤ d.rr
  ss : 0 ≤ d.ss

theorem FSr_nonneg (d : FD) (h : d.Nonneg) (m lo hi : ℝ) (y : ℕ → ℝ) (hy : ∀ i < d.n, 0 ≤ y i ∧ y i ≤ 1)
    (hl : lo ≤ m) (hh : m ≤ hi) : 0 ≤ d.FSr m lo hi y := by
  have ml : 0 ≤ m - lo := by linarith
  have hm : 0 ≤ hi - m := by linarith
  have c : ∀ z : ℤ, 0 ≤ z → (0 : ℝ) ≤ (z : ℝ) := fun z hz => by exact_mod_cast hz
  unfold FSr
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_
  · refine Finset.sum_nonneg fun i hi' => ?_
    have hi'' := Finset.mem_range.mp hi'
    obtain ⟨h0, h1⟩ := hy i hi''
    exact add_nonneg (mul_nonneg (c _ (h.Yv i hi'')) h0) (mul_nonneg (c _ (h.Ov i hi'')) (by linarith))
  · exact add_nonneg (mul_nonneg (c _ h.pp) ml) (mul_nonneg (c _ h.rr) hm)
  · refine Finset.sum_nonneg fun i hi' => Finset.sum_nonneg fun j hj' => ?_
    have hi'' := Finset.mem_range.mp hi'
    have hj'' := Finset.mem_range.mp hj'
    obtain ⟨a0, a1⟩ := hy i hi''
    obtain ⟨b0, b1⟩ := hy j hj''
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact mul_nonneg (c _ (h.YY i hi'' j hj'')) (mul_nonneg a0 b0)
    · exact mul_nonneg (c _ (h.OO i hi'' j hj'')) (mul_nonneg (by linarith) (by linarith))
    · exact mul_nonneg (c _ (h.YO i hi'' j hj'')) (mul_nonneg a0 (by linarith))
  · refine Finset.sum_nonneg fun i hi' => ?_
    have hi'' := Finset.mem_range.mp hi'
    obtain ⟨a0, a1⟩ := hy i hi''
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
    · exact mul_nonneg (c _ (h.A1 i hi'')) (mul_nonneg a0 ml)
    · exact mul_nonneg (c _ (h.A2 i hi'')) (mul_nonneg (by linarith) ml)
    · exact mul_nonneg (c _ (h.A3 i hi'')) (mul_nonneg a0 hm)
    · exact mul_nonneg (c _ (h.A4 i hi'')) (mul_nonneg (by linarith) hm)
  · exact mul_nonneg (c _ h.ss) (mul_nonneg ml hm)

def u1 (d : FD) (i : ℕ) : ℤ := d.A1 i - d.A2 i
def u2 (d : FD) (i : ℕ) : ℤ := d.A3 i - d.A4 i
def u10 (d : FD) : ℤ := (∑ i ∈ range d.n, d.A2 i) + d.pp
def u20 (d : FD) : ℤ := (∑ i ∈ range d.n, d.A4 i) + d.rr

def cF (d : FD) : ℤ :=
  Uu * ((∑ i ∈ range d.n, d.Ov i) + ∑ i ∈ range d.n, ∑ j ∈ range d.n, d.OO i j)
    + Rr * (-d.Lo * d.u10 + d.Hi * d.u20) - d.ss * d.Lo * d.Hi

def lF (d : FD) (a : ℕ) : ℤ :=
  Uu * (d.Yv a - d.Ov a - (∑ j ∈ range d.n, d.OO a j) - (∑ i ∈ range d.n, d.OO i a) + ∑ j ∈ range d.n, d.YO a j)
    + Rr * (d.om a * d.u10 - d.Lo * d.u1 a - d.om a * d.u20 + d.Hi * d.u2 a)
    + d.ss * d.om a * (d.Lo + d.Hi)

def qF (d : FD) (i j : ℕ) : ℤ :=
  Uu * (d.YY i j + d.OO i j - d.YO i j) + Rr * d.om j * (d.u1 i - d.u2 i) - d.ss * d.om i * d.om j

theorem evq_zero (n : ℕ) (y : ℕ → ℝ) : evq n 0 (fun _ => 0) (fun _ _ => 0) y = 0 := by
  simp [evq]

theorem evq_afn (n : ℕ) (c : ℤ) (e : ℕ → ℤ) (y : ℕ → ℝ) :
    afn n c e y = evq n c e (fun _ _ => 0) y := by
  simp [afn, evq]

theorem FSr_evq (d : FD) (m lo hi : ℝ) (y : ℕ → ℝ)
    (hm : (Rr : ℝ) * m = ∑ k ∈ range d.n, (d.om k : ℝ) * y k)
    (hlo : (Rr : ℝ) * lo = d.Lo) (hhi : (Rr : ℝ) * hi = d.Hi) :
    (Uu : ℝ) * d.FSr m lo hi y = evq d.n d.cF d.lF d.qF y := by
  have hUR : (Uu : ℝ) = (Rr : ℝ) * (Rr : ℝ) := by norm_num [Uu, Rr]
  have hml : (Rr : ℝ) * (m - lo) = afn d.n (-d.Lo) d.om y := by
    unfold afn
    push_cast
    rw [mul_sub, hm, hlo]
    ring
  have hhm : (Rr : ℝ) * (hi - m) = afn d.n d.Hi (fun k => - d.om k) y := by
    unfold afn
    push_cast
    rw [mul_sub, hm, hhi]
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring
  
  have g1 : ∑ i ∈ range d.n, ((d.Yv i : ℝ) * y i + (d.Ov i : ℝ) * (1 - y i))
      = evq d.n (∑ i ∈ range d.n, d.Ov i) (fun a => d.Yv a - d.Ov a) (fun _ _ => 0) y := by
    unfold evq
    simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    have : ∀ i, (d.Yv i : ℝ) * y i + (d.Ov i : ℝ) * (1 - y i)
        = (d.Ov i : ℝ) + ((d.Yv i - d.Ov i : ℤ) : ℝ) * y i := by
      intro i
      push_cast
      ring
    simp only [this, Finset.sum_add_distrib]
    push_cast
    rfl
  have hGml : afn d.n d.u10 d.u1 y
      = (d.pp : ℝ) + ∑ i ∈ range d.n, ((d.A1 i : ℝ) * y i + (d.A2 i : ℝ) * (1 - y i)) := by
    unfold afn FD.u10 FD.u1
    have : ∀ i, (d.A1 i : ℝ) * y i + (d.A2 i : ℝ) * (1 - y i)
        = (d.A2 i : ℝ) + ((d.A1 i - d.A2 i : ℤ) : ℝ) * y i := by
      intro i
      push_cast
      ring
    simp only [this, Finset.sum_add_distrib]
    push_cast
    ring
  have hGhm : afn d.n d.u20 d.u2 y
      = (d.rr : ℝ) + ∑ i ∈ range d.n, ((d.A3 i : ℝ) * y i + (d.A4 i : ℝ) * (1 - y i)) := by
    unfold afn FD.u20 FD.u2
    have : ∀ i, (d.A3 i : ℝ) * y i + (d.A4 i : ℝ) * (1 - y i)
        = (d.A4 i : ℝ) + ((d.A3 i - d.A4 i : ℤ) : ℝ) * y i := by
      intro i
      push_cast
      ring
    simp only [this, Finset.sum_add_distrib]
    push_cast
    ring
  have g2 : (d.pp : ℝ) * (m - lo) + (d.rr : ℝ) * (hi - m)
      + ∑ i ∈ range d.n, ((d.A1 i : ℝ) * (y i * (m - lo)) + (d.A2 i : ℝ) * ((1 - y i) * (m - lo))
        + (d.A3 i : ℝ) * (y i * (hi - m)) + (d.A4 i : ℝ) * ((1 - y i) * (hi - m)))
      = afn d.n d.u10 d.u1 y * (m - lo) + afn d.n d.u20 d.u2 y * (hi - m) := by
    rw [hGml, hGhm]
    have e : ∀ i, (d.A1 i : ℝ) * (y i * (m - lo)) + (d.A2 i : ℝ) * ((1 - y i) * (m - lo))
        + (d.A3 i : ℝ) * (y i * (hi - m)) + (d.A4 i : ℝ) * ((1 - y i) * (hi - m))
        = ((d.A1 i : ℝ) * y i + (d.A2 i : ℝ) * (1 - y i)) * (m - lo)
          + ((d.A3 i : ℝ) * y i + (d.A4 i : ℝ) * (1 - y i)) * (hi - m) := by
      intro i
      ring
    simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  have g3 : ∑ i ∈ range d.n, ∑ j ∈ range d.n, ((d.YY i j : ℝ) * (y i * y j)
      + (d.OO i j : ℝ) * ((1 - y i) * (1 - y j)) + (d.YO i j : ℝ) * (y i * (1 - y j)))
      = evq d.n (0 * 0 * ∑ i ∈ range d.n, ∑ j ∈ range d.n, d.YY i j)
          (fun a => 0 * 1 * (∑ i ∈ range d.n, d.YY i a) + 1 * 0 * (∑ j ∈ range d.n, d.YY a j))
          (fun i j => 1 * 1 * d.YY i j) y
        + evq d.n (1 * 1 * ∑ i ∈ range d.n, ∑ j ∈ range d.n, d.OO i j)
          (fun a => 1 * (-1) * (∑ i ∈ range d.n, d.OO i a) + (-1) * 1 * (∑ j ∈ range d.n, d.OO a j))
          (fun i j => (-1) * (-1) * d.OO i j) y
        + evq d.n (0 * 1 * ∑ i ∈ range d.n, ∑ j ∈ range d.n, d.YO i j)
          (fun a => 0 * (-1) * (∑ i ∈ range d.n, d.YO i a) + 1 * 1 * (∑ j ∈ range d.n, d.YO a j))
          (fun i j => 1 * (-1) * d.YO i j) y := by
    rw [← sum2_aff d.n 0 1 0 1 d.YY y, ← sum2_aff d.n 1 (-1) 1 (-1) d.OO y,
      ← sum2_aff d.n 0 1 1 (-1) d.YO y]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  have g5 : (d.ss : ℝ) * ((m - lo) * (hi - m)) * (Uu : ℝ)
      = (d.ss : ℝ) * (afn d.n (-d.Lo) d.om y * afn d.n d.Hi (fun k => - d.om k) y) := by
    rw [← hml, ← hhm, hUR]
    ring
  
  have hFS : d.FSr m lo hi y
      = ∑ i ∈ range d.n, ((d.Yv i : ℝ) * y i + (d.Ov i : ℝ) * (1 - y i))
        + ∑ i ∈ range d.n, ∑ j ∈ range d.n, ((d.YY i j : ℝ) * (y i * y j)
          + (d.OO i j : ℝ) * ((1 - y i) * (1 - y j)) + (d.YO i j : ℝ) * (y i * (1 - y j)))
        + (afn d.n d.u10 d.u1 y * (m - lo) + afn d.n d.u20 d.u2 y * (hi - m))
        + (d.ss : ℝ) * ((m - lo) * (hi - m)) := by
    rw [← g2]
    unfold FD.FSr
    ring
  have hG2 : (Uu : ℝ) * (afn d.n d.u10 d.u1 y * (m - lo) + afn d.n d.u20 d.u2 y * (hi - m))
      = (Rr : ℝ) * (afn d.n d.u10 d.u1 y * afn d.n (-d.Lo) d.om y
          + afn d.n d.u20 d.u2 y * afn d.n d.Hi (fun k => - d.om k) y) := by
    rw [← hml, ← hhm, hUR]
    ring
  rw [hFS, mul_add, mul_add, mul_add, hG2, g1, g3, mul_comm (Uu : ℝ) ((d.ss : ℝ) * _), g5,
    afn_mul, afn_mul, afn_mul]
  simp only [mul_add, evq_smul, ← evq_add]
  apply evq_congr
  · unfold FD.cF FD.u10 FD.u20
    ring
  · intro a _
    unfold FD.lF FD.u10 FD.u20 FD.u1 FD.u2
    ring
  · intro i _ j _
    unfold FD.qF FD.u1 FD.u2
    ring

end FD

structure PD where
  G : Grid
  lenz : ℕ → ℤ
  sgz : ℕ → ℤ
  alz : ℕ → ℤ
  btz : ℕ → ℤ
  a4z : ℕ → ℕ → ℤ
  th : ℕ → ℕ → ℤ

namespace PD

def sz (d : PD) (i j : ℕ) : ℤ := if d.sgz i * d.sgz j = 1 then 1 else -1

def Kz (d : PD) (i j : ℕ) : ℤ := 300 * (Qn - d.th i j) * d.lenz i * d.lenz j

def cz (d : PD) (i j : ℕ) : ℤ :=
  if d.sgz i * d.sgz j = 1 then 75 * (Qn - d.th i j) * (4 * d.lenz i * d.lenz j - d.a4z i j)
  else 75 * d.th i j * d.a4z i j

noncomputable def PS (d : PD) (y : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range d.G.N, ((d.alz i : ℝ) * y i + (d.btz i : ℝ) * y i ^ 2)
    + ∑ i ∈ range d.G.N, ∑ j ∈ range d.G.N, (((d.sz i j * d.Kz i j : ℤ) : ℝ) * (y i * y j) - (d.cz i j : ℝ))

structure Ok (d : PD) : Prop where
  len : ∀ i < d.G.N, d.lenz i = (d.G.len i : ℤ)
  sg : ∀ i < d.G.N, d.sgz i = d.G.sgn i
  al : ∀ i < d.G.N, d.G.ai i * (Dz : ℚ) = (d.alz i : ℚ)
  bt : ∀ i < d.G.N, d.G.bi i * (Dz : ℚ) = (d.btz i : ℚ)
  a4 : ∀ i < d.G.N, ∀ j < d.G.N, d.a4z i j = (d.G.A4 i j : ℤ)
  th : ∀ i < d.G.N, ∀ j < d.G.N, 0 ≤ d.th i j ∧ d.th i j ≤ Qn

theorem PS_le (d : PD) (h : d.Ok) (y : ℕ → ℝ) : d.PS y ≤ (Dz : ℝ) * d.G.Lval y := by
  unfold PS Grid.Lval
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  apply add_le_add
  · apply le_of_eq
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have ha : (d.G.ai i : ℝ) * (Dz : ℝ) = (d.alz i : ℝ) := by
      have := congrArg (fun q : ℚ => (q : ℝ)) (h.al i hi')
      simpa using this
    have hb : (d.G.bi i : ℝ) * (Dz : ℝ) = (d.btz i : ℝ) := by
      have := congrArg (fun q : ℚ => (q : ℝ)) (h.bt i hi')
      simpa using this
    rw [← ha, ← hb]
    ring
  · apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have key := pterm_scaled d.G i j (d.th i j) (h.th i hi' j hj').1 (h.th i hi' j hj').2 (y i) (y j)
    have e1 : sgnP d.G i j * Kp d.G (d.th i j) i j = d.sz i j * d.Kz i j := by
      unfold sgnP Kp sz Kz
      rw [h.len i hi', h.len j hj', h.sg i hi', h.sg j hj']
    have e2 : cp d.G (d.th i j) i j = d.cz i j := by
      unfold cp cz
      rw [A4v_eq, h.len i hi', h.len j hj', h.sg i hi', h.sg j hj', h.a4 i hi' j hj']
    rw [e1, e2] at key
    exact key

def cP (d : PD) : ℤ := -Uu * ∑ i ∈ range d.G.N, ∑ j ∈ range d.G.N, d.cz i j
def lP (d : PD) (a : ℕ) : ℤ := Uu * d.alz a
def qP (d : PD) (i j : ℕ) : ℤ := Uu * (d.sz i j * d.Kz i j + if i = j then d.btz i else 0)

theorem PS_evq (d : PD) (y : ℕ → ℝ) : (Uu : ℝ) * d.PS y = evq d.G.N d.cP d.lP d.qP y := by
  have e : d.PS y = evq d.G.N (-∑ i ∈ range d.G.N, ∑ j ∈ range d.G.N, d.cz i j) d.alz
      (fun i j => d.sz i j * d.Kz i j + if i = j then d.btz i else 0) y := by
    unfold PS evq
    have hb : ∀ i ∈ range d.G.N, (d.btz i : ℝ) * y i ^ 2
        = ∑ j ∈ range d.G.N, (((if i = j then d.btz i else 0 : ℤ)) : ℝ) * (y i * y j) := by
      intro i hi
      rw [Finset.sum_eq_single_of_mem i hi]
      · simp [sq]
      · intro j _ hji
        simp [Ne.symm hji]
    have hb' : ∑ i ∈ range d.G.N, (d.btz i : ℝ) * y i ^ 2
        = ∑ i ∈ range d.G.N, ∑ j ∈ range d.G.N, (((if i = j then d.btz i else 0 : ℤ)) : ℝ) * (y i * y j) :=
      Finset.sum_congr rfl hb
    have hc : ∑ i ∈ range d.G.N, ∑ j ∈ range d.G.N, (((d.sz i j * d.Kz i j : ℤ) : ℝ) * (y i * y j) - (d.cz i j : ℝ))
        = ∑ i ∈ range d.G.N, ∑ j ∈ range d.G.N, (((d.sz i j * d.Kz i j : ℤ) : ℝ) * (y i * y j))
          - ∑ i ∈ range d.G.N, ∑ j ∈ range d.G.N, (d.cz i j : ℝ) := by
      simp only [Finset.sum_sub_distrib]
    rw [hc, Finset.sum_add_distrib, hb']
    have hq : ∑ i ∈ range d.G.N, ∑ j ∈ range d.G.N, (((d.sz i j * d.Kz i j + if i = j then d.btz i else 0 : ℤ)) : ℝ) * (y i * y j)
        = ∑ i ∈ range d.G.N, ∑ j ∈ range d.G.N, (((d.sz i j * d.Kz i j : ℤ) : ℝ) * (y i * y j))
          + ∑ i ∈ range d.G.N, ∑ j ∈ range d.G.N, (((if i = j then d.btz i else 0 : ℤ)) : ℝ) * (y i * y j) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    rw [hq]
    push_cast
    ring
  rw [e, evq_smul]
  apply evq_congr
  · unfold cP
    ring
  · intro i _
    rfl
  · intro i _ j _
    rfl

end PD

theorem evq_sub3 (n : ℕ) (c c' c'' : ℤ) (l l' l'' : ℕ → ℤ) (q q' q'' : ℕ → ℕ → ℤ) (y : ℕ → ℝ) :
    evq n (c - c' - c'') (fun i => l i - l' i - l'' i) (fun i j => q i j - q' i j - q'' i j) y
      = evq n c l q y - evq n c' l' q' y - evq n c'' l'' q'' y := by
  unfold evq
  push_cast
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

theorem region_of_data (pd : PD) (fd : FD) (loN hiN : ℤ)
    (hok : pd.Ok) (hfn : fd.Nonneg) (hn : fd.n = pd.G.N)
    (hom : ∀ i < pd.G.N, fd.om i = 20 * pd.lenz i) (hLo : fd.Lo = 1096 * loN) (hHi : fd.Hi = 1096 * hiN)
    (cT : ℤ) (lT : ℕ → ℤ) (qT : ℕ → ℕ → ℤ)
    (hT : ∀ y : ℕ → ℝ, (∀ i < pd.G.N, 0 ≤ y i ∧ y i ≤ 1) → 0 ≤ evq pd.G.N cT lT qT y)
    (Nm : ℕ → ℕ → ℤ)
    (hpsd : ∀ x : ℕ → ℝ, 0 ≤ ∑ a ∈ Icc 1 (pd.G.N + 1), ∑ b ∈ Icc 1 (pd.G.N + 1), (Nm a b : ℝ) * x a * x b)
    (h00 : Uu * Nm 1 1 = pd.cP - fd.cF - cT)
    (h0i : ∀ i < pd.G.N, 2 * Uu * Nm 1 (i + 2) = pd.lP i - fd.lF i - lT i)
    (hi0 : ∀ i < pd.G.N, 2 * Uu * Nm (i + 2) 1 = pd.lP i - fd.lF i - lT i)
    (hij : ∀ i < pd.G.N, ∀ j < pd.G.N, 2 * Uu * Nm (i + 2) (j + 2)
      = (pd.qP i j - fd.qF i j - qT i j) + (pd.qP j i - fd.qF j i - qT j i)) :
    RegionLB pd.G ((loN : ℚ) / 20) ((hiN : ℚ) / 20) := by
  intro y hy hlo hhi
  have hy' : ∀ i < fd.n, 0 ≤ y i ∧ y i ≤ 1 := by
    rw [hn]; exact hy
  
  have hRm : (Rr : ℝ) * pd.G.mval y = ∑ k ∈ range fd.n, (fd.om k : ℝ) * y k := by
    unfold Grid.mval
    rw [Finset.mul_sum, hn]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [hom k hk', hok.len k hk']
    unfold Grid.wt Rr
    push_cast
    ring
  have hRlo : (Rr : ℝ) * (((loN : ℚ) / 20 : ℚ) : ℝ) = fd.Lo := by
    rw [hLo]; unfold Rr; push_cast; ring
  have hRhi : (Rr : ℝ) * (((hiN : ℚ) / 20 : ℚ) : ℝ) = fd.Hi := by
    rw [hHi]; unfold Rr; push_cast; ring
  have hFS := fd.FSr_nonneg hfn (pd.G.mval y) (((loN : ℚ) / 20 : ℚ) : ℝ) (((hiN : ℚ) / 20 : ℚ) : ℝ) y hy' hlo hhi
  have hFSe := FD.FSr_evq fd (pd.G.mval y) (((loN : ℚ) / 20 : ℚ) : ℝ) (((hiN : ℚ) / 20 : ℚ) : ℝ) y hRm hRlo hRhi
  have hFSe' : (Uu : ℝ) * fd.FSr (pd.G.mval y) (((loN : ℚ) / 20 : ℚ) : ℝ) (((hiN : ℚ) / 20 : ℚ) : ℝ) y
      = evq pd.G.N fd.cF fd.lF fd.qF y := by
    rw [← hn]; exact hFSe
  have hPS := PD.PS_evq pd y
  have hPSle := PD.PS_le pd hok y
  have hTy := hT y hy
  
  set x : ℕ → ℝ := fun a => if a = 1 then 1 else y (a - 2) with hx
  have hx1 : x 1 = 1 := by simp [hx]
  have hx2 : ∀ i, x (i + 2) = y i := by
    intro i
    simp [hx]
  have hg := gram_ev pd.G.N Nm x y hx1 hx2
  have hpos := hpsd x
  rw [hg] at hpos
  have hmat : (Uu : ℝ) * evq pd.G.N (Nm 1 1) (fun i => Nm 1 (i + 2) + Nm (i + 2) 1) (fun i j => Nm (i + 2) (j + 2)) y
      = evq pd.G.N (pd.cP - fd.cF - cT) (fun i => pd.lP i - fd.lF i - lT i)
          (fun i j => pd.qP i j - fd.qF i j - qT i j) y := by
    rw [evq_smul]
    apply evq_congr
    · exact h00
    · intro i hi
      have a := h0i i hi
      have b := hi0 i hi
      linarith
    · intro i hi j hj
      have a := hij i hi j hj
      have b := hij j hj i hi
      linarith
  rw [evq_sub3, ← hPS, ← hFSe'] at hmat
  have hU : (0 : ℝ) < Uu := by norm_num [Uu]
  have hD : (0 : ℝ) < Dz := by norm_num [Dz, Qn]
  have hprod : 0 ≤ (Uu : ℝ) * evq pd.G.N (Nm 1 1) (fun i => Nm 1 (i + 2) + Nm (i + 2) 1)
      (fun i j => Nm (i + 2) (j + 2)) y := mul_nonneg hU.le hpos
  have h1 : 0 ≤ (Uu : ℝ) * pd.PS y := by
    have := mul_nonneg hU.le hFS
    linarith
  have h2 : 0 ≤ pd.PS y := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_pos_of_neg hU hneg
    linarith
  have h3 : 0 ≤ (Dz : ℝ) * pd.G.Lval y := le_trans h2 hPSle
  exact (mul_nonneg_iff_of_pos_left hD).mp h3

end Erdos1186Port.FarEx

end

section

namespace Erdos1186Port.FarEx

open Finset Erdos1186Port.FarDay Erdos1186Port.FarNight2 Erdos1186Port.FarNight2M2

structure Tabs where
  n : ℕ
  loN : ℤ
  hiN : ℤ
  Zn : ℤ
  ppn : ℤ
  rrn : ℤ
  ssn : ℤ
  vlo : ℕ → ℤ
  vhi : ℕ → ℤ
  vlen : ℕ → ℤ
  vsg : ℕ → ℤ
  vAl : ℕ → ℤ
  vBt : ℕ → ℤ
  vYv : ℕ → ℤ
  vOv : ℕ → ℤ
  vA1 : ℕ → ℤ
  vA2 : ℕ → ℤ
  vA3 : ℕ → ℤ
  vA4 : ℕ → ℤ
  YYT : ℕ → ℕ → ℤ
  OOT : ℕ → ℕ → ℤ
  YOT : ℕ → ℕ → ℤ
  thT : ℕ → ℕ → ℤ
  NT : ℕ → ℕ → ℤ
  crows : List (List ℤ)
  czr : List ℤ

def a4acc (G : Grid) (lo hi len : ℕ → ℤ) (i j : ℕ) : ℤ :=
  if 1 ≤ 2 * (lo j + 1) - hi i - 1 ∧ 2 * hi j - (lo i + 1) - 1 ≤ 1094 then 4 * len i * len j
  else if 2 * hi j - (lo i + 1) - 1 ≤ -2 ∨ 1097 ≤ 2 * (lo j + 1) - hi i - 1 then 0
  else (G.A4 i j : ℤ)

theorem a4acc_eq (G : Grid) (lo hi len : ℕ → ℤ) (i j : ℕ) (hi1 : lo i = G.lo i) (hi2 : hi i = G.hi i)
    (hi3 : len i = G.len i) (hj1 : lo j = G.lo j) (hj2 : hi j = G.hi j) (hj3 : len j = G.len j) :
    a4acc G lo hi len i j = (G.A4 i j : ℤ) := by
  have h := A4v_eq G i j
  unfold a4acc
  rw [hi1, hi2, hi3, hj1, hj2, hj3]
  unfold A4v at h
  split_ifs at h ⊢ with c1 c2
  · rw [← h]
    push_cast
    ring
  · rw [← h]
    simp
  · exact_mod_cast h.symm

def mkPD (T : Tabs) (G : Grid) : PD where
  G := G
  lenz := T.vlen
  sgz := T.vsg
  alz := T.vAl
  btz := T.vBt
  a4z := a4acc G (T.vlo) (T.vhi) (T.vlen)
  th := T.thT

def mkFD (T : Tabs) : FD where
  n := T.n
  Yv := fun i => T.Zn * T.vYv i
  Ov := fun i => T.Zn * T.vOv i
  A1 := fun i => T.Zn * T.vA1 i
  A2 := fun i => T.Zn * T.vA2 i
  A3 := fun i => T.Zn * T.vA3 i
  A4 := fun i => T.Zn * T.vA4 i
  YY := fun i j => T.Zn * T.YYT i j
  OO := fun i j => T.Zn * T.OOT i j
  YO := fun i j => T.Zn * T.YOT i j
  pp := T.Zn * T.ppn
  rr := T.Zn * T.rrn
  ss := T.Zn * T.ssn
  om := fun i => 20 * T.vlen i
  Lo := 1096 * T.loN
  Hi := 1096 * T.hiN

def Nmat (T : Tabs) (a b : ℕ) : ℤ := T.NT (a - 1) (b - 1)

def gridChk (T : Tabs) (G : Grid) (i : ℕ) : Bool :=
  decide (T.vlo i = (G.lo i : ℤ) ∧ T.vhi i = (G.hi i : ℤ) ∧ T.vlen i = (G.len i : ℤ) ∧
    T.vsg i = G.sgn i ∧ G.ai i * (Dz : ℚ) = ((T.vAl i : ℤ) : ℚ) ∧
    G.bi i * (Dz : ℚ) = ((T.vBt i : ℤ) : ℚ))

def vecChk (T : Tabs) (i : ℕ) : Bool :=
  decide (0 ≤ T.vYv i ∧ 0 ≤ T.vOv i ∧ 0 ≤ T.vA1 i ∧ 0 ≤ T.vA2 i ∧
    0 ≤ T.vA3 i ∧ 0 ≤ T.vA4 i)

def scalChk (T : Tabs) : Bool := decide (0 ≤ T.ppn ∧ 0 ≤ T.rrn ∧ 0 ≤ T.ssn ∧ 0 < T.Zn)

structure Tri where
  cT : ℤ
  lT : ℕ → ℤ
  qT : ℕ → ℕ → ℤ

def Tri.zero : Tri := ⟨0, fun _ => 0, fun _ _ => 0⟩

def pairChk (T : Tabs) (G : Grid) (tr : Tri) (i j : ℕ) : Bool :=
  decide ((0 ≤ T.thT i j ∧ T.thT i j ≤ Qn) ∧ 0 ≤ T.YYT i j ∧ 0 ≤ T.OOT i j ∧
    0 ≤ T.YOT i j ∧
    2 * Uu * Nmat T (i + 2) (j + 2) =
      ((mkPD T G).qP i j - (mkFD T).qF i j - tr.qT i j) + ((mkPD T G).qP j i - (mkFD T).qF j i - tr.qT j i))

def linChk (T : Tabs) (G : Grid) (tr : Tri) (i : ℕ) : Bool :=
  decide (2 * Uu * Nmat T 1 (i + 2) = (mkPD T G).lP i - (mkFD T).lF i - tr.lT i ∧
    2 * Uu * Nmat T (i + 2) 1 = (mkPD T G).lP i - (mkFD T).lF i - tr.lT i)

def czRowChk (T : Tabs) (G : Grid) (i : ℕ) : Bool :=
  decide ((∑ j ∈ range G.N, (mkPD T G).cz i j) = T.czr.getD i 0)

def constChk (T : Tabs) (G : Grid) (tr : Tri) : Bool :=
  decide (Uu * Nmat T 1 1 = -Uu * (∑ i ∈ range G.N, T.czr.getD i 0) - (mkFD T).cF - tr.cT)

def absSumRow (row : ℕ → ℤ) (ri : List ℤ) : ℕ → List (List ℤ) → ℕ
  | _, [] => 0
  | j, rj :: rest => (row j - dotL ri rj).natAbs + absSumRow row ri (j + 1) rest

def domRow (T : Tabs) (a : ℕ) : Bool :=
  decide (((absSumRow (T.NT a) (T.crows.getD a []) 0 T.crows : ℕ) : ℤ)
    ≤ 2 * (T.NT a a - dotL (T.crows.getD a []) (T.crows.getD a [])))

def lenChk (T : Tabs) : Bool :=
  decide (T.crows.length = T.n + 1) && T.crows.all (fun r => decide (r.length ≤ T.n + 1))

theorem absSumRow_eq (row : ℕ → ℤ) (ri : List ℤ) :
    ∀ (rows : List (List ℤ)) (j0 : ℕ),
      ((absSumRow row ri j0 rows : ℕ) : ℤ) =
        ∑ t ∈ range rows.length, |row (j0 + t) - dotL ri (rows.getD t [])|
  | [], j0 => by simp [absSumRow]
  | rj :: rest, j0 => by
      have ih := absSumRow_eq row ri rest (j0 + 1)
      have hsum : ∑ t ∈ range rest.length, |row (j0 + 1 + t) - dotL ri (rest.getD t [])| =
          ∑ t ∈ range rest.length, |row (j0 + (t + 1)) - dotL ri (rest.getD t [])| := by
        apply Finset.sum_congr rfl
        intro t _
        rw [show j0 + 1 + t = j0 + (t + 1) by omega]
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [absSumRow, List.getD_cons_succ, List.getD_cons_zero, add_zero]
      push_cast
      rw [ih, hsum, add_comm]

theorem domRow_sound (T : Tabs) (hrows : T.crows.length = T.n + 1) (a : ℕ) (h : domRow T a = true) :
    ∑ b ∈ Icc 1 (T.n + 1), |Nmat T (a + 1) b - dotL (T.crows.getD a []) (T.crows.getD (b - 1) [])|
      ≤ 2 * (Nmat T (a + 1) (a + 1) - dotL (T.crows.getD a []) (T.crows.getD a [])) := by
  unfold domRow at h
  have h' := of_decide_eq_true h
  rw [absSumRow_eq, hrows] at h'
  have e : ∑ b ∈ Icc 1 (T.n + 1), |Nmat T (a + 1) b - dotL (T.crows.getD a []) (T.crows.getD (b - 1) [])|
      = ∑ t ∈ range (T.n + 1), |T.NT a (0 + t) - dotL (T.crows.getD a []) (T.crows.getD t [])| := by
    rw [sum_Icc_one]
    apply Finset.sum_congr rfl
    intro t _
    unfold Nmat
    simp
  rw [e]
  unfold Nmat
  simpa using h'

theorem psd_of_rows (L : ℕ) (Nm : ℕ → ℕ → ℤ) (crow : ℕ → List ℤ)
    (hlen : ∀ i ∈ Icc 1 L, (crow i).length ≤ L)
    (hsym : ∀ i ∈ Icc 1 L, ∀ j ∈ Icc 1 L, Nm i j = Nm j i)
    (hdom : ∀ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, |Nm i j - dotL (crow i) (crow j)|
      ≤ 2 * (Nm i i - dotL (crow i) (crow i))) (x : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, (Nm i j : ℝ) * x i * x j := by
  set c : ℕ → ℕ → ℝ := fun i k => (((crow i).getD k 0 : ℤ) : ℝ) with hc
  set Er : ℕ → ℕ → ℝ := fun i j =>
    if i ∈ Icc 1 L ∧ j ∈ Icc 1 L then ((Nm i j - dotL (crow i) (crow j) : ℤ) : ℝ) else 0 with hEr
  have hG := gram_nonneg L L c x
  have hEs : ∀ i j, Er i j = Er j i := by
    intro i j
    simp only [hEr]
    by_cases h : i ∈ Icc 1 L ∧ j ∈ Icc 1 L
    · have h' : j ∈ Icc 1 L ∧ i ∈ Icc 1 L := ⟨h.2, h.1⟩
      rw [if_pos h, if_pos h', hsym i h.1 j h.2, dotL_comm (crow i) (crow j)]
    · have h' : ¬ (j ∈ Icc 1 L ∧ i ∈ Icc 1 L) := fun hh => h ⟨hh.2, hh.1⟩
      rw [if_neg h, if_neg h']
  have hE := psd_of_dom L Er hEs
    (fun i hi => by
      have hd := hdom i hi
      have e : ∀ j ∈ Icc 1 L, |Er i j| = |((Nm i j - dotL (crow i) (crow j) : ℤ) : ℝ)| := by
        intro j hj
        simp only [hEr]
        rw [if_pos ⟨hi, hj⟩]
      have e2 : Er i i = ((Nm i i - dotL (crow i) (crow i) : ℤ) : ℝ) := by
        simp only [hEr]
        rw [if_pos ⟨hi, hi⟩]
      rw [Finset.sum_congr rfl e, e2]
      have hcast : (∑ j ∈ Icc 1 L, |((Nm i j - dotL (crow i) (crow j) : ℤ) : ℝ)|)
          = ((∑ j ∈ Icc 1 L, |Nm i j - dotL (crow i) (crow j)| : ℤ) : ℝ) := by
        push_cast
        rfl
      rw [hcast]
      exact_mod_cast hd) x
  have hsum : ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, (Nm i j : ℝ) * x i * x j =
      (∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, (∑ k ∈ range L, c i k * c j k) * x i * x j)
      + ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, Er i j * x i * x j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hd : dotL (crow i) (crow j) = ∑ k ∈ range L, (crow i).getD k 0 * (crow j).getD k 0 :=
      dotL_eq_sum _ _ _ (hlen i hi)
    have e : (Nm i j : ℝ) = (∑ k ∈ range L, c i k * c j k) + Er i j := by
      simp only [hEr, hc]
      rw [if_pos ⟨hi, hj⟩]
      have : (Nm i j : ℤ) = (∑ k ∈ range L, (crow i).getD k 0 * (crow j).getD k 0) + (Nm i j - dotL (crow i) (crow j)) := by
        rw [← hd]; ring
      have h2 := congrArg (fun z : ℤ => (z : ℝ)) this
      simp only [Int.cast_add, Int.cast_sum, Int.cast_mul] at h2
      exact h2
    rw [e]
    ring
  rw [hsum]
  exact add_nonneg hG hE

theorem gridChk_spec (T : Tabs) (G : Grid) (i : ℕ) (h : gridChk T G i = true) :
    T.vlo i = (G.lo i : ℤ) ∧ T.vhi i = (G.hi i : ℤ) ∧ T.vlen i = (G.len i : ℤ) ∧
    T.vsg i = G.sgn i ∧ G.ai i * (Dz : ℚ) = ((T.vAl i : ℤ) : ℚ) ∧
    G.bi i * (Dz : ℚ) = ((T.vBt i : ℤ) : ℚ) := of_decide_eq_true h

theorem vecChk_spec (T : Tabs) (i : ℕ) (h : vecChk T i = true) :
    0 ≤ T.vYv i ∧ 0 ≤ T.vOv i ∧ 0 ≤ T.vA1 i ∧ 0 ≤ T.vA2 i ∧
    0 ≤ T.vA3 i ∧ 0 ≤ T.vA4 i := of_decide_eq_true h

theorem scalChk_spec (T : Tabs) (h : scalChk T = true) : 0 ≤ T.ppn ∧ 0 ≤ T.rrn ∧ 0 ≤ T.ssn ∧ 0 < T.Zn :=
  of_decide_eq_true h

theorem pairChk_spec (T : Tabs) (G : Grid) (tr : Tri) (i j : ℕ) (h : pairChk T G tr i j = true) :
    (0 ≤ T.thT i j ∧ T.thT i j ≤ Qn) ∧ 0 ≤ T.YYT i j ∧ 0 ≤ T.OOT i j ∧
    0 ≤ T.YOT i j ∧
    2 * Uu * Nmat T (i + 2) (j + 2) =
      ((mkPD T G).qP i j - (mkFD T).qF i j - tr.qT i j) + ((mkPD T G).qP j i - (mkFD T).qF j i - tr.qT j i) :=
  of_decide_eq_true h

theorem linChk_spec (T : Tabs) (G : Grid) (tr : Tri) (i : ℕ) (h : linChk T G tr i = true) :
    2 * Uu * Nmat T 1 (i + 2) = (mkPD T G).lP i - (mkFD T).lF i - tr.lT i ∧
    2 * Uu * Nmat T (i + 2) 1 = (mkPD T G).lP i - (mkFD T).lF i - tr.lT i := of_decide_eq_true h

theorem cP_eq (T : Tabs) (G : Grid) (hcz : ∀ i < G.N, czRowChk T G i = true) :
    (mkPD T G).cP = -Uu * ∑ i ∈ range G.N, T.czr.getD i 0 := by
  unfold PD.cP
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact of_decide_eq_true (hcz i (Finset.mem_range.mp hi))

theorem constChk_spec (T : Tabs) (G : Grid) (tr : Tri) (hcz : ∀ i < G.N, czRowChk T G i = true)
    (h : constChk T G tr = true) :
    Uu * Nmat T 1 1 = (mkPD T G).cP - (mkFD T).cF - tr.cT := by
  rw [cP_eq T G hcz]
  exact of_decide_eq_true h

theorem two_Uu_ne : (2 * Uu : ℤ) ≠ 0 := by unfold Uu; norm_num

theorem Nsym (T : Tabs) (G : Grid) (tr : Tri)
    (hlin : ∀ i < G.N, linChk T G tr i = true)
    (hpair : ∀ i < G.N, ∀ j < G.N, pairChk T G tr i j = true) :
    ∀ a ∈ Icc 1 (G.N + 1), ∀ b ∈ Icc 1 (G.N + 1), Nmat T a b = Nmat T b a := by
  intro a ha b hb
  rw [Finset.mem_Icc] at ha hb
  by_cases h1 : a = 1
  · subst h1
    by_cases h2 : b = 1
    · subst h2; rfl
    · obtain ⟨j, rfl⟩ : ∃ j, b = j + 2 := ⟨b - 2, by omega⟩
      have hl := linChk_spec T G tr j (hlin j (by omega))
      exact mul_left_cancel₀ two_Uu_ne (hl.1.trans hl.2.symm)
  · obtain ⟨i, rfl⟩ : ∃ i, a = i + 2 := ⟨a - 2, by omega⟩
    by_cases h2 : b = 1
    · subst h2
      have hl := linChk_spec T G tr i (hlin i (by omega))
      exact mul_left_cancel₀ two_Uu_ne (hl.2.trans hl.1.symm)
    · obtain ⟨j, rfl⟩ : ∃ j, b = j + 2 := ⟨b - 2, by omega⟩
      have e1 := (pairChk_spec T G tr i j (hpair i (by omega) j (by omega))).2.2.2.2
      have e2 := (pairChk_spec T G tr j i (hpair j (by omega) i (by omega))).2.2.2.2
      refine mul_left_cancel₀ two_Uu_ne ?_
      rw [e1, e2]
      ring

theorem lenChk_spec (T : Tabs) (h : lenChk T = true) :
    T.crows.length = T.n + 1 ∧ ∀ r ∈ T.crows, r.length ≤ T.n + 1 := by
  unfold lenChk at h
  rw [Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1, ?_⟩
  intro r hr
  have := List.all_eq_true.mp h.2 r hr
  exact of_decide_eq_true this

theorem region_of_tabs_aux (T : Tabs) (G : Grid) (tr : Tri) (hn : T.n = G.N)
    (hgrid : ∀ i < G.N, gridChk T G i = true)
    (hvec : ∀ i < G.N, vecChk T i = true)
    (hscal : scalChk T = true)
    (hpair : ∀ i < G.N, ∀ j < G.N, pairChk T G tr i j = true)
    (hlin : ∀ i < G.N, linChk T G tr i = true)
    (hcz : ∀ i < G.N, czRowChk T G i = true)
    (hconst : constChk T G tr = true)
    (hlen : lenChk T = true)
    (hdom : ∀ a < G.N + 1, domRow T a = true)
    (hT : ∀ y : ℕ → ℝ, (∀ i < T.n, 0 ≤ y i ∧ y i ≤ 1) → 0 ≤ evq T.n tr.cT tr.lT tr.qT y) :
    RegionLB G ((T.loN : ℚ) / 20) ((T.hiN : ℚ) / 20) := by
  have hT' : ∀ y : ℕ → ℝ, (∀ i < G.N, 0 ≤ y i ∧ y i ≤ 1) → 0 ≤ evq G.N tr.cT tr.lT tr.qT y := by
    intro y hy
    rw [← hn]
    rw [← hn] at hy
    exact hT y hy
  obtain ⟨hppn, hrrn, hssn, hZn⟩ := scalChk_spec T hscal
  have hok : (mkPD T G).Ok := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; exact (gridChk_spec T G i (hgrid i hi)).2.2.1
    · intro i hi; exact (gridChk_spec T G i (hgrid i hi)).2.2.2.1
    · intro i hi; exact (gridChk_spec T G i (hgrid i hi)).2.2.2.2.1
    · intro i hi; exact (gridChk_spec T G i (hgrid i hi)).2.2.2.2.2
    · intro i hi j hj
      have a := gridChk_spec T G i (hgrid i hi)
      have b := gridChk_spec T G j (hgrid j hj)
      exact a4acc_eq G _ _ _ i j a.1 a.2.1 a.2.2.1 b.1 b.2.1 b.2.2.1
    · intro i hi j hj
      exact (pairChk_spec T G tr i j (hpair i hi j hj)).1
  have hfn : (mkFD T).Nonneg := by
    have hz : ∀ x : ℤ, 0 ≤ x → 0 ≤ T.Zn * x := fun x hx => mul_nonneg hZn.le hx
    have hn' : (mkFD T).n = G.N := hn
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; exact hz _ (vecChk_spec T i (hvec i (hn' ▸ hi))).1
    · intro i hi; exact hz _ (vecChk_spec T i (hvec i (hn' ▸ hi))).2.1
    · intro i hi; exact hz _ (vecChk_spec T i (hvec i (hn' ▸ hi))).2.2.1
    · intro i hi; exact hz _ (vecChk_spec T i (hvec i (hn' ▸ hi))).2.2.2.1
    · intro i hi; exact hz _ (vecChk_spec T i (hvec i (hn' ▸ hi))).2.2.2.2.1
    · intro i hi; exact hz _ (vecChk_spec T i (hvec i (hn' ▸ hi))).2.2.2.2.2
    · intro i hi j hj
      exact hz _ (pairChk_spec T G tr i j (hpair i (hn' ▸ hi) j (hn' ▸ hj))).2.1
    · intro i hi j hj
      exact hz _ (pairChk_spec T G tr i j (hpair i (hn' ▸ hi) j (hn' ▸ hj))).2.2.1
    · intro i hi j hj
      exact hz _ (pairChk_spec T G tr i j (hpair i (hn' ▸ hi) j (hn' ▸ hj))).2.2.2.1
    · exact hz _ hppn
    · exact hz _ hrrn
    · exact hz _ hssn
  obtain ⟨hcl, hrl⟩ := lenChk_spec T hlen
  have hpsd : ∀ x : ℕ → ℝ, 0 ≤ ∑ a ∈ Icc 1 (G.N + 1), ∑ b ∈ Icc 1 (G.N + 1), (Nmat T a b : ℝ) * x a * x b := by
    intro x
    refine psd_of_rows (G.N + 1) (Nmat T) (fun i => T.crows.getD (i - 1) []) ?_ (Nsym T G tr hlin hpair) ?_ x
    · intro i hi
      rw [Finset.mem_Icc] at hi
      have hlt : i - 1 < T.crows.length := by omega
      have hmem : T.crows.getD (i - 1) [] ∈ T.crows := by
        rw [List.getD_eq_getElem _ _ hlt]
        exact List.getElem_mem hlt
      show (T.crows.getD (i - 1) []).length ≤ G.N + 1
      rw [← hn]
      exact hrl _ hmem
    · intro i hi
      rw [Finset.mem_Icc] at hi
      obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
      have h := domRow_sound T (by omega) a (hdom a (by omega))
      simp only [Nat.add_sub_cancel]
      rw [hn] at h
      exact h
  exact region_of_data (mkPD T G) (mkFD T) T.loN T.hiN hok hfn hn (fun _ _ => rfl) rfl rfl tr.cT tr.lT tr.qT hT'
    (Nmat T) hpsd (constChk_spec T G tr hcz hconst)
    (fun i hi => (linChk_spec T G tr i (hlin i hi)).1)
    (fun i hi => (linChk_spec T G tr i (hlin i hi)).2)
    (fun i hi j hj => (pairChk_spec T G tr i j (hpair i hi j hj)).2.2.2.2)

theorem region_of_tabs (T : Tabs) (G : Grid) (tr : Tri) (m : ℕ) (hm : G.N = m) (hn : T.n = m)
    (hgrid : ∀ i < m, gridChk T G i = true)
    (hvec : ∀ i < m, vecChk T i = true)
    (hscal : scalChk T = true)
    (hpair : ∀ i < m, ∀ j < m, pairChk T G tr i j = true)
    (hlin : ∀ i < m, linChk T G tr i = true)
    (hcz : ∀ i < m, czRowChk T G i = true)
    (hconst : constChk T G tr = true)
    (hlen : lenChk T = true)
    (hdom : ∀ a < m + 1, domRow T a = true)
    (hT : ∀ y : ℕ → ℝ, (∀ i < T.n, 0 ≤ y i ∧ y i ≤ 1) → 0 ≤ evq T.n tr.cT tr.lT tr.qT y) :
    RegionLB G ((T.loN : ℚ) / 20) ((T.hiN : ℚ) / 20) := by
  subst hm
  exact region_of_tabs_aux T G tr hn hgrid hvec hscal hpair hlin hcz hconst hlen hdom hT

theorem all_range_of {f : ℕ → Bool} {a k : ℕ} (h : (List.range' a k).all f = true) :
    ∀ i, a ≤ i → i < a + k → f i = true := by
  intro i h1 h2
  have := List.all_eq_true.mp h i (by rw [List.mem_range']; exact ⟨i - a, by omega, by omega⟩)
  exact this

theorem all_range0_of {f : ℕ → Bool} {n : ℕ} (h : (List.range n).all f = true) : ∀ i, i < n → f i = true := by
  intro i hi
  exact List.all_eq_true.mp h i (List.mem_range.mpr hi)

theorem all_range_of2 {f : ℕ → ℕ → Bool} {a k n : ℕ}
    (h : (List.range' a k).all (fun i => (List.range n).all (fun j => f i j)) = true) :
    ∀ i, a ≤ i → i < a + k → ∀ j, j < n → f i j = true := by
  intro i h1 h2 j hj
  have h3 := all_range_of h i h1 h2
  exact all_range0_of h3 j hj

theorem all_range_of2c {f : ℕ → ℕ → Bool} {g : ℕ → Bool} {a k n : ℕ}
    (h : (List.range' a k).all (fun i => (List.range n).all (fun j => f i j) && g i) = true) :
    ∀ i, a ≤ i → i < a + k → (∀ j, j < n → f i j = true) ∧ g i = true := by
  intro i h1 h2
  have h3 := all_range_of h i h1 h2
  rw [Bool.and_eq_true] at h3
  exact ⟨fun j hj => all_range0_of h3.1 j hj, h3.2⟩

theorem Tri.zero_ok (n : ℕ) :
    ∀ y : ℕ → ℝ, (∀ i < n, 0 ≤ y i ∧ y i ≤ 1) → 0 ≤ evq n Tri.zero.cT Tri.zero.lT Tri.zero.qT y := by
  intro y _
  exact le_of_eq (FD.evq_zero n y).symm

end Erdos1186Port.FarEx

end

section

namespace Erdos1186Port.FarEx

open Finset Erdos1186Port.FarNight2M2

structure TriT where
  i : ℕ
  j : ℕ
  k : ℕ
  s1 : ℤ
  s2 : ℤ
  s3 : ℤ
  w : ℤ

def TriT.ok (n : ℕ) (t : TriT) : Bool :=
  decide (t.i < n ∧ t.j < n ∧ t.k < n ∧ (t.s1 = 1 ∨ t.s1 = -1) ∧ (t.s2 = 1 ∨ t.s2 = -1) ∧
    (t.s3 = 1 ∨ t.s3 = -1) ∧ t.s1 * t.s2 * t.s3 = 1 ∧ 0 ≤ t.w)

noncomputable def triv (t : TriT) (y : ℕ → ℝ) : ℝ :=
  1 + (t.s1 : ℝ) * ((1 - 2 * y t.i) * (1 - 2 * y t.j)) + (t.s2 : ℝ) * ((1 - 2 * y t.j) * (1 - 2 * y t.k))
    + (t.s3 : ℝ) * ((1 - 2 * y t.i) * (1 - 2 * y t.k))

theorem tri_ineq (u v w : ℝ) (s1 s2 s3 : ℤ) (hu1 : -1 ≤ u) (hu2 : u ≤ 1) (hv1 : -1 ≤ v) (hv2 : v ≤ 1)
    (hw1 : -1 ≤ w) (hw2 : w ≤ 1) (h1 : s1 = 1 ∨ s1 = -1) (h2 : s2 = 1 ∨ s2 = -1) (h3 : s3 = 1 ∨ s3 = -1)
    (hp : s1 * s2 * s3 = 1) :
    0 ≤ 1 + (s1 : ℝ) * (u * v) + (s2 : ℝ) * (v * w) + (s3 : ℝ) * (u * w) := by
  have pu : 0 ≤ 1 + u := by linarith
  have mu : 0 ≤ 1 - u := by linarith
  have pv : 0 ≤ 1 + v := by linarith
  have mv : 0 ≤ 1 - v := by linarith
  have pw : 0 ≤ 1 + w := by linarith
  have mw : 0 ≤ 1 - w := by linarith
  have A := mul_nonneg (mul_nonneg pu pv) pw
  have B := mul_nonneg (mul_nonneg mu mv) mw
  have C := mul_nonneg (mul_nonneg pu pv) mw
  have D := mul_nonneg (mul_nonneg mu mv) pw
  have E := mul_nonneg (mul_nonneg pu mv) mw
  have F := mul_nonneg (mul_nonneg mu pv) pw
  have G := mul_nonneg (mul_nonneg pu mv) pw
  have H := mul_nonneg (mul_nonneg mu pv) mw
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
    first
    | (exfalso; norm_num at hp; done)
    | (push_cast; nlinarith [A, B, C, D, E, F, G, H])

theorem triv_nonneg (t : TriT) (n : ℕ) (ht : t.ok n = true) (y : ℕ → ℝ) (hy : ∀ i < n, 0 ≤ y i ∧ y i ≤ 1) :
    0 ≤ triv t y := by
  unfold TriT.ok at ht
  obtain ⟨hi, hj, hk, h1, h2, h3, hp, _⟩ := of_decide_eq_true ht
  obtain ⟨a0, a1⟩ := hy t.i hi
  obtain ⟨b0, b1⟩ := hy t.j hj
  obtain ⟨c0, c1⟩ := hy t.k hk
  unfold triv
  exact tri_ineq (1 - 2 * y t.i) (1 - 2 * y t.j) (1 - 2 * y t.k) t.s1 t.s2 t.s3 (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) h1 h2 h3 hp

def tc (t : TriT) : ℤ := 1 + t.s1 + t.s2 + t.s3

def tl (t : TriT) (a : ℕ) : ℤ :=
  -2 * ((if a = t.i then t.s1 + t.s3 else 0) + (if a = t.j then t.s1 + t.s2 else 0)
    + (if a = t.k then t.s2 + t.s3 else 0))

def tq (t : TriT) (a b : ℕ) : ℤ :=
  4 * ((if a = t.i ∧ b = t.j then t.s1 else 0) + (if a = t.j ∧ b = t.k then t.s2 else 0)
    + (if a = t.i ∧ b = t.k then t.s3 else 0))

theorem sum_if_eq (n i : ℕ) (hi : i < n) (f : ℕ → ℝ) :
    ∑ a ∈ range n, (if a = i then f a else 0) = f i := by
  rw [Finset.sum_ite_eq']
  simp [hi]

theorem sum2_if (n i j : ℕ) (hi : i < n) (hj : j < n) (f : ℕ → ℕ → ℝ) :
    ∑ a ∈ range n, ∑ b ∈ range n, (if a = i ∧ b = j then f a b else 0) = f i j := by
  have : ∀ a b : ℕ, (if a = i ∧ b = j then f a b else 0) = if a = i then (if b = j then f a b else 0) else 0 := by
    intro a b
    by_cases h1 : a = i <;> by_cases h2 : b = j <;> simp [h1, h2]
  simp only [this]
  have e : ∀ a ∈ range n, ∑ b ∈ range n, (if a = i then (if b = j then f a b else 0) else 0)
      = if a = i then f a j else 0 := by
    intro a _
    by_cases h1 : a = i
    · simp only [h1, if_true]
      rw [Finset.sum_ite_eq']
      simp [hj]
    · simp [h1]
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
  simp [hi]

theorem evq_tri (n : ℕ) (t : TriT) (hi : t.i < n) (hj : t.j < n) (hk : t.k < n) (y : ℕ → ℝ) :
    evq n (tc t) (tl t) (tq t) y = triv t y := by
  unfold evq
  have hl : ∑ a ∈ range n, ((tl t a : ℤ) : ℝ) * y a
      = (∑ a ∈ range n, (if a = t.i then -2 * ((t.s1 : ℝ) + t.s3) * y a else 0))
        + (∑ a ∈ range n, (if a = t.j then -2 * ((t.s1 : ℝ) + t.s2) * y a else 0))
        + (∑ a ∈ range n, (if a = t.k then -2 * ((t.s2 : ℝ) + t.s3) * y a else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    unfold tl
    push_cast
    split_ifs <;> ring
  have hq : ∑ a ∈ range n, ∑ b ∈ range n, ((tq t a b : ℤ) : ℝ) * (y a * y b)
      = (∑ a ∈ range n, ∑ b ∈ range n, (if a = t.i ∧ b = t.j then 4 * (t.s1 : ℝ) * (y a * y b) else 0))
        + (∑ a ∈ range n, ∑ b ∈ range n, (if a = t.j ∧ b = t.k then 4 * (t.s2 : ℝ) * (y a * y b) else 0))
        + (∑ a ∈ range n, ∑ b ∈ range n, (if a = t.i ∧ b = t.k then 4 * (t.s3 : ℝ) * (y a * y b) else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    unfold tq
    push_cast
    split_ifs <;> ring
  rw [hl, hq, sum_if_eq n t.i hi, sum_if_eq n t.j hj, sum_if_eq n t.k hk,
    sum2_if n t.i t.j hi hj (fun a b => 4 * (t.s1 : ℝ) * (y a * y b)),
    sum2_if n t.j t.k hj hk (fun a b => 4 * (t.s2 : ℝ) * (y a * y b)),
    sum2_if n t.i t.k hi hk (fun a b => 4 * (t.s3 : ℝ) * (y a * y b))]
  unfold triv tc
  push_cast
  ring

def cS (ts : List TriT) : ℤ := (ts.map (fun t => t.w * tc t)).sum
def lS (ts : List TriT) (a : ℕ) : ℤ := (ts.map (fun t => t.w * tl t a)).sum
def qS (ts : List TriT) (a b : ℕ) : ℤ := (ts.map (fun t => t.w * tq t a b)).sum

theorem evq_triS (n : ℕ) (y : ℕ → ℝ) : ∀ ts : List TriT, (∀ t ∈ ts, t.ok n = true) →
    evq n (cS ts) (lS ts) (qS ts) y = (ts.map (fun t => (t.w : ℝ) * triv t y)).sum
  | [], _ => by simp [cS, lS, qS, evq]
  | t :: ts, h => by
      have ht : t.ok n = true := h t (by simp)
      have hts : ∀ s ∈ ts, s.ok n = true := fun s hs => h s (by simp [hs])
      have ih := evq_triS n y ts hts
      unfold TriT.ok at ht
      obtain ⟨hi, hj, hk, _⟩ := of_decide_eq_true ht
      have e1 := evq_tri n t hi hj hk y
      have e2 := evq_smul n t.w (tc t) (tl t) (tq t) y
      have e3 := evq_add n (t.w * tc t) (cS ts) (fun a => t.w * tl t a) (lS ts) (fun a b => t.w * tq t a b)
        (qS ts) y
      have hc : cS (t :: ts) = t.w * tc t + cS ts := by simp [cS]
      have hl : lS (t :: ts) = fun a => t.w * tl t a + lS ts a := by funext a; simp [lS]
      have hq : qS (t :: ts) = fun a b => t.w * tq t a b + qS ts a b := by funext a b; simp [qS]
      rw [hc, hl, hq, e3, ← e2, e1, ih]
      simp

theorem list_sum_nonneg_of (n : ℕ) (y : ℕ → ℝ) (hy : ∀ i < n, 0 ≤ y i ∧ y i ≤ 1) :
    ∀ ts : List TriT, (∀ t ∈ ts, t.ok n = true) → 0 ≤ (ts.map (fun t => (t.w : ℝ) * triv t y)).sum
  | [], _ => by simp
  | t :: ts, h => by
      have ht : t.ok n = true := h t (by simp)
      have hts : ∀ s ∈ ts, s.ok n = true := fun s hs => h s (by simp [hs])
      have ih := list_sum_nonneg_of n y hy ts hts
      have hw : (0 : ℝ) ≤ t.w := by
        unfold TriT.ok at ht
        obtain ⟨_, _, _, _, _, _, _, hw⟩ := of_decide_eq_true ht
        exact_mod_cast hw
      have := mul_nonneg hw (triv_nonneg t n ht y hy)
      simp only [List.map_cons, List.sum_cons]
      linarith

end Erdos1186Port.FarEx

end

section

namespace Erdos1186Port.FarEx

open Finset Erdos1186Port.FarNight2M2

theorem digit_pack (B : ℕ) (hB : 0 < B) : ∀ (n : ℕ) (d : ℕ → ℕ), (∀ a < n, d a < B) →
    ∀ a < n, ((∑ c ∈ range n, d c * B ^ c) / B ^ a) % B = d a := by
  intro n
  induction n with
  | zero => intro d _ a ha; exact absurd ha (Nat.not_lt_zero _)
  | succ n ih =>
    intro d hd a ha
    have hd0 : d 0 < B := hd 0 (Nat.succ_pos n)
    have e : ∑ c ∈ range (n + 1), d c * B ^ c = d 0 + B * ∑ c ∈ range n, d (c + 1) * B ^ c := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_zero, mul_one]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro c _
      ring
    rw [e]
    have hdiv : (d 0 + B * ∑ c ∈ range n, d (c + 1) * B ^ c) / B = ∑ c ∈ range n, d (c + 1) * B ^ c := by
      rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hd0, zero_add]
    cases a with
    | zero =>
      simp only [pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0]
    | succ a =>
      have ha' : a < n := by omega
      rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
      exact ih (fun c => d (c + 1)) (fun c hc => hd (c + 1) (by omega)) a ha'

theorem pack_lt (B : ℕ) : ∀ (n : ℕ) (d : ℕ → ℕ), (∀ a < n, d a < B) → ∑ c ∈ range n, d c * B ^ c < B ^ n
  | 0, d, _ => by simp
  | n + 1, d, hd => by
    rw [Finset.sum_range_succ]
    have ih := pack_lt B n d (fun a ha => hd a (by omega))
    have h2 := hd n (by omega)
    calc ∑ c ∈ range n, d c * B ^ c + d n * B ^ n < B ^ n + d n * B ^ n := Nat.add_lt_add_right ih _
      _ = (d n + 1) * B ^ n := by ring
      _ ≤ B * B ^ n := Nat.mul_le_mul_right _ h2
      _ = B ^ (n + 1) := by ring

def bp (W p : ℕ) : ℤ := ((2 ^ (W * p) : ℕ) : ℤ)

theorem bp_eq (W a : ℕ) : bp W a = ((2 ^ W : ℕ) : ℤ) ^ a := by
  unfold bp
  push_cast
  rw [pow_mul]

theorem bp_add (W n a b : ℕ) : bp W (n * a + b) = bp (W * n) a * bp W b := by
  unfold bp
  push_cast
  rw [← pow_add]
  congr 1
  ring

theorem two_pow_eq (W : ℕ) (hW : 1 ≤ W) : 2 ^ W = 2 * 2 ^ (W - 1) := by
  rw [← pow_succ']
  congr 1
  omega

theorem dec_of_pack (W : ℕ) (hW : 1 ≤ W) (n : ℕ) (v : ℕ → ℤ) (P : ℕ)
    (hv : ∀ a < n, -((2 ^ (W - 1) : ℕ) : ℤ) ≤ v a ∧ v a < ((2 ^ (W - 1) : ℕ) : ℤ))
    (hP : (P : ℤ) = ∑ a ∈ range n, (v a + ((2 ^ (W - 1) : ℕ) : ℤ)) * bp W a) : ∀ a < n, dec W P a = v a := by
  have hB : 2 ^ W = 2 * 2 ^ (W - 1) := two_pow_eq W hW
  generalize hH : 2 ^ (W - 1) = H at hB hv hP
  have hBi : ((2 ^ W : ℕ) : ℤ) = 2 * (H : ℤ) := by exact_mod_cast hB
  have hd : ∀ a < n, (((v a + (H : ℤ)).toNat : ℕ) : ℤ) = v a + H := by
    intro a ha
    exact Int.toNat_of_nonneg (by have := (hv a ha).1; omega)
  have hdlt : ∀ a < n, (v a + (H : ℤ)).toNat < 2 ^ W := by
    intro a ha
    have h1 := hd a ha
    have h2 := (hv a ha).2
    have : (((v a + (H : ℤ)).toNat : ℕ) : ℤ) < ((2 ^ W : ℕ) : ℤ) := by rw [h1, hBi]; omega
    exact_mod_cast this
  have hsum : (∑ c ∈ range n, (v c + (H : ℤ)).toNat * (2 ^ W) ^ c) = P := by
    have : ((∑ c ∈ range n, (v c + (H : ℤ)).toNat * (2 ^ W) ^ c : ℕ) : ℤ) = (P : ℤ) := by
      rw [hP]
      push_cast
      apply Finset.sum_congr rfl
      intro c hc
      rw [hd c (Finset.mem_range.mp hc), bp_eq]
      push_cast
      ring
    exact_mod_cast this
  intro a ha
  have h := digit_pack (2 ^ W) (by positivity) n (fun c => (v c + (H : ℤ)).toNat) hdlt a ha
  rw [hsum] at h
  unfold dec
  rw [hH, pow_mul, h, hd a ha]
  ring

theorem tb_of_pack (W n : ℕ) (hW : 1 ≤ W) (v : ℕ → ℕ → ℤ) (QR : List ℕ)
    (hv : ∀ a < n, ∀ b < n, -((2 ^ (W - 1) : ℕ) : ℤ) ≤ v a b ∧ v a b < ((2 ^ (W - 1) : ℕ) : ℤ))
    (hQR : ∀ a < n, QR.getD a 0 < 2 ^ (W * n))
    (hX : ((∑ a ∈ range n, QR.getD a 0 * (2 ^ (W * n)) ^ a : ℕ) : ℤ) =
        ∑ a ∈ range n, (∑ b ∈ range n, (v a b + ((2 ^ (W - 1) : ℕ) : ℤ)) * bp W b) * bp (W * n) a) :
    ∀ a < n, ∀ b < n, tb W QR a b = v a b := by
  have hB : 2 ^ W = 2 * 2 ^ (W - 1) := two_pow_eq W hW
  generalize hH : 2 ^ (W - 1) = H at hB hv hX
  have hBi : ((2 ^ W : ℕ) : ℤ) = 2 * (H : ℤ) := by exact_mod_cast hB
  have hd : ∀ a < n, ∀ b < n, (((v a b + (H : ℤ)).toNat : ℕ) : ℤ) = v a b + H := by
    intro a ha b hb
    exact Int.toNat_of_nonneg (by have := (hv a ha b hb).1; omega)
  have hdlt : ∀ a < n, ∀ b < n, (v a b + (H : ℤ)).toNat < 2 ^ W := by
    intro a ha b hb
    have h1 := hd a ha b hb
    have h2 := (hv a ha b hb).2
    have : (((v a b + (H : ℤ)).toNat : ℕ) : ℤ) < ((2 ^ W : ℕ) : ℤ) := by rw [h1, hBi]; omega
    exact_mod_cast this
  
  let e : ℕ → ℕ := fun a => ∑ b ∈ range n, (v a b + (H : ℤ)).toNat * (2 ^ W) ^ b
  have he_lt : ∀ a < n, e a < 2 ^ (W * n) := by
    intro a ha
    have := pack_lt (2 ^ W) n (fun b => (v a b + (H : ℤ)).toNat) (fun b hb => hdlt a ha b hb)
    rw [← pow_mul] at this
    exact this
  have he_cast : ∀ a < n, (e a : ℤ) = ∑ b ∈ range n, (v a b + (H : ℤ)) * bp W b := by
    intro a ha
    simp only [e]
    push_cast
    apply Finset.sum_congr rfl
    intro b hb
    rw [hd a ha b (Finset.mem_range.mp hb), bp_eq]
    push_cast
    ring
  have hsum : (∑ a ∈ range n, e a * (2 ^ (W * n)) ^ a) = ∑ a ∈ range n, QR.getD a 0 * (2 ^ (W * n)) ^ a := by
    have : ((∑ a ∈ range n, e a * (2 ^ (W * n)) ^ a : ℕ) : ℤ) = ((∑ a ∈ range n, QR.getD a 0 * (2 ^ (W * n)) ^ a : ℕ) : ℤ) := by
      rw [hX]
      push_cast
      apply Finset.sum_congr rfl
      intro a ha
      rw [he_cast a (Finset.mem_range.mp ha), bp_eq (W * n) a]
      push_cast
      ring
    exact_mod_cast this
  have hCpos : 0 < 2 ^ (W * n) := by positivity
  intro a ha b hb
  have h1 := digit_pack (2 ^ (W * n)) hCpos n e he_lt a ha
  have h2 := digit_pack (2 ^ (W * n)) hCpos n (fun a => QR.getD a 0) hQR a ha
  rw [← hsum] at h2
  have hrow : QR.getD a 0 = e a := by rw [← h1, ← h2]
  have hpack : (e a : ℤ) = ∑ b ∈ range n, (v a b + (H : ℤ)) * bp W b := he_cast a ha
  have hvr : ∀ b < n, -(2 ^ (W - 1) : ℕ) ≤ v a b ∧ v a b < ((2 ^ (W - 1) : ℕ) : ℤ) := by
    intro b hb; rw [hH]; exact hv a ha b hb
  have := dec_of_pack W hW n (v a) (e a) (by intro b hb; have := hv a ha b hb; rw [hH]; exact this)
    (by rw [hH]; exact hpack) b hb
  unfold tb
  rw [hrow]
  exact this

def cterm (t : TriT) : ℤ := t.w * tc t

def lterm (W : ℕ) (t : TriT) : ℤ :=
  (t.w * (-2 * (t.s1 + t.s3))) * bp W t.i + (t.w * (-2 * (t.s1 + t.s2))) * bp W t.j
    + (t.w * (-2 * (t.s2 + t.s3))) * bp W t.k

def qterm (W n : ℕ) (t : TriT) : ℤ :=
  (t.w * (4 * t.s1)) * bp W (n * t.i + t.j) + (t.w * (4 * t.s2)) * bp W (n * t.j + t.k)
    + (t.w * (4 * t.s3)) * bp W (n * t.i + t.k)

def wterm (t : TriT) : ℤ := t.w

theorem sumI_if (n i : ℕ) (hi : i < n) (f : ℕ → ℤ) :
    ∑ a ∈ range n, (if a = i then f a else 0) = f i := by
  rw [Finset.sum_ite_eq']
  simp [hi]

theorem sumI_if2 (n i j : ℕ) (hi : i < n) (hj : j < n) (f : ℕ → ℕ → ℤ) :
    ∑ a ∈ range n, ∑ b ∈ range n, (if a = i ∧ b = j then f a b else 0) = f i j := by
  have : ∀ a b : ℕ, (if a = i ∧ b = j then f a b else 0) = if a = i then (if b = j then f a b else 0) else 0 := by
    intro a b
    by_cases h1 : a = i <;> by_cases h2 : b = j <;> simp [h1, h2]
  simp only [this]
  have e : ∀ a ∈ range n, ∑ b ∈ range n, (if a = i then (if b = j then f a b else 0) else 0)
      = if a = i then f a j else 0 := by
    intro a _
    by_cases h1 : a = i
    · simp only [h1, if_true]
      rw [Finset.sum_ite_eq']
      simp [hj]
    · simp [h1]
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
  simp [hi]

theorem sum_tl (W n : ℕ) (t : TriT) (hi : t.i < n) (hj : t.j < n) (hk : t.k < n) :
    ∑ a ∈ range n, (t.w * tl t a) * bp W a = lterm W t := by
  have h : ∀ a, (t.w * tl t a) * bp W a = (if a = t.i then (t.w * (-2 * (t.s1 + t.s3))) * bp W a else 0)
      + (if a = t.j then (t.w * (-2 * (t.s1 + t.s2))) * bp W a else 0)
      + (if a = t.k then (t.w * (-2 * (t.s2 + t.s3))) * bp W a else 0) := by
    intro a
    unfold tl
    split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib]
  rw [sumI_if n t.i hi (fun a => (t.w * (-2 * (t.s1 + t.s3))) * bp W a),
    sumI_if n t.j hj (fun a => (t.w * (-2 * (t.s1 + t.s2))) * bp W a),
    sumI_if n t.k hk (fun a => (t.w * (-2 * (t.s2 + t.s3))) * bp W a)]
  rfl

theorem sum_tq (W n : ℕ) (t : TriT) (hi : t.i < n) (hj : t.j < n) (hk : t.k < n) :
    ∑ a ∈ range n, ∑ b ∈ range n, (t.w * tq t a b) * bp W (n * a + b) = qterm W n t := by
  have h : ∀ a b, (t.w * tq t a b) * bp W (n * a + b) =
      (if a = t.i ∧ b = t.j then (t.w * (4 * t.s1)) * bp W (n * a + b) else 0)
      + (if a = t.j ∧ b = t.k then (t.w * (4 * t.s2)) * bp W (n * a + b) else 0)
      + (if a = t.i ∧ b = t.k then (t.w * (4 * t.s3)) * bp W (n * a + b) else 0) := by
    intro a b
    unfold tq
    split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib]
  rw [sumI_if2 n t.i t.j hi hj (fun a b => (t.w * (4 * t.s1)) * bp W (n * a + b)),
    sumI_if2 n t.j t.k hj hk (fun a b => (t.w * (4 * t.s2)) * bp W (n * a + b)),
    sumI_if2 n t.i t.k hi hk (fun a b => (t.w * (4 * t.s3)) * bp W (n * a + b))]
  rfl

theorem ok_idx (n : ℕ) (t : TriT) (ht : t.ok n = true) : t.i < n ∧ t.j < n ∧ t.k < n := by
  unfold TriT.ok at ht
  obtain ⟨hi, hj, hk, _⟩ := of_decide_eq_true ht
  exact ⟨hi, hj, hk⟩

theorem ok_w (n : ℕ) (t : TriT) (ht : t.ok n = true) : 0 ≤ t.w := by
  unfold TriT.ok at ht
  obtain ⟨_, _, _, _, _, _, _, hw⟩ := of_decide_eq_true ht
  exact hw

theorem sum_lS (W n : ℕ) : ∀ ts : List TriT, (∀ t ∈ ts, t.ok n = true) →
    ∑ a ∈ range n, lS ts a * bp W a = (ts.map (lterm W)).sum
  | [], _ => by simp [lS]
  | t :: ts, h => by
      have ht := h t (by simp)
      have ih := sum_lS W n ts (fun s hs => h s (by simp [hs]))
      obtain ⟨hi, hj, hk⟩ := ok_idx n t ht
      have e : ∀ a, lS (t :: ts) a * bp W a = (t.w * tl t a) * bp W a + lS ts a * bp W a := by
        intro a
        simp only [lS, List.map_cons, List.sum_cons]
        ring
      simp only [e, Finset.sum_add_distrib, ih, sum_tl W n t hi hj hk, List.map_cons, List.sum_cons]

theorem sum_qS (W n : ℕ) : ∀ ts : List TriT, (∀ t ∈ ts, t.ok n = true) →
    ∑ a ∈ range n, ∑ b ∈ range n, qS ts a b * bp W (n * a + b) = (ts.map (qterm W n)).sum
  | [], _ => by simp [qS]
  | t :: ts, h => by
      have ht := h t (by simp)
      have ih := sum_qS W n ts (fun s hs => h s (by simp [hs]))
      obtain ⟨hi, hj, hk⟩ := ok_idx n t ht
      have e : ∀ a b, qS (t :: ts) a b * bp W (n * a + b)
          = (t.w * tq t a b) * bp W (n * a + b) + qS ts a b * bp W (n * a + b) := by
        intro a b
        simp only [qS, List.map_cons, List.sum_cons]
        ring
      simp only [e, Finset.sum_add_distrib, ih, sum_tq W n t hi hj hk, List.map_cons, List.sum_cons]

theorem abs_tl_le (n : ℕ) (t : TriT) (ht : t.ok n = true) (a : ℕ) : |tl t a| ≤ 12 := by
  unfold TriT.ok at ht
  obtain ⟨_, _, _, h1, h2, h3, _, _⟩ := of_decide_eq_true ht
  rw [abs_le]
  unfold tl
  constructor <;> split_ifs <;> omega

theorem abs_tq_le (n : ℕ) (t : TriT) (ht : t.ok n = true) (a b : ℕ) : |tq t a b| ≤ 12 := by
  unfold TriT.ok at ht
  obtain ⟨_, _, _, h1, h2, h3, _, _⟩ := of_decide_eq_true ht
  rw [abs_le]
  unfold tq
  constructor <;> split_ifs <;> omega

theorem abs_lS_le (n : ℕ) : ∀ ts : List TriT, (∀ t ∈ ts, t.ok n = true) → ∀ a,
    |lS ts a| ≤ 12 * (ts.map (fun t => t.w)).sum
  | [], _, a => by simp [lS]
  | t :: ts, h, a => by
      have ht := h t (by simp)
      have ih := abs_lS_le n ts (fun s hs => h s (by simp [hs])) a
      have hw := ok_w n t ht
      have hl := abs_tl_le n t ht a
      have e : lS (t :: ts) a = t.w * tl t a + lS ts a := by simp [lS]
      have h1 : |t.w * tl t a| ≤ 12 * t.w := by
        rw [abs_mul, abs_of_nonneg hw]
        nlinarith [abs_nonneg (tl t a)]
      rw [e, List.map_cons, List.sum_cons]
      calc |t.w * tl t a + lS ts a| ≤ |t.w * tl t a| + |lS ts a| := abs_add_le _ _
        _ ≤ 12 * t.w + 12 * (ts.map (fun t => t.w)).sum := by linarith
        _ = 12 * (t.w + (ts.map (fun t => t.w)).sum) := by ring

theorem abs_qS_le (n : ℕ) : ∀ ts : List TriT, (∀ t ∈ ts, t.ok n = true) → ∀ a b,
    |qS ts a b| ≤ 12 * (ts.map (fun t => t.w)).sum
  | [], _, a, b => by simp [qS]
  | t :: ts, h, a, b => by
      have ht := h t (by simp)
      have ih := abs_qS_le n ts (fun s hs => h s (by simp [hs])) a b
      have hw := ok_w n t ht
      have hl := abs_tq_le n t ht a b
      have e : qS (t :: ts) a b = t.w * tq t a b + qS ts a b := by simp [qS]
      have h1 : |t.w * tq t a b| ≤ 12 * t.w := by
        rw [abs_mul, abs_of_nonneg hw]
        nlinarith [abs_nonneg (tq t a b)]
      rw [e, List.map_cons, List.sum_cons]
      calc |t.w * tq t a b + qS ts a b| ≤ |t.w * tq t a b| + |qS ts a b| := abs_add_le _ _
        _ ≤ 12 * t.w + 12 * (ts.map (fun t => t.w)).sum := by linarith
        _ = 12 * (t.w + (ts.map (fun t => t.w)).sum) := by ring

def gsum (f : TriT → ℤ) (cs : List (List TriT)) : ℤ := (cs.map (fun ch => (ch.map f).sum)).sum

theorem gsum_eq (f : TriT → ℤ) : ∀ cs : List (List TriT), gsum f cs = (cs.flatten.map f).sum
  | [] => by simp [gsum]
  | ch :: cs => by
      have ih := gsum_eq f cs
      simp only [gsum, List.map_cons, List.sum_cons, List.flatten_cons, List.map_append, List.sum_append] at ih ⊢
      rw [ih]

theorem gsum_append (f : TriT → ℤ) (A B : List (List TriT)) : gsum f (A ++ B) = gsum f A + gsum f B := by
  simp [gsum, List.map_append, List.sum_append]

theorem list_sum_range (f : ℕ → ℤ) : ∀ n : ℕ, ((List.range n).map f).sum = ∑ a ∈ range n, f a
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, list_sum_range f n]
      simp

theorem list_sum_range_nat (f : ℕ → ℕ) : ∀ n : ℕ, ((List.range n).map f).sum = ∑ a ∈ range n, f a
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, list_sum_range_nat f n]
      simp

def offL (W n : ℕ) : ℤ := ((List.range n).map (fun a => ((2 ^ (W - 1) : ℕ) : ℤ) * bp W a)).sum

def offQ (W n : ℕ) : ℤ := ((List.range n).map (fun a => offL W n * bp (W * n) a)).sum

def packRows (W n : ℕ) (QR : List ℕ) : ℕ := ((List.range n).map (fun a => QR.getD a 0 * (2 ^ (W * n)) ^ a)).sum

theorem offL_eq (W n : ℕ) : offL W n = ∑ a ∈ range n, ((2 ^ (W - 1) : ℕ) : ℤ) * bp W a := by
  unfold offL
  exact list_sum_range _ n

theorem offQ_eq (W n : ℕ) : offQ W n = ∑ a ∈ range n, offL W n * bp (W * n) a := by
  unfold offQ
  exact list_sum_range _ n

theorem packRows_eq (W n : ℕ) (QR : List ℕ) :
    packRows W n QR = ∑ a ∈ range n, QR.getD a 0 * (2 ^ (W * n)) ^ a := by
  unfold packRows
  exact list_sum_range_nat _ n

def Tri.ofPacked (W : ℕ) (c : ℤ) (L : ℕ) (QR : List ℕ) : Tri :=
  ⟨Uu * c, fun a => Uu * dec W L a, fun a b => Uu * tb W QR a b⟩

theorem Tri.coef_ok (n : ℕ) (tr : Tri) (ts : List TriT) (hok : ∀ t ∈ ts, t.ok n = true)
    (hc : tr.cT = Uu * cS ts) (hl : ∀ a < n, tr.lT a = Uu * lS ts a)
    (hq : ∀ a < n, ∀ b < n, tr.qT a b = Uu * qS ts a b) :
    ∀ y : ℕ → ℝ, (∀ i < n, 0 ≤ y i ∧ y i ≤ 1) → 0 ≤ evq n tr.cT tr.lT tr.qT y := by
  intro y hy
  have h1 := evq_triS n y ts hok
  have h2 := evq_smul n Uu (cS ts) (lS ts) (qS ts) y
  have h3 : evq n tr.cT tr.lT tr.qT y
      = evq n (Uu * cS ts) (fun a => Uu * lS ts a) (fun a b => Uu * qS ts a b) y := by
    apply evq_congr
    · exact hc
    · intro a ha
      exact hl a ha
    · intro a ha b hb
      rw [hq a ha b hb, hq b hb a ha]
  rw [h3, ← h2, h1]
  have := list_sum_nonneg_of n y hy ts hok
  have hU : (0 : ℝ) ≤ (Uu : ℝ) := by
    have : (0 : ℤ) ≤ Uu := by unfold Uu; norm_num
    exact_mod_cast this
  exact mul_nonneg hU this

theorem wsum_nonneg (n : ℕ) : ∀ ts : List TriT, (∀ t ∈ ts, t.ok n = true) → 0 ≤ (ts.map (fun t => t.w)).sum
  | [], _ => by simp
  | t :: ts, h => by
      simp only [List.map_cons, List.sum_cons]
      have h1 := ok_w n t (h t (by simp))
      have h2 := wsum_nonneg n ts (fun s hs => h s (by simp [hs]))
      linarith

theorem tri_hT_packed (n W : ℕ) (hW : 1 ≤ W) (cs : List (List TriT))
    (hok : cs.all (fun ch => ch.all (TriT.ok n)) = true)
    (hbd : 12 * gsum wterm cs < ((2 ^ (W - 1) : ℕ) : ℤ))
    (cF : ℤ) (hc : gsum cterm cs = cF)
    (LF : ℕ) (hl : gsum (lterm W) cs + offL W n = (LF : ℤ))
    (QR : List ℕ) (hq : gsum (qterm W n) cs + offQ W n = (packRows W n QR : ℤ))
    (hQR : (List.range n).all (fun a => decide (QR.getD a 0 < 2 ^ (W * n))) = true) :
    ∀ y : ℕ → ℝ, (∀ i < n, 0 ≤ y i ∧ y i ≤ 1) →
      0 ≤ evq n (Tri.ofPacked W cF LF QR).cT (Tri.ofPacked W cF LF QR).lT (Tri.ofPacked W cF LF QR).qT y := by
  have hok' : ∀ ch ∈ cs, ∀ t ∈ ch, t.ok n = true := by
    intro ch hch t ht
    have h1 := List.all_eq_true.mp hok ch hch
    exact List.all_eq_true.mp h1 t ht
  obtain ⟨ts, hts⟩ : ∃ ts, ts = cs.flatten := ⟨_, rfl⟩
  have hok'' : ∀ t ∈ ts, t.ok n = true := by
    intro t ht
    rw [hts] at ht
    obtain ⟨ch, hch, hmem⟩ := List.mem_flatten.mp ht
    exact hok' ch hch t hmem
  have hg : ∀ f : TriT → ℤ, gsum f cs = (ts.map f).sum := by
    intro f
    rw [gsum_eq, hts]
  have hbd' : 12 * (ts.map (fun t => t.w)).sum < ((2 ^ (W - 1) : ℕ) : ℤ) := by
    have := hg wterm
    unfold wterm at this
    rw [← this]
    exact hbd
  have hw0 := wsum_nonneg n ts hok''
  refine Tri.coef_ok n (Tri.ofPacked W cF LF QR) ts hok'' ?_ ?_ ?_
  · show Uu * cF = Uu * cS ts
    have : cS ts = gsum cterm cs := by rw [hg]; rfl
    rw [this, hc]
  · 
    have hv : ∀ a < n, -((2 ^ (W - 1) : ℕ) : ℤ) ≤ lS ts a ∧ lS ts a < ((2 ^ (W - 1) : ℕ) : ℤ) := by
      intro a _
      have := abs_lS_le n ts hok'' a
      rw [abs_le] at this
      constructor <;> linarith [this.1, this.2]
    have hP : (LF : ℤ) = ∑ a ∈ range n, (lS ts a + ((2 ^ (W - 1) : ℕ) : ℤ)) * bp W a := by
      have e1 := sum_lS W n ts hok''
      have e2 := offL_eq W n
      rw [← hl, hg, ← e1, e2]
      simp only [add_mul, Finset.sum_add_distrib]
    intro a ha
    show Uu * dec W LF a = Uu * lS ts a
    rw [dec_of_pack W hW n (lS ts) LF hv hP a ha]
  · 
    have hv : ∀ a < n, ∀ b < n, -((2 ^ (W - 1) : ℕ) : ℤ) ≤ qS ts a b ∧ qS ts a b < ((2 ^ (W - 1) : ℕ) : ℤ) := by
      intro a _ b _
      have := abs_qS_le n ts hok'' a b
      rw [abs_le] at this
      constructor <;> linarith [this.1, this.2]
    have hQR' : ∀ a < n, QR.getD a 0 < 2 ^ (W * n) := fun a ha =>
      of_decide_eq_true (List.all_eq_true.mp hQR a (List.mem_range.mpr ha))
    have key : ∀ a, (∑ b ∈ range n, (qS ts a b + ((2 ^ (W - 1) : ℕ) : ℤ)) * bp W b) * bp (W * n) a
        = ∑ b ∈ range n, qS ts a b * bp W (n * a + b) + offL W n * bp (W * n) a := by
      intro a
      rw [offL_eq, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b _
      rw [bp_add]
      ring
    have hX : ((∑ a ∈ range n, QR.getD a 0 * (2 ^ (W * n)) ^ a : ℕ) : ℤ) =
        ∑ a ∈ range n, (∑ b ∈ range n, (qS ts a b + ((2 ^ (W - 1) : ℕ) : ℤ)) * bp W b) * bp (W * n) a := by
      have e1 := sum_qS W n ts hok''
      have e3 := offQ_eq W n
      have h := hq
      rw [packRows_eq] at h
      rw [← h, hg, ← e1, e3]
      simp only [key, Finset.sum_add_distrib]
    intro a ha b hb
    show Uu * tb W QR a b = Uu * qS ts a b
    rw [tb_of_pack W n hW (qS ts) QR hv hQR' hX a ha b hb]

end Erdos1186Port.FarEx

end

namespace Erdos1186Port.FarEx

theorem join_ranges {a b c : ℕ} {f : ℕ → Bool}
    (left : ∀ i, a ≤ i → i < b → f i = true) (right : ∀ i, b ≤ i → i < c → f i = true) :
    ∀ i, a ≤ i → i < c → f i = true := by
  intro i ha hc
  rcases lt_or_ge i b with hb|hb
  · exact left i ha hb
  · exact right i hb hc

end Erdos1186Port.FarEx

section
namespace Erdos1186Port.FarEx
open Finset Erdos1186Port.FarNight2

/- The middle digit of a product of two polynomials, with the second list of
coefficients in reverse order, is their dot product. The bound on the base
makes carry into this digit impossible. -/
def convolution (n : ℕ) (x y : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ range n, ∑ j ∈ range n, if i+(n-1-j)=k then x i*y j else 0

theorem middle_digit (n base bound : ℕ) (hn : 0 < n) (hb : n*n*(bound*bound) < base)
    (x y : ℕ → ℕ) (hx : ∀ i < n, x i ≤ bound) (hy : ∀ i < n, y i ≤ bound) :
    ((∑ i ∈ range n, x i * base^i) * (∑ j ∈ range n, y j * base^(n-1-j)) / base^(n-1)) % base =
      ∑ i ∈ range n, x i*y i := by
  have hd (k : ℕ) : convolution n x y k < base := by
    apply lt_of_le_of_lt _ hb
    unfold convolution
    calc _ ≤ ∑ _i ∈ range n, ∑ _j ∈ range n, bound*bound := by
           apply sum_le_sum; intro i hi; apply sum_le_sum; intro j hj
           split_ifs
           · exact Nat.mul_le_mul (hx i (mem_range.mp hi)) (hy j (mem_range.mp hj))
           · exact Nat.zero_le _
         _ = _ := by simp; ring
  have he : ∑ k ∈ range (2*n), convolution n x y k * base^k =
      (∑ i ∈ range n, x i * base^i) * (∑ j ∈ range n, y j * base^(n-1-j)) := by
    unfold convolution
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro j hj
    have hik : i+(n-1-j) ∈ range (2*n) := by have := mem_range.mp hi; simp; omega
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq, if_pos hik, pow_add]
    ring
  have hdigit := digit_pack base (by omega) (2*n) (convolution n x y) (fun k _ => hd k) (n-1) (by omega)
  rw [← he, hdigit]
  unfold convolution
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have e (j : ℕ) (hj : j ∈ range n) : (i+(n-1-j)=n-1) ↔ j=i := by have := mem_range.mp hj; omega
  calc _ = ∑ j ∈ range n, if j=i then x i*y j else 0 := by
         apply sum_congr rfl
         intro j hj
         by_cases hji : j=i
         · simp only [if_pos hji,if_pos ((e j hj).2 hji)]
         · simp only [if_neg hji,if_neg (fun h => hji ((e j hj).1 h))]
       _ = _ := by simp [hi]

structure GramPacking where
  n : ℕ
  width : ℕ
  offset : ℕ
  scale : ℤ
  value : ℕ → ℕ → ℤ
  forward : ℕ → ℕ
  backward : ℕ → ℕ
  total : ℕ → ℕ

def GramPacking.digit (p : GramPacking) (i k : ℕ) : ℕ := (p.value i k + (p.offset:ℤ)).toNat

def GramPacking.readDot (p : GramPacking) (i j : ℕ) : ℤ :=
  let v := ((p.forward i * p.backward j) >>> (p.width*(p.n-1))) % (2^p.width)
  p.scale^2 * ((v:ℤ) - p.offset*((p.total i:ℤ)+p.total j) + p.n*(p.offset:ℤ)^2)

def packFold (base : ℕ) (coeff : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => packFold base coeff k + coeff k*base^k

theorem packFold_eq (b : ℕ) (f : ℕ → ℕ) (n : ℕ) : packFold b f n = ∑ k ∈ range n, f k*b^k := by
  induction n with
  | zero => simp [packFold]
  | succ n ih => rw [packFold,sum_range_succ,ih]

def packSum (coeff : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => packSum coeff k + coeff k

theorem packSum_eq (f : ℕ → ℕ) (n : ℕ) : packSum f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp [packSum]
  | succ n ih => rw [packSum,sum_range_succ,ih]

def GramPacking.check (p : GramPacking) (i : ℕ) : Bool :=
  let b := 2^p.width
  let digit := p.digit i
  (List.range p.n).all (fun k => decide (- (p.offset:ℤ) ≤ p.value i k ∧ digit k ≤ 2*p.offset)) &&
    decide (p.forward i = packFold b digit p.n ∧
      p.backward i = packSum (fun k => digit k * b^(p.n-1-k)) p.n ∧ p.total i = packSum digit p.n)

theorem GramPacking.dot_correct (p : GramPacking) (hn : 0 < p.n)
    (hb : p.n*p.n*(2*p.offset*(2*p.offset)) < 2^p.width)
    (i j : ℕ) (hi : p.check i = true) (hj : p.check j = true) :
    p.readDot i j = p.scale^2 * ∑ k ∈ range p.n, p.value i k * p.value j k := by
  unfold GramPacking.check at hi hj
  dsimp only at hi hj
  rw [Bool.and_eq_true] at hi hj
  obtain ⟨hib,hiw⟩ := hi
  obtain ⟨hjb,hjw⟩ := hj
  have Bi (k : ℕ) (hk : k < p.n) := of_decide_eq_true (List.all_eq_true.mp hib k (List.mem_range.mpr hk))
  have Bj (k : ℕ) (hk : k < p.n) := of_decide_eq_true (List.all_eq_true.mp hjb k (List.mem_range.mpr hk))
  obtain ⟨hif,_,hit⟩ := of_decide_eq_true hiw
  obtain ⟨_,hjr,hjt⟩ := of_decide_eq_true hjw
  simp only [packFold_eq,packSum_eq] at hif hjr hit hjt
  have h := middle_digit p.n (2^p.width) (2*p.offset) hn hb (p.digit i) (p.digit j)
    (fun k hk => (Bi k hk).2) (fun k hk => (Bj k hk).2)
  unfold GramPacking.readDot
  rw [Nat.shiftRight_eq_div_pow, pow_mul, hif, hjr, h, hit, hjt]
  apply congrArg (fun z : ℤ => p.scale^2 * z)
  push_cast
  rw [mul_add, mul_sum, mul_sum]
  have he (a b : ℕ) (hb' : - (p.offset:ℤ) ≤ p.value a b) :
      (p.digit a b:ℤ) = p.value a b + p.offset := Int.toNat_of_nonneg (by omega)
  have hconst : (p.n:ℤ)*(p.offset:ℤ)^2 = ∑ _k ∈ range p.n, (p.offset:ℤ)^2 := by simp
  rw [hconst, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  rw [he i k (Bi k (mem_range.mp hk)).1, he j k (Bj k (mem_range.mp hk)).1]
  ring

end Erdos1186Port.FarEx
end

section
namespace Erdos1186Port.FarEx
open Finset Erdos1186Port.FarNight2

def GramPacking.row (p : GramPacking) (i : ℕ) : List ℤ :=
  (List.range p.n).map (p.value i)

theorem GramPacking.row_value (p : GramPacking) (i k : ℕ) (hk : k < p.n) :
    (p.row i).getD k 0 = p.value i k := by
  simp [row, List.getD_eq_getElem?_getD, List.getElem?_range hk]

theorem gram_scale (s : ℤ) : ∀ a b : List ℤ,
    dotL (a.map (fun z => s*z)) (b.map (fun z => s*z)) = s^2 * dotL a b
  | [], b => by cases b <;> simp [dotL]
  | a::as, [] => by simp [dotL]
  | a::as,b::bs => by simp only [List.map_cons,dotL,gram_scale s as bs]; ring

def quickDominance (t : Tabs) (p : GramPacking) (i : ℕ) : Bool :=
  decide ((packSum (fun j => (t.NT i j - p.readDot i j).natAbs) p.n : ℤ) ≤
     2*(t.NT i i-p.readDot i i))

theorem dominance_of_packing (t : Tabs) (p : GramPacking) (hn : 0 < p.n)
    (hb : p.n*p.n*(2*p.offset*(2*p.offset)) < 2^p.width)
    (hl : t.crows.length = p.n) (hr : ∀ i < p.n,
       t.crows.getD i [] = (p.row i).map (fun z => p.scale*z) ∧ (p.row i).length ≤ p.n)
    (hp : ∀ i < p.n, p.check i = true) (i : ℕ) (hi : i < p.n) (h : quickDominance t p i = true) :
    domRow t i = true := by
  have dot (j : ℕ) (hj : j < p.n) : dotL (t.crows.getD i []) (t.crows.getD j []) = p.readDot i j := by
    rw [(hr i hi).1,(hr j hj).1,gram_scale,dotL_eq_sum (p.row i) (p.row j) p.n (hr i hi).2]
    rw [p.dot_correct hn hb i j (hp i hi) (hp j hj)]
    apply congrArg (fun z : ℤ => p.scale^2 * z)
    apply sum_congr rfl
    intro k hk
    rw [p.row_value i k (mem_range.mp hk),p.row_value j k (mem_range.mp hk)]
  have hh := of_decide_eq_true h
  change ((packSum (fun j => (t.NT i j - p.readDot i j).natAbs) p.n:ℕ):ℤ) ≤ _ at hh
  rw [packSum_eq,Nat.cast_sum] at hh
  unfold domRow
  apply decide_eq_true
  rw [absSumRow_eq,hl,dot i hi]
  simp only [zero_add]
  convert hh using 1
  apply sum_congr rfl
  intro j hj
  rw [dot j (mem_range.mp hj)]
  simp

end Erdos1186Port.FarEx

namespace Erdos1186Port.FarEx

def GramPacking.scaledRows (p : GramPacking) :=
  (List.range p.n).map (fun i => (p.row i).map (fun z => p.scale*z))

theorem GramPacking.row_eq (p : GramPacking) {i : ℕ} (hi : i < p.n) :
    p.scaledRows.getD i [] = (p.row i).map (fun z => p.scale*z) := by
  simp [scaledRows, List.getD_eq_getElem?_getD, List.getElem?_range hi]

def readGram (bits bias word i k : ℕ) : ℤ :=
  if i < k then 0 else ((word >>> (k*bits)) &&& ((1 <<< bits)-1) : ℕ) - (bias : ℤ)

end Erdos1186Port.FarEx

namespace Erdos1186Port.FarEx

/- The chunked tables are proposed witnesses. Only natural or integer data
are materialized here. The coefficient identities, triangle sums, row
encodings and Gram bounds below are all independently checked in the kernel. -/
def natTable (n : ℕ) (f : ℕ → ℕ) : List (List ℕ) :=
  (List.range ((n+11)/12)).map fun a =>
    (List.range 12).map fun b => f (12*a+b)

def tableAt (t : List (List ℕ)) (i : ℕ) : ℕ := (t.getD (i/12) []).getD (i % 12) 0

def natWord (n w : ℕ) (f : ℕ → ℕ) : ℕ :=
  (List.range n).foldr (fun k v => (v <<< w) + f k) 0

end Erdos1186Port.FarEx

namespace Erdos1186Port.FarEx

/-- Coefficients of the symmetric Gram-matrix proposal. The finite coefficient
checks below compare each entry to the polynomial before any division. -/
def proposedEntry (t : Tabs) (g : Grid) (tr : Tri) (a b : ℕ) : ℤ :=
  let p := mkPD t g
  let f := mkFD t
  let linear := fun i => (p.lP i - f.lF i - tr.lT i) / (2 * Uu)
  let quad := fun i j => p.qP i j - f.qF i j - tr.qT i j
  if a=0 then
    if b=0 then (-Uu * (∑ i ∈ Finset.range t.n, t.czr.getD i 0) - f.cF - tr.cT) / Uu
    else linear (b-1)
  else if b=0 then linear (a-1)
  else (quad (a-1) (b-1) + quad (b-1) (a-1)) / (2*Uu)

/-- Accumulate the three off-diagonal coefficients of each signed triangle
at its proposed row. The packed-polynomial identity checks every coefficient. -/
def triangleRow (w : ℕ) (basis : ℤ) (ts : List TriT) (i : ℕ) : ℕ :=
  (ts.foldl (fun z t => z + (if i=t.i then
      4*t.w*(t.s1*bp w t.j+t.s3*bp w t.k) else 0) +
      (if i=t.j then 4*t.w*t.s2*bp w t.k else 0)) basis).toNat

end Erdos1186Port.FarEx
namespace Erdos1186Port.FarEx
open Finset

def sumInt (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => sumInt f k + f k

theorem sumInt_eq (f : ℕ → ℤ) (n : ℕ) : sumInt f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih => rw [sumInt, sum_range_succ, ih]

def sparseCz (d : PD) (i j : ℕ) : ℤ :=
  if d.sgz i * d.sgz j = 1 then
    if Qn = d.th i j then 0 else 75*(Qn-d.th i j)*(4*d.lenz i*d.lenz j-d.a4z i j)
  else if d.th i j = 0 then 0 else 75*d.th i j*d.a4z i j

theorem sparseCz_eq (d : PD) (i j : ℕ) : sparseCz d i j = d.cz i j := by
  unfold sparseCz PD.cz
  split <;> split <;> simp_all

def czQuick (t : Tabs) (g : Grid) (i : ℕ) : Bool :=
  decide (sumInt (sparseCz (mkPD t g) i) g.N = t.czr.getD i 0)

theorem czQuick_eq (t : Tabs) (g : Grid) (i : ℕ) : czQuick t g i = czRowChk t g i := by
  simp only [czQuick, czRowChk, sumInt_eq, sparseCz_eq]

def fastU10 (d : FD) := sumInt d.A2 d.n + d.pp
def fastU20 (d : FD) := sumInt d.A4 d.n + d.rr
def fastLinear (d : FD) (a : ℕ) : ℤ :=
  Uu * (d.Yv a - d.Ov a - sumInt (d.OO a) d.n - sumInt (fun i => d.OO i a) d.n
      + sumInt (d.YO a) d.n)
    + Rr*(d.om a*fastU10 d - d.Lo*d.u1 a - d.om a*fastU20 d + d.Hi*d.u2 a)
    + d.ss*d.om a*(d.Lo+d.Hi)
def fastConst (d : FD) : ℤ :=
  Uu * (sumInt d.Ov d.n + sumInt (fun i => sumInt (d.OO i) d.n) d.n)
    + Rr*(-d.Lo*fastU10 d + d.Hi*fastU20 d) - d.ss*d.Lo*d.Hi
theorem fastLinear_eq (d : FD) (a : ℕ) : fastLinear d a = d.lF a := by
  simp only [fastLinear, FD.lF, fastU10, fastU20, FD.u10, FD.u20, sumInt_eq]
theorem fastConst_eq (d : FD) : fastConst d = d.cF := by
  simp only [fastConst, FD.cF, fastU10, fastU20, FD.u10, FD.u20, sumInt_eq]

def linearQuick (t : Tabs) (g : Grid) (tr : Tri) (i : ℕ) : Bool :=
  decide (2*Uu*Nmat t 1 (i+2) = (mkPD t g).lP i - fastLinear (mkFD t) i - tr.lT i ∧
    2*Uu*Nmat t (i+2) 1 = (mkPD t g).lP i - fastLinear (mkFD t) i - tr.lT i)
def constantQuick (t : Tabs) (g : Grid) (tr : Tri) : Bool :=
  decide (Uu*Nmat t 1 1 = -Uu*sumInt (fun i => t.czr.getD i 0) g.N - fastConst (mkFD t) - tr.cT)
theorem linearQuick_eq (t : Tabs) (g : Grid) (tr : Tri) (i : ℕ) :
    linearQuick t g tr i = linChk t g tr i := by simp only [linearQuick, linChk, fastLinear_eq]
theorem constantQuick_eq (t : Tabs) (g : Grid) (tr : Tri) :
    constantQuick t g tr = constChk t g tr := by simp only [constantQuick, constChk, fastConst_eq, sumInt_eq]

def quadCoeff (t : Tabs) (g : Grid) (tr : Tri) (i j : ℕ) :=
  (mkPD t g).qP i j - (mkFD t).qF i j - tr.qT i j
def quadQuick (t : Tabs) (g : Grid) (tr : Tri) (i j : ℕ) : Bool :=
  decide (2*Uu*Nmat t (i+2) (j+2) = quadCoeff t g tr i j + quadCoeff t g tr j i)

theorem quadQuick_swap (t : Tabs) (g : Grid) (tr : Tri) (s : ∀ a b, t.NT a b = t.NT b a)
    (i j : ℕ) (h : quadQuick t g tr j i = true) : quadQuick t g tr i j = true := by
  unfold quadQuick at h ⊢
  have he : Nmat t (i+2) (j+2) = Nmat t (j+2) (i+2) := s _ _
  rw [he, add_comm (quadCoeff t g tr i j) (quadCoeff t g tr j i)]
  exact h

theorem pair_from_upper (t : Tabs) (g : Grid) (tr : Tri) (n : ℕ)
    (s : ∀ a b, t.NT a b = t.NT b a)
    (weights : ∀ i j, (0 ≤ t.thT i j ∧ t.thT i j ≤ Qn) ∧
       0 ≤ t.YYT i j ∧ 0 ≤ t.OOT i j ∧ 0 ≤ t.YOT i j)
    (rows : ∀ i < n, (List.range' i (n-i)).all (quadQuick t g tr i) = true) :
    ∀ i < n, ∀ j < n, pairChk t g tr i j = true := by
  have upper (a b : ℕ) (ha : a<n) (hb : b<n) (hab : a≤b) : quadQuick t g tr a b = true := by
    apply List.all_eq_true.mp (rows a ha)
    rw [List.mem_range']
    exact ⟨b-a, by omega, by omega⟩
  intro i hi j hj
  have he : quadQuick t g tr i j = true := by
    rcases le_total i j with h|h
    · exact upper i j hi hj h
    · exact quadQuick_swap t g tr s i j (upper j i hj hi h)
  have hw := weights i j
  exact decide_eq_true ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, of_decide_eq_true he⟩

end Erdos1186Port.FarEx
end
