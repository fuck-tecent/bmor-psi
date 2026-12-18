import Mathlib

section
namespace WY
theorem diag : (∀ (Theta Beta : Type) [DecidableEq Theta] [Fintype Beta] [DecidableEq Beta]
   (T : Finset Theta) (d : Theta → Beta → ℂ) (U : Theta → Theta → Beta → Beta → ℂ),
  (∀ theta ∈ T, ∀ i j : Beta, U theta theta i j = if i = j then 1 else 0) →
  T.sum (fun theta => T.sum (fun theta' =>
    (Finset.univ : Finset Beta).sum (fun i =>
      (Finset.univ : Finset Beta).sum (fun j =>
        ‖d theta i‖ ^ 2 * ‖d theta' j‖ ^ 2 * ‖U theta theta' i j‖ ^ 2)))) =
    T.sum (fun theta => (Finset.univ : Finset Beta).sum (fun i => ‖d theta i‖ ^ 4)) +
    T.sum (fun theta => (T.erase theta).sum (fun theta' =>
      (Finset.univ : Finset Beta).sum (fun i =>
        (Finset.univ : Finset Beta).sum (fun j =>
          ‖d theta i‖ ^ 2 * ‖d theta' j‖ ^ 2 * ‖U theta theta' i j‖ ^ 2))))) := by
  intro Θ B _ _ _ T d U hu
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro t ht
  rw [← Finset.add_sum_erase T _ ht]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [hu t ht, ite_eq_left rfl, norm_one]; ring
  · intro j _ hj
    rw [hu t ht, ite_eq_right (Ne.symm hj),norm_zero]
    ring
  · simp
theorem dual : (∀ (q : ℝ) (h s : ℕ) (S : ℕ → ℂ) (tau : ℂ),
  0 < q → 1 ≤ s → ‖tau‖ ^ 2 = q ^ (h + s - 1) →
  (∀ j : ℕ, j ≤ h + s - 1 →
    S (h + s - 1 - j) = tau * (((q : ℂ) ^ j)⁻¹) * star (S j)) →
  ‖S h‖ ^ 2 * q ^ (s - 1) = q ^ h * ‖S (s - 1)‖ ^ 2) := by
  intro q h s S τ hq hs hτ hS
  have h₁ : h + s - 1 = h + (s - 1) := by omega
  have h₂ : h + s - 1 - (s - 1) = h := by omega
  have ha := hS (s-1) (by omega)
  rw [h₂] at ha
  rw [ha,norm_mul,norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq,
    norm_star,mul_pow,mul_pow,hτ,h₁,pow_add]
  have hp := pow_ne_zero (s-1) hq.ne'
  field_simp
theorem arith : (∀ (h K : ℝ), 0 < h →
  ((9 : ℝ) / 14 < 2 / 3 ∧ (2 : ℝ) / 3 < 27 / 40 ∧ (27 : ℝ) / 40 < 24 / 35) ∧
  ((1 : ℝ) / 5 < 9 / 43 ∧ (9 : ℝ) / 43 < 3 / 14 ∧ (3 : ℝ) / 14 < 20 / 93) ∧
  (max (-(5 / 12) * h + (13 / 12) * (2 * K - h))
       (-(13 / 24) * h + (35 / 24) * (2 * K - h)) < 0 ↔ K < (24 / 35) * h) ∧
  (K = (20 / 31) * h →
    2 * (K / 6) = (20 / 93) * h ∧
    (20 / 93) * h < (1 / 3) * h ∧
    2 * ((13 / 30) * h - (16 / 15) * (2 * K - h)) = (23 / 93) * h ∧
    2 * ((8 / 15) * h - (22 / 15) * (2 * K - h)) = (20 / 93) * h)) := by
  intro h K hh
  refine ⟨by norm_num,by norm_num,?_,?_⟩
  · rw [max_lt_iff]
    constructor
    · rintro ⟨_,he⟩;linarith only [he]
    · intro hk
      constructor <;> linarith
  · intro hk
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
end WY
end

section
namespace WY

private lemma stepRatio (a d : ℕ) (hd : 1 ≤ d) :
    Nat.choose (a+d-1) (d-1) * (a+d) =
    Nat.choose (a+1+d-1) (d-1) * (a+1) := by
  have h := Nat.choose_mul_succ_eq (a+d-1) (d-1)
  rw [show a+d-1+1 = a+d by omega,show a+d-(d-1) = a+1 by omega] at h
  rwa [show a+1+d-1 = a+d by omega]

theorem choose : ∀ (m a : ℕ), 1 ≤ m →
    (Nat.choose (a + m - 1) (m - 1)) ^ 2 ≤ Nat.choose (a + m ^ 2 - 1) (m ^ 2 - 1) := by
  intro m a hm
  induction a with
  | zero => simp
  | succ a ih =>
    have hratio : (a+m)^2 ≤ (a+m^2)*(a+1) := by
      obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      simp only [Nat.succ_eq_add_one]
      nlinarith [Nat.zero_le (a*b^2)]
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (a+1)^2)
    rw [← mul_pow, ← stepRatio a m hm,mul_pow,sq (a+1), ← mul_assoc,
      ← stepRatio a (m^2) (by nlinarith), mul_assoc]
    exact Nat.mul_le_mul ih hratio

end WY
end

section
namespace WY
open Finset

private theorem power_step (n : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (n+1:ℝ) * x^n * y ≤ n * x^(n+1) + y^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [pow_succ x n,pow_succ x (n+1),pow_succ x n,pow_succ y (n+1)]
    rw [pow_succ x n] at ih
    linarith only [mul_le_mul_of_nonneg_right ih hy,
      mul_nonneg (show 0 ≤ (n+1:ℝ)*x^n by positivity) (sq_nonneg (x-y))]

private theorem power_holder {ι : Type} [Fintype ι] (n : ℕ) (f g : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (∑ i, f i ^ n * g i) ^ (n+1) ≤ (∑ i, f i ^ (n+1)) ^ n * (∑ i, g i ^ (n+1)) := by
  let S := ∑ i, f i ^ n * g i
  let A := ∑ i, f i ^ (n+1)
  have hs : 0 ≤ S := sum_nonneg fun i _ => mul_nonneg (pow_nonneg (hf i) _) (hg i)
  have ha : 0 ≤ A := sum_nonneg fun i _ => pow_nonneg (hf i) _
  rcases ha.eq_or_lt with h | ha'
  · have hz (i : ι) : f i = 0 := by
      have hu : f i ^ (n+1) ≤ A :=
        single_le_sum (f := fun i => f i ^ (n+1)) (fun i _ => pow_nonneg (hf i) _) (mem_univ i)
      by_contra he
      exact (pow_ne_zero _ he) ((hu.trans_eq h.symm).antisymm (pow_nonneg (hf i) _))
    cases n <;> simp [hz]
  have hp (i : ι) :
      (n+1:ℝ)*S^n*A*(f i^n*g i) ≤
      (n:ℝ)*S^(n+1)*f i^(n+1) + A^(n+1)*g i^(n+1) := by
    have hw := power_step n (S*f i) (A*g i) (mul_nonneg hs (hf i)) (mul_nonneg ha (hg i))
    simp only [mul_pow] at hw
    convert hw using 1 <;> ring
  have hsum := sum_le_sum (s := univ) (fun i _ => hp i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hsum
  change (n+1:ℝ)*S^n*A*S ≤ (n:ℝ)*S^(n+1)*A + A^(n+1)*(∑ i, g i^(n+1)) at hsum
  change S^(n+1) ≤ A^n * (∑ i, g i^(n+1))
  apply le_of_mul_le_mul_left _ ha'
  rw [pow_succ S n,pow_succ A n] at hsum
  rw [pow_succ S n]
  linarith only [hsum]

theorem young : (∀ (G : Type) [Group G] [Fintype G] (m : ℕ) (a K b : G → ℝ),
  1 ≤ m →
  (∀ x : G, 0 ≤ a x) → (∀ z : G, 0 ≤ K z) → (∀ y : G, 0 ≤ b y) →
  ((Finset.univ : Finset G).sum (fun x =>
    (Finset.univ : Finset G).sum (fun y =>
      a x ^ (2 * m - 1) * K (x⁻¹ * y) * b y ^ (2 * m - 1)))) ^ (2 * m) ≤
    ((Finset.univ : Finset G).sum (fun x => a x ^ (2 * m))) ^ (2 * m - 1) *
    ((Finset.univ : Finset G).sum (fun z => K z ^ m)) ^ 2 *
    ((Finset.univ : Finset G).sum (fun y => b y ^ (2 * m))) ^ (2 * m - 1)) := by
  intro G _ _ m a K b hm ha hK hb
  let f := fun p : G × G => (a p.1 * b p.2)^2
  let g := fun p : G × G => a p.1 * b p.2 * K (p.1⁻¹ * p.2)
  let l := fun p : G × G => a p.1 ^ m * Real.sqrt (K (p.1⁻¹ * p.2)^m)
  let r := fun p : G × G => b p.2 ^ m * Real.sqrt (K (p.1⁻¹ * p.2)^m)
  have hf : ∀ p, 0 ≤ f p := fun p => sq_nonneg _
  have hg : ∀ p, 0 ≤ g p :=
    fun p => mul_nonneg (mul_nonneg (ha _) (hb _)) (hK _)
  have hfg : (∑ p, f p ^ (m-1) * g p) =
      ∑ x, ∑ y, a x ^ (2*m-1) * K (x⁻¹ * y) * b y ^ (2*m-1) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    dsimp only [f,g]
    rw [← pow_mul, mul_pow, show 2*m-1 = 2*(m-1)+1 by omega, pow_succ, pow_succ (b y)]
    ring
  have hff : (∑ p, f p ^ m) = (∑ x, a x ^ (2*m)) * ∑ y, b y ^ (2*m) := by
    rw [Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    dsimp only [f]
    rw [← pow_mul, mul_pow]
  have hl : (∑ p, l p ^ 2) = (∑ x, a x ^ (2*m)) * ∑ z, K z ^ m := by
    rw [Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp (Equiv.mulLeft x⁻¹) (fun z => K z ^ m), mul_sum]
    refine sum_congr rfl fun y _ => ?_
    change (a x ^ m * Real.sqrt (K (x⁻¹ * y)^m)) ^ 2 = a x ^ (2*m) * K (x⁻¹ * y) ^ m
    rw [mul_pow, Real.sq_sqrt (pow_nonneg (hK _) _), ← pow_mul, Nat.mul_comm m]
  have hr : (∑ p, r p ^ 2) = (∑ y, b y ^ (2*m)) * ∑ z, K z ^ m := by
    rw [Fintype.sum_prod_type, sum_comm, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [← ((Equiv.inv G).trans (Equiv.mulRight y)).sum_comp (fun z => K z ^ m), mul_sum]
    refine sum_congr rfl fun x _ => ?_
    change (b y ^ m * Real.sqrt (K (x⁻¹ * y)^m)) ^ 2 = b y ^ (2*m) * K (x⁻¹ * y) ^ m
    rw [mul_pow, Real.sq_sqrt (pow_nonneg (hK _) _), ← pow_mul, Nat.mul_comm m]
  have hlr : (∑ p, l p * r p) = ∑ p, g p ^ m := by
    refine sum_congr rfl fun p _ => ?_
    unfold l r g
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (pow_nonneg (hK _) _), mul_pow, mul_pow]
  have h1 := power_holder (m-1) f g hf hg
  rw [Nat.sub_add_cancel hm,hfg,hff] at h1
  have h2 := sum_mul_sq_le_sq_mul_sq univ l r
  rw [hlr,hl,hr] at h2
  rw [← hfg]
  conv_lhs => rw [Nat.mul_comm 2 m, pow_mul]
  rw [← hfg] at h1
  have hfg0 : 0 ≤ (∑ p, f p ^ (m-1) * g p) ^ m :=
    pow_nonneg (sum_nonneg fun p _ => mul_nonneg (pow_nonneg (hf p) _) (hg p)) _
  refine (pow_le_pow_left₀ hfg0 h1 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq ?_
  rw [show 2*m-1 = (m-1)*2+1 by omega, pow_succ (∑ x, a x ^ (2*m)),
    pow_succ (∑ y, b y ^ (2*m)), ← pow_mul, mul_pow]
  ring

end WY
end

theorem Conjectures.TwinPrimes.F3T4WeilDualDivisorEnergyAndGeneralGroupYoung : ((∀ (Theta Beta : Type) [DecidableEq Theta] [Fintype Beta] [DecidableEq Beta]
   (T : Finset Theta) (d : Theta → Beta → ℂ) (U : Theta → Theta → Beta → Beta → ℂ),
  (∀ theta ∈ T, ∀ i j : Beta, U theta theta i j = if i = j then 1 else 0) →
  T.sum (fun theta => T.sum (fun theta' =>
    (Finset.univ : Finset Beta).sum (fun i =>
      (Finset.univ : Finset Beta).sum (fun j =>
        ‖d theta i‖ ^ 2 * ‖d theta' j‖ ^ 2 * ‖U theta theta' i j‖ ^ 2)))) =
    T.sum (fun theta => (Finset.univ : Finset Beta).sum (fun i => ‖d theta i‖ ^ 4)) +
    T.sum (fun theta => (T.erase theta).sum (fun theta' =>
      (Finset.univ : Finset Beta).sum (fun i =>
        (Finset.univ : Finset Beta).sum (fun j =>
          ‖d theta i‖ ^ 2 * ‖d theta' j‖ ^ 2 * ‖U theta theta' i j‖ ^ 2))))) ∧
(∀ (q : ℝ) (h s : ℕ) (S : ℕ → ℂ) (tau : ℂ),
  0 < q → 1 ≤ s → ‖tau‖ ^ 2 = q ^ (h + s - 1) →
  (∀ j : ℕ, j ≤ h + s - 1 →
    S (h + s - 1 - j) = tau * (((q : ℂ) ^ j)⁻¹) * star (S j)) →
  ‖S h‖ ^ 2 * q ^ (s - 1) = q ^ h * ‖S (s - 1)‖ ^ 2) ∧
(∀ (m a : ℕ), 1 ≤ m →
  (Nat.choose (a + m - 1) (m - 1)) ^ 2 ≤ Nat.choose (a + m ^ 2 - 1) (m ^ 2 - 1)) ∧
(∀ (G : Type) [Group G] [Fintype G] (m : ℕ) (a K b : G → ℝ),
  1 ≤ m →
  (∀ x : G, 0 ≤ a x) → (∀ z : G, 0 ≤ K z) → (∀ y : G, 0 ≤ b y) →
  ((Finset.univ : Finset G).sum (fun x =>
    (Finset.univ : Finset G).sum (fun y =>
      a x ^ (2 * m - 1) * K (x⁻¹ * y) * b y ^ (2 * m - 1)))) ^ (2 * m) ≤
    ((Finset.univ : Finset G).sum (fun x => a x ^ (2 * m))) ^ (2 * m - 1) *
    ((Finset.univ : Finset G).sum (fun z => K z ^ m)) ^ 2 *
    ((Finset.univ : Finset G).sum (fun y => b y ^ (2 * m))) ^ (2 * m - 1)) ∧
(∀ (h K : ℝ), 0 < h →
  ((9 : ℝ) / 14 < 2 / 3 ∧ (2 : ℝ) / 3 < 27 / 40 ∧ (27 : ℝ) / 40 < 24 / 35) ∧
  ((1 : ℝ) / 5 < 9 / 43 ∧ (9 : ℝ) / 43 < 3 / 14 ∧ (3 : ℝ) / 14 < 20 / 93) ∧
  (max (-(5 / 12) * h + (13 / 12) * (2 * K - h))
       (-(13 / 24) * h + (35 / 24) * (2 * K - h)) < 0 ↔ K < (24 / 35) * h) ∧
  (K = (20 / 31) * h →
    2 * (K / 6) = (20 / 93) * h ∧
    (20 / 93) * h < (1 / 3) * h ∧
    2 * ((13 / 30) * h - (16 / 15) * (2 * K - h)) = (23 / 93) * h ∧
    2 * ((8 / 15) * h - (22 / 15) * (2 * K - h)) = (20 / 93) * h))) := by
  exact ⟨WY.diag,WY.dual,WY.choose,WY.young,WY.arith⟩
