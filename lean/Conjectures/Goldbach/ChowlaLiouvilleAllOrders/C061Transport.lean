import Mathlib
import Conjectures.Erdos.ProgressionsPort.G0055
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C051Sieve
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C056Vertical

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Sieve.Weyl
/-! # OAI's inverse Weyl inequality on a monomial -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 Polynomial
open scoped BigOperators

namespace Chowla.Sieve

theorem monomial_identity (N j : ℕ) (x : ℝ) :
    polynomialExponentialSum (C x * X^j) N =
      harmonicSum (fun _ => 1) N j x := by
  unfold polynomialExponentialSum harmonicSum
  symm
  refine sum_bij (fun n _ => (n:ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    rw [mem_range] at hn
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro a _ b _ he
    omega
  · intro n hn
    obtain ⟨hl,hh⟩ := mem_Ico.mp hn
    exact ⟨n.toNat, mem_range.mpr (by omega), Int.toNat_of_nonneg hl⟩
  · intro n _
    simp only [eval_mul, eval_C, eval_pow, eval_X, Int.cast_natCast,
      Complex.ofReal_one, one_mul, ePhase]

theorem monomial_bound {j D P : ℕ} (hj : 0 < j) (hd : 0 < D) (hp : 0 < P)
    (hw : weylBudget (j-1) (32*D) ≤ P) :
    MonomialBound j P D (weylBudget (j-1) (32*D)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  intro x hx
  rw [← monomial_identity] at hx
  obtain ⟨q, hq, hq', a, ha⟩ := polynomial_weyl_inverse k (C x * X^(k+1))
    (show 2 ≤ 32*D by omega) (natDegree_C_mul_X_pow_le _ _) (show 0 < 2*P by positivity)
      (hw.trans (show P ≤ 2*P by omega)) hx
  refine ⟨q, hq, hq', a, ?_⟩
  rw [coeff_C_mul_X_pow, ite_eq_left rfl, le_div_iff₀ (by positivity)] at ha
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (show P ≤ 2*P by omega)) _) (abs_nonneg _)).trans ha

end Chowla.Sieve
end
end

-- Chowla.Sieve.Recurrence
/-! # Polynomial recurrence on a dyadic band of primes

At each fixed degree the denominator bound and the loss in the
conclusion are polynomial in reciprocal density. The original input
tolerance survives even if it is much smaller than an inverse
polynomial. The only size condition on the prime scale is stated
explicitly. -/

noncomputable section
noncomputable section
open Filter Finset
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

variable {j P T U V : ℕ}

theorem Recurs.mono (h : Recurs j P T U) (hu : U ≤ V) :
    Recurs j P T V := by
  intro α η hη hv S hs hc hnear
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) hη
  obtain ⟨b, hb, hb', a, ha⟩ := h α η hη (he.trans hv) S hs hc hnear
  exact ⟨b, hb, hb'.trans hu, a, ha.trans (div_le_div_of_nonneg_right he (by positivity))⟩

/-- Main prime recurrence theorem in the single-degree form. -/
theorem prime_recurrence (j : ℕ) (hj : 0 < j) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ T : ℕ in atTop, ∀ P : ℕ, 2^(T^d) ≤ P →
      ∀ α η : ℝ, 0 ≤ η → (T:ℝ)^d*η ≤ 1 →
        ∀ S ⊆ primes P, (primes P).card ≤ T*S.card →
          (∀ p ∈ S, Near η (α*(p:ℝ)^j)) →
            ∃ b : ℕ, 0 < b ∧ b ≤ T^d ∧ Near ((T:ℝ)^d*η/(P:ℝ)^j) (b*α) := by
  simpa only [Recurs, Nat.cast_pow] using
    recurrence_of_monomial j hj (fun hd hp hw => monomial_bound hj hd hp hw)

/-- One exponent and one density cutoff suffice for every degree
between 1 and J. -/
theorem prime_recurrence_uniform (J : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ T : ℕ in atTop, ∀ P : ℕ, 2^(T^d) ≤ P →
      ∀ j : ℕ, 0 < j → j ≤ J → Recurs j P T (T^d) := by
  induction J with
  | zero => exact ⟨1, by decide, Eventually.of_forall fun _ _ _ _ h h' => by omega⟩
  | succ J ih =>
    obtain ⟨a, ha, hold⟩ := ih
    obtain ⟨b, _, hnew⟩ := recurrence_of_monomial (J+1) (Nat.succ_pos _)
      (fun hd hp hw => monomial_bound (Nat.succ_pos _) hd hp hw)
    refine ⟨max a b, ha.trans_le (le_max_left _ _), ?_⟩
    filter_upwards [eventually_gt_atTop 0, hold, hnew] with T ht h1 h2
    intro P hp j hj hj'
    rcases lt_or_eq_of_le hj' with he | rfl
    · have hu := Nat.pow_le_pow_right ht (le_max_left a b)
      exact (h1 P ((Nat.pow_le_pow_right (by decide) hu).trans hp)
        j hj (by omega)).mono hu
    · have hu := Nat.pow_le_pow_right ht (le_max_right a b)
      exact (h2 P ((Nat.pow_le_pow_right (by decide) hu).trans hp)).mono hu

/-- For one coefficient the implication fails on at most a 1/T fraction
of the band. -/
theorem Recurs.exceptional (h : Recurs j P T U) (α η : ℝ) (hη : 0 ≤ η)
    (hu : U*η ≤ 1) :
    ∃ E ⊆ primes P, T*E.card ≤ (primes P).card ∧
      ∀ p ∈ primes P, p ∉ E → Near η (α*(p:ℝ)^j) →
        ∃ b : ℕ, 0 < b ∧ b ≤ U ∧ Near (U*η/(P:ℝ)^j) (b*α) := by
  classical
  let S := (primes P).filter fun p : ℕ => Near η (α*(p:ℝ)^j)
  by_cases hc : (primes P).card ≤ T*S.card
  · refine ⟨∅, empty_subset _, by simp, fun _ _ _ _ => ?_⟩
    exact h α η hη hu S (filter_subset _ _) hc (fun _ hn => (mem_filter.mp hn).2)
  · exact ⟨S, filter_subset _ _, (lt_of_not_ge hc).le,
      fun _ hp he hh => False.elim (he (mem_filter.mpr ⟨hp,hh⟩))⟩

end Chowla.Sieve
end
end

-- Chowla.Sieve.Simultaneous
/-! # One exceptional set for a finite list of coefficients

The list may vary with all scales. The estimates are uniform in its
members and pay only the cardinality of the list. -/

noncomputable section
noncomputable section
open Filter Finset
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

variable {ι : Type*} {P T U J : ℕ}

theorem recurrence_list (I : Finset ι) (j : ι → ℕ) (α η : ι → ℝ)
    (hrec : ∀ i ∈ I, Recurs (j i) P T U)
    (hη : ∀ i ∈ I, 0 ≤ η i) (hu : ∀ i ∈ I, U * η i ≤ 1) :
    ∃ E ⊆ primes P, T*E.card ≤ I.card * (primes P).card ∧
      ∀ p ∈ primes P, p ∉ E → ∀ i ∈ I, Near (η i) (α i*(p:ℝ)^(j i)) →
        ∃ b : ℕ, 0 < b ∧ b ≤ U ∧ Near (U * η i / (P:ℝ)^(j i)) (b * α i) := by
  classical
  choose! E he hm hr using fun i hi =>
    (hrec i hi).exceptional (α i) (η i) (hη i hi) (hu i hi)
  refine ⟨I.biUnion E, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, hp'⟩ := mem_biUnion.mp hp
    exact he i hi hp'
  · calc
      _ ≤ T * ∑ i ∈ I, (E i).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i ∈ I, T * (E i).card := mul_sum _ _ _
      _ ≤ ∑ _i ∈ I, (primes P).card := sum_le_sum hm
      _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
  · intro p hp hbad i hi
    exact hr i hi p hp fun h => hbad (mem_biUnion.mpr ⟨i, hi, h⟩)

/-- Clearing the small scale H in each coefficient changes the final
tolerance to the corresponding power of the product PH. -/
theorem recurrence_dilated (I : Finset ι) (j : ι → ℕ) (α : ι → ℝ)
    (hrec : ∀ n : ℕ, 0 < n → n ≤ J → Recurs n P T U)
    (hj : ∀ i ∈ I, 0 < j i ∧ j i ≤ J)
    {Q H : ℝ} (hH : 1 ≤ H) (hQ : 0 ≤ Q) (hu : U*Q ≤ H) :
    ∃ E ⊆ primes P, T*E.card ≤ I.card * (primes P).card ∧
      ∀ p ∈ primes P, p ∉ E → ∀ i ∈ I, Near (Q/H^(j i)) (α i*(p:ℝ)^(j i)) →
        ∃ b : ℕ, 0 < b ∧ b ≤ U ∧ Near (U*Q/(P*H)^(j i)) (b * α i) := by
  have hH' : 0 < H := zero_lt_one.trans_le hH
  have hsmall (i) (hi : i ∈ I) : U * (Q/H^(j i)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one (by positivity)]
    exact hu.trans (le_self_pow₀ hH (hj i hi).1.ne')
  obtain ⟨E, hs, he, h⟩ := recurrence_list I j α (fun i => Q/H^(j i))
    (fun i hi => hrec _ (hj i hi).1 (hj i hi).2) (fun _ _ => by positivity) hsmall
  refine ⟨E, hs, he, fun p hp hp' i hi hn => ?_⟩
  obtain ⟨b,hb,hb',ht⟩ := h p hp hp' i hi hn
  refine ⟨b,hb,hb',?_⟩
  rw [mul_pow, mul_comm ((P:ℝ)^(j i)), ← div_div, mul_div_assoc]
  exact ht

end Chowla.Sieve
end
end

-- Chowla.Transport.Grid
/-! # Exact denominator arithmetic for affine pullback

A coordinate integral after multiplication by pʲ is already integral
if its small rational approximation can be cleared by a denominator
strictly less than p. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport

def Whole (x : ℝ) : Prop := ∃ z : ℤ, (z:ℝ) = x

def OnGrid {ι : Type*} (q : ℕ) (x : ι → ℝ) : Prop :=
  ∀ i, Whole ((q:ℝ) * x i)

namespace Whole

variable {x y : ℝ}

protected lemma zero : Whole 0 := ⟨0, Int.cast_zero⟩
lemma of_int (m : ℤ) : Whole (m:ℝ) := ⟨m, rfl⟩
lemma of_nat (m : ℕ) : Whole (m:ℝ) := ⟨m, by simp⟩

lemma add (hx : Whole x) (hy : Whole y) : Whole (x+y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a+b, by push_cast; rfl⟩

lemma sub (hx : Whole x) (hy : Whole y) : Whole (x-y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a-b, by push_cast; rfl⟩

lemma mul (hx : Whole x) (hy : Whole y) : Whole (x*y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a*b, by push_cast; rfl⟩

lemma pow (hx : Whole x) (k : ℕ) : Whole (x^k) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨a^k, by push_cast; rfl⟩

lemma sum {ι : Type*} {f : ι → ℝ} {S : Finset ι} (h : ∀ i ∈ S, Whole (f i)) :
    Whole (∑ i ∈ S, f i) := by
  classical
  choose! a ha using h
  exact ⟨∑ i ∈ S, a i, by rw [Int.cast_sum]; exact sum_congr rfl ha⟩

lemma eq_zero (hx : Whole x) (hs : |x| < 1) : x = 0 := by
  obtain ⟨a, rfl⟩ := hx
  have ha : |a| < 1 := by exact_mod_cast hs
  rw [abs_lt] at ha
  have : a = 0 := by omega
  simp [this]

lemma coprime {m n : ℕ} (hm : Whole (m*x)) (hn : Whole (n*x)) (hc : m.Coprime n) :
    Whole x := by
  obtain ⟨a, b, h⟩ := hc.isCoprime
  have he : (a:ℝ)*m + (b:ℝ)*n = 1 := by exact_mod_cast h
  have hs := ((of_int a).mul hm).add ((of_int b).mul hn)
  rwa [← mul_assoc, ← mul_assoc, ← add_mul, he, one_mul] at hs

/-- No denominators depending on the inverse theorem survive this step. -/
theorem remove_prime {p j b : ℕ} (hp : p.Prime) (hb : 0 < b) (hbp : b < p)
    (hx : Whole ((p:ℝ)^j * x)) (a : ℤ)
    (hs : |(p:ℝ)^j * (b*x-a)| < 1) : Whole x := by
  have hi : Whole ((p:ℝ)^j * (b*x-a)) := by
    rw [mul_sub, mul_left_comm _ (b:ℝ)]
    exact ((of_nat b).mul hx).sub (((of_nat p).pow j).mul (of_int a))
  have he := (mul_eq_zero.mp (hi.eq_zero hs)).resolve_left
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))
  have hb' : Whole (b*x) := ⟨a, (sub_eq_zero.mp he).symm⟩
  have hcop : p.Coprime b := hp.coprime_iff_not_dvd.mpr (fun hd => hbp.not_ge
    (Nat.le_of_dvd hb hd))
  apply coprime (m := p^j) _ hb' (hcop.pow_left j)
  rwa [Nat.cast_pow]

end Whole

end Chowla.Transport
end
end

-- Chowla.Transport.Scalar
/-! # Removing the prime from a single lifted coefficient

The order-zero coordinate is handled separately in the triangular step.
At positive order j the recurrence test is at precision Q/Hʲ. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Sieve Chowla.Law

def Detects (P U p j : ℕ) (Q H θ : ℝ) : Prop :=
  Near (Q/H^j) (θ * (p:ℝ)^j) →
    ∃ b : ℕ, 0 < b ∧ b ≤ U ∧ Near (U*Q/(P*H)^j) (b*θ)

variable {P U p J j : ℕ} {Q H x y : ℝ}

theorem Detects.whole (h : Detects P U p j Q H (x+y)) (hp : p ∈ primes P)
    (hj : 0 < j) (hj' : j ≤ J) (hH : 1 ≤ H)
    (hU : U < P) (hsize : ((2:ℝ)^J+1) * U * Q < H)
    (hx : |x * (p:ℝ)^j| * H^j ≤ Q) (hy : Whole ((p:ℝ)^j * y)) :
    Whole y := by
  obtain ⟨⟨hp₁,hp₂⟩,hp'⟩ := mem_primes.mp hp
  have hP : 0 < P := by omega
  have hH' := zero_lt_one.trans_le hH
  have hn : Near (Q/H^j) ((x+y) * (p:ℝ)^j) := by
    obtain ⟨z, hz⟩ := hy
    refine ⟨z, ?_⟩
    rw [hz, add_mul, mul_comm y, add_sub_cancel_right]
    exact (le_div_iff₀ (by positivity)).mpr hx
  obtain ⟨b, hb, hbU, a, ha⟩ := h hn
  apply Whole.remove_prime hp' hb (by omega : b < p) hy a
  have ha' := (le_div_iff₀ (by positivity : 0 < (P*H)^j)).mp ha
  have hs : (p:ℝ)^j * H^j ≤ 2^J * (P*H)^j := by
    calc
      _ ≤ (2*(P:ℝ))^j * H^j :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hp₂.le) _) (by positivity)
      _ = 2^j * (P*H)^j := by rw [mul_pow, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj') (by positivity)
  have ha'' : |(p:ℝ)^j * (b*(x+y)-a)| * H^j ≤ 2^J * (U*Q) := by
    rw [abs_mul, abs_pow, Nat.abs_cast, mul_comm ((p:ℝ)^j), mul_assoc]
    exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left ha' (by positivity))
  have hb' : |b * (x*(p:ℝ)^j)| * H^j ≤ U*Q := by
    rw [abs_mul, Nat.abs_cast, mul_assoc]
    exact mul_le_mul (Nat.cast_le.mpr hbU) hx (by positivity) (Nat.cast_nonneg _)
  have hz : |(p:ℝ)^j * (b*y-a)| * H^j ≤ ((2:ℝ)^J+1)*U*Q := by
    rw [show (p:ℝ)^j * (b*y-a) =
      (p:ℝ)^j * (b*(x+y)-a) - b*(x*(p:ℝ)^j) by ring]
    refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity : 0 ≤ H^j)).trans ?_
    rw [add_mul]
    exact (add_le_add ha'' hb').trans_eq (by ring)
  apply (mul_lt_mul_iff_left₀ (show 0 < H^j by positivity)).mp
  rw [one_mul]
  exact (hz.trans_lt hsize).trans_le (le_self_pow₀ hH hj.ne')

end Chowla.Transport
end
end

-- Chowla.Transport.Matrix
/-! # A graded triangular change of variable

A row of degree j has diagonal pʲ. Its coefficient in any column of
higher degree i is bounded by K pⁱ and has denominator dividing L.
Only the number J of degrees enters the exponent of the inverse bound. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport

variable {ι : Type*} [Fintype ι]

def Smooth (d : ι → ℕ) (H E : ℝ) (x : ι → ℝ) : Prop :=
  ∀ i, |x i| * H^(d i) ≤ E

def expanded (J D : ℕ) (K E : ℝ) : ℝ := E * (1 + D*K)^(J+1)

structure Triangle (d : ι → ℕ) (p L : ℕ) (K : ℝ)
    (f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) : Prop where
  row : ∀ i, ∃ c : ι → ℝ,
    (∀ k, d k ≤ d i → c k = 0) ∧
    (∀ k, Whole (L * c k)) ∧
    (∀ k, |c k| ≤ K * (p:ℝ)^(d k)) ∧
    (∀ x, f x i = (p:ℝ)^(d i) * x i + ∑ k, c k * x k)

variable {d : ι → ℕ} {p L J : ℕ} {K E H : ℝ}
  {f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} {x : ι → ℝ}

omit [Fintype ι] in
lemma Smooth.mono {M : ℝ} (h : Smooth d H E x) (hm : 0 ≤ M) (hm' : M ≤ H) :
    Smooth d M E x := fun i => (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hm hm' _) (abs_nonneg _)).trans (h i)

omit [Fintype ι] in
lemma Smooth.abs (h : Smooth d H E x) (hh : 1 ≤ H) (i : ι) : |x i| ≤ E :=
  (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hh)).trans (h i)

lemma expanded_nonneg (J D : ℕ) (hk : 0 ≤ K) (he : 0 ≤ E) : 0 ≤ expanded J D K E := by
  unfold expanded
  positivity

theorem Triangle.smooth (h : Triangle d p L K f) (hd : ∀ i, d i ≤ J)
    (hk : 0 ≤ K) (he : 0 ≤ E) (hh : 1 ≤ H) (hf : Smooth d H E (f x)) :
    Smooth d (p*H) (expanded J (Fintype.card ι) K E) x := by
  let B := 1 + (Fintype.card ι : ℝ) * K
  have hb : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hb' := zero_le_one.trans hb
  have hh' := zero_le_one.trans hh
  have descent (t : ℕ) : ∀ i, J+1 ≤ d i+t → |x i| * (p*H)^(d i) ≤ E * B^t := by
    induction t with
    | zero =>
      intro i hi
      have := hd i
      omega
    | succ t ih =>
      intro i hi
      obtain ⟨c, hz, _, hc, hout⟩ := h.row i
      have hterm (k : ι) : |c k * x k| * H^(d i) ≤ K * (E * B^t) := by
        rcases le_or_gt (d k) (d i) with hk' | hk'
        · rw [hz k hk', zero_mul, abs_zero, zero_mul]
          positivity
        · rw [abs_mul]
          calc
            _ ≤ K * (p:ℝ)^(d k) * |x k| * H^(d k) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hc k) (abs_nonneg _))
                (pow_le_pow_right₀ hh hk'.le) (by positivity) (by positivity)
            _ = K * (|x k| * (p*H)^(d k)) := by rw [mul_pow]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (ih k (by omega)) hk
      have hsum : |∑ k, c k * x k| * H^(d i) ≤
          (Fintype.card ι : ℝ) * (K * (E * B^t)) := by
        refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _)
          (show 0 ≤ H^(d i) by positivity)).trans ?_
        rw [sum_mul]
        exact (sum_le_sum fun k _ => hterm k).trans_eq
          (by rw [sum_const, card_univ, nsmul_eq_mul])
      have hdiag : |x i| * (p*H)^(d i) =
          |f x i - ∑ k, c k * x k| * H^(d i) := by
        rw [hout, add_sub_cancel_right, abs_mul, abs_pow, Nat.abs_cast, mul_pow]
        ring
      rw [hdiag]
      calc
        _ ≤ (|f x i| + |∑ k, c k * x k|) * H^(d i) :=
          mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)
        _ ≤ E * B^t + (Fintype.card ι:ℝ) * (K * (E * B^t)) := by
          rw [add_mul]
          exact add_le_add ((hf i).trans (le_mul_of_one_le_right he (one_le_pow₀ hb))) hsum
        _ = E * B^(t+1) := by rw [pow_succ]; unfold B; ring
  exact fun i => descent (J+1) i (by omega)

theorem Triangle.injective (h : Triangle d p L K f) (hd : ∀ i, d i ≤ J)
    (hp : 0 < p) (hk : 0 ≤ K) : Function.Injective f := by
  intro u v he
  have hz : Smooth d 1 0 (f (u-v)) := by
    rw [map_sub, he, sub_self]
    intro i
    simp
  have hx := h.smooth hd hk le_rfl le_rfl hz
  have hp' : (1:ℝ) ≤ p*1 := by simpa using (show (1:ℝ) ≤ p by exact_mod_cast hp)
  apply sub_eq_zero.mp
  ext i
  have hi := hx.abs hp' i
  simpa [expanded] using hi

theorem Triangle.surjective (h : Triangle d p L K f) (hd : ∀ i, d i ≤ J)
    (hp : 0 < p) (hk : 0 ≤ K) : Function.Surjective f :=
  LinearMap.injective_iff_surjective.mp (h.injective hd hp hk)

end Chowla.Transport
end
end

-- Chowla.Transport.Vector
/-! # Exact triangular transport on a real vector quotient

The affine pullback is inverted first. The error is automatically
small at the global scale. The provisional rational part has only
powers of p obstructing the desired denominator bound. Removing these
one degree at a time keeps the two transported factors exact. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Sieve Chowla.Law

variable {ι : Type*} [Fintype ι] {d : ι → ℕ} {p L q D J P U : ℕ}
  {K Q H E : ℝ} {f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} {x y v : ι → ℝ}

def Tests (d : ι → ℕ) (P U p M : ℕ) (Q H : ℝ) (v : ι → ℝ) : Prop :=
  ∀ i, 0 < d i → ∀ m : ℕ, 0 < m → m ≤ M → Detects P U p (d i) Q H (m * v i)

omit [Fintype ι] in
lemma Tests.whole (h : Tests d P U p D Q H (x+y)) (hp : p ∈ primes P)
    (hd : ∀ i, d i ≤ J) (hH : 1 ≤ H) (hu : U < P)
    (hs : ((2:ℝ)^J+1) * U * Q < H) (hx : Smooth d (p*H) E x)
    (hq : D*E ≤ Q)
    (i : ι) (m : ℕ) (hm : 0 < m) (hm' : m ≤ D)
    (hy : Whole ((p:ℝ)^(d i) * (m*y i))) : Whole (m*y i) := by
  by_cases hi : d i = 0
  · simpa only [hi, pow_zero, one_mul] using hy
  have hdet := h i (Nat.pos_of_ne_zero hi) m hm hm'
  rw [Pi.add_apply, mul_add] at hdet
  apply hdet.whole hp (Nat.pos_of_ne_zero hi) (hd i) hH hu hs _ hy
  rw [abs_mul, abs_mul, Nat.abs_cast, abs_pow, Nat.abs_cast]
  have he' := (mul_le_mul (Nat.cast_le.mpr hm') (hx i) (by positivity) (Nat.cast_nonneg _)).trans hq
  rw [mul_pow] at he'
  exact le_of_eq_of_le (by ring) he'

theorem Triangle.grid (h : Triangle d p L K f) (hd : ∀ i, d i ≤ J)
    (hL : 0 < L) (hq : 0 < q) (hq' : q ≤ D) (hp : p ∈ primes P)
    (hH : 1 ≤ H) (hu : U < P) (hs : ((2:ℝ)^J+1) * U * Q < H)
    (hx : Smooth d (p*H) E x) (hQ : (↑(D*L^(J+1):ℕ):ℝ)*E ≤ Q)
    (hy : OnGrid q (f y))
    (hdet : Tests d P U p (D*L^(J+1)) Q H (x+y)) :
    OnGrid (q*L^(J+1)) y := by
  have down (t : ℕ) (ht : t ≤ J+1) : ∀ i, J+1 ≤ d i+t →
      Whole ((↑(q*L^t:ℕ):ℝ) * y i) := by
    induction t with
    | zero =>
      intro i hi
      have := hd i
      omega
    | succ t ih =>
      intro i hi
      have ht' : t ≤ J+1 := by omega
      have ih' := ih ht'
      obtain ⟨c,hz,hc,_,hout⟩ := h.row i
      have hsum : Whole ((↑(q*L^(t+1):ℕ):ℝ) * (∑ k, c k * y k)) := by
        rw [mul_sum]
        apply Whole.sum
        intro k _
        rcases le_or_gt (d k) (d i) with hk | hk
        · rw [hz k hk, zero_mul, mul_zero]
          exact Whole.zero
        · have hk' := (hc k).mul (ih' k (by omega))
          rw [show (↑(q*L^(t+1):ℕ):ℝ)*(c k*y k) =
            (L*c k)*((↑(q*L^t:ℕ):ℝ)*y k) by push_cast; rw [pow_succ]; ring]
          exact hk'
      have hf : Whole ((↑(q*L^(t+1):ℕ):ℝ) * f y i) := by
        rw [Nat.cast_mul, mul_comm (q:ℝ), mul_assoc]
        exact (Whole.of_nat _).mul (hy i)
      have hm : q*L^(t+1) ≤ D*L^(J+1) :=
        Nat.mul_le_mul hq' (Nat.pow_le_pow_right hL ht)
      apply hdet.whole hp hd hH hu hs hx hQ i _ (by positivity) hm
      have hz' := hf.sub hsum
      rw [hout, mul_add, add_sub_cancel_right, mul_left_comm] at hz'
      exact hz'
  exact fun i => down (J+1) le_rfl i (by omega)

/-- The global decomposition has the prescribed local components
exactly, with denominator growth independent of p. -/
theorem Triangle.pullback (h : Triangle d p L K f) (hd : ∀ i, d i ≤ J)
    (hL : 0 < L) (hk : 0 ≤ K) (he : 0 ≤ E)
    (hq : 0 < q) (hq' : q ≤ D) (hp : p ∈ primes P)
    (hH : 1 ≤ H) (hu : U < P) (hs : ((2:ℝ)^J+1) * U * Q < H)
    (hQ : (↑(D*L^(J+1):ℕ):ℝ)*expanded J (Fintype.card ι) K E ≤ Q)
    (hdet : Tests d P U p (D*L^(J+1)) Q H v)
    (hxy : f v = x+y) (hx : Smooth d H E x) (hy : OnGrid q y) :
    ∃ r : ι → ℝ, OnGrid (q*L^(J+1)) r ∧
      Smooth d (P*H) (expanded J (Fintype.card ι) K E) (v-r) ∧
      f (v-r) = x ∧ f r = y := by
  obtain ⟨r,hr⟩ := h.surjective hd (mem_primes.mp hp).2.pos hk y
  have hv : f (v-r) = x := by rw [map_sub, hxy, hr, add_sub_cancel_right]
  have ha := h.smooth hd hk he hH (x := v-r) (hv.symm ▸ hx)
  have hH' := zero_le_one.trans hH
  refine ⟨r, ?_, ha.mono (by positivity) (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (mem_primes.mp hp).1.1) hH'), hv, hr⟩
  exact h.grid hd hL hq hq' hp hH hu hs ha hQ (hr.symm ▸ hy) (by rw [sub_add_cancel]; exact hdet)

end Chowla.Transport
end
end

-- Chowla.Transport.Choices
/-! # Finite lists of nearby rational vectors

The rational vectors have no bound on their numerators. Center each
coordinate at the nearest integer multiple of the prescribed global
coefficient before counting possibilities. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport

def width (Q : ℕ) (E : ℝ) : ℕ := ⌈(Q:ℝ)*E + 1⌉₊
def choicesCost (D Q : ℕ) (E : ℝ) : ℕ := Q * (2*width Q E + 1)^D

variable {ι : Type*} [Fintype ι] {q Q : ℕ} {E : ℝ} {v x : ι → ℝ}

def options (Q q : ℕ) (E a : ℝ) : Finset ℝ :=
  let r := (width Q E : ℤ)
  let m := round ((q:ℝ)*a)
  (Icc (-r) r).image fun i : ℤ => ((↑(m+i) : ℝ) / (q:ℝ))

private theorem card_options (Q q : ℕ) (E a : ℝ) :
    (options Q q E a).card ≤ 2 * width Q E + 1 := by
  refine card_image_le.trans ?_
  rw [Int.card_Icc]
  omega

private theorem mem_options {a b : ℝ} (hq : 0 < q) (hQ : q ≤ Q)
    (hb : Whole (q*b)) (he : |a-b| ≤ E) : b ∈ options Q q E a := by
  obtain ⟨z, hz⟩ := hb
  let m := round ((q:ℝ)*a)
  have ha : |(q:ℝ)*a - (m:ℝ)| ≤ 1/2 := abs_sub_round _
  have he' : |(q:ℝ)*a - (z:ℝ)| ≤ Q*E := by
    rw [hz, ← mul_sub, abs_mul, Nat.abs_cast]
    exact mul_le_mul (Nat.cast_le.mpr hQ) he (abs_nonneg _) (Nat.cast_nonneg _)
  have hdiff : |(↑(z-m) : ℝ)| ≤ (width Q E : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [Int.cast_sub, abs_le]
    rw [abs_le] at ha he'
    constructor <;> linarith
  have hi : |z-m| ≤ (width Q E : ℤ) := by exact_mod_cast hdiff
  refine mem_image.mpr ⟨z-m, mem_Icc.mpr (abs_le.mp hi), ?_⟩
  change (↑(m+(z-m)) : ℝ) / q = b
  rw [add_sub_cancel, hz, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hq.ne')]

def choices (Q : ℕ) (E : ℝ) (v : ι → ℝ) : Finset (ι → ℝ) := by
  classical
  exact (Icc 1 Q).biUnion (fun q => Fintype.piFinset fun i => options Q q E (v i))

theorem card_choices (Q : ℕ) (E : ℝ) (v : ι → ℝ) :
    (choices Q E v).card ≤ choicesCost (Fintype.card ι) Q E := by
  classical
  unfold choices
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _q ∈ Icc 1 Q, (2 * width Q E + 1)^Fintype.card ι := by
      refine sum_le_sum fun q _ => ?_
      rw [Fintype.card_piFinset]
      simpa only [prod_const, card_univ] using
        (prod_le_prod (s := univ) fun i _ => card_options Q q E (v i))
    _ = _ := by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; rfl

theorem mem_choices (hq : 0 < q) (hQ : q ≤ Q)
    (hx : OnGrid q x) (he : ∀ i, |v i-x i| ≤ E) : x ∈ choices Q E v := by
  classical
  unfold choices
  exact mem_biUnion.mpr ⟨q, mem_Icc.mpr ⟨hq,hQ⟩,
    Fintype.mem_piFinset.mpr fun i => mem_options hq hQ (hx i) (he i)⟩

end Chowla.Transport
end
end

-- Chowla.Transport.Exceptions
/-! # Uniform prime tests at all positive degrees and multipliers -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Sieve Chowla.Law

variable {ι : Type*} [Fintype ι] {d : ι → ℕ} {P T U J M : ℕ} {Q H : ℝ}

theorem tests_outside (v : ι → ℝ) (hd : ∀ i, d i ≤ J)
    (hrec : ∀ j : ℕ, 0 < j → j ≤ J → Recurs j P T U)
    (hH : 1 ≤ H) (hQ : 0 ≤ Q) (hu : U*Q ≤ H) :
    ∃ E ⊆ primes P, T*E.card ≤ Fintype.card ι * M * (primes P).card ∧
      ∀ p ∈ primes P, p ∉ E → Tests d P U p M Q H v := by
  let I := (univ.filter fun i => 0 < d i) ×ˢ Icc 1 M
  let j (x : ι × ℕ) := d x.1
  let α (x : ι × ℕ) := x.2 * v x.1
  have hj (x) (hx : x ∈ I) : 0 < j x ∧ j x ≤ J :=
    ⟨(mem_filter.mp (mem_product.mp hx).1).2, hd x.1⟩
  obtain ⟨E, hE, hc, h⟩ := recurrence_dilated I j α hrec hj hH hQ hu
  refine ⟨E, hE, hc.trans (Nat.mul_le_mul_right _ ?_), ?_⟩
  · unfold I
    rw [card_product, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.mul_le_mul_right _ (card_le_univ _)
  intro p hp he i hi m hm hm'
  exact h p hp he (i,m) (mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,hi⟩, mem_Icc.mpr ⟨hm,hm'⟩⟩)

end Chowla.Transport
end
end

-- Chowla.Transport.Factor
/-! # Finite transport down a subgroup chain

A pair of left and right factors (A,R) leaves A⁻¹gR⁻¹ as its
remainder. Factoring the remainder by (B,C) gives the pair
(AB,CR). Each stage fixes its list before seeing the prime, residue
or local factors. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Law

variable {G : Type*} [Group G]

abbrev Action (G : Type*) [Group G] := ∀ p : ℕ, Fin p → G →* G
abbrev Bound (G : Type*) := G → G → Prop

def comp (z w : G × G) : G × G := (z.1 * w.1, w.2 * z.2)
def rem (g : G) (z : G × G) : G := z.1⁻¹ * g * z.2⁻¹

def residual (l : G →* G) (z : G × G) (a r : G) : G × G :=
  ((l z.1)⁻¹ * a, r * (l z.2)⁻¹)

/-- Intermediate form. The row condition and the global remainder
must both land in the next subgroup, with updated local bounds. -/
def Step (L : Action G) (B U V : Subgroup G) (loc loc' out : Bound G)
    (P T c m : ℕ) : Prop :=
  ∀ g ∈ U, ∃ E ⊆ primes P, T*E.card ≤ c*(primes P).card ∧
    ∃ S : Finset (G × G), S.card ≤ m ∧
      (∀ z ∈ S, out z.1 z.2 ∧ rem g z ∈ V) ∧
      ∀ p ∈ primes P, p ∉ E → ∀ b : Fin p, ∀ a ∈ U, ∀ r ∈ U, loc a r →
        rem (L p b g) (a,r) ∈ B → ∃ z ∈ S,
          let t := residual (L p b) z a r
          t.1 ∈ V ∧ t.2 ∈ V ∧ loc' t.1 t.2

/-- The global pair is selected from a fixed list. Only its position
in the list is allowed to depend on the local factorization. -/
def Factor (L : Action G) (B U : Subgroup G) (loc out : Bound G)
    (P T c m : ℕ) : Prop :=
  ∀ g ∈ U, ∃ E ⊆ primes P, T*E.card ≤ c*(primes P).card ∧
    ∃ S : Finset (G × G), S.card ≤ m ∧
      (∀ z ∈ S, out z.1 z.2 ∧ rem g z ∈ B) ∧
      ∀ p ∈ primes P, p ∉ E → ∀ b : Fin p, ∀ a ∈ U, ∀ r ∈ U, loc a r →
        rem (L p b g) (a,r) ∈ B → ∃ z ∈ S,
          a⁻¹ * L p b z.1 ∈ B ∧ r * (L p b z.2)⁻¹ ∈ B

variable {L : Action G} {B U V : Subgroup G} {loc loc' out out' finalBound : Bound G}
  {P T c c' m m' : ℕ}

theorem rem_comp (g : G) (z w : G × G) : rem g (comp z w) = rem (rem g z) w := by
  simp only [rem, comp, mul_inv_rev]
  group

theorem rem_residual (l : G →* G) (g : G) (z : G × G) (a r : G) :
    rem (l (rem g z)) (residual l z a r) = rem (l g) (a,r) := by
  simp only [rem, residual, map_mul, map_inv]
  group

theorem Factor.terminal (L : Action G) (B : Subgroup G) (loc : Bound G)
    (P T : ℕ) (h : out 1 1) : Factor L B B loc out P T 0 1 := by
  refine fun g hg => ⟨∅, empty_subset _, by simp, {(1,1)}, by simp, ?_, ?_⟩
  · simp [h, rem, hg]
  · intro p hp he b a ha r hr _ _
    exact ⟨(1,1), mem_singleton_self _, by simp [B.inv_mem ha], by simp [hr]⟩

theorem Step.compose (h : Step L B U V loc loc' out P T c m)
    (h' : Factor L B V loc' out' P T c' m')
    (hcomp : ∀ A R A' R' : G, out A R → out' A' R' → finalBound (A*A') (R'*R)) :
    Factor L B U loc finalBound P T (c+m*c') (m*m') := by
  classical
  intro g hg
  obtain ⟨E,hE,he,S,hs,hglobal,hlocal⟩ := h g hg
  choose! F hf hfc W hw hglob hloc using fun z hz => h' (rem g z) (hglobal z hz).2
  let E' := E ∪ S.biUnion F
  let S' := S.biUnion (fun z => (W z).image (comp z))
  refine ⟨E', ?_, ?_, S', ?_, ?_, ?_⟩
  · intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact hE hp
    obtain ⟨z,hz,hp⟩ := mem_biUnion.mp hp
    exact hf z hz hp
  · calc
      _ ≤ T * (E.card + ∑ z ∈ S, (F z).card) := Nat.mul_le_mul_left _
        ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
      _ = T * E.card + ∑ z ∈ S, T*(F z).card := by rw [mul_add, mul_sum]
      _ ≤ c * (primes P).card + ∑ _z ∈ S, c' * (primes P).card :=
        (add_le_add) he (sum_le_sum hfc)
      _ = (c+S.card*c') * (primes P).card := by
        rw [sum_const, smul_eq_mul]
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _)
  · refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _z ∈ S, m' := sum_le_sum fun z hz => card_image_le.trans (hw z hz)
      _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hs
  · intro w hw
    obtain ⟨z,hz,hw⟩ := mem_biUnion.mp hw
    obtain ⟨z',hz',rfl⟩ := mem_image.mp hw
    rw [rem_comp]
    exact ⟨hcomp _ _ _ _ (hglobal z hz).1 (hglob z hz z' hz').1, (hglob z hz z' hz').2⟩
  intro p hp hgood b a ha r hr hl hrem
  have he' : p ∉ E := fun he => hgood (mem_union_left _ he)
  obtain ⟨z,hz,ha',hr',ht⟩ := hlocal p hp he' b a ha r hr hl hrem
  have hf' : p ∉ F z := fun he => hgood (mem_union_right _ (mem_biUnion.mpr ⟨z,hz,he⟩))
  obtain ⟨w,hw,hw₁,hw₂⟩ := hloc z hz p hp hf' b _ ha' _ hr' ht
    (by rw [rem_residual]; exact hrem)
  refine ⟨comp z w, mem_biUnion.mpr ⟨z,hz,mem_image_of_mem _ hw⟩, ?_, ?_⟩
  · simpa only [comp, residual, map_mul, mul_inv_rev, inv_inv, mul_assoc] using hw₁
  · simpa only [comp, residual, map_mul, mul_inv_rev, inv_inv, mul_assoc] using hw₂

end Chowla.Transport
end
end

-- Chowla.Transport.Layer
/-! # Coordinates of a single abelian quotient

The rational section need only split the linear coordinate map.
It is never required to be a group homomorphism. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Law Chowla.Sieve

variable {G ι : Type*} [Group G]

/-- A quotient chart on a pair of subgroups of the trajectory group. -/
structure Layer (U V : Subgroup G) (ι : Type*) where
  proj : G → ι → ℝ
  lift : (ι → ℝ) → G
  mul : ∀ g ∈ U, ∀ h ∈ U, proj (g*h) = proj g + proj h
  kernel : ∀ g ∈ U, proj g = 0 ↔ g ∈ V
  mem : ∀ x, lift x ∈ U
  split : ∀ x, proj (lift x) = x

variable {B U V : Subgroup G} {L : Action G} {p : ℕ}

namespace Layer

variable (A : Layer U V ι)

lemma one : A.proj 1 = 0 := (A.kernel 1 U.one_mem).mpr V.one_mem

lemma inv {g : G} (hg : g ∈ U) : A.proj g⁻¹ = -A.proj g := by
  apply eq_neg_of_add_eq_zero_left
  rw [← A.mul _ (U.inv_mem hg) _ hg, inv_mul_cancel, A.one]

lemma rem_mem {a g r : G} (ha : a ∈ U) (hg : g ∈ U) (hr : r ∈ U) :
    rem g (a,r) ∈ U :=
  U.mul_mem (U.mul_mem (U.inv_mem ha) hg) (U.inv_mem hr)

lemma proj_rem {a g r : G} (ha : a ∈ U) (hg : g ∈ U) (hr : r ∈ U) :
    A.proj (rem g (a,r)) = -A.proj a + A.proj g + -A.proj r := by
  rw [show rem g (a,r) = a⁻¹ * g * r⁻¹ from rfl, A.mul _ (U.mul_mem (U.inv_mem ha) hg)
    _ (U.inv_mem hr), A.mul _ (U.inv_mem ha) _ hg, A.inv ha, A.inv hr]

lemma rem_iff {a g r : G} (ha : a ∈ U) (hg : g ∈ U) (hr : r ∈ U) :
    rem g (a,r) ∈ V ↔ A.proj g = A.proj a + A.proj r := by
  rw [← A.kernel _ (rem_mem ha hg hr), A.proj_rem ha hg hr]
  constructor
  · intro h
    have h' := congrArg (fun x => A.proj a + x + A.proj r) h
    simpa only [add_zero] using (show A.proj g = A.proj a + 0 + A.proj r from
      Eq.trans (by abel) h')
  · intro h
    rw [h]
    abel

def candidates (g : G) (r : ι → ℝ) : G × G := (A.lift (A.proj g - r), A.lift r)

lemma candidate_mem {g : G} (hg : g ∈ U) (r : ι → ℝ) :
    rem g (A.candidates g r) ∈ V := by
  rw [candidates, A.rem_iff (A.mem _) hg (A.mem _), A.split, A.split, sub_add_cancel]

/-- The local residue lies in the next subgroup as soon as the two
new factors have precisely the prescribed projection. -/
lemma residue {l : G →* G} {f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
    (hU : ∀ g ∈ U, l g ∈ U) (hl : ∀ g ∈ U, A.proj (l g) = f (A.proj g))
    {x y : ι → ℝ} {a r : G}
    (ha : a ∈ U) (hr : r ∈ U) (hx : f x = A.proj a) (hy : f y = A.proj r) :
    (l (A.lift x))⁻¹ * a ∈ V ∧ r * (l (A.lift y))⁻¹ ∈ V := by
  have hsx := hU _ (A.mem x)
  have hsy := hU _ (A.mem y)
  constructor
  · rw [← A.kernel _ (U.mul_mem (U.inv_mem hsx) ha), A.mul _ (U.inv_mem hsx) _ ha,
      A.inv hsx, hl _ (A.mem x), A.split, hx, neg_add_cancel]
  · rw [← A.kernel _ (U.mul_mem hr (U.inv_mem hsy)), A.mul _ hr _ (U.inv_mem hsy),
      A.inv hsy, hl _ (A.mem y), A.split, hy, add_neg_cancel]

end Layer

end Chowla.Transport
end
end

-- Chowla.Transport.Reduction
/-! # Transport through one graded quotient

The test budget, global denominator and list size are independent of
the prime, the residue and the local factors. All affine and section
bounds are local to this single quotient. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Law Chowla.Sieve

variable {G ι : Type*} [Group G] [Fintype ι]
  {L : Action G} {B U V : Subgroup G} {loc loc' out : Bound G}
  {P T W J D l : ℕ} {H E Q K : ℝ} {d : ι → ℕ}

theorem Layer.step (A : Layer U V ι) (hb : B ≤ V)
    (hd : ∀ i, d i ≤ J) (hl : 0 < l) (hk : 0 ≤ K) (he : 0 ≤ E)
    (hrec : ∀ j : ℕ, 0 < j → j ≤ J → Recurs j P T W)
    (hH : 1 ≤ H) (hQ : 0 ≤ Q) (hw : W < P) (hs : ((2:ℝ)^J+1)*W*Q < H)
    (hq : (↑(D*l^(J+1):ℕ):ℝ)*expanded J (Fintype.card ι) K E ≤ Q)
    (hU : ∀ p ∈ primes P, ∀ b : Fin p, ∀ g ∈ U, L p b g ∈ U)
    (hact : ∀ p ∈ primes P, ∀ b : Fin p, ∃ f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ),
      Triangle d p l K f ∧ ∀ g ∈ U, A.proj (L p b g) = f (A.proj g))
    (hproj : ∀ a ∈ U, ∀ r ∈ U, loc a r → Smooth d H E (A.proj a) ∧
      ∃ q : ℕ, 0 < q ∧ q ≤ D ∧ OnGrid q (A.proj r))
    (hlift : ∀ x y : ι → ℝ, Smooth d (P*H) (expanded J (Fintype.card ι) K E) x →
      ∀ q : ℕ, 0 < q → q ≤ D*l^(J+1) → OnGrid q y → out (A.lift x) (A.lift y))
    (hres : ∀ p ∈ primes P, ∀ b : Fin p, ∀ a r x y : G, loc a r → out x y →
      loc' ((L p b x)⁻¹ * a) (r * (L p b y)⁻¹)) :
    Step L B U V loc loc' out P T (Fintype.card ι * (D*l^(J+1)))
      (choicesCost (Fintype.card ι) (D*l^(J+1)) (expanded J (Fintype.card ι) K E)) := by
  classical
  intro g hg
  let M := D * l^(J+1)
  let E' := expanded J (Fintype.card ι) K E
  have hsmall : W*Q ≤ H := by
    have hwq := mul_nonneg (Nat.cast_nonneg (α := ℝ) W) hQ
    linarith only [hs, mul_nonneg (show 0 ≤ (2:ℝ)^J by positivity) hwq]
  obtain ⟨F, hF, hfc, htests⟩ := tests_outside (M := M) (A.proj g) hd hrec hH hQ hsmall
  let S := ((choices M E' (A.proj g)).image (A.candidates g)).filter fun z => out z.1 z.2
  refine ⟨F, hF, hfc, S, (card_filter_le _ _).trans (card_image_le.trans
    (card_choices M E' (A.proj g))), ?_, ?_⟩
  · intro z hz
    obtain ⟨hz,hout⟩ := mem_filter.mp hz
    obtain ⟨r,_,rfl⟩ := mem_image.mp hz
    exact ⟨hout, A.candidate_mem hg r⟩
  intro p hp hgood b a ha r hr hloc hrem
  obtain ⟨f, hf, hf'⟩ := hact p hp b
  have hxy : f (A.proj g) = A.proj a + A.proj r :=
    (hf' g hg).symm.trans ((A.rem_iff ha (hU p hp b g hg) hr).mp (hb hrem))
  obtain ⟨has, q, hpos, hqd, hgrid⟩ := hproj a ha r hr hloc
  obtain ⟨y, hy, hx, hfx, hfy⟩ := hf.pullback hd hl hk he hpos hqd hp hH hw hs hq
    (htests p hp hgood) hxy has hgrid
  have hpos' := Nat.mul_pos hpos (pow_pos hl (J+1))
  have hbound : q*l^(J+1) ≤ M := Nat.mul_le_mul_right _ hqd
  have hout := hlift _ _ hx _ hpos' hbound hy
  have hPH : (1:ℝ) ≤ P*H := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (show 1 ≤ P by omega)) hH
  have hmem : y ∈ choices M E' (A.proj g) := mem_choices hpos' hbound hy (hx.abs hPH)
  have hb' := A.residue (hU p hp b) hf' ha hr hfx hfy
  exact ⟨A.candidates g y, mem_filter.mpr ⟨mem_image_of_mem _ hmem, hout⟩,
    hb'.1, hb'.2, hres p hp b a r _ _ hloc hout⟩

end Chowla.Transport
end
end

-- Chowla.Transport.Affine
/-! # The induced affine action in one homogeneous quotient

The leading coefficient scales by pᵏ and all translated higher terms
already lie in the next subgroup. This eliminates the need to bound
off-diagonal maps between different quotient bases. -/

noncomputable section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped BigOperators

namespace Chowla.Transport

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {F : NilpotentLieFiltration L s}

def affineSub (p b : ℕ) (i : Unit) : MvPolynomial Unit ℚ :=
  MvPolynomial.C (b:ℚ) + MvPolynomial.C (p:ℚ) * MvPolynomial.X i

lemma affine_degree (p b : ℕ) (i : Unit) :
    affineSub p b i ∈ weightedSupportLE (fun _ : Unit => 1) 1 := by
  apply Submodule.add_mem
  · exact weightedSupportLE_C _ _ _
  · simpa only [zero_add] using weightedSupportLE_mul
      (weightedSupportLE_C (fun _ : Unit => 1) 0 (p:ℚ)) (weightedSupportLE_X _ i)

def progression (F : NilpotentLieFiltration L s) : Action (Orbit F) :=
  fun p b => F.polynomialOrbitSubstitute (affineSub p b) (affine_degree p b)

lemma progression_eval (p : ℕ) (b : Fin p) (g : Orbit F) (n : ℤ) :
    F.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => n) (progression F p b g) =
      F.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => b.val+p*n) g := by
  apply F.polynomialOrbitSubstitute_eval
  intro i
  simp [affineSub]

lemma progression_log (p : ℕ) (b : Fin p) (g : Orbit F) :
    (progression F p b g).log =
      weightedDilation (fun _ : Unit => 1) (p:ℚ)
        (translate (fun _ => (b.val:ℚ)) g.log) := by
  rw [progression, F.polynomialOrbitSubstitute_log]
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_zero
  intro x
  rw [map_sub, eval_substitute, eval_weightedDilation, eval_translate]
  simp [affineSub, add_comm]

theorem translated_lower (a : Unit →₀ ℕ) (b : ℚ) (g : Poly L)
    (W : Submodule ℚ L) (h : ∀ β, deg a < deg β → coefficients g β ∈ W) :
    coefficients (translate (fun _ => b) g - g) a ∈ W := by
  rw [coefficients_translate_sub]
  apply Submodule.sum_mem
  intro β _
  by_cases hz : (polynomialTranslate (fun _ : Unit => b) (MvPolynomial.monomial β 1)
      - MvPolynomial.monomial β 1).coeff a = 0
  · rw [hz, zero_smul]
    exact W.zero_mem
  apply W.smul_mem
  exact h _ ((polynomialTranslate_monomial_bounds (fun _ => b) (fun _ : Unit => 1)
    (fun _ => by decide) β).2 (MvPolynomial.mem_support_iff.mpr hz))

namespace Target
variable (A : Target F)

theorem progression_mem (t k p : ℕ) (b : Fin p) (g : Orbit F)
    (hg : g ∈ A.flag t k) : progression F p b g ∈ A.flag t k := by
  apply A.mem_flag.mpr
  intro a
  rw [progression_log, coefficients_weightedDilation]
  apply Submodule.smul_mem
  have h := translated_lower a b.val g.log (A.cut t k (deg a))
    (fun β hb => A.nested _ _ hb.le (A.mem_flag.mp hg β))
  rw [map_sub, Finsupp.sub_apply] at h
  simpa only [sub_add_cancel] using (A.cut t k (deg a)).add_mem h (A.mem_flag.mp hg a)

theorem homogeneous (t k p : ℕ) (b : Fin p) (g : Orbit F)
    (hg : g ∈ A.flag t (k+1)) :
    coefficients (progression F p b g).log (monoIndex k) -
      (p:ℚ)^k • coefficients g.log (monoIndex k) ∈ A.cut t k k := by
  have h := translated_lower (monoIndex k) b.val g.log (A.cut t k k)
    (fun β hb => A.higher (by simpa only [deg_monoIndex] using hb) t (A.mem_flag.mp hg β))
  rw [map_sub, Finsupp.sub_apply] at h
  rw [progression_log, coefficients_weightedDilation,
    show Finsupp.weight (fun _ : Unit => (1:ℕ)) (monoIndex k) = k from deg_monoIndex k,
    ← smul_sub]
  exact (A.cut t k k).smul_mem _ h

end Target
end Chowla.Transport
end
end

-- Chowla.Transport.RationalMatrix
/-! # Coefficient and denominator growth under rectangular rational matrices -/

noncomputable section
noncomputable section
open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Transport

variable {ι κ : Type*} {x : ι → ℝ} {y : κ → ℝ} {q d H : ℕ}

lemma grid_iff : x ∈ realDenominatorGrid q ↔ OnGrid q x := by
  constructor
  · rintro ⟨a, ha⟩ i
    exact ⟨a i, congrFun ha i⟩
  · intro h
    choose a ha using h
    exact ⟨a, funext ha⟩

lemma array_whole [Fintype ι] (a : ι → ℚ) (i : ι) :
    Whole ((arrayDenominator a : ℝ) * (a i : ℝ)) := by
  classical
  refine ⟨clearedArray a i, ?_⟩
  exact_mod_cast (clearedArray_cast a i)

def coordSmooth (d H : ℕ) (E : ℝ) := (d:ℝ)*H*E

def coordGrid (d H q : ℕ) := H^(d*d)*q

section
variable [Fintype ι] (m : ι → κ → ℚ)
    (hm : ∀ i j, RationalHeightLE (m i j) H)
    (hr : ∀ j, y j = ∑ i, x i * (m i j : ℝ))
    (hd : Fintype.card ι ≤ d)

include hm hr hd in
theorem matrix_smooth {k : ℕ} {N E : ℝ} (hN : 0 ≤ N) (hE : 0 ≤ E)
    (hx : Smooth (fun _ => k) N E x) :
    Smooth (fun _ => k) N (coordSmooth d H E) y := by
  intro j
  rw [hr]
  calc
    _ ≤ (∑ i, |x i * (m i j : ℝ)|) * N^k :=
      mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hN _)
    _ ≤ ∑ _ : ι, (H:ℝ) * E := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, mul_comm |x i|, mul_assoc]
      exact mul_le_mul (hm i j).abs_real_le (hx i)
        (mul_nonneg (abs_nonneg _) (pow_nonneg hN _)) (Nat.cast_nonneg _)
    _ = coordSmooth (Fintype.card ι) H E := by simp [coordSmooth, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (Nat.cast_nonneg _)) hE

include hm hr hd in
theorem matrix_grid [Fintype κ] (hd' : Fintype.card κ ≤ d) (hH : 1 ≤ H)
    (hq : 0 < q) (hx : OnGrid q x) :
    ∃ r, 0 < r ∧ r ≤ coordGrid d H q ∧ OnGrid r y := by
  let a : ι × κ → ℚ := fun ij => m ij.1 ij.2
  refine ⟨arrayDenominator a * q, Nat.mul_pos (arrayDenominator_pos _) hq, ?_, ?_⟩
  · apply Nat.mul_le_mul_right
    apply (arrayDenominator_le a (H := H) (fun ij => (hm ij.1 ij.2).2)).trans
    rw [Fintype.card_prod]
    exact Nat.pow_le_pow_right hH (Nat.mul_le_mul hd hd')
  · intro j
    rw [hr, Finset.mul_sum, Nat.cast_mul]
    apply Whole.sum
    intro i _
    convert (hx i).mul (array_whole a (i,j)) using 1
    dsimp only [a]
    ring

end
end Chowla.Transport
end
end

-- Chowla.Transport.Quotient
/-! # A homogeneous Lie quotient as an exact transport layer -/

noncomputable section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Sieve Chowla.Law

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s t k : ℕ}
  {F : NilpotentLieFiltration L s} {A : Target F}

structure QuotientChart (A : Target F) (t k : ℕ) (ι : Type*) where
  read : L →ₗ[ℚ] (ι → ℝ)
  write : (ι → ℝ) →ₗ[ℚ] L
  ker : ∀ x ∈ A.cut t (k+1) k, read x = 0 ↔ x ∈ A.cut t k k
  mem : ∀ x, write x ∈ A.cut t (k+1) k
  split : ∀ x, read (write x) = x

namespace QuotientChart

variable (C : QuotientChart A t k ι)

def project (g : Orbit F) : ι → ℝ := C.read (coefficients g.log (monoIndex k))

def embed (x : ι → ℝ) : Orbit F :=
  NilpotentLieFiltration.polynomialOrbitOfLog
    (monomial (R := ℚ) (monoIndex k) (C.write x))
    ((F.mem_adaptedSubmodule _ _).mp (F.monomial_mem_adaptedSubmodule _ _
      (by
        rw [show Finsupp.weight (fun _ : Unit => (1:ℕ)) (monoIndex k) = k from deg_monoIndex k]
        exact A.ambient _ _ _ (C.mem x))))

lemma log_embed (x : ι → ℝ) :
    (C.embed x).log = monomial (R := ℚ) (monoIndex k) (C.write x) := rfl

lemma embed_mem (x : ι → ℝ) : C.embed x ∈ A.flag t (k+1) := by
  change (C.embed x).log ∈ polySpace (A.cut t (k+1))
  rw [C.log_embed]
  exact mono_mem _ (by rw [deg_monoIndex]; exact C.mem _)

lemma split_orbit (x : ι → ℝ) : C.project (C.embed x) = x := by
  rw [project, C.log_embed, coefficients_monomial, Finsupp.single_eq_same, C.split]

lemma vanish {x : L} (hx : x ∈ A.cut t k k) : C.read x = 0 :=
  (C.ker x (A.down _ _ _ hx)).mpr hx

lemma mul {g h : Orbit F} (hs : 1 ≤ s) (hg : g ∈ A.flag t (k+1))
    (hh : h ∈ A.flag t (k+1)) :
    C.project (g*h) = C.project g + C.project h := by
  have hz := A.flag_bch hs hg hh (monoIndex k)
  rw [deg_monoIndex] at hz
  have he := C.vanish hz
  simp only [map_sub, Finsupp.sub_apply, map_add, Finsupp.add_apply, sub_eq_zero] at he
  exact he

lemma kernel {g : Orbit F} (hg : g ∈ A.flag t (k+1)) :
    C.project g = 0 ↔ g ∈ A.flag t k := by
  rw [project, A.flag_kernel hg]
  exact C.ker _ (by simpa only [deg_monoIndex] using A.mem_flag.mp hg (monoIndex k))

def layer (hs : 1 ≤ s) : Layer (A.flag t (k+1)) (A.flag t k) ι where
  proj := C.project
  lift := C.embed
  mul _ hg _ hh := C.mul hs hg hh
  kernel _ hg := C.kernel hg
  mem := C.embed_mem
  split := C.split_orbit

lemma affine {g : Orbit F} (hg : g ∈ A.flag t (k+1)) (p : ℕ) (b : Fin p) :
    C.project (progression F p b g) = (p:ℝ)^k • C.project g := by
  have hz := C.vanish (A.homogeneous t k p b g hg)
  rw [map_sub, map_smul, sub_eq_zero] at hz
  unfold project
  rw [hz]
  ext i
  simp only [Pi.smul_apply, Rat.smul_def, Rat.cast_pow, Rat.cast_natCast, smul_eq_mul]

variable [Fintype ι]

theorem grade_action (hs : 1 ≤ s) (p : ℕ) (b : Fin p) :
    ∃ f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), Triangle (fun _ => k) p 1 0 f ∧
      ∀ g ∈ A.flag t (k+1), (C.layer hs).proj (progression F p b g) =
        f ((C.layer hs).proj g) := by
  refine ⟨(p:ℝ)^k • (LinearMap.id : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)), ⟨fun i => ?_⟩, ?_⟩
  swap
  · intro g hg
    simp only [LinearMap.smul_apply, LinearMap.id_apply]
    exact C.affine hg p b
  refine ⟨fun _ => 0, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro i
    rw [mul_zero]
    exact Whole.zero
  · intro i
    simp
  · intro x
    simp

end QuotientChart
end Chowla.Transport
end
end

-- Chowla.Transport.Controlled
/-! # Final factorization with bounds on the residual pair -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Law

variable {G : Type*} [Group G] {L : Action G} {B : Subgroup G}
  {loc out residueBound : Bound G} {P T c m : ℕ}

def Controlled (L : Action G) (B : Subgroup G) (loc out residueBound : Bound G)
    (P T c m : ℕ) : Prop :=
  ∀ g : G, ∃ E ⊆ primes P, T*E.card ≤ c*(primes P).card ∧
    ∃ S : Finset (G × G), S.card ≤ m ∧
      (∀ z ∈ S, out z.1 z.2 ∧ rem g z ∈ B) ∧
      ∀ p ∈ primes P, p ∉ E → ∀ b : Fin p, ∀ a r : G, loc a r →
        rem (L p b g) (a,r) ∈ B → ∃ z ∈ S,
          a⁻¹ * L p b z.1 ∈ B ∧ r * (L p b z.2)⁻¹ ∈ B ∧
          residueBound (a⁻¹ * L p b z.1) (r * (L p b z.2)⁻¹)

theorem Factor.controlled (h : Factor L B ⊤ loc out P T c m)
    (hb : ∀ p ∈ primes P, ∀ b : Fin p, ∀ a r A R : G, loc a r → out A R →
      residueBound (a⁻¹ * L p b A) (r * (L p b R)⁻¹)) :
    Controlled L B loc out residueBound P T c m := by
  intro g
  obtain ⟨E,hE,he,S,hS,hs,hrow⟩ := h g (Subgroup.mem_top _)
  refine ⟨E,hE,he,S,hS,hs,?_⟩
  intro p hp he b a r ha hr
  obtain ⟨z,hz,hl,hrr⟩ := hrow p hp he b a (Subgroup.mem_top _) r (Subgroup.mem_top _) ha hr
  exact ⟨z,hz,hl,hrr,hb p hp b a r _ _ ha (hs z hz).1⟩

end Chowla.Transport
end
end

-- Chowla.Transport.Chain
/-! # Transport down the full filtered trajectory group

The chain uses s(s+1) homogeneous quotients, including trivial ones.
Their number is independent of dimension. The exceptional budget is the
number of internal nodes times the single-step loss. -/

noncomputable section
noncomputable section
open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Transport

variable {G : Type*} [Group G] {L : Action G} {B U V : Subgroup G}
    {loc loc' out : Bound G} {P T c c' m m' : ℕ}

theorem Step.mono (h : Step L B U V loc loc' out P T c m)
    (hc : c ≤ c') (hm : m ≤ m') : Step L B U V loc loc' out P T c' m' := by
  intro g hg
  obtain ⟨E, he, ht, S, hs, hS, hh⟩ := h g hg
  exact ⟨E, he, ht.trans (Nat.mul_le_mul_right _ hc), S, hs.trans hm, hS, hh⟩

def nodes (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + m * nodes m n

lemma nodes_le (m n : ℕ) : nodes m n ≤ (m+1)^n := by
  induction n with
  | zero => simp [nodes]
  | succ n ih =>
    rw [nodes, pow_succ]
    have h1 : 0 < (m+1)^n := by positivity
    nlinarith only [Nat.mul_le_mul_left m ih, show 1 ≤ (m+1)^n from h1]

variable {M : Type*} [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
    {F : NilpotentLieFiltration M s}

def remaining (s t k : ℕ) := (s-t)*(s+1)+k
def length (s : ℕ) := s*(s+1)

namespace Target

variable (A : Target F)

lemma flag_pad {t : ℕ} (ht : t ≤ s) : A.flag t (t+1) = A.flag t (s+1) := by
  ext g
  rw [A.mem_flag, A.mem_flag]
  have h (j : ℕ) : index t (t+1) j = index t (s+1) j := by
    unfold index
    split_ifs <;> omega
  simp only [cut, h]

variable {locs piece outer : ℕ → Bound (Orbit F)}

theorem chain (hs : 1 ≤ s)
    (hstep : ∀ t k, 1 ≤ t → t ≤ s → k ≤ s →
      Step (progression F) A.group (A.flag t (k+1)) (A.flag t k)
        (locs (remaining s t k + 1)) (locs (remaining s t k))
        (piece (remaining s t k)) P T c m)
    (hbase : outer 0 1 1)
    (hprod : ∀ n, n < length s → ∀ a r a' r', piece n a r → outer n a' r' →
      outer (n+1) (a*a') (r'*r)) :
    Factor (progression F) A.group ⊤ (locs (length s)) (outer (length s))
      P T (c * nodes m (length s)) (m^(length s)) := by
  let goal (n : ℕ) (W : Subgroup (Orbit F)) := Factor (progression F) A.group W
    (locs n) (outer n) P T (c * nodes m n) (m^n)
  have aux (n t k : ℕ) (ht : 1 ≤ t) (ht' : t ≤ s) (hk : k ≤ s+1)
      (hn : n = remaining s t k) : goal n (A.flag t k) := by
    induction n generalizing t k with
    | zero =>
      have hz : k = 0 := by unfold remaining at hn; omega
      have ht0 : t = s := by
        by_contra hne
        have : 0 < (s-t) * (s+1) := Nat.mul_pos (by omega) (by omega)
        unfold remaining at hn
        omega
      subst t
      subst k
      unfold goal
      rw [nodes, mul_zero, pow_zero]
      exact Factor.terminal _ _ _ _ _ hbase
    | succ n ih =>
      have inner (t k : ℕ) (ht : 1 ≤ t) (ht' : t ≤ s) (hk : k ≤ s)
          (hn : n = remaining s t k) : goal (n+1) (A.flag t (k+1)) := by
        have hsmall : n < length s := by
          have h : (s-t)*(s+1) + (s+1) ≤ s*(s+1) := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right _ (by omega)
          unfold remaining at hn
          unfold length
          omega
        have htail := ih t k ht ht' (by omega) hn
        have h := hstep t k ht ht' hk
        rw [← hn] at h
        unfold goal at htail ⊢
        rw [nodes, pow_succ', show c*(1 + m * nodes m n) =
            c + m * (c * nodes m n) by ring]
        exact h.compose htail (hprod n hsmall)
      cases k with
      | succ k => exact inner t k ht ht' (by omega) (Nat.succ.inj hn)
      | zero =>
        have hlt : t < s := by
          by_contra! he
          rw [remaining, Nat.sub_eq_zero_of_le he, zero_mul] at hn
          omega
        rw [A.flag_transition, A.flag_pad hlt]
        apply inner (t+1) s (by omega) hlt le_rfl
        unfold remaining at hn ⊢
        rw [show s-t = (s-(t+1))+1 by omega, Nat.succ_mul] at hn
        omega
  have hz : length s = remaining s 1 (s+1) := by
    unfold length remaining
    rw [← Nat.succ_mul, ← Nat.add_one, Nat.sub_add_cancel hs]
  have hf := aux (length s) 1 (s+1) le_rfl hs le_rfl hz
  rw [← A.flag_pad hs, A.flag_start] at hf
  exact hf

end Target
end Chowla.Transport
end
end

-- Chowla.Transport.Rational
/-! # Bounded rational coordinates for a two-level flag -/

noncomputable section
noncomputable section
open Module OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.Transport

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {F : NilpotentLieFiltration L s}

def boundedSet (e : Basis ι ℚ L) (H : ℕ) := {x : L | ∀ i, RationalHeightLE (e.repr x i) H}

def Spanned (e : Basis ι ℚ L) (H : ℕ) (U : Submodule ℚ L) : Prop :=
  Submodule.span ℚ (boundedSet e H ∩ (U : Set L)) = U

variable {e : Basis ι ℚ L} {H : ℕ} {U V : Submodule ℚ L}

lemma Spanned.of_family {κ : Type*} (v : κ → L) (hv : Submodule.span ℚ (Set.range v) = U)
    (hb : ∀ i j, RationalHeightLE (e.repr (v i) j) H) : Spanned e H U := by
  refine le_antisymm (Submodule.span_le.mpr (fun _ h => h.2)) ?_
  apply le_trans hv.ge
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨hb i, hv ▸ Submodule.subset_span (Set.mem_range_self i)⟩

lemma Spanned.sup (hu : Spanned e H U) (hv : Spanned e H V) :
    Spanned e H (U ⊔ V) := by
  refine le_antisymm (Submodule.span_le.mpr (fun _ h => h.2)) (sup_le ?_ ?_)
  · exact hu.ge.trans (Submodule.span_mono (Set.inter_subset_inter_right _
      (show (U:Set L) ⊆ ((U ⊔ V : Submodule ℚ L) : Set L) from (le_sup_left : U ≤ U ⊔ V))))
  · exact hv.ge.trans (Submodule.span_mono (Set.inter_subset_inter_right _
      (show (V:Set L) ⊆ ((U ⊔ V : Submodule ℚ L) : Set L) from (le_sup_right : V ≤ U ⊔ V))))

lemma span_boundedSet (e : Basis ι ℚ L) (hH : 1 ≤ H) :
    Submodule.span ℚ (boundedSet e H) = ⊤ := by
  classical
  apply top_unique
  rw [← e.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨i,rfl⟩ j
  rw [Basis.repr_self, Finsupp.single_apply]
  split
  · exact rationalHeightLE_one hH
  exact rationalHeightLE_zero hH

lemma Spanned.flag [Fintype ι] (hu : Spanned e H U) (hv : Spanned e H V)
    (hH : 1 ≤ H) (h : V ≤ U) :
    ∃ (b : Basis (Fin (finrank ℚ L)) ℚ L) (w : Fin (finrank ℚ L) → ℕ),
      (∀ j i, RationalHeightLE (e.repr (b j) i) H) ∧
      U = Submodule.span ℚ (b '' {i | 0 < w i}) ∧
      V = Submodule.span ℚ (b '' {i | 1 < w i}) := by
  let : FiniteDimensional ℚ L := e.finiteDimensional_of_finite
  let W (i : Fin 2) := if i.val = 0 then U else V
  have hw : Antitone W := by
    intro i j hij
    unfold W
    split_ifs <;> first | exact le_rfl | exact h | omega
  have hs (i) : Spanned e H (W i) := by
    unfold W
    split <;> assumption
  obtain ⟨b, w, _, _, hb, hf⟩ := exists_sorted_flag_basis_from_spanning_set
    W hw (boundedSet e H) (span_boundedSet e hH) hs
  exact ⟨b, w, hb, hf 0, hf 1⟩

lemma baseChange_sup (U V : Submodule ℚ L) :
    (U ⊔ V).baseChange ℝ = U.baseChange ℝ ⊔ V.baseChange ℝ := by
  have h : Submodule.span ℚ ((U:Set L) ∪ (V:Set L)) = U ⊔ V := by
    rw [Submodule.span_union, Submodule.span_eq, Submodule.span_eq]
  conv_lhs => rw [← h, Submodule.baseChange_span, Set.image_union, Submodule.span_union]
  simp only [← Submodule.baseChange_span, Submodule.span_eq]

def Target.real (A : Target F) : Target F.realification where
  space j := ((A.space j).baseChange ℝ).restrictScalars ℚ
  le j := Submodule.baseChange_mono ℝ (A.le j)
  mono _ _ h := Submodule.baseChange_mono ℝ (A.mono h)
  bracket {i j} _ _ ha hb := lie_mem_real_baseChange (A.space i) (A.space j)
    (A.space (i+j)) (fun _ hx _ hy => A.bracket hx hy) ha hb

theorem Target.real_cut (A : Target F) (t k j : ℕ) :
    A.real.cut t k j = ((A.cut t k j).baseChange ℝ).restrictScalars ℚ := by
  rw [cut, cut, baseChange_sup, Submodule.restrictScalars_sup]
  rfl

theorem real_flag {κ : Type*} (b : Basis κ ℚ L) (S : Set κ)
    (h : U = Submodule.span ℚ (b '' S)) :
    U.baseChange ℝ = Submodule.span ℝ ((b.baseChange ℝ) '' S) := by
  rw [h, Submodule.baseChange_span, Set.image_image]
  congr 2
  funext i
  exact (Basis.baseChange_apply ℝ b i).symm

end Chowla.Transport
end
end

-- Chowla.Transport.Coordinates
/-! # Homogeneous coordinates on one realified quotient -/

noncomputable section
noncomputable section
open Module OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.Transport

section

variable {V κ : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Basis κ ℝ V) (w : κ → ℕ)

abbrev Active (w : κ → ℕ) := {i : κ // w i = 1}

def extract : V →ₗ[ℝ] (Active w → ℝ) := LinearMap.pi (fun i => b.coord i.val)

lemma extract_apply (x : V) (i : Active w) :
    extract b w x i = b.repr x i.val := rfl

lemma extract_ker {x : V} (hx : x ∈ Submodule.span ℝ (b '' {i | 0 < w i})) :
    extract b w x = 0 ↔ x ∈ Submodule.span ℝ (b '' {i | 1 < w i}) := by
  classical
  rw [b.mem_span_image] at hx ⊢
  constructor
  · intro h i hi
    have hpos : 0 < w i := hx hi
    change 1 < w i
    by_contra! hn
    exact (Finsupp.mem_support_iff.mp hi) (congrFun h ⟨i, by omega⟩)
  · intro h
    funext i
    change b.repr x i.val = 0
    by_contra hi
    have hlt : 1 < w i.val := h (Finsupp.mem_support_iff.mpr hi)
    exact (ne_of_gt hlt) i.property

variable [Fintype κ]

def insertCoord : (Active w → ℝ) →ₗ[ℝ] V where
  toFun z := ∑ i, z i • b i.val
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, mul_smul]

lemma insertCoord_mem (z : Active w → ℝ) :
    insertCoord b w z ∈ Submodule.span ℝ (b '' {i | 0 < w i}) := by
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨i.val, show 0 < w i.val by rw [i.property]; decide, rfl⟩)

lemma extract_insertCoord (z : Active w → ℝ) : extract b w (insertCoord b w z) = z := by
  classical
  funext j
  change b.repr (∑ i, z i • b i.val) j.val = z j
  simp [map_sum, Finsupp.finsetSum_apply, Basis.repr_self,
    Finsupp.single_apply, Subtype.val_inj]

end

variable {L ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s t k : ℕ} {F : NilpotentLieFiltration L s} {A : Target F} {e : Basis ι ℚ L} {H : ℕ}

/-- Rational data from which we construct a bounded chart. -/
structure Frame (A : Target F) (t k : ℕ) (e : Basis ι ℚ L) (H : ℕ) (κ : Type*) where
  basis : Basis κ ℚ L
  weight : κ → ℕ
  height : ∀ i j, RationalHeightLE (e.repr (basis i) j) H
  upper : A.cut t (k+1) k = Submodule.span ℚ (basis '' {i | 0 < weight i})
  lower : A.cut t k k = Submodule.span ℚ (basis '' {i | 1 < weight i})

lemma frame_exists [Fintype ι] (A : Target F) (t k : ℕ)
    (hH : 1 ≤ H) (hF : ∀ j, Spanned e H (F.layer j))
    (hA : ∀ j, Spanned e H (A.space j)) :
    Nonempty (Frame A t k e H (Fin (finrank ℚ L))) := by
  obtain ⟨b, w, hb, hu, hv⟩ := Spanned.flag ((hA k).sup (hF (index t (k+1) k)))
    ((hA k).sup (hF (index t k k))) hH (A.down t k k)
  exact ⟨b, w, hb, hu, hv⟩

variable [Fintype κ] (B : Frame A t k e H κ)

def Frame.chart : QuotientChart A.real t k (Active B.weight) where
  read := (extract (B.basis.baseChange ℝ) B.weight).restrictScalars ℚ
  write := (insertCoord (B.basis.baseChange ℝ) B.weight).restrictScalars ℚ
  ker x hx := by
    rw [A.real_cut, real_flag _ _ B.upper] at hx
    rw [A.real_cut, real_flag _ _ B.lower]
    exact extract_ker _ _ hx
  mem z := by
    rw [A.real_cut, real_flag _ _ B.upper]
    exact insertCoord_mem _ _ _
  split z := extract_insertCoord (B.basis.baseChange ℝ) B.weight z

lemma Frame.card [Fintype ι] : Fintype.card (Active B.weight) ≤ Fintype.card ι := by
  rw [← finrank_eq_card_basis e, finrank_eq_card_basis B.basis]
  exact Fintype.card_subtype_le _

end Chowla.Transport
end
end

-- Chowla.Transport.FrameBounds
/-! # Effective homogeneous chart bounds in the original basis -/

noncomputable section
noncomputable section
open Module OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.Transport

def chartHeight (d H : ℕ) := max H (rationalSolveHeight d H)

variable {L ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s t k : ℕ} {F : NilpotentLieFiltration L s} {A : Target F}
    {e : Basis ι ℚ L} {H q : ℕ} {N E : ℝ}

def realCoords (e : Basis ι ℚ L) (x : ℝ ⊗[ℚ] L) : ι → ℝ :=
  fun j => (e.baseChange ℝ).repr x j

namespace Frame

variable [Fintype ι] [Fintype κ] (B : Frame A t k e H κ)

lemma read_formula (x : ℝ ⊗[ℚ] L) (i : Active B.weight) :
    B.chart.read x i = ∑ j, realCoords e x j * (B.basis.repr (e j) i.val : ℝ) := by
  change (B.basis.baseChange ℝ).repr x i.val = _
  rw [← (B.basis.baseChange ℝ).sum_repr_mul_repr (e.baseChange ℝ)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Basis.baseChange_apply, Basis.baseChange_repr_tmul, Rat.smul_def, mul_one, mul_comm]
  rfl

omit [Fintype ι] in
lemma write_formula (z : Active B.weight → ℝ) (j : ι) :
    realCoords e (B.chart.write z) j = ∑ i, z i * (e.repr (B.basis i.val) j : ℝ) := by
  change (e.baseChange ℝ).repr (∑ i, z i • B.basis.baseChange ℝ i.val) j = _
  rw [map_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Basis.baseChange_apply,
    Basis.baseChange_repr_tmul, Rat.smul_def, mul_one]

lemma read_height (hH : 1 ≤ H) (j : ι) (i : Active B.weight) :
    RationalHeightLE (B.basis.repr (e j) i.val) (chartHeight (Fintype.card ι) H) := by
  have h := inverse_basis_entries_height e B.basis hH B.height j i.val
  rw [← finrank_eq_card_basis B.basis, finrank_eq_card_basis e] at h
  exact h.mono (le_max_right _ _)

lemma read_smooth (hH : 1 ≤ H) (hN : 0 ≤ N) (hE : 0 ≤ E)
    {x : ℝ ⊗[ℚ] L} (hx : Smooth (fun _ => k) N E (realCoords e x)) :
    Smooth (fun _ => k) N
      (coordSmooth (Fintype.card ι) (chartHeight (Fintype.card ι) H) E) (B.chart.read x) :=
  matrix_smooth (fun j (i : Active B.weight) => B.basis.repr (e j) i.val) (B.read_height hH)
    (B.read_formula x) le_rfl hN hE hx

lemma read_grid (hH : 1 ≤ H) (hq : 0 < q)
    {x : ℝ ⊗[ℚ] L} (hx : OnGrid q (realCoords e x)) :
    ∃ r, 0 < r ∧ r ≤ coordGrid (Fintype.card ι) (chartHeight (Fintype.card ι) H) q ∧
      OnGrid r (B.chart.read x) :=
  matrix_grid (fun j (i : Active B.weight) => B.basis.repr (e j) i.val) (B.read_height hH)
    (B.read_formula x) le_rfl B.card (hH.trans (le_max_left _ _)) hq hx

lemma write_smooth (hN : 0 ≤ N) (hE : 0 ≤ E)
    {z : Active B.weight → ℝ} (hz : Smooth (fun _ => k) N E z) :
    Smooth (fun _ => k) N (coordSmooth (Fintype.card ι) H E)
      (realCoords e (B.chart.write z)) :=
  matrix_smooth (fun (i : Active B.weight) j => e.repr (B.basis i.val) j) (fun i => B.height i.val)
    (B.write_formula z) B.card hN hE hz

lemma write_grid (hH : 1 ≤ H) (hq : 0 < q) {z : Active B.weight → ℝ}
    (hz : OnGrid q z) :
    ∃ r, 0 < r ∧ r ≤ coordGrid (Fintype.card ι) H q ∧
      OnGrid r (realCoords e (B.chart.write z)) :=
  matrix_grid (fun (i : Active B.weight) j => e.repr (B.basis i.val) j) (fun i => B.height i.val)
    (B.write_formula z) B.card le_rfl hH hq hz

end Frame
end Chowla.Transport
end
end

-- Chowla.Transport.Quality
/-! # Pair bounds on realified polynomial trajectories

One integer bounds the scaled smooth coefficients and the (single)
rational denominator. Rational numerators may be arbitrarily large. -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

namespace Chowla.Transport

variable {L ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s t k : ℕ} {F : NilpotentLieFiltration L s} {A : Target F}
    {e : Basis ι ℚ L} {H q D D' : ℕ} {N : ℝ}

def Slow (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (N : ℝ) (D : ℕ)
    (a : Orbit F.realification) : Prop :=
  ∀ α, Smooth (fun _ => deg α) N D (realCoords e (coefficients a.log α))

def Gridded (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (q : ℕ)
    (r : Orbit F.realification) : Prop :=
  ∀ α, OnGrid q (realCoords e (coefficients r.log α))

def Quality (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (N : ℝ) (D : ℕ) :
    Bound (Orbit F.realification) :=
  fun a r => Slow F e N D a ∧ ∃ q, 0 < q ∧ q ≤ D ∧ Gridded F e q r

variable {a r : Orbit F.realification}

lemma Slow.mono (h : Slow F e N D a) (hle : D ≤ D') : Slow F e N D' a :=
  fun α i => (h α i).trans (Nat.cast_le.mpr hle)

lemma Quality.mono (h : Quality F e N D a r) (hle : D ≤ D') :
    Quality F e N D' a r := by
  obtain ⟨hs, q, hq, hd, hg⟩ := h
  exact ⟨hs.mono hle, q, hq, hd.trans hle, hg⟩

lemma quality_one (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (N : ℝ)
    (h : 1 ≤ D) : Quality F e N D 1 1 := by
  have hx : (1 : Orbit F.realification).log = 0 := rfl
  refine ⟨?_, 1, Nat.zero_lt_one, h, ?_⟩
  · intro α i
    simp [hx, realCoords]
  · intro α i
    simp [hx, realCoords, Whole.zero]

lemma Slow.inv (h : Slow F e N D a) : Slow F e N D a⁻¹ := by
  have he : (a⁻¹).log = -a.log := rfl
  intro α i
  simpa only [he, realCoords, map_neg, Finsupp.neg_apply, abs_neg] using h α i

lemma Gridded.inv (h : Gridded F e q r) : Gridded F e q r⁻¹ := by
  have he : (r⁻¹).log = -r.log := rfl
  intro α i
  obtain ⟨z, hz⟩ := h α i
  refine ⟨-z, ?_⟩
  simp only [he, Int.cast_neg, hz, realCoords, map_neg, Finsupp.neg_apply, mul_neg]

def coordCap (d H D : ℕ) := max (d*H*D) (coordGrid d H D)
def projectionCap (d H D : ℕ) := coordCap d (chartHeight d H) D
def pieceCap (d H D : ℕ) := coordCap d H (projectionCap d H D)

lemma smooth_le_cap (d H D : ℕ) : coordSmooth d H D ≤ (coordCap d H D : ℝ) := by
  unfold coordSmooth
  exact_mod_cast (le_max_left (d*H*D) (coordGrid d H D))

lemma grid_le_cap (d H : ℕ) (hd : q ≤ D) : coordGrid d H q ≤ coordCap d H D :=
  (Nat.mul_le_mul_left _ hd).trans (le_max_right _ _)

namespace Frame
variable [Fintype ι] [Fintype κ] (B : Frame A t k e H κ)

theorem project (hH : 1 ≤ H) (hN : 0 ≤ N) (h : Quality F e N D a r) :
    Smooth (fun _ => k) N (projectionCap (Fintype.card ι) H D) (B.chart.project a) ∧
    ∃ q, 0 < q ∧ q ≤ projectionCap (Fintype.card ι) H D ∧ OnGrid q (B.chart.project r) := by
  obtain ⟨ha, q, hq, hd, hr⟩ := h
  have hx := ha (monoIndex k)
  rw [deg_monoIndex] at hx
  have hs := B.read_smooth hH hN (Nat.cast_nonneg _) hx
  obtain ⟨m, hm, hmd, hg⟩ := B.read_grid hH hq (hr (monoIndex k))
  exact ⟨fun i => (hs i).trans (smooth_le_cap _ _ _), m, hm, hmd.trans (grid_le_cap _ _ hd), hg⟩

theorem embed (hH : 1 ≤ H) (hN : 0 ≤ N)
    {x y : Active B.weight → ℝ} (hx : Smooth (fun _ => k) N D x)
    (hq : 0 < q) (hd : q ≤ D) (hy : OnGrid q y) :
    Quality F e N (coordCap (Fintype.card ι) H D) (B.chart.embed x) (B.chart.embed y) := by
  obtain ⟨m, hm, hmd, hg⟩ := B.write_grid hH hq hy
  refine ⟨?_, m, hm, hmd.trans (grid_le_cap _ _ hd), ?_⟩
  · intro α i
    rw [B.chart.log_embed, coefficients_monomial]
    by_cases he : α = monoIndex k
    · rw [he, Finsupp.single_eq_same, deg_monoIndex]
      exact (B.write_smooth hN (Nat.cast_nonneg _) hx i).trans (smooth_le_cap _ _ _)
    · simp [Finsupp.single_eq_of_ne he, realCoords]
  · intro α i
    rw [B.chart.log_embed, coefficients_monomial]
    by_cases he : α = monoIndex k
    · rw [he, Finsupp.single_eq_same]
      exact hg i
    · simp [Finsupp.single_eq_of_ne he, realCoords, Whole.zero]

end Frame
end Chowla.Transport
end
end

-- Chowla.Transport.UniformStep
/-! # A dimension-uniform factorization step -/

noncomputable section
noncomputable section
open Module OAI.Erdos3
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Law Chowla.Sieve

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s t k : ℕ} {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {H M D D' P T W : ℕ} {N : ℝ}

def stepCost (d M : ℕ) := choicesCost d M M

variable [Fintype ι]

theorem Target.step (A : Target F) (hs : 1 ≤ s) (t k : ℕ) (hk : k ≤ s)
    (hH : 1 ≤ H) (hF : ∀ j, Spanned e H (F.layer j))
    (hA : ∀ j, Spanned e H (A.space j))
    (hr : ∀ j : ℕ, 0 < j → j ≤ s → Recurs j P T W)
    (hN : 1 ≤ N) (hw : W < P) (hsmall : ((2:ℝ)^s + 1)*W*(M:ℝ)^2 < N)
    (hM : projectionCap (Fintype.card ι) H D ≤ M)
    (hres : ∀ p ∈ primes P, ∀ b : Fin p, ∀ a r x y : Orbit F.realification,
      Quality F e N D a r → Quality F e (P*N) (coordCap (Fintype.card ι) H M) x y →
      Quality F e N D' ((progression F.realification p b x)⁻¹ * a)
        (r * (progression F.realification p b y)⁻¹)) :
    Step (progression F.realification) A.real.group (A.real.flag t (k+1)) (A.real.flag t k)
      (Quality F e N D) (Quality F e N D') (Quality F e (P*N) (coordCap (Fintype.card ι) H M))
      P T (Fintype.card ι * M) (stepCost (Fintype.card ι) M) := by
  obtain ⟨B⟩ := frame_exists A t k hH hF hA
  have hN' : 0 ≤ N := zero_le_one.trans hN
  have hn : 0 ≤ (P:ℝ)*N := mul_nonneg (Nat.cast_nonneg _) hN'
  refine Step.mono ((B.chart.layer hs).step (d := fun _ => k)
    (A.real.group_le t k) (fun _ => hk) (l := 1) Nat.zero_lt_one (K := 0) le_rfl
    (E := M) (Nat.cast_nonneg _) hr hN (sq_nonneg (M:ℝ)) hw hsmall (D := M) ?_
    (fun p _ => A.real.progression_mem t (k+1) p)
    (fun p _ => B.chart.grade_action hs p) ?_ ?_ hres) ?_ ?_
  · simp only [expanded, one_pow, mul_one, mul_zero, add_zero, sq, le_refl]
  · intro a _ r _ h
    obtain ⟨hx,q,hq,hqm,hy⟩ := B.project hH hN' h
    exact ⟨fun i => (hx i).trans (Nat.cast_le.mpr hM), q, hq, hqm.trans hM, hy⟩
  · intro x y hx q hq hqm hy
    simp only [expanded, one_pow, mul_one, mul_zero, add_zero] at hx hqm
    exact B.embed hH hn hx hq hqm hy
  · rw [one_pow, mul_one]
    exact Nat.mul_le_mul_right _ B.card
  · simp only [expanded, one_pow, mul_one, mul_zero, add_zero, stepCost, choicesCost]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) B.card)

end Chowla.Transport
end
end

-- Chowla.Transport.IntegralAffine
/-! # Integral progressions do not enlarge the rational denominator -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

namespace Chowla.Transport

lemma affine_integral (p b : ℕ) (α β : Unit →₀ ℕ) :
    Whole (((MvPolynomial.aeval (R := ℚ) (affineSub p b)
      (MvPolynomial.monomial β 1)).coeff α : ℚ) : ℝ) := by
  have hm : MvPolynomial.monomial β (1:ℚ) = MvPolynomial.X () ^ deg β := by
    rw [MvPolynomial.X_pow_eq_monomial]
    exact congrArg (fun a => MvPolynomial.monomial a (1:ℚ)) (monoIndex_deg β).symm
  let f : MvPolynomial Unit ℤ := MvPolynomial.C (b:ℤ) + MvPolynomial.C (p:ℤ) * MvPolynomial.X ()
  have hf : MvPolynomial.map (Int.castRingHom ℚ) f = affineSub p b () := by
    simp [f, affineSub]
  rw [hm, map_pow, MvPolynomial.aeval_X, ← hf, ← map_pow, MvPolynomial.coeff_map]
  exact ⟨(f ^ deg β).coeff α, by simp⟩

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s p q : ℕ} {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {r : Orbit F.realification}

lemma Gridded.progression (h : Gridded F e q r) (b : Fin p) :
    Gridded F e q (Transport.progression F.realification p b r) := by
  intro α i
  rw [Transport.progression, F.realification.polynomialOrbitSubstitute_log, coefficients_substitute]
  simp only [realCoords, map_sum, Finsupp.finsetSum_apply, Finset.mul_sum]
  apply Whole.sum
  intro β _
  rw [map_rat_smul, Finsupp.smul_apply, Rat.smul_def, mul_left_comm]
  exact (affine_integral p b.val α β).mul (h β i)

end Chowla.Transport
end
end

-- Chowla.Transport.Budget
/-! # Uniform costs for the bounded number of quotient steps -/

noncomputable section
noncomputable section
open Module OAI.Erdos3
open scoped BigOperators

namespace Chowla.Transport

variable {d H s D E : ℕ}

lemma coordCap_mono (d H : ℕ) (h : D ≤ E) : coordCap d H D ≤ coordCap d H E :=
  max_le_max (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ h)

lemma projectionCap_mono (d H : ℕ) (h : D ≤ E) :
    projectionCap d H D ≤ projectionCap d H E :=
  coordCap_mono _ _ h

lemma pieceCap_mono (d H : ℕ) (h : D ≤ E) : pieceCap d H D ≤ pieceCap d H E :=
  coordCap_mono _ _ (projectionCap_mono _ _ h)

lemma stepCost_mono (d : ℕ) (h : D ≤ E) : stepCost d D ≤ stepCost d E := by
  have h' : width D D ≤ width E E := by
    apply Nat.ceil_mono
    exact add_le_add (mul_self_le_mul_self (Nat.cast_nonneg _) (Nat.cast_le.mpr h)) le_rfl
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h') 1) d)

def affineCost (s D : ℕ) := (s+1)*2^s*D*4^s

lemma affineCost_ge (s D : ℕ) : D ≤ affineCost s D :=
  (Nat.le_mul_of_pos_left D (show 0 < (s+1)*2^s by positivity)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

def advance (s d H : ℕ) (mul : ℕ → ℕ) (D : ℕ) :=
  mul (max D (affineCost s (pieceCap d H D)))

def localCost (s d H : ℕ) (mul : ℕ → ℕ) (D n : ℕ) :=
  (advance s d H mul)^[length s - n] D

def commonCost (s d H : ℕ) (mul : ℕ → ℕ) (D : ℕ) :=
  projectionCap d H (localCost s d H mul D 0)

def combine (d H M : ℕ) (mul : ℕ → ℕ) (D : ℕ) :=
  mul (max (coordCap d H M) D)

def globalCost (s d H : ℕ) (mul : ℕ → ℕ) (D : ℕ) :=
  (combine d H (commonCost s d H mul D) mul)^[length s] 1

def residualCost (s d H : ℕ) (mul : ℕ → ℕ) (D : ℕ) :=
  mul (max D (affineCost s (globalCost s d H mul D)))

def testCost (s d H : ℕ) (mul : ℕ → ℕ) (D : ℕ) :=
  let M := commonCost s d H mul D
  d * M * nodes (stepCost d M) (length s)

def listCost (s d H : ℕ) (mul : ℕ → ℕ) (D : ℕ) :=
  (stepCost d (commonCost s d H mul D))^(length s)

variable {mul : ℕ → ℕ}

lemma localCost_mono (hm : ∀ X, X ≤ mul X) (n : ℕ) :
    localCost s d H mul D n ≤ localCost s d H mul D 0 := by
  have h : Monotone (fun i => (advance s d H mul)^[i] D) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [Function.iterate_succ_apply']
    exact (le_max_left _ _).trans (hm _)
  exact h (Nat.sub_le_sub_left (Nat.zero_le n) _)

lemma localCost_succ (mul : ℕ → ℕ) {n : ℕ} (hn : n < length s) :
    localCost s d H mul D n =
      advance s d H mul (localCost s d H mul D (n+1)) := by
  unfold localCost
  nth_rw 1 [show length s - n = (length s - (n+1)) + 1 by omega]
  rw [Function.iterate_succ_apply']

lemma remaining_lt {t k : ℕ} (ht : 1 ≤ t) (hk : k ≤ s) :
    remaining s t k < length s ∨ s = 0 := by
  by_cases hs : s = 0
  · exact Or.inr hs
  have h : (s-t)*(s+1) + (s+1) ≤ s*(s+1) := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  left
  unfold remaining length
  omega

end Chowla.Transport
end
end

-- Chowla.Transport.IntegerAffine
/-! # Rational grids under arbitrary integral affine changes -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial

namespace Chowla.Transport

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s q : ℕ} {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {r : Orbit F.realification}

def intSub (a c : ℤ) (i : Unit) : MvPolynomial Unit ℚ :=
  MvPolynomial.C (c:ℚ) + MvPolynomial.C (a:ℚ) * MvPolynomial.X i

lemma int_degree (a c : ℤ) (i : Unit) :
    intSub a c i ∈ weightedSupportLE (fun _ : Unit => 1) 1 := by
  apply Submodule.add_mem
  · exact weightedSupportLE_C _ _ _
  · simpa only [zero_add] using weightedSupportLE_mul
      (weightedSupportLE_C (fun _ : Unit => 1) 0 (a:ℚ)) (weightedSupportLE_X _ i)

def intAffine (F : NilpotentLieFiltration L s) (a c : ℤ) : Orbit F →* Orbit F :=
  F.polynomialOrbitSubstitute (intSub a c) (int_degree a c)

lemma intAffine_eval (a c : ℤ) (g : Orbit F) (n : ℤ) :
    F.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => n) (intAffine F a c g) =
      F.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => c+a*n) g := by
  apply F.polynomialOrbitSubstitute_eval
  intro i
  simp [intSub]

lemma intAffine_log (a c : ℤ) (g : Orbit F) :
    (intAffine F a c g).log = substitute (intSub a c) g.log :=
  F.polynomialOrbitSubstitute_log _ _ _

lemma intSub_whole (a c : ℤ) (α β : Unit →₀ ℕ) :
    Whole (((MvPolynomial.aeval (R := ℚ) (intSub a c)
      (MvPolynomial.monomial β 1)).coeff α : ℚ) : ℝ) := by
  have hm : MvPolynomial.monomial β (1:ℚ) = MvPolynomial.X () ^ deg β := by
    rw [MvPolynomial.X_pow_eq_monomial]
    exact congrArg (fun a => MvPolynomial.monomial a (1:ℚ)) (monoIndex_deg β).symm
  let f : MvPolynomial Unit ℤ := MvPolynomial.C c + MvPolynomial.C a * MvPolynomial.X ()
  have hf : MvPolynomial.map (Int.castRingHom ℚ) f = intSub a c () := by
    simp [f, intSub]
  rw [hm, map_pow, MvPolynomial.aeval_X, ← hf, ← map_pow, MvPolynomial.coeff_map]
  exact ⟨(f ^ deg β).coeff α, by simp⟩

lemma Gridded.intAffine (h : Gridded F e q r) (a c : ℤ) :
    Gridded F e q (Transport.intAffine F.realification a c r) := by
  intro α i
  rw [intAffine_log, coefficients_substitute]
  simp only [realCoords, map_sum, Finsupp.finsetSum_apply, Finset.mul_sum]
  apply Whole.sum
  intro β _
  rw [map_rat_smul, Finsupp.smul_apply, Rat.smul_def, mul_left_comm]
  exact (intSub_whole a c α β).mul (h β i)

end Chowla.Transport
end
end
