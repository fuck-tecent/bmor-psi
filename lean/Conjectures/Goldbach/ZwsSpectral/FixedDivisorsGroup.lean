import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Conjectures.Goldbach.ZwsSpectral.LargeSieveCharactersGroup
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Field.GeomSum
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach, commit
-- 8e970333c7954715e4d7825edcc587d08663c950, chen-spectral/lean/SpectralChen.
-- Apache License 2.0. This port uses local options and explicit proof steps.

-- FixedDivisors.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset

def tau (n : ℕ) : ℝ := n.divisors.card

theorem tau_nonneg (n : ℕ) : 0 ≤ tau n := by unfold tau; positivity

theorem tau_mul (a b : ℕ) : tau (a*b) ≤ tau a * tau b := by
  have hs : (a*b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
    intro n hn
    obtain ⟨hd,hnz⟩ := Nat.mem_divisors.mp hn
    obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hnz
    exact mem_image.mpr ⟨(u,v), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu,ha⟩,
      Nat.mem_divisors.mpr ⟨hv,hb⟩⟩, rfl⟩
  have h := (card_le_card hs).trans card_image_le
  rw [card_product] at h
  unfold tau
  exact_mod_cast h

theorem convolution_bound (H : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ n ∈ Icc 1 H, ∑ x ∈ n.divisorsAntidiagonal, f x.1 * f x.2) ≤
      (∑ n ∈ Icc 1 H, f n)^2 := by
  have hd : Set.PairwiseDisjoint (↑(Icc 1 H) : Set ℕ) Nat.divisorsAntidiagonal := by
    intro a _ b _ hab
    apply disjoint_left.mpr
    intro x hx hy
    exact hab ((Nat.mem_divisorsAntidiagonal.mp hx).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hy).1)
  have hmem : ∀ {n d : ℕ}, n ∈ Icc 1 H → d ∈ n.divisors → d ∈ Icc 1 H := by
    intro n d hn hd'
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd',
      (Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.dvd_of_mem_divisors hd')).trans
      (mem_Icc.mp hn).2⟩
  rw [← sum_biUnion hd, sq, sum_mul_sum, ← sum_product (f := fun x : ℕ × ℕ => f x.1 * f x.2)]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => mul_nonneg (hf _) (hf _))
  intro x hx
  obtain ⟨n,hn,hd'⟩ := mem_biUnion.mp hx
  exact mem_product.mpr ⟨hmem hn (Nat.fst_mem_divisors_of_mem_antidiagonal hd'),
    hmem hn (Nat.snd_mem_divisors_of_mem_antidiagonal hd')⟩

theorem tau_harmonic (H k : ℕ) :
    (∑ n ∈ Icc 1 H, tau n ^ k / n) ≤ (1 + Real.log H)^(2^k) := by
  induction k with
  | zero =>
    simpa only [pow_zero, pow_one, one_div, harmonic_eq_sum_Icc, Rat.cast_sum,
      Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log H
  | succ k ih =>
    let f (n : ℕ) := tau n ^ k / n
    have hf (n : ℕ) : 0 ≤ f n := div_nonneg (pow_nonneg (tau_nonneg n) _) (by positivity)
    calc
      _ ≤ ∑ n ∈ Icc 1 H, ∑ x ∈ n.divisorsAntidiagonal, f x.1 * f x.2 := by
        refine sum_le_sum fun n _ => ?_
        rw [Nat.sum_divisorsAntidiagonal (fun a b => f a * f b)]
        calc
          _ = ∑ _ ∈ n.divisors, tau n ^ k / n := by
            rw [sum_const, nsmul_eq_mul, pow_succ, mul_comm _ (tau n), mul_div_assoc]
            rfl
          _ ≤ _ := by
            refine sum_le_sum fun d hd => ?_
            unfold f
            rw [div_mul_div_comm, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd),
              ← mul_pow]
            exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (tau_nonneg n)
              (by simpa [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
                using tau_mul d (n/d)) k) (by positivity)
      _ ≤ _ := by
        rw [pow_succ 2, pow_mul]
        exact (convolution_bound H f hf).trans
          (pow_le_pow_left₀ (sum_nonneg fun n _ => hf n) ih 2)

theorem tau_moment (H k : ℕ) :
    (∑ n ∈ Icc 1 H, tau n ^ k) ≤ H * (1 + Real.log H)^(2^k) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tau_harmonic H k) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from (mem_Icc.mp hn).1)
  rw [← mul_div_assoc, le_div_iff₀ hp, mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Icc.mp hn).2)
    (pow_nonneg (tau_nonneg n) _)

end SpectralChen.LargeSieve
end
end

-- FixedPolynomial.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset
open scoped ComplexConjugate Classical

variable {r : ℕ} [NeZero r]

theorem fixed_fiber (M : ℕ) (a : ZMod r) :
    (((Icc 1 M).filter (fun d : ℕ => (d : ZMod r) = a)).card : ℝ) ≤ 1 + (M:ℝ)/r := by
  have hcard : ((Icc 1 M).filter (fun d : ℕ => (d : ZMod r) = a)).card ≤ M/r+1 := by
    rw [← card_range (M/r+1)]
    apply card_le_card_of_injOn (fun d => d/r)
    · intro d hd
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hd).1).2))
    · intro x hx y hy hxy
      have hv := congrArg ZMod.val ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      rw [ZMod.val_natCast, ZMod.val_natCast] at hv
      change x/r = y/r at hxy
      calc
        _ = x % r + r*(x/r) := (Nat.mod_add_div _ _).symm
        _ = _ := by rw [hv, hxy, Nat.mod_add_div]
  apply le_trans (Nat.cast_le.mpr hcard)
  rw [Nat.cast_add, Nat.cast_one, add_comm]
  gcongr
  exact (le_div_iff₀ (by exact_mod_cast NeZero.pos r)).mpr (by
    exact_mod_cast Nat.div_mul_le_self M r)

theorem finite_cauchy {α : Type*} (s : Finset α) (b : α → ℂ) :
    ‖∑ i ∈ s, b i‖^2 ≤ s.card * ∑ i ∈ s, ‖b i‖^2 := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖b i‖)

def residueSum (M : ℕ) (b : ℕ → ℂ) (x : ZMod r) :=
  ∑ i ∈ Icc 1 M with (Nat.cast i : ZMod r) = x, conj (b i)

theorem charCoeff_residueSum (M : ℕ) (b : ℕ → ℂ) (χ : DirichletCharacter ℂ r) :
    charCoeff (residueSum M b) χ = conj (twisted (Icc 1 M) b χ) := by
  unfold charCoeff residues
  rw [sum_filter_of_ne (by
    intro a _ h
    by_contra ha
    exact h (by simp [MulChar.map_nonunit χ ha]))]
  rw [twisted, map_sum, ← sum_fiberwise _ (fun i : ℕ => (i : ZMod r))]
  refine sum_congr rfl fun x _ => ?_
  rw [residueSum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [map_mul, (mem_filter.mp hi).2, mul_comm]

set_option maxHeartbeats 600000 in
theorem fixed_second (r : ℕ) [NeZero r] (M : ℕ) (b : ℕ → ℂ) :
    (∑ χ ∈ primitiveChars r, ‖twisted (Icc 1 M) b χ‖^2) ≤
      ((r:ℝ)+M) * ∑ i ∈ Icc 1 M, ‖b i‖^2 := by
  have hr : 0 < (r:ℝ) := by exact_mod_cast NeZero.pos r
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ r, ‖twisted (Icc 1 M) b χ‖^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = (r.totient:ℝ) * ∑ x ∈ residues r, ‖residueSum M b x‖^2 := by
      simpa only [charCoeff_residueSum, RCLike.norm_conj] using
        char_parseval (r:=r) (residueSum M b)
    _ ≤ (r:ℝ) * ∑ x : ZMod r, ‖residueSum M b x‖^2 := by
      exact mul_le_mul (by exact_mod_cast Nat.totient_le r)
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
        (by positivity) hr.le
    _ ≤ (r:ℝ) * ((1+M/(r:ℝ)) * ∑ i ∈ Icc 1 M, ‖b i‖^2) := by
      apply mul_le_mul_of_nonneg_left _ hr.le
      rw [← sum_fiberwise _ (fun i : ℕ => (i : ZMod r)), mul_sum]
      refine sum_le_sum fun x _ => ?_
      refine (finite_cauchy _ (fun i => conj (b i))).trans ?_
      simp only [RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_right (fixed_fiber M x) (by positivity)
    _ = _ := by rw [← mul_assoc, mul_add, mul_one, mul_div_cancel₀ _ hr.ne']

def pairsOfProduct (s : Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (s ×ˢ s).filter (fun p => p.1*p.2 = n)

def squareCoeff (s : Finset ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ pairsOfProduct s n, a p.1 * a p.2

theorem pairsOfProduct_card (s : Finset ℕ) {n : ℕ} (hn : 0 < n) :
    (pairsOfProduct s n).card ≤ n.divisors.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact Nat.mem_divisors.mpr ⟨⟨p.2,(mem_filter.mp hp).2.symm⟩,hn.ne'⟩
  · intro p hp q hq he
    have h := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    have hpos : 0 < p.1 := Nat.pos_of_ne_zero (fun e => hn.ne'
      (by rw [← (mem_filter.mp hp).2, e, zero_mul]))
    rw [← he] at h
    exact Prod.ext he (Nat.eq_of_mul_eq_mul_left hpos h)

theorem squareCoeff_bound (s : Finset ℕ) (a : ℕ → ℂ) {A : ℝ}
    (ha : ∀ i ∈ s, ‖a i‖ ≤ A) {n : ℕ} (hn : 0 < n) :
    ‖squareCoeff s a n‖ ≤ tau n * A^2 := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ pairsOfProduct s n, A^2 := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp hp).1
      rw [norm_mul, sq]
      exact mul_le_mul (ha _ hu) (ha _ hv) (norm_nonneg _) ((norm_nonneg _).trans (ha _ hu))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (pairsOfProduct_card s hn)) (sq_nonneg _)

omit [NeZero r] in
theorem twisted_square (s : Finset ℕ) (a : ℕ → ℂ) {X : ℕ} (hs : s ⊆ Icc 1 X)
    (χ : DirichletCharacter ℂ r) :
    twisted s a χ ^ 2 = twisted (Icc 1 (X^2)) (squareCoeff s a) χ := by
  have hm : ∀ p ∈ s ×ˢ s, p.1*p.2 ∈ Icc 1 (X^2) := by
    intro p hp
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp (hs hu)
    obtain ⟨hv₁,hv₂⟩ := mem_Icc.mp (hs hv)
    exact mem_Icc.mpr ⟨Nat.mul_pos hu₁ hv₁, by rw [sq]; exact Nat.mul_le_mul hu₂ hv₂⟩
  rw [twisted, sq, sum_mul_sum,
    ← sum_product (f := fun p : ℕ × ℕ => a p.1 * χ p.1 * (a p.2 * χ p.2)),
    ← sum_fiberwise_of_maps_to (g := fun p => p.1*p.2) hm, twisted]
  refine sum_congr rfl fun n _ => ?_
  rw [squareCoeff, pairsOfProduct, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [← (mem_filter.mp hp).2, Nat.cast_mul, map_mul, mul_mul_mul_comm]

theorem fourpoly (r : ℕ) [NeZero r] (s : Finset ℕ) (a : ℕ → ℂ) {X : ℕ}
    (hs : s ⊆ Icc 1 X) {A : ℝ} (ha : ∀ i ∈ s, ‖a i‖ ≤ A) :
    (∑ χ ∈ primitiveChars r, ‖twisted s a χ‖^4) ≤
    ((r:ℝ)+X^2) * X^2 * (1 + Real.log ((X:ℝ)^2))^4 * A^4 := by
  calc
    _ = ∑ χ ∈ primitiveChars r, ‖twisted (Icc 1 (X^2)) (squareCoeff s a) χ‖^2 := by
      refine sum_congr rfl fun χ _ => ?_
      rw [← twisted_square s a hs, norm_pow, ← pow_mul]
    _ ≤ _ := by
      refine (fixed_second r (X^2) (squareCoeff s a)).trans ?_
      have hv : (∑ n ∈ Icc 1 (X^2), ‖squareCoeff s a n‖^2) ≤
          ((X:ℝ)^2 * (1+Real.log ((X:ℝ)^2))^4)*A^4 := by
        calc
          _ ≤ ∑ n ∈ Icc 1 (X^2), tau n ^ 2 * A^4 := by
            refine sum_le_sum fun n hn => ?_
            refine (pow_le_pow_left₀ (norm_nonneg _) (squareCoeff_bound s a ha
              (mem_Icc.mp hn).1) 2).trans_eq ?_
            ring
          _ ≤ _ := by
            rw [← sum_mul]
            have h := tau_moment (X^2) 2
            push_cast at h
            exact mul_le_mul_of_nonneg_right h (by positivity)
      push_cast
      exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (r:ℝ)+X^2)).trans_eq
        (by ring)

end SpectralChen.LargeSieve
end
end

-- FixedDyadic.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset Real
open scoped Classical

theorem finite_fourth {α : Type*} (s : Finset α) (b : α → ℂ) :
    ‖∑ i ∈ s, b i‖^4 ≤ (s.card:ℝ)^3 * ∑ i ∈ s, ‖b i‖^4 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖b i‖^2)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, ← pow_mul] at h
  calc
    _ = (‖∑ i ∈ s, b i‖^2)^2 := by ring
    _ ≤ ((s.card:ℝ) * ∑ i ∈ s, ‖b i‖^2)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) (finite_cauchy s b) 2
    _ ≤ _ := by
      rw [mul_pow, show (s.card:ℝ)^3 = (s.card:ℝ)^2*s.card by ring, mul_assoc]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem fourth_blocks {α β : Type*} (s : Finset α) (t : Finset β)
    (b : α → β → ℂ) {C : ℝ}
    (h : ∀ i ∈ s, (∑ j ∈ t, ‖b i j‖^4) ≤ C) :
    (∑ j ∈ t, ‖∑ i ∈ s, b i j‖^4) ≤ (s.card:ℝ)^4 * C := by
  refine (sum_le_sum (fun j (_ : j ∈ t) => finite_fourth s (fun i => b i j))).trans ?_
  rw [← mul_sum, sum_comm, pow_succ _ 3, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((sum_le_sum h).trans_eq (by rw [sum_const, nsmul_eq_mul]))
    (by positivity)

theorem geometric_scale {r X T : ℝ} (hr : 0 < r) (hX : 0 < X)
    (hT : 0 < T) (hx : r ≤ X^2) :
    (r+(2*T)^2)*(2*T)^2*min X (r/T)^4 ≤ 20 * r^3 * X^2 := by
  let A := min X (r/T)
  have ha : 0 ≤ A := by unfold A; positivity
  have ht : T*A ≤ r := by
    rw [mul_comm]
    exact (le_div_iff₀ hT).mp (min_le_right _ _)
  have hb : T*A^2 ≤ r*X := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul ht (min_le_left _ _) ha hr.le
  calc
    _ = 4*r*(T*A^2)^2 + 16*(T*A)^4 := by unfold A; ring
    _ ≤ 4*r*(r*X)^2 + 16*r^4 := by gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ r^3 by positivity)]

def frequencyLoss (r : ℕ) := (1+Real.log ((2*(r:ℝ))^2))^4

theorem dyadic_fourth (r : ℕ) [NeZero r] (s : Finset ℕ) (a : ℕ → ℂ)
    {X : ℝ} (hX : 0 < X) (hx : (r:ℝ) ≤ X^2) {T : ℕ} (hT : 0 < T) (ht : T ≤ r)
    (hs : s ⊆ Ico T (2*T)) (ha : ∀ j ∈ s, ‖a j‖ ≤ X ∧ ‖a j‖ ≤ (r:ℝ)/j) :
    (∑ χ ∈ primitiveChars r, ‖twisted s a χ‖^4) ≤
    20*(r:ℝ)^3*X^2*frequencyLoss r := by
  have hs' : s ⊆ Icc 1 (2*T) := fun j h => mem_Icc.mpr
    ⟨hT.trans_le (mem_Ico.mp (hs h)).1, (mem_Ico.mp (hs h)).2.le⟩
  have ha' : ∀ j ∈ s, ‖a j‖ ≤ min X ((r:ℝ)/T) := by
    intro j hj
    exact le_min (ha _ hj).1 ((ha _ hj).2.trans (div_le_div_of_nonneg_left
      (by positivity) (by positivity) (by exact_mod_cast (mem_Ico.mp (hs hj)).1)))
  have hdiv := fourpoly r s a hs' ha'
  push_cast at hdiv
  have hr : 0 < (r:ℝ) := by exact_mod_cast NeZero.pos r
  have hlog : (1+Real.log ((2*(T:ℝ))^2))^4 ≤ frequencyLoss r := by
    have hu : 1 ≤ (T:ℝ) := by exact_mod_cast hT
    have hp : 0 ≤ Real.log ((2*(T:ℝ))^2) := log_nonneg (one_le_pow₀ (by linarith))
    unfold frequencyLoss
    gcongr
  refine hdiv.trans ?_
  rw [mul_right_comm _ ((1+Real.log ((2*(T:ℝ))^2))^4)]
  exact mul_le_mul (geometric_scale hr hX (by positivity) hx) hlog
    (by positivity) (by positivity)

def dyadicLoss (r : ℕ) := (((Nat.log 2 r : ℕ):ℝ)+1)^4 * frequencyLoss r

theorem four_geometric (r : ℕ) [NeZero r] (s : Finset ℕ) (a : ℕ → ℂ)
    {X : ℝ} (hX : 0 < X) (hx : (r:ℝ) ≤ X^2)
    (hs : s ⊆ Icc 1 r) (ha : ∀ j ∈ s, ‖a j‖ ≤ X ∧ ‖a j‖ ≤ (r:ℝ)/j) :
    (∑ χ ∈ primitiveChars r, ‖twisted s a χ‖^4) ≤
    20*(r:ℝ)^3*X^2*dyadicLoss r := by
  let L := range (Nat.log 2 r + 1)
  let B (k : ℕ) := s.filter (fun j => Nat.log 2 j = k)
  have hm : ∀ j ∈ s, Nat.log 2 j ∈ L := fun j hj =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp (hs hj)).2))
  have hp (k : ℕ) (hk : k ∈ L) : 2^k ≤ r :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ (mem_range.mp hk))).trans
      (Nat.pow_log_le_self 2 (NeZero.ne r))
  have hB (k : ℕ) : B k ⊆ Ico (2^k) (2*2^k) := by
    intro j hj
    obtain ⟨hj',rfl⟩ := mem_filter.mp hj
    exact mem_Ico.mpr ⟨Nat.pow_log_le_self _ (Nat.ne_of_gt (mem_Icc.mp (hs hj')).1),
      by rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by decide) _⟩
  have he (χ : DirichletCharacter ℂ r) :
      twisted s a χ = ∑ k ∈ L, twisted (B k) a χ :=
    (sum_fiberwise_of_maps_to (g:=Nat.log 2) hm (fun j => a j * χ j)).symm
  simp_rw [he]
  have h := fourth_blocks L (primitiveChars r) (fun k χ => twisted (B k) a χ)
    (fun k hk => dyadic_fourth r (B k) a hX hx (by positivity) (hp k hk) (hB k)
      (fun j hj => ha j (mem_filter.mp hj).1))
  exact h.trans_eq (by simp only [L, card_range, Nat.cast_add, Nat.cast_one, dyadicLoss]; ring)

end SpectralChen.LargeSieve
end
end

-- CharacterConductor.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open DirichletCharacter
variable {r q : ℕ} [NeZero q]

omit [NeZero q] in
theorem induced_nat (ξ : DirichletCharacter ℂ r) {l : ℕ} (h : q = r*l)
    (n : ℕ) : changeLevel (show r ∣ q from ⟨l,h⟩) ξ (n : ZMod q) =
      if n.Coprime l then ξ n else 0 := by
  have hd : r ∣ q := ⟨l,h⟩
  by_cases hq : n.Coprime q
  · have hl : n.Coprime l := (Nat.coprime_mul_iff_right.mp (h ▸ hq : n.Coprime (r*l))).2
    have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr hq
    rw [ite_eq_left hl]
    have he := changeLevel_eq_cast_of_dvd ξ hd hu.unit
    rw [IsUnit.unit_spec, ZMod.cast_natCast hd] at he
    exact he
  · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hq)]
    split_ifs with hl
    · have hr : ¬n.Coprime r := fun hr =>
        hq (by rw [h]; exact Nat.coprime_mul_iff_right.mpr ⟨hr, hl⟩)
      exact (MulChar.map_nonunit ξ (mt (ZMod.isUnit_iff_coprime _ _).mp hr)).symm
    · rfl

theorem conductor_decomposition (χ : DirichletCharacter ℂ q) :
    0 < χ.conductor ∧ χ.conductor ∣ q ∧ χ.primitiveCharacter.IsPrimitive ∧
    (χ.primitiveCharacter = 1 ↔ χ = 1) ∧
    ∀ n : ℕ, χ n =
      if n.Coprime (q / χ.conductor) then χ.primitiveCharacter n else 0 := by
  refine ⟨Nat.pos_of_ne_zero χ.conductor_ne_zero, χ.conductor_dvd_level,
    χ.primitiveCharacter_isPrimitive, ?_, ?_⟩
  · rw [← changeLevel_eq_one_iff χ.conductor_dvd_level, changeLevel_primitiveCharacter]
  · intro n
    have he := induced_nat χ.primitiveCharacter (Nat.mul_div_cancel' χ.conductor_dvd_level).symm n
    rwa [changeLevel_primitiveCharacter] at he

theorem induced_conductor (ξ : DirichletCharacter ℂ r) (hξ : ξ.IsPrimitive) (h : r ∣ q) :
    (changeLevel h ξ).conductor = r := by
  rw [conductor_changeLevel]
  exact hξ

theorem conductor_sum {M : Type*} [AddCommMonoid M] (F : DirichletCharacter ℂ q → M) :
    (∑ χ, F χ) = ∑ d ∈ q.divisors.attach, ∑ ξ ∈ primitiveChars d.val,
      F (changeLevel (Nat.dvd_of_mem_divisors d.property) ξ) := by
  classical
  have hc (χ : DirichletCharacter ℂ q) : χ.conductor ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne q⟩
  calc
    _ = ∑ χ, ∑ d ∈ q.divisors.attach,
        if d.val = χ.conductor then F χ else 0 := by
      apply Finset.sum_congr rfl
      intro χ _
      let d : {x // x ∈ q.divisors} := ⟨χ.conductor, hc χ⟩
      have he (k : {x // x ∈ q.divisors}) : k.val = χ.conductor ↔ k = d :=
        ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
      simp [he]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      have hd := Nat.dvd_of_mem_divisors d.property
      rw [← Finset.sum_filter]
      symm
      apply Finset.sum_bij (fun ξ _ => changeLevel hd ξ)
      · intro ξ hξ
        have hp : ξ.IsPrimitive := (Finset.mem_filter.mp hξ).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (induced_conductor ξ hp hd).symm⟩
      · exact fun _ _ _ _ he => changeLevel_injective hd he
      · intro χ hχ
        have he := (Finset.mem_filter.mp hχ).2
        obtain ⟨d,hd'⟩ := d
        dsimp only at he
        subst d
        exact ⟨χ.primitiveCharacter, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          χ.primitiveCharacter_isPrimitive⟩, χ.changeLevel_primitiveCharacter⟩
      · exact fun _ _ => rfl

end SpectralChen.LargeSieve
end
end

-- CharacterInterval.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Real Finset
open scoped ComplexConjugate
variable {r : ℕ} [NeZero r]

theorem chord_bound {j : ℕ} (hj : j < r) :
    (4:ℝ) * (min j (r-j) : ℕ) / r ≤ ‖ZMod.stdAddChar (j : ZMod r) - 1‖ := by
  have hj' : (j:ℝ) ≤ r := by exact_mod_cast hj.le
  have hr : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  have hc := ZMod.stdAddChar_coe (N := r) (j:ℤ)
  push_cast at hc
  rw [hc, show 2 * (π:ℂ) * Complex.I * (j:ℂ) / r =
     Complex.I * ((2 * π * j / r : ℝ) : ℂ) by push_cast; ring,
     Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  rw [Nat.cast_min, Nat.cast_sub hj.le]
  rcases le_total (j:ℝ) (r-j) with h | h
  · rw [min_eq_left h]
    have hs := Real.le_sin_mul (x := 2 * j / r) (by positivity)
      ((div_le_one hr).mpr (by linarith))
    rw [show π / 2 * (2 * j / r) = 2 * π * j / r / 2 by ring] at hs
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
    exact le_of_eq (by ring)
  · rw [min_eq_right h]
    have hs := Real.le_sin_mul (x := 2 * (r - j) / r)
      (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hj')) hr.le)
      ((div_le_one hr).mpr (by linarith))
    rw [show π / 2 * (2 * (r - j) / r) = π - 2 * π * j / r / 2 by
      field_simp, Real.sin_pi_sub] at hs
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
    exact le_of_eq (by ring)

def geometricCap (r j : ℕ) : ℝ := (r:ℝ) / (2 * (min j (r-j) : ℕ))

theorem geometric_interval {j : ℕ} (hj : j ∈ Ico 1 r) {m n : ℕ} (hmn : m ≤ n) :
    ‖additiveImage r (Ico m n) (fun _ => 1) j‖ ≤ geometricCap r j := by
  obtain ⟨hj₀,hj₁⟩ := mem_Ico.mp hj
  let z := ZMod.stdAddChar (j : ZMod r)
  have hz : ‖z‖ = 1 := by simp [z, ZMod.stdAddChar_apply]
  have hmin : 0 < min j (r-j) := by omega
  have hr : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  have hm : (0:ℝ) < (min j (r-j) : ℕ) := by exact_mod_cast hmin
  simp only [additiveImage, one_mul, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  have hb : ‖∑ i ∈ Ico m n, z^i‖ * (4 * (min j (r-j) : ℕ) / r) ≤ 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (chord_bound hj₁) (norm_nonneg _)) ?_
    change ‖∑ i ∈ Ico m n, z^i‖ * ‖z-1‖ ≤ _
    rw [← norm_mul, geom_sum_Ico_mul _ hmn]
    refine (norm_sub_le _ _).trans ?_
    simp [norm_pow, hz]
    norm_num
  unfold geometricCap
  apply (le_div_iff₀ (by positivity)).mpr
  rw [← mul_div_assoc, div_le_iff₀ hr] at hb
  change ‖∑ i ∈ Ico m n, z^i‖ * _ ≤ _
  linarith

theorem sum_geometricCap (r : ℕ) :
    ∑ j ∈ Ico 1 r, geometricCap r j ≤ (r:ℝ) * (1 + log r) := by
  have hi : ∑ j ∈ Ico 1 r, ((r-j : ℕ):ℝ)⁻¹ = ∑ j ∈ Ico 1 r, (j:ℝ)⁻¹ := by
    apply sum_bij (fun i _ => r-i)
    · intro i h; simp only [mem_Ico] at h ⊢; omega
    · intro i h j k he; simp only [mem_Ico] at h k; omega
    · intro i h
      refine ⟨r-i, ?_, ?_⟩ <;> simp only [mem_Ico] at h ⊢ <;> omega
    · exact fun _ _ => rfl
  have hh : ∑ j ∈ Ico 1 r, (j:ℝ)⁻¹ ≤ 1 + log r := by
    have h := harmonic_le_one_add_log r
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
    exact le_trans (sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self
      (fun _ _ _ => by positivity)) h
  calc
    _ ≤ ∑ j ∈ Ico 1 r, (r:ℝ)/2 * ((j:ℝ)⁻¹ + ((r-j : ℕ):ℝ)⁻¹) := by
      refine sum_le_sum fun j _ => ?_
      unfold geometricCap
      rw [← div_div, div_eq_mul_inv _ ((min _ _ : ℕ) : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases min_choice j (r-j) with h | h <;> rw [h]
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity)
    _ = (r:ℝ) * ∑ j ∈ Ico 1 r, (j:ℝ)⁻¹ := by
      rw [← mul_sum, sum_add_distrib, hi]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

theorem primitive_interval_geometric {χ : DirichletCharacter ℂ r}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {m n : ℕ} (hmn : m ≤ n) :
    ‖∑ i ∈ Ico m n, χ i‖ * √(r:ℝ) ≤ ∑ j ∈ Ico 1 r, geometricCap r j := by
  have hr : r ≠ 1 := fun e => hne (DirichletCharacter.level_one' χ e)
  let _ : Nontrivial (ZMod r) := ZMod.nontrivial_iff.mpr hr
  have hg : √(r:ℝ) = ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ := by
    rw [← gauss_norm_sq hχ.inv, Real.sqrt_sq (norm_nonneg _)]
  have ht : (∑ i ∈ Ico m n, χ i) = twisted (Ico m n) (fun _ => 1) χ := by
    simp [twisted]
  rw [hg, ht, ← norm_mul, ← primitive_transform hχ, charCoeff]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum_of_injOn ZMod.val (ZMod.val_injective r).injOn
  · intro j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    have hu := (mem_filter.mp ha).2
    exact mem_Ico.mpr ⟨ZMod.val_pos.mpr hu.ne_zero, a.val_lt⟩
  · intro a ha
    have hu := (mem_filter.mp ha).2
    have he := geometric_interval (r := r) (j := a.val)
      (mem_Ico.mpr ⟨ZMod.val_pos.mpr hu.ne_zero, a.val_lt⟩) hmn
    rw [ZMod.natCast_zmod_val] at he
    rw [norm_mul, RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one a)).trans he
  · intro j _ _; unfold geometricCap; positivity

theorem primitive_interval {χ : DirichletCharacter ℂ r}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (m n : ℕ) :
    ‖∑ i ∈ Ico m n, χ i‖ ≤ √(r:ℝ) * (1 + log r) := by
  have hr : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  rcases le_total m n with h | h
  · apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hr)
    rw [mul_right_comm (√(r:ℝ)), Real.mul_self_sqrt hr.le]
    exact (primitive_interval_geometric hχ hne h).trans (sum_geometricCap r)
  · rw [Ico_eq_empty_of_le h, sum_empty, norm_zero]
    have hl : 0 ≤ log r := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ r))
    positivity

end SpectralChen.LargeSieve
end
end

-- FixedFrequency.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset Real
open scoped ComplexConjugate Classical
variable {r : ℕ} [NeZero r]

theorem charCoeff_positive (hr : 1 < r) (f : ZMod r → ℂ)
    (χ : DirichletCharacter ℂ r) :
    conj (charCoeff f χ) =
      ∑ i ∈ Ico 1 r, χ i * conj (f i) := by
  let _ : Nontrivial (ZMod r) := ZMod.nontrivial_iff.mpr hr.ne'
  unfold charCoeff residues
  rw [sum_filter_of_ne (by
    intro a _ h
    by_contra ha
    exact h (by simp [MulChar.map_nonunit χ ha]))]
  have hsub : (∑ a : ZMod r, conj (χ a) * f a) =
      ∑ a : ZMod r with a ≠ 0, conj (χ a) * f a := by
    symm
    apply sum_filter_of_ne
    intro a _ ha h0
    exact ha (by rw [h0, MulChar.map_nonunit χ (by simp)]; simp)
  rw [hsub, map_sum]
  apply sum_bij (fun a _ => a.val)
  · intro a ha
    exact mem_Ico.mpr ⟨ZMod.val_pos.mpr (mem_filter.mp ha).2,a.val_lt⟩
  · exact fun _ _ _ _ h => ZMod.val_injective _ h
  · intro i hi
    have hi' := mem_Ico.mp hi
    have hv := ZMod.val_natCast_of_lt hi'.2
    exact ⟨i,mem_filter.mpr ⟨mem_univ _, ZMod.val_pos.mp (by rw [hv]; exact hi'.1)⟩,hv⟩
  · intro a _
    rw [map_mul, starRingEnd_self_apply, ZMod.natCast_zmod_val]

theorem signed_frequencies (hr : 1 < r) (f : ZMod r → ℂ)
    (χ : DirichletCharacter ℂ r) :
    conj (charCoeff f χ) =
      twisted (Ico 1 (r/2+1)) (fun i => conj (f i)) χ +
      χ (-1) * twisted (Ico 1 ((r-1)/2+1)) (fun i => conj (f (-i))) χ := by
  rw [charCoeff_positive hr, ← sum_Ico_consecutive _ (show 1 ≤ r/2+1 by omega)
    (show r/2+1 ≤ r by omega), twisted, twisted, mul_sum]
  congr 1
  · exact sum_congr rfl (fun _ _ => mul_comm _ _)
  · symm
    apply sum_bij (fun i _ => r-i)
    · intro i hi
      simp only [mem_Ico] at hi ⊢
      omega
    · intro i hi j hj he
      simp only [mem_Ico] at hi hj
      omega
    · intro j hj
      refine ⟨r-j, ?_, ?_⟩ <;> simp only [mem_Ico] at hj ⊢ <;> omega
    · intro i hi
      have hii := mem_Ico.mp hi
      rw [Nat.cast_sub (show i ≤ r by omega), ZMod.natCast_self, zero_sub,
        ← neg_one_mul (i : ZMod r), map_mul]
      ring

theorem interval_frequency_neg (r : ℕ) [NeZero r] (s : Finset ℕ) (x : ZMod r) :
    additiveImage r s (fun _ => 1) (-x) = conj (additiveImage r s (fun _ => 1) x) := by
  simp only [additiveImage, one_mul, mul_neg, AddChar.map_neg_eq_conj, map_sum]

theorem interval_frequency_bound {m n j : ℕ} (hmn : m ≤ n)
    (hj : j ∈ Ico 1 (r/2+1)) {X : ℝ} (hX : ((n-m:ℕ):ℝ) ≤ X) :
    ‖additiveImage r (Ico m n) (fun _ => 1) j‖ ≤ X ∧
    ‖additiveImage r (Ico m n) (fun _ => 1) j‖ ≤ (r:ℝ)/j := by
  obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
  constructor
  · refine (norm_sum_le _ _).trans ?_
    simpa [ZMod.stdAddChar_apply] using hX
  · have hg := geometric_interval (r:=r) (j:=j) (mem_Ico.mpr ⟨hj₁,by omega⟩) hmn
    rw [geometricCap, min_eq_left (show j ≤ r-j by omega)] at hg
    exact hg.trans (div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast (show 0 < j from hj₁)) (by linarith))

theorem fourth_add_bound (a b : ℂ) :
    ‖a+b‖^4 ≤ 8*(‖a‖^4+‖b‖^4) := by
  have h : ‖a+b‖^2 ≤ 2 * (‖a‖^2 + ‖b‖^2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      (by nlinarith [sq_nonneg (‖a‖-‖b‖)])
  rw [show ‖a+b‖^4 = (‖a+b‖^2)^2 by ring]
  exact (pow_le_pow_left₀ (sq_nonneg _) h 2).trans
    (by nlinarith [sq_nonneg (‖a‖^2-‖b‖^2)])

theorem transformed_fourth (hr : 1 < r) {m n : ℕ} (hmn : m ≤ n)
    {X : ℝ} (hX : 0 < X) (hx : (r:ℝ) ≤ X^2) (hlen : ((n-m:ℕ):ℝ) ≤ X) :
    (∑ χ ∈ primitiveChars r, ‖charCoeff (additiveImage r (Ico m n) (fun _ => 1)) χ‖^4) ≤
    320*(r:ℝ)^3*X^2*dyadicLoss r := by
  let f := additiveImage r (Ico m n) (fun _ => 1)
  let A := Ico 1 (r/2+1)
  let B := Ico 1 ((r-1)/2+1)
  let p (i : ℕ) := conj (f i)
  let q (i : ℕ) := conj (f (-(i : ZMod r)))
  have hs : A ⊆ Icc 1 r := by
    intro i hi
    simp only [A, mem_Ico, mem_Icc] at hi ⊢
    omega
  have ht : B ⊆ A := by
    intro i hi
    simp only [A, B, mem_Ico] at hi ⊢
    omega
  have hp := four_geometric r A p hX hx hs (by
    intro i hi
    simpa only [p, f, RCLike.norm_conj] using interval_frequency_bound hmn hi hlen)
  have hq := four_geometric r B q hX hx (ht.trans hs) (by
    intro i hi
    simpa only [q, f, interval_frequency_neg, RCLike.norm_conj] using
      interval_frequency_bound hmn (ht hi) hlen)
  calc
    _ ≤ ∑ χ ∈ primitiveChars r, 8*(‖twisted A p χ‖^4 + ‖twisted B q χ‖^4) := by
      refine sum_le_sum fun χ _ => ?_
      rw [← RCLike.norm_conj, signed_frequencies hr]
      refine (fourth_add_bound _ _).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply add_le_add le_rfl
      rw [norm_mul]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)) 4
    _ ≤ _ := by rw [← mul_sum, sum_add_distrib]; linarith

end SpectralChen.LargeSieve
end
end

-- CharacterInduced.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset ArithmeticFunction DirichletCharacter
open scoped ArithmeticFunction.Moebius
variable {q r l : ℕ}

theorem coprime_sum {l : ℕ} (hl : l ≠ 0) (n : ℕ) :
    (∑ d ∈ l.divisors with d ∣ n, (μ d : ℂ)) =
      if n.Coprime l then 1 else 0 := by
  have hgcd : Nat.gcd n l ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_right n (Nat.pos_of_ne_zero hl))
  have hs : (l.divisors.filter fun d => d ∣ n) = (Nat.gcd n l).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    tauto
  have hμ : (μ : ArithmeticFunction ℂ) * zeta = 1 := by
    rw [mul_comm, coe_zeta_mul_coe_moebius]
  simp only [hs, Nat.coprime_iff_gcd_eq_one]
  rw [← ArithmeticFunction.one_apply, ← hμ,
    coe_mul_zeta_apply]
  rfl

theorem sum_on_multiples (ξ : DirichletCharacter ℂ r) {d : ℕ} (hd : 0 < d) (m n : ℕ) :
    (∑ i ∈ Ioc m n with d ∣ i, ξ i) =
      ξ d * ∑ j ∈ Ioc (m/d) (n/d), ξ j := by
  rw [Finset.mul_sum]
  symm
  apply sum_bij (fun j _ => j*d)
  · intro j hj
    obtain ⟨hm,hn⟩ := mem_Ioc.mp hj
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mp hm,
      (Nat.le_div_iff_mul_le hd).mp hn⟩, dvd_mul_left _ _⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hd h
  · intro i hi
    obtain ⟨hi,hdi⟩ := mem_filter.mp hi
    obtain ⟨hm,hn⟩ := mem_Ioc.mp hi
    refine ⟨i/d, mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr ?_, Nat.div_le_div_right hn⟩,
      Nat.div_mul_cancel hdi⟩
    rwa [Nat.div_mul_cancel hdi]
  · intro j _
    rw [Nat.cast_mul, map_mul, mul_comm]

theorem induced_interval_eq (ξ : DirichletCharacter ℂ r) (hl : l ≠ 0) (h : q = r*l)
    (m n : ℕ) :
    (∑ i ∈ Ioc m n, changeLevel (show r ∣ q from ⟨l,h⟩) ξ i) =
      ∑ d ∈ l.divisors, (μ d : ℂ) * (ξ d * ∑ j ∈ Ioc (m/d) (n/d), ξ j) := by
  calc
    _ = ∑ i ∈ Ioc m n, ∑ d ∈ l.divisors, if d ∣ i then (μ d : ℂ) * ξ i else 0 := by
      apply sum_congr rfl
      intro i _
      rw [induced_nat ξ h, ← sum_filter, ← sum_mul, coprime_sum hl i]
      split <;> simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter, ← mul_sum, sum_on_multiples ξ (Nat.pos_of_mem_divisors hd)]

theorem induced_interval [NeZero q] {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) (m n : ℕ) :
    ‖∑ i ∈ Ioc m n, χ i‖ ≤
      ((q / χ.conductor).divisors.card : ℝ) *
         (Real.sqrt χ.conductor * (1 + Real.log χ.conductor)) := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ξ := χ.primitiveCharacter
  let l := q / χ.conductor
  have h : q = χ.conductor * l := (Nat.mul_div_cancel' χ.conductor_dvd_level).symm
  have hl : l ≠ 0 := by
    intro he
    exact NeZero.ne q (by rw [h, he, mul_zero])
  have hi := induced_interval_eq ξ hl h m n
  unfold ξ at hi
  rw [changeLevel_primitiveCharacter] at hi
  rw [hi]
  refine (norm_sum_le _ _).trans ?_
  have hnξ : ξ ≠ 1 := mt (conductor_decomposition χ).2.2.2.1.mp hne
  let B := Real.sqrt χ.conductor * (1 + Real.log χ.conductor)
  calc
    _ ≤ ∑ _ ∈ l.divisors, B := by
      apply sum_le_sum
      intro d _
      rw [norm_mul, norm_mul]
      have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        simpa using (show |((μ d : ℤ) : ℝ)| ≤ 1 by exact_mod_cast (abs_moebius_le_one (n:=d)))
      refine le_trans (mul_le_of_le_one_left (by positivity) hμ) ?_
      refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (ξ.norm_le_one _)) ?_
      have he : Ioc (m/d) (n/d) = Ico (m/d+1) (n/d+1) := by
        ext i; simp only [mem_Ioc,mem_Ico]; omega
      rw [he]
      exact primitive_interval χ.primitiveCharacter_isPrimitive hnξ _ _
    _ = _ := by simp [l,B]

end SpectralChen.LargeSieve
end
end

-- FixedInterval.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius Classical
variable {r : ℕ} [NeZero r]

theorem four_long (hr : 1 < r) {m n : ℕ} (hmn : m ≤ n)
    {X : ℝ} (hX : 0 < X) (hx : (r:ℝ) ≤ X^2) (hlen : ((n-m:ℕ):ℝ) ≤ X) :
    (∑ χ ∈ primitiveChars r, ‖∑ i ∈ Ico m n, χ i‖^4) ≤
    320*(r:ℝ)*X^2*dyadicLoss r := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast NeZero.pos r
  apply le_of_mul_le_mul_right _ (show 0 < (r:ℝ)^2 by positivity)
  calc
    _ = ∑ χ ∈ primitiveChars r, ‖charCoeff (additiveImage r (Ico m n)
        (fun _ => 1)) χ‖^4 := by
      rw [sum_mul]
      refine sum_congr rfl fun χ hχ => ?_
      have hp : χ.IsPrimitive := (mem_filter.mp hχ).2
      rw [primitive_transform hp, norm_mul, mul_pow, show 4 = 2*2 by rfl,
        pow_mul ‖gaussSum χ⁻¹ ZMod.stdAddChar‖, gauss_norm_sq hp.inv]
      simp [twisted]
    _ ≤ _ := (transformed_fourth hr hmn hX hx hlen).trans_eq (by ring)

theorem four_short (hr : 1 < r) {X : ℕ} (hX : 0 < X) (hx : (X:ℝ)^2 ≤ r)
    (s : Finset ℕ) (hs : s ⊆ Icc 1 X) :
    (∑ χ ∈ primitiveChars r, ‖∑ i ∈ s, χ i‖^4) ≤
    320*(r:ℝ)*(X:ℝ)^2*dyadicLoss r := by
  have hb := fourpoly r s (fun _ => 1) hs (A:=1) (by simp)
  simp only [twisted, one_mul, one_pow, mul_one] at hb
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr.le
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hlog : (1+log ((X:ℝ)^2))^4 ≤ dyadicLoss r := by
    have hn : 0 ≤ log ((X:ℝ)^2) := log_nonneg (one_le_pow₀ hx')
    unfold dyadicLoss frequencyLoss
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by simp)))
    have hle : (X:ℝ)^2 ≤ (2*r:ℝ)^2 := by nlinarith
    exact pow_le_pow_left₀ (by positivity) (add_le_add_right (log_le_log (by positivity) hle) _) 4
  exact hb.trans (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith :
    (r:ℝ)+X^2 ≤ 320*r) (sq_nonneg _)) hlog (by positivity) (by positivity))

theorem four_interval (hr : 1 < r) {m n X : ℕ} (hmn : m ≤ n) (hn : n ≤ X) (hX : 0 < X) :
    (∑ χ ∈ primitiveChars r, ‖∑ i ∈ Ioc m n, χ i‖^4) ≤
    320*(r:ℝ)*(X:ℝ)^2*dyadicLoss r := by
  rcases le_total ((X:ℝ)^2) r with h|h
  · exact four_short hr hX h _ (by intro i hi; simp only [mem_Ioc, mem_Icc] at hi ⊢; omega)
  · have he : Ioc m n = Ico (m+1) (n+1) := by ext i; simp only [mem_Ioc,mem_Ico]; omega
    rw [he]
    exact four_long hr (by omega) (by positivity) h (by norm_cast; omega)

omit [NeZero r] in
theorem coprime_interval_eq (χ : DirichletCharacter ℂ r) {N : ℕ} (hN : N ≠ 0) (m n : ℕ) :
    (∑ i ∈ Ioc m n with i.Coprime N, χ i) =
      ∑ d ∈ N.divisors, (μ d : ℂ) * (χ d * ∑ j ∈ Ioc (m/d) (n/d), χ j) := by
  calc
    _ = ∑ i ∈ Ioc m n, ∑ d ∈ N.divisors, if d ∣ i then (μ d : ℂ) * χ i else 0 := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter, ← sum_mul, coprime_sum hN i]
      split <;> simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_filter, ← mul_sum, sum_on_multiples χ (Nat.pos_of_mem_divisors hd)]

theorem fourint (hr : 1 < r) {N : ℕ} (hN : N ≠ 0) {m n X : ℕ}
    (hmn : m ≤ n) (hn : n ≤ X) (hX : 0 < X) :
    (∑ χ ∈ primitiveChars r, ‖∑ i ∈ Ioc m n with i.Coprime N, χ i‖^4) ≤
    tau N ^ 4 * (320*(r:ℝ)*(X:ℝ)^2*dyadicLoss r) := by
  simp_rw [coprime_interval_eq _ hN]
  refine fourth_blocks N.divisors (primitiveChars r)
    (fun d χ => (μ d : ℂ) * (χ d * ∑ j ∈ Ioc (m/d) (n/d), χ j)) ?_
  intro d _
  refine le_trans ?_ (four_interval hr (Nat.div_le_div_right hmn : m/d ≤ n/d)
    ((Nat.div_le_self n d).trans hn) hX)
  refine sum_le_sum fun χ _ => ?_
  have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    simpa using (show |((μ d : ℤ) : ℝ)| ≤ 1 by exact_mod_cast (abs_moebius_le_one (n:=d)))
  rw [norm_mul, norm_mul]
  exact pow_le_pow_left₀ (by positivity)
    ((mul_le_of_le_one_left (by positivity) hμ).trans
      (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _))) 4

end SpectralChen.LargeSieve
end
end

-- FixedSubpower.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset Filter Real

theorem log_loss_eventually (k : ℕ) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (C*(1+log N))^k ≤ (N:ℝ)^ε := by
  have h := (isLittleO_log_rpow_rpow_atTop (k:ℝ) hε).bound
    (show 0 < ((2*C)^k)⁻¹ by positivity)
  have hlog := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, hlog] with N hN hL
  change 1 ≤ log N at hL
  have hp : 0 ≤ log N := by linarith
  simp only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hp _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] at hN
  calc
    _ ≤ (2*C*log N)^k := pow_le_pow_left₀ (by positivity) (by nlinarith) _
    _ ≤ _ := by
      rw [mul_pow]
      exact (le_inv_mul_iff₀ (by positivity)).mp hN

theorem tau_subpower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, 1 ≤ n → n ≤ N → tau n ≤ (N:ℝ)^ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ε)
  have hk' : 0 < k := by exact_mod_cast (lt_trans (by positivity : 0 < 2/ε) hk)
  have he : 2 ≤ ε*k := by rw [mul_comm]; exact ((div_lt_iff₀ hε).mp hk).le
  filter_upwards [log_loss_eventually (2^k) (C:=1) (ε:=1) one_pos one_pos,
    eventually_ge_atTop 1] with N hN hN₁
  rw [one_mul, Real.rpow_one] at hN
  intro n hn hn'
  apply (pow_le_pow_iff_left₀ (tau_nonneg n) (by positivity) hk'.ne').mp
  calc
    _ ≤ ∑ i ∈ Icc 1 N, tau i ^ k := single_le_sum
      (fun i _ => pow_nonneg (tau_nonneg i) k) (mem_Icc.mpr ⟨hn,hn'⟩)
    _ ≤ N * (1 + log N)^(2^k) := tau_moment N k
    _ ≤ (N:ℝ)^2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hN (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast _ 2]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN₁) (by simpa using he)

def logScale := 2 + (log 2)⁻¹ + 2*log 2

theorem logScale_pos : 0 < logScale := by
  have h : 0 < log 2 := log_pos (by norm_num)
  unfold logScale
  positivity

theorem logScale_bound {N X : ℕ} (hN : 1 ≤ N) (hX : 1 ≤ X) (hx : X ≤ 2*N) :
    1+log ((X:ℝ)^2) ≤ logScale*(1+log N) := by
  have h : 0 < log 2 := log_pos (by norm_num)
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hL := log_nonneg hN'
  have ht := log_le_log (by positivity : 0 < (X:ℝ)) (show (X:ℝ) ≤ 2*N by exact_mod_cast hx)
  rw [log_mul (by norm_num) (by positivity)] at ht
  rw [log_pow, Nat.cast_ofNat]
  unfold logScale
  have hi : 0 < (log 2)⁻¹ := by positivity
  nlinarith

theorem dyadicLoss_nonneg (r : ℕ) : 0 ≤ dyadicLoss r := by
  unfold dyadicLoss frequencyLoss
  positivity

theorem dyadicLoss_bound {N r : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N) :
    dyadicLoss r ≤ (logScale*(1+log N))^8 := by
  have h : 0 < log 2 := log_pos (by norm_num)
  have hN : 1 ≤ N := hr.trans hrN
  have hL := log_nonneg (show 1 ≤ (N:ℝ) by exact_mod_cast hN)
  have ht := log_le_log (by positivity : 0 < (r:ℝ)) (show (r:ℝ) ≤ N by exact_mod_cast hrN)
  have h₁ : ((Nat.log 2 r : ℕ):ℝ)+1 ≤ logScale*(1+log N) := by
    have hb := Real.natLog_le_logb r 2
    rw [logb, div_eq_mul_inv, Nat.cast_ofNat] at hb
    unfold logScale
    have hi : 0 < (log 2)⁻¹ := by positivity
    nlinarith
  have h₂ := logScale_bound hN (X:=2*r) (by omega) (by omega)
  push_cast at h₂
  have h₃ : 0 ≤ log ((2*(r:ℝ))^2) :=
    log_nonneg (one_le_pow₀ (by have : 1 ≤ (r:ℝ) := (by exact_mod_cast hr); linarith))
  unfold dyadicLoss frequencyLoss
  rw [show 8 = 4+4 by rfl, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ _)
    (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity) (by positivity)

theorem fourint_subpower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, [NeZero r] → 1 < r → r ≤ N →
      ∀ m n X : ℕ, m ≤ n → n ≤ X → 0 < X →
      (∑ χ ∈ primitiveChars r, ‖∑ i ∈ Ioc m n with i.Coprime N, χ i‖^4) ≤
        320*(r:ℝ)*(X:ℝ)^2*(N:ℝ)^ε := by
  filter_upwards [eventually_ge_atTop 1, tau_subpower (show 0 < ε/8 by positivity),
    log_loss_eventually 8 logScale_pos (show 0 < ε/2 by positivity)] with N hN ht hl
  intro r _ hr hrN m n X hmn hn hX
  refine (fourint hr (by omega : N ≠ 0) hmn hn hX).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul (pow_le_pow_left₀ (tau_nonneg N) (ht N hN le_rfl) 4)
    ((dyadicLoss_bound hr.le hrN).trans hl) (dyadicLoss_nonneg _) (by positivity)).trans_eq ?_
  rw [← rpow_natCast _ 4, ← rpow_mul (by positivity), ← rpow_add (by positivity)]
  congr 1
  push_cast
  ring

theorem fourpoly_subpower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (r : ℕ) [NeZero r] (X : ℕ) (s : Finset ℕ) (a : ℕ → ℂ),
      1 ≤ X → X ≤ 2*N → s ⊆ Icc 1 X → (∀ i ∈ s, ‖a i‖ ≤ (N:ℝ)^(ε/8)) →
      (∑ χ ∈ primitiveChars r, ‖twisted s a χ‖^4) ≤
        ((r:ℝ)+X^2)*(X:ℝ)^2*(N:ℝ)^ε := by
  filter_upwards [eventually_ge_atTop 1,
    log_loss_eventually 4 logScale_pos (show 0 < ε/2 by positivity)] with N hN hl
  intro r _ X s a hX hx hs ha
  refine (fourpoly r s a hs ha).trans ?_
  rw [mul_assoc _ _ (((N:ℝ)^(ε/8))^4)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₁ : 0 ≤ log ((X:ℝ)^2) :=
    log_nonneg (one_le_pow₀ (by exact_mod_cast hX))
  refine (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity)
    (logScale_bound hN hX hx) 4).trans hl) (by positivity : 0 ≤ ((N:ℝ)^(ε/8))^4)).trans_eq ?_
  rw [← rpow_natCast _ 4, ← rpow_mul (by positivity), ← rpow_add (by positivity)]
  congr 1
  push_cast
  ring

end SpectralChen.LargeSieve
end
end

-- FixedPair.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset Filter Real

def separatedTerm (s : Finset ℕ) (a : ℕ → ℂ) (N m n : ℕ)
    {r : ℕ} (χ : DirichletCharacter ℂ r) :=
  twisted s a χ * ∑ i ∈ Ioc m n with i.Coprime N, χ i

theorem separated_cauchy {r : ℕ} [NeZero r] (s : Finset ℕ) (a : ℕ → ℂ)
    (N m n : ℕ) :
    (∑ χ ∈ primitiveChars r, ‖separatedTerm s a N m n χ‖^2)^2 ≤
    (∑ χ ∈ primitiveChars r, ‖twisted s a χ‖^4) *
      ∑ χ ∈ primitiveChars r, ‖∑ i ∈ Ioc m n with i.Coprime N, χ i‖^4 := by
  have h := sum_mul_sq_le_sq_mul_sq (primitiveChars r) (fun χ => ‖twisted s a χ‖^2)
    (fun χ => ‖∑ i ∈ Ioc m n with i.Coprime N, χ i‖^2)
  simpa only [separatedTerm, norm_mul, mul_pow, ← pow_mul] using h

theorem paired_scale {N D X r : ℝ} (hN : 0 < N) (hD : 0 < D) (hX : 0 < X)
    (hr : 0 < r) (hD₂ : D^2 ≤ N) (hrN : r ≤ N) (hDX : D*X ≤ 2*N)
    {δ ε : ℝ} (hδ : r ≤ N^(1-δ)) :
    ((r+D^2)*D^2*N^(ε/2)) * (320*r*X^2*N^(ε/2)) ≤ 2560*N^(4-δ+ε) := by
  calc
    _ = 320*(r+D^2)*r*(D*X)^2*(N^(ε/2)*N^(ε/2)) := by ring
    _ ≤ 320*(2*N)*N^(1-δ)*(2*N)^2*(N^(ε/2)*N^(ε/2)) := by
      have : r+D^2 ≤ 2*N := by linarith
      gcongr
    _ = 2560*(N^3*N^(1-δ)*(N^(ε/2)*N^(ε/2))) := by ring
    _ = _ := by
      rw [← rpow_natCast _ 3, ← rpow_add hN, ← rpow_add hN, ← rpow_add hN]
      congr 2
      push_cast
      ring

theorem separated_subpower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (δ : ℝ) (r : ℕ) [NeZero r] (D X m n : ℕ)
      (s : Finset ℕ) (a : ℕ → ℂ), 1 < r → r ≤ N → (r:ℝ) ≤ (N:ℝ)^(1-δ) →
      1 ≤ D → D^2 ≤ N → 0 < X → D*X ≤ 2*N → m ≤ n → n ≤ X →
      s ⊆ Icc 1 D → (∀ i ∈ s, ‖a i‖ ≤ (N:ℝ)^(ε/16)) →
      (∑ χ ∈ primitiveChars r, ‖separatedTerm s a N m n χ‖^2)^2 ≤
        2560*(N:ℝ)^(4-δ+ε) := by
  filter_upwards [fourpoly_subpower (show 0 < ε/2 by positivity),
    fourint_subpower (show 0 < ε/2 by positivity), eventually_ge_atTop 1] with N hp hi hN
  intro δ r _ D X m n s a hr hrN hδ hD hD₂ hX hDX hmn hn hs ha
  have hDN : D ≤ 2*N := by nlinarith
  rw [show ε/16 = (ε/2)/8 by ring] at ha
  have h₁ := hp r D s a hD hDN hs ha
  have h₂ := hi r hr hrN m n X hmn hn hX
  refine (separated_cauchy s a N m n).trans ((mul_le_mul h₁ h₂
    (by positivity) (by positivity)).trans ?_)
  exact paired_scale (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hD₂) (by exact_mod_cast hrN) (by exact_mod_cast hDX) hδ

end SpectralChen.LargeSieve
end
end

-- FixedParseval.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset Real
open scoped ComplexConjugate Classical

variable {N : ℕ} [NeZero N]

def middleChars (N : ℕ) [NeZero N] (δ : ℝ) : Finset (DirichletCharacter ℂ N) :=
  univ.filter fun χ : DirichletCharacter ℂ N =>
    1 < χ.conductor ∧ (χ.conductor:ℝ) ≤ (N:ℝ)^(1-δ)

theorem unit_delta {m y : ℕ} (hm : m < N) (hy : y < N) :
    (∑ χ : DirichletCharacter ℂ N, conj (χ m) * χ y) =
    if m = y ∧ m.Coprime N then (N.totient : ℂ) else 0 := by
  have he : ((m : ZMod N) = (y : ZMod N)) ↔ m = y := by
    constructor
    · intro h
      have hh := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt hm, ZMod.val_natCast_of_lt hy] at hh
    · exact fun h => congrArg Nat.cast h
  by_cases hc : m.Coprime N
  · rw [char_delta ((ZMod.isUnit_iff_coprime _ _).mpr hc)]
    simp only [he, and_iff_left hc]
  · simp [hc, MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hc)]

theorem unit_parseval (s : Finset ℕ) (hs : s ⊆ range N) (J : ℕ → ℝ) :
    (∑ χ : DirichletCharacter ℂ N, ‖unitTransform s J χ‖^2) =
      (N.totient:ℝ) * ∑ m ∈ s with m.Coprime N, J m ^ 2 := by
  have he (χ : DirichletCharacter ℂ N) :
      ((‖unitTransform s J χ‖^2:ℝ):ℂ) =
      ∑ m ∈ s, ∑ y ∈ s, (conj (χ m) * χ y) * ((J m:ℂ) * J y) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      unitTransform, map_sum, sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [map_mul, starRingEnd_self_apply, Complex.conj_ofReal]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, sum_filter,
    Complex.ofReal_sum, mul_sum]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_comm]
  have hm' := mem_range.mp (hs hm)
  have aux : (∑ y ∈ s, ∑ χ : DirichletCharacter ℂ N,
      (conj (χ m) * χ y) * ((J m:ℂ) * J y)) =
      ∑ y ∈ s, if m = y ∧ m.Coprime N then (N.totient:ℂ)*((J m:ℂ)*J y) else 0 := by
    refine sum_congr rfl fun y hy => ?_
    rw [← sum_mul, unit_delta hm' (mem_range.mp (hs hy)), ite_mul, zero_mul]
  rw [aux]
  by_cases hc : m.Coprime N
  · rw [ite_eq_left hc]
    simp [and_iff_left hc, hm, sq]
  · simp [hc]

theorem center_parseval (N : ℕ) [NeZero N] (J : ℕ → ℝ) :
    (∑ χ : DirichletCharacter ℂ N, ‖unitTransform (center N) J χ‖^2) =
      (N.totient:ℝ) * ∑ m ∈ center N, J m ^ 2 := by
  have h : (center N).filter (fun m => m.Coprime N) = center N :=
    filter_true_of_mem (fun _ hm => (mem_center.mp hm).2.2.2)
  rw [unit_parseval (center N) (filter_subset _ _), h]

end SpectralChen.LargeSieve
end
end
