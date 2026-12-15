import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C040LogWeight
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C053Direct

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Sieve.Sample
/-! # Arbitrary bounded prime weights in samples of linear forms -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 Chowla.LinearForms
open scoped BigOperators

namespace Chowla.Sieve

private lemma square_mean {ι : Type*} (T : Finset ι) (a b : ι → ℂ)
    (ha : ∀ n ∈ T, ‖a n‖ ≤ 1) :
    ‖𝔼 n ∈ T, a n * b n‖ ^ 2 ≤ 𝔼 n ∈ T, ‖b n‖^2 := by
  by_cases hT : T.Nonempty
  · have h : ‖𝔼 n ∈ T, a n * b n‖ ≤ 𝔼 n ∈ T, ‖b n‖ := by
      refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect ?_)
      intro n hn
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ha n hn)
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    simpa only [mul_one, one_pow, expect_const hT] using
      expect_mul_sq_le_sq_mul_sq T (fun n => ‖b n‖) (fun _ => (1:ℝ))
  · simp [not_nonempty_iff_eq_empty.mp hT]

variable {N s R P k : ℕ}

/-- Remove the outer prime weight once, before the two Cauchy--Schwarz
estimates for the progression. Arbitrary subsets of primes are allowed. -/
theorem sample_majorized [NeZero N] (hR : 0 < R) (hP : threshold s R ≤ P)
    (S : Finset ℕ) (hS : ∀ n ∈ S, n.Prime ∧ P ≤ n ∧ n < N)
    (a : ℕ → ℂ) (ha : ∀ n ∈ S, ‖a n‖ ≤ 1) (b : ZMod N → ℂ) :
    Real.log P * (S.card / (N : ℝ)) * ‖𝔼 n ∈ S, a n * b n‖^2 ≤
      loss s R * 𝔼 x : ZMod N, weight s R P x.val * ‖b x‖^2 := by
  let φ (n : ℕ) : ZMod N := n
  let W (z : ZMod N) := weight s R P z.val * ‖b z‖^2
  have hφ (n : ℕ) (hn : n ∈ S) : (φ n).val = n := ZMod.val_natCast_of_lt (hS n hn).2.2
  have hin : Set.InjOn φ S := by
    intro i hi j hj he
    exact (hφ i hi).symm.trans ((congrArg ZMod.val he).trans (hφ j hj))
  have hw (x : ZMod N) : 0 ≤ W x := mul_nonneg (weight_nonneg _ _ _ _) (sq_nonneg _)
  have hl := (loss_pos s hR).le
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ P by
    exact_mod_cast ((threshold_gt s hR).le.trans hP))
  have hsum : Real.log P * (∑ n ∈ S, ‖b (φ n)‖^2) ≤ loss s R * ∑ x, W x := by
    calc
      _ ≤ loss s R * ∑ x ∈ S.image φ, W x := by
        rw [sum_image hin, mul_sum, mul_sum]
        refine sum_le_sum fun n hn => ?_
        obtain ⟨h₁, h₂, _⟩ := hS n hn
        change _ ≤ loss s R * (weight s R P (φ n).val * ‖b (φ n)‖^2)
        rw [hφ n hn, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (prime_le_weight hR hP h₁ h₂) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hw x) hl
  calc
    _ ≤ Real.log P * (S.card / (N : ℝ)) * (𝔼 n ∈ S, ‖b (φ n)‖^2) :=
      mul_le_mul_of_nonneg_left (square_mean S a (fun n => b (φ n)) ha) (by positivity)
    _ = (Real.log P * ∑ n ∈ S, ‖b (φ n)‖^2) / N := by
      rw [← card_mul_expect]
      ring
    _ ≤ (loss s R * ∑ x, W x) / N := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
    _ = _ := by rw [Fintype.expect_eq_sum_div_card, ZMod.card, mul_div_assoc]

variable [Fact N.Prime]

/-- The field endpoint. The characteristic N may be any prime large
enough for the tested integers. The other slopes need only differ
from the first. -/
theorem prime_progression (hks : k+1 ≤ s) (hR : 0 < R) (hP : threshold s R ≤ P)
    (S : Finset ℕ) (hS : ∀ n ∈ S, n.Prime ∧ P ≤ n ∧ n < N)
    (a : ℕ → ℂ) (ha : ∀ n ∈ S, ‖a n‖ ≤ 1)
    (h : Fin (k+1) → ZMod N) (F : Fin (k+1) → ZMod N → ℂ)
    (hne : ∀ i : Fin k, h 0 ≠ h i.succ) (hF : ∀ i x, ‖F i x‖ ≤ 1) :
    Real.log P * (S.card / (N : ℝ)) * ‖𝔼 n ∈ S, a n * progression h F n‖^2 ≤
      loss s R * (gowersNorm s (F 0) +
        gowersNorm s (fluctuation s R P 0 N (N := N))) := by
  refine (sample_majorized hR hP S hS a ha (progression h F)).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((weight_square (Nat.succ_pos k) h F hF s P R).trans
      (add_le_add ((unweighted_square h F hne hF).trans
        (gowersNorm_mono (Nat.succ_pos k) hks _))
        (gowersNorm_mono (Nat.succ_pos k) hks _))) (loss_pos _ hR).le

end Chowla.Sieve
end
end

-- Chowla.Sieve.Window
/-! # A prime-weighted sample on an integer window

Starting positions are normalized on range P and the comparison word
uses the intrinsic integer cube norm on [0,P). The other arguments are
nonnegative and only need to be smaller than the field characteristic.
-/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 Chowla.LinearForms
open scoped BigOperators

namespace Chowla.Sieve
variable {N P s R k : ℕ}

def starts (P : ℕ) : Finset ℤ := Ico 0 (P : ℤ)

def startWord (N P : ℕ) (f : ℕ → ℂ) : ZMod N → ℂ :=
  imageExtension (Int.castAddHom (ZMod N)) (starts P) (fun x => f x.toNat)

lemma fits_starts (hN : 4 * P < N) : Fits N (starts P) := by
  refine fits_of_small fun x hx => ?_
  obtain ⟨hl, hr⟩ := mem_Ico.mp hx
  rw [abs_of_nonneg hl]
  omega

lemma startWord_bound [NeZero N] (hT : Fits N (starts P))
    (f : ℕ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (z : ZMod N) :
    ‖startWord N P f z‖ ≤ 1 := by
  unfold startWord
  rw [← hT.restrict_lift, restrictTo]
  split
  · exact hf _
  · simp

lemma startWord_mean [NeZero N] (f : ℕ → ℂ) (g : ZMod N → ℂ) :
    (𝔼 z, startWord N P f z * g z) = ((P : ℂ) / N) *
      (𝔼 v ∈ range P, f v * g v) := by
  have he : (∑ z, startWord N P f z * g z) =
      ∑ x ∈ starts P, f x.toNat * g (x : ZMod N) := by
    simp only [startWord, imageExtension, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single_of_mem (x : ZMod N) (mem_univ _)]
    · simp [Int.coe_castAddHom]
    · intro y _ hy
      simp [Int.coe_castAddHom, Ne.symm hy]
  have he' : (∑ x ∈ starts P, f x.toNat * g (x : ZMod N)) =
      ∑ v ∈ range P, f v * g v := by
    refine sum_bij (fun x _ => x.toNat) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨_, h⟩ := mem_Ico.mp hx
      rw [mem_range]
      omega
    · intro x hx y hy heq
      have := (mem_Ico.mp hx).1
      have := (mem_Ico.mp hy).1
      omega
    · intro v hv
      rw [mem_range] at hv
      exact ⟨(v : ℤ), mem_Ico.mpr ⟨by omega, by omega⟩, by simp⟩
    · intro x hx
      have hl := (mem_Ico.mp hx).1
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hl]
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, he, he', ← card_mul_expect, card_range]
  ring

variable [Fact N.Prime]

/-- The raw comparison retains the exact two normalizing densities. -/
theorem integer_sample_window {M : ℕ} (hks : k+1 ≤ s) (hR : 0 < R) (hP : threshold s R ≤ P)
    (hT : Fits N (starts M))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < N)
    (a : ℕ → ℂ) (ha : ∀ p ∈ S, ‖a p‖ ≤ 1)
    (h : Fin k → ℕ) (hn : ∀ i, (h i : ZMod N) ≠ 0)
    (hsup : ∀ p ∈ S, ∀ v ∈ range M, ∀ i, v + p * h i < N)
    (f : ℕ → ℂ) (g : Fin k → ℕ → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    Real.log P * (S.card / (N : ℝ)) *
      ((M / (N : ℝ)) * ‖𝔼 p ∈ S, a p * (𝔼 v ∈ range M,
        f v * ∏ i, g i (v + p * h i))‖)^2 ≤
    loss s R * (finiteSupportGowersNorm s (starts M) (fun x => f x.toNat) +
      gowersNorm s (fluctuation s R P 0 N (N := N))) := by
  let H : Fin (k+1) → ZMod N := Fin.cons 0 fun i => (h i : ZMod N)
  let F : Fin (k+1) → ZMod N → ℂ := Fin.cons (startWord N M f)
    (fun i z => g i z.val)
  have hH (i : Fin k) : H 0 ≠ H i.succ := by
    simpa only [H, Fin.cons_zero, Fin.cons_succ] using (hn i).symm
  have hF (i : Fin (k+1)) (x : ZMod N) : ‖F i x‖ ≤ 1 := by
    cases i using Fin.cases with
    | zero => exact startWord_bound hT f hf x
    | succ i => exact hg i x.val
  have he (p : ℕ) (hp : p ∈ S) :
      progression H F p = (M / (N : ℂ)) * (𝔼 v ∈ range M, f v * ∏ i, g i (v + p * h i)) := by
    unfold progression
    simp only [Fin.prod_univ_succ, H, F, Fin.cons_zero, Fin.cons_succ, zero_mul, add_zero]
    rw [startWord_mean f (fun z : ZMod N => ∏ i, g i (z + h i * (p : ZMod N)).val)]
    congr 1
    refine expect_congr rfl fun v hv => ?_
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [mul_comm (h i : ZMod N), ← Nat.cast_mul, ← Nat.cast_add,
      ZMod.val_natCast_of_lt (hsup p hp v hv i)]
  have hx : (𝔼 p ∈ S, a p * progression H F p) =
      (M / (N : ℂ)) * (𝔼 p ∈ S, a p * (𝔼 v ∈ range M,
        f v * ∏ i, g i (v + p * h i))) := by
    rw [mul_expect]
    exact expect_congr rfl fun p hp => by rw [he p hp, mul_left_comm]
  have hb := prime_progression hks hR hP S hS a ha H F hH hF
  rw [hx, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (hT.gowersNorm_le (Nat.succ_pos k |>.trans_le hks) (fun x => f x.toNat)) _)
    (loss_pos _ hR).le)

/-- Specialization when the window length coincides with the lower prime scale. -/
theorem integer_sample (hks : k+1 ≤ s) (hR : 0 < R) (hP : threshold s R ≤ P)
    (hT : Fits N (starts P))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < N)
    (a : ℕ → ℂ) (ha : ∀ p ∈ S, ‖a p‖ ≤ 1)
    (h : Fin k → ℕ) (hn : ∀ i, (h i : ZMod N) ≠ 0)
    (hsup : ∀ p ∈ S, ∀ v ∈ range P, ∀ i, v + p * h i < N)
    (f : ℕ → ℂ) (g : Fin k → ℕ → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    Real.log P * (S.card / (N : ℝ)) *
      ((P / (N : ℝ)) * ‖𝔼 p ∈ S, a p * (𝔼 v ∈ range P,
        f v * ∏ i, g i (v + p * h i))‖)^2 ≤
    loss s R * (finiteSupportGowersNorm s (starts P) (fun x => f x.toNat) +
      gowersNorm s (fluctuation s R P 0 N (N := N))) :=
  integer_sample_window hks hR hP hT S hS a ha h hn hsup f g hf hg

end Chowla.Sieve
end
end

-- Chowla.Sieve.Windows
/-! # Integer windows of arbitrary length

The prime scale P and the window length M may be different. Both
normalizations are retained separately for windows in the high rows. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 Chowla.LinearForms
open scoped BigOperators

namespace Chowla.Sieve

/-- Cost of changing from the two ambient field densities to a prime
mean and a window mean. -/
theorem normalize_window {p m q ℓ c A B K x y : ℝ}
    (hq : 0 < q) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hcnt : p ≤ K * ℓ * c) (ha : q ≤ A * p) (hb : q ≤ B * m)
    (h : ℓ * (c / q) * ((m / q) * x)^2 ≤ y) :
    x^2 ≤ K * A * B^2 * y := by
  apply (mul_le_mul_iff_right₀ (pow_pos hq 3)).mp
  calc
    _ = q * q^2 * x^2 := by ring
    _ ≤ A * p * (B * m)^2 * x^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul ha (pow_le_pow_left₀ hq.le hb 2) (sq_nonneg _) (hq.le.trans ha))
      (sq_nonneg _)
    _ ≤ A * (K * ℓ * c) * (B * m)^2 * x^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcnt hA)
        (sq_nonneg _)) (sq_nonneg _)
    _ = q^3 * (K * A * B^2 * (ℓ * (c / q) * ((m / q) * x)^2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)

variable {N M P R s k : ℕ} [Fact N.Prime]

/-- The normalized window estimate pays linearly in N/P and
quadratically in N/M. -/
theorem integer_sample_window_bound (hks : k+1 ≤ s) (hR : 0 < R) (hP : threshold s R ≤ P)
    (hT : Fits N (starts M))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < N)
    (a : ℕ → ℂ) (ha : ∀ p ∈ S, ‖a p‖ ≤ 1)
    (h : Fin k → ℕ) (hn : ∀ i, (h i : ZMod N) ≠ 0)
    (hsup : ∀ p ∈ S, ∀ v ∈ range M, ∀ i, v + p * h i < N)
    (f : ℕ → ℂ) (g : Fin k → ℕ → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ i x, ‖g i x‖ ≤ 1)
    {A B K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hcnt : (P:ℝ) ≤ K * Real.log P * S.card)
    (hNP : (N:ℝ) ≤ A * P) (hNM : (N:ℝ) ≤ B * M) :
    ‖𝔼 p ∈ S, a p * (𝔼 v ∈ range M, f v * ∏ i, g i (v + p * h i))‖^2 ≤
      K * A * B^2 * (loss s R * (finiteSupportGowersNorm s (starts M)
        (fun x => f x.toNat) + gowersNorm s (fluctuation s R P 0 N (N := N)))) :=
  normalize_window (Nat.cast_pos.mpr (Fact.out : N.Prime).pos) hA hK hcnt hNP hNM
    (integer_sample_window hks hR hP hT S hS a ha h hn hsup f g hf hg)

end Chowla.Sieve
end
end

-- Chowla.Sieve.Ordinary
/-! # The unmarked ordinary sample at one starting position -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

/-- A fixed multiple of P containing every integer argument of the sample. -/
def span (s : Finset ℕ) : ℕ := 4 + 2 * ∑ i ∈ s, i

lemma span_ge (s : Finset ℕ) : 4 ≤ span s := by unfold span; omega

def shifts (s : Finset ℕ) (i : Fin (s.erase 0).card) : ℕ := ((s.erase 0).equivFin.symm i).val

lemma shifts_mem (s : Finset ℕ) (i : Fin (s.erase 0).card) :
    shifts s i ∈ s.erase 0 := ((s.erase 0).equivFin.symm i).property

lemma shifts_nonzero (s : Finset ℕ) (i : Fin (s.erase 0).card) : shifts s i ≠ 0 :=
  (mem_erase.mp (shifts_mem s i)).1

lemma shifts_bound (s : Finset ℕ) (i : Fin (s.erase 0).card) :
    shifts s i ≤ ∑ h ∈ s, h :=
  single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _)
    (mem_erase.mp (shifts_mem s i)).2

lemma prod_shifts {s : Finset ℕ} (hs : 0 ∈ s) (F : ℕ → ℂ) :
    ∏ h ∈ s, F h = F 0 * ∏ i, F (shifts s i) := by
  rw [← mul_prod_erase _ _ hs]
  congr 1
  exact (prod_coe_sort (s.erase 0) F).symm.trans
    ((Equiv.prod_comp (s.erase 0).equivFin.symm (fun i => F i.val)).symm)

lemma fits_arguments {P N : ℕ} {s : Finset ℕ} (hP : 0 < P) (hN : span s * P < N) :
    (∀ p ∈ primes P, p.Prime ∧ P ≤ p ∧ p < N) ∧
    (∀ i, (shifts s i : ZMod N) ≠ 0) ∧
    (∀ p ∈ primes P, ∀ v ∈ range P, ∀ i, v + p * shifts s i < N) := by
  have h4 : 4 * P < N := lt_of_le_of_lt (Nat.mul_le_mul_right _ (span_ge s)) hN
  unfold span at hN
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := mem_primes.mp hp
    exact ⟨h₃, h₁, by omega⟩
  · intro i
    have hl := shifts_bound s i
    have hm := Nat.le_mul_of_pos_right (∑ h ∈ s, h) hP
    have hu : shifts s i < N := by nlinarith
    intro he
    exact shifts_nonzero s i ((ZMod.val_natCast_of_lt hu).symm.trans (by rw [he]; simp))
  · intro p hp v hv i
    have hm := Nat.mul_le_mul (mem_primes.mp hp).1.2.le (shifts_bound s i)
    have := mem_range.mp hv
    nlinarith

/-- Intrinsic Gowers norm on the actual length-P starting word. -/
def wordNorm (j P : ℕ) (C : Obs) (X n : ℕ) : ℝ :=
  finiteSupportGowersNorm j (Ico 0 (P : ℤ)) (fun v => (C X (n+v.toNat) : ℂ))

private lemma lift_mean {ι : Type*} (T : Finset ι) (f : ι → ℝ) :
    (((𝔼 i ∈ T, f i) : ℝ) : ℂ) = 𝔼 i ∈ T, (f i : ℂ) := by
  simp [expect_eq_sum_div_card]

lemma unmarked_eq {s : Finset ℕ} (hs : 0 ∈ s) (P : ℕ) (C : Obs) (X n : ℕ) :
    (unmarked P s C X n : ℂ) =
      𝔼 p ∈ primes P, (factor P p X n : ℂ) * (𝔼 v ∈ range P, (C X (n+v) : ℂ) *
        ∏ i, (C X (n+(v+p*shifts s i)) : ℂ)) := by
  unfold unmarked
  rw [lift_mean]
  refine expect_congr rfl fun p _ => ?_
  rw [lift_mean, mul_expect]
  refine expect_congr rfl fun v _ => ?_
  rw [Complex.ofReal_mul, step, Complex.ofReal_prod, prod_shifts hs]
  simp [add_assoc]

theorem unmarked_field {s : Finset ℕ} (hs : 0 ∈ s) {P R N j : ℕ} [Fact N.Prime]
    (hj : s.card ≤ j) (hR : 0 < R) (hP : threshold j R ≤ P) (hN : span s * P < N)
    {C : Obs} (hC : UnitBound C) (X n : ℕ) :
    Real.log P * ((primes P).card / (N : ℝ)) *
        ((P / (N : ℝ)) * |unmarked P s C X n|)^2 ≤
      loss j R * (wordNorm j P C X n +
        gowersNorm j (fluctuation j R P 0 N (N := N))) := by
  have hP' := (Nat.zero_lt_one.trans (threshold_gt j hR)).trans_le hP
  have h4 : 4 * P < N := lt_of_le_of_lt (Nat.mul_le_mul_right _ (span_ge s)) hN
  obtain ⟨hS,hne,harg⟩ := fits_arguments hP' hN
  let f (v : ℕ) : ℂ := C X (n+v)
  have hf (v) : ‖f v‖ ≤ 1 := by
    rw [show f v = (C X (n+v) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs]
    exact hC _ _
  have ha (p) (hp : p ∈ primes P) : ‖(factor P p X n : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact unit_factor hp X n
  have hk : (s.erase 0).card + 1 ≤ j := (card_erase_add_one hs).le.trans hj
  have hz := integer_sample hk hR hP (fits_starts h4) (primes P) hS
    (fun p => (factor P p X n : ℂ)) ha (shifts s) hne harg f (fun _ => f) hf (fun _ => hf)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, unmarked_eq hs]
  exact hz

end Chowla.Sieve
end
end

-- Chowla.Sieve.Unmarked
/-! # The unmarked sample is uniformly small on a uniform starting word

Fix a set of shifts containing zero. Quantifiers over the field, the
prime weights, X and n occur after the word threshold has been chosen.
The only remaining input on the primes is the dyadic lower bound. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 Filter
open scoped BigOperators Topology

namespace Chowla.Sieve
open Chowla.Law

def normalization (s : Finset ℕ) (K : ℝ) : ℝ := max K 1 * (2 * (span s : ℝ))^3

lemma normalization_pos (s : Finset ℕ) (K : ℝ) : 0 < normalization s K := by
  have h := span_ge s
  have : 0 < span s := by omega
  unfold normalization
  positivity

private lemma normalize_square {p q ℓ c K A x y : ℝ} (hq : 0 < q)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hcnt : p ≤ K * ℓ * c) (hmax : q ≤ A * p)
    (h : ℓ * (c / q) * ((p / q) * x)^2 ≤ y) :
    x^2 ≤ K * A^3 * y := by
  rw [show K * A^3 = K * A * A^2 by ring]
  exact normalize_window hq hA hK hcnt hmax hmax h

variable {s : Finset ℕ} {R P j : ℕ} {K η ε : ℝ}

/-- Use the uniform estimate at a prime characteristic between span P
and twice span P. This proof only invokes Bertrand's theorem to choose
the characteristic. -/
theorem unmarked_bound (hs : 0 ∈ s) (hj : s.card ≤ j)
    (hR : 0 < R) (hP : threshold j R ≤ P)
    (hcnt : (P:ℝ) ≤ K * Real.log P * (primes P).card)
    (herr : ∀ {N : ℕ} [NeZero N], P ≤ N →
      loss j R * gowersNorm j (fluctuation j R P 0 N (N := N)) ≤ η)
    {C : Obs} (hC : UnitBound C) (X n : ℕ) :
    |unmarked P s C X n|^2 ≤ normalization s K * (loss j R * wordNorm j P C X n + η) := by
  have hP' := (Nat.zero_lt_one.trans (threshold_gt j hR)).trans_le hP
  have hspan : 1 ≤ span s := (by decide : 1 ≤ 4).trans (span_ge s)
  have hspan' : 0 < span s := hspan
  obtain ⟨N, hn, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (span s * P) (by positivity)
  have : Fact N.Prime := ⟨hn⟩
  have hNp : P ≤ N := (Nat.le_mul_of_pos_left P hspan').trans hlo.le
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ P by exact_mod_cast hP')
  have hcnt' : (P:ℝ) ≤ max K 1 * Real.log P * (primes P).card :=
    hcnt.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog) (Nat.cast_nonneg _))
  have hmax : (N : ℝ) ≤ 2 * (span s : ℝ) * P := by
    rw [mul_assoc]
    exact_mod_cast hhi
  have he := unmarked_field hs hj hR hP hlo hC X n
  rw [mul_add] at he
  have he' := he.trans (add_le_add_right (herr hNp) _)
  exact normalize_square (Nat.cast_pos.mpr hn.pos)
    (zero_le_one.trans (le_max_right _ _)) (by positivity) hcnt' hmax he'

/-- A single threshold works for all observations, shifts in time and
positions of the sliding window. The order j may be any positive
integer at least the number of shifts. -/
theorem unmarked_small_of_order (hs : 0 ∈ s) (hj : s.card ≤ j)
    (K : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ P : ℕ in atTop,
      (P:ℝ) ≤ K * Real.log P * (primes P).card →
      ∀ {C : Obs}, UnitBound C → ∀ X n,
        wordNorm j P C X n ≤ δ → |unmarked P s C X n| ≤ ε := by
  have hj' : 0 < j := (card_pos.mpr ⟨0, hs⟩).trans_le hj
  let D := normalization s K
  have hD : 0 < D := normalization_pos _ _
  let η := ε^2 / (2*D)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨R, hR, hM⟩ := ((eventually_gt_atTop 0).and
    (eventually_loss_uniformity hj' hη)).exists
  refine ⟨η / loss j R, div_pos hη (loss_pos _ hR), ?_⟩
  filter_upwards [eventually_ge_atTop (threshold j R)] with P hP
  intro hcnt C hC X n hw
  have hval := unmarked_bound hs hj hR hP hcnt
    (fun hN => hM hP hN 0 _) hC X n
  have hw' : loss j R * wordNorm j P C X n ≤ η :=
    (le_div_iff₀' (loss_pos _ hR)).mp hw
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hε.le
  calc
    _ ≤ D * (η + η) := hval.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left hw' _) hD.le)
    _ = ε ^ 2 := by unfold η; field_simp; ring

/-- The word and the sample are those in the ordinary-law reduction. -/
theorem unmarked_small (hs : 0 ∈ s) (K : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ P : ℕ in atTop,
      (P:ℝ) ≤ K * Real.log P * (primes P).card →
      ∀ {C : Obs}, UnitBound C → ∀ X n,
        finiteSupportGowersNorm (max s.card 2) (Ico 0 (P : ℤ))
          (fun v => (C X (n+v.toNat) : ℂ)) ≤ δ → |unmarked P s C X n| ≤ ε :=
  unmarked_small_of_order hs (le_max_left s.card 2) K hε

end Chowla.Sieve
end
end

-- Chowla.Sieve.Endpoint
/-! # From ordinary windows to the wave detection criterion

A window threshold works for every sufficiently large prime scale. No
prime-counting hypothesis is needed. The order of the starting norm can
be increased to suit the choice of inverse theorem. -/

noncomputable section
noncomputable section
open Finset Filter OAI.Erdos3
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

variable {s : Finset ℕ} {j P : ℕ} {ε δ κ : ℝ} {C : Obs}

theorem elementary_prime_count : PrimeCount := eventually_prime_count

theorem unmarked_uniform_of_order (hs : 0 ∈ s) (hj : s.card ≤ j) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ P : ℕ in atTop,
      ∀ {C : Obs}, UnitBound C → ∀ X n,
        wordNorm j P C X n ≤ δ → |unmarked P s C X n| ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := unmarked_small_of_order hs hj 8 hε
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h, eventually_prime_count] with P hP hc
  exact fun hC => hP hc hC

/-- The ordinary sample bound, with all time and observation parameters
quantified after the lower cutoff on P. -/
theorem unmarked_uniform (hs : 0 ∈ s) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ P : ℕ in atTop,
      ∀ {C : Obs}, UnitBound C → ∀ X n,
        finiteSupportGowersNorm (max s.card 2) (Ico 0 (P : ℤ))
          (fun v => (C X (n+v.toNat) : ℂ)) ≤ δ → |unmarked P s C X n| ≤ ε :=
  unmarked_uniform_of_order hs (le_max_left _ _) hε

private lemma abs_mean_le_one {ι : Type*} (T : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ T, |f i| ≤ 1) : |𝔼 i ∈ T, f i| ≤ 1 := by
  by_cases h : T.Nonempty
  · exact (abs_expect_le T f).trans ((expect_le_expect
      (g := fun _ => (1:ℝ)) hf).trans_eq (expect_const h _))
  simp [not_nonempty_iff_eq_empty.mp h]

theorem unit_unmarked (P : ℕ) (s : Finset ℕ) (hC : UnitBound C) :
    UnitBound (unmarked P s C) := by
  intro X n
  refine abs_mean_le_one _ _ fun p hp => abs_mean_le_one _ _ fun v _ => ?_
  exact ((unit_factor hp).mul (hC.step s p v)) X n

/-- A pointwise inverse theorem only needs to exhibit a large wave sum
on the words above the threshold. -/
theorem unmarked_wave_bound {J : Type*} [Fintype J] [Nonempty J]
    (hP : 0 < P) (hC : UnitBound C) (hε : 0 < ε) (hκ : 0 < κ)
    (hsmall : ∀ X n, wordNorm j P C X n ≤ δ → |unmarked P s C X n| ≤ ε)
    (W : J → Fin P → ℂ)
    (hlarge : ∀ X n, δ < wordNorm j P C X n →
      κ * P ≤ waveMax W (fun _ _ => 1) C X n) :
    ∀ X n, |unmarked P s C X n| ≤ ε + κ⁻¹/P * waveMax W (fun _ _ => 1) C X n := by
  intro X n
  rcases le_or_gt (wordNorm j P C X n) δ with h | h
  · exact (hsmall X n h).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (waveMax_nonneg _ _ _ _ _)))
  · apply (unit_unmarked P s hC X n).trans
    apply le_add_of_nonneg_of_le hε.le
    calc
      (1:ℝ) = κ⁻¹/P * (κ * P) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlarge X n h) (by positivity)

/-- A large word norm forces a wave from a finite family. The family
can depend on the sliding dictionary. The marked pairing uses the same
family in the fixed law u. -/
def WaveDetection (u : Cut) (j : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ κ : ℝ, 0 < κ ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ P : ℕ in atTop,
      ∀ (C : Obs) (D : Finset (Fin P → ℝ)), UnitBound C → Slides P C D →
        ∃ (d : ℕ) (W : Fin (d+1) → Fin P → ℂ),
          (∀ i m, ‖W i m‖ ≤ 1) ∧
          I u (2*P) (waveMax W (markMean P) (fun _ n => L n)) ≤ η * P^2 ∧
          ∀ X n, δ < wordNorm j P C X n → κ * P ≤ waveMax W (fun _ _ => 1) C X n

theorem detection_of_waves {u : Cut} (hs : 0 ∈ s) (hj : s.card ≤ j)
    (hw : WaveDetection u j) : Detection u s := by
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := unmarked_uniform_of_order hs hj hε
  obtain ⟨κ, hκ, h⟩ := hw δ hδ
  refine ⟨κ⁻¹, inv_pos.mpr hκ, fun η hη => ?_⟩
  filter_upwards [eventually_gt_atTop 0, hsmall, h η hη] with P hP hlow hhigh
  intro C D hC hD
  obtain ⟨d, W, hW, hI, hlarge⟩ := hhigh C D hC hD
  exact ⟨d, W, hW, hI, unmarked_wave_bound hP hC hε hκ (hlow hC) W hlarge⟩

theorem shifted_of_recovery_waves (hr : ∀ u : Cut, Recovery u)
    (hw : ∀ (u : Cut) (j : ℕ), 2 ≤ j → WaveDetection u j) :
    ShiftChowla :=
  shifted_of_recovery_detection elementary_prime_count hr fun u s hs =>
    detection_of_waves hs (le_max_left s.card 2) (hw u _ (le_max_right _ _))

end Chowla.Sieve
end
end

-- Chowla.Sieve.Selection
/-! # Selecting one inverse-theorem witness per observed word

The witness family has at most one more member than the sliding
dictionary. A single marked bound valid for arbitrary finite families of
good tests gives the law's detection conclusion. This interface keeps
the test class independent of P and the dictionary. -/

noncomputable section
noncomputable section
open Finset Filter OAI.Erdos3
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

variable {s : Finset ℕ} {P j : ℕ} {u : Cut} {δ κ : ℝ} {C : Obs}
  {D : Finset (Fin P → ℝ)} {Good : (ℤ → ℂ) → Prop}

/-- OAI finite correlations conjugate the test. -/
def sampleWave (P : ℕ) (U : ℤ → ℂ) (i : Fin P) : ℂ := star (U i.val)

theorem finiteCorrelation_word (P : ℕ) (C : Obs) (X n : ℕ) (U : ℤ → ℂ) :
    finiteCorrelation (Ico 0 (P : ℤ)) (fun x => (C X (n+x.toNat) : ℂ)) U =
      waveSum (sampleWave P U) (word P C X n) / (P:ℂ) := by
  rw [finiteCorrelation, expect_eq_sum_div_card]
  have hcard : (Ico 0 (P : ℤ)).card = P := by simp [Int.card_Ico]
  rw [hcard]
  congr 1
  symm
  unfold waveSum
  refine sum_bij (fun i _ => (i.val : ℤ)) ?_ ?_ ?_ ?_
  · intro i _
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro i _ i' _ he
    exact Fin.ext (by omega)
  · intro x hx
    obtain ⟨hl, hh⟩ := mem_Ico.mp hx
    exact ⟨⟨x.toNat, by omega⟩, mem_univ _, by simpa only using Int.toNat_of_nonneg hl⟩
  · intro i _
    simp [word, sampleWave]

/-- Qualitative inverse statement at a single interval length. -/
def InverseOn (j P : ℕ) (δ κ : ℝ) (Good : (ℤ → ℂ) → Prop) : Prop :=
  ∀ f : ℤ → ℂ, (∀ x ∈ Ico 0 (P : ℤ), ‖f x‖ ≤ 1) →
    δ < finiteSupportGowersNorm j (Ico 0 (P : ℤ)) f →
      ∃ U, Good U ∧ κ ≤ ‖finiteCorrelation (Ico 0 (P : ℤ)) f U‖

/-- Quantifiers over the family come after the length threshold in the
marked estimate. -/
def MarkedTests (u : Cut) (Good : (ℤ → ℂ) → Prop) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ P : ℕ in atTop,
    ∀ (d : ℕ) (U : Fin (d+1) → ℤ → ℂ), (∀ i, Good (U i)) →
      I u (2*P) (waveMax (fun i => sampleWave P (U i)) (markMean P)
        (fun _ n => L n)) ≤ η * P^2

/-- Select only witnesses at observed words. In particular, arbitrary
extra members of the dictionary need no boundedness assumption. -/
theorem select_inverse_waves (hP : 0 < P) (hC : UnitBound C) (hD : Slides P C D)
    (hbase : ∃ U, Good U) (hinv : InverseOn j P δ κ Good) :
    ∃ U : Fin (D.card+1) → ℤ → ℂ, (∀ i, Good (U i)) ∧
      ∀ X n, δ < wordNorm j P C X n →
        κ * P ≤ waveMax (fun i => sampleWave P (U i)) (fun _ _ => 1) C X n := by
  classical
  obtain ⟨U₀, h₀⟩ := hbase
  have each (v : D) : ∃ U, Good U ∧
      (∀ X n, word P C X n = v.val → δ < wordNorm j P C X n →
        κ * P ≤ ‖waveSum (sampleWave P U) v.val‖) := by
    by_cases hv : ∃ X n, word P C X n = v.val ∧ δ < wordNorm j P C X n
    · obtain ⟨X, n, heq, hlarge⟩ := hv
      let f (x : ℤ) := (C X (n+x.toNat) : ℂ)
      have hf : ∀ x ∈ Ico 0 (P : ℤ), ‖f x‖ ≤ 1 := by
        intro x _
        rw [show f x = (C X (n+x.toNat) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs]
        exact hC _ _
      obtain ⟨U, hU, hu⟩ := hinv f hf hlarge
      refine ⟨U, hU, fun _ _ _ _ => ?_⟩
      unfold f at hu
      rw [finiteCorrelation_word, heq, norm_div, Complex.norm_natCast] at hu
      exact (le_div_iff₀ (Nat.cast_pos.mpr hP)).mp hu
    · exact ⟨U₀, h₀, fun X n heq hh => False.elim (hv ⟨X, n, heq, hh⟩)⟩
  choose U hU hu using each
  let V : Fin (D.card+1) → ℤ → ℂ := Fin.cons U₀ fun i => U (D.equivFin.symm i)
  refine ⟨V, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact h₀
    | succ i => exact hU _
  intro X n hw
  let v : D := ⟨word P C X n, hD X n⟩
  have h := norm_waveSum_le_waveMax (fun i => sampleWave P (V i))
    (fun _ _ => 1) C X n (D.equivFin v).succ
  simp only [V, Fin.cons_succ, Equiv.symm_apply_apply, one_mul] at h
  exact (hu v X n rfl hw).trans h

/-- Inverse and marked bounds at each fixed complexity suffice. The
test class and correlation strength are fixed before the marked
tolerance and the lower cutoff on P. -/
theorem waveDetection_of_inverse
    (hall : ∀ δ : ℝ, 0 < δ → ∃ (κ : ℝ) (Good : (ℤ → ℂ) → Prop),
      0 < κ ∧ (∃ U, Good U) ∧ (∀ U, Good U → ∀ x, ‖U x‖ ≤ 1) ∧
      (∀ᶠ P : ℕ in atTop, InverseOn j P δ κ Good) ∧ MarkedTests u Good) :
    WaveDetection u j := by
  intro δ hδ
  obtain ⟨κ, G, hκ, hbase, hb, hinv, hm⟩ := hall δ hδ
  refine ⟨κ, hκ, fun η hη => ?_⟩
  filter_upwards [eventually_gt_atTop 0, hinv, hm η hη] with P hP hI hM
  intro C D hC hD
  obtain ⟨U, hU, hlarge⟩ := select_inverse_waves hP hC hD hbase hI
  refine ⟨D.card, fun i => sampleWave P (U i), ?_, hM D.card U hU, hlarge⟩
  intro i m
  simpa only [sampleWave, norm_star] using hb _ (hU i) (m.val : ℤ)

end Chowla.Sieve
end
end

-- Chowla.Extract.Bound
/-! # Controlling the transposed pattern by the Gowers norm of the rows

The prime comparison uses a nonnegative majorant for a squared sample.
For a window of length M, the chosen prime characteristic lies between
4M and 8M. The normalization loss is linear in the upper bound for M/P. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Extract
open Chowla.Reverse Chowla.Sieve

variable {M N P R k s K L : ℕ} {S T : Finset ℕ} {B : ℤ → ℂ} {A η δ : ℝ}

def sampleCost (A : ℝ) : ℝ := 8 * (8 * A) * 8^2

def patternCost (A : ℝ) : ℝ := 9 * sampleCost A

theorem patternCost_pos (hA : 0 < A) : 0 < patternCost A := by
  unfold patternCost sampleCost
  positivity

theorem sample_sq_bound (hks : k+1 ≤ s) (hK : 0 < K)
    (hR : 0 < R) (hP : threshold s R ≤ P)
    (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < 2*P)
    (hcnt : (P:ℝ) ≤ 8 * Real.log P * S.card)
    (hM : 2*P*K ≤ M) (hA : 0 ≤ A) (hratio : (M:ℝ) ≤ A * P)
    (herr : ∀ {q : ℕ} [NeZero q], P ≤ q →
      loss s R * gowersNorm s (fluctuation s R P 0 q (N := q)) ≤ η)
    (hB : ∀ x, ‖B x‖ ≤ 1) (h a : Fin k → ℕ) (hh : ∀ i, 0 < h i ∧ h i < K)
    (j b : ℕ) :
    ‖sample M S B h a j b‖^2 ≤ sampleCost A * (loss s R * rowNorm s M B j b + η) := by
  have hp : 0 < P := (Nat.zero_lt_one.trans (threshold_gt s hR)).trans_le hP
  have hm : 2*P ≤ M := (Nat.le_mul_of_pos_right _ hK).trans hM
  have hmp : 0 < M := by omega
  obtain ⟨q, hq, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (4*M) (by positivity)
  let : Fact q.Prime := ⟨hq⟩
  have hS' (p : ℕ) (he : p ∈ S) : p.Prime ∧ P ≤ p ∧ p < q := by
    obtain ⟨hu,hv,hw⟩ := hS p he
    exact ⟨hu,hv,by omega⟩
  have hn (i : Fin k) : (h i : ZMod q) ≠ 0 := by
    have hkm : K ≤ M := (Nat.le_mul_of_pos_left K (by omega : 0 < 2*P)).trans hM
    have hlt : h i < q := (hh i).2.trans_le (by omega)
    intro he
    exact (hh i).1.ne' ((ZMod.val_natCast_of_lt hlt).symm.trans (by rw [he]; simp))
  have hbnd (p : ℕ) (he : p ∈ S) (v : ℕ) (hv : v ∈ range M) (i : Fin k) :
      v + p * h i < q := by
    have hu := (Nat.mul_le_mul (hS p he).2.2.le (hh i).2.le).trans hM
    have := mem_range.mp hv
    omega
  have hqm : (q : ℝ) ≤ 8 * M := by exact_mod_cast (show q ≤ 8*M by omega)
  have hqp : (q : ℝ) ≤ 8 * A * P := by
    rw [mul_assoc]
    exact hqm.trans (mul_le_mul_of_nonneg_left hratio (by norm_num))
  have hw : finiteSupportGowersNorm s (starts M) (fun x => row B j b x.toNat) =
      rowNorm s M B j b := by
    apply finiteSupportGowersNorm_congr_on
    intro y hy
    unfold row
    rw [Int.toNat_of_nonneg (mem_Ico.mp hy).1]
  have ht := integer_sample_window_bound hks hR hP (fits_starts hlo) S hS'
    (fun _ => (1:ℂ)) (fun _ _ => by simp) h hn hbnd
    (row B j b) (fun i v => conjugationPower (a i) (row B j b v)) (fun _ => hB _)
    (fun i _ => (conjugationPower_norm _ _).trans_le (hB _))
    (by positivity) (by norm_num) hcnt hqp hqm
  simp only [one_mul, hw, mul_add (loss s R)] at ht
  unfold sample sampleCost
  exact ht.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (herr (by omega : P ≤ q)) _) (by positivity))

/-- The order s need only dominate the number of vertices. The row density
and the ratio of prime and row lengths are the only normalization losses. -/
theorem pattern_sq_bound (hks : k+1 ≤ s) (hK : 0 < K)
    (hR : 0 < R) (hP : threshold s R ≤ P)
    (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < 2*P)
    (hcnt : (P:ℝ) ≤ 8 * Real.log P * S.card)
    (hM : 2*P*K ≤ M) (hA : 0 ≤ A) (hratio : (M:ℝ) ≤ A * P)
    (herr : ∀ {q : ℕ} [NeZero q], P ≤ q →
      loss s R * gowersNorm s (fluctuation s R P 0 q (N := q)) ≤ η)
    (hN : 0 < N) (hT : T.Nonempty)
    (hj : ∀ j ∈ T, 0 < j ∧ N ≤ j*M ∧ j*M ≤ 3*N)
    (hsup : Supported N B) (hB : ∀ x, ‖B x‖ ≤ 1)
    (h a : Fin k → ℕ) (hh : ∀ i, 0 < h i ∧ h i < K) :
    ‖pattern N S T B h a‖^2 ≤ patternCost A *
      (loss s R * (𝔼 j ∈ T, 𝔼 b ∈ range j, rowNorm s M B j b) + η) := by
  refine (interchange_sq hsup hN hT hj S h a).trans ?_
  rw [patternCost, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 9)
  have hb (j : ℕ) (hj' : j ∈ T) : (𝔼 b ∈ range j, ‖sample M S B h a j b‖^2) ≤
      sampleCost A * (loss s R * (𝔼 b ∈ range j, rowNorm s M B j b) + η) := by
    have hp : (range j).Nonempty := ⟨0, mem_range.mpr (hj j hj').1⟩
    rw [mul_expect, ← expect_const hp η, ← expect_add_distrib, mul_expect]
    exact expect_le_expect fun b _ =>
      sample_sq_bound hks hK hR hP hS hcnt hM hA hratio herr hB h a hh j b
  rw [mul_expect, ← expect_const hT η, ← expect_add_distrib, mul_expect]
  exact expect_le_expect hb

/-- If the energy exceeds the diagonal fraction by δ, it forces a large
moment at order m = 2^s, now averaging only over j and its residues. -/
theorem rows_lower (hs : 0 < s) (hK : 0 < K) (hN : 0 < N)
    (hR : 0 < R) (hP : threshold (2^s) R ≤ P)
    (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < 2*P)
    (hcnt : (P:ℝ) ≤ 8 * Real.log P * S.card)
    (hM : 2*P*K ≤ M) (hA : 0 < A) (hratio : (M:ℝ) ≤ A * P)
    (hT : T.Nonempty) (hj : ∀ j ∈ T, 0 < j ∧ N ≤ j*M ∧ j*M ≤ 3*N)
    (hL : ∀ p ∈ S, ∀ j ∈ T, p*j*K ≤ L)
    (hsup : Supported N B) (hB : ∀ x, ‖B x‖ ≤ 1)
    (hδ : 0 < δ)
    (herr : ∀ {q : ℕ} [NeZero q], P ≤ q →
      loss (2^s) R * gowersNorm (2^s) (fluctuation (2^s) R P 0 q (N := q)) ≤
        δ^2 / (2 * patternCost A))
    (hlarge : δ + ((diagonals s K).card : ℝ) / Nat.card (Reverse.Cube s K) <
      energy s K N L S T B) :
    (δ^2 / (2 * patternCost A) / loss (2^s) R) ^ (2^(2^s)) <
      rows (2^s) M T B := by
  have hp : 0 < P := (Nat.zero_lt_one.trans (threshold_gt _ hR)).trans_le hP
  have hSn : S.Nonempty := by
    by_contra he
    simp only [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero, mul_zero] at hcnt
    exact (Nat.cast_pos.mpr hp : (0:ℝ) < P).not_ge hcnt
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by positivity : (2:ℕ)^s ≠ 0)
  obtain ⟨h,a,_,hh,hval⟩ :=
    extract_pattern hs hK hN hk.symm hSn hT hsup hB hL hδ.le hlarge
  have hu := pattern_sq_bound hk.symm.le hK hR hP hS hcnt hM hA.le hratio herr
    hN hT hj hsup hB h a hh
  let μ := 𝔼 j ∈ T, 𝔼 b ∈ range j, rowNorm (2^s) M B j b
  have hc := patternCost_pos hA
  have hl := loss_pos (2^s) hR
  have hμ : δ^2 / (2 * patternCost A) / loss (2^s) R < μ := by
    rw [div_lt_iff₀' hl]
    have hu' : δ^2 < patternCost A * (loss (2^s) R * μ + δ^2 / (2 * patternCost A)) :=
      (pow_lt_pow_left₀ hval hδ.le (by decide : (2:ℕ) ≠ 0)).trans_le hu
    have hw := (div_lt_iff₀' hc).mpr hu'
    rw [mul_comm 2, ← div_div] at hw ⊢
    linarith only [hw]
  exact (pow_lt_pow_left₀ hμ (by positivity) (by positivity : (2:ℕ)^(2^s) ≠ 0)).trans_le
    (power_rows hT (fun j h => (hj j h).1) (2^s) M B)

end Chowla.Extract
end
end

-- Chowla.Extract.Prime
/-! # The two dyadic prime intervals at the first scale

All estimates concern individual finite words. Fixing a lower bound for
the mean of the short cubes determines the diagonal cutoff first. The
sieve precision can then be chosen independently of the prime scale. -/

noncomputable section
noncomputable section
open Filter Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Extract
open Chowla.Reverse Chowla.Law Chowla.Sieve

variable {N P J H R s K : ℕ} {B : ℤ → ℂ} {A δ : ℝ}

/-- The least number of positions per residue needed to cover the word. -/
def padded (N J : ℕ) : ℕ := (N + J - 1) / J

theorem padded_cover (N : ℕ) (hJ : 0 < J) :
    N ≤ J * padded N J ∧ J * padded N J < N + J := by
  have hd := Nat.mod_add_div (N + J - 1) J
  have hm := Nat.mod_lt (N + J - 1) hJ
  unfold padded
  omega

theorem padded_band (hJ : 0 < J) (hN : 2*J ≤ N) (j : ℕ) (hj : j ∈ primes J) :
    0 < j ∧ N ≤ j * padded N J ∧ j * padded N J ≤ 3*N := by
  obtain ⟨⟨hl,hu⟩, hprime⟩ := mem_primes.mp hj
  obtain ⟨hx,hy⟩ := padded_cover N hJ
  refine ⟨hprime.pos, hx.trans (Nat.mul_le_mul_right _ hl), ?_⟩
  have hw := Nat.mul_le_mul_right (padded N J) hu.le
  rw [mul_assoc] at hw
  omega

theorem padded_size (hJ : 0 < J) (hP : 0 < P) (hH : 2*K*J ≤ H)
    (hA : (H:ℝ) ≤ A * J) :
    2*P*K ≤ padded (P*H) J ∧
    (padded (P*H) J : ℝ) ≤ (A+1) * P := by
  obtain ⟨hx,hy⟩ := padded_cover (P*H) hJ
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hJ
    calc
      J * (2 * P * K) = P * (2*K*J) := by ring
      _ ≤ P*H := Nat.mul_le_mul_left _ hH
      _ ≤ _ := hx
  · have hu : (J:ℝ) * padded (P*H) J ≤ (P:ℝ)*H + J := by exact_mod_cast hy.le
    have hp : (1:ℝ) ≤ P := by exact_mod_cast hP
    apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hJ : (0:ℝ) < J)).mp
    refine hu.trans ?_
    linarith only [mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg (α := ℝ) P),
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) J)]

theorem displacement (K : ℕ) (p : ℕ) (hp : p ∈ primes P)
    (j : ℕ) (hj : j ∈ primes J) : p*j*K ≤ 4*P*J*K := by
  have hp' := (mem_primes.mp hp).1.2.le
  have hj' := (mem_primes.mp hj).1.2.le
  exact Nat.mul_le_mul_right K ((Nat.mul_le_mul hp' hj').trans_eq (by ring))

theorem band_nonempty (hJ : 200^4 ≤ J) : (primes J).Nonempty := by
  by_contra h
  have hc := prime_count hJ
  rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero, mul_zero] at hc
  exact (Nat.cast_pos.mpr (by omega : 0 < J) : (0:ℝ) < J).not_ge hc

/-- Explicit loss in the row moment for a given choice of sieve truncation. -/
def gain (s R : ℕ) (A δ : ℝ) : ℝ :=
  (δ^2 / (2 * patternCost (A+1)) / loss (2^s) R) ^ (2^(2^s))

theorem gain_pos (s : ℕ) (hR : 0 < R) (hA : 0 ≤ A) (hδ : 0 < δ) :
    0 < gain s R A δ := by
  have hc := patternCost_pos (show 0 < A+1 by positivity)
  have hl := loss_pos (2^s) hR
  unfold gain
  positivity

theorem band_rows_lower (hs : 0 < s) (hK : 0 < K)
    (hR : 0 < R) (hP : threshold (2^s) R ≤ P) (hp : 200^4 ≤ P) (hj : 200^4 ≤ J)
    (hH : 2*K*J ≤ H) (ha : 0 ≤ A) (hA : (H:ℝ) ≤ A * J)
    (hsup : Supported (P*H) B) (hB : ∀ x, ‖B x‖ ≤ 1) (hδ : 0 < δ)
    (herr : ∀ {q : ℕ} [NeZero q], P ≤ q →
      loss (2^s) R * gowersNorm (2^s) (fluctuation (2^s) R P 0 q (N := q)) ≤
        δ^2 / (2 * patternCost (A+1)))
    (hdiag : ((diagonals s K).card : ℝ) / Nat.card (Reverse.Cube s K) < δ)
    (hlarge : 2*δ ≤ energy s K (P*H) (4*P*J*K) (primes P) (primes J) B) :
    gain s R A δ < rows (2^s) (padded (P*H) J) (primes J) B := by
  have hj' : 0 < J := by omega
  have hp' : 0 < P := by omega
  have hH' : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hN : 2*J ≤ P*H := by
    have h := Nat.mul_le_mul_right J (show 2 ≤ 2*K by omega)
    exact (h.trans hH).trans (Nat.le_mul_of_pos_left _ hp')
  obtain ⟨hlo,hhi⟩ := padded_size hj' hp' hH hA
  have hS (p : ℕ) (h : p ∈ primes P) : p.Prime ∧ P ≤ p ∧ p < 2*P :=
    ⟨(mem_primes.mp h).2, (mem_primes.mp h).1⟩
  refine rows_lower hs hK (Nat.mul_pos hp' hH') hR hP hS (prime_count hp) hlo
    (by positivity) hhi (band_nonempty hj) (padded_band hj' hN) (displacement K)
    hsup hB hδ herr ?_
  exact lt_of_lt_of_le (by linarith only [hdiag]) hlarge

/-- At each fixed order and energy threshold, first choose a short window
K, then a bound for H/J. The lower bound is uniform in all subsequent
choices of P,H,J and of the original word. -/
theorem prime_rows_lower (hs : 0 < s) (hδ : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 ≤ A → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ P : ℕ in atTop, ∀ {H J : ℕ} {B : ℤ → ℂ},
        200^4 ≤ J → 2*K*J ≤ H → (H:ℝ) ≤ A * J →
        Supported (P*H) B → (∀ x, ‖B x‖ ≤ 1) →
        2*δ ≤ energy s K (P*H) (4*P*J*K) (primes P) (primes J) B →
        c < rows (2^s) (padded (P*H) J) (primes J) B := by
  filter_upwards [eventually_gt_atTop (0:ℕ), eventually_diagonals_lt s hδ] with K hK hdiag
  intro A hA
  have hc := patternCost_pos (show 0 < A+1 by positivity)
  have he : 0 < δ^2 / (2 * patternCost (A+1)) := by positivity
  obtain ⟨R,hR,herr⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (eventually_loss_uniformity (by positivity : 0 < (2:ℕ)^s) he)).exists
  refine ⟨gain s R A δ, gain_pos s hR hA hδ, ?_⟩
  filter_upwards [eventually_ge_atTop (threshold (2^s) R), eventually_ge_atTop (200^4:ℕ)]
    with P hp hP
  intro H J B hj hH hratio hsup hB hlarge
  exact band_rows_lower hs hK hR hp hP hj hH hA hratio hsup hB hδ
    (fun hq => herr hp hq 0 _) hdiag hlarge

end Chowla.Extract
end
end

-- Chowla.Extract.Quantitative
/-! # A dyadic calibration of the extraction costs

For energy greater than twice 2⁻ᵘ, the cube length may be chosen
of order 2ᵘ. If H/J is at most 2ᵛ, the sieve depth is linear in u+v+1.
The required log prime scale is quadratic in u+v+1. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Extract
open Chowla.Reverse Chowla.Law Chowla.Sieve

variable {P J H R s K u v : ℕ} {B : ℤ → ℂ}

/-- The combinatorial constant in the fraction of repeated vertices. -/
def diagonalCost (s : ℕ) : ℕ := (2^s * (2^s*s)) * (s+1)^(s+1)

theorem diagonals_small (hk : diagonalCost s * 2^u < K) :
    ((diagonals s K).card : ℝ) / Nat.card (Reverse.Cube s K) < (2⁻¹:ℝ)^u := by
  have hK := Nat.zero_lt_of_lt hk
  have hp := card_cube_pos s hK
  have hm : (diagonals s K).card * K ≤ diagonalCost s * Nat.card (Reverse.Cube s K) := by
    calc
      _ ≤ 2^s * (2^s*s) * K^s * K := Nat.mul_le_mul_right K (card_diagonals_le s K)
      _ = 2^s * (2^s*s) * K^(s+1) := by rw [pow_succ, Nat.mul_assoc]
      _ ≤ 2^s * (2^s*s) * ((s+1)^(s+1) * Nat.card (Reverse.Cube s K)) :=
        Nat.mul_le_mul_left _ (card_cube_lower s hK)
      _ = _ := (Nat.mul_assoc _ _ _).symm
  calc
    _ ≤ (diagonalCost s : ℝ) / K := by
      rw [div_le_div_iff₀ hp (by positivity)]
      exact_mod_cast hm
    _ < _ := by
      rw [inv_pow, ← one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast hk

def precision (u v : ℕ) := 2*u + v + 18

lemma precision_le (u v : ℕ) :
    (2⁻¹:ℝ)^precision u v ≤ ((2⁻¹:ℝ)^u)^2 / (2 * patternCost ((2:ℝ)^v+1)) := by
  have hv := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := v)
  have hc : 2 * patternCost ((2:ℝ)^v+1) ≤ 2^v * 2^18 := by
    unfold patternCost sampleCost
    linarith only [hv]
  have hh := patternCost_pos (show 0 < (2:ℝ)^v+1 by positivity)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (2⁻¹:ℝ)^precision u v * (2^v * 2^18) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by
      rw [precision, mul_comm 2 u, pow_add, pow_add, pow_mul]
      simp only [inv_pow]
      field_simp

/-- With u and v allowed to grow independently, the precision is
linear and the normalization loss is polynomial in the sieve depth. -/
theorem calibrated_rows (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u v R K P J H : ℕ} {B : ℤ → ℂ},
      diagonalCost s * 2^u < K → C * (precision u v + 1) ≤ R →
      threshold (2^s) R ≤ P → 200^4 ≤ P → 200^4 ≤ J → 2*K*J ≤ H →
      (H:ℝ) ≤ 2^v * (J:ℝ) → Supported (P*H) B → (∀ x, ‖B x‖ ≤ 1) →
      2*(2⁻¹:ℝ)^u ≤ energy s K (P*H) (4*P*J*K) (primes P) (primes J) B →
      ((2⁻¹:ℝ)^precision u v / loss (2^s) R) ^ (2^(2^s)) <
        rows (2^s) (padded (P*H) J) (primes J) B := by
  obtain ⟨C,hC,he⟩ := calibrate_loss (by positivity : 0 < (2:ℕ)^s)
  refine ⟨C,hC,?_⟩
  intro u v R K P J H B hK hCR hP hp hj hH hA hsup hB hlarge
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hCR
  have hl := loss_pos (2^s) hR
  have h := band_rows_lower hs (Nat.zero_lt_of_lt hK) hR hP hp hj hH (by positivity)
    hA hsup hB (by positivity : 0 < (2⁻¹:ℝ)^u)
    (fun hq => (he _ _ hCR hP hq 0 _).trans (precision_le u v))
    (diagonals_small hK) hlarge
  exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (precision_le u v) hl.le) _) h

end Chowla.Extract
end
end

-- Chowla.Extract.High
/-! # Extracting the transposed progressions at the first scale

The initial correlation is the one on the original word of length P H.
The tested order is s. The order of the extracted progressions is 2^s.
All parameters in the loss are given before the length of the word. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Extract
open Chowla.Reverse Chowla.Law Chowla.Sieve Chowla.Raise

variable {s u K P J H R d : ℕ} {B : ℤ → ℂ} {δ τ : ℝ} {W : IntegerWaves}

def shortLength (d u : ℕ) : ℕ := 2^(u+d)

def auxStep (H K : ℕ) : ℕ := H / (4*K)

def transposeDepth (c d u : ℕ) : ℕ := c * (precision u (u+d+3)+1)

def transposeGain (s c d u : ℕ) : ℝ :=
  ((2⁻¹:ℝ)^precision u (u+d+3) / loss (2^s) (transposeDepth c d u)) ^ (2^(2^s))

theorem transposeGain_pos {c : ℕ} (hc : 0 < c) (s d u : ℕ) :
    0 < transposeGain s c d u := by
  have hr : 0 < transposeDepth c d u := by unfold transposeDepth; positivity
  have hl := loss_pos (2^s) hr
  unfold transposeGain
  positivity

theorem auxStep_bounds (hK : 0 < K) (hH : 200^4 * (4*K) ≤ H) :
    200^4 ≤ auxStep H K ∧ 4*K*auxStep H K ≤ H ∧ H ≤ 8*K*auxStep H K := by
  have ha : 200^4 ≤ auxStep H K := (Nat.le_div_iff_mul_le (by positivity)).mpr hH
  have hb : H < (4*K)*(auxStep H K + 1) := by
    have hh := Nat.mod_add_div H (4*K)
    have hm := Nat.mod_lt H (by positivity : 0 < 4*K)
    unfold auxStep
    rw [mul_add, mul_one]
    omega
  have hc : auxStep H K + 1 ≤ 2 * auxStep H K := by omega
  refine ⟨ha,Nat.mul_div_le _ _,hb.le.trans ?_⟩
  exact (Nat.mul_le_mul_left (4*K) hc).trans_eq (by ring)

private theorem high_energy {v : ∀ _p : primes P, Fin (P*H) → ℂ}
    (hs : 0 < s) (hK : 0 < K) (hp : 200^4 ≤ P) (hj : 200^4 ≤ J)
    (hpad : 4*K*J ≤ H) (hsup : Supported (P*H) B) (hB : ∀ x, ‖B x‖ ≤ 1)
    (hδ : 0 ≤ δ) (hτ : 0 < τ) (hd : Direct W s K δ τ)
    (hv : Raise.LocalRows W.toWaves (primes P) (P*H) 1 v)
    (hc : 4*δ ≤ ‖finiteCorrelation (window (P*H)) B
      (fun x => 𝔼 p ∈ primes P, extend v p x)‖) :
    2 * (τ^(2^s) * δ) ≤ energy s K (P*H) (4*P*J*K) (primes P) (primes J) B := by
  have hj' : 0 < J := by omega
  have hp' : 0 < P := by omega
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hpad
  have hL : 4*P*J*K ≤ P*H := by
    rw [show 4*P*J*K = P*(4*K*J) by ring]
    exact Nat.mul_le_mul_left _ hpad
  exact (hasRows_of_localRows hv).energy hsup hB hs hK hδ hτ hd (Nat.mul_pos hp' hH)
    (band_nonempty hp) (band_nonempty hj) hL (fun _ h => (mem_primes.mp h).2.pos)
    (fun _ h => (mem_primes.mp h).2.pos) (displacement K) hc

def orderOffset (s : ℕ) : ℕ := Nat.log 2 (diagonalCost s) + 1

/-- All short lengths, the auxiliary scale, and the sieve depth are chosen
before B and the local tests. The direct implication is needed only at the
chosen short length, and only on individual atoms. -/
theorem high_zero (hs : 0 < s) :
    ∃ c : ℕ, 0 < c ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {δ τ : ℝ} {B : ℤ → ℂ}
      {v : ∀ _p : primes P, Fin (P*H) → ℂ},
      let d := orderOffset s
      let K := shortLength d u
      let J := auxStep H K
      let R := transposeDepth c d u
      200^4 * (4*K) ≤ H → 200^4 ≤ P → threshold (2^s) R ≤ P →
      Supported (P*H) B → (∀ x, ‖B x‖ ≤ 1) →
      0 ≤ δ → 0 < τ → (2⁻¹:ℝ)^u ≤ τ^(2^s) * δ → Direct W s K δ τ →
      Raise.LocalRows W.toWaves (primes P) (P*H) 1 v →
      4*δ ≤ ‖finiteCorrelation (window (P*H)) B (fun x => 𝔼 p ∈ primes P, extend v p x)‖ →
      transposeGain s c d u < rows (2^s) (padded (P*H) J) (primes J) B := by
  obtain ⟨c,hc,hcal⟩ := calibrated_rows hs
  refine ⟨c,hc,?_⟩
  intro u P H W δ τ B v d K J R hH hp hP hsup hB hδ hτ hcost hd hv hcorr
  have hK : 0 < K := by unfold K shortLength; positivity
  have hd' : diagonalCost s < 2^d :=
    Nat.lt_pow_succ_log_self (by decide : (1:ℕ) < 2) _
  have hk : diagonalCost s * 2^u < K := by
    rw [show K = 2^d * 2^u by unfold K shortLength; rw [Nat.add_comm, pow_add]]
    exact Nat.mul_lt_mul_of_pos_right hd' (by positivity)
  obtain ⟨hj,hpad,hupper⟩ := auxStep_bounds hK hH
  have hlow : 2*K*J ≤ H := (Nat.mul_le_mul_right J
    (Nat.mul_le_mul_right K (by decide : 2 ≤ 4))).trans hpad
  have hratio : (H:ℝ) ≤ 2^(u+d+3) * (J:ℝ) := by
    have he : 2^(u+d+3) = 8*K := by
      unfold K shortLength
      rw [pow_add, Nat.mul_comm]
      rfl
    exact_mod_cast (show H ≤ 2^(u+d+3)*J by rw [he]; exact hupper)
  have hen := high_energy hs hK hp hj hpad hsup hB hδ hτ hd hv hcorr
  exact hcal hk (le_refl R) hP hp hj hlow hratio hsup hB
    ((mul_le_mul_of_nonneg_left hcost (by norm_num : (0:ℝ) ≤ 2)).trans hen)

end Chowla.Extract
end
end

-- Chowla.Extract.Finite
/-! # Weighted extraction on finite blocks

Pass to the uniform prime band by diluting each test individually and
setting all unused tests to zero. The loss is at most the largest ratio
of a prime weight to its mass under the uniform law on the whole band. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators Classical ComplexConjugate

namespace Chowla.Extract
open Chowla.Reverse Chowla.Law Chowla.Sieve Chowla.Raise
open Chowla.Entropy Chowla.Entropy.Row Chowla.Levels

variable {N P s : ℕ} {S T : Finset ℕ} {D : ℝ} {w : S → ℝ} {W : IntegerWaves}
  {B : Fin N → ℂ} {v : ∀ _p : S, Fin N → ℂ}

/-- Pad a finite block by zero on both sides. -/
def padWord (B : Fin N → ℂ) (x : ℤ) : ℂ :=
  if h : 0 ≤ x ∧ x < N then B ⟨x.toNat,by omega⟩ else 0

theorem padWord_supported (B : Fin N → ℂ) : Supported N (padWord B) := by
  intro x hx
  exact dite_eq_right (fun h => hx (mem_Ico.mpr h))

theorem padWord_bound (hB : ∀ i, ‖B i‖ ≤ 1) (x : ℤ) : ‖padWord B x‖ ≤ 1 := by
  unfold padWord
  split
  · exact hB _
  · simp

@[simp] theorem padWord_apply (i : Fin N) : padWord B (i.val : ℤ) = B i := by
  rw [padWord, dite_eq_left (by omega)]
  simp

theorem padWord_pair (B : Fin N → ℂ) (C : ℤ → ℂ) :
    finiteCorrelation (window N) (padWord B) C = pair B (fun i => C i.val) := by
  have hw : (window N).card = N := by rw [Reverse.window, Int.card_Ico]; omega
  simp only [finiteCorrelation, expect_eq_sum_div_card, hw, pair, cav, uniformLaw,
    Fintype.card_fin, Complex.ofReal_inv, Complex.ofReal_natCast, ← mul_sum,
    div_eq_inv_mul, Complex.star_def]
  symm
  apply congrArg ((N:ℂ)⁻¹ * ·)
  refine sum_bij (fun i _ => (i.val : ℤ)) ?_ ?_ ?_ ?_
  · exact fun i _ => mem_Ico.mpr (by omega)
  · intro i _ j _ h
    exact Fin.ext (by omega)
  · intro x hx
    have := mem_Ico.mp hx
    exact ⟨⟨x.toNat,by omega⟩, mem_univ _, by dsimp; omega⟩
  · intro i _
    simp only [padWord_apply]

def dilute (T : Finset ℕ) (D : ℝ) (w : S → ℝ) (v : ∀ _p : S, Fin N → ℂ)
    (p : T) (n : Fin N) : ℂ :=
  if hp : p.val ∈ S then
    ((T.card : ℝ) * w ⟨p,hp⟩ / D) • v ⟨p,hp⟩ n
  else 0

theorem dilute_localRows (hD : 0 < D) (hw : ∀ p, 0 ≤ w p)
    (hcap : ∀ p, (T.card : ℝ) * w p ≤ D) (hv : LocalRows W.toWaves S N 1 v) :
    LocalRows W.toWaves T N 1 (dilute T D w v) := by
  intro p b
  by_cases hp : p.val ∈ S
  · obtain ⟨a,ha,he⟩ := hv ⟨p,hp⟩ b
    let t := (T.card : ℝ) * w ⟨p,hp⟩ / D
    have ht : 0 ≤ t := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw _)) hD.le
    have ht' : t ≤ 1 := (div_le_one hD).mpr (hcap _)
    refine ⟨t • a, (ha.scale t).mono (by simpa) (by simpa), ?_⟩
    intro n hn
    rw [dilute, dite_eq_left hp, he _ hn]
    rfl
  · refine ⟨0,Waves.Scaled.zero _ _,?_⟩
    intro n _
    rw [dilute, dite_eq_right hp]
    rfl

theorem dilute_mean (hD : 0 < D) (hst : S ⊆ T) (hT : T.Nonempty)
    (w : S → ℝ) (v : ∀ _p : S, Fin N → ℂ) (n : Fin N) :
    (D:ℂ) * (𝔼 p ∈ T, extend (dilute T D w v) p n.val) =
      cav w (fun p => v p n) := by
  have htc : (T.card:ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr hT).ne'
  have hdc : (D:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  let F (p : ℕ) := extend (dilute T D w v) p n.val
  have hz : ∀ p ∈ T, p ∉ S → F p = 0 := by
    intro p hp h
    unfold F
    rw [extend, dite_eq_left hp, dite_eq_left (by omega), dilute, dite_eq_right h]
  rw [expect_eq_sum_div_card, ← sum_subset hst hz, ← sum_coe_sort S F, sum_div, mul_sum, cav]
  refine sum_congr rfl fun p _ => ?_
  unfold F
  rw [extend, dite_eq_left (hst p.property), dite_eq_left (by omega), dilute,
    dite_eq_left p.property, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  simp only [Int.toNat_natCast, Fin.eta]
  field_simp

theorem dilute_pair (hD : 0 < D) (hst : S ⊆ T) (hT : T.Nonempty)
    (w : S → ℝ) (v : ∀ _p : S, Fin N → ℂ) (B : Fin N → ℂ) :
    D * ‖finiteCorrelation (window N) (padWord B)
          (fun x => 𝔼 p ∈ T, extend (dilute T D w v) p x)‖ =
      ‖pair B (fun n => cav w (fun p => v p n))‖ := by
  have hd : ‖(D:ℂ)‖ = D := by rw [Complex.norm_real, Real.norm_of_nonneg hD.le]
  rw [padWord_pair]
  conv_lhs => lhs; rw [← hd]
  rw [← norm_mul]
  apply congrArg norm
  rw [pair, pair, ← mul_cav]
  refine cav_congr fun n => ?_
  rw [← dilute_mean hD hst hT w v n, map_mul, Complex.conj_ofReal, mul_left_comm]

end Chowla.Extract
end
end

-- Chowla.Extract.Weighted
/-! # The transposed progressions from a finite weighted prime average -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Extract
open Chowla.Reverse Chowla.Law Chowla.Sieve Chowla.Raise
open Chowla.Entropy.Row Chowla.Levels

variable {s P : ℕ} {S : Finset ℕ} {D : ℝ}

/-- The reciprocal weights have density at most twice the inverse
proportion of retained primes. -/
theorem band_weight_cap (hS : S ⊆ primes P) (hD : 0 < D)
    (hcount : 2 * ((primes P).card:ℝ) ≤ D * S.card) (p : S) :
    ((primes P).card:ℝ) * Band.weight S p.val ≤ D := by
  have hprime : ∀ q ∈ S, Nat.Prime q := fun q hq => (mem_primes.mp (hS hq)).2
  have hp : (0:ℝ) < p.val := Nat.cast_pos.mpr (hprime _ p.property).pos
  have hm := Band.mass_pos hprime ⟨p,p.property⟩
  have he : (S.card:ℝ) ≤ 2 * (p.val:ℝ) * Band.mass S := by
    calc
      _ = ∑ q ∈ S, (1:ℝ) := by simp
      _ ≤ ∑ q ∈ S, 2 * (p.val:ℝ) * (1 / (q:ℝ)) := by
        refine sum_le_sum fun q hq => ?_
        rw [← mul_div_assoc, mul_one, one_le_div (Nat.cast_pos.mpr (hprime q hq).pos)]
        exact_mod_cast ((mem_primes.mp (hS hq)).1.2.le).trans
          (Nat.mul_le_mul_left 2 (mem_primes.mp (hS p.property)).1.1)
      _ = _ := by rw [← mul_sum, Band.mass]
  rw [Band.weight, ← mul_div_assoc, mul_one, div_le_iff₀ (mul_pos hp hm)]
  apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).mp
  exact hcount.trans ((mul_le_mul_of_nonneg_left he hD.le).trans_eq (by ring))

/-- Quantitative weighted first-scale extraction. The support of the
prime measure may be a strict subset of the full dyadic band. -/
theorem high_finite (hs : 0 < s) :
    ∃ c : ℕ, 0 < c ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {D δ τ : ℝ} {S : Finset ℕ}
      {w : S → ℝ} {B : Fin (P*H) → ℂ} {v : ∀ _p : S, Fin (P*H) → ℂ},
      let d := orderOffset s
      let K := shortLength d u
      let J := auxStep H K
      let R := transposeDepth c d u
      200^4 * (4*K) ≤ H → 200^4 ≤ P → threshold (2^s) R ≤ P →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) → (∀ i, ‖B i‖ ≤ 1) →
      0 ≤ δ → 0 < τ → (2⁻¹:ℝ)^u ≤ τ^(2^s) * δ → Direct W s K δ τ →
      LocalRows W.toWaves S (P*H) 1 v →
      4*D*δ ≤ ‖pair B (fun n => cav w (fun p => v p n))‖ →
      transposeGain s c d u < rows (2^s) (padded (P*H) J) (primes J) (padWord B) := by
  obtain ⟨c,hc,h⟩ := high_zero hs
  refine ⟨c,hc,?_⟩
  intro u P H W D δ τ S w B v d K J R hH hp hP hS hD hw hcap hB hδ hτ hcost hd hv hcorr
  refine h hH hp hP (padWord_supported B) (padWord_bound hB) hδ hτ hcost hd
    (dilute_localRows hD hw hcap hv) ?_
  apply (mul_le_mul_iff_right₀ hD).mp
  rw [dilute_pair hD hS (band_nonempty hp), show D*(4*δ) = 4*D*δ by ring]
  exact hcorr

end Chowla.Extract
end
end

-- Chowla.Extract.Dyadic
/-! # Dyadic bounds for the finite witness

At each fixed order s, u bits of accuracy require a short length
exponential in u and a prime scale exponential in a quadratic in u.
The transposed progression average loses at most linearly many bits. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Extract
open Chowla.Law Chowla.Sieve Chowla.Raise
open Chowla.Entropy.Row Chowla.Levels

variable {s c d u : ℕ}

private lemma depth_upper (c d u : ℕ) :
    transposeDepth c d u ≤ c*(d+22)*(u+1) := by
  rw [transposeDepth, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  unfold precision
  nlinarith

private lemma threshold_upper (s : ℕ) {R : ℕ} (hR : 0 < R) :
    threshold s R ≤ 2^(53*2^s*R^2) := by
  have h1 := Nat.mul_le_mul_right (2^s) (show R+1 ≤ 2*R by omega)
  have h2 : 1 ≤ R * 2^s := Nat.mul_pos hR (by positivity)
  have hm : level s R ≤ 53*2^s*R := by
    unfold level
    linarith only [h1, h2]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  exact (Nat.mul_le_mul_left R hm).trans_eq (by ring)

private lemma loss_upper (s : ℕ) :
    ∃ E : ℕ, ∀ R : ℕ, 0 < R → loss s R ≤ (2:ℝ)^(E+9*R) := by
  obtain ⟨E, hE⟩ := pow_unbounded_of_one_lt (lossConstant s) (by norm_num : (1:ℝ)<2)
  refine ⟨E,?_⟩
  intro R hR
  have h : (R:ℝ) ≤ 2^R := by exact_mod_cast R.lt_two_pow_self.le
  rw [pow_add, mul_comm 9 R, pow_mul]
  exact (loss_le s hR).trans (mul_le_mul hE.le
    (pow_le_pow_left₀ (by positivity) h _) (by positivity) (by positivity))

private lemma gain_lower (s d : ℕ) (hc : 0 < c) :
    ∃ A : ℕ, ∀ u : ℕ, (2⁻¹:ℝ)^(A*(u+1)) ≤ transposeGain s c d u := by
  obtain ⟨E,hE⟩ := loss_upper (2^s)
  refine ⟨(d+22+E+9*(c*(d+22))) * 2^(2^s), ?_⟩
  intro u
  have hr : 0 < transposeDepth c d u := by unfold transposeDepth; positivity
  have hh : precision u (u+d+3) + (E+9*transposeDepth c d u) ≤
      (d+22+E+9*(c*(d+22)))*(u+1) := by
    unfold precision
    nlinarith [depth_upper c d u]
  rw [Nat.mul_right_comm, pow_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num) hh).trans ?_
  rw [pow_add, inv_pow 2 (E+_), ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (loss_pos _ hr) (hE _ hr)

private lemma calibration (s d : ℕ) (hc : 0 < c) :
    ∃ C : ℕ, 0 < C ∧ ∀ u : ℕ,
      200^4 * (4*shortLength d u) ≤ 2^(C*(u+1)) ∧
      200^4 ≤ 2^(C*(u+1)^2) ∧
      threshold (2^s) (transposeDepth c d u) ≤ 2^(C*(u+1)^2) ∧
      (2⁻¹:ℝ)^(C*(u+1)) ≤ transposeGain s c d u := by
  obtain ⟨A,hA⟩ := gain_lower s d hc
  let B := 53*2^(2^s)*(c*(d+22))^2
  let C := A+B+d+34
  refine ⟨C,by unfold C; omega,?_⟩
  intro u
  have hc' : d+34 ≤ C := by unfold C; omega
  refine ⟨?_,?_,?_,?_⟩
  · have h : 200^4 * 4 ≤ (2:ℕ)^34 := by decide
    rw [← Nat.mul_assoc, shortLength]
    refine (Nat.mul_le_mul_right _ h).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  · exact (show 200^4 ≤ (2:ℕ)^34 by decide).trans (Nat.pow_le_pow_right (by decide)
      ((show 34 ≤ C by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))))
  · have hr : 0 < transposeDepth c d u := by unfold transposeDepth; positivity
    refine (threshold_upper _ hr).trans (Nat.pow_le_pow_right (by decide) ?_)
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (depth_upper c d u) 2)).trans ?_
    rw [mul_pow, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (show B ≤ C by unfold C; omega)
  · exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
      (Nat.mul_le_mul_right _ (show A ≤ C by unfold C; omega))).trans (hA u)

/-- One constant controls the required lengths and resulting signal. -/
theorem high_dyadic (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {D δ τ : ℝ} {S : Finset ℕ}
      {w : S → ℝ} {B : Fin (P*H) → ℂ} {v : ∀ _p : S, Fin (P*H) → ℂ},
      let K := shortLength (orderOffset s) u
      let J := auxStep H K
      2^(C*(u+1)) ≤ H → 2^(C*(u+1)^2) ≤ P →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) → (∀ i, ‖B i‖ ≤ 1) →
      0 ≤ δ → 0 < τ → (2⁻¹:ℝ)^u ≤ τ^(2^s) * δ → Direct W s K δ τ →
      LocalRows W.toWaves S (P*H) 1 v →
      4*D*δ ≤ ‖pair B (fun n => cav w (fun p => v p n))‖ →
      (2⁻¹:ℝ)^(C*(u+1)) < rows (2^s) (padded (P*H) J) (primes J) (padWord B) := by
  obtain ⟨c,hc,h⟩ := high_finite hs
  obtain ⟨C,hC,hcal⟩ := calibration s (orderOffset s) hc
  refine ⟨C,hC,?_⟩
  intro u P H W D δ τ S w B v K J hH hP hS hD hw hcap hB hδ hτ hcost hd hv hcorr
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hcal u
  exact h₄.trans_lt (h (h₁.trans hH) (h₂.trans hP) (h₃.trans hP) hS hD hw hcap
    hB hδ hτ hcost hd hv hcorr)

end Chowla.Extract
end
end
