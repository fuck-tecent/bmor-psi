import Conjectures.Erdos.Oai14Beal.SpectralBoundPart01
import Conjectures.Erdos.P364.SpectralData
import Mathlib

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, specialize the EMW inequality and prove step-one bounds.
-/

/- Twist.lean -/
section
namespace BealWork.SplitPrimes
noncomputable section
open Finset Real

def sign (n : ℕ) : ℤ :=
  if n = 1 ∨ n = 11 then 1 else if n = 5 ∨ n = 7 then -1 else 0

def step (n : ℕ) : ℤ :=
  if 1 ≤ n ∧ n ≤ 4 then 1 else if 7 ≤ n ∧ n ≤ 10 then -1 else 0

def χ (n : ℕ) : ℝ := sign (n % 12)
def a (n : ℕ) : ℝ := step (n % 12)

theorem chi_mul (n m : ℕ) : χ (n*m) = χ n * χ m := by
  have h : ∀ i j : Fin 12, sign (i.val*j.val % 12) = sign i.val * sign j.val := by
    decide +kernel
  unfold χ
  rw [Nat.mul_mod, ← Int.cast_mul]
  exact congrArg (Int.cast : ℤ → ℝ)
    (h ⟨_,Nat.mod_lt n (by decide)⟩ ⟨_,Nat.mod_lt m (by decide)⟩)

theorem chi_step (n : ℕ) : χ (n+1) = a (n+1) - a n := by
  have h : ∀ i : Fin 12, sign ((i.val+1) % 12) =
      step ((i.val+1) % 12) - step i.val := by decide +kernel
  unfold χ a
  rw [Nat.add_mod, ← Int.cast_sub]
  exact congrArg (Int.cast : ℤ → ℝ) (h ⟨_,Nat.mod_lt n (by decide)⟩)

theorem chi_abs (n : ℕ) : |χ n| ≤ 1 := by
  unfold χ sign
  split_ifs <;> norm_num

theorem a_abs (n : ℕ) : |a n| ≤ 1 := by
  unfold a step
  split_ifs <;> norm_num

def partialSum (f : ℕ → ℝ) (N : ℕ) := ∑ i ∈ Icc 1 N, χ i * f i

theorem shift {m n : ℕ} (hmn : m ≤ n) (f : ℕ → ℝ)
    (hf : ∀ j ≥ m+1, 0 ≤ f j) (hd : ∀ j ≥ m+1, f (j+1) ≤ f j) :
    |partialSum f n - partialSum f m| ≤ 2 * f (m+1) := by
  have bound (j : ℕ) (hj : m+1 ≤ j) : |a (j-1) * f j| ≤ f j := by
    rw [abs_mul, abs_of_nonneg (hf j hj)]
    exact mul_le_of_le_one_left (hf j hj) (a_abs _)
  have aux (j : ℕ) (hj : m ≤ j) :
      |partialSum f j - partialSum f m - a j * f (j+1)| ≤ 2 * f (m+1) - f (j+1) := by
    induction j, hj using Nat.le_induction with
    | base =>
      rw [sub_self, zero_sub, abs_neg, two_mul, add_sub_cancel_right]
      exact bound (m+1) le_rfl
    | succ j hj ih =>
      have h := hd (j+1) (by omega)
      have h₁ : partialSum f (j+1) = partialSum f j + χ (j+1) * f (j+1) := by
        unfold partialSum
        rw [sum_Icc_succ_top (by omega)]
      rw [h₁, chi_step, show partialSum f j + (a (j+1) - a j) * f (j+1) -
          partialSum f m - a (j+1) * f (j+1+1) =
        (partialSum f j - partialSum f m - a j * f (j+1)) +
          a (j+1) * (f (j+1) - f (j+1+1)) by ring]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [mul_le_of_le_one_left (sub_nonneg.mpr h) (a_abs (j+1))]
  have h := abs_sub_le (partialSum f n - partialSum f m) (a n * f (n+1)) 0
  rw [sub_zero, sub_zero] at h
  have hb : |a n * f (n+1)| ≤ f (n+1) := bound (n+1) (by omega)
  linarith [aux n hmn]

def harmonic (N : ℕ) := partialSum (fun n => 1 / n) N

theorem harmonic_diff {m n : ℕ} (hmn : m ≤ n) :
    |harmonic n - harmonic m| ≤ 2 / ((m:ℝ) + 1) := by
  have h := shift hmn (fun j => 1 / j) (fun j _ => by positivity)
    (fun j hj => one_div_le_one_div_of_le (by exact_mod_cast (show 0 < j by omega))
      (by exact_mod_cast j.le_succ))
  simpa only [harmonic, Nat.cast_add_one, ← mul_div_assoc, mul_one] using h

theorem harmonic_lower {n : ℕ} (hn : 4 ≤ n) : 1/2 ≤ harmonic n := by
  have h₄ : harmonic 4 = 1 := by
    norm_num [harmonic, partialSum, show Icc 1 4 = ({1,2,3,4} : Finset ℕ) by decide,
      χ, sign]
  have h := (abs_le.mp (harmonic_diff hn)).1
  rw [h₄] at h
  norm_num at h
  linarith

def logSum := partialSum (fun j => log j / j)

theorem logSum_bound {n : ℕ} (hn : 4 ≤ n) :
    |logSum n| ≤ |logSum 4| + 2 * (log 5 / 5) := by
  have h : |logSum n - logSum 4| ≤ 2 * (log 5 / 5) := by
    have ht (j : ℕ) (hj : 4+1 ≤ j) : exp 1 ≤ (j:ℝ) :=
      (show exp 1 ≤ 5 by linarith [exp_one_lt_d9]).trans (by exact_mod_cast hj)
    have hs := shift hn (fun j => log j / j)
      (fun j hj => div_nonneg (log_nonneg (by exact_mod_cast (show 1 ≤ j by omega)))
        (Nat.cast_nonneg _))
      (fun j hj => log_div_self_antitoneOn (ht j hj) (ht (j+1) (by omega))
        (by exact_mod_cast j.le_succ))
    norm_num [logSum] at hs ⊢
    exact hs
  have := abs_sub_le (logSum n) (logSum 4) 0
  rw [sub_zero, sub_zero] at this
  linarith

end
end BealWork.SplitPrimes
end

/- TwistConv.lean -/
section
namespace BealWork.SplitPrimes
noncomputable section
open Finset Real Chebyshev
open ArithmeticFunction hiding log id

def coeff (d : ℕ) : ℝ := χ d * Λ d / d
def total (N : ℕ) : ℝ := ∑ d ∈ Icc 1 N, coeff d

theorem unfold_log (N : ℕ) :
    logSum N = ∑ d ∈ Icc 1 N, coeff d * harmonic (N/d) := by
  calc
    _ = ∑ j ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d ∣ j then χ j * Λ d / j else 0 := by
      unfold logSum partialSum
      refine sum_congr rfl fun j hj => ?_
      have hj := mem_Icc.mp hj
      have hd : ((Icc 1 N).filter fun d => d ∣ j) = j.divisors := by
        ext d
        rw [mem_filter, mem_Icc, Nat.mem_divisors]
        refine ⟨fun h => ⟨h.2, by omega⟩, fun h => ⟨⟨?_, ?_⟩,h.1⟩⟩
        · exact Nat.pos_of_dvd_of_pos h.1 hj.1
        · exact (Nat.le_of_dvd hj.1 h.1).trans hj.2
      rw [← sum_filter, hd, ← sum_div, ← mul_sum, vonMangoldt_sum, mul_div_assoc]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      have hd := mem_Icc.mp hd
      rw [← sum_filter, harmonic, partialSum, mul_sum]
      symm
      refine sum_bij (fun m _ => d*m) ?_ ?_ ?_ ?_
      · intro m hm
        have hm := mem_Icc.mp hm
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd.1 hm.1,
          (Nat.mul_comm d m) ▸ ((Nat.le_div_iff_mul_le hd.1).mp hm.2)⟩, dvd_mul_right ..⟩
      · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd.1 h
      · intro j hj
        obtain ⟨hj,m,rfl⟩ := mem_filter.mp hj
        have hj := mem_Icc.mp hj
        refine ⟨m,mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hd.1).mpr ?_⟩,rfl⟩
        · by_contra! h
          have : m = 0 := by omega
          simp [this] at hj
        · simpa only [Nat.mul_comm m d] using hj.2
      · intro m hm
        rw [coeff,chi_mul,Nat.cast_mul]
        ring

theorem tail_bound {N d : ℕ} (hd : d ∈ Icc 1 N) :
    |coeff d * (harmonic N - harmonic (N/d))| ≤ Λ d * (2 / N) := by
  obtain ⟨hd, hdN⟩ := mem_Icc.mp hd
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hn : 0 < (N:ℝ) := by exact_mod_cast hd.trans hdN
  have hp : 0 ≤ Λ d := vonMangoldt_nonneg
  rw [abs_mul,coeff,abs_div,abs_mul,abs_of_pos hd', abs_of_nonneg hp]
  have h : (N:ℝ) < (↑(N/d) + 1) * (d:ℝ) := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (N/d))
  have hu := harmonic_diff (Nat.div_le_self N d)
  calc
    _ ≤ 1 * Λ d / d * (2 / (↑(N/d) + 1)) := by gcongr; exact chi_abs d
    _ = Λ d * (2 / ((↑(N/d) + 1) * d)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := by gcongr

def bound : ℝ := 2 * (|logSum 4| + 2 * (log 5 / 5) + (log 4 + 4) * 2)

theorem total_bound {N : ℕ} (hn : 4 ≤ N) : |total N| ≤ bound := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hdiff : |total N * harmonic N - logSum N| ≤ (log 4 + 4) * 2 := by
    rw [unfold_log, total, sum_mul, ← sum_sub_distrib]
    simp only [← mul_sub]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun d hd => tail_bound hd).trans ?_)
    rw [← sum_mul]
    have hcheb := psi_le_const_mul_self hn'.le
    rw [psi, Nat.floor_natCast, show Ioc 0 N = Icc 1 N by ext n; simp [Nat.succ_le_iff]] at hcheb
    exact (mul_le_mul_of_nonneg_right hcheb (by positivity : (0:ℝ) ≤ 2 / N)).trans_eq
      (by field_simp)
  have h₀ := harmonic_lower hn
  have h := abs_sub_le (total N * harmonic N) (logSum N) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_pos (show 0 < harmonic N by linarith)] at h
  unfold bound
  linarith [logSum_bound hn,mul_le_mul_of_nonneg_left h₀ (abs_nonneg (total N))]

end
end BealWork.SplitPrimes
end

/- SplitMass.lean -/
section
namespace BealWork.SplitPrimes
noncomputable section
open Finset Real OAI.NumberTheory.Beal
open ArithmeticFunction hiding log id
open scoped Classical

def power (n : ℕ) : ℝ := (if n.Prime then 0 else Λ n) / n

lemma power_nn (n : ℕ) : 0 ≤ power n := by
  unfold power
  split_ifs
  · simp
  · exact div_nonneg vonMangoldt_nonneg (by positivity)

lemma summable_power : Summable power := by
  convert vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1) using 1
  funext n
  simp [power,vonMangoldt.residueClass,Subsingleton.elim (n : ZMod 1) 0]

def cut (x : ℝ) := ⌈exp x⌉₊ - 1
lemma le_cut {x : ℝ} {n : ℕ} : n ≤ cut x ↔ (n:ℝ) < exp x := by
  have : 0 < ⌈exp x⌉₊ := Nat.ceil_pos.mpr (exp_pos _)
  rw [← Nat.lt_ceil]
  unfold cut
  omega

def initial (x : ℝ) := (PrimeEstimate.primes x).filter (fun p => log p.val < x)
lemma mem_initial {x : ℝ} {p : Nat.Primes} : p ∈ initial x ↔ log p.val < x := by
  rw [initial, mem_filter, PrimeEstimate.mem_primes]
  exact and_iff_right_of_imp LT.lt.le

def M (p : Nat.Primes) := χ p.val * (log p.val / p.val)
def C : ℝ := bound + ∑' n, power n

lemma initial_bound {x : ℝ} (hx : log 4 < x) :
    |∑ p ∈ initial x, M p| ≤ C := by
  have hx4 : 4 ≤ cut x := by
    rw [le_cut, ← log_lt_iff_lt_exp (by norm_num)]
    simpa using hx
  let s := Icc 1 (cut x)
  have eq : (∑ p ∈ initial x, M p) = ∑ n ∈ s, if n.Prime then coeff n else 0 := by
    rw [← sum_filter]
    refine sum_bij (fun p _ => p.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ ?_
    · intro p hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨p.property.pos,
        le_cut.mpr ((log_lt_iff_lt_exp (Echo.p_pos p)).mp (mem_initial.mp hp))⟩,p.property⟩
    · intro n hn
      obtain ⟨h,hp⟩ := mem_filter.mp hn
      let p : Nat.Primes := ⟨n,hp⟩
      exact ⟨p,mem_initial.mpr ((log_lt_iff_lt_exp (Echo.p_pos p)).mpr
        (le_cut.mp (mem_Icc.mp h).2)),rfl⟩
    · intro p _
      rw [M,coeff,vonMangoldt_apply_prime p.property,mul_div_assoc]
  let R := ∑ n ∈ s, if n.Prime then coeff n else 0
  have hR : |R - total (cut x)| ≤ ∑' n, power n := by
    unfold R total
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans
      (summable_power.sum_le_tsum s fun n _ => power_nn n))
    intro n _
    unfold power
    split_ifs
    · simp
    · rw [zero_sub,abs_neg,coeff,abs_div,abs_mul,abs_of_nonneg vonMangoldt_nonneg,
        abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left vonMangoldt_nonneg (chi_abs n)) (by positivity)
  rw [eq]
  change |R| ≤ _
  have h := abs_sub_le R (total (cut x)) 0
  rw [sub_zero,sub_zero] at h
  unfold C
  linarith [total_bound hx4]

lemma interval_bound {x y : ℝ} (hx : log 4 < x) (hxy : x ≤ y) :
    -(2 * C) ≤ ∑ p ∈ Echo.primes x y, M p := by
  have hs : initial x ⊆ initial y := fun p hp =>
    mem_initial.mpr ((mem_initial.mp hp).trans_le hxy)
  have he : Echo.primes x y = initial y \ initial x := by
    ext p
    rw [Echo.mem_primes, mem_sdiff, mem_initial, mem_initial, not_lt, and_comm]
  rw [he, sum_sdiff_eq_sub hs]
  linarith [(abs_le.mp (initial_bound hx)).2,
    (abs_le.mp (initial_bound (hx.trans_le hxy))).1]

def Split (p : Nat.Primes) : Prop := p.val % 12 = 1 ∨ p.val % 12 = 11
def mass (x y : ℝ) := ∑ p ∈ (Echo.primes x y).filter Split, log p.val / p.val

theorem split_mass {u x y : ℝ} (h : Echo.Clear u 1) (hu : log 4 < u)
    (hx : u ≤ x) (hxy : x ≤ y) :
    (y-x)/2 - (C+1) ≤ mass x y := by
  have he : 2 * mass x y = (∑ p ∈ Echo.primes x y, log p.val / p.val) +
      ∑ p ∈ Echo.primes x y, M p := by
    rw [mass, sum_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have hl : log 4 < log p.val := (hu.trans_le hx).trans_le (Echo.mem_primes.mp hp).1
    have h4 : 4 < p.val := by
      exact_mod_cast (log_lt_log_iff (by norm_num) (Echo.p_pos p)).mp hl
    have h2 := p.property.eq_two_or_odd
    have h3 : ¬3 ∣ p.val := by
      intro ha
      exact (by omega : p.val ≠ 3) ((Nat.prime_dvd_prime_iff_eq (by decide) p.property).mp ha).symm
    have hr : p.val % 12 = 1 ∨ p.val % 12 = 5 ∨ p.val % 12 = 7 ∨ p.val % 12 = 11 := by
      omega
    rcases hr with hr|hr|hr|hr <;> norm_num [Split, M, χ, hr, sign] <;> ring
  linarith [(abs_le.mp (h x y hx hxy)).1, interval_bound (hu.trans_le hx) hxy]

end
end BealWork.SplitPrimes
end

/- SplitFrob.lean -/
section
namespace BealWork.SplitPrimes

open OAI.NumberTheory.Beal NumberField OAI.NumberTheory.Transcendence.Arith

private lemma three_test : IsSquare ((2:ℕ) : ZMod 3) ↔ (2:ℕ) = 1 := by
  unfold IsSquare
  decide

lemma split_iff_sq {p : Nat.Primes} (hp : 3 < p.val) :
    Split p ↔ IsSquare (3 : ZMod p.val) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h2 := p.property.eq_two_or_odd
  have h3 : ¬3 ∣ p.val := by
    intro ha
    exact hp.ne ((Nat.prime_dvd_prime_iff_eq (by decide) p.property).mp ha)
  have hp3 : (p.val : ZMod 3) = ↑(p.val % 3) := by simp
  have ha : p.val % 4 = 1 ∨ p.val % 4 = 3 := by omega
  have hb : IsSquare (p.val : ZMod 3) ↔ p.val % 3 = 1 := by
    rw [hp3]
    rcases show p.val % 3 = 1 ∨ p.val % 3 = 2 by omega with h|h
    · simp [h]
    · rw [h]
      show IsSquare ((2:ℕ) : ZMod 3) ↔ (2:ℕ) = 1
      exact three_test
  have hc : (3:ZMod p.val) = ((3:ℕ) : ZMod p.val) := by norm_num
  unfold Split
  rw [hc]
  rcases ha with h|h
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h (by decide),hb]
    omega
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h (by decide)
      (by exact hp.ne'),hb]
    omega

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable (B : QuadraticBase K) (v : FinPlace K)

lemma agrees {n : ℤ} : v.abv (n : K) < 1 ↔ (n : ZMod v.resPrime.val) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← v.intCast_mem, ← v.abv_lt_one_iff]
  simp

lemma split_iff_frob (hp : 3 < v.resPrime.val) :
    Split v.resPrime ↔ frob v ∈ B.subgroup := by
  let p := v.resPrime.val
  have : Fact p.Prime := ⟨v.resPrime.property⟩
  have hp' : 3 < p := hp
  have hv : (3 : ZMod p) ≠ 0 := by
    have h : ¬p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) hp'
    simpa using (show ((3:ℕ):ZMod p) ≠ 0 by rw [Ne, ZMod.natCast_eq_zero_iff]; exact h)
  have hr : v.abv (B.root : K) = 1 := by
    have hh : v.abv (3:K) = 1 := by
      have ha (n : ℕ) (hn : ¬v.resPrime.val ∣ n) : v.abv n = 1 := by
        simpa using (v.abv_eq_one_iff (n : 𝓞 K)).mpr ((v.natCast_mem n).not.mpr hn)
      simpa using ha 3 (Nat.not_dvd_of_pos_of_lt (by decide) hp)
    rw [← B.square,map_pow] at hh
    exact (sq_eq_one_iff.mp hh).resolve_right (by
      have := v.abv.nonneg (B.root : K); linarith)
  have h2 : v.resPrime.val % 2 = 1 := by
    have := v.resPrime.property.eq_two_or_odd
    omega
  have e : (B.root:K)^v.resPrime.val = 3^(p/2)*(B.root:K) := by
    conv_lhs => rw [show v.resPrime.val = 2*(p/2)+1 from by unfold p; omega]
    rw [pow_succ,pow_mul,B.square]
  have h := frob_spec v B.root
  rw [e] at h
  rw [split_iff_sq hp,ZMod.euler_criterion p hv]
  change _ ↔ frob v (B.root:K) = B.root
  rcases B.polar (frob v) with h'|h'
  · rw [h', ← one_mul (B.root:K)] at h
    have he : v.abv ((↑(1-3^(p/2):ℤ) : K) * B.root) < 1 := by
      push_cast; simpa only [one_mul,sub_mul] using h
    rw [map_mul, hr, mul_one, agrees] at he
    push_cast at he
    exact iff_of_true (sub_eq_zero.mp he).symm h'
  · have he : v.abv ((↑(-1-3^(p/2):ℤ) : K) * B.root) < 1 := by
      rw [h'] at h
      push_cast; simpa only [neg_one_mul,sub_mul] using h
    rw [map_mul, hr, mul_one, agrees] at he
    push_cast at he
    have hne : (-1:ZMod p) ≠ 1 := by
      intro heq
      have : ((2:ℕ) : ZMod p) = 0 := by norm_num; linear_combination -heq
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < p)
        ((ZMod.natCast_eq_zero_iff ..).mp this)
    exact iff_of_false (fun h₁ => hne ((sub_eq_zero.mp he).trans h₁))
      (fun h₁ => neg_ne_self.mpr B.root_ne (h'.symm.trans h₁))

lemma split_large (p : Nat.Primes) (hp : Split p) : 3 < p.val := by
  have := p.property.one_lt
  unfold Split at hp
  omega

end BealWork.SplitPrimes
end

/- EchoSum.lean -/
section
namespace OAI.NumberTheory.Beal.Echo
open Real MeasureTheory Profile
open scoped Classical

variable (D E : Band) (κ : ℕ → ℝ) (hk : ∀ i, 0 < κ i)
include hk
private theorem shifted_rescale (p : Nat.Primes) (i : ℕ) (u : ℝ) :
    profile D (κ i) E p (κ i*p.val/2*u) =
      if p.val*(κ i*u) ∈ E ∧ u ∈ D then log p.val / p.val * (2 * u⁻¹) else 0 := by
  have := p_pos p
  have hi := hk i
  rw [profile, show 2*(κ i*p.val/2*u)/(κ i*p.val) = u by field_simp,
    show 2*(κ i*p.val/2*u) = p.val*(κ i*u) by ring]
  split
  · rename_i h
    have := D.mem_pos h.2
    field_simp
  · rfl

theorem sum_shifted (N : ℕ) (s : Finset Nat.Primes) (B : ℝ)
    (hs : ∀ u ∈ D, B ≤ ∑ i ∈ Finset.range N,
      ∑ p ∈ s.filter (fun p => p.val*(κ i*u) ∈ E), log p.val / p.val) :
    B * (2 * D.width) ≤ ∑ i ∈ Finset.range N, ∑ p ∈ s, amount D (κ i) E p := by
  let f (i : ℕ) (p : Nat.Primes) (u : ℝ) := profile D (κ i) E p (κ i*p.val/2*u)
  have hc (i : ℕ) (p : Nat.Primes) : 0 < κ i*p.val/2 :=
    div_pos (mul_pos (hk i) (p_pos p)) zero_lt_two
  have hi (i : ℕ) (p : Nat.Primes) (_ : p ∈ s) : Integrable (f i p) logHaar :=
    (logHaar_integrable_mul (hc i p) _).mpr
      (by simpa only [sub_zero] using (window D (hk i) E p).logIntegrable)
  have ht (i : ℕ) (_ : i ∈ Finset.range N) :
      Integrable (fun u => ∑ p ∈ s, f i p u) logHaar := integrable_finsetSum s (hi i)
  calc
    _ = ∫ u, (D : Set ℝ).indicator (fun u => B * (2*u⁻¹)) u ∂logHaar := by
      rw [integral_indicator D.measurableSet, integral_const_mul, integral_const_mul,
        D.integral_inv]
    _ ≤ ∫ u, ∑ i ∈ Finset.range N, ∑ p ∈ s, f i p u ∂logHaar := by
      refine integral_mono ((integrable_indicator_iff D.measurableSet).mpr
        ((D.integrable_inv.const_mul _).const_mul _))
          (integrable_finsetSum (Finset.range N) ht) ?_
      intro u
      by_cases hu : u ∈ (D : Set ℝ)
      · rw [Set.indicator_of_mem hu]
        have := D.mem_pos hu
        refine (mul_le_mul_of_nonneg_right (hs u hu) (by positivity)).trans_eq ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [f, shifted_rescale D E κ hk, show u ∈ D from hu, and_true]
      · rw [Set.indicator_of_notMem hu]
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun p _ =>
          profile_nonneg D (hk i) E p _
    _ = _ := by
      rw [integral_finsetSum _ ht]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum s (hi i)]
      exact Finset.sum_congr rfl fun p _ =>
        logHaar_integral_mul (hc i p) (profile D (κ i) E p)

end OAI.NumberTheory.Beal.Echo
end

/- SplitTiles.lean -/
section
namespace BealWork.SplitPrimes
noncomputable section
open OAI.NumberTheory.Beal Real Finset
open scoped Classical

def cumulative (x : ℝ) := ∑ p ∈ (initial x).filter Split, log p.val / p.val

theorem mass_eq {x y : ℝ} (hxy : x ≤ y) : mass x y = cumulative y - cumulative x := by
  have hm : (initial x).filter Split ⊆ (initial y).filter Split :=
    filter_subset_filter _ (fun p hp => mem_initial.mpr ((mem_initial.mp hp).trans_le hxy))
  have h : (Echo.primes x y).filter Split = (initial y).filter Split \ (initial x).filter Split := by
    ext p
    simp only [mem_filter, mem_sdiff, Echo.mem_primes, mem_initial]
    by_cases h : Split p <;> simp [h, and_comm]
  rw [mass, h, sum_sdiff_eq_sub hm, cumulative, cumulative]

theorem mem_log {E : Band} (p : Nat.Primes) {κ t : ℝ} (hk : 0 < κ) (ht : 0 < t) :
    p.val * (κ*t) ∈ E ↔
      log E.lo - (log κ + log t) ≤ log p.val ∧ log p.val < log E.hi - (log κ + log t) := by
  have hx := mul_pos (Echo.p_pos p) (mul_pos hk ht)
  rw [Band.mem_iff, ← log_le_log_iff E.pos hx, ← log_lt_log_iff hx E.hi_pos,
    log_mul (Echo.p_pos p).ne' (mul_pos hk ht).ne', log_mul hk.ne' ht.ne',
    sub_le_iff_le_add, lt_sub_iff_add_lt]

theorem tile_sum {u w : ℝ} (hc : Echo.Clear u 1) (hu : log 4 < u)
    (D E : Band) (κ : ℕ → ℝ) (hk : ∀ i, 0 < κ i)
    (hd : ∀ i, log (κ (i+1)) = log (κ i) + E.len)
    {N : ℕ} (hN : 0 < N)
    (hl : ∀ i < N, u ≤ log (E.lo/κ i) - log D.hi)
    (hh : ∀ i < N, log (E.lo/κ i) - log D.lo + E.len ≤ w) :
    (N * E.len / 2 - (C+1)) * (2 * D.width) ≤
      ∑ i ∈ range N, ∑ p ∈ (Echo.primes u w).filter Split, Echo.amount D (κ i) E p := by
  apply Echo.sum_shifted D E κ hk
  intro t ht
  let y (i : ℕ) := log E.hi - (log (κ i) + log t)
  have ht0 := D.mem_pos ht
  have hy (i : ℕ) : y (i+1) = log E.lo - (log (κ i) + log t) := by
    unfold y
    rw [hd,E.len_eq]
    ring
  have stepLen (i : ℕ) : y i - y (i+1) = E.len := by
    rw [hy,E.len_eq]
    unfold y
    ring
  have he : y 0 - y N = N * E.len := by
    rw [← sum_range_sub' y N]
    simp only [stepLen, sum_const, card_range, nsmul_eq_mul]
  have hx (i : ℕ) (hi : i < N) : u ≤ y (i+1) := by
    have h := hl i hi
    rw [log_div E.pos.ne' (hk i).ne'] at h
    rw [hy]
    linarith [log_le_log ht0 ht.2.le]
  have hb (i : ℕ) (hi : i < N) : y i ≤ w := by
    have h := hh i hi
    rw [log_div E.pos.ne' (hk i).ne', E.len_eq] at h
    unfold y
    linarith [log_le_log D.pos ht.1]
  have hxy := hx (N-1) (by omega)
  rw [Nat.sub_add_cancel hN] at hxy
  have hle := sub_nonneg.mp (he.ge.trans' (mul_nonneg (Nat.cast_nonneg _) E.len_pos.le))
  have ht' := split_mass hc hu hxy hle
  rw [he, mass_eq hle, ← sum_range_sub' (fun i => cumulative (y i)) N] at ht'
  refine ht'.trans_eq (sum_congr rfl ?_)
  intro i hi
  have hi := mem_range.mp hi
  change cumulative (y i) - cumulative (y (i+1)) = _
  rw [← mass_eq (sub_nonneg.mp ((stepLen i).ge.trans' E.len_pos.le)), mass]
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  rw [mem_filter, mem_filter, mem_filter, Echo.mem_primes, Echo.mem_primes, mem_log p (hk i) ht0]
  rw [← hy, show log E.hi - (log (κ i) + log t) = y i from rfl]
  exact ⟨fun h => ⟨⟨⟨(hx i hi).trans h.1.1, h.1.2.trans_le (hb i hi)⟩,h.2⟩,h.1⟩,
    fun h => ⟨h.2,h.1.2⟩⟩

end
end BealWork.SplitPrimes
end
