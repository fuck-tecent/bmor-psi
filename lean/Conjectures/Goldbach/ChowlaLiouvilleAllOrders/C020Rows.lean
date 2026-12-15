import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C015Entropy

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Rows.Flags
/-! # Finite prime flags for row weights -/

noncomputable section
open Finset
namespace Chowla.Rows

/-- The value depends only on which members of `S` divide the integer. -/
def Flags (S : Finset ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ x y, (∀ p ∈ S, p ∣ x ↔ p ∣ y) → f x = f y

variable {S : Finset ℕ} {f g : ℕ → ℝ}

theorem Flags.map (hf : Flags S f) (F : ℝ → ℝ) : Flags S (fun n => F (f n)) :=
  fun x y h => congrArg F (hf x y h)

theorem Flags.map₂ (hf : Flags S f) (hg : Flags S g) (F : ℝ → ℝ → ℝ) :
    Flags S (fun n => F (f n) (g n)) :=
  fun x y h => congrArg₂ F (hf x y h) (hg x y h)

theorem Flags.period (hf : Flags S f) {m : ℕ} (hm : ∀ p ∈ S, p ∣ m) :
    Function.Periodic f m :=
  fun _ => hf _ _ fun p hp => Nat.dvd_add_left (hm p hp)

theorem Flags.mul (hf : Flags S f) {a : ℕ} (ha : ∀ p ∈ S, p.Coprime a) (n : ℕ) :
    f (a*n) = f n := by
  refine hf _ _ fun p hp => ⟨fun h => (ha p hp).dvd_of_dvd_mul_left h, ?_⟩
  exact fun h => dvd_mul_of_dvd_right h _

theorem Flags.bdd (hf : Flags S f) (hp : ∀ p ∈ S, p.Prime) :
    Law.Bdd (fun _ n => f n) := by
  have h := hf.period (m := Erase.modulus S) fun _ ht => Erase.dvd_modulus ht
  have hread : Law.Reads ∅ (fun _ n => f n) := by
    simpa only [h.map_mod_nat] using
      (Law.Reads.residue (J := ∅) _ (Erase.modulus_pos hp) f)
  exact hread.bdd

end Chowla.Rows
end

-- Chowla.Rows.Single
/-! # A single residue in the comparison of row moments

Along a row, a large prime can mark at most one site. Replacing that exclusive
choice by independent choices at the sites costs at most an exponential factor
with logarithm of order the number of sites divided by the square of the prime.
The local factors need not be monotone in their prime flags.
-/

noncomputable section
open Finset Real
open scoped BigOperators
noncomputable section
namespace Chowla.Rows

variable {p : ℕ} {ι : Type*} {s : Finset ι}

private theorem exp_ratio {x : ℝ} (hp : 8 ≤ p) (hx : |x| ≤ 3) :
    exp (x / p) ≤ exp (18 / (p : ℝ)^2) * (1 + x / p) := by
  have h : (8 : ℝ) ≤ p := by exact_mod_cast hp
  have ht : (0 : ℝ) < p := by linarith
  have ha : |x / p| ≤ 1/2 := by
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
    linarith
  have hq := (abs_le.mp (abs_exp_sub_one_sub_id_le (le_trans ha (by norm_num)))).2
  have hs : x ^ 2 ≤ 9 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hh
    norm_num at hh
    exact hh
  have hmin : (1:ℝ)/2 ≤ 1 + x / p := by linarith [(abs_le.mp ha).1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _)
    (show 0 ≤ 1 + x / p by linarith))
  have hs' := div_le_div_of_nonneg_right hs (sq_nonneg (p : ℝ))
  have hl := mul_le_mul_of_nonneg_left hmin (by positivity : (0 : ℝ) ≤ 18 / (p : ℝ)^2)
  rw [div_pow] at hq
  rw [show 18 / (p:ℝ)^2 * (1/2) = 9 / (p:ℝ)^2 by ring] at hl
  linarith only [hq, hs', hl]

private theorem spike_product (s : Finset ι) (active : ι → Prop)
    [DecidablePred active] (a : ι → ℝ)
    (hu : ∀ i ∈ s, active i → ∀ j ∈ s, active j → j = i) :
    (∏ i ∈ s, (1 + if active i then a i else 0)) =
      1 + ∑ i ∈ s, if active i then a i else 0 := by
  by_cases h : ∃ i ∈ s, active i
  · obtain ⟨i, hi, ha⟩ := h
    have h0 : ∀ j ∈ s, j ≠ i → ¬ active j :=
      fun j hj hne ht => hne (hu i hi ha j hj ht)
    rw [prod_eq_single_of_mem i hi, sum_eq_single_of_mem i hi]
    · intro j hj hne; simp [h0 j hj hne]
    · intro j hj hne; simp [h0 j hj hne]
  push Not at h
  rw [prod_eq_one (fun i hi => by simp [h i hi]),
      sum_eq_zero (fun i hi => by simp [h i hi]), add_zero]

theorem mean_hit (hp : 0 < p) (v : ℕ) (a : ℝ) :
    (𝔼 j ∈ range p, if p ∣ v+j then a else 0) = a / p := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have e (j) : (if p ∣ v+j then a else (0 : ℝ)) = Erase.mark p (v+j) * (a/p) := by
    unfold Erase.mark
    split
    · field_simp
    · simp
  simp_rw [e]
  rw [expect_eq_sum_div_card, ← sum_mul, Erase.sum_mark_comm hp, card_range]
  field_simp

/-- Marginal product bound for arbitrary one-hit choices. -/
theorem single_moment (hp : 8 ≤ p) (v : ι → ℕ)
    (hu : ∀ j, ∀ i ∈ s, p ∣ v i+j → ∀ k ∈ s, p ∣ v k+j → k = i)
    (x y : ι → ℝ)
    (hx : ∀ i ∈ s, 1/2 ≤ x i ∧ x i ≤ 2)
    (hy : ∀ i ∈ s, 1/2 ≤ y i ∧ y i ≤ 2) :
    (𝔼 j ∈ range p, ∏ i ∈ s, (if p ∣ v i+j then x i else y i)) ≤
      exp (s.card * (18 / (p : ℝ)^2)) *
        ∏ i ∈ s, (y i + (x i - y i)/p) := by
  let a (i) := x i / y i - 1
  have hp' : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hya (i) (hi : i ∈ s) : 0 < y i := by linarith [(hy i hi).1]
  have ab (i) (hi : i ∈ s) : |a i| ≤ 3 := by
    obtain ⟨h₁, h₂⟩ := hx i hi
    obtain ⟨h₃, h₄⟩ := hy i hi
    have hb : x i / y i ≤ 4 := (div_le_iff₀ (hya i hi)).mpr (by linarith)
    have hc := div_nonneg (show 0 ≤ x i by linarith) (hya i hi).le
    unfold a
    rw [abs_le]
    constructor <;> linarith
  have hj (j : ℕ) : (∏ i ∈ s, (if p ∣ v i+j then x i else y i)) =
      (∏ i ∈ s, y i) * (1 + ∑ i ∈ s, if p ∣ v i+j then a i else 0) := by
    rw [← spike_product s (fun i => p ∣ v i+j) a (hu j), ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    split
    · unfold a
      rw [add_sub_cancel, mul_div_cancel₀ _ (hya i hi).ne']
    · simp
  simp_rw [hj]
  rw [← mul_expect, expect_add_distrib, expect_const (nonempty_range_iff.mpr (by omega)),
      expect_sum_comm]
  simp_rw [mean_hit (by omega : 0 < p)]
  calc
    _ ≤ (∏ i ∈ s, y i) * exp (∑ i ∈ s, a i / p) := by
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun i hi => (hya i hi).le))
      rw [add_comm]
      exact add_one_le_exp _
    _ = ∏ i ∈ s, y i * exp (a i / p) := by rw [exp_sum, prod_mul_distrib]
    _ ≤ ∏ i ∈ s, exp (18 / (p:ℝ)^2) * (y i + (x i-y i)/p) := by
      apply prod_le_prod₀
      · exact fun i hi => mul_nonneg (hya i hi).le (exp_pos _).le
      intro i hi
      apply le_trans (mul_le_mul_of_nonneg_left (exp_ratio hp (ab i hi)) (hya i hi).le)
      unfold a
      have hn := (hya i hi).ne'
      exact le_of_eq (by field_simp)
    _ = _ := by rw [prod_mul_distrib, prod_const, exp_nat_mul]

end Chowla.Rows
end
end

-- Chowla.Rows.Product
/-! # Row products over many primes

One prime is averaged out at a time by CRT translations. No independence
is needed between positions, or between tests picked at different rows.
-/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar
open scoped BigOperators
namespace Chowla.Rows

variable {ι : Type*} {M p : ℕ} {S : Finset ℕ} {f : ℕ → ℝ}

theorem Flags.depends (hf : Flags S f) (hd : ∀ p ∈ S, p ∣ M) : Depends M f :=
  fun _ _ h => hf _ _ fun p hp => h.dvd_iff (hd p hp)

theorem Flags.modulus (hf : Flags S f) : Depends (Erase.modulus S) f :=
  fun _ _ h => hf _ _ fun _ hp => h.dvd_iff (Erase.dvd_modulus hp)

private def rep (hc : p.Coprime (Erase.modulus S)) (b x : ℕ) :=
  (Nat.chineseRemainder hc b x).val

private theorem rep_old {q : ℕ} (hc : p.Coprime (Erase.modulus S))
    (hq : q ∈ S) (b x : ℕ) : q ∣ rep hc b x ↔ q ∣ x :=
  (Nat.chineseRemainder hc b x).prop.2.dvd_iff (Erase.dvd_modulus hq)

private theorem rep_new (hc : p.Coprime (Erase.modulus S)) (b x : ℕ) :
    p ∣ rep hc b x ↔ p ∣ b :=
  (Nat.chineseRemainder hc b x).prop.1.dvd_iff (dvd_refl _)

private def omitFlag (hc : p.Coprime (Erase.modulus S)) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  f (rep hc 1 x) + (f (rep hc 0 x) - f (rep hc 1 x))/p

private theorem omit_flags (hc : p.Coprime (Erase.modulus S))
    (hf : Flags (insert p S) f) : Flags S (omitFlag hc f) := by
  intro x y h
  have hh (b : ℕ) : f (rep hc b x) = f (rep hc b y) := by
    refine hf _ _ fun q hq => ?_
    rcases mem_insert.mp hq with rfl | hq
    · rw [rep_new, rep_new]
    · rw [rep_old hc hq, rep_old hc hq, h q hq]
  unfold omitFlag
  rw [hh, hh]

private theorem rep_shift (hc : p.Coprime (Erase.modulus S))
    (hp : 8 ≤ p) (hf : Flags (insert p S) f) (x j : ℕ) :
    f (x + rep hc 1 0 * j) =
      if p ∣ x+j then f (rep hc 0 x) else f (rep hc 1 x) := by
  have he : p ∣ x + rep hc 1 0 * j ↔ p ∣ x + j := by
    have h := (((Nat.chineseRemainder hc 1 0).prop.1.mul_right j).add_left x)
    rw [one_mul] at h
    exact h.dvd_iff (dvd_refl _)
  have hold (q : ℕ) (hq : q ∈ S) (b : ℕ) :
      q ∣ x + rep hc 1 0 * j ↔ q ∣ rep hc b x := by
    rw [rep_old hc hq]
    exact Nat.dvd_add_left (dvd_mul_of_dvd_left ((rep_old hc hq _ _).mpr (dvd_zero q)) j)
  split
  · rename_i ha
    refine hf _ _ fun q hq => ?_
    rcases mem_insert.mp hq with rfl | hq
    · rw [he, rep_new]
      simp [ha]
    exact hold _ hq _
  · rename_i ha
    refine hf _ _ fun q hq => ?_
    rcases mem_insert.mp hq with rfl | hq
    · rw [he, rep_new]
      simp [ha, show q ≠ 1 by omega]
    exact hold _ hq _

private theorem omit_expect (hc : p.Coprime (Erase.modulus S))
    (hp : 8 ≤ p) (hf : Flags (insert p S) f) (x : ℕ) :
    omitFlag hc f x = 𝔼 j ∈ range p, f (x + rep hc 1 0 * j) := by
  have he (j : ℕ) : f (x + rep hc 1 0 * j) =
      f (rep hc 1 x) + (if p ∣ x+j then f (rep hc 0 x) - f (rep hc 1 x) else 0) := by
    rw [rep_shift hc hp hf]
    split <;> simp
  simp_rw [he]
  rw [expect_add_distrib, expect_const (nonempty_range_iff.mpr (by omega)),
    mean_hit (by omega : 0 < p)]
  rfl

private theorem translate_average (M : ℕ) [NeZero M]
    (hf : Depends M f) (d : ℕ) (hp : 0 < p) :
    Haar.mean M (fun x => 𝔼 j ∈ range p, f (x + d * j)) = Haar.mean M f := by
  rw [show Haar.mean M (fun x => 𝔼 j ∈ range p, f (x + d * j)) =
      𝔼 j ∈ range p, Haar.mean M (fun x => f (x + d * j)) from expect_comm univ (range p) (fun z : ZMod M => fun j => f (z.val+d*j))]
  simp only [mean_shift M hf, expect_const (nonempty_range_iff.mpr hp.ne')]

private theorem omit_mean (M : ℕ) [NeZero M] (hc : p.Coprime (Erase.modulus S))
    (hp : 8 ≤ p) (hd : ∀ q ∈ insert p S, q ∣ M) (hf : Flags (insert p S) f) :
    Haar.mean M (omitFlag hc f) = Haar.mean M f := by
  rw [funext (omit_expect hc hp hf)]
  exact translate_average M (hf.depends hd) _ (by omega)

private theorem omit_bounds (hc : p.Coprime (Erase.modulus S)) (hp : 8 ≤ p)
    (hf : Flags (insert p S) f) (hb : ∀ x, 1/2 ≤ f x ∧ f x ≤ 2) (x : ℕ) :
    1/2 ≤ omitFlag hc f x ∧ omitFlag hc f x ≤ 2 := by
  rw [omit_expect hc hp hf]
  have hn : (range p).Nonempty := nonempty_range_iff.mpr (by omega)
  constructor
  · exact (expect_const hn _).symm.le.trans (expect_le_expect fun _ _ => (hb _).1)
  · exact (expect_le_expect fun _ _ => (hb _).2).trans (expect_const hn _).le

/-- Upper bound for a product along sites distinct modulo all contributing primes. -/
theorem product_moment (M : ℕ) [NeZero M] (s : Finset ι) (v : ι → ℕ)
    (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) (hl : ∀ p ∈ S, 8 ≤ p)
    (hd : ∀ p ∈ S, p ∣ M)
    (hu : ∀ p ∈ S, ∀ j, ∀ i ∈ s, p ∣ v i+j → ∀ k ∈ s, p ∣ v k+j → k = i)
    (F : ι → ℕ → ℝ) (hf : ∀ i ∈ s, Flags S (F i))
    (hb : ∀ i ∈ s, ∀ x, 1/2 ≤ F i x ∧ F i x ≤ 2) :
    Haar.mean M (fun n => ∏ i ∈ s, F i (n + v i)) ≤
      exp (s.card * ∑ p ∈ S, 18/(p : ℝ)^2) * ∏ i ∈ s, Haar.mean M (F i) := by
  induction S using Finset.induction_on generalizing F with
  | empty =>
    have he (i) (hi : i ∈ s) (n) : F i n = Haar.mean M (F i) := by
      have hh : F i = fun _ => F i n :=
        funext fun x => hf i hi x n (by simp)
      exact (congrArg (Haar.mean M) hh).trans (mean_const _ _) |>.symm
    have eq (n) : (∏ i ∈ s, F i (n + v i)) = ∏ i ∈ s, Haar.mean M (F i) :=
      prod_congr rfl fun i hi => he i hi _
    simp only [eq, sum_empty, mul_zero, exp_zero, one_mul, mean_const, le_refl]
  | @insert p S hps ih =>
    have hp8 := hl p (mem_insert_self _ _)
    have hc : p.Coprime (Erase.modulus S) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes (hp p (mem_insert_self _ _)) (hp q (mem_insert_of_mem hq))).mpr
        (by rintro rfl; contradiction)
    let G (i) := omitFlag hc (F i)
    have hg (i) (hi : i ∈ s) : Flags S (G i) := omit_flags hc (hf i hi)
    have hgb (i) (hi : i ∈ s) := omit_bounds hc hp8 (hf i hi) (hb i hi)
    have hstep := ih (fun _ h => hp _ (mem_insert_of_mem h))
      (fun _ h => hl _ (mem_insert_of_mem h)) (fun _ h => hd _ (mem_insert_of_mem h))
      (fun _ h => hu _ (mem_insert_of_mem h)) G hg hgb
    have hmean : (∏ i ∈ s, Haar.mean M (G i)) = ∏ i ∈ s, Haar.mean M (F i) :=
      prod_congr rfl fun i hi => omit_mean M hc hp8 hd (hf i hi)
    rw [hmean] at hstep
    have hm : Depends M (fun n => ∏ i ∈ s, F i (n + v i)) :=
      fun x y h => prod_congr rfl fun i hi => (hf i hi).depends hd _ _ (h.add_right _)
    let d := rep hc 1 0
    let C := exp (s.card * (18/(p:ℝ)^2))
    have hx (n) : (𝔼 j ∈ range p, ∏ i ∈ s, F i (n+d*j+v i)) ≤
        C * ∏ i ∈ s, G i (n + v i) := by
      have he (j) : (∏ i ∈ s, F i (n+d*j+v i)) =
          ∏ i ∈ s, if p ∣ n+v i+j then F i (rep hc 0 (n+v i)) else F i (rep hc 1 (n+v i)) := by
        refine prod_congr rfl fun i hi => ?_
        rw [Nat.add_right_comm]
        exact rep_shift hc hp8 (hf i hi) _ _
      simp_rw [he]
      refine single_moment hp8 (fun i => n+v i) ?_
        (fun i => F i (rep hc 0 (n+v i))) (fun i => F i (rep hc 1 (n+v i)))
        (fun i hi => hb i hi _) (fun i hi => hb i hi _)
      intro j i hi hei k hk hek
      exact hu p (mem_insert_self _ _) (n+j) i hi (by simpa [add_assoc, add_comm, add_left_comm] using hei)
        k hk (by simpa [add_assoc, add_comm, add_left_comm] using hek)
    rw [← translate_average M hm d (by omega : 0 < p)]
    apply le_trans (mean_mono M hx)
    rw [mean_const_mul]
    apply le_trans (mul_le_mul_of_nonneg_left hstep (exp_pos _).le)
    rw [← mul_assoc, ← exp_add, sum_insert hps, mul_add]

end Chowla.Rows
end
end

-- Chowla.Rows.Sites
/-! # Integer sites on a divisibility row -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar
open scoped BigOperators
namespace Chowla.Rows

variable {N H e p : ℕ}

def sites (N e n : ℕ) : Finset (Fin N) := univ.filter (fun i => e ∣ n+i.val)

@[simp] theorem mem_sites {n : ℕ} {i : Fin N} : i ∈ sites N e n ↔ e ∣ n+i.val := by
  simp [sites]

theorem modEq_sites {n : ℕ} {i j : Fin N} (hi : i ∈ sites N e n) (hj : j ∈ sites N e n) :
    i.val ≡ j.val [MOD e] :=
  Nat.ModEq.add_left_cancel' n ((Nat.modEq_zero_iff_dvd.mpr (mem_sites.mp hi)).trans
    (Nat.modEq_zero_iff_dvd.mpr (mem_sites.mp hj)).symm)

theorem quotient_lt (he : 0 < e) (hn : N ≤ e*H) (i : Fin N) : i.val/e < H :=
  (Nat.div_lt_iff_lt_mul he).mpr ((i.isLt.trans_le hn).trans_eq (Nat.mul_comm _ _))

def index (he : 0 < e) (hn : N ≤ e*H) (i : Fin N) : Fin H :=
  ⟨i.val/e, quotient_lt he hn i⟩

theorem injOn_index (he : 0 < e) (hn : N ≤ e*H) (n) :
    Set.InjOn (index he hn) (sites N e n) := by
  intro i hi j hj heq
  apply Fin.ext
  have ha : i.val/e = j.val/e := congrArg Fin.val heq
  have hb : i.val % e = j.val % e := modEq_sites hi hj
  exact (Nat.mod_add_div i.val e).symm.trans (by rw [ha, hb, Nat.mod_add_div])

theorem card_sites (he : 0 < e) (hn : N ≤ e*H) (n) : (sites N e n).card ≤ H := by
  simpa using card_le_card_of_injOn (t := (univ : Finset (Fin H))) (index he hn)
    (fun i _ => mem_univ _) (injOn_index he hn n)

theorem distinct_sites (hn : N ≤ e*H) (hp : H ≤ p) (hc : e.Coprime p)
    (n j : ℕ) (i : Fin N) (hi : i ∈ sites N e n) (hei : p ∣ i.val+j)
    (k : Fin N) (hk : k ∈ sites N e n) (hek : p ∣ k.val+j) : k = i := by
  have h : k.val ≡ i.val [MOD p] := Nat.ModEq.add_right_cancel' j
    ((Nat.modEq_zero_iff_dvd.mpr hek).trans (Nat.modEq_zero_iff_dvd.mpr hei).symm)
  have hm := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨modEq_sites hk hi, h⟩
  have hl := hn.trans (Nat.mul_le_mul_left e hp)
  exact Fin.ext (hm.eq_of_lt_of_lt (k.isLt.trans_le hl) (i.isLt.trans_le hl))

theorem sites_congr {x y : ℕ} (h : x ≡ y [MOD e]) :
    sites N e x = sites N e y := by
  ext i
  simp only [mem_sites]
  exact (h.add_right i.val).dvd_iff (dvd_refl _)

theorem expect_mark {N : ℕ} (e n : ℕ) (F : Fin N → ℝ) :
    (𝔼 i : Fin N, Erase.mark e (n+i.val) * F i) =
      ((e:ℝ)/N) * ∑ i ∈ sites N e n, F i := by
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_fin, sites, sum_filter]
  simp only [Erase.mark, ite_mul, zero_mul]
  rw [div_mul_eq_mul_div, mul_sum]
  simp only [mul_ite, mul_zero]

theorem inv_square_tail (S : Finset ℕ) (hH : 0 < H) (hp : ∀ p ∈ S, H < p) :
    ∑ p ∈ S, 18/(p:ℝ)^2 ≤ 18/(H:ℝ) := by
  induction S using Finset.induction_on_max_value (fun n : ℕ => -(n:ℤ)) generalizing H with
  | empty => simp; positivity
  | insert p S hps hm ih =>
    have hh := hp p (mem_insert_self _ _)
    have hlt (q) (hq : q ∈ S) : p < q := by
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      have := hm q hq
      omega
    rw [sum_insert hps]
    apply le_trans (add_le_add le_rfl (ih (hH.trans hh) hlt))
    have h : (H:ℝ) + 1 ≤ p := by exact_mod_cast hh
    have hp' : (0:ℝ) < p := by exact_mod_cast hH.trans hh
    have hH' : (0:ℝ) < H := by exact_mod_cast hH
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h hp'.le]

theorem cost_sites {S : Finset ℕ} (hH : 0 < H) (he : 0 < e) (hn : N ≤ e*H)
    (hp : ∀ p ∈ S, H < p) (n : ℕ) :
    ((sites N e n).card:ℝ) * (∑ p ∈ S, 18/(p:ℝ)^2) ≤ 18 := by
  have hc : ((sites N e n).card:ℝ) ≤ H := by exact_mod_cast card_sites he hn n
  apply le_trans (mul_le_mul hc (inv_square_tail S hH hp) (by positivity) (by positivity))
  rw [mul_div_cancel₀ _ (show (H:ℝ) ≠ 0 by positivity)]

end Chowla.Rows
end
end

-- Chowla.Rows.Moment
/-! # Compensated single-site exponential moments -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar
open scoped BigOperators
namespace Chowla.Rows

/-- Parameters for simultaneous row comparisons, before choosing the dictionary. -/
structure Rate (B R δ D t : ℝ) : Prop where
  small : 0 < δ
  unit : δ ≤ 1
  cutoff : 1 ≤ D
  tail : R ≤ D * δ
  pos : 0 < t
  slope : 160 * t * B * D ≤ δ

/-- The untruncated one-site estimates. A missing prime in the top row
may decrease the mean by at most δ. -/
structure Marginal (M : ℕ) [NeZero M] (Z : ℕ → ℝ) (R δ : ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ Z n
  lower : 1 - δ ≤ Haar.mean M Z
  upper : Haar.mean M Z ≤ 1
  second : Haar.mean M (fun n => Z n ^ 2) ≤ R

def clip (D : ℝ) (Z : ℕ → ℝ) (n : ℕ) := min (Z n) D

def payoff (δ t w f z : ℝ) := t*w*(f*(z-1) - 16*δ)

variable {M : ℕ} [NeZero M] {Z : ℕ → ℝ} {B R δ D t w f : ℝ}

theorem Marginal.clip_tail (hZ : Marginal M Z R δ) (hr : Rate B R δ D t) :
    Haar.mean M (fun n => Z n - clip D Z n) ≤ δ := by
  have hD : 0 < D := by linarith [hr.cutoff]
  rw [← mul_le_mul_iff_right₀ hD, ← mean_const_mul]
  refine (mean_mono M (g := fun n => Z n ^ 2) ?_).trans (hZ.second.trans hr.tail)
  intro n
  unfold clip
  rcases le_total (Z n) D with h | h
  · rw [min_eq_left h, sub_self, mul_zero]
    exact sq_nonneg _
  rw [min_eq_right h]
  nlinarith [sq_nonneg (Z n - D)]

theorem Marginal.clip_mean (hZ : Marginal M Z R δ) (hr : Rate B R δ D t) :
    |Haar.mean M (clip D Z) - 1| ≤ 2 * δ := by
  have ha := hZ.clip_tail hr
  rw [mean_sub] at ha
  have hb : Haar.mean M (clip D Z) ≤ Haar.mean M Z :=
    mean_mono M fun _ => min_le_left _ _
  rw [abs_le]
  constructor <;> linarith [hZ.lower, hZ.upper, hr.small]

private theorem payoff_abs (hδ : 0 < δ) (ht : 0 < t) (hw : 0 ≤ w)
    (hf : |f| ≤ 4) (z : ℝ) :
    |payoff δ t w f z| ≤ t*w*(4*|z-1| + 16*δ) := by
  unfold payoff
  rw [abs_mul, abs_of_nonneg (show 0 ≤ t*w by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 16*δ by positivity)]
  exact add_le_add (mul_le_mul_of_nonneg_right hf (abs_nonneg _)) le_rfl

omit [NeZero M] in
theorem payoff_small (hr : Rate B R δ D t) (hw : 0 ≤ w) (hb : w ≤ B)
    (hf : |f| ≤ 4) {z : ℝ} (hz : 0 ≤ z) (hd : z ≤ D) :
    |payoff δ t w f z| ≤ δ / 8 := by
  have ht := hr.pos
  have hD := hr.cutoff
  have hx : |z-1| ≤ D := by rw [abs_le]; constructor <;> linarith
  apply le_trans (payoff_abs hr.small ht hw hf z)
  calc
    _ ≤ t*B*(20*D) := mul_le_mul (mul_le_mul_of_nonneg_left hb ht.le)
      (by linarith [hr.unit]) (by have := hr.small; positivity) (by have := hw.trans hb; positivity)
    _ ≤ _ := by linarith only [hr.slope]

private theorem exp_bounds {x : ℝ} (hx : |x| ≤ 1/8) :
    1/2 ≤ exp x ∧ exp x ≤ 2 := by
  have hm := (abs_le.mp (abs_exp_sub_one_sub_id_le (hx.trans (by norm_num)))).2
  have hv := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hv
  constructor <;> linarith [(abs_le.mp hx).1, (abs_le.mp hx).2, add_one_le_exp x]

theorem Marginal.exp_bounds (hZ : Marginal M Z R δ) (hr : Rate B R δ D t)
    (hw : 0 ≤ w) (hb : w ≤ B) (hf : |f| ≤ 4) (n : ℕ) :
    1/2 ≤ exp (payoff δ t w f (clip D Z n)) ∧ exp (payoff δ t w f (clip D Z n)) ≤ 2 :=
  Rows.exp_bounds <| (payoff_small hr hw hb hf
    (le_min (hZ.nonneg n) (zero_le_one.trans hr.cutoff)) (min_le_right _ _)).trans
      (by linarith [hr.unit])

/-- The compensation is proportional to the actual old weight at a site,
so taking out a deterministic upper bound for the entire row is unnecessary. -/
theorem Marginal.exp_mean (hZ : Marginal M Z R δ) (hr : Rate B R δ D t)
    (hw : 0 ≤ w) (hb : w ≤ B) (hf : |f| ≤ 4) :
    Haar.mean M (fun n => exp (payoff δ t w f (clip D Z n))) ≤ 1 := by
  let F (n) := payoff δ t w f (clip D Z n)
  have hδ := hr.small
  have ht := hr.pos
  have hu (n) : exp (F n) ≤ F n + 1 + (δ/8) * |F n| := by
    have hs : |F n| ≤ δ/8 := payoff_small hr hw hb hf
      (le_min (hZ.nonneg n) (zero_le_one.trans hr.cutoff)) (min_le_right _ _)
    have hx := (abs_le.mp (abs_exp_sub_one_sub_id_le (hs.trans (by linarith [hr.unit])))).2
    have hg := mul_le_mul_of_nonneg_right hs (abs_nonneg (F n))
    rw [← sq, sq_abs] at hg
    linarith only [hx, hg]
  have hmean : Haar.mean M F ≤ t*w*(-8*δ) := by
    unfold F payoff
    rw [mean_const_mul, mean_sub, mean_const_mul, mean_sub, mean_const, mean_const]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have he := mul_le_mul hf (hZ.clip_mean hr) (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at he
    linarith only [(le_abs_self _).trans he]
  have hma : Haar.mean M (fun n => |F n|) ≤ t*w*24 := by
    have hg : Haar.mean M (fun n => |clip D Z n - 1|) ≤ 2 := by
      have he (n) : |clip D Z n - 1| ≤ Z n + 1 := by
        have hlo : 0 ≤ clip D Z n := le_min (hZ.nonneg _) (zero_le_one.trans hr.cutoff)
        have hhi : clip D Z n ≤ Z n := min_le_left _ _
        rw [abs_le]; constructor <;> linarith [hZ.nonneg n]
      refine (mean_mono M he).trans ?_
      rw [mean_add, mean_const]
      linarith [hZ.upper]
    refine (mean_mono M (fun n => payoff_abs hδ ht hw hf (clip D Z n))).trans ?_
    rw [mean_const_mul, mean_add, mean_const_mul, mean_const]
    exact mul_le_mul_of_nonneg_left (by linarith [hr.unit]) (by positivity)
  refine (mean_mono M hu).trans ?_
  rw [mean_add, mean_add, mean_const, mean_const_mul]
  linarith only [hmean, mul_le_mul_of_nonneg_left hma hδ.le,
    show 0 ≤ δ * t * w by positivity]

end Chowla.Rows
end
end

-- Chowla.Rows.Separate
/-! # Separating public row data from auxiliary flags -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar
open scoped BigOperators
namespace Chowla.Rows

/-- The old weight may have arbitrary dependence within its residue modulus. -/
structure Geometry (M N H e m : ℕ) [NeZero M] (W : ℕ → ℝ) (B : ℝ) : Prop where
  positive : 0 < N
  divisor : 0 < e
  length : 0 < H
  short : N ≤ e*H
  long : e*H ≤ 3*N
  base : m ∣ M
  step : e ∣ M
  coprime : e.Coprime m
  depends : Depends m W
  nonneg : ∀ x, 0 ≤ W x
  bound : ∀ x, W x ≤ B
  average : Haar.mean M W ≤ 1

/-- The auxiliary measure need only involve primes strictly above H and at least 8. -/
structure Auxiliary (M H e m : ℕ) [NeZero M] (Z : ℕ → ℝ) (R δ : ℝ) : Prop
    extends Marginal M Z R δ where
  support : ∃ S : Finset ℕ, Flags S Z ∧
    (∀ p ∈ S, p.Prime) ∧ (∀ p ∈ S, H < p) ∧ (∀ p ∈ S, 8 ≤ p) ∧
    (∀ p ∈ S, e.Coprime p) ∧ (∀ p ∈ S, m.Coprime p) ∧ (∀ p ∈ S, p ∣ M)

variable {M N H e m : ℕ} [NeZero M] {W Z : ℕ → ℝ} {B R δ D t : ℝ}

omit [NeZero M] in
theorem modulus_dvd {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime)
    (hd : ∀ p ∈ S, p ∣ M) : Erase.modulus S ∣ M := by
  unfold Erase.modulus
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hps ih =>
    rw [prod_insert hps]
    have hc : p.Coprime (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes (hp p (mem_insert_self _ _)) (hp q (mem_insert_of_mem hq))).mpr
        (by rintro rfl; contradiction)
    exact hc.mul_dvd_of_dvd_of_dvd (hd p (mem_insert_self _ _))
      (ih (fun _ h => hp _ (mem_insert_of_mem h)) (fun _ h => hd _ (mem_insert_of_mem h)))

theorem Auxiliary.depends (hz : Auxiliary M H e m Z R δ) : Depends M Z := by
  obtain ⟨_, hf, _, _, _, _, _, hd⟩ := hz.support
  exact hf.depends hd

theorem Geometry.period (g : Geometry M N H e m W B) : e*m ∣ M :=
  g.coprime.mul_dvd_of_dvd_of_dvd g.step g.base

theorem Geometry.marked (g : Geometry M N H e m W B) :
    Depends (e*m) (fun n => Erase.mark e n * W n) :=
  ((Depends.mark e).of_dvd (dvd_mul_right _ _)).mul (g.depends.of_dvd (dvd_mul_left _ _))

theorem Geometry.mass (g : Geometry M N H e m W B) :
    Haar.mean M (fun n => Erase.mark e n * W n) ≤ 1 := by
  rw [mean_mul M g.step g.base g.coprime (Depends.mark e) g.depends, mean_mark M g.step, one_mul]
  exact g.average

theorem Geometry.tail (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ)
    (hr : Rate B R δ D t) :
    Haar.mean M (fun n => Erase.mark e n * W n * (Z n - clip D Z n)) ≤ δ := by
  obtain ⟨S, hf, hp, _, _, he, hm, hd⟩ := hz.support
  have hc : (e*m).Coprime (Erase.modulus S) := Nat.Coprime.prod_right fun p h =>
    (he p h).mul_left (hm p h)
  have hh : Depends (Erase.modulus S) (fun n => Z n - clip D Z n) :=
    hf.modulus.map (fun z => z - min z D)
  rw [mean_mul M g.period (modulus_dvd hp hd) hc g.marked hh]
  have hr' := hz.toMarginal.clip_tail hr
  exact (mul_le_mul g.mass hr' (mean_nonneg M (fun _ => sub_nonneg.mpr (min_le_left _ _)))
    zero_le_one).trans_eq (one_mul δ)

private theorem active_sum (L : ℕ) (hL : 0 < L) (F : ℕ → ℕ → ℝ)
    (hx : ∀ z, Depends L (fun x => F x z)) (n : ℕ) :
    F n n = ∑ c ∈ range L, (if n % L = c then 1 else 0) * F c n := by
  rw [sum_eq_single_of_mem (n % L) (mem_range.mpr (Nat.mod_lt _ hL))]
  · simp only [ite_true, one_mul]
    exact hx n _ _ (by simp [Nat.ModEq])
  intro c _ hc
  simp [Ne.symm hc]

/-- Complete-residue conditioning. -/
theorem separate_mean {L Q : ℕ} (hL : L ∣ M) (hQ : Q ∣ M) (hc : L.Coprime Q)
    (F : ℕ → ℕ → ℝ) (hx : ∀ z, Depends L (fun x => F x z))
    (hz : ∀ x, Depends Q (F x)) {C : ℝ} (h : ∀ x, Haar.mean M (F x) ≤ C) :
    Haar.mean M (fun n => F n n) ≤ C := by
  have hl := Nat.pos_of_dvd_of_pos hL (NeZero.pos _)
  let I (c n : ℕ) := if n % L = c then (1:ℝ) else 0
  have hi (c) : Depends L (I c) := by
    intro x y he
    simp only [I, show x % L = y % L from he]
  have hsum (n) : ∑ c ∈ range L, I c n = 1 := by
    simp [I, Nat.mod_lt n hl]
  have hs : ∑ c ∈ range L, Haar.mean M (I c) = 1 := by
    rw [← mean_sum M _ I]
    simp only [hsum, mean_const]
  let G (c n : ℕ) := I c n * F c n
  have he (n) : F n n = ∑ c ∈ range L, G c n := active_sum L hl F hx n
  simp only [he]
  rw [mean_sum M _ G]
  calc
    _ = ∑ c ∈ range L, Haar.mean M (I c) * Haar.mean M (F c) :=
      sum_congr rfl fun c _ => mean_mul M hL hQ hc (hi c) (hz c)
    _ ≤ ∑ c ∈ range L, Haar.mean M (I c) * C := by
      refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h c) (mean_nonneg M ?_)
      intro n; unfold I; split <;> simp
    _ = _ := by rw [← sum_mul, hs, one_mul]

/-- Sum of the compensated payoffs on the actual hits. -/
def score (e : ℕ) (W Z : ℕ → ℝ) (δ D t : ℝ) (f : Fin N → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ sites N e n, payoff δ t (W (n+i.val)) (f i) (clip D Z (n+i.val))

theorem Geometry.score_period (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (D t : ℝ) (f : Fin N → ℝ) :
    Depends M (score e W Z δ D t f) := by
  intro x y h
  unfold score
  refine sum_congr (sites_congr (h.of_dvd g.step)) fun i _ => ?_
  unfold clip
  rw [g.depends _ _ ((h.of_dvd g.base).add_right i.val), hz.depends _ _ (h.add_right i.val)]

theorem Geometry.score_moment (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (hr : Rate B R δ D t)
    (f : Fin N → ℝ) (hf : ∀ i, |f i| ≤ 4) :
    Haar.mean M (fun n => exp (score e W Z δ D t f n)) ≤ exp 18 := by
  obtain ⟨S, hflags, hp, hH, h8, he, hm, hd⟩ := hz.support
  have hc : (e*m).Coprime (Erase.modulus S) := Nat.Coprime.prod_right fun p h =>
    (he p h).mul_left (hm p h)
  let G (x) (i : Fin N) (z) := exp (payoff δ t (W (x+i.val)) (f i) (clip D Z z))
  have hg (x i) : Flags S (G x i) :=
    hflags.map (fun z => exp (payoff δ t (W (x+i.val)) (f i) (min z D)))
  let F (x z : ℕ) := ∏ i ∈ sites N e x, G x i (z+i.val)
  have hf' (n) : exp (score e W Z δ D t f n) = F n n := by unfold score F G; rw [exp_sum]
  simp only [hf']
  apply separate_mean g.period (modulus_dvd hp hd) hc F
  · intro z x y h
    unfold F
    refine prod_congr (sites_congr (h.of_dvd (dvd_mul_right e m))) fun i _ => ?_
    unfold G
    rw [g.depends _ _ ((h.of_dvd (dvd_mul_left m e)).add_right i.val)]
  · exact fun x a b h => prod_congr rfl fun i _ =>
      (hg x i).modulus _ _ (h.add_right i.val)
  intro x
  have hprod := product_moment M (sites N e x) Fin.val S hp h8 hd
    (fun p h => distinct_sites g.short (hH p h).le (he p h) x) (G x)
    (fun i _ => hg x i) (fun i _ =>
      hz.toMarginal.exp_bounds hr (g.nonneg _) (g.bound _) (hf i))
  refine hprod.trans ?_
  have hcost := exp_le_exp.mpr (cost_sites g.length g.divisor g.short hH x)
  have hle : (∏ i ∈ sites N e x, Haar.mean M (G x i)) ≤ 1 :=
    prod_le_one₀ (fun i _ => mean_nonneg M fun _ => (exp_pos _).le)
      (fun i _ => hz.toMarginal.exp_mean hr (g.nonneg _) (g.bound _) (hf i))
  exact (mul_le_of_le_one_right (exp_pos _).le hle).trans hcost

end Chowla.Rows
end
end

-- Chowla.Rows.Envelope
/-! # Simultaneous discrepancy for a finite family of row tests -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar
open scoped BigOperators
namespace Chowla.Rows

variable {M N H e m : ℕ} [NeZero M] {W Z : ℕ → ℝ} {B R δ D t : ℝ}
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Deterministic majorant for all adaptive choices of a finite index. -/
theorem exp_envelope (F : ι → ℕ → ℝ)
    (hf : ∀ a, Depends M (F a))
    (hm : ∀ a, Haar.mean M (fun n => exp (F a n)) ≤ exp 18) :
    ∃ G, Depends M G ∧ Haar.mean M G ≤ log (Fintype.card ι) + 18 ∧
      ∀ a n, F a n ≤ G n := by
  let C := log (Fintype.card ι) + 18
  let S (n) := ∑ a, exp (F a n)
  have hs : Depends M S :=
    fun x y h => sum_congr rfl fun a _ => congrArg exp (hf a x y h)
  refine ⟨fun n => S n / exp C + (C - 1), hs.map (fun x => x / exp C + (C-1)), ?_, ?_⟩
  · have hc : Haar.mean M S ≤ exp C := by
      unfold S C
      rw [mean_sum M _ (fun a n => exp (F a n)), exp_add, exp_log (by positivity)]
      exact (sum_le_sum (fun a (_ : a ∈ univ) => hm a)).trans_eq
        (by rw [sum_const, card_univ, nsmul_eq_mul])
    simp only [div_eq_mul_inv]
    rw [mean_add, mean_mul_const, mean_const, ← div_eq_mul_inv]
    have he := (div_le_one (exp_pos C)).mpr hc
    change _ ≤ C
    linarith only [he]
  intro a n
  have hs' : exp (F a n) ≤ S n := single_le_sum
    (f := fun b => exp (F b n)) (fun _ _ => (exp_pos _).le) (mem_univ _)
  have he := add_one_le_exp (F a n - C)
  rw [exp_sub] at he
  linarith only [he, div_le_div_of_nonneg_right hs' (exp_pos C).le]

omit [Nonempty ι] [Fintype ι] in
theorem mean_slide (N : ℕ) (hn : 0 < N) {f : ℕ → ℝ} (hf : Depends M f) :
    Haar.mean M (fun n => 𝔼 i : Fin N, f (n+i.val)) = Haar.mean M f := by
  have : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  rw [show Haar.mean M (fun n => 𝔼 i : Fin N, f (n+i.val)) =
      𝔼 i : Fin N, Haar.mean M (fun n => f (n+i.val)) from
      expect_comm univ univ (fun z : ZMod M => fun i : Fin N => f (z.val+i.val))]
  simp only [mean_shift M hf, Fintype.expect_const]

private theorem payoff_compare {w : ℝ} (ht : 0 < t) (hw : 0 ≤ w)
    {f : ℝ} (hf : |f| ≤ 4) (z : ℝ) :
    w * (z-1) * f ≤ (1/t)*payoff δ t w f (min z D) +
      16 * δ * w + 4 * (w * (z - min z D)) := by
  have hh := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hf)
    (mul_nonneg hw (sub_nonneg.mpr (min_le_left z D)))
  unfold payoff
  rw [← mul_assoc, ← mul_assoc, one_div, inv_mul_cancel₀ ht.ne', one_mul]
  linarith only [hh]

def rowSum (e : ℕ) (W : ℕ → ℝ) (n : ℕ) (f : Fin N → ℝ) : ℝ :=
  𝔼 i : Fin N, Erase.mark e (n+i.val) * W (n+i.val) * f i

private theorem pointwise (g : Geometry M N H e m W B) (hr : Rate B R δ D t)
    (Z : ℕ → ℝ) (n : ℕ) (f : Fin N → ℝ) (hf : ∀ i, |f i| ≤ 4) :
    rowSum e W n (fun i => (Z (n+i.val)-1)*f i) ≤
      ((e:ℝ)/N * (1/t)) * score e W Z δ D t f n +
      16*δ * (𝔼 i : Fin N, Erase.mark e (n+i.val) * W (n+i.val)) +
      4 * (𝔼 i : Fin N, Erase.mark e (n+i.val) * W (n+i.val) *
        (Z (n+i.val) - clip D Z (n+i.val))) := by
  let F (i : Fin N) := payoff δ t (W (n+i.val)) (f i) (clip D Z (n+i.val))
  have he : (𝔼 i : Fin N, Erase.mark e (n+i.val) * F i) =
      ((e:ℝ)/N) * score e W Z δ D t f n := expect_mark e n F
  rw [show ((e:ℝ)/N * (1/t)) * score e W Z δ D t f n =
      (1/t) * (((e:ℝ)/N) * score e W Z δ D t f n) by ring, ← he,
      mul_expect, mul_expect, mul_expect, ← expect_add_distrib, ← expect_add_distrib]
  unfold rowSum
  refine expect_le_expect fun i _ => ?_
  have hh := mul_le_mul_of_nonneg_left
    (payoff_compare (D := D) (δ := δ) hr.pos (g.nonneg (n+i.val)) (hf i) (Z (n+i.val)))
    (Erase.mark_nonneg e (n+i.val))
  dsimp only
  unfold F clip
  linarith only [hh]

theorem Geometry.envelope (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (hr : Rate B R δ D t)
    (hc : log (Fintype.card ι) + 18 ≤ t*H*δ)
    (f : ι → Fin N → ℝ) (hf : ∀ a i, |f a i| ≤ 4) :
    ∃ G : ℕ → ℝ, Depends M G ∧ Haar.mean M G ≤ 23*δ ∧
      ∀ a n, rowSum e W n (fun i => (Z (n+i.val)-1)*f a i) ≤ G n := by
  obtain ⟨A, ha, hma, hle⟩ := exp_envelope (fun a => score e W Z δ D t (f a))
    (fun a => g.score_period hz D t (f a)) (fun a => g.score_moment hz hr (f a) (hf a))
  let U (n : ℕ) := Erase.mark e n * W n
  let V (n : ℕ) := U n * (Z n - clip D Z n)
  let slide (F : ℕ → ℝ) (n : ℕ) := 𝔼 i : Fin N, F (n+i.val)
  have hs {F} (h : Depends M F) : Depends M (slide F) :=
    fun x y he => expect_congr rfl fun i _ => h _ _ (he.add_right i.val)
  have hu : Depends M U := g.marked.of_dvd g.period
  have hv : Depends M V := hu.mul (hz.depends.map fun z => z - min z D)
  let c := (e:ℝ)/N * (1/t)
  have ht := hr.pos
  have hδ := hr.small
  have cp : 0 ≤ c := by unfold c; positivity
  refine ⟨fun n => c * A n + 16*δ * slide U n + 4 * slide V n, ?_, ?_, ?_⟩
  · intro x y he
    dsimp only
    rw [ha _ _ he, hs hu _ _ he, hs hv _ _ he]
  · have hc' : c * Haar.mean M A ≤ 3*δ := by
      refine (mul_le_mul_of_nonneg_left (hma.trans hc) cp).trans ?_
      have hn := g.positive
      have hl : (e:ℝ) * H ≤ 3 * N := by exact_mod_cast g.long
      unfold c
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hl hδ.le]
    unfold slide
    rw [mean_add, mean_add, mean_const_mul, mean_const_mul, mean_const_mul,
      mean_slide N g.positive hu, mean_slide N g.positive hv]
    have hu' : Haar.mean M U ≤ 1 := g.mass
    have hv' : Haar.mean M V ≤ δ := g.tail hz hr
    linarith only [hc', mul_le_mul_of_nonneg_left hu' hδ.le, hv']
  intro a n
  exact (pointwise g hr Z n (f a) (hf a)).trans <| add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (hle a n) cp) le_rfl) le_rfl

end Chowla.Rows
end
end

-- Chowla.Rows.Error
/-! # Weighted block errors and dictionary changes of measure -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

abbrev Block (N : ℕ) := ℕ → ℕ → Fin N → ℝ

variable {N M H e m : ℕ} {u : Cut} {k : ℕ} {W Z : ℕ → ℝ} {B R δ D t : ℝ}
variable {a b c : Block N}

def One (a : Block N) : Prop := ∀ X n i, |a X n i| ≤ 1

def distance (W : ℕ → ℝ) (n : ℕ) (a b : Fin N → ℝ) : ℝ :=
  𝔼 i : Fin N, W (n+i.val) * (a i - b i)^2

def err (u : Cut) (k : ℕ) (W : ℕ → ℝ) (a b : Block N) : ℝ :=
  I u k (fun X n => distance W n (a X n) (b X n))

def rowWeight (e : ℕ) (W : ℕ → ℝ) (n : ℕ) : ℝ := Erase.mark e n * W n

def tilt (e : ℕ) (W Z : ℕ → ℝ) (n : ℕ) : ℝ := rowWeight e W n * Z n

def view (N : ℕ) (Y : Obs) : Block N := fun X n i => Y X (n+i.val)

def select {ι : Type*} (A : ι → Fin N → ℝ) (a : ℕ → ℕ → ι) : Block N :=
  fun X n => A (a X n)

theorem one_view {Y : Obs} (h : UnitBound Y) (N : ℕ) : One (view N Y) :=
  fun _ _ _ => h _ _

theorem one_select {ι : Type*} {A : ι → Fin N → ℝ} (h : ∀ a i, |A a i| ≤ 1)
    (a : ℕ → ℕ → ι) : One (select A a) := fun _ _ _ => h _ _

theorem One.bdd (ha : One a) (i : Fin N) : Bdd fun X n => a X n i :=
  ⟨1, fun X n => ha X n _⟩

theorem bdd_distance (hw : Bdd fun _ n => W n) (ha : One a) (hb : One b) :
    Bdd fun X n => distance W n (a X n) (b X n) :=
  bdd_expect univ (fun i : Fin N => fun X n => W (n+i.val) * (a X n i - b X n i)^2)
    fun i _ => (hw.comp (· + i.val)).mul ((ha.bdd i).sub (hb.bdd i)).sq

theorem err_expect (u : Cut) (k : ℕ) (hw : Bdd fun _ n => W n) (ha : One a) (hb : One b) :
    err u k W a b =
      𝔼 i : Fin N, I u k (fun X n => W (n+i.val) * (a X n i - b X n i)^2) :=
  I_expect u k univ (fun i : Fin N => fun X n => W (n+i.val) * (a X n i - b X n i)^2)
    fun i _ => (hw.comp (· + i.val)).mul ((ha.bdd i).sub (hb.bdd i)).sq

theorem distance_nonneg (hw : ∀ n, 0 ≤ W n) (n : ℕ) (a b : Fin N → ℝ) :
    0 ≤ distance W n a b :=
  expect_nonneg fun _ _ => mul_nonneg (hw _) (sq_nonneg _)

theorem distance_comm (W : ℕ → ℝ) (n : ℕ) (a b : Fin N → ℝ) :
    distance W n a b = distance W n b a :=
  expect_congr rfl fun _ _ => congrArg (_ * ·) (sub_sq_comm _ _)

theorem distance_triangle (hw : ∀ n, 0 ≤ W n) (n : ℕ) (a b c : Fin N → ℝ) :
    distance W n a b ≤ 2 * distance W n a c + 2 * distance W n c b := by
  unfold distance
  rw [mul_expect, mul_expect, ← expect_add_distrib]
  refine expect_le_expect fun i _ => ?_
  have he : (a i-b i)^2 ≤ 2*(a i-c i)^2 + 2*(c i-b i)^2 := by
    nlinarith [sq_nonneg (a i+b i-2*c i)]
  linarith only [mul_le_mul_of_nonneg_left he (hw (n+i.val))]

theorem err_nonneg (u : Cut) (k : ℕ) (hw : Bdd fun _ n => W n)
    (h0 : ∀ n, 0 ≤ W n) (ha : One a) (hb : One b) : 0 ≤ err u k W a b :=
  I_nonneg u k (bdd_distance hw ha hb) fun _ _ => distance_nonneg h0 _ _ _

theorem err_comm (u : Cut) (k : ℕ) (W : ℕ → ℝ) (a b : Block N) :
    err u k W a b = err u k W b a :=
  I_congr u k fun _ _ _ _ => distance_comm _ _ _ _

theorem err_triangle (u : Cut) (k : ℕ) (hw : Bdd fun _ n => W n)
    (h0 : ∀ n, 0 ≤ W n) (ha : One a) (hb : One b) (hc : One c) :
    err u k W a b ≤ 2 * err u k W a c + 2 * err u k W c b := by
  have hx := (bdd_const 2).mul (bdd_distance hw ha hc)
  have hy := (bdd_const 2).mul (bdd_distance hw hc hb)
  refine (I_mono u k (bdd_distance hw ha hb) (hx.add hy)
    (fun _ _ => distance_triangle h0 _ _ _ _)).trans_eq ?_
  rw [I_add u k hx hy, I_const_mul u k _ (bdd_distance hw ha hc),
    I_const_mul u k _ (bdd_distance hw hc hb)]
  rfl

theorem err_add (u : Cut) (k : ℕ) (hw : Bdd fun _ n => W n)
    (hz : Bdd fun _ n => Z n) (ha : One a) (hb : One b) :
    err u k (fun n => W n + Z n) a b = err u k W a b + err u k Z a b := by
  unfold err distance
  simp only [add_mul, expect_add_distrib]
  exact I_add u k (bdd_distance hw ha hb) (bdd_distance hz ha hb)

theorem err_mono (u : Cut) (k : ℕ) (hw : Bdd fun _ n => W n)
    (hz : Bdd fun _ n => Z n) (ha : One a) (hb : One b) (hle : ∀ n, W n ≤ Z n) :
    err u k W a b ≤ err u k Z a b :=
  I_mono u k (bdd_distance hw ha hb) (bdd_distance hz ha hb)
    fun _ _ => expect_le_expect fun _ _ =>
      mul_le_mul_of_nonneg_right (hle _) (sq_nonneg _)

theorem sq_test {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |(x-y)^2| ≤ 4 := by
  rw [abs_pow]
  have he : |x-y| ≤ 2 := (abs_sub _ _).trans (by linarith)
  exact (pow_le_pow_left₀ (abs_nonneg _) he 2).trans (by norm_num : (2:ℝ)^2 ≤ 4)

variable [NeZero M]

theorem Geometry.mark_bdd (g : Geometry M N H e m W B) :
    Bdd fun _ n => rowWeight e W n := (g.marked.of_dvd g.period).bdd

theorem Geometry.mark_nonneg (g : Geometry M N H e m W B) (n) :
    0 ≤ rowWeight e W n := mul_nonneg (Erase.mark_nonneg _ _) (g.nonneg _)

theorem Geometry.tilt_bdd (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ) :
    Bdd fun _ n => tilt e W Z n := g.mark_bdd.mul hz.depends.bdd

theorem Geometry.tilt_nonneg (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ) (n) :
    0 ≤ tilt e W Z n := mul_nonneg (g.mark_nonneg _) (hz.nonneg _)

theorem Geometry.change (u : Cut) (k : ℕ) (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (hr : Rate B R δ D t)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (hc : log (Fintype.card (ι × ι)) + 18 ≤ t*H*δ)
    {A : ι → Fin N → ℝ} (h : ∀ a i, |A a i| ≤ 1)
    (a b : ℕ → ℕ → ι) :
    |err u k (tilt e W Z) (select A a) (select A b) -
      err u k (rowWeight e W) (select A a) (select A b)| ≤ k * (23*δ) := by
  let f (p : ι × ι) (i : Fin N) := (A p.1 i - A p.2 i)^2
  have hf (p i) : |f p i| ≤ 4 := sq_test (h _ _) (h _ _)
  have h1 := bdd_distance (g.tilt_bdd hz) (one_select h a) (one_select h b)
  have h0 := bdd_distance g.mark_bdd (one_select h a) (one_select h b)
  let D₁ (X n) := distance (tilt e W Z) n (select A a X n) (select A b X n)
  let D₀ (X n) := distance (rowWeight e W) n (select A a X n) (select A b X n)
  change |I u k D₁ - I u k D₀| ≤ _
  rw [abs_sub_le_iff]
  constructor
  · obtain ⟨G, hG, hm, he⟩ := g.envelope hz hr hc f hf
    rw [← I_sub u k h1 h0]
    refine (I_mono u k (h1.sub h0) hG.bdd ?_).trans ?_
    · intro X n
      refine le_trans (le_of_eq ?_) (he (a X n,b X n) n)
      unfold distance rowSum
      rw [← expect_sub_distrib]
      exact expect_congr rfl fun i _ => by simp only [select, tilt, rowWeight, f]; ring
    rw [I_eq_mean u k M hG]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  obtain ⟨G, hG, hm, he⟩ := g.envelope hz hr hc (fun p i => -f p i)
    (fun p i => by rw [abs_neg]; exact hf p i)
  rw [← I_sub u k h0 h1]
  refine (I_mono u k (h0.sub h1) hG.bdd ?_).trans ?_
  · intro X n
    refine le_trans (le_of_eq ?_) (he (a X n,b X n) n)
    unfold distance rowSum
    rw [← expect_sub_distrib]
    exact expect_congr rfl fun i _ => by simp only [select, tilt, rowWeight, f]; ring
  rw [I_eq_mean u k M hG]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

end Chowla.Rows
end
end

-- Chowla.Rows.Quotient
/-! # Comparison of a marked upper block with a divided lower block -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

variable {N H e k l : ℕ}

/-- The lower starting point of a row. -/
def origin (e n : ℕ) := (n+(e-1))/e

theorem dvd_at_remainder (e n v : ℕ) : e ∣ n + v ↔ e ∣ n + (v % e) := by
  have he : n + v = n + (v % e) + e*(v/e) := by rw [add_assoc, Nat.mod_add_div]
  rw [he]
  exact Nat.dvd_add_left (dvd_mul_right _ _)

theorem origin_eq {n r : ℕ} (hr : r < e) (hd : e ∣ n + r) :
    origin e n = (n+r)/e := by
  unfold origin
  apply Nat.div_eq_of_lt_le
  · rw [Nat.div_mul_cancel hd]
    omega
  rw [add_mul, Nat.div_mul_cancel hd, one_mul]
  omega

theorem hit_identity (he : 0 < e) {n v : ℕ} (hd : e ∣ n + v) :
    n + v = e * (origin e n + v/e) := by
  have h := (dvd_at_remainder _ _ _).mp hd
  rw [origin_eq (Nat.mod_lt _ he) h, mul_add, Nat.mul_div_cancel' h, add_assoc, Nat.mod_add_div]

theorem sum_quotient (he : 0 < e) (hn : N ≤ e*H) (F : Fin H → ℝ) (hF : ∀ i, 0 ≤ F i) :
    ∑ i : Fin N, F (index he hn i) ≤ (e:ℝ) * ∑ j : Fin H, F j := by
  let ι (i : Fin N) : Fin e × Fin H := (⟨i.val % e,Nat.mod_lt _ he⟩, index he hn i)
  have hi : Function.Injective ι := by
    intro i j hij
    have ha : i.val % e = j.val % e := congrArg (fun x => x.1.val) hij
    have hb : i.val/e = j.val/e := congrArg (fun x => x.2.val) hij
    exact Fin.ext ((Nat.mod_add_div i.val e).symm.trans (by rw [ha, hb, Nat.mod_add_div]))
  calc
    _ = ∑ t ∈ univ.image ι, F t.2 := (sum_image hi.injOn).symm
    _ ≤ ∑ t : Fin e × Fin H, F t.2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hF _)
    _ = _ := by rw [Fintype.sum_prod_type]; simp [nsmul_eq_mul]

theorem expect_quotient (he : 0 < e) (hn : N ≤ e*H) (hN : 0 < N) (hH : 0 < H)
    (hl : e*H ≤ 3*N) (F : Fin H → ℝ) (hF : ∀ i, 0 ≤ F i) :
    (𝔼 i : Fin N, F (index he hn i)) ≤ 3 * 𝔼 j : Fin H, F j := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_univ, card_univ,
    Fintype.card_fin, Fintype.card_fin]
  refine (div_le_div_of_nonneg_right (sum_quotient he hn F hF) (Nat.cast_nonneg N : (0:ℝ) ≤ N)).trans ?_
  have he' : (e:ℝ) * H ≤ 3 * N := by exact_mod_cast hl
  have hs : 0 ≤ ∑ i, F i := sum_nonneg (fun _ _ => hF _)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right he' hs]

theorem slice_bound (u : Cut) (he : 0 < e) (hkl : k ≤ e*l) (v : ℕ) {F : Obs}
    (hf : Bdd F) (hp : ∀ X n, 0 ≤ F X n) :
    I u k (fun X n => Erase.mark e (n+v) * F X (origin e n)) ≤ (e:ℝ) * I u l F := by
  let G : Obs := fun X n => if e ∣ n then F X (n/e) else 0
  have hg : Bdd G := Swap.bdd_guard_dvd e (hf.comp (· / e))
  have h0 (X n) : 0 ≤ G X n := by unfold G; split <;> simp [hp]
  have heq (X n) : Erase.mark e (n+v) * F X (origin e n) = (e:ℝ) * G X (n+v % e) := by
    by_cases h : e ∣ n+v
    · have hd := (dvd_at_remainder _ _ _).mp h
      simp only [Erase.mark, G, h, hd, ite_true, origin_eq (Nat.mod_lt _ he) hd]
    have hd := mt (dvd_at_remainder e n v).mpr h
    simp [Erase.mark, G, h, hd]
  simp_rw [heq]
  rw [I_const_mul u k _ (hg.comp (· + v % e)), I_shift u k hg]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (I_prefix u hkl hg h0).trans_eq (I_slice u l F he)

def pull (he : 0 < e) (hn : N ≤ e*H) (a : Block H) : Block N :=
  fun X n v => L e * a X (origin e n) (index he hn v)

theorem one_pull (he : 0 < e) (hn : N ≤ e*H) {a : Block H} (ha : One a) :
    One (pull he hn a) := by
  intro X n i
  rw [pull, abs_mul, abs_L_eq he, one_mul]
  exact ha _ _ _

def divided (H e : ℕ) (Y : Obs) : Block H :=
  fun X n i => L e * Y X (e*(n+i.val))

theorem one_divided (H : ℕ) (he : 0 < e) {Y : Obs} (hy : UnitBound Y) :
    One (divided H e Y) := by
  intro X n i
  rw [divided, abs_mul, abs_L_eq he, one_mul]
  exact hy _ _

end Chowla.Rows
end
end

-- Chowla.Rows.Training
/-! # Least squares on a row with many reference words -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

variable {N : ℕ} {ι β : Type*} [Fintype β]

/-- A fixed tie rule. -/
def best [Fintype ι] [Nonempty ι] (f : ι → ℝ) : ι :=
  Classical.choose (exists_min_image univ f univ_nonempty)

theorem best_le [Fintype ι] [Nonempty ι] (f : ι → ℝ) (a : ι) :
    f (best f) ≤ f a :=
  (Classical.choose_spec (exists_min_image univ f univ_nonempty)).2 _ (mem_univ a)

def objective (Ω : β → ℕ → ℝ) (n : ℕ) (Q : β → Fin N → ℝ) (a : Fin N → ℝ) : ℝ :=
  𝔼 j, distance (Ω j) n a (Q j)

theorem distance_avg (Ω : β → ℕ → ℝ) (n : ℕ) (a b : Fin N → ℝ) :
    distance (fun n => 𝔼 j, Ω j n) n a b = 𝔼 j, distance (Ω j) n a b := by
  unfold distance
  simp_rw [expect_mul]
  exact expect_comm _ _ _

theorem train_point {Ω : β → ℕ → ℝ} (hp : ∀ j n, 0 ≤ Ω j n)
    {n : ℕ} {Q : β → Fin N → ℝ} {a b : Fin N → ℝ}
    (h : objective Ω n Q a ≤ objective Ω n Q b) (Y : Fin N → ℝ) :
    distance (fun x => 𝔼 j, Ω j x) n a b ≤
      8 * distance (fun x => 𝔼 j, Ω j x) n b Y + 8 * objective Ω n Q Y := by
  have h₁ : distance (fun x => 𝔼 j, Ω j x) n a b ≤
      2 * objective Ω n Q a + 2 * objective Ω n Q b := by
    rw [distance_avg]
    unfold objective
    rw [mul_expect, mul_expect, ← expect_add_distrib]
    refine expect_le_expect fun j _ => ?_
    rw [distance_comm _ _ b (Q j)]
    exact distance_triangle (hp j) n a b (Q j)
  have h₂ : objective Ω n Q b ≤ 2 * distance (fun x => 𝔼 j, Ω j x) n b Y +
      2 * objective Ω n Q Y := by
    rw [distance_avg]
    unfold objective
    rw [mul_expect, mul_expect, ← expect_add_distrib]
    exact expect_le_expect fun j _ => distance_triangle (hp j) n b (Q j) Y
  linarith only [h₁, h₂, h]

variable {W : ℕ → ℝ} {Ω : β → ℕ → ℝ} {Q : β → Block N}
variable {a b Y : Block N}

theorem err_avg (u : Cut) (k : ℕ) (hb : ∀ j, Bdd fun _ n => Ω j n)
    (ha : One a) (hc : One b) :
    err u k (fun n => 𝔼 j, Ω j n) a b = 𝔼 j, err u k (Ω j) a b := by
  unfold err
  simp_rw [distance_avg]
  exact I_expect u k univ
    (fun j X n => distance (Ω j) n (a X n) (b X n))
    (fun j _ => bdd_distance (hb j) ha hc)

theorem train (u : Cut) (k : ℕ) (hb : ∀ j, Bdd fun _ n => Ω j n)
    (hp : ∀ j n, 0 ≤ Ω j n) (he : ∀ n, (𝔼 j, Ω j n) = W n)
    (ha : One a) (hc : One b) (hq : ∀ j, One (Q j)) (hy : One Y)
    (h : ∀ X n, objective Ω n (fun j => Q j X n) (a X n) ≤
      objective Ω n (fun j => Q j X n) (b X n)) :
    err u k W a b ≤ 8 * err u k W b Y + 8 * (𝔼 j, err u k (Ω j) Y (Q j)) := by
  rw [← funext he]
  have hw := bdd_expect univ (fun j _ n => Ω j n) (fun j _ => hb j)
  let O (j : β) : Obs := fun X n => distance (Ω j) n (Y X n) (Q j X n)
  have ho (j) (_ : j ∈ univ) : Bdd (O j) := bdd_distance (hb j) hy (hq j)
  have hm := bdd_expect univ O ho
  have ht := bdd_distance hw hc hy
  refine le_trans (I_mono u k (bdd_distance hw ha hc)
    (((bdd_const 8).mul ht).add ((bdd_const 8).mul hm)) ?_) ?_
  · exact fun X n => train_point hp (h X n) (Y X n)
  rw [I_add u k ((bdd_const 8).mul ht) ((bdd_const 8).mul hm),
    I_const_mul u k 8 ht, I_const_mul u k 8 hm, I_expect u k univ O ho]
  exact le_rfl

end Chowla.Rows
end
end

-- Chowla.Rows.Pullback
/-! # Pullback of the true dictionary word and covariance loss -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

variable {N H e k l M m F : ℕ} {u : Cut} {B C τ : ℝ} {W Z : ℕ → ℝ}
variable {Y : Obs} {a : Block H}

theorem pull_coord (he : 0 < e) (hn : N ≤ e*H) (hi : ∀ n, Z (e*n) = Z n)
    (a : Block H) (Y : Obs) (X n : ℕ) (v : Fin N) :
    rowWeight e Z (n+v.val) * (pull he hn a X n v - view N Y X n v)^2 =
      Erase.mark e (n+v.val) *
        (Z (origin e n + (index he hn v).val) *
          (a X (origin e n) (index he hn v) -
            divided H e Y X (origin e n) (index he hn v))^2) := by
  by_cases hh : e ∣ n+v.val
  · unfold rowWeight pull view divided
    simp only [index]
    have hs (x y : ℝ) : (L e*x-y)^2 = (x-L e*y)^2 := by
      have h : x-L e*y = L e*(L e*x-y) := by
        rw [mul_sub, ← mul_assoc, ← sq, L_sq he, one_mul]
      rw [h, mul_pow, L_sq he, one_mul]
    rw [hit_identity he hh, hi, hs, mul_assoc]
  simp [rowWeight, Erase.mark, hh]

theorem pull_err (u : Cut) (he : 0 < e) (hn : N ≤ e*H)
    (hN : 0 < N) (hH : 0 < H) (hl : e*H ≤ 3*N)
    (hkl : k ≤ e*l) (hz : Bdd fun _ n => Z n)
    (hz0 : ∀ n, 0 ≤ Z n) (hi : ∀ n, Z (e*n) = Z n)
    (ha : One a) (hy : UnitBound Y) :
    err u k (rowWeight e Z) (pull he hn a) (view N Y) ≤
      (e:ℝ) * (3 * err u l Z a (divided H e Y)) := by
  have hd := one_divided H he hy
  have hm : Bdd fun _ n => Erase.mark e n := by simpa using bdd_mark e 0
  let D (i : Fin H) : Obs := fun X n => Z (n+i.val)*(a X n i - divided H e Y X n i)^2
  have hd' (i) : Bdd (D i) :=
    (hz.comp (· + i.val)).mul ((ha.bdd i).sub (hd.bdd i)).sq
  have hp (i X n) : 0 ≤ D i X n := mul_nonneg (hz0 _) (sq_nonneg _)
  rw [err_expect u k (show Bdd fun _ n => rowWeight e Z n from hm.mul hz)
      (one_pull he hn ha) (one_view hy N),
    err_expect u l hz ha hd]
  have hc := expect_quotient he hn hN hH hl (fun i => I u l (D i))
    (fun i => I_nonneg u l (hd' i) (hp i))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg e : (0:ℝ) ≤ e))
  rw [mul_expect]
  refine expect_le_expect fun v _ => ?_
  refine le_trans (le_of_eq ?_) (slice_bound u he hkl v.val
    (hd' (index he hn v)) (hp (index he hn v)))
  exact I_congr u k fun X n _ _ => pull_coord he hn hi a Y X n v

theorem divided_err (hy : Fit u F Y τ) (he : 0 < e) (hH : 0 < H) (hl : e*l ≤ F)
    (hz : Bdd fun _ n => Z n) (hc : 0 ≤ C) (hb : ∀ n, Z n ≤ C) :
    err u l Z (view H Y) (divided H e Y) ≤ C * (4*τ) := by
  have : Nonempty (Fin H) := ⟨⟨0,hH⟩⟩
  let G : Obs := fun X n => (Y X (e*n) - L e*Y X n)^2
  have hg : Bdd G := ((hy.bound.bdd.comp (e * ·)).sub
    ((bdd_const (L e)).mul hy.bound.bdd)).sq
  have hs (X n i) : (view H Y X n i - divided H e Y X n i)^2 = G X (n+i.val) := by
    have heq : view H Y X n i - divided H e Y X n i =
        -L e * (Y X (e*(n+i.val)) - L e*Y X (n+i.val)) := by
      rw [neg_mul, mul_sub, ← mul_assoc (L e) (L e), ← sq, L_sq he, one_mul, neg_sub]
      rfl
    rw [heq, mul_pow, neg_sq, L_sq he, one_mul]
  rw [err_expect u l hz (one_view hy.bound H) (one_divided H he hy.bound)]
  simp_rw [hs]
  refine le_trans (expect_le_expect (g := fun _ => C*(4*τ)) ?_) (Fintype.expect_const _).le
  intro i _
  have hi := hg.comp (· + i.val)
  refine le_trans (I_mono u l ((hz.comp (· + i.val)).mul hi) ((bdd_const C).mul hi)
    (fun _ _ => mul_le_mul_of_nonneg_right (hb _) (sq_nonneg _))) ?_
  rw [I_const_mul _ _ _ hi, I_shift u l hg]
  exact mul_le_mul_of_nonneg_left (hy.covariance he hl) hc

theorem true_err (hy : Fit u F Y τ) (he : 0 < e) (hn : N ≤ e*H)
    (hN : 0 < N) (hH : 0 < H) (hs : e*H ≤ 3*N)
    (hkl : k ≤ e*l) (hl : e*l ≤ F) (hz : Bdd fun _ n => Z n)
    (hz0 : ∀ n, 0 ≤ Z n) (hi : ∀ n, Z (e*n) = Z n)
    (hc : 0 ≤ C) (hb : ∀ n, Z n ≤ C) (ha : One a) :
    err u k (rowWeight e Z) (pull he hn a) (view N Y) ≤
      6*(e:ℝ) * (err u l Z a (view H Y) + C*(4*τ)) := by
  apply (pull_err u he hn hN hH hs hkl hz hz0 hi ha hy.bound).trans
  have htri := err_triangle u l hz hz0 ha (one_divided H he hy.bound) (one_view hy.bound H)
  have hdiv := divided_err hy he hH hl hz hc hb
  have hp : 0 ≤ (e:ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_left htri hp, mul_le_mul_of_nonneg_left hdiv hp]

end Chowla.Rows
end
end

-- Chowla.Rows.Transfer
/-! # Passing the fitted row from one auxiliary weight to another -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

variable {N M H e m : ℕ} [NeZero M] {W Z S : ℕ → ℝ} {B R δ D t : ℝ}
variable {ι : Type*} [Fintype ι] [Nonempty ι]

def full (W Z S : ℕ → ℝ) (n : ℕ) := W n * (1 + Z n + S n)

def out (e : ℕ) (W S : ℕ → ℝ) (n : ℕ) := rowWeight e W n * (1 + S n)

theorem Geometry.w_bdd (g : Geometry M N H e m W B) : Bdd fun _ n => W n :=
  (g.depends.of_dvd g.base).bdd

theorem Geometry.full_bdd (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ)
    (hs : Auxiliary M H e m S R δ) : Bdd fun _ n => full W Z S n :=
  g.w_bdd.mul (((bdd_const 1).add hz.depends.bdd).add hs.depends.bdd)

theorem Geometry.full_nonneg (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ)
    (hs : Auxiliary M H e m S R δ) (n) : 0 ≤ full W Z S n :=
  mul_nonneg (g.nonneg _) (add_nonneg (add_nonneg zero_le_one (hz.nonneg _)) (hs.nonneg _))

theorem Geometry.out_bdd (g : Geometry M N H e m W B) (hs : Auxiliary M H e m S R δ) :
    Bdd fun _ n => out e W S n := g.mark_bdd.mul ((bdd_const 1).add hs.depends.bdd)

theorem Geometry.out_nonneg (g : Geometry M N H e m W B) (hs : Auxiliary M H e m S R δ)
    (n) : 0 ≤ out e W S n :=
  mul_nonneg (g.mark_nonneg _) (add_nonneg zero_le_one (hs.nonneg _))

theorem Geometry.err_out (g : Geometry M N H e m W B) (hs : Auxiliary M H e m S R δ)
    (u : Cut) (k : ℕ) {a b : Block N} (ha : One a) (hb : One b) :
    err u k (out e W S) a b =
      err u k (rowWeight e W) a b + err u k (tilt e W S) a b := by
  rw [← err_add u k g.mark_bdd (g.tilt_bdd hs) ha hb]
  congr 1
  funext n
  simp [out, tilt, mul_add]

theorem Geometry.err_full (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ)
    (hs : Auxiliary M H e m S R δ) (u : Cut) (k : ℕ) {a b : Block N} (ha : One a) (hb : One b) :
    err u k (rowWeight e (full W Z S)) a b =
      err u k (tilt e W Z) a b + err u k (out e W S) a b := by
  rw [← err_add u k (g.tilt_bdd hz) (g.out_bdd hs) ha hb]
  congr 1
  funext n
  unfold full out tilt rowWeight
  ring

/-- Both fitting operations use the same inequality. The first has a single
reference word. The second has a separate reference word at each composite
divisor. -/
theorem Geometry.transfer (u : Cut) (k : ℕ) (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (hs : Auxiliary M H e m S R δ)
    (hr : Rate B R δ D t) (hc : log (Fintype.card (ι × ι)) + 18 ≤ t*H*δ)
    {A : ι → Fin N → ℝ} (h : ∀ a i, |A a i| ≤ 1)
    (a b : ℕ → ℕ → ι) {Y : Block N} (hy : One Y) {E : ℝ}
    (htrain : err u k (tilt e W Z) (select A a) (select A b) ≤
      8 * err u k (tilt e W Z) (select A b) Y + 8 * E) :
    err u k (out e W S) (select A a) Y ≤
      32 * (err u k (rowWeight e (full W Z S)) (select A b) Y + E) + 138 * k * δ := by
  have ha := one_select h a
  have hb := one_select h b
  have hz' := (abs_le.mp (g.change u k hz hr hc h a b)).1
  have hs' := (abs_le.mp (g.change u k hs hr hc h a b)).2
  have ht := err_triangle u k (g.out_bdd hs) (g.out_nonneg hs) ha hy hb
  have hp := err_nonneg u k (g.out_bdd hs) (g.out_nonneg hs) hb hy
  rw [g.err_out hs u k ha hb] at ht
  rw [g.err_full hz hs u k hb hy]
  linarith only [htrain, hz', hs', ht, hp]

/-- Lift all entries of the finite lower dictionary to the coordinates of
a divisibility row. Only the locations at hits matter. -/
def liftWords (he : 0 < e) (hn : N ≤ e*H) (A : ι → Fin H → ℝ) (a : ι) (v : Fin N) :=
  L e * A a (index he hn v)

omit [Fintype ι] [Nonempty ι] in
theorem lift_one {A : ι → Fin H → ℝ} (h : ∀ a i, |A a i| ≤ 1)
    (he : 0 < e) (hn : N ≤ e*H) (a : ι) (v : Fin N) :
    |liftWords he hn A a v| ≤ 1 := by
  rw [liftWords, abs_mul, abs_L_eq he, one_mul]
  exact h _ _

theorem Geometry.fit (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (hs : Auxiliary M H e m S R δ)
    (hr : Rate B R δ D t) (hc : log (Fintype.card (ι × ι)) + 18 ≤ t*H*δ)
    {A : ι → Fin H → ℝ} (h : ∀ a i, |A a i| ≤ 1)
    (a b : ℕ → ℕ → ι) {u : Cut} {k l F : ℕ} {Y : Obs} {τ C : ℝ} (hy : Fit u F Y τ)
    (hkl : k ≤ e*l) (hl : e*l ≤ F)
    (hi : ∀ n, full W Z S (e*n) = full W Z S n)
    (hC : 0 ≤ C) (hbound : ∀ n, full W Z S n ≤ C)
    {E : ℝ} (htrain : err u k (tilt e W Z) (select (liftWords g.divisor g.short A) a)
      (pull g.divisor g.short (select A b)) ≤
        8 * err u k (tilt e W Z) (pull g.divisor g.short (select A b)) (view N Y) + 8 * E) :
    err u k (out e W S) (select (liftWords g.divisor g.short A) a) (view N Y) ≤
      32 * (6 * (e:ℝ) * (err u l (full W Z S) (select A b) (view H Y) + C*(4*τ)) + E) +
        138 * k * δ := by
  have h₁ := g.transfer u k hz hs hr hc (lift_one h g.divisor g.short)
    a (fun X n => b X (origin e n)) (one_view hy.bound N) htrain
  have h₂ := true_err hy g.divisor g.short g.positive g.length g.long hkl hl
    (g.full_bdd hz hs) (g.full_nonneg hz hs) hi hC hbound (one_select h b)
  exact h₁.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₂ le_rfl)
    (by norm_num)) le_rfl)

end Chowla.Rows
end
end

-- Chowla.Rows.MeanError
/-! # Averaging a family of weighted errors -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

variable {N : ℕ} {ι : Type*} {Ω : ι → ℕ → ℝ} {a b : Block N}

theorem err_average_over (u : Cut) (k : ℕ) (s : Finset ι)
    (hb : ∀ j ∈ s, Bdd fun _ n => Ω j n) (ha : One a) (hc : One b) :
    err u k (fun n => 𝔼 j ∈ s, Ω j n) a b = 𝔼 j ∈ s, err u k (Ω j) a b := by
  have he (X n) : distance (fun n => 𝔼 j ∈ s, Ω j n) n (a X n) (b X n) =
      𝔼 j ∈ s, distance (Ω j) n (a X n) (b X n) := by
    unfold distance
    simp_rw [expect_mul]
    exact expect_comm _ _ _
  unfold err
  simp_rw [he]
  exact I_expect u k s
    (fun j X n => distance (Ω j) n (a X n) (b X n))
    (fun j hj => bdd_distance (hb j hj) ha hc)

theorem err_weighted (u : Cut) (k : ℕ) (s : Finset ι) (w : ι → ℝ)
    (hb : ∀ j ∈ s, Bdd fun _ n => Ω j n) (ha : One a) (hc : One b) :
    err u k (fun n => ∑ j ∈ s, w j * Ω j n) a b =
      ∑ j ∈ s, w j * err u k (Ω j) a b := by
  have he (X n) : distance (fun n => ∑ j ∈ s, w j * Ω j n) n (a X n) (b X n) =
      ∑ j ∈ s, w j * distance (Ω j) n (a X n) (b X n) := by
    unfold distance
    simp only [sum_mul, mul_assoc, mul_expect]
    exact expect_sum_comm _ _ _
  unfold err
  simp_rw [he]
  rw [I_sum u k s (fun j X n => w j * distance (Ω j) n (a X n) (b X n))
    (fun j hj => (bdd_const _).mul (bdd_distance (hb j hj) ha hc))]
  exact sum_congr rfl fun j hj => I_const_mul u k _ (bdd_distance (hb j hj) ha hc)

theorem err_scale (u : Cut) (k : ℕ) (c : ℝ) {W : ℕ → ℝ}
    (hw : Bdd fun _ n => W n) (ha : One a) (hb : One b) :
    err u k (fun n => c * W n) a b = c * err u k W a b := by
  unfold err distance
  simp only [mul_assoc, ← mul_expect]
  exact I_const_mul u k c (bdd_distance hw ha hb)

end Chowla.Rows
end
end

-- Chowla.Entropy.BinMean
/-! # Arithmetic of a single bin -/

noncomputable section
noncomputable section
open Finset Chowla.Erase Chowla.Rows
open scoped BigOperators
namespace Chowla.Entropy

variable {T : Type*} [Fintype T] [DecidableEq T] {r : T → ℕ}

theorem extra_flags (r : T → ℕ) (t : T) :
    Flags ((univ.erase t).image r) (fun z => extra r z t) := by
  intro x y h
  have he (s : T) (hs : s ∈ univ.erase t) : r s ∣ x ↔ r s ∣ y :=
    h (r s) (mem_image_of_mem _ hs)
  unfold extra extraMark
  refine congrArg (_ * ·) <| sum_congr rfl fun s hs => ?_
  have hm : mark (r s) x = mark (r s) y := by simp only [mark, he s hs]
  dsimp only
  rw [hm]
  refine congrArg (_ * ·) <| prod_congr rfl fun j hj => ?_
  simp only [exclusion, he j (mem_erase.mp hj).2]

theorem binWeight_flags (r : T → ℕ) :
    Flags (univ.image r) (binWeight r) := by
  intro x y h
  unfold binWeight
  refine congrArg (_ * ·) <| sum_congr rfl fun t ht => ?_
  have he : extra r x t = extra r y t :=
    extra_flags r t _ _ fun p hp => h p (image_mono r (erase_subset _ _) hp)
  simp only [he, mark, h (r t) (mem_image_of_mem _ ht)]

namespace Haar

theorem of_flags {S : Finset ℕ} {F : ℕ → ℝ} {m : ℕ}
    (h : Flags S F) (hd : ∀ p ∈ S, p ∣ m) : Depends m F := by
  intro x y he
  refine h x y fun p hp => ?_
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
    show x % p = y % p from he.of_dvd (hd p hp)]

theorem depends_extra (r : T → ℕ) (t : T) :
    Depends (∏ i ∈ univ.erase t, r i) (fun z => extra r z t) := by
  refine of_flags (extra_flags r t) (fun p hp => ?_)
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
  exact dvd_prod_of_mem _ hi

theorem depends_binWeight (r : T → ℕ) : Depends (∏ i, r i) (binWeight r) := by
  refine of_flags (binWeight_flags r) (fun p hp => ?_)
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
  exact dvd_prod_of_mem _ hi

variable (M : ℕ) [NeZero M]

theorem mean_extra (hp : ∀ i, (r i).Prime) (hi : Function.Injective r)
    (hd : ∀ i, r i ∣ M) (hm : 2 ≤ Fintype.card T) (t : T) :
    mean M (fun z => extra r z t) = 1 := by
  have hc : Pairwise (fun i j => (r i).Coprime (r j)) :=
    fun i j h => (Nat.coprime_primes (hp i) (hp j)).mpr (hi.ne h)
  have hmain (s : T) :
      mean M (fun z => mark (r s) z * ∏ j ∈ (univ.erase t).erase s, exclusion (r j) z) = 1 := by
    let S := (univ.erase t).erase s
    have hcop : (r s).Coprime (∏ j ∈ S, r j) :=
      Nat.Coprime.prod_right fun _ hj => hc (Ne.symm (mem_erase.mp hj).1)
    have he := Depends.prod (q := r) (F := fun i => exclusion (r i)) S
      (fun i _ => Depends.exclusion (r i))
    rw [mean_mul M (hd s) (prod_dvd M hc hd S) hcop (Depends.mark _) he,
      mean_mark M (hd s), mean_prod M hc hd (fun i => Depends.exclusion (r i))]
    simp only [mean_exclusion M (hp _) (hd _), prod_const_one, one_mul]
  have hcard : (1 : ℝ) < Fintype.card T := by
    exact_mod_cast (show 1 < Fintype.card T by omega)
  unfold extra extraMark
  rw [mean_const_mul, mean_sum M _ (fun s z => mark (r s) z *
    ∏ j ∈ (univ.erase t).erase s, exclusion (r j) z)]
  simp only [hmain, sum_const, card_erase_of_mem (mem_univ t), card_univ,
    nsmul_eq_mul, mul_one, Nat.cast_sub (show 1 ≤ Fintype.card T by omega), Nat.cast_one]
  exact inv_mul_cancel₀ (sub_pos.mpr hcard).ne'

theorem mean_binWeight (hp : ∀ i, (r i).Prime) (hi : Function.Injective r)
    (hd : ∀ i, r i ∣ M) (hm : 2 ≤ Fintype.card T) :
    mean M (binWeight r) = 1 := by
  have hc : Pairwise (fun i j => (r i).Coprime (r j)) :=
    fun i j h => (Nat.coprime_primes (hp i) (hp j)).mpr (hi.ne h)
  have hmain (t : T) : mean M (fun z => mark (r t) z * extra r z t) = 1 := by
    have hcop : (r t).Coprime (∏ j ∈ univ.erase t, r j) :=
      Nat.Coprime.prod_right fun _ hj => hc (Ne.symm (mem_erase.mp hj).1)
    rw [mean_mul M (hd t) (prod_dvd M hc hd _) hcop (Depends.mark _) (depends_extra r t),
      mean_mark M (hd t), mean_extra M hp hi hd hm t, one_mul]
  unfold binWeight
  rw [mean_const_mul, mean_sum M _ (fun t z => mark (r t) z * extra r z t)]
  simp only [hmain, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast (show Fintype.card T ≠ 0 by omega))

end Haar
end Chowla.Entropy
end
end

-- Chowla.Entropy.Bin
/-! # The residue densities attached to one prime bin -/

noncomputable section
noncomputable section
open Finset Chowla.Erase
open scoped BigOperators
namespace Chowla.Entropy.Bin
open Haar

variable (b : Bin)

instance : Nonempty b.Letter :=
  Set.Nonempty.to_subtype (show (b.S : Set ℕ).Nonempty from
    card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) b.hm))

def K (t : b.Letter) : ℕ → ℝ := mark t.val
def U (t : b.Letter) (z : ℕ) : ℝ := extra (fun i : b.Letter => i.val) z t
def L : ℕ → ℝ := binWeight (fun i : b.Letter => i.val)
def V (z : ℕ) : ℝ := 𝔼 t : b.Letter, b.K t z
def A (z : ℕ) : ℝ := 𝔼 t : b.Letter, b.U t z

theorem card : Fintype.card b.Letter = b.m := Fintype.card_coe _
theorem m_pos : 0 < b.m := lt_of_lt_of_le (by decide : 0 < 2) b.hm
theorem q_pos : 0 < b.q := modulus_pos b.hp
theorem x_pos : 0 < b.x := zero_lt_one.trans_le b.hx
theorem mass_pos : 0 < b.mass := div_pos (by exact_mod_cast b.m_pos) b.x_pos
theorem cap_pos : 0 < b.cap :=
  div_pos (mul_pos (by norm_num) b.x_pos) (by exact_mod_cast b.m_pos)

theorem q_eq : b.q = ∏ t : b.Letter, t.val := (prod_coe_sort b.S id).symm
theorem prime (t : b.Letter) : t.val.Prime := b.hp _ t.property
theorem coprime : Pairwise (fun i j : b.Letter => i.val.Coprime j.val) :=
  fun i j h => (Nat.coprime_primes (b.prime i) (b.prime j)).mpr (fun he => h (Subtype.ext he))
theorem dvd_q (t : b.Letter) : t.val ∣ b.q := dvd_modulus t.property
theorem small' : ∑ t : b.Letter, (t.val : ℝ)⁻¹ ≤ 1/2 :=
  (sum_coe_sort b.S (fun p => (p : ℝ)⁻¹)).le.trans b.small
theorem hm' : 2 ≤ Fintype.card b.Letter := b.card.symm ▸ b.hm

theorem U_le (t : b.Letter) (z : ℕ) : b.U t z ≤ b.cap := by
  rw [cap, ← b.card]
  exact extra_le b.x_pos.le b.hm' b.prime (fun i => b.hi _ i.property) b.small' z t

theorem L_le (z : ℕ) : b.L z ≤ b.cap^2 := by
  rw [cap, ← b.card]
  exact binWeight_le b.x_pos.le b.hm' b.prime (fun i => b.hi _ i.property) b.small' z

theorem A_le (z : ℕ) : b.A z ≤ b.cap :=
  (expect_le_expect (s := univ) (f := fun i => b.U i z)
    (g := fun _ => b.cap) (fun i _ => b.U_le i z)).trans_eq (Fintype.expect_const _)

theorem mass_cap : b.mass * b.cap = 8 := by
  have h : 0 < (b.m : ℝ) := by exact_mod_cast b.m_pos
  have hx := b.x_pos
  unfold mass cap
  field_simp

theorem mass_le_one : b.mass ≤ 1 := by
  have h : ∑ _t : b.Letter, 1 / (2*b.x) ≤ 1/2 :=
    (sum_le_sum (fun t _ => one_div_le_one_div_of_le
      (show 0 < (t.val : ℝ) by exact_mod_cast (b.prime t).pos) (b.hi _ t.property))).trans
      (by simpa only [one_div] using b.small')
  rw [sum_const, card_univ, b.card, nsmul_eq_mul, ← mul_div_assoc, mul_one,
    div_le_iff₀ (mul_pos (by norm_num) b.x_pos)] at h
  exact div_le_one_of_le₀ (by linarith) b.x_pos.le

theorem cap_big : 8 ≤ b.cap := by
  rw [← b.mass_cap]
  exact mul_le_of_le_one_left b.cap_pos.le b.mass_le_one

theorem L_eq (z : ℕ) : b.L z = 𝔼 t : b.Letter, b.K t z * b.U t z := by
  rw [expect_eq_sum_div_card, card_univ, div_eq_inv_mul]
  rfl

variable {M : ℕ} [NeZero M] (hd : b.q ∣ M)
include hd

theorem K_density (t : b.Letter) : Density M t.val (b.K t) :=
  mark_density ((b.dvd_q t).trans hd)

theorem U_density (t : b.Letter) : Density M b.q (b.U t) := by
  refine ⟨hd, ?_, fun z => extra_nonneg b.prime z t,
    mean_extra M b.prime Subtype.val_injective (fun i => (b.dvd_q i).trans hd) b.hm' t⟩
  rw [b.q_eq]
  exact (depends_extra _ t).of_dvd (prod_dvd_prod_of_subset _ _ _ (erase_subset _ _))

theorem L_density : Density M b.q b.L := by
  refine ⟨hd, ?_, binWeight_nonneg b.prime,
    mean_binWeight M b.prime Subtype.val_injective (fun i => (b.dvd_q i).trans hd) b.hm'⟩
  rw [b.q_eq]
  exact depends_binWeight _

omit hd in
private theorem uniform_sum : ∑ _t : b.Letter, (b.m : ℝ)⁻¹ = 1 := by
  rw [sum_const, card_univ, b.card, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast b.m_pos.ne')

omit hd in
theorem V_eq : b.V = mixture (fun _ => (b.m : ℝ)⁻¹) b.K := by
  funext z
  simp only [V, mixture, ← mul_sum, expect_eq_sum_div_card, card_univ, b.card, div_eq_inv_mul]

omit hd in
theorem A_eq : b.A = mixture (fun _ => (b.m : ℝ)⁻¹) b.U := by
  funext z
  simp only [A, mixture, ← mul_sum, expect_eq_sum_div_card, card_univ, b.card, div_eq_inv_mul]

theorem V_density : Density M b.q b.V := by
  rw [b.V_eq]
  exact density_mixture hd b.dvd_q (fun _ => by positivity) b.uniform_sum (b.K_density hd)

theorem A_density : Density M b.q b.A := by
  rw [b.A_eq]
  exact density_mixture hd (fun _ => dvd_refl _) (fun _ => by positivity)
    b.uniform_sum (b.U_density hd)

theorem second_A : second M b.A ≤ b.cap := (b.A_density hd).second_le b.A_le

theorem second_V : second M b.V ≤ b.cap := by
  rw [b.V_eq]
  have h := second_mixture_le b.coprime (fun _ => by positivity) b.uniform_sum (b.K_density hd)
    (δ := b.cap / 4) (by
      intro i
      have hi := ((b.K_density hd i).second_le (mark_le i.val)).trans (b.hi _ i.property)
      have hm : (0 : ℝ) < b.m := by exact_mod_cast b.m_pos
      unfold cap
      field_simp
      linarith)
  exact h.trans (by linarith [b.cap_big])

end Chowla.Entropy.Bin
end
end

-- Chowla.Entropy.Slot
/-! # A slot of disjoint bins

Both choices of letter weight, a single mark or its extra mark,
have mean one. Averaging over the bin prior gives excess second
moment at most eight divided by the slot mass.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Entropy

theorem Bin.coprime_of_disjoint {a b : Bin} (hd : Disjoint a.S b.S) : a.q.Coprime b.q := by
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq =>
    (Nat.coprime_primes (a.hp p hp) (b.hp q hq)).mpr ?_
  intro he
  subst q
  exact disjoint_left.mp hd hp hq

namespace Slot
open Haar

variable (s : Slot)

instance : Nonempty s.Label := ⟨⟨0, s.pos⟩⟩

theorem V_pos : 0 < s.V :=
  sum_pos (fun i _ => (s.bin i).mass_pos) univ_nonempty

theorem prior_pos (i : s.Label) : 0 < s.prior i :=
  div_pos (s.bin i).mass_pos s.V_pos

theorem prior_nonneg (i : s.Label) : 0 ≤ s.prior i := (s.prior_pos i).le

theorem prior_sum : ∑ i, s.prior i = 1 := by
  unfold prior
  rw [← sum_div]
  exact div_self s.V_pos.ne'

theorem prior_cap (i : s.Label) : s.prior i * (s.bin i).cap = 8 / s.V := by
  rw [prior, div_mul_eq_mul_div, (s.bin i).mass_cap]

theorem coprime : Pairwise (fun i j => (s.bin i).q.Coprime (s.bin j).q) :=
  fun i j h => Bin.coprime_of_disjoint (s.disj i j h)

theorem bin_subset (i : s.Label) : (s.bin i).S ⊆ s.S :=
  fun _ hp => mem_biUnion.mpr ⟨i, mem_univ _, hp⟩

theorem coprime_of_disjoint {s t : Slot} (hd : Disjoint s.S t.S) : s.q.Coprime t.q := by
  refine Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_right fun j _ =>
    Bin.coprime_of_disjoint (hd.mono (s.bin_subset i) (t.bin_subset j))

theorem dvd_q (i : s.Label) : (s.bin i).q ∣ s.q :=
  dvd_prod_of_mem (fun j => (s.bin j).q) (mem_univ i)

theorem q_pos : 0 < s.q := prod_pos fun i _ => (s.bin i).q_pos

/-- Mark averaged over the bin and its uniform letter. -/
def markMean : ℕ → ℝ := mixture s.prior fun i => (s.bin i).V

/-- Extra mark averaged over the same distribution. -/
def extraMean : ℕ → ℝ := mixture s.prior fun i => (s.bin i).A

variable {M : ℕ} [NeZero M] (hd : s.q ∣ M)
include hd

theorem markMean_density : Density M s.q s.markMean :=
  density_mixture hd s.dvd_q s.prior_nonneg s.prior_sum
    (fun i => (s.bin i).V_density ((s.dvd_q i).trans hd))

theorem extraMean_density : Density M s.q s.extraMean :=
  density_mixture hd s.dvd_q s.prior_nonneg s.prior_sum
    (fun i => (s.bin i).A_density ((s.dvd_q i).trans hd))

theorem second_markMean : second M s.markMean ≤ 1 + 8 / s.V := by
  refine second_mixture_le s.coprime s.prior_nonneg s.prior_sum
    (fun i => (s.bin i).V_density ((s.dvd_q i).trans hd)) (fun i => ?_)
  rw [← s.prior_cap i]
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ zero_le_one).trans
    ((s.bin i).second_V ((s.dvd_q i).trans hd))) (s.prior_nonneg i)

theorem second_extraMean : second M s.extraMean ≤ 1 + 8 / s.V := by
  refine second_mixture_le s.coprime s.prior_nonneg s.prior_sum
    (fun i => (s.bin i).A_density ((s.dvd_q i).trans hd)) (fun i => ?_)
  rw [← s.prior_cap i]
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ zero_le_one).trans
    ((s.bin i).second_A ((s.dvd_q i).trans hd))) (s.prior_nonneg i)

end Slot
end Chowla.Entropy
end
end
