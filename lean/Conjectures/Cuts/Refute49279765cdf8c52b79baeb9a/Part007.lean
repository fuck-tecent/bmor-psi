import Mathlib
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part006

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace Jsp000881

export PrimeUniformity (dyadicPrimeBlock mem_dyadicPrimeBlock dyadicPrimeBlock_card_mul
  dyadicPrimeBlock_reciprocal_sum_le)

end Jsp000881

end

section
namespace PrimeUniformity

open scoped BigOperators

theorem cube_vertex_eq_of_modEq {ι : Type*} (I : Finset ι) {p : ℕ} {X b w : ℤ}
    (s : ι → ℤ) (hb : |b| ≤ X) (hw : |w| ≤ X) (hs : ∀ i ∈ I, |s i| ≤ X)
    (hp : (2 * (I.card : ℤ) + 2) * X < (p : ℤ))
    (hmod : (w : ZMod p) = (b : ZMod p) + (∑ i ∈ I, ((s i : ZMod p) - (b : ZMod p)))) :
    w = b + (∑ i ∈ I, (s i - b)) := by
  have hsum : |∑ i ∈ I, (s i - b)| ≤ (I.card : ℤ) * (2 * X) := by
    calc
      _ ≤ ∑ i ∈ I, |s i - b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ I, 2 * X := by
        apply Finset.sum_le_sum
        intro i hi
        exact (abs_sub _ _).trans ((add_le_add (hs i hi) hb).trans_eq (by ring))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hbound : |w - (b + (∑ i ∈ I, (s i - b)))| ≤ (2 * (I.card : ℤ) + 2) * X := by
    calc
      _ ≤ |w| + |b + (∑ i ∈ I, (s i - b))| := abs_sub _ _
      _ ≤ |w| + (|b| + |∑ i ∈ I, (s i - b)|) := Int.add_le_add_left (abs_add_le _ _) _
      _ ≤ X + (X + (I.card : ℤ) * (2 * X)) := add_le_add hw (add_le_add hb hsum)
      _ = _ := by ring
  have hdvd : (p : ℤ) ∣ w - (b + (∑ i ∈ I, (s i - b))) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simp only [Int.cast_sub, Int.cast_add, Int.cast_sum, hmod, sub_self]
  apply sub_eq_zero.mp
  by_contra hn
  exact (not_lt_of_ge (Int.le_abs_of_dvd hn hdvd)) (hbound.trans_lt hp)

theorem cube_vertex_eq_of_representatives {ι : Type*} (I : Finset ι)
    {p n : ℕ} {X b w : ℤ} (s : ι → ℤ) (base : ZMod p) (edge : ι → ZMod p)
    (hb : |b| ≤ X) (hw : |w| ≤ X) (hs : ∀ i ∈ I, |s i| ≤ X)
    (hI : I.card ≤ n) (hp : (2 * (n : ℤ) + 2) * X < (p : ℤ))
    (hbase : (b : ZMod p) = base)
    (hsingle : ∀ i ∈ I, (s i : ZMod p) = base + edge i)
    (hvertex : (w : ZMod p) = base + (∑ i ∈ I, edge i)) :
    w = b + (∑ i ∈ I, (s i - b)) := by
  have hX : 0 ≤ X := (abs_nonneg b).trans hb
  have hcard : (I.card : ℤ) ≤ (n : ℤ) := by exact_mod_cast hI
  have hfactor : 2 * (I.card : ℤ) + 2 ≤ 2 * (n : ℤ) + 2 :=
    Int.add_le_add_right (mul_le_mul_of_nonneg_left hcard (by decide)) _
  refine cube_vertex_eq_of_modEq I s hb hw hs
    ((mul_le_mul_of_nonneg_right hfactor hX).trans_lt hp) ?_
  rw [hvertex, hbase]
  refine congrArg (fun u : ZMod p => base + u) ?_
  apply Finset.sum_congr rfl
  intro i hi
  rw [hsingle i hi]
  ring

end PrimeUniformity

end

section
namespace PrimeUniformity

def cramerDyadicHalfOrder (N : ℕ) : ℕ := 72 * (N + 1) ^ 2 + 1

def cramerDyadicOrder (N : ℕ) : ℕ := 2 * (cramerDyadicHalfOrder N - 1) + 1

theorem cramerDyadicOrder_odd (N : ℕ) : Odd (cramerDyadicOrder N) := by
  exact ⟨cramerDyadicHalfOrder N - 1, by unfold cramerDyadicOrder; omega⟩

theorem even_factorial_tail_le {x : ℝ} {m : ℕ}
    (h : 2 * x ^ 2 ≤ (m : ℝ) + 1) :
    x ^ (2 * m) / ((2 * m).factorial : ℝ) ≤ (1 / 2 : ℝ) ^ m := by
  have hm : (m + 1) ^ m ≤ (2 * m).factorial := by
    calc
      _ = 1 * (m + 1) ^ m := (one_mul _).symm
      _ ≤ m.factorial * (m + 1) ^ m :=
        Nat.mul_le_mul_right _ (Nat.factorial_pos _)
      _ ≤ _ := by simpa only [two_mul] using @Nat.factorial_mul_pow_le_factorial m m
  have hm' : ((m : ℝ) + 1) ^ m ≤ ((2 * m).factorial : ℝ) := by exact_mod_cast hm
  have hfact : 0 < ((2 * m).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * m)
  have hbase : x ^ 2 ≤ ((m : ℝ) + 1) / 2 := by linarith only [h]
  have hpow := pow_le_pow_left₀ (sq_nonneg x) hbase m
  apply (div_le_iff₀ hfact).mpr
  calc
    x ^ (2 * m) = (x ^ 2) ^ m := pow_mul _ _ _
    _ ≤ (((m : ℝ) + 1) / 2) ^ m := hpow
    _ = ((m : ℝ) + 1) ^ m / (2 : ℝ) ^ m := div_pow _ _ _
    _ ≤ ((2 * m).factorial : ℝ) / (2 : ℝ) ^ m :=
      div_le_div_of_nonneg_right hm' (by positivity)
    _ = _ := by simp only [div_eq_mul_inv, one_mul, inv_pow]; ac_rfl

theorem cramerDyadicHalfOrder_ge (N : ℕ) : 7 * N ≤ cramerDyadicHalfOrder N := by
  unfold cramerDyadicHalfOrder
  nlinarith only [Nat.zero_le N, Nat.zero_le (N ^ 2)]

theorem dyadic_exponent_bound {N k : ℕ} (hN : 4000 ≤ N) (hk : N ^ 4 ≤ k) :
    6 * N + 3 * (N * cramerDyadicOrder N) + N ≤ k := by
  have hN' : 1 ≤ N := by omega
  have hs : (N + 1) ^ 2 ≤ (2 * N) ^ 2 :=
    pow_le_pow_left₀ (Nat.zero_le _) (by omega) 2
  have hL : cramerDyadicOrder N ≤ 577 * N ^ 2 := by
    have hs' : 1 ≤ N ^ 2 := one_le_pow₀ hN'
    unfold cramerDyadicOrder cramerDyadicHalfOrder
    rw [Nat.add_sub_cancel]
    nlinarith only [hs, hs']
  have hterm := Nat.mul_le_mul_left (3 * N) hL
  have hN3 : N ≤ N ^ 3 := le_self_pow₀ hN' (by decide)
  have h₀ : 1738 * N ^ 3 ≤ N ^ 4 := by
    calc
      _ ≤ N * N ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  exact (show 6 * N + 3 * (N * cramerDyadicOrder N) + N ≤ 1738 * N ^ 3 by
    nlinarith only [hterm, hN3]).trans (h₀.trans hk)

theorem pow_two_times_half {n j : ℕ} (h : j ≤ n) :
    (2 : ℝ) ^ (n - j) = (2 : ℝ) ^ n * (1 / 2) ^ j := by
  rw [div_pow, one_pow, ← mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))).mpr
  rw [← pow_add, Nat.sub_add_cancel h, mul_one]

end PrimeUniformity

end
