import Mathlib
open Finset
namespace ChenP3Weight

noncomputable def poolRem (B : Finset (ℕ × ℕ)) (X d : ℕ) : ℝ :=
  ((B.filter (fun x => Nat.ModEq d (x.1 * x.2) X)).card : ℝ) - (B.card : ℝ) / (d.totient : ℝ)

theorem crude {B : Finset (ℕ × ℕ)} {X d : ℕ}
    (hd : 1≤d) (hle : d≤X)
    (bound : ∀ x∈B, x.1*x.2∈Icc 1 X)
    (uniq : (B : Set (ℕ×ℕ)).InjOn fun x => x.1*x.2) :
    |poolRem B X d| ≤ (2*(X:ℝ))/(d.totient:ℝ) := by
  let A := B.filter fun x => Nat.ModEq d (x.1*x.2) X
  have bin : A.card ≤ X/d+1 := by
    rw [← card_range (X/d+1)]
    apply card_le_card_of_injOn (fun (x:ℕ×ℕ) => x.1*x.2/d)
    · intro x hx
      apply mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (bound x (mem_filter.mp hx).1)).2)
    · intro x hx y hy he
      obtain ⟨xb,xm⟩ := mem_filter.mp hx
      obtain ⟨yb,ym⟩ := mem_filter.mp hy
      apply uniq xb yb
      have same := xm.trans ym.symm
      change x.1*x.2 % d=y.1*y.2 % d at same
      have ex := Nat.mod_add_div (x.1*x.2) d
      have ey := Nat.mod_add_div (y.1*y.2) d
      change x.1*x.2/d=y.1*y.2/d at he
      rw [same,he] at ex
      exact ex.symm.trans ey
  have cardB : B.card ≤ X := by simpa using (card_le_card_of_injOn (fun x : ℕ×ℕ => x.1*x.2) bound uniq)
  have dq : 0<(d:ℝ) := by exact_mod_cast hd
  have dp : 0<(d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have oned : 1≤(X:ℝ)/d := (one_le_div dq).mpr (by exact_mod_cast hle)
  have ed : (X:ℝ)/d ≤ (X:ℝ)/d.totient := div_le_div_of_nonneg_left (by positivity) dp (by exact_mod_cast Nat.totient_le d)
  have b1 : (A.card:ℝ) ≤ (X:ℝ)/d+1 := by
    calc _ ≤ ((X/d:ℕ):ℝ)+1 := by exact_mod_cast bin
         _ ≤ _ := by linarith [show ((X/d:ℕ):ℝ) ≤ (X:ℝ)/d from Nat.cast_div_le]
  have b2 : (B.card:ℝ)/d.totient ≤ (X:ℝ)/d.totient := div_le_div_of_nonneg_right (by exact_mod_cast cardB) dp.le
  change |(A.card:ℝ) - (B.card:ℝ)/d.totient| ≤ _
  rw [mul_div_assoc]; apply abs_le.mpr
  have positive : 0≤(B.card:ℝ)/d.totient := by positivity
  have positive' : 0≤(A.card:ℝ) := by positivity
  constructor <;> linarith

theorem weighted_square (S : Finset ℕ) (rem : ℕ→ℝ) (L T : ℝ) (hL : 0≤L)
    (point : ∀ d∈S, |rem d| ≤ L/(d.totient:ℝ))
    (mom : ∑ d ∈ S, (9:ℝ)^d.primeFactors.card/(d.totient:ℝ) ≤ T) :
    (∑ d ∈ S, (3:ℝ)^d.primeFactors.card * |rem d|)^2 ≤ (L*T)*(∑ d∈S,|rem d|) := by
  have hsq : ∑ d ∈ S, (3 : ℝ) ^ d.primeFactors.card * |rem d| =
      ∑ d ∈ S,
        ((3 : ℝ) ^ d.primeFactors.card * Real.sqrt |rem d|) * Real.sqrt |rem d| := by
    apply Finset.sum_congr rfl
    intro d _
    rw [mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
  rw [hsq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun d => (3 : ℝ) ^ d.primeFactors.card * Real.sqrt |rem d|)
    (fun d => Real.sqrt |rem d|)
  have hleft : ∑ d ∈ S,
        ((3 : ℝ) ^ d.primeFactors.card * Real.sqrt |rem d|) ^ 2 ≤
      L * T := by
    calc ∑ d ∈ S, ((3 : ℝ) ^ d.primeFactors.card * Real.sqrt |rem d|) ^ 2
        = ∑ d ∈ S, (9 : ℝ) ^ d.primeFactors.card * |rem d| := by
          apply Finset.sum_congr rfl
          intro d _
          rw [mul_pow, Real.sq_sqrt (abs_nonneg _), ← pow_mul, mul_comm d.primeFactors.card 2,
              pow_mul]
          norm_num
      _ ≤ ∑ d ∈ S, (9 : ℝ) ^ d.primeFactors.card * (L / (d.totient : ℝ)) := by
          apply Finset.sum_le_sum
          intro d hd
          exact mul_le_mul_of_nonneg_left
            (point d hd) (by positivity)
      _ = (L) * ∑ d ∈ S, (9 : ℝ) ^ d.primeFactors.card / (d.totient : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _
          ring
      _ ≤ (L) * T :=
          mul_le_mul_of_nonneg_left mom hL
  have hright : ∑ d ∈ S, (Real.sqrt |rem d|) ^ 2 =
      ∑ d ∈ S, |rem d| := by
    apply Finset.sum_congr rfl
    intro d _
    exact Real.sq_sqrt (abs_nonneg _)
  rw [hright] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hleft (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))

end ChenP3Weight
