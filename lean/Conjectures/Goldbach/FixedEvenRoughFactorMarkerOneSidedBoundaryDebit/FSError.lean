import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.FSCoprime
import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.JBConvBV
open Finset Filter Real ChenG3SwitchedUpper ConvBV
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex
namespace Upper
variable {x R L M K n : ℕ} {z : ℝ} {A D : Finset ℕ}

def flag (D : Finset ℕ) (d : ℕ) : ℝ := if d ∈ D then 1 else 0
def prim (L M : ℕ) := (Ioc L M).filter Nat.Prime
def delta (D : Finset ℕ) (K L M n : ℕ) := convAPError (Ioc L M) K (flag D) n

lemma pair_count (A : Finset ℕ) (h : D ⊆ Icc 1 K) (P : ℕ → ℕ → Prop) [∀ q, DecidablePred (P q)] :
    (∑ q ∈ A, ∑ d ∈ Icc 1 K, if P q d then flag D d else 0) =
    (((A ×ˢ D).filter (fun v => P v.1 v.2)).card:ℝ) := by
  have he : D = (Icc 1 K).filter (fun d => d ∈ D) := by
    ext q
    exact (mem_filter.trans (and_iff_right_of_imp (fun hq => h hq))).symm
  rw [card_filter,Nat.cast_sum,sum_product]
  apply sum_congr rfl
  intro q _
  conv => rhs;rw [he,sum_filter]
  apply sum_congr rfl
  intro d _
  unfold flag
  split_ifs <;> norm_num

lemma ap_error (x : ℕ) (hm : SmoothRows (prim L M) M z) (hk : SmoothRows D K z) (hz : 0 < z)
    (hn : 0 < n) (hc : n.Coprime (2*x)) :
    |pairRem (prim L M ×ˢ D) (2*x) n| ≤ delta D K L M n +
      (n.divisors.card:ℝ) * (2*M*K/z) / n.totient := by
  have hmod : (2*x % n).Coprime n := by
    unfold Nat.Coprime
    exact (Nat.gcd_rec n (2*x)).symm.trans hc
  have h := abs_conv_sub_main_le_convAPError (Ioc L M) K (flag D) (Nat.mod_lt (2*x) hn) hmod
  rw [pair_count _ hk.sub (fun q d => Nat.mod (q*d) n = 2*x % n),
      pair_count _ hk.sub (fun q d => Nat.Coprime (q*d) n),one_div,inv_mul_eq_div] at h
  let B := prim L M ×ˢ D
  let F := fun v : ℕ × ℕ => Nat.Coprime (v.1*v.2) n
  let T := B.filter (fun v => Nat.ModEq n (v.1*v.2) (2*x))
  have h₁ : |(T.card:ℝ) - ((B.filter F).card:ℝ) / n.totient| ≤ delta D K L M n := h
  have h₂ : (B.card:ℝ) = ((B.filter F).card:ℝ) + (excluded (prim L M) D n).card := by
    exact_mod_cast (card_filter_add_card_filter_not F (s:=B)).symm
  change |(T.card:ℝ) - B.card / (n.totient:ℝ)| ≤ _
  rw [h₂,add_div,←sub_sub]
  apply (abs_sub _ _).trans
  apply add_le_add h₁
  rw [abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (excluded_card hm hk hz hn) (by positivity)

lemma bill_bound (x : ℕ) (hm : SmoothRows (prim L M) M z) (hk : SmoothRows D K z) (hz : 0 < z)
    (hR : R^2 ≤ x) (hX : 1 ≤ x) :
    bill x R (prim L M ×ˢ D) ≤
      (∑ n ∈ Icc 1 (R^2), (n.divisors.card:ℝ)^2 * delta D K L M n)
      + 2 * (1+log x)^9 * (2*M*K/z) := by
  let B := prim L M ×ˢ D
  have hd : DsetSquare (2*x) R ⊆ Icc 1 (R^2) :=
    (filter_subset _ _).trans (filter_subset _ _)
  calc
    _ ≤ ∑ n ∈ DsetSquare (2*x) R, ((n.divisors.card:ℝ)^2 * delta D K L M n +
          (n.divisors.card:ℝ)^3 / n.totient * (2*M*K/z)) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hn₁,_,_,hc⟩ := mem_Dset_iff.mp (mem_filter.mp hn).1
      apply (mul_le_mul (divisor_cost hn₁) (ap_error x hm hk hz hn₁ hc)
        (abs_nonneg _) (by positivity)).trans_eq
      ring
    _ ≤ _ := by
      rw [sum_add_distrib,←sum_mul]
      apply add_le_add
      · apply sum_le_sum_of_subset_of_nonneg hd
        intro n _ _
        exact mul_nonneg (sq_nonneg _) (convAPError_nonneg _ _ _ _)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply le_trans _ (ExceptionalModuli.sum_divisors_pow_div_totient_le 3 x hX)
      exact sum_le_sum_of_subset_of_nonneg (hd.trans (Icc_subset_Icc_right hR)) (fun _ _ _ => by positivity)

end Upper
end PrimeSimplex
end
