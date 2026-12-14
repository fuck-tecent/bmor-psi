import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Prime045
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Sieve057
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Base023
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Sieve034

-- Fixed-residue adaptation of CsIdentity, CsMoments.
section SourceCsIdentity

noncomputable section
open Finset Real Goldbach.Dyadic2k.HighModulus
open DistributionSieve.High (rowMain exactMain)
open scoped Classical

namespace Pascal.CS

def rowRect (a q t M N : ℕ) (G F : ℕ → ℝ) :=
  ∑ m ∈ Ioc M (2*M), ∑ i ∈ Ioc N (2*N),
    G m * F i * ((if hit a (q*t) m i then (1:ℝ) else 0) - rowMain q t m i)

def rowValue (a M N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (G F : ℕ → ℝ) (q : ℕ) : ℂ :=
  ∑ m ∈ Ioc M (2*M), (G m:ℂ) * (count a N T β F q m - center N T β F q m)

lemma center_sum (N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q m : ℕ) :
    center N T β F q m = ∑ i ∈ Ioc N (2*N), ∑ t ∈ T,
      (F i:ℂ)*β t*(rowMain q t m i:ℂ) := by
  unfold center
  by_cases hm : m.Coprime q
  · rw [ite_eq_left hm,expected,sum_filter,sum_div]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i.Coprime q
    · rw [ite_eq_left hi,link,sum_div]
      refine sum_congr rfl fun t _ => ?_
      by_cases ht : i.Coprime t
      · rw [ite_eq_left ht,rowMain,ite_eq_left ⟨hm,hi,ht⟩]
        push_cast
        ring
      · simp [rowMain,ht]
    · simp [rowMain,hi]
  · simp [rowMain,hm]

lemma row_eq (a M N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (G F : ℕ → ℝ) (q : ℕ) :
    rowValue a M N T β G F q = ∑ t ∈ T, β t * (rowRect a q t M N G F:ℂ) := by
  simp only [rowValue,center_sum,count,← sum_sub_distrib,mul_sum,rowRect,Complex.ofReal_sum]
  rw [sum_comm (s:=T) (t:=Ioc M (2*M))]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm (s:=T)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun t _ => ?_
  by_cases h : hit a (q*t) m i <;> simp [h] <;> ring

lemma rectangle_diff (a q t M N : ℕ) (G F : ℕ → ℝ) :
    |Prime.rectangle a (q*t) M N G F - rowRect a q t M N G F| ≤
      ∑ i ∈ Ioc N (2*N), |F i| *
        ∑ m ∈ Ioc M (2*M), |G m| * |exactMain q t m i - rowMain q t m i| := by
  have hk (m i : ℕ) :
      G m * F i * hbKernel a (q*t) (m*i) -
      G m * F i * ((if hit a (q*t) m i then 1 else 0) - rowMain q t m i) =
        F i * (G m * (rowMain q t m i - exactMain q t m i)) := by
    simp only [hbKernel,exactMain,hit,Nat.ModEq,one_div]
    by_cases h : m*i % (q*t) = a % (q*t) <;> simp only [h, ↓reduceIte] <;> ring
  simp only [Prime.rectangle,rowRect,← sum_sub_distrib,hk]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sum,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun m _ => ?_)
  rw [abs_mul,abs_sub_comm]

end Pascal.CS
end

end SourceCsIdentity

section SourceCsMoments

noncomputable section
open Finset Real TwinSwitch.Disp
open scoped Classical

namespace Pascal.CS

def cost (j : ℕ) := 2 * 2^j

def longCost := (12 + cost 12 + 2) / 2

lemma log_majorant {H : ℕ} (hl : 24576 ≤ log H) :
    1 + log ((2*H:ℕ):ℝ) ≤ log H ^ 2 := by
  have hH : H ≠ 0 := by rintro rfl; norm_num at hl
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity)]
  nlinarith only [hl,log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]

lemma divisor_sum {H Y : ℕ} (hl : 24576 ≤ log H) (hY : 0 < Y) (hYH : Y ≤ H)
    (S : Finset ℕ) (hs : S ⊆ Icc 1 (2*Y)) (j : ℕ) :
    ∑ n ∈ S, (n.divisors.card:ℝ)^j ≤ 2*Y * log H ^ cost j := by
  have h : 1 + log ((2*Y:ℕ):ℝ) ≤ log H ^ 2 :=
    (add_le_add_right (log_le_log (by positivity : 0 < ((2*Y:ℕ):ℝ))
      (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 hYH))) 1).trans (log_majorant hl)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    ((DistributionSieve.High.divisor_moment j (show 0 < 2*Y by omega)).trans ?_)
  have hh : 0 ≤ 1 + log ((2*Y:ℕ):ℝ) := add_nonneg zero_le_one (log_natCast_nonneg _)
  simpa only [cost,pow_mul,Nat.cast_mul,Nat.cast_ofNat] using
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh h (2^j)) (Nat.cast_nonneg (α:=ℝ) (2*Y))

lemma divisor_ratio_sum {H : ℕ} (hl : 24576 ≤ log H) (hH : 0 < H)
    (S : Finset ℕ) (hs : S ⊆ Icc 1 (2*H)) (j : ℕ) :
    ∑ n ∈ S, (n.divisors.card:ℝ)^j/n ≤ log H ^ cost j := by
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    ((ExceptionalModuli.sum_divisors_pow_div_le j (2*H) (by omega)).trans ?_)
  rw [cost,pow_mul]
  exact pow_le_pow_left₀ (add_nonneg zero_le_one (log_natCast_nonneg _)) (log_majorant hl) _

lemma weight_sq {H Y : ℕ} (hl : 24576 ≤ log H) (hY : 0 < Y) (hYH : Y ≤ H)
    (G : ℕ → ℝ) (hG : ∀ n ∈ Ioc Y (2*Y), |G n| ≤ (log H*(n.divisors.card:ℝ))^6) :
    (∑ n ∈ Ioc Y (2*Y), |G n|^2) ≤ Y * (log H ^ longCost)^2 := by
  have hl' : (2:ℝ) ≤ log H ^ 2 := by nlinarith only [hl]
  have hs : Ioc Y (2*Y) ⊆ Icc 1 (2*Y) := fun n hn =>
    mem_Icc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2⟩
  calc
    _ ≤ ∑ n ∈ Ioc Y (2*Y), log H^12 * (n.divisors.card:ℝ)^12 := by
      refine sum_le_sum fun n hn => (pow_le_pow_left₀ (abs_nonneg _) (hG n hn) 2).trans_eq ?_
      rw [← pow_mul,mul_pow]
    _ ≤ log H^12 * (2*Y * log H ^ cost 12) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (divisor_sum hl hY hYH _ hs 12) (by positivity)
    _ = (2:ℝ) * (Y * log H ^ (12+cost 12)) := by rw [pow_add]; ring
    _ ≤ log H ^ 2 * (Y * log H ^ (12+cost 12)) := by
      have hn := log_natCast_nonneg H
      exact mul_le_mul_of_nonneg_right hl' (by positivity)
    _ = _ := by
      rw [← pow_mul,show longCost * 2 = 2+(12+cost 12) by decide,pow_add]
      ring

lemma weight_sum {H Y : ℕ} (hl : 24576 ≤ log H) (hY : 0 < Y) (hYH : Y ≤ H)
    (G : ℕ → ℝ) (hG : ∀ n ∈ Ioc Y (2*Y), |G n| ≤ (log H*(n.divisors.card:ℝ))^6) :
    (∑ n ∈ Ioc Y (2*Y), |G n|) ≤ Y * log H ^ longCost := by
  have hn := log_natCast_nonneg H
  refine le_of_sq_le_sq (sq_sum_le_card_mul_sum_sq.trans ?_) (by positivity)
  rw [Nat.card_Ioc,show 2*Y-Y=Y by omega]
  refine (mul_le_mul_of_nonneg_left (weight_sq hl hY hYH G hG) (Nat.cast_nonneg _)).trans_eq ?_
  rw [← mul_assoc,← pow_two,← mul_pow]

lemma grouped_sum {ι : Type} [DecidableEq ι] {Q : ℕ} (I : Finset ι) (mods : ι → Finset ℕ)
    (hW : ∀ b ∈ I, mods b ⊆ Icc Q (2*Q)) (f : ℕ → ℝ) :
    (∑ b ∈ I,∑ q ∈ mods b,f q) =
      ∑ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ)*f q := by
  calc
    _ = ∑ b ∈ I,∑ q ∈ Icc Q (2*Q),if q ∈ mods b then f q else 0 := by
      refine sum_congr rfl fun b hb => ?_
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hW b hb)]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun q _ => by rw [← sum_filter,sum_const,nsmul_eq_mul]

lemma group_card {ι : Type} [DecidableEq ι] {H Q B : ℕ} (hl : 24576 ≤ log H)
    (hQ : 0 < Q) (hQH : Q ≤ H) (I : Finset ι) (mods : ι → Finset ℕ)
    (hW : ∀ b ∈ I, mods b ⊆ Icc Q (2*Q))
    (hmult : ∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B) :
    ((I.sigma mods).card:ℝ) ≤ 2*Q * log H ^ cost B := by
  have hs : Icc Q (2*Q) ⊆ Icc 1 (2*Q) := Icc_subset_Icc hQ le_rfl
  have he := grouped_sum I mods hW (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [card_sigma,Nat.cast_sum,he]
  exact (sum_le_sum hmult).trans (divisor_sum hl hQ hQH _ hs B)

lemma group_ratio_sum {ι : Type} [DecidableEq ι] {H Q B : ℕ} (hl : 24576 ≤ log H)
    (hQ : 0 < Q) (hQH : Q ≤ H) (I : Finset ι) (mods : ι → Finset ℕ)
    (hW : ∀ b ∈ I, mods b ⊆ Icc Q (2*Q))
    (hmult : ∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B) :
    (∑ b ∈ I,∑ q ∈ mods b,(q.divisors.card:ℝ)/q) ≤ log H ^ cost (B+1) := by
  rw [grouped_sum I mods hW]
  refine le_trans ?_ (divisor_ratio_sum hl (hQ.trans_le hQH) _
    (Icc_subset_Icc hQ (Nat.mul_le_mul_left 2 hQH)) (B+1))
  refine sum_le_sum fun q hq => ?_
  rw [pow_succ,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (hmult q hq) (by positivity)

end Pascal.CS
end

end SourceCsMoments
