import Conjectures.Goldbach.Ogp14SieveAsymptotic.Part2Height
import Conjectures.Goldbach.Ogp14SieveAsymptotic.Part3Sieve

open FiniteLevel SieveIndex Finset Filter
open scoped Classical
noncomputable section
namespace Cutoff

def truncSet (Z : ℝ) : Finset F :=
  (primesTo ⌊Z⌋₊).powerset.filter fun A => (modN A : ℝ) ≤ Z

-- Small prime factors cost a fixed constant. Each large prime absorbs its
-- two choices into an arbitrarily small positive power of the index.
lemma choices_bound (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
      ((n.primeFactors.powerset.card : ℕ) : ℝ) ≤ C * (n:ℝ)^e := by
  obtain ⟨N,hN⟩ := tendsto_atTop_atTop.mp
    ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop) 2
  refine ⟨2^N,by positivity,fun n hn => ?_⟩
  have hsmall : (∏ l ∈ n.primeFactors, if l < N then (2:ℝ) else 1) ≤ 2^N := by
    rw [← prod_filter, prod_const]
    apply pow_le_pow_right₀ (by norm_num)
    exact (card_le_card (show n.primeFactors.filter (· < N) ⊆ range N from
      fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans (card_range N).le
  calc
    _ = ∏ _l ∈ n.primeFactors, (2:ℝ) := by
      rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat, prod_const]
    _ ≤ ∏ l ∈ n.primeFactors, (if l < N then (2:ℝ) else 1) * (l:ℝ)^e := by
      refine Finset.prod_le_prod₀ (by intros; norm_num) ?_
      intro l hl
      have h : 1 ≤ (l:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hl).one_lt.le
      split
      · exact le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow h he.le)
      · rw [one_mul]
        exact hN l (by omega)
    _ ≤ _ := by
      rw [prod_mul_distrib,
        Real.finsetProd_rpow _ (fun l : ℕ => (l:ℝ)) (by intros; positivity), ← Nat.cast_prod]
      exact mul_le_mul hsmall (Real.rpow_le_rpow (by positivity)
        (Nat.cast_le.mpr (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))) he.le)
        (by positivity) (by positivity)

lemma factors_dvd {n : ℕ} {A : F} (h : A ⊆ n.primeFactors) : modN A ∣ n :=
  (prod_dvd_prod_of_subset A _ id h).trans (Nat.prod_primeFactors_dvd n)

def limited (m : ℕ) (Z : ℝ) : Finset F :=
  (primesTo m).powerset.filter fun A => (modN A : ℝ) ≤ Z

-- The exceptional set is independent of the finite sieve level.
set_option maxHeartbeats 1000000 in
theorem point_trunc {W : WeierstrassCurve ℤ} {r : ℕ} (P : Fin r → (Curve W).Point)
    (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ p ∈ primesTo ⌊X⌋₊,
      |(if pass P m p then (1:ℝ) else 0) -
        ∑ A ∈ limited m Z, (-1:ℝ)^A.card * (if event P A ∅ p then 1 else 0)| ≤
      C * X^e * (if exceptional P Z p then 1 else 0) := by
  obtain ⟨C,hC,hb⟩ := choices_bound e he
  refine ⟨1+C*3^e,by positivity,fun m X Z hx _ p hp => ?_⟩
  have hx0 : 0 < X := zero_lt_one.trans_le hx
  have hpr : p.Prime := (mem_filter.mp hp).2
  let : Fact p.Prime := ⟨hpr⟩
  let := ptFinite W p
  have hnn : 0 ≤ (1+C*3^e) * X^e * (if exceptional P Z p then 1 else 0) := by
    split <;> positivity
  by_cases h0 : pass P 0 p
  case neg =>
    have hng : ¬ pass P m p := by rw [← clear]; exact fun h => h0 h.1
    have hne (A : F) : ¬ event P A ∅ p := fun h => h0 h.1
    simpa only [ite_eq_right hng,ite_eq_right (hne _),mul_zero,sum_const_zero,
      sub_zero,abs_zero] using hnn
  let Q := fun i => canonical p (P i)
  let n := (comb Q).range.index
  have hn : 0 < n := by unfold n; rw [AddSubgroup.index_eq_card]; exact Nat.card_pos
  obtain ⟨hd,hv,_⟩ := (pass_iff P 0 p).mp h0
  have hq (i) : reduces (P i) (Q i) := (reduces_iff ..).mpr ⟨hv i,rfl⟩
  let B := (primesTo m).filter fun l => ¬ ok P l p
  have hbsub : B ⊆ n.primeFactors := by
    intro l hl
    obtain ⟨hl,hno⟩ := mem_filter.mp hl
    have pl := (mem_filter.mp hl).2
    exact Nat.mem_primeFactors.mpr ⟨pl,(obstructed Q pl).mp (fun h => hno ⟨hpr,h⟩),hn.ne'⟩
  have hg : pass P m p ↔ B = ∅ := by
    rw [← clear]
    simp [event,h0,B,filter_eq_empty_iff]
  have sum_eq : (∑ A ∈ limited m Z, (-1:ℝ)^A.card * (if event P A ∅ p then 1 else 0)) =
      ∑ A ∈ B.powerset with (modN A:ℝ) ≤ Z, (-1:ℝ)^A.card := by
    simp only [mul_ite,mul_one,mul_zero,← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext A
    simp only [limited,mem_filter,mem_powerset,event,h0,true_and,notMem_empty,
      IsEmpty.forall_iff,implies_true,and_true,B,Finset.subset_iff]
    grind
  rw [sum_eq]
  by_cases hsmall : (n:ℝ) ≤ Z
  · rw [filter_true_of_mem (fun A hA =>
      (Nat.cast_le.mpr (Nat.le_of_dvd hn
        (factors_dvd ((mem_powerset.mp hA).trans hbsub)))).trans hsmall)]
    have exactB : (∑ A ∈ B.powerset, (-1:ℝ)^A.card) = if B = ∅ then 1 else 0 := by
      exact_mod_cast Finset.sum_powerset_neg_one_pow_card (x := B)
    rw [exactB]
    by_cases h : B = ∅ <;> simp only [hg,h,ite_true,ite_false,sub_self,abs_zero] <;> exact hnn
  have hex : exceptional P Z p := ⟨hpr,hd,Q,hq,lt_of_not_ge hsmall⟩
  rw [ite_eq_left hex, mul_one,add_mul,one_mul]
  have hnx : (n : ℝ) ≤ 3*X := by
    have hnle : n ≤ 3*p :=
      (Nat.le_mul_of_pos_right n (show 0 < Nat.card (comb Q).range from Nat.card_pos)).trans
        ((comb Q).range.index_mul_card.le.trans (Tail.points_card W p))
    refine (Nat.cast_le.mpr hnle).trans ?_
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hp).1).2).trans
      (Nat.floor_le hx0.le)) (by norm_num)
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · split <;> simp [Real.one_le_rpow hx he.le, Real.rpow_nonneg hx0.le e]
  refine (abs_sum_le_sum_abs ..).trans ?_
  simp only [abs_pow, abs_neg, abs_one, one_pow, sum_const, nsmul_eq_mul, mul_one]
  have hle := (card_filter_le B.powerset (fun A => (modN A:ℝ) ≤ Z)).trans
    (card_le_card (powerset_mono.mpr hbsub))
  refine ((Nat.cast_le.mpr hle).trans (hb n hn)).trans ?_
  rw [mul_assoc C, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hx0.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hnx he.le) hC.le

end Cutoff
end
