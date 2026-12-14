import Conjectures.Goldbach.Ogp14Artin.Part2Height
import Conjectures.Goldbach.Ogp14Artin.Part3Sieve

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

lemma trunc_factors {n : ℕ} (hn : 0 < n) (Z : ℝ) :
    ((truncSet Z).filter fun A => modN A ∣ n) =
      n.primeFactors.powerset.filter fun A => (modN A:ℝ) ≤ Z := by
  ext A
  simp only [truncSet,mem_filter,mem_powerset]
  constructor
  · rintro ⟨⟨hA,hz⟩,hd⟩
    exact ⟨fun l hl => Nat.mem_primeFactors.mpr
      ⟨(mem_filter.mp (hA hl)).2,(dvd_prod_of_mem id hl).trans hd, hn.ne'⟩,hz⟩
  · rintro ⟨hA,hz⟩
    refine ⟨⟨?_,hz⟩,factors_dvd hA⟩
    intro l hl
    have hlp := Nat.prime_of_mem_primeFactors (hA hl)
    have hpos : 0 < modN A :=
      prod_pos fun i hi => (Nat.prime_of_mem_primeFactors (hA hi)).pos
    have hle := Nat.le_of_dvd hpos (show l ∣ modN A from dvd_prod_of_mem id hl)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hlp.two_le, hle.trans (Nat.le_floor hz)⟩, hlp⟩

lemma trunc_exact {n : ℕ} (hn : 0 < n) {Z : ℝ} (hz : (n:ℝ) ≤ Z) :
    (∑ A ∈ ((truncSet Z).filter fun A => modN A ∣ n), (-1:ℝ)^A.card) =
      if n = 1 then 1 else 0 := by
  rw [trunc_factors hn, filter_true_of_mem (fun A hA =>
    (Nat.cast_le.mpr (Nat.le_of_dvd hn (factors_dvd (mem_powerset.mp hA)))).trans hz)]
  have h := Finset.sum_powerset_neg_one_pow_card (x := n.primeFactors)
  simp only [Nat.primeFactors_eq_empty, or_iff_right hn.ne'] at h
  exact_mod_cast h

lemma trunc_bound {n : ℕ} (hn : 0 < n) (Z : ℝ) :
    |∑ A ∈ ((truncSet Z).filter fun A => modN A ∣ n), (-1:ℝ)^A.card| ≤
      n.primeFactors.powerset.card := by
  rw [trunc_factors hn]
  refine (abs_sum_le_sum_abs ..).trans ?_
  simp only [abs_pow, abs_neg, abs_one, one_pow, sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_le.mpr (card_filter_le ..)

-- At each good reduction the obstruction set consists of precisely the
-- prime divisors of the index. Truncation is exact for small index.
set_option maxHeartbeats 800000 in
theorem point_trunc {W : WeierstrassCurve ℤ} {r : ℕ} (P : Fin r → (Curve W).Point)
    (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ p ∈ primesTo ⌊X⌋₊,
      |(if gen P p then (1:ℝ) else 0) -
        ∑ A ∈ truncSet Z, (-1:ℝ)^A.card * (if event P A ∅ p then 1 else 0)| ≤
      C * X^e * (if exceptional P Z p then 1 else 0) := by
  obtain ⟨C,hC,hb⟩ := choices_bound e he
  refine ⟨C*3^e,by positivity,fun X Z hx hz p hp => ?_⟩
  have hx0 : 0 < X := zero_lt_one.trans_le hx
  have hpr : p.Prime := (mem_filter.mp hp).2
  let : Fact p.Prime := ⟨hpr⟩
  let := ptFinite W p
  have hnn : 0 ≤ C * 3^e * X^e * (if exceptional P Z p then 1 else 0) := by
    split <;> positivity
  by_cases h0 : pass P 0 p
  case neg =>
    have hng : ¬ gen P p := mt (gen_pass P) h0
    have hne (A : F) : ¬ event P A ∅ p := fun h => h0 h.1
    simpa only [ite_eq_right hng,ite_eq_right (hne _),mul_zero,sum_const_zero,
      sub_zero,abs_zero] using hnn
  let Q := fun i => canonical p (P i)
  let n := (comb Q).range.index
  have hn : 0 < n := by unfold n; rw [AddSubgroup.index_eq_card]; exact Nat.card_pos
  obtain ⟨hd,hv,_⟩ := (pass_iff P 0 p).mp h0
  have hq (i) : reduces (P i) (Q i) := (reduces_iff ..).mpr ⟨hv i,rfl⟩
  have hg : gen P p ↔ n = 1 := by
    rw [show n = (comb Q).range.index from rfl,AddSubgroup.index_eq_one,
      AddSubgroup.eq_top_iff']
    constructor
    · rintro ⟨_,_,R,hR,hg⟩
      have heq : R = Q := funext fun i => ((reduces_iff ..).mp (hR i)).2
      subst R
      exact hg
    · exact fun h => ⟨hpr,hd,Q,hq,h⟩
  have sum_eq : (∑ A ∈ truncSet Z, (-1:ℝ)^A.card * (if event P A ∅ p then 1 else 0)) =
      ∑ A ∈ ((truncSet Z).filter fun A => modN A ∣ n), (-1:ℝ)^A.card := by
    rw [sum_filter]
    refine sum_congr rfl fun A hA => ?_
    have pa : primes A := fun l hl =>
      (mem_filter.mp (mem_powerset.mp (mem_filter.mp hA).1 hl)).2
    have iffA : event P A ∅ p ↔ modN A ∣ n :=
      (event_iff_index P pa p).trans (and_iff_right h0)
    simp only [iffA, mul_ite, mul_one, mul_zero]
  rw [sum_eq]
  by_cases hsmall : (n:ℝ) ≤ Z
  · simp only [trunc_exact hn hsmall,hg,sub_self,abs_zero]
    exact hnn
  have hlarge := lt_of_not_ge hsmall
  have hn1 : n ≠ 1 := fun h => hsmall (by rw [h,Nat.cast_one]; exact hz)
  have hex : exceptional P Z p := ⟨hpr,hd,Q,hq,hlarge⟩
  rw [ite_eq_right (mt hg.mp hn1), zero_sub, abs_neg, ite_eq_left hex, mul_one]
  have hnx : (n : ℝ) ≤ 3*X := by
    have hnle : n ≤ 3*p :=
      (Nat.le_mul_of_pos_right n (show 0 < Nat.card (comb Q).range from Nat.card_pos)).trans
        ((comb Q).range.index_mul_card.le.trans (Tail.points_card W p))
    refine (Nat.cast_le.mpr hnle).trans ?_
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hp).1).2).trans
      (Nat.floor_le hx0.le)) (by norm_num)
  refine ((trunc_bound hn Z).trans (hb n hn)).trans ?_
  rw [mul_assoc C, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hx0.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hnx he.le) hC.le

end Cutoff
end
