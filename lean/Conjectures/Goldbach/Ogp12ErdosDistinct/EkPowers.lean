import Conjectures.Goldbach.Ogp12ErdosDistinct.EkTransfer

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_aux
open Real Finset
noncomputable section

def squares (X : ℕ) := Icc (2 ^ depth (slow X)) ⌊(cutoff X (slow X)) ^ depth (slow X)⌋₊
def repeated (X n : ℕ) := ∑ d ∈ squares X, if d^2 ∣ n then (1:ℝ) else 0

variable {X c : ℕ} {h : ℤ} {D : ℝ}

lemma square_main : ∃ B : ℝ, 0 ≤ B ∧ ∀ (h : ℤ) (X c : ℕ), Regime X h →
    (∑ d ∈ squares X, law c (d^2)) ≤ B / level X := by
  obtain ⟨C,hc,hlaw⟩ := law_bound
  let F := fun d : ℕ => 1 / (d:ℝ)^(5/4:ℝ)
  have hn (d : ℕ) : 0 ≤ F d := by unfold F; positivity
  have hi : Summable F := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  refine ⟨C * ∑' d, F d, mul_nonneg hc.le (tsum_nonneg hn),fun h X c hr => ?_⟩
  have hv := zero_lt_one.trans_le hr.large
  rw [mul_div_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hi.sum_le_tsum (squares X) (fun d _ => hn d))
    (div_pos hc hv).le)
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hd' := (mem_Icc.mp hd).1
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd'
  have hdR : (0:ℝ) < d := by positivity
  have ht : exp (32*slow X) ≤ (d:ℝ) := (depth_pow hr.one).1.trans (by exact_mod_cast hd')
  have ht' : level X ≤ (d:ℝ)^(1/4:ℝ) := by
    rw [Real.le_rpow_iff_log_le hv hdR]
    have hh := (Real.le_log_iff_exp_le hdR).mpr ht
    change slow X ≤ _; linarith [hr.one]
  refine (hlaw c _ (pow_pos hd0 2)).trans ?_
  unfold F
  rw [Nat.cast_pow,← Real.rpow_natCast_mul hdR.le,show (↑(2:ℕ):ℝ)*(3/4) = 1/4+5/4 by norm_num,
    Real.rpow_add hdR, div_mul_eq_div_div, mul_one_div]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hc.le hv ht') (by positivity)

lemma square_mass (hr : Regime X h) (he : errorSum h X D c ≤ exp (-200*level X)) {B : ℝ}
    (hb : (∑ d ∈ squares X, law c (d^2)) ≤ B / level X) :
    mass h X D (repeated X) ≤ (B+1)/level X := by
  have hm (d : ℕ) (hd : d ∈ squares X) : d^2 ∈ mods X := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hd
    exact mod_pow hr hr.one (lt_of_lt_of_le (by positivity) hl)
      ((Nat.le_floor_iff (by unfold cutoff; positivity)).mp hu)
  have hi : Set.InjOn (fun d : ℕ => d^2) (squares X : Set ℕ) := by
    intro a _ b _ hab
    simpa only [pow_two,Nat.mul_self_inj] using hab
  have hs := (inj_cost h X c D (fun d => d^2) hm hi).trans (risk hr he)
  have ht : mass h X D (repeated X) = ∑ d ∈ squares X, observed h X D (d^2) := by
    simp only [← mass_dvd,mass,repeated,mul_sum]; rw [sum_comm]
  rw [ht,add_div,← sub_le_iff_le_add']
  refine le_trans (sub_le_sub_left hb _) ?_
  rw [← sum_sub_distrib]
  exact (sum_le_sum fun _ _ => le_abs_self _).trans hs

lemma extract_square {R : Finset ℕ} {y : ℝ} (hy : 1 ≤ y) (hp : ∀ p ∈ R, 2 ≤ p ∧ (p:ℝ) ≤ y)
    (v : ℕ → ℕ) (k : ℕ) (hk : R.card + 2*k ≤ ∑ p ∈ R, v p) :
    ∃ d : ℕ, 2^k ≤ d ∧ (d:ℝ) ≤ y^k ∧ d^2 ∣ ∏ p ∈ R, p^v p := by
  induction R using Finset.induction_on generalizing k with
  | empty =>
    simp only [card_empty,sum_empty] at hk
    have : k = 0 := by omega
    exact ⟨1,by simp [this],by simp [this],by simp⟩
  | @insert p R hn ih =>
    obtain ⟨hl,hu⟩ := hp p (mem_insert_self ..)
    rw [card_insert_of_notMem hn,sum_insert hn] at hk
    rw [prod_insert hn]
    by_cases hv : 2*k ≤ v p
    · refine ⟨p^k,Nat.pow_le_pow_left hl k,by rw [Nat.cast_pow];gcongr,?_⟩
      rw [← pow_mul,mul_comm]
      exact dvd_mul_of_dvd_left (pow_dvd_pow p hv) _
    · let j := v p / 2
      have he : j + (k-j) = k := by unfold j; omega
      obtain ⟨d,hd,hd',hdiv⟩ := ih (fun q hq => hp q (mem_insert_of_mem hq)) (k-j)
        (by unfold j; omega)
      refine ⟨p^j*d,?_,?_,?_⟩
      · calc
          2^k = 2^j*2^(k-j) := by rw [← pow_add,he]
          _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hl _) hd
      · rw [Nat.cast_mul,Nat.cast_pow]
        refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hu j) hd' (by positivity)
          (pow_nonneg (zero_le_one.trans hy) _)).trans_eq ?_
        rw [← pow_add,he]
      · rw [mul_pow,← pow_mul]
        exact mul_dvd_mul (pow_dvd_pow p (by unfold j; omega)) hdiv

lemma large_powers {m : ℕ} (hm : 0 < m) (hr : Regime X h) (hmx : (m:ℝ) ≤ (X:ℝ)^2) :
    let y := cutoff X (slow X)
    let T := m.primeFactors.filter fun p : ℕ => ¬ (p:ℝ) ≤ y
    ((∑ p ∈ T, m.factorization p : ℕ) : ℝ) ≤ 4000 * slow X := by
  intro y T
  have hx := hr.big
  have hu : 0 < 2000 * slow X := by linarith [hr.one]
  have hy : 0 < y := by unfold y cutoff; positivity
  have hdiv : (∏ p ∈ T, p ^ m.factorization p) ∣ m := by
    exact (prod_dvd_prod_of_subset T m.primeFactors (fun p => p^m.factorization p)
      (filter_subset ..)).trans (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hm.ne').symm)
  have he : y ^ (∑ p ∈ T, m.factorization p) ≤ (X : ℝ)^2 := by
    refine le_trans ?_ ((Nat.cast_le.mpr (Nat.le_of_dvd hm hdiv)).trans hmx)
    rw [← prod_pow_eq_pow_sum,Nat.cast_prod]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ hy.le (le_of_not_ge (mem_filter.mp hp).2) _
  unfold y cutoff at he
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),← Real.rpow_natCast (X:ℝ) 2,
    Real.rpow_le_rpow_left_iff hx,div_mul_eq_mul_div,one_mul,div_le_iff₀ hu] at he
  push_cast at he ⊢; linarith

def score (P : Finset ℕ) (m : ℕ) := (present P m).card
def margin (h : ℤ) (X : ℕ) := (base h : ℝ) + 4200*slow X

lemma count_split (X : ℕ) (h : ℤ) (m : ℕ) :
    (m.primeFactors.filter fun p : ℕ => (p:ℝ) ≤ cutoff X (slow X)).card ≤
      base h + score (mainPrimes h X) m + score (midPrimes h X) m := by
  let R := m.primeFactors.filter fun p : ℕ => (p:ℝ) ≤ cutoff X (slow X)
  have hh : R ⊆ (Icc 1 (base h) ∪ present (mainPrimes h X) m) ∪ present (midPrimes h X) m := by
    intro p hp
    obtain ⟨hp,hu⟩ := mem_filter.mp hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    by_cases hl : p ≤ base h
    · exact mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨hp.pos,hl⟩))
    by_cases ha : p ∈ mainPrimes h X
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ha,hd⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨(mem_band (by unfold cutoff; positivity)).mpr ⟨hp,lt_of_not_ge hl,hu⟩,ha⟩,hd⟩)
  refine (card_le_card hh).trans ((card_union_le ..).trans ?_)
  have hs := card_union_le (Icc 1 (base h)) (present (mainPrimes h X) m)
  simpa [Nat.card_Icc,score] using Nat.add_le_add_right hs (score (midPrimes h X) m)

lemma score_bounds (hr : Regime X h) {m : ℕ} (hm : 0 < m) (hmx : (m:ℝ) ≤ (X:ℝ)^2)
    (hf : score (midPrimes h X) m < depth (slow X))
    (hd : ∀ d ∈ squares X, ¬ d^2 ∣ m) :
    (m.primeFactorsList.length:ℝ) ≤ score (mainPrimes h X) m + margin h X := by
  let y := cutoff X (slow X)
  let R := m.primeFactors.filter fun p : ℕ => (p:ℝ) ≤ y
  let T := m.primeFactors.filter fun p : ℕ => ¬ (p:ℝ) ≤ y
  let k := depth (slow X)
  have hr' : (∑ p ∈ R, m.factorization p) ≤ R.card + 2*k := by
    by_contra! he
    have hu : 0 < slow X := zero_lt_one.trans_le hr.one
    have hy : 1 ≤ y := Real.one_le_rpow hr.big.le (by positivity)
    have hp (p : ℕ) (hpr : p ∈ R) : 2 ≤ p ∧ (p:ℝ) ≤ y :=
      ⟨(Nat.prime_of_mem_primeFactors (mem_filter.mp hpr).1).two_le,(mem_filter.mp hpr).2⟩
    obtain ⟨d,hl,hb,hdiv⟩ := extract_square hy hp m.factorization k he.le
    apply hd d (mem_Icc.mpr ⟨hl,Nat.le_floor hb⟩)
    exact hdiv.trans ((prod_dvd_prod_of_subset R m.primeFactors (fun p => p^m.factorization p)
      (filter_subset ..)).trans (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hm.ne').symm))
  have hsplit : m.primeFactorsList.length = (∑ p ∈ R, m.factorization p) + ∑ p ∈ T, m.factorization p := by
    rw [← ArithmeticFunction.cardFactors_apply,ArithmeticFunction.cardFactors_eq_sum_factorization,
      Finsupp.sum,Nat.support_factorization]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hh : m.primeFactorsList.length ≤ base h + score (mainPrimes h X) m + k + 2*k +
      ∑ p ∈ T, m.factorization p := by
    have ha : R.card ≤ base h + score (mainPrimes h X) m + score (midPrimes h X) m := count_split X h m
    change score (midPrimes h X) m < k at hf
    omega
  have hhl := (Nat.cast_le (α := ℝ)).mpr hh
  have hL : ((∑ p ∈ T, m.factorization p : ℕ) : ℝ) ≤ 4000 * slow X := large_powers hm hr hmx
  have hk : (k:ℝ) ≤ 65*slow X := depth_le hr.one
  push_cast at hhl hL
  unfold margin; linarith [hr.one]

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_aux
