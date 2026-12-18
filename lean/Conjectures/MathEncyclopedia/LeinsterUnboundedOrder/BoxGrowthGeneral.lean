import Mathlib

namespace LeinsterSplice

noncomputable def primeSquareFactor (p : ℝ) : ℝ := 1 + p⁻¹ + (p^2)⁻¹

noncomputable def gapAfterPrime (x p : ℝ) : ℝ :=
  (x⁻¹ - p⁻¹ - (p^2)⁻¹) / primeSquareFactor p

theorem factor_ge_one {p : ℝ} (hp : 0 < p) : 1 ≤ primeSquareFactor p := by
  unfold primeSquareFactor
  have h1 : 0 ≤ p⁻¹ := by positivity
  have h2 : 0 ≤ (p^2)⁻¹ := by positivity
  linarith

theorem greedy_gap_step {x p w : ℝ} (hx : 0 < x) (hpx : x+1 < p)
    (hwp : p ≤ x+w) :
    0 < gapAfterPrime x p ∧ gapAfterPrime x p ≤ w/x^2 := by
  have hp : 0 < p := by linarith
  have hxp : x ≤ p := by linarith
  have hp2 : 0 < p^2 := by positivity
  have hx2 : 0 < x^2 := by positivity
  have h1 : 1 ≤ primeSquareFactor p := factor_ge_one hp
  have hfac : 0 < primeSquareFactor p := by linarith
  have hnum : 0 < x⁻¹-p⁻¹-(p^2)⁻¹ := by
    have hdiff : x⁻¹ - p⁻¹ - (p^2)⁻¹ = (p*(p-x)-x)/(p^2*x) := by
      field_simp
    rw [hdiff]
    apply div_pos _ (by positivity)
    have hprod := mul_lt_mul_of_pos_left (show 1 < p-x by linarith) hp
    linarith
  have hw : 0 ≤ w := by linarith
  have hupper : x⁻¹-p⁻¹-(p^2)⁻¹ ≤ w/x^2 := by
    have hdiff : x⁻¹-p⁻¹ = (p-x)/(p*x) := by field_simp
    calc
      x⁻¹-p⁻¹-(p^2)⁻¹ ≤ x⁻¹-p⁻¹ := sub_le_self _ (by positivity)
      _ = (p-x)/(p*x) := hdiff
      _ ≤ w/(p*x) := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ w/x^2 := div_le_div_of_nonneg_left hw hx2 (by nlinarith [mul_le_mul_of_nonneg_right hxp hx.le])
  refine ⟨div_pos hnum hfac,?_⟩
  calc
    gapAfterPrime x p ≤ x⁻¹-p⁻¹-(p^2)⁻¹ := div_le_self hnum.le h1
    _ ≤ w/x^2 := hupper

theorem greedy_gap_identity {R S x p : ℝ} (hp : 0 < p) (hS : 0 < S)
    (hx : R/S-1 = x⁻¹) :
    R/(S*primeSquareFactor p)-1 = gapAfterPrime x p := by
  have hfac : 0 < primeSquareFactor p := lt_of_lt_of_le zero_lt_one (factor_ge_one hp)
  have hr : R = S*(1+x⁻¹) := by
    have h := (div_eq_iff hS.ne').mp (show R/S = x⁻¹+1 by linarith)
    linarith [h]
  rw [hr]
  unfold gapAfterPrime
  rw [mul_div_mul_left _ _ hS.ne']
  apply (eq_div_iff hfac.ne').2
  calc
    ((1+x⁻¹)/primeSquareFactor p-1)*primeSquareFactor p =
      1+x⁻¹-primeSquareFactor p := by rw [sub_mul, div_mul_cancel₀ _ hfac.ne', one_mul]
    _ = x⁻¹-p⁻¹-(p^2)⁻¹ := by unfold primeSquareFactor; ring


end LeinsterSplice
namespace LeinsterSplice

open BigOperators

noncomputable def squareFactors (S : Finset ℕ) : ℝ :=
  ∏ p ∈ S, primeSquareFactor (p : ℝ)

noncomputable def squareBase (S : Finset ℕ) : ℝ := ∏ p ∈ S, (p : ℝ)

 
def GreedyPrimeInput (x₀ : ℝ) (K : ℕ) : Prop :=
  ∀ x : ℝ, x₀ ≤ x → ∃ p : ℕ, p.Prime ∧ x+1 < (p:ℝ) ∧ (p:ℝ) ≤ 2*x ∧
    2*x < (gapAfterPrime x p)⁻¹ ∧
    x^K * p ≤ ((gapAfterPrime x p)⁻¹)^K

theorem squareFactors_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    0 < squareFactors S := by
  unfold squareFactors
  apply Finset.prod_pos
  intro p hp
  have hpp : 0 < (p:ℝ) := by exact_mod_cast (hS p hp).pos
  exact zero_lt_one.trans_le (factor_ge_one hpp)


 
theorem greedy_cross_threshold {R B x₀ C : ℝ} {K : ℕ} (hx₀ : 2 ≤ x₀)
    (hC : 0 ≤ C) (hI : GreedyPrimeInput x₀ K) :
    ∀ (n : ℕ) (S : Finset ℕ) (x : ℝ), x₀ ≤ x → x < B → B ≤ x+n →
      (∀ p ∈ S, p.Prime ∧ Odd p ∧ (p:ℝ) < x) →
      R / squareFactors S - 1 = x⁻¹ → squareBase S ≤ C*x^K →
      ∃ U : Finset ℕ, S ⊆ U ∧ (∀ p ∈ U, p.Prime ∧ Odd p) ∧
        (∀ p ∈ U, (p:ℝ) ≤ 2*B) ∧ squareBase U ≤ 2*C*B^(K+1) ∧
        0 < R-squareFactors U ∧ R-squareFactors U ≤ R/B := by
  classical
  intro n
  induction n with
  | zero => intro S x hx hxB hB; simp at hB; linarith
  | succ n ih =>
    intro S x hx hxB hB hS hR hprod
    have hxpos : 0 < x := by linarith
    obtain ⟨p,hp,hpx,hp2,hgrow,hquant⟩ := hI x hx
    have hpR : 0 < (p:ℝ) := by linarith
    have hBpos : 0 < B := hxpos.trans hxB
    have hodd : Odd p := hp.odd_of_ne_two (by intro e; simp [e] at hpx; linarith)
    have hpS : p ∉ S := fun h => not_lt_of_ge (by linarith) (hS p h).2.2
    let U := insert p S
    let y := (gapAfterPrime x p)⁻¹
    have hypos : 0 < y := by change 2*x < y at hgrow; linarith
    have hUy : ∀ q ∈ U, q.Prime ∧ Odd q ∧ (q:ℝ)<y := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact ⟨hp,hodd,hp2.trans_lt hgrow⟩
      · obtain ⟨hqP,hqO,hqx⟩ := hS q hq
        exact ⟨hqP,hqO,hqx.trans_le (show x ≤ y by linarith)⟩
    have hUeq : squareFactors U = squareFactors S * primeSquareFactor p := by
      simp [U,squareFactors,Finset.prod_insert hpS,mul_comm]
    have hUprod : squareBase U = squareBase S * p := by
      simp [U,squareBase,Finset.prod_insert hpS,mul_comm]
    have hUR : R/squareFactors U-1 = y⁻¹ := by
      rw [hUeq, greedy_gap_identity hpR (squareFactors_pos fun q hq => (hS q hq).1) hR]
      simp [y]
    have hUcount : squareBase U ≤ C*y^K := by
      rw [hUprod]
      calc
        squareBase S * p ≤ (C*x^K)*p := mul_le_mul_of_nonneg_right hprod hpR.le
        _ = C*(x^K*p) := by ring
        _ ≤ C*y^K := mul_le_mul_of_nonneg_left hquant hC
    have hSU : S ⊆ U := Finset.subset_insert _ _
    by_cases hBy : B ≤ y
    · refine ⟨U,hSU,fun q hq => ⟨(hUy q hq).1,(hUy q hq).2.1⟩,?_,?_,?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · linarith
        · have := (hS q hq).2.2
          linarith
      · rw [hUprod,pow_succ]
        have h1 : C*x^K ≤ C*B^K := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxpos.le hxB.le _) hC
        have h2 := mul_le_mul (hprod.trans h1) (show (p:ℝ) ≤ 2*B by linarith) hpR.le
          (mul_nonneg hC (pow_nonneg hBpos.le _))
        linarith [show C*B^K*(2*B) = 2*C*(B^K*B) by ring, h2]
      · have hfu : 0 < squareFactors U := squareFactors_pos fun q hq => (hUy q hq).1
        have hdiff : R-squareFactors U = squareFactors U / y := by
          have h := (div_eq_iff hfu.ne').mp (show R/squareFactors U = 1+y⁻¹ by linarith)
          rw [add_mul,one_mul,inv_mul_eq_div] at h
          linarith
        have hdpos : 0 < R-squareFactors U := by rw [hdiff]; positivity
        refine ⟨hdpos,?_⟩
        rw [hdiff]
        exact div_le_div₀ (by linarith) (by linarith) hBpos hBy
    · have hyB : y < B := lt_of_not_ge hBy
      have hy0 : x₀ ≤ y := by linarith
      have hyB' : B ≤ y + (n:ℝ) := by push_cast at hB; linarith
      obtain ⟨V,hUV,hV,hpr,hVB,herr,herr'⟩ := ih U y hy0 hyB hyB' hUy hUR hUcount
      exact ⟨V,hSU.trans hUV,hV,hpr,hVB,herr,herr'⟩


end LeinsterSplice
namespace LeinsterSplice

open Filter

 
theorem greedy_input_of_short_interval {θ X : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (hp : ∀ x : ℝ, X ≤ x → ∃ p : ℕ, p.Prime ∧
      x + x^θ < (p:ℝ) ∧ (p:ℝ) ≤ x+3*x^θ) :
    ∃ x₀ : ℝ, 2 ≤ x₀ ∧ ∃ K : ℕ, GreedyPrimeInput x₀ K := by
  let β : ℝ := (1-θ)/2
  have hβ : 0 < β := by dsimp [β]; linarith
  obtain ⟨K,hK⟩ := exists_nat_gt (2/β)
  have hK' : 2 ≤ β*(K:ℝ) := by
    have hh := (div_lt_iff₀ hβ).1 hK
    linarith [show β*(K:ℝ) = (K:ℝ)*β by ring]
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop hβ).eventually (eventually_gt_atTop (3:ℝ)))
  refine ⟨max 2 (max X T), le_max_left _ _, K, ?_⟩
  intro x hx0
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx0
  have hx1 : 1 ≤ x := by linarith
  have hx : 0 < x := by linarith
  have hxβ : 3 < x^β := hT x (((le_max_right X T).trans (le_max_right 2 _)).trans hx0)
  have hθpow : 1 ≤ x^θ := Real.one_le_rpow hx1 hθ.le
  have h1β : (1:ℝ) = θ+β+β := by dsimp [β]; ring
  have hXp : x = x^θ * x^β * x^β := by
    conv_lhs => rw [← Real.rpow_one x, h1β, Real.rpow_add hx, Real.rpow_add hx]
  have hprod : 3*x^θ ≤ x := by
    have hb1 : 1 ≤ x^β := by linarith
    have hle : 3 ≤ x^β * x^β := by nlinarith
    calc
      3*x^θ = x^θ*3 := mul_comm _ _
      _ ≤ x^θ*(x^β*x^β) := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hx.le _)
      _ = x := by rw [← mul_assoc]; exact hXp.symm
  obtain ⟨p,hp',hl,hu⟩ := hp x (((le_max_left X T).trans (le_max_right 2 _)).trans hx0)
  have hpx : x+1 < (p:ℝ) := by linarith
  have hp2 : (p:ℝ) ≤ 2*x := by linarith
  obtain ⟨hgap,hupper⟩ := greedy_gap_step hx hpx hu
  have h_ypow : x^(1+β) ≤ (gapAfterPrime x p)⁻¹ := by
    have hw : 0 < 3*x^θ := by positivity
    have hr := inv_anti₀ hgap hupper
    rw [inv_div] at hr
    apply le_trans _ hr
    apply (le_div_iff₀ hw).2
    have hpow : x^(1+β)*x^θ*x^β = x^2 := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_natCast]
      congr 1
      dsimp [β]
      push_cast
      ring
    rw [← hpow, show x^(1+β)*(3*x^θ) = x^(1+β)*x^θ*3 by ring]
    exact mul_le_mul_of_nonneg_left hxβ.le (by positivity)
  have hy2 : 2*x < (gapAfterPrime x p)⁻¹ := by
    apply lt_of_lt_of_le _ h_ypow
    rw [Real.rpow_add hx,Real.rpow_one,mul_comm 2]
    exact mul_lt_mul_of_pos_left (by linarith) hx
  refine ⟨p,hp',hpx,hp2,hy2,?_⟩
  have hmul : (p:ℝ) ≤ x^2 := by nlinarith
  calc
    x^K*p ≤ x^K*x^2 := mul_le_mul_of_nonneg_left hmul (by positivity)
    _ ≤ x^K * x^(β*(K:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by exact_mod_cast hK')
    _ = (x^(1+β))^K := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      congr 1
      ring
    _ ≤ ((gapAfterPrime x p)⁻¹)^K := pow_le_pow_left₀ (by positivity) h_ypow _


end LeinsterSplice
namespace LeinsterSplice

open ArithmeticFunction
open scoped ArithmeticFunction BigOperators

def baseNat (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

theorem baseNat_cast (S : Finset ℕ) : (baseNat S : ℝ) = squareBase S := by
  simp only [baseNat,squareBase,Nat.cast_prod]

theorem sigma_prime_square {p : ℕ} (hp : p.Prime) : sigma 1 (p^2) = p^2+p+1 := by
  rw [sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ,add_comm,add_left_comm,add_assoc]

theorem sigma_prime_first {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  conv_lhs => rw [← pow_one p, sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ,add_comm]

theorem coprime_baseNat {S : Finset ℕ} {q : ℕ} (hq : q.Prime) (h : q ∉ S)
    (hS : ∀ p ∈ S, p.Prime) : q.Coprime (baseNat S) := by
  apply Nat.Coprime.prod_right
  intro p hp
  exact (Nat.coprime_primes hq (hS p hp)).2 (fun e => h (e ▸ hp))

theorem baseNat_odd {S : Finset ℕ} (hS : ∀ p ∈ S, Odd p) : Odd (baseNat S) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [baseNat]
  | insert p S hp ih =>
    simp only [baseNat,Finset.prod_insert hp]
    exact (hS p (Finset.mem_insert_self ..)).mul (ih fun q hq => hS q (Finset.mem_insert_of_mem hq))

theorem sigma_baseNat_square {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    sigma 1 (baseNat S ^ 2) = ∏ p ∈ S, (p^2+p+1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [baseNat]
  | insert p S hp ih =>
    have hpp := hS p (Finset.mem_insert_self ..)
    have hsub : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hco : (p^2).Coprime (baseNat S ^ 2) := ((coprime_baseNat hpp hp hsub).pow_left 2).pow_right 2
    have hbase : baseNat (insert p S) = p*baseNat S := by simp [baseNat,hp]
    rw [hbase,mul_pow,isMultiplicative_sigma.map_mul_of_coprime hco,sigma_prime_square hpp,
      ih hsub,Finset.prod_insert hp]

theorem sigma_baseNat_square_odd {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ Odd p) :
    Odd (sigma 1 (baseNat S ^ 2)) := by
  classical
  rw [sigma_baseNat_square fun p hp => (hS p hp).1]
  have hterm : ∀ p ∈ S, Odd (p^2+p+1) := by
    intro p hp
    exact (((hS p hp).2.pow).add_odd (hS p hp).2).add_odd odd_one
  clear hS
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    rw [Finset.prod_insert hp]
    exact (hterm p (Finset.mem_insert_self ..)).mul (ih fun q hq => hterm q (Finset.mem_insert_of_mem hq))

theorem sigma_ratio_baseNat_square {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ((sigma 1 (baseNat S ^ 2) : ℕ) : ℝ) / (baseNat S : ℝ)^2 = squareFactors S := by
  classical
  have hterm : ∀ p ∈ S, ((p^2+p+1:ℕ):ℝ) / (p:ℝ)^2 = primeSquareFactor p := by
    intro p hp
    have hne : (p:ℝ) ≠ 0 := by exact_mod_cast (hS p hp).ne_zero
    push_cast
    unfold primeSquareFactor
    field_simp
  rw [sigma_baseNat_square hS]
  simp only [baseNat, squareFactors, Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl hterm

theorem sigma_baseNat_square_mul_prime {S : Finset ℕ} {q : ℕ} (hq : q.Prime) (h : q ∉ S)
    (hS : ∀ p ∈ S, p.Prime) :
    sigma 1 (baseNat S ^ 2*q) = sigma 1 (baseNat S ^ 2)*(q+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime ((coprime_baseNat hq h hS).pow_right 2).symm,
    sigma_prime_first hq]


end LeinsterSplice

namespace LeinsterSplice

open BigOperators

noncomputable def primeRecip (n : ℕ) : ℝ := if n.Prime then (1:ℝ)/n else 0

noncomputable def primeFactor (n : ℕ) : ℝ :=
  if n.Prime then 1+(1:ℝ)/n+1/(n:ℝ)^2 else 1

theorem primeRecip_nonneg (n : ℕ) : 0 ≤ primeRecip n := by unfold primeRecip; split <;> positivity

theorem factor_ge_recip (n : ℕ) : 1+primeRecip n ≤ primeFactor n := by
  unfold primeRecip primeFactor
  split
  · exact le_add_of_nonneg_right (by positivity)
  · simp

theorem sum_recip_le_prod_factor {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    1 + ∑ i ∈ s, primeRecip (a i) ≤ ∏ i ∈ s, primeFactor (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h1 := factor_ge_recip (a i)
    have h2 := primeRecip_nonneg (a i)
    have ht : 0 ≤ ∑ j ∈ t, primeRecip (a j) := Finset.sum_nonneg (fun j _ => primeRecip_nonneg _)
    have hu := mul_le_mul h1 ih (by linarith) (by linarith)
    have hm : 0 ≤ primeRecip (a i) * ∑ j ∈ t, primeRecip (a j) := mul_nonneg h2 ht
    nlinarith [hu,hm]

theorem initial_prime_product_crosses (m : ℕ) :
    ∃ k : ℕ, 2 < ∏ i ∈ Finset.range k, primeFactor (m+i) := by
  have hn : ¬ Summable primeRecip := by
    have heq : primeRecip = ({p : ℕ | p.Prime} : Set ℕ).indicator
        (fun n => (1:ℝ) / n) := by
      funext n
      by_cases h : n.Prime
      · rw [Set.indicator_of_mem h]
        simp [primeRecip, h]
      · rw [Set.indicator_of_notMem h]
        simp [primeRecip, h]
    rw [heq]
    exact not_summable_one_div_on_primes
  have hntail : ¬ Summable (fun i => primeRecip (m+i)) := by
    intro h
    apply hn
    apply (summable_nat_add_iff m).1
    simpa [Nat.add_comm] using h
  by_contra! h
  apply hntail
  apply summable_of_sum_range_le (c := 1) (fun _ => primeRecip_nonneg _)
  intro k
  have hk := sum_recip_le_prod_factor (Finset.range k) (fun i => m+i)
  linarith [h k]

theorem factor_odd_fraction {p : ℕ} (hp : 3 ≤ p) :
    ∃ a b : ℕ, Odd a ∧ Odd b ∧ primeFactor p = (a:ℝ)/b := by
  by_cases hprime : p.Prime
  · have ho : Odd p := hprime.odd_of_ne_two (by omega)
    have hob : Odd (p^2) := ho.pow
    refine ⟨p^2+p+1,p^2, (hob.add_odd ho).add_odd odd_one,hob,?_⟩
    simp only [primeFactor,hprime,if_true,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
    have hp0 : (p:ℝ) ≠ 0 := by positivity
    field_simp
  · exact ⟨1,1,odd_one,odd_one,by simp [primeFactor,hprime]⟩

theorem product_odd_fraction {ι : Type*} (s : Finset ι) (p : ι → ℕ)
    (h : ∀ i ∈ s, 3 ≤ p i) :
    ∃ a b : ℕ, Odd a ∧ Odd b ∧ (∏ i ∈ s, primeFactor (p i)) = (a:ℝ)/b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,1,odd_one,odd_one,by simp⟩
  | insert i s hi ih =>
    obtain ⟨a,b,ha,hb,hab⟩ := factor_odd_fraction (h i (Finset.mem_insert_self _ _))
    obtain ⟨c,d,hc,hd,hcd⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨a*c,b*d,ha.mul hc,hb.mul hd,?_⟩
    rw [Finset.prod_insert hi,hab,hcd,div_mul_div_comm]
    push_cast
    rfl

theorem product_ne_two {ι : Type*} (s : Finset ι) (p : ι → ℕ)
    (h : ∀ i ∈ s, 3 ≤ p i) : (∏ i ∈ s, primeFactor (p i)) ≠ 2 := by
  obtain ⟨a,b,ha,hb,hab⟩ := product_odd_fraction s p h
  intro he
  have hb' : b ≠ 0 := by rintro rfl; simpa using hb
  rw [hab,div_eq_iff (by exact_mod_cast hb')] at he
  have han : a = 2*b := by exact_mod_cast he
  have haeven : Even a := han.symm ▸ even_two.mul_right b
  exact (Nat.not_even_iff_odd.2 ha) haeven


end LeinsterSplice
namespace LeinsterSplice

open BigOperators

theorem initial_square_factors (m : ℕ) (hm : 3 ≤ m) :
    ∃ (S : Finset ℕ) (p : ℕ), p.Prime ∧ m ≤ p ∧
      (∀ q ∈ S, q.Prime ∧ Odd q ∧ q < p) ∧
      squareFactors S < 2 ∧ 2 < squareFactors S * primeSquareFactor p := by
  classical
  let P := fun k : ℕ => ∏ i ∈ Finset.range k, primeFactor (m+i)
  have hP : ∃ k, 2 < P k := initial_prime_product_crosses m
  let k := Nat.find hP
  have hk : 2 < P k := Nat.find_spec hP
  have hkn : k ≠ 0 := by intro h; rw [h] at hk; norm_num [P] at hk
  obtain ⟨j,hj⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  have hjk : j < k := by omega
  have hjle : P j ≤ 2 := le_of_not_gt (Nat.find_min hP hjk)
  have hjne : P j ≠ 2 := product_ne_two _ _ (fun i _ => by omega)
  have hjlt : P j < 2 := lt_of_le_of_ne hjle hjne
  have hstep : P k = P j * primeFactor (m+j) := by rw [hj]; exact Finset.prod_range_succ ..
  have hprime : (m+j).Prime := by
    by_contra h
    simp [primeFactor,h] at hstep
    linarith
  let S := (((Finset.range j).filter fun i => (m+i).Prime).image (m+·))
  have hS : ∀ q ∈ S, q.Prime ∧ Odd q ∧ q < m+j := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi
    exact ⟨hp,hp.odd_of_ne_two (by omega),by simpa using Finset.mem_range.mp hi⟩
  have hSeq : squareFactors S = P j := by
    unfold squareFactors P S
    rw [Finset.prod_image (fun i _ l _ h => Nat.add_left_cancel h)]
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i hi
    by_cases h : (m+i).Prime <;> simp [primeSquareFactor,primeFactor,h,one_div]
  refine ⟨S,m+j,hprime,by omega,hS,?_,?_⟩
  · rwa [hSeq]
  · rw [hSeq]
    rw [hstep] at hk
    simpa [primeFactor,primeSquareFactor,hprime,one_div] using hk

 
theorem initial_greedy_distance {S R : ℝ} {p : ℕ}
    (hS : 0 < S) (hbase : S < 2) (hp : 3 ≤ p)
    (hnext : 2 < S*primeSquareFactor p) (hlower : (S+2)/2 ≤ R) (hR : R < 2) :
    ∃ x : ℝ, R/S-1 = x⁻¹ ∧ (p:ℝ)-1 < x ∧ x ≤ (2*S)/(2-S) := by
  have hd : 0 < R-S := by linarith
  have hp3 : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  let x := S/(R-S)
  have hpos : 0 < x := div_pos hS hd
  refine ⟨x,?_,?_,?_⟩
  · dsimp [x]
    rw [inv_div,sub_div,div_self hS.ne']
  · apply (lt_div_iff₀ hd).2
    have hs : R-S < S*(primeSquareFactor p-1) := by nlinarith
    calc
      ((p:ℝ)-1)*(R-S) < ((p:ℝ)-1)*(S*(primeSquareFactor p-1)) := by
        exact mul_lt_mul_of_pos_left hs (by linarith)
      _ < S := by
        have he : ((p:ℝ)-1)*(S*(primeSquareFactor p-1)) = S*(1-((p:ℝ)^2)⁻¹) := by
          unfold primeSquareFactor
          field_simp
          ring
        rw [he]
        have hinv : 0 < ((p:ℝ)^2)⁻¹ := by positivity
        nlinarith [mul_pos hS hinv]
  · dsimp [x]
    have hhalf : 0 < (2-S)/2 := by linarith
    calc
      S/(R-S) ≤ S/((2-S)/2) := div_le_div_of_nonneg_left hS.le hhalf (by linarith)
      _ = (2*S)/(2-S) := by
        have hn : 2-S ≠ 0 := by linarith
        field_simp


end LeinsterSplice

namespace LeinsterSplice

theorem odd_residue {a b : ℤ} (ha : Odd a) (hb : Odd b)
    {L : ℕ} (hL : 1 ≤ L) :
    ∃ i : ℕ, i < 2^L ∧ Odd i ∧ (2^L : ℤ) ∣ a*i-b := by
  let Q : ℤ := 2^L
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hco : IsCoprime a (2 : ℤ) := by
    obtain ⟨c,hc⟩ := ha
    exact ⟨1,-c,by linarith⟩
  have hco' : IsCoprime a Q := hco.pow_right (n := L)
  obtain ⟨s,t,hst⟩ := hco'
  let j := (s*b) % Q
  have hj : 0 ≤ j := Int.emod_nonneg _ hQ.ne'
  have hjQ : j < Q := Int.emod_lt_of_pos _ hQ
  have he : j + Q*((s*b)/Q) = s*b := Int.emod_add_mul_ediv _ _
  have hd : Q ∣ a*j-b := by
    refine ⟨-b*t - a*((s*b)/Q),?_⟩
    linear_combination a*he + b*hst
  have hQ2 : 2 ∣ Q := by
    obtain ⟨l,hl⟩ : ∃ l, L = l+1 := ⟨L-1,by omega⟩
    exact ⟨2^l,by simp [Q,hl,pow_succ,mul_comm]⟩
  have ho : Odd j := by
    by_contra h
    have hje : Even j := Int.not_odd_iff_even.1 h
    have hmul : Even (a*j) := hje.mul_left _
    have hdiff : Even (a*j-b) := even_iff_two_dvd.2 (hQ2.trans hd)
    have hbe : Even b := by
      simpa using hmul.sub hdiff
    exact (Int.not_even_iff_odd.2 hb) hbe
  have hc : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj
  refine ⟨j.toNat, ?_, ?_, ?_⟩
  · exact_mod_cast (show (j.toNat : ℤ) < 2^L by rw [hc]; exact hjQ)
  · exact_mod_cast (show Odd (j.toNat : ℤ) by rwa [hc])
  · rwa [hc]


 
theorem splice_residue {d c s w : ℤ} (hd : Odd d) (hc : Odd c)
    (hw : Even w) (L : ℕ) (hL : 1 ≤ L) :
    ∃ i : ℕ, i < 2^L ∧ Odd i ∧ (2^L : ℤ) ∣ (w*s - d*c)*i - d*c := by
  apply odd_residue _ (hd.mul hc) hL
  exact (hw.mul_right s).sub_odd (hd.mul hc)


end LeinsterSplice

namespace LeinsterSplice

theorem lift_splice_congruence {a b : ℤ} {i q L : ℕ}
    (hq : q % (2^L) = i)
    (h : (2^L : ℤ) ∣ a*i-b) :
    (2^L : ℤ) ∣ a*q-b := by
  have he : (q : ℤ) = i + 2^L * (q / 2^L : ℕ) := by
    exact_mod_cast (show q = i + 2^L * (q / 2^L) by
      simpa only [hq] using (Nat.mod_add_div q (2^L)).symm)
  obtain ⟨v,hv⟩ := h
  refine ⟨v+a*(q/2^L : ℕ),?_⟩
  linear_combination a*he + hv

 
theorem half_sum_congruence {d c s q w : ℤ} {r : ℕ} (hq : Odd q)
    (h : (2^(r+1) : ℤ) ∣ (2*w*s-d*c)*q-d*c) :
    ∃ a : ℤ, c*(q+1)=2*a ∧ (2^r : ℤ) ∣ s*q*w-a*d := by
  obtain ⟨x,hx⟩ := hq
  let a := c*(x+1)
  have ha : c*(q+1)=2*a := by dsimp [a]; rw [hx]; ring
  obtain ⟨t,ht⟩ := h
  refine ⟨a,ha,t,?_⟩
  rw [pow_succ] at ht
  have htwo : (2 : ℤ) * (s*q*w-a*d - 2^r*t) = 0 := by linear_combination ht + d*ha
  have hz := (mul_eq_zero.mp htwo).resolve_left (by decide)
  linarith


end LeinsterSplice

namespace LeinsterSplice

def LeastPrimePowerBound (C : ℝ) (E : ℕ) : Prop :=
  ∀ (q a : ℕ), 2 ≤ q → a.Coprime q →
    ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧ (p : ℝ) ≤ C*(q : ℝ)^E

theorem large_prime_lift {E : ℕ} (C : ℝ) (hAP : LeastPrimePowerBound C E)
    (L i : ℕ) (hL : 1 ≤ L) (hi : i < 2^L) (hoi : Odd i) :
    ∃ p : ℕ, p.Prime ∧ p % (2^L) = i ∧
      (2^L)*(2^L)/2 ≤ p ∧ (p : ℝ) ≤ C*((2^L : ℕ)*(2^L) : ℕ)^E := by
  let n : ℕ := 2^L
  have hn : 2 ≤ n := by dsimp [n]; exact le_self_pow₀ (by decide) (by omega)
  have hen : Even n := by
    obtain ⟨k,hk⟩ : ∃ k : ℕ, L=k+1 := ⟨L-1,by omega⟩
    exact ⟨2^k, by simp [n,hk,pow_succ,two_mul,mul_comm]⟩
  have hn2 : n / 2 * 2 = n := by
    obtain ⟨k,hk⟩ := hen
    omega
  let Q := n*n
  let a := i+n*(n/2)
  have hi' : i<n := hi
  have hQ : 2 ≤ Q := by dsimp [Q]; nlinarith
  have hna : n/2 < n := by omega
  have haQ : a<Q := by
    dsimp only [a,Q]
    have ht : n*(n/2+1) ≤ n*n := Nat.mul_le_mul_left n (by omega)
    rw [Nat.mul_succ] at ht
    omega
  have hoa : Odd a := by
    exact hoi.add_even (hen.mul_right _)
  have hco : a.Coprime Q := by
    have hc : a.Coprime n := Nat.Coprime.pow_right L hoa.coprime_two_right
    exact hc.mul_right hc
  obtain ⟨p,hp,hmod,hle⟩ := hAP Q a hQ hco
  have heq : p % Q = a := hmod.trans (Nat.mod_eq_of_lt haQ)
  have hnQ : n ∣ Q := ⟨n,rfl⟩
  have hpa : p % n = i := by
    calc
      p % n = (p % Q) % n := (Nat.mod_mod_of_dvd p hnQ).symm
      _ = a % n := by rw [heq]
      _ = i := by simp [a, Nat.add_mod, Nat.mod_eq_of_lt hi']
  have hhalf : Q/2=n*(n/2) := by
    have ht : Q=n*(n/2)*2 := by dsimp only [Q]; rw [mul_assoc,hn2]
    rw [ht]
    omega
  refine ⟨p,hp,hpa,?_,hle⟩
  change Q/2 ≤ p
  rw [hhalf]
  exact (Nat.le_add_left _ _).trans (heq ▸ Nat.mod_le p Q)


end LeinsterSplice
namespace LeinsterSplice

open ArithmeticFunction BigOperators


 
theorem finish_divisor_approximation {E : ℕ} {C R B : ℝ} (hAP : LeastPrimePowerBound C E)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ Odd p)
    (hSB : ∀ p ∈ S, (p:ℝ) ≤ 2*B)
    (hRB : 0 < R-squareFactors S) (happrox : R-squareFactors S ≤ R/B) (hR : R < 2)
    {w d : ℤ} (hd : Odd d)
    (L : ℕ) (hL : 1 ≤ L) (hqbound : 2*B < (((2^L : ℕ)*(2^L)/2 : ℕ) : ℝ)) :
    ∃ (q u : ℕ) (a : ℤ), q.Prime ∧ u = baseNat S ^ 2*q ∧ 0 < u ∧ Odd u ∧
      (2^L : ℕ)*(2^L)/2 ≤ q ∧ (q : ℝ) ≤ C*((2^L : ℕ)*(2^L) : ℕ)^E ∧
      (sigma 1 u : ℤ) = 2*a ∧ (2^(L-1) : ℤ) ∣ (u:ℤ)*w-a*d ∧
      |((sigma 1 u : ℕ):ℝ)/(u:ℝ)-R| ≤ R/B+2/(q:ℝ) := by
  let s := baseNat S ^ 2
  let c := sigma 1 s
  have hco : Odd (c:ℤ) := by exact_mod_cast sigma_baseNat_square_odd hS
  obtain ⟨i,hi,hio,hres⟩ := splice_residue (d := d) (c := (c:ℤ)) (s := (s:ℤ))
    (w := 2*w) hd hco (even_two.mul_right w) L hL
  obtain ⟨q,hq,hqi,hql,hqu⟩ := large_prime_lift C hAP L i hL hi hio
  have hqRL : ((((2^L : ℕ)*(2^L)/2 : ℕ)) : ℝ) ≤ (q:ℝ) := by exact_mod_cast hql
  have hqS : q ∉ S := fun h => not_lt_of_ge (hSB q h) (hqbound.trans_le hqRL)
  have hqot : Odd q := by
    have hqr : Odd (q % (2^L)) := hqi.symm ▸ hio
    have h2 : 2 ∣ (2^L : ℕ) := dvd_pow_self 2 (by omega)
    have hh : q % 2 = (q % (2^L)) % 2 := (Nat.mod_mod_of_dvd q h2).symm
    exact Nat.odd_iff.mpr (hh.trans (Nat.odd_iff.mp hqr))
  have hqoz : Odd (q:ℤ) := by exact_mod_cast hqot
  have hres' := lift_splice_congruence hqi hres
  have hL' : L = (L-1)+1 := by omega
  rw [hL'] at hres'
  obtain ⟨a,ha,hcong⟩ := half_sum_congruence hqoz hres'
  let u := s*q
  have hsOdd : Odd s := (baseNat_odd fun p hp => (hS p hp).2).pow
  have hspos : 0 < s := by
    have hs0 : s ≠ 0 := by intro e; simp [e] at hsOdd
    omega
  have hu : 0 < u := Nat.mul_pos hspos hq.pos
  have hfull : sigma 1 u = c*(q+1) :=
    sigma_baseNat_square_mul_prime hq hqS (fun p hp => (hS p hp).1)
  refine ⟨q,u,a,hq,rfl,hu,hsOdd.mul hqot,hql,hqu,?_,?_,?_⟩
  · rw [hfull]
    exact_mod_cast ha
  · push_cast [u]
    exact hcong
  · have hsR : 0 < (s:ℝ) := by exact_mod_cast hspos
    have hqR : 0 < (q:ℝ) := by exact_mod_cast hq.pos
    have hsq : ((c:ℕ):ℝ)/(s:ℝ) = squareFactors S := by
      simpa [c,s] using sigma_ratio_baseNat_square (fun p hp => (hS p hp).1)
    have heq : ((sigma 1 u : ℕ):ℝ)/(u:ℝ) = squareFactors S + squareFactors S/(q:ℝ) := by
      rw [hfull]
      push_cast [u]
      rw [← hsq]
      field_simp
    rw [heq]
    have hsf := squareFactors_pos (fun p hp => (hS p hp).1)
    have hsU : 0 ≤ squareFactors S/(q:ℝ) := by positivity
    have hbound : squareFactors S/(q:ℝ) ≤ 2/(q:ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hqR.le
    rw [show squareFactors S + squareFactors S/(q:ℝ)-R =
      squareFactors S/(q:ℝ)-(R-squareFactors S) by ring]
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg hsU, abs_of_pos hRB]
      linarith)


end LeinsterSplice
namespace LeinsterSplice

open ArithmeticFunction BigOperators

theorem dyadic_square_half_cast {L : ℕ} (hL : 1 ≤ L) :
    ((((2^L : ℕ)*(2^L)/2 : ℕ)) : ℝ) = (2:ℝ)^L*(2:ℝ)^L/2 := by
  have hL' : L = (L-1)+1 := by omega
  have hEven : Even (2^L : ℕ) := by
    refine ⟨2^(L-1), ?_⟩
    conv_lhs => rw [hL',pow_succ]
    omega
  have hDvd : 2 ∣ (2^L : ℕ)*(2^L) := even_iff_two_dvd.mp (hEven.mul_right _)
  have h := Nat.div_mul_cancel hDvd
  have hR := congrArg (fun z : ℕ => (z:ℝ)) h
  push_cast at hR
  linarith


 
theorem odd_ratio_quantitative {E : ℕ} {C : ℝ} (hC : 0 < C) (hAP : LeastPrimePowerBound C E)
    {x₀ : ℝ} (hx₀ : 2 ≤ x₀) {K : ℕ} (hI : GreedyPrimeInput x₀ K) :
    ∃ R₀ : ℝ, R₀ < 2 ∧ ∃ C' : ℝ, 0 < C' ∧ ∃ L₀ : ℕ, 5 ≤ L₀ ∧
      ∀ (R : ℝ) (w d : ℤ) (L : ℕ), R₀ ≤ R → R < 2 → Odd d → L₀ ≤ L →
      ∃ (u : ℕ) (a : ℤ), 0 < u ∧ Odd u ∧ (u:ℝ) ≤ C' * ((2:ℝ)^L)^(2*K+2*E+2) ∧
        (sigma 1 u : ℤ) = 2*a ∧ (2^(L-1) : ℤ) ∣ (u:ℤ)*w-a*d ∧
        |((sigma 1 u : ℕ):ℝ)/(u:ℝ)-R| ≤ ((2:ℝ)^L)⁻¹ := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 3 (x₀+1))
  have hm3 : 3 ≤ m := by exact_mod_cast (show (3:ℝ) ≤ m from (le_max_left _ _).trans hm.le)
  have hmx₀ : x₀+1 ≤ (m:ℝ) := (le_max_right _ _).trans hm.le
  obtain ⟨S,p,_,hmp,hS,hS2,hstep⟩ := initial_square_factors m hm3
  have hSp : 0 < squareFactors S := squareFactors_pos fun q hq => (hS q hq).1
  let R₀ := (squareFactors S+2)/2
  let B₀ := (2*squareFactors S)/(2-squareFactors S)
  let c := squareBase S
  have hc : 0 < c := by
    unfold c squareBase
    exact Finset.prod_pos (fun p hp => by exact_mod_cast (hS p hp).1.pos)
  let c' := (2*c*4^(K+1))^2*C
  have hc' : 0 < c' := by dsimp [c']; positivity
  obtain ⟨b,hb⟩ := exists_nat_gt B₀
  let L₀ := max 5 b
  refine ⟨R₀,by dsimp [R₀]; linarith,c',hc',L₀,le_max_left _ _,?_⟩
  intro R w d L hR₀ hR hd hL₀
  have hL5 : 5 ≤ L := (le_max_left _ _).trans hL₀
  have hLb : b ≤ L := (le_max_right _ _).trans hL₀
  let T : ℝ := 2^L
  let B := 4*T
  have hT : 32 ≤ T := by
    unfold T
    exact (show (32:ℝ) = 2^5 by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) hL5)
  have hTpos : 0 < T := by linarith
  have hBT : 0 < B := by dsimp [B]; positivity
  have hL' : (L:ℝ) ≤ T := by
    have hnl : ∀ j : ℕ, j ≤ 2^j := by
      intro j
      induction j with
      | zero => decide
      | succ l ih =>
        rw [pow_succ]
        have hpos : 0 < (2:ℕ)^l := by positivity
        omega
    dsimp [T]
    exact_mod_cast hnl L
  have hBB₀ : B₀ < B := by
    have hb' : (b:ℝ) ≤ L := by exact_mod_cast hLb
    dsimp [B]
    linarith
  obtain ⟨x,hRx,hxp,hxB₀⟩ := initial_greedy_distance hSp hS2 (hm3.trans hmp) hstep hR₀ hR
  have hpR : (m:ℝ) ≤ p := by exact_mod_cast hmp
  have hx₀' : x₀ ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hxB : x<B := hxB₀.trans_lt hBB₀
  have hSold : ∀ q ∈ S, q.Prime ∧ Odd q ∧ (q:ℝ)<x := by
    intro q hq
    obtain ⟨hP,hO,hqP⟩ := hS q hq
    have hq1 : (q:ℝ)+1 ≤ (p:ℝ) := by exact_mod_cast (show q+1 ≤ p by omega)
    exact ⟨hP,hO,by linarith⟩
  have hcount : squareBase S ≤ c*x^K := le_mul_of_one_le_right hc.le (one_le_pow₀ hx1)
  obtain ⟨n,hn⟩ := exists_nat_ge (B-x)
  obtain ⟨U,_,hU,hUB,hUbound,hUdiff,hUerr⟩ :=
    greedy_cross_threshold hx₀ hc.le hI n S x hx₀' hxB (by linarith) hSold hRx hcount
  have hlarge : 2*B < ((((2^L : ℕ)*(2^L)/2 : ℕ)) : ℝ) := by
    rw [dyadic_square_half_cast (by omega : 1 ≤ L)]
    change 2*(4*T) < T*T/2
    nlinarith
  obtain ⟨q,u,a,hq,hu,hu0,huOdd,hql,hqu,hsigma,hcongr,herr⟩ :=
    finish_divisor_approximation hAP hU hUB hUdiff hUerr hR hd L (by omega) hlarge
  have hqT : T*T/2 ≤ (q:ℝ) := by
    have h := (show (((2^L : ℕ)*(2^L)/2 : ℕ) : ℝ) ≤ q by exact_mod_cast hql)
    rw [dyadic_square_half_cast (by omega : 1 ≤ L)] at h
    exact h
  refine ⟨u,a,hu0,huOdd,?_,hsigma,hcongr,herr.trans ?_⟩
  · have hU' : (baseNat U:ℝ) ≤ 2*c*B^(K+1) := by rwa [baseNat_cast]
    have hUB' : (baseNat U:ℝ) ≤ (2*c*4^(K+1))*T^(K+1) := by
      convert hU' using 1
      unfold B
      rw [mul_pow]
      ring
    have hq' : (q:ℝ) ≤ C*(T*T)^E := by simpa [T] using hqu
    rw [hu]
    push_cast
    have h1 := pow_le_pow_left₀ (show 0 ≤ (baseNat U:ℝ) by positivity) hUB' 2
    have hqnn : 0 ≤ (q:ℝ) := by positivity
    have h2 := mul_le_mul h1 hq' hqnn (sq_nonneg _)
    apply h2.trans_eq
    change ((2*c*4^(K+1))*T^(K+1))^2*(C*(T*T)^E) = c'*T^(2*K+2*E+2)
    have hten : (T*T)^E = T^(2*E) := by rw [← pow_two, ← pow_mul]
    rw [hten, mul_pow, ← pow_mul]
    calc
      (2*c*4^(K+1))^2*T^((K+1)*2)*(C*T^(2*E)) = c'*(T^((K+1)*2)*T^(2*E)) := by
        unfold c'
        ac_rfl
      _ = c'*T^(2*K+2*E+2) := by rw [← pow_add]; congr 2 <;> omega
  · have hqpos : 0 < (q:ℝ) := lt_of_lt_of_le (by positivity) hqT
    have h1 : R/B ≤ 1/(2*T) := by
      calc
        R/B ≤ 2/B := div_le_div_of_nonneg_right hR.le hBT.le
        _ = 1/(2*T) := by dsimp [B]; field_simp <;> norm_num
    have h2 : 2/(q:ℝ) ≤ 1/(2*T) := by
      apply (div_le_div_iff₀ hqpos (by positivity)).2
      nlinarith
    linarith [show 1/(2*T) + 1/(2*T) = T⁻¹ by field_simp <;> norm_num]


end LeinsterSplice

namespace LeinsterSplice

open DihedralGroup

def rotations (n : ℕ) : Subgroup (DihedralGroup n) where
  carrier := Set.range r
  one_mem' := ⟨0,r_zero⟩
  mul_mem' := by rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩; exact ⟨i+j,(r_mul_r i j).symm⟩
  inv_mem' := by rintro _ ⟨i,rfl⟩; exact ⟨-i,(inv_r i).symm⟩

theorem mem_rotations_iff {n : ℕ} (x : DihedralGroup n) : x ∈ rotations n ↔ ∃ i, r i = x := Iff.rfl

theorem r_mem_rotations {n : ℕ} (i : ZMod n) : r i ∈ rotations n := ⟨i,rfl⟩

theorem rotation_normal {n : ℕ} (N : Subgroup (DihedralGroup n)) (hN : N ≤ rotations n) :
    N.Normal := by
  constructor
  intro x hx y
  obtain ⟨i,rfl⟩ := hN hx
  cases y with
  | r j =>
      simpa [r_mul_r, inv_r, add_assoc, add_comm, add_left_comm] using hx
  | sr j =>
      simpa [sr_mul_r,inv_sr,sr_mul_sr] using N.inv_mem hx

theorem reflection_normal_top {n : ℕ} (hn : Odd n) (N : Subgroup (DihedralGroup n))
    [hN : N.Normal] {i : ZMod n} (hi : sr i ∈ N) : N = ⊤ := by
  have ht : IsUnit (2 : ZMod n) := by
    obtain ⟨j,hj⟩ := hn
    refine ⟨⟨2,((j+1 : ℕ):ZMod n),?_,?_⟩,rfl⟩
    · have hcast := congrArg (fun x : ℕ => (x:ZMod n)) hj
      push_cast at hcast
      have hzero : (n:ZMod n)=0 := ZMod.natCast_self n
      rw [hzero] at hcast
      push_cast
      linear_combination -hcast
    · rw [mul_comm]
      have hcast := congrArg (fun x : ℕ => (x:ZMod n)) hj
      push_cast at hcast
      have hzero : (n:ZMod n)=0 := ZMod.natCast_self n
      rw [hzero] at hcast
      push_cast
      linear_combination -hcast
  have hrot (k : ZMod n) : r (2*k) ∈ N := by
    have hc := hN.conj_mem (sr i) hi (r k)
    have hp := N.mul_mem hc hi
    simp only [r_mul_sr,inv_r,sr_mul_r,sr_mul_sr] at hp
    have he : i - (i - k + -k) = 2*k := by ring
    rwa [he] at hp
  have hall (k : ZMod n) : r k ∈ N := by
    obtain ⟨v,hv⟩ := ht
    have hr := hrot ((↑v⁻¹:ZMod n)*k)
    simpa [← hv,← mul_assoc] using hr
  apply top_unique
  intro x hx
  cases x with
  | r j => exact hall j
  | sr j => simpa [sr_mul_r] using N.mul_mem hi (hall (j-i))

theorem normal_is_rotation_or_top {n : ℕ} (hn : Odd n) (N : Subgroup (DihedralGroup n))
    [N.Normal] : N = ⊤ ∨ N ≤ rotations n := by
  by_cases h : ∃ i : ZMod n, sr i ∈ N
  · obtain ⟨i,hi⟩ := h
    exact Or.inl (reflection_normal_top hn N hi)
  · right
    intro x hx
    cases x with
    | r i => exact r_mem_rotations i
    | sr i => exact (h ⟨i,hx⟩).elim


end LeinsterSplice

namespace LeinsterSplice

open DihedralGroup

theorem rotations_eq_zpowers (n : ℕ) :
    rotations n = Subgroup.zpowers (r (1 : ZMod n)) := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective i
    exact ⟨z, r_one_zpow z⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z, (r_one_zpow z).symm⟩

theorem card_rotations (n : ℕ) : Nat.card (rotations n) = n := by
  rw [rotations_eq_zpowers, Nat.card_zpowers, orderOf_r_one]

theorem divisor_order_exists {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) :
    ∃ N : Subgroup (DihedralGroup n), N ≤ rotations n ∧ Nat.card N = d := by
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (by simpa using hd)
  let a : DihedralGroup n := r 1
  refine ⟨Subgroup.zpowers (a^(n/d)),?_,?_⟩
  · rw [rotations_eq_zpowers, Subgroup.zpowers_le]
    exact ⟨n/d, zpow_natCast _ _⟩
  · rw [Nat.card_zpowers]
    have han : orderOf a = n := orderOf_r_one
    have hnd : n/d ∣ n := Nat.div_dvd_of_dvd hd
    have hnd0 : n/d ≠ 0 := by rintro h; rw [h] at hnd; exact hn (by simpa using hnd)
    rw [orderOf_pow_of_dvd hnd0 (han.symm ▸ hnd), han]
    exact Nat.div_div_self hd hn

instance rotations_isCyclic (n : ℕ) : IsCyclic (rotations n) := by
  rw [rotations_eq_zpowers]
  infer_instance

theorem subgroup_card_dvd_rotations {n : ℕ} (N : Subgroup (DihedralGroup n))
    (hN : N ≤ rotations n) : Nat.card N ∣ n := by
  have h := (N.subgroupOf (rotations n)).card_subgroup_dvd_card
  rw [card_rotations, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hN).toEquiv] at h
  exact h

theorem subgroup_rotations_card_inj {n : ℕ} [NeZero n]
    {N M : Subgroup (DihedralGroup n)} (hN : N ≤ rotations n) (hM : M ≤ rotations n)
    (h : Nat.card N = Nat.card M) : N = M := by
  have hi : N.subgroupOf (rotations n) = M.subgroupOf (rotations n) := by
    apply IsCyclic.subgroup_eq_iff_card_eq.mpr
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hN).toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hM).toEquiv,h]
  ext x
  constructor
  · intro hx
    have hx' : (⟨x,hN hx⟩ : rotations n) ∈ N.subgroupOf _ := hx
    rwa [hi] at hx'
  · intro hx
    have hx' : (⟨x,hM hx⟩ : rotations n) ∈ M.subgroupOf _ := hx
    rwa [← hi] at hx'


end LeinsterSplice

namespace LeinsterSplice

open DihedralGroup BigOperators

noncomputable def rotationDivisorEquiv (n : ℕ) [NeZero n] :
    {N : Subgroup (DihedralGroup n) // N ≤ rotations n} ≃ {d : ℕ // d ∈ n.divisors} :=
  Equiv.ofBijective
    (fun N => ⟨Nat.card N.1, Nat.mem_divisors.2
      ⟨subgroup_card_dvd_rotations N.1 N.2,NeZero.ne n⟩⟩)
    (by
      constructor
      · intro a b h
        apply Subtype.ext
        exact subgroup_rotations_card_inj a.2 b.2 (congrArg Subtype.val h)
      · intro d
        obtain ⟨N,hN,hc⟩ := divisor_order_exists (NeZero.ne n) (Nat.mem_divisors.1 d.2).1
        exact ⟨⟨N,hN⟩,Subtype.ext hc⟩)

theorem top_not_le_rotations (n : ℕ) : ¬ (⊤ : Subgroup (DihedralGroup n)) ≤ rotations n := by
  intro h
  obtain ⟨i,hi⟩ := h (show sr (0 : ZMod n) ∈ (⊤ : Subgroup (DihedralGroup n)) from trivial)
  cases hi

noncomputable def normalDihedralEquiv {n : ℕ} (hn : Odd n) :
    {N : Subgroup (DihedralGroup n) // N.Normal} ≃
      Option {N : Subgroup (DihedralGroup n) // N ≤ rotations n} where
  toFun N := by
    classical
    exact if h : N.1 ≤ rotations n then some ⟨N.1,h⟩ else none
  invFun N := match N with
    | none => ⟨⊤,inferInstance⟩
    | some N => ⟨N.1,rotation_normal N.1 N.2⟩
  left_inv N := by
    classical
    by_cases h : N.1 ≤ rotations n
    · simp [dite_eq_left h]
    · haveI : N.1.Normal := N.2
      simp only [dite_eq_right h]
      exact Subtype.ext (((normal_is_rotation_or_top hn N.1).resolve_right h).symm)
  right_inv N := by
    classical
    cases N with
    | none =>
      change (if h : (⊤ : Subgroup (DihedralGroup n)) ≤ rotations n then
        some (⟨⊤,h⟩ : {N : Subgroup (DihedralGroup n) // N ≤ rotations n}) else none) = none
      rw [dite_eq_right (top_not_le_rotations n)]
    | some N => simp [N.2]

noncomputable def NormalOrderSum (G : Type*) [Group G] [Finite G] : ℕ :=
  letI := Fintype.ofFinite {N : Subgroup G // N.Normal}
  ∑ N : {N : Subgroup G // N.Normal}, Nat.card N.1

theorem normal_order_sum_dihedral {n : ℕ} [NeZero n] (hn : Odd n) :
    NormalOrderSum (DihedralGroup n) = 2*n + ∑ d ∈ n.divisors, d := by
  classical
  let T := {N : Subgroup (DihedralGroup n) // N.Normal}
  let J := {N : Subgroup (DihedralGroup n) // N ≤ rotations n}
  letI := Fintype.ofFinite T
  letI := Fintype.ofFinite J
  let e : Option J ≃ T := (normalDihedralEquiv hn).symm
  unfold NormalOrderSum
  let f : T → ℕ := fun N => Nat.card N.1
  change (∑ N : T, f N) = _
  rw [← (Equiv.sum_comp e f)]
  rw [Fintype.sum_option]
  have htop : f (e none) = 2*n := by
    change Nat.card (⊤ : Subgroup (DihedralGroup n)) = _
    rw [Subgroup.card_top,DihedralGroup.nat_card]
  rw [htop]
  congr 1
  change (∑ N : J, Nat.card N.1) = _
  have he := (Equiv.sum_comp (rotationDivisorEquiv n) (fun d => d.val))
  change (∑ N : J, Nat.card N.1) = _ at he
  rw [he]
  exact Finset.sum_coe_sort n.divisors (fun d : ℕ => d)


end LeinsterSplice

namespace LeinsterSplice

open DihedralGroup

section Invariance

variable {n : ℕ} {Q : Type*} [Group Q]

theorem r_pow_n (i : ZMod n) : (r i)^n = (1 : DihedralGroup n) := by
  simp [DihedralGroup.r_pow, ZMod.natCast_self, r_zero]

theorem rotation_graph_trivial (hn : Odd n) {J : Subgroup (DihedralGroup n)} [hJ : J.Normal]
    (f : J →* Q)
    (hf : ∀ (s : DihedralGroup n) (a : J),
       f ⟨s*a.1*s⁻¹, hJ.conj_mem _ a.2 s⟩ = f a)
    (u : J) (hu : (u : DihedralGroup n) ∈ rotations n) : f u = 1 := by
  obtain ⟨i,hi⟩ := hu
  have hcon : (sr 0 : DihedralGroup n)*u.1*(sr 0)⁻¹ = u.1⁻¹ := by
    rw [← hi]
    simp [sr_mul_r, inv_sr,sr_mul_sr,inv_r]
  have hfu : f (u⁻¹) = f u := by
    rw [← hf (sr 0) u]
    congr 1
    exact Subtype.ext hcon.symm
  rw [map_inv] at hfu
  have htwo : f u ^ 2 = 1 := by
    rw [pow_two]
    calc
      f u * f u = (f u)⁻¹ * f u := congrArg (fun t => t * f u) hfu.symm
      _ = 1 := inv_mul_cancel _
  have hpow : u^n = 1 := by
    apply Subtype.ext
    change u.1^n = 1
    rw [← hi]
    exact r_pow_n i
  have hfn : f u^n = 1 := by rw [← map_pow, hpow, map_one]
  obtain ⟨k,hk⟩ := hn
  rw [congrArg (fun e : ℕ => (f u)^e) hk,pow_add,pow_mul,htwo,one_pow,pow_one,one_mul] at hfn
  exact hfn

theorem dihedral_graph_value_r (hn : Odd n) (f : DihedralGroup n →* Q)
    (hf : ∀ s a : DihedralGroup n, f (s*a*s⁻¹) = f a) (i : ZMod n) :
    f (r i) = 1 := by
  have hfu : f ((r i)⁻¹) = f (r i) := by
    convert hf (sr 0) (r i) using 2
    simp [sr_mul_r, inv_sr,sr_mul_sr,inv_r]
  rw [map_inv] at hfu
  have htwo : f (r i) ^ 2 = 1 := by
    rw [pow_two]
    calc
      f (r i) * f (r i) = (f (r i))⁻¹ * f (r i) :=
        congrArg (fun t => t * f (r i)) hfu.symm
      _ = 1 := inv_mul_cancel _
  have hfn : f (r i)^n = 1 := by rw [← map_pow, r_pow_n, map_one]
  obtain ⟨k,hk⟩ := hn
  rw [congrArg (fun e : ℕ => (f (r i))^e) hk,pow_add,pow_mul,htwo,one_pow,pow_one,one_mul] at hfn
  exact hfn

theorem dihedral_graph_value_sr (hn : Odd n) (f : DihedralGroup n →* Q)
    (hf : ∀ s a : DihedralGroup n, f (s*a*s⁻¹) = f a) (i : ZMod n) :
    f (sr i) = f (sr 0) := by
  have h : (sr 0 : DihedralGroup n) * r i = sr i := by simp [sr_mul_r]
  rw [← h,map_mul,dihedral_graph_value_r hn f hf,mul_one]

end Invariance


end LeinsterSplice

namespace LeinsterSplice

section ProductGraphs

variable {B K : Type*} [Group B] [Group K]

def leftPart (L : Subgroup (B × K)) : Subgroup B := L.comap (MonoidHom.inl B K)

def rightPart (L : Subgroup (B × K)) : Subgroup K := L.map (MonoidHom.snd B K)

instance leftPart_normal (L : Subgroup (B × K)) [h : L.Normal] :
    (leftPart L).Normal := h.comap _

instance rightPart_normal (L : Subgroup (B × K)) [h : L.Normal] :
    (rightPart L).Normal := h.map _ (fun k => ⟨(1,k),rfl⟩)

theorem left_mem_iff {L : Subgroup (B × K)} {b : B} :
    b ∈ leftPart L ↔ (b,1) ∈ L := Iff.rfl

theorem right_mem_iff {L : Subgroup (B × K)} {k : K} :
    k ∈ rightPart L ↔ ∃ b : B, (b,k) ∈ L := by
  constructor
  · rintro ⟨⟨b,k'⟩,h,hk⟩
    change k'=k at hk
    subst k'
    exact ⟨b,h⟩
  · rintro ⟨b,h⟩
    exact ⟨(b,k),h,rfl⟩

variable (L : Subgroup (B × K)) [L.Normal]

noncomputable def chooseLeft (k : rightPart L) : B :=
  (right_mem_iff.1 k.2).choose

omit [L.Normal] in
theorem chooseLeft_mem (k : rightPart L) : (chooseLeft L k,k.1) ∈ L :=
  (right_mem_iff.1 k.2).choose_spec

theorem commonRight_quotient_eq {b c : B} {k : K} (hb : (b,k) ∈ L) (hc : (c,k) ∈ L) :
    (QuotientGroup.mk b : B ⧸ leftPart L) = QuotientGroup.mk c := by
  rw [QuotientGroup.eq_iff_div_mem,left_mem_iff]
  simpa using L.div_mem hb hc

noncomputable def toGraph : rightPart L →* B ⧸ leftPart L where
  toFun k := QuotientGroup.mk (chooseLeft L k)
  map_one' := by
    change (QuotientGroup.mk (chooseLeft L (1 : rightPart L)) : B ⧸ leftPart L) =
      QuotientGroup.mk (1 : B)
    exact commonRight_quotient_eq L (chooseLeft_mem L _) L.one_mem
  map_mul' a b := by
    change (QuotientGroup.mk (chooseLeft L (a*b)) : B ⧸ leftPart L) =
      QuotientGroup.mk (chooseLeft L a) * QuotientGroup.mk (chooseLeft L b)
    rw [← QuotientGroup.mk_mul]
    exact commonRight_quotient_eq L (chooseLeft_mem L _) (L.mul_mem (chooseLeft_mem L a) (chooseLeft_mem L b))

theorem mem_graph_iff {b : B} {k : K} :
    (b,k) ∈ L ↔ ∃ hk : k ∈ rightPart L, (QuotientGroup.mk b : B ⧸ leftPart L) = toGraph L ⟨k,hk⟩ := by
  constructor
  · intro hb
    have hk := right_mem_iff.2 ⟨b,hb⟩
    exact ⟨hk,commonRight_quotient_eq L hb (chooseLeft_mem L ⟨k,hk⟩)⟩
  · rintro ⟨hk,he⟩
    change (QuotientGroup.mk b : B ⧸ leftPart L) = QuotientGroup.mk (chooseLeft L ⟨k,hk⟩) at he
    rw [QuotientGroup.eq_iff_div_mem,left_mem_iff] at he
    simpa using L.mul_mem he (chooseLeft_mem L ⟨k,hk⟩)

theorem graph_image_central (k : rightPart L) : toGraph L k ∈ Subgroup.center (B ⧸ leftPart L) := by
  rw [Subgroup.mem_center_iff]
  intro q
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective q
  have hconj := (inferInstance : L.Normal).conj_mem _ (chooseLeft_mem L k) (b,1)
  have hconj' : (b*chooseLeft L k*b⁻¹,k.1) ∈ L := by simpa using hconj
  have he := commonRight_quotient_eq L hconj' (chooseLeft_mem L k)
  change QuotientGroup.mk b * QuotientGroup.mk (chooseLeft L k) =
    (QuotientGroup.mk (chooseLeft L k) : B ⧸ leftPart L) * QuotientGroup.mk b
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at he
  simpa [mul_assoc] using congrArg (fun x => x * (QuotientGroup.mk b : B ⧸ leftPart L)) he

theorem graph_conj_invariant (s : K) (a : rightPart L) :
    toGraph L ⟨s*a.1*s⁻¹, (inferInstance : (rightPart L).Normal).conj_mem _ a.2 s⟩ =
      toGraph L a := by
  let b := chooseLeft L a
  have hconj := (inferInstance : L.Normal).conj_mem _ (chooseLeft_mem L a) (1,s)
  have hconj' : (b,s*a.1*s⁻¹) ∈ L := by simpa [b] using hconj
  let k : rightPart L := ⟨s*a.1*s⁻¹, (inferInstance : (rightPart L).Normal).conj_mem _ a.2 s⟩
  exact commonRight_quotient_eq L (chooseLeft_mem L k) hconj'

noncomputable def graphProductEquiv : L ≃ (leftPart L × rightPart L) where
  toFun x :=
    let k : rightPart L := ⟨x.1.2, right_mem_iff.2 ⟨x.1.1,x.2⟩⟩
    ⟨⟨x.1.1 / chooseLeft L k, left_mem_iff.2 (by
      have hh : (x.1.1 / chooseLeft L k, x.1.2 / x.1.2) ∈ L :=
        L.div_mem x.2 (chooseLeft_mem L k)
      simpa using hh)⟩, k⟩
  invFun t := ⟨(t.1.1*chooseLeft L t.2,t.2.1),by
    simpa using L.mul_mem (left_mem_iff.1 t.1.2) (chooseLeft_mem L t.2)⟩
  left_inv x := by ext <;> simp
  right_inv t := by ext <;> simp

omit [L.Normal] in
theorem card_graph_product : Nat.card L = Nat.card (leftPart L) * Nat.card (rightPart L) := by
  rw [Nat.card_congr (graphProductEquiv L),Nat.card_prod]


end ProductGraphs

end LeinsterSplice

namespace LeinsterSplice

section GraphConverse

variable {B K : Type*} [Group B] [Group K]
variable (N : Subgroup B) [N.Normal] (J : Subgroup K) (f : J →* (B ⧸ N))

def ofGraph : Subgroup (B × K) where
  carrier := { x | ∃ hx : x.2 ∈ J, (QuotientGroup.mk x.1 : B ⧸ N) = f ⟨x.2,hx⟩ }
  one_mem' := ⟨J.one_mem,by change QuotientGroup.mk (1 : B) = f 1; simp⟩
  mul_mem' := by
    rintro a b ⟨ha,hea⟩ ⟨hb,heb⟩
    refine ⟨J.mul_mem ha hb,?_⟩
    change QuotientGroup.mk (a.1*b.1) = f (⟨a.2,ha⟩*⟨b.2,hb⟩)
    rw [QuotientGroup.mk_mul,map_mul,hea,heb]
  inv_mem' := by
    rintro a ⟨ha,hea⟩
    refine ⟨J.inv_mem ha,?_⟩
    change QuotientGroup.mk (a.1⁻¹) = f (⟨a.2,ha⟩⁻¹)
    rw [QuotientGroup.mk_inv,map_inv,hea]

theorem mem_ofGraph {b : B} {k : K} :
    (b,k) ∈ ofGraph N J f ↔ ∃ hk : k ∈ J, (QuotientGroup.mk b : B ⧸ N) = f ⟨k,hk⟩ := Iff.rfl

theorem leftPart_ofGraph : leftPart (ofGraph N J f) = N := by
  ext b
  rw [left_mem_iff, mem_ofGraph]
  constructor
  · rintro ⟨h1,hb⟩
    change QuotientGroup.mk b = f 1 at hb
    rw [map_one,QuotientGroup.eq_one_iff] at hb
    exact hb
  · intro hb
    refine ⟨J.one_mem,?_⟩
    change QuotientGroup.mk b = f 1
    rw [map_one,QuotientGroup.eq_one_iff]
    exact hb

theorem rightPart_ofGraph : rightPart (ofGraph N J f) = J := by
  ext k
  rw [right_mem_iff]
  constructor
  · rintro ⟨b,hb⟩
    exact (mem_ofGraph N J f).1 hb |>.choose
  · intro hk
    obtain ⟨b,hb⟩ := QuotientGroup.mk_surjective (f ⟨k,hk⟩)
    exact ⟨b,(mem_ofGraph N J f).2 ⟨hk,hb⟩⟩

theorem ofGraph_normal [hJ : J.Normal]
    (hc : ∀ v : J, f v ∈ Subgroup.center (B ⧸ N))
    (hi : ∀ (s : K) (v : J), f ⟨s*v.1*s⁻¹,hJ.conj_mem _ v.2 s⟩ = f v) :
    (ofGraph N J f).Normal := by
  constructor
  rintro ⟨b,k⟩ ⟨hk,h⟩ ⟨c,s⟩
  refine ⟨hJ.conj_mem _ hk s,?_⟩
  change QuotientGroup.mk (c*b*c⁻¹) = f ⟨s*k*s⁻¹,_⟩
  rw [hi s ⟨k,hk⟩,QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  change QuotientGroup.mk b = f ⟨k,hk⟩ at h
  rw [h]
  have hcen := (Subgroup.mem_center_iff.1 (hc ⟨k,hk⟩)) (QuotientGroup.mk c)
  rw [hcen, mul_assoc, mul_inv_cancel, mul_one]

theorem ofGraph_toGraph (L : Subgroup (B × K)) [L.Normal] :
    ofGraph (leftPart L) (rightPart L) (toGraph L) = L := by
  ext ⟨b,k⟩
  exact (mem_graph_iff L).symm

end GraphConverse


end LeinsterSplice
namespace LeinsterSplice

open DihedralGroup

section FixedGraph

variable {B : Type*} [Group B]
variable {n : ℕ} (N : Subgroup B) [N.Normal]

abbrev squareCenter (Q : Type*) [Group Q] := {z : Q // z ∈ Subgroup.center Q ∧ z^2=1}

def reflectionMap (z : squareCenter (B ⧸ N)) : DihedralGroup n →* B ⧸ N where
  toFun := fun g => match g with | r _ => 1 | sr _ => z.1
  map_one' := rfl
  map_mul' a b := by
    cases a <;> cases b
    · simp [r_mul_r]
    · simp [r_mul_sr]
    · simp [sr_mul_r]
    · simpa only [sr_mul_sr, pow_two] using z.2.2.symm

theorem reflectionMap_r (z : squareCenter (B ⧸ N)) (i : ZMod n) :
    reflectionMap N z (r i) = 1 := rfl

theorem reflectionMap_sr (z : squareCenter (B ⧸ N)) (i : ZMod n) :
    reflectionMap N z (sr i) = z.1 := rfl

theorem reflectionMap_central (z : squareCenter (B ⧸ N)) (g : DihedralGroup n) :
    reflectionMap N z g ∈ Subgroup.center (B ⧸ N) := by
  cases g
  · exact Subgroup.one_mem _
  · exact z.2.1

theorem conjugation_of_center_hom {K Q : Type*} [Group K] [Group Q]
    (f : K →* Q) (hf : ∀ a, f a ∈ Subgroup.center Q) (s a : K) :
    f (s*a*s⁻¹) = f a := by
  have hc := (Subgroup.mem_center_iff.1 (hf a)) (f s)
  simp only [map_mul,map_inv]
  rw [hc,mul_assoc,mul_inv_cancel,mul_one]

def graphForRotation (J : Subgroup (DihedralGroup n)) :
    Subgroup (B × DihedralGroup n) := ofGraph N J 1

def graphForReflection (z : squareCenter (B ⧸ N)) :
    Subgroup (B × DihedralGroup n) :=
  ofGraph N ⊤ ((reflectionMap N z).comp (⊤ : Subgroup (DihedralGroup n)).subtype)

theorem graphForRotation_normal (J : Subgroup (DihedralGroup n)) (hJ : J ≤ rotations n) :
    (graphForRotation N J).Normal := by
  haveI : J.Normal := rotation_normal J hJ
  exact ofGraph_normal _ _ _ (fun _ => Subgroup.one_mem _) (fun _ _ => rfl)

theorem graphForReflection_normal (z : squareCenter (B ⧸ N)) :
    (graphForReflection (n := n) N z).Normal := by
  apply ofGraph_normal
  · intro v
    exact reflectionMap_central (n := n) N z v.1
  · intro s a
    exact conjugation_of_center_hom (reflectionMap N z)
      (reflectionMap_central N z) s a.1

theorem mem_reflectionGraph_r (z : squareCenter (B ⧸ N)) (b : B) (i : ZMod n) :
    (b,r i) ∈ graphForReflection N z ↔ (QuotientGroup.mk b : B ⧸ N) = 1 := by
  constructor
  · intro h
    exact (mem_ofGraph _ _ _).1 h |>.choose_spec
  · intro h
    exact (mem_ofGraph _ _ _).2 ⟨Subgroup.mem_top _,h⟩

theorem mem_reflectionGraph_sr (z : squareCenter (B ⧸ N)) (b : B) (i : ZMod n) :
    (b,sr i) ∈ graphForReflection N z ↔ (QuotientGroup.mk b : B ⧸ N) = z.1 := by
  constructor
  · intro h
    exact (mem_ofGraph _ _ _).1 h |>.choose_spec
  · intro h
    exact (mem_ofGraph _ _ _).2 ⟨Subgroup.mem_top _,h⟩

theorem graphForReflection_injective :
    Function.Injective (graphForReflection (n := n) N) := by
  intro x y h
  obtain ⟨b,hb⟩ := QuotientGroup.mk_surjective x.1
  have hx : (b,sr 0) ∈ graphForReflection (n := n) N x := (mem_reflectionGraph_sr _ _ _ _).2 hb
  rw [h] at hx
  exact Subtype.ext (hb.symm.trans ((mem_reflectionGraph_sr _ _ _ _).1 hx))

end FixedGraph


end LeinsterSplice

namespace LeinsterSplice

open DihedralGroup

section ClassifyDihedral

variable {B : Type*} [Group B] {n : ℕ}
variable (L : Subgroup (B × DihedralGroup n)) [L.Normal]

theorem normal_rotational_case (hn : Odd n) (hJ : rightPart L ≤ rotations n) :
    L = graphForRotation (leftPart L) (rightPart L) := by
  ext ⟨b,k⟩
  rw [mem_graph_iff]
  change _ ↔ ∃ h : k ∈ rightPart L, (QuotientGroup.mk b : B ⧸ leftPart L) = 1
  apply exists_congr
  intro hk
  rw [rotation_graph_trivial hn (toGraph L) (graph_conj_invariant L) ⟨k,hk⟩ (hJ hk)]

def inclusionOfTop (J : Subgroup (DihedralGroup n)) (hJ : J = ⊤) : DihedralGroup n →* J where
  toFun g := ⟨g,by rw [hJ]; exact Subgroup.mem_top _⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem normal_reflection_case (hn : Odd n) (hJ : rightPart L = ⊤) :
    ∃ z : squareCenter (B ⧸ leftPart L), L = graphForReflection (leftPart L) z := by
  let j := rightPart L
  let f := (toGraph L).comp (inclusionOfTop j hJ)
  have hc : ∀ s a : DihedralGroup n, f (s*a*s⁻¹) = f a :=
    fun s a => graph_conj_invariant L s (inclusionOfTop j hJ a)
  let z : squareCenter (B ⧸ leftPart L) := ⟨f (sr 0),
    graph_image_central L _, by rw [← map_pow,pow_two,sr_mul_self,map_one]⟩
  refine ⟨z,?_⟩
  ext ⟨b,k⟩
  rw [mem_graph_iff]
  have hk : k ∈ j := by rw [show j = ⊤ from hJ]; exact Subgroup.mem_top _
  have he : (∃ h : k ∈ j, (QuotientGroup.mk b : B ⧸ leftPart L) = toGraph L ⟨k,h⟩) ↔
      QuotientGroup.mk b = f k :=
    ⟨fun ⟨_,h⟩ => h,fun h => ⟨hk,h⟩⟩
  rw [he]
  cases k with
  | r i => rw [dihedral_graph_value_r hn f hc, mem_reflectionGraph_r]
  | sr i =>
    rw [dihedral_graph_value_sr hn f hc, mem_reflectionGraph_sr]

end ClassifyDihedral


end LeinsterSplice

namespace LeinsterSplice

open DihedralGroup BigOperators

section CountProduct

variable {B : Type*} [Group B] {n : ℕ}

abbrev NormalSub (G : Type*) [Group G] := {N : Subgroup G // N.Normal}
abbrev RotationSub (n : ℕ) := {J : Subgroup (DihedralGroup n) // J ≤ rotations n}

def DihedralFiber (n : ℕ) (N : NormalSub B) : Type _ :=
  letI : N.1.Normal := N.2
  RotationSub n ⊕ squareCenter (B ⧸ N.1)

def dihedralBuild (N : NormalSub B) : DihedralFiber n N → NormalSub (B × DihedralGroup n) := by
  letI : N.1.Normal := N.2
  intro data
  change RotationSub n ⊕ squareCenter (B ⧸ N.1) at data
  cases data with
  | inl J => exact ⟨graphForRotation N.1 J.1,graphForRotation_normal N.1 J.1 J.2⟩
  | inr z => exact ⟨graphForReflection N.1 z,graphForReflection_normal N.1 z⟩

theorem dihedralBuild_left (N : NormalSub B) (w : DihedralFiber n N) :
    leftPart (dihedralBuild N w).1 = N.1 := by
  letI : N.1.Normal := N.2
  change RotationSub n ⊕ squareCenter (B ⧸ N.1) at w
  cases w with
  | inl J => exact leftPart_ofGraph _ _ _
  | inr z => exact leftPart_ofGraph _ _ _

theorem dihedralBuild_injective_fiber (N : NormalSub B) :
    Function.Injective (dihedralBuild (n := n) N) := by
  letI : N.1.Normal := N.2
  intro a b h
  change RotationSub n ⊕ squareCenter (B ⧸ N.1) at a b
  have hr := congrArg (fun x : NormalSub (B × DihedralGroup n) => rightPart x.1) h
  have hgroup := congrArg Subtype.val h
  cases a with
  | inl J =>
    cases b with
    | inl K =>
      apply congrArg Sum.inl
      apply Subtype.ext
      change rightPart (ofGraph N.1 J.1 1) = rightPart (ofGraph N.1 K.1 1) at hr
      simpa only [rightPart_ofGraph] using hr
    | inr z =>
      change rightPart (ofGraph N.1 J.1 1) =
        rightPart (ofGraph N.1 ⊤ ((reflectionMap N.1 z).comp (⊤ : Subgroup (DihedralGroup n)).subtype)) at hr
      simp only [rightPart_ofGraph] at hr
      exact False.elim (top_not_le_rotations n (hr ▸ J.2))
  | inr z =>
    cases b with
    | inl J =>
      change rightPart (ofGraph N.1 ⊤ ((reflectionMap N.1 z).comp (⊤ : Subgroup (DihedralGroup n)).subtype)) =
        rightPart (ofGraph N.1 J.1 1) at hr
      simp only [rightPart_ofGraph] at hr
      exact False.elim (top_not_le_rotations n (hr.symm ▸ J.2))
    | inr w =>
      exact congrArg Sum.inr (graphForReflection_injective N.1 hgroup)

noncomputable def productNormalEquiv (hn : Odd n) :
    (Σ N : NormalSub B, DihedralFiber n N) ≃ NormalSub (B × DihedralGroup n) :=
  Equiv.ofBijective (fun p => dihedralBuild p.1 p.2) (by
    constructor
    · rintro ⟨N,a⟩ ⟨M,b⟩ h
      have hl := congrArg (fun x : NormalSub (B × DihedralGroup n) => leftPart x.1) h
      rw [dihedralBuild_left,dihedralBuild_left] at hl
      have he : N = M := Subtype.ext hl
      subst M
      exact congrArg (Sigma.mk N) (dihedralBuild_injective_fiber N h)
    · intro L
      letI : L.1.Normal := L.2
      let N : NormalSub B := ⟨leftPart L.1,inferInstance⟩
      rcases normal_is_rotation_or_top hn (rightPart L.1) with ht|hr
      · obtain ⟨z,hz⟩ := normal_reflection_case L.1 hn ht
        refine ⟨⟨N, Sum.inr z⟩,Subtype.ext hz.symm⟩
      · refine ⟨⟨N, Sum.inl ⟨rightPart L.1,hr⟩⟩,Subtype.ext ?_⟩
        exact (normal_rotational_case L.1 hn hr).symm)

end CountProduct


end LeinsterSplice

namespace LeinsterSplice

open DihedralGroup BigOperators

variable {B : Type*} [Group B] {n : ℕ}

theorem card_graphForRotation (N : Subgroup B) [N.Normal] (J : RotationSub n) :
    Nat.card (graphForRotation N J.1) = Nat.card N * Nat.card J.1 := by
  rw [card_graph_product]
  change Nat.card (leftPart (ofGraph N J.1 1)) *
    Nat.card (rightPart (ofGraph N J.1 1)) = _
  rw [leftPart_ofGraph,rightPart_ofGraph]

theorem card_graphForReflection (N : Subgroup B) [N.Normal] (z : squareCenter (B ⧸ N)) :
    Nat.card (graphForReflection (n := n) N z) = Nat.card N * (2*n) := by
  rw [card_graph_product]
  unfold graphForReflection
  rw [leftPart_ofGraph,rightPart_ofGraph,Subgroup.card_top,DihedralGroup.nat_card]

local instance normalSub_isNormal (N : NormalSub B) : N.1.Normal := N.2

noncomputable def WeightedSquareCenter (B : Type*) [Group B] [Finite B] : ℕ :=
  letI := Fintype.ofFinite (NormalSub B)
  ∑ N : NormalSub B, letI : N.1.Normal := N.2; Nat.card N.1 * Nat.card (squareCenter (B ⧸ N.1))

theorem normal_order_sum_product [Finite B] [NeZero n] (hn : Odd n) :
    NormalOrderSum (B × DihedralGroup n) =
      (∑ d ∈ n.divisors, d) * NormalOrderSum B + (2*n) * WeightedSquareCenter B := by
  classical
  letI := Fintype.ofFinite (NormalSub B)
  letI := Fintype.ofFinite (NormalSub (B × DihedralGroup n))
  letI := Fintype.ofFinite (RotationSub n)
  letI (N : NormalSub B) : Fintype (squareCenter (B ⧸ N.1)) := by
    letI : N.1.Normal := N.2
    exact Fintype.ofFinite _
  letI (N : NormalSub B) : Fintype (DihedralFiber n N) := by
    letI : N.1.Normal := N.2
    change Fintype (RotationSub n ⊕ squareCenter (B ⧸ N.1))
    infer_instance
  have hs : (∑ J : RotationSub n, Nat.card J.1) = ∑ d ∈ n.divisors, d := by
    refine (Equiv.sum_comp (rotationDivisorEquiv n) fun d => (d.val : ℕ)).trans ?_
    exact Finset.sum_coe_sort n.divisors (fun d : ℕ => d)
  have he (N : NormalSub B) : (∑ w : DihedralFiber n N, Nat.card (dihedralBuild N w).1) =
      (∑ d ∈ n.divisors,d) * Nat.card N.1 +
        (2*n) * (Nat.card N.1 * Nat.card (squareCenter (B ⧸ N.1))) := by
    letI : N.1.Normal := N.2
    change (∑ w : RotationSub n ⊕ squareCenter (B ⧸ N.1), Nat.card (dihedralBuild N w).1) = _
    rw [Fintype.sum_sum_type]
    change (∑ J : RotationSub n, Nat.card (graphForRotation N.1 J.1)) +
      (∑ z : squareCenter (B ⧸ N.1), Nat.card (graphForReflection (n := n) N.1 z)) = _
    simp_rw [card_graphForRotation,card_graphForReflection]
    rw [← Finset.mul_sum, hs]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card (α := squareCenter (B ⧸ N.1))]
    ring
  unfold NormalOrderSum WeightedSquareCenter
  change (∑ L : NormalSub (B × DihedralGroup n), Nat.card L.1) = _
  rw [← (Equiv.sum_comp (productNormalEquiv (B := B) hn) (fun L => Nat.card L.1))]
  rw [Fintype.sum_sigma]
  change (∑ N : NormalSub B, ∑ w : DihedralFiber n N, Nat.card (dihedralBuild N w).1) = _
  simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum]


end LeinsterSplice

namespace LeinsterSplice

theorem bounded_diophantine {a u v : ℤ} (hu : 0 < u)
    (hv : (Int.gcd a u : ℤ) ∣ v) :
    ∃ x y : ℤ, a*x+u*y=v ∧ 0 ≤ x ∧ x < u ∧ |u*y| ≤ |v| + |a| *u := by
  obtain ⟨w, hw⟩ := hv
  let t : ℤ := Int.gcdA a u * w
  let z : ℤ := Int.gcdB a u * w
  have ht : a*t+u*z=v := by
    calc
      a*t+u*z = (a*Int.gcdA a u + u*Int.gcdB a u)*w := by dsimp [t,z]; ring
      _ = v := by rw [← Int.gcd_eq_gcd_ab, ← hw]
  let x := t % u
  let y := z + a*(t/u)
  have hx : 0 ≤ x := Int.emod_nonneg _ hu.ne'
  have hxu : x < u := Int.emod_lt_of_pos _ hu
  have hd : u*(t/u)+x=t := by simpa only [add_comm] using Int.emod_add_mul_ediv t u
  have hxy : a*x + u*y = v := by
    calc
      a*x + u*y = a*(u*(t/u)+x)+u*z := by dsimp [y]; ring
      _ = v := by rw [hd,ht]
  refine ⟨x,y,hxy,hx,hxu,?_⟩
  have he : u*y = v-a*x := by linarith
  calc
    |u*y| = |v-a*x| := congrArg abs he
    _ ≤ |v|+|a*x| := abs_sub _ _
    _ = |v|+|a| *x := by rw [abs_mul,abs_of_nonneg hx]
    _ ≤ |v|+|a| *u := by gcongr

theorem odd_divisor_power_cancel {g u v : ℤ} {r : ℕ} (hu : Odd u)
    (hgu : g ∣ u) (hd : g ∣ 2^r * v) : g ∣ v := by
  obtain ⟨b, hb⟩ := hu
  obtain ⟨c, hc⟩ := hgu
  have hcp : IsCoprime g (2 : ℤ) := ⟨c,-b,by linarith⟩
  exact (hcp.pow_right (n := r)).dvd_of_dvd_mul_left hd

theorem splice {a u d e m v : ℤ} {r : ℕ} (hu : 0 < u) (hou : Odd u)
    (hv : u*(2*m-e) - a*d = 2^r*v) :
    ∃ x y : ℤ, a*(d+2^r*x)+u*(e+2^r*y) = 2*u*m ∧
      0 ≤ x ∧ x < u ∧ |u*y| ≤ |v| + |a| *u := by
  have hga : (Int.gcd a u : ℤ) ∣ a := Int.gcd_dvd_left _ _
  have hgu : (Int.gcd a u : ℤ) ∣ u := Int.gcd_dvd_right _ _
  have hg : (Int.gcd a u : ℤ) ∣ v := by
    apply odd_divisor_power_cancel hou hgu
    rw [← hv]
    exact dvd_sub (dvd_mul_of_dvd_left hgu _) (dvd_mul_of_dvd_left hga _)
  obtain ⟨x,y,hxy,hx,hxu,hy⟩ := bounded_diophantine hu hg
  refine ⟨x,y,?_,hx,hxu,hy⟩
  calc
    a*(d+2^r*x)+u*(e+2^r*y) = a*d+u*e+2^r*(a*x+u*y) := by ring
    _ = 2*u*m := by rw [hxy, ← hv]; ring


end LeinsterSplice

namespace LeinsterSplice

 
theorem splice_in_box {a u d e m radius tolerance : ℤ} {r : ℕ}
    (hu : 0 < u) (hou : Odd u) (hur : u ≤ radius)
    (herror : |u*(2*m-e) - a*d| ≤ 2^r*u*tolerance)
    (htol : |a| + tolerance ≤ radius)
    (hcongr : (2^r : ℤ) ∣ u*(2*m-e) - a*d) :
    ∃ x y : ℤ, a*(d+2^r*x)+u*(e+2^r*y) = 2*u*m ∧
      |x| ≤ radius ∧ |y| ≤ radius := by
  obtain ⟨v,hv⟩ := hcongr
  obtain ⟨x,y,hxy,hx,hxu,hy⟩ := splice hu hou hv
  have hp : 0 < (2^r : ℤ) := by positivity
  have he : |v| ≤ u*tolerance := by
    rw [hv, abs_mul, abs_of_pos hp, mul_assoc] at herror
    exact le_of_mul_le_mul_left herror hp
  have hy' : u*|y| ≤ u*radius := by
    rw [abs_mul, abs_of_pos hu] at hy
    calc
      u*|y| ≤ |v| + |a| * u := hy
      _ ≤ u*tolerance + |a| * u := add_le_add_left he _
      _ = u*(|a| + tolerance) := by ring
      _ ≤ u*radius := mul_le_mul_of_nonneg_left htol hu.le
  exact ⟨x,y,hxy,by rw [abs_of_nonneg hx]; omega, le_of_mul_le_mul_left hy' hu⟩


end LeinsterSplice

namespace LeinsterSplice

open BigOperators

structure RealizedSums (M : ℕ) (d e : ℤ) where
  carrier : Type
  instGroup : Group carrier
  instFintype : Fintype carrier
  card_eq : Nat.card carrier = M
  sumD : letI := instGroup; letI := instFintype; (NormalOrderSum carrier : ℤ) = d
  sumE : letI := instGroup; letI := instFintype; (WeightedSquareCenter carrier : ℤ) = e

open scoped Classical in

 
theorem finite_witness_from_box
    {M u r : ℕ} {d e a radius tolerance : ℤ}
    (hu : 0 < u) (hou : Odd u)
    (hsigma : ((∑ p ∈ u.divisors, p : ℕ) : ℤ) = 2*a)
    (hbox : ∀ x y : ℤ, |x| ≤ radius → |y| ≤ radius →
      Nonempty (RealizedSums M (d+2^r*x) (e+2^r*y)))
    (hur : (u:ℤ) ≤ radius)
    (herror : |(u:ℤ)*(2*M-e) - a*d| ≤ 2^r*u*tolerance)
    (htol : |a| + tolerance ≤ radius)
    (hcongr : (2^r : ℤ) ∣ (u:ℤ)*(2*M-e) - a*d) :
    ∃ (G : Type) (grp : Group G) (fin : Fintype G),
      letI := grp; letI := fin
      M ≤ Fintype.card G ∧ (∑ N : {N : Subgroup G // N.Normal}, Nat.card N.1) = 2*Fintype.card G := by
  have houZ : Odd (u:ℤ) := by exact_mod_cast hou
  have huZ : 0 < (u:ℤ) := by exact_mod_cast hu
  obtain ⟨x,y,hxy,hx,hy⟩ := splice_in_box huZ houZ hur herror htol hcongr
  obtain ⟨W⟩ := hbox x y hx hy
  let B := W.carrier
  letI : Group B := W.instGroup
  letI : Fintype B := W.instFintype
  letI : NeZero u := ⟨hu.ne'⟩
  let G := B × DihedralGroup u
  refine ⟨G,inferInstance,inferInstance,?_,?_⟩
  · have hf : Fintype.card G = M*(2*u) := by
      unfold G
      rw [Fintype.card_prod,DihedralGroup.card,← Nat.card_eq_fintype_card,W.card_eq]
    rw [hf]
    exact Nat.le_mul_of_pos_right M (by omega)
  · have hcard : Fintype.card G = M*(2*u) := by
      unfold G
      rw [Fintype.card_prod,DihedralGroup.card,← Nat.card_eq_fintype_card,W.card_eq]
    have hf : NormalOrderSum G = 2*Fintype.card G := by
      rw [hcard]
      have hcast : (NormalOrderSum G : ℤ) = (2:ℤ)*(M*(2*u)) := by
        unfold G
        rw [normal_order_sum_product hou]
        push_cast
        rw [show (NormalOrderSum B : ℤ) = d+2^r*x from W.sumD,
          show (WeightedSquareCenter B : ℤ) = e+2^r*y from W.sumE]
        push_cast at hsigma
        rw [hsigma]
        linear_combination 2*hxy
      exact_mod_cast hcast
    unfold NormalOrderSum at hf
    rw [← hf]
    exact congrArg (fun I : Fintype {N : Subgroup G // N.Normal} =>
      (@Finset.univ _ I).sum (fun N => Nat.card N.1)) (Subsingleton.elim _ _)


end LeinsterSplice
namespace LeinsterSplice

open ArithmeticFunction BigOperators

open scoped Classical in
theorem finite_witness_from_ratio
    {M u r : ℕ} {d e a radius tolerance : ℤ} {T : ℝ}
    (hu : 0 < u) (hou : Odd u) (hT : 0 < T) (hd : 0 < d)
    (hsigma : ((∑ p ∈ u.divisors, p : ℕ) : ℤ) = 2*a)
    (hbox : ∀ x y : ℤ, |x| ≤ radius → |y| ≤ radius →
      Nonempty (RealizedSums M (d+2^r*x) (e+2^r*y)))
    (hur : (u:ℤ) ≤ radius) (htol : |a| + tolerance ≤ radius)
    (hcongr : (2^r : ℤ) ∣ (u:ℤ)*(2*M-e) - a*d)
    (hbound : (d:ℝ) ≤ 2*T*(2:ℝ)^r*(tolerance:ℝ))
    (herr : |((∑ p ∈ u.divisors, p : ℕ) : ℝ)/(u:ℝ) -
      2*(2*(M:ℝ)-(e:ℝ))/(d:ℝ)| ≤ T⁻¹) :
    ∃ (G : Type) (grp : Group G) (fin : Fintype G),
      letI := grp; letI := fin
      M ≤ Fintype.card G ∧ (∑ N : {N : Subgroup G // N.Normal}, Nat.card N.1) = 2*Fintype.card G := by
  apply finite_witness_from_box hu hou hsigma hbox hur _ htol hcongr
  have huR : 0 < (u:ℝ) := by exact_mod_cast hu
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hsigR := congrArg (fun z : ℤ => (z:ℝ)) hsigma
  push_cast at hsigR
  have hrewrite : ((u:ℝ)*(2*(M:ℝ)-(e:ℝ)) - (a:ℝ)*(d:ℝ)) =
      -((u:ℝ)*(d:ℝ)/2) * (((∑ p ∈ u.divisors, p : ℕ) : ℝ)/(u:ℝ) -
      2*(2*(M:ℝ)-(e:ℝ))/(d:ℝ)) := by
    push_cast
    rw [hsigR]
    field_simp
    ring
  have he := mul_le_mul_of_nonneg_left herr (show 0 ≤ (u:ℝ)*(d:ℝ)/2 by positivity)
  have hA : 0 ≤ (u:ℝ)*(d:ℝ)/2 := by positivity
  have hstep : |(u:ℝ)*(2*(M:ℝ)-(e:ℝ)) - (a:ℝ)*(d:ℝ)| ≤
      (2:ℝ)^r*(u:ℝ)*(tolerance:ℝ) := by
    rw [hrewrite,abs_mul,abs_neg,abs_of_nonneg hA]
    refine he.trans ?_
    have hm := mul_le_mul_of_nonneg_right hbound (show 0 ≤ (u:ℝ)/2/T by positivity)
    convert hm using 1 <;> field_simp <;> ring
  exact_mod_cast hstep

theorem sigma_half_abs_le_square {u : ℕ} {a : ℤ}
    (h : (sigma 1 u : ℤ) = 2*a) : |a| ≤ (u:ℤ)^2 := by
  have hs : sigma 1 u ≤ u^2 := sigma_le_pow_succ _ _
  have hsz : (sigma 1 u : ℤ) ≤ (u:ℤ)^2 := by exact_mod_cast hs
  have haa : 0 ≤ a := by omega
  rw [abs_of_nonneg haa]
  omega


end LeinsterSplice

namespace LeinsterSplice

open ArithmeticFunction BigOperators

structure BoxPackage (N L₀ : ℕ) (R₀ C : ℝ) (k : ℕ) where
  M : ℕ
  r : ℕ
  L : ℕ
  d : ℤ
  e : ℤ
  radius : ℤ
  tolerance : ℤ
  card_ge : N ≤ M
  precision_ge : L₀ ≤ L
  precision_congr : r < L
  d_pos : 0 < d
  d_odd : Odd d
  ratio_lower : R₀ ≤ 2*(2*(M:ℝ)-(e:ℝ))/(d:ℝ)
  ratio_upper : 2*(2*(M:ℝ)-(e:ℝ))/(d:ℝ) < 2
  tolerance_pos : 0 ≤ tolerance
  ratio_precision : (d:ℝ) ≤ 2*(2:ℝ)^L*(2:ℝ)^r*(tolerance:ℝ)
  u_room : C*((2:ℝ)^L)^k ≤ (radius:ℝ)
  a_room : (C*((2:ℝ)^L)^k)^2 + (tolerance:ℝ) ≤ (radius:ℝ)
  realize : ∀ x y : ℤ, |x| ≤ radius → |y| ≤ radius →
    Nonempty (RealizedSums M (d+2^r*x) (e+2^r*y))

open scoped Classical in
set_option maxHeartbeats 1200000 in
theorem unbounded_from_quantitative_boxes
    {C : ℝ} {E : ℕ} (hC : 0 < C) (hAP : LeastPrimePowerBound C E)
    {x₀ : ℝ} (hx₀ : 2 ≤ x₀) {K : ℕ} (hI : GreedyPrimeInput x₀ K)
    (boxes : ∀ N L₀ : ℕ, ∀ R₀ C' : ℝ, R₀ < 2 → 0 < C' →
      Nonempty (BoxPackage N L₀ R₀ C' (2*K+2*E+2))) :
    ¬ ∃ n : ℕ, ∀ (G : Type) [Group G] [Fintype G],
      (∑ H : {H : Subgroup G // H.Normal}, Nat.card H) = 2 * Fintype.card G →
      Fintype.card G < n := by
  rintro ⟨N,hN⟩
  obtain ⟨R₀,hR₀,C',hC',L₀,_,hR⟩ := odd_ratio_quantitative hC hAP hx₀ hI
  obtain ⟨B⟩ := boxes N L₀ R₀ C' hR₀ hC'
  let R := 2*(2*(B.M:ℝ)-(B.e:ℝ))/(B.d:ℝ)
  obtain ⟨u,a,hu0,huo,husz,hsigma,hcongr,herr⟩ :=
    hR R (2*(B.M:ℤ)-B.e) B.d B.L B.ratio_lower B.ratio_upper B.d_odd B.precision_ge
  have huRoom : (u:ℤ) ≤ B.radius := by exact_mod_cast husz.trans B.u_room
  have haRoom : |a|+B.tolerance ≤ B.radius := by
    have ha : (|a|:ℝ) ≤ (u:ℝ)^2 := by exact_mod_cast sigma_half_abs_le_square hsigma
    have hu2 := pow_le_pow_left₀ (show 0 ≤ (u:ℝ) by positivity) husz 2
    have hstep := add_le_add_left (ha.trans hu2) (B.tolerance:ℝ)
    exact_mod_cast hstep.trans B.a_room
  have hSig : ((∑ p ∈ u.divisors, p : ℕ) : ℤ) = 2*a := by
    rwa [sigma_one_apply] at hsigma
  have hcongr' : (2^B.r:ℤ) ∣ (u:ℤ)*(2*(B.M:ℤ)-B.e)-a*B.d := by
    have hle : B.r ≤ B.L-1 := by have := B.precision_congr; omega
    exact (pow_dvd_pow (2:ℤ) hle).trans hcongr
  have herr' : |((∑ p ∈ u.divisors, p : ℕ) : ℝ)/(u:ℝ)-R| ≤ ((2:ℝ)^B.L)⁻¹ := by
    rwa [sigma_one_apply] at herr
  obtain ⟨G,g,f,hG,hfin⟩ := finite_witness_from_ratio hu0 huo (by positivity) B.d_pos hSig
    B.realize huRoom haRoom hcongr' B.ratio_precision herr'
  letI := g
  letI := f
  exact (not_lt_of_ge (B.card_ge.trans hG)) (hN G hfin)


end LeinsterSplice

namespace LeinsterSplice


 
theorem quantitative_box_of_dyadic_bounds
    {N L₀ A B J k M r : ℕ} {R₀ C : ℝ} {d e : ℤ}
    (hM : N ≤ M) (hB : 1 ≤ B) (hL₀ : L₀ ≤ (J+8)*B) (hr : r < (J+8)*B)
    (hdpos : 0 < d) (hodd : Odd d) (hd : (d:ℝ) ≤ (2:ℝ)^(A+J*B))
    (hRlo : R₀ ≤ 2*(2*(M:ℝ)-(e:ℝ))/(d:ℝ))
    (hRhi : 2*(2*(M:ℝ)-(e:ℝ))/(d:ℝ) < 2)
    {c : ℕ} (hC : 0 < C) (hc : C ≤ (2:ℝ)^c)
    (hsize : 7*B + 2*(c+(J+8)*B*k) ≤ A)
    (hreal : ∀ x y : ℤ, |x| ≤ 2^(A-6*B) → |y| ≤ 2^(A-6*B) →
      Nonempty (RealizedSums M (d+2^r*x) (e+2^r*y))) :
    Nonempty (BoxPackage N L₀ R₀ C k) := by
  let L := (J+8)*B
  let S := A-7*B
  let R := A-6*B
  have hS : S+7*B=A := by dsimp [S]; omega
  have hR : S+1≤R := by dsimp [S,R]; omega
  have hBound : 2*(c+L*k) ≤ S := by change 2*(c+(J+8)*B*k) ≤ A-7*B; omega
  have hcL : C*((2:ℝ)^L)^k ≤ (2:ℝ)^(c+L*k) := by
    calc
      C*((2:ℝ)^L)^k ≤ (2:ℝ)^c*((2:ℝ)^L)^k := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (2:ℝ)^(c+L*k) := by rw [pow_add, pow_mul (2:ℝ) L k]
  have hcLp : 0 ≤ C*((2:ℝ)^L)^k := by positivity
  have hq : (C*((2:ℝ)^L)^k)^2 ≤ (2:ℝ)^S := by
    calc
      (C*((2:ℝ)^L)^k)^2 ≤ ((2:ℝ)^(c+L*k))^2 := pow_le_pow_left₀ hcLp hcL 2
      _ = (2:ℝ)^((c+L*k)*2) := by rw [pow_mul]
      _ ≤ (2:ℝ)^S := pow_le_pow_right₀ (by norm_num) (by omega)
  have hst : (2:ℝ)^S+(2:ℝ)^S ≤ (2:ℝ)^R := by
    calc
      (2:ℝ)^S+(2:ℝ)^S = (2:ℝ)^(S+1) := by rw [pow_succ]; ring
      _ ≤ (2:ℝ)^R := pow_le_pow_right₀ (by norm_num) hR
  refine ⟨⟨M,r,L,d,e,(2:ℤ)^R,(2:ℤ)^S,hM,hL₀,hr,hdpos,hodd,hRlo,hRhi,
    by positivity,?_,?_,?_,hreal⟩⟩
  · push_cast
    have hpow : A+J*B ≤ L+S := by
      dsimp [L]
      rw [Nat.add_mul]
      omega
    calc
      (d:ℝ) ≤ (2:ℝ)^(L+S) := hd.trans (pow_le_pow_right₀ (by norm_num) hpow)
      _ = (2:ℝ)^L*(2:ℝ)^S := pow_add _ _ _
      _ ≤ 2*(2:ℝ)^L*(2:ℝ)^r*(2:ℝ)^S := by
        have hh := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := r)
        have ht : (1:ℝ) ≤ 2*(2:ℝ)^r := by linarith
        calc
          (2:ℝ)^L*(2:ℝ)^S = 1 * ((2:ℝ)^L*(2:ℝ)^S) := (one_mul _).symm
          _ ≤ (2*(2:ℝ)^r) * ((2:ℝ)^L*(2:ℝ)^S) :=
            mul_le_mul_of_nonneg_right ht (by positivity)
          _ = 2*(2:ℝ)^L*(2:ℝ)^r*(2:ℝ)^S := by ring
  · push_cast
    exact hcL.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · push_cast
    exact (add_le_add_left hq _).trans hst


end LeinsterSplice
