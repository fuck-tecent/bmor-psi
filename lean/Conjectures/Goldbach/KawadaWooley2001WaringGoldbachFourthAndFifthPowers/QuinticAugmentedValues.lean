import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticWeylDichotomy
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticMinorIntegral
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticFirstRepeated

namespace KawadaWooley.QuinticAugmented
open Filter Finset MeasureTheory QuinticWeight QuinticMonomial
open QuarticRanges (dyadic cardinality)
open KawadaQuinticIntegral KawadaQuinticMoments
open AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

def block (Q x : ℝ) := fifth (dyadic Q) x

theorem eq_sum {Q : ℝ} (hQ : 0 ≤ Q) (x : ℝ) : block Q x =
    ∑ n∈Ioc ⌊Q⌋₊ (⌊Q⌋₊+QuarticFirstRepeated.L Q),
      AnalyticNumberTheory.ExponentialSums.e (x*(n:ℝ)^5) := by
  simp [QuarticFirstRepeated.ends hQ,block,fifth,genExpSum,dyadic,
    AnalyticNumberTheory.ExponentialSums.e,AnalyticNumberTheory.AdditiveNumberTheory.e]

theorem block_norm (Q x : ℝ) : ‖block Q x‖ ≤ cardinality Q := by
  unfold block fifth genExpSum cardinality
  exact (norm_sum_le _ _).trans_eq (by simp [norm_e])

private theorem correction_lower (p e : ℕ) (hp : p.Prime) :
    (p:ℝ)^(-(3/10:ℝ)*e) ≤ correction p e := by
  have h1 : 1≤(p:ℝ) := by exact_mod_cast hp.one_le
  have he := Nat.cast_nonneg (α:=ℝ) e
  unfold correction
  split_ifs with h₀ h₁
  · exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
  · have h : 1≤(e:ℝ) := by exact_mod_cast (show 1≤e by omega)
    have hu := Real.rpow_le_rpow_of_exponent_le h1 (show -(3/10:ℝ)*(e:ℝ)≤-(3/10) by linarith)
    linarith only [hu,Real.rpow_nonneg (Nat.cast_nonneg p) (-(3/10):ℝ)]
  · have h : 2≤(e:ℝ) := by exact_mod_cast (show 2≤e by omega)
    have hr : 2≤((e % 5 : ℕ):ℝ) := by exact_mod_cast (show 2≤e % 5 by omega)
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

theorem weight_lower {q : ℕ} (hq : 0<q) : (q:ℝ)^(-(1/2):ℝ) ≤ w5 q := by
  have hqr : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  rw [w5,Nat.prod_factorization_eq_prod_primeFactors]
  have hprod := Nat.multiplicative_factorization (fun n : ℕ => (n:ℝ)^(-(3/10):ℝ))
    (fun x y _ => by rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]) (by simp) hq.ne'
  rw [Nat.prod_factorization_eq_prod_primeFactors] at hprod
  have he : (q:ℝ)^(-(3/10):ℝ) ≤ ∏ p∈q.primeFactors, correction p (q.factorization p) := by
    rw [hprod]
    refine prod_le_prod₀ (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) fun p h => ?_
    rw [Nat.cast_pow,←Real.rpow_natCast_mul (Nat.cast_nonneg p)]
    convert correction_lower p (q.factorization p) (Nat.prime_of_mem_primeFactors h) using 2
    ring
  calc _ = (q:ℝ)^(-(1/5):ℝ)*(q:ℝ)^(-(3/10):ℝ) := by rw [←Real.rpow_add hqr];norm_num
       _ ≤ _ := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hqr.le _)

theorem secondary :
    ∃ E : ℝ, 0 < E ∧ ∀ {P Q x : ℝ} {a q : ℕ}, 25600 ≤ P → 1 ≤ Q → Q ≤ P → P^(4/5:ℝ) ≤ Q → 0 < q → a.Coprime q →
      (q:ℝ)*(1+|x-(a:ℝ)/q| * P^5) < P^(5/16:ℝ) →
      ‖block Q x‖ ≤ E*w5 q*Q := by
  obtain ⟨D,hD,hd⟩ := major_estimate (show (0:ℝ)<1/16 by norm_num)
  refine ⟨20+D,by linarith,?_⟩
  intro P Q x a q hP hQ hQp hPQ hq hcop h
  have hp1 : 1 ≤ P := by linarith
  have hp : 0 < P := by linarith
  have hr : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hr1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have : NeZero q := ⟨hq.ne'⟩
  let β := x-(a:ℝ)/q
  have hroot : P^(5/16:ℝ) ≤ P/160 := by
    apply (Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num : (5/16:ℝ) ≤ 1/2)).trans
    rw [←Real.sqrt_eq_rpow]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<160)).2
    have ht : 160 ≤ Real.sqrt P := Real.le_sqrt_of_sq_le (by nlinarith)
    nlinarith [Real.sq_sqrt hp.le]
  have hdiff : |β| *P^5*(q:ℝ) ≤ P^(5/16:ℝ) := by dsimp [β]; linarith only [h,hr]
  have hsmall : |β| *Q^4*q ≤ 1/160 := by
    apply le_of_mul_le_mul_right (a := P) _ hp
    calc _ ≤ |β| *P^4*q*P := by gcongr
         _ = |β| *P^5*q := by ring
         _ ≤ _ := hdiff.trans (by linarith only [hroot])
  have hqpow : (q:ℝ) ≤ P^(5/16:ℝ) := by
    exact (le_mul_of_one_le_right hr.le (le_add_of_nonneg_right (by positivity) : 1 ≤ 1+|x-(a:ℝ)/q| *P^5)).trans h.le
  have hqQ : (q:ℝ) ≤ w5 q*Q := by
    have hh : (q:ℝ)^(3/2:ℝ) ≤ Q := calc
      _ ≤ (P^(5/16:ℝ))^(3/2:ℝ) := Real.rpow_le_rpow hr.le hqpow (by norm_num)
      _ = P^((5/16:ℝ)*(3/2)) := (Real.rpow_mul hp.le _ _).symm
      _ ≤ Q := (Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num : (5/16:ℝ)*(3/2) ≤ 4/5)).trans hPQ
    calc (q:ℝ) = (q:ℝ)^(-(1/2):ℝ)*(q:ℝ)^(3/2:ℝ) := by rw [←Real.rpow_add hr]; norm_num
         _ ≤ w5 q*Q := mul_le_mul (weight_lower hq) hh (by positivity) (w5_nonneg _)
  have he := hd a ⌊Q⌋₊ (QuarticFirstRepeated.L Q) Q β hcop (by linarith) (Nat.lt_floor_add_one Q).le
    (by rw [QuarticFirstRepeated.ends (by linarith)]; exact Nat.floor_le (by linarith)) hsmall
  rw [show (a:ℝ)/q+β=x by dsimp [β];ring,←eq_sum (by linarith : 0≤Q)] at he
  norm_num at he
  have ht : 20*w5 q*Q/(1+|β| *Q^5) ≤ 20*w5 q*Q :=
    div_le_self (by have := w5_nonneg q; positivity) (le_add_of_nonneg_right (by positivity))
  change ‖block Q x‖ ≤ (20+D)*w5 q*Q
  linarith only [he,ht,mul_le_mul_of_nonneg_left hqQ hD.le]

theorem dichotomy :
    ∃ C : ℝ, 0 < C ∧ ∀ {P : ℝ}, 1 ≤ P → ∀ (j : Fin 9) (x : ℝ), x ∈ Set.Icc (0:ℝ) 1 →
      ‖block (rangeSize P (j.val+1)) x‖ ≤ C*rangeSize P (j.val+1)*P^(-(1/72):ℝ) ∨
        ∃ a q : ℕ, 0 < q ∧ a.Coprime q ∧ a ≤ 2*q ∧
          (q:ℝ)*(1+|x-(a:ℝ)/q| *(rangeSize P (j.val+1))^5) < (rangeSize P (j.val+1))^(5/16:ℝ) ∧
          ‖block (rangeSize P (j.val+1)) x‖ ≤ C*w5 q*rangeSize P (j.val+1)/(1+|x-(a:ℝ)/q| *(rangeSize P (j.val+1))^5) := by
  obtain ⟨C,hC,h⟩ := quintic_dichotomy (show (0:ℝ)<1/1024 by norm_num)
  refine ⟨C,hC,?_⟩
  intro P hp j x hx
  have hp0 := zero_lt_one.trans_le hp
  let Q := rangeSize P (j.val+1)
  have hQ : 1 ≤ Q := Real.one_le_rpow hp (by fin_cases j <;> norm_num [rangeExponent])
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have hd := h (A := ⌊Q⌋₊) (L := QuarticFirstRepeated.L Q) hQ hx.1 (Nat.lt_floor_add_one Q).le
      (by rw [QuarticFirstRepeated.ends hQ0.le];exact Nat.floor_le (by linarith))
  rw [←eq_sum hQ0.le] at hd
  rcases hd with hm | ⟨a,q,hq,hcop,harc,hlarge⟩
  · left
    have hu : Q^(15/16+1/1024:ℝ) ≤ Q*P^(-(1/72):ℝ) := by
      change (P^rangeExponent (j.val+1))^_ ≤ P^rangeExponent (j.val+1)*_
      rw [←Real.rpow_mul hp0.le,←Real.rpow_add hp0]
      exact Real.rpow_le_rpow_of_exponent_le hp (by fin_cases j <;> norm_num [rangeExponent])
    exact hm.trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hu hC.le)
  · right
    have hr : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
    have hr1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
    let β := x-(a:ℝ)/q
    have hpQ : Q^(5/16:ℝ) ≤ Q^5 := by
      rw [←Real.rpow_natCast Q 5];exact Real.rpow_le_rpow_of_exponent_le hQ (by norm_num)
    have hclose : |β| ≤ 1 := by
      apply le_of_mul_le_mul_right (a := Q^5) _ (pow_pos hQ0 _)
      have hh := mul_le_mul_of_nonneg_right hr1 (show 0≤1+|β| *Q^5 by positivity)
      change (q:ℝ)*(1+|β| *Q^5) < _ at harc
      nlinarith only [hh,harc,hpQ]
    have ha : a ≤ 2*q := by
      have hh : (a:ℝ)/q ≤ 2 := by dsimp [β] at hclose; linarith only [(abs_le.mp hclose).1,hx.2]
      exact_mod_cast (div_le_iff₀ hr).mp hh
    exact ⟨a,q,hq,hcop,ha,harc,hlarge⟩


end
end KawadaWooley.QuinticAugmented
