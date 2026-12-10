import Mathlib

open Finset

private def mu (n : ℕ) : ℝ := ArithmeticFunction.moebius n
private def phi (n : ℕ) : ℝ := n.totient
private def P (d n : ℕ) : ℝ := if d ∣ n then d else 0
private noncomputable def C (r n : ℕ) : ℝ := ∑ d ∈ r.divisors, mu (r/d)*P d n

private lemma gcdfilter (a b : ℕ) (ha : 0 < a) :
    (a.gcd b).divisors = a.divisors.filter (fun t => t ∣ b) := by
  ext t
  simp [Nat.mem_divisors,Nat.dvd_gcd_iff,ha.ne',(Nat.gcd_pos_of_pos_left b ha).ne']

private lemma sum_moebius_divisors (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) = if m = 1 then 1 else 0 := by
  have hm0 : m ≠ 0 := by omega
  have hconv : ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)
      = ∑ x ∈ m.divisorsAntidiagonal,
          ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) x.fst) *
            ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) x.snd) := by
    refine Finset.sum_nbij (fun d => (d, Nat.div m d)) ?_ ?_ ?_ ?_
    · intro d hd
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      rw [Nat.mem_divisorsAntidiagonal]
      exact ⟨Nat.mul_div_cancel' hdvd, hm0⟩
    · intro d1 _ d2 _ h
      exact congrArg Prod.fst h
    · intro x hx
      rcases x with ⟨a, b⟩
      have hx' : (a, b) ∈ m.divisorsAntidiagonal := Finset.mem_coe.mp hx
      rw [Nat.mem_divisorsAntidiagonal] at hx'
      have ha : 0 < a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        subst ha0
        rw [zero_mul] at hx'
        omega
      refine ⟨a, Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨⟨b, hx'.1.symm⟩, hm0⟩), ?_⟩
      have hx'' : a * b = m := by simpa using hx'.1
      have hb' : Nat.div (a * b) a = b := Nat.mul_div_cancel_left b ha
      change (a,m.div a) = (a,b)
      rw [← hx'', hb']
    · intro d hd
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have h1 : 0 < Nat.div m d := Nat.div_pos (Nat.le_of_dvd hm hdvd) hdpos
      dsimp only [Prod.fst, Prod.snd]
      have hz : ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) (Nat.div m d)) = 1 := by
        rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne (by omega)]
        simp
      rw [hz, mul_one, ArithmeticFunction.intCoe_apply]
  rw [hconv, ← ArithmeticFunction.mul_apply, ArithmeticFunction.coe_moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]


private lemma collapse (r t : ℕ) (hr : 0 < r) (ht : 0 < t) :
    ∑ d ∈ r.divisors, (if t ∣ d then mu (r/d) else 0) = if r=t then 1 else 0 := by
  classical
  by_cases htr : t ∣ r
  · have hv : 0 < r/t := Nat.div_pos (Nat.le_of_dvd hr htr) ht
    have hset : (r.divisors.filter (fun j => j ∣ r/t)) = (r/t).divisors := by
      ext j
      simp only [mem_filter,Nat.mem_divisors]
      constructor
      · exact fun h => ⟨h.2,hv.ne'⟩
      · exact fun h => ⟨⟨h.1.trans (Nat.div_dvd_of_dvd htr), hr.ne'⟩,h.1⟩
    rw [← Nat.sum_div_divisors r (fun j => if t ∣ j then mu (r/j) else 0)]
    calc
      _ = ∑ j ∈ r.divisors, (if j ∣ r/t then mu j else 0) := by
        refine sum_congr rfl fun j hj => ?_
        have hjr := (Nat.mem_divisors.mp hj).1
        have eqv : t ∣ r/j ↔ j ∣ r/t := by
          rw [Nat.dvd_div_iff_mul_dvd hjr,Nat.dvd_div_iff_mul_dvd htr,mul_comm]
        simp only [eqv,Nat.div_div_self hjr hr.ne']
      _ = _ := by
        rw [← sum_filter,hset]
        have hm := sum_moebius_divisors (r/t) hv
        have iff1 : r/t=1 ↔ r=t := by
          have H := Nat.mul_div_cancel' htr
          constructor
          · intro hh
            simpa [hh] using H.symm
          · rintro rfl
            exact Nat.div_self ht
        simpa only [mu,iff1] using hm
  · rw [sum_eq_zero]
    · have hne : r ≠ t := by rintro rfl; exact htr dvd_rfl
      simp [hne]
    · intro j hj
      exact ite_eq_right fun h => htr (h.trans (Nat.mem_divisors.mp hj).1)

private lemma pairP (d e Q : ℕ) (_hQ : 0 < Q) (hdQ : d ∣ Q) (heQ : e ∣ Q) :
    ∑ n ∈ Icc 1 Q, P d n*P e n = (Q:ℝ)*(d.gcd e) := by
  have hl := Nat.lcm_dvd hdQ heQ
  have hc : ((Icc 1 Q).filter (fun n => d.lcm e ∣ n)).card = Q/(d.lcm e) := by
    rw [← Nat.card_multiples' Q (d.lcm e)]
    congr 1
    ext n
    simp only [mem_filter,mem_Icc,mem_range]
    omega
  have heq (n : ℕ) : P d n*P e n = if d.lcm e ∣ n then (d:ℝ)*e else 0 := by
    simp only [P,Nat.lcm_dvd_iff]
    split_ifs <;> simp_all
  simp_rw [heq]
  rw [← sum_filter,sum_const,hc,nsmul_eq_mul]
  have H1 : ((Q/(d.lcm e):ℕ):ℝ)*(d.lcm e:ℕ) = Q := by exact_mod_cast Nat.div_mul_cancel hl
  have H2 : ((d.gcd e:ℕ):ℝ)*(d.lcm e:ℕ) = (d:ℝ)*e := by exact_mod_cast Nat.gcd_mul_lcm d e
  rw [← H2,← H1]
  ring

private lemma gcdmu (d s : ℕ) (hd : 0 < d) (hs : 0 < s) :
    ∑ e ∈ s.divisors, mu (s/e)*(d.gcd e:ℕ) = if s ∣ d then phi s else 0 := by
  have gg (e : ℕ) : ((d.gcd e:ℕ):ℝ) = ∑ t ∈ d.divisors, if t ∣ e then phi t else 0 := by
    rw [← sum_filter,← gcdfilter d e hd]
    unfold phi
    exact_mod_cast (Nat.sum_totient (d.gcd e)).symm
  simp_rw [gg,Finset.mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ t ∈ d.divisors, phi t*(if s=t then 1 else 0) := by
      refine sum_congr rfl fun t ht => ?_
      rw [← collapse s t hs (Nat.pos_of_mem_divisors ht),mul_sum]
      refine sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    _ = _ := by
      simp [mul_ite,Nat.mem_divisors,hd.ne']

private lemma orthC (r s Q : ℕ) (hr : 0 < r) (hs : 0 < s) (hQ : 0 < Q)
    (hrQ : r ∣ Q) (hsQ : s ∣ Q) :
    ∑ n ∈ Icc 1 Q, C r n*C s n = if r=s then (Q:ℝ)*phi r else 0 := by
  classical
  let T := Icc 1 Q
  have hp (d : ℕ) (hd : d ∈ r.divisors) :
      ∑ n ∈ T, P d n*C s n = (Q:ℝ)*(if s ∣ d then phi s else 0) := by
    simp only [C,mul_sum]
    rw [sum_comm,← gcdmu d s (Nat.pos_of_mem_divisors hd) hs,mul_sum]
    refine sum_congr rfl fun e he => ?_
    rw [mul_left_comm (Q:ℝ),← pairP d e Q hQ ((Nat.mem_divisors.mp hd).1.trans hrQ)
      ((Nat.mem_divisors.mp he).1.trans hsQ),mul_sum]
    refine sum_congr rfl fun n _ => ?_
    ring
  change ∑ n ∈ T, C r n*C s n = _
  conv_lhs => arg 2; intro n; rw [C,sum_mul]
  rw [sum_comm]
  calc
    _ = ((Q:ℝ)*phi s)*(∑ d ∈ r.divisors, if s ∣ d then mu (r/d) else 0) := by
      rw [mul_sum]
      refine sum_congr rfl fun d hd => ?_
      simp_rw [mul_assoc]
      rw [← mul_sum,hp d hd]
      split_ifs <;> ring
    _ = _ := by rw [collapse r s hr hs]; split_ifs with h <;> simp_all
-- Squarefree totient budget from Conjectures.Goldbach.WindowThinBasis.
namespace GoldbachShortWindow

/-! ### Subsection 5.2: Elementary Euler-product bounds on squarefree sums -/

theorem sum_telescoping_inv_mul_pred (Q : ℕ) :
    (∑ k ∈ Finset.Icc 2 Q, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) ≤ 1 := by
  induction Q with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · by_cases hm1 : m = 1
      · subst hm1; norm_num
      · have hm2 : 2 ≤ m := by omega
        have hsplit : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc 2 m := by simp
        have hexact : ∀ N : ℕ, 1 ≤ N →
            (∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) = 1 - 1 / (N : ℝ) := by
          intro N
          induction N with
          | zero => intro h; omega
          | succ r ihr =>
            intro hr
            by_cases hr0 : r = 0
            · subst hr0; simp
            · have hr1 : 1 ≤ r := by omega
              have hs : Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hn : r + 1 ∉ Finset.Icc 2 r := by simp
              rw [hs, Finset.sum_insert hn, ihr hr1]
              have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr0
              have hr1R : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              push_cast
              field_simp [hrR]
              ring
        rw [hexact (m + 1) (by omega)]
        have hpos : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
        linarith

theorem sqfree_mult_sum_le_exp (Q : ℕ) (_hQ : 1 ≤ Q)
    (c : ℕ → ℝ) (hc0 : ∀ p, 0 ≤ c p) :
    (∑ d ∈ Finset.Icc 1 Q, if Squarefree d then ∏ p ∈ d.primeFactors, c p else 0) ≤
      Real.exp (∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, c p) := by
  let f : ArithmeticFunction ℝ :=
    ⟨fun d => if d = 0 then 0 else if Squarefree d then ∏ p ∈ d.primeFactors, c p else 0,
      by simp⟩
  have hf_eq : (∑ d ∈ Finset.Icc 1 Q, if Squarefree d then ∏ p ∈ d.primeFactors, c p else 0) =
      ∑ d ∈ Finset.Icc 1 Q, f d := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
    simp [f, hd0]
  rw [hf_eq]
  have hf_nonneg (d : ℕ) : 0 ≤ f d := by
    dsimp [f]
    split_ifs with h0 hs
    · exact le_rfl
    · exact Finset.prod_nonneg fun p _ => hc0 p
    · exact le_rfl
  have hf_mult : ArithmeticFunction.IsMultiplicative f := by
    refine ⟨by simp [f], fun {a b} hab => ?_⟩
    rcases eq_or_ne a 0 with rfl | ha
    · simp [f]
    rcases eq_or_ne b 0 with rfl | hb
    · simp [f]
    have hsf : Squarefree (a * b) ↔ Squarefree a ∧ Squarefree b := Nat.squarefree_mul hab
    have hdisj : Disjoint a.primeFactors b.primeFactors := hab.disjoint_primeFactors
    simp only [f, ArithmeticFunction.coe_mk, mul_ne_zero ha hb, ha, hb, ite_false]
    by_cases h1 : Squarefree a <;> by_cases h2 : Squarefree b
    · rw [ite_eq_left (hsf.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2,
        Nat.primeFactors_mul ha hb, Finset.prod_union hdisj]
    · simp [hsf, h1, h2]
    · simp [hsf, h1, h2]
    · simp [hsf, h1, h2]
  let A : ArithmeticFunction ℝ := f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  have hA_mult : ArithmeticFunction.IsMultiplicative A :=
    hf_mult.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have hA_eq (m : ℕ) : A m = ∑ d ∈ m.divisors, f d := ArithmeticFunction.coe_mul_zeta_apply
  let M := Q.factorial
  have hM : 0 < M := Nat.factorial_pos Q
  have hsub : Finset.Icc 1 Q ⊆ M.divisors := fun i hi => Nat.mem_divisors.mpr ⟨Nat.dvd_factorial (mem_Icc.mp hi).1 (mem_Icc.mp hi).2,hM.ne'⟩
  have hprod := hA_mult.multiplicative_factorization A hM.ne'
  rw [hA_eq] at hprod
  have hApow (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) : A (p ^ k) = 1 + c p := by
    rw [hA_eq, Nat.sum_divisors_prime_pow hp]
    have hsplit : ∑ i ∈ Finset.range (k + 1), f (p ^ i) = f (p ^ 0) + f (p ^ 1) := by
      have h2 : ({0, 1} : Finset ℕ) ⊆ Finset.range (k + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
        omega
      symm
      rw [show f (p ^ 0) + f (p ^ 1) = ∑ i ∈ ({0, 1} : Finset ℕ), f (p ^ i) by simp]
      refine Finset.sum_subset h2 fun i hi hnot => ?_
      have hi2 : 2 ≤ i := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        omega
      have hns : ¬ Squarefree (p ^ i) := by
        intro hsf
        have hsq : p * p ∣ p ^ i := by
          rw [← pow_two]
          exact pow_dvd_pow p hi2
        exact hp.ne_one (Nat.isUnit_iff.mp (hsf p hsq))
      simp [f, hns]
    rw [hsplit]
    have hf0 : f (p ^ 0) = 1 := by simp [f]
    have hf1 : f (p ^ 1) = c p := by
      simp [f, hp.ne_zero, hp.squarefree, hp.primeFactors]
    rw [hf0, hf1]
  have hsupp_sub : M.factorization.support ⊆ (Finset.Icc 1 Q).filter Nat.Prime := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (M.support_factorization ▸ hp)
    have hdvd : p ∣ Q.factorial := Nat.dvd_of_mem_primeFactors (M.support_factorization ▸ hp)
    have hle : p ≤ Q := (hprime.dvd_factorial).mp hdvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.pos, hle⟩, hprime⟩
  calc
    (∑ d ∈ Finset.Icc 1 Q, f d) ≤ ∑ d ∈ M.divisors, f d :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => hf_nonneg d
    _ = ∏ p ∈ M.factorization.support, A (p ^ M.factorization p) := by
      rw [hprod, Finsupp.prod]
    _ = ∏ p ∈ M.factorization.support, (1 + c p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors (M.support_factorization ▸ hp)
      have hk : 1 ≤ M.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      exact hApow p (M.factorization p) hprime hk
    _ ≤ ∏ p ∈ M.factorization.support, Real.exp (c p) := by
      refine Finset.prod_le_prod₀ (fun p _ => by linarith [hc0 p]) fun p _ => ?_
      linarith [Real.add_one_le_exp (c p)]
    _ = Real.exp (∑ p ∈ M.factorization.support, c p) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, c p) :=
      Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg hsupp_sub fun p _ _ => hc0 p)

theorem sqfree_totient_eq_prod {q : ℕ} (hq : 0 < q) (hsf : Squarefree q) :
    (q.totient : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
  have h1 := Nat.totient_eq_prod_factorization hq.ne'
  have h2 : q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
    rw [h1, Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hfac1 : q.factorization p = 1 := by
      have hge1 : 1 ≤ q.factorization p := hprime.dvd_iff_one_le_factorization hq.ne' |>.mp hdvd
      have hle1 : q.factorization p ≤ 1 := by
        by_contra hgt
        have h2dvd : p * p ∣ q := by
          rw [← pow_two]
          exact (pow_dvd_pow p (by omega : 2 ≤ q.factorization p)).trans
            (Nat.ordProj_dvd q p)
        exact hprime.ne_one (Nat.isUnit_iff.mp (hsf p h2dvd))
      omega
    rw [hfac1]
    simp
  rw [h2, Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hprime := Nat.prime_of_mem_primeFactors hp
  rw [Nat.cast_sub hprime.pos, Nat.cast_one]

theorem sqfree_div_totient_eq_sum {q : ℕ} (hq : 0 < q) (hsf : Squarefree q) :
    (q : ℝ) / (q.totient : ℝ) =
      ∑ d ∈ q.divisors, if Squarefree d then 1 / (d.totient : ℝ) else 0 := by
  let g : ArithmeticFunction ℝ :=
    ⟨fun d => if d = 0 then 0 else if Squarefree d then 1 / (d.totient : ℝ) else 0, by simp⟩
  have hg_mult : ArithmeticFunction.IsMultiplicative g := by
    refine ⟨by simp [g], fun {a b} hab => ?_⟩
    rcases eq_or_ne a 0 with rfl | ha
    · simp [g]
    rcases eq_or_ne b 0 with rfl | hb
    · simp [g]
    have hsfm : Squarefree (a * b) ↔ Squarefree a ∧ Squarefree b := Nat.squarefree_mul hab
    simp only [g, ArithmeticFunction.coe_mk, mul_ne_zero ha hb, ha, hb, ite_false]
    by_cases h1 : Squarefree a <;> by_cases h2 : Squarefree b
    · rw [ite_eq_left (hsfm.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2,
        Nat.totient_mul hab, Nat.cast_mul]
      ring
    · simp [hsfm, h1, h2]
    · simp [hsfm, h1, h2]
    · simp [hsfm, h1, h2]
  let A : ArithmeticFunction ℝ := g * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  have hA_mult : ArithmeticFunction.IsMultiplicative A :=
    hg_mult.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have hA_eq (m : ℕ) : A m = ∑ d ∈ m.divisors, g d := ArithmeticFunction.coe_mul_zeta_apply
  have hprod := hA_mult.multiplicative_factorization A hq.ne'
  rw [hA_eq] at hprod
  have hrhs : (∑ d ∈ q.divisors, if Squarefree d then 1 / (d.totient : ℝ) else 0) =
      ∑ d ∈ q.divisors, g d := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    simp [g, hd0]
  rw [hrhs, hprod, Finsupp.prod, Nat.support_factorization]
  have hqprod : (q : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsf]
    rw [Nat.cast_prod]
  rw [hqprod, sqfree_totient_eq_prod hq hsf, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hfac1 : q.factorization p = 1 := by
    have hge1 : 1 ≤ q.factorization p := hprime.dvd_iff_one_le_factorization hq.ne' |>.mp hdvd
    have hle1 : q.factorization p ≤ 1 := by
      by_contra hgt
      have h2dvd : p * p ∣ q := by
        rw [← pow_two]
        exact (pow_dvd_pow p (by omega : 2 ≤ q.factorization p)).trans (Nat.ordProj_dvd q p)
      exact hprime.ne_one (Nat.isUnit_iff.mp (hsf p h2dvd))
    omega
  rw [hfac1, pow_one, hA_eq, hprime.divisors, Finset.sum_pair hprime.ne_one.symm]
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    linarith
  have hgp : g p = 1 / ((p : ℝ) - 1) := by
    simp only [g, ArithmeticFunction.coe_mk, hprime.ne_zero, ite_false, hprime.squarefree,
      ite_true, Nat.totient_prime hprime]
    rw [Nat.cast_sub hprime.pos, Nat.cast_one]
  have hg1 : g 1 = 1 := by simp [g]
  rw [hg1, hgp]
  field_simp [hp1]
  ring

theorem sum_sqfree_q_div_totient_le (Q : ℕ) (hQ : 1 ≤ Q) :
    (∑ q ∈ Finset.Icc 1 Q,
      if Squarefree q then (q : ℝ) / (q.totient : ℝ) else 0) ≤ 3 * (Q : ℝ) := by
  let g : ℕ → ℝ := fun d => if Squarefree d then 1 / (d.totient : ℝ) else 0
  have hg0 (d : ℕ) : 0 ≤ g d := by dsimp [g]; split_ifs <;> positivity
  have hstep1 : (∑ q ∈ Finset.Icc 1 Q,
      if Squarefree q then (q : ℝ) / (q.totient : ℝ) else 0) ≤
      ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors, g d := by
    refine Finset.sum_le_sum fun q hq => ?_
    have hq0 := (Finset.mem_Icc.mp hq).1
    by_cases hsf : Squarefree q
    · rw [ite_eq_left hsf, sqfree_div_totient_eq_sum hq0 hsf]
    · rw [ite_eq_right hsf]
      exact Finset.sum_nonneg fun d _ => hg0 d
  have hswap : (∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors, g d) =
      ∑ d ∈ Finset.Icc 1 Q, ((Q / d : ℕ) : ℝ) * g d := by
    have hrew : (∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors, g d) =
        ∑ q ∈ Finset.Icc 1 Q, ∑ v ∈ q.divisorsAntidiagonal, g v.1 := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Nat.sum_divisorsAntidiagonal (fun d _ => g d)]
    rw [hrew]
    let S := Finset.Icc 1 Q
    have hf (q : ℕ) (hq : q ∈ S) :
        q.divisorsAntidiagonal = (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1 * ab.2 = q) := by
      obtain ⟨hq0, hqQ⟩ := Finset.mem_Icc.mp hq
      ext ab
      constructor
      · intro hab
        have hm (a : ℕ) (ha : a ∈ q.divisors) : a ∈ S :=
          Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha,
            (Nat.le_of_dvd hq0 (Nat.dvd_of_mem_divisors ha)).trans hqQ⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hm _ (Nat.fst_mem_divisors_of_mem_antidiagonal hab),
            hm _ (Nat.snd_mem_divisors_of_mem_antidiagonal hab)⟩,
          (Nat.mem_divisorsAntidiagonal.mp hab).1⟩
      · intro hh
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨(Finset.mem_filter.mp hh).2, by omega⟩
    calc
      (∑ q ∈ S, ∑ v ∈ q.divisorsAntidiagonal, g v.1)
          = ∑ q ∈ S, ∑ v ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1 * ab.2 = q), g v.1 :=
        Finset.sum_congr rfl fun q hq => by rw [hf q hq]
      _ = ∑ v ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1 * ab.2 ∈ S), g v.1 :=
        Finset.sum_fiberwise_eq_sum_filter _ _ _ _
      _ = ∑ d ∈ S, ∑ k ∈ S.filter (fun k => d * k ∈ S), g d := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_filter]
      _ = ∑ d ∈ S, ((Q / d : ℕ) : ℝ) * g d := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd0 := (Finset.mem_Icc.mp hd).1
        have hkd : S.filter (fun k => d * k ∈ S) = Finset.Icc 1 (Q / d) := by
          ext k
          simp only [S, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hk, _⟩, _, hdk⟩
            exact ⟨hk, (Nat.le_div_iff_mul_le hd0).mpr (by simpa [mul_comm] using hdk)⟩
          · rintro ⟨hk, hkx⟩
            exact ⟨⟨hk, hkx.trans (Nat.div_le_self _ _)⟩, Nat.mul_pos hd0 hk,
              by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd0).mp hkx⟩
        rw [hkd, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  let c : ℕ → ℝ := fun p => if 2 ≤ p then 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 0
  have hc0 (p : ℕ) : 0 ≤ c p := by
    dsimp [c]
    split_ifs with h
    · have hp : (2 : ℝ) ≤ p := by exact_mod_cast h
      have : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
      exact div_nonneg zero_le_one this.le
    · exact le_rfl
  have hEuler := sqfree_mult_sum_le_exp Q hQ c hc0
  have hterm_eq (d : ℕ) (hd : d ∈ Finset.Icc 1 Q) :
      g d / (d : ℝ) = if Squarefree d then ∏ p ∈ d.primeFactors, c p else 0 := by
    have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
    dsimp only [g]
    by_cases hsf : Squarefree d
    · rw [ite_eq_left hsf, ite_eq_left hsf]
      have hdprod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsf]
        rw [Nat.cast_prod]
      have htot := sqfree_totient_eq_prod hd0 hsf
      rw [div_div, mul_comm (d.totient : ℝ) (d : ℝ), hdprod, htot, ← Finset.prod_mul_distrib,
        one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hprime := Nat.prime_of_mem_primeFactors hp
      simp [c, hprime.two_le, one_div]
    · simp [hsf]
  have hQsum : (∑ d ∈ Finset.Icc 1 Q, ((Q / d : ℕ) : ℝ) * g d) ≤
      (Q : ℝ) * ∑ d ∈ Finset.Icc 1 Q, g d / (d : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hdR : (0 : ℝ) < d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    have hdiv : ((Q / d : ℕ) : ℝ) ≤ (Q : ℝ) / (d : ℝ) :=
      (le_div_iff₀ hdR).2 (by exact_mod_cast Nat.div_mul_le_self Q d)
    calc
      ((Q / d : ℕ) : ℝ) * g d ≤ ((Q : ℝ) / (d : ℝ)) * g d :=
        mul_le_mul_of_nonneg_right hdiv (hg0 d)
      _ = (Q : ℝ) * (g d / (d : ℝ)) := by ring
  have hsum_c : (∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, c p) ≤ 1 := by
    have hsub : (Finset.Icc 1 Q).filter Nat.Prime ⊆ Finset.Icc 2 Q := by
      intro p hp
      obtain ⟨h1, hpr⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨hpr.two_le, (Finset.mem_Icc.mp h1).2⟩
    calc
      (∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, c p)
          ≤ ∑ p ∈ Finset.Icc 2 Q, c p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hc0 p
      _ = ∑ k ∈ Finset.Icc 2 Q, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp [c, (Finset.mem_Icc.mp hk).1]
      _ ≤ 1 := sum_telescoping_inv_mul_pred Q
  have hexp1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc
    (∑ q ∈ Finset.Icc 1 Q, if Squarefree q then (q : ℝ) / (q.totient : ℝ) else 0)
        ≤ (Q : ℝ) * ∑ d ∈ Finset.Icc 1 Q, g d / (d : ℝ) := (hstep1.trans_eq hswap).trans hQsum
    _ ≤ (Q : ℝ) * Real.exp (∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, c p) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg Q)
      rw [Finset.sum_congr rfl hterm_eq]
      exact hEuler
    _ ≤ (Q : ℝ) * Real.exp 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_c) (Nat.cast_nonneg Q)
    _ ≤ (Q : ℝ) * 3 := mul_le_mul_of_nonneg_left hexp1 (Nat.cast_nonneg Q)
    _ = 3 * (Q : ℝ) := by ring

end GoldbachShortWindow

private noncomputable def B (N Q : ℕ) (f g : ℕ→ℝ) : ℝ :=
  (∑ n ∈ Icc 1 N, f n*g n) - (N:ℝ)/Q*(∑ n ∈ Icc 1 Q, f n*g n)

private theorem Bsum {α : Type} (S : Finset α) (w : α→ℝ) (F : α→ℕ→ℝ) (g : ℕ→ℝ) (N Q : ℕ) :
    B N Q (fun n => ∑ i ∈ S, w i*F i n) g = ∑ i ∈ S,w i*B N Q (F i) g := by
  unfold B
  simp only [sum_mul,mul_sub,sum_sub_distrib,mul_sum,mul_assoc]
  rw [sum_comm (s:=Icc 1 N),sum_comm (s:=Icc 1 Q)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [←mul_sum,←mul_sum]
  simp only [mul_sum]
  apply sum_congr rfl
  intros
  ring

private theorem Bsym (N Q : ℕ) (f g : ℕ→ℝ) : B N Q f g=B N Q g f := by simp only [B,mul_comm]

private theorem boundP (N Q d e : ℕ) (hQ : 0<Q) (hd : d∣Q) (he : e∣Q) :
    |B N Q (P d) (P e)| ≤ (d:ℝ)*e := by
  have hl := Nat.lcm_dvd hd he
  have hm : 0<d.lcm e := Nat.pos_of_dvd_of_pos hl hQ
  have F (M : ℕ) : (∑ n ∈ Icc 1 M,P d n*P e n) = ((M/(d.lcm e):ℕ):ℝ)*((d:ℝ)*e) := by
    have hc : ((Icc 1 M).filter (fun n => d.lcm e ∣ n)).card = M/(d.lcm e) := by
      rw [← Nat.card_multiples' M (d.lcm e)]
      congr 1
      ext n
      simp only [mem_filter,mem_Icc,mem_range]
      omega
    have eq (n : ℕ) : P d n*P e n = if d.lcm e ∣ n then (d:ℝ)*e else 0 := by
      simp only [P,Nat.lcm_dvd_iff]
      split_ifs <;> simp_all
    simp_rw [eq]
    rw [←sum_filter,sum_const,hc,nsmul_eq_mul]
  have H : ((Q/(d.lcm e):ℕ):ℝ)*(d.lcm e) = Q := by exact_mod_cast Nat.div_mul_cancel hl
  have low : ((N/(d.lcm e):ℕ):ℝ)*(d.lcm e) ≤ N := by exact_mod_cast Nat.div_mul_le_self N (d.lcm e)
  have high : (N:ℝ) < (((N/(d.lcm e):ℕ):ℝ)+1)*(d.lcm e) := by rw [mul_comm]; exact_mod_cast Nat.lt_mul_div_succ N hm
  have hm' : 0<((d.lcm e:ℕ):ℝ) := by exact_mod_cast hm
  have hq' : 0<(Q:ℝ) := by exact_mod_cast hQ
  have H' : ((Q/(d.lcm e):ℕ):ℝ) = (Q:ℝ)/(d.lcm e) := (eq_div_iff hm'.ne').mpr H
  have err : |((N/(d.lcm e):ℕ):ℝ)-(N:ℝ)/(d.lcm e)| ≤ 1 := by
    rw [abs_le]
    constructor
    · linarith only [(div_lt_iff₀ hm').mpr high]
    · linarith only [(le_div_iff₀ hm').mpr low]
  rw [B,F,F,H',show ((N:ℝ)/Q)*((Q:ℝ)/(d.lcm e)*((d:ℝ)*e)) = (N:ℝ)/(d.lcm e)*((d:ℝ)*e) by field_simp,←sub_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(d:ℝ)*e)]
  simpa using mul_le_mul_of_nonneg_right err (by positivity : 0≤(d:ℝ)*e)

private theorem muabs (d : ℕ) : |mu d| ≤ 1 := by
  dsimp [mu]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))

private theorem bilinearBound {α β : Type} (S : Finset α) (T : Finset β)
    (w : α→ℝ) (v : β→ℝ) (f : α→ℕ→ℝ) (g : β→ℕ→ℝ)
    (F : α→ℝ) (G : β→ℝ) (N Q : ℕ)
    (h : ∀ i∈S, ∀ j∈T, |B N Q (f i) (g j)|≤F i*G j) :
    |B N Q (fun n=>∑ i ∈ S,w i*f i n) (fun n=>∑ j ∈ T,v j*g j n)| ≤
    (∑ i ∈ S, |w i| *F i)*(∑ j ∈ T,|v j| *G j) := by
  rw [Bsum,sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i hi=>?_
  rw [abs_mul,Bsym,Bsum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [mul_sum]
  refine sum_le_sum fun j hj=>?_
  rw [abs_mul,Bsym,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h i hi j hj) (abs_nonneg _)

private theorem sigmaBound (r R : ℕ) (hr : 0<r) (hrR : r≤R) :
    (∑ d ∈ r.divisors, |mu (r/d)| *(d:ℝ)) ≤ (r:ℝ)*(harmonic R:ℝ) := by
  apply (sum_le_sum (g:=fun d : ℕ => (d:ℝ)) fun d _ => (mul_le_mul_of_nonneg_right (muabs (r/d)) (Nat.cast_nonneg (α:=ℝ) d)).trans_eq (one_mul _)).trans
  rw [←Nat.sum_div_divisors r (fun d => (d:ℝ)),harmonic_eq_sum_Icc,Rat.cast_sum,mul_sum]
  have hs : r.divisors ⊆ Icc 1 R := fun d hd=>mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,(Nat.le_of_dvd hr (Nat.dvd_of_mem_divisors hd)).trans hrR⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => by positivity) (f := fun d : ℕ => ((r/d:ℕ):ℝ))).trans
  refine sum_le_sum fun d hd=>?_
  simp only [Rat.cast_inv,Rat.cast_natCast,←div_eq_mul_inv]
  apply (le_div_iff₀ (show 0<(d:ℝ) by exact_mod_cast (mem_Icc.mp hd).1)).mpr
  exact_mod_cast Nat.div_mul_le_self r d

private noncomputable def bmass (r : ℕ) : ℝ := if Squarefree r then 1/(r.totient:ℝ) else 0
private lemma mass (R : ℕ) : ∑ r ∈ Icc 1 R,(r:ℝ)*bmass r ≤3*R := by
  rcases R with _|R
  · simp
  have h := GoldbachShortWindow.sum_sqfree_q_div_totient_le (R+1) (by omega)
  simpa only [bmass,mul_ite,mul_one_div,mul_zero] using h

private lemma invmass (R : ℕ) :
    ∑ r ∈ Icc 1 R,bmass r ≤ 3*(harmonic R:ℝ)+3 := by
  let M (n : ℕ) := ∑ r ∈ Icc 1 n, (r:ℝ)*bmass r
  have hi (n : ℕ) : ∑ r ∈ Icc 1 n,bmass r ≤ 3*(harmonic n:ℝ)+M n/n := by
    induction n with
    | zero => simp [M]
    | succ n ih =>
      have e : M (n+1) = M n + ((n:ℝ)+1)*bmass (n+1) := by
        simp [M,Finset.sum_Icc_succ_top]
      rw [Finset.sum_Icc_succ_top (by omega),e,harmonic_succ]
      push_cast
      rcases n with _|n
      · simp [M]
      have hm : M (n+1) ≤ 3*(n+1:ℕ) := mass _
      have hp : 0<((n+1:ℕ):ℝ) := by positivity
      have hpp : 0<((n+1:ℕ):ℝ)+1 := by positivity
      apply (add_le_add_left (a:=bmass (n+1+1)) ih).trans
      push_cast at *
      field_simp [ne_of_gt hp,ne_of_gt hpp]
      nlinarith only [hm]
  apply (hi R).trans
  gcongr
  by_cases h : R=0
  · simp [h]
  · apply (div_le_iff₀ (by positivity)).mpr
    exact mass R

private lemma muweight (r : ℕ) : |mu r / phi r| = bmass r := by
  dsimp [mu,phi,bmass]
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) r.totient)]
  by_cases h : Squarefree r
  · rw [ite_eq_left h,ArithmeticFunction.moebius_apply_of_squarefree h]
    simp
  · rw [ite_eq_right h,ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    simp
private noncomputable def G (R n : ℕ) := ∑ r ∈ Icc 1 R,(mu r/phi r)*C r n

private lemma complete (R Q : ℕ) (hQ : 0<Q) (hQR : ∀ r ∈ Icc 1 R,r ∣ Q) :
    ∑ n ∈ Icc 1 Q,G R n*G R n = (Q:ℝ)*∑ r ∈ Icc 1 R,mu r^2/phi r := by
  let w (r : ℕ) := mu r/phi r
  let A := Icc 1 R
  have hh (n : ℕ) : G R n*G R n = ∑ r ∈ A, ∑ s ∈ A, (w r*w s)*(C r n*C s n) := by
    unfold G
    rw [sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    dsimp [w]
    ring
  simp_rw [hh]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_comm]
  have hr' := (mem_Icc.mp hr).1
  calc
    _ = ∑ s ∈ A, (w r*w s)*(if r=s then (Q:ℝ)*phi r else 0) := by
      refine sum_congr rfl fun s hs => ?_
      rw [← mul_sum,orthC r s Q hr' (mem_Icc.mp hs).1 hQ (hQR r hr) (hQR s hs)]
    _ = _ := by
      have hrA : r ∈ A := hr
      simp only [mul_ite,mul_zero,Finset.sum_ite_eq,hrA,ite_true]
      have hp : phi r ≠ 0 := by unfold phi; exact_mod_cast (Nat.totient_pos.mpr hr').ne'
      dsimp only [w]
      field_simp

private lemma loss (N R Q : ℕ) (hQ : 0<Q) (hQR : ∀ r ∈ Icc 1 R,r∣Q) :
    |B N Q (G R) (G R)| ≤ (3*(R:ℝ)*(harmonic R:ℝ))^2 := by
  let h : ℝ := harmonic R
  have hpos : 0≤h := by
    rcases R with _|r
    · simp [h]
    · dsimp only [h]; exact_mod_cast (harmonic_pos (Nat.succ_ne_zero r)).le
  have hh (r) (hr : r ∈ Icc 1 R) (s) (hs : s ∈ Icc 1 R) :
      |B N Q (C r) (C s)| ≤ ((r:ℝ)*h)*((s:ℝ)*h) := by
    apply (bilinearBound r.divisors s.divisors (fun d=>mu (r/d)) (fun e=>mu (s/e)) P P
      (fun d=>(d:ℝ)) (fun e=>(e:ℝ)) N Q (fun d hd e he=>boundP N Q d e hQ
        ((Nat.dvd_of_mem_divisors hd).trans (hQR r hr)) ((Nat.dvd_of_mem_divisors he).trans (hQR s hs)))).trans
    apply mul_le_mul (sigmaBound r R (mem_Icc.mp hr).1 (mem_Icc.mp hr).2)
      (sigmaBound s R (mem_Icc.mp hs).1 (mem_Icc.mp hs).2) (sum_nonneg (fun _ _ => by positivity)) (by positivity)
  let S := Icc 1 R
  have v := bilinearBound S S (fun r=>mu r/phi r) (fun r=>mu r/phi r) C C
    (fun r=>(r:ℝ)*h) (fun r=>(r:ℝ)*h) N Q hh
  change |B N Q (G R) (G R)| ≤ _ at v
  apply v.trans
  simp_rw [muweight,←mul_assoc,mul_comm (bmass _) (_:ℝ)]
  rw [←sum_mul,←pow_two]
  have hm : 0 ≤ ∑ i ∈ S, (i:ℝ)*bmass i := sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (by dsimp [bmass];split_ifs <;> positivity)
  exact pow_le_pow_left₀ (mul_nonneg hm hpos) (mul_le_mul_of_nonneg_right (mass R) hpos) 2

private abbrev FrozenProposition : Prop :=
by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let c := fun (q : ℕ) (n : ℤ) =>
      ∑ d ∈ (q.gcd n.natAbs).divisors, (d : ℂ) * (ArithmeticFunction.moebius (q/d) : ℂ)
    let g := fun (R n : ℕ) =>
      ∑ r ∈ Finset.Icc 1 R, (ArithmeticFunction.moebius r : ℂ) * c r (n : ℤ)/(r.totient : ℂ)
    let u := fun (q n : ℕ) =>
      if n.Coprime q then (q : ℂ)/(q.totient : ℂ) else 0
    ∃ C : ℝ, 0 < C ∧ ∀ (N R : ℕ), 0 < R →
      let L := 1+Real.log (2*(R : ℝ))
      (∑ n ∈ Finset.Icc 1 N, ‖g R n‖^2) ≤
        C*((N : ℝ)*L+(R : ℝ)^2*L^4)

namespace Conjectures.Goldbach

theorem AlpogeWangRamanujanTruncatedModelSecondMoment : FrozenProposition := by
  classical
  unfold FrozenProposition
  intro _e c g _u
  refine ⟨12,by norm_num,?_⟩
  intro N R hrR
  let L := 1+Real.log (2*(R:ℝ))
  have cc (r n : ℕ) (hr : 0<r) : c r n = (C r n:ℂ) := by
    change ∑ d ∈ (r.gcd n).divisors, _ = _
    rw [gcdfilter r n hr,sum_filter]
    simp only [C,Complex.ofReal_sum,Complex.ofReal_mul]
    refine sum_congr rfl fun d _ => ?_
    dsimp [mu,P]
    split_ifs <;> simp [mul_comm]
  have gg (n : ℕ) : g R n = (G R n:ℂ) := by
    change (∑ r ∈ Icc 1 R, _)=_
    rw [G,Complex.ofReal_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [cc r n (mem_Icc.mp hr).1]
    simp [mu,phi,div_eq_mul_inv,mul_right_comm]
  simp_rw [gg,Complex.norm_real,Real.norm_eq_abs,sq_abs,pow_two (G R _)]
  let Q := R.factorial
  have hQ : 0<Q := Nat.factorial_pos R
  have hQR (r) (hr : r∈Icc 1 R) : r∣Q := Nat.dvd_factorial (mem_Icc.mp hr).1 (mem_Icc.mp hr).2
  have e := (le_abs_self _).trans (loss N R Q hQ hQR)
  rw [B,complete R Q hQ hQR,← mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast hQ.ne')] at e
  have hmass : (∑ r ∈ Icc 1 R,mu r^2/phi r) ≤ 3*(harmonic R:ℝ)+3 := by
    apply (sum_le_sum (g:=bmass) _).trans (invmass R)
    intro r _
    rw [←muweight,abs_div,abs_of_nonneg (show 0≤phi r by dsimp [phi];positivity)]
    apply div_le_div_of_nonneg_right _ (by dsimp [phi]; positivity)
    rw [←sq_abs]
    nlinarith only [mul_nonneg (abs_nonneg (mu r)) (sub_nonneg.mpr (muabs r))]
  have hL : (harmonic R:ℝ)≤L := by
    apply (harmonic_le_one_add_log _).trans
    dsimp [L];gcongr;linarith only [show (0:ℝ)≤R by positivity]
  have hr1 : 1≤(R:ℝ) := by exact_mod_cast hrR
  have hl1 : 1≤L := by dsimp [L];linarith only [Real.log_nonneg (show 1≤2*(R:ℝ) by linarith only [hr1])]
  have hh : 0≤(harmonic R:ℝ) := by exact_mod_cast (harmonic_pos hrR.ne').le
  have hsq : (harmonic R:ℝ)^2 ≤ L^4 := by
    calc _ ≤ L^2 := by gcongr
         _ ≤ _ := by nlinarith only [sq_nonneg (L^2-1),mul_nonneg (sub_nonneg.mpr hl1) (add_nonneg (show 0≤L by linarith) zero_le_one)]
  change _ ≤ 12*((N:ℝ)*L+(R:ℝ)^2*L^4)
  nlinarith only [e,mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg N),
    mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg N),mul_le_mul_of_nonneg_left hl1 (Nat.cast_nonneg N),
    mul_le_mul_of_nonneg_left hsq (sq_nonneg (R:ℝ)),mul_nonneg (sq_nonneg (R:ℝ)) (pow_nonneg (show 0≤L by linarith) 4),
    mul_nonneg (Nat.cast_nonneg N) (show 0≤L by linarith)]

end Conjectures.Goldbach
