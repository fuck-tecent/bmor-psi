import Conjectures.Goldbach.HurwitzGoldbach.Core
import Conjectures.TwinPrimes.UnconditionalShort

open scoped BigOperators

namespace HurwitzTrack4

open scoped BigOperators
open HurwitzCore Finset Filter

-- Section 1: Exponential, Continuity, Abel Summation, and Growth Helpers

private lemma h4_mod_eq_of_lt {a b : ℕ} (h : a < b) : Nat.mod a b = a := Nat.mod_eq_of_lt h

private lemma h4_coprime_mod_iff (p q : ℕ) : Nat.Coprime (Nat.mod p q) q ↔ Nat.Coprime p q := by
  change Nat.Coprime (HMod.hMod p q) q ↔ Nat.Coprime p q
  rw [Nat.Coprime, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]

private lemma h4_div_add_mod (n q : ℕ) : q * (n / q) + Nat.mod n q = n := Nat.div_add_mod n q

private lemma h4_mod_lt (n : ℕ) {q : ℕ} (hq : 0 < q) : Nat.mod n q < q := Nat.mod_lt n hq

private lemma h4_norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * ↑t = ↑(2 * Real.pi * t) * Complex.I := by
    push_cast; ring
  rw [h]; exact Complex.norm_exp_ofReal_mul_I _

private lemma h4_e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma h4_e_zero : e 0 = 1 := by simp [e]

private lemma h4_e_int (n : ℤ) : e (n : ℝ) = 1 := by
  unfold e
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(n : ℝ) = ↑n * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]; exact Complex.exp_int_mul_two_pi_mul_I n

private lemma h4_e_add_int (x : ℝ) (n : ℤ) : e (x + (n : ℝ)) = e x := by
  rw [h4_e_add, h4_e_int, mul_one]

private lemma h4_e_pow (x : ℝ) (k : ℕ) : (e x) ^ k = e ((k : ℝ) * x) := by
  unfold e; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma h4_norm_exp_I_sub_one (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I) - 1
  have hre : z.re = Real.cos θ - 1 := by simp [z, Complex.exp_ofReal_mul_I_re]
  have him : z.im = Real.sin θ := by simp [z, Complex.exp_ofReal_mul_I_im]
  have hsq : ‖z‖ ^ 2 = 4 * (Real.sin (θ / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have h1 := Real.sin_sq_add_cos_sq θ
    have h2 : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
      have hc := Real.cos_two_mul (θ / 2)
      have hs := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at hc; linarith
    nlinarith
  have hsin : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := by
    have h1 := Real.abs_sin_le_abs (x := θ / 2)
    have h2 : |Real.sin (θ / 2)| ^ 2 ≤ |θ / 2| ^ 2 := by
      nlinarith [abs_nonneg (Real.sin (θ / 2)), abs_nonneg (θ / 2)]
    simpa [sq_abs] using h2
  have hle : ‖z‖ ^ 2 ≤ |θ| ^ 2 := by rw [sq_abs]; nlinarith
  nlinarith [norm_nonneg z, abs_nonneg θ]

private lemma h4_norm_e_sub_e (x y : ℝ) : ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
  have hfac : e x - e y = e y * (e (x - y) - 1) := by
    rw [mul_sub, mul_one, ← h4_e_add, add_sub_cancel]
  rw [hfac, norm_mul, h4_norm_e, one_mul]
  have heq : e (x - y) = Complex.exp (↑(2 * Real.pi * (x - y)) * Complex.I) := by
    unfold e; congr 1; push_cast; ring
  rw [heq]
  calc ‖Complex.exp (↑(2 * Real.pi * (x - y)) * Complex.I) - 1‖
      ≤ |2 * Real.pi * (x - y)| := h4_norm_exp_I_sub_one _
    _ = 2 * Real.pi * |x - y| := by rw [abs_mul, abs_of_pos (by positivity)]

private lemma h4_continuous_e : Continuous e := by unfold e; fun_prop

private lemma h4_continuous_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma h4_continuous_integrand (P : QuadParams) (T : ℕ) :
    Continuous (P.integrand T) := by
  unfold QuadParams.integrand QuadParams.S QuadParams.Psum
  refine Continuous.mul (Continuous.mul (Continuous.mul (Continuous.mul ?_ ?_) ?_) ?_) ?_
  · exact h4_continuous_e.comp (by fun_prop)
  · exact h4_continuous_finset_sum _ _ fun _ _ => h4_continuous_e.comp (by fun_prop)
  · exact h4_continuous_finset_sum _ _ fun _ _ => h4_continuous_e.comp (by fun_prop)
  · exact h4_continuous_finset_sum _ _ fun _ _ => h4_continuous_e.comp (by fun_prop)
  · exact h4_continuous_finset_sum _ _ fun _ _ =>
      continuous_const.mul (h4_continuous_e.comp (by fun_prop))

private lemma h4_abel_sum (E f : ℕ → ℂ) (hE0 : E 0 = 0) (N : ℕ) :
    ∑ k ∈ range N, (E (k + 1) - E k) * f (k + 1) =
      E N * f (N + 1) - ∑ k ∈ range N, E (k + 1) * (f (k + 2) - f (k + 1)) := by
  induction N with
  | zero => simp [hE0]
  | succ n ih => rw [sum_range_succ, ih, sum_range_succ]; ring

private lemma h4_V_pos (P : QuadParams) : 0 < P.V := by
  unfold QuadParams.V QuadParams.A; have := P.hD; omega

private lemma h4_tendsto_two_mul_nat :
    Tendsto (fun T : ℕ => 2 * (T : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b; obtain ⟨N, hN⟩ := exists_nat_gt b
  exact ⟨N, fun n hn => by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith⟩

private lemma h4_tendsto_L : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp h4_tendsto_two_mul_nat

private lemma h4_eventually_L_ge (M : ℝ) : ∀ᶠ T : ℕ in atTop, M ≤ L T :=
  (tendsto_atTop.mp h4_tendsto_L) M

private lemma h4_eventually_L_rpow_le (k α ε : ℝ) (hα : 0 < α) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, (L T) ^ k ≤ ε * (T : ℝ) ^ α := by
  set c : ℝ := ε / (2 : ℝ) ^ α
  have h1 := h4_tendsto_two_mul_nat.eventually
    ((isLittleO_log_rpow_rpow_atTop k hα).bound (by positivity : 0 < c))
  filter_upwards [h1, eventually_ge_atTop 2] with T hT hT2
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have h2T : (1 : ℝ) < 2 * (T : ℝ) := by
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT2
    linarith
  have hLpos : 0 < L T := Real.log_pos h2T
  change ‖(L T) ^ k‖ ≤ c * ‖(2 * (T : ℝ)) ^ α‖ at hT
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLpos k),
    abs_of_pos (Real.rpow_pos_of_pos (by linarith) α),
    Real.mul_rpow (by norm_num) hTpos.le] at hT
  have h2α : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) α).ne'
  calc (L T) ^ k ≤ c * ((2 : ℝ) ^ α * (T : ℝ) ^ α) := hT
    _ = ε * (T : ℝ) ^ α := by dsimp [c]; field_simp [h2α]

-- Section 2: Ramanujan Sum Identity

private lemma h4_sum_moebius_divisors (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
  have hsum : ∑ x ∈ n.divisorsAntidiagonal,
      (ArithmeticFunction.moebius : ArithmeticFunction ℂ) x.1 *
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) x.2 =
      ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
    have h1 : ∑ x ∈ n.divisorsAntidiagonal,
        (ArithmeticFunction.moebius : ArithmeticFunction ℂ) x.1 *
        (ArithmeticFunction.zeta : ArithmeticFunction ℂ) x.2 =
        ∑ x ∈ n.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℤ) : ℂ) := by
      refine sum_congr rfl fun x hx => ?_
      have hx2 : x.2 ≠ 0 := by
        intro h0; have hm := (Nat.mem_divisorsAntidiagonal.mp hx).1; rw [h0, mul_zero] at hm; omega
      simp [ArithmeticFunction.zeta_apply, hx2]
    rw [h1]
    exact Nat.sum_divisorsAntidiagonal (f := fun d _ => ((ArithmeticFunction.moebius d : ℤ) : ℂ))
  rw [hsum] at h
  exact h

private lemma h4_geom_e_sum (a m : ℕ) (hm : 1 ≤ m) (hcop : Nat.Coprime a m) :
    ∑ k ∈ range m, e (-((a : ℝ) * (k : ℝ) / (m : ℝ))) = if m = 1 then 1 else 0 := by
  by_cases hm1 : m = 1
  · subst hm1; simp [h4_e_zero]
  · simp only [hm1, ite_false]
    have hrew : ∀ k : ℕ, e (-((a : ℝ) * (k : ℝ) / (m : ℝ))) =
        (e (-((a : ℝ) / (m : ℝ)))) ^ k := fun k => by rw [h4_e_pow]; congr 1; ring
    simp_rw [hrew]
    set z : ℂ := e (-((a : ℝ) / (m : ℝ)))
    have hz_ne : z ≠ 1 := by
      intro hz1
      unfold z e at hz1
      rw [Complex.exp_eq_one_iff] at hz1
      obtain ⟨n, hn⟩ := hz1
      have h2pi : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
      have hcancel : (↑(-((a : ℝ) / (m : ℝ))) : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc (2 : ℂ) * ↑Real.pi * Complex.I * ↑(-((a : ℝ) / (m : ℝ)))
            = ↑n * (2 * ↑Real.pi * Complex.I) := hn
          _ = 2 * ↑Real.pi * Complex.I * ↑n := by ring
      have hr : -((a : ℝ) / (m : ℝ)) = (n : ℝ) := by exact_mod_cast hcancel
      have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      have hreal : -(a : ℝ) = (n : ℝ) * (m : ℝ) := by
        have := (div_eq_iff hmne).mp (neg_eq_iff_eq_neg.mp hr); linarith
      have hint : -(a : ℤ) = n * (m : ℤ) := by exact_mod_cast hreal
      have hdvd : m ∣ a := Int.natCast_dvd_natCast.mp ⟨-n, by linarith⟩
      exact hm1 (Nat.dvd_one.mp (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hdvd dvd_rfl))
    rw [geom_sum_eq hz_ne]
    have hzm : z ^ m = 1 := by
      dsimp [z]; rw [h4_e_pow]
      have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      rw [show (m : ℝ) * -((a : ℝ) / (m : ℝ)) = ((-(a : ℤ) : ℤ) : ℝ) by
        push_cast; field_simp [hmne]]
      exact h4_e_int (-(a : ℤ))
    rw [hzm, sub_self, zero_div]

private lemma h4_ramanujan_sum (a q : ℕ) (hq : 1 ≤ q) (hcop : Nat.Coprime a q) :
    ∑ r ∈ (range q).filter (fun r => Nat.Coprime r q), e (-((a : ℝ) * (r : ℝ) / (q : ℝ))) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
  have hstep1 : ∑ r ∈ (range q).filter (fun r => Nat.Coprime r q),
      e (-((a : ℝ) * (r : ℝ) / (q : ℝ))) =
      ∑ r ∈ range q,
        (∑ d ∈ q.divisors, if d ∣ r then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
          e (-((a : ℝ) * (r : ℝ) / (q : ℝ))) := by
    rw [sum_filter]
    refine sum_congr rfl fun r _ => ?_
    have hgpos : 1 ≤ Nat.gcd r q := Nat.pos_of_ne_zero fun h0 => by
      have := Nat.gcd_eq_zero_iff.mp h0; omega
    have hdiv : q.divisors.filter (fun d => d ∣ r) = (Nat.gcd r q).divisors := by
      ext d; simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨⟨h2, h1⟩, by omega⟩, fun ⟨⟨h1, h2⟩, _⟩ => ⟨⟨h2, by omega⟩, h1⟩⟩
    rw [← sum_filter, hdiv, h4_sum_moebius_divisors _ hgpos]
    by_cases hcr : Nat.Coprime r q
    · simp [hcr]
    · simp [hcr]
  rw [hstep1]; simp_rw [sum_mul]; rw [sum_comm]
  have hstep2 : ∀ d ∈ q.divisors,
      ∑ r ∈ range q,
        (if d ∣ r then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
          e (-((a : ℝ) * (r : ℝ) / (q : ℝ))) =
      if d = q then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0 := by
    intro d hd
    have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdq (by omega)
    set m : ℕ := q / d
    have hdm : d * m = q := Nat.mul_div_cancel' hdq
    have hm_pos : 1 ≤ m :=
      Nat.pos_of_ne_zero fun hm0 => by rw [hm0, mul_zero] at hdm; omega
    have hfilt : ∑ r ∈ range q,
        (if d ∣ r then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
          e (-((a : ℝ) * (r : ℝ) / (q : ℝ))) =
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ∑ r ∈ (range q).filter (fun r => d ∣ r), e (-((a : ℝ) * (r : ℝ) / (q : ℝ))) := by
      rw [mul_sum, sum_filter]; refine sum_congr rfl fun r _ => ?_; split_ifs <;> ring
    rw [hfilt]
    have hbij : ∑ r ∈ (range q).filter (fun r => d ∣ r), e (-((a : ℝ) * (r : ℝ) / (q : ℝ))) =
        ∑ k ∈ range m, e (-((a : ℝ) * (k : ℝ) / (m : ℝ))) := by
      symm
      refine sum_nbij (fun k => d * k) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_range] at hk; rw [mem_filter, mem_range]
        exact ⟨by rw [← hdm]; exact Nat.mul_lt_mul_of_pos_left hk hd_pos, dvd_mul_right d k⟩
      · intro k₁ _ k₂ _ heq; exact Nat.eq_of_mul_eq_mul_left hd_pos heq
      · intro r hr; rw [mem_coe, mem_filter, mem_range] at hr; obtain ⟨hrlt, k, rfl⟩ := hr
        refine ⟨k, ?_, rfl⟩; rw [mem_coe, mem_range]; rw [← hdm] at hrlt
        exact Nat.lt_of_mul_lt_mul_left hrlt
      · intro k _; congr 1
        have hdmr : (q : ℝ) = (d : ℝ) * (m : ℝ) := by exact_mod_cast hdm.symm
        have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        rw [hdmr]; push_cast; field_simp [hdne]
    rw [hbij, h4_geom_e_sum a m hm_pos (hcop.coprime_dvd_right ⟨d, by linarith⟩)]
    have hmq : m = 1 ↔ d = q :=
      ⟨fun h1 => by rw [h1, mul_one] at hdm; exact hdm,
       fun h1 => by rw [h1] at hdm; exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (by linarith)⟩
    by_cases h : d = q <;> simp [h, hmq.mpr, mt hmq.mp]
  rw [sum_congr rfl hstep2]
  have hqmem : q ∈ q.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  simp [hqmem]

-- Section 3: Prime Sum Approximation via Bombieri-Vinogradov

private noncomputable def h4_thetaAP (k q r : ℕ) : ℝ :=
  ∑ p ∈ (Iic k).filter (fun p => p.Prime ∧ Nat.mod p q = r), Real.log (p : ℝ)

private lemma h4_thetaAP_zero (q r : ℕ) : h4_thetaAP 0 q r = 0 := by
  unfold h4_thetaAP
  have hemp : (Iic 0).filter (fun p => p.Prime ∧ Nat.mod p q = r) = ∅ := by
    ext p; simp only [mem_filter, mem_Iic, notMem_empty, iff_false, not_and]
    intro hp0 hpr
    have : p = 0 := by omega
    subst this
    exact absurd hpr Nat.not_prime_zero
  rw [hemp, sum_empty]

private lemma h4_thetaAP_eq_bvAPMass (k q r : ℕ) (hr : r < q) :
    h4_thetaAP k q r = GoldbachRoughFifth.bvAPMass GoldbachRoughFifth.bvPrimeWeight 0 k q r := by
  unfold h4_thetaAP GoldbachRoughFifth.bvAPMass GoldbachRoughFifth.bvPrimeWeight
  rw [sum_ite, sum_const_zero, add_zero]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext p; simp only [mem_filter, mem_Iic, mem_Ioc]
  change (p ≤ k ∧ p.Prime ∧ Nat.mod p q = r) ↔
    ((0 < p ∧ p ≤ k) ∧ Nat.mod p q = Nat.mod r q) ∧ p.Prime
  rw [h4_mod_eq_of_lt hr]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨⟨h2.pos, h1⟩, h3⟩, h2⟩, fun ⟨⟨⟨_, h1⟩, h3⟩, h2⟩ => ⟨h1, h2, h3⟩⟩

private lemma h4_bvAPMass_eq_residuePrefix (k q r : ℕ) (hr : r < q) :
    GoldbachRoughFifth.bvAPMass ArithmeticFunction.vonMangoldt 0 k q r =
      OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt k q r := by
  unfold GoldbachRoughFifth.bvAPMass OAI.LargePrimeGaps.residuePrefix OAI.LargePrimeGaps.residueSlice
  refine sum_congr ?_ (fun _ _ => rfl)
  ext p; simp only [mem_filter, mem_Ioc]
  change ((0 < p ∧ p ≤ k) ∧ Nat.mod p q = Nat.mod r q) ↔ ((0 < p ∧ p ≤ k) ∧ Nat.mod p q = r)
  rw [h4_mod_eq_of_lt hr]

private lemma h4_thetaAP_error_le (k N q r : ℕ) (hkN : k ≤ N) (hr : r < q)
    (hcop : Nat.Coprime r q) :
    |h4_thetaAP k q r - (k : ℝ) / (q.totient : ℝ)| ≤
      (OAI.LargePrimeGaps.endpointError k q : ℝ) + (Chebyshev.psi N - Chebyshev.theta N) := by
  rw [h4_thetaAP_eq_bvAPMass k q r hr]
  obtain ⟨hpos, hgap⟩ := GoldbachRoughFifth.bvAPMass_primePower_gap (x := 0) (y := k) hkN q r
  have hend := OAI.LargePrimeGaps.endpointClassError_le k hr hcop
  rw [← h4_bvAPMass_eq_residuePrefix k q r hr] at hend
  set ψap := GoldbachRoughFifth.bvAPMass ArithmeticFunction.vonMangoldt 0 k q r
  set θap := GoldbachRoughFifth.bvAPMass GoldbachRoughFifth.bvPrimeWeight 0 k q r
  rw [show θap - (k : ℝ) / (q.totient : ℝ) = (ψap - (k : ℝ) / (q.totient : ℝ)) - (ψap - θap) by ring]
  exact (abs_sub _ _).trans (add_le_add hend ((abs_of_nonneg hpos).le.trans hgap))

private lemma h4_thetaAP_nonneg (k q r : ℕ) : 0 ≤ h4_thetaAP k q r :=
  sum_nonneg fun p hp => Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.1.one_lt.le)

private lemma h4_thetaAP_le_mul_log (k U q r : ℕ) (hkU : k ≤ U) :
    h4_thetaAP k q r ≤ (k : ℝ) * Real.log (U : ℝ) := by
  by_cases hU : U = 0
  · subst hU
    have hk0 : k = 0 := by omega
    subst hk0
    simp [h4_thetaAP_zero]
  · unfold h4_thetaAP
    set S := (Iic k).filter (fun p => p.Prime ∧ Nat.mod p q = r)
    have hsub : S ⊆ Ioc 0 k := fun p hp => by
      rw [mem_filter, mem_Iic] at hp; exact mem_Ioc.mpr ⟨hp.2.1.pos, hp.1⟩
    calc ∑ p ∈ S, Real.log (p : ℝ)
        ≤ ∑ _p ∈ S, Real.log (U : ℝ) := sum_le_sum fun p hp => by
          have hm := mem_filter.mp hp
          exact Real.log_le_log (by exact_mod_cast hm.2.1.pos)
            (by exact_mod_cast (mem_Iic.mp hm.1).trans hkU)
      _ = (S.card : ℝ) * Real.log (U : ℝ) := by simp
      _ ≤ (k : ℝ) * Real.log (U : ℝ) := by
          have hc : S.card ≤ k := (card_le_card hsub).trans (by simp)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
            (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U)))

private lemma h4_thetaAP_uniform_bv (P : QuadParams) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ T : ℕ in atTop,
      ∀ q ∈ Icc 1 (Qcut T), ∀ r ∈ (range q).filter (fun r => Nat.Coprime r q), ∀ k ≤ P.U T,
        |h4_thetaAP k q r - (k : ℝ) / (q.totient : ℝ)| ≤
          M * (P.U T : ℝ) * (L T) ^ (-200 : ℝ) := by
  obtain ⟨M₀, hM₀, hbv⟩ := OAI.LargePrimeGaps.roughFifthBVSubHalf (1 / 4) 200
    (by norm_num) (by norm_num)
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hbv
  have hVpos : (0 : ℝ) < P.V := by exact_mod_cast h4_V_pos P
  refine ⟨M₀ * (2 : ℝ) ^ (200 : ℝ) + 2, by positivity, ?_⟩
  have hTx0 : ∀ᶠ T : ℕ in atTop, x₀ ≤ (T : ℝ) :=
    (tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ))) x₀
  filter_upwards [hTx0, eventually_ge_atTop (max P.V 2), h4_eventually_L_ge 1,
    h4_eventually_L_rpow_le 20 (1 / 4) 1 (by norm_num) (by norm_num),
    h4_eventually_L_rpow_le 201 1 ((2 * (P.V : ℝ)) / 3) (by norm_num) (by positivity),
    h4_eventually_L_rpow_le 201 1 ((P.V : ℝ) / (3 * Real.sqrt (P.V : ℝ)))
      (by norm_num) (by positivity)]
    with T hTx0 hTge hL1 hL20 hL201a hL201b
  have hT2 : 2 ≤ T := le_trans (le_max_right _ _) hTge
  have hTV : P.V ≤ T := le_trans (le_max_left _ _) hTge
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hLpos : 0 < L T := by linarith
  have hUeq : (P.U T : ℝ) = (P.V : ℝ) * (T : ℝ) ^ 2 := by unfold QuadParams.U; push_cast; ring
  have hUge1 : (1 : ℝ) ≤ P.U T := by
    have : 1 ≤ P.U T := by unfold QuadParams.U; have := h4_V_pos P; nlinarith
    exact_mod_cast this
  have hlogU : Real.log (P.U T : ℝ) ≤ 3 * L T := by
    have hUle : (P.U T : ℝ) ≤ (2 * (T : ℝ)) ^ (3 : ℕ) := by
      rw [hUeq]
      have : (P.V : ℝ) ≤ T := by exact_mod_cast hTV
      nlinarith [sq_nonneg (T : ℝ)]
    have h1 := Real.log_le_log (by linarith) hUle
    rw [Real.log_pow] at h1; simpa [L] using h1
  have h201 : (L T) ^ (201 : ℝ) = (L T) ^ (200 : ℝ) * L T := by
    rw [← Real.rpow_add_one hLpos.ne']; norm_num
  have hinv200 : (L T) ^ (-200 : ℝ) = ((L T) ^ (200 : ℝ))⁻¹ := Real.rpow_neg hLpos.le 200
  have hL200pos : 0 < (L T) ^ (200 : ℝ) := Real.rpow_pos_of_pos hLpos 200
  intro q hq r hr k hkU
  have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
  have hqQ : q ≤ Qcut T := (mem_Icc.mp hq).2
  have hrlq : r < q := mem_range.mp (mem_filter.mp hr).1
  have hcop : Nat.Coprime r q := (mem_filter.mp hr).2
  have hφ1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
  by_cases hkT : k < T
  · have hθ_le : h4_thetaAP k q r ≤ 3 * (T : ℝ) * L T := by
      calc h4_thetaAP k q r ≤ (k : ℝ) * Real.log (P.U T : ℝ) := h4_thetaAP_le_mul_log k (P.U T) q r hkU
        _ ≤ (T : ℝ) * (3 * L T) := mul_le_mul (by exact_mod_cast hkT.le) hlogU
            (Real.log_nonneg hUge1) hTpos.le
        _ = 3 * (T : ℝ) * L T := by ring
    have hmain_le : (k : ℝ) / q.totient ≤ 3 * (T : ℝ) * L T := by
      have hkTr : (k : ℝ) ≤ T := by exact_mod_cast hkT.le
      have hdiv : (k : ℝ) / q.totient ≤ k := div_le_self (by positivity) hφ1
      nlinarith
    have habs : |h4_thetaAP k q r - (k : ℝ) / q.totient| ≤ 3 * (T : ℝ) * L T := by
      rw [abs_le]; constructor <;> linarith [h4_thetaAP_nonneg k q r, show (0 : ℝ) ≤ (k : ℝ) / q.totient by positivity]
    have hbound : 3 * (T : ℝ) * L T ≤ 2 * (P.U T : ℝ) * (L T) ^ (-200 : ℝ) := by
      rw [hinv200, hUeq, ← div_eq_mul_inv, le_div_iff₀ hL200pos]
      rw [Real.rpow_one] at hL201a
      rw [show 3 * (T : ℝ) * L T * (L T) ^ (200 : ℝ) = 3 * (T : ℝ) * (L T) ^ (201 : ℝ) by
        rw [h201]; ring]
      nlinarith [hL201a, hTpos]
    have hnn : 0 ≤ (P.U T : ℝ) * (L T) ^ (-200 : ℝ) := by positivity
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (200 : ℝ)]
  · push Not at hkT
    have hTk : (T : ℝ) ≤ k := by exact_mod_cast hkT
    have hq_mem : q ∈ Icc 1 ⌊(k : ℝ) ^ (1 / 4 : ℝ)⌋₊ := by
      refine mem_Icc.mpr ⟨hq1, Nat.le_floor ?_⟩
      calc (q : ℝ) ≤ Qcut T := by exact_mod_cast hqQ
        _ ≤ (L T) ^ (20 : ℕ) := Nat.floor_le (by positivity)
        _ = (L T) ^ (20 : ℝ) := by rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        _ ≤ 1 * (T : ℝ) ^ (1 / 4 : ℝ) := hL20
        _ ≤ (k : ℝ) ^ (1 / 4 : ℝ) := by
            rw [one_mul]; exact Real.rpow_le_rpow hTpos.le hTk (by norm_num)
    have hend_le : (OAI.LargePrimeGaps.endpointError (k : ℝ) q : ℝ) ≤
        M₀ * (2 : ℝ) ^ (200 : ℝ) * (P.U T : ℝ) * (L T) ^ (-200 : ℝ) := by
      have hsingle := single_le_sum
        (fun q' _ => (OAI.LargePrimeGaps.endpointError (k : ℝ) q').coe_nonneg) hq_mem
      have hbv_k := hx₀ (k : ℝ) (hTx0.trans hTk)
      have hlogk_ge : (1 / 2 : ℝ) * L T ≤ Real.log (k : ℝ) := by
        have hlog2 : Real.log 2 ≤ Real.log (T : ℝ) :=
          Real.log_le_log (by norm_num) (by exact_mod_cast hT2)
        have hLT : L T = Real.log 2 + Real.log (T : ℝ) := Real.log_mul (by norm_num) hTpos.ne'
        linarith [Real.log_le_log hTpos hTk]
      have hrpow_le : (Real.log (k : ℝ)) ^ (-200 : ℝ) ≤
          (2 : ℝ) ^ (200 : ℝ) * (L T) ^ (-200 : ℝ) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1 / 2 : ℝ) * L T)
          hlogk_ge (by norm_num : (-200 : ℝ) ≤ 0)
        have hhalf : ((1 / 2 : ℝ)) ^ (-200 : ℝ) = (2 : ℝ) ^ (200 : ℝ) := by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
        rw [Real.mul_rpow (by norm_num) hLpos.le, hhalf] at h1
        exact h1
      calc (OAI.LargePrimeGaps.endpointError (k : ℝ) q : ℝ)
          ≤ M₀ * (k : ℝ) * (Real.log (k : ℝ)) ^ (-200 : ℝ) := hsingle.trans hbv_k
        _ ≤ M₀ * (P.U T : ℝ) * ((2 : ℝ) ^ (200 : ℝ) * (L T) ^ (-200 : ℝ)) :=
            mul_le_mul (by nlinarith [show (k : ℝ) ≤ P.U T by exact_mod_cast hkU])
              hrpow_le (by positivity) (by positivity)
        _ = M₀ * (2 : ℝ) ^ (200 : ℝ) * (P.U T : ℝ) * (L T) ^ (-200 : ℝ) := by ring
    have hpp_le : Chebyshev.psi (P.U T : ℝ) - Chebyshev.theta (P.U T : ℝ) ≤
        2 * (P.U T : ℝ) * (L T) ^ (-200 : ℝ) := by
      have h1 := Chebyshev.psi_sub_theta_le hUge1
      have hsqrt : Real.sqrt (P.U T : ℝ) = Real.sqrt (P.V : ℝ) * T := by
        rw [hUeq, Real.sqrt_mul hVpos.le, Real.sqrt_sq hTpos.le]
      have hstep1 : 2 * Real.sqrt (P.U T : ℝ) * Real.log (P.U T : ℝ) ≤
          6 * Real.sqrt (P.V : ℝ) * T * L T := by
        rw [hsqrt]
        have hnn : 0 ≤ 2 * (Real.sqrt (P.V : ℝ) * T) := by positivity
        nlinarith [hlogU]
      have hstep2 : 6 * Real.sqrt (P.V : ℝ) * T * L T ≤
          2 * (P.U T : ℝ) * (L T) ^ (-200 : ℝ) := by
        rw [hUeq, hinv200, ← div_eq_mul_inv, le_div_iff₀ hL200pos]
        rw [Real.rpow_one] at hL201b
        have hsqV : 0 < Real.sqrt (P.V : ℝ) := Real.sqrt_pos.mpr hVpos
        have hstep : 3 * Real.sqrt (P.V : ℝ) * (L T) ^ (201 : ℝ) ≤ (P.V : ℝ) * T := by
          have := mul_le_mul_of_nonneg_left hL201b (by positivity : 0 ≤ 3 * Real.sqrt (P.V : ℝ))
          have hcancel : 3 * Real.sqrt (P.V : ℝ) * ((P.V : ℝ) / (3 * Real.sqrt (P.V : ℝ)) * T) =
              (P.V : ℝ) * T := by field_simp [hsqV.ne']
          linarith
        rw [show 6 * Real.sqrt (P.V : ℝ) * T * L T * (L T) ^ (200 : ℝ) =
          2 * T * (3 * Real.sqrt (P.V : ℝ) * (L T) ^ (201 : ℝ)) by rw [h201]; ring]
        nlinarith [hstep, hTpos]
      exact h1.trans (hstep1.trans hstep2)
    calc |h4_thetaAP k q r - (k : ℝ) / q.totient|
        ≤ (OAI.LargePrimeGaps.endpointError (k : ℝ) q : ℝ) +
            (Chebyshev.psi (P.U T : ℝ) - Chebyshev.theta (P.U T : ℝ)) :=
          h4_thetaAP_error_le k (P.U T) q r hkU hrlq hcop
      _ ≤ (M₀ * (2 : ℝ) ^ (200 : ℝ) + 2) * (P.U T : ℝ) * (L T) ^ (-200 : ℝ) := by linarith

private lemma h4_thetaAP_sum_eq_diff (U q r : ℕ) (f : ℕ → ℂ) :
    ∑ p ∈ (Iic U).filter (fun p => p.Prime ∧ Nat.mod p q = r), (Real.log (p : ℝ) : ℂ) * f p =
    ∑ k ∈ range U, ((h4_thetaAP (k + 1) q r - h4_thetaAP k q r : ℝ) : ℂ) * f (k + 1) := by
  induction U with
  | zero =>
    have hemp : (Iic 0).filter (fun p => p.Prime ∧ Nat.mod p q = r) = ∅ := by
      ext p; simp only [mem_filter, mem_Iic, notMem_empty, iff_false, not_and]
      intro hp0 hpr
      have : p = 0 := by omega
      subst this
      exact absurd hpr Nat.not_prime_zero
    rw [hemp]
    simp
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    have hIic : Iic (n + 1) = insert (n + 1) (Iic n) := by
      ext p; simp only [mem_Iic, mem_insert]; omega
    have hnm : n + 1 ∉ Iic n := by simp
    have hstep : h4_thetaAP (n + 1) q r - h4_thetaAP n q r =
        if (n + 1).Prime ∧ Nat.mod (n + 1) q = r then Real.log ((n + 1 : ℕ) : ℝ) else 0 := by
      unfold h4_thetaAP; rw [hIic, filter_insert]
      split_ifs with hc
      · rw [sum_insert (fun hm => hnm (mem_filter.mp hm).1)]; ring
      · ring
    rw [hstep, hIic, filter_insert]
    split_ifs with hc
    · rw [sum_insert (fun hm => hnm (mem_filter.mp hm).1)]; ring
    · simp

private lemma h4_interval_sum_split (g : ℝ → ℂ) (hg : Continuous g) (a : ℝ) (N : ℕ) :
    ∫ t in a..(a + (N : ℝ)), g t =
      ∑ k ∈ range N, ∫ t in (a + (k : ℝ))..(a + ((k + 1 : ℕ) : ℝ)), g t := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm

private lemma h4_psum_class_approx (U q r : ℕ) (β M_err : ℝ) (hM : 0 ≤ M_err) (hq : 1 ≤ q)
    (herr : ∀ k ≤ U, |h4_thetaAP k q r - (k : ℝ) / q.totient| ≤ M_err) :
    ‖(∑ p ∈ (Iic U).filter (fun p => p.Prime ∧ Nat.mod p q = r),
        (Real.log (p : ℝ) : ℂ) * e (-β * (p : ℝ))) -
      (1 / (q.totient : ℂ)) * (∫ t in (0 : ℝ)..(U : ℝ), e (-β * t))‖ ≤
      M_err * (1 + 2 * Real.pi * |β| * U) + 2 * Real.pi * |β| * U := by
  set f : ℕ → ℂ := fun k => e (-β * (k : ℝ))
  set E : ℕ → ℂ := fun k => ((h4_thetaAP k q r - (k : ℝ) / q.totient : ℝ) : ℂ)
  have hE0 : E 0 = 0 := by simp [E, h4_thetaAP_zero]
  have hEnorm : ∀ k ≤ U, ‖E k‖ ≤ M_err := fun k hk => by
    dsimp [E]; rw [Complex.norm_real, Real.norm_eq_abs]; exact herr k hk
  rw [h4_thetaAP_sum_eq_diff U q r f]
  have hsplit : ∑ k ∈ range U, ((h4_thetaAP (k + 1) q r - h4_thetaAP k q r : ℝ) : ℂ) * f (k + 1) =
      (∑ k ∈ range U, (E (k + 1) - E k) * f (k + 1)) +
      (1 / (q.totient : ℂ)) * (∑ k ∈ range U, f (k + 1)) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have hφne : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
    have hinc : ((h4_thetaAP (k + 1) q r - h4_thetaAP k q r : ℝ) : ℂ) =
        (E (k + 1) - E k) + 1 / (q.totient : ℂ) := by
      dsimp [E]; push_cast; field_simp [hφne]; ring
    rw [hinc]; ring
  rw [hsplit, show (∑ k ∈ range U, (E (k + 1) - E k) * f (k + 1)) +
      (1 / (q.totient : ℂ)) * (∑ k ∈ range U, f (k + 1)) -
      (1 / (q.totient : ℂ)) * (∫ t in (0 : ℝ)..(U : ℝ), e (-β * t)) =
      (∑ k ∈ range U, (E (k + 1) - E k) * f (k + 1)) +
      (1 / (q.totient : ℂ)) * ((∑ k ∈ range U, f (k + 1)) -
        ∫ t in (0 : ℝ)..(U : ℝ), e (-β * t)) by ring]
  have hA : ‖∑ k ∈ range U, (E (k + 1) - E k) * f (k + 1)‖ ≤
      M_err * (1 + 2 * Real.pi * |β| * U) := by
    rw [h4_abel_sum E f hE0 U]
    have ht1 : ‖E U * f (U + 1)‖ ≤ M_err := by
      rw [norm_mul, h4_norm_e, mul_one]; exact hEnorm U le_rfl
    have ht2 : ‖∑ k ∈ range U, E (k + 1) * (f (k + 2) - f (k + 1))‖ ≤
        M_err * (2 * Real.pi * |β| * U) := by
      calc ‖∑ k ∈ range U, E (k + 1) * (f (k + 2) - f (k + 1))‖
          ≤ ∑ k ∈ range U, ‖E (k + 1) * (f (k + 2) - f (k + 1))‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ range U, M_err * (2 * Real.pi * |β|) := sum_le_sum fun k hk => by
            rw [norm_mul]
            have hd : ‖f (k + 2) - f (k + 1)‖ ≤ 2 * Real.pi * |β| := by
              have h1 := h4_norm_e_sub_e (-β * ((k + 2 : ℕ) : ℝ)) (-β * ((k + 1 : ℕ) : ℝ))
              rw [show -β * ((k + 2 : ℕ) : ℝ) - -β * ((k + 1 : ℕ) : ℝ) = -β by push_cast; ring,
                abs_neg] at h1
              exact h1
            exact mul_le_mul (hEnorm (k + 1) (mem_range.mp hk)) hd (norm_nonneg _) hM
        _ = M_err * (2 * Real.pi * |β| * U) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    calc ‖E U * f (U + 1) - ∑ k ∈ range U, E (k + 1) * (f (k + 2) - f (k + 1))‖
        ≤ M_err + M_err * (2 * Real.pi * |β| * U) := (norm_sub_le _ _).trans (add_le_add ht1 ht2)
      _ = M_err * (1 + 2 * Real.pi * |β| * U) := by ring
  have hB : ‖(1 / (q.totient : ℂ)) * ((∑ k ∈ range U, f (k + 1)) -
      ∫ t in (0 : ℝ)..(U : ℝ), e (-β * t))‖ ≤ 2 * Real.pi * |β| * U := by
    have hcont : Continuous (fun t : ℝ => e (-β * t)) := h4_continuous_e.comp (by fun_prop)
    have hsplitI := h4_interval_sum_split (fun t => e (-β * t)) hcont 0 U
    simp only [zero_add] at hsplitI; rw [hsplitI]
    have hsub : (∑ k ∈ range U, f (k + 1)) -
        ∑ k ∈ range U, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), e (-β * t) =
        ∑ k ∈ range U, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (f (k + 1) - e (-β * t)) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      have hc : ∫ _t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f (k + 1) = f (k + 1) := by
        rw [intervalIntegral.integral_const,
          show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring, one_smul]
      conv_lhs => rw [← hc]
      rw [← intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _)]
    rw [hsub, norm_mul]
    have hφ_inv : ‖(1 : ℂ) / (q.totient : ℂ)‖ ≤ 1 := by
      rw [one_div, norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.totient_pos.mpr hq)
    have hsum_le : ‖∑ k ∈ range U,
        ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (f (k + 1) - e (-β * t))‖ ≤ 2 * Real.pi * |β| * U := by
      calc ‖∑ k ∈ range U, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (f (k + 1) - e (-β * t))‖
          ≤ ∑ k ∈ range U, ‖∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (f (k + 1) - e (-β * t))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k ∈ range U, (2 * Real.pi * |β|) := sum_le_sum fun k _ => by
            have hb : ∀ t ∈ Set.uIoc (k : ℝ) ((k + 1 : ℕ) : ℝ),
                ‖f (k + 1) - e (-β * t)‖ ≤ 2 * Real.pi * |β| := fun t ht => by
              rw [Set.uIoc_of_le (by push_cast; linarith)] at ht
              have h1 := h4_norm_e_sub_e (-β * ((k + 1 : ℕ) : ℝ)) (-β * t)
              have hdt : |((k + 1 : ℕ) : ℝ) - t| ≤ 1 := by
                rw [abs_le]; have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
                constructor <;> linarith [ht.1, ht.2]
              have h2 : |-β * ((k + 1 : ℕ) : ℝ) - -β * t| ≤ |β| := by
                rw [show -β * ((k + 1 : ℕ) : ℝ) - -β * t = -β * (((k + 1 : ℕ) : ℝ) - t) by ring,
                  abs_mul, abs_neg]
                calc |β| * |((k + 1 : ℕ) : ℝ) - t| ≤ |β| * 1 := mul_le_mul_of_nonneg_left hdt (abs_nonneg _)
                  _ = |β| := mul_one _
              exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
            have hint := intervalIntegral.norm_integral_le_of_norm_le_const hb
            have hlen : |((k + 1 : ℕ) : ℝ) - (k : ℝ)| = 1 := by
              rw [show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring, abs_one]
            simpa [hlen] using hint
        _ = 2 * Real.pi * |β| * U := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    exact (mul_le_mul hφ_inv hsum_le (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  exact (norm_add_le _ _).trans (add_le_add hA hB)

private lemma h4_psum_major_approx (P : QuadParams) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop,
      ∀ q ∈ Icc 1 (Qcut T), ∀ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      ∀ β : ℝ, |β| ≤ Δ T →
        ‖P.Psum T ((a : ℝ) / q + β) -
          ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ) * P.Jint T β‖ ≤
          C * (P.U T : ℝ) * (L T) ^ (-160 : ℝ) := by
  obtain ⟨M, hM, hbv⟩ := h4_thetaAP_uniform_bv P
  have hVpos : (0 : ℝ) < P.V := by exact_mod_cast h4_V_pos P
  set C1 : ℝ := M * (1 + 2 * Real.pi * P.V) + 1
  refine ⟨C1, by positivity, ?_⟩
  filter_upwards [hbv, h4_eventually_L_ge 1, eventually_ge_atTop 2,
    h4_eventually_L_rpow_le 200 2 ((P.V : ℝ) / (2 * Real.pi * P.V + 1))
      (by norm_num) (by positivity)]
    with T hbvT hL1 hT2 hL200
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hLpos : 0 < L T := by linarith
  have hUeq : (P.U T : ℝ) = (P.V : ℝ) * (T : ℝ) ^ 2 := by unfold QuadParams.U; push_cast; ring
  intro q hq a ha β hβ
  set α : ℝ := (a : ℝ) / q + β
  have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
  have hqQ : q ≤ Qcut T := (mem_Icc.mp hq).2
  have hcop : Nat.Coprime a q := (mem_filter.mp ha).2
  have hq_le : (q : ℝ) ≤ (L T) ^ (20 : ℕ) :=
    (by exact_mod_cast hqQ : (q : ℝ) ≤ Qcut T).trans (Nat.floor_le (by positivity))
  have hβU : |β| * (P.U T : ℝ) ≤ (P.V : ℝ) * (L T) ^ (20 : ℕ) := by
    calc |β| * (P.U T : ℝ) ≤ Δ T * (P.U T : ℝ) := mul_le_mul_of_nonneg_right hβ (by positivity)
      _ = (P.V : ℝ) * (L T) ^ (20 : ℕ) := by unfold Δ; rw [hUeq]; field_simp [hTpos.ne']
  set S_all := (Iic (P.U T)).filter Nat.Prime
  set S_cop := S_all.filter (fun p => Nat.Coprime p q)
  set S_non := S_all.filter (fun p => ¬ Nat.Coprime p q)
  set term : ℕ → ℂ := fun p => (Real.log (p : ℝ) : ℂ) * e (-(p : ℝ) * α)
  have hsplit_P : P.Psum T α = (∑ p ∈ S_cop, term p) + (∑ p ∈ S_non, term p) := by
    unfold QuadParams.Psum; exact (sum_filter_add_sum_filter_not S_all _ _).symm
  have hnon_le : ‖∑ p ∈ S_non, term p‖ ≤ (q : ℝ) ^ 2 := by
    have hsub : S_non ⊆ Icc 1 q := fun p hp => by
      have hp1 := mem_filter.mp hp; have hpr : p.Prime := (mem_filter.mp hp1.1).2
      have hdvd : p ∣ q := by by_contra hnd; exact hp1.2 (hpr.coprime_iff_not_dvd.mpr hnd)
      exact mem_Icc.mpr ⟨hpr.pos, Nat.le_of_dvd (by omega) hdvd⟩
    calc ‖∑ p ∈ S_non, term p‖ ≤ ∑ p ∈ S_non, ‖term p‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ S_non, (q : ℝ) := sum_le_sum fun p hp => by
          dsimp [term]; rw [norm_mul, h4_norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
          have hm := mem_Icc.mp (hsub hp)
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hm.1
          have hpq : (p : ℝ) ≤ q := by exact_mod_cast hm.2
          rw [abs_of_nonneg (Real.log_nonneg hp1)]
          linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < p)]
      _ = (S_non.card : ℝ) * q := by simp
      _ ≤ (q : ℝ) ^ 2 := by
          have hc : S_non.card ≤ q := (card_le_card hsub).trans (by simp)
          have hcr : (S_non.card : ℝ) ≤ q := by exact_mod_cast hc
          nlinarith
  set Rset := (range q).filter (fun r => Nat.Coprime r q)
  have hgroup : ∑ p ∈ S_cop, term p =
      ∑ r ∈ Rset, e (-((a : ℝ) * (r : ℝ) / q)) *
        ∑ p ∈ (Iic (P.U T)).filter (fun p => p.Prime ∧ Nat.mod p q = r),
          (Real.log (p : ℝ) : ℂ) * e (-β * (p : ℝ)) := by
    have hmaps : ∀ p ∈ S_cop, Nat.mod p q ∈ Rset := fun p hp => by
      refine mem_filter.mpr ⟨mem_range.mpr (h4_mod_lt p (by omega)), ?_⟩
      exact (h4_coprime_mod_iff p q).mpr (mem_filter.mp hp).2
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun r hr => ?_
    rw [mul_sum]
    have hfilt_eq : S_cop.filter (fun p => Nat.mod p q = r) =
        (Iic (P.U T)).filter (fun p => p.Prime ∧ Nat.mod p q = r) := by
      ext p; simp only [S_cop, S_all, mem_filter]
      refine ⟨fun ⟨⟨⟨h1, h2⟩, _⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨⟨h1, h2⟩, ?_⟩, h3⟩⟩
      rw [← h4_coprime_mod_iff p q, h3]
      exact (mem_filter.mp hr).2
    rw [hfilt_eq]
    refine sum_congr rfl fun p hp => ?_
    set k : ℕ := p / q
    have hdiv : q * k + r = p := by rw [← (mem_filter.mp hp).2.2]; exact h4_div_add_mod p q
    have hphase : e (-(p : ℝ) * α) = e (-((a : ℝ) * (r : ℝ) / q)) * e (-β * (p : ℝ)) := by
      have harg : -(p : ℝ) * α =
          (-((a : ℝ) * (r : ℝ) / q) + (-β * (p : ℝ))) + ((-((a * k : ℕ) : ℤ) : ℤ) : ℝ) := by
        have hpr : (p : ℝ) = (q : ℝ) * (k : ℝ) + r := by exact_mod_cast hdiv.symm
        have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        dsimp [α]; push_cast; rw [hpr]; field_simp [hqne]; ring
      rw [harg, h4_e_add_int, h4_e_add]
    dsimp [term]; rw [hphase]; ring
  set mainP : ℂ := ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ) * P.Jint T β
  have hmain_eq : mainP =
      ∑ r ∈ Rset, e (-((a : ℝ) * (r : ℝ) / q)) * ((1 / (q.totient : ℂ)) * P.Jint T β) := by
    rw [← sum_mul, h4_ramanujan_sum a q hq1 hcop]; dsimp [mainP]; ring
  set M_err : ℝ := M * (P.U T : ℝ) * (L T) ^ (-200 : ℝ)
  have hcop_diff : ‖(∑ p ∈ S_cop, term p) - mainP‖ ≤
      (q : ℝ) * (M_err * (1 + 2 * Real.pi * |β| * P.U T) + 2 * Real.pi * |β| * P.U T) := by
    rw [hgroup, hmain_eq, ← sum_sub_distrib]
    calc ‖∑ r ∈ Rset, (e (-((a : ℝ) * (r : ℝ) / q)) *
            (∑ p ∈ (Iic (P.U T)).filter (fun p => p.Prime ∧ Nat.mod p q = r),
              (Real.log (p : ℝ) : ℂ) * e (-β * (p : ℝ))) -
          e (-((a : ℝ) * (r : ℝ) / q)) * ((1 / (q.totient : ℂ)) * P.Jint T β))‖
        ≤ ∑ r ∈ Rset, ‖e (-((a : ℝ) * (r : ℝ) / q)) *
            ((∑ p ∈ (Iic (P.U T)).filter (fun p => p.Prime ∧ Nat.mod p q = r),
              (Real.log (p : ℝ) : ℂ) * e (-β * (p : ℝ))) -
              (1 / (q.totient : ℂ)) * P.Jint T β)‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun _ _ => by rw [mul_sub])
      _ ≤ ∑ _r ∈ Rset, (M_err * (1 + 2 * Real.pi * |β| * P.U T) + 2 * Real.pi * |β| * P.U T) :=
          sum_le_sum fun r hr => by
            rw [norm_mul, h4_norm_e, one_mul]
            exact h4_psum_class_approx (P.U T) q r β M_err (by positivity) hq1 (hbvT q hq r hr)
      _ = (Rset.card : ℝ) * (M_err * (1 + 2 * Real.pi * |β| * P.U T) + 2 * Real.pi * |β| * P.U T) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * (M_err * (1 + 2 * Real.pi * |β| * P.U T) + 2 * Real.pi * |β| * P.U T) := by
          have hc : Rset.card ≤ q := (card_filter_le _ _).trans_eq (card_range q)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  have htot : ‖P.Psum T α - mainP‖ ≤
      (q : ℝ) * (M_err * (1 + 2 * Real.pi * |β| * P.U T)) +
      ((q : ℝ) * (2 * Real.pi * |β| * P.U T) + (q : ℝ) ^ 2) := by
    rw [hsplit_P, show (∑ p ∈ S_cop, term p) + (∑ p ∈ S_non, term p) - mainP =
      ((∑ p ∈ S_cop, term p) - mainP) + (∑ p ∈ S_non, term p) by ring]
    linarith [(norm_add_le _ _).trans (add_le_add hcop_diff hnon_le)]
  have hL20_ge1 : (1 : ℝ) ≤ (L T) ^ (20 : ℕ) := one_le_pow₀ hL1
  have hβ2 : 2 * Real.pi * |β| * P.U T ≤ 2 * Real.pi * P.V * (L T) ^ (20 : ℕ) := by
    have := mul_le_mul_of_nonneg_left hβU (by positivity : 0 ≤ 2 * Real.pi); linarith
  have hpiece1 : (q : ℝ) * (M_err * (1 + 2 * Real.pi * |β| * P.U T)) ≤
      M * (1 + 2 * Real.pi * P.V) * (P.U T : ℝ) * (L T) ^ (-160 : ℝ) := by
    have hfac : 1 + 2 * Real.pi * |β| * P.U T ≤ (1 + 2 * Real.pi * P.V) * (L T) ^ (20 : ℕ) := by
      nlinarith
    have hrpow : (L T) ^ (20 : ℕ) * ((L T) ^ (-200 : ℝ) * (L T) ^ (20 : ℕ)) = (L T) ^ (-160 : ℝ) := by
      rw [← Real.rpow_natCast (L T) 20, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; norm_num
    calc (q : ℝ) * (M_err * (1 + 2 * Real.pi * |β| * P.U T))
        ≤ (L T) ^ (20 : ℕ) * (M_err * ((1 + 2 * Real.pi * P.V) * (L T) ^ (20 : ℕ))) :=
          mul_le_mul hq_le (mul_le_mul_of_nonneg_left hfac (by positivity)) (by positivity) (by positivity)
      _ = M * (1 + 2 * Real.pi * P.V) * (P.U T : ℝ) *
            ((L T) ^ (20 : ℕ) * ((L T) ^ (-200 : ℝ) * (L T) ^ (20 : ℕ))) := by dsimp [M_err]; ring
      _ = M * (1 + 2 * Real.pi * P.V) * (P.U T : ℝ) * (L T) ^ (-160 : ℝ) := by rw [hrpow]
  have hpiece2 : (q : ℝ) * (2 * Real.pi * |β| * P.U T) + (q : ℝ) ^ 2 ≤
      (P.U T : ℝ) * (L T) ^ (-160 : ℝ) := by
    have h1 : (q : ℝ) * (2 * Real.pi * |β| * P.U T) + (q : ℝ) ^ 2 ≤
        (2 * Real.pi * P.V + 1) * (L T) ^ (40 : ℕ) := by
      have ha1 := mul_le_mul hq_le hβ2 (by positivity) (by positivity)
      have ha2 : (q : ℝ) ^ 2 ≤ ((L T) ^ (20 : ℕ)) ^ 2 := by nlinarith [hq_le]
      have h40 : ((L T) ^ (20 : ℕ)) ^ 2 = (L T) ^ (40 : ℕ) := by ring
      nlinarith
    have h2 : (2 * Real.pi * P.V + 1) * (L T) ^ (40 : ℕ) ≤ (P.U T : ℝ) * (L T) ^ (-160 : ℝ) := by
      rw [Real.rpow_neg hLpos.le 160, hUeq, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos hLpos 160)]
      have h200 : (L T) ^ (40 : ℕ) * (L T) ^ (160 : ℝ) = (L T) ^ (200 : ℝ) := by
        rw [← Real.rpow_natCast (L T) 40, ← Real.rpow_add hLpos]; congr 1; norm_num
      rw [Real.rpow_two] at hL200
      have hden : (0 : ℝ) < 2 * Real.pi * P.V + 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hL200 hden.le
      have hcancel : (2 * Real.pi * P.V + 1) * ((P.V : ℝ) / (2 * Real.pi * P.V + 1) * (T : ℝ) ^ (2 : ℕ)) =
          (P.V : ℝ) * (T : ℝ) ^ (2 : ℕ) := by field_simp [hden.ne']
      rw [mul_assoc, h200]; linarith
    exact h1.trans h2
  calc ‖P.Psum T α - mainP‖
      ≤ M * (1 + 2 * Real.pi * P.V) * (P.U T : ℝ) * (L T) ^ (-160 : ℝ) +
        (P.U T : ℝ) * (L T) ^ (-160 : ℝ) := by linarith
    _ = C1 * (P.U T : ℝ) * (L T) ^ (-160 : ℝ) := by dsimp [C1]; ring

-- Section 4: Complete Quadratic Sum Approximation for Weyl Sums S_j

private lemma h4_mod_injOn (M rem q : ℕ) (hrem : rem ≤ q) :
    Set.InjOn (fun n => Nat.mod n q) (Ioc M (M + rem) : Set ℕ) := by
  have haux : ∀ n₁ n₂ : ℕ, M < n₁ → n₁ ≤ n₂ → n₂ ≤ M + rem →
      Nat.mod n₁ q = Nat.mod n₂ q → n₁ = n₂ := by
    intro n₁ n₂ h1 hle h2 hmod
    have hd1 := h4_div_add_mod n₁ q
    have hd2 := h4_div_add_mod n₂ q
    have hmul : q * (n₂ / q - n₁ / q) = n₂ - n₁ := by
      have hdle : n₁ / q ≤ n₂ / q := Nat.div_le_div_right hle
      zify [hle, hdle] at hd1 hd2 ⊢; linarith
    have hq0 : n₂ / q - n₁ / q = 0 := by
      by_contra hne
      have : q ≤ q * (n₂ / q - n₁ / q) := Nat.le_mul_of_pos_right q (by omega)
      omega
    rw [hq0, mul_zero] at hmul; omega
  intro n₁ hn₁ n₂ hn₂ hmod
  rw [mem_coe, mem_Ioc] at hn₁ hn₂
  rcases le_total n₁ n₂ with hle | hle
  · exact haux n₁ n₂ hn₁.1 hle hn₂.2 hmod
  · exact (haux n₂ n₁ hn₂.1 hle hn₁.2 hmod.symm).symm

private lemma h4_count_mod_partial (M rem q r : ℕ) (hrem : rem ≤ q) :
    ((Ioc M (M + rem)).filter (fun n => Nat.mod n q = r)).card ≤ 1 :=
  card_le_one.mpr fun _ h1 _ h2 =>
    h4_mod_injOn M rem q hrem (mem_filter.mp h1).1 (mem_filter.mp h2).1
      ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)

private lemma h4_count_mod_block (M q r : ℕ) (hr : r < q) :
    ((Ioc M (M + q)).filter (fun n => Nat.mod n q = r)).card = 1 := by
  have hle := h4_count_mod_partial M q q r le_rfl
  have hsub : (Ioc M (M + q)).image (fun n => Nat.mod n q) ⊆ range q := fun x hx => by
    obtain ⟨n, _, rfl⟩ := mem_image.mp hx; exact mem_range.mpr (h4_mod_lt n (by omega))
  have hcard : ((Ioc M (M + q)).image (fun n => Nat.mod n q)).card = q := by
    rw [card_image_of_injOn (h4_mod_injOn M q q le_rfl)]; simp
  have heq : (Ioc M (M + q)).image (fun n => Nat.mod n q) = range q :=
    eq_of_subset_of_card_le hsub (by simp [hcard])
  obtain ⟨n, hn, hmod⟩ := mem_image.mp (by rw [heq]; exact mem_range.mpr hr)
  have hge : 1 ≤ ((Ioc M (M + q)).filter (fun n => Nat.mod n q = r)).card :=
    card_pos.mpr ⟨n, mem_filter.mpr ⟨hn, hmod⟩⟩
  omega

private lemma h4_count_mod_mul (T m q r : ℕ) (hr : r < q) :
    ((Ioc T (T + q * m)).filter (fun n => Nat.mod n q = r)).card = m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hunion : Ioc T (T + q * (k + 1)) = Ioc T (T + q * k) ∪ Ioc (T + q * k) (T + q * k + q) := by
      rw [mul_add, mul_one]; ext n; simp only [mem_Ioc, mem_union]; omega
    have hdisj : Disjoint ((Ioc T (T + q * k)).filter (fun n => Nat.mod n q = r))
        ((Ioc (T + q * k) (T + q * k + q)).filter (fun n => Nat.mod n q = r)) :=
      disjoint_left.mpr fun _ h1 h2 => by
        have := (mem_Ioc.mp (mem_filter.mp h1).1).2; have := (mem_Ioc.mp (mem_filter.mp h2).1).1; omega
    rw [hunion, filter_union, card_union_of_disjoint hdisj, ih, h4_count_mod_block _ q r hr]

private noncomputable def h4_countAP (T k q r : ℕ) : ℝ :=
  (((Ioc T (T + k)).filter (fun n => Nat.mod n q = r)).card : ℝ)

private lemma h4_countAP_zero (T q r : ℕ) : h4_countAP T 0 q r = 0 := by simp [h4_countAP]

private lemma h4_countAP_approx (T k q r : ℕ) (hr : r < q) :
    |h4_countAP T k q r - (k : ℝ) / q| ≤ 1 := by
  set m : ℕ := k / q
  set rem : ℕ := Nat.mod k q
  have hk_eq : q * m + rem = k := h4_div_add_mod k q
  have hrem_lt : rem < q := h4_mod_lt k (by omega)
  have hunion : Ioc T (T + k) = Ioc T (T + q * m) ∪ Ioc (T + q * m) (T + q * m + rem) := by
    ext n; simp only [mem_Ioc, mem_union]; omega
  have hdisj : Disjoint ((Ioc T (T + q * m)).filter (fun n => Nat.mod n q = r))
      ((Ioc (T + q * m) (T + q * m + rem)).filter (fun n => Nat.mod n q = r)) :=
    disjoint_left.mpr fun _ h1 h2 => by
      have := (mem_Ioc.mp (mem_filter.mp h1).1).2; have := (mem_Ioc.mp (mem_filter.mp h2).1).1; omega
  set c_rem := ((Ioc (T + q * m) (T + q * m + rem)).filter (fun n => Nat.mod n q = r)).card
  have hcard_eq : ((Ioc T (T + k)).filter (fun n => Nat.mod n q = r)).card = m + c_rem := by
    rw [hunion, filter_union, card_union_of_disjoint hdisj, h4_count_mod_mul T m q r hr]
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hkq : (k : ℝ) / q = (m : ℝ) + (rem : ℝ) / q := by
    have hkr : (k : ℝ) = (q : ℝ) * m + rem := by exact_mod_cast hk_eq.symm
    rw [hkr]; field_simp [hqpos.ne']
  have hdiff : h4_countAP T k q r - (k : ℝ) / q = (c_rem : ℝ) - (rem : ℝ) / q := by
    unfold h4_countAP; rw [hcard_eq, hkq]; push_cast; ring
  rw [hdiff, abs_le]
  have hrem_le1 : (rem : ℝ) / q ≤ 1 := (div_le_one hqpos).mpr (by exact_mod_cast hrem_lt.le)
  have hc_le1 : (c_rem : ℝ) ≤ 1 := by exact_mod_cast h4_count_mod_partial _ rem q r hrem_lt.le
  constructor <;> linarith [show (0 : ℝ) ≤ (rem : ℝ) / q by positivity, show (0 : ℝ) ≤ c_rem by positivity]

private lemma h4_countAP_sum_eq_diff (T q r : ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ (Ioc T (2 * T)).filter (fun n => Nat.mod n q = r), f n =
    ∑ k ∈ range T, ((h4_countAP T (k + 1) q r - h4_countAP T k q r : ℝ) : ℂ) * f (T + k + 1) := by
  have hgen : ∀ N : ℕ,
      ∑ n ∈ (Ioc T (T + N)).filter (fun n => Nat.mod n q = r), f n =
      ∑ k ∈ range N, ((h4_countAP T (k + 1) q r - h4_countAP T k q r : ℝ) : ℂ) * f (T + k + 1) := by
    intro N; induction N with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ← ih]
      have hIoc : Ioc T (T + (m + 1)) = insert (T + m + 1) (Ioc T (T + m)) := by
        ext n; simp only [mem_Ioc, mem_insert]; omega
      have hnm : T + m + 1 ∉ Ioc T (T + m) := by simp only [mem_Ioc]; omega
      have hstep : h4_countAP T (m + 1) q r - h4_countAP T m q r =
          if Nat.mod (T + m + 1) q = r then 1 else 0 := by
        unfold h4_countAP; rw [hIoc, filter_insert]
        split_ifs with hc
        · rw [card_insert_of_notMem (fun hm => hnm (mem_filter.mp hm).1)]; push_cast; ring
        · ring
      rw [hstep, hIoc, filter_insert]
      split_ifs with hc
      · rw [sum_insert (fun hm => hnm (mem_filter.mp hm).1)]; push_cast; ring
      · simp
  simpa [show T + T = 2 * T by omega] using hgen T

private lemma h4_f_diff_le (P : QuadParams) (b : ℤ) (T : ℕ) (hT : 1 ≤ T)
    (x y : ℝ) (hx1 : (T : ℝ) ≤ x) (hx2 : x ≤ 2 * T)
    (hy1 : (T : ℝ) ≤ y) (hy2 : y ≤ 2 * T + 1) (hxy : |y - x| ≤ 1) :
    |P.f b y - P.f b x| ≤ (5 * (P.A : ℝ) + |(b : ℝ)|) * T := by
  rw [show P.f b y - P.f b x = (y - x) * ((P.A : ℝ) * (y + x) + b) by unfold QuadParams.f; ring, abs_mul]
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hlin : |(P.A : ℝ) * (y + x) + b| ≤ (5 * (P.A : ℝ) + |(b : ℝ)|) * T := by
    calc |(P.A : ℝ) * (y + x) + b| ≤ |(P.A : ℝ) * (y + x)| + |(b : ℝ)| := abs_add_le _ _
      _ = (P.A : ℝ) * (y + x) + |(b : ℝ)| := by rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
      _ ≤ (5 * (P.A : ℝ) + |(b : ℝ)|) * T := by nlinarith [abs_nonneg (b : ℝ), show (0 : ℝ) ≤ P.A by positivity]
  exact (mul_le_mul hxy hlin (abs_nonneg _) zero_le_one).trans (by rw [one_mul])

private lemma h4_S_class_approx (P : QuadParams) (b : ℤ) (T q r : ℕ) (β : ℝ)
    (hT : 1 ≤ T) (hr : r < q) :
    ‖(∑ n ∈ (Ioc T (2 * T)).filter (fun n => Nat.mod n q = r), e (β * P.f b (n : ℝ))) -
      (1 / (q : ℂ)) * P.Iint b T β‖ ≤
      1 + 4 * Real.pi * (5 * (P.A : ℝ) + |(b : ℝ)|) * |β| * (T : ℝ) ^ 2 := by
  set M_f : ℝ := 5 * (P.A : ℝ) + |(b : ℝ)|
  set g : ℝ → ℂ := fun x => e (β * P.f b x)
  set f_seq : ℕ → ℂ := fun k => g ((T + k : ℕ) : ℝ)
  set E : ℕ → ℂ := fun k => ((h4_countAP T k q r - (k : ℝ) / q : ℝ) : ℂ)
  have hE0 : E 0 = 0 := by simp [E, h4_countAP_zero]
  have hEnorm : ∀ k : ℕ, ‖E k‖ ≤ 1 := fun k => by
    dsimp [E]; rw [Complex.norm_real, Real.norm_eq_abs]; exact h4_countAP_approx T k q r hr
  have hrew : ∑ n ∈ (Ioc T (2 * T)).filter (fun n => Nat.mod n q = r), g (n : ℝ) =
      ∑ k ∈ range T, ((h4_countAP T (k + 1) q r - h4_countAP T k q r : ℝ) : ℂ) * f_seq (k + 1) :=
    (h4_countAP_sum_eq_diff T q r (fun n => g (n : ℝ))).trans (sum_congr rfl fun _ _ => by congr 1)
  rw [hrew]
  have hsplit : ∑ k ∈ range T, ((h4_countAP T (k + 1) q r - h4_countAP T k q r : ℝ) : ℂ) * f_seq (k + 1) =
      (∑ k ∈ range T, (E (k + 1) - E k) * f_seq (k + 1)) +
      (1 / (q : ℂ)) * (∑ k ∈ range T, f_seq (k + 1)) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have hqne : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hinc : ((h4_countAP T (k + 1) q r - h4_countAP T k q r : ℝ) : ℂ) =
        (E (k + 1) - E k) + 1 / (q : ℂ) := by dsimp [E]; push_cast; field_simp [hqne]; ring
    rw [hinc]; ring
  rw [hsplit, show (∑ k ∈ range T, (E (k + 1) - E k) * f_seq (k + 1)) +
      (1 / (q : ℂ)) * (∑ k ∈ range T, f_seq (k + 1)) - (1 / (q : ℂ)) * P.Iint b T β =
      (∑ k ∈ range T, (E (k + 1) - E k) * f_seq (k + 1)) +
      (1 / (q : ℂ)) * ((∑ k ∈ range T, f_seq (k + 1)) - P.Iint b T β) by ring]
  have hA : ‖∑ k ∈ range T, (E (k + 1) - E k) * f_seq (k + 1)‖ ≤
      1 + 2 * Real.pi * M_f * |β| * (T : ℝ) ^ 2 := by
    rw [h4_abel_sum E f_seq hE0 T]
    have ht1 : ‖E T * f_seq (T + 1)‖ ≤ 1 := by rw [norm_mul, h4_norm_e, mul_one]; exact hEnorm T
    have ht2 : ‖∑ k ∈ range T, E (k + 1) * (f_seq (k + 2) - f_seq (k + 1))‖ ≤
        2 * Real.pi * M_f * |β| * (T : ℝ) ^ 2 := by
      calc ‖∑ k ∈ range T, E (k + 1) * (f_seq (k + 2) - f_seq (k + 1))‖
          ≤ ∑ k ∈ range T, ‖E (k + 1) * (f_seq (k + 2) - f_seq (k + 1))‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ range T, (2 * Real.pi * M_f * |β| * T) := sum_le_sum fun k hk => by
            have hklt : k < T := mem_range.mp hk; rw [norm_mul]
            have h1 := h4_norm_e_sub_e (β * P.f b ((T + (k + 2) : ℕ) : ℝ))
              (β * P.f b ((T + (k + 1) : ℕ) : ℝ))
            have harg : |β * P.f b ((T + (k + 2) : ℕ) : ℝ) - β * P.f b ((T + (k + 1) : ℕ) : ℝ)| ≤
                |β| * (M_f * T) := by
              rw [← mul_sub, abs_mul]
              refine mul_le_mul_of_nonneg_left (h4_f_diff_le P b T hT _ _
                (by exact_mod_cast (by omega : T ≤ T + (k + 1)))
                (by exact_mod_cast (by omega : T + (k + 1) ≤ 2 * T))
                (by exact_mod_cast (by omega : T ≤ T + (k + 2)))
                (by exact_mod_cast (by omega : T + (k + 2) ≤ 2 * T + 1))
                (by rw [show ((T + (k + 2) : ℕ) : ℝ) - ((T + (k + 1) : ℕ) : ℝ) = 1 by push_cast; ring, abs_one]))
                (abs_nonneg _)
            have hd : ‖f_seq (k + 2) - f_seq (k + 1)‖ ≤ 2 * Real.pi * M_f * |β| * T := by
              calc ‖f_seq (k + 2) - f_seq (k + 1)‖ ≤ 2 * Real.pi * (|β| * (M_f * T)) :=
                    h1.trans (mul_le_mul_of_nonneg_left harg (by positivity))
                _ = 2 * Real.pi * M_f * |β| * T := by ring
            exact (mul_le_mul (hEnorm (k + 1)) hd (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
        _ = 2 * Real.pi * M_f * |β| * (T : ℝ) ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    exact (norm_sub_le _ _).trans (add_le_add ht1 ht2)
  have hB : ‖(1 / (q : ℂ)) * ((∑ k ∈ range T, f_seq (k + 1)) - P.Iint b T β)‖ ≤
      2 * Real.pi * M_f * |β| * (T : ℝ) ^ 2 := by
    have hcont : Continuous g := by dsimp [g, QuadParams.f]; exact h4_continuous_e.comp (by fun_prop)
    have hsplitI := h4_interval_sum_split g hcont (T : ℝ) T
    rw [show (T : ℝ) + (T : ℝ) = 2 * T by ring] at hsplitI
    have hIeq : P.Iint b T β =
        ∑ k ∈ range T, ∫ x in ((T : ℝ) + k)..((T : ℝ) + ((k + 1 : ℕ) : ℝ)), g x := hsplitI
    rw [hIeq]
    have hsub : (∑ k ∈ range T, f_seq (k + 1)) -
        ∑ k ∈ range T, ∫ x in ((T : ℝ) + k)..((T : ℝ) + ((k + 1 : ℕ) : ℝ)), g x =
        ∑ k ∈ range T, ∫ x in ((T : ℝ) + k)..((T : ℝ) + ((k + 1 : ℕ) : ℝ)), (f_seq (k + 1) - g x) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      have hc : ∫ _x in ((T : ℝ) + k)..((T : ℝ) + ((k + 1 : ℕ) : ℝ)), f_seq (k + 1) = f_seq (k + 1) := by
        rw [intervalIntegral.integral_const,
          show ((T : ℝ) + ((k + 1 : ℕ) : ℝ)) - ((T : ℝ) + k) = 1 by push_cast; ring, one_smul]
      conv_lhs => rw [← hc]
      rw [← intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _)]
    rw [hsub, norm_mul]
    have hq_inv : ‖(1 : ℂ) / (q : ℂ)‖ ≤ 1 := by
      rw [one_div, norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q))
    have hsum_le : ‖∑ k ∈ range T,
        ∫ x in ((T : ℝ) + k)..((T : ℝ) + ((k + 1 : ℕ) : ℝ)), (f_seq (k + 1) - g x)‖ ≤
        2 * Real.pi * M_f * |β| * (T : ℝ) ^ 2 := by
      calc ‖∑ k ∈ range T, ∫ x in ((T : ℝ) + k)..((T : ℝ) + ((k + 1 : ℕ) : ℝ)), (f_seq (k + 1) - g x)‖
          ≤ ∑ k ∈ range T, ‖∫ x in ((T : ℝ) + k)..((T : ℝ) + ((k + 1 : ℕ) : ℝ)), (f_seq (k + 1) - g x)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k ∈ range T, (2 * Real.pi * M_f * |β| * T) := sum_le_sum fun k hk => by
            have hklt : k < T := mem_range.mp hk
            have hb : ∀ x ∈ Set.uIoc ((T : ℝ) + k) ((T : ℝ) + ((k + 1 : ℕ) : ℝ)),
                ‖f_seq (k + 1) - g x‖ ≤ 2 * Real.pi * M_f * |β| * T := fun x hx => by
              rw [Set.uIoc_of_le (by push_cast; linarith)] at hx
              have h1 := h4_norm_e_sub_e (β * P.f b ((T + (k + 1) : ℕ) : ℝ)) (β * P.f b x)
              have hk1r : ((k + 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast (by omega : k + 1 ≤ T)
              have hcast : ((T + (k + 1) : ℕ) : ℝ) = (T : ℝ) + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
              have harg : |β * P.f b ((T + (k + 1) : ℕ) : ℝ) - β * P.f b x| ≤ |β| * (M_f * T) := by
                rw [← mul_sub, abs_mul]
                refine mul_le_mul_of_nonneg_left (h4_f_diff_le P b T hT x _
                  (by linarith [hx.1, show (0 : ℝ) ≤ k by positivity])
                  (by linarith [hx.2])
                  (by exact_mod_cast (by omega : T ≤ T + (k + 1)))
                  (by exact_mod_cast (by omega : T + (k + 1) ≤ 2 * T + 1))
                  (by rw [abs_le]; have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
                      constructor <;> linarith [hx.1, hx.2])) (abs_nonneg _)
              calc ‖f_seq (k + 1) - g x‖ ≤ 2 * Real.pi * (|β| * (M_f * T)) :=
                    h1.trans (mul_le_mul_of_nonneg_left harg (by positivity))
                _ = 2 * Real.pi * M_f * |β| * T := by ring
            have hint := intervalIntegral.norm_integral_le_of_norm_le_const hb
            have hlen : |((T : ℝ) + ((k + 1 : ℕ) : ℝ)) - ((T : ℝ) + k)| = 1 := by
              rw [show ((T : ℝ) + ((k + 1 : ℕ) : ℝ)) - ((T : ℝ) + k) = 1 by push_cast; ring, abs_one]
            simpa [hlen] using hint
        _ = 2 * Real.pi * M_f * |β| * (T : ℝ) ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    exact (mul_le_mul hq_inv hsum_le (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  linarith [(norm_add_le _ _).trans (add_le_add hA hB)]

private lemma h4_S_major_approx (P : QuadParams) (b : ℤ) (T a q : ℕ) (β : ℝ)
    (hT : 1 ≤ T) (hq : 1 ≤ q) :
    ‖P.S b T ((a : ℝ) / q + β) - (P.Gsum b a q / (q : ℂ)) * P.Iint b T β‖ ≤
      (q : ℝ) * (1 + 4 * Real.pi * (5 * (P.A : ℝ) + |(b : ℝ)|) * |β| * (T : ℝ) ^ 2) := by
  have hS_nat : P.S b T ((a : ℝ) / q + β) =
      ∑ n ∈ Ioc T (2 * T), e (((a : ℝ) / q + β) * (P.fInt b (n : ℤ) : ℝ)) := by
    unfold QuadParams.S; symm
    refine sum_nbij (fun n : ℕ => (n : ℤ))
      (fun n hn => by rw [mem_Ioc] at hn ⊢; constructor <;> exact_mod_cast (by omega : _))
      (fun _ _ _ _ h => Int.ofNat.inj h)
      (fun t ht => by
        rw [mem_coe, mem_Ioc] at ht
        exact ⟨t.toNat, by rw [mem_coe, mem_Ioc]; omega, Int.toNat_of_nonneg (by omega)⟩)
      (fun _ _ => rfl)
  rw [hS_nat]
  rw [← sum_fiberwise_of_maps_to (fun n (_ : n ∈ Ioc T (2 * T)) =>
    mem_range.mpr (h4_mod_lt n (q := q) (by omega)))]
  have hsplit_S : ∑ r ∈ range q, ∑ n ∈ (Ioc T (2 * T)).filter (fun n => Nat.mod n q = r),
        e (((a : ℝ) / q + β) * (P.fInt b (n : ℤ) : ℝ)) =
      ∑ r ∈ range q, e ((a : ℝ) * (P.fInt b (r : ℤ) : ℝ) / q) *
        ∑ n ∈ (Ioc T (2 * T)).filter (fun n => Nat.mod n q = r), e (β * P.f b (n : ℝ)) := by
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have hdiv : q * (n / q) + r = n := by rw [← (mem_filter.mp hn).2]; exact h4_div_add_mod n q
    have hfc : (P.fInt b (n : ℤ) : ℝ) = P.f b (n : ℝ) := by
      unfold QuadParams.fInt QuadParams.f; push_cast; ring
    have hdiff_int : ∃ m : ℤ, P.fInt b (n : ℤ) - P.fInt b (r : ℤ) = (q : ℤ) * m := by
      refine ⟨((n / q : ℕ) : ℤ) * ((P.A : ℤ) * ((n : ℤ) + r) + b), ?_⟩
      unfold QuadParams.fInt
      have hdivz : (n : ℤ) - r = (q : ℤ) * ((n / q : ℕ) : ℤ) := by
        have : (q : ℤ) * ((n / q : ℕ) : ℤ) + r = n := by exact_mod_cast hdiv
        linarith
      calc (P.A : ℤ) * (n : ℤ) ^ 2 + b * n - ((P.A : ℤ) * (r : ℤ) ^ 2 + b * r)
          = ((n : ℤ) - r) * ((P.A : ℤ) * ((n : ℤ) + r) + b) := by ring
        _ = (q : ℤ) * (((n / q : ℕ) : ℤ) * ((P.A : ℤ) * ((n : ℤ) + r) + b)) := by rw [hdivz]; ring
    obtain ⟨m, hm⟩ := hdiff_int
    have harg : ((a : ℝ) / q + β) * (P.fInt b (n : ℤ) : ℝ) =
        ((a : ℝ) * (P.fInt b (r : ℤ) : ℝ) / q + β * P.f b (n : ℝ)) + (((a : ℤ) * m : ℤ) : ℝ) := by
      have hmr : (P.fInt b (n : ℤ) : ℝ) = (P.fInt b (r : ℤ) : ℝ) + (q : ℝ) * m := by
        have : (P.fInt b (n : ℤ) : ℝ) - (P.fInt b (r : ℤ) : ℝ) = (q : ℝ) * m := by exact_mod_cast hm
        linarith
      have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      rw [add_mul, hfc]
      have h1 : (a : ℝ) / q * P.f b (n : ℝ) =
          (a : ℝ) * (P.fInt b (r : ℤ) : ℝ) / q + (a : ℝ) * m := by
        rw [← hfc, hmr]; field_simp [hqne]
      push_cast; linarith
    rw [harg, h4_e_add_int, h4_e_add]
  rw [hsplit_S]
  have hmain_eq : (P.Gsum b a q / (q : ℂ)) * P.Iint b T β =
      ∑ r ∈ range q, e ((a : ℝ) * (P.fInt b (r : ℤ) : ℝ) / q) * ((1 / (q : ℂ)) * P.Iint b T β) := by
    unfold QuadParams.Gsum; rw [← sum_mul]; ring
  rw [hmain_eq, ← sum_sub_distrib]
  calc ‖∑ r ∈ range q, (e ((a : ℝ) * (P.fInt b (r : ℤ) : ℝ) / q) *
          (∑ n ∈ (Ioc T (2 * T)).filter (fun n => Nat.mod n q = r), e (β * P.f b (n : ℝ))) -
        e ((a : ℝ) * (P.fInt b (r : ℤ) : ℝ) / q) * ((1 / (q : ℂ)) * P.Iint b T β))‖
      ≤ ∑ r ∈ range q, ‖e ((a : ℝ) * (P.fInt b (r : ℤ) : ℝ) / q) *
          ((∑ n ∈ (Ioc T (2 * T)).filter (fun n => Nat.mod n q = r), e (β * P.f b (n : ℝ))) -
            (1 / (q : ℂ)) * P.Iint b T β)‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun _ _ => by rw [mul_sub])
    _ ≤ ∑ _r ∈ range q, (1 + 4 * Real.pi * (5 * (P.A : ℝ) + |(b : ℝ)|) * |β| * (T : ℝ) ^ 2) :=
        sum_le_sum fun r hr => by
          rw [norm_mul, h4_norm_e, one_mul]
          exact h4_S_class_approx P b T q r β hT (mem_range.mp hr)
    _ = (q : ℝ) * (1 + 4 * Real.pi * (5 * (P.A : ℝ) + |(b : ℝ)|) * |β| * (T : ℝ) ^ 2) := by
        rw [sum_const, card_range, nsmul_eq_mul]

-- Section 5: Factor Bounds, Major-Arc Geometry, and Total Approximation

private lemma h4_norm_S_le (P : QuadParams) (b : ℤ) (T : ℕ) (α : ℝ) : ‖P.S b T α‖ ≤ T := by
  unfold QuadParams.S
  calc ‖∑ t ∈ Ioc (T : ℤ) (2 * (T : ℤ)), e (α * (P.fInt b t : ℝ))‖
      ≤ ∑ _t ∈ Ioc (T : ℤ) (2 * (T : ℤ)), (1 : ℝ) :=
        (norm_sum_le _ _).trans (sum_le_sum fun _ _ => (h4_norm_e _).le)
    _ = ((Ioc (T : ℤ) (2 * (T : ℤ))).card : ℝ) := by simp
    _ = T := by have : (Ioc (T : ℤ) (2 * (T : ℤ))).card = T := by rw [Int.card_Ioc]; omega
                exact_mod_cast this

private lemma h4_norm_Gsum_le (P : QuadParams) (b : ℤ) (a q : ℕ) : ‖P.Gsum b a q‖ ≤ q := by
  unfold QuadParams.Gsum
  exact ((norm_sum_le _ _).trans (sum_le_sum fun _ _ => (h4_norm_e _).le)).trans (by simp)

private lemma h4_norm_Iint_le (P : QuadParams) (b : ℤ) (T : ℕ) (β : ℝ) : ‖P.Iint b T β‖ ≤ T := by
  unfold QuadParams.Iint
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ))
    (f := fun x => e (β * P.f b x)) (a := (T : ℝ)) (b := 2 * T) (fun _ _ => (h4_norm_e _).le)
  have hlen : |2 * (T : ℝ) - T| = T := by rw [show 2 * (T : ℝ) - T = T by ring, abs_of_nonneg (by positivity)]
  simpa [hlen] using h1

private lemma h4_norm_Smodel_le (P : QuadParams) (b : ℤ) (T a q : ℕ) (β : ℝ) (hq : 1 ≤ q) :
    ‖(P.Gsum b a q / (q : ℂ)) * P.Iint b T β‖ ≤ T := by
  rw [norm_mul, norm_div, Complex.norm_natCast]
  have hG : ‖P.Gsum b a q‖ / q ≤ 1 :=
    (div_le_one (by exact_mod_cast (by omega : 0 < q))).mpr (h4_norm_Gsum_le P b a q)
  exact (mul_le_mul hG (h4_norm_Iint_le P b T β) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])

private lemma h4_norm_Psum_le (P : QuadParams) (T : ℕ) (α : ℝ) (hU : 1 ≤ P.U T) :
    ‖P.Psum T α‖ ≤ (P.U T : ℝ) * Real.log (P.U T : ℝ) := by
  unfold QuadParams.Psum
  set S := (Iic (P.U T)).filter Nat.Prime
  have hsub : S ⊆ Ioc 0 (P.U T) := fun p hp => by
    rw [mem_filter, mem_Iic] at hp; exact mem_Ioc.mpr ⟨hp.2.pos, hp.1⟩
  calc ‖∑ p ∈ S, (Real.log (p : ℝ) : ℂ) * e (-(p : ℝ) * α)‖
      ≤ ∑ p ∈ S, ‖(Real.log (p : ℝ) : ℂ) * e (-(p : ℝ) * α)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ S, Real.log (P.U T : ℝ) := sum_le_sum fun p hp => by
        rw [norm_mul, h4_norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have hm := mem_filter.mp hp
        rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hm.2.one_lt.le))]
        exact Real.log_le_log (by exact_mod_cast hm.2.pos) (by exact_mod_cast mem_Iic.mp hm.1)
    _ = (S.card : ℝ) * Real.log (P.U T : ℝ) := by simp
    _ ≤ (P.U T : ℝ) * Real.log (P.U T : ℝ) := by
        have hc : S.card ≤ P.U T := (card_le_card hsub).trans (by simp)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.log_nonneg (by exact_mod_cast hU))

private noncomputable def h4_arcPairs (T : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 (Qcut T)).biUnion fun q => ((range q).filter (fun a => Nat.Coprime a q)).image (fun a => (q, a))

private lemma h4_majorSet_eq_biUnion (T : ℕ) :
    majorSet T = ⋃ p ∈ h4_arcPairs T, majorArc T p.2 p.1 := by
  ext x; simp only [majorSet, h4_arcPairs, Set.mem_iUnion, mem_biUnion, mem_image]
  exact ⟨fun ⟨q, hq, a, ha, hx⟩ => ⟨(q, a), ⟨q, hq, a, ha, rfl⟩, hx⟩,
    fun ⟨⟨q, a⟩, ⟨q', hq', a', ha', heq⟩, hx⟩ => by
      have h1 : q' = q := congrArg Prod.fst heq
      have h2 : a' = a := congrArg Prod.snd heq
      subst h1; subst h2; exact ⟨q', hq', a', ha', hx⟩⟩

private lemma h4_sum_arcPairs {β : Type*} [AddCommMonoid β] (T : ℕ) (F : ℕ → ℕ → β) :
    ∑ p ∈ h4_arcPairs T, F p.1 p.2 =
      ∑ q ∈ Icc 1 (Qcut T), ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), F q a := by
  unfold h4_arcPairs
  rw [sum_biUnion]
  · exact sum_congr rfl fun _ _ => sum_image fun _ _ _ _ h => congrArg Prod.snd h
  · intro _ _ _ _ hne; rw [Function.onFun, disjoint_left]; intro _ h1 h2
    obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, heq⟩ := mem_image.mp h2
    exact hne (congrArg Prod.fst heq).symm

private lemma h4_card_arcPairs_le (T : ℕ) : (h4_arcPairs T).card ≤ (Qcut T) ^ 2 := by
  rw [show (h4_arcPairs T).card = ∑ p ∈ h4_arcPairs T, (1 : ℕ) by simp,
    h4_sum_arcPairs T (fun _ _ => (1 : ℕ))]
  calc ∑ q ∈ Icc 1 (Qcut T), ∑ _a ∈ (range q).filter (fun a => Nat.Coprime a q), (1 : ℕ)
      ≤ ∑ _q ∈ Icc 1 (Qcut T), Qcut T := sum_le_sum fun q hq => by
        simp only [sum_const, smul_eq_mul, mul_one]
        exact ((card_filter_le _ _).trans_eq (card_range q)).trans (mem_Icc.mp hq).2
    _ = (Qcut T) ^ 2 := by simp [sq]

private lemma h4_measurableSet_majorSet (T : ℕ) : MeasurableSet (majorSet T) := by
  rw [h4_majorSet_eq_biUnion]; exact Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc

private lemma h4_majorSet_subset (T : ℕ) (hΔpos : 0 < Δ T) (_hQ1 : 1 ≤ Qcut T)
    (hsep : 3 * Δ T ≤ 1 / (Qcut T : ℝ)) :
    majorSet T ⊆ Set.Ioc (-2 * Δ T) (1 - 2 * Δ T) := by
  intro x hx; rw [majorSet] at hx; simp only [Set.mem_iUnion] at hx
  obtain ⟨q, hq, a, ha, hmem⟩ := hx
  have hq1 : 1 ≤ q := (mem_Icc.mp hq).1; have hqQ : q ≤ Qcut T := (mem_Icc.mp hq).2
  have haq : a < q := mem_range.mp (mem_filter.mp ha).1
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have ha_le : (a : ℝ) / q ≤ 1 - 1 / (Qcut T : ℝ) := by
    have h1 : (a : ℝ) + 1 ≤ q := by exact_mod_cast haq
    have h2 : (a : ℝ) / q ≤ 1 - 1 / q := by rw [le_sub_iff_add_le, ← add_div, div_le_one hqpos]; linarith
    have h3 : 1 / (Qcut T : ℝ) ≤ 1 / q := one_div_le_one_div_of_le hqpos (by exact_mod_cast hqQ)
    linarith
  exact ⟨by linarith [hmem.1, show (0 : ℝ) ≤ (a : ℝ) / q by positivity], by linarith [hmem.2]⟩

private lemma h4_majorArcs_pairwiseDisjoint (T : ℕ) (_hQ1 : 1 ≤ Qcut T)
    (hsep : 2 * Δ T < 1 / ((Qcut T : ℝ) ^ 2)) :
    Set.PairwiseDisjoint (h4_arcPairs T : Set (ℕ × ℕ)) (fun p => majorArc T p.2 p.1) := by
  intro p₁ hp₁ p₂ hp₂ hne; rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
  rw [mem_coe, h4_arcPairs, mem_biUnion] at hp₁ hp₂
  obtain ⟨q₁, hq₁, hp₁'⟩ := hp₁; obtain ⟨a₁, ha₁, rfl⟩ := mem_image.mp hp₁'
  obtain ⟨q₂, hq₂, hp₂'⟩ := hp₂; obtain ⟨a₂, ha₂, rfl⟩ := mem_image.mp hp₂'
  have hq₁1 : 1 ≤ q₁ := (mem_Icc.mp hq₁).1; have hq₁Q : q₁ ≤ Qcut T := (mem_Icc.mp hq₁).2
  have hq₂1 : 1 ≤ q₂ := (mem_Icc.mp hq₂).1; have hq₂Q : q₂ ≤ Qcut T := (mem_Icc.mp hq₂).2
  have hcop₁ : Nat.Coprime a₁ q₁ := (mem_filter.mp ha₁).2
  have hcop₂ : Nat.Coprime a₂ q₂ := (mem_filter.mp ha₂).2
  have hcross_ne : a₁ * q₂ ≠ a₂ * q₁ := fun heq => by
    have h1 : q₁ ∣ q₂ := hcop₁.symm.dvd_of_dvd_mul_left ⟨a₂, by linarith⟩
    have h2 : q₂ ∣ q₁ := hcop₂.symm.dvd_of_dvd_mul_left ⟨a₁, by linarith⟩
    have hqq : q₁ = q₂ := Nat.dvd_antisymm h1 h2; subst hqq
    have haa : a₁ = a₂ := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q₁) heq; subst haa
    exact hne rfl
  have hnum : (1 : ℝ) ≤ |((a₁ * q₂ : ℕ) : ℝ) - ((a₂ * q₁ : ℕ) : ℝ)| := by
    have hz : ((a₁ * q₂ : ℕ) : ℤ) ≠ ((a₂ * q₁ : ℕ) : ℤ) := by exact_mod_cast hcross_ne
    have habs : (1 : ℤ) ≤ |((a₁ * q₂ : ℕ) : ℤ) - ((a₂ * q₁ : ℕ) : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.mpr hz)
    exact_mod_cast habs
  have hq₁pos : (0 : ℝ) < q₁ := by exact_mod_cast (by omega : 0 < q₁)
  have hq₂pos : (0 : ℝ) < q₂ := by exact_mod_cast (by omega : 0 < q₂)
  have hdist_ge : 1 / ((Qcut T : ℝ) ^ 2) ≤ |(a₁ : ℝ) / q₁ - (a₂ : ℝ) / q₂| := by
    rw [show (a₁ : ℝ) / q₁ - (a₂ : ℝ) / q₂ =
      (((a₁ * q₂ : ℕ) : ℝ) - ((a₂ * q₁ : ℕ) : ℝ)) / ((q₁ : ℝ) * q₂) by
        push_cast; field_simp [hq₁pos.ne', hq₂pos.ne'],
      abs_div, abs_of_pos (mul_pos hq₁pos hq₂pos)]
    have hden_le : (q₁ : ℝ) * q₂ ≤ (Qcut T : ℝ) ^ 2 := by
      have h1 : (q₁ : ℝ) ≤ Qcut T := by exact_mod_cast hq₁Q
      have h2 : (q₂ : ℝ) ≤ Qcut T := by exact_mod_cast hq₂Q
      nlinarith
    exact (one_div_le_one_div_of_le (mul_pos hq₁pos hq₂pos) hden_le).trans
      (div_le_div_of_nonneg_right hnum (mul_pos hq₁pos hq₂pos).le)
  have hdist_le : |(a₁ : ℝ) / q₁ - (a₂ : ℝ) / q₂| ≤ 2 * Δ T := by
    rw [abs_le]; constructor <;> linarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2]
  linarith

private lemma h4_four_factor_diff (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : ℂ) :
    x₁ * x₂ * x₃ * x₄ - y₁ * y₂ * y₃ * y₄ =
      (x₁ - y₁) * x₂ * x₃ * x₄ + y₁ * (x₂ - y₂) * x₃ * x₄ +
      y₁ * y₂ * (x₃ - y₃) * x₄ + y₁ * y₂ * y₃ * (x₄ - y₄) := by ring

private lemma h4_model_factor (μ φ q ec1 ec2 g₁ g₂ g₃ i₁ i₂ i₃ j : ℂ)
    (hq : q ≠ 0) (hφ : φ ≠ 0) :
    μ / (φ * q ^ 3) * (ec1 * g₁ * g₂ * g₃) * (ec2 * i₁ * i₂ * i₃ * j) =
      ec1 * ec2 * (g₁ / q * i₁) * (g₂ / q * i₂) * (g₃ / q * i₃) * (μ / φ * j) := by
  field_simp [hq, hφ]

theorem major_arc_total_approx (P : HurwitzCore.QuadParams) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in Filter.atTop,
      ‖(∫ α in HurwitzCore.majorSet T, P.integrand T α) -
        (∑ q ∈ Finset.Icc 1 (HurwitzCore.Qcut T), P.cq q) * P.archMain T‖ ≤
        C * (T : ℝ) ^ 3 * (HurwitzCore.L T) ^ (-100 : ℝ) ∧
      HurwitzCore.majorSet T ⊆ Set.Ioc (-2 * HurwitzCore.Δ T) (1 - 2 * HurwitzCore.Δ T) ∧
      MeasurableSet (HurwitzCore.majorSet T) ∧
      MeasureTheory.IntegrableOn (P.integrand T)
        (Set.Ioc (-2 * HurwitzCore.Δ T) (1 - 2 * HurwitzCore.Δ T)) := by
  obtain ⟨C_P, hCP_pos, hP_approx⟩ := h4_psum_major_approx P
  have hVpos : (0 : ℝ) < P.V := by exact_mod_cast h4_V_pos P
  set B₁ : ℝ := 1 + 4 * Real.pi * (5 * (P.A : ℝ) + |(P.b₁ : ℝ)|)
  set B₂ : ℝ := 1 + 4 * Real.pi * (5 * (P.A : ℝ) + |(P.b₂ : ℝ)|)
  set B₃ : ℝ := 1 + 4 * Real.pi * (5 * (P.A : ℝ) + |(P.b₃ : ℝ)|)
  set C_S : ℝ := 3 * (B₁ + B₂ + B₃)
  set C_tot : ℝ := 2 * (P.V : ℝ) * (C_S + C_P)
  refine ⟨C_tot, by positivity, ?_⟩
  filter_upwards [hP_approx, h4_eventually_L_ge 2, eventually_ge_atTop (max P.V 2),
    h4_eventually_L_rpow_le 60 2 (1 / 4) (by norm_num) (by norm_num),
    h4_eventually_L_rpow_le 201 1 1 (by norm_num) (by norm_num)]
    with T hP_T hL2 hTge hL60 hL201
  have hT2 : 2 ≤ T := le_trans (le_max_right _ _) hTge
  have hTV : P.V ≤ T := le_trans (le_max_left _ _) hTge
  have hT1 : 1 ≤ T := by omega
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hL1 : (1 : ℝ) ≤ L T := by linarith
  have hLpos : 0 < L T := by linarith
  have hΔpos : 0 < Δ T := by unfold Δ; positivity
  have hQ1 : 1 ≤ Qcut T := Nat.le_floor (by exact_mod_cast one_le_pow₀ hL1 (n := 20))
  have hQle : (Qcut T : ℝ) ≤ (L T) ^ (20 : ℕ) := Nat.floor_le (by positivity)
  have hQpos : (0 : ℝ) < Qcut T := by exact_mod_cast (by omega : 0 < Qcut T)
  have hΔQ2 : 4 * Δ T * ((Qcut T : ℝ) ^ 2) ≤ 1 := by
    unfold Δ
    have h60 : (L T) ^ (20 : ℕ) * ((L T) ^ (20 : ℕ)) ^ 2 = (L T) ^ (60 : ℝ) := by
      rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [Real.rpow_two] at hL60
    calc 4 * ((L T) ^ (20 : ℕ) / (T : ℝ) ^ (2 : ℕ)) * (Qcut T : ℝ) ^ 2
        ≤ 4 * ((L T) ^ (20 : ℕ) / (T : ℝ) ^ (2 : ℕ)) * ((L T) ^ (20 : ℕ)) ^ 2 := by gcongr
      _ = 4 * (L T) ^ (60 : ℝ) / (T : ℝ) ^ (2 : ℕ) := by rw [← h60]; ring
      _ ≤ 4 * ((1 / 4 : ℝ) * (T : ℝ) ^ (2 : ℕ)) / (T : ℝ) ^ (2 : ℕ) := by gcongr
      _ = 1 := by field_simp [hTpos.ne']
  have hsep2 : 2 * Δ T < 1 / ((Qcut T : ℝ) ^ 2) := by
    rw [lt_div_iff₀ (sq_pos_of_pos hQpos)]; linarith [show 0 < Δ T * (Qcut T : ℝ) ^ 2 by positivity]
  have hsep3 : 3 * Δ T ≤ 1 / (Qcut T : ℝ) := by
    rw [le_div_iff₀ hQpos]
    have hQge1 : (1 : ℝ) ≤ Qcut T := by exact_mod_cast hQ1
    have := mul_le_mul_of_nonneg_left (show (Qcut T : ℝ) ≤ (Qcut T : ℝ) ^ 2 by nlinarith) hΔpos.le
    linarith
  refine ⟨?_, h4_majorSet_subset T hΔpos hQ1 hsep3, h4_measurableSet_majorSet T,
    (h4_continuous_integrand P T).integrableOn_Ioc⟩
  have hint_union : ∫ α in majorSet T, P.integrand T α =
      ∑ p ∈ h4_arcPairs T, ∫ β in (-Δ T)..(Δ T), P.integrand T ((p.2 : ℝ) / p.1 + β) := by
    rw [h4_majorSet_eq_biUnion, MeasureTheory.integral_biUnion_finset (s := fun p => majorArc T p.2 p.1)
      (h4_arcPairs T) (fun _ _ => measurableSet_Icc) (h4_majorArcs_pairwiseDisjoint T hQ1 hsep2)
      (fun _ _ => (h4_continuous_integrand P T).integrableOn_Icc)]
    refine sum_congr rfl fun p _ => ?_
    unfold majorArc; rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : (p.2 : ℝ) / p.1 - Δ T ≤ (p.2 : ℝ) / p.1 + Δ T)]
    have hsh := intervalIntegral.integral_comp_add_left (f := P.integrand T)
      (d := (p.2 : ℝ) / p.1) (a := -Δ T) (b := Δ T)
    rw [show (p.2 : ℝ) / p.1 + -Δ T = (p.2 : ℝ) / p.1 - Δ T by ring] at hsh
    exact hsh.symm
  let model : ℕ → ℕ → ℝ → ℂ := fun q a β =>
    e ((P.c : ℝ) * ((a : ℝ) / q + β)) *
      ((P.Gsum P.b₁ a q / (q : ℂ)) * P.Iint P.b₁ T β) *
      ((P.Gsum P.b₂ a q / (q : ℂ)) * P.Iint P.b₂ T β) *
      ((P.Gsum P.b₃ a q / (q : ℂ)) * P.Iint P.b₃ T β) *
      (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ) * P.Jint T β)
  have hmain_sum : (∑ q ∈ Icc 1 (Qcut T), P.cq q) * P.archMain T =
      ∑ p ∈ h4_arcPairs T, ∫ β in (-Δ T)..(Δ T), model p.1 p.2 β := by
    rw [h4_sum_arcPairs T (fun q a => ∫ β in (-Δ T)..(Δ T), model q a β), sum_mul]
    refine sum_congr rfl fun q hq => ?_
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hqne : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hφne : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq1).ne'
    unfold QuadParams.cq; rw [mul_assoc, sum_mul, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    unfold QuadParams.archMain; rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun β _ => ?_
    dsimp only [model]
    rw [show e ((P.c : ℝ) * ((a : ℝ) / q + β)) = e ((a : ℝ) * P.c / q) * e ((P.c : ℝ) * β) by
      rw [← h4_e_add]; congr 1; ring]
    exact h4_model_factor _ _ _ _ _ _ _ _ _ _ _ _ hqne hφne
  rw [hint_union, hmain_sum, ← sum_sub_distrib]
  have hUeq : (P.U T : ℝ) = (P.V : ℝ) * (T : ℝ) ^ 2 := by unfold QuadParams.U; push_cast; ring
  have hUge1 : 1 ≤ P.U T := by unfold QuadParams.U; have := h4_V_pos P; nlinarith
  have hlogU : Real.log (P.U T : ℝ) ≤ 3 * L T := by
    have hUle : (P.U T : ℝ) ≤ (2 * (T : ℝ)) ^ (3 : ℕ) := by
      rw [hUeq]
      have : (P.V : ℝ) ≤ T := by exact_mod_cast hTV
      nlinarith [sq_nonneg (T : ℝ)]
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < P.U T)) hUle
    rw [Real.log_pow] at h1; simpa [L] using h1
  set E_pt : ℝ := C_S * (T : ℝ) ^ 2 * (P.U T : ℝ) * (L T) ^ (41 : ℕ) +
      C_P * (T : ℝ) ^ 3 * (P.U T : ℝ) * (L T) ^ (-160 : ℝ)
  have hcont_Iint : ∀ b : ℤ, Continuous (fun β : ℝ => P.Iint b T β) := fun b => by
    unfold QuadParams.Iint
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun β x => e (β * P.f b x)) ?_ _ _
    have hcomp : Function.uncurry (fun β x => e (β * P.f b x)) =
        fun p : ℝ × ℝ => e (p.1 * P.f b p.2) := rfl
    rw [hcomp]
    exact h4_continuous_e.comp (by unfold QuadParams.f; fun_prop)
  have hcont_Jint : Continuous (fun β : ℝ => P.Jint T β) := by
    unfold QuadParams.Jint
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun β t => e (-β * t)) ?_ _ _
    have hcomp : Function.uncurry (fun β t => e (-β * t)) =
        fun p : ℝ × ℝ => e (-p.1 * p.2) := rfl
    rw [hcomp]
    exact h4_continuous_e.comp (by fun_prop)
  have hpt : ∀ p ∈ h4_arcPairs T,
      ‖(∫ β in (-Δ T)..(Δ T), P.integrand T ((p.2 : ℝ) / p.1 + β)) -
        (∫ β in (-Δ T)..(Δ T), model p.1 p.2 β)‖ ≤ E_pt * (2 * Δ T) := by
    intro p hp; rw [h4_arcPairs, mem_biUnion] at hp
    obtain ⟨q, hq, hp'⟩ := hp; obtain ⟨a, ha, rfl⟩ := mem_image.mp hp'
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hq_le : (q : ℝ) ≤ (L T) ^ (20 : ℕ) :=
      (by exact_mod_cast (mem_Icc.mp hq).2 : (q : ℝ) ≤ Qcut T).trans hQle
    have hc1 : Continuous (fun β : ℝ => P.integrand T ((a : ℝ) / q + β)) :=
      (h4_continuous_integrand P T).comp (continuous_const.add continuous_id)
    have hc2 : Continuous (fun β : ℝ => model q a β) := by
      dsimp only [model]
      exact ((((h4_continuous_e.comp (by fun_prop)).mul (continuous_const.mul (hcont_Iint P.b₁))).mul
        (continuous_const.mul (hcont_Iint P.b₂))).mul (continuous_const.mul (hcont_Iint P.b₃))).mul
        (continuous_const.mul hcont_Jint)
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    have hbound : ∀ β ∈ Set.uIoc (-Δ T) (Δ T), ‖P.integrand T ((a : ℝ) / q + β) - model q a β‖ ≤ E_pt := by
      intro β hβmem
      have hβ : |β| ≤ Δ T := by
        rw [Set.uIoc_of_le (by linarith : -Δ T ≤ Δ T)] at hβmem
        exact abs_le.mpr ⟨hβmem.1.le, hβmem.2⟩
      have hβT2 : |β| * (T : ℝ) ^ 2 ≤ (L T) ^ (20 : ℕ) := by
        calc |β| * (T : ℝ) ^ 2 ≤ Δ T * (T : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hβ (sq_nonneg _)
          _ = (L T) ^ (20 : ℕ) := by unfold Δ; field_simp [hTpos.ne']
      have hL20_ge1 : (1 : ℝ) ≤ (L T) ^ (20 : ℕ) := one_le_pow₀ hL1
      set α : ℝ := (a : ℝ) / q + β
      set s₁ := P.S P.b₁ T α; set s₂ := P.S P.b₂ T α; set s₃ := P.S P.b₃ T α; set s₄ := P.Psum T α
      set m₁ := (P.Gsum P.b₁ a q / (q : ℂ)) * P.Iint P.b₁ T β
      set m₂ := (P.Gsum P.b₂ a q / (q : ℂ)) * P.Iint P.b₂ T β
      set m₃ := (P.Gsum P.b₃ a q / (q : ℂ)) * P.Iint P.b₃ T β
      set m₄ := ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ) * P.Jint T β
      have hS_err : ∀ b : ℤ,
          ‖P.S b T α - (P.Gsum b a q / (q : ℂ)) * P.Iint b T β‖ ≤
            (1 + 4 * Real.pi * (5 * (P.A : ℝ) + |(b : ℝ)|)) * (L T) ^ (40 : ℕ) := fun b => by
        have h1 := h4_S_major_approx P b T a q β hT1 hq1
        have h2 : 1 + 4 * Real.pi * (5 * (P.A : ℝ) + |(b : ℝ)|) * |β| * (T : ℝ) ^ 2 ≤
            (1 + 4 * Real.pi * (5 * (P.A : ℝ) + |(b : ℝ)|)) * (L T) ^ (20 : ℕ) := by
          have := mul_le_mul_of_nonneg_left hβT2 (by positivity : 0 ≤ 4 * Real.pi * (5 * (P.A : ℝ) + |(b : ℝ)|))
          nlinarith
        have h40 : (L T) ^ (20 : ℕ) * (L T) ^ (20 : ℕ) = (L T) ^ (40 : ℕ) := by ring
        calc ‖P.S b T α - (P.Gsum b a q / (q : ℂ)) * P.Iint b T β‖
            ≤ (q : ℝ) * (1 + 4 * Real.pi * (5 * (P.A : ℝ) + |(b : ℝ)|) * |β| * (T : ℝ) ^ 2) := h1
          _ ≤ (L T) ^ (20 : ℕ) * ((1 + 4 * Real.pi * (5 * (P.A : ℝ) + |(b : ℝ)|)) * (L T) ^ (20 : ℕ)) :=
              mul_le_mul hq_le h2 (by positivity) (by positivity)
          _ = (1 + 4 * Real.pi * (5 * (P.A : ℝ) + |(b : ℝ)|)) * (L T) ^ (40 : ℕ) := by rw [← h40]; ring
      have hs4 : ‖s₄‖ ≤ 3 * (P.U T : ℝ) * L T := by
        calc ‖s₄‖ ≤ (P.U T : ℝ) * Real.log (P.U T : ℝ) := h4_norm_Psum_le P T α hUge1
          _ ≤ (P.U T : ℝ) * (3 * L T) := mul_le_mul_of_nonneg_left hlogU (by positivity)
          _ = 3 * (P.U T : ℝ) * L T := by ring
      have hfac : P.integrand T α - model q a β = e ((P.c : ℝ) * α) * (s₁ * s₂ * s₃ * s₄ - m₁ * m₂ * m₃ * m₄) := by
        unfold QuadParams.integrand; dsimp only [model, s₁, s₂, s₃, s₄, m₁, m₂, m₃, m₄]; ring
      rw [hfac, norm_mul, h4_norm_e, one_mul, h4_four_factor_diff]
      have hL41 : (L T) ^ (40 : ℕ) * L T = (L T) ^ (41 : ℕ) := by ring
      have ht1 : ‖(s₁ - m₁) * s₂ * s₃ * s₄‖ ≤ 3 * B₁ * (T : ℝ) ^ 2 * (P.U T : ℝ) * (L T) ^ (41 : ℕ) := by
        simp only [norm_mul]
        calc ‖s₁ - m₁‖ * ‖s₂‖ * ‖s₃‖ * ‖s₄‖
            ≤ (B₁ * (L T) ^ (40 : ℕ)) * T * T * (3 * (P.U T : ℝ) * L T) := by
              gcongr; exact hS_err P.b₁; exact h4_norm_S_le P P.b₂ T α; exact h4_norm_S_le P P.b₃ T α
          _ = 3 * B₁ * (T : ℝ) ^ 2 * (P.U T : ℝ) * (L T) ^ (41 : ℕ) := by rw [← hL41]; ring
      have ht2 : ‖m₁ * (s₂ - m₂) * s₃ * s₄‖ ≤ 3 * B₂ * (T : ℝ) ^ 2 * (P.U T : ℝ) * (L T) ^ (41 : ℕ) := by
        simp only [norm_mul]
        calc ‖m₁‖ * ‖s₂ - m₂‖ * ‖s₃‖ * ‖s₄‖
            ≤ T * (B₂ * (L T) ^ (40 : ℕ)) * T * (3 * (P.U T : ℝ) * L T) := by
              gcongr; exact h4_norm_Smodel_le P P.b₁ T a q β hq1; exact hS_err P.b₂; exact h4_norm_S_le P P.b₃ T α
          _ = 3 * B₂ * (T : ℝ) ^ 2 * (P.U T : ℝ) * (L T) ^ (41 : ℕ) := by rw [← hL41]; ring
      have ht3 : ‖m₁ * m₂ * (s₃ - m₃) * s₄‖ ≤ 3 * B₃ * (T : ℝ) ^ 2 * (P.U T : ℝ) * (L T) ^ (41 : ℕ) := by
        simp only [norm_mul]
        calc ‖m₁‖ * ‖m₂‖ * ‖s₃ - m₃‖ * ‖s₄‖
            ≤ T * T * (B₃ * (L T) ^ (40 : ℕ)) * (3 * (P.U T : ℝ) * L T) := by
              gcongr; exact h4_norm_Smodel_le P P.b₁ T a q β hq1; exact h4_norm_Smodel_le P P.b₂ T a q β hq1
              exact hS_err P.b₃
          _ = 3 * B₃ * (T : ℝ) ^ 2 * (P.U T : ℝ) * (L T) ^ (41 : ℕ) := by rw [← hL41]; ring
      have ht4 : ‖m₁ * m₂ * m₃ * (s₄ - m₄)‖ ≤ C_P * (T : ℝ) ^ 3 * (P.U T : ℝ) * (L T) ^ (-160 : ℝ) := by
        simp only [norm_mul]
        calc ‖m₁‖ * ‖m₂‖ * ‖m₃‖ * ‖s₄ - m₄‖
            ≤ T * T * T * (C_P * (P.U T : ℝ) * (L T) ^ (-160 : ℝ)) := by
              gcongr; exact h4_norm_Smodel_le P P.b₁ T a q β hq1; exact h4_norm_Smodel_le P P.b₂ T a q β hq1
              exact h4_norm_Smodel_le P P.b₃ T a q β hq1; exact hP_T q hq a ha β hβ
          _ = C_P * (T : ℝ) ^ 3 * (P.U T : ℝ) * (L T) ^ (-160 : ℝ) := by ring
      have htri := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3)) ht4)
      have hsum_eq : 3 * B₁ * (T : ℝ) ^ 2 * (P.U T : ℝ) * (L T) ^ (41 : ℕ) +
          3 * B₂ * (T : ℝ) ^ 2 * (P.U T : ℝ) * (L T) ^ (41 : ℕ) +
          3 * B₃ * (T : ℝ) ^ 2 * (P.U T : ℝ) * (L T) ^ (41 : ℕ) +
          C_P * (T : ℝ) ^ 3 * (P.U T : ℝ) * (L T) ^ (-160 : ℝ) = E_pt := by dsimp [E_pt, C_S]; ring
      linarith
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    have hlen : |Δ T - -Δ T| = 2 * Δ T := by
      rw [show Δ T - -Δ T = 2 * Δ T by ring, abs_of_pos (by positivity)]
    rw [hlen] at hint
    exact hint
  have hcard_le : ((h4_arcPairs T).card : ℝ) ≤ (L T) ^ (40 : ℕ) := by
    have h1 : ((h4_arcPairs T).card : ℝ) ≤ (Qcut T : ℝ) ^ 2 := by exact_mod_cast h4_card_arcPairs_le T
    have h40 : ((L T) ^ (20 : ℕ)) ^ 2 = (L T) ^ (40 : ℕ) := by ring
    nlinarith [hQle]
  have hS_part : (L T) ^ (40 : ℕ) * (2 * Δ T) * (C_S * (T : ℝ) ^ 2 * (P.U T : ℝ) * (L T) ^ (41 : ℕ)) ≤
      2 * (P.V : ℝ) * C_S * (T : ℝ) ^ 3 * (L T) ^ (-100 : ℝ) := by
    have hsimp : (L T) ^ (40 : ℕ) * (2 * Δ T) * (C_S * (T : ℝ) ^ 2 * (P.U T : ℝ) * (L T) ^ (41 : ℕ)) =
        2 * (P.V : ℝ) * C_S * (T : ℝ) ^ 2 * (L T) ^ (101 : ℝ) := by
      unfold Δ; rw [hUeq]
      have h101 : (L T) ^ (40 : ℕ) * (L T) ^ (20 : ℕ) * (L T) ^ (41 : ℕ) = (L T) ^ (101 : ℝ) := by
        rw [show (101 : ℝ) = ((101 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      field_simp [hTpos.ne']; rw [← h101]; ring
    rw [hsimp]
    have hcomp : (T : ℝ) ^ 2 * (L T) ^ (101 : ℝ) ≤ (T : ℝ) ^ 3 * (L T) ^ (-100 : ℝ) := by
      rw [Real.rpow_neg hLpos.le 100, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hLpos 100)]
      have h201 : (L T) ^ (101 : ℝ) * (L T) ^ (100 : ℝ) = (L T) ^ (201 : ℝ) := by
        rw [← Real.rpow_add hLpos]; norm_num
      rw [Real.rpow_one, one_mul] at hL201
      calc (T : ℝ) ^ 2 * (L T) ^ (101 : ℝ) * (L T) ^ (100 : ℝ)
          = (T : ℝ) ^ 2 * (L T) ^ (201 : ℝ) := by rw [mul_assoc, h201]
        _ ≤ (T : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_left hL201 (sq_nonneg _)
        _ = (T : ℝ) ^ 3 := by ring
    nlinarith [show 0 ≤ 2 * (P.V : ℝ) * C_S by positivity]
  have hP_part : (L T) ^ (40 : ℕ) * (2 * Δ T) * (C_P * (T : ℝ) ^ 3 * (P.U T : ℝ) * (L T) ^ (-160 : ℝ)) =
      2 * (P.V : ℝ) * C_P * (T : ℝ) ^ 3 * (L T) ^ (-100 : ℝ) := by
    unfold Δ; rw [hUeq]
    have hexp : (L T) ^ (40 : ℕ) * (L T) ^ (20 : ℕ) * (L T) ^ (-160 : ℝ) = (L T) ^ (-100 : ℝ) := by
      rw [← Real.rpow_natCast (L T) 40, ← Real.rpow_natCast (L T) 20,
        ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; norm_num
    field_simp [hTpos.ne']; rw [← hexp]; ring
  calc ‖∑ p ∈ h4_arcPairs T,
        ((∫ β in (-Δ T)..(Δ T), P.integrand T ((p.2 : ℝ) / p.1 + β)) -
          (∫ β in (-Δ T)..(Δ T), model p.1 p.2 β))‖
      ≤ ∑ p ∈ h4_arcPairs T,
          ‖(∫ β in (-Δ T)..(Δ T), P.integrand T ((p.2 : ℝ) / p.1 + β)) -
            (∫ β in (-Δ T)..(Δ T), model p.1 p.2 β)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ h4_arcPairs T, (E_pt * (2 * Δ T)) := sum_le_sum hpt
    _ = ((h4_arcPairs T).card : ℝ) * (E_pt * (2 * Δ T)) := by simp
    _ ≤ (L T) ^ (40 : ℕ) * (E_pt * (2 * Δ T)) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = (L T) ^ (40 : ℕ) * (2 * Δ T) * (C_S * (T : ℝ) ^ 2 * (P.U T : ℝ) * (L T) ^ (41 : ℕ)) +
        (L T) ^ (40 : ℕ) * (2 * Δ T) * (C_P * (T : ℝ) ^ 3 * (P.U T : ℝ) * (L T) ^ (-160 : ℝ)) := by
        dsimp [E_pt]; ring
    _ ≤ 2 * (P.V : ℝ) * C_S * (T : ℝ) ^ 3 * (L T) ^ (-100 : ℝ) +
        2 * (P.V : ℝ) * C_P * (T : ℝ) ^ 3 * (L T) ^ (-100 : ℝ) := by rw [hP_part]; exact add_le_add hS_part le_rfl
    _ = C_tot * (T : ℝ) ^ 3 * (L T) ^ (-100 : ℝ) := by dsimp [C_tot]; ring

-- Section 6: Final Assembly from All 4 Tracks

private lemma h4_tendsto_L_rpow_neg (k : ℝ) (hk : 0 < k) :
    Tendsto (fun T : ℕ => (L T) ^ (-k)) atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop hk).comp h4_tendsto_L

theorem assembly_from_tracks
    (h_geom : ∀ (w : Quaternion ℤ), 0 < w.re → 0 < w.imI → 0 < w.imJ → 0 < w.imK →
      ∃ P : HurwitzCore.QuadParams,
        (∃ x₁ x₂ x₃ : ℤ, 0 < P.FInt x₁ x₂ x₃ ∧ (P.FInt x₁ x₂ x₃).natAbs.Prime) →
        ∃ (p q : Quaternion ℚ) (m n : ℕ),
          ((∃ a b c d : ℤ, p = ⟨a, b, c, d⟩) ∨
            (∃ a b c d : ℤ, p = ⟨(a : ℚ) + 1/2, (b : ℚ) + 1/2, (c : ℚ) + 1/2, (d : ℚ) + 1/2⟩)) ∧
          ((∃ a b c d : ℤ, q = ⟨a, b, c, d⟩) ∨
            (∃ a b c d : ℤ, q = ⟨(a : ℚ) + 1/2, (b : ℚ) + 1/2, (c : ℚ) + 1/2, (d : ℚ) + 1/2⟩)) ∧
          p.normSq = (m : ℚ) ∧ q.normSq = (n : ℚ) ∧ m.Prime ∧ n.Prime ∧
          ((w.re : ℚ) = p.re + q.re) ∧ ((w.imI : ℚ) = p.imI + q.imI) ∧
          ((w.imJ : ℚ) = p.imJ + q.imJ) ∧ ((w.imK : ℚ) = p.imK + q.imK))
    (h_prime : ∀ (P : HurwitzCore.QuadParams),
      ∀ᶠ T : ℕ in Filter.atTop,
        0 < (P.Rcount T).re →
        ∃ x₁ x₂ x₃ : ℤ, 0 < P.FInt x₁ x₂ x₃ ∧ (P.FInt x₁ x₂ x₃).natAbs.Prime)
    (h_arch : ∀ (P : HurwitzCore.QuadParams),
      ∀ᶠ T : ℕ in Filter.atTop,
        (P.archMain T).im = 0 ∧ (1 / 5 : ℝ) * (T : ℝ) ^ 3 ≤ (P.archMain T).re)
    (h_minor : ∀ (P : HurwitzCore.QuadParams),
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in Filter.atTop,
        ‖∫ α in (Set.Ioc (-2 * HurwitzCore.Δ T) (1 - 2 * HurwitzCore.Δ T) \ HurwitzCore.majorSet T),
          P.integrand T α‖ ≤ C * (T : ℝ) ^ 3 * (HurwitzCore.L T) ^ (-7 : ℝ))
    (h_sing : ∀ (P : HurwitzCore.QuadParams),
      ∀ᶠ T : ℕ in Filter.atTop,
        (∑ q ∈ Finset.Icc 1 (HurwitzCore.Qcut T), P.cq q).im = 0 ∧
        (1 / 4 : ℝ) ≤ (∑ q ∈ Finset.Icc 1 (HurwitzCore.Qcut T), P.cq q).re) :
    (by
      classical
      exact ∀ w : Quaternion ℤ, 0 < w.re → 0 < w.imI → 0 < w.imJ → 0 < w.imK →
        ∃ (p q : Quaternion ℚ) (m n : ℕ),
          ((∃ a b c d : ℤ, p = ⟨a, b, c, d⟩) ∨
            (∃ a b c d : ℤ, p = ⟨(a : ℚ) + 1/2, (b : ℚ) + 1/2, (c : ℚ) + 1/2, (d : ℚ) + 1/2⟩)) ∧
          ((∃ a b c d : ℤ, q = ⟨a, b, c, d⟩) ∨
            (∃ a b c d : ℤ, q = ⟨(a : ℚ) + 1/2, (b : ℚ) + 1/2, (c : ℚ) + 1/2, (d : ℚ) + 1/2⟩)) ∧
          p.normSq = (m : ℚ) ∧ q.normSq = (n : ℚ) ∧ m.Prime ∧ n.Prime ∧
          ((w.re : ℚ) = p.re + q.re) ∧ ((w.imI : ℚ) = p.imI + q.imI) ∧
          ((w.imJ : ℚ) = p.imJ + q.imJ) ∧ ((w.imK : ℚ) = p.imK + q.imK)) := by
  classical
  intro w hre hi hj hk
  obtain ⟨P, hwitness⟩ := h_geom w hre hi hj hk
  apply hwitness
  obtain ⟨C₁, _, hmaj⟩ := major_arc_total_approx P
  obtain ⟨C₂, _, hmin⟩ := h_minor P
  have hs₁ : ∀ᶠ T : ℕ in atTop, C₁ * (L T) ^ (-100 : ℝ) < 1 / 40 := by
    have h1 := (h4_tendsto_L_rpow_neg 100 (by norm_num)).const_mul C₁
    rw [mul_zero] at h1; exact h1.eventually (gt_mem_nhds (by norm_num))
  have hs₂ : ∀ᶠ T : ℕ in atTop, C₂ * (L T) ^ (-7 : ℝ) < 1 / 40 := by
    have h1 := (h4_tendsto_L_rpow_neg 7 (by norm_num)).const_mul C₂
    rw [mul_zero] at h1; exact h1.eventually (gt_mem_nhds (by norm_num))
  have hex : ∀ᶠ T : ℕ in atTop,
      ∃ x₁ x₂ x₃ : ℤ, 0 < P.FInt x₁ x₂ x₃ ∧ (P.FInt x₁ x₂ x₃).natAbs.Prime := by
    filter_upwards [hmaj, hmin, h_arch P, h_sing P, h_prime P, hs₁, hs₂, eventually_ge_atTop 1]
      with T hmajT hminT harchT hsingT hprimeT hs₁T hs₂T hT1
    obtain ⟨hmaj_err, hsub, hmeas, hint_Ioc⟩ := hmajT
    apply hprimeT
    have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    set Iset : Set ℝ := Set.Ioc (-2 * Δ T) (1 - 2 * Δ T)
    have hRcount_eq : P.Rcount T =
        (∫ α in majorSet T, P.integrand T α) + (∫ α in Iset \ majorSet T, P.integrand T α) := by
      unfold QuadParams.Rcount
      rw [intervalIntegral.integral_of_le (by linarith : -2 * Δ T ≤ 1 - 2 * Δ T)]
      change ∫ α in Iset, P.integrand T α = _
      conv_lhs => rw [(Set.union_sdiff_cancel hsub).symm]
      exact MeasureTheory.setIntegral_union disjoint_sdiff_self_right (measurableSet_Ioc.diff hmeas)
        (hint_Ioc.mono_set hsub) (hint_Ioc.mono_set Set.sdiff_subset)
    set S_sing : ℂ := ∑ q ∈ Icc 1 (Qcut T), P.cq q
    set M_main : ℂ := S_sing * P.archMain T
    have herr : ‖P.Rcount T - M_main‖ ≤
        C₁ * (T : ℝ) ^ 3 * (L T) ^ (-100 : ℝ) + C₂ * (T : ℝ) ^ 3 * (L T) ^ (-7 : ℝ) := by
      rw [hRcount_eq, show (∫ α in majorSet T, P.integrand T α) +
        (∫ α in Iset \ majorSet T, P.integrand T α) - M_main =
        ((∫ α in majorSet T, P.integrand T α) - M_main) +
        (∫ α in Iset \ majorSet T, P.integrand T α) by ring]
      exact (norm_add_le _ _).trans (add_le_add hmaj_err hminT)
    have hre_diff : |(P.Rcount T).re - M_main.re| ≤ ‖P.Rcount T - M_main‖ := by
      rw [show (P.Rcount T).re - M_main.re = (P.Rcount T - M_main).re by simp]
      exact Complex.abs_re_le_norm _
    have hM_re : (1 / 20 : ℝ) * (T : ℝ) ^ 3 ≤ M_main.re := by
      rw [Complex.mul_re, hsingT.1, harchT.1, mul_zero, sub_zero]
      nlinarith [hsingT.2, harchT.2, show (0 : ℝ) ≤ (T : ℝ) ^ 3 by positivity]
    have htot_err : C₁ * (T : ℝ) ^ 3 * (L T) ^ (-100 : ℝ) + C₂ * (T : ℝ) ^ 3 * (L T) ^ (-7 : ℝ) <
        (1 / 20 : ℝ) * (T : ℝ) ^ 3 := by
      nlinarith [show (0 : ℝ) < (T : ℝ) ^ 3 by positivity]
    linarith [(abs_le.mp hre_diff).1]
  exact hex.exists.elim fun _ h => h

end HurwitzTrack4
