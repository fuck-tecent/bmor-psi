import Conjectures.Cuts.Refute20a9f61063251284452456cd.TiltPoly

noncomputable section
open Finset ArithmeticFunction
open scoped ComplexConjugate
namespace Shift20.TiltData

def pairWeight (h : ℝ) (v : ℕ × ℕ) : ℂ :=
  phase h v.2 * conj (phase h v.1) / (v.1.lcm v.2 : ℂ)

set_option maxHeartbeats 800000 in
private theorem pairWeight_mul (h : ℝ) {a x b y : ℕ}
    (ha : a ≠ 0) (hx : x ≠ 0) (hb : b ≠ 0) (hy : y ≠ 0)
    (hc : (a.lcm b).Coprime (x.lcm y)) :
    pairWeight h (a*x,b*y) = pairWeight h (a,b) * pairWeight h (x,y) := by
  have hle : (a*x).lcm (b*y) = a.lcm b * x.lcm y := by
    apply Nat.dvd_antisymm
    · exact Nat.lcm_dvd
        (Nat.mul_dvd_mul (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _))
        (Nat.mul_dvd_mul (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _))
    · apply hc.mul_dvd_of_dvd_of_dvd
      · exact Nat.lcm_dvd ((dvd_mul_right a x).trans (Nat.dvd_lcm_left _ _))
          ((dvd_mul_right b y).trans (Nat.dvd_lcm_right _ _))
      · exact Nat.lcm_dvd ((dvd_mul_left x a).trans (Nat.dvd_lcm_left _ _))
          ((dvd_mul_left y b).trans (Nat.dvd_lcm_right _ _))
  simp only [pairWeight, hle, Nat.cast_mul, phase_mul h ha hx, phase_mul h hb hy, map_mul]
  rw [div_mul_div_comm]
  exact congrArg (fun t : ℂ => t / _) (by ring)

private theorem divs_bij {p A : ℕ} (pp : p.Prime) (hA : A ≠ 0)
    (hc : p.Coprime A) (f : ℕ → ℂ) :
    ∑ d ∈ (p*A).divisors, f d =
      ∑ v ∈ p.divisors ×ˢ A.divisors, f (v.1*v.2) := by
  symm
  apply sum_bij (fun v _ => v.1*v.2)
  · rintro ⟨d,e⟩ hv
    obtain ⟨hd,he⟩ := mem_product.mp hv
    exact Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors he),
        mul_ne_zero pp.ne_zero hA⟩
  · rintro ⟨d,e⟩ hv ⟨f,g⟩ hw hfg
    obtain ⟨hd,he⟩ := mem_product.mp hv
    obtain ⟨hf,hg⟩ := mem_product.mp hw
    rcases (Nat.dvd_of_mem_divisors hd) with ⟨x,hx⟩
    rcases (Nat.dvd_of_mem_divisors hf) with ⟨y,hy⟩
    have hxC : x.Coprime e := hc.of_dvd ⟨d, by rw [hx,mul_comm]⟩ (Nat.dvd_of_mem_divisors he)
    have hyC : y.Coprime g := hc.of_dvd ⟨f, by rw [hy,mul_comm]⟩ (Nat.dvd_of_mem_divisors hg)
    have hdg : Nat.gcd p (d*e) = d := by
      rw [hx,Nat.gcd_mul_left, hxC.gcd_eq_one,
        mul_one]
    have hfg' : Nat.gcd p (f*g) = f := by
      rw [hy,Nat.gcd_mul_left, hyC.gcd_eq_one,
        mul_one]
    change d*e=f*g at hfg
    have hdf : d=f := hdg.symm.trans (hfg ▸ hfg')
    subst f
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hd) hfg)
  · intro n hn
    obtain ⟨hn,hq⟩ := Nat.mem_divisors.mp hn
    have hpA := hc.gcd_mul n
    have h : n.gcd p * n.gcd A = n := by
      rw [← hpA, Nat.gcd_eq_left hn]
    exact ⟨(n.gcd p,n.gcd A),mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,pp.ne_zero⟩,
       Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hA⟩⟩,h⟩
  · intros
    rfl

private theorem pair_local (h : ℝ) {p : ℕ} (pp : p.Prime) :
    ∑ d ∈ p.divisors, ∑ e ∈ p.divisors, pairWeight h (d,e) =
      (1 + (1 + 2 * Real.cos (h * Real.log p)) / (p:ℝ) : ℝ) := by
  simp_rw [pp.sum_divisors, pairWeight, phase_one, map_one, Nat.lcm_one_left,
    Nat.lcm_one_right, Nat.lcm_self, Nat.cast_one, div_one, one_mul, mul_one]
  have hp₀ : (p:ℂ) ≠ 0 := by exact_mod_cast pp.ne_zero
  have hpconj : phase h p * conj (phase h p) = 1 := by
    rw [Complex.mul_conj', phase_norm]
    simp
  have hh : phase h p + conj (phase h p) = (2 * Real.cos (h * Real.log p) : ℝ) := by
    unfold phase
    rw [show -Complex.I * (h:ℂ) * (Real.log p:ℂ) =
      ((-(h * Real.log p) : ℝ):ℂ)*Complex.I by push_cast; ring]
    rw [Complex.add_conj,Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rw [hpconj]
  simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_natCast]
  rw [← hh]
  field_simp [hp₀]
  ring

theorem euler_diag (P : ℕ) (h : ℝ) :
    ∑ d ∈ (bank P).divisors, ∑ e ∈ (bank P).divisors, pairWeight h (d,e) =
      (tiltFactor P h : ℂ) := by
  unfold bank tiltFactor
  change (∑ d ∈ (∏ p ∈ Dir.primes P,p).divisors,
    ∑ e ∈ (∏ p ∈ Dir.primes P,p).divisors, pairWeight h (d,e)) =
      (((∏ p ∈ Dir.primes P, (1 + (1 + 2 * Real.cos (h * Real.log p)) / (p:ℝ))) : ℝ) : ℂ)
  generalize he : Dir.primes P = V
  have hp : ∀ p ∈ V, p.Prime := fun p H => (Dir.mem_primes.mp (he ▸ H)).1
  clear he
  induction V using Finset.induction_on with
  | empty => simp [pairWeight]
  | @insert p V hmem ih =>
    have pp := hp p (mem_insert_self _ _)
    have hpV := fun q hq => hp q (mem_insert_of_mem hq)
    let A := ∏ q ∈ V, q
    have hA : 0 < A := Finset.prod_pos fun q hq => (hpV q hq).pos
    have hc : p.Coprime A := Nat.Coprime.prod_right fun q hq =>
      (pp.coprime_iff_not_dvd).mpr fun hd =>
        hmem ((Nat.prime_dvd_prime_iff_eq pp (hpV q hq)).mp hd ▸ hq)
    rw [prod_insert hmem, prod_insert hmem, Complex.ofReal_mul]
    change (∑ d ∈ (p*A).divisors, ∑ e ∈ (p*A).divisors, pairWeight h (d,e)) = _
    rw [divs_bij pp hA.ne' hc]
    simp_rw [divs_bij pp hA.ne' hc, sum_product]
    have hh : ∀ d ∈ p.divisors, ∀ x ∈ A.divisors, ∀ e ∈ p.divisors, ∀ y ∈ A.divisors,
        pairWeight h (d*x,e*y) = pairWeight h (d,e) * pairWeight h (x,y) := by
      intro d hd x hx e he y hy
      have hc' : (d.lcm e).Coprime (x.lcm y) := hc.of_dvd
        (Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors he))
        (Nat.lcm_dvd (Nat.dvd_of_mem_divisors hx) (Nat.dvd_of_mem_divisors hy))
      exact pairWeight_mul h (Nat.pos_of_mem_divisors hd).ne' (Nat.pos_of_mem_divisors hx).ne'
        (Nat.pos_of_mem_divisors he).ne' (Nat.pos_of_mem_divisors hy).ne' hc'
    calc
      _ = ∑ d ∈ p.divisors, ∑ x ∈ A.divisors, ∑ e ∈ p.divisors, ∑ y ∈ A.divisors,
          pairWeight h (d,e) * pairWeight h (x,y) := by
        refine sum_congr rfl fun d hd => sum_congr rfl fun x hx =>
          sum_congr rfl fun e he => sum_congr rfl fun y hy => hh d hd x hx e he y hy
      _ = (∑ d ∈ p.divisors, ∑ e ∈ p.divisors, pairWeight h (d,e)) *
          (∑ x ∈ A.divisors, ∑ y ∈ A.divisors, pairWeight h (x,y)) := by
        conv_rhs => rw [sum_mul]
        refine sum_congr rfl fun d _ => ?_
        rw [sum_comm, sum_mul]
        refine sum_congr rfl fun e _ => ?_
        simp only [mul_sum]
      _ = _ := by rw [pair_local h pp, ih hpV]

private def harmonicR (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, 1/(n:ℝ)

private theorem harmonicR_eq (N : ℕ) : harmonicR N = (harmonic N : ℝ) := by
  simp [harmonicR, harmonic_eq_sum_Icc, one_div]

set_option maxHeartbeats 1300000 in
private theorem diag_pair (P K : ℕ) {d e : ℕ} (hd : d ∈ (bank P).divisors)
    (he : e ∈ (bank P).divisors) (h : ℝ) :
    (∑ n ∈ Icc 1 (bank P * K),
      if (d ∣ n ∧ 1 ≤ n/d ∧ n/d ≤ K) ∧ (e ∣ n ∧ 1 ≤ n/e ∧ n/e ≤ K)
      then phase h (n/d) * conj (phase h (n/e)) / (n : ℂ) else 0) =
    pairWeight h (d,e) *
      (harmonicR (K/(max (d.lcm e / d) (d.lcm e / e))) : ℂ) := by
  let M := d.lcm e
  let A := M/d
  let B := M/e
  let R := K/max A B
  have dp := Nat.pos_of_mem_divisors hd
  have ep := Nat.pos_of_mem_divisors he
  have hp : 0 < M := Nat.lcm_pos dp ep
  have hA : d*A=M := Nat.mul_div_cancel' (Nat.dvd_lcm_left d e)
  have hB : e*B=M := Nat.mul_div_cancel' (Nat.dvd_lcm_right d e)
  have hAp : 0 < A := Nat.div_pos (Nat.le_of_dvd hp (Nat.dvd_lcm_left _ _)) dp
  have hBp : 0 < B := Nat.div_pos (Nat.le_of_dvd hp (Nat.dvd_lcm_right _ _)) ep
  have key : ∀ (m : ℕ), (M*m)/d=A*m ∧ (M*m)/e=B*m := fun m => by
    constructor
    · rw [← hA, mul_assoc, Nat.mul_div_cancel_left _ dp]
    · rw [← hB, mul_assoc, Nat.mul_div_cancel_left _ ep]
  have key₂ : ∀ (m : ℕ), m ≤ R ↔ A*m ≤ K ∧ B*m ≤ K := fun m => by
    rw [Nat.le_div_iff_mul_le (by positivity : 0 < max A B), mul_comm m,
      max_mul, max_le_iff]
  rw [← sum_filter]
  change _ = pairWeight h (d,e) * (harmonicR R : ℂ)
  rw [harmonicR, Complex.ofReal_sum, mul_sum]
  symm
  apply sum_bij (fun m _ => M*m)
  · intro m hm
    obtain ⟨hm₁,hm₂⟩ := mem_Icc.mp hm
    obtain ⟨ha,hb⟩ := (key₂ m).mp hm₂
    obtain ⟨hd',he'⟩ := key m
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp hm₁,?_⟩,
      ⟨?_,by rw [hd']; exact Nat.mul_pos hAp hm₁,by simpa [hd'] using ha⟩,
      ⟨?_,by rw [he']; exact Nat.mul_pos hBp hm₁,by simpa [he'] using hb⟩⟩
    · rw [← hA,mul_assoc]
      exact Nat.mul_le_mul (Nat.le_of_dvd (bank_pos P) (Nat.dvd_of_mem_divisors hd)) ha
    · exact (Nat.dvd_lcm_left _ _).trans (dvd_mul_right _ _)
    · exact (Nat.dvd_lcm_right _ _).trans (dvd_mul_right _ _)
  · intro m _ n _ hh
    exact Nat.eq_of_mul_eq_mul_left hp hh
  · intro n hn
    obtain ⟨hn,⟨hdvd,hdlo,hdhi⟩,⟨hevd,helo,hehi⟩⟩ := mem_filter.mp hn
    obtain ⟨m,hm⟩ := Nat.lcm_dvd hdvd hevd
    change n = M*m at hm
    subst n
    have hmp : 0 < m := by
      by_contra! hz
      have : m=0 := by omega
      simpa [this] using (mem_Icc.mp hn).1
    exact ⟨m,mem_Icc.mpr ⟨hmp,(key₂ m).mpr
      ⟨(key m).1 ▸ hdhi,(key m).2 ▸ hehi⟩⟩,rfl⟩
  · intro m hm
    have hm' : m ≠ 0 := by have := (mem_Icc.mp hm).1; omega
    rw [(key m).1,(key m).2, phase_mul h hAp.ne' hm', phase_mul h hBp.ne' hm', map_mul]
    simp only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_one]
    have h₁ : phase h m * conj (phase h m) = 1 := by rw [Complex.mul_conj', phase_norm]; simp
    have h₂ : phase h A * conj (phase h B) = phase h e * conj (phase h d) := by
      have h₃ : phase h d * phase h A = phase h e * phase h B := by
        rw [← phase_mul h dp.ne' hAp.ne', ← phase_mul h ep.ne' hBp.ne',hA,hB]
      calc
        _ = (phase h d * phase h A) * conj (phase h B) * conj (phase h d) := by
          have h₄ : phase h d * conj (phase h d) = 1 := by
            rw [Complex.mul_conj',phase_norm]; simp
          linear_combination -(phase h A * conj (phase h B)) * h₄
        _ = _ := by
          rw [h₃]
          have h₄ : phase h B * conj (phase h B) = 1 := by
            rw [Complex.mul_conj',phase_norm]; simp
          linear_combination (phase h e * conj (phase h d)) * h₄
    unfold pairWeight
    simp only [Nat.cast_mul]
    change phase h e * conj (phase h d) / (M:ℂ) * (1/(m:ℂ)) = _
    rw [div_mul_div_comm, ← h₂]
    apply congrArg (fun t : ℂ => t / ((M:ℂ)*(m:ℂ)))
    linear_combination -(phase h A * conj (phase h B)) * h₁

private theorem normSq_sum_eq {s : Finset ℕ} (f : ℕ → ℂ) :
    ((‖∑ d ∈ s, f d‖^2 : ℝ):ℂ) =
      ∑ d ∈ s, ∑ e ∈ s, f d * conj (f e) := by
  push_cast
  rw [← Complex.mul_conj', map_sum, sum_mul_sum]

theorem diag_sum (P K : ℕ) (h : ℝ) :
    ((∑ n ∈ Icc 1 (bank P*K), ‖coeff P K h n‖^2 / (n:ℝ) : ℝ):ℂ) =
      ∑ d ∈ (bank P).divisors, ∑ e ∈ (bank P).divisors,
        pairWeight h (d,e) *
          (harmonicR (K/(max (d.lcm e / d) (d.lcm e / e))) : ℂ) := by
  simp only [Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_natCast]
  simp_rw [coeff, normSq_sum_eq, sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [← diag_pair P K hd he h]
  refine sum_congr rfl fun n hn => ?_
  split_ifs <;> simp_all

theorem diag_error (P : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, bank P ≤ K → ∀ h : ℝ,
      |(∑ n ∈ Icc 1 (bank P*K), ‖coeff P K h n‖^2 / (n:ℝ)) -
          Real.log K * tiltFactor P h| ≤ C := by
  refine ⟨((bank P : ℝ)^2)*(1+Real.log (bank P)),by
    have hB : (1:ℝ) ≤ bank P := by exact_mod_cast bank_pos P
    positivity,?_⟩
  intro K hK h
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, diag_sum, Complex.ofReal_mul, ← euler_diag]
  simp_rw [mul_sum, ← sum_sub_distrib, mul_comm ((Real.log _ : ℝ) : ℂ), ← mul_sub]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ (bank P).divisors, ∑ e ∈ (bank P).divisors, (1+Real.log (bank P)) := by
      apply sum_le_sum
      intro d hd
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro e he
      rw [norm_mul]
      have hp : 0 < d.lcm e :=
        Nat.lcm_pos (Nat.pos_of_mem_divisors hd) (Nat.pos_of_mem_divisors he)
      let m := max (d.lcm e/d) (d.lcm e/e)
      have hm : 0 < m := by
        exact lt_of_lt_of_le
          (Nat.div_pos (Nat.le_of_dvd hp (Nat.dvd_lcm_left _ _)) (Nat.pos_of_mem_divisors hd))
          (le_max_left _ _)
      have hmQ : m ≤ bank P :=
        (max_le (Nat.div_le_self _ _) (Nat.div_le_self _ _)).trans
          (Nat.le_of_dvd (bank_pos P)
            (Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors he)))
      have hpw : ‖pairWeight h (d,e)‖ ≤ 1 := by
        unfold pairWeight
        rw [norm_div,norm_mul,Complex.norm_conj,phase_norm,phase_norm,one_mul]
        exact div_le_one_of_le₀ (by simp; exact_mod_cast hp) (norm_nonneg _)
      have hlogm : Real.log m ≤ Real.log (bank P) :=
        Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmQ)
      have hlogQ : 0 ≤ Real.log (bank P) :=
        Real.log_nonneg (by exact_mod_cast bank_pos P)
      have hh₁ : Real.log K - Real.log m ≤ harmonicR (K/m) := by
        have hK₀ : (K:ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le (bank_pos P) hK).ne'
        rw [harmonicR_eq, ← Real.log_div hK₀ (by exact_mod_cast hm.ne')]
        have hf : ⌊(K:ℝ)/(m:ℝ)⌋₊ = K/m := by
          rw [Nat.floor_div_natCast, Nat.floor_natCast]
        simpa only [hf] using log_le_harmonic_floor ((K:ℝ)/(m:ℝ)) (by positivity)
      have hh₂ : harmonicR (K/m) ≤ 1+Real.log K := by
        rw [harmonicR_eq]
        refine (harmonic_le_one_add_log _).trans (add_le_add_right ?_ 1)
        exact Real.log_le_log (by exact_mod_cast Nat.div_pos (hmQ.trans hK) hm)
          (by exact_mod_cast Nat.div_le_self K m)
      rw [← Complex.ofReal_sub, Complex.norm_real]
      exact (mul_le_of_le_one_left (abs_nonneg _) hpw).trans
        (abs_le.mpr ⟨by linarith, by linarith⟩)
    _ = (((bank P).divisors.card:ℝ)^2)*(1+Real.log (bank P)) := by
      simp; ring
    _ ≤ _ := by
      have hcard : ((bank P).divisors.card:ℝ) ≤ bank P := by
        exact_mod_cast Nat.card_divisors_le_self _
      have hlog : 0 ≤ Real.log (bank P) := Real.log_nonneg (by exact_mod_cast bank_pos P)
      gcongr

end Shift20.TiltData
