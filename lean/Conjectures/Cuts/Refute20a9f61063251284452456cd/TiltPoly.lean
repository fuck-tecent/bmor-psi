import Conjectures.Cuts.Refute20a9f61063251284452456cd.GoodDefs
import Conjectures.Cuts.Refute20a9f61063251284452456cd.TiltDefs

noncomputable section
open Finset ArithmeticFunction
namespace Shift20.TiltData

def phase (h : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (-Complex.I * (h:ℂ) * (Real.log n:ℂ))

theorem phase_mul (h : ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    phase h (a*b) = phase h a * phase h b := by
  unfold phase
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast ha) (by exact_mod_cast hb),
    Complex.ofReal_add, mul_add, Complex.exp_add]

@[simp] theorem phase_one (h : ℝ) : phase h 1 = 1 := by simp [phase]

@[simp] theorem phase_norm (h : ℝ) (n : ℕ) : ‖phase h n‖ = 1 := by
  unfold phase
  rw [Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, mul_zero, neg_zero, sub_zero, zero_mul, Real.exp_zero]

def bank (P : ℕ) : ℕ := ∏ p ∈ Dir.primes P, p

theorem bank_pos (P : ℕ) : 0 < bank P :=
  Finset.prod_pos fun _ hp => (Dir.mem_primes.mp hp).1.pos

def tiltPoly (P : ℕ) (y : ℝ) : ℂ :=
  poly (bank P) (fun n => if n ∣ bank P then 1 else 0) y

def tiltWeight (P : ℕ) (y : ℝ) : ℝ := ‖tiltPoly P y‖ ^ 2

def coeff (P K : ℕ) (h : ℝ) (n : ℕ) : ℂ :=
  ∑ d ∈ (bank P).divisors, if d ∣ n ∧ 1 ≤ n/d ∧ n/d ≤ K then phase h (n/d) else 0

theorem coeff_bound (P K : ℕ) (h : ℝ) (n : ℕ) :
    ‖coeff P K h n‖ ≤ (bank P : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ (bank P).divisors, (1:ℝ) := sum_le_sum fun d _ => by
      split_ifs <;> simp
    _ = ((bank P).divisors.card:ℝ) := by simp
    _ ≤ (bank P:ℝ) := by exact_mod_cast Nat.card_divisors_le_self _

private theorem cpow_shift (h y : ℝ) {n : ℕ} (hn : 0 < n) :
    (n:ℂ)^(-1/2-Complex.I*((y+h:ℝ):ℂ)) =
      phase h n * (n:ℂ)^(-1/2-Complex.I*(y:ℂ)) := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hlog : Complex.log (n:ℂ) = (Real.log n:ℂ) := by
    simp
  rw [phase, Complex.cpow_def_of_ne_zero hn', Complex.cpow_def_of_ne_zero hn', hlog,
      ← Complex.exp_add, Complex.ofReal_add]
  congr 1
  ring

private theorem cpow_mul (y : ℝ) (a b : ℕ) :
    ((a*b:ℕ):ℂ)^(-1/2-Complex.I*(y:ℂ)) =
      (a:ℂ)^(-1/2-Complex.I*(y:ℂ))*(b:ℂ)^(-1/2-Complex.I*(y:ℂ)) := by
  simpa using Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)
    (-1/2-Complex.I*(y:ℂ))

theorem poly_product (P K : ℕ) (y h : ℝ) :
    tiltPoly P y * Shift18.F K ((y+h:ℝ):ℂ) =
      poly (bank P * K) (coeff P K h) y := by
  classical
  let Q := bank P
  let a : ℕ → ℂ := fun n => (n:ℂ)^(-1/2-Complex.I*(y:ℂ))
  have hd : (Icc 1 Q).filter (fun d => d ∣ Q) = Q.divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    have hQ := bank_pos P
    constructor
    · exact fun h => ⟨h.2,hQ.ne'⟩
    · intro h
      have hp := Nat.pos_of_dvd_of_pos h.1 hQ
      exact ⟨⟨hp,Nat.le_of_dvd hQ h.1⟩,h.1⟩
  unfold tiltPoly Shift18.F poly
  change (∑ d ∈ Icc 1 Q, (if d ∣ Q then (1:ℂ) else 0)*a d) * _ =
      (∑ n ∈ Icc 1 (Q*K), coeff P K h n * a n)
  simp_rw [ite_mul, one_mul, zero_mul, ← sum_filter, hd]
  have he : ∀ n ∈ Icc 1 K, (n:ℂ)^(-1/2-Complex.I*((y+h:ℝ):ℂ)) = phase h n*a n :=
    fun n hn => cpow_shift h y (mem_Icc.mp hn).1
  rw [sum_congr rfl he, sum_mul_sum, ← sum_product']
  calc
    _ = ∑ v ∈ Q.divisors ×ˢ Icc 1 K, phase h v.2 * a (v.1*v.2) := by
      refine sum_congr rfl fun v _ => ?_
      rw [show a (v.1*v.2) = a v.1*a v.2 from cpow_mul y _ _]
      ring
    _ = _ := by
      let S := (Q.divisors ×ˢ Icc 1 (Q*K)).filter
        (fun v => v.1 ∣ v.2 ∧ 1 ≤ v.2/v.1 ∧ v.2/v.1 ≤ K)
      have hh : (∑ v ∈ S, phase h (v.2/v.1) * a v.2) =
          ∑ n ∈ Icc 1 (Q*K), coeff P K h n * a n := by
        unfold S coeff
        rw [sum_filter, sum_product, sum_comm]
        refine sum_congr rfl fun n _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun d _ => ?_
        split_ifs <;> simp
      rw [← hh]
      apply sum_bij (fun v _ => (v.1, v.1*v.2))
      · rintro ⟨d,m⟩ hv
        obtain ⟨hd,hk⟩ := mem_product.mp hv
        have hdp := Nat.pos_of_mem_divisors hd
        have hdl := Nat.le_of_dvd (bank_pos P) (Nat.dvd_of_mem_divisors hd)
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hd,mem_Icc.mpr
          ⟨Nat.mul_pos hdp (mem_Icc.mp hk).1,
            Nat.mul_le_mul hdl (mem_Icc.mp hk).2⟩⟩,
          by simpa [Nat.mul_div_cancel_left m hdp] using And.intro (dvd_mul_right d m) (mem_Icc.mp hk)⟩
      · rintro ⟨d,m⟩ hm ⟨e,n⟩ hn he
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, he⟩ := he
        exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left
          (Nat.pos_of_mem_divisors (mem_product.mp hm).1) he)
      · rintro ⟨d,n⟩ hn
        obtain ⟨hm,hdn⟩ := mem_filter.mp hn
        refine ⟨(d,n/d),mem_product.mpr ⟨(mem_product.mp hm).1,mem_Icc.mpr hdn.2⟩,?_⟩
        simp [Nat.mul_div_cancel' hdn.1]
      · rintro ⟨d,m⟩ hv
        have hdp := Nat.pos_of_mem_divisors (mem_product.mp hv).1
        simp [Nat.mul_div_cancel_left m hdp]

end Shift20.TiltData
