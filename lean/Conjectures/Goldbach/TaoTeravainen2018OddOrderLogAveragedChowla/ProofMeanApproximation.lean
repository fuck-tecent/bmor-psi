import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofDilationStructure
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRectangleTests
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofDilationComparison

section

namespace OddLogChowla

open Finset Filter
open scoped Topology ComplexConjugate

noncomputable section

/-- A real linear observation of a single circle rotation. -/
def circlePhase (z : Circle) (c : ℂ) (n : ℕ) : ℝ := (c*(z : ℂ)^n).re

theorem abs_circlePhase_le (z : Circle) (c : ℂ) (n : ℕ) : |circlePhase z c n| ≤ ‖c‖ := by
  apply (Complex.abs_re_le_norm _).trans_eq
  simp

theorem circlePhase_mean_zero {z : Circle} (hz : z ≠ 1) (c : ℂ) :
    Tendsto (fun L => integerMean L (circlePhase z c)) atTop (𝓝 0) := by
  have hz' : (z : ℂ) ≠ 1 := fun h => hz (Circle.coe_eq_one.mp h)
  have hgeom (L : ℕ) : ‖∑ n ∈ Icc 1 L, (z : ℂ)^n‖ ≤ 2/‖(z : ℂ)-1‖ := by
    have hI : Icc 1 L = Ico 1 (L+1) := by ext n; simp
    rw [hI, geom_sum_Ico hz' (by omega),norm_div]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    apply (norm_sub_le _ _).trans
    norm_num
  have hbound (L : ℕ) : |∑ n ∈ Icc 1 L, circlePhase z c n| ≤ ‖c‖ * (2/‖(z : ℂ)-1‖) := by
    have he : ∑ n ∈ Icc 1 L, circlePhase z c n = (c*∑ n ∈ Icc 1 L, (z : ℂ)^n).re := by
      rw [mul_sum, Complex.re_sum]
      rfl
    rw [he]
    exact (Complex.abs_re_le_norm _).trans ((norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (hgeom L) (norm_nonneg c)))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ (tendsto_const_div_atTop_nhds_zero_nat (‖c‖*(2/‖(z:ℂ)-1‖)))
  intro L
  change |(∑ n ∈ Icc 1 L, circlePhase z c n)/(L : ℝ)| ≤ _
  have hL : |(L : ℝ)| = L := abs_of_nonneg (Nat.cast_nonneg L)
  rw [abs_div,hL]
  exact div_le_div_of_nonneg_right (hbound L) (Nat.cast_nonneg L)

theorem exists_circlePhase_mean (z : Circle) (c : ℂ) :
    ∃ l : ℝ, Tendsto (fun L => integerMean L (circlePhase z c)) atTop (𝓝 l) := by
  by_cases hz : z = 1
  · subst z
    refine ⟨c.re, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with L hL
    rw [show circlePhase 1 c = fun _ => c.re by funext n; simp [circlePhase]]
    exact (integerMean_const hL c.re).symm
  · exact ⟨0,circlePhase_mean_zero hz c⟩

theorem circlePhase_dilate (z : Circle) (c : ℂ) (d n : ℕ) :
    circlePhase z c (d*n) = circlePhase (z^d) c n := by
  simp only [circlePhase, Circle.coe_pow, pow_mul]

theorem circlePhase_product (z w : Circle) (c b : ℂ) :
    (fun n => circlePhase z c n * circlePhase w b n) =
      (1/2 : ℝ) • (circlePhase (z*w) (c*b) + circlePhase (z*w⁻¹) (c*conj b)) := by
  funext n
  simp only [circlePhase, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Circle.coe_mul,
    Circle.coe_inv_eq_conj, mul_pow, ← map_pow]
  have h₁ : c*b*((z : ℂ)^n*(w : ℂ)^n) = (c*(z : ℂ)^n)*(b*(w : ℂ)^n) := by ring
  have h₂ : c*conj b*((z : ℂ)^n*conj ((w : ℂ)^n)) = (c*(z : ℂ)^n)*conj (b*(w : ℂ)^n) := by
    rw [map_mul]
    ring
  rw [h₁,h₂]
  generalize c*(z : ℂ)^n = u
  generalize b*(w : ℂ)^n = v
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem circlePhase_dilationOrthogonal {z : Circle} (hz : ¬ IsOfFinOrder z) (c : ℂ) :
    DilationOrthogonal (circlePhase z c) := by
  intro a b ha hb hab
  have hinj : Function.Injective (fun n : ℕ => z^n) := injective_pow_iff_not_isOfFinOrder.mpr hz
  have hp : z^a*z^b ≠ 1 := by
    intro h
    have h' : z^(a+b) = z^0 := by simpa only [pow_add,pow_zero] using h
    have := hinj h'
    omega
  have hm : z^a*(z^b)⁻¹ ≠ 1 := fun h => hab (hinj (mul_inv_eq_one.mp h))
  simp_rw [circlePhase_dilate, circlePhase_product, map_smul, map_add, smul_eq_mul]
  simpa using ((circlePhase_mean_zero hp (c*c)).add
    (circlePhase_mean_zero hm (c*conj c))).const_mul (1/2 : ℝ)

theorem circlePhase_integer_cancellation (z : Circle) (c : ℂ) :
    IntegerDilationCancellation (circlePhase z c) := by
  by_cases hz : IsOfFinOrder z
  · let M := orderOf z
    let P : ZMod M → ℝ := fun a => circlePhase z c a.val
    have he : circlePhase z c = fun n : ℕ => P n := by
      funext n
      change (c*(z : ℂ)^n).re = (c*(z : ℂ)^((n : ZMod M).val)).re
      rw [ZMod.val_natCast, ← Circle.coe_pow, ← Circle.coe_pow, pow_mod_orderOf]
    rw [he]
    exact periodic_integer_cancellation M hz.orderOf_pos P
  · exact (circlePhase_dilationOrthogonal hz c).integer_cancellation ‖c‖ (abs_circlePhase_le z c)

end

end OddLogChowla

end

section

namespace OddLogChowla

open Finset Filter
open scoped Topology

noncomputable section

theorem integerSquareMean_average_le {ι : Type*} (g : ι → ℕ → ℝ) (L : ℕ) (Q : Finset ι)
    (hQ : 0 < Q.card) : integerSquareMean (fun n => (∑ q ∈ Q, g q n)/(Q.card : ℝ)) L ≤
      (∑ q ∈ Q, integerSquareMean (g q) L)/(Q.card : ℝ) := by
  have hcard : (0 : ℝ) < Q.card := by exact_mod_cast hQ
  calc
    _ ≤ integerMean L ((Q.card : ℝ)⁻¹ • ∑ q ∈ Q, (fun n => (g q n)^2)) := by
      apply integerMean_mono
      intro n
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      rw [div_pow]
      calc
        _ ≤ ((Q.card : ℝ)*(∑ q ∈ Q, (g q n)^2))/(Q.card : ℝ)^2 :=
          div_le_div_of_nonneg_right (sq_sum_le_card_mul_sum_sq (s := Q) (f := fun q => g q n))
            (sq_nonneg _)
        _ = _ := by field_simp
    _ = _ := by
      rw [map_smul, map_sum, div_eq_inv_mul]
      rfl

theorem primeDilationMean_energy_le (e : ℕ → ℝ) (a L : ℕ) (Q : Finset Nat.Primes)
    (hQ : 0 < Q.card) :
    integerSquareMean (primeDilationMean e a Q) L ≤
      (∑ q ∈ Q, integerSquareMean (fun n => e ((a*q.val)*n)) L)/(Q.card : ℝ) := by
  exact integerSquareMean_average_le (fun q : Nat.Primes => fun n => e ((a*q.val)*n)) L Q hQ

/-- Individual eventual upper bounds for the finitely many dilations suffice
to control the discrepancy. The square means need not converge. -/
theorem dilationDifference_energy_of_eventual_le (e : ℕ → ℝ) (p : Nat.Primes) (Q : Finset Nat.Primes)
    (hQ : 0 < Q.card) {τ : ℝ} (hlim : ∀ᶠ L in atTop, ∀ q ∈ Q,
      integerSquareMean (fun n => e (q.val*n)) L +
        integerSquareMean (fun n => e ((p.val*q.val)*n)) L ≤ τ) :
    ∀ᶠ L in atTop, integerSquareMean (dilationDifference e p Q) L ≤ 2*τ := by
  filter_upwards [hlim] with L hL
  have hsum := sum_le_sum hL
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
  have hcard : (0 : ℝ) < Q.card := by exact_mod_cast hQ
  have htwo : integerSquareMean (primeDilationMean e 1 Q) L +
      integerSquareMean (primeDilationMean e p.val Q) L ≤ τ := by
    apply (add_le_add (primeDilationMean_energy_le e 1 L Q hQ)
      (primeDilationMean_energy_le e p.val L Q hQ)).trans
    rw [← add_div, div_le_iff₀ hcard]
    simpa only [Nat.one_mul, mul_comm τ] using hsum
  rw [dilationDifference_eq_sub]
  apply (integerSquareMean_sub_le _ _ L).trans
  linarith only [htwo]

/-- Control the discrepancy of the error on one fixed unweighted family by
its individual prime and semiprime limiting energies. -/
theorem eventually_dilationDifference_energy_le (e : ℕ → ℝ) (a : ℕ → ℝ)
    (ha : ∀ d : ℕ, 0 < d → Tendsto (integerSquareMean (fun n => e (d*n))) atTop (𝓝 (a d)))
    (p : Nat.Primes) (Q : Finset Nat.Primes) (hQ : 0 < Q.card) {τ : ℝ}
    (he : ∀ q ∈ Q, a q.val + a (p.val*q.val) < τ) :
    ∀ᶠ L in atTop, integerSquareMean (dilationDifference e p Q) L ≤ 2*τ := by
  apply dilationDifference_energy_of_eventual_le e p Q hQ
  exact (eventually_all_finset Q).mpr fun q hq =>
    (((ha q.val q.property.pos).add (ha _ (Nat.mul_pos p.property.pos q.property.pos))).eventually_le_const
      (he q hq))

end

end OddLogChowla

end

section

namespace OddLogChowla

open Finset

noncomputable section

/-- Multiples are counted on the positive interval, with the endpoint included. -/
theorem sum_multiples {d : ℕ} (hd : 0 < d) (M : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ (Icc 1 M).filter (d ∣ ·), f n = ∑ n ∈ Icc 1 (M/d), f (d*n) := by
  symm
  refine sum_nbij (fun n => d*n) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hn₁,
      (Nat.mul_le_mul_left d hn₂).trans (Nat.mul_div_le M d)⟩, dvd_mul_right d n⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  · intro m hm
    obtain ⟨hm, n, rfl⟩ := mem_filter.mp hm
    obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hm
    exact ⟨n, mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hn₁,
      (Nat.le_div_iff_mul_le hd).mpr (by simpa only [mul_comm] using hn₂)⟩, rfl⟩

def divisorMask (d n : ℕ) : ℝ := if d ∣ n then (d : ℝ) else 0

/-- An indexed family permits repeated dilations and signed coefficients. -/
def divisorWeight {ι : Type*} (S : Finset ι) (d : ι → ℕ) (w : ι → ℝ) : ℕ → ℝ :=
  ∑ i ∈ S, w i • divisorMask (d i)

def gcdMoment {ι : Type*} (S : Finset ι) (d : ι → ℕ) (w : ι → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, w i * w j * (Nat.gcd (d i) (d j) : ℝ)

private theorem mean_on_multiples {d : ℕ} (hd : 0 < d) (M : ℕ) (c : ℝ) :
    integerMean M (fun n => if d ∣ n then c else 0) = ((M/d : ℕ) : ℝ)*c/(M : ℝ) := by
  change (∑ n ∈ Icc 1 M, if d ∣ n then c else 0) / (M : ℝ) = _
  rw [← sum_filter, sum_multiples hd M (fun _ => c)]
  simp [Nat.card_Icc]

theorem mean_divisorMask {d M : ℕ} (hd : 0 < d) (hM : 0 < M) (hdM : d ∣ M) :
    integerMean M (divisorMask d) = 1 := by
  change integerMean M (fun n => if d ∣ n then (d : ℝ) else 0) = 1
  rw [mean_on_multiples hd, div_eq_iff (by exact_mod_cast hM.ne')]
  simpa only [one_mul, mul_one, mul_comm] using
    (show (d : ℝ) * ((M/d : ℕ) : ℝ) = M by exact_mod_cast Nat.mul_div_cancel' hdM)

theorem mean_divisorMask_mul {d e M : ℕ} (hd : 0 < d) (he : 0 < e) (hM : 0 < M)
    (hdM : d ∣ M) (heM : e ∣ M) :
    integerMean M (fun n => divisorMask d n * divisorMask e n) = Nat.gcd d e := by
  have hid : (fun n => divisorMask d n * divisorMask e n) =
      (fun n => if Nat.lcm d e ∣ n then (d : ℝ)*e else 0) := by
    funext n
    by_cases h : d ∣ n <;> by_cases h' : e ∣ n <;>
      simp [divisorMask, Nat.lcm_dvd_iff, h, h']
  have hcount : (Nat.lcm d e : ℝ) * ((M / Nat.lcm d e : ℕ) : ℝ) = M := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.lcm_dvd hdM heM)
  have hprod : (Nat.gcd d e : ℝ) * Nat.lcm d e = (d : ℝ)*e := by
    exact_mod_cast Nat.gcd_mul_lcm d e
  rw [hid, mean_on_multiples (Nat.lcm_pos hd he), div_eq_iff (by exact_mod_cast hM.ne'), ← hprod]
  linear_combination (Nat.gcd d e : ℝ) * hcount

theorem mean_divisorWeight {ι : Type*} (S : Finset ι) (d : ι → ℕ) (w : ι → ℝ)
    {M : ℕ} (hM : 0 < M) (hd : ∀ i ∈ S, 0 < d i) (hper : ∀ i ∈ S, d i ∣ M) :
    integerMean M (divisorWeight S d w) = ∑ i ∈ S, w i := by
  simp only [divisorWeight, map_sum, map_smul, smul_eq_mul]
  exact sum_congr rfl fun i hi => by rw [mean_divisorMask (hd i hi) hM (hper i hi), mul_one]

/-- On every common period the second moment of a mixture of divisor masks is
the gcd quadratic form of its coefficients. -/
theorem squareMean_divisorWeight {ι : Type*} (S : Finset ι) (d : ι → ℕ) (w : ι → ℝ)
    {M : ℕ} (hM : 0 < M) (hd : ∀ i ∈ S, 0 < d i) (hper : ∀ i ∈ S, d i ∣ M) :
    integerSquareMean (divisorWeight S d w) M = gcdMoment S d w := by
  have hexp : (fun n => (divisorWeight S d w n)^2) = ∑ i ∈ S, ∑ j ∈ S,
      (w i * w j) • (fun n => divisorMask (d i) n * divisorMask (d j) n) := by
    funext n
    simp only [divisorWeight, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sq, sum_mul, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  change integerMean M _ = _
  rw [hexp]
  simp only [map_sum, map_smul, smul_eq_mul, gcdMoment]
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
    rw [mean_divisorMask_mul (hd i hi) (hd j hj) hM (hper i hi) (hper j hj)]

end

end OddLogChowla

end

section

namespace OddLogChowla

open Finset

noncomputable section

private theorem gcd_primes {p q : Nat.Primes} (h : p ≠ q) : Nat.gcd p.val q.val = 1 :=
  ((Nat.coprime_primes p.property q.property).mpr (fun he => h (Subtype.ext he))).gcd_eq_one

/-- The entire excess over the squared mass comes from the diagonal. -/
theorem gcdMoment_primes (P : Finset Nat.Primes) (w : Nat.Primes → ℝ) :
    gcdMoment P Subtype.val w =
      (∑ p ∈ P, w p)^2 + ∑ p ∈ P, (w p)^2 * ((p : ℝ)-1) := by
  classical
  have entry (p q : Nat.Primes) :
      w p * w q * (Nat.gcd p.val q.val : ℝ) =
        w p * w q + if p = q then (w p)^2*((p : ℝ)-1) else 0 := by
    by_cases h : p = q
    · subst q
      simp only [Nat.gcd_self, ite_true]
      ring
    · simp [h, gcd_primes h]
  simp only [gcdMoment, entry, sum_add_distrib]
  rw [sq, sum_mul]
  simp [mul_sum]

def primeReciprocalMass (P : Finset Nat.Primes) : ℝ := ∑ p ∈ P, (p : ℝ)⁻¹

def reciprocalPrimeWeight (P : Finset Nat.Primes) (p : Nat.Primes) : ℝ :=
  (p : ℝ)⁻¹ / primeReciprocalMass P

theorem sum_reciprocalPrimeWeight {P : Finset Nat.Primes} (hP : 0 < primeReciprocalMass P) :
    ∑ p ∈ P, reciprocalPrimeWeight P p = 1 := by
  simp only [reciprocalPrimeWeight, ← sum_div]
  exact div_self hP.ne'

theorem gcdMoment_reciprocalPrimeWeight_le {P : Finset Nat.Primes} (hP : 0 < primeReciprocalMass P) :
    gcdMoment P Subtype.val (reciprocalPrimeWeight P) ≤ 1 + (primeReciprocalMass P)⁻¹ := by
  rw [gcdMoment_primes, sum_reciprocalPrimeWeight hP, one_pow]
  apply add_le_add_right
  calc
    _ ≤ ∑ p ∈ P, (p : ℝ)⁻¹ / (primeReciprocalMass P)^2 := by
      apply sum_le_sum
      intro p _
      have hp : (p : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
      calc
        (reciprocalPrimeWeight P p)^2 * ((p : ℝ)-1) ≤ (reciprocalPrimeWeight P p)^2 * p :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        _ = _ := by
          unfold reciprocalPrimeWeight
          field_simp
    _ = _ := by
      rw [← sum_div]
      change primeReciprocalMass P / (primeReciprocalMass P)^2 = _
      field_simp

private theorem gcd_prime_products {p q r s : Nat.Primes} (hps : p ≠ s) (hqr : q ≠ r) :
    Nat.gcd (p.val*q.val) (r.val*s.val) = Nat.gcd p.val r.val * Nat.gcd q.val s.val := by
  by_cases hp : p = r
  · subst r
    simp [Nat.gcd_mul_left]
  by_cases hq : q = s
  · subst s
    rw [Nat.gcd_self, Nat.mul_comm p.val q.val, Nat.mul_comm r.val q.val, Nat.gcd_mul_left,
      Nat.mul_comm]
  have cop (a b : Nat.Primes) (hab : a ≠ b) : a.val.Coprime b.val := gcd_primes hab
  have h := ((cop p r hp).mul_right (cop p s hps)).mul_left
    ((cop q r hqr).mul_right (cop q s hq))
  rw [h.gcd_eq_one, gcd_primes hp, gcd_primes hq, one_mul]

/-- For two disjoint prime supports the semiprime second moment factors exactly. -/
theorem gcdMoment_disjoint_prime_products (P Q : Finset Nat.Primes) (hdis : Disjoint P Q)
    (u v : Nat.Primes → ℝ) :
    gcdMoment (P ×ˢ Q) (fun x => x.1.val*x.2.val) (fun x => u x.1 * v x.2) =
      gcdMoment P Subtype.val u * gcdMoment Q Subtype.val v := by
  classical
  let A (p r : Nat.Primes) := u p * u r * (Nat.gcd p.val r.val : ℝ)
  let B (q s : Nat.Primes) := v q * v s * (Nat.gcd q.val s.val : ℝ)
  have factor (p q : Nat.Primes) (hp : p ∈ P) (hq : q ∈ Q) :
      (∑ x ∈ P ×ˢ Q, (u p*v q)*(u x.1*v x.2) *
        (Nat.gcd (p.val*q.val) (x.1.val*x.2.val) : ℝ)) =
          (∑ r ∈ P, A p r) * (∑ s ∈ Q, B q s) := by
    rw [sum_product, sum_mul]
    refine sum_congr rfl fun r hr => ?_
    rw [mul_sum]
    refine sum_congr rfl fun s hs => ?_
    have hps : p ≠ s := fun e => disjoint_left.mp hdis hp (e ▸ hs)
    have hqr : q ≠ r := fun e => disjoint_left.mp hdis hr (e ▸ hq)
    rw [gcd_prime_products hps hqr, Nat.cast_mul]
    dsimp [A,B]
    ring
  simp only [gcdMoment]
  rw [sum_product, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [mul_sum]
  exact sum_congr rfl fun q hq => factor p q hp hq

/-- Centering a probability mixture leaves precisely the diagonal prime variance. -/
theorem squareMean_centered_primeWeight (P : Finset Nat.Primes) (w : Nat.Primes → ℝ)
    (hw : ∑ p ∈ P, w p = 1) {M : ℕ} (hM : 0 < M) (hper : ∀ p ∈ P, p.val ∣ M) :
    integerSquareMean (fun n => divisorWeight P Subtype.val w n - 1) M =
      ∑ p ∈ P, (w p)^2 * ((p : ℝ)-1) := by
  let g := divisorWeight P Subtype.val w
  have hexp : (fun n => (g n-1)^2) =
      ((fun n => (g n)^2) - (2:ℝ) • g) + (fun _ => (1 : ℝ)) := by
    funext n
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change integerMean M (fun n => (g n-1)^2) = _
  rw [hexp, map_add, map_sub, map_smul, integerMean_const hM]
  change integerSquareMean g M - 2 * integerMean M g + 1 = _
  dsimp only [g]
  rw [squareMean_divisorWeight P Subtype.val w hM (fun p _ => p.property.pos) hper,
    mean_divisorWeight P Subtype.val w hM (fun p _ => p.property.pos) hper,
    gcdMoment_primes,hw]
  ring

theorem gcdMoment_reciprocal_prime_products_le (P Q : Finset Nat.Primes) (hdis : Disjoint P Q)
    (hP : 0 < primeReciprocalMass P) (hQ : 0 < primeReciprocalMass Q) :
    gcdMoment (P ×ˢ Q) (fun x => x.1.val*x.2.val)
      (fun x => reciprocalPrimeWeight P x.1 * reciprocalPrimeWeight Q x.2) ≤
        (1+(primeReciprocalMass P)⁻¹) * (1+(primeReciprocalMass Q)⁻¹) := by
  rw [gcdMoment_disjoint_prime_products P Q hdis]
  have hnon : 0 ≤ gcdMoment Q Subtype.val (reciprocalPrimeWeight Q) := by
    apply sum_nonneg
    intro q _
    apply sum_nonneg
    intro s _
    unfold reciprocalPrimeWeight
    positivity
  exact mul_le_mul (gcdMoment_reciprocalPrimeWeight_le hP) (gcdMoment_reciprocalPrimeWeight_le hQ)
    hnon (by positivity)

end

end OddLogChowla

end

section

namespace OddLogChowla

open Finset Filter

noncomputable section

variable {k : ℕ} {h : Fin (2*k+1) → ℕ} {F : ℕ → ℝ}

/-- One can avoid any previous finite family and still accumulate any specified
reciprocal mass of simultaneous sign-reversing primes. -/
theorem IsCorrelationLimit.exists_good_prime_mass (hF : IsCorrelationLimit h F)
    {M : ℕ} [NeZero M] (r : ZMod M) (hr : IsUnit r) (A : Finset ℕ)
    (avoid : Finset Nat.Primes) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset Nat.Primes, Disjoint P avoid ∧ K < primeReciprocalMass P ∧
      ∀ p ∈ P, ((p : ℕ) : ZMod M) = r ∧ ∀ a ∈ A, |F a + F ((p : ℕ)*a)| < ε := by
  classical
  let G := {p : Nat.Primes | ((p : ℕ) : ZMod M) = r ∧ ∀ a ∈ A, |F a + F ((p : ℕ)*a)| < ε}
  let T := G \ (avoid : Set Nat.Primes)
  let f := fun p : Nat.Primes => 1/(p : ℝ)
  have hn (S : Set Nat.Primes) : 0 ≤ S.indicator f :=
    fun _ => Set.indicator_apply_nonneg (fun _ => by dsimp [f]; positivity)
  have hd : ¬ Summable (T.indicator f) := by
    intro ht
    have hf : Summable ((avoid : Set Nat.Primes).indicator f) :=
      summable_of_hasFiniteSupport (avoid.finite_toSet.subset (Set.support_indicator_subset ..))
    apply hF.not_summable_good_prime_reciprocals r hr A hε
    apply (ht.add hf).of_nonneg_of_le (hn G)
    intro p
    by_cases hg : p ∈ G <;> by_cases ha : p ∈ avoid <;>
      simp [T, Set.indicator, hg, ha, f]
  obtain ⟨S,hS⟩ : ∃ S : Finset Nat.Primes, K < ∑ p ∈ S, T.indicator f p := by
    by_contra! hb
    exact hd (summable_of_sum_le (hn T) hb)
  let P := S.filter (· ∈ T)
  have ht (p : Nat.Primes) (hp : p ∈ P) : p ∈ G ∧ p ∉ avoid := (mem_filter.mp hp).2
  refine ⟨P,disjoint_left.mpr (fun p hp => (ht p hp).2),?_,fun p hp => (ht p hp).1⟩
  simpa only [P, primeReciprocalMass, sum_filter, Set.indicator, f, one_div] using hS

/-- The inner family is good simultaneously for 1 and for every outer prime.
The two choices of lower bound on reciprocal mass are independent. -/
theorem IsCorrelationLimit.exists_prime_semiprime_masses (hF : IsCorrelationLimit h F)
    (M : ℕ) [NeZero M] (K₁ K₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P Q : Finset Nat.Primes, Disjoint P Q ∧ K₁ < primeReciprocalMass P ∧
      K₂ < primeReciprocalMass Q ∧ (∀ p ∈ P, ((p : ℕ) : ZMod M) = 1) ∧
      ∀ p ∈ P, ∀ q ∈ Q,
        |F (q : ℕ) + F 1| < ε ∧ |F ((p : ℕ)*(q : ℕ)) - F 1| < 2*ε := by
  classical
  obtain ⟨P,_,hP,hp⟩ := hF.exists_good_prime_mass (1 : ZMod M) isUnit_one {1} ∅ K₁ hε
  obtain ⟨Q,hdis,hQ,hq⟩ := hF.exists_good_prime_mass (1 : ZMod M) isUnit_one
    (insert 1 (P.image Subtype.val)) P K₂ hε
  refine ⟨P,Q,hdis.symm,hP,hQ,fun p h => (hp p h).1,?_⟩
  intro p hp' q hq'
  have hbase : |F 1 + F (p : ℕ)| < ε := by simpa using (hp p hp').2 1 (by simp)
  have hq₁ := (hq q hq').2 1 (mem_insert_self ..)
  have hq₂ := (hq q hq').2 (p : ℕ) (mem_insert_of_mem (mem_image_of_mem _ hp'))
  refine ⟨by simpa only [mul_one, add_comm] using hq₁,?_⟩
  calc
    |F ((p : ℕ)*(q : ℕ)) - F 1| = |(F (p : ℕ)+F ((q : ℕ)*(p : ℕ))) - (F 1+F (p : ℕ))| := by
      rw [Nat.mul_comm (p : ℕ)]
      congr 1
      ring
    _ ≤ _ := abs_sub _ _
    _ < 2*ε := by linarith only [hq₂,hbase]

end

end OddLogChowla

end

section

namespace OddLogChowla

open Finset

noncomputable section

theorem reciprocalPrimeWeight_nonneg {P : Finset Nat.Primes} (hP : 0 < primeReciprocalMass P)
    (p : Nat.Primes) : 0 ≤ reciprocalPrimeWeight P p := by
  unfold reciprocalPrimeWeight
  positivity

theorem exists_mem_of_weighted_mean_lt {ι : Type*} (S : Finset ι) (w c : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (h1 : ∑ i ∈ S, w i = 1) {t : ℝ}
    (h : ∑ i ∈ S, w i * c i < t) : ∃ i ∈ S, c i < t := by
  by_contra! hf
  have hl : t ≤ ∑ i ∈ S, w i * c i := calc
    t = ∑ i ∈ S, w i * t := by rw [← sum_mul, h1, one_mul]
    _ ≤ _ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hf i hi) (hw i hi)
  exact (not_lt_of_ge hl) h

/-- If the reciprocal-weighted cost is below half the threshold, at least J
distinct primes have cost below it, provided the total reciprocal mass is at
least 2J. This converts a weighted estimate into the uniform subset the sieve
comparison actually accepts. -/
theorem exists_uniform_prime_subset {Q : Finset Nat.Primes} {J : ℕ}
    (hQ : 0 < primeReciprocalMass Q) (hJ : 2*(J : ℝ) ≤ primeReciprocalMass Q)
    (c : Nat.Primes → ℝ) (hc : ∀ q ∈ Q, 0 ≤ c q) {τ : ℝ} (hτ : 0 < τ)
    (hcost : ∑ q ∈ Q, reciprocalPrimeWeight Q q * c q < τ/2) :
    ∃ T ⊆ Q, T.card = J ∧ ∀ q ∈ T, c q < τ := by
  classical
  let H := primeReciprocalMass Q
  let w := reciprocalPrimeWeight Q
  let G := Q.filter (fun q => c q < τ)
  have hsmall (q : Nat.Primes) : w q ≤ 1/H := by
    apply div_le_div_of_nonneg_right _ hQ.le
    change (q : ℝ)⁻¹ ≤ 1
    rw [← one_div, div_le_iff₀ (show (0 : ℝ) < q by exact_mod_cast q.property.pos), one_mul]
    exact_mod_cast q.property.one_lt.le
  have entry (q : Nat.Primes) (hq : q ∈ Q) :
      w q*τ ≤ w q*c q + if c q < τ then τ/H else 0 := by
    have hwq := reciprocalPrimeWeight_nonneg hQ q
    by_cases hgood : c q < τ
    · simp only [hgood, ite_true]
      have hm := mul_le_mul_of_nonneg_right (hsmall q) hτ.le
      have hpos : 0 ≤ w q*c q := mul_nonneg hwq (hc q hq)
      have hu : w q*τ ≤ τ/H := by simpa only [one_div, div_eq_mul_inv, mul_one, one_mul, mul_comm] using hm
      linarith only [hpos,hu]
    · simp only [hgood, ite_false, add_zero]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt hgood) hwq
  have sum_entry := sum_le_sum entry
  rw [← sum_mul, sum_reciprocalPrimeWeight hQ, one_mul, sum_add_distrib] at sum_entry
  have hcnt : (∑ q ∈ Q, if c q < τ then τ/H else 0) = (G.card : ℝ)*(τ/H) := by
    rw [← sum_filter]
    simp [G]
  rw [hcnt] at sum_entry
  have hcard : J ≤ G.card := by
    by_contra! hless
    have hcard' : (G.card : ℝ) ≤ J := by exact_mod_cast hless.le
    have hc2 : (G.card : ℝ)*(τ/H) ≤ τ/2 := by
      calc
        _ ≤ (J : ℝ)*(τ/H) := mul_le_mul_of_nonneg_right hcard' (div_nonneg hτ.le hQ.le)
        _ ≤ τ/2 := by
          rw [← mul_div_assoc, div_le_iff₀ hQ]
          nlinarith only [mul_le_mul_of_nonneg_right hJ hτ.le]
    change (∑ q ∈ Q, w q*c q) < τ/2 at hcost
    linarith only [hcost,sum_entry,hc2]
  obtain ⟨T,hT,hsize⟩ := G.exists_subset_card_eq hcard
  exact ⟨T,hT.trans (filter_subset _ _),hsize,fun q hq => (mem_filter.mp (hT hq)).2⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open Finset Filter
open scoped Topology

noncomputable section

/-- The scaling factor includes the incomplete last block for every cutoff. -/
theorem mean_divisorMask_cutoff {d : ℕ} (hd : 0 < d) (M : ℕ) (f : ℕ → ℝ) :
    integerMean M (fun n => divisorMask d n * f n) =
      ((d : ℝ)*((M/d : ℕ) : ℝ)/(M : ℝ)) * integerMean (M/d) (fun n => f (d*n)) := by
  have entry (n : ℕ) : divisorMask d n * f n = if d ∣ n then (d : ℝ)*f n else 0 := by
    by_cases h : d ∣ n <;> simp [divisorMask,h]
  change (∑ n ∈ Icc 1 M, divisorMask d n * f n)/(M : ℝ) =
    _ * ((∑ n ∈ Icc 1 (M/d), f (d*n))/((M/d : ℕ) : ℝ))
  simp_rw [entry]
  rw [← sum_filter, sum_multiples hd M (fun n => (d : ℝ)*f n), ← mul_sum]
  by_cases h : M/d = 0
  · simp [h]
  have ht : ((M/d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h
  field_simp

private theorem common_period_energy {ι : Type*} (S : Finset ι) (d : ι → ℕ) (w : ι → ℝ)
    (e : ℕ → ℝ) {M : ℕ} (hM : 0 < M) (hd : ∀ i ∈ S, 0 < d i)
    (hper : ∀ i ∈ S, d i ∣ M) :
    integerMean M (fun n => (e n)^2 * divisorWeight S d w n) =
      ∑ i ∈ S, w i * integerSquareMean (fun n => e (d i*n)) (M/d i) := by
  have hexp : (fun n => (e n)^2 * divisorWeight S d w n) =
      ∑ i ∈ S, w i • (fun n => divisorMask (d i) n * (e n)^2) := by
    funext n
    simp only [divisorWeight, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [hexp]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine sum_congr rfl fun i hi => ?_
  have hmul : (d i : ℝ)*((M/d i : ℕ) : ℝ) = M := by exact_mod_cast Nat.mul_div_cancel' (hper i hi)
  rw [mean_divisorMask_cutoff (hd i hi), hmul, div_self (by exact_mod_cast hM.ne'), one_mul]
  rfl

theorem integerMean_mul_sq_le (M : ℕ) (u v : ℕ → ℝ) :
    (integerMean M (fun n => u n*v n))^2 ≤ integerSquareMean u M * integerSquareMean v M := by
  change ((∑ n ∈ Icc 1 M, u n*v n)/(M : ℝ))^2 ≤
    ((∑ n ∈ Icc 1 M, (u n)^2)/(M : ℝ))*((∑ n ∈ Icc 1 M, (v n)^2)/(M : ℝ))
  rw [div_pow, div_mul_div_comm, ← sq (M : ℝ)]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ u v) (sq_nonneg _)

/-- A finite family uses one ambient cutoff M. Its i-th dilation is averaged up
to M / dᵢ. This avoids exchanging limsups at different scales. -/
theorem common_period_dilation_bound {ι : Type*} (S : Finset ι) (d : ι → ℕ) (w : ι → ℝ)
    (e : ℕ → ℝ) {B : ℝ} (hB : ∀ n, |e n| ≤ B) {M : ℕ} (hM : 0 < M)
    (hd : ∀ i ∈ S, 0 < d i) (hper : ∀ i ∈ S, d i ∣ M) :
    (∑ i ∈ S, w i * integerSquareMean (fun n => e (d i*n)) (M/d i))^2 ≤
      (B^2 * integerSquareMean e M) * gcdMoment S d w := by
  have fourth : integerSquareMean (fun n => (e n)^2) M ≤ B^2 * integerSquareMean e M := by
    calc
      _ ≤ integerMean M ((B^2) • (fun n => (e n)^2)) := by
        apply integerMean_mono
        intro n
        have h := pow_le_pow_left₀ (abs_nonneg _) (hB n) 2
        rw [sq_abs] at h
        change ((e n)^2)^2 ≤ B^2*(e n)^2
        simpa only [sq ((e n)^2)] using mul_le_mul_of_nonneg_right h (sq_nonneg (e n))
      _ = _ := by rw [map_smul]; rfl
  have hnon : 0 ≤ integerSquareMean (divisorWeight S d w) M :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have h := (integerMean_mul_sq_le M (fun n => (e n)^2) (divisorWeight S d w)).trans
    (mul_le_mul_of_nonneg_right fourth hnon)
  rwa [common_period_energy S d w e hM hd hper, squareMean_divisorWeight S d w hM hd hper] at h

/-- When the individual dilated energies have ordinary Cesàro limits, the
weighted bound uses only the energy of e and the finite gcd quadratic form. -/
theorem weighted_dilation_limits_bound {ι : Type*} (S : Finset ι) (d : ι → ℕ) (w a : ι → ℝ)
    (hd : ∀ i ∈ S, 0 < d i) (e : ℕ → ℝ) {B η : ℝ} (hB : ∀ n, |e n| ≤ B)
    (he : ∀ᶠ M in atTop, integerSquareMean e M ≤ η)
    (ha : ∀ i ∈ S, Tendsto (integerSquareMean (fun n => e (d i*n))) atTop (𝓝 (a i))) :
    (∑ i ∈ S, w i * a i)^2 ≤ (B^2 * η) * gcdMoment S d w := by
  let A := ∏ i ∈ S, d i
  have hA : 0 < A := prod_pos hd
  let t (n : ℕ) := A*(n+1)
  have ht : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp [t]; nlinarith only [hA]) tendsto_id
  have hm (n : ℕ) : 0 < t n := Nat.mul_pos hA (Nat.succ_pos _)
  have hdv (n : ℕ) (i : ι) (hi : i ∈ S) : d i ∣ t n :=
    (dvd_prod_of_mem d hi).trans (Nat.dvd_mul_right A (n+1))
  have hnn : 0 ≤ gcdMoment S d w := by
    rw [← squareMean_divisorWeight S d w (hm 0) hd (hdv 0)]
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hsum := tendsto_finsetSum S (fun i hi => ((ha i hi).comp
    ((Nat.tendsto_div_const_atTop (hd i hi).ne').comp ht)).const_mul (w i))
  apply le_of_tendsto (hsum.pow 2)
  filter_upwards [ht.eventually he] with n hn
  exact (common_period_dilation_bound S d w e hB (hm n) hd (hdv n)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (sq_nonneg _)) hnn)

end

end OddLogChowla

end

section

namespace OddLogChowla

open Finset Filter
open scoped Topology

noncomputable section

/-- Structured approximants may have a small ordinary square-mean error.
Each individual dilation of that error must have a genuine square-mean limit. -/
def HasMeanDilationApproximation (F : ℕ → ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ (g : ℕ → ℝ) (B η : ℝ) (a : ℕ → ℝ),
    IntegerDilationCancellation g ∧ (∀ n, |F n-g n| ≤ B) ∧
    (∀ᶠ L in atTop, integerSquareMean (F-g) L ≤ η) ∧ B^2*η ≤ ρ ∧
    ∀ d : ℕ, 0 < d → Tendsto (integerSquareMean (fun n => (F-g) (d*n))) atTop (𝓝 (a d))

private theorem weighted_energy_small {ι : Type*} (S : Finset ι) (d : ι → ℕ) (w : ι → ℝ)
    (hd : ∀ i ∈ S, 0 < d i) (hgcd : gcdMoment S d w ≤ 4)
    (e a : ℕ → ℝ) {B η τ : ℝ} (hB : ∀ n, |e n| ≤ B)
    (hη : ∀ᶠ L in atTop, integerSquareMean e L ≤ η)
    (ha : ∀ n : ℕ, 0 < n → Tendsto (integerSquareMean (fun t => e (n*t))) atTop (𝓝 (a n)))
    (hτ : 0 < τ) (hsmall : B^2*η ≤ τ^2/256) :
    (∑ i ∈ S, w i * a (d i)) ≤ τ/8 := by
  have hη₀ : 0 ≤ η := by
    obtain ⟨L,hL⟩ := hη.exists
    exact (integerSquareMean_nonneg _ _).trans hL
  have hsq := (weighted_dilation_limits_bound S d w (fun i => a (d i)) hd e hB hη
    (fun i hi => ha _ (hd i hi))).trans
    (mul_le_mul_of_nonneg_left hgcd (mul_nonneg (sq_nonneg B) hη₀))
  by_contra! hgt
  have hn := mul_pos (sub_pos.mpr hgt)
    (show 0 < (∑ i ∈ S, w i*a (d i)) + τ/8 by linarith only [hgt,hτ])
  nlinarith only [hsq,hsmall,hn]

private theorem prime_moment_bound {P : Finset Nat.Primes} (hP : 1 ≤ primeReciprocalMass P) :
    1+(primeReciprocalMass P)⁻¹ ≤ 2 := by
  have hh : 0 < primeReciprocalMass P := lt_of_lt_of_le zero_lt_one hP
  have hi : (primeReciprocalMass P)⁻¹ ≤ 1 := by
    rw [← one_div, div_le_iff₀ hh, one_mul]
    exact hP
  linarith

/-- A Markov bound for the reciprocal inner weights supplies an unweighted
subset of any required size. Only the selected outer prime is used in the
sieve comparison. -/
theorem IsCorrelationLimit.signed_witness_of_mean_approximation {k : ℕ} {h : Fin (2*k+1) → ℕ}
    {F : ℕ → ℝ} (hF : IsCorrelationLimit h F) (happrox : HasMeanDilationApproximation F) :
    HasSignedDilationWitness F := by
  classical
  intro ε hε δ hδ
  let τ := δ/8
  have hτ : 0 < τ := div_pos hδ (by norm_num)
  obtain ⟨g,B,η,a,hg,hB,hη,hsmall,ha⟩ := happrox (τ^2/256) (by positivity)
  let e := F-g
  obtain ⟨M,hM,J₀,hg'⟩ := hg (δ/4) (by positivity)
  let : NeZero M := ⟨hM.ne'⟩
  let J := max 1 J₀
  have hJ : 1 ≤ J := le_max_left ..
  obtain ⟨P,Q,hdis,hP,hQ,hmod,hsign⟩ := hF.exists_prime_semiprime_masses M 1 (2*(J : ℝ)) hε
  have hP₀ : 0 < primeReciprocalMass P := zero_lt_one.trans hP
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hQ₁ : 1 ≤ primeReciprocalMass Q := by linarith only [hQ,hJ']
  have hQ₀ : 0 < primeReciprocalMass Q := zero_lt_one.trans_le hQ₁
  let u := reciprocalPrimeWeight P
  let v := reciprocalPrimeWeight Q
  have hpbound := prime_moment_bound hP.le
  have hqbound := prime_moment_bound hQ₁
  have hinner : (∑ q ∈ Q, v q * a q.val) ≤ τ/8 := by
    apply weighted_energy_small Q Subtype.val v (fun q _ => q.property.pos) _ e a hB hη ha hτ hsmall
    exact (gcdMoment_reciprocalPrimeWeight_le hQ₀).trans (by linarith only [hqbound])
  have hproduct : (∑ p ∈ P, u p * ∑ q ∈ Q, v q * a (p.val*q.val)) ≤ τ/8 := by
    have hm := (gcdMoment_reciprocal_prime_products_le P Q hdis hP₀ hQ₀).trans
      (mul_le_mul hpbound hqbound (by positivity) (by norm_num))
    have hs := weighted_energy_small (P ×ˢ Q) (fun z => z.1.val*z.2.val)
      (fun z => u z.1*v z.2) (fun z _ => Nat.mul_pos z.1.property.pos z.2.property.pos)
      (hm.trans_eq (by norm_num)) e a hB hη ha hτ hsmall
    simpa only [sum_product, mul_sum, mul_assoc] using hs
  let cost (p q : Nat.Primes) := a q.val + a (p.val*q.val)
  have hcost : (∑ p ∈ P, u p * ∑ q ∈ Q, v q * cost p q) < τ/2 := by
    have hu : ∑ p ∈ P, u p = 1 := sum_reciprocalPrimeWeight hP₀
    simp only [cost, mul_add, sum_add_distrib, ← sum_mul, hu, one_mul]
    linarith only [hinner,hproduct,hτ]
  obtain ⟨p,hp,hc⟩ := exists_mem_of_weighted_mean_lt P u (fun p => ∑ q ∈ Q, v q * cost p q)
    (fun p _ => reciprocalPrimeWeight_nonneg hP₀ p) (sum_reciprocalPrimeWeight hP₀) hcost
  have hnn (d : ℕ) (hd : 0 < d) : 0 ≤ a d :=
    ge_of_tendsto (ha d hd) (Eventually.of_forall (integerSquareMean_nonneg _))
  obtain ⟨T,hT,hcard,hgood⟩ := exists_uniform_prime_subset hQ₀ hQ.le (cost p)
    (fun q _ => add_nonneg (hnn q.val q.property.pos) (hnn _ (Nat.mul_pos p.property.pos q.property.pos))) hτ hc
  have hT₀ : 0 < T.card := by omega
  refine ⟨p,T,hT₀,fun q hq => hsign p hp q (hT hq),?_⟩
  have href : F = e+g := by dsimp [e]; abel
  filter_upwards [hg' p (hmod p hp) T (hcard ▸ le_max_right 1 J₀),
    eventually_dilationDifference_energy_le e a ha p T hT₀ hgood] with L hgL heL
  rw [href, dilationDifference_add]
  apply (integerSquareMean_add_le _ _ L).trans
  dsimp [τ] at heL
  linarith only [hgL,heL]

theorem estimate_of_mean_dilation_approximation {k : ℕ} (h : Fin (2*k+1) → ℕ)
    (hfit : ∀ F, IsCorrelationLimit h F → HasMeanDilationApproximation F) {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      |∑ n ∈ Icc 1 ⌊x⌋₊, (∏ j, (-1 : ℝ)^(n+h j).primeFactorsList.length)/(n : ℝ)| ≤
        ε * Real.log x :=
  estimate_of_signed_dilation h (fun F hF => hF.signed_witness_of_mean_approximation (hfit F hF)) hε

end

end OddLogChowla

end
