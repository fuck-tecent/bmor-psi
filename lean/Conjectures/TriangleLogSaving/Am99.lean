import Mathlib
import Conjectures.Goldbach.EstermannAlmostAllPolylog
 
/- Fixed-layer correlations via finite rational spectra.

The prime convolution is first approximated in quadratic mean. Its major
arcs have a Ramanujan expansion; replacing the local kernel by its full
Fourier coefficient costs a small norm, uniformly in the growing cutoff.
The minor arcs are controlled by the uniform minor-arc estimate and Bessel.
Only then do we center, smooth and evaluate a fixed finite spectrum. -/

section
noncomputable section
namespace AM99
open Finset Filter
open scoped Classical

def z (n : ℕ) := ArithmeticFunction.vonMangoldt n - (1 : ℝ)

def S (n : ℕ) := ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 (n-a), z a * z b

def A (n h : ℕ) := (∑ j ∈ range h, S (n-j)) / (h : ℝ)

def L (n h : ℕ) := A n h - A n (2*h)

def e (u : ℝ) := Complex.exp (Complex.I*u)

def B (h : ℕ) (x : ℝ) := ((∑ j ∈ range h, e (-2*Real.pi*j*x))^2)/(2*(h:ℂ))

def D (h k q : ℕ) : ℝ := if 2 ≤ q ∧ Squarefree q then
    (∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      (B h ((a:ℝ)/q)*star (B k ((a:ℝ)/q))).re)/(q.totient:ℝ)^4 else 0

def phase (x : ℝ) := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

def ram (q n : ℕ) : ℂ := ∑ a ∈ (range q).filter (fun a => a.Coprime q),
  phase ((n : ℝ) * a / q)

def cf (q n : ℕ) : ℝ := if Squarefree q then (ram q n).re / (q.totient : ℝ)^2 else 0

def model (Q n : ℕ) : ℝ := ∑ q ∈ Icc 2 Q, cf q n

def sm (f : ℕ → ℝ) (h n : ℕ) : ℝ :=
  (∑ i ∈ range h, ∑ j ∈ range h, f (n-i-j)) / (2*(h:ℝ))

def pw (k : ℕ) := if k.Prime then Real.log (k : ℝ) else 0

def conv (n : ℕ) := ∑ a ∈ range (n+1), pw a * pw (n-a)

def cent (n : ℕ) := ∑ a ∈ Ico 1 n, z a * z (n-a)

end AM99
end
end

section
noncomputable section
namespace AM99
open Finset Filter Topology
open scoped Classical ComplexConjugate
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux


private theorem ram_data (q : ℕ) : 0 < q →
    (∀ n, conj (GoldbachMajorArc.ram q n) = GoldbachMajorArc.ram q n) ∧
    (GoldbachMajorArc.ram q 1)^2 = if Squarefree q then 1 else 0 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [GoldbachMajorArc.ram_one]
  | prime_pow p k hp hk =>
    intro _
    constructor
    · intro n
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [GoldbachMajorArc.ram_primePower p j n hp]
      split_ifs <;> simp
    · match k with
      | 0 => omega
      | 1 =>
        simp [GoldbachMajorArc.ram_prime hp, hp.not_dvd_one, hp.prime.squarefree]
      | j+2 =>
        have hns : ¬ Squarefree (p^(j+2)) := fun h =>
          hp.prime.not_isUnit (h p (by rw [← pow_two]; exact pow_dvd_pow p (by omega)))
        have hn (d : ℕ) : ¬ p^(d+1) ∣ 1 := fun h =>
          hp.not_dvd_one (dvd_trans (dvd_pow_self p (by omega : d+1 ≠ 0)) h)
        rw [GoldbachMajorArc.ram_primePower p (j+1) 1 hp, ite_eq_right (hn (j+1)),
          ite_eq_right (hn j), ite_eq_right hns]
        norm_num
  | coprime a b ha hb h ih jh =>
    intro _
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    obtain ⟨h₃,h₄⟩ := jh (by omega)
    constructor
    · intro n
      rw [GoldbachMajorArc.ram_mul (by omega) (by omega) h, map_mul, h₁, h₃]
    · rw [GoldbachMajorArc.ram_mul (by omega) (by omega) h, mul_pow, h₂, h₄]
      simp only [Nat.squarefree_mul h]
      split_ifs <;> simp_all

theorem ram_real (q n : ℕ) (hq : 0 < q) : ((ram q n).re : ℂ) = ram q n :=
  Complex.conj_eq_iff_re.mp ((ram_data q hq).1 n)

theorem cf_eq (q n : ℕ) (hq : 0 < q) :
    (cf q n : ℂ) = GoldbachMajorArc.coefficient q n := by
  obtain ⟨h₁,h₂⟩ := ram_data q hq
  unfold cf GoldbachMajorArc.coefficient
  rw [div_pow, h₂, h₁]
  by_cases hs : Squarefree q
  · rw [ite_eq_left hs, ite_eq_left hs, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
      ram_real q n hq]
    change _ = _ * ram q n
    ring
  · simp [hs]

theorem cf_one (n : ℕ) : cf 1 n = 1 := by
  apply Complex.ofReal_injective
  rw [cf_eq _ _ (by decide), GoldbachMajorArc.coefficient_one, Complex.ofReal_one]

end AM99
end
end

section
noncomputable section
namespace AM99
open Finset Filter Topology
open scoped Classical ComplexConjugate
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux


open GoldbachBlockGeometry
open GoldbachMajorArc (primeSum unitMean Polylog.totalArcError)

def signal (N n : ℕ) (t : ℝ) := primeSum N t ^ 2 * phase (-(n:ℝ) * t)

def major (Q N n : ℕ) := majorContribution Q N (signal N n)

def minor (Q N n : ℕ) :=
  ∫ t in (0:ℝ)..1, (arcs Q N)ᶜ.indicator (signal N n) t

def J (Q N q n : ℕ) :=
  ∫ t in -(width Q N q)..width Q N q, GoldbachEstermannKernel.twisted N n t

def approx (Q N n : ℕ) : ℂ :=
  ∑ q ∈ Icc 1 Q, (cf q n : ℂ) * J Q N q n

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_nat (n : ℕ) : phase (n : ℝ) = 1 := by
  unfold phase
  convert Complex.exp_nat_mul_two_pi_mul_I n using 2
  push_cast
  ring

theorem signal_cont (N n : ℕ) : Continuous (signal N n) := by
  unfold signal primeSum GoldbachMajorArc.phase phase
  fun_prop

theorem major_diff (Q N n : ℕ) (hsep : 2*Q^2 < N) :
    ‖major Q N n - approx Q N n‖ ≤ GoldbachMajorArc.Polylog.totalArcError Q N 0 := by
  let C := fun q a : ℕ => (unitMean q a)^2 * phase (-(n:ℝ) * ((a:ℝ) / q))
  have hC : C 1 0 = C 1 1 := by
    have hσ : phase (-(n:ℝ)) = 1 := by
      have h := phase_add (-(n:ℝ)) n
      rw [neg_add_cancel, phase_nat, mul_one] at h
      exact h.symm.trans (by simp [phase])
    have hu : unitMean 1 0 = unitMean 1 1 := by simp [unitMean]
    dsimp [C]
    rw [hu, Nat.cast_zero, zero_div, mul_zero, Nat.cast_one, div_one, mul_one, hσ]
    simp [phase]
  have hK : Continuous (GoldbachEstermannKernel.twisted N n) := by
    unfold GoldbachEstermannKernel.twisted GoldbachEstermannKernel.kernel GoldbachEstermannKernel.phase
    fun_prop
  have hma := major_error (signal N n) (GoldbachEstermannKernel.twisted N n)
    (signal_cont N n) hK C hC hsep
  have cfid (q : ℕ) (hq : q ∈ Icc 1 Q) :
      (∑ a ∈ (range q).filter (fun a => a.Coprime q), C q a) = (cf q n : ℂ) := by
    rw [cf_eq q n (mem_Icc.mp hq).1]
    exact GoldbachMajorArc.sum_centers_eq_coefficient q n
  unfold major approx J
  refine le_trans ?_ (hma.trans ?_)
  · rw [sum_congr rfl (s₁ := Icc 1 Q) (fun q hq =>
        congrArg (fun z => z * (∫ t in -(width Q N q)..width Q N q,
          GoldbachEstermannKernel.twisted N n t)) (cfid q hq))]
  rw [GoldbachMajorArc.Polylog.totalArcError_frequency_independent Q N 0 n]
  apply le_of_eq
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro a _
  have pid (t : ℝ) : C q a * GoldbachEstermannKernel.twisted N n t =
      (unitMean q a * GoldbachMajorArc.kernel N t)^2 *
        phase (-(n:ℝ) * ((a:ℝ)/q + t)) := by
    change ((unitMean q a)^2 * phase (-(n:ℝ) * ((a:ℝ)/q))) *
      ((GoldbachMajorArc.kernel N t)^2 * phase (-(n:ℝ)*t)) = _
    rw [mul_add, phase_add]
    ring
  simp_rw [pid]
  rfl

end AM99
end
end

section
noncomputable section
namespace AM99
open Finset Filter Topology
open scoped Classical ComplexConjugate
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux


open GoldbachBlockGeometry

private theorem int_mode (i j n : ℕ) :
    (∫ t in (0:ℝ)..1, phase (((i:ℝ)+j-n)*t)) = if i+j=n then 1 else 0 := by
  by_cases h : i+j=n
  · subst n
    simp [phase]
  let z : ℤ := (i:ℤ)+j-n
  have hz : z ≠ 0 := by dsimp [z]; omega
  let c : ℂ := (z:ℂ) * (2 * Real.pi * Complex.I)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (by exact_mod_cast hz)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  have ff (t : ℝ) : phase (((i:ℝ)+j-n)*t) = Complex.exp (c*t) := by
    unfold phase
    dsimp [c,z]
    congr 1
    push_cast
    ring
  simp_rw [ff]
  rw [integral_exp_mul_complex hc]
  simp [h,c,Complex.exp_int_mul_two_pi_mul_I]

private theorem int_term (i j n : ℕ) :
    (∫ t in (0:ℝ)..1,
      (pw i : ℂ) * phase ((i:ℝ)*t) * ((pw j : ℂ) * phase ((j:ℝ)*t)) *
        phase (-(n:ℝ)*t)) = if i+j=n then ((pw i * pw j:ℝ):ℂ) else 0 := by
  have eq (t : ℝ) :
      (pw i : ℂ) * phase ((i:ℝ)*t) * ((pw j : ℂ) * phase ((j:ℝ)*t)) *
        phase (-(n:ℝ)*t) = ((pw i * pw j:ℝ):ℂ) * phase (((i:ℝ)+j-n)*t) := by
    rw [sub_eq_add_neg, add_mul, add_mul, phase_add, phase_add, Complex.ofReal_mul]
    ring
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul, int_mode]
  split <;> simp

private theorem int_sum (N n : ℕ) (hn : n ≤ N) :
    (∫ t in (0:ℝ)..1, signal N n t) = (conv n : ℂ) := by
  let term := fun (i j : ℕ) (t : ℝ) =>
    (pw i : ℂ) * phase ((i:ℝ)*t) * ((pw j : ℂ) * phase ((j:ℝ)*t)) * phase (-(n:ℝ)*t)
  have ct (i j : ℕ) : Continuous (term i j) := by unfold term phase; fun_prop
  have ex (t : ℝ) : signal N n t = ∑ i ∈ range (N+1), ∑ j ∈ range (N+1), term i j t := by
    change (∑ k ∈ range (N+1), (pw k : ℂ) * phase ((k:ℝ)*t))^2 * phase (-(n:ℝ)*t) = _
    simp only [sq, sum_mul, mul_sum, term]
    rw [sum_comm]
  simp_rw [ex]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_finsetSum _ (fun j _ => ct i j)).intervalIntegrable _ _)]
  unfold conv
  rw [Complex.ofReal_sum]
  refine (sum_congr rfl (g := fun i => if i ≤ n then ((pw i * pw (n-i):ℝ):ℂ) else 0) ?_).trans ?_
  · intro i _
    rw [intervalIntegral.integral_finsetSum (fun j _ => (ct i j).intervalIntegrable _ _)]
    simp only [term,int_term]
    by_cases hi : i ≤ n
    · rw [ite_eq_left hi, sum_eq_single_of_mem (n-i) (mem_range.mpr (by omega))]
      · rw [ite_eq_left (by omega)]
      · intro j _ hji
        rw [ite_eq_right (by omega)]
    · rw [ite_eq_right hi]
      exact sum_eq_zero (fun j _ => ite_eq_right (by omega))
  · rw [← sum_filter]
    refine sum_congr ?_ (fun i _ => rfl)
    ext i
    simp only [mem_filter,mem_range]
    omega

theorem decomposition (Q N n : ℕ) (hn : n ≤ N) :
    major Q N n + minor Q N n = (conv n : ℂ) := by
  have ha : MeasurableSet (arcs Q N) := GoldbachEstermann.measurable_block_arcs Q N
  exact (WindowBessel.ExceptionalCoefficients.indicator_integral_split ha
    ((signal_cont N n).intervalIntegrable 0 1)).trans (int_sum N n hn)

end AM99
end
end

section
noncomputable section
namespace AM99
open Finset Filter Topology
open scoped Classical ComplexConjugate
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux


open GoldbachBlockGeometry GoldbachEstermannKernel

private theorem distance_eq {t : ℝ} (ht : |t| ≤ 1/2) :
    OAI.Problem337.RealPhase.integerDistance t = |t| := by
  unfold OAI.Problem337.RealPhase.integerDistance
  obtain ⟨h1,h2⟩ := abs_le.mp ht
  rcases h2.lt_or_eq with h|h
  · simp [round_eq_zero_iff.mpr ⟨h1,h⟩]
  · subst t
    rw [show round ((1:ℝ)/2) = 1 by rw [round_eq_iff]; norm_num]
    norm_num

private theorem twist_bound (N n : ℕ) {t : ℝ} (ht : |t| ≤ 1/2) (ht' : 0 < |t|) :
    ‖twisted N n t‖ ≤ |t| ^ (-2:ℤ) := by
  have hh := OAI.Problem337.RealPhase.norm_sum_phase_le_envelope t (N+1)
  rw [OAI.Problem337.RealPhase.envelope, distance_eq ht, ite_eq_right ht'.ne'] at hh
  have heq : kernel N t = ∑ k ∈ range (N+1), OAI.Problem337.RealPhase.phase (k*t) := by
    unfold kernel
    apply sum_congr rfl
    intro k _
    unfold GoldbachEstermannKernel.phase OAI.Problem337.RealPhase.phase
    rw [mul_comm _ Complex.I]
  have hk : ‖kernel N t‖ ≤ |t|⁻¹ := by
    rw [heq]
    exact (hh.trans (min_le_right _ _)).trans (by rw [← one_div]; gcongr; linarith)
  rw [twisted, norm_mul, norm_pow, show ‖GoldbachEstermannKernel.phase (-(n:ℝ)*t)‖ = 1
    from Complex.norm_exp_ofReal_mul_I _, mul_one]
  norm_num
  simpa only [inv_pow,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hk 2

private theorem half_tail (f : ℝ → ℂ) {w : ℝ} (hw : 0 < w) (h : w ≤ 1/2)
    (hf : ∀ t : ℝ, w < t → t ≤ 1/2 → ‖f t‖ ≤ t ^ (-2:ℤ)) :
    ‖∫ t in w..1/2, f t‖ ≤ w⁻¹ := by
  have hnz : (0 : ℝ) ∉ Set.uIcc w (1/2) := by
    rw [Set.uIcc_of_le h]
    exact fun hx => hw.not_ge hx.1
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (-2:ℤ)) MeasureTheory.volume w (1/2) := by
    apply ContinuousOn.intervalIntegrable
    have hu : ∀ t ∈ Set.uIcc w (1/2), t ≠ (0:ℝ) := fun t ht heq => hnz (heq ▸ ht)
    exact continuousOn_id.zpow₀ (-2) (fun t ht => Or.inl (hu t ht))
  have hi' := intervalIntegral.norm_integral_le_of_norm_le (f := f) h
    (Eventually.of_forall fun t ht => hf t ht.1 ht.2) hi
  refine hi'.trans ?_
  rw [integral_zpow (Or.inr ⟨by decide, hnz⟩)]
  norm_num
  linarith

theorem kernel_tail (Q N q n : ℕ) (hQ : 1 ≤ Q) (hq : 1 ≤ q)
    (hsep : 2*Q^2 < N) (hn : n ≤ N) :
    ‖J Q N q n - ((n:ℂ)+1)‖ ≤ 2*(N:ℝ)*q/Q := by
  let w := width Q N q
  have hN : 0 < N := by omega
  have hw : 0 < w := by dsimp [w,width]; positivity
  have hw' : w ≤ 1/2 := by
    dsimp [w,width]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hs : Q * 2 ≤ 1 * (q * N) := by
      have := Nat.le_mul_of_pos_left N hq
      nlinarith
    exact_mod_cast hs
  let f := twisted N n
  have h₁ : ‖∫ t in w..1/2, f t‖ ≤ w⁻¹ := by
    apply half_tail f hw hw'
    intro t ht ht'
    have hp : 0 < t := hw.trans ht
    simpa only [abs_of_pos hp] using twist_bound N n (t := t)
      (by rwa [abs_of_pos hp]) (by rwa [abs_of_pos hp])
  have h₂ : ‖∫ t in -(1/2)..-w, f t‖ ≤ w⁻¹ := by
    rw [← intervalIntegral.integral_comp_neg]
    apply half_tail _ hw hw'
    intro t ht ht'
    have hp : 0 < t := hw.trans ht
    simpa only [abs_neg, abs_of_pos hp] using twist_bound N n (t := -t)
      (by rwa [abs_neg, abs_of_pos hp]) (by rwa [abs_neg, abs_of_pos hp])
  have hc : Continuous f := by unfold f twisted kernel GoldbachEstermannKernel.phase; fun_prop
  have heq : J Q N q n - ((n:ℂ)+1) =
      -((∫ t in -(1/2)..-w, f t) + (∫ t in w..1/2, f t)) := by
    rw [← full_coefficient N n hn]
    change (∫ t in -w..w, f t) - (∫ t in -(1/2)..1/2, f t) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-(1/2)) (-w))
      (hc.intervalIntegrable (-w) (1/2)), ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (-w) w) (hc.intervalIntegrable w (1/2))]
    abel
  rw [heq,norm_neg]
  refine (norm_add_le _ _).trans ((add_le_add h₂ h₁).trans (le_of_eq ?_))
  dsimp [w,width]
  rw [inv_div]
  ring

end AM99
end
end

section
noncomputable section
namespace AM99
open Finset
open scoped Classical ComplexConjugate

private lemma prime_bound (p : ℕ) (hp : p.Prime) :
    p ^ 3 ≤ (if p = 2 then 8 else 1) * (if p = 3 then 2 else 1) * (p-1)^4 := by
  by_cases hp2 : p = 2
  · subst p; decide
  by_cases hp3 : p = 3
  · subst p; decide
  rw [ite_eq_right hp2, ite_eq_right hp3, one_mul, one_mul]
  have h5 : 5 ≤ p := by have := hp.eq_two_or_odd; have := hp.two_le; omega
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h5
  rw [show 5 + n - 1 = n + 4 by omega]
  ring_nf
  omega

private lemma phi_bound (q : ℕ) (hq : 0 < q) : q^3 ≤ 16 * q.totient^4 := by
  let b := ∏ p ∈ q.primeFactors, p
  let c := ∏ p ∈ q.primeFactors, (p - 1)
  have hpos : 0 < b := prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hle : b ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hprod : b^3 ≤ 16 * c^4 := by
    have h' := Finset.prod_le_prod (s := q.primeFactors) (f := fun p => p ^ 3)
      (g := fun p => (if p = 2 then 8 else 1) * (if p = 3 then 2 else 1) * (p-1)^4)
      (fun _ hp => prime_bound _ (Nat.prime_of_mem_primeFactors hp))
    rw [prod_pow, prod_mul_distrib, prod_mul_distrib, prod_pow,
      prod_ite_eq' _ 2 (fun _ => 8), prod_ite_eq' _ 3 (fun _ => 2)] at h'
    exact h'.trans (Nat.mul_le_mul_right _ (by split_ifs <;> decide))
  have he : q.totient * b = q * c := Nat.totient_mul_prod_primeFactors q
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hpos 4)
  calc
    q^3 * b^4 = q^3 * (b^3*b) := by ring
    _ ≤ q^3 * (16*c^4*q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hprod hle)
    _ = 16 * (q*c)^4 := by ring
    _ = 16 * q.totient^4 * b^4 := by rw [← he, mul_pow, mul_assoc]

private def maj99 (q : ℕ) := (8:ℝ) / (q:ℝ)^(9/8:ℝ)

private lemma maj99_nn (q : ℕ) : 0 ≤ maj99 q := by unfold maj99; positivity

private lemma maj99_sum : Summable maj99 := by
  have h := (Real.summable_one_div_nat_rpow.mpr (show (1:ℝ) < 9/8 by norm_num)).mul_left 8
  unfold maj99
  simpa only [← mul_div_assoc, mul_one] using h

private lemma maj99_sq (q : ℕ) (hq : 0 < q) :
    (3:ℝ) / (q.totient:ℝ)^3 ≤ (maj99 q)^2 := by
  have ht : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  have hphi : (q:ℝ)^3 ≤ 16 * (q.totient:ℝ)^4 := by exact_mod_cast phi_bound q hq
  have hr : ((q:ℝ)^(9/8:ℝ))^8 = (q:ℝ)^9 := by
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  unfold maj99
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 4 ≠ (0:ℕ) by decide)).mp
  rw [mul_pow, ← pow_mul, show 2*4=8 by rfl, hr]
  calc
    (3:ℝ)^4 * q^9 = 3^4 * ((q:ℝ)^3)^3 := by ring
    _ ≤ 3^4 * (16*(q.totient:ℝ)^4)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hphi 3) (by positivity)
    _ ≤ (8^2 * (q.totient:ℝ)^3)^4 := by
      ring_nf
      gcongr
      norm_num

theorem summable_tot : Summable (fun q : ℕ => (1:ℝ)/(q.totient:ℝ)^3) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun q => ?_) maj99_sum
  by_cases hq : 0 < q
  · have ht : 1 ≤ (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
    have h : 1/(q.totient:ℝ)^3 ≤ 1 := one_div_le_one_div_of_le one_pos (one_le_pow₀ ht) |>.trans (by norm_num)
    apply (pow_le_pow_iff_left₀ (by positivity) (maj99_nn q) (show 2 ≠ (0:ℕ) by decide)).mp
    calc
      (1/(q.totient:ℝ)^3)^2 ≤ 1/(q.totient:ℝ)^3 := sq_le (by positivity) h
      _ ≤ 3/(q.totient:ℝ)^3 := by gcongr; norm_num
      _ ≤ (maj99 q)^2 := maj99_sq q hq
  · simp [show q = 0 by omega,maj99]

private lemma phase_pow99 (x : ℝ) (n : ℕ) :
    phase x ^ n = phase (n * x) := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma phase_eq_one99 (x : ℝ) : phase x = 1 ↔ ∃ k : ℤ, x = (k : ℝ) := by
  unfold phase
  rw [Complex.exp_eq_one_iff]
  apply exists_congr
  intro k
  have h : (2:ℂ)*Real.pi*Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  rw [show ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I =
    (x:ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring, mul_left_inj' h]
  constructor
  · intro he
    apply Complex.ofReal_injective
    push_cast
    exact he
  · intro he
    rw [he]
    push_cast
    rfl

private lemma phase_diff99 (x y : ℝ) :
    phase x * conj (phase y) = phase (x-y) := by
  unfold phase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma ortho99 (q a b m : ℕ) (ha : a < q) (hb : b < q) :
    (∑ n ∈ range (m*q), phase ((n:ℝ)*a/q) * conj (phase ((n:ℝ)*b/q))) =
      if a = b then ((m*q:ℕ):ℂ) else 0 := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  let z := phase (((a:ℝ)-b)/q)
  have he : (∑ n ∈ range (m*q), phase ((n:ℝ)*a/q) * conj (phase ((n:ℝ)*b/q))) =
      ∑ n ∈ range (m*q), z^n := by
    refine sum_congr rfl (fun n _ => ?_)
    rw [phase_diff99]
    unfold z
    rw [phase_pow99]
    congr 1
    ring
  rw [he]
  by_cases heq : a = b
  · subst b
    have hz : z = 1 := (phase_eq_one99 _).mpr ⟨0,by simp⟩
    simp [hz]
  rw [ite_eq_right heq]
  have hz : z ≠ 1 := by
    intro hc
    obtain ⟨k,hk⟩ := (phase_eq_one99 _).mp hc
    have ha' : (a:ℝ)<q := by exact_mod_cast ha
    have hb' : (b:ℝ)<q := by exact_mod_cast hb
    have hk1 : (k:ℝ) < 1 := by
      rw [← hk, div_lt_iff₀ hq]
      linarith [Nat.cast_nonneg (α:=ℝ) b]
    have hk2 : (-1:ℝ) < k := by
      rw [← hk, lt_div_iff₀ hq]
      linarith [Nat.cast_nonneg (α:=ℝ) a]
    have h1 : k < 1 := by exact_mod_cast hk1
    have h2 : -1 < k := by exact_mod_cast hk2
    rw [show k = 0 by omega, Int.cast_zero, div_eq_zero_iff] at hk
    exact heq (by exact_mod_cast sub_eq_zero.mp (hk.resolve_right hq.ne'))
  have hp : z^q = 1 := by
    unfold z
    rw [phase_pow99, phase_eq_one99]
    refine ⟨(a:ℤ)-b, ?_⟩
    push_cast
    field_simp
  have hm : z ^ (m*q) = 1 := by rw [Nat.mul_comm, pow_mul, hp, one_pow]
  exact (mul_eq_zero.mp ((geom_sum_mul z (m*q)).trans (sub_eq_zero.mpr hm))).resolve_right
    (sub_ne_zero.mpr hz)

private lemma ram_expand99 (q n : ℕ) :
    ((Complex.normSq (ram q n)):ℂ) =
      ∑ a ∈ (range q).filter fun a => a.Coprime q,
      ∑ b ∈ (range q).filter fun a => a.Coprime q,
      phase ((n:ℝ)*a/q) * conj (phase ((n:ℝ)*b/q)) := by
  rw [← Complex.mul_conj, ram, map_sum, sum_mul]
  exact sum_congr rfl fun _ _ => mul_sum _ _ _

theorem ram_energy (q m : ℕ) :
    (∑ n ∈ range (m*q), Complex.normSq (ram q n)) =
      ((m*q:ℕ):ℝ) * q.totient := by
  let U := (range q).filter fun a => a.Coprime q
  have hu : U.card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    exact filter_congr fun _ _ => Nat.coprime_comm
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [ram_expand99]
  rw [sum_comm]
  change (∑ a ∈ U, ∑ n ∈ range (m*q),
      ∑ b ∈ U, phase ((n:ℝ)*a/q) * conj (phase ((n:ℝ)*b/q))) = _
  calc
    _ = ∑ _a ∈ U, ((m*q:ℕ):ℂ) := by
      refine sum_congr rfl (fun a ha => ?_)
      rw [sum_comm]
      have ht : a < q := mem_range.mp (mem_filter.mp ha).1
      calc
        _ = ∑ b ∈ U, if a = b then ((m*q:ℕ):ℂ) else 0 :=
          sum_congr rfl fun b hb => ortho99 q a b m ht (mem_range.mp (mem_filter.mp hb).1)
        _ = _ := by simp [ha]
    _ = _ := by rw [sum_const, hu, nsmul_eq_mul]; push_cast; ring

private lemma cf_le99 (q n : ℕ) :
    (cf q n)^2 ≤ Complex.normSq (ram q n) / (q.totient:ℝ)^4 := by
  unfold cf
  by_cases h : Squarefree q
  · rw [ite_eq_left h, div_pow, ← pow_mul, show 2 * 2 = 4 by rfl]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [Complex.normSq_apply, sq]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  · rw [ite_eq_right h, zero_pow (by decide)]
    exact div_nonneg (Complex.normSq_nonneg _) (by positivity)

theorem coef_tail : ∃ t : ℕ → ℝ, (∀ q, 0 ≤ t q) ∧ Summable t ∧
    ∀ q N : ℕ, 1 ≤ q → q ≤ N →
    (∑ n ∈ range (N+1), (cf q n)^2) ≤ (N:ℝ) * (t q)^2 := by
  refine ⟨maj99, maj99_nn, maj99_sum, ?_⟩
  intro q N hq hN
  let m := N/q+1
  have ht : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hm : N+1 ≤ m*q := by
    unfold m
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.lt_div_mul_add hq
  have hm2 : ((m*q:ℕ):ℝ) ≤ (N:ℝ)*3 := by
    have hn : m*q ≤ N * 3 := by
      unfold m
      rw [Nat.add_mul, Nat.one_mul]
      have := Nat.div_mul_le_self N q
      omega
    exact_mod_cast hn
  calc
    _ ≤ ∑ n ∈ range (m*q), (cf q n)^2 :=
      sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun _ _ _ => sq_nonneg _)
    _ ≤ ∑ n ∈ range (m*q), Complex.normSq (ram q n) / (q.totient:ℝ)^4 :=
      sum_le_sum fun n _ => cf_le99 q n
    _ = ((m*q:ℕ):ℝ) / (q.totient:ℝ)^3 := by
      rw [← sum_div, ram_energy]
      field_simp
    _ ≤ ((N:ℝ)*3) / (q.totient:ℝ)^3 :=
      div_le_div_of_nonneg_right hm2 (by positivity)
    _ = (N:ℝ) * (3/(q.totient:ℝ)^3) := mul_div_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (maj99_sq q hq) (by positivity)

end AM99
end
end

section
noncomputable section
namespace AM99
open Finset Filter
open scoped Classical Topology

private def aqW (P Q q : ℕ) : ℝ :=
  if q ≤ P ∧ q ≤ Q then 3 * ((q:ℝ) / Q) else 4

private lemma aqW_nn (P Q q : ℕ) : 0 ≤ aqW P Q q := by
  unfold aqW
  split_ifs <;> positivity

private lemma aqW_le (P Q q : ℕ) : aqW P Q q ≤ 4 := by
  unfold aqW
  split
  · rename_i h
    have ht : (q:ℝ) / Q ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast h.2) (Nat.cast_nonneg _)
    linarith
  · exact le_rfl

private lemma aqW_limit (R : ℕ → ℕ) (hR : Tendsto R atTop atTop)
    (t : ℕ → ℝ) (ht : ∀ q, 0 ≤ t q) (hs : Summable t) :
    Tendsto (fun x : ℕ × ℕ => (∑' q : ℕ, aqW x.1 (R x.2) q * t q)^2)
      ((atTop : Filter ℕ).curry atTop) (𝓝 0) := by
  let l := (atTop : Filter ℕ).curry (atTop : Filter ℕ)
  have h1 : Tendsto Prod.fst l atTop := tendsto_fst.mono_left curry_le_prod
  have h2 : Tendsto Prod.snd l atTop := tendsto_snd.mono_left curry_le_prod
  have hr : Tendsto (fun x : ℕ × ℕ => (R x.2 : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp (hR.comp h2)
  have hw : Tendsto (fun x : ℕ × ℕ => ∑' q : ℕ, aqW x.1 (R x.2) q * t q) l (𝓝 0) := by
    have hd := tendsto_tsum_of_dominated_convergence
      (f := fun x : ℕ × ℕ => fun q : ℕ => aqW x.1 (R x.2) q * t q)
      (𝓕 := l) (g := fun _ => (0:ℝ)) (hs.mul_left 4)
    simp only [tsum_zero] at hd
    apply hd
    · intro q
      have h := ((tendsto_const_nhds (x := (3:ℝ))).mul
        ((tendsto_const_nhds (x := (q:ℝ))).div_atTop hr)).mul (tendsto_const_nhds (x := t q))
      rw [mul_zero, zero_mul] at h
      apply h.congr'
      filter_upwards [h1.eventually (eventually_ge_atTop q),
        (hR.comp h2).eventually (eventually_ge_atTop q)] with x hq hQ
      dsimp only [Function.comp_apply] at hq hQ ⊢
      rw [aqW, ite_eq_left ⟨hq,hQ⟩]
    · exact Eventually.of_forall fun x q => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (aqW_nn _ _ _) (ht q))]
        exact mul_le_mul_of_nonneg_right (aqW_le _ _ _) (ht q)
  simpa using hw.pow 2

private def aqE (P Q N q n : ℕ) : ℂ :=
  (cf q n : ℂ) * (J Q N q n - if q ≤ P then (n:ℂ) else 0)

private lemma aqSum (P Q N n : ℕ) (hP : 1 ≤ P) (hle : P ≤ Q) :
    approx Q N n - ((n:ℝ) * (1+model P n) : ℝ) = ∑ q ∈ Icc 1 Q, aqE P Q N q n := by
  have hs : (Icc 1 P : Finset ℕ) = insert 1 (Icc 2 P) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  have ht : ((Icc 1 Q).filter fun q => q ≤ P) = Icc 1 P := by
    ext x; simp only [mem_filter, mem_Icc]; omega
  unfold approx aqE
  simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero]
  rw [← sum_filter, ht, ← sum_mul, hs, sum_insert (by simp), cf_one, model]
  push_cast
  ring

private lemma aqKernel
    (kernel_tail : ∀ Q N q n : ℕ, 1 ≤ Q → 1 ≤ q → 2*Q^2 < N → n ≤ N →
      ‖J Q N q n - ((n:ℂ)+1)‖ ≤ 2*(N:ℝ)*q/Q)
    (P Q N q n : ℕ) (hQ : 1 ≤ Q) (hQN : Q ≤ N) (hsep : 2*Q^2 < N)
    (hq : 1 ≤ q) (hqQ : q ≤ Q) (hn : n ≤ N) :
    ‖J Q N q n - (if q ≤ P then (n:ℂ) else 0)‖ ≤ (N:ℝ) * aqW P Q q := by
  have hQ' : 0 < (Q:ℝ) := by exact_mod_cast (show 0 < Q from hQ)
  have ht : 1 ≤ (N:ℝ)*q/Q := by
    rw [le_div_iff₀ hQ', one_mul]
    exact_mod_cast hQN.trans (Nat.le_mul_of_pos_right N hq)
  have ha : ‖J Q N q n - (n:ℂ)‖ ≤ (N:ℝ) * (3 * ((q:ℝ)/Q)) := by
    have h := norm_add_le (J Q N q n - ((n:ℂ)+1)) (1:ℂ)
    rw [show J Q N q n - ((n:ℂ)+1) + 1 = J Q N q n - n by ring,norm_one] at h
    exact h.trans ((add_le_add_left (kernel_tail Q N q n hQ hq hsep hn) 1).trans
      ((add_le_add_right ht _).trans (le_of_eq (by ring))))
  by_cases hp : q ≤ P
  · rw [ite_eq_left hp, aqW, ite_eq_left ⟨hp,hqQ⟩]
    exact ha
  rw [ite_eq_right hp, sub_zero, aqW, ite_eq_right (show ¬(q ≤ P ∧ q ≤ Q) from fun h => hp h.1)]
  have hu : (q:ℝ)/Q ≤ 1 := (div_le_one hQ').mpr (by exact_mod_cast hqQ)
  have hv : (n:ℝ) ≤ N := by exact_mod_cast hn
  have hw := norm_add_le (J Q N q n - (n:ℂ)) (n:ℂ)
  rw [sub_add_cancel, Complex.norm_natCast] at hw
  nlinarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) N)]

private lemma aqCS (S T : Finset ℕ) (F : ℕ → ℕ → ℂ) (w : ℕ → ℝ)
    (K : ℝ) (hk : 0 ≤ K) (hw : ∀ q, 0 ≤ w q)
    (hf : ∀ q ∈ S, (∑ n ∈ T, ‖F q n‖^2) ≤ K * (w q)^2) :
    (∑ n ∈ T, ‖∑ q ∈ S, F q n‖^2) ≤ K * (∑ q ∈ S, w q)^2 := by
  have hc (q : ℕ) (hq : q ∈ S) (r : ℕ) (hr : r ∈ S) :
      (∑ n ∈ T, ‖F q n‖ * ‖F r n‖) ≤ K * (w q * w r) := by
    apply (pow_le_pow_iff_left₀ (sum_nonneg fun _ _ => by positivity)
      (mul_nonneg hk (mul_nonneg (hw q) (hw r))) (show 2 ≠ (0:ℕ) by decide)).mp
    calc
      _ ≤ (∑ n ∈ T, ‖F q n‖^2) * (∑ n ∈ T, ‖F r n‖^2) :=
        sum_mul_sq_le_sq_mul_sq T (fun n => ‖F q n‖) (fun n => ‖F r n‖)
      _ ≤ (K*(w q)^2) * (K*(w r)^2) := mul_le_mul (hf q hq) (hf r hr)
        (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ n ∈ T, (∑ q ∈ S, ‖F q n‖)^2 :=
      sum_le_sum fun n _ => pow_le_pow_left₀ (by positivity) (norm_sum_le S (fun q => F q n)) 2
    _ = ∑ q ∈ S, ∑ r ∈ S, ∑ n ∈ T, ‖F q n‖ * ‖F r n‖ := by
      simp only [sq,sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ q ∈ S, ∑ r ∈ S, K * (w q * w r) :=
      sum_le_sum fun q hq => sum_le_sum fun r hr => hc q hq r hr
    _ = _ := by rw [sq, sum_mul_sum]; simp only [mul_sum]

private lemma aqRow
    (kernel_tail : ∀ Q N q n : ℕ, 1 ≤ Q → 1 ≤ q → 2*Q^2 < N → n ≤ N →
      ‖J Q N q n - ((n:ℂ)+1)‖ ≤ 2*(N:ℝ)*q/Q)
    (P Q N q : ℕ) (hQ : 1 ≤ Q) (hQN : Q ≤ N) (hsep : 2*Q^2 < N)
    (hq : 1 ≤ q) (hqQ : q ≤ Q) (v : ℝ)
    (hv : (∑ n ∈ range (N+1), (cf q n)^2) ≤ (N:ℝ)*v^2) :
    (∑ n ∈ range (N+1), ‖aqE P Q N q n‖^2) ≤ (N:ℝ)^3 * (aqW P Q q * v)^2 := by
  calc
    _ ≤ ∑ n ∈ range (N+1), (cf q n)^2 * ((N:ℝ) * aqW P Q q)^2 := by
      refine sum_le_sum (fun n hn => ?_)
      have h := aqKernel kernel_tail P Q N q n hQ hQN hsep hq hqQ
        (Nat.le_of_lt_succ (mem_range.mp hn))
      rw [aqE,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (sq_nonneg _)
    _ ≤ ((N:ℝ)*v^2)*((N:ℝ)*aqW P Q q)^2 := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hv (sq_nonneg _)
    _ = _ := by ring

theorem approx_limit
    (kernel_tail : ∀ Q N q n : ℕ, 1 ≤ Q → 1 ≤ q → 2*Q^2 < N → n ≤ N →
      ‖J Q N q n - ((n:ℂ)+1)‖ ≤ 2*(N:ℝ)*q/Q)
    (R : ℕ → ℕ) (hR : Tendsto R atTop atTop) (hsep : ∀ᶠ N : ℕ in atTop, 2*(R N)^2 < N) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
     (∑ n ∈ range (N+1), ‖approx (R N) N n - ((n:ℝ)*(1 + model P n) : ℝ)‖^2) ≤
       ε * (N:ℝ)^3 := by
  obtain ⟨t,ht,hs,hf⟩ := coef_tail
  intro ε hε
  have he := (aqW_limit R hR t ht hs).eventually (gt_mem_nhds hε)
  rw [eventually_curry_iff] at he
  filter_upwards [he,eventually_ge_atTop 1] with P hep hp
  filter_upwards [hep,hsep,hR.eventually (eventually_ge_atTop P)] with N heN hsepN hP
  let Q := R N
  have hQ : 1 ≤ Q := hp.trans hP
  have hQN : Q ≤ N := by
    change 2*Q^2 < N at hsepN
    nlinarith
  let w := fun q => aqW P Q q * t q
  have hw : ∀ q, 0 ≤ w q := fun q => mul_nonneg (aqW_nn _ _ _) (ht q)
  have hsum : Summable w := Summable.of_nonneg_of_le hw
    (fun q => mul_le_mul_of_nonneg_right (aqW_le _ _ _) (ht q)) (hs.mul_left 4)
  have hsmall : (∑ q ∈ Icc 1 Q, w q)^2 ≤ ε := by
    have hle : (∑' q : ℕ, w q)^2 < ε := heN
    exact (pow_le_pow_left₀ (sum_nonneg (fun q _ => hw q))
      (hsum.sum_le_tsum (Icc 1 Q) (fun q _ => hw q)) 2).trans hle.le
  rw [mul_comm ε]
  simp_rw [aqSum P (R N) N _ hp hP]
  refine (aqCS (Icc 1 Q) (range (N+1)) (aqE P Q N) w ((N:ℝ)^3)
    (by positivity) hw ?_).trans (mul_le_mul_of_nonneg_left hsmall (by positivity))
  intro q hq
  obtain ⟨hq,hqQ⟩ := mem_Icc.mp hq
  exact aqRow kernel_tail P Q N q hQ hQN hsepN hq hqQ (t q)
    (hf q N hq (hqQ.trans hQN))

end AM99
end
end

section
noncomputable section
namespace AM99
open Finset Filter Topology
open scoped Classical ComplexConjugate
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

def cut (N : ℕ) := GoldbachMajorArc.Polylog.cutoff 20 N

theorem cut_top : Tendsto cut atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (2 ^ b : ℕ)] with N hN
  change b ≤ Nat.log 2 (N + 2) ^ 20
  exact (Nat.le_log_of_pow_le (by decide : 1 < 2) (le_trans hN (Nat.le_add_right _ 2))).trans
    (Nat.le_self_pow (by decide) _)

theorem cut_sep : ∀ᶠ N : ℕ in atTop, 2 * (cut N) ^ 2 < N := by
  have asy := (isLittleO_log_rpow_rpow_atTop ((40 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hbound := asy.bound (show 0 < (1 : ℝ) / (4 * 4 ^ 40) by positivity)
  filter_upwards [hbound, eventually_ge_atTop (2 : ℕ)] with N hn hn2
  have hnpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  change ‖Real.log (N : ℝ) ^ ((40 : ℕ) : ℝ)‖ ≤ _ * ‖(N : ℝ) ^ (1 : ℝ)‖ at hn
  simp only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hlog 40), abs_of_nonneg hnpos.le] at hn
  have hcut : (cut N : ℝ) ≤ (4 * Real.log N) ^ 20 :=
    GoldbachMajorArc.Polylog.cutoff_le_log 20 hn2
  have h : (2 : ℝ) * (cut N : ℝ) ^ 2 < (N : ℝ) := by
    calc
      _ ≤ 2 * ((4 * Real.log N) ^ 20) ^ 2 := by gcongr
      _ = 2 * 4 ^ 40 * Real.log N ^ 40 := by rw [← pow_mul, mul_pow]; ring
      _ ≤ 2 * 4 ^ 40 * (1 / (4 * 4 ^ 40) * (N : ℝ)) := by gcongr
      _ = (N : ℝ) / 2 := by ring
      _ < (N : ℝ) := by linarith
  exact_mod_cast h

private theorem minor_pw_energy (N : ℕ) :
    (∑ k ∈ range (N + 1), pw k ^ 2) ≤ ((N : ℝ) + 1) * Real.log N ^ 2 := by
  calc
    _ ≤ ∑ _k ∈ range (N + 1), Real.log N ^ 2 := by
      refine sum_le_sum fun k hk => ?_
      have hkn : k ≤ N := Nat.le_of_lt_succ (mem_range.mp hk)
      unfold pw
      split
      · rename_i hp
        exact pow_le_pow_left₀
          (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
          (Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hkn)) 2
      · simpa only [zero_pow (by decide : 2 ≠ 0)] using sq_nonneg (Real.log N)
    _ = _ := by simp

private theorem minor_algebra {x l ε : ℝ} (hx : 1 ≤ x) (hl : 1 ≤ l)
    (he : 0 < ε) (hε : 2 / ε ≤ l) :
    (x * l ^ (-(2 : ℝ))) ^ 2 * ((x + 1) * l ^ 2) ≤ ε * x ^ 3 := by
  have hxp : 0 < x := by linarith
  have hlp : 0 < l := by linarith
  have h2 : 2 ≤ ε * l ^ 2 := by
    rw [mul_comm]
    exact (div_le_iff₀ he).mp (hε.trans (by nlinarith))
  rw [Real.rpow_neg hlp.le, Real.rpow_two]
  calc
    _ ≤ (x * (l ^ 2)⁻¹) ^ 2 * ((2 * x) * l ^ 2) := by
      gcongr
      linarith
    _ = 2 / l ^ 2 * x ^ 3 := by field_simp
    _ ≤ ε * x ^ 3 := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (sq_pos_of_pos hlp)).mpr h2) (by positivity)

theorem minor_limit (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (∑ n ∈ range (N + 1), ‖minor (cut N) N n‖ ^ 2) ≤ ε * (N : ℝ) ^ 3 := by
  obtain ⟨N₀, hN₀⟩ := GoldbachEstermann.uniformMinorSum 2 (by norm_num)
  have hc : 2 * ⌈(2 : ℝ)⌉₊ + 16 = 20 := by norm_num
  rw [hc] at hN₀
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop (1 : ℕ),
    ht.eventually (eventually_ge_atTop (max 1 (2 / ε)))] with N hN hn hl
  have hlog : 1 ≤ Real.log N ∧ 2 / ε ≤ Real.log N := max_le_iff.mp hl
  have hU : 0 ≤ (N : ℝ) * Real.log N ^ (-(2 : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (le_trans zero_le_one hlog.1) _)
  have hb := WindowBessel.minorFourthMoment N (N + 1) pw
    (GoldbachBlockGeometry.arcs (cut N) N) _ (GoldbachEstermann.measurable_block_arcs _ _)
    hU (fun t ht htc => (hN₀ N hN t ht htc).2)
  exact hb.trans ((mul_le_mul_of_nonneg_left (minor_pw_energy N) (sq_nonneg _)).trans
    (minor_algebra (by exact_mod_cast hn) hlog.1 he hlog.2))

end AM99
end
end

section
noncomputable section
namespace AM99
open Finset Filter Topology
open scoped Classical ComplexConjugate
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux


open GoldbachMajorArc.Polylog

theorem major_limit (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 2*(cutoff 20 N)^2 < N →
      (∑ n ∈ range (N+1), ‖major (cutoff 20 N) N n - approx (cutoff 20 N) N n‖^2)
        ≤ ε * (N:ℝ)^3 := by
  have ht := (totalArcError_sublinear 20 (by decide) (fun _ => 0)).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at ht
  filter_upwards [ht.eventually_le_const (show 0 < ε/2 by positivity),
    eventually_ge_atTop 1] with N h hN hsep
  let T := totalArcError (cutoff 20 N) N 0
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hT : T^2 ≤ ε/2 * (N:ℝ)^2 := by
    change (T / (N:ℝ))^2 ≤ ε/2 at h
    rw [div_pow,div_le_iff₀ (by positivity)] at h
    exact h
  calc
    _ ≤ ∑ _n ∈ range (N+1), T^2 := sum_le_sum fun n _ =>
      pow_le_pow_left₀ (norm_nonneg _) (major_diff _ N n hsep) 2
    _ = ((N:ℝ)+1)*T^2 := by simp
    _ ≤ (2*(N:ℝ))*(ε/2 * (N:ℝ)^2) :=
      mul_le_mul (by linarith) hT (sq_nonneg _) (by positivity)
    _ = ε*(N:ℝ)^3 := by ring

private theorem split_sq (x y : ℝ) (a b c : ℂ) (h : a+b = (x:ℂ)) :
    (x-y)^2 ≤ 3 * (‖b‖^2 + ‖a-c‖^2 + ‖c-(y:ℂ)‖^2) := by
  have ht : |x-y| ≤ ‖b‖ + ‖a-c‖ + ‖c-(y:ℂ)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, ← h,
      show a+b-(y:ℂ) = (b+(a-c))+(c-(y:ℂ)) by abel]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le b (a-c)) _)
  have hh := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hh
  refine hh.trans ?_
  nlinarith only [sq_nonneg (‖b‖ - ‖a-c‖), sq_nonneg (‖b‖ - ‖c-(y:ℂ)‖),
    sq_nonneg (‖a-c‖ - ‖c-(y:ℂ)‖)]

theorem conv_limit (R : ℕ → ℕ) (heq : R = cutoff 20)
    (hsep : ∀ᶠ N : ℕ in atTop, 2*(R N)^2 < N)
    (hmin : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ range (N+1), ‖minor (R N) N n‖^2) ≤ ε * (N:ℝ)^3)
    (happ : ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ range (N+1), ‖approx (R N) N n - ((n:ℝ)*(1 + model P n) : ℝ)‖^2)
        ≤ ε * (N:ℝ)^3) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ range (N+1), (conv n - (n:ℝ)*(1 + model P n))^2) ≤ ε * (N:ℝ)^3 := by
  subst R
  intro ε he
  have hd : 0 < ε/9 := by positivity
  filter_upwards [happ _ hd] with P hP
  filter_upwards [hP, hmin _ hd, hsep, major_limit _ hd] with N hN hm hsep' hj
  refine (sum_le_sum fun n hn =>
    split_sq _ _ _ _ (approx (cutoff 20 N) N n) (decomposition (cutoff 20 N) N n
      (Nat.le_of_lt_succ (mem_range.mp hn)))).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hm (hj hsep')) hN)
    (by norm_num : (0:ℝ) ≤ 3)).trans (by right; ring)

end AM99
end
end

section
namespace AM99

open Filter Topology Finset
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

private lemma center_step (n : ℕ) : cent (n+1) = S (n+1) - S n := by
  unfold cent S
  rw [show Ico 1 (n+1) = Icc 1 n by ext; simp,
    sum_Icc_succ_top (by omega : 1 ≤ n+1), Nat.sub_self, Icc_eq_empty_of_lt (by decide : 0 < 1),
    sum_empty, add_zero, ← sum_sub_distrib]
  refine sum_congr rfl (fun a ha => ?_)
  have h := mem_Icc.mp ha
  rw [show n+1-a = n-a+1 by omega, sum_Icc_succ_top (by omega : 1 ≤ n-a+1)]
  ring

private lemma center_telescope (n h : ℕ) (hh : h ≤ n) :
    (∑ j ∈ range h, cent (n-j)) = S n - S (n-h) := by
  have hdiff (j : ℕ) (hj : j ∈ range h) :
      cent (n-j) = S (n-j) - S (n-(j+1)) := by
    have hlt := mem_range.mp hj
    rw [show n-j = n-(j+1)+1 by omega, center_step]
  rw [sum_congr rfl hdiff]
  simpa only [Nat.sub_zero] using sum_range_sub' (fun j => S (n-j)) h

theorem layer (h n : ℕ) (hh : 0 < h) (hn : 2*h ≤ n) :
    L n h = sm cent h n := by
  have htel (i : ℕ) (hi : i ∈ range h) :
      (∑ j ∈ range h, cent (n-i-j)) = S (n-i) - S (n-(h+i)) := by
    have hlt := mem_range.mp hi
    rw [center_telescope _ _ (by omega), show n-i-h = n-(h+i) by omega]
  unfold L A sm
  rw [sum_congr rfl htel, sum_sub_distrib, show 2*h = h+h by omega, sum_range_add]
  push_cast
  have hpos : 0 < (h:ℝ) := by exact_mod_cast hh
  field_simp
  ring

private noncomputable def cLambda (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n

private noncomputable def cMass (n : ℕ) : ℝ := ∑ a ∈ Ioc 0 n, cLambda a

private noncomputable def cProd (n : ℕ) : ℝ :=
  ∑ a ∈ Ico 1 n, cLambda a * cLambda (n-a)

private lemma cPos (k : ℕ) : 0 ≤ cLambda k := ArithmeticFunction.vonMangoldt_nonneg

private lemma cWeight (k : ℕ) : 0 ≤ pw k ∧ pw k ≤ cLambda k := by
  by_cases hk : k.Prime
  · rw [pw, ite_eq_left hk, cLambda, ArithmeticFunction.vonMangoldt_apply_prime hk]
    exact ⟨Real.log_nonneg (by exact_mod_cast hk.one_lt.le),le_rfl⟩
  · simp only [pw, ite_eq_right hk]
    exact ⟨le_rfl,cPos k⟩

private lemma cLog {n k : ℕ} (hk : 1 ≤ k) (h : k ≤ n) : cLambda k ≤ Real.log n :=
  ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
    (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast h))

private lemma cReflect (f : ℕ → ℝ) (n : ℕ) :
    (∑ a ∈ Ico 1 n, f (n-a)) = ∑ a ∈ Ico 1 n, f a := by
  rw [sum_Ico_reflect f 1 (by omega : n ≤ n+1), show n+1-n = 1 by omega,
    show n+1-1 = n by omega]

private lemma cConv (n : ℕ) (hn : 0 < n) :
    conv n = ∑ a ∈ Ico 1 n, pw a * pw (n-a) := by
  have hz : pw 0 = 0 := by simp [pw]
  have hs : range n = insert 0 (Ico 1 n) := by
    ext i
    rw [mem_range, mem_insert, mem_Ico]
    omega
  rw [conv, sum_range_succ, hs, sum_insert (by simp), Nat.sub_self, hz,
    mul_zero, zero_mul, zero_add, add_zero]

private lemma cCenter (n : ℕ) (hn : 0 < n) :
    cent n - conv n + (n:ℝ) =
      cProd n - conv n - 2*(cMass n - n) + 2*cLambda n - 1 := by
  have hs : Ioc 0 n = insert n (Ico 1 n) := by
    ext i
    rw [mem_Ioc, mem_insert, mem_Ico]
    omega
  have hz : cent n = ∑ a ∈ Ico 1 n,
      (cLambda a * cLambda (n-a) - cLambda a - cLambda (n-a) + 1) := by
    unfold cent
    refine sum_congr rfl (fun a _ => ?_)
    unfold cLambda z
    ring
  rw [hz, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, cReflect cLambda,
    sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one,
    cMass, hs, sum_insert (by simp), cProd]
  ring

private lemma cPowerMass (n : ℕ) (hn : 0 < n) :
    (∑ a ∈ Ico 1 n, (cLambda a - pw a)) ≤ 2 * Real.sqrt n * Real.log n := by
  have hs : Ico 1 n ⊆ Ioc 0 n := by
    intro i hi
    rw [mem_Ico] at hi
    rw [mem_Ioc]
    omega
  calc
    _ ≤ ∑ a ∈ Ioc 0 n, (cLambda a - pw a) :=
      sum_le_sum_of_subset_of_nonneg hs (fun a _ _ => sub_nonneg.mpr (cWeight a).2)
    _ = Chebyshev.psi n - Chebyshev.theta n := by
      simp only [sum_sub_distrib, cLambda, Chebyshev.psi, Chebyshev.theta, Nat.floor_natCast,
        sum_filter, pw]
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hn)

private lemma cPowerBound (n : ℕ) (hn : 0 < n) :
    |cProd n - conv n| ≤ 4 * Real.sqrt n * (Real.log n)^2 := by
  let u (a : ℕ) := cLambda a - pw a
  have hu (a : ℕ) : 0 ≤ u a := sub_nonneg.mpr (cWeight a).2
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hpt (a : ℕ) (ha : a ∈ Ico 1 n) :
      cLambda a * cLambda (n-a) - pw a * pw (n-a) ≤ (u a + u (n-a)) * Real.log n := by
    have h := mem_Ico.mp ha
    have hp := (cWeight a).2.trans (cLog h.1 h.2.le)
    have hq := cLog (n := n) (k := n-a) (by omega) (by omega)
    calc
      _ = u a * cLambda (n-a) + u (n-a) * pw a := by unfold u; ring
      _ ≤ u a * Real.log n + u (n-a) * Real.log n :=
        by exact add_le_add (mul_le_mul_of_nonneg_left hq (hu a)) (mul_le_mul_of_nonneg_left hp (hu _))
      _ = _ := (add_mul _ _ _).symm
  rw [cProd, cConv n hn, ← sum_sub_distrib, abs_of_nonneg (sum_nonneg (fun a _ =>
    sub_nonneg.mpr (mul_le_mul (cWeight a).2 (cWeight (n-a)).2 (cWeight _).1 (cPos a))))]
  calc
    _ ≤ ∑ a ∈ Ico 1 n, (u a + u (n-a)) * Real.log n := sum_le_sum hpt
    _ = ((∑ a ∈ Ico 1 n, u a) + (∑ a ∈ Ico 1 n, u a)) * Real.log n := by
      rw [← sum_mul, sum_add_distrib, cReflect u]
    _ ≤ (2 * Real.sqrt n * Real.log n + 2 * Real.sqrt n * Real.log n) * Real.log n :=
      mul_le_mul_of_nonneg_right (add_le_add (cPowerMass n hn) (cPowerMass n hn)) hl
    _ = _ := by ring

private lemma cMassBound :
    Tendsto (fun n : ℕ => (cMass n - (n:ℝ)) / (n:ℝ)) atTop (𝓝 0) := by
  obtain ⟨M,_,x₀,hx₀,h⟩ :=
    GoldbachMajorArc.progression_error 1 1 one_pos one_pos
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp hcast
  have hr : Tendsto (fun n : ℕ => M * (Real.log n)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M)).mul hlog.inv_tendsto_atTop
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hr
  filter_upwards [hcast.eventually (eventually_ge_atTop x₀),
    hlog.eventually (eventually_ge_atTop 1)] with n hn hl
  have hp : 0 < (n:ℝ) := lt_trans zero_lt_one (lt_of_lt_of_le hx₀ hn)
  have hh := h n hn 1 0 (by decide) (by simpa only [Nat.cast_one,Real.rpow_one] using hl)
    (by decide) (by decide)
  have he : |cMass n - (n:ℝ)| ≤ M * n * (Real.log n)⁻¹ := by
    simpa [cMass, cLambda, OAI.LargePrimeGaps.residuePrefix,
      OAI.LargePrimeGaps.residueSlice, Nat.mod_one, Real.rpow_neg_one] using hh
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact he.trans_eq (by ring)

private lemma cPowerLimit :
    Tendsto (fun n : ℕ => (cProd n - conv n) / (n:ℝ)) atTop (𝓝 0) := by
  have hc : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => (Real.log n)^2 / Real.sqrt n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_eq_rpow, Real.rpow_two] using
      ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp hc)
  have hu : Tendsto (fun n : ℕ => 4 * ((Real.log n)^2 / Real.sqrt n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (4:ℝ))).mul ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hu
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos_of_pos hp
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  apply (cPowerBound n hn).trans_eq
  field_simp
  rw [Real.sq_sqrt hp.le, mul_comm]

private lemma cLambdaLimit :
    Tendsto (fun n : ℕ => cLambda n / (n:ℝ)) atTop (𝓝 0) := by
  have hc : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => Real.log n / (n:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_one] using
      ((isLittleO_log_rpow_rpow_atTop 1 one_pos).tendsto_div_nhds_zero.comp hc)
  refine squeeze_zero (fun n => div_nonneg (cPos n) (Nat.cast_nonneg _)) ?_ ht
  exact fun n => div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log
    (Nat.cast_nonneg n)

theorem center_limit :
    Tendsto (fun n : ℕ => (cent n - conv n + (n:ℝ)) / (n:ℝ)) atTop (𝓝 0) := by
  have hc : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht := ((cPowerLimit.sub ((tendsto_const_nhds (x := (2:ℝ))).mul cMassBound)).add
    ((tendsto_const_nhds (x := (2:ℝ))).mul cLambdaLimit)).sub hc.inv_tendsto_atTop
  simp only [mul_zero, sub_zero, add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [cCenter n hn, Pi.inv_apply]
  ring

end AM99
end

section
namespace AM99

open Filter Topology Finset

private lemma transfer_bound (Q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, |model Q n| ≤ M := by
  refine ⟨∑ q ∈ Icc 2 Q, (q:ℝ)/(q.totient:ℝ)^2,
    sum_nonneg (fun q _ => div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)), ?_⟩
  intro n
  unfold model
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum (fun q _ => ?_)
  by_cases hs : Squarefree q
  · rw [cf, ite_eq_left hs, abs_div, abs_of_nonneg (sq_nonneg (q.totient:ℝ))]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply (Complex.abs_re_le_norm _).trans
    unfold ram
    apply (norm_sum_le _ _).trans
    have hphase (x : ℝ) : ‖phase x‖ = 1 := by simp [phase, Complex.norm_exp]
    simp_rw [hphase, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (card_filter_le _ _).trans_eq (card_range q)
  · rw [cf, ite_eq_right hs, abs_zero]
    positivity

private lemma transfer_shift (g : ℕ → ℝ) (X a : ℕ) (ha : a ≤ X) :
    (∑ n ∈ Ico X (2*X), (g (n-a))^2) ≤ ∑ m ∈ range (2*X+1), (g m)^2 := by
  let t := Ico X (2*X)
  have hinj : Set.InjOn (fun n : ℕ => n-a) t := by
    intro n hn m hm he
    have h1 := mem_Ico.mp hn
    have h2 := mem_Ico.mp hm
    change n-a = m-a at he
    omega
  have hsub : t.image (fun n => n-a) ⊆ range (2*X+1) := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    have h1 := mem_Ico.mp hn
    rw [mem_range]
    omega
  calc
    _ = ∑ m ∈ t.image (fun n => n-a), (g m)^2 := (sum_image hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)

private noncomputable def trErr (Q n : ℕ) : ℝ :=
  conv n - (n:ℝ) * (1 + model Q n)

private noncomputable def trLower (Q a m : ℕ) : ℝ :=
  cent m - conv m + (m:ℝ) - (a:ℝ)*model Q m

private lemma transfer_limit (Q a : ℕ) :
    Tendsto (fun m : ℕ => trLower Q a m / (m:ℝ)) atTop (𝓝 0) := by
  obtain ⟨M,_,hM⟩ := transfer_bound Q
  have hc : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun m : ℕ => (a:ℝ) * M / (m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hc
  have ht : Tendsto (fun m : ℕ => (a:ℝ)*model Q m / (m:ℝ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hh
    rw [Real.norm_eq_abs, abs_div, abs_mul, Nat.abs_cast, Nat.abs_cast]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hM m) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  simpa only [trLower, sub_div, sub_zero] using center_limit.sub ht

private lemma transfer_pair (x y : ℝ) : (x + y)^2 ≤ 2*x^2 + 2*y^2 := by
  linarith [sq_nonneg (x-y)]

private lemma transfer_point (Q X a n : ℕ) (δ : ℝ) (hX : 0 < X)
    (hn : X ≤ n) (ha : a < X)
    (hh : (trLower Q a (n-a) / ((n-a:ℕ):ℝ))^2 ≤ δ) :
    (cent (n-a)/(n:ℝ) - model Q (n-a))^2 ≤
      2 * ((trErr Q (n-a))^2 / (X:ℝ)^2) + 2*δ := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hX.trans_le hn
  have he : cent (n-a)/(n:ℝ) - model Q (n-a) =
      trErr Q (n-a) / (n:ℝ) + trLower Q a (n-a) / (n:ℝ) := by
    unfold trErr trLower
    rw [Nat.cast_sub (by omega : a ≤ n)]
    field_simp
    ring
  rw [he]
  apply (transfer_pair _ _).trans
  rw [div_pow, div_pow]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hn) _)
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [div_pow] at hh
    have hm : 0 < ((n-a:ℕ):ℝ) := by exact_mod_cast (show 0 < n-a by omega)
    exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_left₀ hm.le (by exact_mod_cast Nat.sub_le n a) _)).trans hh

private lemma transfer_piece (Q a : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hconv : ∀ᶠ N : ℕ in atTop, (∑ n ∈ range (N+1), (trErr Q n)^2) ≤ δ * (N:ℝ)^3) :
    ∀ᶠ X : ℕ in atTop, (∑ n ∈ Ico X (2*X),
        (cent (n-a) / (n:ℝ) - model Q (n-a))^2) ≤ (18*δ) * (X:ℝ) := by
  have hzero : Tendsto (fun m : ℕ => (trLower Q a m / (m:ℝ))^2) atTop (𝓝 0) := by
    simpa using (transfer_limit Q a).pow 2
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hzero.eventually_le_const hδ)
  obtain ⟨U,hU⟩ := eventually_atTop.mp hconv
  filter_upwards [eventually_ge_atTop (T+U+a+1)] with X hx
  have hX : 0 < X := by omega
  have hE : (∑ n ∈ Ico X (2*X), (trErr Q (n-a))^2) ≤ δ * (((2*X:ℕ):ℝ))^3 :=
    (transfer_shift (trErr Q) X a (by omega)).trans (hU (2*X) (by omega))
  calc
    _ ≤ ∑ n ∈ Ico X (2*X), (2 * ((trErr Q (n-a))^2 / (X:ℝ)^2) + 2*δ) := by
      refine sum_le_sum (fun n hn => ?_)
      have h := mem_Ico.mp hn
      exact transfer_point Q X a n δ hX h.1 (by omega) (hT _ (by omega))
    _ = 2 * ((∑ n ∈ Ico X (2*X), (trErr Q (n-a))^2) / (X:ℝ)^2) + (X:ℝ)*(2*δ) := by
      rw [sum_add_distrib, ← mul_sum, ← sum_div, sum_const, nsmul_eq_mul,
        Nat.card_Ico, show 2*X-X = X by omega]
    _ ≤ 2 * ((δ * (((2*X:ℕ):ℝ))^3) / (X:ℝ)^2) + (X:ℝ)*(2*δ) := by
      gcongr
    _ = _ := by
      push_cast
      field_simp
      ring

private lemma transfer_cauchy (h : ℕ) (hh : 0 < h) (f : ℕ × ℕ → ℝ) :
    ((∑ p ∈ range h ×ˢ range h, f p) / (2*(h:ℝ)))^2 ≤
      ∑ p ∈ range h ×ˢ range h, (f p)^2 := by
  have hp : 0 < (h:ℝ) := by exact_mod_cast hh
  have hs := sum_mul_sq_le_sq_mul_sq (range h ×ˢ range h) (fun _ => (1:ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_product, card_range,
    Nat.cast_mul] at hs
  rw [div_pow, div_le_iff₀ (by positivity)]
  apply hs.trans
  rw [mul_comm _ ((2*(h:ℝ))^2)]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (h:ℝ)])
    (sum_nonneg (fun _ _ => sq_nonneg _))

private lemma transfer_layer (Q h n : ℕ) (hh : 0 < h) (hn : 2*h ≤ n) :
    (L n h / (n:ℝ) - sm (model Q) h n)^2 ≤
      ∑ p ∈ range h ×ˢ range h, (cent (n-(p.1+p.2)) / (n:ℝ) - model Q (n-(p.1+p.2)))^2 := by
  let f : ℕ × ℕ → ℝ := fun p => cent (n-(p.1+p.2))/(n:ℝ) - model Q (n-(p.1+p.2))
  have he : L n h / (n:ℝ) - sm (model Q) h n =
      (∑ p ∈ range h ×ˢ range h, f p) / (2*(h:ℝ)) := by
    rw [layer h n hh hn, sm, sm, div_right_comm, ← sub_div, sum_product]
    simp only [f, sum_div, ← sum_sub_distrib, Nat.sub_sub]
  rw [he]
  exact transfer_cauchy h hh f

theorem transfer (h : ℕ) (hh : 0 < h)
    (hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ Q : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ range (N+1), (conv n - (n:ℝ)*(1 + model Q n))^2) ≤ ε * (N:ℝ)^3) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ Q : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
      (∑ n ∈ Ico X (2*X), (L n h / (n:ℝ) - sm (model Q) h n)^2) ≤ ε * (X:ℝ) := by
  intro ε hε
  let δ := ε / (18*(h:ℝ)^2)
  have hh' : 0 < (h:ℝ) := by exact_mod_cast hh
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hconv δ hδ] with Q hQ
  have hpieces : ∀ᶠ X : ℕ in atTop, ∀ p ∈ range h ×ˢ range h,
      (∑ n ∈ Ico X (2*X), (cent (n-(p.1+p.2)) / (n:ℝ) - model Q (n-(p.1+p.2)))^2) ≤
        (18*δ) * (X:ℝ) :=
    (eventually_all_finset _).mpr (fun p _ => transfer_piece Q (p.1+p.2) δ hδ hQ)
  filter_upwards [hpieces, eventually_ge_atTop (2*h)] with X hp hX
  calc
    _ ≤ ∑ n ∈ Ico X (2*X), ∑ p ∈ range h ×ˢ range h,
        (cent (n-(p.1+p.2)) / (n:ℝ) - model Q (n-(p.1+p.2)))^2 :=
      sum_le_sum (fun n hn => transfer_layer Q h n hh (hX.trans (mem_Ico.mp hn).1))
    _ ≤ ∑ _p ∈ range h ×ˢ range h, (18*δ) * (X:ℝ) := by
      rw [sum_comm]
      exact sum_le_sum hp
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_product, card_range, Nat.cast_mul]
      unfold δ
      field_simp

end AM99
end

section
noncomputable section
namespace AM99
open Filter Topology Finset
open scoped Classical

private lemma spec_avg_zero (z : ℂ) (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    Tendsto (fun X : ℕ => (∑ n ∈ Ico X (2*X), z^n)/(X:ℂ)) atTop (𝓝 0) := by
  apply squeeze_zero_norm (a := fun X : ℕ => (2 / ‖z-1‖) * (X:ℝ)⁻¹)
  · intro X
    have hX : 2*X-X = X := by omega
    rw [norm_div, Complex.norm_natCast, sum_Ico_eq_sum_range, hX]
    simp_rw [pow_add]
    rw [← Finset.mul_sum, geom_sum_eq hne, norm_mul, norm_pow, hz, one_pow, one_mul, norm_div]
    rw [← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    simpa only [norm_pow, hz, one_pow, norm_one, one_add_one_eq_two] using norm_sub_le (z^X) 1
  · have hh := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_apply, mul_zero] using Tendsto.const_mul (2 / ‖z-1‖) hh

private lemma spec_avg_one :
    Tendsto (fun X : ℕ => (∑ n ∈ Ico X (2*X), (1:ℂ)^n)/(X:ℂ)) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with X hX
  have hn : (X:ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hXX : 2*X-X = X := by omega
  simp [hXX, hn]

private lemma spec_unit (z : ℂ) (hz : ‖z‖ = 1) : z * star z = 1 := by
  change z * (starRingEnd ℂ) z = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

private lemma spec_unit_ratio (z w : ℂ) (_hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hne : z ≠ w) :
    z * star w ≠ 1 := by
  intro h
  apply hne
  calc
    z = z * (star w * w) := by rw [mul_comm (star w), spec_unit w hw, mul_one]
    _ = w := by rw [← mul_assoc, h, one_mul]

private lemma spec_finite {ι : Type} (I : Finset ι) (z u v : ι → ℂ)
    (hz : ∀ i ∈ I, ‖z i‖ = 1)
    (hd : ∀ i ∈ I, ∀ j ∈ I, z i = z j → i = j) :
    Tendsto (fun X : ℕ => (∑ n ∈ Ico X (2*X),
      (∑ i ∈ I, u i * (z i)^n) * star (∑ j ∈ I, v j * (z j)^n))/(X:ℂ))
      atTop (𝓝 (∑ i ∈ I, u i * star (v i))) := by
  classical
  let avg (i j : ι) (X : ℕ) := (∑ n ∈ Ico X (2*X), (z i * star (z j))^n)/(X:ℂ)
  have ha (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) :
      Tendsto (avg i j) atTop (𝓝 (if i=j then 1 else 0)) := by
    by_cases he : i=j
    · subst j
      simpa only [ite_true, avg, spec_unit _ (hz i hi)] using spec_avg_one
    · have hs : ‖z i * star (z j)‖ = 1 := by rw [norm_mul,norm_star,hz i hi,hz j hj,one_mul]
      simpa only [ite_eq_right he, avg] using
        spec_avg_zero _ hs (spec_unit_ratio _ _ (hz i hi) (hz j hj) (fun heq => he (hd i hi j hj heq)))
  have ht := tendsto_finsetSum I (fun i hi => tendsto_finsetSum I (fun j hj =>
    Tendsto.const_mul (u i * star (v j)) (ha i hi j hj)))
  have hl : (∑ i ∈ I, ∑ j ∈ I, (u i * star (v j)) * (if i=j then 1 else 0)) =
      ∑ i ∈ I, u i * star (v i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp
    · intro j _ hne
      simp [Ne.symm hne]
  rw [hl] at ht
  apply ht.congr'
  apply Filter.Eventually.of_forall
  intro X
  have he (n : ℕ) : (∑ i ∈ I, u i * (z i)^n) * star (∑ j ∈ I, v j * (z j)^n) =
      ∑ i ∈ I, ∑ j ∈ I, (u i * star (v j)) * (z i * star (z j))^n := by
    change (∑ i ∈ I, u i * (z i)^n) * (starRingEnd ℂ) (∑ j ∈ I, v j * (z j)^n) = _
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [map_mul, map_pow, starRingEnd_apply, mul_pow]
    ring
  unfold avg
  simp_rw [he, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
  simp_rw [Finset.sum_comm (s := I) (t := Ico X (2*X))]

private lemma spec_phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  unfold phase
  simp [Complex.norm_exp, Complex.mul_re]

private lemma spec_phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma spec_phase_pow (x : ℝ) (n : ℕ) : phase ((n:ℝ)*x) = (phase x)^n := by
  induction n with
  | zero => simp [phase]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul, spec_phase_add, ih]

private lemma spec_phase_inj {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1)
    (h : phase x = phase y) : x = y := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hh := congrArg Complex.im hn
  simp [Complex.mul_im, Complex.mul_re] at hh
  have hw : (2*Real.pi) * x = (2*Real.pi) * (y+(n:ℝ)) := by
    linarith only [hh]
  have he := (mul_left_cancel₀ (show 2*Real.pi ≠ 0 by positivity) hw)
  have hn1 : (n:ℝ) < 1 := by linarith only [he, hx1, hy0]
  have hn0 : (-1:ℝ) < n := by linarith only [he, hy1, hx0]
  have hni1 : n < 1 := by exact_mod_cast hn1
  have hni0 : -1 < n := by exact_mod_cast hn0
  have hzero : n = 0 := by omega
  simpa only [hzero, Int.cast_zero, add_zero] using he

private def specIndex (Q : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Icc 2 Q).sigma (fun q => (range q).filter (fun a => a.Coprime q))

private def specFreq (u : Σ _ : ℕ, ℕ) : ℝ := (u.2:ℝ)/u.1

private def specRaw (u : Σ _ : ℕ, ℕ) : ℂ :=
  if Squarefree u.1 then 1 / (u.1.totient:ℂ)^2 else 0

private def specWeight (h : ℕ) (u : Σ _ : ℕ, ℕ) : ℂ :=
  specRaw u * B h (specFreq u)

private lemma spec_index_bounds {Q : ℕ} {u : Σ _ : ℕ, ℕ} (hu : u ∈ specIndex Q) :
    2 ≤ u.1 ∧ u.2 < u.1 ∧ u.2.Coprime u.1 := by
  have h := mem_sigma.mp hu
  exact ⟨(mem_Icc.mp h.1).1, mem_range.mp (mem_filter.mp h.2).1, (mem_filter.mp h.2).2⟩

private lemma spec_index_inj (Q : ℕ) :
    ∀ i ∈ specIndex Q, ∀ j ∈ specIndex Q,
      phase (specFreq i) = phase (specFreq j) → i = j := by
  rintro ⟨q,a⟩ hi ⟨r,b⟩ hj he
  obtain ⟨hq, haq, hca⟩ := spec_index_bounds hi
  obtain ⟨hr, hbr, hcb⟩ := spec_index_bounds hj
  change 2 ≤ q at hq
  change 2 ≤ r at hr
  have hQr : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hRr : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have haf : (a:ℝ)/q < 1 := (div_lt_one hQr).2 (Nat.cast_lt.mpr haq)
  have hbf : (b:ℝ)/r < 1 := (div_lt_one hRr).2 (Nat.cast_lt.mpr hbr)
  have hfrac : (a:ℝ)/q = (b:ℝ)/r :=
    spec_phase_inj (by positivity) haf (by positivity) hbf he
  have hc : a*r = b*q := by
    exact_mod_cast (div_eq_div_iff hQr.ne' hRr.ne').mp hfrac
  have hd1 : q ∣ r := hca.symm.dvd_of_dvd_mul_left (hc.symm ▸ dvd_mul_left q b)
  have hd2 : r ∣ q := hcb.symm.dvd_of_dvd_mul_left (hc ▸ dvd_mul_left r a)
  have hqr := Nat.dvd_antisymm hd1 hd2
  subst r
  congr
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) hc

private lemma spec_model_complex
    (ram_real : ∀ q n : ℕ, 0 < q → ((ram q n).re : ℂ) = ram q n)
    (Q n : ℕ) :
    (model Q n:ℂ) =
      ∑ u ∈ specIndex Q, specRaw u * phase ((n:ℝ)*specFreq u) := by
  unfold model specIndex
  rw [Complex.ofReal_sum, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro q hq
  have hq0 : 0 < q := by have := (mem_Icc.mp hq).1; omega
  by_cases hs : Squarefree q
  · simp only [cf, specRaw, specFreq, hs, ite_true, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_natCast, ram_real q n hq0]
    rw [ram, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    rw [mul_div_assoc]
    ring
  · simp [cf, specRaw, hs]

private lemma spec_e (i : ℕ) (x : ℝ) :
    phase (-(i:ℝ)*x) = e (-2*Real.pi*i*x) := by
  unfold phase e
  congr 1
  push_cast
  ring

private lemma spec_sm_complex
    (ram_real : ∀ q n : ℕ, 0 < q → ((ram q n).re : ℂ) = ram q n)
    (Q h n : ℕ) (hn : 2*h ≤ n) :
    (sm (model Q) h n:ℂ) =
      ∑ u ∈ specIndex Q, specWeight h u * (phase (specFreq u))^n := by
  unfold sm
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  simp_rw [Complex.ofReal_sum, spec_model_complex ram_real]
  simp_rw [Finset.sum_comm (s := range h) (t := specIndex Q)]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro u _
  let x := specFreq u
  let E (i : ℕ) := e (-2*Real.pi*i*x)
  let W := specRaw u * (phase x)^n
  have he (i j : ℕ) (hi : i ∈ range h) (hj : j ∈ range h) :
      specRaw u * phase (((n-i-j:ℕ):ℝ)*x) = W * (E i*E j) := by
    have hhi := mem_range.mp hi
    have hhj := mem_range.mp hj
    rw [Nat.cast_sub (by omega : j ≤ n-i), Nat.cast_sub (by omega : i ≤ n)]
    rw [show ((n:ℝ)-i-j)*x = (n:ℝ)*x + (-(i:ℝ)*x + -(j:ℝ)*x) by ring]
    rw [spec_phase_add, spec_phase_add, spec_phase_pow, spec_e, spec_e]
    unfold W E
    ring
  have hh :
      (∑ i ∈ range h, ∑ j ∈ range h, W * (E i * E j)) =
        W * (∑ j ∈ range h, E j)^2 := by
    rw [pow_two, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hn' : (∑ i ∈ range h, ∑ j ∈ range h,
      specRaw u * phase (((n-i-j:ℕ):ℝ)*x)) =
      ∑ i ∈ range h, ∑ j ∈ range h, W * (E i * E j) :=
    Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => he i j hi hj))
  change ((∑ i ∈ range h, ∑ j ∈ range h,
      specRaw u * phase (((n-i-j:ℕ):ℝ)*x)) / (2*(h:ℂ))) =
        specWeight h u * (phase x)^n
  rw [hn', hh]
  unfold W E specWeight B x
  ring

private lemma spec_re_sum {ι : Type} (I : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ I, f i).re = ∑ i ∈ I, (f i).re := map_sum Complex.reAddGroupHom f I

private lemma spec_diag (h k Q : ℕ) :
    (∑ u ∈ specIndex Q, specWeight h u * star (specWeight k u)).re =
      ∑ q ∈ Icc 2 Q, D h k q := by
  unfold specIndex
  rw [Finset.sum_sigma, spec_re_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hq2 := (mem_Icc.mp hq).1
  by_cases hs : Squarefree q
  · simp only [D, hq2, hs, and_self, ite_true]
    rw [spec_re_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    have he : specWeight h ⟨q,a⟩ * star (specWeight k ⟨q,a⟩) =
        (B h ((a:ℝ)/q) * star (B k ((a:ℝ)/q))) / ((q.totient : ℂ)^4) := by
      have hc : (q.totient:ℂ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < q)).ne'
      simp only [specWeight, specRaw, specFreq, hs, ite_true, star_mul, star_div₀,
        star_one, star_pow, star_natCast]
      field_simp
    rw [he, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.div_ofReal_re]
  · simp [D, hq2, hs, specWeight, specRaw]

theorem spectral
    (ram_real : ∀ q n : ℕ, 0 < q → ((ram q n).re : ℂ) = ram q n)
    (h k Q : ℕ) (_hh : 0 < h) (_hk : 0 < k) :
    Tendsto (fun X : ℕ => (∑ n ∈ Ico X (2*X), sm (model Q) h n * sm (model Q) k n)/(X:ℝ))
      atTop (𝓝 (∑ q ∈ Icc 2 Q, D h k q)) := by
  let Y := specIndex Q
  let W (i : Σ _ : ℕ, ℕ) := phase (specFreq i)
  let p (t n : ℕ) := ∑ i ∈ Y, specWeight t i * W i ^ n
  have hg := spec_finite Y W (specWeight h) (specWeight k) (fun i _ => spec_phase_norm _)
    (spec_index_inj Q)
  have hc := (Complex.continuous_re.continuousAt.tendsto).comp hg
  change Tendsto (fun X : ℕ => ((∑ n ∈ Ico X (2*X), p h n * star (p k n))/(X:ℂ)).re)
    atTop (𝓝 ((∑ i ∈ Y, specWeight h i * star (specWeight k i)).re)) at hc
  have hd : (∑ i ∈ Y, specWeight h i * star (specWeight k i)).re =
      ∑ q ∈ Icc 2 Q, D h k q := spec_diag h k Q
  rw [hd] at hc
  apply hc.congr'
  filter_upwards [eventually_ge_atTop (2*h+2*k)] with X hX
  rw [Complex.div_natCast_re, spec_re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have hXn := (mem_Ico.mp hn).1
  have hh : p h n = (sm (model Q) h n:ℂ) :=
    (spec_sm_complex ram_real Q h n (by omega)).symm
  have hk : p k n = (sm (model Q) k n:ℂ) :=
    (spec_sm_complex ram_real Q k n (by omega)).symm
  simp [hh,hk]

private lemma spec_e_norm (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  simp [Complex.norm_exp, Complex.mul_re]

private lemma spec_B_norm (h : ℕ) (hh : 0 < h) (x : ℝ) : ‖B h x‖ ≤ (h:ℝ)/2 := by
  have hs : ‖∑ j ∈ range h, e (-2*Real.pi*j*x)‖ ≤ (h:ℝ) := by
    simpa only [spec_e_norm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using
      norm_sum_le (range h) (fun j => e (-2*Real.pi*j*x))
  have hhr : (h:ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  rw [B, norm_div, norm_pow, norm_mul, Complex.norm_natCast]
  norm_num only [Complex.norm_ofNat]
  calc
    _ ≤ (h:ℝ)^2/(2*(h:ℝ)) := by gcongr
    _ = _ := by field_simp

theorem summable_D (h k : ℕ) (hh : 0 < h) (hk : 0 < k)
    (hp : Summable (fun q : ℕ => (1:ℝ)/(q.totient:ℝ)^3)) : Summable (D h k) := by
  refine (hp.mul_left (((h:ℝ)/2)*((k:ℝ)/2))).of_norm_bounded ?_
  intro q
  by_cases hq : 2 ≤ q ∧ Squarefree q
  · have hq0 : 0 < q := by have := hq.1; omega
    have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
    let I := (range q).filter (fun a => a.Coprime q)
    let F (a : ℕ) := (B h ((a:ℝ)/q)*star (B k ((a:ℝ)/q))).re
    have hcard : I.card = q.totient := by
      rw [Nat.totient_eq_card_coprime]
      congr
      ext i
      simp only [I, mem_filter]
      exact and_congr_right' (Nat.coprime_comm)
    have hf (a : ℕ) : |F a| ≤ ((h:ℝ)/2)*((k:ℝ)/2) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_star]
      exact mul_le_mul (spec_B_norm h hh _) (spec_B_norm k hk _) (norm_nonneg _) (by positivity)
    have hn : |∑ a ∈ I, F a| ≤ (q.totient:ℝ)*(((h:ℝ)/2)*((k:ℝ)/2)) := by
      refine (Finset.abs_sum_le_sum_abs F I).trans ?_
      simpa only [Finset.sum_const, nsmul_eq_mul, hcard] using
        (Finset.sum_le_sum (s := I) (fun a _ => hf a))
    rw [Real.norm_eq_abs, D, ite_eq_left hq, abs_div, abs_of_nonneg (pow_nonneg ht.le _)]
    calc
      _ ≤ ((q.totient:ℝ)*(((h:ℝ)/2)*((k:ℝ)/2))) / ((q.totient:ℝ)^4) :=
        div_le_div_of_nonneg_right hn (by positivity)
      _ = _ := by field_simp
  · rw [D, ite_eq_right hq, norm_zero]
    positivity


end AM99
end
end

section
noncomputable section
namespace AM99
open Filter Topology Finset
open scoped Classical

private lemma finish_cs (I : Finset ℕ) (u v : ℕ → ℝ) (A B X : ℝ)
    (hX : 0 < X) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : (∑ n ∈ I, (u n)^2) ≤ A^2*X) (hv : (∑ n ∈ I, (v n)^2) ≤ B^2*X) :
    |(∑ n ∈ I, u n*v n)/X| ≤ A*B := by
  rw [abs_div, abs_of_pos hX, div_le_iff₀ hX]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  calc
    _ ≤ (∑ n ∈ I, (u n)^2) * (∑ n ∈ I, (v n)^2) :=
      Finset.sum_mul_sq_le_sq_mul_sq I u v
    _ ≤ (A^2*X)*(B^2*X) := mul_le_mul hu hv (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by ring

private lemma finish_compare (I : Finset ℕ) (u v a b : ℕ → ℝ) (eta M X : ℝ)
    (hX : 0 < X) (he : 0 ≤ eta) (hM : 0 ≤ M)
    (hu : (∑ n ∈ I, (u n-a n)^2) ≤ eta^2*X) (hv : (∑ n ∈ I, (v n-b n)^2) ≤ eta^2*X)
    (ha : (∑ n ∈ I, (a n)^2) ≤ M^2*X) (hb : (∑ n ∈ I, (b n)^2) ≤ M^2*X) :
    |(∑ n ∈ I, u n*v n)/X - (∑ n ∈ I, a n*b n)/X| ≤ eta*eta+eta*M+M*eta := by
  let U (n : ℕ) := u n-a n
  let V (n : ℕ) := v n-b n
  have hd : (∑ n ∈ I, u n*v n)/X - (∑ n ∈ I, a n*b n)/X =
      (∑ n ∈ I, U n*V n)/X + (∑ n ∈ I, U n*b n)/X + (∑ n ∈ I, a n*V n)/X := by
    simp_rw [← add_div, ← Finset.sum_add_distrib]
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun n _ => by unfold U V; ring)
  rw [hd]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (finish_cs I U V eta eta X hX he he hu hv)
      (finish_cs I U b eta M X hX he hM hu hb))) (finish_cs I a V M eta X hX hM he ha hv))

private def finishPart (h k Q : ℕ) : ℝ := ∑ q ∈ Icc 2 Q, D h k q

private lemma finish_partT (h k : ℕ) (hs : Summable (D h k)) :
    Tendsto (finishPart h k) atTop (𝓝 (∑' q, D h k q)) := by
  have hsucc : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop.2 (fun b => (eventually_ge_atTop b).mono (fun x hx => by omega))
  apply (hs.hasSum.tendsto_sum_nat.comp hsucc).congr'
  apply Eventually.of_forall
  intro Q
  unfold finishPart
  change (∑ q ∈ range (Q+1), D h k q) = _
  symm
  apply Finset.sum_subset
  · intro q hq
    exact mem_range.mpr (by have := (mem_Icc.mp hq).2; omega)
  · intro q hq hn
    have hq' := mem_range.mp hq
    have h2 : ¬ 2 ≤ q := fun h => hn (mem_Icc.mpr ⟨h, by omega⟩)
    simp [D, h2]

private def finishSmooth (Q h k X : ℕ) : ℝ :=
  (∑ n ∈ Ico X (2*X), sm (model Q) h n * sm (model Q) k n) / (X:ℝ)

private def finishTrue (h k X : ℕ) : ℝ :=
  (∑ n ∈ Ico X (2*X), L n h*L n k/(n:ℝ)^2)/(X:ℝ)

private theorem finish_est
    (hspec : ∀ h k Q : ℕ, 0 < h → 0 < k →
      Tendsto (finishSmooth Q h k) atTop (𝓝 (finishPart h k Q)))
    (hsum : ∀ h k : ℕ, 0 < h → 0 < k → Summable (D h k))
    (htrans : ∀ h : ℕ, 0 < h → ∀ ε : ℝ, 0 < ε → ∀ᶠ Q : ℕ in atTop,
      ∀ᶠ X : ℕ in atTop,
        (∑ n ∈ Ico X (2*X), (L n h / (n:ℝ) - sm (model Q) h n)^2) ≤ ε * (X:ℝ))
    (h k : ℕ) (hh : 0 < h) (hk : 0 < k) :
    Summable (D h k) ∧ Tendsto (finishTrue h k) atTop (𝓝 (∑' q, D h k q)) := by
  refine ⟨hsum h k hh hk, Metric.tendsto_nhds.mpr ?_⟩
  intro eps heps
  let T (h k : ℕ) := ∑' q, D h k q
  let M : ℝ := |T h h|+|T k k|+2
  let eta := min 1 (eps/(12*M))
  have hm : 1 ≤ M := by
    dsimp [M]
    linarith only [abs_nonneg (T h h), abs_nonneg (T k k)]
  have hm' : 0 < M := zero_lt_one.trans_le hm
  have htmh : T h h < M-1 := by dsimp [M]; linarith [le_abs_self (T h h), abs_nonneg (T k k)]
  have htmk : T k k < M-1 := by dsimp [M]; linarith [le_abs_self (T k k), abs_nonneg (T h h)]
  have het : 0 < eta := lt_min zero_lt_one (div_pos heps (by positivity))
  have het1 : eta ≤ 1 := min_le_left _ _
  have hlet : eta * (12*M) ≤ eps := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hbudget : eta^2+eta*M+M*eta ≤ eps/4 := by
    nlinarith only [hlet, mul_nonneg het.le (sub_nonneg.mpr het1), mul_nonneg het.le (sub_nonneg.mpr hm)]
  have htH := htrans h hh (eta^2) (by positivity)
  have htK := htrans k hk (eta^2) (by positivity)
  have hpH := (finish_partT h h (hsum h h hh hh)).eventually_lt_const htmh
  have hpK := (finish_partT k k (hsum k k hk hk)).eventually_lt_const htmk
  have hpHK := Metric.tendsto_nhds.mp (finish_partT h k (hsum h k hh hk))
    (eps/4) (by positivity)
  have hQ : ∀ᶠ Q : ℕ in atTop, (∀ᶠ X : ℕ in atTop,
      (∑ n ∈ Ico X (2*X), (L n h / (n:ℝ) - sm (model Q) h n)^2) ≤ eta^2 * (X:ℝ)) ∧
      (∀ᶠ X : ℕ in atTop,
      (∑ n ∈ Ico X (2*X), (L n k / (n:ℝ) - sm (model Q) k n)^2) ≤ eta^2 * (X:ℝ)) ∧
      finishPart h h Q < M-1 ∧ finishPart k k Q < M-1 ∧ |finishPart h k Q-T h k| < eps/4 := by
    filter_upwards [htH, htK, hpH, hpK, hpHK] with Q hth htk hph hpk hphk
    exact ⟨hth, htk, hph, hpk, by simpa only [Real.dist_eq] using hphk⟩
  obtain ⟨Q,hth,htk,hph,hpk,hphk⟩ := hQ.exists
  have hsH := (hspec h h Q hh hh).eventually_lt_const (show finishPart h h Q < M by linarith)
  have hsK := (hspec k k Q hk hk).eventually_lt_const (show finishPart k k Q < M by linarith)
  have hsHK := Metric.tendsto_nhds.mp (hspec h k Q hh hk) (eps/4) (by positivity)
  filter_upwards [hth, htk, hsH, hsK, hsHK, eventually_gt_atTop (0:ℕ)] with X hthX htkX
    hsh hsk hshk hX
  have hXR : 0 < (X:ℝ) := Nat.cast_pos.mpr hX
  let I := Ico X (2*X)
  let u (n : ℕ) := L n h/(n:ℝ)
  let v (n : ℕ) := L n k/(n:ℝ)
  let a := sm (model Q) h
  let b := sm (model Q) k
  have hMM : M ≤ M^2 := by nlinarith only [mul_nonneg hm'.le (sub_nonneg.mpr hm)]
  have haX : (∑ n ∈ I, (a n)^2) ≤ M^2 * (X:ℝ) := by
    have ha' : (∑ n ∈ I, (a n)^2)/(X:ℝ) < M := by
      simpa only [finishSmooth, I, a, pow_two] using hsh
    exact ((div_lt_iff₀ hXR).mp ha').le.trans (mul_le_mul_of_nonneg_right hMM hXR.le)
  have hbX : (∑ n ∈ I, (b n)^2) ≤ M^2 * (X:ℝ) := by
    have hb' : (∑ n ∈ I, (b n)^2)/(X:ℝ) < M := by
      simpa only [finishSmooth, I, b, pow_two] using hsk
    exact ((div_lt_iff₀ hXR).mp hb').le.trans (mul_le_mul_of_nonneg_right hMM hXR.le)
  have herr := finish_compare I u v a b eta M X hXR het.le hm'.le hthX htkX haX hbX
  have heq : (∑ n ∈ I, u n*v n)/(X:ℝ) = finishTrue h k X := by
    unfold finishTrue u v I
    simp only [div_mul_div_comm, pow_two]
  rw [heq] at herr
  have herr' : |finishTrue h k X - finishSmooth Q h k X| ≤ eps/4 := herr.trans (by simpa only [pow_two] using hbudget)
  have hclose : |finishSmooth Q h k X - finishPart h k Q| < eps/4 := by
    simpa only [Real.dist_eq] using hshk
  rw [Real.dist_eq]
  change |finishTrue h k X-T h k| < eps
  calc
    _ ≤ |finishTrue h k X-finishSmooth Q h k X| +
        |finishSmooth Q h k X-finishPart h k Q| + |finishPart h k Q-T h k| := by
      calc
        _ = |(finishTrue h k X-finishSmooth Q h k X) +
              (finishSmooth Q h k X-finishPart h k Q) + (finishPart h k Q-T h k)| := by congr 1; ring
        _ ≤ |(finishTrue h k X-finishSmooth Q h k X) +
            (finishSmooth Q h k X-finishPart h k Q)| + |finishPart h k Q-T h k| :=
          abs_add_le _ _
        _ ≤ _ := add_le_add (abs_add_le _ _) le_rfl
    _ < _ := by linarith only [herr', hclose, hphk, heps]

theorem finish
    (ram_real : ∀ q n : ℕ, 0 < q → ((ram q n).re : ℂ) = ram q n)
    (hp : Summable (fun q : ℕ => (1:ℝ)/(q.totient:ℝ)^3))
    (htrans : ∀ h : ℕ, 0 < h → ∀ ε : ℝ, 0 < ε → ∀ᶠ Q : ℕ in atTop,
      ∀ᶠ X : ℕ in atTop,
        (∑ n ∈ Ico X (2*X), (L n h / (n:ℝ) - sm (model Q) h n)^2) ≤ ε * (X:ℝ))
    (h k : ℕ) (hh : 0 < h) (hk : 0 < k) :
    Summable (D h k) ∧
      Tendsto (fun X : ℕ => (∑ n ∈ Ico X (2*X), L n h*L n k/(n:ℝ)^2)/(X:ℝ))
        atTop (𝓝 (∑' q, D h k q)) :=
  finish_est (fun h k Q hh hk => spectral ram_real h k Q hh hk)
    (fun h k hh hk => summable_D h k hh hk hp) htrans h k hh hk

end AM99
end
end

theorem Conjectures.TriangleLogSaving.Am99 : (
open MeasureTheory in
open scoped Classical in
let z := fun n : ℕ => ArithmeticFunction.vonMangoldt n - (1 : ℝ)
let S := fun n : ℕ => ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 (n-a), z a * z b
let A := fun n h : ℕ => (∑ j ∈ Finset.range h, S (n-j)) / (h : ℝ)
let L := fun n h : ℕ => A n h - A n (2*h)
let e := fun u : ℝ => Complex.exp (Complex.I*u)

let B := fun (h : ℕ) (x : ℝ) =>
 ((∑ j ∈ Finset.range h, e (-2*Real.pi*j*x))^2)/(2*(h:ℂ))
∀ h k : ℕ, 0 < h → 0 < k →
 let D := fun q : ℕ => if 2 ≤ q ∧ Squarefree q then
    (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      (B h ((a:ℝ)/q)*star (B k ((a:ℝ)/q))).re)/(q.totient:ℝ)^4 else 0
 Summable D ∧ Filter.Tendsto
  (fun X : ℕ => (∑ n ∈ Finset.Ico X (2*X), L n h*L n k/(n:ℝ)^2)/(X:ℝ))
  Filter.atTop (nhds (∑' q, D q))
) := by
  exact AM99.finish AM99.ram_real AM99.summable_tot (fun h hh =>
    AM99.transfer h hh (AM99.conv_limit AM99.cut rfl AM99.cut_sep AM99.minor_limit
      (AM99.approx_limit AM99.kernel_tail AM99.cut AM99.cut_top AM99.cut_sep)))
