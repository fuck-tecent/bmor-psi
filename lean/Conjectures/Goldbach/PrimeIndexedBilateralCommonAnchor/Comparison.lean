import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.Fourier
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.Sieve

open Filter Finset
namespace BilateralAnchor
noncomputable section

theorem kernel_combo {L : ℕ} [NeZero L] {ι : Type*}
    (s : Finset ι) (a : ι → ℝ) (f : ι → ZMod L → ℝ) :
    kernelMass (fun z => ∑ i ∈ s, a i * f i z) ≤
      ∑ i ∈ s, |a i| * kernelMass (f i) := by
  have h (r : ZMod L) : ZMod.dft (fun z => ((∑ i ∈ s, a i * f i z : ℝ) : ℂ)) r =
      ∑ i ∈ s, (a i : ℂ) * ZMod.dft (fun z => (f i z : ℂ)) r := by
    simp only [ZMod.dft_apply, Complex.ofReal_sum, Complex.ofReal_mul, smul_eq_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  unfold kernelMass
  simp_rw [h, ← mul_div_assoc]
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg L)
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun r _ => ?_
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
    (norm_sum_le s fun i => (a i : ℂ) * ZMod.dft (fun z => (f i z : ℂ)) r)

theorem kernel_trunc (R k h L : ℕ) [NeZero L] (hR : 3 ≤ R)
    (A : ℝ) (ha : 0 ≤ A)
    (hd : ∀ d : ℕ, 0 < d → kernelMass (onBand h L (fun v => if d ∣ v then 1 else 0)) ≤ A) :
    kernelMass (onBand h L (truncWeight R k)) ≤ (R : ℝ)^k * R * A := by
  let S := (primesTo R).powerset.filter (fun T => T.card ≤ k)
  let a := fun T : Finset ℕ => scaleM R * (-1 : ℝ)^T.card
  let f := fun T : Finset ℕ => onBand h L (fun v => if (∏ p ∈ T, p) ∣ v then 1 else 0)
  have he : onBand h L (truncWeight R k) = fun z => ∑ T ∈ S, a T * f T z := by
    funext z
    simp only [onBand, truncWeight, S, a, f, mul_sum, ← mul_assoc]
    split <;> simp
  rw [he]
  refine (kernel_combo S a f).trans ?_
  have hs : (S.card : ℝ) ≤ (R : ℝ)^k := by exact_mod_cast subset_bound R k hR
  have hr := scaleM_bound R hR
  calc
    _ ≤ ∑ _T ∈ S, (R : ℝ) * A := by
      refine sum_le_sum fun T hT => ?_
      have hp : 0 < ∏ p ∈ T, p := prod_pos fun p h => (mem_filter.mp
        (mem_powerset.mp (mem_filter.mp hT).1 h)).2.pos
      have h₁ : |a T| ≤ R := by
        rw [show a T = scaleM R * (-1 : ℝ)^T.card by rfl, abs_mul,
          abs_of_nonneg (zero_le_one.trans hr.1), abs_pow, abs_neg, abs_one, one_pow, mul_one]
        exact hr.2
      exact mul_le_mul h₁ (hd _ hp) (kernelMass_nonneg _) (Nat.cast_nonneg _)
    _ = S.card * ((R : ℝ) * A) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hs (by positivity)

end
end BilateralAnchor

open Filter Finset
namespace BilateralAnchor
noncomputable section

private theorem rowBound (N : ℕ) (h : 36 * H N + 6 ≤ N) :
    ((rows N).card : ℝ) ≤ N := by
  exact_mod_cast (show (rows N).card ≤ N by rw [rows, Nat.card_Icc]; omega)

theorem boxSum_error (N : ℕ) (h : 36 * H N + 6 ≤ N) (f g a : ℕ → ℝ)
    (B : ℝ) (ha : ∀ x ≤ N, |a x| ≤ B) :
    |boxSum N f a a a - boxSum N g a a a| ≤
      (N : ℝ) * ((∑ v ∈ Ioc (H N) (2 * H N), |f v - g v|) * B^3) := by
  have hB := (abs_nonneg _).trans (ha 0 (Nat.zero_le _))
  unfold boxSum
  simp only [← sum_sub_distrib, ← sub_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (rowBound N h)
    (by positivity : 0 ≤ (∑ v ∈ Ioc (H N) (2 * H N), |f v - g v|) * B^3))
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun u hu => ?_
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hu
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv => ?_)
  obtain ⟨_,hv'⟩ := mem_Ioc.mp hv
  simp only [abs_mul]
  calc
    _ ≤ |f v - g v| * B * B * B :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (ha u (by omega)) (abs_nonneg _))
        (ha (N-u-6*v) (by omega)) (abs_nonneg _) (by positivity))
        (ha (N-u+6*v) (by omega)) (abs_nonneg _) (by positivity)
    _ = _ := by ring

def cubeTest (N M R : ℕ) : Prop :=
  4096 * (cap N M)^24 *
    cube8 (onBand (H N) (N+1) (fun v => w v - roughWeight R v)) ≤
      ((1 : ℝ)/64)^8 * (H N : ℝ)^4

private theorem approx_short (N M R : ℕ) (h : 36 * H N + 6 ≤ N)
    (hc : cubeTest N M R) (g a : ℕ → ℝ)
    (ht : (∑ v ∈ Ioc (H N) (2 * H N), |roughWeight R v - g v|) *
      (cap N M)^3 ≤ (H N : ℝ) / 64) (ha : ∀ x ≤ N, |a x| ≤ cap N M) :
    |boxSum N w a a a - boxSum N g a a a| ≤ (N : ℝ) * H N / 32 := by
  have h₁ : |boxSum N w a a a - boxSum N (roughWeight R) a a a| ≤ (N : ℝ) * H N / 64 := by
    have sub : boxSum N w a a a - boxSum N (roughWeight R) a a a =
        boxSum N (fun v => w v - roughWeight R v) a a a := by
      simp only [boxSum, sub_mul, sum_sub_distrib]
    rw [sub]
    apply le_of_pow_le_pow_left₀ (show 8 ≠ 0 by decide) (by positivity)
    refine (boxSum_step N h _ a a a _ ha ha ha).trans ?_
    unfold cubeTest at hc
    convert mul_le_mul_of_nonneg_left hc
      (by positivity : 0 ≤ (N : ℝ)^8 * (H N : ℝ)^4) using 1 <;> ring
  have h₂ := (boxSum_error N h (roughWeight R) g a _ ha).trans
    (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg N))
  exact (abs_sub_le _ (boxSum N (roughWeight R) a a a) _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))

theorem separated_transfer (N M R L : ℕ) [Fact L.Prime] (hL : 25 * H N < L)
    (hn : 36 * H N + 6 ≤ N) (hh : 1 ≤ H N) (hM : 3 ≤ M)
    (hc : cubeTest N M R) (g : ℕ → ℝ)
    (ht : (∑ v ∈ Ioc (H N) (2 * H N), |roughWeight R v - g v|) *
      (cap N M)^3 ≤ (H N : ℝ) / 64)
    (hl : longLoss N L g (roughWeight M) (cap N M) ≤ (N : ℝ) * H N / 32) :
    |boxSum N w (roughWeight M) (roughWeight M) (roughWeight M) - total N| ≤
      (3 : ℝ) * N * H N / 32 := by
  have hw : ∀ x ≤ N, |w x| ≤ cap N M := by
    intro x hx
    unfold w
    split
    next hp =>
      rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le))]
      exact (Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hx)).trans
        (le_max_left _ _)
    next =>
      rw [abs_zero]
      exact le_trans (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) (le_max_left _ _)
  have ha : ∀ x ≤ N, |roughWeight M x| ≤ cap N M := by
    intro x _
    rw [abs_of_nonneg (roughWeight_nonneg hM x)]
    refine le_trans ?_ (le_max_right _ _)
    unfold roughWeight
    split
    · exact le_rfl
    · exact le_trans zero_le_one (scaleM_bound _ hM).1
  have h₁ := (abs_le.mp (approx_short N M R hn hc g w ht hw))
  have h₂ := (abs_le.mp ((long_compare N L hL hn hh g _ _ hw ha).trans hl))
  have h₃ := (abs_le.mp (approx_short N M R hn hc g (roughWeight M) ht ha))
  rw [← stepSum_w]
  change |_ - boxSum N w w w w| ≤ _
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

end
end BilateralAnchor
