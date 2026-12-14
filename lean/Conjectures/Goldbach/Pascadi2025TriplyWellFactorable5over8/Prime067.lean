import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.SieveGh008
import Conjectures.Goldbach.Dyadic2kLitHighModulusSingleSmooth

-- Fixed-residue adaptation of PrimeKernel.
namespace Pascal.Prime

open Finset
open Goldbach.Dyadic2k.HighModulus (hbKernel)
open SingleSmoothHighModulus.Task3Boundary
  (L tau reciprocal_polylog sparse_moment one_le_L loss)
open SingleSmoothHighModulus.Task3.Bonferroni
  (indicator trunc pointwise_tau_remainder_of_dvd)

noncomputable section

def weightedKernel (a : ℕ) (Q : Finset ℕ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ q ∈ Q, c q * hbKernel a q n

theorem weightedKernel_le {a n H : ℕ} (ha : a < n) (hH : 1 ≤ H)
    {Q : Finset ℕ} (hQ : Q ⊆ Icc 1 H) {c : ℕ → ℝ}
    (hc : ∀ q ∈ Q, |c q| ≤ 1) :
    |weightedKernel a Q c n| ≤ tau (n-a) + L H^2 := by
  let V := Q.filter (fun q => n % q = a % q)
  have hV : V ⊆ (n-a).divisors := by
    intro q hq
    have he := (mem_filter.mp hq).2
    refine Nat.mem_divisors.mpr ⟨?_, Nat.sub_ne_zero_of_lt ha⟩
    exact (Nat.modEq_iff_dvd' ha.le).mp he.symm
  have hhit : |∑ q ∈ V, c q| ≤ tau (n-a) := by
    calc
      _ ≤ ∑ q ∈ V, |c q| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ V, (1 : ℝ) := sum_le_sum fun q hq => hc q (mem_filter.mp hq).1
      _ = V.card := by simp
      _ ≤ tau (n-a) := by
        unfold tau
        exact_mod_cast card_le_card hV
  have ht : ∑ q ∈ Q, |c q| / q.totient ≤ L H ^ 2 := by
    simpa using reciprocal_polylog H 0 hH Q c hQ (fun q hq => by simpa using hc q hq)
  simp only [weightedKernel, hbKernel, mul_sub, mul_ite, mul_one, mul_zero, ← sum_filter,
    sum_sub_distrib, ← div_eq_mul_inv]
  apply (abs_sub _ _).trans
  apply add_le_add hhit
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans ht

theorem weightedKernel_sparse {a H b : ℕ} (hH : 1 ≤ H)
    {V Q : Finset ℕ} (hV : V ⊆ Ioc a H) (hQ : Q ⊆ Icc 1 H)
    {c f : ℕ → ℝ} {W : ℝ} (hW : 0 ≤ W) (hc : ∀ q ∈ Q, |c q| ≤ 1)
    (hf : ∀ n ∈ V, |f n| ≤ W * tau n ^ b) :
    (∑ n ∈ V, |f n * weightedKernel a Q c n|) ≤
      3 * W * Real.sqrt (V.card*(H:ℝ)) * L H ^ loss b 0 := by
  let E := loss b 0
  let M := Real.sqrt (V.card*(H:ℝ))
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hL := one_le_L H hH
  have hi (j : ℕ) : (∑ n ∈ V, tau n ^ j) ≤ M * L H ^ (2^(2*j)) := by
    apply sparse_moment H j hH V id _ (Set.injOn_id _)
    intro n hn
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (hV hn)
    change n ∈ Icc 1 H
    exact mem_Icc.mpr ⟨by omega, h₂⟩
  have hs (j : ℕ) : (∑ n ∈ V, tau (n-a) ^ j) ≤ M * L H ^ (2^(2*j)) := by
    apply sparse_moment H j hH V (fun n => n-a)
    · intro n hn
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (hV hn)
      exact mem_Icc.mpr ⟨by omega, (Nat.sub_le _ _).trans h₂⟩
    · intro n hn m hm he
      have h₁ := (mem_Ioc.mp (hV hn)).1
      have h₂ := (mem_Ioc.mp (hV hm)).1
      dsimp only at he
      omega
  have hbud (x y z t : ℕ) : x ≤ x+y+z+t ∧ y ≤ x+y+z+t ∧ t+z ≤ x+y+z+t := by omega
  have he := hbud (2^(2*(2*b))) (2^(2*(2*1))) (2^1) (2^(2*b))
  have hmix : (∑ n ∈ V, tau n^b * tau (n-a)) ≤ 2*M*L H^E := by
    calc
      _ ≤ ∑ n ∈ V, (tau n^(2*b) + tau (n-a)^2) := by
        apply sum_le_sum
        intro n _
        rw [mul_comm 2 b, pow_mul]
        nlinarith only [sq_nonneg (tau n^b - tau (n-a)), sq_nonneg (tau n^b), sq_nonneg (tau (n-a))]
      _ ≤ M*L H^E + M*L H^E := by
        rw [sum_add_distrib]
        exact add_le_add ((hi _).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL he.1) hM))
          ((hs _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL he.2.1) hM))
      _ = _ := by ring
  have hbase : (∑ n ∈ V, tau n^b) * L H^2 ≤ M * L H^E := by
    calc
      _ ≤ (M*L H^(2^(2*b)))*L H^2 :=
        mul_le_mul_of_nonneg_right (hi _) (by positivity)
      _ = M*L H^(2^(2*b)+2) := by rw [pow_add]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL ?_) hM
        exact he.2.2
  calc
    _ ≤ ∑ n ∈ V, W * (tau n ^ b * tau (n-a) + tau n ^ b * L H ^ 2) := by
      apply sum_le_sum
      intro n hn
      rw [abs_mul, ← mul_add, ← mul_assoc]
      exact mul_le_mul (hf n hn) (weightedKernel_le (mem_Ioc.mp (hV hn)).1 hH hQ hc)
        (abs_nonneg _) (mul_nonneg hW (pow_nonneg (Nat.cast_nonneg _) _))
    _ = W * ((∑ n ∈ V, tau n^b*tau (n-a)) + (∑ n ∈ V, tau n^b)*L H^2) := by
      rw [← mul_sum, sum_add_distrib, sum_mul]
    _ ≤ W*(2*M*L H^E + M*L H^E) := mul_le_mul_of_nonneg_left (add_le_add hmix hbase) hW
    _ = _ := by dsimp [M, E]; ring

 
theorem rough_truncation {a H b P D A : ℕ} (hH : 1 ≤ H) (hP : P ≠ 0)
    {V Q : Finset ℕ} (hV : V ⊆ Ioc a H) (hQ : Q ⊆ Icc 1 H)
    {c f : ℕ → ℝ} {v : ℕ → ℕ} {W : ℝ} (hW : 0 ≤ W)
    (hc : ∀ q ∈ Q, |c q| ≤ 1) (hf : ∀ n ∈ V, |f n| ≤ W * tau n ^ b)
    (hv : ∀ n ∈ V, v n ∣ n) (hdepth : L H^(loss (b+2) 0 + A) ≤ (2:ℝ)^D) :
    |∑ n ∈ V, (f n * ((indicator P (v n)-trunc P D (v n):ℤ):ℝ)) *
      weightedKernel a Q c n| ≤ 3*W*H / L H^A := by
  let g := fun n => f n * ((indicator P (v n) - trunc P D (v n):ℤ):ℝ)
  have hg : ∀ n ∈ V, |g n| ≤ (W / (2:ℝ)^D)*tau n^(b+2) := by
    intro n hn
    have hn' : 0 < n := lt_of_le_of_lt (Nat.zero_le a) (mem_Ioc.mp (hV hn)).1
    have hd := pointwise_tau_remainder_of_dvd hn'.ne' (hv n hn) hP D
    dsimp [g]
    rw [abs_mul]
    refine (mul_le_mul (hf n hn) hd (abs_nonneg _)
      (mul_nonneg hW (pow_nonneg (Nat.cast_nonneg _) _))).trans_eq ?_
    unfold tau
    rw [pow_add]
    ring
  have hsub : V ⊆ Icc 1 H := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (hV hn)
    exact mem_Icc.mpr ⟨by omega, h₂⟩
  have hcard : V.card ≤ H := (card_le_card hsub).trans (by simp)
  have hsqrt : Real.sqrt (V.card*(H:ℝ)) ≤ H := by
    apply (Real.sqrt_le_left (Nat.cast_nonneg _)).mpr
    rw [sq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg _)
  have hL := one_le_L H hH
  have h₂ : (0:ℝ) < 2^D := by positivity
  apply (abs_sum_le_sum_abs _ _).trans
  refine (weightedKernel_sparse hH hV hQ (div_nonneg hW h₂.le) hc hg).trans ?_
  apply (le_div_iff₀ (pow_pos (zero_lt_one.trans_le hL) _)).mpr
  calc
    _ ≤ (3*(W/(2:ℝ)^D)*H)*L H^(loss (b+2) 0)*L H^A := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt (by positivity))
          (by positivity)) (by positivity)
    _ = (3*(W/(2:ℝ)^D)*H)*L H^(loss (b+2) 0 + A) := by rw [pow_add]; ring
    _ ≤ (3*(W/(2:ℝ)^D)*H)*(2:ℝ)^D := mul_le_mul_of_nonneg_left hdepth (by positivity)
    _ = _ := by field_simp

end

end Pascal.Prime
