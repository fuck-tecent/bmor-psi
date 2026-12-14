import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part008
import Conjectures.Goldbach.Dyadic2kLitHighModulusSingleSmooth
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPActual061
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTDispS1Final
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPLow066
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPRough056
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPCs060

section PsLibPPrime067Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Prime067
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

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

end PsLibPPrime067Scope

section PsLibPSieve062Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Sieve062
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of ZeroShift.
noncomputable section
open Finset Real
open scoped Classical
namespace DistributionSieve.High

def shiftCost (a b : ℕ) : ℕ := max (2 * 2^((a+1)*2)) (2 * 2^(b*2)) + 1

theorem rectangle_by_product (M N : ℕ) (f : ℕ → ℝ) (hf : ∀ z, 0 ≤ f z) :
    (∑ m ∈ Icc 1 (3*M), ∑ i ∈ Ioc N (2*N), f (m*i)) ≤
      ∑ z ∈ Icc 1 (6*(M*N)), (z.divisors.card:ℝ) * f z := by
  let P := Icc 1 (3*M) ×ˢ Ioc N (2*N)
  let g (x : ℕ × ℕ) := x.1*x.2
  have hsub (x : ℕ × ℕ) (hx : x ∈ P) : g x ∈ Icc 1 (6*(M*N)) := by
    obtain ⟨hm,hi⟩ := mem_product.mp hx
    obtain ⟨hm,hm'⟩ := mem_Icc.mp hm
    obtain ⟨hi,hi'⟩ := mem_Ioc.mp hi
    exact mem_Icc.mpr ⟨Nat.mul_pos hm (Nat.zero_lt_of_lt hi),
      (Nat.mul_le_mul hm' hi').trans_eq (by ring)⟩
  have heq : (∑ m ∈ Icc 1 (3*M), ∑ i ∈ Ioc N (2*N), f (m*i)) =
      ∑ x ∈ P, f (g x) := by rw [sum_product]
  rw [heq,← sum_fiberwise_of_maps_to hsub]
  apply sum_le_sum
  intro z hz
  let S := P.filter (fun x => g x = z)
  have hcard : S.card ≤ z.divisors.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro x hx
      have he := (mem_filter.mp hx).2
      exact Nat.mem_divisors.mpr ⟨he ▸ dvd_mul_right x.1 x.2,Nat.ne_of_gt (mem_Icc.mp hz).1⟩
    · intro x hx y hy he
      have hx' := mem_filter.mp hx
      have hy' := mem_filter.mp hy
      have hp : 0 < x.1 := (mem_Icc.mp (mem_product.mp hx'.1).1).1
      have h : x.1*x.2 = y.1*y.2 := hx'.2.trans hy'.2.symm
      rw [← he] at h
      exact Prod.ext he (Nat.eq_of_mul_eq_mul_left hp h)
  calc
    _ = ∑ _x ∈ S, f z := sum_congr rfl fun x hx => congrArg f (mem_filter.mp hx).2
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right
                  (Nat.cast_le.mpr hcard) (hf z)

private theorem shifted_single (k d : ℕ) {H L : ℕ} (hH : 1 ≤ H) (hl : 24576 ≤ log H)
    (hL : 0 < L) (hL' : L ≤ H) (hd : d ≤ 2) :
    (∑ z ∈ Icc 1 (6*L), ((z+d).divisors.card:ℝ)^k) ≤
      8*L * log H ^ (2 * 2^k) := by
  have hsub : (Icc 1 (6*L)).image (fun z => z+d) ⊆ Icc 1 (8*L) := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨_,_⟩ := mem_Icc.mp ha
    exact mem_Icc.mpr (by omega)
  have hlog : 1 + log (↑(8*L:ℕ):ℝ) ≤ log H ^ 2 := by
    have h₁ := log_le_log (by positivity : 0 < (↑(8*L:ℕ):ℝ))
      (Nat.cast_le.mpr (Nat.mul_le_mul_left 8 hL'))
    push_cast at h₁ ⊢
    rw [log_mul (by norm_num : (8:ℝ) ≠ 0) (by positivity : (H:ℝ) ≠ 0)] at h₁
    nlinarith only [h₁,hl,log_le_sub_one_of_pos (by norm_num : 0 < (8:ℝ))]
  refine le_trans ?_ ((divisor_moment k (by omega : 0 < 8*L)).trans ?_)
  · exact sum_le_sum_of_injOn (fun z => z+d) (fun _ _ _ _ h => Nat.add_right_cancel h)
      hsub (fun _ _ => le_rfl) (fun _ _ _ => by positivity)
  · rw [pow_mul,Nat.cast_mul,Nat.cast_ofNat]
    have hnn : 0 ≤ 1 + log (↑(8*L:ℕ):ℝ) := add_nonneg zero_le_one (log_natCast_nonneg _)
    push_cast at hnn hlog
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hlog _) (by positivity)

theorem shift_moment (a b : ℕ) {H M N : ℕ} (hH : 1 ≤ H) (hl : 24576 ≤ log H)
    (hM : 0 < M) (hN : 0 < N) (hmn : M*N ≤ H) :
    (∑ m ∈ Icc 1 (3*M), ∑ i ∈ Ioc N (2*N),
        ((m*i).divisors.card:ℝ)^a * ((m*i+2).divisors.card:ℝ)^b) ≤
      (M:ℝ)*N*log H ^ shiftCost a b := by
  let D := max (2 * 2^((a+1)*2)) (2 * 2^(b*2))
  have hl' : 1 ≤ log H := by linarith
  have hL := Nat.mul_pos hM hN
  have h₁ := (shifted_single ((a+1)*2) 0 hH hl hL hmn (by decide)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl' (le_max_left _ (2*2^(b*2)))) (by positivity))
  have h₂ := (shifted_single (b*2) 2 hH hl hL hmn (by decide)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl' (le_max_right (2*2^((a+1)*2)) _)) (by positivity))
  refine (rectangle_by_product M N
    (fun z => (z.divisors.card:ℝ)^a * ((z+2).divisors.card:ℝ)^b) (fun _ => by positivity)).trans ?_
  refine le_trans ?_ ((add_le_add h₁ h₂).trans ?_)
  · rw [← sum_add_distrib]
    apply sum_le_sum
    intro z hz
    rw [Nat.add_zero z,← mul_assoc,← pow_succ',pow_mul,pow_mul]
    nlinarith only [sq_nonneg ((z.divisors.card:ℝ)^(a+1) - ((z+2).divisors.card:ℝ)^b),
      sq_nonneg ((z.divisors.card:ℝ)^(a+1)),sq_nonneg (((z+2).divisors.card:ℝ)^b)]
  · change 8 * (↑(M*N:ℕ):ℝ) * log H ^ D + 8 * (↑(M*N:ℕ):ℝ) * log H ^ D ≤
      (M:ℝ)*N*log H ^ (D+1)
    rw [pow_succ,Nat.cast_mul]
    have p : 0 ≤ log H := zero_le_one.trans hl'
    linarith only [mul_le_mul_of_nonneg_right (by linarith : (16:ℝ) ≤ log H)
      (by positivity : 0 ≤ (M:ℝ)*N * log H ^ D)]

end DistributionSieve.High
end

end PsLibPSieve062Scope

section PsLibPActual063Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Actual063
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of ActualMoment, ActualFinal.
section SourceActualMoment

noncomputable section
open Finset Real DistributionSieve.High
open scoped Classical
namespace Pascal.Actual

theorem shifted_single (k d : ℕ) {H L : ℕ} (hH : 1 ≤ H) (hl : 24576 ≤ log H)
    (hL : 0 < L) (hL' : L ≤ H) (hk : 0 < k) :
    (∑ z ∈ Icc 1 (6*L), ((z-d).divisors.card:ℝ)^k) ≤
      8*L * log H ^ (2 * 2^k) := by
  let S := (Icc 1 (6*L)).filter (fun z => d < z)
  have heq : ∑ z ∈ S, ((z-d).divisors.card:ℝ)^k =
      ∑ z ∈ Icc 1 (6*L), ((z-d).divisors.card:ℝ)^k := by
    refine sum_subset (filter_subset _ _) fun z hz h => ?_
    have hzd : z ≤ d := not_lt.mp (fun hd => h (mem_filter.mpr ⟨hz,hd⟩))
    simp [Nat.sub_eq_zero_of_le hzd,zero_pow hk.ne']
  rw [← heq]
  have hsub : S.image (fun z => z-d) ⊆ Icc 1 (8*L) := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hda⟩ := mem_filter.mp ha
    obtain ⟨_,_⟩ := mem_Icc.mp ha
    exact mem_Icc.mpr (by omega)
  have hlog : 1 + log (↑(8*L:ℕ):ℝ) ≤ log H ^ 2 := by
    have h₁ := log_le_log (by positivity : 0 < (↑(8*L:ℕ):ℝ))
      (Nat.cast_le.mpr (Nat.mul_le_mul_left 8 hL'))
    push_cast at h₁ ⊢
    rw [log_mul (by norm_num : (8:ℝ) ≠ 0) (by positivity : (H:ℝ) ≠ 0)] at h₁
    nlinarith only [h₁,hl,log_le_sub_one_of_pos (by norm_num : 0 < (8:ℝ))]
  refine le_trans ?_ ((divisor_moment k (by omega : 0 < 8*L)).trans ?_)
  · refine sum_le_sum_of_injOn (fun z => z-d) ?_ hsub (fun _ _ => le_rfl)
      (fun _ _ _ => by positivity)
    intro x hx y hy he
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    change x-d = y-d at he
    omega
  · rw [pow_mul,Nat.cast_mul,Nat.cast_ofNat]
    have hnn : 0 ≤ 1 + log (↑(8*L:ℕ):ℝ) := add_nonneg zero_le_one (log_natCast_nonneg _)
    push_cast at hnn hlog
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hlog _) (by positivity)

theorem shift_moment (a b d : ℕ) (hb : 0 < b) {H M N : ℕ} (hH : 1 ≤ H) (hl : 24576 ≤ log H)
    (hM : 0 < M) (hN : 0 < N) (hmn : M*N ≤ H) :
    (∑ m ∈ Icc 1 (3*M), ∑ i ∈ Ioc N (2*N),
        ((m*i).divisors.card:ℝ)^a * ((m*i-d).divisors.card:ℝ)^b) ≤
      (M:ℝ)*N*log H ^ shiftCost a b := by
  let D := max (2 * 2^((a+1)*2)) (2 * 2^(b*2))
  have hl' : 1 ≤ log H := by linarith
  have hL := Nat.mul_pos hM hN
  have h₁ := (shifted_single ((a+1)*2) 0 hH hl hL hmn (by omega)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl' (le_max_left _ (2*2^(b*2)))) (by positivity))
  have h₂ := (shifted_single (b*2) d hH hl hL hmn (by omega)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl' (le_max_right (2*2^((a+1)*2)) _)) (by positivity))
  refine (rectangle_by_product M N
    (fun z => (z.divisors.card:ℝ)^a * ((z-d).divisors.card:ℝ)^b) (fun _ => by positivity)).trans ?_
  refine le_trans ?_ ((add_le_add h₁ h₂).trans ?_)
  · rw [← sum_add_distrib]
    apply sum_le_sum
    intro z hz
    rw [Nat.sub_zero z,← mul_assoc,← pow_succ',pow_mul,pow_mul]
    nlinarith only [sq_nonneg ((z.divisors.card:ℝ)^(a+1) - ((z-d).divisors.card:ℝ)^b),
      sq_nonneg ((z.divisors.card:ℝ)^(a+1)),sq_nonneg (((z-d).divisors.card:ℝ)^b)]
  · change 8 * (↑(M*N:ℕ):ℝ) * log H ^ D + 8 * (↑(M*N:ℕ):ℝ) * log H ^ D ≤
      (M:ℝ)*N*log H ^ (D+1)
    rw [pow_succ,Nat.cast_mul]
    have p : 0 ≤ log H := zero_le_one.trans hl'
    linarith only [mul_le_mul_of_nonneg_right (by linarith : (16:ℝ) ≤ log H)
      (by positivity : 0 ≤ (M:ℝ)*N * log H ^ D)]

end Pascal.Actual
end

end SourceActualMoment

section SourceActualFinal

noncomputable section
open Finset Real Filter TwinSwitch.Disp
open scoped Classical
namespace Pascal

def Actual.threshold (A J B : ℕ) := 12+DistributionSieve.High.shiftCost 13 (2*J+B+4)+1+A

lemma Actual.absorb {L m n q : ℝ} (hl : 24576 ≤ L) (hm : 0 ≤ m)
    (hq : 0 < q) (D A : ℕ) :
    2 * (3*n/(q*L^(12+D+1+A)) * L^12 * (m*n*L^D)) ≤ m*n^2/(q*L^A) := by
  have h : 0 < L := by linarith
  have hc : 6 ≤ L := by linarith
  calc
    _ = 6*(m*n^2) / (q*L^A*L) := by
      rw [pow_add L (12+D+1),pow_succ L (12+D),pow_add L 12]
      field_simp
      ring
    _ ≤ L*(m*n^2) / (q*L^A*L) := by gcongr
    _ = _ := by field_simp

theorem actual_error (A J B : ℕ) {a : ℕ} (ha : 0 < a) {η : ℝ} (hη : 0 < η) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ᶠ H : ℕ in atTop,
    ∀ M N Q R S : ℕ, 0 < M → M*N ≤ H → 0 < Q → (Q:ℝ)*(H:ℝ)^η ≤ N →
    ∀ {ι : Type} [DecidableEq ι] (I : Finset ι) (mods : ι → Finset ℕ),
    (∀ b ∈ I, mods b ⊆ Icc Q (2*Q)) →
    (∀ b ∈ I, ∀ q ∈ mods b, q.Coprime a) →
    (∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B) →
    ∀ (β : ι → ℕ → ℂ) (F : ℕ → ℝ), (∀ b ∈ I, ColumnWeight H R S J K (β b)) →
    (∀ b ∈ I, ∀ t ∈ bulkT R S, β b t ≠ 0 → t.Coprime a) → ShortWeight H N K F →
    (∑ b ∈ I, ∑ q ∈ mods b,
      ‖smooth M (count a N (bulkT R S) (β b) F q) (count a N (bulkT R S) (β b) F q) -
        weightedPairs N (bulkT R S) (β b) F q (pairCount a M)‖) ≤
        (M:ℝ)*(N:ℝ)^2/(Q*log H ^ A) := by
  let D := DistributionSieve.High.shiftCost 13 (2*J+B+4)
  let K₀ := Actual.threshold A J B
  refine ⟨K₀,?_⟩
  intro K hK
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (24576:ℝ),
    ((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (a:ℝ),
    log_le_power K₀ η hη] with H hH hl hpow hb
  change 24576 ≤ log H at hl
  change (a:ℝ) ≤ (H:ℝ)^η at hpow
  rw [Real.rpow_natCast] at hb
  intro M N Q R S hM hmn hQ hgeom ι _ I mods hW hq hmult β F hβ hat hF
  have haN : a ≤ N := Nat.cast_le.mp (hpow.trans ((le_mul_of_one_le_left (by positivity)
    (Nat.one_le_cast.mpr hQ)).trans hgeom))
  have hN := ha.trans_le haN
  have hl₁ : 1 ≤ log H := by linarith
  have hl' : 0 < log H := zero_lt_one.trans_le hl₁
  have hw : 0 < log H ^ K₀ := by positivity
  have hf : log H ^ K₀ ≤ log H ^ K := pow_le_pow_right₀ hl₁ hK
  have hr := Actual.shift_moment 13 (2*J+B+4) a (by omega) hH hl hM hN hmn
  exact (Actual.all_moduli (M:=M) I mods hW hq hmult β F hβ hat hF hf hN haN hQ hw
    ((mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg Q)).trans hgeom)).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (by positivity))
      (by norm_num)).trans (Actual.absorb hl (Nat.cast_nonneg _) (Nat.cast_pos.mpr hQ) D A))

end Pascal
end

end SourceActualFinal

end PsLibPActual063Scope

section PsLibPLow068Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Low068
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of LowWeighted, LowFinal.
section SourceLowWeighted

open Finset Filter Goldbach.Dyadic2k.HighModulus
open SingleSmoothHighModulus.Task3Boundary (L tau reciprocal_polylog sparse_moment one_le_L)
open scoped Classical

namespace Pascal.Low

noncomputable section

private theorem tau_dvd_le {d n : ℕ} (hn : 0 < n) (h : d ∣ n) : tau d ≤ tau n := by
  unfold tau
  exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hn.ne' h)

private theorem kernel_sum {a H n : ℕ} (hH : 1 ≤ H) (ha : a < n)
    (Q : Finset ℕ) (hQ : Q ⊆ Icc 1 H) (J : ℕ) :
    ∑ q ∈ Q, tau q^J * |hbKernel a q n| ≤
      tau (n-a)^(J+1) + (J+1:ℝ)*L H^(2^(J+1)) := by
  have hn₀ := Nat.sub_pos_of_lt ha
  let V := Q.filter (fun q => n % q = a % q)
  have hV : V ⊆ (n-a).divisors := by
    intro q hq
    exact Nat.mem_divisors.mpr ⟨(Nat.modEq_iff_dvd' ha.le).mp (mem_filter.mp hq).2.symm, hn₀.ne'⟩
  have hsum : ∑ q ∈ V, tau q^J ≤ tau (n-a)^(J+1) := by
    calc
      _ ≤ ∑ _q ∈ V, tau (n-a)^J := by
        exact sum_le_sum fun q hq => pow_le_pow_left₀ (by unfold tau; positivity)
          (tau_dvd_le hn₀ (Nat.dvd_of_mem_divisors (hV hq))) J
      _ = (V.card:ℝ) * tau (n-a)^J := by simp
      _ ≤ _ := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right (by unfold tau; exact_mod_cast card_le_card hV) (by unfold tau; positivity)
  have hr := reciprocal_polylog H J hH Q (fun q => tau q^J) hQ (by
    intro q hq
    have hg : 0 ≤ tau q^J := by unfold tau; positivity
    rw [abs_of_nonneg hg]
    exact le_mul_of_one_le_left hg (by linarith [Nat.cast_nonneg (α:=ℝ) J]))
  have hτ (q : ℕ) : 0 ≤ tau q^J := by unfold tau; positivity
  simp only [abs_of_nonneg (hτ _)] at hr
  calc
    _ ≤ (∑ q ∈ Q, if n % q = a % q then tau q^J else 0) +
        ∑ q ∈ Q, tau q^J/q.totient := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro q _
      have ht : 0 ≤ tau q^J := by unfold tau; positivity
      have hi : 0 ≤ (q.totient:ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      let u : ℝ := if n % q = a % q then 1 else 0
      let v : ℝ := if n.Coprime q then (q.totient:ℝ)⁻¹ else 0
      have hu : 0 ≤ u := by unfold u; split_ifs <;> positivity
      have hv : 0 ≤ v := by unfold v; split_ifs <;> positivity
      have hvl : v ≤ (q.totient:ℝ)⁻¹ := by unfold v; split_ifs <;> linarith
      change tau q^J * |u-v| ≤ _
      calc
        _ ≤ tau q^J * (u+v) := mul_le_mul_of_nonneg_left
          (by simpa only [abs_of_nonneg hu,abs_of_nonneg hv] using abs_sub u v) ht
        _ ≤ tau q^J * (u+(q.totient:ℝ)⁻¹) := mul_le_mul_of_nonneg_left (add_le_add_right hvl _) ht
        _ = _ := by unfold u; split_ifs <;> simp [div_eq_mul_inv, mul_add]
    _ ≤ _ := by
      rw [← sum_filter]
      exact add_le_add hsum hr

private theorem fibre_product {M N H : ℕ} (hMN : M*N ≤ H) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    (∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N), g (m*n)) ≤
      ∑ n ∈ Icc 1 (4*H), tau n * g n := by
  let V := (Ioc M (2*M)) ×ˢ (Ioc N (2*N))
  let z (p : ℕ × ℕ) := p.1*p.2
  have hz : ∀ p ∈ V, z p ∈ Icc 1 (4*H) := by
    intro p hp
    obtain ⟨hm,hn⟩ := mem_product.mp hp
    refine mem_Icc.mpr ⟨Nat.mul_pos (hM.trans (mem_Ioc.mp hm).1.le)
      (hN.trans (mem_Ioc.mp hn).1.le), ?_⟩
    exact (Nat.mul_le_mul (mem_Ioc.mp hm).2 (mem_Ioc.mp hn).2).trans
      (by rw [show 2*M*(2*N) = 4*(M*N) by ring]; omega)
  have hc (n : ℕ) (hn : n ∈ Icc 1 (4*H)) :
      (V.filter (fun p => z p = n)).card ≤ n.divisors.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact Nat.mem_divisors.mpr ⟨⟨p.2,(mem_filter.mp hp).2.symm⟩,(Nat.ne_of_gt (mem_Icc.mp hn).1)⟩
    · intro p hp p' hp' he
      have hm := mem_product.mp (mem_filter.mp hp).1
      have hpos : 0 < p.1 := hM.trans (mem_Ioc.mp hm.1).1.le
      have hmul : p.1*p.2 = p.1*p'.2 := by
        change p.1 = p'.1 at he
        have hz' := (mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm
        change p.1*p.2 = p'.1*p'.2 at hz'
        rwa [← he] at hz' 
      exact Prod.ext he (Nat.eq_of_mul_eq_mul_left hpos hmul)
  have he : (∑ p ∈ V, g (z p)) = ∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N), g (m*n) := by
    dsimp only [V,z]
    rw [sum_product]
  rw [← he]
  rw [← sum_fiberwise_of_maps_to' hz g]
  apply sum_le_sum
  intro n hn
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by unfold tau; exact_mod_cast hc n hn) (hg n)

def coarseMoments (J : ℕ) : ℕ :=
  2^(2*26) + 2^(2*(2*(J+1))) + 2^(J+1) + 2^(2*13)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem weighted_rectangle_trivial {a H M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : M*N ≤ H)
    (ha : a < M*N) (hl : 1 ≤ Real.log H) (Q : Finset ℕ) (hQ : Q ⊆ Icc 1 H)
    (J : ℕ) (B F : ℕ → ℝ)
    (hB : ∀ m ∈ Ioc M (2*M), |B m| ≤ (Real.log H*tau m)^6)
    (hF : ∀ n ∈ Ioc N (2*N), |F n| ≤ (Real.log H*tau n)^6) :
    ∑ q ∈ Q, tau q^J * |Pascal.Prime.rectangle a q M N B F| ≤
      (12*(J+1:ℝ))*H*(L (4*H))^(12 + coarseMoments J) := by
  let Y := 4*H
  let ℓ := Real.log H
  let C := (J+1:ℝ)*L Y^(2^(J+1))
  let T := (Icc 1 Y).filter (fun n => a < n)
  let E := coarseMoments J
  have hH : 1 ≤ H := (Nat.mul_pos hM hN).trans_le hMN
  have hY : 1 ≤ Y := by dsimp [Y]; omega
  have hL := one_le_L Y hY
  have hlog : ℓ ≤ L Y := by
    unfold L
    have hH₀ : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
    have h := Real.log_le_log hH₀ (show (H:ℝ) ≤ (Y:ℝ) by dsimp [Y]; push_cast; linarith)
    linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let g (n : ℕ) := if a < n then ℓ^12 * tau n^12 * (tau (n-a)^(J+1)+C) else 0
  have hgn (n : ℕ) : 0 ≤ g n := by unfold g tau; split_ifs <;> positivity
  have hpoint (m n : ℕ) (hm : m ∈ Ioc M (2*M)) (hn : n ∈ Ioc N (2*N)) :
      |B m| * |F n| * (∑ q ∈ Q, tau q^J * |hbKernel a q (m*n)|) ≤ g (m*n) := by
    have hmn : a < m*n := ha.trans_le (Nat.mul_le_mul (mem_Ioc.mp hm).1.le (mem_Ioc.mp hn).1.le)
    have hpos : 0 < m*n := (Nat.zero_le a).trans_lt hmn
    have hd₁ := tau_dvd_le hpos (dvd_mul_right m n)
    have hd₂ := tau_dvd_le hpos (dvd_mul_left n m)
    have hh : |B m| * |F n| ≤ ℓ^12 * tau (m*n)^12 := by
      calc
        _ ≤ (ℓ*tau (m*n))^6 * (ℓ*tau (m*n))^6 := by
          have h₁ := hB m hm
          have h₂ := hF n hn
          have htn (c : ℕ) : 0 ≤ tau c := by unfold tau; positivity
          have hℓ : 0 ≤ ℓ := zero_le_one.trans hl
          exact mul_le_mul (h₁.trans (pow_le_pow_left₀ (mul_nonneg hℓ (htn m))
            (mul_le_mul_of_nonneg_left hd₁ hℓ) 6))
            (h₂.trans (pow_le_pow_left₀ (mul_nonneg hℓ (htn n))
              (mul_le_mul_of_nonneg_left hd₂ hℓ) 6)) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have h := kernel_sum hY hmn Q (hQ.trans (Icc_subset_Icc le_rfl (by dsimp [Y]; omega))) J
    change _ ≤ _ at h
    simpa only [g, ite_eq_left hmn, C] using mul_le_mul hh h
      (sum_nonneg fun _ _ => mul_nonneg (by unfold tau; positivity) (abs_nonneg _))
      (by unfold tau; positivity)
  have hstart :
      (∑ q ∈ Q, tau q^J * |Pascal.Prime.rectangle a q M N B F|) ≤
        ∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N), g (m*n) := by
    unfold Pascal.Prime.rectangle
    calc
      _ ≤ ∑ q ∈ Q, tau q^J * (∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N),
          |B m| * |F n| * |hbKernel a q (m*n)|) := by
        apply sum_le_sum
        intro q _
        apply mul_le_mul_of_nonneg_left _ (by unfold tau; positivity)
        apply (abs_sum_le_sum_abs _ _).trans
        exact sum_le_sum fun m _ => (abs_sum_le_sum_abs _ _).trans_eq
          (sum_congr rfl fun _ _ => by rw [abs_mul,abs_mul])
      _ = ∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N),
          |B m| * |F n| * (∑ q ∈ Q, tau q^J* |hbKernel a q (m*n)|) := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => by
          rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ ≤ _ := sum_le_sum fun m hm => sum_le_sum fun n hn => hpoint m n hm hn
  have hgeom := hstart.trans (fibre_product hMN hM hN g hgn)
  have hgroup : (∑ n ∈ Icc 1 Y, tau n*g n) =
      ℓ^12 * ∑ n ∈ T, (tau n^13 * tau (n-a)^(J+1) + C*tau n^13) := by
    rw [mul_sum,sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases h : a < n <;> simp [g,h]; ring
  have hcard : (T.card:ℝ) ≤ Y := by
    exact_mod_cast (card_filter_le _ _).trans_eq (by simp)
  have hroot : Real.sqrt (T.card*(Y:ℝ)) ≤ Y := by
    apply (Real.sqrt_le_left (Nat.cast_nonneg Y)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg (α:=ℝ) Y)]
  have hself (e : ℕ) : ∑ n ∈ T, tau n^e ≤ (Y:ℝ)*L Y^(2^(2*e)) :=
    (sparse_moment Y e hY T id (fun _ hn => (mem_filter.mp hn).1) (Set.injOn_id _)).trans
      (mul_le_mul_of_nonneg_right hroot (by positivity))
  have href (e : ℕ) : ∑ n ∈ T, tau (n-a)^e ≤ (Y:ℝ)*L Y^(2^(2*e)) := by
    apply (sparse_moment Y e hY T (fun n => n-a) ?_ ?_).trans
      (mul_le_mul_of_nonneg_right hroot (by positivity))
    · intro n hn
      obtain ⟨hi,ha'⟩ := mem_filter.mp hn
      exact mem_Icc.mpr ⟨by omega,(Nat.sub_le _ _).trans (mem_Icc.mp hi).2⟩
    · intro m hm n hn he
      have h₁ := (mem_filter.mp hm).2
      have h₂ := (mem_filter.mp hn).2
      dsimp only at he
      omega
  have hmul : (∑ n ∈ T, tau n^13*tau (n-a)^(J+1)) ≤ 2*(Y:ℝ)*L Y^E := by
    calc
      _ ≤ ∑ n ∈ T, (tau n^26 + tau (n-a)^(2*(J+1))) := by
        apply sum_le_sum
        intro n _
        rw [show (26:ℕ)=13*2 by decide, mul_comm 2 (J+1),pow_mul,pow_mul]
        nlinarith only [sq_nonneg (tau n^13-tau (n-a)^(J+1))]
      _ ≤ _ := by
        rw [sum_add_distrib]
        have h₁ : 2^(2*26) ≤ E := by
          unfold E coarseMoments
          exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
        have h₂ : 2^(2*(2*(J+1))) ≤ E := by
          unfold E coarseMoments
          exact (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
        have hs₁ := (hself 26).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL h₁) (by positivity))
        have hs₂ := (href (2*(J+1))).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL h₂) (by positivity))
        exact (add_le_add hs₁ hs₂).trans_eq (by ring)
  have hbase : ∑ n ∈ T, C*tau n^13 ≤ (J+1:ℝ)*Y*L Y^E := by
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (hself 13) hC).trans ?_
    calc
      _ = (J+1:ℝ)*Y*L Y^(2^(J+1)+2^(2*13)) := by dsimp [C]; rw [pow_add]; ring
      _ ≤ _ := by
        have hp : 2^(J+1)+2^(2*13) ≤ E := by
          unfold E coarseMoments
          apply Nat.add_le_add_right
          exact Nat.le_add_left _ _
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hp) (by positivity)
  calc
    _ ≤ ℓ^12 * ∑ n ∈ T, (tau n^13*tau (n-a)^(J+1) + C*tau n^13) := hgeom.trans_eq hgroup
    _ ≤ ℓ^12 * (2*(Y:ℝ)*L Y^E + (J+1:ℝ)*Y*L Y^E) := by
      rw [sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add hmul hbase) (by positivity)
    _ ≤ (L Y)^12 * ((3*(J+1:ℝ))*Y*L Y^E) := by
      apply mul_le_mul (pow_le_pow_left₀ (by positivity) hlog _) _ (by positivity) (by positivity)
      have hs : (2:ℝ)+(J+1) ≤ 3*(J+1) := by linarith [Nat.cast_nonneg (α:=ℝ) J]
      convert mul_le_mul_of_nonneg_right hs (show 0 ≤ (Y:ℝ)*L Y^E by positivity) using 1 <;> ring
    _ = _ := by
      change _ = (12*(J+1:ℝ))*H*(L Y)^(12+E)
      rw [pow_add]
      have he : (Y:ℝ) = 4*(H:ℝ) := by dsimp only [Y]; push_cast; rfl
      rw [he]
      ring

end

end Pascal.Low

end SourceLowWeighted

section SourceLowFinal

open Finset Filter
open SingleSmoothHighModulus.Task3Boundary (L tau)
open scoped Classical

namespace Pascal.Low

noncomputable section

private def coarsePower (D : ℕ) : ℕ :=
  12 + coarseMoments (2*D)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in

 
theorem eventually_rectangles (a A P D : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1/10000) :
    ∃ J : ℕ, ∀ᶠ H : ℕ in atTop, ∀ (M N : ℕ) (B F : ℕ → ℝ),
      1 ≤ M → 1 ≤ N → (H:ℝ)^(59/1000:ℝ) ≤ N → (N:ℝ) ≤ (H:ℝ)^(3/8:ℝ) →
      M*N ≤ H → (H:ℝ)/Real.log H ^ P ≤ (M:ℝ)*N →
      (∀ m ∈ Ioc M (2*M), |B m| ≤ (Real.log H*(m.divisors.card:ℝ))^6) →
      (∀ n ∈ Ioc N (2*N), |F n| ≤ (Real.log H*(n.divisors.card:ℝ))^6) →
      Pascal.Prime.SW H N J 2 J F →
      (∑ q ∈ moduli a H δ, (q.divisors.card:ℝ)^D *
        |Pascal.Prime.rectangle a q M N B F|) ≤ (H:ℝ)/Real.log H^A := by
  let W := coarsePower D
  let Alow := (W+1)+2*A
  let J := 2*conductorCut Alow
  refine ⟨J, ?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hpow := (tendsto_rpow_atTop (by norm_num : 0 < (59/1000:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (2:ℕ), hlog.eventually_ge_atTop 5,
    hlog.eventually_ge_atTop (12*(2*(D:ℝ)+1)*2^W),
    hpow.eventually_gt_atTop (a:ℝ), eventually_unweighted a Alow P hδ hδ₁]
    with H hH hlog hconst ha hun
  intro M N B F hM hN hNlo hNhi hMN hNM hB hF hSW
  let ℓ := Real.log H
  let Q := moduli a H δ
  let R (q : ℕ) := |Pascal.Prime.rectangle a q M N B F|
  change 5 ≤ ℓ at hlog
  have hℓ : 1 ≤ ℓ := by linarith
  have haN : a < N := by exact_mod_cast ha.trans_le hNlo
  have haMN : a < M*N := haN.trans_le (Nat.le_mul_of_pos_left _ hM)
  have hQ : Q ⊆ Icc 1 H := by
    intro q hq
    have hb := mem_Icc.mp (mem_filter.mp hq).1
    refine mem_Icc.mpr ⟨hb.1, ?_⟩
    have hx : (1:ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
    have hcap : (H:ℝ)^(1/2-δ) ≤ H := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx (show 1/2-δ ≤ 1 by linarith)
    exact hb.2.trans (Nat.floor_le_of_le hcap)
  have hA := hun M N B F hM hN hNlo hNhi hMN hNM hB hF hSW
  have hW := weighted_rectangle_trivial hM hN hMN haMN hℓ Q hQ (2*D) B F hB hF
  have hL : L (4*H) ≤ 2*ℓ := by
    unfold L
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity : (H:ℝ) ≠ 0)]
    have hfour := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
    linarith
  have hmain : (∑ q ∈ Q, tau q^(2*D)*R q) ≤ (H:ℝ)*ℓ^(W+1) := by
    apply hW.trans
    change 12*(↑(2*D:ℕ)+1)*(H:ℝ)*(L (4*H))^W ≤ _
    calc
      _ ≤ 12*(↑(2*D:ℕ)+1)*(H:ℝ)*(2*ℓ)^W := by
        have hn : 0 ≤ L (4*H) := by
          unfold L
          linarith [Real.log_natCast_nonneg (4*H)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hL W) (by positivity)
      _ = (12*(2*(D:ℝ)+1)*2^W) * ((H:ℝ)*ℓ^W) := by
        push_cast
        rw [mul_pow]
        ring
      _ ≤ ℓ * ((H:ℝ)*ℓ^W) := mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = _ := by rw [pow_succ]; ring
  have hsquare : (∑ q ∈ Q, tau q^D*R q)^2 ≤
      (∑ q ∈ Q, R q) * (∑ q ∈ Q, tau q^(2*D)*R q) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro q _
      exact abs_nonneg _
    · intro q _
      exact mul_nonneg (by unfold tau; positivity) (abs_nonneg _)
    · intro q _
      rw [mul_comm 2 D, pow_mul]
      exact le_of_eq (by ring)
  apply le_of_sq_le_sq _ (by positivity)
  refine hsquare.trans ((mul_le_mul hA hmain (sum_nonneg fun q _ =>
    mul_nonneg (by unfold tau; positivity) (abs_nonneg _)) (by positivity)).trans_eq ?_)
  change (H:ℝ)/ℓ^Alow * ((H:ℝ)*ℓ^(W+1)) = ((H:ℝ)/ℓ^A)^2
  dsimp only [Alow]
  rw [pow_add, mul_comm 2 A, pow_mul]
  field_simp

theorem sw_mono {H N U G J U' G' J' : ℕ} {F : ℕ → ℝ}
    (hl : 1 ≤ Real.log H) (hH : 1 ≤ H)
    (hU : U ≤ U') (hG : G ≤ G') (hJ : J ≤ J')
    (hSW : Pascal.Prime.SW H N U' G' J' F) :
    Pascal.Prime.SW H N U G J F := by
  intro q inst χ hχ hq d A X hd hdH
  have hq' := hq.trans (pow_le_pow_right₀ hl hU)
  have hdH' := hdH.trans (pow_le_pow_right₀ (show (1:ℝ) ≤ H by exact_mod_cast hH) hG)
  exact (hSW q χ hχ hq' d A X hd hdH').trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (pow_le_pow_right₀ hl hJ))

end

end Pascal.Low

end SourceLowFinal

end PsLibPLow068Scope

section PsLibPZero064Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Zero064
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of ZeroVariance.
noncomputable section
open Finset Filter Real TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical

namespace Pascal.Zero

def varianceSWCut (A J B : ℕ) : ℕ := swCut (A+1) J B

private theorem variance_row {a M N q : ℕ} {β : ℕ → ℂ} {F : ℕ → ℝ}
    (T : Finset ℕ) (E : ℝ)
    (hcenter :
      ‖smooth M (count a N T β F q) (center N T β F q) - mean M N T β F q‖ +
      ‖smooth M (center N T β F q) (center N T β F q) - mean M N T β F q‖ ≤ E) :
    variance a M N T β F q ≤
      ‖smooth M (count a N T β F q) (count a N T β F q) -
        weightedPairs N T β F q (pairCount a M)‖ +
      ‖weightedPairs N T β F q (pairCount a M) - goodZero M N T β F q‖ +
      (goodZero M N T β F q - mean M N T β F q).re + 2*E := by
  rw [Pascal.variance_expand]
  have hA := Complex.re_le_norm
    (smooth M (count a N T β F q) (count a N T β F q) - weightedPairs N T β F q (pairCount a M))
  have hB := Complex.re_le_norm (weightedPairs N T β F q (pairCount a M) - goodZero M N T β F q)
  have hC := Complex.re_le_norm
    (-(smooth M (count a N T β F q) (center N T β F q) - mean M N T β F q))
  have hD := Complex.re_le_norm
    (smooth M (center N T β F q) (center N T β F q) - mean M N T β F q)
  have hnn := norm_nonneg (smooth M (center N T β F q) (center N T β F q) - mean M N T β F q)
  simp only [Complex.sub_re,Complex.neg_re,norm_neg] at *
  linarith only [hA,hB,hC,hD,hcenter,hnn]

private theorem sum_centers_le {ι : Type} [DecidableEq ι] {H M N Q A B : ℕ} {δ : ℝ}
    (I : Finset ι) (mods : ι → Finset ℕ)
    (hH : 0 < H) (hl : 5 ≤ log H) (hQ : 0 < Q) (hQH : Q ≤ H)
    (hW : ∀ b ∈ I, mods b ⊆ Icc Q (2*Q))
    (hmult : ∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B)
    (hpow : log H^(A+2*2^B+1) ≤ (H:ℝ)^δ) :
    (∑ b ∈ I,∑ _q ∈ mods b, 2*((M:ℝ)*N^2/((Q:ℝ)^2*(H:ℝ)^δ))) ≤
      (M:ℝ)*N^2/(Q*log H^A) := by
  have h₁ : 4 ≤ log H := by linarith
  have hp : (4:ℝ)*log H^(A+2*2^B) ≤ (H:ℝ)^δ := by
    rw [pow_succ'] at hpow
    exact (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans hpow
  calc
    _ = (∑ b ∈ I, ((mods b).card:ℝ))*(2*((M:ℝ)*N^2/((Q:ℝ)^2*(H:ℝ)^δ))) := by
      simp [sum_mul,nsmul_eq_mul]
    _ ≤ (2*(Q:ℝ)*log H^(2*2^B:ℕ))*(2*((M:ℝ)*N^2/((Q:ℝ)^2*(H:ℝ)^δ))) :=
      mul_le_mul_of_nonneg_right (count_moduli_le hH hl hQ hQH I mods hW hmult) (by positivity)
    _ = ((M:ℝ)*N^2/(Q*log H^A))*((4*log H^(A+2*2^B))/(H:ℝ)^δ) := by
      rw [pow_add]
      field_simp
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr hp)

private theorem sum_spectral_le {ι : Type} [DecidableEq ι] {H M N Q A : ℕ} {δ : ℝ}
    (I : Finset ι) (mods : ι → Finset ℕ) (f : ι → ℕ → ℝ)
    (hH : 0 < H) (hl : 1 ≤ log H) (hQ : 0 < Q)
    (hI : (I.card:ℝ) ≤ (H:ℝ)^(δ/2))
    (hpow : log H^A ≤ (H:ℝ)^(δ/2))
    (hf : ∀ b ∈ I, (∑ q ∈ mods b,f b q) ≤ (M:ℝ)*N^2/(Q*(H:ℝ)^δ)) :
    (∑ b ∈ I,∑ q ∈ mods b, f b q) ≤ (M:ℝ)*N^2/(Q*log H^A) := by
  have hx : (0:ℝ) < H := Nat.cast_pos.mpr hH
  have he : (H:ℝ)^δ = (H:ℝ)^(δ/2)*(H:ℝ)^(δ/2) := by
    rw [← rpow_add hx]
    congr 1
    ring
  calc
    _ ≤ ∑ _b ∈ I,(M:ℝ)*N^2/(Q*(H:ℝ)^δ) := sum_le_sum hf
    _ = (I.card:ℝ)*((M:ℝ)*N^2/(Q*(H:ℝ)^δ)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (H:ℝ)^(δ/2)*((M:ℝ)*N^2/(Q*(H:ℝ)^δ)) :=
      mul_le_mul_of_nonneg_right hI (by positivity)
    _ = (M:ℝ)*N^2/(Q*(H:ℝ)^(δ/2)) := by rw [he]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg Q))

 
theorem eventually_variance (A J B : ℕ) {a : ℕ} (ha : 0 < a) {η δ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ᶠ H : ℕ in atTop,
    ∀ M N Q R S : ℕ, 0 < M → 0 < N → M*N ≤ H → 0 < Q → 0 < R → 0 < S →
    4*(R*S) ≤ H → (Q:ℝ)*(H:ℝ)^η ≤ N → (Q:ℝ)*R*S*(H:ℝ)^(10*δ) ≤ M →
    ∀ {ι : Type} [DecidableEq ι] (I : Finset ι) (mods : ι → Finset ℕ),
    (I.card:ℝ) ≤ (H:ℝ)^(δ/2) →
    (∀ b ∈ I, mods b ⊆ Icc Q (2*Q)) →
    (∀ b ∈ I, ∀ q ∈ mods b, q.Coprime a) →
    (∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B) →
    ∀ (β : ι → ℕ → ℂ) (F : ℕ → ℝ), (∀ b ∈ I, ColumnWeight H R S J K (β b)) →
    (∀ b ∈ I, ∀ t ∈ bulkT R S, β b t ≠ 0 → t.Coprime a) → ShortWeight H N K F →
    Prime.SW H N (varianceSWCut A J B) 2 (varianceSWCut A J B) F →
    (∀ b ∈ I, (∑ q ∈ mods b,
      ‖weightedPairs N (bulkT R S) (β b) F q (pairCount a M) -
        goodZero M N (bulkT R S) (β b) F q‖) ≤ (M:ℝ)*N^2/(Q*(H:ℝ)^δ)) →
    (∑ b ∈ I,∑ q ∈ mods b, variance a M N (bulkT R S) (β b) F q) ≤
      (M:ℝ)*N^2/(Q*log H^A) := by
  obtain ⟨Kact,hact⟩ := Pascal.actual_error (A+1) J B ha hη
  refine ⟨max Kact (trimCut (A+1+1) J B),?_⟩
  intro K hK
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hact K ((le_max_left ..).trans hK),eventually_zero_error (A+1) J B hη,
    Pascal.Center.center_errors J K δ hδ, hlog.eventually_ge_atTop (5:ℝ),
    log_le_power (A+1+2*2^B+1:ℕ) δ hδ,log_le_power (A+1:ℕ) (δ/2) (by positivity)]
    with H hact hzero hcenter hl hpowC hpowS
  change 5 ≤ log H at hl
  rw [Real.rpow_natCast] at hpowC hpowS
  intro M N Q R S hM hN hMN hQ hR hS hRSH hgeom hsep ι _ I mods hI hW hqa hmult β F hβ hβa hF hSW hspec
  have hNH := (Nat.le_mul_of_pos_left N hM).trans hMN
  have hH := hN.trans_le hNH
  have hQH : Q ≤ H := by
    have hone := one_le_rpow (Nat.one_le_cast.mpr hH) hη.le
    exact (Nat.cast_le.mp ((le_mul_of_one_le_right (Nat.cast_nonneg Q) hone).trans hgeom)).trans hNH
  let T := bulkT R S
  let E := (M:ℝ)*N^2/((Q:ℝ)^2*(H:ℝ)^δ)
  let act (b : ι) (q : ℕ) :=
    ‖smooth M (count a N T (β b) F q) (count a N T (β b) F q) -
      weightedPairs N T (β b) F q (pairCount a M)‖
  let spec (b : ι) (q : ℕ) :=
    ‖weightedPairs N T (β b) F q (pairCount a M) - goodZero M N T (β b) F q‖
  let z (b : ι) (q : ℕ) := (goodZero M N T (β b) F q - mean M N T (β b) F q).re
  have hA := hact M N Q R S hM hMN hQ hgeom I mods hW hqa hmult β F hβ hβa hF
  have hZ := hzero M N Q R S K hN hNH hQ (Nat.mul_pos hR hS) hRSH ((le_max_right ..).trans hK)
    hgeom I mods hW hmult β F hβ hF hSW
  have hC := sum_centers_le (M:=M) (N:=N) I mods hH hl hQ hQH hW hmult hpowC
  have hS' := sum_spectral_le I mods spec hH (by linarith) hQ hI hpowS hspec
  let budget := (M:ℝ)*N^2/(Q*log H^(A+1))
  calc
    _ ≤ ∑ b ∈ I,∑ q ∈ mods b, (act b q + spec b q + z b q + 2*E) := by
      refine sum_le_sum fun b hb => sum_le_sum fun q hq => ?_
      exact variance_row T E (hcenter M N Q R S T (β b) F a q hQ hN hR hS hMN hsep
        Subset.rfl (hβ b hb) hF (hβa b hb) (hW b hb hq) (hqa b hb q hq))
    _ ≤ budget+budget+budget+budget := by
      simp only [sum_add_distrib]
      exact add_le_add (add_le_add (add_le_add hA hS') hZ) hC
    _ = 4*((M:ℝ)*N^2/(Q*log H^A*log H)) := by dsimp [budget]; rw [pow_succ]; ring
    _ ≤ _ := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      have hnonneg : 0 ≤ (M:ℝ)*(N:ℝ)^2*(Q*log H^A) := by positivity
      nlinarith only [mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ log H by linarith) hnonneg]

end Pascal.Zero
end

end PsLibPZero064Scope

section PsLibPCs065Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Cs065
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of CsSpectral.
noncomputable section
open Finset Filter Real TwinSwitch.Disp
open scoped Classical
namespace Pascal

theorem rectangle_of_spectral (A J B : ℕ) {a : ℕ} (ha : 0 < a) {η δ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) :
    ∃ K₀ U : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ᶠ H : ℕ in atTop,
    ∀ M N Q R S : ℕ, 0 < M → 0 < N → M*N ≤ H → 0 < Q → 0 < R → 0 < S →
    4*(R*S) ≤ H → (Q:ℝ)*(H:ℝ)^η ≤ N → (Q:ℝ)*R*S*(H:ℝ)^(10*δ) ≤ M →
    ∀ {ι : Type} [DecidableEq ι] (I : Finset ι) (mods : ι → Finset ℕ),
    (I.card:ℝ) ≤ (H:ℝ)^(δ/2) →
    (∀ b ∈ I, mods b ⊆ Icc Q (2*Q)) →
    (∀ b ∈ I, ∀ q ∈ mods b, q.Coprime a) →
    (∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B) →
    ∀ (β : ι → ℕ → ℂ) (G F : ℕ → ℝ), (∀ b ∈ I, ColumnWeight H R S J K (β b)) →
    (∀ b ∈ I, ∀ t ∈ bulkT R S, β b t ≠ 0 → t.Coprime a) →
    (∀ m ∈ Ioc M (2*M), |G m| ≤ (log H*(m.divisors.card:ℝ))^6) →
    ShortWeight H N K F → Prime.SW H N U 2 U F →
    (∀ b ∈ I, (∑ q ∈ mods b,
      ‖weightedPairs N (bulkT R S) (β b) F q (pairCount a M) -
        Zero.goodZero M N (bulkT R S) (β b) F q‖) ≤ (M:ℝ)*N^2/(Q*(H:ℝ)^δ)) →
    (∑ b ∈ I,∑ q ∈ mods b, ‖∑ t ∈ bulkT R S,
      β b t * (Prime.rectangle a (q*t) M N G F:ℂ)‖) ≤ (H:ℝ)/log H ^ A := by
  obtain ⟨K₁,V,hcs⟩ := rectangle_of_variance A J B
  obtain ⟨K₂,hv⟩ := Zero.eventually_variance V J B ha hη hδ
  refine ⟨max K₁ K₂,Zero.varianceSWCut V J B,?_⟩
  intro K hK
  filter_upwards [hcs K ((le_max_left ..).trans hK),hv K ((le_max_right ..).trans hK)]
    with H hc he
  intro M N Q R S hM hN hmn hQ hR hS htop hgeom hsep ι _ I mods hI hW hqa hmult
    β G F hβ hβa hG hF hsw hs
  have hNH := (Nat.le_mul_of_pos_left N hM).trans hmn
  have hone := one_le_rpow (Nat.one_le_cast.mpr (hN.trans_le hNH)) hη.le
  have hQH : Q ≤ H :=
    (Nat.cast_le.mp ((le_mul_of_one_le_right (Nat.cast_nonneg Q) hone).trans hgeom)).trans hNH
  exact hc a M N Q R S hM hN hmn hQ hQH htop I mods hW hmult β G F hβ hG hF.size
    (he M N Q R S hM hN hmn hQ hR hS htop hgeom hsep I mods hI hW hqa hmult β F
      hβ hβa hF hsw hs)

end Pascal
end

end PsLibPCs065Scope

section PsLibPRough069Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Rough069
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of RoughTypeII.
open Finset Filter Real TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical

namespace Pascal.Rough

noncomputable section

 
theorem typeII_of_highDyadic
    (high : ∀ (a : ℕ) (η : ℝ) (P : ℕ), 1 ≤ a → 0 < η → η ≤ 1/10000 →
      ∃ ε δ : ℝ, 0 < ε ∧ ε ≤ 1/10000 ∧ 0 < δ ∧ HighDyadic a η ε δ P) :
    Pascal.Prime.TypeII := by
  intro a η A P ha hη hη₁
  obtain ⟨ε,D,hε,hε₁,hD,K₁,hHigh⟩ := high a η P ha hη hη₁
  let δ := min D (η/40)
  have hδ : 0 < δ := lt_min hD (by positivity)
  have hδD : δ ≤ D := min_le_left _ _
  have hδη : δ ≤ η/40 := min_le_right _ _
  obtain ⟨K₂,J₂,hCs⟩ := Pascal.rectangle_of_spectral (A+5) 1 2 ha
    (show 0 < η/4 by positivity) hδ
  obtain ⟨J₁,hLow⟩ := Pascal.Low.eventually_rectangles a (A+5) P 4 hε hε₁
  let K := max K₁ K₂
  let J := max J₁ J₂
  have hσ : 0 < δ/2 := by positivity
  have hσ₁ : δ/2 ≤ 1 := by linarith
  have hσ₂ : δ/2 ≤ η/12 := by linarith
  refine ⟨K,J,2,J,?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hHigh K (le_max_left ..),hCs K (le_max_right ..),hLow,
    eventually_choose_smooth_cut K,eventually_rectangles_from_groups a A K hσ hσ₁,
    eventually_group_windows P hη hδη hσ₂,eventually_gt_atTop (1:ℕ),
    hlog.eventually_ge_atTop (1:ℝ)] with H hHigh hCs hLow hZ hRed hWin hH hL
  intro M N F B Q lam hM hN hNlo hNhi hMN hNM hB hF hSW hQ hlam
  have hx : (1:ℝ) < H := Nat.one_lt_cast.mpr hH
  change 1 ≤ log (H:ℝ) at hL
  by_cases hQ₁ : 1 ≤ Q
  swap
  · have hempty : Pascal.Prime.sourceModuli a Q = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      exact hQ₁ ((Nat.one_le_cast.mpr (source_pos hn)).trans (sourceModuli_cast_le hn))
    rw [hempty,sum_empty,abs_zero]
    positivity
  obtain ⟨U,V,W,hU,hV,hW,he,hU',hV',hW'⟩ :=
    analytic_capacities hH hNlo hNhi hQ₁ hQ hη hη₁
  obtain ⟨Z,hZ₂,hZ₁,hZhi⟩ := hZ
  have hQ' := hQ.trans (Real.rpow_le_rpow_of_exponent_le hx.le (show 5/8-η ≤ 5/8 by linarith))
  have hFshort : Pascal.ShortWeight H N K F :=
    ⟨fun n hn => (hF n hn).1,fun n hn => (hF n hn).2⟩
  have hSW₁ : Pascal.Prime.SW H N J₁ 2 J₁ F :=
    SW_mono hL (le_max_left ..) (le_max_left ..) hSW
  have hSW₂ : Pascal.Prime.SW H N J₂ 2 J₂ F :=
    SW_mono hL (le_max_right ..) (le_max_right ..) hSW
  refine hRed Z hZ₂ hZhi M N hMN B F hB hFshort.size Q U V W hQ' hU hV hW he lam hlam ?_
  intro β γ hβ hγ p hp
  let q₀ : ℕ := 2^p.1
  let r₀ : ℕ := 2^p.2.1
  let s₀ : ℕ := 2^p.2.2
  by_cases hCut : (H:ℝ)^(1/2-ε) ≤ ((8*q₀*r₀*s₀:ℕ):ℝ)
  swap
  · exact (groupError_le_cutoff a H Z (δ/2) Q U V W ((H:ℝ)^(1/2-ε))
      he (by omega) β γ (fun d => Pascal.Prime.rectangle a d M N B F) hβ hγ p
      (le_of_not_ge hCut)).trans (hLow M N B F hM hN hNlo hNhi hMN hNM hB hFshort.size hSW₁)
  obtain ⟨hq₀,hr₀,hs₀,ht₀,hη₀,hδ₀⟩ :=
    hWin a Z M N Q U V W hN hNhi hNM hQ he hU' hV' hW' p hp
  let S₁ := Pascal.Prime.sourceModuli a U
  let S₂ := Pascal.Prime.sourceModuli a V
  let S₃ := Pascal.Prime.sourceModuli a W
  let I := groupPairs H Z (δ/2) S₁ S₂ S₃ p
  let mods := rowMods S₁ p.1
  let coeff := fun uv => rowCoeff Z uv p.2.1 p.2.2 S₂ S₃ β γ
  let ρ := fun uv : ℕ×ℕ => rowFactor Z uv.1 p.2.1 S₂ β
  let σ := fun uv : ℕ×ℕ => rowFactor Z uv.2 p.2.2 S₃ γ
  have hIp (uv : ℕ×ℕ) (huv : uv ∈ I) : 0 < uv.1 ∧ 0 < uv.2 := by
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp huv).1
    exact ⟨(mem_Icc.mp hu).1,(mem_Icc.mp hv).1⟩
  have hI : (I.card:ℝ) ≤ (H:ℝ)^(δ/2) :=
    groupPairs_card hH.le
  have hMods (uv : ℕ×ℕ) (huv : uv ∈ I) : mods uv ⊆ Icc q₀ (2*q₀) :=
    rowMods_in_window (hIp uv huv).1 (hIp uv huv).2 (fun _ hn => source_pos hn)
  have hQcop (uv : ℕ×ℕ) (huv : uv ∈ I) (q : ℕ) (hq : q ∈ mods uv) : q.Coprime a := by
    obtain ⟨hu,hv⟩ := groupPairs_coprime huv
    exact rowMods_coprime hu hv hq
  have hmult (q : ℕ) (hq : q ∈ Icc q₀ (2*q₀)) :
      ((I.filter (fun uv => q ∈ mods uv)).card:ℝ) ≤ (q.divisors.card:ℝ)^2 := by
    rw [← Nat.cast_pow]
    exact Nat.cast_le.mpr (groupPairs_multiplicity p
      (Nat.ne_of_gt ((Nat.two_pow_pos _).trans_le (mem_Icc.mp hq).1)))
  have hCoef (uv : ℕ×ℕ) (_huv : uv ∈ I) : Pascal.ColumnWeight H r₀ s₀ 1 K (coeff uv) :=
    rowCoeff_weight hZ₁ (fun _ hn => source_pos hn) (fun _ hn => source_pos hn) hβ hγ
  have hTcop (uv : ℕ×ℕ) (_huv : uv ∈ I) (t : ℕ) (_ht : t ∈ bulkT r₀ s₀)
      (h : coeff uv t ≠ 0) : t.Coprime a :=
    rowCoeff_coprime h
  change (∑ uv ∈ I,∑ q ∈ mods uv, ‖∑ t ∈ bulkT r₀ s₀,
    coeff uv t * (Pascal.Prime.rectangle a (q*t) M N B F:ℂ)‖) ≤ _
  refine hCs M N q₀ r₀ s₀ hM hN hMN (Nat.two_pow_pos _) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    ht₀ hη₀ hδ₀ I mods hI hMods hQcop hmult coeff B F hCoef hTcop hB hFshort hSW₂ ?_
  intro uv huv
  have e : coeff uv = splitWeight r₀ s₀ (fun r s => (ρ uv r:ℂ)*(σ uv s:ℂ)) :=
    rowCoeff_eq_splitFactors
  have hSpectral := hHigh M N p.1 p.2.1 p.2.2 hM hN hNlo hNhi hMN hNM hq₀ hr₀ hs₀ hCut ht₀
    (mods uv) (hMods uv huv) (hQcop uv huv) (ρ uv) (σ uv) F
    (rowFactor_column hZ₂ hβ) (rowFactor_column hZ₂ hγ)
  change Pascal.ColumnWeight H r₀ s₀ 1 K (splitWeight r₀ s₀ _) → _ at hSpectral
  rw [← e] at hSpectral
  refine (hSpectral (hCoef uv huv) (hTcop uv huv) hFshort).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx.le hδD) (Nat.cast_nonneg _)

end

end Pascal.Rough

end PsLibPRough069Scope
