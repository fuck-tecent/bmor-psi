import Conjectures.Erdos.P1057.Part006

section
namespace Bounty
open scoped Topology BigOperators
section
open Set
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_power_derivative_norm_le {a y B : ℝ} (hB : 1 ≤ B) (hy : |y| ≤ B)
    {m N : ℕ} (hm : m ≤ N) :
    ‖a * (m : ℝ) * y^(m - 1)‖ ≤ ‖a‖ * ((N : ℝ) * B^N) := by
  have hm' : (m : ℝ) ≤ N := by exact_mod_cast hm
  have hpow := bounded_power_norm_le hB hy ((Nat.sub_le m 1).trans hm)
  rw [norm_mul, norm_mul, Real.norm_eq_abs (m : ℝ), abs_of_nonneg (Nat.cast_nonneg m)]
  calc
    ‖a‖ * (m : ℝ) * ‖y^(m - 1)‖ ≤ ‖a‖ * (N : ℝ) * B^N :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm' (norm_nonneg _)) hpow
        (norm_nonneg _) (by positivity)
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem summable_bounded_power_derivatives {ι : Type*} (a : ι → ℝ)
    (ha : Summable (fun i => ‖a i‖)) (m : ι → ℕ) (N : ℕ)
    (hm : ∀ i, m i ≤ N) (q : ℝ) :
    Summable (fun i => a i * (m i : ℝ) * q^(m i - 1)) := by
  apply (ha.mul_right ((N : ℝ) * (|q| + 1)^N)).of_norm_bounded
  intro i
  exact bounded_power_derivative_norm_le (by linarith [abs_nonneg q]) (by linarith) (hm i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasDerivAt_tsum_bounded_powers {ι : Type*} (a : ι → ℝ)
    (ha : Summable (fun i => ‖a i‖)) (m : ι → ℕ) (N : ℕ)
    (hm : ∀ i, m i ≤ N) (q : ℝ) :
    HasDerivAt (fun x : ℝ => ∑' i, a i * x^(m i))
      (∑' i, a i * (m i : ℝ) * q^(m i - 1)) q := by
  have hB : 1 ≤ |q| + 1 := by linarith [abs_nonneg q]
  have hq : q ∈ Ioo (q - 1) (q + 1) := ⟨by linarith, by linarith⟩
  apply hasDerivAt_tsum_of_isPreconnected
    (ha.mul_right ((N : ℝ) * (|q| + 1)^N)) isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (g := fun i x => a i * x^(m i))
    (g' := fun i x => a i * (m i : ℝ) * x^(m i - 1))
    ?_ ?_ hq (summable_bounded_powers a ha m N hm q) hq
  · intro i x _
    simpa only [mul_assoc] using (hasDerivAt_pow (m i) x).const_mul (a i)
  · intro i x hx
    have hxq : |x - q| < 1 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hxB : |x| ≤ |q| + 1 := by
      have htri := abs_add_le (x - q) q
      have he : x - q + q = x := by ring
      rw [he] at htri
      linarith
    exact bounded_power_derivative_norm_le hB hxB (hm i)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_divisor_pool_eq_primeFactors {G : Type*} (P : G → Finset ℕ) (g : G)
    (hP : ∀ p ∈ P g, p.Prime) {n : ℕ} (hn : n ∈ Nat.factoredNumbers (P g)) :
    physicalDivisorPool P g (n : ℤ) = n.primeFactors := by
  ext p
  simp only [physicalDivisorPool, mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hpn⟩
    exact ⟨hP p hp, by exact_mod_cast hpn, Nat.ne_zero_of_mem_factoredNumbers hn⟩
  · rintro ⟨hp, hpn, hn0⟩
    exact ⟨Nat.primeFactors_subset_of_mem_factoredNumbers hn
      (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩), by exact_mod_cast hpn⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_omega_eq_primeFactors_card {G : Type*} (P : G → Finset ℕ) (g : G)
    (hP : ∀ p ∈ P g, p.Prime) {n : ℕ} (hn : n ∈ Nat.factoredNumbers (P g)) :
    physicalOmega P g (n : ℤ) = n.primeFactors.card := by
  exact congrArg Finset.card (physical_divisor_pool_eq_primeFactors P g hP hn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_marked_divisor_factor_eq (q V : ℝ) (omega : ℕ) :
    markedDivisorFactor q V omega 1 = (omega : ℝ) * q^(omega-1) / V := by
  simp [markedDivisorFactor]
end
section
open Finset
section
variable
  (P : Finset ℕ)
  (hP : ∀ p ∈ P, p.Prime)
include P hP
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_supported_reciprocal_summable  :
    Summable (fun n : Nat.factoredNumbers P => 1 / (n.val : ℝ)) := by
  simpa only [neg_mul, Real.rpow_neg_one, one_div] using
    (smooth_rpow_summable_and_sum P hP (show (0 : ℝ) < 1 by norm_num)).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_one_marked_harmonic_summable  (q : ℝ) :
    Summable (fun n : Nat.factoredNumbers P =>
      (n.val.primeFactors.card : ℝ) * q^(n.val.primeFactors.card - 1) / (n.val : ℝ)) := by
  have h := summable_bounded_power_derivatives
    (fun n : Nat.factoredNumbers P => 1 / (n.val : ℝ))
    (prime_supported_reciprocal_summable P hP).norm
    (fun n => n.val.primeFactors.card) P.card
    (fun n => card_le_card (Nat.primeFactors_subset_of_mem_factoredNumbers n.property)) q
  convert h using 1
  funext n
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_one_marked_harmonic_sum  (q : ℝ) :
    (∑' n : Nat.factoredNumbers P,
      (n.val.primeFactors.card : ℝ) * q^(n.val.primeFactors.card - 1) / (n.val : ℝ)) =
      ∑ p ∈ P, (1 / ((p : ℝ) - 1)) *
        ∏ r ∈ P.erase p, (1 + q / ((r : ℝ) - 1)) := by
  classical
  have hd := hasDerivAt_tsum_bounded_powers
    (fun n : Nat.factoredNumbers P => 1 / (n.val : ℝ))
    (prime_supported_reciprocal_summable P hP).norm
    (fun n => n.val.primeFactors.card) P.card
    (fun n => card_le_card (Nat.primeFactors_subset_of_mem_factoredNumbers n.property)) q
  have he : (fun x : ℝ => ∑' n : Nat.factoredNumbers P,
      (1 / (n.val : ℝ)) * x^n.val.primeFactors.card) =
      (fun x => ∏ p ∈ P, (1 + x / ((p : ℝ) - 1))) := by
    funext x
    rw [← prime_occupancy_euler_product P hP x]
    apply tsum_congr
    intro n
    ring
  rw [he] at hd
  have hp : ∀ p ∈ P, HasDerivAt (fun x : ℝ => 1 + x / ((p : ℝ) - 1))
      (1 / ((p : ℝ) - 1)) q := by
    intro p _
    simpa only [id_eq] using ((hasDerivAt_id q).div_const ((p : ℝ) - 1)).const_add 1
  have hd' : HasDerivAt (fun x : ℝ => ∏ p ∈ P, (1 + x / ((p : ℝ) - 1)))
      (∑ p ∈ P, (1 / ((p : ℝ) - 1)) * ∏ r ∈ P.erase p, (1 + q / ((r : ℝ) - 1))) q := by
    simpa only [smul_eq_mul, mul_comm] using HasDerivAt.fun_finsetProd hp
  calc
    _ = ∑' n : Nat.factoredNumbers P,
        (1 / (n.val : ℝ)) * (n.val.primeFactors.card : ℝ) * q^(n.val.primeFactors.card - 1) := by
      apply tsum_congr
      intro n
      ring
    _ = _ := hd.unique hd'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_one_marked_harmonic_eq_subset  (q : ℝ) :
    (∑' n : Nat.factoredNumbers P,
      (n.val.primeFactors.card : ℝ) * q^(n.val.primeFactors.card - 1) / (n.val : ℝ)) =
      ∑ S ∈ P.powerset, (S.card : ℝ) * q^(S.card - 1) *
        ∏ p ∈ S, 1 / ((p : ℝ) - 1) := by
  rw [prime_one_marked_harmonic_sum P hP q, finite_marked_subset_sum]
  simp only [mul_one_div]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normalized_one_marked_harmonic_lower  {q V : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hV : 0 < V) (hmass : (∑ p ∈ P, 1 / (p : ℝ)) = V) :
    (∏ p ∈ P, (1 + q / ((p : ℝ) - 1))) ≤
      (∑' n : Nat.factoredNumbers P,
        (n.val.primeFactors.card : ℝ) * q^(n.val.primeFactors.card - 1) / (n.val : ℝ)) / V := by
  rw [prime_one_marked_harmonic_eq_subset P hP q]
  exact finite_marked_prime_subset_lower_bound P (fun p hp => (hP p hp).one_lt) hq0 hq1 hV hmass
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def oneMarkedHarmonicMass (P : Finset ℕ) (q V : ℝ) : ℝ :=
  ∑' n : Nat.factoredNumbers P,
    markedDivisorFactor q V n.val.primeFactors.card 1 / (n.val : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_marked_harmonic_mass_eq_normalized (P : Finset ℕ) (q V : ℝ) :
    oneMarkedHarmonicMass P q V =
      (∑' n : Nat.factoredNumbers P,
        (n.val.primeFactors.card : ℝ) * q^(n.val.primeFactors.card - 1) / (n.val : ℝ)) / V := by
  rw [← tsum_div_const]
  apply tsum_congr
  intro n
  rw [one_marked_divisor_factor_eq]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_marked_harmonic_summable (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (q V : ℝ) :
    Summable (fun n : Nat.factoredNumbers P =>
      markedDivisorFactor q V n.val.primeFactors.card 1 / (n.val : ℝ)) := by
  have h := (prime_one_marked_harmonic_summable P hP q).div_const V
  convert h using 1 <;> try rfl
  funext n
  rw [one_marked_divisor_factor_eq]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_marked_harmonic_mass_ge_exp (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {q V : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hV : 0 < V) (hmass : (∑ p ∈ P, 1 / (p : ℝ)) = V) :
    Real.exp (q * V) ≤ oneMarkedHarmonicMass P q V := by
  have hprod := prime_euler_product_lower P
    (fun p hp => show (1 : ℝ) < p by exact_mod_cast (hP p hp).one_lt) hq0 hq1
  rw [hmass] at hprod
  rw [one_marked_harmonic_mass_eq_normalized]
  exact hprod.trans (normalized_one_marked_harmonic_lower P hP hq0 hq1 hV hmass)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mul_mem_factoredNumbers_union {P Q : Finset ℕ} {a b : ℕ}
    (ha : a ∈ Nat.factoredNumbers P) (hb : b ∈ Nat.factoredNumbers Q) :
    a * b ∈ Nat.factoredNumbers (P ∪ Q) :=
  Nat.mul_mem_factoredNumbers
    (Nat.factoredNumbers_mono subset_union_left ha)
    (Nat.factoredNumbers_mono subset_union_right hb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primePoolPart_eq_self_of_mem {P : Finset ℕ} {n : ℕ}
    (hn : n ∈ Nat.factoredNumbers P) : primePoolPart P n = n := by
  have h := primePoolPart_mul_primePoolFreePart P n
  rw [(mem_factoredNumbers_iff_primePoolFreePart_eq_one P n).mp hn, mul_one] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primePoolPart_eq_one_of_disjoint {P Q : Finset ℕ} (hPQ : Disjoint P Q)
    {n : ℕ} (hn : n ∈ Nat.factoredNumbers Q) : primePoolPart P n = 1 := by
  have hf : n.factorization.filter (fun p => p ∈ P) = 0 := by
    ext p
    by_cases hp : p ∈ P
    · have hfac : n.factorization p = 0 := by
        by_contra h
        exact disjoint_left.mp hPQ hp
          (Nat.primeFactors_subset_of_mem_factoredNumbers hn (Finsupp.mem_support_iff.mpr h))
      simp [hp, hfac]
    · simp [hp]
  simp [primePoolPart, hf]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primePoolPart_mul (P : Finset ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primePoolPart P (a * b) = primePoolPart P a * primePoolPart P b := by
  simp only [primePoolPart_eq_prod, Nat.factorization_mul ha hb, Finsupp.add_apply,
    pow_add, prod_mul_distrib]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primePoolPart_mul_of_disjoint {P Q : Finset ℕ} (hPQ : Disjoint P Q)
    {a b : ℕ} (ha : a ∈ Nat.factoredNumbers P) (hb : b ∈ Nat.factoredNumbers Q) :
    primePoolPart P (a * b) = a := by
  rw [primePoolPart_mul P ha.1 hb.1, primePoolPart_eq_self_of_mem ha,
    primePoolPart_eq_one_of_disjoint hPQ hb, mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primePoolFreePart_mul_of_disjoint {P Q : Finset ℕ} (hPQ : Disjoint P Q)
    {a b : ℕ} (ha : a ∈ Nat.factoredNumbers P) (hb : b ∈ Nat.factoredNumbers Q) :
    primePoolFreePart P (a * b) = b := by
  rw [primePoolFreePart, primePoolPart_mul_of_disjoint hPQ ha hb]
  exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha.1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primePoolFreePart_mem_of_union {P Q : Finset ℕ} {n : ℕ}
    (hn : n ∈ Nat.factoredNumbers (P ∪ Q)) :
    primePoolFreePart P n ∈ Nat.factoredNumbers Q := by
  apply Nat.mem_factoredNumbers_of_primeFactors_subset (primePoolFreePart_ne_zero P hn.1)
  intro p hp
  rw [← Nat.support_factorization, factorization_primePoolFreePart, Finsupp.support_filter] at hp
  obtain ⟨hfac, hnot⟩ := mem_filter.mp hp
  exact (mem_union.mp (Nat.primeFactors_subset_of_mem_factoredNumbers hn hfac)).resolve_left hnot
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def disjointPrimePoolProductEquiv (P Q : Finset ℕ) (hPQ : Disjoint P Q) :
    Nat.factoredNumbers P × Nat.factoredNumbers Q ≃ Nat.factoredNumbers (P ∪ Q) where
  toFun x := ⟨x.1.val * x.2.val, mul_mem_factoredNumbers_union x.1.property x.2.property⟩
  invFun n := (⟨primePoolPart P n.val, primePoolPart_mem_factoredNumbers P n.val⟩,
    ⟨primePoolFreePart P n.val, primePoolFreePart_mem_of_union n.property⟩)
  left_inv x := by
    apply Prod.ext <;> apply Subtype.ext
    · exact primePoolPart_mul_of_disjoint hPQ x.1.property x.2.property
    · exact primePoolFreePart_mul_of_disjoint hPQ x.1.property x.2.property
  right_inv n := Subtype.ext (primePoolPart_mul_primePoolFreePart P n.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tsum_factoredNumbers_union_eq (P Q : Finset ℕ) (hPQ : Disjoint P Q) (f : ℕ → ℝ) :
    (∑' n : Nat.factoredNumbers (P ∪ Q), f n.val) =
      ∑' x : Nat.factoredNumbers P × Nat.factoredNumbers Q, f (x.1.val * x.2.val) :=
  ((disjointPrimePoolProductEquiv P Q hPQ).tsum_eq (fun n => f n.val)).symm
end
section
section
variable
  (P Q : Finset ℕ)
  (hPQ : Disjoint P Q)
  (f a b : ℕ → ℝ)
  (ha : Summable (fun n : Nat.factoredNumbers P => a n.val))
  (hb : Summable (fun n : Nat.factoredNumbers Q => b n.val))
  (hmul : ∀ m ∈ Nat.factoredNumbers P, ∀ n ∈ Nat.factoredNumbers Q,
      f (m * n) = a m * b n)
include P Q hPQ f a b ha hb hmul
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem summable_factored_union_of_mul  :
    Summable (fun n : Nat.factoredNumbers (P ∪ Q) => f n.val) := by
  apply (disjointPrimePoolProductEquiv P Q hPQ).summable_iff.mp
  apply (summable_mul_of_summable_norm ha.norm hb.norm).congr
  intro x
  exact (hmul x.1.val x.1.property x.2.val x.2.property).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tsum_factored_union_mul  :
    (∑' n : Nat.factoredNumbers (P ∪ Q), f n.val) =
      (∑' n : Nat.factoredNumbers P, a n.val) * ∑' n : Nat.factoredNumbers Q, b n.val := by
  rw [tsum_factoredNumbers_union_eq P Q hPQ f]
  calc
    _ = ∑' x : Nat.factoredNumbers P × Nat.factoredNumbers Q, a x.1.val * b x.2.val := by
      apply tsum_congr
      intro x
      exact hmul x.1.val x.1.property x.2.val x.2.property
    _ = _ := (tsum_mul_tsum_of_summable_norm ha.norm hb.norm).symm
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_not_dvd_of_disjoint_support {P Q : Finset ℕ}
    (hPQ : Disjoint P Q) {p b : ℕ} (hp : p.Prime) (hpP : p ∈ P)
    (hb : b ∈ Nat.factoredNumbers Q) : ¬ p ∣ b := by
  intro hpb
  exact disjoint_left.mp hPQ hpP
    (Nat.primeFactors_subset_of_mem_factoredNumbers hb
      (Nat.mem_primeFactors.mpr ⟨hp, hpb, Nat.ne_zero_of_mem_factoredNumbers hb⟩))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_divisor_pool_mul_disjoint {G : Type*} (P : G → Finset ℕ) (g : G)
    (hP : ∀ p ∈ P g, p.Prime) {Q : Finset ℕ} (hPQ : Disjoint (P g) Q)
    {b : ℕ} (hb : b ∈ Nat.factoredNumbers Q) (a : ℕ) :
    physicalDivisorPool P g ((a * b : ℕ) : ℤ) = physicalDivisorPool P g (a : ℤ) := by
  ext p
  simp only [physicalDivisorPool, mem_filter]
  constructor
  · rintro ⟨hp, hab⟩
    have hab' : p ∣ a * b := by exact_mod_cast hab
    have ha : p ∣ a := ((hP p hp).dvd_mul.mp hab').resolve_right
      (prime_not_dvd_of_disjoint_support hPQ (hP p hp) hp hb)
    exact ⟨hp, by exact_mod_cast ha⟩
  · rintro ⟨hp, ha⟩
    have ha' : p ∣ a := by exact_mod_cast ha
    exact ⟨hp, by exact_mod_cast dvd_mul_of_dvd_left ha' b⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_omega_mul_disjoint {G : Type*} (P : G → Finset ℕ) (g : G)
    (hP : ∀ p ∈ P g, p.Prime) {Q : Finset ℕ} (hPQ : Disjoint (P g) Q)
    {b : ℕ} (hb : b ∈ Nat.factoredNumbers Q) (a : ℕ) :
    physicalOmega P g ((a * b : ℕ) : ℤ) = physicalOmega P g (a : ℤ) :=
  congrArg Finset.card (physical_divisor_pool_mul_disjoint P g hP hPQ hb a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_divisor_weight_mul_disjoint {G : Type*} (groups : Finset G)
    (P : G → Finset ℕ) (q : ℝ) (mass : G → ℝ) (t : G → ℕ)
    (hP : ∀ g ∈ groups, ∀ p ∈ P g, p.Prime) {Q : Finset ℕ}
    (hPQ : ∀ g ∈ groups, Disjoint (P g) Q)
    {b : ℕ} (hb : b ∈ Nat.factoredNumbers Q) (a : ℕ) :
    markedDivisorWeight groups P q mass t ((a * b : ℕ) : ℤ) =
      markedDivisorWeight groups P q mass t (a : ℤ) := by
  apply prod_congr rfl
  intro g hg
  rw [physical_omega_mul_disjoint P g (hP g hg) (hPQ g hg) hb a]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_divisor_weight_union_mul {G : Type*} [DecidableEq G]
    (I J : Finset G) (P : G → Finset ℕ) (q : ℝ) (mass : G → ℝ) (t : G → ℕ)
    (hIJ : Disjoint I J) (hP : ∀ g ∈ I ∪ J, ∀ p ∈ P g, p.Prime)
    (hPQ : ∀ g ∈ I, ∀ h ∈ J, Disjoint (P g) (P h))
    {a b : ℕ} (ha : a ∈ Nat.factoredNumbers (I.biUnion P))
    (hb : b ∈ Nat.factoredNumbers (J.biUnion P)) :
    markedDivisorWeight (I ∪ J) P q mass t ((a * b : ℕ) : ℤ) =
      markedDivisorWeight I P q mass t (a : ℤ) * markedDivisorWeight J P q mass t (b : ℤ) := by
  have hi : markedDivisorWeight I P q mass t ((a * b : ℕ) : ℤ) =
      markedDivisorWeight I P q mass t (a : ℤ) := by
    apply marked_divisor_weight_mul_disjoint I P q mass t
      (fun g hg => hP g (mem_union_left J hg)) _ hb a
    intro g hg
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨h, hh, hph⟩ := mem_biUnion.mp hq
    exact disjoint_left.mp (hPQ g hg h hh) hp hph
  have hj : markedDivisorWeight J P q mass t ((a * b : ℕ) : ℤ) =
      markedDivisorWeight J P q mass t (b : ℤ) := by
    rw [Nat.mul_comm a b]
    apply marked_divisor_weight_mul_disjoint J P q mass t
      (fun g hg => hP g (mem_union_right I hg)) _ ha b
    intro h hh
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨g, hg, hpg⟩ := mem_biUnion.mp hq
    exact disjoint_left.mp (hPQ g hg h hh) hpg hp
  change (∏ g ∈ I ∪ J, _) = _
  rw [prod_union hIJ]
  exact congrArg₂ (· * ·) hi hj
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def oneMarkedGroupTerm {G : Type*} (groups : Finset G)
    (P : G → Finset ℕ) (q : ℝ) (mass : G → ℝ) (n : ℕ) : ℝ :=
  markedDivisorWeight groups P q mass (fun _ => 1) (n : ℤ) / (n : ℝ)
section
variable
  {G : Type*}
  [sharedInstance1 : DecidableEq G]
  (groups : Finset G)
  (P : G → Finset ℕ)
  (hdisj : (groups : Set G).PairwiseDisjoint P)
  (hP : ∀ g ∈ groups, ∀ p ∈ P g, p.Prime)
include G sharedInstance1 groups P hdisj hP
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_marked_groups_summable_and_sum  (q : ℝ) (mass : G → ℝ) :
    Summable (fun n : Nat.factoredNumbers (groups.biUnion P) =>
      oneMarkedGroupTerm groups P q mass n.val) ∧
    (∑' n : Nat.factoredNumbers (groups.biUnion P), oneMarkedGroupTerm groups P q mass n.val) =
      ∏ g ∈ groups, oneMarkedHarmonicMass (P g) q (mass g) := by
  induction groups using Finset.induction_on with
  | empty =>
    simp only [biUnion_empty, oneMarkedGroupTerm,
      markedDivisorWeight, prod_empty]
    constructor
    · simpa only [one_div] using prime_supported_reciprocal_summable ∅ (by simp)
    · simpa only [Real.rpow_neg_one, prod_empty, one_div] using
        (smooth_rpow_summable_and_sum ∅ (by simp) (show (0 : ℝ) < 1 by norm_num)).2
  | @insert g S hg ih =>
    have hdisjS : (S : Set G).PairwiseDisjoint P := by
      intro i hi j hj hij
      exact hdisj (mem_insert_of_mem hi) (mem_insert_of_mem hj) hij
    have hPS : ∀ i ∈ S, ∀ p ∈ P i, p.Prime :=
      fun i hi => hP i (mem_insert_of_mem hi)
    have hPg : ∀ p ∈ P g, p.Prime := hP g (mem_insert_self g S)
    obtain ⟨hrest, hrestsum⟩ := ih hdisjS hPS
    have hcross : ∀ i ∈ ({g} : Finset G), ∀ j ∈ S, Disjoint (P i) (P j) := by
      intro i hi j hj
      have hig := mem_singleton.mp hi
      subst i
      exact hdisj (mem_insert_self g S) (mem_insert_of_mem hj)
        (by intro h; exact hg (h ▸ hj))
    have hPQ : Disjoint (P g) (S.biUnion P) := by
      apply disjoint_left.mpr
      intro p hp hq
      obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hq
      exact disjoint_left.mp (hcross g (mem_singleton_self g) j hj) hp hpj
    let a : ℕ → ℝ := fun n => markedDivisorFactor q (mass g) n.primeFactors.card 1 / (n : ℝ)
    have ha : Summable (fun n : Nat.factoredNumbers (P g) => a n.val) :=
      one_marked_harmonic_summable (P g) hPg q (mass g)
    have hmul : ∀ m ∈ Nat.factoredNumbers (P g), ∀ n ∈ Nat.factoredNumbers (S.biUnion P),
        oneMarkedGroupTerm (insert g S) P q mass (m * n) =
          a m * oneMarkedGroupTerm S P q mass n := by
      intro m hm n hn
      have hw := marked_divisor_weight_union_mul ({g} : Finset G) S P q mass (fun _ => 1)
        (disjoint_singleton_left.mpr hg)
        (by simpa only [singleton_union] using hP) hcross
        (by simpa only [singleton_biUnion] using hm) hn
      simp only [singleton_union, markedDivisorWeight, prod_singleton] at hw
      rw [physical_omega_eq_primeFactors_card P g hPg hm] at hw
      dsimp only [oneMarkedGroupTerm, markedDivisorWeight, a]
      rw [hw, Nat.cast_mul]
      ring
    constructor
    · rw [biUnion_insert]
      exact summable_factored_union_of_mul (P g) (S.biUnion P) hPQ
          (oneMarkedGroupTerm (insert g S) P q mass) a
          (oneMarkedGroupTerm S P q mass) ha hrest hmul
    · have hsum := tsum_factored_union_mul (P g) (S.biUnion P) hPQ
        (oneMarkedGroupTerm (insert g S) P q mass) a
        (oneMarkedGroupTerm S P q mass) ha hrest hmul
      rw [hrestsum] at hsum
      rw [biUnion_insert, prod_insert hg]
      exact hsum
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_marked_groups_harmonic_lower
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (mass : G → ℝ)
    (hpos : ∀ g ∈ groups, 0 < mass g)
    (hmass : ∀ g ∈ groups, (∑ p ∈ P g, 1 / (p : ℝ)) = mass g) :
    Real.exp (q * ∑ g ∈ groups, mass g) ≤
      ∑' n : Nat.factoredNumbers (groups.biUnion P), oneMarkedGroupTerm groups P q mass n.val := by
  rw [(one_marked_groups_summable_and_sum groups P hdisj hP q mass).2,
    mul_sum, Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
    (fun g hg => one_marked_harmonic_mass_ge_exp (P g) (hP g hg) hq0 hq1 (hpos g hg) (hmass g hg))
end
end
section
open Finset
end
section
open Filter Finset
open scoped Topology
end
section
open Filter Finset
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidatePHarmonicMass (s L : ℝ) : ℝ :=
  ∑ j ∈ candidatePIndices s L, ∑ p ∈ candidatePBand (s * L) j, 1 / (p : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateOneMarkedHarmonicMass (s L q : ℝ) : ℝ :=
  ∑' n : Nat.factoredNumbers ((candidatePIndices s L).biUnion (candidatePBand (s * L))),
    oneMarkedGroupTerm (candidatePIndices s L) (candidatePBand (s * L)) q
      (fun j => ∑ p ∈ candidatePBand (s * L) j, 1 / (p : ℝ)) n.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_P_harmonic_mass_nonneg (s L : ℝ) : 0 ≤ candidatePHarmonicMass s L := by
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by positivity))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_one_marked_mass_lower {s q : ℝ}
    (hs : 0 < s) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (q * candidatePHarmonicMass s L) ≤ candidateOneMarkedHarmonicMass s L q := by
  obtain ⟨v, V, hv, _, hpool⟩ := exists_candidate_P_pool_bounds hs
  filter_upwards [hpool] with L hp
  rcases hp with ⟨_, _, _, _, hpair, hdata⟩
  apply one_marked_groups_harmonic_lower (candidatePIndices s L) (candidatePBand (s * L))
    (fun i _ j _ hij => hpair hij) (fun j hj p hp => ((hdata j hj).2.2 p hp).1)
    hq0 hq1
  · exact fun j hj => hv.trans_le (hdata j hj).1
  · exact fun _ _ => rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_one_marked_mass_ge_one {s q : ℝ}
    (hs : 0 < s) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ candidateOneMarkedHarmonicMass s L q := by
  filter_upwards [eventually_candidate_one_marked_mass_lower hs hq0 hq1] with L h
  exact (Real.one_le_exp (mul_nonneg hq0 (candidate_P_harmonic_mass_nonneg s L))).trans h
end
section
open Finset
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev DistinctOrderedSupport (J : Type*) {P : Type*} (S : Finset P) :=
  {f : J ↪ P // ∀ p, p ∈ S ↔ ∃ j, f j = p}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def distinctOrderedSupportAsEquiv {J P : Type*} {S : Finset P}
    (f : DistinctOrderedSupport J S) : J ≃ S :=
  Equiv.ofBijective
    (fun j => ⟨f.val j, (f.property (f.val j)).2 ⟨j, rfl⟩⟩)
    ⟨by
      intro j k hjk
      exact f.val.injective (congrArg Subtype.val hjk),
     by
      intro p
      obtain ⟨j, hj⟩ := (f.property p.val).1 p.property
      exact ⟨j, Subtype.ext hj⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def distinctOrderedSupportOfEquiv {J P : Type*} {S : Finset P}
    (e : J ≃ S) : DistinctOrderedSupport J S :=
  ⟨{ toFun := fun j => (e j).val
     inj' := by
       intro j k hjk
       exact e.injective (Subtype.ext hjk) },
   by
    intro p
    constructor
    · intro hp
      obtain ⟨j, hj⟩ := e.surjective ⟨p, hp⟩
      exact ⟨j, congrArg Subtype.val hj⟩
    · rintro ⟨j, rfl⟩
      exact (e j).property⟩
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def retainedTupleOccupancy {ι : Type*} [DecidableEq ι] {n : ℕ}
    (p : Fin n → ι) (s : Finset (Fin n)) : ι → ℕ :=
  ∑ j ∈ s, Pi.single (p j) 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tuple_prod_eq_occupancy_prod {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [CommMonoid M] {n : ℕ} (p : Fin n → ι) (z : ι → M) :
    (∏ j, z (p j)) = ∏ i, z i ^ tupleOccupancy p i := by
  rw [← Finset.prod_fiberwise' univ p z]
  simp only [Finset.prod_const, tupleOccupancy_apply]
section
variable
  {ι : Type*}
  [sharedInstance1 : Fintype ι]
  [sharedInstance2 : DecidableEq ι]
  {n : ℕ}
  (p : Fin n → ι)
include ι sharedInstance1 sharedInstance2 n p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem retained_occupancy_generating_identity  (A D : ι → ℝ) :
    (∑ s ∈ (univ : Finset (Fin n)).powerset,
      AddMonoidAlgebra.single (retainedTupleOccupancy p s)
        ((∏ j ∈ s, A (p j)) * ∏ j ∈ univ \ s, D (p j))) =
    ∑ k ∈ Fintype.piFinset (fun i => range (tupleOccupancy p i + 1)),
      AddMonoidAlgebra.single k
        (∏ i, (Nat.choose (tupleOccupancy p i) (k i) : ℝ) *
          A i ^ k i * D i ^ (tupleOccupancy p i - k i)) := by
  let z : ι → AddMonoidAlgebra ℝ (ι → ℕ) := fun i =>
    AddMonoidAlgebra.single (Pi.single i 1) (A i) +
      AddMonoidAlgebra.single 0 (D i)
  have hpos : (∏ j, z (p j)) =
      ∑ s ∈ (univ : Finset (Fin n)).powerset,
        AddMonoidAlgebra.single (retainedTupleOccupancy p s)
          ((∏ j ∈ s, A (p j)) * ∏ j ∈ univ \ s, D (p j)) := by
    simp only [z, Finset.prod_add, AddMonoidAlgebra.prod_single,
      AddMonoidAlgebra.single_mul_single, Finset.sum_const_zero, add_zero,
      retainedTupleOccupancy]
  have hpow (i : ι) : z i ^ tupleOccupancy p i =
      ∑ k ∈ range (tupleOccupancy p i + 1),
        AddMonoidAlgebra.single (k • Pi.single i 1)
          ((Nat.choose (tupleOccupancy p i) k : ℝ) * A i ^ k *
            D i ^ (tupleOccupancy p i - k)) := by
    rw [show z i = _ from rfl, add_pow]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [AddMonoidAlgebra.single_pow, nsmul_zero,
      AddMonoidAlgebra.single_mul_single, add_zero]
    rw [mul_comm, ← nsmul_eq_mul]
    simp [mul_assoc]
  rw [← hpos, tuple_prod_eq_occupancy_prod p z]
  simp_rw [hpow]
  rw [Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hexp : (∑ i, k i • Pi.single i (1 : ℕ)) = k := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [AddMonoidAlgebra.prod_single, hexp]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_retained_eq_occupancy  (A D : ι → ℝ) (F : (ι → ℕ) → ℝ) :
    (∑ s ∈ (univ : Finset (Fin n)).powerset,
      ((∏ j ∈ s, A (p j)) * ∏ j ∈ univ \ s, D (p j)) *
        F (retainedTupleOccupancy p s)) =
    ∑ k ∈ Fintype.piFinset (fun i => range (tupleOccupancy p i + 1)),
      (∏ i, (Nat.choose (tupleOccupancy p i) (k i) : ℝ) *
        A i ^ k i * D i ^ (tupleOccupancy p i - k i)) * F k := by
  let T : AddMonoidAlgebra ℝ (ι → ℕ) →+ ℝ :=
    (Finsupp.liftAddHom (fun k => AddMonoidHom.mulRight (F k))).comp
      AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  have hT (k : ι → ℕ) (r : ℝ) : T (AddMonoidAlgebra.single k r) = r * F k := by
    simp [T]
  have h := congrArg T (retained_occupancy_generating_identity p A D)
  simpa only [map_sum, hT] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_retained_ordered_births_eq_occupancy  (A D C ν : ι → ℝ)
    (b : ℕ) (F : (ι → ℕ) → ℝ) :
    (∑ s ∈ (univ : Finset (Fin n)).powerset,
      ((∏ j ∈ s, A (p j)) * ∏ j ∈ univ \ s, D (p j)) *
        ((∑ q : Fin b → ι, (∏ j, C (q j) * ν (q j)) *
          F (retainedTupleOccupancy p s + tupleOccupancy q)) /
            (b.factorial : ℝ))) =
    ∑ k ∈ Fintype.piFinset (fun i => range (tupleOccupancy p i + 1)),
      (∏ i, (Nat.choose (tupleOccupancy p i) (k i) : ℝ) *
        A i ^ k i * D i ^ (tupleOccupancy p i - k i)) *
        ∑ l ∈ (univ : Finset ι).piAntidiag b,
          (∏ i, (C i * ν i) ^ l i / ((l i).factorial : ℝ)) * F (k + l) := by
  rw [sum_retained_eq_occupancy p A D (fun k =>
    (∑ q : Fin b → ι, (∏ j, C (q j) * ν (q j)) *
      F (k + tupleOccupancy q)) / (b.factorial : ℝ))]
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  exact sum_tuple_div_factorial_eq_occupancy (fun i => C i * ν i) b
    (fun l => F (k + l))
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostOccupancyBall {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) : Finset (ι → ℕ) :=
  (range (B + 1)).biUnion (fun b => (univ : Finset ι).piAntidiag b)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_ghostOccupancyBall {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) (m : ι → ℕ) : m ∈ ghostOccupancyBall B ↔ (∑ i, m i) ≤ B := by
  classical
  simp only [ghostOccupancyBall, mem_biUnion, mem_range, mem_piAntidiag,
    mem_univ, implies_true, and_true]
  constructor
  · rintro ⟨b, hb, hm⟩
    exact hm ▸ Nat.le_of_lt_succ hb
  · intro hm
    exact ⟨∑ i, m i, by omega, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_ghostOccupancyBall {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) (f : (ι → ℕ) → ℝ) :
    (∑ b ∈ range (B + 1), ∑ m ∈ (univ : Finset ι).piAntidiag b, f m) =
      ∑ m ∈ ghostOccupancyBall B, f m := by
  classical
  unfold ghostOccupancyBall
  rw [sum_biUnion]
  intro b hb c hc hbc
  apply disjoint_left.mpr
  intro m hm hn
  exact hbc ((mem_piAntidiag.mp hm).1.symm.trans (mem_piAntidiag.mp hn).1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_occupancy_translate_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) (k : ι → ℕ) (f : (ι → ℕ) → ℝ) :
    (∑ l ∈ ghostOccupancyBall B,
      if (∑ i, (k + l) i) ≤ B then f l else 0) =
    ∑ m ∈ ghostOccupancyBall B, if ∀ i, k i ≤ m i then f (m - k) else 0 := by
  classical
  rw [← sum_filter, ← sum_filter]
  apply sum_bij (fun l _ => k + l)
  · intro l hl
    rw [mem_filter] at hl ⊢
    exact ⟨(mem_ghostOccupancyBall B _).mpr hl.2, fun i => Nat.le_add_right _ _⟩
  · intro l hl l' hl' h
    exact add_left_cancel h
  · intro m hm
    rw [mem_filter] at hm
    have hsum : (∑ i, (m - k) i) ≤ B :=
      (sum_le_sum (fun i _ => Nat.sub_le (m i) (k i))).trans
        ((mem_ghostOccupancyBall B m).mp hm.1)
    have heq : k + (m - k) = m := by
      ext i
      exact Nat.add_sub_of_le (hm.2 i)
    refine ⟨m - k, ?_, heq⟩
    exact mem_filter.mpr ⟨(mem_ghostOccupancyBall B _).mpr hsum,
      by simpa only [heq] using (mem_ghostOccupancyBall B m).mp hm.1⟩
  · intro l hl
    congr 1
    ext i
    exact (Nat.add_sub_cancel_left (k i) (l i)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_occupancy_triangular_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (B : ℕ) (f : (ι → ℕ) → (ι → ℕ) → ℝ) :
    (∑ k ∈ Fintype.piFinset (fun i => range (n i + 1)),
      ∑ l ∈ ghostOccupancyBall B,
        if (∑ i, (k + l) i) ≤ B then f k l else 0) =
    ∑ m ∈ ghostOccupancyBall B,
      ∑ k ∈ Fintype.piFinset (fun i => range (min (n i) (m i) + 1)),
        f k (m - k) := by
  classical
  simp_rw [ghost_occupancy_translate_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  rw [← sum_filter]
  have hset : (Fintype.piFinset (fun i => range (n i + 1))).filter
      (fun k => ∀ i, k i ≤ m i) =
      Fintype.piFinset (fun i => range (min (n i) (m i) + 1)) := by
    ext k
    simp only [mem_filter, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff,
      le_min_iff]
    exact forall_and.symm
  rw [hset]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostRetainedCoefficient {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (A D : ι → ℝ) (k : ι → ℕ) : ℝ :=
  ∏ i, (Nat.choose (n i) (k i) : ℝ) * A i ^ k i * D i ^ (n i - k i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostBirthCoefficient {ι : Type*} [Fintype ι]
    (C ν : ι → ℝ) (l : ι → ℕ) : ℝ :=
  ∏ i, (C i * ν i) ^ l i / ((l i).factorial : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_kernel_product_retained_births {ι : Type*} [Fintype ι]
    [DecidableEq ι] (n m : ι → ℕ) (A D C ν : ι → ℝ) :
    (∏ i, ghostKernel (A i) (D i) (C i) (ν i) (n i) (m i)) =
    ∑ k ∈ Fintype.piFinset (fun i => range (min (n i) (m i) + 1)),
      ghostRetainedCoefficient n A D k * ghostBirthCoefficient C ν (m - k) := by
  simp only [ghostKernel]
  rw [prod_univ_sum]
  apply sum_congr rfl
  intro k hk
  unfold ghostRetainedCoefficient ghostBirthCoefficient
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  simp only [Pi.sub_apply]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_ghost_row_eq_kernel_product {ι : Type*} [Fintype ι]
    [DecidableEq ι] {N : ℕ} (p : Fin N → ι) (A D C ν : ι → ℝ)
    (B : ℕ) (F : (ι → ℕ) → ℝ) :
    (∑ b ∈ range (B + 1), ∑ s ∈ (univ : Finset (Fin N)).powerset,
      ((∏ j ∈ s, A (p j)) * ∏ j ∈ univ \ s, D (p j)) *
        ((∑ q : Fin b → ι, (∏ j, C (q j) * ν (q j)) *
          (if (∑ i, (retainedTupleOccupancy p s + tupleOccupancy q) i) ≤ B then
            F (retainedTupleOccupancy p s + tupleOccupancy q) else 0)) /
              (b.factorial : ℝ))) =
    ∑ m ∈ ghostOccupancyBall B,
      (∏ i, ghostKernel (A i) (D i) (C i) (ν i) (tupleOccupancy p i) (m i)) *
        F m := by
  classical
  calc
    _ = ∑ b ∈ range (B + 1),
        ∑ k ∈ Fintype.piFinset (fun i => range (tupleOccupancy p i + 1)),
          ghostRetainedCoefficient (tupleOccupancy p) A D k *
            ∑ l ∈ (univ : Finset ι).piAntidiag b,
              ghostBirthCoefficient C ν l *
                (if (∑ i, (k + l) i) ≤ B then F (k + l) else 0) := by
      apply sum_congr rfl
      intro b hb
      exact sum_retained_ordered_births_eq_occupancy p A D C ν b
        (fun m => if (∑ i, m i) ≤ B then F m else 0)
    _ = ∑ k ∈ Fintype.piFinset (fun i => range (tupleOccupancy p i + 1)),
        ∑ l ∈ ghostOccupancyBall B,
          if (∑ i, (k + l) i) ≤ B then
            ghostRetainedCoefficient (tupleOccupancy p) A D k *
              ghostBirthCoefficient C ν l * F (k + l) else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      simp_rw [mul_sum]
      rw [← sum_ghostOccupancyBall]
      apply sum_congr rfl
      intro b hb
      apply sum_congr rfl
      intro l hl
      split_ifs <;> ring
    _ = ∑ m ∈ ghostOccupancyBall B,
        ∑ k ∈ Fintype.piFinset (fun i => range (min (tupleOccupancy p i) (m i) + 1)),
          ghostRetainedCoefficient (tupleOccupancy p) A D k *
            ghostBirthCoefficient C ν (m - k) * F (k + (m - k)) :=
      ghost_occupancy_triangular_sum (tupleOccupancy p) B _
    _ = _ := by
      apply sum_congr rfl
      intro m hm
      rw [ghost_kernel_product_retained_births, sum_mul]
      apply sum_congr rfl
      intro k hk
      have hkm : k ≤ m := by
        intro i
        have h := (Fintype.mem_piFinset.mp hk) i
        simp only [mem_range, Nat.lt_succ_iff, le_min_iff] at h
        exact h.2
      have heq : k + (m - k) = m := by
        ext i
        exact Nat.add_sub_of_le (hkm i)
      rw [heq]
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def complexOrderedGhostRow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ℕ} (p : Fin N → ι) (A D C ν : ι → ℝ) (B : ℕ)
    (F : (ι → ℕ) → ℂ) : ℂ :=
  ∑ b ∈ range (B + 1), ∑ s ∈ (univ : Finset (Fin N)).powerset,
    ∑ q : Fin b → ι,
      ((((∏ j ∈ s, A (p j)) * ∏ j ∈ univ \ s, D (p j)) *
        (∏ j, C (q j) * ν (q j)) / (b.factorial : ℝ) : ℝ) : ℂ) *
        (if (∑ i, (retainedTupleOccupancy p s + tupleOccupancy q) i) ≤ B then
          F (retainedTupleOccupancy p s + tupleOccupancy q) else 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem complex_ordered_ghost_row_eq_kernel_product {ι : Type*} [Fintype ι]
    [DecidableEq ι] {N : ℕ} (p : Fin N → ι) (A D C ν : ι → ℝ)
    (B : ℕ) (F : (ι → ℕ) → ℂ) :
    complexOrderedGhostRow p A D C ν B F =
      ∑ m ∈ ghostOccupancyBall B,
        ((∏ i, ghostKernel (A i) (D i) (C i) (ν i) (tupleOccupancy p i) (m i) : ℝ) : ℂ) *
          F m := by
  have hr (f : (ι → ℕ) → ℝ) :
      (∑ b ∈ range (B + 1), ∑ s ∈ (univ : Finset (Fin N)).powerset,
        ∑ q : Fin b → ι,
          (((∏ j ∈ s, A (p j)) * ∏ j ∈ univ \ s, D (p j)) *
            (∏ j, C (q j) * ν (q j)) / (b.factorial : ℝ)) *
            (if (∑ i, (retainedTupleOccupancy p s + tupleOccupancy q) i) ≤ B then
              f (retainedTupleOccupancy p s + tupleOccupancy q) else 0)) =
      ∑ m ∈ ghostOccupancyBall B,
        (∏ i, ghostKernel (A i) (D i) (C i) (ν i) (tupleOccupancy p i) (m i)) * f m := by
    simpa only [sum_div, mul_sum, div_mul_eq_mul_div, mul_div_assoc, mul_assoc] using
      ordered_ghost_row_eq_kernel_product p A D C ν B f
  apply Complex.ext
  · simpa only [complexOrderedGhostRow, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, apply_ite,
      Complex.zero_re] using hr (fun m => (F m).re)
  · simpa only [complexOrderedGhostRow, Complex.im_sum, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, apply_ite,
      Complex.zero_im] using hr (fun m => (F m).im)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostBoundedTotalCutoff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) : Finset (ι → Fin (B + 1)) :=
  univ.filter (fun x => (∑ i, (x i : ℕ)) ≤ B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostBoundedTest {ι : Type*} [Fintype ι] (B : ℕ)
    (f : (ι → Fin (B + 1)) → ℂ) (m : ι → ℕ) : ℂ :=
  if h : ∀ i, m i ≤ B then f (fun i => ⟨m i, Nat.lt_succ_of_le (h i)⟩) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghostBoundedTest_coe {ι : Type*} [Fintype ι] (B : ℕ)
    (f : (ι → Fin (B + 1)) → ℂ) (x : ι → Fin (B + 1)) :
    ghostBoundedTest B f (fun i => (x i : ℕ)) = f x := by
  unfold ghostBoundedTest
  rw [dif_pos (fun i => Nat.le_of_lt_succ (x i).isLt)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_nat_row_eq_memory_action {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) (A D C ν : ι → ℝ) (f : (ι → Fin (B + 1)) → ℂ)
    (x : ι → Fin (B + 1)) :
    (∑ m ∈ ghostOccupancyBall B,
      ((∏ i, ghostKernel (A i) (D i) (C i) (ν i) (x i) (m i) : ℝ) : ℂ) *
        ghostBoundedTest B f m) =
      ghostMemoryAction (ghostBoundedTotalCutoff B) A D C ν f x := by
  classical
  symm
  unfold ghostMemoryAction
  apply sum_bij (fun y _ => fun i => (y i : ℕ))
  · intro y hy
    apply (mem_ghostOccupancyBall B _).mpr
    simpa only [ghostBoundedTotalCutoff, mem_filter, mem_univ, true_and] using hy
  · intro y hy z hz heq
    funext i
    exact Fin.ext (congrFun heq i)
  · intro m hm
    have htotal := (mem_ghostOccupancyBall B m).mp hm
    have hbound (i : ι) : m i ≤ B :=
      (single_le_sum (fun j _ => Nat.zero_le (m j)) (mem_univ i)).trans htotal
    let y : ι → Fin (B + 1) := fun i => ⟨m i, Nat.lt_succ_of_le (hbound i)⟩
    refine ⟨y, ?_, rfl⟩
    simpa only [ghostBoundedTotalCutoff, mem_filter, mem_univ, true_and] using htotal
  · intro y hy
    rw [ghostBoundedTest_coe]
    simp only [ghostMemoryKernel, Complex.ofReal_prod]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostOccupancyTuple {ι : Type*} [Fintype ι] {B : ℕ}
    (x : ι → Fin (B + 1)) :
    Fin (Fintype.card (Σ i, Fin (x i : ℕ))) → ι :=
  fun j => ((Fintype.equivFin (Σ i, Fin (x i : ℕ))).symm j).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghostOccupancyTuple_occupancy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : ℕ} (x : ι → Fin (B + 1)) :
    tupleOccupancy (ghostOccupancyTuple x) = fun i => (x i : ℕ) := by
  unfold tupleOccupancy ghostOccupancyTuple
  rw [(Fintype.equivFin (Σ i, Fin (x i : ℕ))).symm.sum_comp
    (fun a : Σ i, Fin (x i : ℕ) => (Pi.single a.1 1 : ι → ℕ))]
  rw [Fintype.sum_sigma]
  ext i
  simp [Finset.sum_apply, Pi.single_apply]
end
section
open Finset
end
section
open Finset
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def distinctBirthRange {P : Type*} {b : ℕ} (f : Fin b ↪ P) : Finset P :=
  univ.map f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem distinct_birth_range_equiv {P : Type*} {b : ℕ} (B : Finset P)
    (e : Fin b ≃ B) : distinctBirthRange (distinctOrderedSupportOfEquiv e).val = B := by
  classical
  ext p
  simp only [distinctBirthRange, mem_map, mem_univ, true_and]
  exact ((distinctOrderedSupportOfEquiv e).property p).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def distinctBirthSupportEquiv (P : Type*) (b : ℕ) :
    (Σ B : Finset P, Fin b ≃ B) ≃ (Fin b ↪ P) :=
  Equiv.ofBijective (fun z => (distinctOrderedSupportOfEquiv z.2).val) (by
    classical
    constructor
    · rintro ⟨B, e⟩ ⟨C, f⟩ h
      change (distinctOrderedSupportOfEquiv e).val = (distinctOrderedSupportOfEquiv f).val at h
      have hBC : B = C := by
        rw [← distinct_birth_range_equiv B e, ← distinct_birth_range_equiv C f, h]
      subst C
      have hef : e = f := by
        ext j
        exact congrArg (fun g : Fin b ↪ P => g j) h
      subst f
      rfl
    · intro f
      let g : DistinctOrderedSupport (Fin b) (distinctBirthRange f) := ⟨f, by
        intro p
        simp only [distinctBirthRange, mem_map, mem_univ, true_and]⟩
      refine ⟨⟨distinctBirthRange f, distinctOrderedSupportAsEquiv g⟩, ?_⟩
      ext j
      rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem distinct_birth_fixed_length_sum {P : Type*} [Fintype P] [DecidableEq P]
    (b : ℕ) (w : P → ℝ) (F : Finset P → ℝ) :
    (∑ f : Fin b ↪ P, (∏ j, w (f j)) * F (distinctBirthRange f)) / (b.factorial : ℝ) =
      ∑ B : Finset P, if B.card = b then (∏ p ∈ B, w p) * F B else 0 := by
  classical
  rw [← (distinctBirthSupportEquiv P b).sum_comp]
  rw [Fintype.sum_sigma, sum_div]
  apply sum_congr rfl
  intro B _
  have hterm (e : Fin b ≃ B) :
      (∏ j, w ((distinctOrderedSupportOfEquiv e).val j)) *
          F (distinctBirthRange (distinctOrderedSupportOfEquiv e).val) =
        (∏ p ∈ B, w p) * F B := by
    rw [distinct_birth_range_equiv]
    congr 1
    calc
      _ = ∏ p : B, w p.val := e.prod_comp (fun p : B => w p.val)
      _ = _ := prod_coe_sort B w
  change (∑ e : Fin b ≃ B,
    (∏ j, w ((distinctOrderedSupportOfEquiv e).val j)) *
      F (distinctBirthRange (distinctOrderedSupportOfEquiv e).val)) / _ = _
  simp_rw [hterm]
  by_cases hB : B.card = b
  · have hcard : Fintype.card (Fin b ≃ B) = b.factorial := by
      have hsz : Fintype.card (Fin b) = Fintype.card B := by simpa using hB.symm
      simpa only [Fintype.card_fin] using Fintype.card_equiv (Fintype.equivOfCardEq hsz)
    simp only [hB, if_true, sum_const, card_univ, nsmul_eq_mul, hcard]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b))
  · have he : IsEmpty (Fin b ≃ B) := ⟨fun e => hB (by
        simpa only [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr e).symm)⟩
    simp [hB]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem distinct_birth_batch_sum {P : Type*} [Fintype P] [DecidableEq P]
    (w : P → ℝ) (F : Finset P → ℝ) :
    (∑ b ∈ range (Fintype.card P + 1),
      (∑ f : Fin b ↪ P, (∏ j, w (f j)) * F (distinctBirthRange f)) / (b.factorial : ℝ)) =
      ∑ B : Finset P, (∏ p ∈ B, w p) * F B := by
  simp_rw [distinct_birth_fixed_length_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  have hB : B.card ∈ range (Fintype.card P + 1) := by
    simp only [mem_range]
    exact Nat.lt_succ_of_le (card_le_univ B)
  simp [hB]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem distinct_birth_measured_coefficient (η V ρ β : ℝ) (hV : V ≠ 0) :
    (-η * V / ρ) * (β / V) = -β * η / ρ := by
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem distinct_birth_subtype_subsets {P : Type*} [DecidableEq P]
    (U : Finset P) (F : Finset P → ℝ) :
    (∑ B : Finset U, F (B.map (Function.Embedding.subtype (fun p => p ∈ U)))) =
      ∑ B ∈ U.powerset, F B := by
  classical
  apply sum_bij (fun B _ => B.map (Function.Embedding.subtype (fun p => p ∈ U)))
  · intro B _
    apply mem_powerset.mpr
    intro p hp
    exact property_of_mem_map_subtype B hp
  · intro B _ C _ h
    exact map_injective _ h
  · intro B hB
    refine ⟨B.subtype (fun p => p ∈ U), mem_univ _, ?_⟩
    exact subtype_map_of_mem (fun p hp => mem_powerset.mp hB hp)
  · intro B _
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem distinct_birth_pool_sum {P : Type*} [DecidableEq P]
    (U : Finset P) (w : P → ℝ) (F : Finset P → ℝ) :
    (∑ b ∈ range (U.card + 1),
      (∑ f : Fin b ↪ U, (∏ j, w (f j).val) *
        F ((distinctBirthRange f).map (Function.Embedding.subtype (fun p => p ∈ U)))) /
          (b.factorial : ℝ)) =
      ∑ B ∈ U.powerset, (∏ p ∈ B, w p) * F B := by
  classical
  calc
    _ = ∑ B : Finset U, (∏ p ∈ B, w p.val) *
        F (B.map (Function.Embedding.subtype (fun p => p ∈ U))) := by
      simpa only [Fintype.card_coe] using distinct_birth_batch_sum
        (fun p : U => w p.val) (fun B => F (B.map (Function.Embedding.subtype (fun p => p ∈ U))))
    _ = ∑ B : Finset U, (∏ p ∈ B.map (Function.Embedding.subtype (fun p => p ∈ U)), w p) *
        F (B.map (Function.Embedding.subtype (fun p => p ∈ U))) := by
      simp only [prod_map, Function.Embedding.coe_subtype]
    _ = _ := distinct_birth_subtype_subsets U (fun B => (∏ p ∈ B, w p) * F B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem distinct_birth_measured_product {P : Type*} (β : P → ℝ)
    (η V ρ : ℝ) (hV : V ≠ 0) (b : ℕ) (f : Fin b → P) :
    (-η * V / ρ) ^ b * (∏ j, β (f j) / V) = ∏ j, -β (f j) * η / ρ := by
  calc
    _ = ∏ j : Fin b, (-η * V / ρ) * (β (f j) / V) := by
      rw [prod_mul_distrib]
      simp only [prod_const, card_univ, Fintype.card_fin]
    _ = _ := by simp_rw [distinct_birth_measured_coefficient η V ρ _ hV]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem distinct_birth_measured_pool_sum {P : Type*} [DecidableEq P]
    (U : Finset P) (β : P → ℝ) (η V ρ : ℝ) (hV : V ≠ 0) (F : Finset P → ℝ) :
    (∑ b ∈ range (U.card + 1),
      (∑ f : Fin b ↪ U, ((-η * V / ρ) ^ b * (∏ j, β (f j).val / V)) *
        F ((distinctBirthRange f).map (Function.Embedding.subtype (fun p => p ∈ U)))) /
          (b.factorial : ℝ)) =
      ∑ B ∈ U.powerset, (∏ p ∈ B, -β p * η / ρ) * F B := by
  simp_rw [distinct_birth_measured_product β η V ρ hV]
  exact distinct_birth_pool_sum U (fun p => -β p * η / ρ) F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_transition_measured_births {I : Type*} [Fintype I] [DecidableEq I]
    {R : I → Type*} [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    (a : I → Bool) (h : (i : I) → R i) (β : I → ℝ) (η V ρ : ℝ) (hV : V ≠ 0)
    (y : (i : I) → GhostPhaseState (R i)) (hy : ghostPhaseMask a y)
    (F : ((i : I) → GhostPhaseState (R i)) → ℝ) :
    (∑ x, (∏ i, ghostPhaseDampedVisit (a i) (h i) η (β i) ρ (x i) (y i)) * F x) =
      ∑ A ∈ (ghostVisitDeaths a h y).powerset,
        ((∏ _i ∈ A, -η / ρ) *
          (∏ _i ∈ ghostVisitDeaths a h y \ A, (1 - η) / ρ ^ 2)) *
        (∑ b ∈ range ((ghostVisitBirths a y).card + 1),
          (∑ f : Fin b ↪ ghostVisitBirths a y,
            ((-η * V / ρ) ^ b * (∏ j, β (f j).val / V)) *
              F (ghostVisitBatchOutput h y A ((distinctBirthRange f).map
                (Function.Embedding.subtype (fun p => p ∈ ghostVisitBirths a y))))) /
            (b.factorial : ℝ)) := by
  rw [ghost_phase_transition_batches a h (fun _ => η) β (fun _ => ρ) y hy F]
  apply sum_congr rfl
  intro A _
  rw [distinct_birth_measured_pool_sum (ghostVisitBirths a y) β η V ρ hV
    (fun B => F (ghostVisitBatchOutput h y A B))]
  simp only [ghostVisitBatchWeight, mul_sum, mul_assoc]
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tuple_occupancy_total {I : Type*} [Fintype I] [DecidableEq I]
    {n : ℕ} (p : Fin n → I) : (∑ i, tupleOccupancy p i) = n := by
  simp only [tupleOccupancy, Finset.sum_apply]
  rw [sum_comm]
  simp [Pi.single_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tuple_occupancy_permutation {I : Type*} [DecidableEq I]
    {n : ℕ} (p q : Fin n → I) (hpq : tupleOccupancy p = tupleOccupancy q) :
    ∃ e : Equiv.Perm (Fin n), ∀ j, q (e j) = p j := by
  classical
  have hc (i : I) : Fintype.card {j : Fin n // p j = i} =
      Fintype.card {j : Fin n // q j = i} := by
    simpa only [Fintype.card_subtype, ← tupleOccupancy_apply] using congrFun hpq i
  let e : ∀ i, {j : Fin n // p j = i} ≃ {j : Fin n // q j = i} :=
    fun i => Fintype.equivOfCardEq (hc i)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev FiniteOrderedTuple (I : Type*) := Σ n : ℕ, Fin n → I
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def orderedTupleOccupancy {I : Type*} [DecidableEq I]
    (p : FiniteOrderedTuple I) : I → ℕ := tupleOccupancy p.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def OrderedTupleSymmetric {I K : Type*} (F : FiniteOrderedTuple I → K) : Prop :=
  ∀ n (p : Fin n → I) (e : Equiv.Perm (Fin n)), F ⟨n, p ∘ e⟩ = F ⟨n, p⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symmetric_tuple_equal_on_occupancy {I K : Type*}
    [Fintype I] [DecidableEq I] (F : FiniteOrderedTuple I → K)
    (hF : OrderedTupleSymmetric F) (p q : FiniteOrderedTuple I)
    (hpq : orderedTupleOccupancy p = orderedTupleOccupancy q) : F p = F q := by
  rcases p with ⟨n,p⟩
  rcases q with ⟨m,q⟩
  have hnm : n = m := by
    rw [← tuple_occupancy_total p, ← tuple_occupancy_total q]
    exact congrArg (fun k : I → ℕ => ∑ i, k i) hpq
  subst m
  obtain ⟨e,he⟩ := tuple_occupancy_permutation p q hpq
  have hfun : p = q ∘ e := by funext j; exact (he j).symm
  rw [hfun]
  exact hF n q e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def symmetricOccupancyFunction {I K : Type*}
    [DecidableEq I] [Zero K] (F : FiniteOrderedTuple I → K) (k : I → ℕ) : K := by
  classical
  exact if hk : ∃ p : FiniteOrderedTuple I, orderedTupleOccupancy p = k
    then F (Classical.choose hk) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symmetric_occupancy_function_apply {I K : Type*}
    [Fintype I] [DecidableEq I] [Zero K] (F : FiniteOrderedTuple I → K)
    (hF : OrderedTupleSymmetric F) (p : FiniteOrderedTuple I) :
    symmetricOccupancyFunction F (orderedTupleOccupancy p) = F p := by
  classical
  have hp : ∃ q : FiniteOrderedTuple I, orderedTupleOccupancy q = orderedTupleOccupancy p :=
    ⟨p,rfl⟩
  simp only [symmetricOccupancyFunction, dif_pos hp]
  exact symmetric_tuple_equal_on_occupancy F hF _ p (Classical.choose_spec hp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symmetric_ordered_measure_eq_occupancy {I : Type*}
    [Fintype I] [DecidableEq I] (ν : I → ℝ)
    (F : FiniteOrderedTuple I → ℝ) (hF : OrderedTupleSymmetric F) (n : ℕ) :
    (∑ p : Fin n → I, (∏ j, ν (p j)) * F ⟨n,p⟩) / (n.factorial : ℝ) =
      ∑ k ∈ (univ : Finset I).piAntidiag n,
        (∏ i, ν i ^ k i / ((k i).factorial : ℝ)) * symmetricOccupancyFunction F k := by
  have h := sum_tuple_div_factorial_eq_occupancy ν n (symmetricOccupancyFunction F)
  have hp (p : Fin n → I) : symmetricOccupancyFunction F (tupleOccupancy p) = F ⟨n,p⟩ :=
    symmetric_occupancy_function_apply F hF ⟨n,p⟩
  simpa only [hp] using h
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symmetric_occupancy_norm_sq {I : Type*} [DecidableEq I]
    (F : FiniteOrderedTuple I → ℂ) (k : I → ℕ) :
    symmetricOccupancyFunction (fun p => ‖F p‖ ^ 2) k =
      ‖symmetricOccupancyFunction F k‖ ^ 2 := by
  classical
  unfold symmetricOccupancyFunction
  split_ifs <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symmetric_ordered_l2_measure_eq_occupancy {I : Type*}
    [Fintype I] [DecidableEq I] (ν : I → ℝ)
    (F : FiniteOrderedTuple I → ℂ) (hF : OrderedTupleSymmetric F) (n : ℕ) :
    (∑ p : Fin n → I, (∏ j, ν (p j)) * ‖F ⟨n,p⟩‖ ^ 2) / (n.factorial : ℝ) =
      ∑ k ∈ (univ : Finset I).piAntidiag n,
        (∏ i, ν i ^ k i / ((k i).factorial : ℝ)) *
          ‖symmetricOccupancyFunction F k‖ ^ 2 := by
  have hnorm : OrderedTupleSymmetric (fun p => ‖F p‖ ^ 2) := by
    intro m p e
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (hF m p e)
  have h := symmetric_ordered_measure_eq_occupancy ν (fun p => ‖F p‖ ^ 2) hnorm n
  simpa only [symmetric_occupancy_norm_sq] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symmetric_ordered_l2_cutoff_eq_occupancy {I : Type*}
    [Fintype I] [DecidableEq I] (ν : I → ℝ)
    (F : FiniteOrderedTuple I → ℂ) (hF : OrderedTupleSymmetric F) (B : ℕ) :
    (∑ n ∈ range (B + 1),
      (∑ p : Fin n → I, (∏ j, ν (p j)) * ‖F ⟨n,p⟩‖ ^ 2) / (n.factorial : ℝ)) =
      ∑ k ∈ ghostOccupancyBall (ι := I) B,
        (∏ i, ν i ^ k i / ((k i).factorial : ℝ)) *
          ‖symmetricOccupancyFunction F k‖ ^ 2 := by
  simp_rw [symmetric_ordered_l2_measure_eq_occupancy ν F hF]
  exact sum_ghostOccupancyBall B _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_occupancy_ball_sum_bounded {I M : Type*}
    [Fintype I] [DecidableEq I] [AddCommMonoid M]
    (B : ℕ) (F : (I → ℕ) → M) :
    (∑ m ∈ ghostOccupancyBall B, F m) =
      ∑ x ∈ ghostBoundedTotalCutoff B, F (fun i => (x i : ℕ)) := by
  classical
  symm
  apply sum_bij (fun x _ => fun i => (x i : ℕ))
  · intro x hx
    apply (mem_ghostOccupancyBall B _).mpr
    simpa only [ghostBoundedTotalCutoff, mem_filter, mem_univ, true_and] using hx
  · intro x hx y hy hxy
    funext i
    exact Fin.ext (congrFun hxy i)
  · intro m hm
    have htotal := (mem_ghostOccupancyBall B m).mp hm
    have hbound (i : I) : m i ≤ B :=
      (single_le_sum (fun j _ => Nat.zero_le (m j)) (mem_univ i)).trans htotal
    let x : I → Fin (B + 1) := fun i => ⟨m i, Nat.lt_succ_of_le (hbound i)⟩
    refine ⟨x, ?_, rfl⟩
    simpa only [ghostBoundedTotalCutoff, mem_filter, mem_univ, true_and] using htotal
  · intro x hx
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symmetric_ordered_l2_cutoff_eq_bounded {I : Type*}
    [Fintype I] [DecidableEq I] (ν : I → ℝ)
    (F : FiniteOrderedTuple I → ℂ) (hF : OrderedTupleSymmetric F) (B : ℕ) :
    (∑ n ∈ range (B + 1),
      (∑ p : Fin n → I, (∏ j, ν (p j)) * ‖F ⟨n,p⟩‖ ^ 2) / (n.factorial : ℝ)) =
      ∑ x ∈ ghostBoundedTotalCutoff B, ghostMemoryWeight ν x *
        ‖symmetricOccupancyFunction F (fun i => (x i : ℕ))‖ ^ 2 := by
  rw [symmetric_ordered_l2_cutoff_eq_occupancy ν F hF B,
    ghost_occupancy_ball_sum_bounded]
  rfl
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def retainedOrderedTuple {ι : Type*} {N : ℕ} (p : Fin N → ι)
    (s : Finset (Fin N)) : Fin s.card → ι :=
  fun j => p ((s.equivFin.symm j).val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem retained_ordered_tuple_occupancy {ι : Type*} [DecidableEq ι] {N : ℕ}
    (p : Fin N → ι) (s : Finset (Fin N)) :
    tupleOccupancy (retainedOrderedTuple p s) = retainedTupleOccupancy p s := by
  unfold tupleOccupancy retainedOrderedTuple retainedTupleOccupancy
  rw [s.equivFin.symm.sum_comp (fun j : s => (Pi.single (p j.val) 1 : ι → ℕ))]
  exact sum_coe_sort s (fun j => (Pi.single (p j) 1 : ι → ℕ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tuple_occupancy_append {ι : Type*} [DecidableEq ι] {m n : ℕ}
    (p : Fin m → ι) (q : Fin n → ι) :
    tupleOccupancy (Fin.addCases p q) = tupleOccupancy p + tupleOccupancy q := by
  unfold tupleOccupancy
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def retainedBirthTuple {ι : Type*} {N b : ℕ} (p : Fin N → ι)
    (s : Finset (Fin N)) (q : Fin b → ι) : FiniteOrderedTuple ι :=
  ⟨s.card + b, Fin.addCases (retainedOrderedTuple p s) q⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem retained_birth_tuple_occupancy {ι : Type*} [DecidableEq ι] {N b : ℕ}
    (p : Fin N → ι) (s : Finset (Fin N)) (q : Fin b → ι) :
    orderedTupleOccupancy (retainedBirthTuple p s q) =
      retainedTupleOccupancy p s + tupleOccupancy q := by
  exact (tuple_occupancy_append (retainedOrderedTuple p s) q).trans
    (congrArg (fun k => k + tupleOccupancy q) (retained_ordered_tuple_occupancy p s))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem retained_birth_tuple_total {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N b : ℕ} (p : Fin N → ι) (s : Finset (Fin N)) (q : Fin b → ι) :
    (∑ i, (retainedTupleOccupancy p s + tupleOccupancy q) i) = s.card + b := by
  rw [← retained_birth_tuple_occupancy]
  exact tuple_occupancy_total (retainedBirthTuple p s q).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symmetric_retained_birth_test {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N b : ℕ} (F : FiniteOrderedTuple ι → ℂ) (hF : OrderedTupleSymmetric F)
    (p : Fin N → ι) (s : Finset (Fin N)) (q : Fin b → ι) :
    F (retainedBirthTuple p s q) =
      symmetricOccupancyFunction F (retainedTupleOccupancy p s + tupleOccupancy q) := by
  rw [← retained_birth_tuple_occupancy]
  exact (symmetric_occupancy_function_apply F hF (retainedBirthTuple p s q)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def symmetricOrderedGhostRow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ℕ} (p : Fin N → ι) (A D C ν : ι → ℝ) (B : ℕ)
    (F : FiniteOrderedTuple ι → ℂ) : ℂ :=
  ∑ b ∈ range (B + 1), ∑ s ∈ (univ : Finset (Fin N)).powerset,
    ∑ q : Fin b → ι,
      ((((∏ j ∈ s, A (p j)) * ∏ j ∈ univ \ s, D (p j)) *
        (∏ j, C (q j) * ν (q j)) / (b.factorial : ℝ) : ℝ) : ℂ) *
        (if s.card + b ≤ B then F (retainedBirthTuple p s q) else 0)
section
variable
  {ι : Type*}
  [sharedInstance1 : Fintype ι]
  [sharedInstance2 : DecidableEq ι]
  {N : ℕ}
  (p : Fin N → ι)
  (A D C ν : ι → ℝ)
  (B : ℕ)
  (F : FiniteOrderedTuple ι → ℂ)
  (hF : OrderedTupleSymmetric F)
include ι sharedInstance1 sharedInstance2 N p A D C ν B F hF
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symmetric_ordered_ghost_row_eq_occupancy_row  :
    symmetricOrderedGhostRow p A D C ν B F =
      complexOrderedGhostRow p A D C ν B (symmetricOccupancyFunction F) := by
  unfold symmetricOrderedGhostRow complexOrderedGhostRow
  simp_rw [symmetric_retained_birth_test F hF, retained_birth_tuple_total]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symmetric_ordered_ghost_row_eq_kernel_product  :
    symmetricOrderedGhostRow p A D C ν B F =
      ∑ m ∈ ghostOccupancyBall B,
        ((∏ i, ghostKernel (A i) (D i) (C i) (ν i) (tupleOccupancy p i) (m i) : ℝ) : ℂ) *
          symmetricOccupancyFunction F m := by
  rw [symmetric_ordered_ghost_row_eq_occupancy_row p A D C ν B F hF]
  exact complex_ordered_ghost_row_eq_kernel_product p A D C ν B _
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghostBoundedTest_lift_of_total {ι : Type*} [Fintype ι] (B : ℕ)
    (G : (ι → ℕ) → ℂ) (m : ι → ℕ) (hm : (∑ i, m i) ≤ B) :
    ghostBoundedTest B (fun x => G (fun i => (x i : ℕ))) m = G m := by
  have hi (i : ι) : m i ≤ B :=
    (single_le_sum (fun j _ => Nat.zero_le (m j)) (mem_univ i)).trans hm
  unfold ghostBoundedTest
  rw [dif_pos hi]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symmetric_ordered_ghost_row_eq_memory_action {ι : Type*} [Fintype ι]
    [DecidableEq ι] {N : ℕ} (p : Fin N → ι) (A D C ν : ι → ℝ) (B : ℕ)
    (F : FiniteOrderedTuple ι → ℂ) (hF : OrderedTupleSymmetric F)
    (x : ι → Fin (B + 1)) (hp : tupleOccupancy p = fun i => (x i : ℕ)) :
    symmetricOrderedGhostRow p A D C ν B F =
      ghostMemoryAction (ghostBoundedTotalCutoff B) A D C ν
        (fun y => symmetricOccupancyFunction F (fun i => (y i : ℕ))) x := by
  rw [symmetric_ordered_ghost_row_eq_kernel_product p A D C ν B F hF, hp,
    ← ghost_nat_row_eq_memory_action]
  apply sum_congr rfl
  intro m hm
  rw [ghostBoundedTest_lift_of_total B _ m ((mem_ghostOccupancyBall B m).mp hm)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symmetric_ordered_ghost_row_occupancy_congr {ι : Type*} [Fintype ι]
    [DecidableEq ι] {N M : ℕ} (p : Fin N → ι) (q : Fin M → ι)
    (A D C ν : ι → ℝ) (B : ℕ) (F : FiniteOrderedTuple ι → ℂ)
    (hF : OrderedTupleSymmetric F) (hpq : tupleOccupancy p = tupleOccupancy q) :
    symmetricOrderedGhostRow p A D C ν B F = symmetricOrderedGhostRow q A D C ν B F := by
  rw [symmetric_ordered_ghost_row_eq_kernel_product p A D C ν B F hF,
    symmetric_ordered_ghost_row_eq_kernel_product q A D C ν B F hF, hpq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def symmetricOrderedGhostOperator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A D C ν : ι → ℝ) (B : ℕ) (F : FiniteOrderedTuple ι → ℂ)
    (p : FiniteOrderedTuple ι) : ℂ :=
  symmetricOrderedGhostRow p.2 A D C ν B F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symmetric_ordered_ghost_operator_symmetric {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A D C ν : ι → ℝ) (B : ℕ) (F : FiniteOrderedTuple ι → ℂ)
    (hF : OrderedTupleSymmetric F) :
    OrderedTupleSymmetric (symmetricOrderedGhostOperator A D C ν B F) := by
  intro n p e
  apply symmetric_ordered_ghost_row_occupancy_congr (p ∘ e) p A D C ν B F hF
  exact Equiv.sum_comp e (fun j => (Pi.single (p j) 1 : ι → ℕ))
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symmetric_ghost_operator_occupancy_action {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A D C ν : ι → ℝ) (B : ℕ)
    (F : FiniteOrderedTuple ι → ℂ) (hF : OrderedTupleSymmetric F)
    (x : ι → Fin (B + 1)) :
    symmetricOccupancyFunction (symmetricOrderedGhostOperator A D C ν B F)
        (fun i => (x i : ℕ)) =
      ghostMemoryAction (ghostBoundedTotalCutoff B) A D C ν
        (fun y => symmetricOccupancyFunction F (fun i => (y i : ℕ))) x := by
  let p : FiniteOrderedTuple ι := ⟨_, ghostOccupancyTuple x⟩
  have hp : orderedTupleOccupancy p = fun i => (x i : ℕ) :=
    ghostOccupancyTuple_occupancy x
  calc
    _ = symmetricOrderedGhostOperator A D C ν B F p := by
      rw [← hp]
      exact symmetric_occupancy_function_apply _
        (symmetric_ordered_ghost_operator_symmetric A D C ν B F hF) p
    _ = _ := symmetric_ordered_ghost_row_eq_memory_action p.2 A D C ν B F hF x hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symmetric_ordered_ghost_l2_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A D C ν v : ι → ℝ) (B : ℕ)
    (hA : ∀ i, 0 ≤ A i) (hν : ∀ i, 0 < ν i) (hv : ∀ i, 0 < v i)
    (hD : ∀ i, A i + |D i| / v i ≤ 1)
    (hC : ∀ i, A i + |C i| / v i ≤ 1)
    (F : FiniteOrderedTuple ι → ℂ) (hF : OrderedTupleSymmetric F) :
    (∑ n ∈ range (B + 1),
      (∑ p : Fin n → ι, (∏ j, ν (p j)) *
        ‖symmetricOrderedGhostOperator A D C ν B F ⟨n, p⟩‖ ^ 2) /
          (n.factorial : ℝ)) ≤
      Real.exp (∑ i, (|C i| + |D i|) * ν i * v i) *
        ∑ n ∈ range (B + 1),
          (∑ p : Fin n → ι, (∏ j, ν (p j)) * ‖F ⟨n, p⟩‖ ^ 2) /
            (n.factorial : ℝ) := by
  rw [symmetric_ordered_l2_cutoff_eq_bounded ν _
      (symmetric_ordered_ghost_operator_symmetric A D C ν B F hF) B,
    symmetric_ordered_l2_cutoff_eq_bounded ν F hF B]
  simp_rw [symmetric_ghost_operator_occupancy_action A D C ν B F hF]
  exact ghostMemory_l2_sq_le (ghostBoundedTotalCutoff B) A D C ν v hA hν hv hD hC
    (fun x => symmetricOccupancyFunction F (fun i => (x i : ℕ)))
end
section
open Finset
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalOmissionSlots (J ell : ℕ) : Finset (PhysicalSlots J ell) :=
  univ.map Function.Embedding.inr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_omission_slots_card (J ell : ℕ) :
    (physicalOmissionSlots J ell).card = ell := by
  simp only [physicalOmissionSlots, card_map, card_univ, Fintype.card_fin]
end
section
open Filter Finset
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_log_times_rpow_lt {a b : ℝ} (hab : a < b) (D : ℝ) :
    ∀ᶠ L : ℝ in atTop, D * L ^ a * Real.log L < L ^ b := by
  have h := ((isLittleO_log_rpow_atTop (sub_pos.mpr hab)).const_mul_left D).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with L hL hpos
  have hp : 0 < L ^ (b - a) := Real.rpow_pos_of_pos hpos _
  have ht : D * Real.log L < L ^ (b - a) := by
    have hn : D * Real.log L ≤ ‖D * Real.log L‖ := le_abs_self _
    simp only [Real.norm_eq_abs, abs_of_pos hp] at hL hn
    linarith
  have hm := mul_lt_mul_of_pos_left ht (Real.rpow_pos_of_pos hpos a)
  have he : L ^ a * L ^ (b - a) = L ^ b := by
    rw [← Real.rpow_add hpos]
    congr 1
    ring
  rw [he] at hm
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_small_omission_power_lt {a b : ℝ} (hab : a < b)
    (ell : ℕ) (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ s : ℕ, (s : ℝ) ≤ C * Real.log L →
      (Real.exp (L ^ a)) ^ (ell * s) < Real.exp (L ^ b) := by
  filter_upwards [eventually_log_times_rpow_lt hab ((ell : ℝ) * C),
    eventually_gt_atTop (0 : ℝ)] with L hL hpos
  intro s hs
  rw [← Real.exp_nat_mul]
  apply Real.exp_lt_exp.mpr
  have hmul := mul_le_mul_of_nonneg_left hs
    (mul_nonneg (Nat.cast_nonneg ell) (Real.rpow_pos_of_pos hpos a).le)
  push_cast
  calc
    (ell : ℝ) * s * L ^ a ≤ (ell : ℝ) * C * L ^ a * Real.log L := by nlinarith
    _ < L ^ b := hL
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_omission_product_real_le_pow {G : Type*} [Fintype G]
    (S : G → Finset ℕ) (ell : ℕ) {H : ℝ}
    (hlabels : ∀ g p, p ∈ S g → (p : ℝ) ≤ H)
    (A : PrimeOmissionChoices S ell) :
    (primeOmissionProduct S ell A : ℝ) ≤ H ^ (ell * Fintype.card G) := by
  classical
  unfold primeOmissionProduct
  push_cast
  calc
    (∏ g, ∏ p ∈ (A g).val, (p : ℝ)) ≤ ∏ _g : G, H ^ ell := by
      apply Finset.prod_le_prod₀
      · intro g _
        positivity
      · intro g _
        calc
          (∏ p ∈ (A g).val, (p : ℝ)) ≤ ∏ _p ∈ (A g).val, H := by
            apply Finset.prod_le_prod₀
            · intro p _
              exact Nat.cast_nonneg p
            · intro p hp
              exact hlabels g p ((mem_powersetCard.mp (A g).property).1 hp)
          _ = H ^ ell := by rw [prod_const, (mem_powersetCard.mp (A g).property).2]
    _ = H ^ (ell * Fintype.card G) := by
      rw [prod_const, card_univ, ← pow_mul]
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_pending_step_not_dvd_of_bounds {p : ℕ} {k : ℤ} {P₀ : ℝ}
    (hkpos : 0 < k.natAbs) (hstep : (k.natAbs : ℝ) < P₀)
    (hp : P₀ ≤ (p : ℝ)) : ¬ (p : ℤ) ∣ k := by
  apply nat_not_dvd_int_of_natAbs_lt hkpos
  exact_mod_cast hstep.trans_le hp
end
section
open scoped BigOperators ComplexConjugate
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanTranslatedSumOperator {A X R : Type*} [Fintype A] [Fintype X]
    [AddCommGroup R] (K : A → X → X → ℂ) (δ : A → X → X → R)
    (f : X → R → ℂ) (x : X) (r : R) : ℂ :=
  ∑ a, cleanTranslatedOperator (K a) (δ a) f x r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanFourierSumBlock {A X R : Type*} [Fintype A] [Fintype X]
    [AddCommGroup R] (K : A → X → X → ℂ) (δ : A → X → X → R)
    (χ : AddChar R ℂ) (v : X → ℂ) (x : X) : ℂ :=
  ∑ a, cleanFourierBlock (K a) (δ a) χ v x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_fourier_sum_block_matrix {A X R : Type*} [Fintype A] [Fintype X]
    [AddCommGroup R] (K : A → X → X → ℂ) (δ : A → X → X → R)
    (χ : AddChar R ℂ) (v : X → ℂ) (x : X) :
    cleanFourierSumBlock K δ χ v x =
      ∑ y, (∑ a, K a x y * χ (δ a x y)) * v y := by
  simp only [cleanFourierSumBlock, cleanFourierBlock, Finset.sum_mul]
  exact Finset.sum_comm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_fourier_sum_translated_synthesis {A X R : Type*} [Fintype A] [Fintype X]
    [AddCommGroup R] [Fintype R] (K : A → X → X → ℂ) (δ : A → X → X → R)
    (c : AddChar R ℂ → X → ℂ) (x : X) (r : R) :
    cleanTranslatedSumOperator K δ (fun y => cleanFourierSynthesis (fun χ => c χ y)) x r =
      cleanFourierSynthesis (fun χ => cleanFourierSumBlock K δ χ (c χ) x) r := by
  simp only [cleanTranslatedSumOperator, clean_fourier_translated_synthesis,
    cleanFourierSynthesis, cleanFourierSumBlock, Finset.sum_mul]
  exact Finset.sum_comm
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalSharedLists {G : Type*} (P : G → Finset ℕ) (J : ℕ) :=
  ∀ g, Fin J ↪ ↥(P g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalSharedPrefix {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (L : PhysicalMarkLists P J ell) : PhysicalSharedLists P J :=
  fun g => Function.Embedding.inl.trans (L g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalResidueSharedValid {G : Type*} {P : G → Finset ℕ} {J : ℕ}
    (r : PhysicalResidues P) (d : PhysicalSharedLists P J) : Prop :=
  ∀ g j, r ⟨g, d g j⟩ = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalResidueSharedFiber {G : Type*} (P : G → Finset ℕ) (J ell : ℕ)
    (r : PhysicalResidues P) (d : PhysicalSharedLists P J) :=
  {L : PhysicalResidueMarksAt P J ell r // physicalSharedPrefix L.val = d}
section
variable
  {G : Type*}
  {P : G → Finset ℕ}
  {J ell : ℕ}
include G P J ell
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_prefix_apply
    (L : PhysicalMarkLists P J ell) (g : G) (j : Fin J) :
    physicalSharedPrefix L g j = L g (Sum.inl j) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_prefix_valid
    (r : PhysicalResidues P) (L : PhysicalResidueMarksAt P J ell r) :
    physicalResidueSharedValid r (physicalSharedPrefix L.val) := by
  intro g j
  exact L.property g (Sum.inl j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_fiber_valid
    (r : PhysicalResidues P) (d : PhysicalSharedLists P J)
    (L : PhysicalResidueSharedFiber P J ell r d) : physicalResidueSharedValid r d := by
  rw [← L.property]
  exact physical_shared_prefix_valid r L.val
end
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalResidueZeroLabels {G : Type*} (P : G → Finset ℕ) (g : G)
    (r : PhysicalResidues P) := {p : ↥(P g) // r ⟨g, p⟩ = 0}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_divisor_pool_subset {G : Type*} (P : G → Finset ℕ) (g : G)
    (r : PhysicalResidues P) : physicalResidueDivisorPool P g r ⊆ P g := by
  classical
  intro p hp
  rcases mem_image.mp hp with ⟨q, _, rfl⟩
  exact q.property
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_physical_residue_divisor_pool {G : Type*} (P : G → Finset ℕ) (g : G)
    (r : PhysicalResidues P) (p : ↥(P g)) :
    p.val ∈ physicalResidueDivisorPool P g r ↔ r ⟨g, p⟩ = 0 := by
  classical
  constructor
  · intro hp
    rcases mem_image.mp hp with ⟨q, hq, he⟩
    have hqp : q = p := Subtype.ext he
    subst q
    exact (mem_filter.mp hq).2
  · intro hp
    exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_attach _ _, hp⟩, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalResidueZeroLabelsEquiv {G : Type*}
    (P : G → Finset ℕ) (g : G) (r : PhysicalResidues P) :
    PhysicalResidueZeroLabels P g r ≃ ↥(physicalResidueDivisorPool P g r) :=
  Equiv.ofBijective
    (fun p => ⟨p.val.val, (mem_physical_residue_divisor_pool P g r p.val).mpr p.property⟩)
    ⟨by
      intro p q hpq
      have he : p.val.val = q.val.val :=
        congrArg (fun z : ↥(physicalResidueDivisorPool P g r) => z.val) hpq
      exact Subtype.ext (Subtype.ext he),
     by
      intro p
      let q : ↥(P g) := ⟨p.val, physical_residue_divisor_pool_subset P g r p.property⟩
      exact ⟨⟨q, (mem_physical_residue_divisor_pool P g r q).mp p.property⟩, rfl⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_zero_labels_card {G : Type*} (P : G → Finset ℕ) (g : G)
    (r : PhysicalResidues P) :
    Fintype.card (PhysicalResidueZeroLabels P g r) = physicalResidueOmega P g r := by
  rw [Fintype.card_congr (physicalResidueZeroLabelsEquiv P g r), Fintype.card_coe]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalResidueMarksEmbedding {G : Type*} (P : G → Finset ℕ) (J ell : ℕ)
    (r : PhysicalResidues P) (L : PhysicalResidueMarksAt P J ell r) (g : G) :
    PhysicalSlots J ell ↪ PhysicalResidueZeroLabels P g r where
  toFun s := ⟨L.val g s, L.property g s⟩
  inj' := by
    intro s t hst
    exact (L.val g).injective (congrArg Subtype.val hst)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_slots_le_omega {G : Type*} (P : G → Finset ℕ) (J ell : ℕ)
    (r : PhysicalResidues P) (L : PhysicalResidueMarksAt P J ell r) (g : G) :
    J + ell ≤ physicalResidueOmega P g r := by
  have h := Fintype.card_le_of_embedding (physicalResidueMarksEmbedding P J ell r L g)
  simpa only [Fintype.card_sum, Fintype.card_fin, physical_residue_zero_labels_card] using h
end
section
open scoped BigOperators
open Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalResidueSharedEmbedding {G : Type*} {P : G → Finset ℕ} {J : ℕ}
    (r : PhysicalResidues P) (d : PhysicalSharedLists P J)
    (hd : physicalResidueSharedValid r d) (g : G) :
    Fin J ↪ PhysicalResidueZeroLabels P g r where
  toFun j := ⟨d g j, hd g j⟩
  inj' _ _ h := (d g).injective (congrArg Subtype.val h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalResidueSharedFiberEquiv {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (r : PhysicalResidues P) (d : PhysicalSharedLists P J)
    (hd : physicalResidueSharedValid r d) :
    PhysicalResidueSharedFiber P J ell r d ≃
      (∀ g, {f : Fin J ⊕ Fin ell ↪ PhysicalResidueZeroLabels P g r //
        ∀ j, f (Sum.inl j) = physicalResidueSharedEmbedding r d hd g j}) where
  toFun L g := ⟨physicalResidueMarksEmbedding P J ell r L.val g, by
    intro j
    apply Subtype.ext
    exact congrArg (fun e : PhysicalSharedLists P J => e g j) L.property⟩
  invFun f := ⟨⟨(fun g => {
    toFun := fun s => ((f g).val s).val
    inj' := by
      intro s t h
      exact (f g).val.injective (Subtype.ext h) }),
    (fun g s => ((f g).val s).property)⟩, by
      funext g
      apply Function.Embedding.ext
      intro j
      exact congrArg Subtype.val ((f g).property j)⟩
  left_inv L := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    apply Function.Embedding.ext
    intro s
    rfl
  right_inv f := by
    funext g
    apply Subtype.ext
    apply Function.Embedding.ext
    intro s
    apply Subtype.ext
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_shared_fiber_card {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (J ell : ℕ) (r : PhysicalResidues P) (d : PhysicalSharedLists P J) :
    Nat.card (PhysicalResidueSharedFiber P J ell r d) =
      if physicalResidueSharedValid r d then
        ∏ g, (physicalResidueOmega P g r - J).descFactorial ell else 0 := by
  classical
  by_cases hd : physicalResidueSharedValid r d
  · rw [if_pos hd, Nat.card_congr (physicalResidueSharedFiberEquiv r d hd), Nat.card_pi]
    apply Finset.prod_congr rfl
    intro g _
    rw [shared_completion_card, physical_residue_zero_labels_card, Fintype.card_fin,
      Fintype.card_fin]
  · rw [if_neg hd]
    let _ : IsEmpty (PhysicalResidueSharedFiber P J ell r d) :=
      ⟨fun L => hd (physical_shared_fiber_valid r d L)⟩
    exact Nat.card_of_isEmpty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_shared_filter_card {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (J ell : ℕ) (r : PhysicalResidues P) (d : PhysicalSharedLists P J) :
    (Finset.univ.filter (fun L : PhysicalMarkLists P J ell =>
      physicalResidueMarksValid r L ∧ physicalSharedPrefix L = d)).card =
      if physicalResidueSharedValid r d then
        ∏ g, (physicalResidueOmega P g r - J).descFactorial ell else 0 := by
  classical
  have h := physical_residue_shared_fiber_card P J ell r d
  rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (physicalResidueMarksValid r) (fun L => physicalSharedPrefix L = d)),
    Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  exact h
end
section
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_sum_sq_le_card_energy {X : Type*} (s : Finset X) (f : X → ℂ) :
    ‖∑ x ∈ s, f x‖ ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, ‖f x‖ ^ 2 := by
  simpa using complex_row_weighted_cauchy s (fun _ => 1) f (fun _ => 1)
    (fun _ _ => by norm_num)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fiber_conditioning_energy_bound {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y] (π : X → Y) (f : X → ℂ) (c : ℝ) {A : ℝ}
    (hcard : ∀ y, c ^ 2 * ((Finset.univ.filter fun x => π x = y).card : ℝ) ≤ A) :
    (∑ y, ‖(c : ℂ) * ∑ x ∈ Finset.univ.filter (fun x => π x = y), f x‖ ^ 2) ≤
      A * ∑ x, ‖f x‖ ^ 2 := by
  classical
  have hsum : (∑ y, ∑ x ∈ Finset.univ.filter (fun x => π x = y), ‖f x‖ ^ 2) =
      ∑ x, ‖f x‖ ^ 2 := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  calc
    _ = ∑ y, c ^ 2 * ‖∑ x ∈ Finset.univ.filter (fun x => π x = y), f x‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro y _
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ y, c ^ 2 * (((Finset.univ.filter fun x => π x = y).card : ℝ) *
        ∑ x ∈ Finset.univ.filter (fun x => π x = y), ‖f x‖ ^ 2) :=
      Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left
        (norm_sum_sq_le_card_energy _ f) (sq_nonneg c))
    _ ≤ ∑ y, A * ∑ x ∈ Finset.univ.filter (fun x => π x = y), ‖f x‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro y _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hcard y)
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    _ = _ := by rw [← Finset.mul_sum, hsum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fiber_conditioning_weighted_energy_bound {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y] (π : X → Y) (f : X → ℂ) (c : ℝ) {A mass : ℝ}
    (hcard : ∀ y, c ^ 2 * ((Finset.univ.filter fun x => π x = y).card : ℝ) ≤ A * mass) :
    (∑ y, ‖(c : ℂ) * ∑ x ∈ Finset.univ.filter (fun x => π x = y), f x‖ ^ 2) ≤
      A * ∑ x, mass * ‖f x‖ ^ 2 := by
  have h := fiber_conditioning_energy_bound π f c hcard
  simpa only [← Finset.mul_sum, mul_assoc] using h
end
section
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallConditioningScale {G : Type*} [Fintype G]
    (V : G → ℝ) (J ell : ℕ) : ℝ :=
  Real.sqrt (physicalStateMass V J ell *
    physicalCompletionMass V (fun _ => (∅ : Finset (Fin J))) ell)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_conditioning_scale_sq {G : Type*} [Fintype G]
    (V : G → ℝ) (hV : ∀ g, 0 < V g) (J ell : ℕ) :
    physicalSmallConditioningScale V J ell ^ 2 = physicalStateMass V J ell *
      physicalCompletionMass V (fun _ => (∅ : Finset (Fin J))) ell := by
  apply Real.sq_sqrt
  exact mul_nonneg (physical_state_mass_pos V hV J ell).le
    (physical_completion_mass_pos V _ ell hV).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_small_completion_energy_bound {q v : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hv : 0 < v) (ell : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (G : Type) [Fintype G] (J : ℕ)
      (V : G → ℝ), (∀ g, v ≤ V g) → ∀ omega : G → ℕ,
      (∀ g, J + ell ≤ omega g) →
      physicalCompletionMass V (fun _ => (∅ : Finset (Fin J))) ell *
        (∏ g, q ^ (omega g - (J + ell))) *
        (∏ g, ((omega g - J).descFactorial ell : ℝ)) ≤ A ^ Fintype.card G := by
  let A := max 1 (((ell.factorial : ℝ) * (max 1 (1 / v)) ^ ell) /
    (1 - q) ^ (ell + 1))
  refine ⟨A, le_max_left _ _, ?_⟩
  intro G _ J V hV omega homega
  have hf (g : G) : (((omega g - J).descFactorial ell : ℝ) *
      q ^ (omega g - (J + ell))) / (V g) ^ ell ≤ A := by
    have hsub : omega g - J = (omega g - (J + ell)) + ell := by
      have := homega g
      omega
    rw [hsub]
    exact (uniform_damped_descFactorial_bound hq0 hq1 hv (hV g)
      ell (omega g - (J + ell)) ell le_rfl).trans (le_max_right _ _)
  have heq : physicalCompletionMass V (fun _ => (∅ : Finset (Fin J))) ell *
      (∏ g, q ^ (omega g - (J + ell))) *
      (∏ g, ((omega g - J).descFactorial ell : ℝ)) =
      ∏ g, (((omega g - J).descFactorial ell : ℝ) *
        q ^ (omega g - (J + ell))) / (V g) ^ ell := by
    simp only [physicalCompletionMass, Finset.card_empty, add_zero]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro g _
    ring
  rw [heq]
  calc
    _ ≤ ∏ _g : G, A := by
      apply Finset.prod_le_prod₀
      · intro g _
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _))
          (pow_nonneg (hv.trans_le (hV g)).le _)
      · intro g _
        exact hf g
    _ = _ := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_conditioning_scale_damping_sq {G : Type*} [Fintype G]
    (V : G → ℝ) (hV : ∀ g, 0 < V g) (J ell : ℕ)
    {q : ℝ} (hq : 0 ≤ q) (omega : G → ℕ) :
    (physicalSmallConditioningScale V J ell *
      ∏ g, (Real.sqrt q) ^ (omega g - (J + ell))) ^ 2 =
      physicalStateMass V J ell *
      physicalCompletionMass V (fun _ => (∅ : Finset (Fin J))) ell *
      ∏ g, q ^ (omega g - (J + ell)) := by
  rw [mul_pow, physical_small_conditioning_scale_sq V hV, ← Finset.prod_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro g _
  rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hq]
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallCondition {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (q : ℝ)
    (r : PhysicalResidues P) (d : PhysicalSharedLists P J)
    (w : PhysicalMarkLists P J ell → ℂ) : ℂ := by
  classical
  exact ((physicalSmallConditioningScale V J ell *
      ∏ g, (Real.sqrt q) ^ (physicalResidueOmega P g r - (J + ell)) : ℝ) : ℂ) *
    ∑ L ∈ (Finset.univ : Finset (PhysicalResidueMarksAt P J ell r)).filter
      (fun L => physicalSharedPrefix L.val = d), w L.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_small_conditioning_energy_bound {q v : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hv : 0 < v) (ell : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (G : Type) [Fintype G] [DecidableEq G]
      (P : G → Finset ℕ) (J : ℕ) (V : G → ℝ), (∀ g, v ≤ V g) →
      ∀ (r : PhysicalResidues P) (w : PhysicalMarkLists P J ell → ℂ),
      (∑ d : PhysicalSharedLists P J, ‖physicalSmallCondition V q r d w‖ ^ 2) ≤
        A ^ Fintype.card G *
          ∑ L : PhysicalResidueMarksAt P J ell r, physicalStateMass V J ell * ‖w L.val‖ ^ 2 := by
  obtain ⟨A, hA, hbound⟩ := exists_small_completion_energy_bound hq0 hq1 hv ell
  refine ⟨A, hA, ?_⟩
  intro G _ _ P J V hV r w
  classical
  have hVpos (g : G) : 0 < V g := hv.trans_le (hV g)
  have hmass : 0 < physicalStateMass V J ell := physical_state_mass_pos V hVpos J ell
  let amp : ℝ := physicalSmallConditioningScale V J ell *
    ∏ g, (Real.sqrt q) ^ (physicalResidueOmega P g r - (J + ell))
  have hcard (d : PhysicalSharedLists P J) : amp ^ 2 *
      ((Finset.univ.filter (fun L : PhysicalResidueMarksAt P J ell r =>
        physicalSharedPrefix L.val = d)).card : ℝ) ≤
      A ^ Fintype.card G * physicalStateMass V J ell := by
    let S := Finset.univ.filter (fun L : PhysicalResidueMarksAt P J ell r =>
      physicalSharedPrefix L.val = d)
    by_cases hS : S.card = 0
    · change amp ^ 2 * (S.card : ℝ) ≤ _
      rw [hS, Nat.cast_zero, mul_zero]
      exact mul_nonneg (pow_nonneg (zero_le_one.trans hA) _) hmass.le
    · obtain ⟨L, hL⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hS)
      have hd : physicalResidueSharedValid r d := by
        rw [← (Finset.mem_filter.mp hL).2]
        exact physical_shared_prefix_valid r L
      have hc := physical_residue_shared_fiber_card P J ell r d
      rw [if_pos hd, Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
      have hcreal : ((Finset.univ.filter (fun L : PhysicalResidueMarksAt P J ell r =>
          physicalSharedPrefix L.val = d)).card : ℝ) =
          ∏ g, ((physicalResidueOmega P g r - J).descFactorial ell : ℝ) := by
        exact_mod_cast hc
      have hb := hbound G J V hV (fun g => physicalResidueOmega P g r)
        (physical_residue_slots_le_omega P J ell r L)
      change (physicalSmallConditioningScale V J ell *
        ∏ g, (Real.sqrt q) ^ (physicalResidueOmega P g r - (J + ell))) ^ 2 * _ ≤ _
      rw [small_conditioning_scale_damping_sq V hVpos J ell hq0, hcreal]
      calc
        _ = physicalStateMass V J ell *
            (physicalCompletionMass V (fun _ => (∅ : Finset (Fin J))) ell *
            (∏ g, q ^ (physicalResidueOmega P g r - (J + ell))) *
            (∏ g, ((physicalResidueOmega P g r - J).descFactorial ell : ℝ))) := by ring
        _ ≤ physicalStateMass V J ell * A ^ Fintype.card G :=
          mul_le_mul_of_nonneg_left hb hmass.le
        _ = _ := mul_comm _ _
  exact fiber_conditioning_weighted_energy_bound
    (fun L : PhysicalResidueMarksAt P J ell r => physicalSharedPrefix L.val)
    (fun L => w L.val) amp hcard
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_condition_eq_vertex_sum {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (q : ℝ)
    (r : PhysicalResidues P) (d : PhysicalSharedLists P J)
    (w : PhysicalMarkLists P J ell → ℂ) :
    physicalSmallCondition V q r d w = (physicalSmallConditioningScale V J ell : ℂ) *
      ∑ L : PhysicalMarkLists P J ell, if physicalSharedPrefix L = d then
        (physicalResidueVertexWeight L (Real.sqrt q) r : ℂ) * w L else 0 := by
  classical
  let F : PhysicalMarkLists P J ell → ℂ := fun L => if physicalSharedPrefix L = d then
    (physicalResidueVertexWeight L (Real.sqrt q) r : ℂ) * w L else 0
  have he : (∑ L : PhysicalResidueMarksAt P J ell r, F L.val) = ∑ L, F L := by
    apply (Finset.sum_congr_set {L | physicalResidueMarksValid r L} F
      (fun L => F L.val) (fun _ _ => rfl) ?_).symm
    intro L hL
    change ¬ physicalResidueMarksValid r L at hL
    dsimp [F]
    simp only [physicalResidueVertexWeight, if_neg hL, Complex.ofReal_zero, zero_mul,
      ite_self]
  change physicalSmallCondition V q r d w = _ * ∑ L, F L
  rw [← he]
  unfold physicalSmallCondition
  rw [Complex.ofReal_mul, mul_assoc]
  congr 1
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro L _
  dsimp [F]
  simp only [physicalResidueVertexWeight, if_pos L.property]
  split_ifs <;> simp
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def distinctSurvivorStorageEmbedding {J K P : Type*}
    (f : J ↪ P) (g : K ↪ P) (T : Finset P)
    (hdis : ∀ j k, f j ≠ g k) : {j : J // f j ∉ T} ⊕ K ↪ P where
  toFun := Sum.elim (fun j => f j.val) g
  inj' := by
    intro x y hxy
    cases x with
    | inl j =>
      cases y with
      | inl l => exact congrArg Sum.inl (Subtype.ext (f.injective hxy))
      | inr k => exact (hdis j.val k hxy).elim
    | inr k =>
      cases y with
      | inl j => exact (hdis j.val k hxy.symm).elim
      | inr l => exact congrArg Sum.inr (g.injective hxy)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem distinct_survivor_storage_support {J K P : Type*}
    [Fintype J] [Fintype K] [DecidableEq P]
    (f : J ↪ P) (g : K ↪ P) (T : Finset P)
    (hdis : ∀ j k, f j ≠ g k) :
    univ.image (distinctSurvivorStorageEmbedding f g T hdis) =
      (univ.image f \ T) ∪ univ.image g := by
  ext p
  simp only [mem_image, mem_univ, true_and, mem_union, mem_sdiff]
  constructor
  · rintro ⟨x,hx⟩
    cases x with
    | inl j =>
      change f j.val = p at hx
      exact Or.inl ⟨⟨j.val,hx⟩, hx ▸ j.property⟩
    | inr k => exact Or.inr ⟨k,hx⟩
  · rintro (⟨⟨j,hj⟩,hp⟩ | ⟨k,hk⟩)
    · exact ⟨Sum.inl ⟨j,hj.symm ▸ hp⟩,hj⟩
    · exact ⟨Sum.inr k,hk⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def distinctSurvivorStorageResidue {J K P : Type*}
    (f : J ↪ P) (g : K ↪ P) (T : Finset P)
    (hdis : ∀ j k, f j ≠ g k) (R : P → Type*)
    (transport : (p : P) → R p → R p)
    (old : (j : J) → R (f j)) (stored : (k : K) → R (g k)) :
    (z : {j : J // f j ∉ T} ⊕ K) → R (distinctSurvivorStorageEmbedding f g T hdis z)
  | Sum.inl j => transport (f j.val) (old j.val)
  | Sum.inr k => stored k
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhasePendingSupport {I : Type*} [Fintype I] {R : I → Type*}
    (w : (i : I) → GhostPhaseState (R i)) : Finset I := by
  classical
  exact univ.filter (fun i => ∃ r, w i = some (some (some r)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseActivitySupport {I : Type*} [Fintype I]
    (a : I → Bool) : Finset I := univ.filter (fun i => a i = true)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseChoiceSupport {I : Type*} [Fintype I]
    (c : I → Bool) : Finset I := univ.filter (fun i => c i = true)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ghostPhaseEdgeChoiceOutput {I : Type*} {R : I → Type*}
    (atgt asrc : I → Bool) (hsrc : (i : I) → R i)
    (w : (i : I) → GhostPhaseState (R i)) (c : I → Bool) :
    (i : I) → GhostPhaseState (R i) :=
  fun i => if c i then ghostPhaseEdgeStoreTarget (hsrc i)
    else ghostPhaseEdgeBaseTarget (atgt i) (asrc i) (w i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_edge_choice_pending_iff {R : Type*}
    (atgt asrc c : Bool) (hsrc : R) (w : GhostPhaseState R)
    (hw : w.isSome = !asrc) (hc : c = true → atgt = false ∧ asrc = true) :
    (∃ r, (if c then ghostPhaseEdgeStoreTarget hsrc else ghostPhaseEdgeBaseTarget atgt asrc w) =
      some (some (some r))) ↔
      ((∃ r, w = some (some (some r))) ∧ atgt = false) ∨ c = true := by
  cases atgt <;> cases asrc <;> cases c <;> rcases w with _ | (_ | (_ | r)) <;>
    simp_all [ghostPhaseEdgeStoreTarget, ghostPhaseEdgeBaseTarget]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_edge_choice_support {I : Type*} [Fintype I] [DecidableEq I]
    {R : I → Type*} (atgt asrc c : I → Bool) (hsrc : (i : I) → R i)
    (w : (i : I) → GhostPhaseState (R i)) (hw : ghostPhaseMask asrc w)
    (hc : ∀ i, c i = true → atgt i = false ∧ asrc i = true) :
    ghostPhasePendingSupport (ghostPhaseEdgeChoiceOutput atgt asrc hsrc w c) =
      (ghostPhasePendingSupport w \ ghostPhaseActivitySupport atgt) ∪
        ghostPhaseChoiceSupport c := by
  classical
  ext i
  simp only [mem_union, mem_sdiff]
  simp only [ghostPhasePendingSupport, ghostPhaseActivitySupport, ghostPhaseChoiceSupport,
    mem_filter, mem_univ, true_and]
  change (∃ r, (if c i then ghostPhaseEdgeStoreTarget (hsrc i)
    else ghostPhaseEdgeBaseTarget (atgt i) (asrc i) (w i)) = some (some (some r))) ↔ _
  rw [ghost_phase_edge_choice_pending_iff (atgt i) (asrc i) (c i) (hsrc i) (w i) (hw i) (hc i)]
  cases atgt i <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_edge_choice_survivor {I : Type*} {R : I → Type*}
    (atgt asrc c : I → Bool) (hsrc : (i : I) → R i)
    (w : (i : I) → GhostPhaseState (R i)) (hw : ghostPhaseMask asrc w)
    (hc : ∀ i, c i = true → atgt i = false ∧ asrc i = true)
    (i : I) (r : R i) (hr : w i = some (some (some r))) (ht : atgt i = false) :
    ghostPhaseEdgeChoiceOutput atgt asrc hsrc w c i = some (some (some r)) := by
  have hs : asrc i = false := by
    have hi := hw i
    rw [hr] at hi
    cases ha : asrc i <;> simp_all
  have hci : c i = false := by
    cases hi : c i
    · rfl
    · have := (hc i hi).2
      simp_all
  simp [ghostPhaseEdgeChoiceOutput, hci, ht, hs, hr, ghostPhaseEdgeBaseTarget]
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseMovingChoiceTarget {R : Type*} [AddGroup R]
    (atgt asrc : Bool) (delta : R) (store : Bool) (w : GhostPhaseState R) :
    GhostPhaseState R :=
  if store then ghostPhaseEdgeStoreTarget (-delta)
  else ghostPhaseEdgeBaseTarget atgt asrc (ghostPhaseShift delta w)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ghostPhaseEdgeFresh {R : Type*} [DecidableEq R]
    (atgt asrc : Bool) (w : GhostPhaseState R) : Bool :=
  atgt && !asrc && decide (w = some none)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ghostPhaseMovingEdgeCompatible {R : Type*} [AddGroup R] [DecidableEq R]
    (atgt asrc : Bool) (delta : R) (w : GhostPhaseState R) : Bool :=
  match atgt, asrc, w with
  | true, true, _ => decide (delta = 0)
  | true, false, some none => true
  | true, false, some (some (some r)) => decide (r = delta)
  | true, false, _ => false
  | false, _, _ => true
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_moving_edge_compatible_iff {R : Type*}
    [AddGroup R] [DecidableEq R] (atgt asrc : Bool) (delta : R)
    (w : GhostPhaseState R) (hw : w.isSome = !asrc) :
    ghostPhaseMovingEdgeCompatible atgt asrc delta w = true ↔
      (atgt = true ∧ asrc = true → delta = 0) ∧
        (atgt = true ∧ asrc = false →
          w = some none ∨ w = some (some (some delta))) := by
  cases atgt <;> cases asrc <;> rcases w with _ | (_ | (_ | r)) <;>
    simp_all [ghostPhaseMovingEdgeCompatible]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_moving_choice_coefficient {R : Type*}
    [AddGroup R] [Fintype R] [DecidableEq R]
    (atgt asrc store : Bool) (delta : R) (β : ℝ) (w : GhostPhaseState R)
    (hw : w.isSome = !asrc) (hs : store = true → atgt = false ∧ asrc = true) :
    ghostPhaseMovingEdge atgt asrc delta β
        (ghostPhaseMovingChoiceTarget atgt asrc delta store w) w =
      (if ghostPhaseEdgeFresh atgt asrc w then β else 1) *
        (if ghostPhaseMovingEdgeCompatible atgt asrc delta w then 1 else 0) := by
  cases atgt <;> cases asrc <;> cases store <;>
    rcases w with _ | (_ | (_ | r)) <;>
      simp_all [ghostPhaseMovingChoiceTarget, ghostPhaseEdgeBaseTarget,
        ghostPhaseEdgeStoreTarget, ghostPhaseEdgeFresh, ghostPhaseMovingEdgeCompatible,
        ghostPhaseShift, ghostMemoryShift,
        ghost_phase_moving_edge_active_active, ghost_phase_moving_edge_inactive_active,
        ghost_phase_moving_edge_active_inactive, ghost_phase_moving_edge_inactive_inactive]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_diagonal_eq_zero_indicator {R : Type*} [Zero R] [DecidableEq R]
    (ρ : ℝ) (w : GhostPhaseState R) :
    ghostPhaseDiagonal 0 ρ w =
      if w = some (some (some 0)) then ρ else 1 := by
  rcases w with _ | (_ | (_ | r)) <;> simp [ghostPhaseDiagonal]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_damped_moving_choice_coefficient {R : Type*}
    [AddGroup R] [Fintype R] [DecidableEq R]
    (atgt asrc store : Bool) (delta : R) (β ρtgt ρsrc : ℝ) (w : GhostPhaseState R)
    (hw : w.isSome = !asrc) (hs : store = true → atgt = false ∧ asrc = true) :
    ghostPhaseDampedMovingEdge atgt asrc delta β ρtgt ρsrc
        (ghostPhaseMovingChoiceTarget atgt asrc delta store w) w =
      (if w = some (some (some 0)) then ρsrc else 1) *
        (if ghostPhaseMovingChoiceTarget atgt asrc delta store w = some (some (some 0))
          then ρtgt else 1) *
        (if ghostPhaseEdgeFresh atgt asrc w then β else 1) *
        (if ghostPhaseMovingEdgeCompatible atgt asrc delta w then 1 else 0) := by
  rw [ghostPhaseDampedMovingEdge,
    ghost_phase_moving_choice_coefficient atgt asrc store delta β w hw hs]
  simp only [ghost_phase_diagonal_eq_zero_indicator]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseZeroSet {I : Type*} [Fintype I] {R : I → Type*}
    [∀ i, Zero (R i)] [∀ i, DecidableEq (R i)]
    (w : (i : I) → GhostPhaseState (R i)) : Finset I :=
  univ.filter (fun i => w i = some (some (some 0)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseFreshSet {I : Type*} [Fintype I] {R : I → Type*}
    [∀ i, DecidableEq (R i)] (atgt asrc : I → Bool)
    (w : (i : I) → GhostPhaseState (R i)) : Finset I :=
  univ.filter (fun i => ghostPhaseEdgeFresh (atgt i) (asrc i) (w i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseNewRunSet {I : Type*} [Fintype I]
    (atgt asrc : I → Bool) : Finset I :=
  univ.filter (fun i => atgt i && !(asrc i))
section
variable
  {I : Type*}
  [sharedInstance1 : Fintype I]
  {R : I → Type*}
  [sharedInstance3 : ∀ i, AddGroup (R i)]
  [sharedInstance4 : ∀ i, Fintype (R i)]
  [sharedInstance5 : ∀ i, DecidableEq (R i)]
  (atgt asrc store : I → Bool)
  (delta : (i : I) → R i)
  (β : I → ℝ)
include I sharedInstance1 R sharedInstance3 sharedInstance4 sharedInstance5 atgt asrc store delta β
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_moving_edge_choice_product
    (ρtgt ρsrc : ℝ) (w : (i : I) → GhostPhaseState (R i))
    (hw : ∀ i, (w i).isSome = !(asrc i))
    (hs : ∀ i, store i = true → atgt i = false ∧ asrc i = true) :
    (∏ i, ghostPhaseDampedMovingEdge (atgt i) (asrc i) (delta i) (β i) ρtgt ρsrc
      (ghostPhaseMovingChoiceTarget (atgt i) (asrc i) (delta i) (store i) (w i)) (w i)) =
      ρsrc ^ (ghostPhaseZeroSet w).card *
        ρtgt ^ (ghostPhaseZeroSet (fun i =>
          ghostPhaseMovingChoiceTarget (atgt i) (asrc i) (delta i) (store i) (w i))).card *
        (∏ i ∈ ghostPhaseFreshSet atgt asrc w, β i) *
        (if ∀ i, ghostPhaseMovingEdgeCompatible (atgt i) (asrc i) (delta i) (w i) = true
          then 1 else 0) := by
  classical
  have hc : (∏ i, if ghostPhaseMovingEdgeCompatible (atgt i) (asrc i) (delta i) (w i)
      then (1 : ℝ) else 0) =
      if ∀ i, ghostPhaseMovingEdgeCompatible (atgt i) (asrc i) (delta i) (w i) = true
        then 1 else 0 := by
    by_cases h : ∀ i, ghostPhaseMovingEdgeCompatible (atgt i) (asrc i) (delta i) (w i) = true
    · simp [h]
    · rw [if_neg h]
      push Not at h
      obtain ⟨i, hi⟩ := h
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  have hd (v : (i : I) → GhostPhaseState (R i)) (ρ : ℝ) :
      (∏ i, if v i = some (some (some 0)) then ρ else 1) =
        ρ ^ (ghostPhaseZeroSet v).card := by
    unfold ghostPhaseZeroSet
    rw [← prod_filter, prod_const]
  simp_rw [ghost_phase_damped_moving_choice_coefficient _ _ _ _ _ _ _ _ (hw _) (hs _)]
  simp only [prod_mul_distrib, hc]
  rw [hd w ρsrc, hd (fun i =>
    ghostPhaseMovingChoiceTarget (atgt i) (asrc i) (delta i) (store i) (w i)) ρtgt]
  rw [ghostPhaseFreshSet, prod_filter]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_run_normalized_edge_choice_product
    (ρtgt ρsrc V : ℝ) (w : (i : I) → GhostPhaseState (R i))
    (hw : ∀ i, (w i).isSome = !(asrc i))
    (hs : ∀ i, store i = true → atgt i = false ∧ asrc i = true) :
    (∏ i, (if atgt i && !(asrc i) then V⁻¹ else 1) *
      ghostPhaseDampedMovingEdge (atgt i) (asrc i) (delta i) (β i) ρtgt ρsrc
        (ghostPhaseMovingChoiceTarget (atgt i) (asrc i) (delta i) (store i) (w i)) (w i)) =
      ρsrc ^ (ghostPhaseZeroSet w).card *
        ρtgt ^ (ghostPhaseZeroSet (fun i =>
          ghostPhaseMovingChoiceTarget (atgt i) (asrc i) (delta i) (store i) (w i))).card *
        (∏ i ∈ ghostPhaseFreshSet atgt asrc w, β i) *
        (V⁻¹) ^ (ghostPhaseNewRunSet atgt asrc).card *
        (if ∀ i, ghostPhaseMovingEdgeCompatible (atgt i) (asrc i) (delta i) (w i) = true
          then 1 else 0) := by
  classical
  rw [prod_mul_distrib,
    ghost_phase_moving_edge_choice_product atgt asrc store delta β ρtgt ρsrc w hw hs]
  have hV : (∏ i, if atgt i && !(asrc i) then V⁻¹ else 1) =
      (V⁻¹) ^ (ghostPhaseNewRunSet atgt asrc).card := by
    rw [ghostPhaseNewRunSet, ← prod_const]
    exact (prod_filter _ _).symm
  rw [hV]
  ring
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_shift_isSome {R : Type*} [AddGroup R] (delta : R)
    (w : GhostPhaseState R) : (ghostPhaseShift delta w).isSome = w.isSome := by
  cases w <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_shift_pending_iff {R : Type*} [AddGroup R] (delta : R)
    (w : GhostPhaseState R) :
    (∃ r, ghostPhaseShift delta w = some (some (some r))) ↔
      ∃ r, w = some (some (some r)) := by
  rcases w with _ | (_ | (_ | r)) <;>
    simp [ghostPhaseShift_active, ghostPhaseShift_unborn,
      ghostPhaseShift_completed, ghostPhaseShift_pending]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_pending_support_shift {I : Type*} [Fintype I]
    {R : I → Type*} [∀ i, AddGroup (R i)] (delta : (i : I) → R i)
    (w : (i : I) → GhostPhaseState (R i)) :
    ghostPhasePendingSupport (fun i => ghostPhaseShift (delta i) (w i)) =
      ghostPhasePendingSupport w := by
  classical
  ext i
  simp only [ghostPhasePendingSupport, mem_filter, mem_univ, true_and,
    ghost_phase_shift_pending_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_mask_shift {I : Type*} {R : I → Type*}
    [∀ i, AddGroup (R i)] (a : I → Bool) (delta : (i : I) → R i)
    (w : (i : I) → GhostPhaseState (R i)) (hw : ghostPhaseMask a w) :
    ghostPhaseMask a (fun i => ghostPhaseShift (delta i) (w i)) := by
  intro i
  rw [ghost_phase_shift_isSome]
  exact hw i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_moving_choice_output_eq {I : Type*} {R : I → Type*}
    [∀ i, AddGroup (R i)] (atgt asrc store : I → Bool) (delta : (i : I) → R i)
    (w : (i : I) → GhostPhaseState (R i)) :
    (fun i => ghostPhaseMovingChoiceTarget (atgt i) (asrc i) (delta i) (store i) (w i)) =
      ghostPhaseEdgeChoiceOutput atgt asrc (fun i => -delta i)
        (fun i => ghostPhaseShift (delta i) (w i)) store := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_moving_choice_support {I : Type*} [Fintype I] [DecidableEq I]
    {R : I → Type*} [∀ i, AddGroup (R i)]
    (atgt asrc store : I → Bool) (delta : (i : I) → R i)
    (w : (i : I) → GhostPhaseState (R i)) (hw : ghostPhaseMask asrc w)
    (hs : ∀ i, store i = true → atgt i = false ∧ asrc i = true) :
    ghostPhasePendingSupport
      (fun i => ghostPhaseMovingChoiceTarget (atgt i) (asrc i) (delta i) (store i) (w i)) =
      (ghostPhasePendingSupport w \ ghostPhaseActivitySupport atgt) ∪
        ghostPhaseChoiceSupport store := by
  rw [ghost_phase_moving_choice_output_eq,
    ghost_phase_edge_choice_support atgt asrc store (fun i => -delta i)
      (fun i => ghostPhaseShift (delta i) (w i)) (ghost_phase_mask_shift asrc delta w hw) hs,
    ghost_phase_pending_support_shift]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_moving_choice_stored {R : Type*} [AddGroup R]
    (atgt asrc store : Bool) (delta : R) (w : GhostPhaseState R) (hs : store = true) :
    ghostPhaseMovingChoiceTarget atgt asrc delta store w = some (some (some (-delta))) := by
  simp [ghostPhaseMovingChoiceTarget, hs, ghostPhaseEdgeStoreTarget]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_moving_choice_survivor {I : Type*} {R : I → Type*}
    [∀ i, AddGroup (R i)] (atgt asrc store : I → Bool) (delta : (i : I) → R i)
    (w : (i : I) → GhostPhaseState (R i)) (hw : ghostPhaseMask asrc w)
    (hs : ∀ i, store i = true → atgt i = false ∧ asrc i = true)
    (i : I) (r : R i) (hr : w i = some (some (some r))) (ht : atgt i = false) :
    ghostPhaseMovingChoiceTarget (atgt i) (asrc i) (delta i) (store i) (w i) =
      some (some (some (r - delta i))) := by
  have hshift : ghostPhaseShift (delta i) (w i) = some (some (some (r - delta i))) := by
    rw [hr, ghostPhaseShift_pending]
  exact ghost_phase_edge_choice_survivor atgt asrc store (fun i => -delta i)
    (fun i => ghostPhaseShift (delta i) (w i)) (ghost_phase_mask_shift asrc delta w hw)
    hs i (r - delta i) hshift ht
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhasePromotionSet {I : Type*} [Fintype I] {R : I → Type*}
    (atgt : I → Bool) (w : (i : I) → GhostPhaseState (R i)) : Finset I := by
  classical
  exact ghostPhasePendingSupport w ∩ ghostPhaseActivitySupport atgt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_promotion_fresh_disjoint {I : Type*} [Fintype I]
    {R : I → Type*} [∀ i, DecidableEq (R i)] (atgt asrc : I → Bool)
    (w : (i : I) → GhostPhaseState (R i)) :
    Disjoint (ghostPhasePromotionSet atgt w) (ghostPhaseFreshSet atgt asrc w) := by
  classical
  apply disjoint_left.mpr
  intro i hp hf
  simp only [ghostPhasePromotionSet, ghostPhasePendingSupport, ghostPhaseActivitySupport,
    mem_inter, mem_filter, mem_univ, true_and] at hp
  obtain ⟨r, hr⟩ := hp.1
  simp [ghostPhaseFreshSet, ghostPhaseEdgeFresh, hr] at hf
section
variable
  {I : Type*}
  [sharedInstance1 : Fintype I]
  [sharedInstance2 : DecidableEq I]
  {R : I → Type*}
  [sharedInstance4 : ∀ i, AddGroup (R i)]
  [sharedInstance5 : ∀ i, DecidableEq (R i)]
  (atgt asrc : I → Bool)
  (delta : (i : I) → R i)
  (w : (i : I) → GhostPhaseState (R i))
  (hw : ghostPhaseMask asrc w)
  (hcompat : ∀ i, ghostPhaseMovingEdgeCompatible (atgt i) (asrc i) (delta i) (w i) = true)
include I sharedInstance1 sharedInstance2 R sharedInstance4 sharedInstance5 atgt asrc delta w hw hcompat
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_new_run_partition  :
    ghostPhaseNewRunSet atgt asrc =
      ghostPhasePromotionSet atgt w ∪ ghostPhaseFreshSet atgt asrc w := by
  classical
  ext i
  have hwi := hw i
  have hci := hcompat i
  cases ht : atgt i <;> cases hs : asrc i <;> rcases he : w i with _ | (_ | (_ | r)) <;>
    simp_all [ghostPhaseNewRunSet, ghostPhasePromotionSet, ghostPhasePendingSupport,
      ghostPhaseActivitySupport, ghostPhaseFreshSet, ghostPhaseEdgeFresh,
      ghostPhaseMovingEdgeCompatible]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_new_run_card  :
    (ghostPhaseNewRunSet atgt asrc).card =
      (ghostPhasePromotionSet atgt w).card + (ghostPhaseFreshSet atgt asrc w).card := by
  rw [ghost_phase_new_run_partition atgt asrc delta w hw hcompat,
    card_union_of_disjoint (ghost_phase_promotion_fresh_disjoint atgt asrc w)]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_fresh_measure_product {I : Type*} [Fintype I]
    {R : I → Type*} [∀ i, DecidableEq (R i)] (atgt asrc : I → Bool)
    (w : (i : I) → GhostPhaseState (R i)) (β : I → ℝ) (V : ℝ) :
    (∏ i ∈ ghostPhaseFreshSet atgt asrc w, β i / V) =
      (∏ i ∈ ghostPhaseFreshSet atgt asrc w, β i) *
        (V⁻¹) ^ (ghostPhaseFreshSet atgt asrc w).card := by
  simp only [div_eq_mul_inv, prod_mul_distrib, prod_const]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_new_run_measure_split {I : Type*} [Fintype I] [DecidableEq I]
    {R : I → Type*} [∀ i, AddGroup (R i)] [∀ i, DecidableEq (R i)]
    (atgt asrc : I → Bool) (delta : (i : I) → R i) (β : I → ℝ) (V : ℝ)
    (w : (i : I) → GhostPhaseState (R i)) (hw : ghostPhaseMask asrc w) :
    (∏ i ∈ ghostPhaseFreshSet atgt asrc w, β i) *
        (V⁻¹) ^ (ghostPhaseNewRunSet atgt asrc).card *
        (if ∀ i, ghostPhaseMovingEdgeCompatible (atgt i) (asrc i) (delta i) (w i) = true
          then 1 else 0) =
      (V⁻¹) ^ (ghostPhasePromotionSet atgt w).card *
        (∏ i ∈ ghostPhaseFreshSet atgt asrc w, β i / V) *
        (if ∀ i, ghostPhaseMovingEdgeCompatible (atgt i) (asrc i) (delta i) (w i) = true
          then 1 else 0) := by
  classical
  by_cases hc : ∀ i, ghostPhaseMovingEdgeCompatible (atgt i) (asrc i) (delta i) (w i) = true
  · rw [if_pos hc, ghost_phase_new_run_card atgt asrc delta w hw hc,
      ghost_phase_fresh_measure_product, pow_add]
    ring
  · simp only [if_neg hc, mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_run_normalized_edge_fresh_measure {I : Type*} [Fintype I] [DecidableEq I]
    {R : I → Type*} [∀ i, AddGroup (R i)] [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (R i)]
    (atgt asrc store : I → Bool) (delta : (i : I) → R i) (β : I → ℝ)
    (ρtgt ρsrc V : ℝ) (w : (i : I) → GhostPhaseState (R i))
    (hw : ghostPhaseMask asrc w)
    (hs : ∀ i, store i = true → atgt i = false ∧ asrc i = true) :
    (∏ i, (if atgt i && !(asrc i) then V⁻¹ else 1) *
      ghostPhaseDampedMovingEdge (atgt i) (asrc i) (delta i) (β i) ρtgt ρsrc
        (ghostPhaseMovingChoiceTarget (atgt i) (asrc i) (delta i) (store i) (w i)) (w i)) =
      ρsrc ^ (ghostPhaseZeroSet w).card *
        ρtgt ^ (ghostPhaseZeroSet (fun i =>
          ghostPhaseMovingChoiceTarget (atgt i) (asrc i) (delta i) (store i) (w i))).card *
        (V⁻¹) ^ (ghostPhasePromotionSet atgt w).card *
        (∏ i ∈ ghostPhaseFreshSet atgt asrc w, β i / V) *
        (if ∀ i, ghostPhaseMovingEdgeCompatible (atgt i) (asrc i) (delta i) (w i) = true
          then 1 else 0) := by
  rw [ghost_phase_run_normalized_edge_choice_product atgt asrc store delta β ρtgt ρsrc V w hw hs]
  have he := ghost_phase_new_run_measure_split atgt asrc delta β V w hw
  calc
    _ = (ρsrc ^ (ghostPhaseZeroSet w).card *
        ρtgt ^ (ghostPhaseZeroSet (fun i =>
          ghostPhaseMovingChoiceTarget (atgt i) (asrc i) (delta i) (store i) (w i))).card) *
        ((∏ i ∈ ghostPhaseFreshSet atgt asrc w, β i) *
          (V⁻¹) ^ (ghostPhaseNewRunSet atgt asrc).card *
          (if ∀ i, ghostPhaseMovingEdgeCompatible (atgt i) (asrc i) (delta i) (w i) = true
            then 1 else 0)) := by ring
    _ = _ := by rw [he]; ring
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem distinct_slot_subset_sum {J P : Type*} [Fintype J]
    [DecidableEq J] [DecidableEq P] (g : J ↪ P) (F : Finset P → ℝ) :
    (∑ B ∈ (univ.image g).powerset, F B) =
      ∑ S ∈ (univ : Finset J).powerset, F (S.image g) := by
  rw [powerset_image, sum_image]
  intro S _ T _ h
  exact image_injective g.injective h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_tensor_edge_storage_subsets {I : Type*} [Fintype I] [DecidableEq I]
    {R : I → Type*} [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    (atgt asrc : I → Bool) (htgt hsrc : (i : I) → R i) (β ρtgt ρsrc : I → ℝ)
    (w : (i : I) → GhostPhaseState (R i))
    (F : ((i : I) → GhostPhaseState (R i)) → ℝ) :
    (∑ z, (∏ i, ghostPhaseDampedEdge (atgt i) (asrc i) (htgt i) (hsrc i)
      (β i) (ρtgt i) (ρsrc i) (z i) (w i)) * F z) =
      ∑ B ∈ (ghostPhaseActivitySupport asrc \ ghostPhaseActivitySupport atgt).powerset,
        (∏ i, if i ∈ B then ghostPhaseEdgeStoreWeight (atgt i) (asrc i) (htgt i)
            (hsrc i) (ρtgt i) (w i)
          else ghostPhaseEdgeBaseWeight (atgt i) (asrc i) (htgt i) (hsrc i)
            (β i) (ρtgt i) (ρsrc i) (w i)) *
        F (ghostPhaseEdgeChoiceOutput atgt asrc hsrc w (fun i => decide (i ∈ B))) := by
  rw [ghost_phase_tensor_edge_action_expansion]
  unfold ghostPhaseEdgeChoiceOutput
  have hz : ∀ i, i ∉ ghostPhaseActivitySupport asrc \ ghostPhaseActivitySupport atgt →
      ghostPhaseEdgeStoreWeight (atgt i) (asrc i) (htgt i) (hsrc i) (ρtgt i) (w i) = 0 := by
    intro i hi
    by_contra hn
    obtain ⟨ht, hs, _⟩ := ghost_phase_edge_store_supported _ _ _ _ _ _ hn
    apply hi
    simp [ghostPhaseActivitySupport, hs, ht]
  simpa only [ghostPhaseEdgeChoiceOutput, decide_eq_true_eq] using
    ghost_choice_sum_subsets
      (fun i => ghostPhaseEdgeBaseTarget (atgt i) (asrc i) (w i))
      (fun i => ghostPhaseEdgeStoreTarget (hsrc i))
      (fun i => ghostPhaseEdgeBaseWeight (atgt i) (asrc i) (htgt i) (hsrc i)
        (β i) (ρtgt i) (ρsrc i) (w i))
      (fun i => ghostPhaseEdgeStoreWeight (atgt i) (asrc i) (htgt i) (hsrc i) (ρtgt i) (w i))
      (ghostPhaseActivitySupport asrc \ ghostPhaseActivitySupport atgt) hz F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_edge_selected_weight {R : Type*} [Fintype R] [DecidableEq R]
    (atgt asrc store : Bool) (htgt hsrc : R) (β ρtgt ρsrc : ℝ)
    (w : GhostPhaseState R) (hw : w.isSome = !asrc)
    (hs : store = true → atgt = false ∧ asrc = true) :
    ghostPhaseDampedEdge atgt asrc htgt hsrc β ρtgt ρsrc
      (if store then ghostPhaseEdgeStoreTarget hsrc else ghostPhaseEdgeBaseTarget atgt asrc w) w =
      if store then ghostPhaseEdgeStoreWeight atgt asrc htgt hsrc ρtgt w
        else ghostPhaseEdgeBaseWeight atgt asrc htgt hsrc β ρtgt ρsrc w := by
  rw [ghost_phase_damped_edge_sparse]
  cases atgt <;> cases asrc <;> cases store <;>
    rcases w with _ | (_ | (_ | r)) <;>
    simp_all [ghostPhaseEdgeBaseTarget, ghostPhaseEdgeStoreTarget,
      ghostPhaseEdgeStoreWeight, ghostPhaseEdgeBaseWeight]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_tensor_edge_storage_actual {I : Type*} [Fintype I] [DecidableEq I]
    {R : I → Type*} [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    (atgt asrc : I → Bool) (htgt hsrc : (i : I) → R i) (β ρtgt ρsrc : I → ℝ)
    (w : (i : I) → GhostPhaseState (R i)) (hw : ghostPhaseMask asrc w)
    (F : ((i : I) → GhostPhaseState (R i)) → ℝ) :
    (∑ z, (∏ i, ghostPhaseDampedEdge (atgt i) (asrc i) (htgt i) (hsrc i)
      (β i) (ρtgt i) (ρsrc i) (z i) (w i)) * F z) =
      ∑ B ∈ (ghostPhaseActivitySupport asrc \ ghostPhaseActivitySupport atgt).powerset,
        let z := ghostPhaseEdgeChoiceOutput atgt asrc hsrc w (fun i => decide (i ∈ B))
        (∏ i, ghostPhaseDampedEdge (atgt i) (asrc i) (htgt i) (hsrc i)
          (β i) (ρtgt i) (ρsrc i) (z i) (w i)) * F z := by
  rw [ghost_phase_tensor_edge_storage_subsets]
  apply sum_congr rfl
  intro B hB
  apply congrArg (fun t => t * F (ghostPhaseEdgeChoiceOutput atgt asrc hsrc w
    (fun i => decide (i ∈ B))))
  apply prod_congr rfl
  intro i _
  have hs : decide (i ∈ B) = true → atgt i = false ∧ asrc i = true := by
    intro hi
    have h := mem_powerset.mp hB (of_decide_eq_true hi)
    simpa [ghostPhaseActivitySupport, and_comm] using h
  simpa only [ghostPhaseEdgeChoiceOutput, decide_eq_true_eq] using
    (ghost_phase_edge_selected_weight (atgt i) (asrc i) (decide (i ∈ B))
      (htgt i) (hsrc i) (β i) (ρtgt i) (ρsrc i) (w i) (hw i) hs).symm
end
end Bounty
end
