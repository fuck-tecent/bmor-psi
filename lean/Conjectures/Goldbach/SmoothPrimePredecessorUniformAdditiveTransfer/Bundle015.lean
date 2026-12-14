import Mathlib
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle010
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle013
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle014

section
namespace SmoothPred

open ArithmeticFunction Finset
open scoped BigOperators Classical


noncomputable def roughTruncModuli (Z j : ℕ) : Finset ℕ :=
  (Z.primesLE.powerset.filter (fun S => S.card < j)).image (fun S => ∏ p ∈ S, p)

private theorem primeFactors_prod_primesLE {Z : ℕ} {S : Finset ℕ} (hS : S ⊆ Z.primesLE) :
    (∏ p ∈ S, p).primeFactors = S :=
  Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primesLE (hS hp)

theorem roughTruncModuli_pos {Z j e : ℕ} (he : e ∈ roughTruncModuli Z j) : 0 < e := by
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp he
  have hSZ := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primesLE (hSZ hp)).pos

theorem roughTruncModuli_le_pow {Z j e : ℕ} (hZ : 0 < Z) (he : e ∈ roughTruncModuli Z j) :
    e ≤ Z ^ j := by
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨hS, hcard⟩ := Finset.mem_filter.mp hS
  have hSZ := Finset.mem_powerset.mp hS
  calc
    (∏ p ∈ S, p) ≤ ∏ _ ∈ S, Z :=
      Finset.prod_le_prod' fun p hp => (Nat.mem_primesLE.mp (hSZ hp)).1
    _ = Z ^ S.card := Finset.prod_const _
    _ ≤ _ := Nat.pow_le_pow_right hZ hcard.le

theorem roughTrunc_eq_sum_moduli (Z j n : ℕ) :
    roughTrunc Z j n = ∑ e ∈ roughTruncModuli Z j,
      (if e ∣ n then ((moebius e : ℤ) : ℂ) else 0) := by
  have hs : Z.primesLE.powerset.filter (fun S => S.card < j ∧ (∏ p ∈ S, p) ∣ n) =
      (Z.primesLE.powerset.filter (fun S => S.card < j)).filter (fun S => (∏ p ∈ S, p) ∣ n) := by
    ext S
    simp only [Finset.mem_filter, and_assoc]
  rw [roughTrunc, hs, Finset.sum_filter, roughTruncModuli, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro S hS
    have hSZ := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hprime : ∀ p ∈ S, Nat.Prime p := fun p hp => Nat.prime_of_mem_primesLE (hSZ hp)
    have hmu : moebius (∏ p ∈ S, p) = (-1 : ℤ) ^ S.card := by
      rw [isMultiplicative_moebius.map_prod_of_prime S hprime,
        Finset.prod_congr rfl (fun p hp => moebius_apply_prime (hprime p hp)), Finset.prod_const]
    simp only [hmu, Int.cast_pow, Int.cast_neg, Int.cast_one]
  · intro A hA B hB hab
    have hAZ := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
    have hBZ := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
    exact (primeFactors_prod_primesLE hAZ).symm.trans
      ((congrArg Nat.primeFactors hab).trans (primeFactors_prod_primesLE hBZ))

private theorem sum_Ioc_dvd (a b e : ℕ) (he : 0 < e) (G : ℕ → ℂ) :
    (∑ k ∈ (Ioc a b).filter (fun k => e ∣ k), G k) =
      ∑ n ∈ Ioc (a / e) (b / e), G (e * n) := by
  symm
  refine Finset.sum_bij (fun n _ => e * n) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hn
    have ha : a < e * n := by
      simpa only [Nat.mul_comm n e] using (Nat.div_lt_iff_lt_mul he).mp hlo
    have hb : e * n ≤ b := by
      simpa only [Nat.mul_comm n e] using (Nat.le_div_iff_mul_le he).mp hhi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨ha, hb⟩, dvd_mul_right e n⟩
  · intro n _ m _ hnm
    exact Nat.eq_of_mul_eq_mul_left he hnm
  · intro k hk
    obtain ⟨hk, n, rfl⟩ := Finset.mem_filter.mp hk
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hk
    exact ⟨n, Finset.mem_Ioc.mpr
      ⟨(Nat.div_lt_iff_lt_mul he).mpr (by simpa only [Nat.mul_comm n e] using hlo),
       (Nat.le_div_iff_mul_le he).mpr (by simpa only [Nat.mul_comm n e] using hhi)⟩, rfl⟩
  · intro n _
    rfl


theorem sum_roughTrunc_Ioc_mul (x X d Z j : ℕ) (G : ℕ → ℂ) :
    (∑ k ∈ Ioc (x / d) (X / d), roughTrunc Z j k * G k) =
      ∑ e ∈ roughTruncModuli Z j, ((moebius e : ℤ) : ℂ) *
        ∑ n ∈ Ioc (x / (d * e)) (X / (d * e)), G (e * n) := by
  simp_rw [roughTrunc_eq_sum_moduli, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  calc
    _ = ((moebius e : ℤ) : ℂ) * ∑ k ∈ (Ioc (x / d) (X / d)).filter (fun k => e ∣ k), G k := by
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : e ∣ k <;> simp [h]
    _ = _ := by
      rw [sum_Ioc_dvd (x / d) (X / d) e (roughTruncModuli_pos he) G, Nat.div_div_eq_div_mul,
        Nat.div_div_eq_div_mul]

theorem truncVaughanShort_eq_sum_moduli (U x X Z j : ℕ) (H : ℕ → ℂ) :
    truncVaughanShort U x X Z j H =
      ∑ d ∈ Icc 1 U, ∑ ℓ ∈ Icc 1 U, ((moebius d : ℤ) : ℂ) * (vonMangoldt ℓ : ℂ) *
        rough Z (d * ℓ) *
          ∑ e ∈ roughTruncModuli Z j, ((moebius e : ℤ) : ℂ) *
            ∑ n ∈ Ioc (x / (d * ℓ * e)) (X / (d * ℓ * e)), H (d * ℓ * e * n) := by
  unfold truncVaughanShort
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro ℓ _
  rw [sum_roughTrunc_Ioc_mul x X (d * ℓ) Z j (fun k => H (d * ℓ * k))]
  simp only [Nat.mul_assoc]



theorem truncVaughanLog_eq_sum_moduli (U x X Z j : ℕ) (H : ℕ → ℂ) :
    truncVaughanLog U x X Z j H =
      ∑ d ∈ Icc 1 U, ((moebius d : ℤ) : ℂ) * rough Z d *
        ∑ e ∈ roughTruncModuli Z j, ((moebius e : ℤ) : ℂ) *
          ((∑ n ∈ Ioc (x / (d * e)) (X / (d * e)),
              (Real.log (↑(d * e * n) : ℝ) : ℂ) * H (d * e * n)) -
           (Real.log (d : ℝ) : ℂ) * ∑ n ∈ Ioc (x / (d * e)) (X / (d * e)), H (d * e * n)) := by
  unfold truncVaughanLog
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 : d ≠ 0 := (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hd).1).ne'
  have expand :
      (∑ k ∈ Ioc (x / d) (X / d), roughTrunc Z j k * (Real.log (k : ℝ) : ℂ) * H (d * k)) =
        ∑ e ∈ roughTruncModuli Z j, ((moebius e : ℤ) : ℂ) *
          (∑ n ∈ Ioc (x / (d * e)) (X / (d * e)),
            (Real.log (↑(e * n) : ℝ) : ℂ) * H (d * (e * n))) := by
    simpa only [mul_assoc] using
      sum_roughTrunc_Ioc_mul x X d Z j (fun k => (Real.log (k : ℝ) : ℂ) * H (d * k))
  rw [expand]
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : 0 < n := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hn).1
  have hen0 := (Nat.mul_pos (roughTruncModuli_pos he) hn0).ne'
  have hlog : Real.log (↑(d * e * n) : ℝ) = Real.log (d : ℝ) + Real.log (↑(e * n) : ℝ) := by
    rw [Nat.mul_assoc, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast hd0) (by exact_mod_cast hen0)]
  rw [hlog, Complex.ofReal_add, add_mul, add_sub_cancel_left, Nat.mul_assoc]


theorem sum_group_by_modulus {ι : Type*} (S : Finset ι) (m : ι → ℕ) (c : ι → ℂ)
    (F : ℕ → ℂ) :
    (∑ i ∈ S, c i * F (m i)) =
      ∑ y ∈ S.image m, (∑ i ∈ S.filter (fun i => m i = y), c i) * F y := by
  have hmap : ∀ i ∈ S, m i ∈ S.image m := fun i hi => Finset.mem_image_of_mem m hi
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun i => c i * F (m i))]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

end SmoothPred

end


section
namespace SmoothPred

open ArithmeticFunction Finset
open scoped BigOperators Classical


noncomputable def truncLogIndices (U Z j : ℕ) : Finset (ℕ × ℕ) :=
  Icc 1 U ×ˢ roughTruncModuli Z j


noncomputable def truncShortIndices (U Z j : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  (Icc 1 U ×ˢ Icc 1 U) ×ˢ roughTruncModuli Z j

def truncLogModulus (i : ℕ × ℕ) : ℕ := i.1 * i.2

def truncShortModulus (i : (ℕ × ℕ) × ℕ) : ℕ := i.1.1 * i.1.2 * i.2

noncomputable def truncLogWeight (Z : ℕ) (i : ℕ × ℕ) : ℂ :=
  ((moebius i.1 : ℤ) : ℂ) * rough Z i.1 * ((moebius i.2 : ℤ) : ℂ)

noncomputable def truncLogOffsetWeight (Z : ℕ) (i : ℕ × ℕ) : ℂ :=
  truncLogWeight Z i * (Real.log (i.1 : ℝ) : ℂ)

noncomputable def truncShortWeight (Z : ℕ) (i : (ℕ × ℕ) × ℕ) : ℂ :=
  ((moebius i.1.1 : ℤ) : ℂ) * (vonMangoldt i.1.2 : ℂ) *
    rough Z (i.1.1 * i.1.2) * ((moebius i.2 : ℤ) : ℂ)


def typeIProgression (x X y : ℕ) (H : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Ioc (x / y) (X / y), H (y * n)

theorem truncVaughanLog_eq_weighted_progressions (U x X Z j : ℕ) (H : ℕ → ℂ) :
    truncVaughanLog U x X Z j H =
      (∑ i ∈ truncLogIndices U Z j, truncLogWeight Z i *
        typeIProgression x X (truncLogModulus i) (fun n => (Real.log (n : ℝ) : ℂ) * H n)) -
      (∑ i ∈ truncLogIndices U Z j, truncLogOffsetWeight Z i *
        typeIProgression x X (truncLogModulus i) H) := by
  rw [truncVaughanLog_eq_sum_moduli]
  simp only [truncLogIndices, Finset.sum_product, truncLogModulus, truncLogWeight,
    truncLogOffsetWeight, typeIProgression, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib,
    mul_assoc]

theorem truncVaughanShort_eq_weighted_progressions (U x X Z j : ℕ) (H : ℕ → ℂ) :
    truncVaughanShort U x X Z j H =
      ∑ i ∈ truncShortIndices U Z j, truncShortWeight Z i *
        typeIProgression x X (truncShortModulus i) H := by
  rw [truncVaughanShort_eq_sum_moduli]
  simp only [truncShortIndices, Finset.sum_product, truncShortModulus, truncShortWeight,
    typeIProgression, Finset.mul_sum, mul_assoc]

private theorem norm_rough_le_one (Z n : ℕ) : ‖rough Z n‖ ≤ 1 := by
  by_cases h : Rough Z n <;> simp [rough, h]

private theorem norm_moebius_le_one (n : ℕ) : ‖((moebius n : ℤ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

private theorem norm_truncLogWeight_le_one (Z : ℕ) (i : ℕ × ℕ) :
    ‖truncLogWeight Z i‖ ≤ 1 := by
  have hμR : ‖((moebius i.1 : ℤ) : ℂ)‖ * ‖rough Z i.1‖ ≤ 1 := by
    simpa only [one_mul] using mul_le_mul (norm_moebius_le_one i.1) (norm_rough_le_one Z i.1)
      (norm_nonneg _) zero_le_one
  simp only [truncLogWeight, norm_mul]
  simpa only [one_mul] using mul_le_mul hμR (norm_moebius_le_one i.2) (norm_nonneg _) zero_le_one

private theorem norm_truncLogOffsetWeight_le_log {U Z j x : ℕ} (hUx : U ≤ x)
    {i : ℕ × ℕ} (hi : i ∈ truncLogIndices U Z j) :
    ‖truncLogOffsetWeight Z i‖ ≤ Real.log (x : ℝ) := by
  obtain ⟨hi1, _⟩ := Finset.mem_product.mp hi
  obtain ⟨hiPos, hiU⟩ := Finset.mem_Icc.mp hi1
  have hlog : Real.log (i.1 : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < i.1 from hiPos)) (by exact_mod_cast hiU.trans hUx)
  rw [truncLogOffsetWeight, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_natCast_nonneg i.1)]
  simpa only [one_mul] using mul_le_mul (norm_truncLogWeight_le_one Z i) hlog
    (Real.log_natCast_nonneg i.1) zero_le_one

private theorem norm_truncShortWeight_le_log {U Z j x : ℕ} (hUx : U ≤ x)
    {i : (ℕ × ℕ) × ℕ} (hi : i ∈ truncShortIndices U Z j) :
    ‖truncShortWeight Z i‖ ≤ Real.log (x : ℝ) := by
  obtain ⟨hi12, _⟩ := Finset.mem_product.mp hi
  obtain ⟨_, hi2⟩ := Finset.mem_product.mp hi12
  obtain ⟨hiPos, hiU⟩ := Finset.mem_Icc.mp hi2
  have hlog := Real.log_le_log (by exact_mod_cast (show 0 < i.1.2 from hiPos))
    (by exact_mod_cast hiU.trans hUx : (i.1.2 : ℝ) ≤ (x : ℝ))
  have hΛ : vonMangoldt i.1.2 ≤ Real.log (x : ℝ) := vonMangoldt_le_log.trans hlog
  have hμΛ : ‖((moebius i.1.1 : ℤ) : ℂ)‖ * vonMangoldt i.1.2 ≤ Real.log (x : ℝ) := by
    simpa only [one_mul] using mul_le_mul (norm_moebius_le_one i.1.1) hΛ vonMangoldt_nonneg zero_le_one
  have hμΛR : ‖((moebius i.1.1 : ℤ) : ℂ)‖ * vonMangoldt i.1.2 * ‖rough Z (i.1.1 * i.1.2)‖ ≤
      Real.log (x : ℝ) := by
    simpa only [mul_one] using mul_le_mul hμΛ (norm_rough_le_one Z _) (norm_nonneg _)
      (Real.log_natCast_nonneg x)
  simp only [truncShortWeight, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg vonMangoldt_nonneg]
  simpa only [mul_one] using mul_le_mul hμΛR (norm_moebius_le_one i.2) (norm_nonneg _)
    (Real.log_natCast_nonneg x)

private theorem truncLog_fiber_card_le (U Z j d : ℕ) (hd : 1 ≤ d) :
    ((truncLogIndices U Z j).filter (fun i => truncLogModulus i = d)).card ≤ d.divisors.card ^ 2 := by
  have hsub : (truncLogIndices U Z j).filter (fun i => truncLogModulus i = d) ⊆
      d.divisors ×ˢ d.divisors := by
    intro i hi
    have hy := (Finset.mem_filter.mp hi).2
    have hd0 : d ≠ 0 := (show 0 < d from hd).ne'
    have h1 : i.1 ∣ d := by rw [← hy, truncLogModulus]; exact dvd_mul_right i.1 i.2
    have h2 : i.2 ∣ d := by rw [← hy, truncLogModulus]; exact dvd_mul_left i.2 i.1
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h1, hd0⟩, Nat.mem_divisors.mpr ⟨h2, hd0⟩⟩
  simpa only [Finset.card_product, pow_two] using Finset.card_le_card hsub

private theorem truncShort_fiber_card_le (U Z j d : ℕ) (hd : 1 ≤ d) :
    ((truncShortIndices U Z j).filter (fun i => truncShortModulus i = d)).card ≤ d.divisors.card ^ 2 := by
  have hcard : ((truncShortIndices U Z j).filter (fun i => truncShortModulus i = d)).card ≤
      (d.divisors ×ˢ d.divisors).card := by
    apply Finset.card_le_card_of_injOn (fun i : (ℕ × ℕ) × ℕ => i.1)
    · intro i hi
      have hy := (Finset.mem_filter.mp hi).2
      have hd0 : d ≠ 0 := (show 0 < d from hd).ne'
      have h1 : i.1.1 ∣ d := by
        rw [← hy, truncShortModulus]
        exact (dvd_mul_right i.1.1 i.1.2).trans (dvd_mul_right _ _)
      have h2 : i.1.2 ∣ d := by
        rw [← hy, truncShortModulus]
        exact (dvd_mul_left i.1.2 i.1.1).trans (dvd_mul_right _ _)
      exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h1, hd0⟩, Nat.mem_divisors.mpr ⟨h2, hd0⟩⟩
    · intro a ha b hb heq
      change a.1 = b.1 at heq
      obtain ⟨ha, haY⟩ := Finset.mem_filter.mp ha
      have hbY := (Finset.mem_filter.mp hb).2
      obtain ⟨ha12, _⟩ := Finset.mem_product.mp ha
      obtain ⟨ha1, ha2⟩ := Finset.mem_product.mp ha12
      have haPos : 0 < a.1.1 * a.1.2 :=
        Nat.mul_pos (Finset.mem_Icc.mp ha1).1 (Finset.mem_Icc.mp ha2).1
      have hmul : a.1.1 * a.1.2 * a.2 = a.1.1 * a.1.2 * b.2 := by
        calc
          _ = d := haY
          _ = b.1.1 * b.1.2 * b.2 := hbY.symm
          _ = _ := by rw [heq]
      exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left haPos hmul)
  simpa only [Finset.card_product, pow_two] using hcard

private theorem sum_norm_le_card_bound {ι : Type*} (S : Finset ι) (W : ι → ℂ)
    (x d : ℕ) (hcard : S.card ≤ d.divisors.card ^ 2)
    (hW : ∀ i ∈ S, ‖W i‖ ≤ 1 + Real.log (x : ℝ)) :
    (∑ i ∈ S, ‖W i‖) ≤ (1 + Real.log (x : ℝ)) * (d.divisors.card : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ _ ∈ S, (1 + Real.log (x : ℝ)) := Finset.sum_le_sum hW
    _ = (1 + Real.log (x : ℝ)) * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hcard)
      (add_nonneg zero_le_one (Real.log_natCast_nonneg x))

theorem sum_norm_truncLogWeight_le (U Z j x d : ℕ) (hd : 1 ≤ d) :
    (∑ i ∈ (truncLogIndices U Z j).filter (fun i => truncLogModulus i = d), ‖truncLogWeight Z i‖) ≤
      (1 + Real.log (x : ℝ)) * (d.divisors.card : ℝ) ^ 2 := by
  apply sum_norm_le_card_bound _ _ x d (truncLog_fiber_card_le U Z j d hd)
  intro i _
  exact (norm_truncLogWeight_le_one Z i).trans (le_add_of_nonneg_right (Real.log_natCast_nonneg x))

theorem sum_norm_truncLogOffsetWeight_le (U Z j x d : ℕ) (hUx : U ≤ x) (hd : 1 ≤ d) :
    (∑ i ∈ (truncLogIndices U Z j).filter (fun i => truncLogModulus i = d), ‖truncLogOffsetWeight Z i‖) ≤
      (1 + Real.log (x : ℝ)) * (d.divisors.card : ℝ) ^ 2 := by
  apply sum_norm_le_card_bound _ _ x d (truncLog_fiber_card_le U Z j d hd)
  intro i hi
  exact (norm_truncLogOffsetWeight_le_log hUx (Finset.mem_filter.mp hi).1).trans (le_add_of_nonneg_left zero_le_one)

theorem sum_norm_truncShortWeight_le (U Z j x d : ℕ) (hUx : U ≤ x) (hd : 1 ≤ d) :
    (∑ i ∈ (truncShortIndices U Z j).filter (fun i => truncShortModulus i = d), ‖truncShortWeight Z i‖) ≤
      (1 + Real.log (x : ℝ)) * (d.divisors.card : ℝ) ^ 2 := by
  apply sum_norm_le_card_bound _ _ x d (truncShort_fiber_card_le U Z j d hd)
  intro i hi
  exact (norm_truncShortWeight_le_log hUx (Finset.mem_filter.mp hi).1).trans (le_add_of_nonneg_left zero_le_one)

theorem truncLogModulus_bounds {U Z j : ℕ} (hZ : 1 ≤ Z) {i : ℕ × ℕ}
    (hi : i ∈ truncLogIndices U Z j) : 0 < truncLogModulus i ∧ truncLogModulus i ≤ U ^ 2 * Z ^ j := by
  obtain ⟨hd, he⟩ := Finset.mem_product.mp hi
  obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
  have hU : 1 ≤ U := hd1.trans hdU
  have hU2 : U ≤ U ^ 2 := by
    simpa only [mul_one, pow_two] using Nat.mul_le_mul_left U hU
  exact ⟨Nat.mul_pos hd1 (roughTruncModuli_pos he),
    Nat.mul_le_mul (hdU.trans hU2) (roughTruncModuli_le_pow hZ he)⟩

theorem truncShortModulus_bounds {U Z j : ℕ} (hZ : 1 ≤ Z) {i : (ℕ × ℕ) × ℕ}
    (hi : i ∈ truncShortIndices U Z j) : 0 < truncShortModulus i ∧ truncShortModulus i ≤ U ^ 2 * Z ^ j := by
  obtain ⟨hpair, he⟩ := Finset.mem_product.mp hi
  obtain ⟨hd, hℓ⟩ := Finset.mem_product.mp hpair
  obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
  obtain ⟨hℓ1, hℓU⟩ := Finset.mem_Icc.mp hℓ
  have hshort : i.1.1 * i.1.2 ≤ U ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul hdU hℓU
  exact ⟨Nat.mul_pos (Nat.mul_pos hd1 hℓ1) (roughTruncModuli_pos he),
    Nat.mul_le_mul hshort (roughTruncModuli_le_pow hZ he)⟩

end SmoothPred

end


section
namespace SmoothPred

open scoped BigOperators


theorem sum_Ioc_div_mul_eq_filter_dvd {M : Type*} [AddCommMonoid M]
    (q x X : ℕ) (hq : 0 < q) (F : ℕ → M) :
    (∑ n ∈ Finset.Ioc (x / q) (X / q), F (q * n)) =
      ∑ u ∈ (Finset.Ioc x X).filter (fun u => q ∣ u), F u := by
  refine Finset.sum_bij (fun n _ => q * n) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hx, hX⟩ := Finset.mem_Ioc.mp hn
    have hleft : x < q * n := by
      simpa only [Nat.mul_comm n q] using (Nat.div_lt_iff_lt_mul hq).mp hx
    have hright : q * n ≤ X := by
      simpa only [Nat.mul_comm n q] using (Nat.le_div_iff_mul_le hq).mp hX
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hleft, hright⟩, dvd_mul_right q n⟩
  · intro n _ m _ hnm
    exact mul_left_cancel₀ hq.ne' hnm
  · intro u hu
    obtain ⟨huI, huD⟩ := Finset.mem_filter.mp hu
    obtain ⟨n, rfl⟩ := huD
    obtain ⟨hx, hX⟩ := Finset.mem_Ioc.mp huI
    have hleft : x / q < n := (Nat.div_lt_iff_lt_mul hq).mpr
      (by simpa only [Nat.mul_comm n q] using hx)
    have hright : n ≤ X / q := (Nat.le_div_iff_mul_le hq).mpr
      (by simpa only [Nat.mul_comm n q] using hX)
    exact ⟨n, Finset.mem_Ioc.mpr ⟨hleft, hright⟩, rfl⟩
  · intro n _
    rfl


theorem sum_weighted_multiples_reindex {ι : Type*} (s : Finset ι)
    (W : ι → ℂ) (y : ι → ℕ) (H : ℕ → ℂ) (x X : ℕ) (hy : ∀ i ∈ s, 0 < y i) :
    (∑ i ∈ s, W i * ∑ n ∈ Finset.Ioc (x / y i) (X / y i), H (y i * n)) =
      ∑ u ∈ Finset.Ioc x X, (∑ i ∈ s, if y i ∣ u then W i else 0) * H u := by
  calc
    _ = ∑ i ∈ s, ∑ u ∈ Finset.Ioc x X, (if y i ∣ u then W i else 0) * H u := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [sum_Ioc_div_mul_eq_filter_dvd (y i) x X (hy i hi) H, Finset.mul_sum,
        Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro u _
      by_cases hdiv : y i ∣ u <;> simp [hdiv]
    _ = ∑ u ∈ Finset.Ioc x X, ∑ i ∈ s, (if y i ∣ u then W i else 0) * H u :=
      Finset.sum_comm
    _ = _ := by simp only [Finset.sum_mul]


theorem norm_sum_Ioc_mul_le_of_monotone (a : ℕ → ℂ) (w : ℕ → ℝ)
    {x X : ℕ} (hxX : x ≤ X) {B : ℝ} (hB : 0 ≤ B)
    (hw : MonotoneOn w (Set.Icc x X)) (hwx : 0 ≤ w x)
    (hS : ∀ t ∈ Finset.Icc x X, ‖∑ u ∈ Finset.Ioc x t, a u‖ ≤ B) :
    ‖∑ u ∈ Finset.Ioc x X, (w u : ℂ) * a u‖ ≤ 2 * w X * B := by
  have hwnn (t : ℕ) (hxt : x ≤ t) (htX : t ≤ X) : 0 ≤ w t :=
    hwx.trans (hw (Set.mem_Icc.mpr ⟨le_rfl, hxX⟩) (Set.mem_Icc.mpr ⟨hxt, htX⟩) hxt)
  rcases eq_or_lt_of_le hxX with rfl | hlt
  · simp only [Finset.Ioc_eq_empty_of_le le_rfl, Finset.sum_empty, norm_zero]
    exact mul_nonneg (mul_nonneg zero_le_two hwx) hB
  · let pref (t : ℕ) := ∑ u ∈ Finset.Ioc x t, a u
    let f (u : ℕ) := if x < u then a u else 0
    have hpf (t : ℕ) : ∑ u ∈ Finset.range (t + 1), f u = pref t := by
      dsimp only [f, pref]
      rw [← Finset.sum_filter]
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      omega
    have hzero : pref x = 0 := by simp [pref]
    have hparts :
        (∑ u ∈ Finset.Ioc x X, (w u : ℂ) * a u) =
          (w X : ℂ) * pref X -
            ∑ t ∈ Finset.Ioc x (X - 1), ((w (t + 1) - w t : ℝ) : ℂ) * pref t := by
      calc
        _ = ∑ u ∈ Finset.Ioc x X, (w u : ℂ) * f u :=
          Finset.sum_congr rfl (fun u hu => by simp [f, (Finset.mem_Ioc.mp hu).1])
        _ = (w X : ℂ) * pref X -
            ∑ t ∈ Finset.Ioc x (X - 1), ((w (t + 1) : ℂ) - (w t : ℂ)) * pref t := by
          simpa only [hpf, hzero, smul_eq_mul, mul_zero, sub_zero] using
            Finset.sum_Ioc_by_parts (fun t : ℕ => (w t : ℂ)) f hlt
        _ = _ := by simp only [Complex.ofReal_sub]
    have htotal : ‖(w X : ℂ) * pref X‖ ≤ w X * B := by
      have hwn := hwnn X hxX le_rfl
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwn]
      exact mul_le_mul_of_nonneg_left (hS X (Finset.mem_Icc.mpr ⟨hxX, le_rfl⟩)) hwn
    have htele :
        ∑ t ∈ Finset.Ioc x (X - 1), (w (t + 1) - w t) = w X - w (x + 1) := by
      have hIoc : Finset.Ioc x (X - 1) = Finset.Ico (x + 1) X := by
        ext t
        simp only [Finset.mem_Ioc, Finset.mem_Ico]
        omega
      rw [hIoc]
      exact Finset.sum_Ico_sub w (show x + 1 ≤ X by omega)
    have hdiff :
        ‖∑ t ∈ Finset.Ioc x (X - 1), ((w (t + 1) - w t : ℝ) : ℂ) * pref t‖ ≤ w X * B := by
      calc
        _ ≤ ∑ t ∈ Finset.Ioc x (X - 1), ‖((w (t + 1) - w t : ℝ) : ℂ) * pref t‖ :=
          norm_sum_le _ _
        _ ≤ ∑ t ∈ Finset.Ioc x (X - 1), (w (t + 1) - w t) * B := by
          refine Finset.sum_le_sum ?_
          intro t ht
          obtain ⟨hxt, htX⟩ := Finset.mem_Ioc.mp ht
          have hmt : t ∈ Set.Icc x X := Set.mem_Icc.mpr ⟨hxt.le, by omega⟩
          have hmts : t + 1 ∈ Set.Icc x X := Set.mem_Icc.mpr ⟨by omega, by omega⟩
          have hwtd : 0 ≤ w (t + 1) - w t := sub_nonneg.mpr (hw hmt hmts (by omega))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwtd]
          exact mul_le_mul_of_nonneg_left (hS t (Finset.mem_Icc.mpr ⟨hxt.le, by omega⟩)) hwtd
        _ = (w X - w (x + 1)) * B := by rw [← Finset.sum_mul, htele]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (sub_le_self _ (hwnn (x + 1) (by omega) (by omega))) hB
    rw [hparts]
    calc
      _ ≤ ‖(w X : ℂ) * pref X‖ +
          ‖∑ t ∈ Finset.Ioc x (X - 1), ((w (t + 1) - w t : ℝ) : ℂ) * pref t‖ :=
        norm_sub_le _ _
      _ ≤ w X * B + w X * B := add_le_add htotal hdiff
      _ = _ := by ring


theorem norm_sum_weighted_multiples_log_le {ι : Type*} (s : Finset ι)
    (W : ι → ℂ) (y : ι → ℕ) (H : ℕ → ℂ) (x X : ℕ) (hy : ∀ i ∈ s, 0 < y i)
    (hx : 1 ≤ x) (hxX : x ≤ X) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ t ∈ Finset.Icc x X,
      ‖∑ i ∈ s, W i * ∑ n ∈ Finset.Ioc (x / y i) (t / y i), H (y i * n)‖ ≤ B) :
    ‖∑ i ∈ s, W i * ∑ n ∈ Finset.Ioc (x / y i) (X / y i),
      (Real.log ((y i * n : ℕ) : ℝ) : ℂ) * H (y i * n)‖ ≤
      2 * Real.log (X : ℝ) * B := by
  let a (u : ℕ) := (∑ i ∈ s, if y i ∣ u then W i else 0) * H u
  let w (u : ℕ) := Real.log (u : ℝ)
  have hmono : MonotoneOn w (Set.Icc x X) := by
    intro m hm n _ hmn
    have hmpos : 0 < m := hx.trans (Set.mem_Icc.mp hm).1
    exact Real.log_le_log (Nat.cast_pos.mpr hmpos) (Nat.cast_le.mpr hmn)
  have hwx : 0 ≤ w x := Real.log_nonneg (Nat.cast_le.mpr hx)
  have ha (t : ℕ) (ht : t ∈ Finset.Icc x X) : ‖∑ u ∈ Finset.Ioc x t, a u‖ ≤ B := by
    dsimp only [a]
    rw [← sum_weighted_multiples_reindex s W y H x t hy]
    exact hS t ht
  rw [sum_weighted_multiples_reindex s W y (fun u => (w u : ℂ) * H u) x X hy]
  have hweight :
      (∑ u ∈ Finset.Ioc x X, (∑ i ∈ s, if y i ∣ u then W i else 0) * ((w u : ℂ) * H u)) =
        ∑ u ∈ Finset.Ioc x X, (w u : ℂ) * a u := by
    refine Finset.sum_congr rfl ?_
    intro u _
    dsimp only [a]
    exact mul_left_comm _ _ _
  rw [hweight]
  exact norm_sum_Ioc_mul_le_of_monotone a w hxX hB hmono hwx ha

end SmoothPred

end


section
namespace SmoothPred

open Finset
open scoped BigOperators


def ProgressionEstimate (D x X : ℕ) (H : ℕ → ℂ) (B : ℝ) : Prop :=
  ∀ {ι : Type} (s : Finset ι) (y : ι → ℕ) (W : ι → ℂ),
    (∀ i ∈ s, 0 < y i ∧ y i ≤ D) →
    (∀ d : ℕ, 1 ≤ d →
      (∑ i ∈ s.filter (fun i => y i = d), ‖W i‖) ≤
        (1 + Real.log (x : ℝ)) * (d.divisors.card : ℝ) ^ 2) →
    ‖∑ i ∈ s, W i * typeIProgression x X (y i) H‖ ≤ B

theorem norm_truncVaughanShort_le_of_progressionEstimate (U x X Z j : ℕ)
    (hUx : U ≤ x) (hZ : 1 ≤ Z) (H : ℕ → ℂ) (B : ℝ)
    (hP : ProgressionEstimate (U ^ 2 * Z ^ j) x X H B) :
    ‖truncVaughanShort U x X Z j H‖ ≤ B := by
  rw [truncVaughanShort_eq_weighted_progressions]
  exact hP (truncShortIndices U Z j) truncShortModulus (truncShortWeight Z)
    (fun _ hi => truncShortModulus_bounds hZ hi)
    (sum_norm_truncShortWeight_le U Z j x · hUx ·)

theorem norm_truncVaughanLog_le_of_progressionEstimate (U x X Z j : ℕ)
    (hUx : U ≤ x) (hx : 1 ≤ x) (hxX : x ≤ X) (hZ : 1 ≤ Z) (H : ℕ → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hP : ∀ t ∈ Icc x X, ProgressionEstimate (U ^ 2 * Z ^ j) x t H B) :
    ‖truncVaughanLog U x X Z j H‖ ≤ (2 * Real.log (X : ℝ) + 1) * B := by
  let S := truncLogIndices U Z j
  let y := truncLogModulus
  have hy : ∀ i ∈ S, 0 < y i ∧ y i ≤ U ^ 2 * Z ^ j :=
    fun _ hi => truncLogModulus_bounds hZ hi
  have hlog :
      ‖∑ i ∈ S, truncLogWeight Z i *
        typeIProgression x X (y i) (fun n => (Real.log (n : ℝ) : ℂ) * H n)‖ ≤
        2 * Real.log (X : ℝ) * B := by
    apply norm_sum_weighted_multiples_log_le S (truncLogWeight Z) y H x X
      (fun i hi => (hy i hi).1) hx hxX hB
    intro t ht
    exact hP t ht S y (truncLogWeight Z) hy (sum_norm_truncLogWeight_le U Z j x)
  have hoff :
      ‖∑ i ∈ S, truncLogOffsetWeight Z i * typeIProgression x X (y i) H‖ ≤ B :=
    hP X (mem_Icc.mpr ⟨hxX, le_rfl⟩) S y (truncLogOffsetWeight Z) hy
      (sum_norm_truncLogOffsetWeight_le U Z j x · hUx ·)
  rw [truncVaughanLog_eq_weighted_progressions]
  calc
    _ ≤ ‖∑ i ∈ S, truncLogWeight Z i *
          typeIProgression x X (y i) (fun n => (Real.log (n : ℝ) : ℂ) * H n)‖ +
        ‖∑ i ∈ S, truncLogOffsetWeight Z i * typeIProgression x X (y i) H‖ := norm_sub_le _ _
    _ ≤ 2 * Real.log (X : ℝ) * B + B := add_le_add hlog hoff
    _ = _ := by ring

theorem norm_truncVaughan_le_of_progressionEstimate (U x X Z j : ℕ)
    (hUx : U ≤ x) (hx : 1 ≤ x) (hxX : x ≤ X) (hZ : 1 ≤ Z) (H : ℕ → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hP : ∀ t ∈ Icc x X, ProgressionEstimate (U ^ 2 * Z ^ j) x t H B) :
    ‖truncVaughanLog U x X Z j H‖ ≤ (2 * Real.log (X : ℝ) + 1) * B ∧
      ‖truncVaughanShort U x X Z j H‖ ≤ B :=
  ⟨norm_truncVaughanLog_le_of_progressionEstimate U x X Z j hUx hx hxX hZ H B hB hP,
    norm_truncVaughanShort_le_of_progressionEstimate U x X Z j hUx hZ H B
      (hP X (mem_Icc.mpr ⟨hxX, le_rfl⟩))⟩

end SmoothPred

end


section
namespace SmoothPred

noncomputable section

open Filter
open scoped BigOperators Classical

theorem eventually_markingProducts_bounds {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ T ⊆ Finset.range N, T.Nonempty →
      ∀ d ∈ markingProducts (localBands κ x) T,
        Real.exp (bandWidth κ x) < (d : ℝ) ∧ (d : ℝ) ≤ (x : ℝ) ^ ε := by
  let C : ℝ := 2 * (16 : ℝ) ^ N
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hratio := tendsto_bandWidth_atTop (sub_pos.mpr hκ₁)
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    hratio.eventually_ge_atTop ((N : ℝ) * C / ε)] with x hx hs T hT hne d hd
  let w := bandWidth κ x
  let A := C * w
  have hx₁ : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hx₀ : (0 : ℝ) < x := zero_lt_one.trans hx₁
  have hlog : 0 < Real.log (x : ℝ) := Real.log_pos hx₁
  have hw : 0 < w := Real.rpow_pos_of_pos hlog _
  have hA : 0 ≤ A := mul_nonneg hC hw.le
  have hB : PrimeBands (localBands κ x) := canonicalBand_primeBands hw
  obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp hd
  have hf (i : ↥T) := mem_canonicalBand.mp
    (show (f i : ℕ) ∈ canonicalBand w i from (f i).property)
  have hd₀ := markedProduct_pos hB f
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := hne
    let j : ↥T := ⟨i, hi⟩
    have hdiv : (f j : ℕ) ∣ markedProduct T (fun i => f i) :=
      Finset.dvd_prod_of_mem (fun i : ↥T => (f i : ℕ)) (Finset.mem_univ j)
    have hle : ((f j : ℕ) : ℝ) ≤ (markedProduct T (fun i => f i) : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hd₀ hdiv
    exact ((Real.exp_le_exp.mpr (le_canonicalBandScale hw.le i)).trans_lt (hf j).2.1).trans_le hle
  · have hparam (i : ↥T) : 2 * canonicalBandScale w i ≤ A := by
      have hiN := Finset.mem_range.mp (hT i.property)
      have hpow : (16 : ℝ) ^ (i : ℕ) ≤ (16 : ℝ) ^ N :=
        pow_le_pow_right₀ (by norm_num) hiN.le
      unfold A C canonicalBandScale
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hw.le) (by norm_num)
    have hcard : (T.card : ℝ) ≤ N := by
      have hcard := Finset.card_le_card hT
      rw [Finset.card_range] at hcard
      exact_mod_cast hcard
    have hprod : bandWidth (1 - κ) x * w = Real.log (x : ℝ) := by
      dsimp [bandWidth, w]
      rw [← Real.rpow_add hlog, show 1 - κ + κ = 1 by ring, Real.rpow_one]
    have htot : (N : ℝ) * A ≤ ε * Real.log (x : ℝ) := by
      have hs' : (N : ℝ) * C ≤ bandWidth (1 - κ) x * ε := (div_le_iff₀ hε).mp hs
      calc
        _ = ((N : ℝ) * C) * w := by simp only [A, mul_assoc]
        _ ≤ (bandWidth (1 - κ) x * ε) * w := mul_le_mul_of_nonneg_right hs' hw.le
        _ = ε * (bandWidth (1 - κ) x * w) := by ring
        _ = _ := by rw [hprod]
    calc
      _ = ∏ i : ↥T, ((f i : ℕ) : ℝ) := by simp only [markedProduct, Nat.cast_prod]
      _ ≤ ∏ _i : ↥T, Real.exp A := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact Nat.cast_nonneg _
        · intro i _
          exact (hf i).2.2.trans (Real.exp_le_exp.mpr (hparam i))
      _ = Real.exp (∑ _i : ↥T, A) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (ε * Real.log (x : ℝ)) := by
        apply Real.exp_le_exp.mpr
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hcard hA).trans htot
      _ = (x : ℝ) ^ ε := by rw [Real.rpow_def_of_pos hx₀, mul_comm ε]

theorem markingWeight_le_one (B : ℕ → Finset ℕ) (I T : Finset ℕ) (h : ℕ) :
    markingWeight B I T h ≤ 1 := by
  unfold markingWeight
  split
  · apply Finset.prod_le_one₀
    · intro i _
      exact inv_nonneg.mpr (by positivity)
    · intro i _
      apply inv_le_one_of_one_le₀
      have hcard : (0 : ℝ) ≤ (bandDivisors B h i).card := Nat.cast_nonneg _
      linarith
  · exact zero_le_one

theorem abs_markingWeight_mul_centered_le (B : ℕ → Finset ℕ) (I T : Finset ℕ)
    {h Y : ℕ} (hh : 1 ≤ h) (hY : h ≤ Y) (η : ℝ) :
    |markingWeight B I T h * (F Y η h - CI Y η)| ≤ 1 + |CI Y η| := by
  rw [abs_mul, abs_of_nonneg (markingWeight_nonneg B I T h)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (markingWeight_le_one B I T h)).trans
    (abs_centered_le Y η (by omega) hY)

theorem norm_markedBandPhase_le {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    {I T : Finset ℕ} {Y n : ℕ} (hT : T ⊆ I) (hn : 1 ≤ n - 1) (hnY : n - 1 ≤ Y)
    (η a : ℝ) (hsmall : ∀ i ∈ I, ∀ p ∈ B i, p ^ 2 ≤ Y) :
    ‖markedBandPhase B I T Y η a n‖ ≤ 1 + |CI Y η| := by
  have hpos : 0 < n - 1 := by omega
  have hsum :
      (∑ d ∈ (markingProducts B T).filter (fun d => d ∣ n - 1),
        markingWeight B I T ((n - 1) / d) * (F Y η ((n - 1) / d) - CI Y η)) =
      markedBandMass B I T (n - 1) * (F Y η (n - 1) - CI Y η) := by
    rw [markedBandMass, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨hdProd, hdDvd⟩ := Finset.mem_filter.mp hd
    have hF := F_markedProduct_mul hB η hT hsmall (h := (n - 1) / d) hdProd
    rw [Nat.mul_comm d _, Nat.div_mul_cancel hdDvd] at hF
    rw [hF]
  simp only [markedBandPhase, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, hsum, abs_mul,
    abs_of_nonneg (markedBandMass_nonneg B I T (n - 1))]
  exact (mul_le_of_le_one_left (abs_nonneg _) (markedBandMass_le_one hB I T hpos.ne')).trans
    (abs_centered_le Y η hpos hnY)

end

end SmoothPred

end


section
namespace SmoothPred

noncomputable section

open Filter

def typeICut (κ : ℝ) (x : ℕ) : ℕ :=
  vaughanCut x ^ 2 * roughCut κ x ^ roughOrder x

def typeIProductCut (x : ℕ) : ℕ :=
  ⌊(x : ℝ) ^ (1 / 20 : ℝ)⌋₊

theorem eventually_typeICut_bounds {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1) :
    ∀ᶠ x : ℕ in atTop,
      1 ≤ typeICut κ x ∧ (typeICut κ x : ℝ) ≤ (x : ℝ) ^ (41 / 100 : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_roughCut_bounds hκ hκ₁,
    eventually_roughCut_pow_roughOrder_le hκ (by norm_num : (0 : ℝ) < 1 / 100)]
    with x hx hrough htail
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hxPos : (0 : ℝ) < x := zero_lt_one.trans_le hxR
  have hv : 1 ≤ vaughanCut x := by
    apply (Nat.one_le_floor_iff _).mpr
    exact Real.one_le_rpow hxR (by norm_num)
  have hz : 1 ≤ roughCut κ x := by omega
  refine ⟨?_, ?_⟩
  · exact Nat.mul_pos (pow_pos hv _) (pow_pos hz _)
  · have hvUpper : (vaughanCut x : ℝ) ≤ (x : ℝ) ^ (1 / 5 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg hxPos.le _)
    have hvSq : (vaughanCut x : ℝ) ^ 2 ≤ (x : ℝ) ^ (2 / 5 : ℝ) := calc
      _ ≤ ((x : ℝ) ^ (1 / 5 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hvUpper 2
      _ = _ := by rw [← Real.rpow_mul_natCast hxPos.le]; norm_num
    calc
      _ = (vaughanCut x : ℝ) ^ 2 * (roughCut κ x : ℝ) ^ roughOrder x := by
        simp only [typeICut, Nat.cast_mul, Nat.cast_pow]
      _ ≤ (x : ℝ) ^ (2 / 5 : ℝ) * (x : ℝ) ^ (1 / 100 : ℝ) :=
        mul_le_mul hvSq htail (by positivity) (Real.rpow_nonneg hxPos.le _)
      _ = _ := by rw [← Real.rpow_add hxPos]; norm_num

theorem eventually_typeIScales {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1) (N : ℕ) :
    ∀ᶠ x : ℕ in atTop,
      1 ≤ typeICut κ x ∧ 1 ≤ typeIProductCut x ∧ typeIProductCut x ≤ x ∧
      (∀ T ⊆ Finset.range N, T.Nonempty →
        markingProducts (localBands κ x) T ⊆ Finset.Icc 1 (typeIProductCut x)) ∧
      ∀ X ∈ Finset.Icc x (2 * x), ∀ m ∈ Finset.Icc 1 (typeIProductCut x),
        ((m * typeICut κ x ^ 2 : ℕ) : ℝ) ≤ (x : ℝ) ^ (9 / 10 : ℝ) ∧
        typeICut κ x ^ 2 ≤ dyadicCofactorCap X m ∧
        m * dyadicCofactorCap X m ≤ 4 * x := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_typeICut_bounds hκ hκ₁,
    eventually_markingProducts_bounds hκ hκ₁ N (ε := 1 / 20) (by norm_num)]
    with x hx hD hproducts
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hxPos : (0 : ℝ) < x := zero_lt_one.trans_le hxR
  have hM₁ : 1 ≤ typeIProductCut x :=
    (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hxR (by norm_num))
  have hMUpper : (typeIProductCut x : ℝ) ≤ (x : ℝ) ^ (1 / 20 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hxPos.le _)
  have hMx : typeIProductCut x ≤ x := by
    have hr := Real.rpow_le_rpow_of_exponent_le hxR (by norm_num : (1 / 20 : ℝ) ≤ 1)
    rw [Real.rpow_one] at hr
    exact_mod_cast hMUpper.trans hr
  refine ⟨hD.1, hM₁, hMx, ?_, ?_⟩
  · intro T hT hne a ha
    obtain ⟨hal, hau⟩ := hproducts T hT hne a ha
    have ha₀R : 0 < (a : ℝ) := (Real.exp_pos _).trans hal
    have ha₀ : 0 < a := by exact_mod_cast ha₀R
    exact Finset.mem_Icc.mpr ⟨ha₀, (Nat.le_floor_iff (Real.rpow_nonneg hxPos.le _)).mpr hau⟩
  · intro X hX m hm
    obtain ⟨hxX, h2x⟩ := Finset.mem_Icc.mp hX
    obtain ⟨hm₁, hmM⟩ := Finset.mem_Icc.mp hm
    have hmR : (m : ℝ) ≤ (x : ℝ) ^ (1 / 20 : ℝ) :=
      (Nat.cast_le.mpr hmM).trans hMUpper
    have hDSq : (typeICut κ x : ℝ) ^ 2 ≤ (x : ℝ) ^ (41 / 50 : ℝ) := calc
      _ ≤ ((x : ℝ) ^ (41 / 100 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD.2 2
      _ = _ := by rw [← Real.rpow_mul_natCast hxPos.le]; norm_num
    have hbound : ((m * typeICut κ x ^ 2 : ℕ) : ℝ) ≤ (x : ℝ) ^ (9 / 10 : ℝ) := calc
      _ = (m : ℝ) * (typeICut κ x : ℝ) ^ 2 := by simp only [Nat.cast_mul, Nat.cast_pow]
      _ ≤ (x : ℝ) ^ (1 / 20 : ℝ) * (x : ℝ) ^ (41 / 50 : ℝ) :=
        mul_le_mul hmR hDSq (by positivity) (Real.rpow_nonneg hxPos.le _)
      _ = (x : ℝ) ^ (87 / 100 : ℝ) := by rw [← Real.rpow_add hxPos]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hxR (by norm_num)
    have hPowX := Real.rpow_le_rpow_of_exponent_le hxR (by norm_num : (9 / 10 : ℝ) ≤ 1)
    rw [Real.rpow_one] at hPowX
    have hProd : m * typeICut κ x ^ 2 ≤ x := by exact_mod_cast hbound.trans hPowX
    refine ⟨hbound, ?_, (mul_dyadicCofactorCap_le X m).trans (by omega)⟩
    apply le_min
    · apply (Nat.le_div_iff_mul_le (show 0 < m from hm₁)).mpr
      rw [Nat.mul_comm]
      exact hProd.trans (hxX.trans (by omega))
    · have hle : typeICut κ x ^ 2 ≤ m * typeICut κ x ^ 2 := by
        simpa only [one_mul] using Nat.mul_le_mul_right (typeICut κ x ^ 2) hm₁
      exact hle.trans (hProd.trans hxX)

theorem eventually_exp_bandWidth_le_of_dyadicBandSlice_nonempty {κ : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ < 1) (N : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ T ⊆ Finset.range N, T.Nonempty → ∀ m : ℕ,
      (dyadicBandSlice (markingProducts (localBands κ x) T) m).Nonempty →
        Real.exp (bandWidth κ x) ≤ (m : ℝ) := by
  filter_upwards [eventually_markingProducts_bounds hκ hκ₁ N (ε := 1) zero_lt_one]
    with x hb T hT hne m hs
  obtain ⟨a, ha⟩ := hs
  obtain ⟨hprod, hIoc⟩ := Finset.mem_inter.mp ha
  have haUpper : (a : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Ioc.mp hIoc).2
  exact ((hb T hT hne a hprod).1.trans_le haUpper).le

end

end SmoothPred

end


section
namespace SmoothPred

open Filter Finset


def MinorIReady (A : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∀ N : ℕ,
    ∀ᶠ x : ℕ in atTop, ∀ X Y : ℕ, x ≤ X → X ≤ 2 * x → X ≤ Y →
      ∀ T ⊆ Finset.range N, T.Nonempty → ∀ η α : ℝ,
        TypeIApproximation (x : ℝ) ((Real.log (x : ℝ)) ^ A) α →
        ProgressionEstimate (typeICut κ x) x X
          (markedBandPhase (localBands κ x) (Finset.range N) T Y η α)
          ((1 + |CI Y η|) * ((x : ℝ) / (Real.log (x : ℝ)) ^ (8 : ℕ)))

private theorem minorI_log_budget (x X : ℕ) (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 < ε)
    (hx : 2 ≤ x) (hxX : x ≤ X) (hX : X ≤ 2 * x)
    (hL : 1 ≤ Real.log (x : ℝ)) (hlarge : 10 * M / ε ≤ Real.log (x : ℝ)) :
    (2 * Real.log (X : ℝ) + 1) * (M * ((x : ℝ) / (Real.log (x : ℝ)) ^ (8 : ℕ))) ≤
      (ε / 2) * (x : ℝ) := by
  let L := Real.log (x : ℝ)
  have hxR : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hxpos : 0 < (x : ℝ) := zero_lt_two.trans_le hxR
  have hXpos : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hXR : (X : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast hX
  have hlog : Real.log (X : ℝ) ≤ 2 * L := by
    calc
      _ ≤ Real.log (2 * (x : ℝ)) := Real.log_le_log hXpos hXR
      _ = Real.log 2 + L := Real.log_mul (by norm_num) hxpos.ne'
      _ ≤ 2 * L := by linarith only [Real.log_le_log zero_lt_two hxR]
  have hfactor : 2 * Real.log (X : ℝ) + 1 ≤ 5 * L := by linarith only [hL, hlog]
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hpow : L ^ (2 : ℕ) ≤ L ^ (8 : ℕ) := pow_le_pow_right₀ hL (by norm_num)
  have hfrac : (x : ℝ) / L ^ (8 : ℕ) ≤ (x : ℝ) / L ^ (2 : ℕ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg x) (pow_pos hLpos 2) hpow
  have hMlarge : 10 * M ≤ ε * L := by
    simpa only [mul_comm] using (div_le_iff₀ hε).mp hlarge
  have hMsmall : 5 * M ≤ (ε / 2) * L := by linarith only [hMlarge]
  calc
    _ ≤ (5 * L) * (M * ((x : ℝ) / L ^ (2 : ℕ))) :=
      mul_le_mul hfactor (mul_le_mul_of_nonneg_left hfrac hM) (by positivity) (by positivity)
    _ = 5 * M * (x : ℝ) / L := by
      field_simp [hLpos.ne']
    _ ≤ _ := by
      apply (div_le_iff₀ hLpos).mpr
      calc
        _ ≤ ((ε / 2) * L) * (x : ℝ) := mul_le_mul_of_nonneg_right hMsmall (Nat.cast_nonneg x)
        _ = _ := by ring

private theorem eventually_minorI_marked {A κ : ℝ} {K : ℕ} (hReady : MinorIReady A)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hK : 1 ≤ K) (η : ℝ) {P : ℕ → ℕ → ℝ → Prop}
    (hP : ∀ Y x a, P Y x a → TypeIApproximation (x : ℝ) ((Real.log (x : ℝ)) ^ A) a)
    (N : ℕ) (T : Finset ℕ) (hT : T ∈ (range N).powersetCard K)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y → ∀ a : ℝ, P Y x a →
      ‖roughVaughanLog (vaughanCut x) x X (roughCut κ x)
        (markedBandPhase (localBands κ x) (range N) T Y η a)‖ ≤ ε * (x : ℝ) ∧
      ‖roughVaughanShort (vaughanCut x) x X (roughCut κ x)
        (markedBandPhase (localBands κ x) (range N) T Y η a)‖ ≤ ε * (x : ℝ) := by
  obtain ⟨M, hM, hcenter⟩ := center_factor_bounded η
  obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hεhalf : 0 < ε / 2 := by positivity
  have hnatLog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge := hnatLog.eventually_ge_atTop (max 1 (10 * M / ε))
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_block_start (hReady κ hκ hκ₁ N),
    eventually_block_start (eventually_localBands_bounds hκ hκ₁ N),
    eventually_block_start (eventually_roughCut_bounds hκ hκ₁),
    eventually_block_start (eventually_truncVaughan_errors_le hκ hM hεhalf),
    eventually_block_start hlarge] with Y hY hready hbands hcuts herr hlog
  intro x X hx a ha
  have hx₂ : 2 ≤ x := hx.two
  let H := markedBandPhase (localBands κ x) (range N) T Y η a
  let B := (1 + |CI Y η|) * ((x : ℝ) / (Real.log (x : ℝ)) ^ (8 : ℕ))
  obtain ⟨hprime, hband⟩ := hbands x X hx
  have hs (i : ℕ) (hi : i ∈ range N) (p : ℕ) (hp : p ∈ localBands κ x i) : p ^ 2 ≤ Y :=
    (hband i hi p hp).2.2.trans (hx.le.trans hx.end_le)
  have hnorm (n : ℕ) (hn : n ∈ Ioc x X) : ‖H n‖ ≤ M := by
    obtain ⟨hnx, hnX⟩ := Finset.mem_Ioc.mp hn
    exact (norm_markedBandPhase_le hprime hTsub (by omega) ((Nat.sub_le n 1).trans (hnX.trans hx.end_le))
      η a hs).trans (hcenter Y hY)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hPprefix (t : ℕ) (ht : t ∈ Icc x X) :
      ProgressionEstimate (vaughanCut x ^ 2 * roughCut κ x ^ roughOrder x) x t H B := by
    change ProgressionEstimate (typeICut κ x) x t H B
    obtain ⟨hxt, htX⟩ := Finset.mem_Icc.mp ht
    exact hready x X hx t Y hxt (htX.trans hx.upper) (htX.trans hx.end_le)
      T hTsub hTne η a (hP Y x a ha)
  have hZ : 1 ≤ roughCut κ x := (by norm_num : 1 ≤ 2).trans (hcuts x X hx).1
  have hterms := norm_truncVaughan_le_of_progressionEstimate (vaughanCut x) x X (roughCut κ x)
    (roughOrder x) (vaughanCut_le x) (by omega) hx.le hZ H B hB hPprefix
  have herr' := herr x X hx X hx.le hx.upper H hnorm
  have hlogLarge := max_le_iff.mp (hlog x X hx)
  have hboundB : B ≤ M * ((x : ℝ) / (Real.log (x : ℝ)) ^ (8 : ℕ)) :=
    mul_le_mul_of_nonneg_right (hcenter Y hY) (by positivity)
  have hbudget : (2 * Real.log (X : ℝ) + 1) * B ≤ (ε / 2) * (x : ℝ) :=
    (mul_le_mul_of_nonneg_left hboundB (by positivity [Real.log_natCast_nonneg X])).trans
      (minorI_log_budget x X M ε hM.le hε hx.two hx.le hx.upper hlogLarge.1 hlogLarge.2)
  have hshortBudget : B ≤ (ε / 2) * (x : ℝ) := by
    have hfactor : 1 ≤ 2 * Real.log (X : ℝ) + 1 := by linarith [Real.log_natCast_nonneg X]
    exact (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hfactor hB :
      B ≤ (2 * Real.log (X : ℝ) + 1) * B).trans hbudget
  constructor
  · calc
      _ ≤ ‖roughVaughanLog (vaughanCut x) x X (roughCut κ x) H -
             truncVaughanLog (vaughanCut x) x X (roughCut κ x) (roughOrder x) H‖ +
            ‖truncVaughanLog (vaughanCut x) x X (roughCut κ x) (roughOrder x) H‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ (ε / 2) * (x : ℝ) + (ε / 2) * (x : ℝ) :=
        (add_le_add herr'.1 (hterms.1.trans hbudget))
      _ = _ := by ring
  · calc
      _ ≤ ‖roughVaughanShort (vaughanCut x) x X (roughCut κ x) H -
             truncVaughanShort (vaughanCut x) x X (roughCut κ x) (roughOrder x) H‖ +
            ‖truncVaughanShort (vaughanCut x) x X (roughCut κ x) (roughOrder x) H‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ (ε / 2) * (x : ℝ) + (ε / 2) * (x : ℝ) :=
        (add_le_add herr'.2 (hterms.2.trans hshortBudget))
      _ = _ := by ring

theorem minorI_markedSmall {A κ : ℝ} {K : ℕ} (hReady : MinorIReady A)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hK : 1 ≤ K) (η : ℝ) {P : ℕ → ℕ → ℝ → Prop}
    (hP : ∀ Y x a, P Y x a → TypeIApproximation (x : ℝ) ((Real.log (x : ℝ)) ^ A) a) :
    MarkedSmall η κ K P roughVaughanLog ∧ MarkedSmall η κ K P roughVaughanShort := by
  constructor
  · intro N _ T hT ε hε
    filter_upwards [eventually_minorI_marked hReady hκ hκ₁ hK η hP N T hT ε hε] with Y hY
    exact fun x X hx a ha => (hY x X hx a ha).1
  · intro N _ T hT ε hε
    filter_upwards [eventually_minorI_marked hReady hκ hκ₁ hK η hP N T hT ε hε] with Y hY
    exact fun x X hx a ha => (hY x X hx a ha).2

end SmoothPred

end


section
namespace SmoothPred

noncomputable section

open Filter Finset
open scoped BigOperators Classical








def FarLayerSmall (η κ : ℝ) (K : ℕ) (P : ℕ → ℕ → ℝ → Prop) (σ : ℝ) : Prop :=
  ∀ N : ℕ, K ≤ N → ∀ T ∈ (range N).powersetCard K,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y → ∀ a : ℝ, P Y x a →
      ‖offDiagonalLong κ (Real.exp ((Real.log (x : ℝ)) ^ σ)) x X
        (markedBandPhase (localBands κ x) (range N) T Y η a)‖ ≤ ε * (x : ℝ)








def FarBoxSmall (η κ : ℝ) (K : ℕ) (P : ℕ → ℕ → ℝ → Prop) (σ : ℝ) : Prop :=
  ∀ N : ℕ, K ≤ N → ∀ T ∈ (range N).powersetCard K,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y → ∀ a : ℝ, P Y x a →
      ∀ M : ℕ, 1 ≤ M → M ≤ X →
        ∀ Nbox : ℕ, 1 ≤ Nbox → Nbox ≤ X →
          typeIIOffDiagonalBox (vaughanCut x) x
            (Real.exp ((Real.log (x : ℝ)) ^ σ)) M Nbox →
            ‖roughVaughanOffDiagonalBox κ
              (Real.exp ((Real.log (x : ℝ)) ^ σ)) x X M Nbox
              (markedBandPhase (localBands κ x) (range N) T Y η a)‖ ≤
              ε * (x : ℝ) /
                (1 + Real.log (X : ℝ) / Real.log 2) ^ (2 : ℕ)


theorem markedSmall_long_of_farLayer {η κ : ℝ} {K : ℕ}
    {P : ℕ → ℕ → ℝ → Prop} {σ : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hσ : 0 ≤ σ) (hσ₂ : σ + 2 * κ < 1)
    (hfar : FarLayerSmall η κ K P σ) :
    MarkedSmall η κ K P roughVaughanLong := by
  intro N hK T hT ε hε
  obtain ⟨C, hC, hcenter⟩ := center_factor_bounded η
  have hεhalf : 0 < ε / 2 := by positivity
  filter_upwards [
    hfar N hK T hT (ε / 2) hεhalf,
    eventually_block_start
      (eventually_norm_thinLong_le hκ hκ₁ hσ hσ₂ hC.le hεhalf),
    eventually_block_start (eventually_localBands_bounds hκ hκ₁ N),
    eventually_ge_atTop (4 : ℕ)] with Y hfarY hthin hbands hY
  intro x X hx a ha
  let R : ℝ := Real.exp ((Real.log (x : ℝ)) ^ σ)
  let H : ℕ → ℂ := markedBandPhase (localBands κ x) (range N) T Y η a
  obtain ⟨hprime, hsmall⟩ := hbands x X hx
  have hTsub : T ⊆ range N := (Finset.mem_powersetCard.mp hT).1
  have hs (i : ℕ) (hi : i ∈ range N) (p : ℕ) (hp : p ∈ localBands κ x i) :
      p ^ 2 ≤ Y :=
    (hsmall i hi p hp).2.2.trans (hx.le.trans hx.end_le)
  have hH : ∀ q ∈ Finset.Ioc x X, ‖H q‖ ≤ C := by
    intro q hq
    obtain ⟨hxq, hqX⟩ := Finset.mem_Ioc.mp hq
    have h2q : 2 < q := hx.two.trans_lt hxq
    exact (norm_markedBandPhase_le hprime hTsub (by omega)
      ((Nat.sub_le q 1).trans (hqX.trans hx.end_le)) η a hs).trans (hcenter Y hY)
  have hthinY : ‖thinLong κ R x X H‖ ≤ (ε / 2) * (x : ℝ) := by
    exact hthin x X hx X (Finset.mem_Icc.mpr ⟨hx.le, hx.upper⟩) H hH
  have hfarY' : ‖offDiagonalLong κ R x X H‖ ≤ (ε / 2) * (x : ℝ) :=
    hfarY x X hx a ha
  calc
    ‖roughVaughanLong (vaughanCut x) x X (roughCut κ x) H‖
        ≤ ‖thinLong κ R x X H‖ + ‖offDiagonalLong κ R x X H‖ :=
      norm_roughVaughanLong_le_thin_add_offDiagonal _ _ _ _ _
    _ ≤ (ε / 2) * (x : ℝ) + (ε / 2) * (x : ℝ) :=
      by linarith only [hthinY, hfarY']
    _ = ε * (x : ℝ) := by ring


theorem farLayer_of_farBoxes {η κ : ℝ} {K : ℕ}
    {P : ℕ → ℕ → ℝ → Prop} {σ : ℝ}
    (hbox : FarBoxSmall η κ K P σ) :
    FarLayerSmall η κ K P σ := by
  intro N hK T hT ε hε
  filter_upwards [hbox N hK T hT ε hε] with Y hY
  intro x X hx a ha
  let R : ℝ := Real.exp ((Real.log (x : ℝ)) ^ σ)
  let H : ℕ → ℂ := markedBandPhase (localBands κ x) (range N) T Y η a
  let S : ℝ := (1 + Real.log (X : ℝ) / Real.log 2) ^ (2 : ℕ)
  let B : ℝ := ε * (x : ℝ) / S
  have hxOne : 1 ≤ x := (by norm_num : 1 ≤ 2).trans hx.two
  have hX : 1 ≤ X := hxOne.trans hx.le
  have hlogx : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast hxOne)
  have hR : 1 ≤ R := Real.one_le_exp (Real.rpow_nonneg hlogx σ)
  have hS : 0 < S := by dsimp only [S]; positivity
  have hB : 0 ≤ B := by
    dsimp only [B]
    positivity
  have hboxes : ∀ M ∈ Finset.Icc 1 X, ∀ Nbox ∈ Finset.Icc 1 X,
      typeIIOffDiagonalBox (vaughanCut x) x R M Nbox →
        ‖roughVaughanOffDiagonalBox κ R x X M Nbox H‖ ≤ B := by
    intro M hM Nbox hNbox hvalid
    exact hY x X hx a ha M (Finset.mem_Icc.mp hM).1 (Finset.mem_Icc.mp hM).2
      Nbox (Finset.mem_Icc.mp hNbox).1 (Finset.mem_Icc.mp hNbox).2 hvalid
  have hdyadic := norm_offDiagonalLong_le_dyadic_boxes κ R x X H hR hx.upper hB hboxes
  calc
    ‖offDiagonalLong κ R x X H‖ ≤ B * S := hdyadic
    _ = ε * (x : ℝ) := by
      dsimp only [B]
      field_simp [ne_of_gt hS]


theorem markedEstimates_minor_of_farBoxes {η A κ : ℝ} {K : ℕ} {σ : ℝ}
    (hReady : MinorIReady A) (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hσ : 0 ≤ σ) (hσ₂ : σ + 2 * κ < 1) (hK : 1 ≤ K)
    {P : ℕ → ℕ → ℝ → Prop}
    (hP : ∀ Y x a, P Y x a →
      TypeIApproximation (x : ℝ) ((Real.log (x : ℝ)) ^ A) a)
    (hbox : FarBoxSmall η κ K P σ) :
    MarkedEstimates η κ K P := by
  obtain ⟨hlog, hshort⟩ := minorI_markedSmall hReady hκ hκ₁ hK η hP
  exact ⟨hlog, hshort, markedSmall_long_of_farLayer hκ hκ₁ hσ hσ₂
    (farLayer_of_farBoxes hbox)⟩


theorem markedEstimates_transition_of_farBoxes {η A κ : ℝ} {K : ℕ} {σ : ℝ}
    (hReady : MinorIReady A) (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hσ : 0 ≤ σ) (hσ₂ : σ + 2 * κ < 1) (hK : 1 ≤ K)
    (hbox : FarBoxSmall η κ K (TransitionZone A) σ) :
    MarkedEstimates η κ K (TransitionZone A) :=
  markedEstimates_minor_of_farBoxes hReady hκ hκ₁ hσ hσ₂ hK
    (fun _ _ _ ha => ha.1) hbox


theorem markedEstimates_deep_of_farBoxes {η A κ : ℝ} {K : ℕ} {σ : ℝ}
    (hReady : MinorIReady A) (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hσ : 0 ≤ σ) (hσ₂ : σ + 2 * κ < 1) (hK : 1 ≤ K)
    (hbox : FarBoxSmall η κ K (DeepZone A) σ) :
    MarkedEstimates η κ K (DeepZone A) :=
  markedEstimates_minor_of_farBoxes hReady hκ hκ₁ hσ hσ₂ hK
    (fun _ _ _ ha => ha.1) hbox


structure ZoneAssembly (η A : ℝ)
    (Kmajor : ℕ) (κmajor : ℝ)
    (Ktransition : ℕ) (κtransition : ℝ) (σtransition : ℝ)
    (Kdeep : ℕ) (κdeep : ℝ) (σdeep : ℝ) : Prop where
  major : MajorArcAssembly η κmajor Kmajor A
  transitionFar : FarBoxSmall η κtransition Ktransition (TransitionZone A) σtransition
  deepFar : FarBoxSmall η κdeep Kdeep (DeepZone A) σdeep


theorem markedEstimates_of_zoneAssembly {η A : ℝ}
    {Kmajor : ℕ} {κmajor : ℝ}
    {Ktransition : ℕ} {κtransition : ℝ} {σtransition : ℝ}
    {Kdeep : ℕ} {κdeep : ℝ} {σdeep : ℝ}
    (hReady : MinorIReady A)
    (h : ZoneAssembly η A Kmajor κmajor Ktransition κtransition σtransition
      Kdeep κdeep σdeep)
    (hκtransition : 0 < κtransition) (hκtransition₁ : κtransition < 1)
    (hσtransition : 0 ≤ σtransition)
    (hσtransition₂ : σtransition + 2 * κtransition < 1)
    (hKtransition : 1 ≤ Ktransition)
    (hκdeep : 0 < κdeep) (hκdeep₁ : κdeep < 1)
    (hσdeep : 0 ≤ σdeep) (hσdeep₂ : σdeep + 2 * κdeep < 1)
    (hKdeep : 1 ≤ Kdeep) :
    MarkedEstimates η κmajor Kmajor (MajorZone A) ∧
      MarkedEstimates η κtransition Ktransition (TransitionZone A) ∧
      MarkedEstimates η κdeep Kdeep (DeepZone A) :=
  ⟨markedEstimates_of_majorArcAssembly h.major,
    markedEstimates_transition_of_farBoxes hReady hκtransition hκtransition₁
      hσtransition hσtransition₂ hKtransition h.transitionFar,
    markedEstimates_deep_of_farBoxes hReady hκdeep hκdeep₁
      hσdeep hσdeep₂ hKdeep h.deepFar⟩


theorem uniform_of_zoneAssembly {η A : ℝ}
    {Kmajor : ℕ} {κmajor : ℝ}
    {Ktransition : ℕ} {κtransition : ℝ} {σtransition : ℝ}
    {Kdeep : ℕ} {κdeep : ℝ} {σdeep : ℝ}
    (hA : 1 ≤ A)
    (hκmajor : κmajor ∈ Set.Ioo (0 : ℝ) 1)
    (hκtransition : κtransition ∈ Set.Ioo (0 : ℝ) 1)
    (hκdeep : κdeep ∈ Set.Ioo (0 : ℝ) 1)
    (hReady : MinorIReady A)
    (h : ZoneAssembly η A Kmajor κmajor Ktransition κtransition σtransition
      Kdeep κdeep σdeep)
    (hσtransition : 0 ≤ σtransition)
    (hσtransition₂ : σtransition + 2 * κtransition < 1)
    (hKtransition : 1 ≤ Ktransition)
    (hσdeep : 0 ≤ σdeep)
    (hσdeep₂ : σdeep + 2 * κdeep < 1)
    (hKdeep : 1 ≤ Kdeep) :
    Small (fun Y a => ‖mangoldtSum Y η a‖) := by
  obtain ⟨hmajor, htransition, hdeep⟩ :=
    markedEstimates_of_zoneAssembly hReady h
      hκtransition.1 hκtransition.2 hσtransition hσtransition₂ hKtransition
      hκdeep.1 hκdeep.2 hσdeep hσdeep₂ hKdeep
  exact uniform_of_marked_estimates hA hκmajor hκtransition hκdeep
    hmajor htransition hdeep

end

end SmoothPred

end


section
namespace SmoothPred
open Finset Filter
open scoped Classical

def RectSmall (η κ : ℝ) (K : ℕ) (P : ℕ → ℕ → ℝ → Prop) (σ : ℝ) : Prop :=
  ∀ N : ℕ, K ≤ N → ∀ T ∈ (range N).powersetCard K,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y → x < X →
    ∀ t : ℝ, P Y x t → ∀ M L : ℕ, M ≤ X → L ≤ X →
    typeIIOffDiagonalBox (vaughanCut x) x (Real.exp ((Real.log (x : ℝ)) ^ σ)) M L →
    ∀ a b : ℕ → ℂ, (∀ m, ‖a m‖ = 1) → (∀ n, ‖b n‖ = 1) →
    ‖∑ p ∈ (Ioc (M/2) M ×ˢ Ioc (L/2) L), a p.1 * b p.2 * rectTerm κ x
      (markedBandPhase (localBands κ x) (range N) T Y η t) p‖ ≤
      ε * (x : ℝ) / (1 + Real.log X / Real.log 2)^2 / (2 * (2 + 4 * Real.log x)^2)

theorem far_box_of_rect {η κ σ : ℝ} {K : ℕ} {P : ℕ → ℕ → ℝ → Prop}
    (hr : RectSmall η κ K P σ) : FarBoxSmall η κ K P σ := by
  intro N hN T hT ε hε
  filter_upwards [hr N hN T hT ε hε, eventually_block_start (eventually_ge_atTop (72 : ℕ))]
    with Y hy hlarge
  intro x X hx t ht M _ hm L _ hl hv
  have hx72 := hlarge x X hx
  have hlog := Real.log_nonneg (show 1 ≤ (x : ℝ) by exact_mod_cast (show 1 ≤ x by omega))
  have hR := Real.one_le_exp (Real.rpow_nonneg hlog σ)
  rcases hx.le.eq_or_lt with he | h
  · subst X
    simp only [roughVaughanOffDiagonalBox, roughVaughanLongIntegrand]
    have hempty : ∀ m n : ℕ, (vaughanCut x < m ∧ vaughanCut x < n ∧ x < m*n ∧ m*n ≤ x) ↔ False := by
      intro m n
      exact iff_false_intro (fun h => (not_lt.mpr h.2.2.2) h.2.2.1)
    simp [hempty]
    <;> positivity
  have hcost : 0 < 2 * (2 + 4 * Real.log x)^2 := by positivity
  have hb := hy x X hx h t ht M L hm hl hv
  refine (far_rect_scale _ hx72 h hx.upper hm hl hv.2.2.2.1 hR (show 0 ≤ ε * (x : ℝ) / (1 + Real.log X / Real.log 2)^2 / (2 * (2 + 4 * Real.log x)^2) by positivity) hb).trans_eq ?_
  exact mul_div_cancel₀ _ hcost.ne'

end SmoothPred

end


section
namespace SmoothPred

open scoped BigOperators


theorem norm_sum_addPhase_progression_finset_le_truncated (β : ℝ) (s : Finset ℕ)
    {h₀ g N : ℕ} {U : ℝ} (hg : 0 < g) (hlen : (N : ℝ) ≤ U)
    (hs : ∀ h, h ∈ s ↔ ∃ t < N, h = h₀ + t * g) :
    ‖∑ h ∈ s, addPhase (β * (h : ℝ))‖ ≤ truncatedCircleInv U (β * (g : ℝ)) := by
  let c : ℝ := β * (h₀ : ℝ) - β * (g : ℝ)
  have hsum : (∑ h ∈ s, addPhase (β * (h : ℝ))) =
      ∑ n ∈ Finset.Ioc 0 N, addPhase (c + (β * (g : ℝ)) * (n : ℝ)) := by
    symm
    refine Finset.sum_bij (fun n _ => h₀ + (n - 1) * g) ?_ ?_ ?_ ?_
    · intro n hn
      have hn' := Finset.mem_Ioc.mp hn
      exact (hs _).mpr ⟨n - 1, by omega, rfl⟩
    · intro n hn m hm heq
      have hsub : n - 1 = m - 1 :=
        mul_right_cancel₀ hg.ne' (add_left_cancel heq)
      have hn' := Finset.mem_Ioc.mp hn
      have hm' := Finset.mem_Ioc.mp hm
      omega
    · intro h hh
      obtain ⟨t, ht, heq⟩ := (hs h).mp hh
      refine ⟨t + 1, Finset.mem_Ioc.mpr (by omega), ?_⟩
      simpa using heq.symm
    · intro n hn
      have hn' := Finset.mem_Ioc.mp hn
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      simp only [Nat.cast_add, Nat.cast_mul, hcast, c]
      congr 1 <;> ring
  rw [hsum]
  exact norm_sum_Ioc_addPhase_affine_le_truncated c (β * (g : ℝ)) 0 N
    (by simpa only [Nat.sub_zero] using hlen)

private theorem dvd_sub_of_dvd_linear_add_one {m a h h₀ : ℕ}
    (hh : m ∣ a * h + 1) (hh₀ : m ∣ a * h₀ + 1) :
    m ∣ h - h₀ := by
  have hdiff : m ∣ (a * h₀ + 1) * h - (a * h + 1) * h₀ :=
    Nat.dvd_sub (dvd_mul_of_dvd_left hh₀ h) (dvd_mul_of_dvd_left hh h₀)
  have heq : (a * h₀ + 1) * h - (a * h + 1) * h₀ = h - h₀ := by
    simp only [add_mul, one_mul]
    rw [show a * h * h₀ = a * h₀ * h by ring]
    omega
  simpa only [heq] using hdiff

private theorem dvd_linear_add_one_add {m a h₀ e : ℕ}
    (hh₀ : m ∣ a * h₀ + 1) (he : m ∣ e) :
    m ∣ a * (h₀ + e) + 1 := by
  rw [show a * (h₀ + e) + 1 = (a * h₀ + 1) + a * e by ring]
  exact dvd_add hh₀ (dvd_mul_of_dvd_right he a)


theorem norm_sum_Ioc_addPhase_linear_pair_dvd_le_truncated (β : ℝ)
    (a b y z l u : ℕ) {U : ℝ} (hy : 0 < y) (hz : 0 < z)
    (hU : 1 + (u : ℝ) / (Nat.lcm y z : ℝ) ≤ U) :
    ‖∑ h ∈ (Finset.Ioc l u).filter (fun h => y ∣ a * h + 1 ∧ z ∣ b * h + 1),
      addPhase (β * (h : ℝ))‖ ≤ truncatedCircleInv U (β * (Nat.lcm y z : ℝ)) := by
  let g := Nat.lcm y z
  let S := (Finset.Ioc l u).filter (fun h => y ∣ a * h + 1 ∧ z ∣ b * h + 1)
  have hg : 0 < g := Nat.lcm_pos hy hz
  have hgR : 0 < (g : ℝ) := Nat.cast_pos.mpr hg
  have hU' : 1 + (u : ℝ) / (g : ℝ) ≤ U := hU
  change ‖∑ h ∈ S, addPhase (β * (h : ℝ))‖ ≤ truncatedCircleInv U (β * (g : ℝ))
  by_cases hs : S.Nonempty
  · let h₀ := S.min' hs
    let N := (u - h₀) / g + 1
    have hh₀ : h₀ ∈ S := S.min'_mem hs
    obtain ⟨hwin₀, hy₀, hz₀⟩ := Finset.mem_filter.mp hh₀
    have hh₀left : l < h₀ := (Finset.mem_Ioc.mp hwin₀).1
    have hh₀right : h₀ ≤ u := (Finset.mem_Ioc.mp hwin₀).2
    have hprogress (h : ℕ) : h ∈ S ↔ ∃ t < N, h = h₀ + t * g := by
      constructor
      · intro hh
        have hmin : h₀ ≤ h := S.min'_le h hh
        obtain ⟨hwin, hyh, hzh⟩ := Finset.mem_filter.mp hh
        have hhu : h ≤ u := (Finset.mem_Ioc.mp hwin).2
        have hdiv : g ∣ h - h₀ := Nat.lcm_dvd_iff.mpr
          ⟨dvd_sub_of_dvd_linear_add_one hyh hy₀, dvd_sub_of_dvd_linear_add_one hzh hz₀⟩
        obtain ⟨t, ht⟩ := hdiv
        have hd : h - h₀ = t * g := ht.trans (mul_comm g t)
        have htg : t * g ≤ u - h₀ := hd ▸ Nat.sub_le_sub_right hhu h₀
        have htn : t < N := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hg).mpr htg)
        exact ⟨t, htn, by omega⟩
      · rintro ⟨t, ht, rfl⟩
        have htg : t * g ≤ u - h₀ := (Nat.le_div_iff_mul_le hg).mp (Nat.lt_succ_iff.mp ht)
        have hwin : h₀ + t * g ∈ Finset.Ioc l u := by
          apply Finset.mem_Ioc.mpr
          constructor <;> omega
        have hyt : y ∣ t * g := dvd_mul_of_dvd_right (Nat.dvd_lcm_left y z) t
        have hzt : z ∣ t * g := dvd_mul_of_dvd_right (Nat.dvd_lcm_right y z) t
        exact Finset.mem_filter.mpr
          ⟨hwin, dvd_linear_add_one_add hy₀ hyt, dvd_linear_add_one_add hz₀ hzt⟩
    have hlen : (N : ℝ) ≤ U := by
      have hq : (((u - h₀) / g : ℕ) : ℝ) ≤ ((u - h₀ : ℕ) : ℝ) / (g : ℝ) := Nat.cast_div_le
      have hsub : ((u - h₀ : ℕ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast Nat.sub_le u h₀
      have hdiv := div_le_div_of_nonneg_right hsub hgR.le
      dsimp only [N]
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [hq, hdiv, hU']
    exact norm_sum_addPhase_progression_finset_le_truncated β S hg hlen hprogress
  · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    have hU₀ : 0 ≤ U := by
      linarith only [hU', div_nonneg (Nat.cast_nonneg u) hgR.le]
    rw [hempty, Finset.sum_empty, norm_zero]
    exact truncatedCircleInv_nonneg hU₀ _

theorem norm_sum_Ioc_addPhase_linear_pair_dvd_sub_le_truncated (α : ℝ)
    (a b y z l u : ℕ) {U : ℝ} (hy : 0 < y) (hz : 0 < z)
    (hU : 1 + (u : ℝ) / (Nat.lcm y z : ℝ) ≤ U) :
    ‖∑ h ∈ (Finset.Ioc l u).filter (fun h => y ∣ a * h + 1 ∧ z ∣ b * h + 1),
      addPhase (α * ((a : ℝ) - (b : ℝ)) * (h : ℝ))‖ ≤
      truncatedCircleInv U (α * ((a : ℝ) - (b : ℝ)) * (Nat.lcm y z : ℝ)) :=
  norm_sum_Ioc_addPhase_linear_pair_dvd_le_truncated (α * ((a : ℝ) - (b : ℝ)))
    a b y z l u hy hz hU


theorem norm_sum_Ioc_addPhase_linear_pair_dvd_dist_le_truncated (α : ℝ)
    (a b y z l u : ℕ) {U : ℝ} (hy : 0 < y) (hz : 0 < z)
    (hU : 1 + (u : ℝ) / (Nat.lcm y z : ℝ) ≤ U) :
    ‖∑ h ∈ (Finset.Ioc l u).filter (fun h => y ∣ a * h + 1 ∧ z ∣ b * h + 1),
      addPhase (α * ((a : ℝ) - (b : ℝ)) * (h : ℝ))‖ ≤
      truncatedCircleInv U (α * (Nat.dist a b : ℝ) * (Nat.lcm y z : ℝ)) := by
  have hbound := norm_sum_Ioc_addPhase_linear_pair_dvd_sub_le_truncated α a b y z l u hy hz hU
  rcases le_total a b with hab | hba
  · have heq : α * ((a : ℝ) - (b : ℝ)) * (Nat.lcm y z : ℝ) =
        -(α * (Nat.dist a b : ℝ) * (Nat.lcm y z : ℝ)) := by
      rw [Nat.dist_eq_sub_of_le hab, Nat.cast_sub hab]
      ring
    rw [heq] at hbound
    simpa only [truncatedCircleInv, circleDist_neg] using hbound
  · simpa only [Nat.dist_eq_sub_of_le_right hba, Nat.cast_sub hba] using hbound

end SmoothPred

end


section
namespace SmoothPred

open scoped BigOperators Classical

private abbrev typeIActive {ι : Type*} (y : ι → ℕ) (l u : ℕ → ℕ)
    (p : ℕ × ι) (h : ℕ) : Prop :=
  h ∈ Finset.Ioc (l p.1) (u p.1) ∧ y p.2 ∣ p.1 * h + 1

private noncomputable def typeIMarkedTerm {ι : Type*} (α : ℝ) (W : ι → ℂ)
    (y : ι → ℕ) (l u : ℕ → ℕ) (p : ℕ × ι) (h : ℕ) : ℂ :=
  if typeIActive y l u p h then W p.2 * addPhase (α * (p.1 : ℝ) * (h : ℝ)) else 0

private noncomputable def typeIKernelWeight {ι : Type*} (α : ℝ) (H : ℕ)
    (W : ι → ℂ) (y : ι → ℕ) (p q : ℕ × ι) : ℝ :=
  let g := Nat.lcm (y p.2) (y q.2)
  ‖W p.2‖ * ‖W q.2‖ *
    truncatedCircleInv (1 + (H : ℝ) / (g : ℝ))
      (α * (Nat.dist p.1 q.1 : ℝ) * (g : ℝ))

private theorem star_typeI_addPhase (x : ℝ) : star (addPhase x) = addPhase (-x) := by
  simp only [addPhase, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private theorem typeI_pair_kernel_bound {ι : Type*} (α : ℝ) (H : ℕ) (W : ι → ℂ)
    (y : ι → ℕ) (l u : ℕ → ℕ) (p q : ℕ × ι)
    (hyp : 0 < y p.2) (hyq : 0 < y q.2) (hup : u p.1 ≤ H) :
    ‖∑ h ∈ Finset.Icc 1 H,
      typeIMarkedTerm α W y l u p h * star (typeIMarkedTerm α W y l u q h)‖ ≤
      typeIKernelWeight α H W y p q := by
  let J := Finset.Icc 1 H
  let S := (Finset.Ioc (max (l p.1) (l q.1)) (min (u p.1) (u q.1))).filter
    (fun h => y p.2 ∣ p.1 * h + 1 ∧ y q.2 ∣ q.1 * h + 1)
  let g := Nat.lcm (y p.2) (y q.2)
  have hfilter : J.filter (fun h => typeIActive y l u p h ∧ typeIActive y l u q h) = S := by
    ext h
    simp only [J, S, Finset.mem_filter, Finset.mem_Icc, typeIActive, Finset.mem_Ioc,
      max_lt_iff, le_min_iff]
    constructor
    · rintro ⟨_, ⟨⟨hpl, hpu⟩, hpi⟩, ⟨⟨hql, hqu⟩, hqi⟩⟩
      exact ⟨⟨⟨hpl, hql⟩, hpu, hqu⟩, hpi, hqi⟩
    · rintro ⟨⟨⟨hpl, hql⟩, hpu, hqu⟩, hpi, hqi⟩
      exact ⟨⟨by omega, hpu.trans hup⟩, ⟨⟨hpl, hpu⟩, hpi⟩, ⟨⟨hql, hqu⟩, hqi⟩⟩
  have hprod (h : ℕ) :
      typeIMarkedTerm α W y l u p h * star (typeIMarkedTerm α W y l u q h) =
        if typeIActive y l u p h ∧ typeIActive y l u q h then
          (W p.2 * star (W q.2)) * addPhase (α * ((p.1 : ℝ) - (q.1 : ℝ)) * (h : ℝ))
        else 0 := by
    by_cases hp : typeIActive y l u p h
    · by_cases hq : typeIActive y l u q h
      · rw [typeIMarkedTerm, typeIMarkedTerm, ite_eq_left hp, ite_eq_left hq,
          ite_eq_left (And.intro hp hq), star_mul, star_typeI_addPhase]
        have hphase : α * (p.1 : ℝ) * (h : ℝ) + -(α * (q.1 : ℝ) * (h : ℝ)) =
            α * ((p.1 : ℝ) - (q.1 : ℝ)) * (h : ℝ) := by ring
        rw [← hphase, addPhase_add]
        ring
      · simp [typeIMarkedTerm, hp, hq]
    · simp [typeIMarkedTerm, hp]
  have hfactor :
      (∑ h ∈ J, typeIMarkedTerm α W y l u p h * star (typeIMarkedTerm α W y l u q h)) =
        (W p.2 * star (W q.2)) *
          ∑ h ∈ S, addPhase (α * ((p.1 : ℝ) - (q.1 : ℝ)) * (h : ℝ)) := by
    simp_rw [hprod]
    rw [← Finset.sum_filter, hfilter, Finset.mul_sum]
  have hupper : 1 + ((min (u p.1) (u q.1) : ℕ) : ℝ) / (g : ℝ) ≤
      1 + (H : ℝ) / (g : ℝ) := by
    have hmin : ((min (u p.1) (u q.1) : ℕ) : ℝ) ≤ (H : ℝ) := by
      exact_mod_cast (min_le_left (u p.1) (u q.1)).trans hup
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hmin (Nat.cast_nonneg g))
  have hsum := norm_sum_Ioc_addPhase_linear_pair_dvd_dist_le_truncated
    α p.1 q.1 (y p.2) (y q.2) (max (l p.1) (l q.1)) (min (u p.1) (u q.1))
    hyp hyq hupper
  change ‖∑ h ∈ J, typeIMarkedTerm α W y l u p h * star (typeIMarkedTerm α W y l u q h)‖ ≤ _
  rw [hfactor]
  simp only [norm_mul, norm_star, typeIKernelWeight]
  exact mul_le_mul_of_nonneg_left hsum (mul_nonneg (norm_nonneg _) (norm_nonneg _))


theorem typeI_marked_kernel_bound {ι : Type*} (α : ℝ) (H : ℕ) (A : Finset ℕ) (s : Finset ι)
    (W : ι → ℂ) (y : ι → ℕ) (l u : ℕ → ℕ) (c : ℕ → ℂ)
    (hy : ∀ i ∈ s, 0 < y i) (hu : ∀ a ∈ A, u a ≤ H)
    (hc : ∀ h ∈ Finset.Icc 1 H, ‖c h‖ ≤ 1) :
    ‖∑ h ∈ Finset.Icc 1 H, c h *
        (∑ a ∈ A, ∑ i ∈ s, if h ∈ Finset.Ioc (l a) (u a) ∧ y i ∣ a * h + 1 then
          W i * addPhase (α * (a : ℝ) * (h : ℝ)) else 0)‖ ^ 2 ≤
      (H : ℝ) * ∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ s, ∑ j ∈ s,
        let g := Nat.lcm (y i) (y j)
        ‖W i‖ * ‖W j‖ *
          truncatedCircleInv (1 + (H : ℝ) / (g : ℝ))
            (α * (Nat.dist a b : ℝ) * (g : ℝ)) := by
  let J := Finset.Icc 1 H
  let S := A.product s
  let F := typeIMarkedTerm α W y l u
  let G (h : ℕ) : ℂ := ∑ p ∈ S, F p h
  let K (p q : ℕ × ι) : ℂ := ∑ h ∈ J, F p h * star (F q h)
  have htri : ‖∑ h ∈ J, c h * G h‖ ≤ ∑ h ∈ J, ‖G h‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro h hh
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hc h hh) (norm_nonneg (G h))
  have hCauchy : ‖∑ h ∈ J, c h * G h‖ ^ 2 ≤ (H : ℝ) * ∑ h ∈ J, ‖G h‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
    simpa [J] using Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℝ)) (fun h => ‖G h‖)
  have henergyEq : (∑ h ∈ J, ‖G h‖ ^ 2) = (∑ h ∈ J, G h * star (G h)).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl ?_
    intro h _
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hexpand : (∑ h ∈ J, G h * star (G h)) = ∑ p ∈ S, ∑ q ∈ S, K p q := by
    calc
      _ = ∑ h ∈ J, ∑ p ∈ S, ∑ q ∈ S, F p h * star (F q h) := by
        refine Finset.sum_congr rfl ?_
        intro h _
        dsimp only [G]
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro p _
        rw [Finset.mul_sum]
      _ = ∑ p ∈ S, ∑ h ∈ J, ∑ q ∈ S, F p h * star (F q h) := Finset.sum_comm
      _ = ∑ p ∈ S, ∑ q ∈ S, K p q := by
        refine Finset.sum_congr rfl ?_
        intro p _
        exact Finset.sum_comm
  have henergy : (∑ h ∈ J, ‖G h‖ ^ 2) ≤
      ∑ p ∈ S, ∑ q ∈ S, typeIKernelWeight α H W y p q := by
    calc
      _ = (∑ p ∈ S, ∑ q ∈ S, K p q).re := by rw [henergyEq, hexpand]
      _ ≤ ‖∑ p ∈ S, ∑ q ∈ S, K p q‖ := Complex.re_le_norm _
      _ ≤ ∑ p ∈ S, ∑ q ∈ S, ‖K p q‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
      _ ≤ _ := by
        refine Finset.sum_le_sum ?_
        intro p hp
        refine Finset.sum_le_sum ?_
        intro q hq
        have hp' := Finset.mem_product.mp hp
        have hq' := Finset.mem_product.mp hq
        exact typeI_pair_kernel_bound α H W y l u p q
          (hy p.2 hp'.2) (hy q.2 hq'.2) (hu p.1 hp'.1)
  have horder : (∑ p ∈ S, ∑ q ∈ S, typeIKernelWeight α H W y p q) =
      ∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ s, ∑ j ∈ s, typeIKernelWeight α H W y (a, i) (b, j) := by
    calc
      _ = ∑ a ∈ A, ∑ i ∈ s, ∑ q ∈ S, typeIKernelWeight α H W y (a, i) q :=
        Finset.sum_product A s (fun p => ∑ q ∈ S, typeIKernelWeight α H W y p q)
      _ = ∑ a ∈ A, ∑ i ∈ s, ∑ b ∈ A, ∑ j ∈ s, typeIKernelWeight α H W y (a, i) (b, j) := by
        refine Finset.sum_congr rfl ?_
        intro a _
        refine Finset.sum_congr rfl ?_
        intro i _
        exact Finset.sum_product A s (fun q => typeIKernelWeight α H W y (a, i) q)
      _ = _ := by
        refine Finset.sum_congr rfl ?_
        intro a _
        exact Finset.sum_comm
  have hG (h : ℕ) : G h =
      ∑ a ∈ A, ∑ i ∈ s, if h ∈ Finset.Ioc (l a) (u a) ∧ y i ∣ a * h + 1 then
        W i * addPhase (α * (a : ℝ) * (h : ℝ)) else 0 := by
    calc
      G h = ∑ a ∈ A, ∑ i ∈ s, F (a, i) h :=
        Finset.sum_product A s (fun p => F p h)
      _ = _ := rfl
  have hresult := hCauchy.trans (mul_le_mul_of_nonneg_left henergy (Nat.cast_nonneg H))
  rw [horder] at hresult
  simpa only [J, hG, typeIKernelWeight] using hresult

end SmoothPred

end


section
namespace SmoothPred
open Finset
open scoped BigOperators


theorem divisors_card_mul_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
    intro d hd
    have hdab : d ∣ a * b := Nat.dvd_of_mem_divisors hd
    set g := Nat.gcd d a
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d (by omega)
    have hgd : g ∣ d := Nat.gcd_dvd_left d a
    have hga : g ∣ a := Nat.gcd_dvd_right d a
    set u := d / g
    have hgu : g * u = d := Nat.mul_div_cancel' hgd
    have hcop : Nat.Coprime u (a / g) := by
      have h := Nat.coprime_div_gcd_div_gcd hg_pos
      simpa [g, u] using h
    have hudvd : u ∣ (a / g) * b := by
      have h1 : g * u ∣ g * ((a / g) * b) := by
        rw [hgu, ← mul_assoc, Nat.mul_div_cancel' hga]; exact hdab
      exact (Nat.mul_dvd_mul_iff_left hg_pos).mp h1
    have hub : u ∣ b := hcop.dvd_of_dvd_mul_left hudvd
    refine mem_image.mpr ⟨(g, u), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hga, by omega⟩,
      Nat.mem_divisors.mpr ⟨hub, by omega⟩⟩, hgu⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_product]))


lemma sum_divisors_pow_div_le (r : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ) ^ r) / (n : ℝ)) ≤ (1 + Real.log (N : ℝ)) ^ (2 ^ r) := by
  induction r with
  | zero =>
    simp only [pow_zero, pow_one]
    exact sum_inv_nat_le_one_add_log N hN
  | succ r ih =>
    have hpt : ∀ n ∈ Finset.Icc 1 N,
        ((n.divisors.card : ℝ) ^ (r + 1)) / (n : ℝ) ≤
          ∑ d ∈ n.divisors, (((d.divisors.card : ℝ) ^ r) / (d : ℝ)) * ((((n / d).divisors.card : ℝ) ^ r) / ((n / d : ℕ) : ℝ)) := by
      intro n hn
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      have hcard_eq : (n.divisors.card : ℝ) ^ (r + 1) = ∑ _d ∈ n.divisors, (n.divisors.card : ℝ) ^ r := by
        rw [Finset.sum_const, nsmul_eq_mul, pow_succ, mul_comm]
      rw [hcard_eq, Finset.sum_div]
      refine Finset.sum_le_sum fun d hd => ?_
      have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
      have hq1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn1 hdn) hd1
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
      have hsub : n.divisors.card ≤ d.divisors.card * (n / d).divisors.card := by
        conv_lhs => rw [← hmul]
        exact divisors_card_mul_le hd1 hq1
      have hsubR : (n.divisors.card : ℝ) ≤ (d.divisors.card : ℝ) * ((n / d).divisors.card : ℝ) := by
        exact_mod_cast hsub
      have hpow : (n.divisors.card : ℝ) ^ r ≤ ((d.divisors.card : ℝ) ^ r) * (((n / d).divisors.card : ℝ) ^ r) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hsubR r
      have hcast_n : (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) := by exact_mod_cast hmul.symm
      rw [hcast_n]
      have hdiv := div_le_div_of_nonneg_right hpow (by positivity : 0 ≤ (d : ℝ) * ((n / d : ℕ) : ℝ))
      exact hdiv.trans_eq (by ring)
    have hstep1 : (∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ) ^ (r + 1)) / (n : ℝ)) ≤
        ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors,
          (((d.divisors.card : ℝ) ^ r) / (d : ℝ)) * ((((n / d).divisors.card : ℝ) ^ r) / ((n / d : ℕ) : ℝ)) :=
      Finset.sum_le_sum hpt
    let g : ℕ → ℝ := fun k => ((k.divisors.card : ℝ) ^ r) / (k : ℝ)
    have hg_nn : ∀ k, 0 ≤ g k := fun k => by dsimp only [g]; positivity
    have hstep2 : (∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, g d * g (n / d)) ≤
        ∑ p ∈ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N), g p.1 * g p.2 := by
      set S := (Finset.Icc 1 N).sigma (fun n => n.divisors)
      have hsig : (∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, g d * g (n / d)) =
          ∑ x ∈ S, g x.2 * g (x.1 / x.2) :=
        (Finset.sum_sigma (Finset.Icc 1 N) (fun n => n.divisors) (fun x : (n : ℕ) × ℕ => g x.2 * g (x.1 / x.2))).symm
      rw [hsig]
      have hinj : Set.InjOn (fun x : (n : ℕ) × ℕ => (x.2, x.1 / x.2)) (S : Set ((n : ℕ) × ℕ)) := by
        intro x1 hx1 x2 hx2 heq
        dsimp only at heq
        have h1d : x1.2 ∣ x1.1 := Nat.dvd_of_mem_divisors (mem_sigma.mp (Finset.mem_coe.mp hx1)).2
        have h2d : x2.2 ∣ x2.1 := Nat.dvd_of_mem_divisors (mem_sigma.mp (Finset.mem_coe.mp hx2)).2
        have h2eq : x1.2 = x2.2 := congrArg Prod.fst heq
        have hqeq : x1.1 / x1.2 = x2.1 / x2.2 := congrArg Prod.snd heq
        have h1eq : x1.1 = x2.1 := by
          rw [← Nat.mul_div_cancel' h1d, ← Nat.mul_div_cancel' h2d, hqeq, h2eq]
        cases x1; cases x2; dsimp only at h1eq h2eq; subst h1eq; subst h2eq; rfl
      have hsub : S.image (fun x : (n : ℕ) × ℕ => (x.2, x.1 / x.2)) ⊆ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N) := by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
        obtain ⟨hx1, hx2⟩ := mem_sigma.mp hx
        have hn1 := (mem_Icc.mp hx1).1
        have hnN := (mem_Icc.mp hx1).2
        have hdn : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors hx2
        have hd1 : 1 ≤ x.2 := Nat.pos_of_mem_divisors hx2
        have hq1 : 1 ≤ x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd hn1 hdn) hd1
        exact mem_product.mpr ⟨mem_Icc.mpr ⟨hd1, (Nat.le_of_dvd hn1 hdn).trans hnN⟩,
          mem_Icc.mpr ⟨hq1, (Nat.div_le_self _ _).trans hnN⟩⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun p : ℕ × ℕ => g p.1 * g p.2) (fun _ _ _ => mul_nonneg (hg_nn _) (hg_nn _))
      rwa [Finset.sum_image hinj] at hle
    have hprod : (∑ p ∈ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N), g p.1 * g p.2) =
        (∑ k ∈ Finset.Icc 1 N, g k) ^ 2 := by
      rw [Finset.sum_product, ← Finset.sum_mul_sum, sq]
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 N, g k := Finset.sum_nonneg fun _ _ => hg_nn _
    have hsq := pow_le_pow_left₀ hsum_nn ih 2
    rw [← pow_mul, ← pow_succ] at hsq
    exact hstep1.trans (hstep2.trans (hprod ▸ hsq))


lemma sum_divisors_pow_le (r : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ) ^ r)) ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (2 ^ r) := by
  have h1 : (∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ) ^ r)) ≤
      (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ) ^ r) / (n : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have hnN : n ≤ N := (mem_Icc.mp hn).2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hnN_R : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
    rw [mul_div_assoc', le_div_iff₀ hn_pos]
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n.divisors.card) r]
  exact h1.trans (mul_le_mul_of_nonneg_left (sum_divisors_pow_div_le r hN) (Nat.cast_nonneg N))


theorem dvd_divisors_card_le {a b : ℕ} (ha : a ∣ b) (hb : 0 < b) :
    a.divisors.card ≤ b.divisors.card :=
  card_le_card fun _ hd => Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans ha,hb.ne'⟩

end SmoothPred

end


section
namespace SmoothPred

open scoped BigOperators Classical

private theorem sum_dvd_marked_weights_le {ι : Type*} (s : Finset ι) (W : ι → ℂ)
    (y : ι → ℕ) (r : ℕ) {g : ℕ} (hg : 0 < g) {L : ℝ} (hL : 0 ≤ L)
    (hmass : ∀ d : ℕ, 1 ≤ d →
      ∑ i ∈ s.filter (fun i => y i = d), ‖W i‖ ≤ L * (d.divisors.card : ℝ) ^ r) :
    ∑ i ∈ s.filter (fun i => y i ∣ g), ‖W i‖ ≤ L * (g.divisors.card : ℝ) ^ (r + 1) := by
  let S := s.filter (fun i => y i ∣ g)
  have hmaps : ∀ i ∈ S, y i ∈ g.divisors := by
    intro i hi
    exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hi).2, hg.ne'⟩
  have hsubset (d : ℕ) : S.filter (fun i => y i = d) ⊆ s.filter (fun i => y i = d) := by
    intro i hi
    obtain ⟨hiS, hiy⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiS).1, hiy⟩
  calc
    (∑ i ∈ S, ‖W i‖) = ∑ d ∈ g.divisors, ∑ i ∈ S.filter (fun i => y i = d), ‖W i‖ :=
      (Finset.sum_fiberwise_of_maps_to hmaps (fun i => ‖W i‖)).symm
    _ ≤ ∑ d ∈ g.divisors, L * (g.divisors.card : ℝ) ^ r := by
      refine Finset.sum_le_sum ?_
      intro d hd
      have hcard : (d.divisors.card : ℝ) ≤ (g.divisors.card : ℝ) :=
        Nat.cast_le.mpr (dvd_divisors_card_le (Nat.dvd_of_mem_divisors hd) hg)
      calc
        _ ≤ ∑ i ∈ s.filter (fun i => y i = d), ‖W i‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (hsubset d) (fun i _ _ => norm_nonneg (W i))
        _ ≤ L * (d.divisors.card : ℝ) ^ r := hmass d (Nat.pos_of_mem_divisors hd)
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard r) hL
    _ = L * (g.divisors.card : ℝ) ^ (r + 1) := by
      rw [Finset.sum_const, nsmul_eq_mul, pow_succ]
      ring


theorem sum_lcm_marked_weights_le {ι : Type*} (s : Finset ι) (W : ι → ℂ) (y : ι → ℕ)
    (f : ℕ → ℝ) (D r : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (hy : ∀ i ∈ s, 0 < y i ∧ y i ≤ D)
    (hmass : ∀ d : ℕ, 1 ≤ d →
      ∑ i ∈ s.filter (fun i => y i = d), ‖W i‖ ≤ L * (d.divisors.card : ℝ) ^ r)
    (hf : ∀ g, 0 ≤ f g) :
    ∑ i ∈ s, ∑ j ∈ s, ‖W i‖ * ‖W j‖ * f (Nat.lcm (y i) (y j)) ≤
      L ^ 2 * ∑ g ∈ Finset.Icc 1 (D ^ 2), (g.divisors.card : ℝ) ^ (2 * r + 2) * f g := by
  let T := s.product s
  let G := Finset.Icc 1 (D ^ 2)
  let idx (p : ι × ι) := Nat.lcm (y p.1) (y p.2)
  let w (p : ι × ι) := ‖W p.1‖ * ‖W p.2‖
  have hw : ∀ p : ι × ι, 0 ≤ w p := fun p => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hmaps : ∀ p ∈ T, idx p ∈ G := by
    intro p hp
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
    have hyi := hy p.1 hi
    have hyj := hy p.2 hj
    exact Finset.mem_Icc.mpr ⟨Nat.lcm_pos hyi.1 hyj.1, (Nat.lcm_le_mul hyi.1 hyj.1).trans
      (by simpa only [pow_two] using Nat.mul_le_mul hyi.2 hyj.2)⟩
  have hfiber (g : ℕ) (hg : g ∈ G) :
      ∑ p ∈ T.filter (fun p => idx p = g), w p * f (idx p) ≤
        L ^ 2 * (g.divisors.card : ℝ) ^ (2 * r + 2) * f g := by
    have hgpos : 0 < g := (Finset.mem_Icc.mp hg).1
    let S := s.filter (fun i => y i ∣ g)
    have hsubset : T.filter (fun p => idx p = g) ⊆ S.product S := by
      intro p hp
      obtain ⟨hpT, heq⟩ := Finset.mem_filter.mp hp
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hpT
      have hleft : y p.1 ∣ idx p := Nat.dvd_lcm_left _ _
      have hright : y p.2 ∣ idx p := Nat.dvd_lcm_right _ _
      rw [heq] at hleft hright
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hi, hleft⟩,
        Finset.mem_filter.mpr ⟨hj, hright⟩⟩
    have hsq : (∑ p ∈ S.product S, w p) = (∑ i ∈ S, ‖W i‖) ^ 2 := by
      calc
        _ = ∑ i ∈ S, ∑ j ∈ S, ‖W i‖ * ‖W j‖ := Finset.sum_product S S w
        _ = _ := by rw [← Finset.sum_mul_sum, pow_two]
    have hweight : (∑ p ∈ T.filter (fun p => idx p = g), w p) ≤
        L ^ 2 * (g.divisors.card : ℝ) ^ (2 * r + 2) := by
      calc
        _ ≤ ∑ p ∈ S.product S, w p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun p _ _ => hw p)
        _ = (∑ i ∈ S, ‖W i‖) ^ 2 := hsq
        _ ≤ (L * (g.divisors.card : ℝ) ^ (r + 1)) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => norm_nonneg (W i)))
            (sum_dvd_marked_weights_le s W y r hgpos hL hmass) 2
        _ = _ := by rw [mul_pow, ← pow_mul, show (r + 1) * 2 = 2 * r + 2 by omega]
    calc
      _ = (∑ p ∈ T.filter (fun p => idx p = g), w p) * f g := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
      _ ≤ _ := mul_le_mul_of_nonneg_right hweight (hf g)
  calc
    _ = ∑ p ∈ T, w p * f (idx p) :=
      (Finset.sum_product s s (fun p => w p * f (idx p))).symm
    _ = ∑ g ∈ G, ∑ p ∈ T.filter (fun p => idx p = g), w p * f (idx p) :=
      (Finset.sum_fiberwise_of_maps_to hmaps (fun p => w p * f (idx p))).symm
    _ ≤ ∑ g ∈ G, L ^ 2 * (g.divisors.card : ℝ) ^ (2 * r + 2) * f g :=
      Finset.sum_le_sum hfiber
    _ = _ := by simp only [G, Finset.mul_sum, mul_assoc]


theorem typeI_marked_kernel_grouped_bound {ι : Type*} (α : ℝ) (H D r : ℕ)
    (A : Finset ℕ) (s : Finset ι) (W : ι → ℂ) (y : ι → ℕ)
    (l u : ℕ → ℕ) (c : ℕ → ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hy : ∀ i ∈ s, 0 < y i ∧ y i ≤ D) (hu : ∀ a ∈ A, u a ≤ H)
    (hc : ∀ h ∈ Finset.Icc 1 H, ‖c h‖ ≤ 1)
    (hmass : ∀ d : ℕ, 1 ≤ d →
      ∑ i ∈ s.filter (fun i => y i = d), ‖W i‖ ≤ L * (d.divisors.card : ℝ) ^ r) :
    ‖∑ h ∈ Finset.Icc 1 H, c h *
        (∑ a ∈ A, ∑ i ∈ s, if h ∈ Finset.Ioc (l a) (u a) ∧ y i ∣ a * h + 1 then
          W i * addPhase (α * (a : ℝ) * (h : ℝ)) else 0)‖ ^ 2 ≤
      (H : ℝ) * L ^ 2 * ∑ a ∈ A, ∑ b ∈ A, ∑ g ∈ Finset.Icc 1 (D ^ 2),
        (g.divisors.card : ℝ) ^ (2 * r + 2) *
          truncatedCircleInv (1 + (H : ℝ) / (g : ℝ))
            (α * (Nat.dist a b : ℝ) * (g : ℝ)) := by
  let f (a b g : ℕ) : ℝ := truncatedCircleInv (1 + (H : ℝ) / (g : ℝ))
    (α * (Nat.dist a b : ℝ) * (g : ℝ))
  have hlocal (a b : ℕ) :
      ∑ i ∈ s, ∑ j ∈ s, ‖W i‖ * ‖W j‖ * f a b (Nat.lcm (y i) (y j)) ≤
        L ^ 2 * ∑ g ∈ Finset.Icc 1 (D ^ 2), (g.divisors.card : ℝ) ^ (2 * r + 2) * f a b g :=
    sum_lcm_marked_weights_le s W y (f a b) D r hL hy hmass
      (fun g => truncatedCircleInv_nonneg (by positivity : 0 ≤ 1 + (H : ℝ) / (g : ℝ)) _)
  have hsum :
      ∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ s, ∑ j ∈ s, ‖W i‖ * ‖W j‖ *
        f a b (Nat.lcm (y i) (y j)) ≤
      L ^ 2 * ∑ a ∈ A, ∑ b ∈ A, ∑ g ∈ Finset.Icc 1 (D ^ 2),
        (g.divisors.card : ℝ) ^ (2 * r + 2) * f a b g := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro a _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro b _
    exact hlocal a b
  have hbase := typeI_marked_kernel_bound α H A s W y l u c
    (fun i hi => (hy i hi).1) hu hc
  rw [mul_assoc (H : ℝ) (L ^ 2)]
  exact hbase.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg H))

end SmoothPred

end
