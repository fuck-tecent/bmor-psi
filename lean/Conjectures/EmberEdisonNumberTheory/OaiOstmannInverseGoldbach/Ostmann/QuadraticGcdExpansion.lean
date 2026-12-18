import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OriginalDensityCorrelation
import Mathlib.Algebra.Order.Floor.Ring
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SignedQuadraticSieve
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticKernelCollision

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticCorrelationNormalization.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

theorem quadratic_normalization_product (R d e s v : ℝ)
    (hR : 0 < R) (hd : 0 < d) (he : 0 < e) (hs : 0 < s) (hv : 0 < v) :
    Real.sqrt (R * d / (s * v)) * Real.sqrt (R * e / (s * v)) * s =
      R * Real.sqrt (d * e) / v := by
  have hx : 0 ≤ R / (s * v) := by positivity
  calc
    _ = Real.sqrt ((R * d / (s * v)) * (R * e / (s * v))) * s := by
      rw [Real.sqrt_mul (show 0 ≤ R * d / (s * v) by positivity)]
    _ = Real.sqrt ((R / (s * v)) ^ 2 * (d * e)) * s := by
      congr 2
      ring
    _ = (R / (s * v)) * Real.sqrt (d * e) * s := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx]
    _ = _ := by field_simp

theorem quadratic_normalization_cancel (R d e s v : ℝ)
    (hR : 0 < R) (hd : 0 < d) (he : 0 < e) (hs : 0 < s) (hv : 0 < v)
    (A B : ℂ) :
    (((Real.sqrt (R * d / (s * v)) : ℝ) : ℂ)⁻¹ * A) *
      conj (((Real.sqrt (R * e / (s * v)) : ℝ) : ℂ)⁻¹ * B) / (s : ℂ) =
        ((v / (R * Real.sqrt (d * e)) : ℝ) : ℂ) * (A * conj B) := by
  have hp := quadratic_normalization_product R d e s v hR hd he hs hv
  have hde : 0 < Real.sqrt (d * e) := Real.sqrt_pos.mpr (mul_pos hd he)
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hvC : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hdeC : (Real.sqrt (d * e) : ℂ) ≠ 0 := by exact_mod_cast hde.ne'
  have hprod : (Real.sqrt (R * d / (s * v)) : ℂ) *
      (Real.sqrt (R * e / (s * v)) : ℂ) * (s : ℂ) =
        (R : ℂ) * (Real.sqrt (d * e) : ℂ) / (v : ℂ) := by exact_mod_cast hp
  simp only [map_mul, map_inv₀, Complex.conj_ofReal]
  calc
    _ = ((Real.sqrt (R * d / (s * v)) : ℂ) *
        (Real.sqrt (R * e / (s * v)) : ℂ) * (s : ℂ))⁻¹ * (A * conj B) := by
      simp only [mul_inv_rev, div_eq_mul_inv]
      ring
    _ = _ := by
      rw [hprod]
      push_cast
      field_simp


theorem quadratic_normalized_correlation_bound {ι : Type*}
    (S : Finset ι) (σ : ι → ℝ) (A B : ι → ℂ) (R d e v C : ℝ)
    (hR : 0 < R) (hd : 0 < d) (he : 0 < e) (hv : 0 < v)
    (hσ : ∀ s ∈ S, 0 < σ s)
    (hcor : ‖∑ s ∈ S, A s * conj (B s)‖ ≤ C) :
    ‖∑ s ∈ S,
      (((Real.sqrt (R * d / (σ s * v)) : ℝ) : ℂ)⁻¹ * A s) *
        conj (((Real.sqrt (R * e / (σ s * v)) : ℝ) : ℂ)⁻¹ * B s) / (σ s : ℂ)‖ ≤
      v / (R * Real.sqrt (d * e)) * C := by
  have hn : 0 ≤ v / (R * Real.sqrt (d * e)) := by positivity
  have heq : (∑ s ∈ S,
      (((Real.sqrt (R * d / (σ s * v)) : ℝ) : ℂ)⁻¹ * A s) *
        conj (((Real.sqrt (R * e / (σ s * v)) : ℝ) : ℂ)⁻¹ * B s) / (σ s : ℂ)) =
      ((v / (R * Real.sqrt (d * e)) : ℝ) : ℂ) * ∑ s ∈ S, A s * conj (B s) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    exact quadratic_normalization_cancel R d e (σ s) v hR hd he (hσ s hs) hv (A s) (B s)
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left hcor hn

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticCorrelationExpansion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

theorem finite_correlation_expansion {ι κ υ : Type*}
    (S : Finset ι) (W : Finset κ) (V : Finset υ) (F : κ → ι → ℂ) (G : υ → ι → ℂ) :
    (∑ s ∈ S, (∑ w ∈ W, F w s) * conj (∑ v ∈ V, G v s)) =
      ∑ w ∈ W, ∑ v ∈ V, ∑ s ∈ S, F w s * conj (G v s) := by
  simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  rw [Finset.sum_comm]

theorem finite_correlation_pair_bound {ι κ υ : Type*}
    (S : Finset ι) (W : Finset κ) (V : Finset υ) (F : κ → ι → ℂ) (G : υ → ι → ℂ)
    (B : ℝ) (hB : ∀ w ∈ W, ∀ v ∈ V, ‖∑ s ∈ S, F w s * conj (G v s)‖ ≤ B) :
    ‖∑ s ∈ S, (∑ w ∈ W, F w s) * conj (∑ v ∈ V, G v s)‖ ≤
      (W.card : ℝ) * V.card * B := by
  rw [finite_correlation_expansion]
  calc
    _ ≤ ∑ w ∈ W, ‖∑ v ∈ V, ∑ s ∈ S, F w s * conj (G v s)‖ := norm_sum_le _ _
    _ ≤ ∑ w ∈ W, ∑ v ∈ V, B := by
      apply Finset.sum_le_sum
      intro w hw
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun v hv => hB w hw v hv))
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring


theorem normalized_quadratic_pair_bound {ι κ υ : Type*}
    (S : Finset ι) (W : Finset κ) (V : Finset υ) (σ : ι → ℝ)
    (F : κ → ι → ℂ) (G : υ → ι → ℂ) (R d e v B : ℝ)
    (hR : 0 < R) (hd : 0 < d) (he : 0 < e) (hv : 0 < v)
    (hσ : ∀ s ∈ S, 0 < σ s)
    (hB : ∀ w ∈ W, ∀ v ∈ V, ‖∑ s ∈ S, F w s * conj (G v s)‖ ≤ B) :
    ‖∑ s ∈ S,
      (((Real.sqrt (R * d / (σ s * v)) : ℝ) : ℂ)⁻¹ * ∑ w ∈ W, F w s) *
        conj (((Real.sqrt (R * e / (σ s * v)) : ℝ) : ℂ)⁻¹ * ∑ v ∈ V, G v s) / (σ s : ℂ)‖ ≤
      v / (R * Real.sqrt (d * e)) * ((W.card : ℝ) * V.card * B) := by
  exact quadratic_normalized_correlation_bound S σ _ _ R d e v _ hR hd he hv hσ
    (finite_correlation_pair_bound S W V F G B hB)

theorem quadratic_pair_count_cancellation (R d e v N C A H : ℝ)
    (hR : 0 < R) (hd : 0 < d) (he : 0 < e) (hv : 0 < v) (hN : 0 < N)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (J J' : ℕ)
    (hJ : (J : ℝ) * J' ≤ H * R * Real.sqrt (d * e) / (N * v)) :
    v / (R * Real.sqrt (d * e)) * ((J : ℝ) * J' * (C * A * N)) ≤ H * C * A := by
  have hs : 0 < Real.sqrt (d * e) := Real.sqrt_pos.mpr (mul_pos hd he)
  calc
    _ ≤ v / (R * Real.sqrt (d * e)) *
        ((H * R * Real.sqrt (d * e) / (N * v)) * (C * A * N)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right hJ (by positivity)
    _ = _ := by field_simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSupportCount.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem quadratic_support_count_le (W : Finset ℕ) (Q : ℝ)
    (hW : ∀ w ∈ W, 0 < w ∧ (w : ℝ) ^ 2 ≤ Q) : (W.card : ℝ) ≤ Real.sqrt Q := by
  have hsub : W ⊆ Finset.Ioc 0 ⌊Real.sqrt Q⌋₊ := by
    intro w hw
    obtain ⟨hw0, hwQ⟩ := hW w hw
    exact Finset.mem_Ioc.mpr ⟨hw0, Nat.le_floor (Real.le_sqrt_of_sq_le hwQ)⟩
  have hc : W.card ≤ ⌊Real.sqrt Q⌋₊ := by
    simpa using Finset.card_le_card hsub
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.sqrt_nonneg Q))

theorem quadratic_support_pair_count (W V : Finset ℕ) (R d e v N C : ℝ)
    (hR : 0 < R) (hd : 0 < d) (hv : 0 < v) (hN : 0 < N) (hC : 0 ≤ C)
    (hW : ∀ w ∈ W, 0 < w ∧ (w : ℝ) ^ 2 ≤ C * R * d / (N * v))
    (hV : ∀ w ∈ V, 0 < w ∧ (w : ℝ) ^ 2 ≤ C * R * e / (N * v)) :
    (W.card : ℝ) * V.card ≤ C * R * Real.sqrt (d * e) / (N * v) := by
  have hK : 0 ≤ C * R / (N * v) := by positivity
  calc
    _ ≤ Real.sqrt (C * R * d / (N * v)) * Real.sqrt (C * R * e / (N * v)) :=
      mul_le_mul (quadratic_support_count_le W _ hW) (quadratic_support_count_le V _ hV)
        (by positivity) (Real.sqrt_nonneg _)
    _ = Real.sqrt (((C * R / (N * v)) ^ 2) * (d * e)) := by
      rw [← Real.sqrt_mul (show 0 ≤ C * R * d / (N * v) by positivity)]
      congr 1
      ring
    _ = _ := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK]
      ring

theorem quadratic_support_scale (R d v N C : ℝ) (w : ℕ)
    (hR : 0 < R) (hd : 0 < d) (hv : 0 < v) (hN : 0 < N)
    (hw : 0 < w) (hW : (w : ℝ) ^ 2 ≤ C * R * d / (N * v)) :
    0 < R * d / (v * (w : ℝ) ^ 2) ∧ N ≤ C * (R * d / (v * (w : ℝ) ^ 2)) := by
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  constructor
  · positivity
  · have hh := (le_div_iff₀ (mul_pos hN hv)).mp hW
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (show 0 < v * (w : ℝ) ^ 2 by positivity)).mpr
    nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticPairKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

def quadraticPairKernel (n₁ n₂ : ℕ) : ℕ :=
  (n₁ / n₁.gcd n₂) * (n₂ / n₁.gcd n₂)

 theorem quadraticPairKernel_factor (n₁ n₂ : ℕ) :
    n₁.gcd n₂ ^ 2 * quadraticPairKernel n₁ n₂ = n₁ * n₂ := by
  unfold quadraticPairKernel
  calc
    _ = (n₁.gcd n₂ * (n₁ / n₁.gcd n₂)) *
        (n₁.gcd n₂ * (n₂ / n₁.gcd n₂)) := by ring
    _ = _ := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left n₁ n₂),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right n₁ n₂)]

 theorem quadraticPairKernel_squarefree {n₁ n₂ : ℕ}
    (h₁ : Squarefree n₁) (h₂ : Squarefree n₂) :
    Squarefree (quadraticPairKernel n₁ n₂) := by
  apply (Nat.squarefree_mul (Nat.coprime_div_gcd_div_gcd
    (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero h₁.ne_zero)))).mpr
  exact ⟨h₁.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n₁ n₂)),
    h₂.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right n₁ n₂))⟩

 theorem quadraticPairKernel_odd {n₁ n₂ : ℕ} (h₁ : Odd n₁) (h₂ : Odd n₂) :
    Odd (quadraticPairKernel n₁ n₂) :=
  (h₁.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n₁ n₂))).mul
    (h₂.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right n₁ n₂)))

 theorem quadraticPairKernel_coprime_gcd {n₁ n₂ : ℕ}
    (h₁ : Squarefree n₁) (h₂ : Squarefree n₂) :
    (n₁.gcd n₂).Coprime (quadraticPairKernel n₁ n₂) := by
  apply Nat.Coprime.mul_right
  · exact ((Nat.coprime_div_gcd_of_squarefree h₁).of_dvd_right
      (Nat.gcd_dvd_right n₁ n₂)).symm
  · rw [Nat.gcd_comm n₁ n₂]
    exact ((Nat.coprime_div_gcd_of_squarefree h₂).of_dvd_right
      (Nat.gcd_dvd_right n₂ n₁)).symm

 theorem quadraticPairKernel_eq_one_iff {n₁ n₂ : ℕ}
    (h₁ : Squarefree n₁) (_h₂ : Squarefree n₂) :
    quadraticPairKernel n₁ n₂ = 1 ↔ n₁ = n₂ := by
  constructor
  · intro h
    change (n₁ / n₁.gcd n₂) * (n₂ / n₁.gcd n₂) = 1 at h
    have ha : n₁ / n₁.gcd n₂ = 1 := Nat.eq_one_of_dvd_one
      ⟨n₂ / n₁.gcd n₂, h.symm⟩
    have hb : n₂ / n₁.gcd n₂ = 1 := Nat.eq_one_of_dvd_one
      ⟨n₁ / n₁.gcd n₂, by simpa only [mul_comm] using h.symm⟩
    have ha' := Nat.mul_div_cancel' (Nat.gcd_dvd_left n₁ n₂)
    have hb' := Nat.mul_div_cancel' (Nat.gcd_dvd_right n₁ n₂)
    rw [ha, mul_one] at ha'
    rw [hb, mul_one] at hb'
    exact ha'.symm.trans hb'
  · rintro rfl
    simp [quadraticPairKernel, Nat.div_self (Nat.pos_of_ne_zero h₁.ne_zero)]

 theorem jacobi_pair_kernel {n₁ n₂ : ℕ} (h₁ : Squarefree n₁)
    (h₂ : Squarefree n₂) (m : ℤ) :
    jacobiSym m n₁ * jacobiSym m n₂ =
      if m.gcd (n₁.gcd n₂) = 1 then jacobiSym m (quadraticPairKernel n₁ n₂) else 0 := by
  let : NeZero n₁ := ⟨h₁.ne_zero⟩
  let : NeZero n₂ := ⟨h₂.ne_zero⟩
  have hd : n₁.gcd n₂ ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero h₁.ne_zero)).ne'
  have hq : quadraticPairKernel n₁ n₂ ≠ 0 := (quadraticPairKernel_squarefree h₁ h₂).ne_zero
  rw [← jacobiSym.mul_right, ← quadraticPairKernel_factor,
    jacobiSym.mul_right' m (pow_ne_zero _ hd) hq, jacobiSym.pow_right]
  split_ifs with hm
  · rw [jacobiSym.sq_one hm, one_mul]
  · rw [(jacobiSym.eq_zero_iff).mpr ⟨hd, hm⟩, zero_pow (by decide), zero_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticGcdExpansion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

def quadraticGcdPairs (N d : ℕ) : Finset (ℕ × ℕ) :=
  ((oddSquarefreeRange N).product (oddSquarefreeRange N)).filter
    fun z => z.1.gcd z.2 = d

noncomputable def quadraticGcdKernelSum (N d : ℕ) (b : ℕ → ℂ) (m : ℤ) : ℂ :=
  ∑ z ∈ quadraticGcdPairs N d,
    b z.1 * conj (b z.2) * (jacobiSym m (quadraticPairKernel z.1 z.2) : ℂ)

 theorem quadraticTranspose_norm_sq_expand (N : ℕ) (b : ℕ → ℂ) (m : ℤ) :
    (‖quadraticTransposeSum N b m‖ ^ 2 : ℂ) =
      ∑ z ∈ (oddSquarefreeRange N).product (oddSquarefreeRange N),
        b z.1 * conj (b z.2) * (jacobiSym m z.1 : ℂ) * (jacobiSym m z.2 : ℂ) := by
  rw [← Complex.mul_conj']
  simp only [quadraticTransposeSum, map_sum, map_mul, map_intCast,
    Finset.sum_mul, Finset.mul_sum]
  symm
  calc
    _ = ∑ n₁ ∈ oddSquarefreeRange N, ∑ n₂ ∈ oddSquarefreeRange N,
        b n₁ * conj (b n₂) * (jacobiSym m n₁ : ℂ) * (jacobiSym m n₂ : ℂ) :=
      Finset.sum_product (oddSquarefreeRange N) (oddSquarefreeRange N) _
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n₁ _
      apply Finset.sum_congr rfl
      intro n₂ _
      ring

 theorem quadraticTranspose_norm_sq_gcd (N : ℕ) (b : ℕ → ℂ) (m : ℤ) :
    (‖quadraticTransposeSum N b m‖ ^ 2 : ℂ) =
      ∑ d ∈ Finset.Icc 1 N, (if m.gcd d = 1 then (1 : ℂ) else 0) *
        quadraticGcdKernelSum N d b m := by
  rw [quadraticTranspose_norm_sq_expand]
  have hmaps (z : ℕ × ℕ)
      (hz : z ∈ (oddSquarefreeRange N).product (oddSquarefreeRange N)) :
      z.1.gcd z.2 ∈ Finset.Icc 1 N := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hz
    obtain ⟨hr₁, _, _⟩ := Finset.mem_filter.mp h₁
    exact Finset.mem_Icc.mpr
      ⟨Nat.gcd_pos_of_pos_left _ (Finset.mem_Icc.mp hr₁).1,
        (Nat.gcd_le_left _ (Finset.mem_Icc.mp hr₁).1).trans (Finset.mem_Icc.mp hr₁).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro d _
  rw [quadraticGcdKernelSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
  obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp hz
  have hs := jacobi_pair_kernel (Finset.mem_filter.mp hz₁).2.2
    (Finset.mem_filter.mp hz₂).2.2 m
  rw [he] at hs
  calc
    _ = b z.1 * conj (b z.2) *
        ((jacobiSym m z.1 * jacobiSym m z.2 : ℤ) : ℂ) := by push_cast; ring
    _ = _ := by rw [hs]; split_ifs <;> simp [mul_assoc]

end Ostmann

end OAI

end
