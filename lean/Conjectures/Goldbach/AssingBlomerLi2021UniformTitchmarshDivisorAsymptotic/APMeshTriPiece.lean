import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshTriDefs

/-! Removing the coprimality conditions on the three smooth variables.
Each coordinate costs at most one divisor count. -/

noncomputable section
open Finset Filter ArithmeticFunction
open scoped Classical
namespace TDAP.Mesh

private lemma piece_indicator {D : ℕ} (hD : 1 ≤ D) (n : ℕ) :
    (∑ t ∈ D.divisors.filter (fun t => t ∣ n), (moebius t : ℝ)) =
      if n.Coprime D then 1 else 0 := by
  have eq : D.divisors.filter (fun t => t ∣ n) = (n.gcd D).divisors := by
    ext t
    have hD0 : D ≠ 0 := Nat.ne_of_gt hD
    have hg : n.gcd D ≠ 0 := (Nat.gcd_pos_of_pos_right n hD).ne'
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    tauto
  rw [eq, ← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  simp [Nat.coprime_iff_gcd_eq_one]

private lemma piece_multiples {t : ℕ} (ht : 0 < t) (l u : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ (Ioc l u).filter (fun n => t ∣ n), f n =
      ∑ i ∈ Ioc (l/t) (u/t), f (t*i) := by
  symm
  apply sum_bij (fun i _ => t*i)
  · intro i hi
    rw [mem_Ioc, Nat.div_lt_iff_lt_mul ht, Nat.le_div_iff_mul_le ht, Nat.mul_comm i t] at hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr hi, dvd_mul_right t i⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left ht he
  · intro n hn
    obtain ⟨hn, ⟨i, rfl⟩⟩ := mem_filter.mp hn
    refine ⟨i, ?_, rfl⟩
    rw [mem_Ioc, Nat.div_lt_iff_lt_mul ht, Nat.le_div_iff_mul_le ht, Nat.mul_comm i t]
    exact mem_Ioc.mp hn
  · intro _ _
    rfl

private lemma piece_bound {D l u : ℕ} (hD : 1 ≤ D) {f : ℕ → ℝ} {C : ℝ}
    (h : ∀ t ∈ D.divisors, |∑ i ∈ Ioc (l/t) (u/t), f (t*i)| ≤ C) :
    |∑ n ∈ piece D l u, f n| ≤ (D.divisors.card : ℝ) * C := by
  have he : (∑ n ∈ piece D l u, f n) =
      ∑ t ∈ D.divisors, (moebius t:ℝ) * ∑ i ∈ Ioc (l/t) (u/t), f (t*i) := by
    calc
      _ = ∑ n ∈ Ioc l u, ∑ t ∈ D.divisors, if t ∣ n then (moebius t:ℝ) * f n else 0 := by
        rw [piece, sum_filter]
        refine sum_congr rfl fun n _ => ?_
        rw [← sum_filter, ← sum_mul, piece_indicator hD, ite_mul, one_mul, zero_mul]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun t ht => ?_
        rw [← sum_filter, ← mul_sum, piece_multiples (Nat.pos_of_mem_divisors ht)]
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (b := ∑ _ ∈ D.divisors, C) (sum_le_sum fun t ht => ?_) (by simp)
  have hm : |(moebius t : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=t))
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (h t ht)

private lemma triple_bound {D l₁ u₁ l₂ u₂ l₃ u₃ : ℕ} (hD : 1 ≤ D)
    {f : ℕ → ℕ → ℕ → ℝ} {C : ℝ}
    (h : ∀ t₁ ∈ D.divisors, ∀ t₂ ∈ D.divisors, ∀ t₃ ∈ D.divisors,
      |∑ i ∈ Ioc (l₁/t₁) (u₁/t₁), ∑ j ∈ Ioc (l₂/t₂) (u₂/t₂),
        ∑ k ∈ Ioc (l₃/t₃) (u₃/t₃), f (t₁*i) (t₂*j) (t₃*k)| ≤ C) :
    |∑ i ∈ piece D l₁ u₁, ∑ j ∈ piece D l₂ u₂, ∑ k ∈ piece D l₃ u₃, f i j k| ≤
      (D.divisors.card:ℝ) ^ 3 * C := by
  rw [pow_succ', sq, mul_assoc, mul_assoc]
  apply piece_bound hD
  intro t₁ ht₁
  rw [sum_comm]
  apply piece_bound hD
  intro t₂ ht₂
  simp_rw [sum_comm (s := Ioc (l₁/t₁) (u₁/t₁)) (t := piece D l₃ u₃)]
  rw [sum_comm]
  apply piece_bound hD
  intro t₃ ht₃
  rw [sum_comm]
  simp_rw [sum_comm (s := Ioc (l₃/t₃) (u₃/t₃)) (t := Ioc (l₁/t₁) (u₁/t₁))]
  rw [sum_comm]
  exact h t₁ ht₁ t₂ ht₂ t₃ ht₃

theorem tri_piece (ht : TriLog) : TriPiece := by
  filter_upwards [ht, tau_small] with x hl hτ
  intro F v a hr D hD hDx l₁ u₁ l₂ u₂ l₃ u₃ hprod b₁ b₂ b₃
  have hL := one_le_L (show 1 ≤ x from (show 1 ≤ 2 by decide).trans hr.hx)
  have hL0 : 0 < L x := zero_lt_one.trans_le hL
  have h0 : 0 ≤ (x:ℝ) / F / v / L x ^ 12000 := by positivity
  rcases u₁.eq_zero_or_pos with h₁ | h₁
  · simpa [h₁, piece] using h0
  rcases u₂.eq_zero_or_pos with h₂ | h₂
  · simpa [h₂, piece] using h0
  rcases u₃.eq_zero_or_pos with h₃ | h₃
  · simpa [h₃, piece] using h0
  have hp : 0 < F := hr.hf
  have hu : F * u₁ * u₂ ≤ x := (Nat.le_mul_of_pos_right _ h₃).trans hprod
  have hu₁ : u₁ ≤ x :=
    (Nat.le_mul_of_pos_left _ hp).trans ((Nat.le_mul_of_pos_right _ h₂).trans hu)
  have hu₂ : u₂ ≤ x := (Nat.le_mul_of_pos_left _ (Nat.mul_pos hp h₁)).trans hu
  have hu₃ : u₃ ≤ x :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos hp h₁) h₂)).trans hprod
  calc
    _ ≤ (D.divisors.card:ℝ) ^ 3 * ((x:ℝ) / F / v / L x ^ 15000) := by
      apply triple_bound hD
      intro t₁ _ t₂ _ t₃ _
      have hsize : F * (u₁/t₁) * (u₂/t₂) * (u₃/t₃) ≤ x := by
        apply le_trans _ hprod
        gcongr <;> exact Nat.div_le_self _ _
      have e (i j k : ℕ) :
          F * (t₁*i) * (t₂*j) * (t₃*k) = F * t₁ * t₂ * t₃ * i * j * k := by ac_rfl
      simp_rw [e]
      exact hl hr _ _ _ _ _ _ _ hsize _ _ _
        ((Nat.mul_div_le _ _).trans hu₁) ((Nat.mul_div_le _ _).trans hu₂)
        ((Nat.mul_div_le _ _).trans hu₃) b₁ b₂ b₃
    _ ≤ L x ^ 3000 * ((x:ℝ) / F / v / L x ^ 15000) :=
      mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (Nat.cast_nonneg _) (hτ D hDx) 3).trans
          (pow_le_pow_right₀ hL (by decide))) (by positivity)
    _ = _ := by
      rw [show (15000:ℕ) = 3000 + 12000 by decide, pow_add, ← div_div, ← mul_div_assoc,
        mul_div_cancel₀ _ (pow_ne_zero _ hL0.ne')]

end TDAP.Mesh
end
