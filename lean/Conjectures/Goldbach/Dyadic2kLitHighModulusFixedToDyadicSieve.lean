import Mathlib

namespace Conjectures.Goldbach.Dyadic2kLitHighModulusFixedToDyadicSieveAux

private def heckePol (c z : ℂ) (j : ℕ) : ℂ :=
  Nat.twoStepInduction (motive := fun _ => ℂ) 1 z (fun _ prev curr => z * curr - c * prev) j

private lemma heckePol_zero (c z : ℂ) : heckePol c z 0 = 1 := rfl

private lemma heckePol_one (c z : ℂ) : heckePol c z 1 = z := rfl

private lemma heckePol_add_two (c z : ℂ) (j : ℕ) :
    heckePol c z (j + 2) = z * heckePol c z (j + 1) - c * heckePol c z j := rfl

private lemma hecke_step_zero {ι : Type} (F : ℕ → ι → ℂ) (t : ι → ℂ) (c : ℂ)
    (hrec : ∀ f n, F (2 * n) f = t f * F n f - c * (if 2 ∣ n then F (n / 2) f else 0))
    (f : ι) (n : ℕ) (hodd : ¬ 2 ∣ n) :
    t f * F (2 ^ 0 * n) f = F (2 ^ 1 * n) f := by
  have h := hrec f n
  simp [hodd] at h ⊢
  exact h.symm

private lemma hecke_step_succ {ι : Type} (F : ℕ → ι → ℂ) (t : ι → ℂ) (c : ℂ)
    (hrec : ∀ f n, F (2 * n) f = t f * F n f - c * (if 2 ∣ n then F (n / 2) f else 0))
    (f : ι) (n k : ℕ) :
    t f * F (2 ^ (k + 1) * n) f = F (2 ^ (k + 2) * n) f + c * F (2 ^ k * n) f := by
  have hdvd : 2 ∣ 2 ^ (k + 1) * n := by
    refine ⟨2 ^ k * n, ?_⟩
    ring
  have hdiv : (2 ^ (k + 1) * n) / 2 = 2 ^ k * n := by
    have hmul : 2 ^ (k + 1) * n = 2 * (2 ^ k * n) := by ring
    rw [hmul]
    exact Nat.mul_div_right (2 ^ k * n) (by decide)
  have hmul2 : 2 * (2 ^ (k + 1) * n) = 2 ^ (k + 2) * n := by ring
  have h := hrec f (2 ^ (k + 1) * n)
  simp only [hdvd, ↓reduceIte, hdiv, hmul2] at h
  linear_combination -h

private lemma heckePol_mul_eq_sum {ι : Type} (F : ℕ → ι → ℂ) (t : ι → ℂ) (c : ℂ)
    (hrec : ∀ f n, F (2 * n) f = t f * F n f - c * (if 2 ∣ n then F (n / 2) f else 0))
    (f : ι) (n : ℕ) (hodd : ¬ 2 ∣ n) (v : ℕ) :
    ∀ j : ℕ,
      heckePol c (t f) j * F (2 ^ v * n) f =
        ∑ i ∈ Finset.range (min j v + 1), c ^ i * F (2 ^ (j + v - 2 * i) * n) f := by
  intro j
  induction j using Nat.twoStepInduction with
  | zero =>
    simp [heckePol_zero]
  | one =>
    rw [heckePol_one]
    cases v with
    | zero =>
      simpa using hecke_step_zero F t c hrec f n hodd
    | succ v =>
      have hmin : min 1 (v + 1) = 1 := by omega
      rw [hmin]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul,
        pow_one, mul_zero, Nat.sub_zero, mul_one]
      have h1 : 1 + (v + 1) = v + 2 := by omega
      rw [h1, Nat.add_sub_cancel]
      exact hecke_step_succ F t c hrec f n v
  | more j ih0 ih1 =>
    rw [heckePol_add_two, sub_mul, mul_assoc, mul_assoc, ih1, ih0, Finset.mul_sum, Finset.mul_sum]
    have hsplit :
        ∀ i ∈ Finset.range (min (j + 1) v + 1),
          t f * (c ^ i * F (2 ^ (j + 1 + v - 2 * i) * n) f) =
            c ^ i * F (2 ^ (j + 2 + v - 2 * i) * n) f +
              if i < min (j + 1) v ∨ j + 1 ≠ v then
                c ^ (i + 1) * F (2 ^ (j + v - 2 * i) * n) f
              else 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      by_cases hzero : j + 1 + v - 2 * i = 0
      · have hcond : ¬ (i < min (j + 1) v ∨ j + 1 ≠ v) := by omega
        simp only [hcond, ↓reduceIte, add_zero]
        have hstep : t f * F (2 ^ 0 * n) f = F (2 ^ 1 * n) f :=
          hecke_step_zero F t c hrec f n hodd
        have h2 : j + 2 + v - 2 * i = 1 := by omega
        rw [hzero, h2]
        calc
          t f * (c ^ i * F (2 ^ 0 * n) f) = c ^ i * (t f * F (2 ^ 0 * n) f) := by ring
          _ = c ^ i * F (2 ^ 1 * n) f := by rw [hstep]
      · have hpos : 0 < j + 1 + v - 2 * i := Nat.pos_of_ne_zero hzero
        have hcond : i < min (j + 1) v ∨ j + 1 ≠ v := by omega
        simp only [hcond, ↓reduceIte]
        set k := j + 1 + v - 2 * i - 1
        have hk1 : j + 1 + v - 2 * i = k + 1 := by omega
        have hk2 : j + 2 + v - 2 * i = k + 2 := by omega
        have hk0 : j + v - 2 * i = k := by omega
        rw [hk1, hk2, hk0]
        have hstep := hecke_step_succ F t c hrec f n k
        calc
          t f * (c ^ i * F (2 ^ (k + 1) * n) f) = c ^ i * (t f * F (2 ^ (k + 1) * n) f) := by ring
          _ = c ^ i * (F (2 ^ (k + 2) * n) f + c * F (2 ^ k * n) f) := by rw [hstep]
          _ = c ^ i * F (2 ^ (k + 2) * n) f + c ^ (i + 1) * F (2 ^ k * n) f := by
            rw [pow_succ]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hsub :
        (∑ i ∈ Finset.range (min j v + 1), c * (c ^ i * F (2 ^ (j + v - 2 * i) * n) f)) =
          ∑ i ∈ Finset.range (min j v + 1), c ^ (i + 1) * F (2 ^ (j + v - 2 * i) * n) f := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [pow_succ]
      ring
    rw [hsub]
    by_cases hlt : j + 1 < v
    · have hm0 : min j v = j := by omega
      have hm1 : min (j + 1) v = j + 1 := by omega
      have hm2 : min (j + 2) v = j + 2 := by omega
      rw [hm0, hm1, hm2]
      have hcond : ∀ i ∈ Finset.range (j + 1 + 1), i < j + 1 ∨ j + 1 ≠ v := by
        intro i _; right; omega
      have hsec :
          (∑ i ∈ Finset.range (j + 1 + 1),
            if i < j + 1 ∨ j + 1 ≠ v then c ^ (i + 1) * F (2 ^ (j + v - 2 * i) * n) f else 0) =
            ∑ i ∈ Finset.range (j + 1 + 1), c ^ (i + 1) * F (2 ^ (j + v - 2 * i) * n) f := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        simp only [hcond i hi, ↓reduceIte]
      rw [hsec, Finset.sum_range_succ (fun i => c ^ (i + 1) * F (2 ^ (j + v - 2 * i) * n) f) (j + 1)]
      rw [Finset.sum_range_succ (fun i => c ^ i * F (2 ^ (j + 2 + v - 2 * i) * n) f) (j + 2)]
      have hexp : j + v - 2 * (j + 1) = j + 2 + v - 2 * (j + 2) := by omega
      rw [hexp]
      ring
    · by_cases heq : j + 1 = v
      · have hm0 : min j v = j := by omega
        have hm1 : min (j + 1) v = j + 1 := by omega
        have hm2 : min (j + 2) v = j + 1 := by omega
        rw [hm0, hm1, hm2]
        rw [Finset.sum_range_succ (fun i =>
          if i < j + 1 ∨ j + 1 ≠ v then c ^ (i + 1) * F (2 ^ (j + v - 2 * i) * n) f else 0) (j + 1)]
        have hlast : ¬ (j + 1 < j + 1 ∨ j + 1 ≠ v) := by omega
        simp only [hlast, ↓reduceIte, add_zero]
        have hinit :
            (∑ i ∈ Finset.range (j + 1),
              if i < j + 1 ∨ j + 1 ≠ v then c ^ (i + 1) * F (2 ^ (j + v - 2 * i) * n) f else 0) =
              ∑ i ∈ Finset.range (j + 1), c ^ (i + 1) * F (2 ^ (j + v - 2 * i) * n) f := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [Finset.mem_range] at hi
          simp only [Or.inl hi, ↓reduceIte]
        rw [hinit]
        ring
      · have hm0 : min j v = v := by omega
        have hm1 : min (j + 1) v = v := by omega
        have hm2 : min (j + 2) v = v := by omega
        rw [hm0, hm1, hm2]
        have hinit :
            (∑ i ∈ Finset.range (v + 1),
              if i < v ∨ j + 1 ≠ v then c ^ (i + 1) * F (2 ^ (j + v - 2 * i) * n) f else 0) =
              ∑ i ∈ Finset.range (v + 1), c ^ (i + 1) * F (2 ^ (j + v - 2 * i) * n) f := by
          refine Finset.sum_congr rfl ?_
          intro i _
          simp only [Or.inr heq, ↓reduceIte]
        rw [hinit]
        ring

end Conjectures.Goldbach.Dyadic2kLitHighModulusFixedToDyadicSieveAux

open Conjectures.Goldbach.Dyadic2kLitHighModulusFixedToDyadicSieveAux in
theorem Conjectures.Goldbach.Dyadic2kLitHighModulusFixedToDyadicSieve : (∀ (ι E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E], ∀ (L : (ι → ℂ) →ₗ[ℂ] E) (F : ℕ → ι → ℂ) (t : ι → ℂ) (c : ℂ), ‖c‖ = 1 → (∀ f n, F (2*n) f = t f * F n f - c * (if 2 ∣ n then F (n/2) f else 0)) → ∀ (S : Finset ℕ) (j v K : ℕ) (b : ℕ → ℂ), (∀ n ∈ S, ¬ 2 ∣ n) → (∀ n ∈ S, 1 ≤ n ∧ 2^(j+v)*n ≤ K) → ∀ B : ℝ, (∀ U ⊆ Finset.Icc 1 K, ∀ a : ℕ → ℂ, ‖L (U.sum (fun n => a n • F n))‖ ≤ B * Real.sqrt (U.sum (fun n => ‖a n‖^2))) → let pol := fun z : ℂ => Nat.twoStepInduction (motive := fun _ => ℂ) 1 z (fun _ prev curr => z*curr-c*prev) j; ‖L (fun f => pol (t f) * S.sum (fun n => b n * F (2^v*n) f))‖ ≤ ((min j v + 1 : ℕ):ℝ) * (B * Real.sqrt (S.sum (fun n => ‖b n‖^2)))) := by
  intro ι E _ _ L F t c hc hrec S j v K b hodd hbound B hsieve
  dsimp only
  have hfun :
      (fun f =>
          Nat.twoStepInduction (motive := fun _ => ℂ) 1 (t f)
              (fun _ prev curr => t f * curr - c * prev) j *
            S.sum (fun n => b n * F (2 ^ v * n) f)) =
        ∑ i ∈ Finset.range (min j v + 1),
          c ^ i • (∑ n ∈ S, b n • F (2 ^ (j + v - 2 * i) * n)) := by
    funext f
    rw [Finset.mul_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hterm :
        ∀ n ∈ S,
          Nat.twoStepInduction (motive := fun _ => ℂ) 1 (t f)
              (fun _ prev curr => t f * curr - c * prev) j * (b n * F (2 ^ v * n) f) =
            ∑ i ∈ Finset.range (min j v + 1),
              c ^ i * (b n * F (2 ^ (j + v - 2 * i) * n) f) := by
      intro n hn
      have hpol := heckePol_mul_eq_sum F t c hrec f n (hodd n hn) v j
      calc
        Nat.twoStepInduction (motive := fun _ => ℂ) 1 (t f)
            (fun _ prev curr => t f * curr - c * prev) j * (b n * F (2 ^ v * n) f)
            = b n * (heckePol c (t f) j * F (2 ^ v * n) f) := by
              unfold heckePol; ring
        _ = b n * ∑ i ∈ Finset.range (min j v + 1), c ^ i * F (2 ^ (j + v - 2 * i) * n) f := by
              rw [hpol]
        _ = ∑ i ∈ Finset.range (min j v + 1), c ^ i * (b n * F (2 ^ (j + v - 2 * i) * n) f) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro i _
              ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.mul_sum]
  rw [hfun, map_sum]
  calc
    ‖∑ i ∈ Finset.range (min j v + 1), L (c ^ i • ∑ n ∈ S, b n • F (2 ^ (j + v - 2 * i) * n))‖
        ≤ ∑ i ∈ Finset.range (min j v + 1),
            ‖L (c ^ i • ∑ n ∈ S, b n • F (2 ^ (j + v - 2 * i) * n))‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (min j v + 1), (B * Real.sqrt (S.sum (fun n => ‖b n‖ ^ 2))) := by
          refine Finset.sum_le_sum ?_
          intro i _
          rw [map_smul, norm_smul, norm_pow, hc, one_pow, one_mul]
          set m : ℕ := 2 ^ (j + v - 2 * i)
          have hm_pos : 0 < m := pow_pos (by decide) _
          have hm_le : m ≤ 2 ^ (j + v) := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
          let U : Finset ℕ := S.image (fun n => m * n)
          have hU_sub : U ⊆ Finset.Icc 1 K := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
            have ⟨h1, hK⟩ := hbound n hn
            rw [Finset.mem_Icc]
            refine ⟨?_, ?_⟩
            · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hm_pos.ne' (Nat.one_le_iff_ne_zero.mp h1))
            · exact (Nat.mul_le_mul_right n hm_le).trans hK
          let a : ℕ → ℂ := fun k => b (k / m)
          have hinj : Set.InjOn (fun n => m * n) (S : Set ℕ) := by
            intro n₁ _ n₂ _ h
            exact Nat.eq_of_mul_eq_mul_left hm_pos h
          have hsum_vec :
              (∑ n ∈ S, b n • F (m * n)) = U.sum (fun k => a k • F k) := by
            rw [Finset.sum_image hinj]
            refine Finset.sum_congr rfl ?_
            intro n _
            simp only [a, Nat.mul_div_right n hm_pos]
          have hsum_norm :
              U.sum (fun k => ‖a k‖ ^ 2) = S.sum (fun n => ‖b n‖ ^ 2) := by
            rw [Finset.sum_image hinj]
            refine Finset.sum_congr rfl ?_
            intro n _
            simp only [a, Nat.mul_div_right n hm_pos]
          rw [hsum_vec]
          simpa [hsum_norm] using hsieve U hU_sub a
    _ = ((min j v + 1 : ℕ) : ℝ) * (B * Real.sqrt (S.sum (fun n => ‖b n‖ ^ 2))) := by
          simp
