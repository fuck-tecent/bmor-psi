import Conjectures.LogRank.SzProduct.PostCov

namespace SZC.Post
open Finset Matrix
noncomputable section
variable {Y X Z D : Type} [Fintype Y] [Fintype X] [Fintype Z] [Fintype D]

lemma eighth_mass {ρ q : Y → ℝ} (hρ : Law ρ) (hq : Full q) (B : Finset Y)
    (hB : 1/8 ≤ ∑ j ∈ B, ρ j) (D : ℝ) (hd : 1 ≤ D) (hkl : KL ρ q ≤ D - 1) :
    Real.exp (-(8 * D)) ≤ ∑ j ∈ B, q j := by
  classical
  let t := fun j => if j ∈ B then 8 * D else 0
  have ht : ∑ j, ρ j * t j = (∑ j ∈ B, ρ j) * (8 * D) := by
    simp only [t, mul_ite, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [sum_mul]
  have hq' : ∑ j, q j * Real.exp (t j) ≤ 1 + (∑ j ∈ B, q j) * Real.exp (8 * D) := by
    calc
      _ ≤ ∑ j, (q j + if j ∈ B then q j * Real.exp (8 * D) else 0) := by
        refine sum_le_sum fun j _ => ?_
        by_cases hj : j ∈ B
        · simpa [t, hj] using add_le_add_left (hq.1 j).le (q j * Real.exp (8 * D))
        · simp [t,hj]
      _ = _ := by
        rw [sum_add_distrib, hq.2, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_mul]
  have hu := tilt hρ hq t
  rw [ht] at hu
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  nlinarith only [hd, hu, hkl, hq', mul_le_mul_of_nonneg_right hB (show 0 ≤ D by linarith)]

theorem recover_KL (S : Matrix X Y ℝ) (d : ℕ) (p₀ p : X → ℝ) (q : Y → ℝ)
    (w : Z → ℝ) (ρ : Z → Y → ℝ) (b : Z → X → ℝ) (G : Finset X) (P I : ℝ)
    (hs : ∀ i j, S i j ^ 2 = 1) (hd : 0 < d) (hr : S.rank ≤ d)
    (hp₀ : Full p₀) (hp : Law p) (hP : KL p p₀ ≤ P) (hq : Full q) (hw : Law w) (hρ : ∀ z, Law (ρ z))
    (hG : 1/2 ≤ ∑ i ∈ G, p i) (hI : ∑ z, w z * KL (ρ z) q ≤ I)
    (he : ∀ i ∈ G, (∑ z, w z * ∑ j, ρ z j * (S i j - b z i)^2) ≤
      ((d:ℝ)+1)/(16*(d:ℝ))^2) :
    HasRect S p₀ q (Real.exp (-(8*P+4*I+12))) := by
  let e (z : Z) (i : X) := ∑ j, ρ z j * (S i j - b z i)^2
  let R (z : Z) := ∑ i ∈ G, p i * e z i
  have hr0 (z : Z) : 0 ≤ R z :=
    sum_nonneg fun i _ => mul_nonneg (hp.1 i)
      (sum_nonneg fun j _ => mul_nonneg ((hρ z).1 j) (sq_nonneg _))
  obtain ⟨hI0,z,hkl,herr⟩ := select hq hw hρ (Nat.cast_nonneg d) hI hr0 (averaged hd hp G w e he)
  obtain ⟨A,B,hA,hB,hmono⟩ := clean hs hd hr hp (hρ z) G (b z) hG herr
  have hqB := event_mass (hρ z) hq B hB (I+1) (by linarith) hkl
  have hpA := eighth_mass hp hp₀ A hA (P+1)
    (by linarith only [hP,KL_nonneg hp hp₀]) (by linarith only [hP])
  refine ⟨A,B,?_,hmono⟩
  rw [show -(8*P+4*I+12) = -(8*(P+1)) + -(4*(I+1)) by ring,Real.exp_add]
  exact mul_le_mul hpA hqB (Real.exp_pos _).le (sum_nonneg fun i _ => (hp₀.1 i).le)

theorem cov_recover_KL (S : Matrix X Y ℝ) (d : ℕ) (p₀ p : X → ℝ) (q : Y → ℝ)
    (w : Z → ℝ) (ρ : Z → Y → ℝ) (s : X → D → ℝ) (v : Y → D → ℝ)
    (pred : Z → D → ℝ) (G : Finset X) (P I : ℝ)
    (hs : ∀ i j, S i j ^ 2 = 1) (hd : 0 < d) (hr : S.rank ≤ d)
    (hp₀ : Full p₀) (hp : Law p) (hP : KL p p₀ ≤ P) (hq : Full q) (hw : Law w) (hρ : ∀ z, Law (ρ z))
    (hG : 1/2 ≤ ∑ i ∈ G, p i) (hI : ∑ z, w z * KL (ρ z) q ≤ I)
    (hsv : ∀ i j, S i j = s i ⬝ᵥ v j)
    (he : ∀ i ∈ G, s i ⬝ᵥ (covariance w ρ v pred *ᵥ s i) ≤
      ((d:ℝ)+1)/(16*(d:ℝ))^2) :
    HasRect S p₀ q (Real.exp (-(8*P+4*I+12))) := by
  refine recover_KL S d p₀ p q w ρ (fun z i => s i ⬝ᵥ pred z) G P I
    hs hd hr hp₀ hp hP hq hw hρ hG hI ?_
  intro i hi
  simpa only [cov_form, hsv] using he i hi

end
end SZC.Post
