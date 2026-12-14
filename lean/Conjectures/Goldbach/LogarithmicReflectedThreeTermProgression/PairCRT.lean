import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.PairSizes
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.Corr
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.CorrArity
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.Model
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.PolyBasic

/-! Correlations on the interval of starts. The leading coefficient stays
equal to one for the sieve and both reflected Ramanujan models. -/

noncomputable section
namespace ShortAP.Pairs
open Finset
open FixedCluster (scale cor1 cor2 cor3 corr4 corrEuler Poly modelPoly)
open PrimeMid (radius)
open scoped BigOperators

def coeff : ℝ := 48 * (2000000:ℝ)^4

def Control (X V : ℕ) (d : ℝ) : Prop :=
  ∀ M : ℕ, M ≤ X → corrEuler (D X) M V coeff ≤ 1 + d

def cross (N M : ℕ) : ℕ := N * M * ((N:ℤ)-M).natAbs

variable {X A q a b N₀ : ℕ} {E : Finset ℕ} {ν : ℤ → ℝ} {d : ℝ}

private theorem scale_poly (X : ℕ) :
    Poly (D X) (radius X) {0} 2000000 0 (modelPoly (D X) (radius X) 0) := by
  obtain ⟨c, F, hc, hF, he⟩ := FixedCluster.model_poly (D X) (radius X) 0
  refine ⟨c, F, hc, fun t ht => ?_, he⟩
  obtain ⟨ι, s, w, u, h₁, h₂, h₃⟩ := hF t ht
  exact ⟨ι, s, w, u, h₁, h₂.trans (pow_le_pow_left₀ zero_le_one (by norm_num) _), h₃⟩

private def mirror (X N : ℕ) (n : ℤ) : ℝ := modelPoly (D X) (radius X) 0 (N-n)

private theorem mirror_poly (X N : ℕ) : Poly (D X) (radius X) {(N : ℤ)} 2000000 0 (mirror X N) := by
  unfold mirror
  simpa only [image_singleton, sub_zero] using (scale_poly X).reflect N

private theorem model_at (r : Sizes X A) {n : ℕ} (hn : n.Coprime (W X)) :
    model X n = modelPoly (D X) (radius X) 0 n := by
  have he := FixedCluster.model_eq_mul r.hWr hn (sub_zero (n : ℤ))
  change PrimeMid.model (radius X) n = cW X * modelPoly (D X) (radius X) 0 n at he
  rw [model, he, mul_div_cancel_left₀ _ (ratio_pos X).ne']

private theorem mirror_at (r : Sizes X A) (s : Sample X A q a b N₀ E) {N n : ℕ}
    (hN : N ∈ E) (hn : n ∈ I X b) : reflect X N n = mirror X N n := by
  rw [reflect, model_at r (unit_pair s hN hn).2, mirror, Nat.cast_sub (ordered s hN hn).le]

private theorem norm_corr (r : Sizes X A) (s : Sample X A q a b N₀ E) {V M : ℕ}
    (hm : (M : ℝ) ≤ scale X ^ 200) (hc : Control X V d) {g : ℕ → ℝ}
    (h : |(∑ n ∈ I X b, g n) - (I X b).card| ≤
      (I X b).card * (16 * 0 + 16 * (corrEuler (D X) M V coeff - 1)) + 32 * (M:ℝ)^4) :
    |(𝔼 n ∈ I X b, g n) - 1| ≤ tol + 16 * d := by
  apply avg_error (s.I_nonempty r.hH)
  rw [mul_one]
  have he := mul_le_mul_of_nonneg_left (hc M (r.hMX hm))
    (Nat.cast_nonneg (α := ℝ) (I X b).card)
  exact h.trans (by linarith only [he, r.hbound s hm])

theorem model_first (r : Sizes X A) (s : Sample X A q a b N₀ E)
    (hc : Control X 1 d) :
    |(𝔼 n ∈ I X b, model X n) - 1| ≤ tol + 16 * d := by
  obtain ⟨N,hN⟩ := s.ne
  rw [expect_congr (g := fun n : ℕ => modelPoly (D X) (radius X) 0 n) rfl
    (fun n hn => model_at r (unit_pair s hN hn).1)]
  exact norm_corr r s (r.hR.trans (pow_le_pow_right₀ r.hs (by decide))) hc
    (cor1 @corr4 (X := X) (b := b) (scale_poly X) r.hmR (by norm_num) r.hD le_rfl zero_le_one)

private theorem sieve_first (r : Sizes X A) (s : Sample X A q a b N₀ E)
    (hν : Sieve X ν) (hc : Control X 1 d) :
    |(𝔼 n ∈ I X b, ν n) - 1| ≤ tol + 16 * d := by
  exact norm_corr r s (r.hY.trans (le_self_pow₀ r.hs (by decide))) hc
    (cor1 @corr4 (X := X) (b := b) hν.1 r.hmY (by norm_num) r.hD le_rfl zero_le_one)

private theorem sieve_two (r : Sizes X A) (s : Sample X A q a b N₀ E)
    (hν : Sieve X ν) {N : ℕ} (hN : N ∈ E) (hc : Control X N d) :
    |(𝔼 n ∈ I X b, ν n * reflect X N n) - 1| ≤ tol + 16 * d := by
  have hm := Nat.le_mul_of_pos_right (level X * radius X) r.hmR
  rw [expect_congr (g := fun n : ℕ => ν n * mirror X N n) rfl
    (fun n hn => by rw [mirror_at r s hN hn])]
  exact norm_corr r s ((Nat.cast_le.mpr hm).trans r.hM) hc
    (cor2 @corr4 (X := X) (b := b) hν.1 (mirror_poly X N) r.hmY r.hmR (by norm_num)
      r.hD le_rfl zero_le_one (by simp))

private theorem sieve_three (r : Sizes X A) (s : Sample X A q a b N₀ E)
    (hν : Sieve X ν) {N M : ℕ} (hN : N ∈ E) (hM : M ∈ E) (hc : Control X (cross N M) d) :
    |(𝔼 n ∈ I X b, ν n * reflect X N n * reflect X M n) - 1| ≤ tol + 16 * d := by
  rw [expect_congr (g := fun n : ℕ => ν n * mirror X N n * mirror X M n) rfl
    (fun n hn => by rw [mirror_at r s hN hn, mirror_at r s hM hn])]
  refine norm_corr r s r.hM hc (cor3 @corr4 (X := X) (b := b) hν.1
    (mirror_poly X N) (mirror_poly X M) r.hmY r.hmR (by norm_num) r.hD le_rfl zero_le_one
    ?_ ?_ ?_)
  · simp [cross]
    exact dvd_mul_of_dvd_left (dvd_mul_right N M) _
  · simp [cross]
    exact dvd_mul_of_dvd_left (dvd_mul_left M N) _
  · simp [cross]

theorem cov_bound (r : Sizes X A) (s : Sample X A q a b N₀ E)
    (hν : Sieve X ν) {N M : ℕ} (hN : N ∈ E) (hM : M ∈ E)
    (h₁ : Control X 1 d) (h₂ : Control X N d) (h₃ : Control X M d)
    (h₄ : Control X (cross N M) d) :
    (𝔼 n ∈ I X b, ν n * (reflect X N n - 1) * (reflect X M n - 1)) ≤
      4 * (tol + 16 * d) := by
  have he (n : ℕ) : ν n * (reflect X N n - 1) * (reflect X M n - 1) =
      ν n * reflect X N n * reflect X M n - ν n * reflect X N n - ν n * reflect X M n +
        ν n := by ring
  simp only [he, expect_add_distrib, expect_sub_distrib]
  have h1 := (abs_le.mp (sieve_first r s hν h₁)).2
  have h2 := (abs_le.mp (sieve_two r s hν hN h₂)).1
  have h3 := (abs_le.mp (sieve_two r s hν hM h₃)).1
  have h4 := (abs_le.mp (sieve_three r s hν hN hM h₄)).2
  linarith only [h1,h2,h3,h4]

end ShortAP.Pairs
