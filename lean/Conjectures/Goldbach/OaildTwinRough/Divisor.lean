import Mathlib

namespace Conjectures.Goldbach.OaildTwinRough_aux

open Finset Filter Topology
open scoped Classical
noncomputable section

/- A large lower Rosser modulus has a divisor of intermediate size.
   The even-length segment ending at the smallest or second-smallest large prime
   leaves room for a product of smaller primes. -/

lemma small_piece {R W : ℝ} (hr : 1 ≤ R) (hw : 1 ≤ W) (s : Finset ℕ)
    (hs : ∀ p ∈ s, (p : ℝ) ≤ W) (h : R ≤ ((s.prod id : ℕ) : ℝ)) :
    ∃ d : ℕ, d ∣ s.prod id ∧ R ≤ (d : ℝ) ∧ (d : ℝ) ≤ R * W := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Nat.cast_one] at h
    exact ⟨1, one_dvd _, by simpa using h, by simpa using one_le_mul_of_one_le_of_one_le hr hw⟩
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h ⊢
    by_cases hR : R ≤ ((s.prod id : ℕ) : ℝ)
    · obtain ⟨d,hd,l,u⟩ := ih (fun p hp => hs p (Finset.mem_insert_of_mem hp)) hR
      exact ⟨d, dvd_mul_of_dvd_right hd _, l, u⟩
    · refine ⟨_, dvd_refl _, h, ?_⟩
      rw [Nat.cast_mul, mul_comm R]
      exact mul_le_mul (hs a (Finset.mem_insert_self _ _)) (le_of_not_ge hR)
        (Nat.cast_nonneg _) (by linarith)

lemma top_product {D : ℕ} {W : ℝ} (hW : 1 ≤ W) (hd : W < (D : ℝ))
    (s : Finset ℕ)
    (hp : ∀ p ∈ s, W < (p : ℝ) ∧ (p : ℝ) * W < D)
    (ha : ∀ p ∈ s, Even (s.filter (fun q => p ≤ q)).card →
      (s.filter (fun q => p ≤ q)).prod id * p ^ 2 < D) :
    ((s.prod id : ℕ) : ℝ) * W < D := by
  by_cases hn : s.Nonempty
  case neg => simpa [Finset.not_nonempty_iff_eq_empty.mp hn] using hd
  let p := s.min' hn
  have hps : p ∈ s := Finset.min'_mem _ _
  have hmin : ∀ q ∈ s, p ≤ q := fun q hq => Finset.min'_le _ _ hq
  have hpw := (hp p hps).1
  by_cases he : Even s.card
  · have ha' := ha p hps
    rw [Finset.filter_eq_self.mpr hmin] at ha'
    have h1 : ((s.prod id : ℕ) : ℝ) * (p : ℝ)^2 < D := by exact_mod_cast ha' he
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (by nlinarith : W ≤ (p : ℝ)^2) (Nat.cast_nonneg _)) h1
  by_cases hn' : (s.erase p).Nonempty
  case neg =>
    have hsp := Finset.not_nonempty_iff_eq_empty.mp hn'
    rw [← Finset.mul_prod_erase s id hps, hsp, Finset.prod_empty, mul_one]
    exact (hp p hps).2
  let q := (s.erase p).min' hn'
  have hqs : q ∈ s.erase p := Finset.min'_mem _ _
  have hq := Finset.mem_erase.mp hqs
  have hpq : p < q := lt_of_le_of_ne (hmin q hq.2) hq.1.symm
  have heq : s.filter (fun r => q ≤ r) = s.erase p := by
    ext r
    constructor
    · intro h
      obtain ⟨hr, hqr⟩ := Finset.mem_filter.mp h
      exact Finset.mem_erase.mpr ⟨(hpq.trans_le hqr).ne',hr⟩
    · intro h
      exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase h, Finset.min'_le _ _ h⟩
  have he' : Even (s.erase p).card := by
    rw [Finset.card_erase_of_mem hps]
    rw [Nat.even_iff]
    rw [Nat.even_iff] at he
    omega
  have h' := ha q hq.2
  rw [heq] at h'
  have h1 : (((s.erase p).prod id : ℕ) : ℝ) * (q : ℝ)^2 < D := by exact_mod_cast h' he'
  have hpqr : (p : ℝ) ≤ q := by exact_mod_cast hpq.le
  have h2 : (p : ℝ) * W ≤ (q : ℝ)^2 := by rw [sq]; gcongr; linarith
  rw [← Finset.prod_erase_mul s id hps, Nat.cast_mul, mul_assoc]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) h1

theorem divisor_window {q D : ℕ} {R W : ℝ}
    (hsq : Squarefree q) (hr : 1 ≤ R) (hw : 1 ≤ W) (hd : W < (D : ℝ))
    (hp : ∀ p ∈ q.primeFactors, (p : ℝ) * W < D)
    (ha : ∀ p ∈ q.primeFactors, Even (q.primeFactors.filter (fun a => p ≤ a)).card →
      (q.primeFactors.filter (fun a => p ≤ a)).prod id * p ^ 2 < D)
    (hq : (D : ℝ) * R ≤ (q : ℝ) * W) :
    ∃ d ∈ q.divisors, R ≤ (d : ℝ) ∧ (d : ℝ) ≤ R * W := by
  let S := q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ W)
  let T := q.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ W)
  have ht : ((T.prod id : ℕ) : ℝ) * W < D := by
    refine top_product hw hd T (fun p h => ⟨lt_of_not_ge (Finset.mem_filter.mp h).2,
      hp p (Finset.mem_filter.mp h).1⟩) ?_
    intro p h
    obtain ⟨hpm, hpl⟩ := Finset.mem_filter.mp h
    have he : T.filter (fun a => p ≤ a) = q.primeFactors.filter (fun a => p ≤ a) := by
      ext a
      simp only [T, Finset.mem_filter]
      have : p ≤ a → ¬ (a : ℝ) ≤ W :=
        fun hpa hle => hpl ((Nat.cast_le.mpr hpa).trans hle)
      tauto
    rw [he]
    exact ha p hpm
  have hq' : (S.prod id : ℕ) * (T.prod id : ℕ) = q := by
    unfold S T
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_primeFactors_of_squarefree hsq
  have hs : R ≤ ((S.prod id : ℕ) : ℝ) := by
    by_contra! hh
    have h1 := mul_lt_mul_of_pos_left ht (by linarith : 0 < R)
    have h2 := mul_le_mul_of_nonneg_right hh.le
      (show 0 ≤ ((T.prod id : ℕ) : ℝ) * W from mul_nonneg (Nat.cast_nonneg _) (by linarith))
    rw [← hq', Nat.cast_mul] at hq
    linarith only [h1,h2,hq]
  obtain ⟨d,hdv,dl,du⟩ := small_piece hr hw S (fun p h => (Finset.mem_filter.mp h).2) hs
  exact ⟨d,Nat.mem_divisors.mpr ⟨hq' ▸ dvd_mul_of_dvd_left hdv (T.prod id), hsq.ne_zero⟩,dl,du⟩

end
end Conjectures.Goldbach.OaildTwinRough_aux
