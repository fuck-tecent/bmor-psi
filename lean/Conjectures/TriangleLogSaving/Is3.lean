import Conjectures.TriangleLogSaving.Is3.Asymmetric

open Conjectures.TriangleLogSaving.Is3Aux

namespace Conjectures.TriangleLogSaving

theorem Is3 :
RiemannHypothesis →
let d : (ℕ → Bool) → ℕ → ℕ := fun P n =>
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).card
let A : (ℕ → Bool) → ℝ → ℝ := fun P x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (d P n : ℝ)
let L : (ℕ → Bool) → ℕ → ℝ := fun P n =>
  ∑ p ∈ Finset.Icc 2 n, if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0 then Real.log p else 0
let S : (ℕ → ℝ) → ℕ → ℝ := fun f N =>
  ∑ a ∈ Finset.Icc 1 N, (f a-1) * ∑ b ∈ Finset.Icc 1 (N-a), (f b-1)
let f : (ℕ → Bool) → ℂ → ℝ → ℂ := fun P s x => ((A P x - x : ℝ):ℂ)*(x:ℂ)^(-s-1)
let F : (ℕ → Bool) → ℕ → ℂ → ℂ := fun P M s => s+s*(s-1)*
  ∫ x in Set.Ici (1:ℝ), if M = 0 ∨ x ≤ (M:ℝ) then f P s x else 0
let wind : (ℝ → ℂ) → ℤ → Prop := fun h k =>
  ∃ u : ℝ → ℂ, ContinuousOn u (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, Complex.exp (u t) = h t) ∧
    u 1 - u 0 = 2*(Real.pi:ℂ)*Complex.I*(k:ℂ)
let Z : ℂ → ℂ := fun s => if s = 1 then 1 else (s-1)*riemannZeta s
let test : (ℕ → Bool) → ℕ → ℝ → ℕ → ℕ → ℝ → ℝ → ℝ → Prop := fun P M θ D j T r b =>
  let σ := θ+(1/2-θ)/((j:ℝ)+1)
  let p : ℝ → ℂ := fun t =>
    let x := σ+(2-σ)*max 0 (min 1 (min (4*t) (3-4*t)))
    let y := -T+2*T*max 0 (min 1 (min (4*t-1) (4-4*t)))
    (x:ℂ)+(y:ℂ)*Complex.I
  let J := Set.Icc (0:ℝ) 1
  (∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
    (1/(j:ℝ) ≤ |s.re-1/2| ∨ s ∈ p '' J) → b*r ≤ ‖F P M s‖) ∧
  ∃ k h : ℤ, wind (F P M ∘ p) k ∧ wind (Z ∘ p) h ∧
    |(k:ℝ)-(h:ℝ)| ≤ (D:ℝ)*Real.log (2+(j:ℝ))
let tail : ℕ → ℝ → ℕ → ℕ → ℝ → ℝ := fun M θ C j T =>
  let u := (1/2-θ)/((j:ℝ)+1)
  (C:ℝ)*(2+T)^2*(M:ℝ)^(-u)/u
let valid : ℚ → ℕ → ℕ → (ℕ → ℚ) → (ℕ → ℚ) → Prop := fun θ C D T r =>
  0 < θ ∧ θ < 1/4 ∧ 1 ≤ C ∧ 1 ≤ D ∧
  ∀ j : ℕ, 1 ≤ j → (j:ℚ) < T j ∧ T j < (j:ℚ)+1 ∧ 0 < r j
∃ (D : ℕ) (T r : ℕ → ℚ), valid (1/5) 100 D T r ∧
 ∀ J : ℕ, 1 ≤ J → ∃ k₀ : ℕ, 20 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
 let N : ℕ := 2^(20*k+1)
 let M : ℕ := 2^(21*k)
 let good := fun P : ℕ → Bool =>
   (∀ n ∈ Finset.Icc 2 (2^(19*k)), P n = true ↔ Nat.Prime n) ∧
   (∀ x : ℝ, 1 ≤ x → x ≤ (M:ℝ) → |A P x-x| ≤ 100*x^(1/5:ℝ)) ∧
   (∀ i ∈ Finset.Icc 1 J, tail M (1/5) 100 i (T i) ≤ (r i:ℝ) ∧
      test P M (1/5) D i (T i) (r i) 3)
 ∃ P Q : ℕ → Bool, good P ∧ good Q ∧
   (2:ℝ)^(22*k) ≤ S (L P) N - S (L Q) N
  := by
  intro hRH d A L S f F wind Z test tail valid
  obtain ⟨D, T, r, hvalid, hev_test⟩ := exists_valid_and_good_of_agree hRH
  refine ⟨D, T, r, hvalid, fun J hJ => ?_⟩
  have hev_comb := (hev_test J hJ).and eventually_pnt_supply
  rw [Filter.eventually_atTop] at hev_comb
  obtain ⟨k1, hk1⟩ := hev_comb
  refine ⟨max 20 k1, le_max_left 20 k1, fun k hk => ?_⟩
  obtain ⟨htest_k, hk20, hsupply, hE0⟩ := hk1 k ((le_max_right 20 k1).trans hk)
  obtain ⟨P, Q, ⟨hP_pr, hP_A⟩, ⟨hQ_pr, hQ_A⟩, hS_diff⟩ :=
    exists_good_pair_at_scale hk20 hsupply hE0
  have hP_P0 : ∀ n ∈ Finset.Icc 2 (2 ^ (19 * k)), P n = P0 n :=
    fun n hn => Bool.eq_iff_iff.mpr ((hP_pr n hn).trans decide_eq_true_iff.symm)
  have hQ_P0 : ∀ n ∈ Finset.Icc 2 (2 ^ (19 * k)), Q n = P0 n :=
    fun n hn => Bool.eq_iff_iff.mpr ((hQ_pr n hn).trans decide_eq_true_iff.symm)
  exact ⟨P, Q, ⟨hP_pr, hP_A, htest_k P hP_P0 hP_A⟩, ⟨hQ_pr, hQ_A, htest_k Q hQ_P0 hQ_A⟩, hS_diff⟩

end Conjectures.TriangleLogSaving
