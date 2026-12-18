import Mathlib

private theorem linkBound (x y t : ℝ) (z : ℂ) (ht : 0 < t)
    (hg : 1/4 ≤ x-y) (hb : ‖(y:ℂ)-x+z/t‖ ≤ 1/10)
    (hz : ‖z‖ ≤ t/10) : False := by
  have hd : ‖z/(t:ℂ)‖ ≤ 1/10 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, div_le_iff₀ ht]
    linarith
  have he := (abs_le.mp ((Complex.abs_re_le_norm _).trans hb)).1
  rw [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at he
  linarith [(Complex.re_le_norm _).trans hd]

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.LiuLinkGfull : (by
  classical
  exact
    let cutoff : ℕ := 100000000
    let w := fun u : ℝ => Real.smoothTransition (6*u-1)*Real.smoothTransition (5-6*u)
    let W := fun u : ℝ => (w u:ℂ)
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
    let P := fun n : ℕ => ∑ m ∈ Finset.Icc 1 (n-1), if m.Prime ∧ (n-m).Prime then
      (V m:ℂ)*V (n-m)*W (m/(n:ℝ))*star (W ((n-m:ℕ)/(n:ℝ))) else 0
    let f := fun (W : ℝ → ℂ) (t : ℝ) => mellin W ((1/2:ℂ)+(t:ℂ)*Complex.I)
    let term := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (γ : ℝ) =>
      let s := (1/2:ℂ)+(γ:ℂ)*Complex.I
      letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      let L := χ.primitiveCharacter.completedLFunction
      if L s=0 then ((analyticOrderAt L s).toNat:ℂ)*f W γ*Complex.exp (((a*γ*Real.log N:ℝ):ℂ)*Complex.I) else 0
    let K := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) [NeZero N] =>
      (2/(N.totient:ℝ))*∑ χ : DirichletCharacter ℂ N, if χ (-1:ZMod N) = -1 then ‖∑' γ : ℝ, term W a N χ γ‖^2 else 0
    let main := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) =>
      a*Real.log N*(∫ u in Set.Ioi (0:ℝ), ‖W u‖^2) + (∫ u in Set.Ioi (0:ℝ), ‖W u‖^2*Real.log u)
    let Initial := ∀ n : ℕ, 4≤n → n<cutoff → Even n → ∃ p : ℕ, p≤1093 ∧ p.Prime ∧ (n-p).Prime
    let Gap := ∀ (n : ℕ) [NeZero n], cutoff ≤ n → Even n →
      (1:ℝ)/4 ≤ main W 1 n - K W 1 n
    let Bridge := ∀ (n : ℕ) [NeZero n], cutoff ≤ n → Even n →
      ‖(K W 1 n:ℂ)-main W 1 n+R W n n/(n:ℂ)‖ ≤ (1:ℝ)/10
    let Tail := ∀ (n : ℕ) [NeZero n], cutoff ≤ n → Even n →
      ‖R W n n-P n‖ ≤ (n:ℝ)/10
    Initial → Gap → Bridge → Tail → ∀ n : ℕ, 4≤n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n) := by
  classical
  intro cutoff w W V R P f term K main Initial Gap Bridge Tail hi hg hb ht n hn he
  by_cases hs : n < cutoff
  · obtain ⟨p, _, hp, hq⟩ := hi n hn hs he
    exact ⟨p, n-p, hp, hq, by have := hq.pos; omega⟩
  have : NeZero n := ⟨by omega⟩
  have hl := le_of_not_gt hs
  by_contra h
  have hp : P n = 0 := by
    unfold P
    apply Finset.sum_eq_zero
    intro m hm
    apply ite_eq_right
    intro pair
    have := (Finset.mem_Icc.mp hm).2
    exact h ⟨m, n-m, pair.1, pair.2, by omega⟩
  have hz := ht n hl he
  rw [hp, sub_zero] at hz
  exact linkBound (main W 1 n) (K W 1 n) n (R W n n) (by positivity)
    (hg n hl he) (hb n hl he) hz
