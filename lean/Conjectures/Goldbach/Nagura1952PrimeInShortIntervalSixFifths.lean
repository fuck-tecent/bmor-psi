import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta

open Finset

private noncomputable def thetaN (x : ℝ) : ℝ :=
  ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p:ℝ)

private theorem theta_close (x : ℝ) (hx : 1048576 ≤ x) :
    x-x/16 ≤ thetaN x ∧ thetaN x ≤ x+x/16 := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hy : (1024:ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; exact hx)
  have hz : (32:ℝ) ≤ Real.sqrt (Real.sqrt x) := Real.le_sqrt_of_sq_le (by norm_num; exact hy)
  have hb : Real.log 1024 = 10*Real.log 2 := by
    rw [← show (2:ℝ)^10 = 1024 by norm_num, Real.log_pow]; norm_num
  have he : Real.exp 2 ≤ 1024 := (Real.le_log_iff_exp_le (by norm_num)).mp
    (by rw [hb]; linarith [Real.log_two_gt_d9])
  have hm := Real.log_div_sqrt_antitoneOn (show (1024:ℝ) ∈ Set.Ici (Real.exp 2) from he)
    (show Real.sqrt x ∈ Set.Ici (Real.exp 2) from he.trans hy) hy
  change Real.log (Real.sqrt x)/Real.sqrt (Real.sqrt x) ≤ Real.log 1024/Real.sqrt 1024 at hm
  rw [hb, Real.log_sqrt hx0.le, show Real.sqrt 1024 = 32 by norm_num] at hm
  have hlog : Real.log x ≤ Real.sqrt (Real.sqrt x)/2 := by
    have hb' : 10*Real.log 2/32 ≤ 1/4 := by linarith [Real.log_two_lt_d9]
    have h := (div_le_iff₀ (by linarith : 0 < Real.sqrt (Real.sqrt x))).mp (hm.trans hb')
    linarith
  have hlog0 := Real.log_nonneg hx1
  have hs := Real.sq_sqrt hx0.le
  have hs' := Real.sq_sqrt (Real.sqrt_nonneg x)
  have sqlog : Real.log x ^ 2 ≤ Real.sqrt x/4 := by
    nlinarith only [pow_le_pow_left₀ hlog0 hlog 2, hs']
  have es : Real.sqrt x * Real.log x ^ 2 / (8*Real.pi) ≤ x/64 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left sqlog (Real.sqrt_nonneg x)
    nlinarith only [h, hs, mul_le_mul_of_nonneg_right Real.pi_gt_three.le hx0.le]
  have hrt : x^(1/3:ℝ) ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]; apply Real.rpow_le_rpow_of_exponent_le hx1; norm_num
  have hz' : Real.sqrt (Real.sqrt x) ≤ Real.sqrt x/32 := by
    nlinarith only [mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg (Real.sqrt x)),hs']
  have e2 : Real.log 4 * Real.sqrt x + 2*x^(1/3:ℝ)*Real.log x ≤ x/24 := by
    have h4 : Real.log 4 ≤ 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]; norm_num1; linarith [Real.log_two_lt_d9]
    have h1 := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg x)
    have h2 := mul_le_mul hrt (hlog.trans (by linarith only [hz'] : Real.sqrt (Real.sqrt x)/2 ≤ Real.sqrt x/64))
      hlog0 (Real.sqrt_nonneg x)
    have h3 := mul_le_mul_of_nonneg_right hy (Real.sqrt_nonneg x)
    nlinarith only [hs,h1,h2,h3]
  have half : ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s h hn hzero
    have ht : ¬∃ n : ℕ, s = -2 * (n+1) := by
      rintro ⟨n,rfl⟩
      simp at h
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    linarith [riemannHypothesis s hzero ht hn]
  obtain ⟨h1,h2⟩ := abs_le.mp ((Conjectures.Goldbach.RhSchoenfeldPsi half x (by linarith)).trans es)
  obtain ⟨h3,h4⟩ := Conjectures.Goldbach.ExplicitPsiSubTheta x (by linarith)
  unfold thetaN
  constructor <;> linarith

private theorem large_case (n : ℕ) (hn : 1048576 ≤ n) :
    ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ 5*p < 6*n := by
  have hn' : (1048576:ℝ) ≤ n := by exact_mod_cast hn
  let y : ℝ := 7*(n:ℝ)/6
  have hy : 1048576 ≤ y := by dsimp [y]; linarith
  have inc : thetaN n < thetaN y := by
    have h := (theta_close y hy).1
    have k := (theta_close n hn').2
    dsimp [y] at h ⊢
    linarith
  by_contra! no
  have eqs : (Icc 1 ⌊y⌋₊).filter Nat.Prime = (Icc 1 n).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨h1,h2⟩,hp⟩
      refine ⟨⟨h1,?_⟩,hp⟩
      by_contra! hc
      have hp' : (p:ℝ) ≤ y := (Nat.le_floor_iff (by linarith)).mp h2
      have h5 : (5:ℝ)*p < 6*n := by dsimp [y] at hp'; linarith
      exact (not_lt_of_ge (no p hp hc)) (by exact_mod_cast h5)
    · rintro ⟨⟨h1,h2⟩,hp⟩
      exact ⟨⟨h1,Nat.le_floor (le_trans (by exact_mod_cast h2 : (p:ℝ) ≤ n) (by dsimp [y];linarith))⟩,hp⟩
  unfold thetaN at inc
  rw [eqs, Nat.floor_natCast] at inc
  exact (lt_irrefl _ inc)

private theorem hop (a p : ℕ) (hp : p.Prime) (h : 5*p < 6*a)
    (rest : ∀ n : ℕ, p ≤ n → n < 1048576 → ∃ q : ℕ, q.Prime ∧ n < q ∧ 5*q < 6*n) :
    ∀ n : ℕ, a ≤ n → n < 1048576 → ∃ q : ℕ, q.Prime ∧ n < q ∧ 5*q < 6*n := by
  intro n hn hn'
  by_cases e : n < p
  · exact ⟨p,hp,e,by omega⟩
  · exact rest n (by omega) hn'

private theorem small_case : ∀ n : ℕ, 25 ≤ n → n < 1048576 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ 5*p < 6*n := by
  apply hop 25 29 (by norm_num1) (by decide)
  apply hop 29 31 (by norm_num1) (by decide)
  apply hop 31 37 (by norm_num1) (by decide)
  apply hop 37 43 (by norm_num1) (by decide)
  apply hop 43 47 (by norm_num1) (by decide)
  apply hop 47 53 (by norm_num1) (by decide)
  apply hop 53 61 (by norm_num1) (by decide)
  apply hop 61 73 (by norm_num1) (by decide)
  apply hop 73 83 (by norm_num1) (by decide)
  apply hop 83 97 (by norm_num1) (by decide)
  apply hop 97 113 (by norm_num1) (by decide)
  apply hop 113 131 (by norm_num1) (by decide)
  apply hop 131 157 (by norm_num1) (by decide)
  apply hop 157 181 (by norm_num1) (by decide)
  apply hop 181 211 (by norm_num1) (by decide)
  apply hop 211 251 (by norm_num1) (by decide)
  apply hop 251 293 (by norm_num1) (by decide)
  apply hop 293 349 (by norm_num1) (by decide)
  apply hop 349 409 (by norm_num1) (by decide)
  apply hop 409 487 (by norm_num1) (by decide)
  apply hop 487 577 (by norm_num1) (by decide)
  apply hop 577 691 (by norm_num1) (by decide)
  apply hop 691 829 (by norm_num1) (by decide)
  apply hop 829 991 (by norm_num1) (by decide)
  apply hop 991 1187 (by norm_num1) (by decide)
  apply hop 1187 1423 (by norm_num1) (by decide)
  apply hop 1423 1699 (by norm_num1) (by decide)
  apply hop 1699 2029 (by norm_num1) (by decide)
  apply hop 2029 2423 (by norm_num1) (by decide)
  apply hop 2423 2903 (by norm_num1) (by decide)
  apply hop 2903 3469 (by norm_num1) (by decide)
  apply hop 3469 4159 (by norm_num1) (by decide)
  apply hop 4159 4987 (by norm_num1) (by decide)
  apply hop 4987 5981 (by norm_num1) (by decide)
  apply hop 5981 7177 (by norm_num1) (by decide)
  apply hop 7177 8609 (by norm_num1) (by decide)
  apply hop 8609 10321 (by norm_num1) (by decide)
  apply hop 10321 12379 (by norm_num1) (by decide)
  apply hop 12379 14851 (by norm_num1) (by decide)
  apply hop 14851 17807 (by norm_num1) (by decide)
  apply hop 17807 21347 (by norm_num1) (by decide)
  apply hop 21347 25609 (by norm_num1) (by decide)
  apply hop 25609 30727 (by norm_num1) (by decide)
  apply hop 30727 36871 (by norm_num1) (by decide)
  apply hop 36871 44221 (by norm_num1) (by decide)
  apply hop 44221 53051 (by norm_num1) (by decide)
  apply hop 53051 63659 (by norm_num1) (by decide)
  apply hop 63659 76387 (by norm_num1) (by decide)
  apply hop 76387 91639 (by norm_num1) (by decide)
  apply hop 91639 109961 (by norm_num1) (by decide)
  apply hop 109961 131947 (by norm_num1) (by decide)
  apply hop 131947 158329 (by norm_num1) (by decide)
  apply hop 158329 189989 (by norm_num1) (by decide)
  apply hop 189989 227977 (by norm_num1) (by decide)
  apply hop 227977 273569 (by norm_num1) (by decide)
  apply hop 273569 328277 (by norm_num1) (by decide)
  apply hop 328277 393931 (by norm_num1) (by decide)
  apply hop 393931 472711 (by norm_num1) (by decide)
  apply hop 472711 567209 (by norm_num1) (by decide)
  apply hop 567209 680633 (by norm_num1) (by decide)
  apply hop 680633 816743 (by norm_num1) (by decide)
  apply hop 816743 980081 (by norm_num1) (by decide)
  apply hop 980081 1176089 (by norm_num1) (by decide)
  intro n h hn; omega

theorem Conjectures.Goldbach.Nagura1952PrimeInShortIntervalSixFifths : (letI := Classical.propDecidable;
∀ n : ℕ, 25 ≤ n →
  ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ 5 * p < 6 * n) := by
  intro n hn
  by_cases h : n < 1048576
  · exact small_case n hn h
  · exact large_case n (by omega)
