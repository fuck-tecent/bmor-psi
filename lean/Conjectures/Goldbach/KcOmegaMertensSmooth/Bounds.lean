import Conjectures.Goldbach.KcOmegaMertensSmooth.FiniteBound
import Conjectures.Goldbach.KcOmegaMertensSmooth.Geometry

open Finset Real
open scoped BigOperators

noncomputable section
namespace KcSmooth

structure Setup where
  flat : Bool
  b : ℤ
  R : ℝ
  U : ℝ
  Θ : ℝ
  C : ℝ
  m : ℝ
  x : ℝ
  P : ℝ
  hb : b ≠ 0
  hR : 0 < R
  hU : 0 < U
  hRU : R < U
  hΘ : 0 < Θ
  hΘ1 : Θ < 1
  hC : 1 ≤ C
  hm : 0 < m
  hx : 16 ≤ x
  hsum : ∑ p ∈ primes x, tp b p ≤ m+C
  hlog : ∀ y : ℝ, 2 ≤ y → ∑ p ∈ primes y, tp b p*Real.log (p : ℝ) ≤ C*Real.log y
  hmin : flat = false → ∀ p : ℕ, Nat.Prime p → tp b p ≠ 0 → P ≤ (p : ℝ)
  hgap : ∀ p : ℕ, P ≤ (p : ℝ) → ∀ a : ℝ, 0 ≤ a → a ≤ 2/Real.sqrt (Real.log x) →
    rankin a p ≤ Real.exp 1 → rankin a p*U ≤ Θ*(p : ℝ)

def Setup.K (D : Setup) : ℝ := boundConst D.R D.U D.Θ (3*D.C)

lemma Setup.K_pos (D : Setup) : 0 < D.K := by unfold Setup.K boundConst; positivity

lemma Setup.const_gap (D : Setup) (hf : D.flat = false) (p : ℕ)
    (hp : Nat.Prime p) (htp : tp D.b p ≠ 0) : D.U ≤ D.Θ*(p : ℝ) := by
  have h := D.hgap p (D.hmin hf p hp htp) 0 le_rfl (by positivity) (by simp [rankin])
  simpa [rankin] using h

lemma Setup.smooth_bound (D : Setup) (r' : ℕ) (hr : (r' : ℝ) ≤ D.R*D.m)
    (S : Finset ℕ) (hS : ∀ d ∈ S, ∀ p ∈ d.primeFactors, (p : ℝ) ≤ D.x) :
    mr D.flat D.b (r'+vp D.b) S ≤ D.K*(D.m^r'/(r'.factorial : ℝ)) := by
  have hRU : 0 ≤ 1-D.R/D.U := by
    have := (div_lt_one D.hU).mpr D.hRU
    linarith
  have h := finite_rankin_bound D.flat D.b (primes D.x) S (fun _ => 1)
    D.R D.U D.Θ (3*D.C) D.m 0 1 r' D.hb D.hR D.hU D.hΘ D.hΘ1 (by linarith [D.hC])
    D.hm le_rfl (by norm_num) hr (primes_prime _) (fun _ => two_mem_primes (by linarith [D.hx]))
    (by simp) (by intro _ _; exact Real.one_le_exp (by norm_num)) (Real.one_le_exp (by norm_num))
    (by simp only [mul_one, sub_zero, one_mul]; linarith [D.hsum, D.hC])
    (by intro hf; exact ⟨hRU, fun p hp htp => by simpa using D.const_gap hf p (primes_prime _ p hp) htp⟩)
    (fun d hd _ _ _ => primeFactors_primes (hS d hd))
    (by intro d _ _ _ _; simp)
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right D.K_pos.le (Real.exp_le_one_iff.mpr (by norm_num)))
      (div_nonneg (pow_nonneg D.hm.le _) (Nat.cast_nonneg _)))

lemma Setup.avoid_bound (D : Setup) (r' : ℕ) (hr : (r' : ℝ) ≤ D.R*D.m)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ : γ ≤ if D.flat then 1/2 else 1-D.R/D.U)
    (V S : Finset ℕ)
    (hV : ∀ p ∈ V, Nat.Prime p ∧ Odd p ∧ (p : ℝ) ≤ D.x)
    (hVsum : γ*(D.m+2) ≤ ∑ p ∈ V, tp D.b p)
    (hS : ∀ d ∈ S, (∀ p ∈ d.primeFactors, (p : ℝ) ≤ D.x) ∧ ∀ p ∈ V, ¬ p ∣ d) :
    mr D.flat D.b (r'+vp D.b) S ≤ D.K*Real.exp (-γ*(r' : ℝ))*(D.m^r'/(r'.factorial : ℝ)) := by
  let E := primes D.x \ V
  have hsub : V ⊆ primes D.x := fun p hp => mem_primes.mpr ⟨(hV p hp).1, (hV p hp).2.2⟩
  have hγ1 : γ < 1 := by
    cases hflat : D.flat <;> simp only [hflat, Bool.false_eq_true, ite_false, ite_true] at hγ
    · have := div_pos D.hR D.hU; linarith
    · linarith
  have hE : ∀ p ∈ E, Nat.Prime p := fun p hp => primes_prime _ p (Finset.mem_sdiff.mp hp).1
  have h2 : Odd D.b → 2 ∈ E := by
    intro _
    refine Finset.mem_sdiff.mpr ⟨two_mem_primes (by linarith [D.hx]), ?_⟩
    intro h
    have ho := (hV 2 h).2.1
    norm_num at ho
  have hsum : ∑ p ∈ E, tp D.b p ≤ (1-γ)*D.m+3*D.C := by
    have heq : (∑ p ∈ E, tp D.b p)+(∑ p ∈ V, tp D.b p) = ∑ p ∈ primes D.x, tp D.b p :=
      Finset.sum_sdiff hsub
    nlinarith [D.hsum, D.hC]
  have hs : ∀ d ∈ S, 1 ≤ d → ArithmeticFunction.cardFactors d = r'+vp D.b →
      weight D.flat D.b d ≠ 0 → ∀ p ∈ d.primeFactors, p ∈ E := by
    intro d hd hd1 _ _ p hp
    refine Finset.mem_sdiff.mpr ⟨primeFactors_primes (hS d hd).1 p hp, ?_⟩
    intro hpV
    exact (hS d hd).2 p hpV (Nat.dvd_of_mem_primeFactors hp)
  have h := finite_rankin_bound D.flat D.b E S (fun _ => 1)
    D.R D.U D.Θ (3*D.C) D.m γ 1 r' D.hb D.hR D.hU D.hΘ D.hΘ1 (by linarith [D.hC])
    D.hm hγ0.le hγ1 hr hE h2 (by simp) (by intro _ _; exact Real.one_le_exp (by norm_num))
    (Real.one_le_exp (by norm_num)) (by simpa using hsum)
    (by intro hf; refine ⟨by simpa [hf] using hγ, ?_⟩; intro p hp htp; simpa using D.const_gap hf p (hE p hp) htp)
    hs (by intro d _ _ _ _; simp)
  have hpos : 0 ≤ Real.exp (-γ*(r' : ℝ))*(D.m^r'/(r'.factorial : ℝ)) :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg D.hm.le _) (Nat.cast_nonneg _))
  have hK : D.K*Real.exp (-1) ≤ D.K :=
    mul_le_of_le_one_right D.K_pos.le (Real.exp_le_one_iff.mpr (by norm_num))
  exact h.trans (by
    change D.K*Real.exp (-1)*Real.exp (-γ*(r' : ℝ))*(D.m^r'/(r'.factorial : ℝ)) ≤ _
    nlinarith [mul_le_mul_of_nonneg_right hK hpos])

lemma Setup.rankin_bound (D : Setup) (r' : ℕ) (hr : (r' : ℝ) ≤ D.R*D.m)
    (X u : ℝ) (hX : D.x^(1/2 : ℝ) ≤ X) (hXx : X ≤ 3*D.x)
    (hu : 2 ≤ u) (huL : u ≤ (Real.log D.x)^(1/2 : ℝ))
    (S : Finset ℕ) (hS : ∀ d ∈ S, X^(1-1/u) ≤ (d : ℝ) ∧
      ∀ p ∈ d.primeFactors, (p : ℝ) ≤ X^(1/u)) :
    mr D.flat D.b (r'+vp D.b) S ≤ D.K*Real.exp (-u)*(D.m^r'/(r'.factorial : ℝ)) := by
  let y := X^(1/u)
  let a := u/Real.log X
  obtain ⟨hy, hyx, ha, haL, hpκ, hprod⟩ := rankin_geometry D.x X u D.hx hX hXx hu huL
  have hEsub : primes y ⊆ primes D.x := by
    intro p hp
    exact mem_primes.mpr ⟨(mem_primes.mp hp).1, (mem_primes.mp hp).2.trans hyx⟩
  have hsumy : ∑ p ∈ primes y, tp D.b p ≤ D.m+D.C :=
    (Finset.sum_le_sum_of_subset_of_nonneg hEsub (fun p _ _ => tp_nonneg D.b p)).trans D.hsum
  have hX0 : 0 < X := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [D.hx]) _) hX
  have hlogX : 0 < Real.log X := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos (by linarith [D.hx]) _) hX
    rw [Real.log_rpow (by linarith [D.hx])] at h
    have hh : 0 < Real.log D.x := Real.log_pos (by linarith [D.hx])
    linarith
  have hay : a*Real.log y = 1 := by dsimp [a, y]; rw [Real.log_rpow hX0]; field_simp
  have hsum : ∑ p ∈ primes y, tp D.b p*rankin a p ≤ D.m+3*D.C := by
    have h := sum_rankin_le D.b (primes y) a ha hpκ
    have hlog := mul_le_mul_of_nonneg_left (D.hlog y hy) (show 0 ≤ 2*a by positivity)
    have he : 2*a*(D.C*Real.log y) = 2*D.C := by
      calc 2*a*(D.C*Real.log y) = 2*D.C*(a*Real.log y) := by ring
        _ = _ := by rw [hay]; ring
    linarith
  have h := finite_rankin_bound D.flat D.b (primes y) S (rankin a)
    D.R D.U D.Θ (3*D.C) D.m 0 u r' D.hb D.hR D.hU D.hΘ D.hΘ1 (by linarith [D.hC])
    D.hm le_rfl (by norm_num) hr (primes_prime _) (fun _ => two_mem_primes hy)
    (fun p _ => rankin_one_le a ha p) (fun p hp => rankin_le_e a p (hpκ p hp))
    (rankin_le_e a 2 (hpκ 2 (two_mem_primes hy))) (by simpa using hsum)
    (by intro hf; refine ⟨by have := (div_lt_one D.hU).mpr D.hRU; linarith, ?_⟩
        intro p hp htp
        exact D.hgap p (D.hmin hf p (primes_prime _ p hp) htp) a ha haL (rankin_le_e a p (hpκ p hp)))
    (fun d hd _ _ _ => primeFactors_primes (hS d hd).2)
    (fun d hd hd1 _ _ => hprod d hd1 (hS d hd).1)
  simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one, Setup.K] using h

lemma Setup.all_bounds (D : Setup) (K : ℝ) (hK : D.K ≤ K)
    (r' : ℕ) (hr : (r' : ℝ) ≤ D.R*D.m) (rng : Finset ℕ) :
    let r := r'+vp D.b
    let T := D.m^r'/(r'.factorial : ℝ)
    let D1 : Finset ℕ := rng.filter (fun d : ℕ => ∀ p : ℕ, p ∈ d.primeFactors → (p : ℝ) ≤ D.x)
    (mr D.flat D.b r D1 ≤ K*T) ∧
    (∀ X u : ℝ, D.x^(1/2 : ℝ) ≤ X → X ≤ 3*D.x → 2 ≤ u → u ≤ (Real.log D.x)^(1/2 : ℝ) →
      let D2 : Finset ℕ := rng.filter (fun d : ℕ => X^(1-1/u) ≤ (d : ℝ) ∧ ∀ p : ℕ, p ∈ d.primeFactors → (p : ℝ) ≤ X^(1/u))
      mr D.flat D.b r D2 ≤ K*Real.exp (-u)*T) ∧
    (∀ γ : ℝ, 0 < γ → γ ≤ (if D.flat then 1/2 else 1-D.R/D.U) → ∀ V : Finset ℕ,
      (∀ p ∈ V, Nat.Prime p ∧ Odd p ∧ (p : ℝ) ≤ D.x ∧ ¬ ((p : ℤ) ∣ D.b)) →
      γ*(D.m+2) ≤ ∑ p ∈ V, tp D.b p →
      let D3 : Finset ℕ := rng.filter (fun d : ℕ => (∀ p : ℕ, p ∈ d.primeFactors → (p : ℝ) ≤ D.x) ∧ ∀ p ∈ V, ¬ p ∣ d)
      mr D.flat D.b r D3 ≤ K*Real.exp (-γ*(r' : ℝ))*T) := by
  classical
  intro r T D1
  have hT : 0 ≤ T := div_nonneg (pow_nonneg D.hm.le _) (Nat.cast_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · exact (D.smooth_bound r' hr D1 (fun d hd => (Finset.mem_filter.mp hd).2)).trans
      (mul_le_mul_of_nonneg_right hK hT)
  · intro X u hX hXx hu huL D2
    exact (D.rankin_bound r' hr X u hX hXx hu huL D2 (fun d hd => (Finset.mem_filter.mp hd).2)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le) hT)
  · intro γ hγ0 hγ V hV hVsum D3
    exact (D.avoid_bound r' hr γ hγ0 hγ V D3
      (fun p hp => ⟨(hV p hp).1, (hV p hp).2.1, (hV p hp).2.2.1⟩)
      hVsum (fun d hd => (Finset.mem_filter.mp hd).2)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le) hT)

end KcSmooth
