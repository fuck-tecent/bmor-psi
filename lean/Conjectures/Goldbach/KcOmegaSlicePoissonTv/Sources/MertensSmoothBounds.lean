import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.MertensSmoothFiniteBound

-- Source: KcOmegaMertensSmooth.Geometry by aaronzhu-dev.
section
open Finset Real Filter
open scoped BigOperators Topology

noncomputable section
namespace KcSmooth

def primes (y : ℝ) : Finset ℕ := (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime

lemma mem_primes {p : ℕ} {y : ℝ} : p ∈ primes y ↔ Nat.Prime p ∧ (p : ℝ) ≤ y := by
  simp only [primes, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro ⟨⟨hp1, hpy⟩, hp⟩
    exact ⟨hp, (Nat.le_floor_iff' hp.ne_zero).mp hpy⟩
  · intro ⟨hp, hpy⟩
    exact ⟨⟨by have := hp.two_le; omega, Nat.le_floor hpy⟩, hp⟩

lemma primes_prime (y : ℝ) : ∀ p ∈ primes y, Nat.Prime p := fun _ hp => (mem_primes.mp hp).1

lemma two_mem_primes {y : ℝ} (hy : 2 ≤ y) : 2 ∈ primes y := mem_primes.mpr ⟨Nat.prime_two, hy⟩

lemma primeFactors_primes {d : ℕ} {y : ℝ} (h : ∀ p ∈ d.primeFactors, (p : ℝ) ≤ y) :
    ∀ p ∈ d.primeFactors, p ∈ primes y :=
  fun p hp => mem_primes.mpr ⟨Nat.prime_of_mem_primeFactors hp, h p hp⟩

lemma prime_next (R : ℝ) :
    let P := sInf {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)}
    Nat.Prime P ∧ R < (P : ℝ) := by
  have hne : Set.Nonempty {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)} := by
    obtain ⟨p, hp, hpn⟩ := Nat.exists_infinite_primes (⌈max 0 R⌉₊+1)
    refine ⟨p, hpn, ?_⟩
    have hc := Nat.le_ceil (max 0 R)
    have hcr : (⌈max 0 R⌉₊ : ℝ)+1 ≤ p := by exact_mod_cast hp
    linarith [le_max_right 0 R]
  exact Nat.sInf_mem hne

lemma tp_nonzero_not_dvd {b : ℤ} {p : ℕ} (hp : Nat.Prime p) (htp : tp b p ≠ 0) :
    ¬ ((p : ℤ) ∣ b) := by
  by_cases hp2 : p = 2
  · subst hp2
    by_contra h
    have he : Even b := even_iff_two_dvd.mpr h
    have ho : ¬ Odd b := Int.not_odd_iff_even.mpr he
    simp [tp, ho] at htp
  · by_contra hd
    have hp3 : 2 < p := by have := hp.two_le; omega
    simp [tp, hp2, hd] at htp

lemma next_le_of_tp {b : ℤ} {p : ℕ} {R : ℝ}
    (hsmall : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R → (p : ℤ) ∣ b)
    (hp : Nat.Prime p) (htp : tp b p ≠ 0) :
    ((sInf {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)} : ℕ) : ℝ) ≤ p := by
  have hnd := tp_nonzero_not_dvd hp htp
  have hR : R < (p : ℝ) := lt_of_not_ge (fun h => hnd (hsmall p hp h))
  exact_mod_cast Nat.sInf_le (show p ∈ {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)} from ⟨hp, hR⟩)

lemma rankin_geometry (x X u : ℝ) (hx : 16 ≤ x)
    (hX : x^(1/2 : ℝ) ≤ X) (hXx : X ≤ 3*x)
    (hu : 2 ≤ u) (huL : u ≤ (Real.log x)^(1/2 : ℝ)) :
    let y := X^(1/u)
    let a := u / Real.log X
    2 ≤ y ∧ y ≤ x ∧ 0 ≤ a ∧ a ≤ 2/Real.sqrt (Real.log x) ∧
      (∀ p ∈ primes y, a * Real.log (p : ℝ) ≤ 1) ∧
      (∀ d : ℕ, 1 ≤ d → X^(1-1/u) ≤ (d : ℝ) →
        Real.exp (u-1) ≤ ∏ p ∈ d.primeFactors, rankin a p ^ d.factorization p) := by
  intro y a
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hsqrt : (Real.log x)^(1/2 : ℝ) = Real.sqrt (Real.log x) := Real.sqrt_eq_rpow _ |>.symm
  have hX0 : 0 < X := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hX
  have hlogX : (1/2 : ℝ)*Real.log x ≤ Real.log X := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hX
    rw [Real.log_rpow hx0] at h
    linarith
  have hlogX0 : 0 < Real.log X := by linarith
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hlogX0.le
  have haL : a ≤ 2/Real.sqrt (Real.log x) := by
    dsimp [a]
    rw [div_le_div_iff₀ hlogX0 (Real.sqrt_pos.mpr hL)]
    have hs : (Real.sqrt (Real.log x))^2 = Real.log x := Real.sq_sqrt hL.le
    rw [hsqrt] at huL
    nlinarith [mul_le_mul_of_nonneg_right huL (Real.sqrt_nonneg (Real.log x))]
  have hy2 : 2 ≤ y := by
    have hs : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr hL
    have hlog2 : Real.log 2 < (1 : ℝ) := by
      exact Real.log_two_lt_d9.trans (by norm_num)
    have hL4 : 4 ≤ Real.log x := by
      rw [hsqrt] at huL
      nlinarith [Real.sq_sqrt hL.le]
    apply (Real.log_le_log_iff (by norm_num) (Real.rpow_pos_of_pos hX0 _)).mp
    rw [Real.log_rpow hX0]
    have hdiv : 1 ≤ (1/u)*Real.log X := by
      rw [one_div_mul_eq_div, le_div_iff₀ (by linarith : 0 < u)]
      rw [hsqrt] at huL
      nlinarith [Real.sq_sqrt hL.le]
    linarith
  have hyx : y ≤ x := by
    have hXu : X^(1/u) ≤ X^(1/2 : ℝ) := Real.rpow_le_rpow_of_exponent_le
      (by rw [← Real.log_nonneg_iff hX0]; linarith) (one_div_le_one_div_of_le (by norm_num) hu)
    have hsq : X^(1/2 : ℝ) ≤ x := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_iff).mpr ⟨hx0.le, by nlinarith⟩
    exact hXu.trans hsq
  refine ⟨hy2, hyx, ha0, haL, ?_, ?_⟩
  · intro p hp
    have hlogp := Real.log_le_log (by exact_mod_cast (primes_prime y p hp).pos) (mem_primes.mp hp).2
    have hlogy : Real.log y = (1/u)*Real.log X := Real.log_rpow hX0 _
    have hmul := mul_le_mul_of_nonneg_left hlogp ha0
    have he : a*Real.log y = 1 := by rw [hlogy]; dsimp [a]; field_simp
    linarith
  · intro d hd hD
    have h := rankin_large a X (1-1/u) d hd ha0 hX0 hD
    have he : a*(1-1/u)*Real.log X = u-1 := by dsimp [a]; field_simp <;> ring
    rwa [he] at h

end KcSmooth

end

-- Source: KcOmegaMertensSmooth.Bounds by aaronzhu-dev.
section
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

end
