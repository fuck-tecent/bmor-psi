import Conjectures.Erdos.Oai14Beal.CyclicPart03
import Conjectures.Erdos.Oai14Beal.SpectralBoundPart01
import Conjectures.Erdos.Oai14Catalan.CtRates
import Conjectures.MathEncyclopedia.LebesgueNagellOddPrime.Basics

noncomputable section

namespace LebesgueNagellOddPrime

namespace Height

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber OAI.NumberTheory.Beal.Cyclic.Shape
open CatalanFour

private lemma split_jets_zero {l : Nat.Primes} {U V : PadicAlgCl l.val} {u v m : ℝ}
    (bu : JBound U 0 0) (bv : JBound V 0 0)
    (vu : VExact l.val U u) (vv : VExact l.val V v)
    (sum : u + v = m) (cop : min u v = 0) (prod : JExact (U * V) m (m - 1)) :
    JExact U u (u - 1) := by
  rcases min_choice u v with e | e
  · exact (bu.exact vu).mono (by linarith only [cop, e])
  · have h : v = 0 := e.symm.trans cop
    have j := prod.div_loss ((bv.exact vv).mono (show v - 1 ≤ 0 by linarith only [h]))
    rwa [mul_div_cancel_right₀ _ vv.ne, show m - v = u by linarith only [sum]] at j

private lemma jexact_two_odd {l : Nat.Primes} (hl2 : l.val ≠ 2) :
    JExact (2 : PadicAlgCl l.val) 0 0 := by
  have hv : VExact l.val (2 : PadicAlgCl l.val) 0 := by
    have h := VExact.prime (p := l.val) Nat.prime_two
    simpa [hl2] using h
  exact (JBound.natCast 2).exact hv

private lemma jexact_two_at_two {l : Nat.Primes} (hl2 : l.val = 2) :
    JExact (2 : PadicAlgCl l.val) 1 0 := by
  have hv : VExact l.val (2 : PadicAlgCl l.val) 1 := by
    have h := VExact.prime (p := l.val) Nat.prime_two
    simpa [hl2] using h
  exact (JBound.natCast 2).exact hv

private lemma jexact_sqrt2_odd {l : Nat.Primes} (hl2 : l.val ≠ 2)
    {s : PadicAlgCl l.val} (hs : s ^ 2 = 2) :
    JExact s 0 0 := by
  have h2 := jexact_two_odd hl2
  have hs2 : JExact (s ^ 2) 0 (0 - 0) := by rw [sub_zero, hs]; exact h2
  have h := hs2.of_pow h2.val
  simpa using h

private lemma jexact_sqrt2_at_two {l : Nat.Primes} (hl2 : l.val = 2)
    {s : PadicAlgCl l.val} (hs : s ^ 2 = 2) :
    JExact s (1 / 2) (-(3 / 2)) := by
  have h2 := jexact_two_at_two hl2
  have hs2 : JExact (s ^ 2) 1 (1 - 1) := by rw [sub_self, hs]; exact h2
  have h := hs2.of_pow h2.val
  have heq1 : (1 : ℝ) / (2 : ℕ) = 1 / 2 := by norm_num
  have heq2 : (1 / 2 : ℝ) - 1 - 1 = -(3 / 2) := by norm_num
  rwa [heq1, heq2] at h

private lemma jexact_odd_int_at_two {l : Nat.Primes} (hl2 : l.val = 2)
    {x : ℤ} (hodd : Odd x) :
    JExact (x : PadicAlgCl l.val) 0 0 := by
  have hx_ne : x ≠ 0 := by obtain ⟨k, rfl⟩ := hodd; omega
  have hndvd : ¬ 2 ∣ x.natAbs := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  have hv_nat : VExact l.val (x.natAbs : PadicAlgCl l.val) 0 := by
    have h1 := VExact.natCast (p := l.val) (Int.natAbs_ne_zero.mpr hx_ne)
    have hfac : x.natAbs.factorization l.val = 0 := by
      rw [hl2]
      exact Nat.factorization_eq_zero_of_not_dvd hndvd
    rw [← Nat.factorization_def x.natAbs l.property, hfac, Nat.cast_zero] at h1
    exact h1
  have hv : VExact l.val (x : PadicAlgCl l.val) 0 := by
    rcases Int.natAbs_eq x with h | h
    · have hc : (x : PadicAlgCl l.val) = (x.natAbs : PadicAlgCl l.val) := by
        simpa using congrArg (Int.cast (R := PadicAlgCl l.val)) h
      rwa [hc]
    · have hc : (x : PadicAlgCl l.val) = -(x.natAbs : PadicAlgCl l.val) := by
        simpa using congrArg (Int.cast (R := PadicAlgCl l.val)) h
      rw [hc]
      exact hv_nat.neg
  exact (JBound.intCast x).exact hv

private lemma local_at_two {l : Nat.Primes} (hl2 : l.val = 2)
    {x : ℤ} (hodd_x : Odd x) {s a b : PadicAlgCl l.val}
    (hs : s ^ 2 = 2) (ha : a ^ 2 = 2 * s) (hb : b ^ 2 = -((x : PadicAlgCl l.val) - s)) :
    Shape.square.Local l (21 / 8) (a / b) (-(21 / 8)) ∧ Shape.square.padMin a b = 0 := by
  have h2 := jexact_two_at_two hl2
  have hjs := jexact_sqrt2_at_two hl2 hs
  have hjx := jexact_odd_int_at_two hl2 hodd_x
  -- JExact (2*s) (3/2) (-1/2)
  have hjX : JExact (2 * s) (3 / 2) (-(1 / 2)) := by
    have h := h2.mul hjs
    have h1 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    have h2' : min (1 + -(3 / 2) : ℝ) (1 / 2 + 0) = -(1 / 2) := by norm_num
    rwa [h1, h2'] at h
  -- JExact (-(x - s)) 0 (-3/2)
  have hjY : JExact (-((x : PadicAlgCl l.val) - s)) 0 (-(3 / 2)) := by
    have h := hjx.sub_of_lt hjs.bound (by norm_num : (0 : ℝ) < 1 / 2)
    have hmin : min (0 : ℝ) (-(3 / 2)) = -(3 / 2) := by norm_num
    rw [hmin] at h
    exact h.neg
  -- JExact (2*s / -(x - s)) (3/2) (-1/2) = (3/2 - 2)
  have hjQ : JExact ((a / b) ^ 2) (3 / 2) (3 / 2 - 2) := by
    rw [div_pow, ha, hb]
    have h := hjX.div hjY
    have h1 : (3 / 2 : ℝ) - 0 = 3 / 2 := by norm_num
    have h2' : min ((3 / 2 : ℝ) + (-(3 / 2) - 2 * 0)) (-0 + -(1 / 2)) = 3 / 2 - 2 := by norm_num
    rwa [h1, h2'] at h
  -- Take square root via JExact.of_pow
  have hjr : JExact (a / b) (3 / 4) (3 / 4 - 3) := by
    have h := hjQ.of_pow h2.val
    have h1 : (3 / 2 : ℝ) / (2 : ℕ) = 3 / 4 := by norm_num
    have h2' : (3 / 4 : ℝ) - 2 - 1 = 3 / 4 - 3 := by norm_num
    rwa [h1, h2'] at h
  -- Local.inactive with m = 3/4, D = 3
  have hloc : Shape.square.Local l (21 / 8) (a / b) (-(21 / 8)) := by
    refine Shape.Local.inactive hjr (by norm_num : (0 : ℝ) ≤ 3) ?_
    simp only [Shape.vd, Shape.wild, Shape.n, hl2, ↓reduceIte]
    norm_num
  -- padMin a b = 0
  have hva : VExact l.val a (3 / 4) := by
    have ha2 : VExact l.val (a ^ 2) (3 / 2) := by rw [ha]; exact hjX.val
    have h := ha2.of_pow (by decide)
    have h1 : (3 / 2 : ℝ) / (2 : ℕ) = 3 / 4 := by norm_num
    rwa [h1] at h
  have hvb : VExact l.val b 0 := by
    have hb2 : VExact l.val (b ^ 2) 0 := by rw [hb]; exact hjY.val
    have h := hb2.of_pow (by decide)
    have h1 : (0 : ℝ) / (2 : ℕ) = 0 := by norm_num
    rwa [h1] at h
  have hpm : Shape.square.padMin a b = 0 := by
    rw [Shape.padMin, hva.padVal, hvb.padVal]
    norm_num
  exact ⟨hloc, hpm⟩

private lemma local_at_odd {p : ℕ} {l : Nat.Primes} (hl2 : l.val ≠ 2)
    (hp : p.Prime) (h5 : 5 ≤ p)
    {x : ℤ} {y : ℕ} (hy_pos : 0 < y) (heq : x ^ 2 - 2 = (y : ℤ) ^ p)
    {s : PadicAlgCl l.val} (hs : s ^ 2 = 2) :
    four.Input (order p) (slope p) (2 * s) (-((x : PadicAlgCl l.val) - s))
      (slope p * padVal ((x : PadicAlgCl l.val) + s)) ∧
    padVal ((x : PadicAlgCl l.val) + s) + padVal ((x : PadicAlgCl l.val) - s) =
      ((y ^ p).factorization l.val : ℝ) := by
  have h2 := jexact_two_odd hl2
  have hjs := jexact_sqrt2_odd hl2 hs
  have hjX : JExact (2 * s) 0 0 := by
    simpa using h2.mul hjs
  let U : PadicAlgCl l.val := (x : PadicAlgCl l.val) + s
  let V : PadicAlgCl l.val := (x : PadicAlgCl l.val) - s
  have hbu : JBound U 0 0 := (JBound.intCast x).add hjs.bound
  have hbv : JBound V 0 0 := (JBound.intCast x).sub hjs.bound
  have hdiff : U - V = 2 * s := by dsimp [U, V]; ring
  have hprod_eq : U * V = ((y ^ p : ℕ) : PadicAlgCl l.val) := by
    dsimp [U, V]
    have h1 : ((x : PadicAlgCl l.val) + s) * ((x : PadicAlgCl l.val) - s) =
        (x : PadicAlgCl l.val) ^ 2 - 2 := by
      linear_combination -hs
    rw [h1]
    have hcast : ((x : ℤ) ^ 2 - 2 : ℤ) = ((y ^ p : ℕ) : ℤ) := by push_cast; exact heq
    have h2' := congrArg (Int.cast (R := PadicAlgCl l.val)) hcast
    simpa using h2'
  have hprod : JExact (U * V) ((y ^ p).factorization l.val : ℝ) (((y ^ p).factorization l.val : ℝ) - 1) := by
    rw [hprod_eq, Nat.factorization_def (y ^ p) l.property]
    exact JExact.natCast (pow_pos hy_pos p).ne'
  have hUn : U ≠ 0 := left_ne_zero_of_mul hprod.val.ne
  have hVn : V ≠ 0 := right_ne_zero_of_mul hprod.val.ne
  have hvu := vExact_padVal hUn
  have hvv := vExact_padVal hVn
  have hsum : padVal U + padVal V = ((y ^ p).factorization l.val : ℝ) :=
    (hvu.mul hvv).unique hprod.val
  have hnu : 0 ≤ padVal U := hvu.bound_iff.mp hbu.val
  have hnv : 0 ≤ padVal V := hvv.bound_iff.mp hbv.val
  have hcop : min (padVal U) (padVal V) = 0 := by
    refine le_antisymm ?_ (le_min hnu hnv)
    have hb := hvu.bound.sub_min hvv.bound
    rw [hdiff] at hb
    exact hjX.val.bound_iff.mp hb
  have hju := split_jets_zero hbu hbv hvu hvv hsum hcop hprod
  have hjv := split_jets_zero hbv hbu hvv hvu ((add_comm _ _).trans hsum)
    ((min_comm _ _).trans hcop) ((mul_comm U V) ▸ hprod)
  have hm_large : ((y ^ p).factorization l.val : ℝ) = 0 ∨ (order p : ℝ) ≤ ((y ^ p).factorization l.val : ℝ) := by
    by_cases hd : l.val ∣ y ^ p
    · right
      have hdy : l.val ∣ y := l.property.dvd_of_dvd_pow hd
      have h1 : 1 ≤ y.factorization l.val :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
          (Nat.Prime.mem_primeFactors l.property hdy hy_pos.ne'))
      have hfac : p ≤ (y ^ p).factorization l.val := by
        rw [Nat.factorization_pow]
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        nlinarith
      have hord := (CatalanFour.range hp h5).2
      exact_mod_cast le_trans hord hfac
    · left
      rw [Nat.factorization_eq_zero_of_not_dvd hd, Nat.cast_zero]
  have hU_or_V : padVal U = 0 ∨ padVal V = 0 := by
    rcases min_choice (padVal U) (padVal V) with h | h
    · exact Or.inl (h.symm.trans hcop)
    · exact Or.inr (h.symm.trans hcop)
  have hpaysX : four.Pays (2 * s) 0 0 := by
    refine ⟨le_rfl, hjX.mono (by norm_num), ?_⟩
    rw [d_four]
    simpa using hjX
  have hpaysY : four.Pays (-V) (padVal V) 0 := by
    refine ⟨hnv, hjv.neg, ?_⟩
    rw [d_four]
    rcases hU_or_V with hU0 | hV0
    · rcases hm_large with hm0 | hmge
      · have hV0 : padVal V = 0 := by linarith
        rw [hV0] at hvv ⊢
        simpa using (hbv.neg.exact hvv.neg)
      · have hord5 : (5 : ℝ) ≤ order p := by exact_mod_cast (CatalanFour.range hp h5).1
        have hV4 : 4 ≤ padVal V := by linarith
        exact hjv.neg.mono (by linarith)
    · rw [hV0] at hvv ⊢
      simpa using (hbv.neg.exact hvv.neg)
  have hht : JExact (2 * s - (-V)) (padVal U) (padVal U - 1) := by
    have : 2 * s - (-V) = U := by rw [← hdiff]; ring
    rw [this]
    exact hju
  have hhm : padVal U = 0 ∨ (order p : ℝ) ≤ padVal U := by
    rcases hU_or_V with hU0 | hV0
    · exact Or.inl hU0
    · rwa [show padVal U = ((y ^ p).factorization l.val : ℝ) by linarith]
  refine ⟨.mk hpaysX hpaysY (by simp [hnv]) hht hhm le_rfl (by linarith), hsum⟩

private lemma arch_bound {p : ℕ} (h5 : 5 ≤ p) {x : ℤ} {y : ℕ} (hy7 : 7 ≤ y)
    (heq : x ^ 2 - 2 = (y : ℤ) ^ p) (σ : Qbar →+* ℂ)
    {s a b : Qbar} (hs : s ^ 2 = 2) (ha : a ^ 2 = 2 * s) (hb : b ^ 2 = -((x : Qbar) - s)) :
    Real.log (‖σ a‖ ^ ((2 : ℝ) / (Shape.square.n : ℝ)) + ‖σ b‖ ^ ((2 : ℝ) / (Shape.square.n : ℝ))) ≤
      max 9 ((p : ℝ) * Real.log (y : ℝ) / 4 + 3 / 10) := by
  apply le_trans _ (le_max_right _ _)
  have hexp : (2 : ℝ) / (Shape.square.n : ℝ) = 1 := by simp [Shape.n]
  rw [hexp, Real.rpow_one, Real.rpow_one]
  -- Bound ‖σ s‖ = sqrt 2
  have hns : ‖σ s‖ = Real.sqrt 2 := by
    have h1 : ‖σ s‖ ^ 2 = 2 := by
      have := congrArg (fun z : Qbar => ‖σ z‖) hs
      simp only [map_pow, map_ofNat, norm_pow, Complex.norm_ofNat] at this
      exact this
    have := congrArg Real.sqrt h1
    rw [Real.sqrt_sq (norm_nonneg _)] at this
    exact this
  -- Bound ‖σ a‖^2 = 2 * sqrt 2 < 283/100, so ‖σ a‖ < 17/10
  have hna : ‖σ a‖ ≤ 17 / 10 := by
    have h1 : ‖σ a‖ ^ 2 = 2 * Real.sqrt 2 := by
      have := congrArg (fun z : Qbar => ‖σ z‖) ha
      simp only [map_pow, map_mul, map_ofNat, norm_pow, norm_mul, Complex.norm_ofNat, hns] at this
      exact this
    have hs2 : Real.sqrt 2 < 142 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith [norm_nonneg (σ a)]
  -- Bound ‖σ b‖^2 <= x.natAbs + sqrt 2
  let T : ℝ := ((y : ℝ) ^ p)
  have hT_ge : (16807 : ℝ) ≤ T := by
    dsimp only [T]
    calc (16807 : ℝ) = 7 ^ 5 := by norm_num
      _ ≤ (y : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hy7) 5
      _ ≤ (y : ℝ) ^ p := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ y by omega)) h5
  have hT_pos : 0 < T := by linarith
  have hsqT_ge : (129 : ℝ) ≤ Real.sqrt T := by
    rw [Real.le_sqrt (by norm_num) hT_pos.le]; norm_num; linarith
  have hqT_ge : (11 : ℝ) ≤ Real.sqrt (Real.sqrt T) := by
    rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg T)]; norm_num; linarith
  have hnx : ‖(x : ℂ)‖ ≤ Real.sqrt T + 1 / 100 := by
    have hx_sq : ‖(x : ℂ)‖ ^ 2 = T + 2 := by
      have h1 : (x : ℝ) ^ 2 = T + 2 := by
        dsimp only [T]
        have := congrArg (Int.cast (R := ℝ)) heq
        push_cast at this
        linarith
      rw [Complex.norm_intCast, sq_abs]
      exact h1
    have h2 : (Real.sqrt T + 1 / 100) ^ 2 = T + (2 / 100) * Real.sqrt T + 1 / 10000 := by
      rw [add_sq, Real.sq_sqrt hT_pos.le]; ring
    nlinarith [norm_nonneg (x : ℂ)]
  have hnb_sq : ‖σ b‖ ^ 2 ≤ (102 / 100) * Real.sqrt T := by
    have h1 : ‖σ b‖ ^ 2 = ‖(x : ℂ) - σ s‖ := by
      have := congrArg (fun z : Qbar => ‖σ z‖) hb
      simp only [map_pow, map_neg, map_sub, map_intCast, norm_pow, norm_neg] at this
      exact this
    have htri : ‖(x : ℂ) - σ s‖ ≤ ‖(x : ℂ)‖ + ‖σ s‖ := norm_sub_le _ _
    have hs2 : Real.sqrt 2 < 142 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith [hns]
  have hnb : ‖σ b‖ ≤ (101 / 100) * Real.sqrt (Real.sqrt T) := by
    have hsq : ((101 / 100) * Real.sqrt (Real.sqrt T)) ^ 2 = (10201 / 10000) * Real.sqrt T := by
      rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg T)]; norm_num
    nlinarith [norm_nonneg (σ b), Real.sqrt_nonneg (Real.sqrt T)]
  have hsum : ‖σ a‖ + ‖σ b‖ ≤ Real.exp (3 / 10) * Real.sqrt (Real.sqrt T) := by
    have hexp3 : (13 / 10 : ℝ) ≤ Real.exp (3 / 10) := by
      have := Real.add_one_le_exp (3 / 10 : ℝ)
      linarith
    have hna2 : ‖σ a‖ ≤ (17 / 100) * Real.sqrt (Real.sqrt T) := by nlinarith
    nlinarith
  have hpos_sum : 0 < ‖σ a‖ + ‖σ b‖ := by
    have h1 : 0 < ‖σ a‖ := by
      have hsq : ‖σ a‖ ^ 2 = 2 * Real.sqrt 2 := by
        have := congrArg (fun z : Qbar => ‖σ z‖) ha
        simp only [map_pow, map_mul, map_ofNat, norm_pow, norm_mul, Complex.norm_ofNat, hns] at this
        exact this
      have hpos2 : 0 < 2 * Real.sqrt 2 := by positivity
      nlinarith [norm_nonneg (σ a)]
    linarith [norm_nonneg (σ b)]
  have hlog_le : Real.log (‖σ a‖ + ‖σ b‖) ≤ Real.log (Real.exp (3 / 10) * Real.sqrt (Real.sqrt T)) :=
    Real.log_le_log hpos_sum hsum
  have hlog_rhs : Real.log (Real.exp (3 / 10) * Real.sqrt (Real.sqrt T)) =
      (p : ℝ) * Real.log (y : ℝ) / 4 + 3 / 10 := by
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_sqrt (Real.sqrt_nonneg T), Real.log_sqrt hT_pos.le]
    dsimp only [T]
    rw [Real.log_pow]
    ring
  linarith

private lemma main_log_ineq {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    {x : ℤ} {y : ℕ} (hy7 : 7 ≤ y) (hodd_x : Odd x) (hodd_y : Odd y)
    (heq : x ^ 2 - 2 = (y : ℤ) ^ p) :
    (slope p / 2) * ((p : ℝ) * Real.log (y : ℝ)) - (21 / 8) * Real.log 2 ≤
      max 9 ((p : ℝ) * Real.log (y : ℝ) / 4 + 3 / 10) + 2.020 := by
  classical
  have global : Global Shape.Local := global_of_spectral @Spectral.inequality localBridge
  have hy_pos : 0 < y := by omega
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (2 : Qbar) (by decide : 0 < 2)
  let S (b : Bool) : Qbar := bif b then s else -s
  have hS_sq (b : Bool) : S b ^ 2 = 2 := by
    cases b <;> simp [S, hs]
  let X (b : Bool) : Qbar := 2 * S b
  let Y (b : Bool) : Qbar := -((x : Qbar) - S b)
  have hprod_Q (b : Bool) : ((x : Qbar) + S b) * ((x : Qbar) - S b) = ((y ^ p : ℕ) : Qbar) := by
    have h1 : ((x : Qbar) + S b) * ((x : Qbar) - S b) = (x : Qbar) ^ 2 - 2 := by
      linear_combination -(hS_sq b)
    rw [h1]
    have hcast : ((x : ℤ) ^ 2 - 2 : ℤ) = ((y ^ p : ℕ) : ℤ) := by push_cast; exact heq
    have h2 := congrArg (Int.cast (R := Qbar)) hcast
    simpa using h2
  have hprod_ne (b : Bool) : ((x : Qbar) + S b) * ((x : Qbar) - S b) ≠ 0 := by
    rw [hprod_Q b]
    exact_mod_cast (pow_pos hy_pos p).ne'
  have hX_ne (b : Bool) : X b ≠ 0 := by
    intro h0
    have h1 : (X b) ^ 2 = 8 := by dsimp [X]; rw [mul_pow, hS_sq b]; norm_num
    rw [h0] at h1
    norm_num at h1
  have hY_ne (b : Bool) : Y b ≠ 0 :=
    neg_ne_zero.mpr (right_ne_zero_of_mul (hprod_ne b))
  have hXY_ne (b : Bool) : X b ≠ Y b := by
    intro h
    apply left_ne_zero_of_mul (hprod_ne b)
    have hsub : X b - Y b = (x : Qbar) + S b := by dsimp [X, Y]; ring
    rw [← hsub, h, sub_self]
  -- Choose square roots
  choose a0 ha0 using fun b : Bool => IsAlgClosed.exists_pow_nat_eq (X b) (by decide : 0 < 2)
  choose b0 hb0 using fun b : Bool => IsAlgClosed.exists_pow_nat_eq (Y b) (by decide : 0 < 2)
  let a (i : Bool × Bool) : Qbar := bif i.2 then a0 i.1 else -(a0 i.1)
  let b (i : Bool × Bool) : Qbar := b0 i.1
  have ha_sq (i : Bool × Bool) : a i ^ 2 = X i.1 := by
    cases i.2 <;> simp [a, ha0]
  have hb_sq (i : Bool × Bool) : b i ^ 2 = Y i.1 := hb0 i.1
  -- Envelope R
  obtain ⟨w, hw⟩ := Shape.square.exists_root Qbar
  let T0 : Finset Qbar := Finset.univ.biUnion fun c : Bool => Polynomial.nthRootsFinset 2 (X c / Y c)
  let R : Finset Qbar := T0 ∪ T0.image Inv.inv
  have hmemT0 (r : Qbar) : r ∈ T0 ↔ ∃ c : Bool, r ^ 2 = X c / Y c := by
    simp [T0, Polynomial.mem_nthRootsFinset (by decide : 0 < 2)]
    exact or_comm
  have hOK_T0 (r : Qbar) (hr : r ∈ T0) : r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1 := by
    obtain ⟨c, hc⟩ := (hmemT0 r).mp hr
    have heq' := (div_eq_iff (hY_ne c)).mp hc.symm
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · exact hX_ne c (by simpa using heq')
    · exact hXY_ne c (by simpa using heq')
    · exact hXY_ne c (by simpa using heq')
  have hOK (r : Qbar) (hr : r ∈ R) : r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1 := by
    simp only [R, Finset.mem_union, Finset.mem_image] at hr
    rcases hr with h | ⟨r, h, rfl⟩
    · exact hOK_T0 r h
    · obtain ⟨h0, h1, hm1⟩ := hOK_T0 r h
      exact ⟨inv_ne_zero h0, fun e => h1 (by simpa using congrArg Inv.inv e),
             fun e => hm1 (by simpa using congrArg Inv.inv e)⟩
  have hmap_S (σ : Qbar →+* Qbar) (c : Bool) : ∃ c' : Bool, σ (S c) = S c' := by
    have hsq : σ (S c) ^ 2 = s ^ 2 := by
      rw [← map_pow, hS_sq c, map_ofNat, hs]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact ⟨true, by simpa [S] using h⟩
    · exact ⟨false, by simpa [S] using h⟩
  have hstable : inverseStable w R := by
    intro r hr σ
    have hmapT0 (z : Qbar) (hz : z ∈ T0) : σ z ∈ T0 := by
      obtain ⟨c, hc⟩ := (hmemT0 z).mp hz
      obtain ⟨c', hc'⟩ := hmap_S σ c
      rw [hmemT0]
      refine ⟨c', ?_⟩
      rw [← map_pow, hc]
      simp only [X, Y, map_div₀, map_mul, map_ofNat, map_neg, map_sub, map_intCast, hc']
    simp only [R, Finset.mem_union, Finset.mem_image] at hr ⊢
    rcases hr with h | ⟨z, h, rfl⟩
    · exact ⟨fun _ => Or.inl (hmapT0 r h), fun _ => Or.inr ⟨σ r, hmapT0 r h, rfl⟩⟩
    · rw [map_inv₀, inv_inv]
      exact ⟨fun _ => Or.inr ⟨σ z, hmapT0 z h, rfl⟩, fun _ => Or.inl (hmapT0 z h)⟩
  have hab_R (i : Bool × Bool) : a i / b i ∈ R := by
    apply Finset.mem_union_left
    rw [hmemT0]
    exact ⟨i.1, by rw [div_pow, ha_sq, hb_sq]⟩
  have hR_card : R.card ≤ 8 := by
    have hT0_card : T0.card ≤ 4 := by
      calc T0.card ≤ ∑ _c ∈ (Finset.univ : Finset Bool), (Polynomial.nthRootsFinset 2 (X _c / Y _c)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ (Finset.univ : Finset Bool), 2 :=
            Finset.sum_le_sum fun _ _ => (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
        _ = 4 := by decide
    calc R.card ≤ T0.card + (T0.image Inv.inv).card := Finset.card_union_le _ _
      _ ≤ T0.card + T0.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ 8 := by omega
  -- Define g and cap
  let g : Nat.Primes → ℝ := fun l =>
    (slope p / 2) * ((y ^ p).factorization l.val : ℝ) - (if l.val = 2 then 21 / 8 else 0)
  let cap : Nat.Primes → ℝ := fun _ => 0
  have hg_sum : HasPrimeSum g ((slope p / 2) * Real.log (y ^ p : ℕ) - (21 / 8) * Real.log 2) :=
    ((HasPrimeSum.factorization (y ^ p)).const_mul (slope p / 2)).sub
      (by simpa only [Nat.cast_ofNat] using HasPrimeSum.single Nat.prime_two (21 / 8))
  let A : ℝ := max 9 ((p : ℝ) * Real.log (y : ℝ) / 4 + 3 / 10)
  have hglobal := global Shape.square w R a b (21 / 8) A g cap hw hstable hOK hab_R
    (by norm_num : (1 : ℝ) < 21 / 8) hg_sum.fin HasPrimeSum.zero.fin
    (fun i σ => arch_bound h5 hy7 heq σ (hS_sq i.1) (ha_sq i) (hb_sq i))
    (fun l σ => by
      by_cases hl2 : l.val = 2
      · refine ⟨fun _ => -(21 / 8), fun i => ?_, ?_⟩
        · have hs' : σ (S i.1) ^ 2 = 2 := by rw [← map_pow, hS_sq i.1, map_ofNat]
          have ha' : σ (a i) ^ 2 = 2 * σ (S i.1) := by rw [← map_pow, ha_sq i]; simp [X, map_ofNat]
          have hb' : σ (b i) ^ 2 = -((x : PadicAlgCl l.val) - σ (S i.1)) := by
            rw [← map_pow, hb_sq i]; simp [Y]
          have hloc := local_at_two hl2 hodd_x hs' ha' hb'
          exact ⟨hloc.1, by simp [cap, hloc.2]⟩
        · have hfac2 : (y ^ p).factorization l.val = 0 := by
            rw [hl2]
            apply Nat.factorization_eq_zero_of_not_dvd
            intro h2
            have h2y : 2 ∣ y := Nat.prime_two.dvd_of_dvd_pow h2
            obtain ⟨k, hk⟩ := hodd_y
            omega
          have hpm_all (i : Bool × Bool) : Shape.square.padMin (σ (a i)) (σ (b i)) = 0 := by
            have hs' : σ (S i.1) ^ 2 = 2 := by rw [← map_pow, hS_sq i.1, map_ofNat]
            have ha' : σ (a i) ^ 2 = 2 * σ (S i.1) := by rw [← map_pow, ha_sq i]; simp [X, map_ofNat]
            have hb' : σ (b i) ^ 2 = -((x : PadicAlgCl l.val) - σ (S i.1)) := by
              rw [← map_pow, hb_sq i]; simp [Y]
            exact (local_at_two hl2 hodd_x hs' ha' hb').2
          have hg2 : g l = -(21 / 8) := by
            dsimp only [g]
            rw [hfac2]
            simp [hl2]
          rw [hg2]
          simp [hpm_all]
      · -- l.val ≠ 2: use Fiber.Input.gain for each c : Bool
        have hpair (c : Bool) :
            ∃ f1 f2 : ℝ,
              Shape.square.Local l (21 / 8) (σ (a (c, true)) / σ (b (c, true))) f1 ∧
              Shape.square.Local l (21 / 8) (σ (a (c, false)) / σ (b (c, false))) f2 ∧
              Shape.square.padMin (σ (a (c, true))) (σ (b (c, true))) = 0 ∧
              Shape.square.padMin (σ (a (c, false))) (σ (b (c, false))) = 0 ∧
              2 * (CatalanFour.slope p * padVal ((x : PadicAlgCl l.val) + σ (S c))) ≤ f1 + f2 := by
          have hs' : σ (S c) ^ 2 = 2 := by rw [← map_pow, hS_sq c, map_ofNat]
          have hinp := (local_at_odd hl2 hp h5 hy_pos heq hs').1
          have hrat : (σ (a (c, true)) / σ (b (c, true))) ^ four.k =
              (2 * σ (S c)) / (-((x : PadicAlgCl l.val) - σ (S c))) := by
            have hk2 : four.k = 2 := rfl
            rw [hk2, div_pow, ← map_pow, ← map_pow, ha_sq, hb_sq]
            simp [X, Y, map_ofNat]
          obtain ⟨f1, f2, hf1, hf2, hge⟩ := hinp.gain (CatalanFour.valid p) hrat
          have hmate : four.mate (σ (a (c, true)) / σ (b (c, true))) =
              σ (a (c, false)) / σ (b (c, false)) := by
            simp [Fiber.mate, a, b, neg_div]
          rw [hmate] at hf2
          have hloss0 : four.loss l.val = 0 := by
            simp [Fiber.loss, Fiber.s, Shape.vd, Shape.wild, Shape.n, hl2]
          rw [hloss0, sub_zero] at hge
          have hpm_t : Shape.square.padMin (σ (a (c, true))) (σ (b (c, true))) = 0 :=
            hinp.padMin (by show σ (a (c, true)) ^ 2 = _; rw [← map_pow, ha_sq]; simp [X, map_ofNat])
                        (by show σ (b (c, true)) ^ 2 = _; rw [← map_pow, hb_sq]; simp [Y])
          have hpm_f : Shape.square.padMin (σ (a (c, false))) (σ (b (c, false))) = 0 :=
            hinp.padMin (by show σ (a (c, false)) ^ 2 = _; rw [← map_pow, ha_sq]; simp [X, map_ofNat])
                        (by show σ (b (c, false)) ^ 2 = _; rw [← map_pow, hb_sq]; simp [Y])
          exact ⟨f1, f2, hf1, hf2, hpm_t, hpm_f, hge⟩
        choose f1 f2 hf1 hf2 hpmt hpmf hge using hpair
        refine ⟨fun i => bif i.2 then f1 i.1 else f2 i.1, fun i => ?_, ?_⟩
        · rcases i with ⟨c, b⟩
          cases b
          · exact ⟨hf2 c, by simp [cap, hpmf c]⟩
          · exact ⟨hf1 c, by simp [cap, hpmt c]⟩
        · have hsum_U : padVal ((x : PadicAlgCl l.val) + σ (S true)) +
              padVal ((x : PadicAlgCl l.val) + σ (S false)) = ((y ^ p).factorization l.val : ℝ) := by
            have hs' : σ (S true) ^ 2 = 2 := by rw [← map_pow, hS_sq true, map_ofNat]
            have h := (local_at_odd hl2 hp h5 hy_pos heq hs').2
            have hneg : σ (S false) = -σ (S true) := by simp [S]
            rw [hneg, ← sub_eq_add_neg]
            exact h
          rw [Fintype.sum_prod_type]
          simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, hpmt, hpmf, add_zero,
            Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, g, hl2,
            ↓reduceIte, sub_zero]
          have ht := hge true
          have hf := hge false
          have hmul := congrArg (fun z => 2 * CatalanFour.slope p * z) hsum_U
          linarith only [ht, hf, hmul])
    (by rw [HasPrimeSum.zero.eq, add_zero]; exact le_max_left _ _)
  rw [hg_sum.eq] at hglobal
  have hlog_yp : Real.log ((y ^ p : ℕ) : ℝ) = (p : ℝ) * Real.log (y : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  rw [hlog_yp] at hglobal
  -- Bound Shape.square.delta + max 0 (log (2 * R.card / 2) + budget (21/8)) <= 2.020
  have hexp_le : Shape.square.delta + max 0 (Real.log ((Shape.square.n : ℝ) * (R.card : ℝ) / 2) + budget (21 / 8)) ≤ 2.020 := by
    have hR_pos : 0 < R.card := Finset.card_pos.mpr ⟨_, hab_R (true, true)⟩
    have hR_pos_r : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast hR_pos
    have hlog_R : Real.log ((Shape.square.n : ℝ) * (R.card : ℝ) / 2) ≤ Real.log (four.d * (2 : ℕ)) := by
      apply Real.log_le_log (by rw [show (Shape.square.n : ℝ) = 2 by simp [Shape.n]]; positivity)
      rw [d_four]
      simp only [Shape.n, Nat.cast_ofNat]
      have : (R.card : ℝ) ≤ 8 := by exact_mod_cast hR_card
      linarith
    have hq_eq : (21 / 8 : ℝ) = four.q := by simp [Fiber.q]
    have hmax_le : max 0 (Real.log ((Shape.square.n : ℝ) * (R.card : ℝ) / 2) + budget (21 / 8)) ≤
        max 0 (Real.log (four.d * (2 : ℕ)) + budget four.q) := by
      rw [hq_eq]
      gcongr
    have hexp2 := CatalanFour.exp_two
    unfold Fiber.expense Fiber.totalLoss at hexp2
    simp only [Fiber.s, ↓reduceIte] at hexp2
    linarith
  linarith

private lemma nat_bound_of_plogy {p k ymax : ℕ} {y : ℕ} {C : ℝ}
    (hy_pos : 0 < y) (hplogy : (p : ℝ) * Real.log (y : ℝ) ≤ C)
    (hpow : 2 ^ k ≤ (ymax + 1) ^ p) (hC : C < (k : ℝ) * (693147 / 1000000 : ℝ)) :
    y ≤ ymax := by
  by_contra hgt
  push Not at hgt
  have hge : ymax + 1 ≤ y := hgt
  have h2le : (2 : ℝ) ^ k ≤ (y : ℝ) ^ p := by
    have h1 : (ymax + 1) ^ p ≤ y ^ p := Nat.pow_le_pow_left hge p
    exact_mod_cast le_trans hpow h1
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) h2le
  rw [Real.log_pow, Real.log_pow] at hlog
  have hlog2 : (693147 / 1000000 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have : C < (k : ℝ) * Real.log 2 := by
    by_cases hk0 : k = 0
    · exfalso; subst hk0; simp at hC
      have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_pos
      have hln : 0 ≤ Real.log (y : ℝ) := Real.log_nonneg hy1
      have hpnn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      nlinarith
    · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      nlinarith
  linarith

theorem bounds_ge_five {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    {x : ℤ} {y : ℤ} (heq : x ^ 2 - 2 = y ^ p) (hy7 : 7 ≤ y) (hodd_x : Odd x) (hodd_y : Odd y) :
    (p = 5 ∧ y ≤ 60000000000) ∨
    (p = 7 ∧ y ≤ 1200000) ∨
    (p = 11 ∧ y ≤ 3000) ∨
    (p = 13 ∧ y ≤ 900) ∨
    (p = 17 ∧ y ≤ 200) ∨
    (p = 19 ∧ y ≤ 120) ∨
    (p = 23 ∧ y ≤ 50) ∨
    (p = 29 ∧ y ≤ 25) ∨
    (p = 31 ∧ y ≤ 20) ∨
    (p = 37 ∧ y ≤ 15) ∨
    (p = 41 ∧ y ≤ 10) ∨
    (p = 43 ∧ y ≤ 10) := by
  let yn : ℕ := y.toNat
  have hyn_eq : (yn : ℤ) = y := Int.toNat_of_nonneg (by omega)
  have hyn7 : 7 ≤ yn := by omega
  have hyn_pos : 0 < yn := by omega
  have hodd_yn : Odd yn := by
    obtain ⟨k, hk⟩ := hodd_y
    exact ⟨k.toNat, by omega⟩
  have heq' : x ^ 2 - 2 = (yn : ℤ) ^ p := by rw [hyn_eq]; exact heq
  have hineq := main_log_ineq hp h5 hyn7 hodd_x hodd_yn heq'
  have hlog2_lt : Real.log 2 < 693148 / 1000000 := by linarith [Real.log_two_lt_d9]
  by_cases hp5 : p = 5
  · subst hp5
    have hsl : CatalanFour.slope 5 = 0.567 := by unfold CatalanFour.slope; norm_num
    rw [hsl] at hineq
    simp only [Nat.cast_ofNat] at hineq
    have hplogy : (5 : ℝ) * Real.log (yn : ℝ) ≤ 123.6 := by
      rcases max_choice (9 : ℝ) ((5 : ℝ) * Real.log (yn : ℝ) / 4 + 3 / 10) with h | h <;>
        rw [h] at hineq <;> linarith
    have hyn_le : yn ≤ 60000000000 :=
      nat_bound_of_plogy (k := 179) hyn_pos hplogy (by norm_num) (by norm_num)
    exact Or.inl ⟨rfl, by omega⟩
  by_cases hp7 : p = 7
  · subst hp7
    have hsl : CatalanFour.slope 7 = 0.585 := by unfold CatalanFour.slope; norm_num
    rw [hsl] at hineq
    simp only [Nat.cast_ofNat] at hineq
    have hplogy : (7 : ℝ) * Real.log (yn : ℝ) ≤ 97.5 := by
      rcases max_choice (9 : ℝ) ((7 : ℝ) * Real.log (yn : ℝ) / 4 + 3 / 10) with h | h <;>
        rw [h] at hineq <;> linarith
    have hyn_le : yn ≤ 1200000 :=
      nat_bound_of_plogy (k := 141) hyn_pos hplogy (by norm_num) (by norm_num)
    exact Or.inr (Or.inl ⟨rfl, by omega⟩)
  -- Now p >= 11
  have hsl : CatalanFour.slope p = 0.596 := by unfold CatalanFour.slope; simp [hp5, hp7]
  rw [hsl] at hineq
  have hplogy : (p : ℝ) * Real.log (yn : ℝ) ≤ 86.3 := by
    rcases max_choice (9 : ℝ) ((p : ℝ) * Real.log (yn : ℝ) / 4 + 3 / 10) with h | h <;>
      rw [h] at hineq <;> linarith
  have hp_lt47 : p < 47 := by
    by_contra hge47
    push Not at hge47
    have h7_le : (47 : ℝ) * Real.log (7 : ℝ) ≤ (p : ℝ) * Real.log (yn : ℝ) := by
      have h1 : (47 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hge47
      have h2 : Real.log (7 : ℝ) ≤ Real.log (yn : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hyn7)
      have h3 : 0 ≤ Real.log (7 : ℝ) := Real.log_nonneg (by norm_num)
      nlinarith
    have h7_bound : (7 : ℕ) ≤ 6 :=
      nat_bound_of_plogy (p := 47) (k := 125) (ymax := 6) (y := 7) (by decide)
        (le_trans h7_le hplogy) (by norm_num) (by norm_num)
    omega
  have hp_list : p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 := by
    have tab : ∀ n : Fin 47, n.val.Prime → 5 ≤ n.val → n.val ≠ 5 → n.val ≠ 7 →
        n.val = 11 ∨ n.val = 13 ∨ n.val = 17 ∨ n.val = 19 ∨ n.val = 23 ∨
        n.val = 29 ∨ n.val = 31 ∨ n.val = 37 ∨ n.val = 41 ∨ n.val = 43 := by decide
    exact tab ⟨p, hp_lt47⟩ hp h5 hp5 hp7
  rcases hp_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := nat_bound_of_plogy (k := 125) (ymax := 3000) hyn_pos hplogy (by norm_num) (by norm_num)
    exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
  · have h := nat_bound_of_plogy (k := 125) (ymax := 900) hyn_pos hplogy (by norm_num) (by norm_num)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))
  · have h := nat_bound_of_plogy (k := 125) (ymax := 200) hyn_pos hplogy (by norm_num) (by norm_num)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))))
  · have h := nat_bound_of_plogy (k := 125) (ymax := 120) hyn_pos hplogy (by norm_num) (by norm_num)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))))
  · have h := nat_bound_of_plogy (k := 125) (ymax := 50) hyn_pos hplogy (by norm_num) (by norm_num)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))))))
  · have h := nat_bound_of_plogy (k := 125) (ymax := 25) hyn_pos hplogy (by norm_num) (by norm_num)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))))))
  · have h := nat_bound_of_plogy (k := 125) (ymax := 20) hyn_pos hplogy (by norm_num) (by norm_num)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))))))))
  · have h := nat_bound_of_plogy (k := 125) (ymax := 15) hyn_pos hplogy (by norm_num) (by norm_num)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))))))))
  · have h := nat_bound_of_plogy (k := 125) (ymax := 10) hyn_pos hplogy (by norm_num) (by norm_num)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))))))))))
  · have h := nat_bound_of_plogy (k := 125) (ymax := 10) hyn_pos hplogy (by norm_num) (by norm_num)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))))))))))

end Height

end LebesgueNagellOddPrime

end
