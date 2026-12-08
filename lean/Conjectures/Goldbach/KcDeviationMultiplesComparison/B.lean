import Mathlib
import Main
import Conjectures.Goldbach.DigitSetIntrinsicSquareRoot
import Conjectures.Goldbach.DynShiftSieve
import Conjectures.Goldbach.KcDeviationMultiplesComparison.A

/-!
Karalis-Cleveland Prop. 3AC (multiples of V, one small prime in a short interval).
Route: (1) for n a multiple of V the deviation equals a sum of gW t * w (n -+ t), gW = (w - c0) on
t coprime to V; (2) a Fourier Cauchy-Schwarz over residue classes mod V bounds the square sum by
corr_g(0) corr_f(0) + 2 sum_k corr_g(V k) corr_f(V k); (3) the diagonal is Chebyshev;
(4) the off-diagonal is Cauchy-Schwarz between the Selberg pair sieve (corr_f(d) << L S(d)) and the
class energy sum_k corr_g(V k)^2 << c0 H^3 / (phi(V) Z^2), proved by the circle method under GRH.
-/

-- @@ qpoint
namespace KcMC
open Finset
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc

theorem qpoint_ifp {α : Type*} {c : Prop} [Decidable c] (h : c) (x y : α) :
    (if c then x else y) = x := by simp [h]

theorem qpoint_ifn {α : Type*} {c : Prop} [Decidable c] (h : ¬ c) (x y : α) :
    (if c then x else y) = y := by simp [h]

theorem qpoint_ephase_eq (x : ℝ) : ephase x = phase x := rfl

theorem qpoint_phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem qpoint_norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem qpoint_phase_int (k : ℤ) : phase (k : ℝ) = 1 := by
  unfold phase
  have h : (((2 * Real.pi * (k:ℝ) : ℝ)) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

theorem qpoint_phase_sub_le (x β : ℝ) : ‖phase (x + β) - phase x‖ ≤ 2 * Real.pi * |β| := by
  rw [qpoint_phase_add, show phase x * phase β - phase x = phase x * (phase β - 1) by ring, norm_mul,
    qpoint_norm_phase, one_mul]
  have h : phase β = Complex.exp (Complex.I * ((2 * Real.pi * β : ℝ) : ℂ)) := by
    unfold phase; rw [mul_comm]
  rw [h]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]

theorem qpoint_phase_natmul (u : ℕ) (x : ℝ) : phase ((u : ℝ) * x) = (phase x) ^ u := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- geometric sums over an integer interval. -/
theorem qpoint_geom (x : ℝ) (A B : ℕ) (h : phase x ≠ 1) :
    ‖∑ u ∈ Finset.Icc A B, phase ((u : ℝ) * x)‖ ≤ 2 / ‖phase x - 1‖ := by
  have hn : 0 < ‖phase x - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  rw [le_div_iff₀ hn]
  simp_rw [qpoint_phase_natmul]
  rw [← Finset.Ico_add_one_right_eq_Icc]
  by_cases hAB : A ≤ B + 1
  · rw [← norm_mul, geom_sum_Ico_mul _ hAB]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_pow, qpoint_norm_phase, one_pow, one_pow]
    norm_num
  · rw [Finset.Ico_eq_empty (by omega)]
    simp

theorem qpoint_phase_sub_one_ge (x δ : ℝ) (h : ∀ n : ℤ, δ ≤ |x - n|) :
    4 * δ ≤ ‖phase x - 1‖ := by
  set n := round x with hn
  set y := x - n with hy
  have hy1 : |y| ≤ 1 / 2 := abs_sub_round x
  have hy2 : δ ≤ |y| := h n
  have e1 : phase x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
    unfold phase; rw [mul_comm]
  rw [e1, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have e2 : 2 * Real.pi * x / 2 = Real.pi * y + (n : ℝ) * Real.pi := by
    rw [hy]; ring
  rw [e2, Real.sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
  have hs : 2 * |y| ≤ |Real.sin (Real.pi * y)| := by
    have hpi := Real.pi_pos
    have key : 2 / Real.pi * (Real.pi * |y|) ≤ Real.sin (Real.pi * |y|) :=
      Real.mul_le_sin (by positivity) (by nlinarith [abs_nonneg y])
    have e3 : 2 / Real.pi * (Real.pi * |y|) = 2 * |y| := by field_simp
    rw [e3] at key
    rcases abs_cases y with ⟨hya, _⟩ | ⟨hya, _⟩
    · rw [hya] at key ⊢
      exact key.trans (le_abs_self _)
    · rw [hya] at key
      rw [show Real.pi * -y = -(Real.pi * y) by ring, Real.sin_neg] at key
      rw [hya]
      exact key.trans (neg_le_abs _)
  rw [abs_two]
  linarith

/-- Abel summation (copied pattern). -/
theorem qpoint_abel_id (d f : ℕ → ℂ) (N1 : ℕ) (h1 : 1 ≤ N1) : ∀ N2, N1 ≤ N2 →
    ∑ m ∈ Finset.Icc N1 N2, d m * f m =
      (∑ k ∈ Finset.range (N2 + 1), d k) * f N2 - (∑ k ∈ Finset.range (N1 - 1 + 1), d k) * f N1 -
        ∑ m ∈ Finset.Ico N1 N2, (∑ k ∈ Finset.range (m + 1), d k) * (f (m + 1) - f m) := by
  intro N2 hN
  induction N2, hN using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, sub_zero]
    have e : N1 - 1 + 1 = N1 := by omega
    rw [e, Finset.sum_range_succ]
    ring
  | succ N hN ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Ico_succ_top hN,
      Finset.sum_range_succ _ (N + 1)]
    ring

theorem qpoint_abel_bound (d f : ℕ → ℂ) (N1 N2 : ℕ) (h1 : 1 ≤ N1) (h12 : N1 ≤ N2) (B δ : ℝ)
    (hA : ∀ m, N1 - 1 ≤ m → m ≤ N2 → ‖∑ k ∈ Finset.range (m + 1), d k‖ ≤ B)
    (hf : ∀ m, ‖f m‖ ≤ 1) (hδ : ∀ m, ‖f (m + 1) - f m‖ ≤ δ) (hB : 0 ≤ B) :
    ‖∑ m ∈ Finset.Icc N1 N2, d m * f m‖ ≤ B * (2 + δ * ((N2 : ℝ) - N1)) := by
  rw [qpoint_abel_id d f N1 h1 N2 h12]
  have e1 : ‖(∑ k ∈ Finset.range (N2 + 1), d k) * f N2‖ ≤ B := by
    rw [norm_mul]
    calc _ ≤ B * 1 := mul_le_mul (hA N2 (by omega) le_rfl) (hf _) (norm_nonneg _) hB
      _ = B := mul_one B
  have e2 : ‖(∑ k ∈ Finset.range (N1 - 1 + 1), d k) * f N1‖ ≤ B := by
    rw [norm_mul]
    calc _ ≤ B * 1 := mul_le_mul (hA (N1 - 1) le_rfl (by omega)) (hf _) (norm_nonneg _) hB
      _ = B := mul_one B
  have e3 : ‖∑ m ∈ Finset.Ico N1 N2, (∑ k ∈ Finset.range (m + 1), d k) * (f (m + 1) - f m)‖ ≤
      ((N2 : ℝ) - N1) * (B * δ) := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ m ∈ Finset.Ico N1 N2, B * δ := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          have hm' := Finset.mem_Ico.mp hm
          rw [norm_mul]
          exact mul_le_mul (hA m (by omega) (by omega)) (hδ m) (norm_nonneg _) hB
      _ = ((N2 : ℝ) - N1) * (B * δ) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h12]
  calc _ ≤ ‖(∑ k ∈ Finset.range (N2 + 1), d k) * f N2 -
          (∑ k ∈ Finset.range (N1 - 1 + 1), d k) * f N1‖ +
        ‖∑ m ∈ Finset.Ico N1 N2, (∑ k ∈ Finset.range (m + 1), d k) * (f (m + 1) - f m)‖ :=
        norm_sub_le _ _
    _ ≤ (B + B) + ((N2 : ℝ) - N1) * (B * δ) := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add e1 e2)
    _ = B * (2 + δ * ((N2 : ℝ) - N1)) := by ring

theorem qpoint_mult_partial (e m : ℕ) (he : 1 ≤ e) :
    ‖∑ k ∈ Finset.range (m + 1), ((if e ∣ k then (1:ℂ) else 0) - 1 / (e : ℂ))‖ ≤ 1 := by
  have hc : ((Finset.range (m + 1)).filter (fun k => e ∣ k)).card = m / e + 1 := by
    have h1 := Nat.card_multiples' m e
    have hsplit : (Finset.range (m + 1)).filter (fun k => e ∣ k) =
        insert 0 ((Finset.range m.succ).filter (fun k => k ≠ 0 ∧ e ∣ k)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Nat.succ_eq_add_one]
      constructor
      · rintro ⟨hk, hd⟩
        by_cases h0 : k = 0
        · exact Or.inl h0
        · exact Or.inr ⟨hk, h0, hd⟩
      · rintro (h0 | ⟨hk, _, hd⟩)
        · subst h0; exact ⟨by omega, dvd_zero e⟩
        · exact ⟨hk, hd⟩
    rw [hsplit, Finset.card_insert_of_notMem (by simp), h1]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, hc, Finset.sum_const,
    Finset.card_range]
  simp only [nsmul_eq_mul, mul_one]
  have hm := Nat.div_add_mod m e
  have hr := Nat.mod_lt m (by omega : 0 < e)
  set Q := m / e
  set R := m % e
  have heR : (0:ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  have hRle : ((R : ℝ) + 1) ≤ e := by exact_mod_cast hr
  have hne : (e : ℂ) ≠ 0 := by exact_mod_cast (by omega : e ≠ 0)
  have hmC : ((m : ℂ)) = e * Q + R := by exact_mod_cast hm.symm
  calc _ = ‖((1 - ((R : ℝ) + 1) / e : ℝ) : ℂ)‖ := by
        congr 1; push_cast; rw [hmC]; field_simp; ring
    _ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor
      · have : ((R : ℝ) + 1) / e ≤ 1 := (div_le_one heR).mpr hRle
        linarith
      · have : 0 ≤ ((R : ℝ) + 1) / e := by positivity
        linarith

theorem qpoint_class_dev (e a b : ℕ) (β : ℝ) (he : 1 ≤ e) (ha : 1 ≤ a) (hab : a ≤ b) :
    ‖∑ t ∈ Finset.Icc a b, ((if e ∣ t then (1:ℂ) else 0) - 1 / (e : ℂ)) * phase ((t : ℝ) * β)‖ ≤
      2 + 2 * Real.pi * |β| * b := by
  have := qpoint_abel_bound (fun k => (if e ∣ k then (1:ℂ) else 0) - 1 / (e : ℂ))
    (fun t => phase ((t : ℝ) * β)) a b ha hab 1 (2 * Real.pi * |β|)
    (fun m _ _ => qpoint_mult_partial e m he) (fun m => (qpoint_norm_phase _).le)
    (fun m => by
      have e1 : ((m + 1 : ℕ) : ℝ) * β = (m : ℝ) * β + β := by push_cast; ring
      rw [e1]
      exact qpoint_phase_sub_le _ _) zero_le_one
  refine this.trans ?_
  have : (0:ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hpb : 0 ≤ 2 * Real.pi * |β| := by positivity
  nlinarith

theorem qpoint_coprime_ind (t V : ℕ) (hV : V ≠ 0) :
    (if Nat.Coprime t V then (1:ℂ) else 0) =
      ∑ e ∈ V.divisors, if e ∣ t then ((ArithmeticFunction.moebius e : ℤ) : ℂ) else 0 := by
  have hg : Nat.gcd t V ≠ 0 := Nat.gcd_ne_zero_right hV
  have hfil : V.divisors.filter (fun e => e ∣ t) = (Nat.gcd t V).divisors := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h2, h1⟩, hg⟩
    · rintro ⟨⟨h2, h1⟩, _⟩; exact ⟨⟨h1, hV⟩, h2⟩
  rw [← Finset.sum_filter, hfil]
  have key : ∑ e ∈ (Nat.gcd t V).divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) =
      if Nat.gcd t V = 1 then 1 else 0 := by
    have h1 := congrArg (fun f => f (Nat.gcd t V))
      (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
    simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply,
      ArithmeticFunction.intCoe_apply] at h1
    exact h1
  rw [key]

/-- the arithmetic function 1/n over the reals. -/
noncomputable def qpoint_invId : ArithmeticFunction ℝ := ⟨fun n => 1 / (n : ℝ), by simp⟩

theorem qpoint_invId_mult : qpoint_invId.IsMultiplicative := by
  refine ⟨by simp [qpoint_invId], fun {m n} _ => ?_⟩
  simp only [qpoint_invId, ArithmeticFunction.coe_mk, Nat.cast_mul]
  rw [one_div_mul_one_div]

noncomputable def qpoint_invPhi : ArithmeticFunction ℝ := ⟨fun n => 1 / (Nat.totient n : ℝ), by simp⟩

theorem qpoint_invPhi_mult : qpoint_invPhi.IsMultiplicative := by
  refine ⟨by simp [qpoint_invPhi], fun {m n} h => ?_⟩
  simp only [qpoint_invPhi, ArithmeticFunction.coe_mk]
  rw [Nat.totient_mul h, Nat.cast_mul, one_div_mul_one_div]

theorem qpoint_sum_inv_totient (V : ℕ) (hV : Squarefree V) :
    ∑ e ∈ V.divisors, (1 : ℝ) / (Nat.totient e : ℝ) = (V : ℝ) / (Nat.totient V : ℝ) := by
  have h1 := qpoint_invPhi_mult.prodPrimeFactors_one_add_of_squarefree hV
  simp only [qpoint_invPhi, ArithmeticFunction.coe_mk] at h1
  rw [← h1]
  have h2 := Nat.totient_mul_prod_primeFactors V
  have hV0 : V ≠ 0 := hV.ne_zero
  have hphi : (0:ℝ) < Nat.totient V := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hV0)
  rw [eq_div_iff hphi.ne']
  have hp : ∀ p ∈ V.primeFactors, (1 + 1 / (Nat.totient p : ℝ)) * ((p - 1 : ℕ) : ℝ) = (p : ℝ) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [Nat.totient_prime hpp]
    have h2p := hpp.two_le
    have hne : ((p - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : p - 1 ≠ 0)
    field_simp
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
    ring
  have h3 : (∏ p ∈ V.primeFactors, (1 + 1 / (Nat.totient p : ℝ))) * ∏ p ∈ V.primeFactors, ((p - 1 : ℕ) : ℝ) =
      ∏ p ∈ V.primeFactors, (p : ℝ) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl hp
  have h4 : ((Nat.totient V : ℕ) : ℝ) * ∏ p ∈ V.primeFactors, (p : ℝ) =
      (V : ℝ) * ∏ p ∈ V.primeFactors, ((p - 1 : ℕ) : ℝ) := by
    rw [← Nat.cast_prod, ← Nat.cast_prod, ← Nat.cast_mul, ← Nat.cast_mul, h2]
  have hpos : (0:ℝ) < ∏ p ∈ V.primeFactors, ((p - 1 : ℕ) : ℝ) := by
    apply Finset.prod_pos
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    exact_mod_cast (by omega : 0 < p - 1)
  apply mul_right_cancel₀ hpos.ne'
  rw [mul_assoc, mul_comm (Nat.totient V : ℝ), ← mul_assoc, h3, mul_comm, h4]

theorem qpoint_sum_moeb_div (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) =
      (Nat.totient n : ℝ) / (n : ℝ) := by
  have h1 := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub qpoint_invId
    qpoint_invId_mult hn
  simp only [qpoint_invId, ArithmeticFunction.coe_mk] at h1
  have h2 : ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) =
      ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (1 / (d : ℝ)) := by
    apply Finset.sum_congr rfl; intro d _; ring
  rw [h2, ← h1]
  have h3 := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h3
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [h3]
  field_simp

theorem qpoint_c0_moeb (V s : ℕ) (hV : Squarefree V) (hs : s ∣ V) :
    c0 V * ∑ e ∈ V.divisors.filter (fun e => s ∣ e), ((ArithmeticFunction.moebius e : ℤ) : ℝ) / (e : ℝ) =
      ((ArithmeticFunction.moebius s : ℤ) : ℝ) / (Nat.totient s : ℝ) := by
  have hV0 : V ≠ 0 := hV.ne_zero
  obtain ⟨k, hk⟩ := hs
  have hs0 : s ≠ 0 := by rintro rfl; simp at hk; exact hV0 hk
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hV0 hk
  have hcop : Nat.Coprime s k := Nat.coprime_of_squarefree_mul (hk ▸ hV)
  have himg : V.divisors.filter (fun e => s ∣ e) = k.divisors.image (fun f => s * f) := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
    constructor
    · rintro ⟨⟨heV, _⟩, ⟨f, rfl⟩⟩
      refine ⟨f, ⟨?_, hk0⟩, rfl⟩
      rw [hk] at heV
      exact Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hs0) heV
    · rintro ⟨f, ⟨hf, _⟩, rfl⟩
      exact ⟨⟨hk ▸ mul_dvd_mul_left s hf, hV0⟩, dvd_mul_right s f⟩
  rw [himg, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hs0) h)]
  have hterm : ∀ f ∈ k.divisors, ((ArithmeticFunction.moebius (s * f) : ℤ) : ℝ) / ((s * f : ℕ) : ℝ) =
      (((ArithmeticFunction.moebius s : ℤ) : ℝ) / s) * (((ArithmeticFunction.moebius f : ℤ) : ℝ) / f) := by
    intro f hf
    have hcf : Nat.Coprime s f := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hf)
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcf]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, qpoint_sum_moeb_div k hk0]
  unfold c0
  rw [hk, Nat.totient_mul hcop]
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs0
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
  have hps : (Nat.totient s : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hs0)).ne'
  have hpk : (Nat.totient k : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hk0)).ne'
  push_cast
  field_simp

theorem qpoint_primeSum_diff (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (γ : ℝ) :
    primeSum b γ - primeSum (a - 1) γ = ∑ t ∈ Icc a b, (w t : ℂ) * phase ((t:ℝ) * γ) := by
  unfold primeSum
  rw [Nat.sub_add_cancel ha, ← Finset.sum_Ico_eq_sub _ (by omega : a ≤ b + 1),
    Finset.Ico_add_one_right_eq_Icc]
  rfl

theorem qpoint_kernel_diff (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (β : ℝ) :
    kernel b β - kernel (a - 1) β = ∑ t ∈ Icc a b, phase ((t:ℝ) * β) := by
  unfold kernel
  rw [Nat.sub_add_cancel ha, ← Finset.sum_Ico_eq_sub _ (by omega : a ≤ b + 1),
    Finset.Ico_add_one_right_eq_Icc]

theorem qpoint_Gs_decomp (V a b : ℕ) (γ : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
    Gs V a b γ = (primeSum b γ - primeSum (a - 1) γ)
      - ∑ t ∈ Icc a b, (if Nat.Coprime t V then (0:ℂ) else (w t : ℂ)) * phase ((t:ℝ) * γ)
      - (c0 V : ℂ) * ∑ t ∈ Icc a b, (if Nat.Coprime t V then (1:ℂ) else 0) * phase ((t:ℝ) * γ) := by
  rw [qpoint_primeSum_diff a b ha hab, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  unfold Gs
  apply Finset.sum_congr rfl
  intro t ht
  have ht' := Finset.mem_Icc.mp ht
  rw [qpoint_ephase_eq]
  unfold gW
  by_cases hc : Nat.Coprime t V
  · rw [qpoint_ifp ⟨ht'.1, ht'.2, hc⟩, qpoint_ifp hc, qpoint_ifp hc]
    push_cast
    ring
  · rw [qpoint_ifn (fun h => hc h.2.2), qpoint_ifn hc, qpoint_ifn hc]
    push_cast
    ring

theorem qpoint_Vn_pos (Z : ℕ) : 0 < Vn Z :=
  Finset.prod_pos (fun _ hp => (Finset.mem_filter.mp hp).2.pos)

theorem qpoint_Vn_sqf (Z : ℕ) : Squarefree (Vn Z) := by
  have h := Nat.squarefree_prod_primeFactors (Vn Z)
  unfold Vn at h ⊢
  rwa [Nat.primeFactors_prod (fun p hp => (Finset.mem_filter.mp hp).2)] at h

theorem qpoint_EV (Z a b : ℕ) (γ : ℝ) :
    ‖∑ t ∈ Icc a b, (if Nat.Coprime t (Vn Z) then (0:ℂ) else (w t : ℂ)) * phase ((t:ℝ) * γ)‖ ≤
      (Vn Z : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  set P := (Finset.range (Z + 1)).filter (fun p : ℕ => Nat.Prime p)
  have hterm : ∀ t ∈ Icc a b,
      ‖(if Nat.Coprime t (Vn Z) then (0:ℂ) else (w t : ℂ)) * phase ((t:ℝ) * γ)‖ ≤
        if t ∈ P then Real.log t else 0 := by
    intro t _
    rw [norm_mul, qpoint_norm_phase, mul_one]
    by_cases hc : Nat.Coprime t (Vn Z)
    · rw [qpoint_ifp hc, norm_zero]
      split_ifs with hP
      · exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hP).2.one_le)
      · exact le_rfl
    · rw [qpoint_ifn hc]
      unfold w
      by_cases hp : Nat.Prime t
      · have hdvd : t ∣ Vn Z := (hp.dvd_iff_not_coprime).mpr hc
        have hmem : t ∈ P := by
          unfold Vn at hdvd
          obtain ⟨p, hpP, htp⟩ := ((Nat.Prime.prime hp).dvd_finsetProd_iff (fun p => p)).mp hdvd
          have hpp := (Finset.mem_filter.mp hpP).2
          rw [(Nat.prime_dvd_prime_iff_eq hp hpp).mp htp]
          exact hpP
        rw [qpoint_ifp hp, qpoint_ifp hmem, Complex.norm_real, Real.norm_eq_abs]
        exact le_of_eq (abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)))
      · rw [qpoint_ifn hp, Complex.ofReal_zero, norm_zero]
        split_ifs with hP
        · exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hP).2.one_le)
        · exact le_rfl
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_filter]
  have hsub' : (Icc a b).filter (fun t => t ∈ P) ⊆ P := fun t ht => (Finset.mem_filter.mp ht).2
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub' (fun _ hp _ =>
    Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))).trans ?_
  have hlog : ∑ p ∈ P, Real.log (p : ℝ) = Real.log (Vn Z : ℝ) := by
    rw [← Real.log_prod (fun p hp => by
      have := (Finset.mem_filter.mp hp).2.pos
      exact_mod_cast this.ne')]
    unfold Vn
    push_cast
    rfl
  rw [hlog]
  exact Real.log_le_self (Nat.cast_nonneg _)

theorem qpoint_U_expand (V a b : ℕ) (hV : V ≠ 0) (γ : ℝ) :
    ∑ t ∈ Icc a b, (if Nat.Coprime t V then (1:ℂ) else 0) * phase ((t:ℝ) * γ) =
      ∑ e ∈ V.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
        ∑ t ∈ Icc a b, (if e ∣ t then phase ((t:ℝ) * γ) else 0) := by
  simp_rw [qpoint_coprime_ind _ V hV, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> simp

theorem qpoint_reindex (a b e : ℕ) (ha : 1 ≤ a) (he : 1 ≤ e) (f : ℕ → ℂ) :
    ∑ t ∈ Icc a b, (if e ∣ t then f t else 0) = ∑ u ∈ Icc ((a - 1) / e + 1) (b / e), f (e * u) := by
  rw [← Finset.sum_filter]
  have hset : (Icc a b).filter (fun t => e ∣ t) =
      (Icc ((a - 1) / e + 1) (b / e)).image (fun u => e * u) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨u, rfl⟩⟩
      refine ⟨u, ⟨?_, ?_⟩, rfl⟩
      · have : (a - 1) / e < u := (Nat.div_lt_iff_lt_mul he).mpr (by have := h1; rw [mul_comm] at this; omega)
        omega
      · exact (Nat.le_div_iff_mul_le he).mpr (by rw [mul_comm]; exact h2)
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      have h3 : a - 1 < u * e := (Nat.div_lt_iff_lt_mul he).mp (by omega)
      have h4 : u * e ≤ b := (Nat.le_div_iff_mul_le he).mp h2
      have h3' : a - 1 < e * u := by rw [mul_comm]; exact h3
      refine ⟨⟨?_, ?_⟩, dvd_mul_right e u⟩
      · omega
      · rw [mul_comm]; exact h4
  rw [hset, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left (by omega) h)]

theorem qpoint_inner_far (a b e s r V : ℕ) (m : ℤ) (β γ : ℝ) (ha : 1 ≤ a) (he : 1 ≤ e)
    (heV : e ≤ V) (hs : 1 ≤ s) (hcop : Nat.Coprime r s) (hse : ¬ s ∣ e)
    (hsmall : 2 * (s:ℝ) * V * |β| ≤ 1) (hγ : γ = r / s + β + m) :
    ‖∑ t ∈ Icc a b, (if e ∣ t then phase ((t:ℝ) * γ) else 0)‖ ≤ s := by
  rw [qpoint_reindex a b e ha he]
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  have hdist : ∀ n : ℤ, 1 / (2 * (s:ℝ)) ≤ |(e:ℝ) * γ - n| := by
    intro n
    set k : ℤ := (e:ℤ) * r + ((e:ℤ) * m - n) * s with hk
    have hk0 : k ≠ 0 := by
      intro h0
      apply hse
      have h1 : (s:ℤ) ∣ (e:ℤ) * r := by
        refine ⟨-((e:ℤ) * m - n), ?_⟩
        linear_combination h0
      have h2 : s ∣ e * r := by exact_mod_cast h1
      exact Nat.Coprime.dvd_of_dvd_mul_right hcop.symm h2
    have hk1 : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have hexp : (e:ℝ) * γ - n = (k:ℝ) / s + e * β := by
      rw [hγ, hk]
      push_cast
      field_simp
      ring
    rw [hexp]
    have h1 : 1 / (s:ℝ) ≤ |(k:ℝ) / s| := by
      rw [abs_div, abs_of_pos hsR]
      exact div_le_div_of_nonneg_right hk1 hsR.le
    have h2 : |(e:ℝ) * β| ≤ 1 / (2 * s) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have heV' : (e:ℝ) ≤ V := by exact_mod_cast heV
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right heV' (by positivity : (0:ℝ) ≤ 2 * s * |β|)
      nlinarith [abs_nonneg β]
    have h3 : |(k:ℝ) / s| - |(e:ℝ) * β| ≤ |(k:ℝ) / s + e * β| := by
      have := abs_add_le ((k:ℝ) / s + e * β) (-((e:ℝ) * β))
      rw [abs_neg] at this
      simp only [add_neg_cancel_right] at this
      linarith
    have h4 : 1 / (s:ℝ) - 1 / (2 * s) = 1 / (2 * s) := by field_simp; ring
    linarith
  have hge := qpoint_phase_sub_one_ge ((e:ℝ) * γ) (1 / (2 * (s:ℝ))) hdist
  have hpos : 0 < ‖phase ((e:ℝ) * γ) - 1‖ := lt_of_lt_of_le (by positivity) hge
  have hne : phase ((e:ℝ) * γ) ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at hpos; exact lt_irrefl _ hpos
  have hg := qpoint_geom ((e:ℝ) * γ) ((a - 1) / e + 1) (b / e) hne
  have heq : ∀ u : ℕ, phase (((e * u : ℕ) : ℝ) * γ) = phase ((u : ℝ) * ((e:ℝ) * γ)) := by
    intro u; push_cast; ring_nf
  simp_rw [heq]
  refine hg.trans ?_
  rw [div_le_iff₀ hpos]
  have : 4 * (1 / (2 * (s:ℝ))) = 2 / s := by field_simp; ring
  rw [this] at hge
  calc (2:ℝ) = s * (2 / s) := by field_simp
    _ ≤ s * ‖phase ((e:ℝ) * γ) - 1‖ := mul_le_mul_of_nonneg_left hge hsR.le

theorem qpoint_inner_near (a b e s r : ℕ) (m : ℤ) (β γ : ℝ) (ha : 1 ≤ a) (hab : a ≤ b)
    (he : 1 ≤ e) (hse : s ∣ e) (hs : 1 ≤ s) (hγ : γ = r / s + β + m) :
    ‖∑ t ∈ Icc a b, (if e ∣ t then phase ((t:ℝ) * γ) else 0) -
        (1 / (e:ℂ)) * ∑ t ∈ Icc a b, phase ((t:ℝ) * β)‖ ≤ 2 + 2 * Real.pi * |β| * b := by
  have hid : ∑ t ∈ Icc a b, (if e ∣ t then phase ((t:ℝ) * γ) else 0) -
        (1 / (e:ℂ)) * ∑ t ∈ Icc a b, phase ((t:ℝ) * β) =
      ∑ t ∈ Icc a b, ((if e ∣ t then (1:ℂ) else 0) - 1 / (e : ℂ)) * phase ((t : ℝ) * β) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    by_cases hd : e ∣ t
    · rw [qpoint_ifp hd, qpoint_ifp hd]
      obtain ⟨u, hu⟩ := dvd_trans hse hd
      have hsR : (s:ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
      have : (t:ℝ) * γ = (((u * r : ℕ) : ℤ) + (t : ℤ) * m : ℤ) + (t:ℝ) * β := by
        rw [hγ, hu]
        push_cast
        field_simp
        ring
      rw [this, qpoint_phase_add, qpoint_phase_int]
      ring
    · rw [qpoint_ifn hd, qpoint_ifn hd]
      ring
  rw [hid]
  exact qpoint_class_dev e a b β he ha hab

/-- the GRH hypothesis in the form of grh_pointwise. -/
def qpoint_GRH (D : ℝ) : Prop := ∀ (X q a : ℕ) [NeZero q], 4 ≤ X → q ≤ X → a < q →
    a.Coprime q → ∀ β : ℝ, |β| ≤ 1 / 2 →
      ‖primeSum X ((a : ℝ) / q + β) - DigitGoldbachRationalGrid.model q (a : ZMod q) * kernel X β‖ ^ 2 ≤
        D * (X : ℝ) * q * (1 + (X : ℝ) * |β|) * (1 + Real.log X) ^ 4

theorem qpoint_primeSum_per (X : ℕ) (y : ℝ) (m : ℤ) : primeSum X (y + m) = primeSum X y := by
  unfold primeSum
  apply Finset.sum_congr rfl
  intro k _
  have : (k : ℝ) * (y + m) = (k : ℝ) * y + (((k : ℤ) * m : ℤ) : ℝ) := by push_cast; ring
  rw [this, qpoint_phase_add, qpoint_phase_int, mul_one]

theorem qpoint_kernel_norm (X : ℕ) (β : ℝ) : ‖kernel X β‖ ≤ X + 1 := by
  unfold kernel
  refine (norm_sum_le _ _).trans ?_
  simp only [qpoint_norm_phase, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast
  exact le_refl _

theorem qpoint_P (D : ℝ) (hD : 0 < D) (hG : qpoint_GRH D) (X H s r : ℕ) (m : ℤ) (β : ℝ)
    (hXH : X ≤ H) (hs : 1 ≤ s) (hr : r < s) (hcop : r.Coprime s) (hβ : |β| ≤ 1 / 2) :
    ‖primeSum X ((r:ℝ) / s + β + m) -
        ((ArithmeticFunction.moebius s : ℤ) : ℂ) / (Nat.totient s : ℂ) * kernel X β‖ ≤
      Real.sqrt (D * H * s * (1 + H * |β|) * (1 + Real.log H) ^ 4) + 4 * s + 17 := by
  have : NeZero s := ⟨by omega⟩
  rw [qpoint_primeSum_per, ← DigitGoldbachRationalGrid.model_coprime hcop]
  have hsq : 0 ≤ Real.sqrt (D * H * s * (1 + H * |β|) * (1 + Real.log H) ^ 4) := Real.sqrt_nonneg _
  have hsR : (0:ℝ) ≤ s := Nat.cast_nonneg s
  by_cases h4 : 4 ≤ X ∧ s ≤ X
  · have hg := hG X s r h4.1 h4.2 hr hcop β hβ
    have hX : (4:ℝ) ≤ X := by exact_mod_cast h4.1
    have hXH' : (X:ℝ) ≤ H := by exact_mod_cast hXH
    have hlX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have hlXH : Real.log X ≤ Real.log H := Real.log_le_log (by linarith) hXH'
    have hmono : D * (X : ℝ) * s * (1 + (X : ℝ) * |β|) * (1 + Real.log X) ^ 4 ≤
        D * H * s * (1 + H * |β|) * (1 + Real.log H) ^ 4 := by
      have hb : 0 ≤ |β| := abs_nonneg β
      have h1 : 1 + (X:ℝ) * |β| ≤ 1 + H * |β| := by nlinarith
      have h2 : (1 + Real.log X) ^ 4 ≤ (1 + Real.log H) ^ 4 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 4
      have h3 : D * (X : ℝ) * s ≤ D * H * s := by
        apply mul_le_mul_of_nonneg_right _ hsR
        exact mul_le_mul_of_nonneg_left hXH' hD.le
      have h0 : 0 ≤ D * (X : ℝ) * s := by positivity
      calc D * (X : ℝ) * s * (1 + (X : ℝ) * |β|) * (1 + Real.log X) ^ 4
          ≤ D * H * s * (1 + H * |β|) * (1 + Real.log X) ^ 4 := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul h3 h1 (by positivity) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    have : ‖primeSum X ((r:ℝ) / s + β) - DigitGoldbachRationalGrid.model s (r : ZMod s) * kernel X β‖ ≤
        Real.sqrt (D * H * s * (1 + H * |β|) * (1 + Real.log H) ^ 4) :=
      Real.le_sqrt_of_sq_le (hg.trans hmono)
    linarith
  · have hXs : (X:ℝ) ≤ s + 3 := by
      have : X ≤ s + 3 := by omega
      exact_mod_cast this
    have e1 := DigitSharedMajorArc.primeSum_norm X ((r:ℝ) / s + β)
    have e2 := DigitGoldbachRationalGrid.norm_model_coprime (q := s) hcop
    have e3 := qpoint_kernel_norm X β
    have hphi : (1:ℝ) ≤ Nat.totient s := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have e2' : ‖DigitGoldbachRationalGrid.model s (r : ZMod s)‖ ≤ 1 :=
      e2.trans ((div_le_one (by linarith)).mpr hphi)
    have e4 : ‖DigitGoldbachRationalGrid.model s (r : ZMod s) * kernel X β‖ ≤ X + 1 := by
      rw [norm_mul]
      calc _ ≤ 1 * ((X:ℝ) + 1) := mul_le_mul e2' e3 (norm_nonneg _) zero_le_one
        _ = X + 1 := one_mul _
    calc _ ≤ ‖primeSum X ((r:ℝ) / s + β)‖ + ‖DigitGoldbachRationalGrid.model s (r : ZMod s) * kernel X β‖ :=
          norm_sub_le _ _
      _ ≤ 3 * X + (X + 1) := add_le_add e1 e4
      _ ≤ _ := by linarith

theorem qpoint_c0_le (V : ℕ) (hV : 0 < V) : 0 ≤ c0 V ∧ c0 V ≤ V := by
  unfold c0
  have hphi : (1:ℝ) ≤ Nat.totient V := by exact_mod_cast Nat.totient_pos.mpr hV
  have hVR : (0:ℝ) ≤ V := Nat.cast_nonneg V
  exact ⟨by positivity, div_le_self hVR hphi⟩

theorem qpoint_pw (D : ℝ) (hD : 0 < D) (hG : qpoint_GRH D) (H Z a b s r : ℕ) (m : ℤ) (β γ : ℝ)
    (ha : 1 ≤ a) (hab : a ≤ b) (hbH : b ≤ H) (hs : 1 ≤ s) (hr : r < s) (hcop : r.Coprime s)
    (hβ : |β| ≤ 1 / 2) (hsmall : 2 * (s:ℝ) * (Vn Z) * |β| ≤ 1) (hγ : γ = r / s + β + m) :
    ‖Gs (Vn Z) a b γ - (if s ∣ Vn Z then (0:ℂ) else
        ((ArithmeticFunction.moebius s : ℤ) : ℂ) / (Nat.totient s : ℂ)) *
        ∑ t ∈ Icc a b, phase ((t:ℝ) * β)‖ ≤
      2 * (Real.sqrt (D * H * s * (1 + H * |β|) * (1 + Real.log H) ^ 4) + 4 * s + 17) + Vn Z +
        (Vn Z : ℝ) ^ 2 * (s + 2 + 7 * H * |β|) := by
  have hV0 : Vn Z ≠ 0 := (qpoint_Vn_pos Z).ne'
  have hVsq : Squarefree (Vn Z) := qpoint_Vn_sqf Z
  have hmain : (c0 (Vn Z) : ℂ) * ∑ e ∈ (Vn Z).divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
        (if s ∣ e then (1 / (e:ℂ)) * ∑ t ∈ Icc a b, phase ((t:ℝ) * β) else 0) =
      (if s ∣ Vn Z then ((ArithmeticFunction.moebius s : ℤ) : ℂ) / (Nat.totient s : ℂ) else 0) *
        ∑ t ∈ Icc a b, phase ((t:ℝ) * β) := by
    have h1 : ∑ e ∈ (Vn Z).divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
        (if s ∣ e then (1 / (e:ℂ)) * ∑ t ∈ Icc a b, phase ((t:ℝ) * β) else 0) =
        ((∑ e ∈ (Vn Z).divisors.filter (fun e => s ∣ e),
          ((ArithmeticFunction.moebius e : ℤ) : ℝ) / (e : ℝ) : ℝ) : ℂ) *
          ∑ t ∈ Icc a b, phase ((t:ℝ) * β) := by
      push_cast
      rw [Finset.sum_mul, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hse : s ∣ e
      · rw [qpoint_ifp hse, qpoint_ifp hse]; ring
      · rw [qpoint_ifn hse, qpoint_ifn hse]; ring
    rw [h1]
    by_cases hsV : s ∣ Vn Z
    · rw [qpoint_ifp hsV, ← mul_assoc, ← Complex.ofReal_mul, qpoint_c0_moeb (Vn Z) s hVsq hsV]
      push_cast
      rfl
    · have hemp : (Vn Z).divisors.filter (fun e => s ∣ e) = ∅ := by
        apply Finset.filter_false_of_mem
        intro e he hse
        exact hsV (hse.trans (Nat.dvd_of_mem_divisors he))
      rw [hemp, qpoint_ifn hsV]
      simp
  have hdec : Gs (Vn Z) a b γ - (if s ∣ Vn Z then (0:ℂ) else
        ((ArithmeticFunction.moebius s : ℤ) : ℂ) / (Nat.totient s : ℂ)) *
        ∑ t ∈ Icc a b, phase ((t:ℝ) * β) =
      (primeSum b γ - ((ArithmeticFunction.moebius s : ℤ) : ℂ) / (Nat.totient s : ℂ) * kernel b β) -
      (primeSum (a - 1) γ - ((ArithmeticFunction.moebius s : ℤ) : ℂ) / (Nat.totient s : ℂ) *
        kernel (a - 1) β) -
      ∑ t ∈ Icc a b, (if Nat.Coprime t (Vn Z) then (0:ℂ) else (w t : ℂ)) * phase ((t:ℝ) * γ) -
      (c0 (Vn Z) : ℂ) * ∑ e ∈ (Vn Z).divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
        ((∑ t ∈ Icc a b, (if e ∣ t then phase ((t:ℝ) * γ) else 0)) -
          (if s ∣ e then (1 / (e:ℂ)) * ∑ t ∈ Icc a b, phase ((t:ℝ) * β) else 0)) := by
    rw [qpoint_Gs_decomp (Vn Z) a b γ ha hab, qpoint_U_expand (Vn Z) a b hV0 γ]
    have hsplit : ∑ e ∈ (Vn Z).divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
        ((∑ t ∈ Icc a b, (if e ∣ t then phase ((t:ℝ) * γ) else 0)) -
          (if s ∣ e then (1 / (e:ℂ)) * ∑ t ∈ Icc a b, phase ((t:ℝ) * β) else 0)) =
        ∑ e ∈ (Vn Z).divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
          (∑ t ∈ Icc a b, (if e ∣ t then phase ((t:ℝ) * γ) else 0)) -
        ∑ e ∈ (Vn Z).divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
          (if s ∣ e then (1 / (e:ℂ)) * ∑ t ∈ Icc a b, phase ((t:ℝ) * β) else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e _
      ring
    rw [hsplit, mul_sub, hmain, ← qpoint_kernel_diff a b ha hab β]
    by_cases hsV : s ∣ Vn Z
    · rw [qpoint_ifp hsV, qpoint_ifp hsV]; ring
    · rw [qpoint_ifn hsV, qpoint_ifn hsV]; ring
  rw [hdec]
  have hβ0 : 0 ≤ |β| := abs_nonneg β
  have hsR : (1:ℝ) ≤ s := by exact_mod_cast hs
  have eb := qpoint_P D hD hG b H s r m β hbH hs hr hcop hβ
  have ea := qpoint_P D hD hG (a - 1) H s r m β (by omega) hs hr hcop hβ
  rw [← hγ] at eb ea
  have eV := qpoint_EV Z a b γ
  have hc0 := qpoint_c0_le (Vn Z) (qpoint_Vn_pos Z)
  have hpi : 2 * Real.pi ≤ 7 := by have := Real.pi_lt_d2; linarith
  have hbR : (b:ℝ) ≤ H := by exact_mod_cast hbH
  have hterm : ∀ e ∈ (Vn Z).divisors, ‖((ArithmeticFunction.moebius e : ℤ) : ℂ) *
        ((∑ t ∈ Icc a b, (if e ∣ t then phase ((t:ℝ) * γ) else 0)) -
          (if s ∣ e then (1 / (e:ℂ)) * ∑ t ∈ Icc a b, phase ((t:ℝ) * β) else 0))‖ ≤
        s + 2 + 7 * H * |β| := by
    intro e he
    have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
    have heV : e ≤ Vn Z := Nat.divisor_le he
    rw [norm_mul]
    have hmu : ‖((ArithmeticFunction.moebius e : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hin : ‖(∑ t ∈ Icc a b, (if e ∣ t then phase ((t:ℝ) * γ) else 0)) -
          (if s ∣ e then (1 / (e:ℂ)) * ∑ t ∈ Icc a b, phase ((t:ℝ) * β) else 0)‖ ≤
          s + 2 + 7 * H * |β| := by
      by_cases hse : s ∣ e
      · rw [qpoint_ifp hse]
        refine (qpoint_inner_near a b e s r m β γ ha hab he1 hse hs hγ).trans ?_
        have : 2 * Real.pi * |β| * b ≤ 7 * H * |β| := by
          have := mul_le_mul hpi hbR (Nat.cast_nonneg _) (by norm_num)
          nlinarith
        linarith
      · rw [qpoint_ifn hse, sub_zero]
        refine (qpoint_inner_far a b e s r (Vn Z) m β γ ha he1 heV hs hcop hse hsmall hγ).trans ?_
        have : 0 ≤ 7 * (H:ℝ) * |β| := by positivity
        linarith
    calc _ ≤ 1 * ((s:ℝ) + 2 + 7 * H * |β|) := mul_le_mul hmu hin (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have eU : ‖(c0 (Vn Z) : ℂ) * ∑ e ∈ (Vn Z).divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
        ((∑ t ∈ Icc a b, (if e ∣ t then phase ((t:ℝ) * γ) else 0)) -
          (if s ∣ e then (1 / (e:ℂ)) * ∑ t ∈ Icc a b, phase ((t:ℝ) * β) else 0))‖ ≤
        (Vn Z : ℝ) ^ 2 * (s + 2 + 7 * H * |β|) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0.1]
    have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard : ((Vn Z).divisors.card : ℝ) ≤ Vn Z := by exact_mod_cast Nat.card_divisors_le_self _
    have hB : 0 ≤ (s:ℝ) + 2 + 7 * H * |β| := by positivity
    calc _ ≤ (Vn Z : ℝ) * (((Vn Z).divisors.card : ℝ) * ((s:ℝ) + 2 + 7 * H * |β|)) :=
          mul_le_mul hc0.2 hsum (norm_nonneg _) (Nat.cast_nonneg _)
      _ ≤ (Vn Z : ℝ) * ((Vn Z : ℝ) * ((s:ℝ) + 2 + 7 * H * |β|)) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right hcard hB
      _ = _ := by ring
  calc _ ≤ ‖(primeSum b γ - ((ArithmeticFunction.moebius s : ℤ) : ℂ) / (Nat.totient s : ℂ) * kernel b β) -
      (primeSum (a - 1) γ - ((ArithmeticFunction.moebius s : ℤ) : ℂ) / (Nat.totient s : ℂ) *
        kernel (a - 1) β) -
      ∑ t ∈ Icc a b, (if Nat.Coprime t (Vn Z) then (0:ℂ) else (w t : ℂ)) * phase ((t:ℝ) * γ)‖ +
      ‖(c0 (Vn Z) : ℂ) * ∑ e ∈ (Vn Z).divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
        ((∑ t ∈ Icc a b, (if e ∣ t then phase ((t:ℝ) * γ) else 0)) -
          (if s ∣ e then (1 / (e:ℂ)) * ∑ t ∈ Icc a b, phase ((t:ℝ) * β) else 0))‖ := norm_sub_le _ _
    _ ≤ (‖primeSum b γ - ((ArithmeticFunction.moebius s : ℤ) : ℂ) / (Nat.totient s : ℂ) * kernel b β‖ +
        ‖primeSum (a - 1) γ - ((ArithmeticFunction.moebius s : ℤ) : ℂ) / (Nat.totient s : ℂ) *
          kernel (a - 1) β‖ +
        ‖∑ t ∈ Icc a b, (if Nat.Coprime t (Vn Z) then (0:ℂ) else (w t : ℂ)) * phase ((t:ℝ) * γ)‖) +
        (Vn Z : ℝ) ^ 2 * (s + 2 + 7 * H * |β|) := by
          gcongr
          exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ _ := by linarith

def qpoint_N (q c V j : ℕ) : ℕ := c * (V / Nat.gcd q V) + j * (q / Nat.gcd q V)

def qpoint_m (q V : ℕ) : ℕ := q / Nat.gcd q V * V

def qpoint_s (q c V j : ℕ) : ℕ := qpoint_m q V / Nat.gcd (qpoint_N q c V j) (qpoint_m q V)

def qpoint_r (q c V j : ℕ) : ℕ :=
  (qpoint_N q c V j / Nat.gcd (qpoint_N q c V j) (qpoint_m q V)) % qpoint_s q c V j

theorem qpoint_m_pos (q V : ℕ) (hq : 1 ≤ q) (hV : 1 ≤ V) : 0 < qpoint_m q V := by
  unfold qpoint_m
  have h1 : Nat.gcd q V ∣ q := Nat.gcd_dvd_left q V
  have h2 : 0 < q / Nat.gcd q V := Nat.div_pos (Nat.le_of_dvd (by omega) h1) (Nat.gcd_pos_of_pos_left V (by omega))
  positivity

theorem qpoint_rep (q c V j : ℕ) (hq : 1 ≤ q) (hV : 1 ≤ V) :
    1 ≤ qpoint_s q c V j ∧ qpoint_r q c V j < qpoint_s q c V j ∧
      Nat.Coprime (qpoint_r q c V j) (qpoint_s q c V j) ∧ qpoint_s q c V j ∣ qpoint_m q V ∧
      qpoint_s q c V j ≤ q * V ∧
      ∃ m : ℤ, (c : ℝ) / q + (j : ℝ) / V = (qpoint_r q c V j : ℝ) / (qpoint_s q c V j) + m := by
  have hm := qpoint_m_pos q V hq hV
  set N := qpoint_N q c V j with hN
  set mm := qpoint_m q V with hmm
  set g := Nat.gcd N mm with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right N hm
  have hgm : g ∣ mm := Nat.gcd_dvd_right N mm
  have hgN : g ∣ N := Nat.gcd_dvd_left N mm
  have hsdef : qpoint_s q c V j = mm / g := rfl
  have hspos : 0 < mm / g := Nat.div_pos (Nat.le_of_dvd hm hgm) hgpos
  have hrdef : qpoint_r q c V j = (N / g) % (mm / g) := rfl
  have hcop : Nat.Coprime (N / g) (mm / g) := Nat.coprime_div_gcd_div_gcd hgpos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsdef]; exact hspos
  · rw [hrdef, hsdef]; exact Nat.mod_lt _ hspos
  · rw [hrdef, hsdef]
    have : Nat.Coprime (mm / g) (N / g % (mm / g)) := by
      unfold Nat.Coprime
      rw [Nat.gcd_comm, ← Nat.gcd_rec]
      exact hcop.symm
    exact this.symm
  · rw [hsdef]; exact Nat.div_dvd_of_dvd hgm
  · rw [hsdef]
    refine (Nat.div_le_self _ _).trans ?_
    rw [hmm]
    unfold qpoint_m
    exact Nat.mul_le_mul_right V (Nat.div_le_self q _)
  · refine ⟨((N / g / (mm / g) : ℕ) : ℤ), ?_⟩
    have hq1 : Nat.gcd q V ∣ q := Nat.gcd_dvd_left q V
    have hq1V : Nat.gcd q V ∣ V := Nat.gcd_dvd_right q V
    have hq1pos : 0 < Nat.gcd q V := Nat.gcd_pos_of_pos_left V (by omega)
    have eq : q = Nat.gcd q V * (q / Nat.gcd q V) := (Nat.mul_div_cancel' hq1).symm
    have eV : V = Nat.gcd q V * (V / Nat.gcd q V) := (Nat.mul_div_cancel' hq1V).symm
    have hNm : (c : ℝ) / q + (j : ℝ) / V = (N : ℝ) / mm := by
      rw [hN, hmm]
      unfold qpoint_N qpoint_m
      have hq1R : (0:ℝ) < Nat.gcd q V := by exact_mod_cast hq1pos
      have hq2R : (0:ℝ) < (q / Nat.gcd q V : ℕ) := by
        exact_mod_cast Nat.div_pos (Nat.le_of_dvd (by omega) hq1) hq1pos
      have hV2R : (0:ℝ) < (V / Nat.gcd q V : ℕ) := by
        exact_mod_cast Nat.div_pos (Nat.le_of_dvd (by omega) hq1V) hq1pos
      have eqR : (q:ℝ) = (Nat.gcd q V : ℝ) * (q / Nat.gcd q V : ℕ) := by exact_mod_cast eq
      have eVR : (V:ℝ) = (Nat.gcd q V : ℝ) * (V / Nat.gcd q V : ℕ) := by exact_mod_cast eV
      push_cast
      rw [eqR, eVR]
      field_simp
    rw [hNm]
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hgpos.ne'
    have e1 : (N : ℝ) / mm = ((N / g : ℕ) : ℝ) / ((mm / g : ℕ) : ℝ) := by
      rw [Nat.cast_div hgN hgR, Nat.cast_div hgm hgR]
      field_simp
    rw [e1, hrdef, hsdef]
    have e2 := Nat.div_add_mod (N / g) (mm / g)
    have hsR : ((mm / g : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hspos.ne'
    have e2R : ((N / g : ℕ) : ℝ) = ((mm / g : ℕ) : ℝ) * ((N / g / (mm / g) : ℕ) : ℝ) +
        ((N / g % (mm / g) : ℕ) : ℝ) := by exact_mod_cast e2.symm
    rw [e2R, Int.cast_natCast]
    field_simp
    ring

theorem qpoint_s_dvd_of (q c V j : ℕ) (hq : 1 ≤ q) (hqV : q ∣ V) : qpoint_s q c V j ∣ V := by
  have hg : Nat.gcd q V = q := Nat.gcd_eq_left hqV
  have hs : qpoint_s q c V j ∣ qpoint_m q V := by
    unfold qpoint_s; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
  have hm : qpoint_m q V = V := by
    unfold qpoint_m; rw [hg, Nat.div_self (by omega), one_mul]
  rwa [hm] at hs

theorem qpoint_s_nsqf (q c V j : ℕ) (hq : 1 ≤ q) (hVs : Squarefree V)
    (hcq : Nat.Coprime c q) (hqs : ¬ Squarefree q) :
    ArithmeticFunction.moebius (qpoint_s q c V j) = 0 := by
  apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
  obtain ⟨p, hp, hpp⟩ : ∃ p, Nat.Prime p ∧ p * p ∣ q := by
    by_contra hcon
    push Not at hcon
    exact hqs (Nat.squarefree_iff_prime_squarefree.mpr hcon)
  set q1 := Nat.gcd q V with hq1def
  set q2 := q / q1 with hq2def
  set V2 := V / q1 with hV2def
  have hq1q : q1 ∣ q := Nat.gcd_dvd_left q V
  have hq1V : q1 ∣ V := Nat.gcd_dvd_right q V
  have hq1pos : 0 < q1 := Nat.gcd_pos_of_pos_left V (by omega)
  have eq : q = q1 * q2 := (Nat.mul_div_cancel' hq1q).symm
  have eV : V = q1 * V2 := (Nat.mul_div_cancel' hq1V).symm
  have hpq : p ∣ q := (dvd_mul_right p p).trans hpp
  have hpq2 : p ∣ q2 := by
    by_contra hn
    have hc : Nat.Coprime (p * p) q2 :=
      Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn) ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn)
    have h1 : p * p ∣ q1 * q2 := eq ▸ hpp
    have h2 : p * p ∣ q1 := hc.dvd_of_dvd_mul_right h1
    exact Nat.squarefree_iff_prime_squarefree.mp hVs p hp (h2.trans hq1V)
  have hpV2 : ¬ p ∣ V2 := by
    intro h
    have h1 : p * q1 ∣ V := by rw [eV, mul_comm q1 V2]; exact mul_dvd_mul_right h q1
    have h2 : p * q1 ∣ q := by rw [eq, mul_comm q1 q2]; exact mul_dvd_mul_right hpq2 q1
    have h3 : p * q1 ∣ 1 * q1 := by rw [one_mul]; exact Nat.dvd_gcd h2 h1
    have h4 : p ∣ 1 := Nat.dvd_of_mul_dvd_mul_right hq1pos h3
    exact hp.one_lt.ne' (Nat.dvd_one.mp h4)
  have hpc : ¬ p ∣ c := (Nat.Prime.coprime_iff_not_dvd hp).mp (hcq.coprime_dvd_right hpq).symm
  have hpN : ¬ p ∣ qpoint_N q c V j := by
    intro h
    unfold qpoint_N at h
    have h1 : p ∣ j * (q / Nat.gcd q V) := dvd_mul_of_dvd_right hpq2 j
    have h2 : p ∣ c * (V / Nat.gcd q V) := (Nat.dvd_add_left h1).mp h
    rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3
    · exact hpc h3
    · exact hpV2 h3
  set g := Nat.gcd (qpoint_N q c V j) (qpoint_m q V) with hg
  have hcopg : Nat.Coprime (p * p) g := by
    have : Nat.Coprime p g := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpN).coprime_dvd_right
      (Nat.gcd_dvd_left _ _)
    exact Nat.Coprime.mul_left this this
  have hppm : p * p ∣ qpoint_m q V := by
    have h1 : q ∣ q2 * V := by
      calc q = q1 * q2 := eq
        _ ∣ V * q2 := mul_dvd_mul_right hq1V q2
        _ = q2 * V := mul_comm _ _
    exact hpp.trans h1
  have hms : qpoint_m q V = g * qpoint_s q c V j := by
    unfold qpoint_s
    exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  rw [hms] at hppm
  have hps : p * p ∣ qpoint_s q c V j := hcopg.dvd_of_dvd_mul_left hppm
  intro hsq
  exact Nat.squarefree_iff_prime_squarefree.mp hsq p hp hps

theorem qpoint_s_sqf (q c V j : ℕ)
    (hcq : Nat.Coprime c q) (hqs : Squarefree q) :
    Nat.Coprime (q / Nat.gcd q V) V ∧
      qpoint_s q c V j = (q / Nat.gcd q V) * (V / Nat.gcd (qpoint_N q c V j) V) := by
  set q1 := Nat.gcd q V with hq1def
  set q2 := q / q1 with hq2def
  have hq1q : q1 ∣ q := Nat.gcd_dvd_left q V
  have hq1V : q1 ∣ V := Nat.gcd_dvd_right q V
  have eq : q = q1 * q2 := (Nat.mul_div_cancel' hq1q).symm
  have hq2q : q2 ∣ q := Nat.div_dvd_of_dvd hq1q
  have hcop : Nat.Coprime q2 V := by
    apply Nat.coprime_of_dvd
    intro k hk hkq2 hkV
    have hkq : k ∣ q := hkq2.trans hq2q
    have hkq1 : k ∣ q1 := Nat.dvd_gcd hkq hkV
    have : k * k ∣ q := by rw [eq]; exact mul_dvd_mul hkq1 hkq2
    exact Nat.squarefree_iff_prime_squarefree.mp hqs k hk this
  refine ⟨hcop, ?_⟩
  have hNq2 : Nat.Coprime (qpoint_N q c V j) q2 := by
    unfold qpoint_N
    rw [← hq1def, ← hq2def]
    apply (Nat.coprime_add_mul_right_left _ _ _).mpr
    apply Nat.Coprime.mul_left
    · exact hcq.coprime_dvd_right hq2q
    · exact (hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hq1V)).symm
  unfold qpoint_s qpoint_m
  rw [← hq1def, ← hq2def, Nat.Coprime.gcd_mul _ hcop, hNq2, one_mul]
  exact Nat.mul_div_assoc q2 (Nat.gcd_dvd_right _ _)

theorem qpoint_shift_sum (A B V : ℕ) (hV : 1 ≤ V) (hB : Nat.Coprime B V) (F : ℕ → ℝ) :
    ∑ j ∈ Finset.range V, F (Nat.gcd (A + j * B) V) = ∑ x ∈ Finset.range V, F (Nat.gcd x V) := by
  have hmod : ∀ j, Nat.gcd (A + j * B) V = Nat.gcd ((A + j * B) % V) V := by
    intro j
    rw [Nat.gcd_comm, Nat.gcd_rec]
  simp_rw [hmod]
  have hinj : Set.InjOn (fun j => (A + j * B) % V) (Finset.range V : Set ℕ) := by
    intro j hj j' hj' h
    simp only [Finset.coe_range, Set.mem_Iio] at hj hj'
    have h1 : A + j * B ≡ A + j' * B [MOD V] := h
    have h2 : j * B ≡ j' * B [MOD V] := Nat.ModEq.add_left_cancel' A h1
    have h3 : j ≡ j' [MOD V] := Nat.ModEq.cancel_right_of_coprime (by
      rw [Nat.gcd_comm]; exact hB) h2
    have h4 : j % V = j' % V := h3
    rwa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at h4
  have himg : (Finset.range V).image (fun j => (A + j * B) % V) = Finset.range V := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    · rw [Finset.card_image_of_injOn hinj]
  conv_rhs => rw [← himg]
  rw [Finset.sum_image hinj]

theorem qpoint_gcd_sum (V : ℕ) (hV : Squarefree V) :
    ∑ x ∈ Finset.range V, (1:ℝ) / (Nat.totient (V / Nat.gcd x V) : ℝ) ^ 2 =
      (V : ℝ) / (Nat.totient V : ℝ) := by
  have hV0 : V ≠ 0 := hV.ne_zero
  have hc : ∀ x, Nat.gcd x V = Nat.gcd V x := fun x => Nat.gcd_comm x V
  simp_rw [hc]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range V) (t := V.divisors)
    (g := fun x => Nat.gcd V x) (fun x _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left V x, hV0⟩)]
  have hfib : ∀ d ∈ V.divisors, ∑ x ∈ (Finset.range V).filter (fun x => Nat.gcd V x = d),
      (1:ℝ) / (Nat.totient (V / Nat.gcd V x) : ℝ) ^ 2 = (1:ℝ) / (Nat.totient (V / d) : ℝ) := by
    intro d hd
    have hdV := Nat.dvd_of_mem_divisors hd
    rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const,
      ← Nat.totient_div_of_dvd hdV, nsmul_eq_mul]
    have hpos : (0:ℝ) < Nat.totient (V / d) := by
      have : 0 < V / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hV0) hdV)
        (Nat.pos_of_mem_divisors hd)
      exact_mod_cast Nat.totient_pos.mpr this
    field_simp
  rw [Finset.sum_congr rfl hfib, Nat.sum_div_divisors V (fun e => (1:ℝ) / (Nat.totient e : ℝ)),
    qpoint_sum_inv_totient V hV]

theorem qpoint_model_sum (q c Z : ℕ) (hq : 1 ≤ q) (hcq : Nat.Coprime c q) :
    ∑ j ∈ Finset.range (Vn Z), ‖(if qpoint_s q c (Vn Z) j ∣ Vn Z then (0:ℂ) else
        ((ArithmeticFunction.moebius (qpoint_s q c (Vn Z) j) : ℤ) : ℂ) /
          (Nat.totient (qpoint_s q c (Vn Z) j) : ℂ))‖ ^ 2 ≤
      if Squarefree q ∧ ¬ q ∣ Vn Z then
        c0 (Vn Z) / (Nat.totient (q / Nat.gcd q (Vn Z)) : ℝ) ^ 2 else 0 := by
  have hV1 : 1 ≤ Vn Z := qpoint_Vn_pos Z
  have hVs := qpoint_Vn_sqf Z
  by_cases hqs : Squarefree q
  · by_cases hqV : q ∣ Vn Z
    · rw [qpoint_ifn (fun h => h.2 hqV)]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro j _
      rw [qpoint_ifp (qpoint_s_dvd_of q c (Vn Z) j hq hqV)]
      simp
    · rw [qpoint_ifp ⟨hqs, hqV⟩]
      set q2 := q / Nat.gcd q (Vn Z) with hq2
      have hq2pos : 0 < q2 := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _))
        (Nat.gcd_pos_of_pos_left _ (by omega))
      have hphi2 : (0:ℝ) < Nat.totient q2 := by exact_mod_cast Nat.totient_pos.mpr hq2pos
      have hterm : ∀ j ∈ Finset.range (Vn Z), ‖(if qpoint_s q c (Vn Z) j ∣ Vn Z then (0:ℂ) else
          ((ArithmeticFunction.moebius (qpoint_s q c (Vn Z) j) : ℤ) : ℂ) /
            (Nat.totient (qpoint_s q c (Vn Z) j) : ℂ))‖ ^ 2 ≤
          (1 / (Nat.totient q2 : ℝ) ^ 2) *
            ((1:ℝ) / (Nat.totient (Vn Z / Nat.gcd (c * (Vn Z / Nat.gcd q (Vn Z)) + j * q2) (Vn Z)) : ℝ) ^ 2) := by
        intro j _
        obtain ⟨hcop, hs⟩ := qpoint_s_sqf q c (Vn Z) j hcq hqs
        set e := Vn Z / Nat.gcd (c * (Vn Z / Nat.gcd q (Vn Z)) + j * q2) (Vn Z) with he
        have hsN : qpoint_s q c (Vn Z) j = q2 * e := by rw [hs]; rfl
        have hepos : 0 < e := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _))
          (Nat.gcd_pos_of_pos_right _ (by omega))
        have hphie : (0:ℝ) < Nat.totient e := by exact_mod_cast Nat.totient_pos.mpr hepos
        have hcope : Nat.Coprime q2 e := hcop.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
        have htot : Nat.totient (qpoint_s q c (Vn Z) j) = Nat.totient q2 * Nat.totient e := by
          rw [hsN, Nat.totient_mul hcope]
        have hb : ‖(if qpoint_s q c (Vn Z) j ∣ Vn Z then (0:ℂ) else
            ((ArithmeticFunction.moebius (qpoint_s q c (Vn Z) j) : ℤ) : ℂ) /
              (Nat.totient (qpoint_s q c (Vn Z) j) : ℂ))‖ ≤
            1 / ((Nat.totient q2 : ℝ) * Nat.totient e) := by
          split_ifs
          · rw [norm_zero]; positivity
          · rw [norm_div, Complex.norm_intCast, Complex.norm_natCast, htot]
            push_cast
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        calc _ ≤ (1 / ((Nat.totient q2 : ℝ) * Nat.totient e)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hb 2
          _ = _ := by field_simp
      refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
      rw [← Finset.mul_sum]
      have hcopB : Nat.Coprime q2 (Vn Z) := (qpoint_s_sqf q c (Vn Z) 0 hcq hqs).1
      rw [qpoint_shift_sum (c * (Vn Z / Nat.gcd q (Vn Z))) q2 (Vn Z) hV1 hcopB
        (fun d => (1:ℝ) / (Nat.totient (Vn Z / d) : ℝ) ^ 2)]
      rw [qpoint_gcd_sum (Vn Z) hVs]
      unfold c0
      ring
  · rw [qpoint_ifn (fun h => hqs h.1)]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro j _
    rw [qpoint_s_nsqf q c (Vn Z) j hq hVs hcq hqs]
    split_ifs <;> simp

theorem qpoint_K_bound (a b H : ℕ) (β : ℝ) (hbH : b ≤ H) (hβ : |β| ≤ 1 / 2) :
    ‖∑ t ∈ Icc a b, phase ((t:ℝ) * β)‖ ≤ 2 * ((H:ℝ) + 1) / (1 + H * |β|) := by
  have hH0 : (0:ℝ) ≤ H := Nat.cast_nonneg H
  have hb0 : 0 ≤ |β| := abs_nonneg β
  have hden : 0 < 1 + (H:ℝ) * |β| := by positivity
  rw [le_div_iff₀ hden]
  have h1 : ‖∑ t ∈ Icc a b, phase ((t:ℝ) * β)‖ ≤ H + 1 := by
    refine (norm_sum_le _ _).trans ?_
    simp only [qpoint_norm_phase, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
    have : b + 1 - a ≤ H + 1 := by omega
    exact_mod_cast this
  by_cases hz : β = 0
  · have : |β| = 0 := by rw [hz, abs_zero]
    rw [this, mul_zero, add_zero, mul_one]
    linarith
  · have hbpos : 0 < |β| := abs_pos.mpr hz
    have hdist : ∀ n : ℤ, |β| ≤ |β - n| := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp
      · have hn1 : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
        have := abs_sub_abs_le_abs_sub (n:ℝ) β
        rw [abs_sub_comm] at this
        linarith
    have hge := qpoint_phase_sub_one_ge β |β| hdist
    have hpos : 0 < ‖phase β - 1‖ := lt_of_lt_of_le (by positivity) hge
    have hne : phase β ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at hpos; exact lt_irrefl _ hpos
    have h2 := qpoint_geom β a b hne
    have h3 : ‖∑ t ∈ Icc a b, phase ((t:ℝ) * β)‖ * |β| ≤ 1 / 2 := by
      have : 2 / ‖phase β - 1‖ ≤ 2 / (4 * |β|) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hge
      have h4 : ‖∑ t ∈ Icc a b, phase ((t:ℝ) * β)‖ ≤ 2 / (4 * |β|) := h2.trans this
      calc _ ≤ 2 / (4 * |β|) * |β| := mul_le_mul_of_nonneg_right h4 hb0
        _ = 1 / 2 := by field_simp; norm_num
    have hn := norm_nonneg (∑ t ∈ Icc a b, phase ((t:ℝ) * β))
    nlinarith

theorem qpoint_Gs_triv (V a b H : ℕ) (γ : ℝ) (hV : 0 < V) (ha : 1 ≤ a) (hbH : b ≤ H) (hH : 1 ≤ H) :
    ‖Gs V a b γ‖ ≤ H * (Real.log H + V) := by
  unfold Gs
  have hc0 := qpoint_c0_le V hV
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ t ∈ Icc a b, ‖((gW V a b t : ℝ) : ℂ) * ephase ((t : ℝ) * γ)‖ ≤ Real.log H + V := by
    intro t ht
    have ht' := Finset.mem_Icc.mp ht
    rw [norm_mul, qpoint_ephase_eq, qpoint_norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hwt : 0 ≤ w t ∧ w t ≤ Real.log H := by
      unfold w
      split_ifs with hp
      · refine ⟨Real.log_nonneg (by exact_mod_cast hp.one_le), Real.log_le_log
          (by exact_mod_cast hp.pos) (by exact_mod_cast (by omega : t ≤ H))⟩
      · refine ⟨le_rfl, Real.log_nonneg ?_⟩
        exact_mod_cast (by omega : 1 ≤ H)
    unfold gW
    split_ifs
    · rw [abs_le]; constructor <;> linarith [hc0.1, hc0.2, hwt.1, hwt.2]
    · rw [abs_zero]
      have : 0 ≤ Real.log H := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H))
      have : (0:ℝ) ≤ V := Nat.cast_nonneg V
      linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
  have hl : 0 ≤ Real.log H + V := by
    have : 0 ≤ Real.log H := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H))
    positivity
  apply mul_le_mul_of_nonneg_right _ hl
  exact_mod_cast (by omega : b + 1 - a ≤ H)

theorem qpoint_L_le_R (H : ℝ) (hH : 16 ≤ H) : 1 + Real.log H ≤ Real.sqrt H := by
  set R := Real.sqrt H with hR
  have hR4 : 4 ≤ R := by
    rw [hR, show (4:ℝ) = Real.sqrt 16 by
      rw [show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hH
  have hlog : Real.log H = 2 * Real.log R := by
    rw [hR, Real.log_sqrt (by linarith)]; ring
  have h1 : Real.log (R / 4) ≤ R / 4 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log R = Real.log 4 + Real.log (R / 4) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
  have h3 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h4 := Real.log_two_lt_d9
  rw [hlog, h2, h3]
  linarith

theorem qpoint_err_bound (D H R L V q s β : ℝ) (hD : 0 < D) (hR : 4 ≤ R) (hHR : H = R ^ 2)
    (hL1 : 1 ≤ L) (hLR : L ≤ R) (hV0 : 0 ≤ V) (hVL : V ≤ L) (hq1 : 1 ≤ q) (hqR : q ≤ R) (hs0 : 0 ≤ s)
    (hsq : s ≤ q * V) (hβq : |β| * q * R ≤ 1) :
    (2 * (Real.sqrt (D * H * s * (1 + H * |β|) * L ^ 4) + 4 * s + 17) + V +
        V ^ 2 * (s + 2 + 7 * H * |β|)) ^ 2 ≤ (32 * D + 7460) * R ^ 3 * L ^ 5 := by
  have hb0 : 0 ≤ |β| := abs_nonneg β
  have hR0 : 0 < R := by linarith
  have hq0 : 0 < q := by linarith
  have hHb0 : 0 ≤ H * |β| := by rw [hHR]; positivity
  have hHb : H * |β| * q ≤ R := by
    rw [hHR]
    have := mul_le_mul_of_nonneg_left hβq hR0.le
    calc R ^ 2 * |β| * q = R * (|β| * q * R) := by ring
      _ ≤ R * 1 := this
      _ = R := mul_one R
  have hHbR : H * |β| ≤ R := by
    have : H * |β| * 1 ≤ H * |β| * q := mul_le_mul_of_nonneg_left hq1 hHb0
    linarith
  have hsL : s ≤ q * L := hsq.trans (mul_le_mul_of_nonneg_left hVL hq0.le)
  have hsRL : s ≤ R * L := hsL.trans (mul_le_mul_of_nonneg_right hqR (by linarith))
  have hRL : 1 ≤ R * L := one_le_mul_of_one_le_of_one_le (by linarith) hL1
  have hRRL : R ≤ R * L := le_mul_of_one_le_right hR0.le hL1
  have e1 : s * (H * |β|) ≤ R * L := by
    have h1 : s * (H * |β|) * q ≤ (R * L) * q := by
      calc s * (H * |β|) * q = s * (H * |β| * q) := by ring
        _ ≤ (q * L) * R := mul_le_mul hsL hHb (by positivity) (by positivity)
        _ = (R * L) * q := by ring
    exact le_of_mul_le_mul_right h1 hq0
  have hsHb : s * (1 + H * |β|) ≤ 2 * R * L := by
    have : s * (1 + H * |β|) = s + s * (H * |β|) := by ring
    rw [this]
    linarith
  have hX0 : 0 ≤ D * H * s * (1 + H * |β|) * L ^ 4 := by rw [hHR]; positivity
  have hXb : D * H * s * (1 + H * |β|) * L ^ 4 ≤ 2 * D * R ^ 3 * L ^ 5 := by
    have : D * H * s * (1 + H * |β|) * L ^ 4 = D * H * L ^ 4 * (s * (1 + H * |β|)) := by ring
    rw [this]
    calc D * H * L ^ 4 * (s * (1 + H * |β|)) ≤ D * H * L ^ 4 * (2 * R * L) :=
          mul_le_mul_of_nonneg_left hsHb (by rw [hHR]; positivity)
      _ = 2 * D * R ^ 3 * L ^ 5 := by rw [hHR]; ring
  obtain ⟨T1, hT1⟩ : ∃ T1, T1 = 2 * Real.sqrt (D * H * s * (1 + H * |β|) * L ^ 4) := ⟨_, rfl⟩
  have hT1sq : T1 ^ 2 = 4 * (D * H * s * (1 + H * |β|) * L ^ 4) := by
    rw [hT1, mul_pow, Real.sq_sqrt hX0]; norm_num
  have hT10 : 0 ≤ T1 := by rw [hT1]; positivity
  obtain ⟨T2, hT2⟩ : ∃ T2, T2 = 8 * s + 34 := ⟨_, rfl⟩
  obtain ⟨T4, hT4⟩ : ∃ T4, T4 = V ^ 2 * (s + 2 + 7 * H * |β|) := ⟨_, rfl⟩
  have hT2b : T2 ≤ 42 * (R * L) := by rw [hT2]; linarith
  have hT4b : T4 ≤ 10 * R * L ^ 3 := by
    rw [hT4]
    have hin : s + 2 + 7 * H * |β| ≤ 10 * (R * L) := by linarith
    have hV2 : V ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hV0 hVL 2
    calc V ^ 2 * (s + 2 + 7 * H * |β|) ≤ L ^ 2 * (10 * (R * L)) :=
          mul_le_mul hV2 hin (by linarith) (by positivity)
      _ = 10 * R * L ^ 3 := by ring
  have hT40 : 0 ≤ T4 := by
    rw [hT4]
    have : 0 ≤ s + 2 + 7 * H * |β| := by linarith
    positivity
  have hexp : 2 * (Real.sqrt (D * H * s * (1 + H * |β|) * L ^ 4) + 4 * s + 17) + V +
      V ^ 2 * (s + 2 + 7 * H * |β|) = T1 + T2 + V + T4 := by
    rw [hT1, hT2, hT4]; ring
  rw [hexp]
  have hT20 : 0 ≤ T2 := by rw [hT2]; positivity
  have hsq4 : (T1 + T2 + V + T4) ^ 2 ≤ 4 * (T1 ^ 2 + T2 ^ 2 + V ^ 2 + T4 ^ 2) := by
    nlinarith [sq_nonneg (T1 - T2), sq_nonneg (T1 - V), sq_nonneg (T1 - T4), sq_nonneg (T2 - V),
      sq_nonneg (T2 - T4), sq_nonneg (V - T4)]
  have hR3 : 1 ≤ R ^ 3 := one_le_pow₀ (by linarith)
  have hL2 : L ^ 2 ≤ L ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
  have hR2 : R ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have b1 : T1 ^ 2 ≤ 8 * D * R ^ 3 * L ^ 5 := by rw [hT1sq]; linarith
  have b2 : T2 ^ 2 ≤ 1764 * (R ^ 3 * L ^ 5) := by
    have h1 : T2 ^ 2 ≤ (42 * (R * L)) ^ 2 := pow_le_pow_left₀ hT20 hT2b 2
    have e : (42 * (R * L)) ^ 2 = 1764 * (R ^ 2 * L ^ 2) := by ring
    have h2 : R ^ 2 * L ^ 2 ≤ R ^ 3 * L ^ 5 := mul_le_mul hR2 hL2 (by positivity) (by positivity)
    rw [e] at h1
    linarith
  have b3 : V ^ 2 ≤ R ^ 3 * L ^ 5 := by
    have h1 : V ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hV0 hVL 2
    have h2 : L ^ 5 ≤ R ^ 3 * L ^ 5 := le_mul_of_one_le_left (by positivity) hR3
    linarith
  have b4 : T4 ^ 2 ≤ 100 * (R ^ 3 * L ^ 5) := by
    have h1 : T4 ^ 2 ≤ (10 * R * L ^ 3) ^ 2 := pow_le_pow_left₀ hT40 hT4b 2
    have e : (10 * R * L ^ 3) ^ 2 = 100 * (R ^ 2 * L ^ 6) := by ring
    have h2 : R ^ 2 * L ^ 6 ≤ R ^ 3 * L ^ 5 := by
      have e2 : R ^ 3 * L ^ 5 - R ^ 2 * L ^ 6 = R ^ 2 * L ^ 5 * (R - L) := by ring
      have : 0 ≤ R ^ 2 * L ^ 5 * (R - L) := mul_nonneg (by positivity) (by linarith)
      linarith
    rw [e] at h1
    linarith
  have hfin : 4 * (T1 ^ 2 + T2 ^ 2 + V ^ 2 + T4 ^ 2) ≤ (32 * D + 7460) * R ^ 3 * L ^ 5 := by
    have : (32 * D + 7460) * R ^ 3 * L ^ 5 =
        4 * (8 * D * R ^ 3 * L ^ 5 + 1764 * (R ^ 3 * L ^ 5) + R ^ 3 * L ^ 5 + 100 * (R ^ 3 * L ^ 5)) := by
      ring
    rw [this]
    linarith
  linarith

theorem qpoint_sq_le (g mk : ℂ) (Eb E5 : ℝ) (h : ‖g - mk‖ ≤ Eb) (hE : Eb ^ 2 ≤ E5) :
    ‖g‖ ^ 2 ≤ 2 * ‖mk‖ ^ 2 + 2 * E5 := by
  have h1 : ‖g‖ ≤ ‖mk‖ + Eb := (norm_le_norm_add_norm_sub' g mk).trans (add_le_add le_rfl h)
  have h2 : ‖g‖ ^ 2 ≤ (‖mk‖ + Eb) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖mk‖ - Eb)]

end KcMC

namespace KcMC
open Finset

/-- Pointwise bound for the class square function near c/q: the models cancel exactly when
q divides V (this is why the density V/phi(V) appears) and have size 1/phi(q/(q,V)) otherwise. -/
theorem Q_pointwise : ∃ C : ℝ, 0 < C ∧ ∀ (H Z a b q c : ℕ) (β : ℝ), 16 ≤ H → 2 ≤ Z →
    (Vn Z : ℝ) ≤ Real.log ((H : ℝ) + 1) → 1 ≤ a → b ≤ H → 1 ≤ q → (q : ℝ) ≤ Real.sqrt H →
    Nat.Coprime c q → |β| ≤ 1 / ((q : ℝ) * Real.sqrt H) →
      Qs (Vn Z) a b ((c : ℝ) / q + β) ≤
        (if Squarefree q ∧ ¬ q ∣ Vn Z then
          8 * c0 (Vn Z) / (Vn Z : ℝ) * ((H : ℝ) + 1) ^ 2 /
            ((1 + (H : ℝ) * |β|) ^ 2 * ((Nat.totient (q / Nat.gcd q (Vn Z)) : ℝ)) ^ 2)
         else 0) + C * (H : ℝ) ^ (3/2 : ℝ) * (1 + Real.log H) ^ 5 := by
  obtain ⟨D, hD, hG0⟩ := grh_pointwise
  have hG : qpoint_GRH D := hG0
  refine ⟨64 * D + 20000, by positivity, ?_⟩
  intro H Z a b q c β hH hZ hVlog ha hbH hq hqR hcq hβ
  have hH16 : (16:ℝ) ≤ H := by exact_mod_cast hH
  obtain ⟨R, hRdef⟩ : ∃ R, R = Real.sqrt (H:ℝ) := ⟨_, rfl⟩
  rw [← hRdef] at hqR hβ
  have hR4 : 4 ≤ R := by
    rw [hRdef, show (4:ℝ) = Real.sqrt 16 by
      rw [show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hH16
  have hR0 : 0 < R := by linarith
  have hHR : (H:ℝ) = R ^ 2 := by rw [hRdef, Real.sq_sqrt (by linarith)]
  have hLR : 1 + Real.log H ≤ R := by rw [hRdef]; exact qpoint_L_le_R H hH16
  have hlogH : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
  have hL1 : 1 ≤ 1 + Real.log H := by linarith
  have hVL : (Vn Z : ℝ) ≤ 1 + Real.log H := by
    refine hVlog.trans ?_
    have h1 : Real.log ((H:ℝ) + 1) ≤ Real.log (2 * H) := Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (2 * (H:ℝ)) = Real.log 2 + Real.log H := Real.log_mul (by norm_num) (by linarith)
    have h3 := Real.log_two_lt_d9
    linarith
  have hpow : (H:ℝ) ^ (3/2 : ℝ) = R ^ 3 := by
    rw [hRdef, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [hpow]
  have hV1 : 1 ≤ Vn Z := qpoint_Vn_pos Z
  have hVR : (1:ℝ) ≤ Vn Z := by exact_mod_cast hV1
  have hc0 := qpoint_c0_le (Vn Z) (qpoint_Vn_pos Z)
  have hMdl0 : 0 ≤ (if Squarefree q ∧ ¬ q ∣ Vn Z then
          8 * c0 (Vn Z) / (Vn Z : ℝ) * ((H : ℝ) + 1) ^ 2 /
            ((1 + (H : ℝ) * |β|) ^ 2 * ((Nat.totient (q / Nat.gcd q (Vn Z)) : ℝ)) ^ 2)
         else 0) := by
    split_ifs
    · have := hc0.1
      positivity
    · exact le_rfl
  have hRL : 0 ≤ R ^ 3 * (1 + Real.log H) ^ 5 := by positivity
  have hqR1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hβ' : |β| * q * R ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hβ
    linarith
  have hβhalf : |β| ≤ 1 / 2 := by
    have : |β| * 4 ≤ |β| * (q * R) := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg β)
    linarith
  unfold Qs
  by_cases hab : b < a
  · have hz : ∀ γ : ℝ, Gs (Vn Z) a b γ = 0 := by
      intro γ
      unfold Gs
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    simp only [hz, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      mul_zero]
    positivity
  have hab' : a ≤ b := by omega
  have hVpos : (0:ℝ) < Vn Z := by linarith
  by_cases hsm : 2 * (Vn Z : ℝ) ^ 2 ≤ R
  · -- main case
    set E5 := (32 * D + 7460) * R ^ 3 * (1 + Real.log H) ^ 5 with hE5
    set K := ∑ t ∈ Icc a b, Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.phase ((t:ℝ) * β) with hK
    have hj : ∀ j ∈ Finset.range (Vn Z),
        ‖Gs (Vn Z) a b ((c : ℝ) / q + β + (j : ℝ) / (Vn Z : ℝ))‖ ^ 2 ≤
          2 * (‖(if qpoint_s q c (Vn Z) j ∣ Vn Z then (0:ℂ) else
            ((ArithmeticFunction.moebius (qpoint_s q c (Vn Z) j) : ℤ) : ℂ) /
              (Nat.totient (qpoint_s q c (Vn Z) j) : ℂ))‖ ^ 2 * ‖K‖ ^ 2) + 2 * E5 := by
      intro j _
      obtain ⟨hs1, hrs, hcop, _, hsle, m, hm⟩ := qpoint_rep q c (Vn Z) j hq hV1
      have hγ : (c : ℝ) / q + β + (j : ℝ) / (Vn Z : ℝ) =
          (qpoint_r q c (Vn Z) j : ℝ) / (qpoint_s q c (Vn Z) j) + β + m := by linarith
      have hsR : ((qpoint_s q c (Vn Z) j : ℕ) : ℝ) ≤ q * (Vn Z : ℝ) := by exact_mod_cast hsle
      have hs0 : (0:ℝ) ≤ (qpoint_s q c (Vn Z) j : ℕ) := Nat.cast_nonneg _
      have hsmall : 2 * ((qpoint_s q c (Vn Z) j : ℕ) : ℝ) * (Vn Z) * |β| ≤ 1 := by
        have hb0 := abs_nonneg β
        have h1 : 2 * ((qpoint_s q c (Vn Z) j : ℕ) : ℝ) * (Vn Z) * |β| ≤
            2 * (q * (Vn Z : ℝ)) * (Vn Z) * |β| := by
          have := mul_le_mul_of_nonneg_right hsR (by positivity : (0:ℝ) ≤ 2 * (Vn Z) * |β|)
          linarith
        have h2 : 2 * (q * (Vn Z : ℝ)) * (Vn Z) * |β| = (2 * (Vn Z : ℝ) ^ 2) * (|β| * q) := by ring
        have h3 : (2 * (Vn Z : ℝ) ^ 2) * (|β| * q) ≤ R * (|β| * q) :=
          mul_le_mul_of_nonneg_right hsm (by positivity)
        have h4 : R * (|β| * q) = |β| * q * R := by ring
        linarith
      have pw := qpoint_pw D hD hG H Z a b (qpoint_s q c (Vn Z) j) (qpoint_r q c (Vn Z) j) m β
        ((c : ℝ) / q + β + (j : ℝ) / (Vn Z : ℝ)) ha hab' hbH hs1 hrs hcop hβhalf hsmall hγ
      have err := qpoint_err_bound D H R (1 + Real.log H) (Vn Z) q (qpoint_s q c (Vn Z) j) β hD hR4
        hHR hL1 hLR (by positivity) hVL hqR1 hqR hs0 hsR hβ'
      have := qpoint_sq_le _ _ _ _ pw err
      rw [norm_mul, mul_pow] at this
      exact this
    have hsum := Finset.sum_le_sum hj
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul] at hsum
    have hW := qpoint_model_sum q c Z hq hcq
    have hKb := qpoint_K_bound a b H β hbH hβhalf
    have hK2 : ‖K‖ ^ 2 ≤ (2 * ((H:ℝ) + 1) / (1 + H * |β|)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hKb 2
    set W := ∑ j ∈ Finset.range (Vn Z), ‖(if qpoint_s q c (Vn Z) j ∣ Vn Z then (0:ℂ) else
            ((ArithmeticFunction.moebius (qpoint_s q c (Vn Z) j) : ℤ) : ℂ) /
              (Nat.totient (qpoint_s q c (Vn Z) j) : ℂ))‖ ^ 2 with hWdef
    have hW0 : 0 ≤ W := Finset.sum_nonneg (fun _ _ => by positivity)
    have hmodel : 1 / (Vn Z : ℝ) * (2 * (W * ‖K‖ ^ 2)) ≤
        (if Squarefree q ∧ ¬ q ∣ Vn Z then
          8 * c0 (Vn Z) / (Vn Z : ℝ) * ((H : ℝ) + 1) ^ 2 /
            ((1 + (H : ℝ) * |β|) ^ 2 * ((Nat.totient (q / Nat.gcd q (Vn Z)) : ℝ)) ^ 2)
         else 0) := by
      split_ifs with hcond
      · rw [qpoint_ifp hcond] at hW
        have hden : 0 < 1 + (H:ℝ) * |β| := by positivity
        have hphi : (0:ℝ) < Nat.totient (q / Nat.gcd q (Vn Z)) := by
          have : 0 < q / Nat.gcd q (Vn Z) := Nat.div_pos (Nat.le_of_dvd (by omega)
            (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ (by omega))
          exact_mod_cast Nat.totient_pos.mpr this
        have hK0 : 0 ≤ ‖K‖ ^ 2 := by positivity
        calc 1 / (Vn Z : ℝ) * (2 * (W * ‖K‖ ^ 2))
            ≤ 1 / (Vn Z : ℝ) * (2 * ((c0 (Vn Z) / (Nat.totient (q / Nat.gcd q (Vn Z)) : ℝ) ^ 2) *
                (2 * ((H:ℝ) + 1) / (1 + H * |β|)) ^ 2)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              exact mul_le_mul hW hK2 hK0 (by have := hc0.1; positivity)
          _ = _ := by field_simp; ring
      · rw [qpoint_ifn hcond] at hW
        have : W = 0 := le_antisymm hW hW0
        rw [this]; simp
    have hE5C : 2 * E5 ≤ (64 * D + 20000) * R ^ 3 * (1 + Real.log H) ^ 5 := by
      rw [hE5]
      nlinarith
    calc 1 / (Vn Z : ℝ) * ∑ j ∈ Finset.range (Vn Z),
          ‖Gs (Vn Z) a b ((c : ℝ) / q + β + (j : ℝ) / (Vn Z : ℝ))‖ ^ 2
        ≤ 1 / (Vn Z : ℝ) * (2 * (W * ‖K‖ ^ 2) + (Vn Z : ℝ) * (2 * E5)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 / (Vn Z : ℝ) * (2 * (W * ‖K‖ ^ 2)) + 2 * E5 := by field_simp
      _ ≤ _ := add_le_add hmodel hE5C
  · -- small H relative to V
    push Not at hsm
    have hj : ∀ j ∈ Finset.range (Vn Z),
        ‖Gs (Vn Z) a b ((c : ℝ) / q + β + (j : ℝ) / (Vn Z : ℝ))‖ ^ 2 ≤
          8 * (R ^ 3 * (1 + Real.log H) ^ 5) := by
      intro j _
      have h1 := qpoint_Gs_triv (Vn Z) a b H ((c : ℝ) / q + β + (j : ℝ) / (Vn Z : ℝ))
        (qpoint_Vn_pos Z) ha hbH (by omega)
      have h2 : (H:ℝ) * (Real.log H + Vn Z) ≤ R ^ 2 * (2 * (1 + Real.log H)) := by
        calc (H:ℝ) * (Real.log H + Vn Z) ≤ H * (2 * (1 + Real.log H)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = R ^ 2 * (2 * (1 + Real.log H)) := by rw [← hHR]
      have h3 := pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
      have hL2 : (Vn Z : ℝ) ^ 2 ≤ (1 + Real.log H) ^ 2 := pow_le_pow_left₀ (by positivity) hVL 2
      have hRb : R ≤ 2 * (1 + Real.log H) ^ 2 := by linarith
      have e1 : (R ^ 2 * (2 * (1 + Real.log H))) ^ 2 = 4 * R ^ 3 * (R * (1 + Real.log H) ^ 2) := by ring
      have e2 : R * (1 + Real.log H) ^ 2 ≤ 2 * (1 + Real.log H) ^ 4 := by
        have := mul_le_mul_of_nonneg_right hRb (by positivity : (0:ℝ) ≤ (1 + Real.log H) ^ 2)
        linarith
      have e3 : (1 + Real.log H) ^ 4 ≤ (1 + Real.log H) ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
      have e4 : 4 * R ^ 3 * (R * (1 + Real.log H) ^ 2) ≤ 4 * R ^ 3 * (2 * (1 + Real.log H) ^ 5) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [e1] at h3
      linarith
    have hsum := Finset.sum_le_sum hj
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    calc 1 / (Vn Z : ℝ) * ∑ j ∈ Finset.range (Vn Z),
          ‖Gs (Vn Z) a b ((c : ℝ) / q + β + (j : ℝ) / (Vn Z : ℝ))‖ ^ 2
        ≤ 1 / (Vn Z : ℝ) * ((Vn Z : ℝ) * (8 * (R ^ 3 * (1 + Real.log H) ^ 5))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 8 * (R ^ 3 * (1 + Real.log H) ^ 5) := by field_simp
      _ ≤ _ := by nlinarith

end KcMC

