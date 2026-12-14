import Conjectures.Goldbach.ZwsSharp.FixedCells
import Conjectures.Goldbach.ZwsSharp.FixedPair
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Tactic.Ring

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: FixedLow, Vaughan, Liouville. Grouped and scoped for this proof. -/
/- FixedLow.lean -/
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset SpectralChen.Matrix Real Filter
open scoped Classical

theorem mesh_control {δ η : ℝ} (hδ : 0 < δ) (hd : δ < 1) (he : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∃ K : ℕ, 4 ≤ K ∧
      ((edges N K).card:ℝ) ≤ 10*(N:ℝ)^(1-δ/6) ∧
      ∀ S ⊆ Icc 1 N, ((cells S K).card:ℝ) ≤ 4*(N:ℝ)^(δ/6+η) := by
  have hl := (tendsto_rpow_atTop (show 0 < δ/6 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually (eventually_ge_atTop 4),
    log_loss_eventually 1 logScale_pos he, eventually_ge_atTop 1] with N hN hL h₁
  change 4 ≤ (N:ℝ)^(δ/6) at hN
  have hp : 0 < (N:ℝ) := by exact_mod_cast h₁
  let K := ⌈(N:ℝ)^(δ/6)⌉₊
  have hk : (N:ℝ)^(δ/6) ≤ K := Nat.le_ceil _
  have hk' : (K:ℝ) ≤ 2*(N:ℝ)^(δ/6) :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ (N:ℝ)^(δ/6))).le.trans (by linarith)
  have hk₄ : 4 ≤ K := by exact_mod_cast hN.trans hk
  refine ⟨K,hk₄,?_,?_⟩
  · have ht : ((3*N/K : ℕ):ℝ) ≤ 3*(N:ℝ)^(1-δ/6) := by
      apply le_of_mul_le_mul_right _ (show 0 < (N:ℝ)^(δ/6) by positivity)
      calc
        _ ≤ ((3*N/K : ℕ):ℝ)*K := mul_le_mul_of_nonneg_left hk (by positivity)
        _ ≤ 3*(N:ℝ) := by exact_mod_cast Nat.div_mul_le_self (3*N) K
        _ = _ := by rw [mul_assoc, ← rpow_add hp, sub_add_cancel, rpow_one]
    have hq := one_le_rpow (show 1 ≤ (N:ℝ) by exact_mod_cast h₁)
      (show 0 ≤ 1-δ/6 by linarith)
    refine (Nat.cast_le.mpr (edges_card N K)).trans ?_
    push_cast
    linarith
  · intro S hS
    have ht := Real.natLog_le_logb N 2
    rw [logb, div_eq_mul_inv, Nat.cast_ofNat] at ht
    have h₂ : 0 < log 2 := log_pos (by norm_num)
    have h₃ := log_nonneg (show 1 ≤ (N:ℝ) by exact_mod_cast h₁)
    have h₄ : 0 < (log 2)⁻¹ := by positivity
    rw [pow_one,logScale] at hL
    have hb : ((Nat.log 2 N:ℕ):ℝ)+1 ≤ (N:ℝ)^η := by nlinarith
    refine (Nat.cast_le.mpr (cells_card (by omega : 0 < K) hS)).trans ?_
    push_cast
    rw [rpow_add hp]
    exact (mul_le_mul hb (mul_le_mul_of_nonneg_left hk' (by norm_num : (0:ℝ) ≤ 2))
      (by positivity) (by positivity)).trans_eq (by ring)

theorem lowD_scales {N δ η : ℝ} (hp : 0 < N) :
    2*(N*(10*N^(1-δ/6)*(N^η*N^η)^2)) +
    2*((4*N^(δ/6+η))^2*(N^η*(64*N^(2-δ/2+η)))) =
    2068*N^(2-δ/6+4*η) := by
  have h₁ : N*N^(1-δ/6)*(N^η*N^η)^2 = N^(2-δ/6+4*η) := by
    rw [← rpow_add hp, ← rpow_natCast _ 2, ← rpow_mul hp.le]
    nth_rw 1 [← rpow_one N]
    rw [← rpow_add hp, ← rpow_add hp]
    congr 1
    push_cast
    ring
  have h₂ : (N^(δ/6+η))^2*N^η*N^(2-δ/2+η) = N^(2-δ/6+4*η) := by
    rw [← rpow_natCast _ 2, ← rpow_mul hp.le, ← rpow_add hp, ← rpow_add hp]
    congr 1
    push_cast
    ring
  linear_combination 20*h₁ + 2048*h₂

theorem two_squares (a b : ℂ) : ‖a‖^2 ≤ 2*‖a-b‖^2 + 2*‖b‖^2 := by
  have h : ‖a‖ ≤ ‖a-b‖ + ‖b‖ := by
    simpa using norm_add_le (a-b) b
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (by nlinarith [sq_nonneg (‖a-b‖-‖b‖)])

theorem lowD (b : Band) (hb : b.size ≤ 1/2) {δ ε : ℝ}
    (hδ : 0 < δ) (hd : δ < 1) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      (∑ χ ∈ middleChars N δ, ‖unitTransform (center N) (b.weight N) χ‖^2) ≤
        (N:ℝ)^(2-δ/6+ε) := by
  let η := ε/8
  have he : 0 < η := by unfold η; positivity
  have hl := (tendsto_rpow_atTop (show 0 < ε/2 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually (eventually_ge_atTop 2068), eventually_ge_atTop 1,
    mesh_control hδ hd he, cf_subpower b he, tau_subpower he, moved_middle_bound b hb he]
    with N hL hN hm ha ht hu
  intro _
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  obtain ⟨K,hk,h₁,h₂⟩ := hm
  have hv := moved_error b (by positivity) ha ht hk δ
  let A := unitTransform (center N) (b.weight N) (N:=N)
  let B := unitTransform (rows N) (movedRow N K (b.mods N) (b.cf N)) (N:=N)
  calc
    _ ≤ ∑ χ ∈ middleChars N δ, (2*‖A χ-B χ‖^2 + 2*‖B χ‖^2) :=
      sum_le_sum fun χ _ => two_squares (A χ) (B χ)
    _ ≤ 2*((N:ℝ)*((edges N K).card*((N:ℝ)^η*(N:ℝ)^η)^2)) +
        2*(((cells (b.mods N) K).card:ℝ)^2 * (tau N * (64*(N:ℝ)^(2-δ/2+η)))) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num))
        (mul_le_mul_of_nonneg_left (hu K hk δ) (by norm_num))
    _ ≤ 2068*(N:ℝ)^(2-δ/6+4*η) := by
      rw [← lowD_scales hp]
      have hc := h₂ (b.mods N) (filter_subset _ _)
      have hh := ht N hN le_rfl
      have hn := tau_nonneg N
      gcongr
    _ ≤ _ := by
      change 2068 ≤ (N:ℝ)^(ε/2) at hL
      refine (mul_le_mul_of_nonneg_right hL (by positivity :
        0 ≤ (N:ℝ)^(2-δ/6+4*η))).trans_eq ?_
      rw [← rpow_add hp]
      unfold η
      congr 1
      ring

end SpectralChen.LargeSieve
end
end


/- Vaughan.lean -/
section
noncomputable section
namespace SpectralChen.Vaughan
open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius

def short (u : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ u then f n else 0, by simp⟩

def long (u : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if u < n then f n else 0, by simp⟩

@[simp] theorem short_apply (u n : ℕ) (f : ArithmeticFunction ℝ) :
    short u f n = if n ≤ u then f n else 0 := rfl

@[simp] theorem long_apply (u n : ℕ) (f : ArithmeticFunction ℝ) :
    long u f n = if u < n then f n else 0 := rfl

theorem split (u : ℕ) (f : ArithmeticFunction ℝ) : short u f + long u f = f := by
  ext n
  by_cases h : n ≤ u <;> simp [h, ← not_le]

theorem vaughan (u : ℕ) :
    Λ = short u Λ + short u μ * log - short u μ * short u Λ * zeta +
      long u Λ * (long u μ * zeta) := by
  have hμ : (μ : ArithmeticFunction ℝ) * zeta = 1 := by
    rw [mul_comm, coe_zeta_mul_coe_moebius]
  have hμ' : long u μ = (μ : ArithmeticFunction ℝ) - short u μ :=
    eq_sub_of_add_eq' (split u μ)
  have hΛ : long u Λ = Λ - short u Λ := eq_sub_of_add_eq' (split u Λ)
  rw [hμ', sub_mul, hμ, hΛ, ← vonMangoldt_mul_zeta]
  ring

theorem short_product_zero {n u : ℕ} (hn : u ^ 2 < n) (f g : ArithmeticFunction ℝ) :
    (short u f * short u g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  rintro ⟨a,b⟩ hab
  have h : a*b = n := (Nat.mem_divisorsAntidiagonal.mp hab).1
  by_cases ha : a ≤ u
  · have hb : ¬ b ≤ u := fun hb => by
      have := Nat.mul_le_mul ha hb
      rw [h, ← sq] at this
      exact hn.not_ge this
    simp [hb]
  · simp [ha]

theorem long_product_zero {u n : ℕ} (hn : n ≤ u) (f g : ArithmeticFunction ℝ) :
    (long u f * g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  rintro ⟨a,b⟩ hab
  obtain ⟨he, hn'⟩ := Nat.mem_divisorsAntidiagonal.mp hab
  have ha : a ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn') ⟨b, he.symm⟩
  simp [not_lt.mpr (ha.trans hn)]

theorem abs_long_moebius_zeta (u n : ℕ) :
    |(long u μ * zeta) n| ≤ (n.divisors.card : ℝ) := by
  rw [coe_mul_zeta_apply]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ ∈ n.divisors, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [long_apply]
      split_ifs
      · change |((μ i : ℤ) : ℝ)| ≤ 1
        exact_mod_cast (abs_moebius_le_one (n := i))
      · simp
    _ = _ := by simp

theorem theta_trivial {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : 1 ≤ x) :
    Chebyshev.theta y ≤ y * Real.log x := by
  unfold Chebyshev.theta
  calc
    _ ≤ ∑ i ∈ Ioc 0 ⌊y⌋₊ with Nat.Prime i, Real.log x := by
      refine Finset.sum_le_sum fun p hp => ?_
      have h := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      exact Real.log_le_log (by exact_mod_cast h.1)
        ((Nat.cast_le.mpr h.2).trans ((Nat.floor_le hy).trans hyx))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg hx)
      refine le_trans (Nat.cast_le.mpr (card_filter_le _ _)) ?_
      simpa using Nat.floor_le hy

theorem proper_powers {x : ℝ} (hx : 2 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤
      (Real.log x / Real.log 2) * (Real.sqrt x * Real.log x) := by
  rw [Chebyshev.psi_eq_theta_add_sum_theta hx, add_sub_cancel_left]
  have hx' : 1 ≤ x := by linarith
  have hlog := Real.log_nonneg hx'
  have hx₀ : 0 ≤ x := by linarith
  calc
    _ ≤ ∑ _ ∈ Icc 2 ⌊Real.log x / Real.log 2⌋₊, Real.sqrt x * Real.log x := by
      apply sum_le_sum
      intro i hi
      have hi' : (2 : ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
      have hpow : x ^ ((1 : ℝ) / i) ≤ Real.sqrt x := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hx' (one_div_le_one_div_of_le (by norm_num) hi')
      have hs : Real.sqrt x ≤ x := (Real.sqrt_le_iff.mpr ⟨hx₀, by nlinarith⟩)
      exact (theta_trivial (Real.rpow_nonneg hx₀ _) (hpow.trans hs) hx').trans
        (mul_le_mul_of_nonneg_right hpow hlog)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (Nat.cast_le.mpr (show ⌊Real.log x / Real.log 2⌋₊ + 1 - 2 ≤
        ⌊Real.log x / Real.log 2⌋₊ by omega)).trans (Nat.floor_le (by positivity))

theorem twisted_prime_error {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ}
    (hx : 2 ≤ x) {s : Finset ℕ} (hs : s ⊆ Ioc 0 ⌊x⌋₊) :
    ‖(∑ n ∈ s, (Λ n : ℂ) * χ n) -
       ∑ p ∈ s with Nat.Prime p, (Real.log p : ℂ) * χ p‖ ≤
      (Real.log x / Real.log 2) * (Real.sqrt x * Real.log x) := by
  refine le_trans ?_ (proper_powers hx)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,
    ← sum_filter_add_sum_filter_not s Nat.Prime (fun n => (Λ n : ℂ) * χ n)]
  have he : (∑ p ∈ s with p.Prime, (Λ p : ℂ) * χ p) =
      ∑ p ∈ s with p.Prime, (Real.log p : ℂ) * χ p := by
    exact sum_congr rfl fun p hp => by rw [vonMangoldt_apply_prime (mem_filter.mp hp).2]
  rw [he, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset_filter (fun n => ¬n.Prime) hs)
    (fun _ _ _ => vonMangoldt_nonneg))
  apply sum_le_sum
  intro i _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
  exact mul_le_of_le_one_right vonMangoldt_nonneg (χ.norm_le_one _)

end SpectralChen.Vaughan
end
end


/- Liouville.lean -/
section
noncomputable section
namespace SpectralChen.Parity
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open SpectralChen.Vaughan

def squareIndicator : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≠ 0 ∧ IsSquare n then 1 else 0, by simp⟩

theorem squareIndicator_apply {n : ℕ} (hn : n ≠ 0) :
    squareIndicator n = if IsSquare n then 1 else 0 := by
  simp [squareIndicator, hn]

theorem parity_mul (m n : ℕ) :
    liouville (m*n) = liouville m * liouville n := liouville_apply_mul m n

theorem square_of_coprime {m n : ℕ} (h : m.Coprime n) (hs : IsSquare (m*n)) :
    IsSquare m := by
  obtain ⟨k,hk⟩ := hs
  have hu : IsUnit (GCDMonoid.gcd m n) := by
    change IsUnit (Nat.gcd m n)
    rw [h.gcd_eq_one]
    exact isUnit_one
  obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow hu (show m*n = k^2 by rwa [sq])
  exact ⟨a, by rwa [← sq]⟩

theorem squareIndicator_mul : IsMultiplicative squareIndicator := by
  refine ⟨by simp [squareIndicator], ?_⟩
  intro m n h
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  have he : IsSquare (m*n) ↔ IsSquare m ∧ IsSquare n := by
    exact ⟨fun hs => ⟨square_of_coprime h hs, square_of_coprime h.symm (mul_comm m n ▸ hs)⟩,
      fun ⟨ha,hb⟩ => ha.mul hb⟩
  simp only [squareIndicator_apply (mul_ne_zero hm hn), squareIndicator_apply hm,
    squareIndicator_apply hn, he]
  split_ifs <;> simp_all

theorem square_power {p k : ℕ} (hp : p.Prime) : IsSquare (p^k) ↔ Even k := by
  constructor
  · intro hs
    simpa only [Nat.factorization_pow_self hp] using
      (Nat.isSquare_iff_even_factorization.mp hs p hp)
  · rintro ⟨j, rfl⟩
    exact ⟨p^j, pow_add p j j⟩

theorem alternating (k : ℕ) :
    ∑ j ∈ range (k+1), (-1:ℤ)^j = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    simp only [Nat.even_add_one]
    rcases Nat.even_or_odd k with h | h
    · simp [h, pow_succ, h.neg_one_pow]
    · simp [Nat.not_even_iff_odd.mpr h, pow_succ, h.neg_one_pow]

theorem liouville_zeta : liouville * zeta = squareIndicator := by
  ext n
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [squareIndicator, liouville_apply_one]
  | prime_pow p k hp _ =>
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp,
        squareIndicator_apply (pow_ne_zero _ hp.ne_zero)]
    simp only [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp,
      alternating, square_power hp]
  | coprime a b _ _ hab ha hb =>
    rw [IsMultiplicative.map_mul_of_coprime _ hab, ha, hb,
      squareIndicator_mul.map_mul_of_coprime hab]
    exact isMultiplicative_liouville.mul isMultiplicative_zeta.natCast

theorem liouville_eq_moebius_square : liouville = μ * squareIndicator := by
  rw [← liouville_zeta, mul_left_comm, moebius_mul_coe_zeta, mul_one]

theorem moebius_split (u : ℕ) :
    (μ : ArithmeticFunction ℝ) =
    2 * short u μ - short u μ * short u μ * zeta + long u μ * long u μ * zeta := by
  have he : long u μ = (μ : ArithmeticFunction ℝ) - short u μ :=
    eq_sub_of_add_eq' (Vaughan.split u μ)
  have hi : (μ : ArithmeticFunction ℝ) * zeta = 1 := coe_moebius_mul_coe_zeta
  rw [he]
  calc
    _ = 2 * short u μ - 2 * short u μ * ((μ : ArithmeticFunction ℝ) * zeta)
        + (μ : ArithmeticFunction ℝ) * ((μ : ArithmeticFunction ℝ) * zeta) := by simp [hi]
    _ = _ := by ring

theorem liouville_sum (n : ℕ) :
    liouville n = ∑ x ∈ n.divisorsAntidiagonal with IsSquare x.2, μ x.1 := by
  rw [liouville_eq_moebius_square, ArithmeticFunction.mul_apply, Finset.sum_filter]
  apply sum_congr rfl
  intro x hx
  obtain ⟨he, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have h2 : x.2 ≠ 0 := fun h => hn (by rw [← he, h, mul_zero])
  rw [squareIndicator_apply h2, mul_ite, mul_one, mul_zero]

theorem liouville_split (u : ℕ) :
    (liouville : ArithmeticFunction ℝ) =
    (2 * short u μ - short u μ * short u μ * zeta + long u μ * long u μ * zeta) *
      (squareIndicator : ArithmeticFunction ℝ) := by
  rw [← moebius_split, liouville_eq_moebius_square, intCoe_mul]

open SpectralChen.LargeSieve DirichletCharacter
variable {q r l : ℕ}

theorem parity_multiples (ξ : DirichletCharacter ℂ r) {d : ℕ} (hd : 0 < d) (m n : ℕ) :
    (∑ i ∈ Ioc m n with d ∣ i, (liouville i : ℂ) * ξ i) =
      ((liouville d : ℂ) * ξ d) * ∑ j ∈ Ioc (m/d) (n/d), (liouville j : ℂ) * ξ j := by
  rw [Finset.mul_sum]
  symm
  apply sum_bij (fun j _ => j*d)
  · intro j hj
    obtain ⟨hm,hn⟩ := mem_Ioc.mp hj
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mp hm,
      (Nat.le_div_iff_mul_le hd).mp hn⟩, dvd_mul_left _ _⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hd h
  · intro i hi
    obtain ⟨hi,hdi⟩ := mem_filter.mp hi
    obtain ⟨hm,hn⟩ := mem_Ioc.mp hi
    refine ⟨i/d, mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr ?_, Nat.div_le_div_right hn⟩,
      Nat.div_mul_cancel hdi⟩
    rwa [Nat.div_mul_cancel hdi]
  · intro j _
    rw [liouville_apply_mul, Int.cast_mul, Nat.cast_mul, map_mul]
    ring

theorem liouville_induced_sum (ξ : DirichletCharacter ℂ r) (hl : l ≠ 0) (h : q = r*l)
    (m n : ℕ) :
    (∑ i ∈ Ioc m n, (liouville i : ℂ) * changeLevel (show r ∣ q from ⟨l,h⟩) ξ i) =
      ∑ d ∈ l.divisors, (μ d : ℂ) * (((liouville d : ℂ) * ξ d) * ∑ j ∈ Ioc (m/d) (n/d), (liouville j : ℂ) * ξ j) := by
  calc
    _ = ∑ i ∈ Ioc m n, ∑ d ∈ l.divisors, if d ∣ i then (μ d : ℂ) * ((liouville i : ℂ) * ξ i) else 0 := by
      apply sum_congr rfl
      intro i _
      rw [induced_nat ξ h, ← sum_filter, ← sum_mul, coprime_sum hl i]
      split <;> simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter, ← mul_sum, parity_multiples ξ (Nat.pos_of_mem_divisors hd)]

end SpectralChen.Parity
end
end
