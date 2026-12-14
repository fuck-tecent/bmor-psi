import Conjectures.Erdos.P468.Integration

/-! ## Classifying collisions and excluding zero offset -/

section P468Collision

noncomputable section
namespace P468Cover
open P468Spec P468Check Finset Filter Real
open scoped Classical

/-- Prefixes after restoring 1. Every cutoff is a divisor greater than 1. -/
def pref (m c : ℕ) := (m.divisors.filter (fun d => d ≤ c)).sum id
def sums (m : ℕ) := (m.divisors.filter (fun d => 1 < d)).image (pref m)

theorem mem_sums {m t : ℕ} (hm : 0 < m) :
    t ∈ sums m ↔ ∃ c, 1 < c ∧ c ∣ m ∧ pref m c = t := by
  simp only [sums, mem_image, mem_filter, Nat.mem_divisors]
  have hm₀ : m ≠ 0 := hm.ne'
  exact exists_congr fun _ => by tauto

theorem sums_D {m s : ℕ} (hm : 0 < m) : 1 + s ∈ sums m ↔ s ∈ D m := by
  rw [mem_sums hm]
  constructor
  · rintro ⟨c,hc,hd,he⟩
    exact ⟨c,hc,hd,Nat.add_left_cancel (he.symm.trans (with_one hm hc))⟩
  · rintro ⟨c,hc,hd,rfl⟩
    exact ⟨c,hc,hd,with_one hm hc⟩

theorem sig_eq (m : ℕ) : sig m = m.divisors.sum id :=
  ArithmeticFunction.sigma_one_apply m

theorem pref_le (m c : ℕ) : pref m c ≤ sig m := by
  rw [sig_eq]
  exact sum_le_sum_of_subset (filter_subset _ _)

theorem sums_bounds {m t : ℕ} (hm : 0 < m) (ht : t ∈ sums m) :
    1 < t ∧ t ≤ sig m := by
  obtain ⟨c,hc,hd,rfl⟩ := (mem_sums hm).mp ht
  exact ⟨hc.trans_le (single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
    (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hm.ne'⟩,le_rfl⟩)), pref_le m c⟩

theorem sig_pos {m : ℕ} (hm : 0 < m) : 0 < sig m := by
  rw [sig_eq]
  exact hm.trans_le (single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_refl _,hm.ne'⟩))

/-- Denominators that survive the cutoff. -/
def kept (m c : ℕ) := m.divisors.filter fun i => m / i ≤ c

theorem pref_ratio {m : ℕ} (hm : 0 < m) (c : ℕ) :
    (pref m c : ℝ) / m = ∑ i ∈ kept m c, 1 / (i:ℝ) := by
  unfold pref kept
  rw [sum_filter, ← Nat.sum_div_divisors m (fun d => if d ≤ c then id d else 0)]
  change ((∑ i ∈ m.divisors, if m / i ≤ c then m / i else 0 : ℕ) : ℝ) / m = _
  rw [← sum_filter, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun i hi => ?_
  have h := (mem_filter.mp hi).1
  have hi₀ := Nat.pos_of_mem_divisors h
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors h) (by positivity)]
  field_simp

theorem removed_eq {n j : ℕ} (hd : ∀ i ∈ Icc 1 j, i ∣ n) :
    (removed n j : ℝ) = (n:ℝ) * harmonic j := by
  rw [removed, harmonic_eq_sum_Icc, Nat.cast_sum, Rat.cast_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi₀ : 0 < i := (mem_Icc.mp hi).1
  rw [Nat.cast_div (hd i hi) (by positivity), Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv]

def support (y m : ℕ) := y.primesLE ∪ m.primeFactors
def euler (y m : ℕ) := W (support y m)

theorem support_prime {y m p : ℕ} (hp : p ∈ support y m) : p.Prime := by
  rcases mem_union.mp hp with h | h
  · exact Nat.prime_of_mem_primesLE h
  · exact Nat.prime_of_mem_primeFactors h

theorem prime_sub {m b y : ℕ} (hm : 0 < m) (hd : b ∣ m) :
    b.primeFactors ⊆ support y m :=
  (Nat.primeFactors_mono hd hm.ne').trans subset_union_right

theorem euler_pos (y m : ℕ) : 0 < euler y m :=
  P468Sieve.W_pos fun _ h => support_prime h

theorem A_pos (y : ℕ) : 0 < A y := pow_pos (Nat.lcmUpto_pos _) _
theorem X_pos (y : ℕ) : 0 < X y := Nat.ceil_pos.mpr (exp_pos _)
theorem N_pos (y : ℕ) : 0 < N y := mul_pos (mul_pos (by decide) (A_pos y)) (X_pos y)

def isBase (b : ℕ) := ∃ v : ℕ, 0 < v ∧ (b = v^2 ∨ b = 2*v^2)
def exceptional (y : ℕ) := (Ioc 0 (N y)).filter fun m =>
  √(U y) / L y < V y m ∨ isBase m ∨
    ∃ b q : ℕ, isBase b ∧ N y < b^4 ∧ q.Prime ∧ Odd q ∧ m = b*q

def bad₁ (y : ℕ) := (candidates (X y)).filter fun P =>
  ∃ j ∈ Icc 1 (K y), ∃ m ∈ exceptional y, m < A y * P ∧ target y P j ∈ sums m

/-- A colliding pair with a nonzero integral offset and both primes above N^(1/4). -/
def bad₂ (y : ℕ) := (candidates (X y)).filter fun P =>
  P ∉ bad₁ y ∧ ∃ j ∈ Icc 1 (K y), ∃ b q B : ℕ,
    isBase b ∧ b^4 ≤ N y ∧ q.Prime ∧ Odd q ∧ N y < q^4 ∧ N y < P^4 ∧
    b*q < A y * P ∧ target y P j ∈ sums (b*q) ∧ B ∈ sums b ∧
    offset y b ≠ 0 ∧ (coeff y j : ℤ) * P = (B:ℤ) * q + offset y b

end P468Cover
end

noncomputable section
namespace P468Cover
open P468Spec P468Check Finset Filter Real
open scoped Classical

def part (m p : ℕ) := ∑ i ∈ range (m.factorization p + 1), p^i

theorem sig_prod {m : ℕ} (hm : 0 < m) : sig m = ∏ p ∈ m.primeFactors, part m p := by
  rw [sig, ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm.ne']
  simp only [mul_one, part]

theorem geom_mod (p e : ℕ) : (∑ i ∈ range (e+1), p^i) % 2 =
    if p % 2 = 1 then (e+1) % 2 else 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ, Nat.add_mod, ih, pow_succ, Nat.mul_mod]
    split <;> rename_i h
    · rw [h]
      have hpow : p ^ e % 2 = 1 := by
        have he : p ≡ 1 [MOD 2] := h
        simpa [Nat.ModEq] using he.pow e
      rw [hpow]
      omega
    · rw [show p % 2 = 0 by omega]; norm_num

theorem odd_sig_square {m : ℕ} (hm : 0 < m) (hs : IsSquare m) : sig m % 2 = 1 := by
  have h (T : Finset ℕ) (ht : T ⊆ m.primeFactors) :
      (∏ p ∈ T, part m p) % 2 = 1 := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p s hn ih =>
      have hpr := Nat.prime_of_mem_primeFactors (ht (mem_insert_self p s))
      have hev := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp hs p hpr)
      have hh : part m p % 2 = 1 := by rw [part, geom_mod]; split <;> omega
      rw [prod_insert hn, Nat.mul_mod, hh, ih (fun _ hi => ht (mem_insert_of_mem hi))]
  rw [sig_prod hm]
  exact h _ (Subset.refl _)

theorem odd_sig_A (y : ℕ) : sig (A y) % 2 = 1 :=
  odd_sig_square (A_pos y) ⟨Nat.lcmUpto y, by rw [A, sq]⟩

theorem even_part {m p : ℕ} (ho : Odd p) (he : Odd (m.factorization p)) :
    2 ∣ part m p := by
  rw [Nat.dvd_iff_mod_eq_zero, part, geom_mod, ite_eq_left (Nat.odd_iff.mp ho)]
  have := Nat.odd_iff.mp he
  omega

end P468Cover
end

noncomputable section
namespace P468Cover
open P468Spec P468Check Finset Filter Real
open scoped Classical

structure Shape (y : ℕ) : Prop where
  hy : 2 ≤ y
  hU : 16 ≤ U y
  hL : 16 ≤ L y
  hsq : U y ^ 2 ≤ √(L y)
  hKU : ((K y:ℝ) + 1) * U y ^ 2 ≤ L y
  hdiv : 4 * (K y + 1) ≤ y

theorem L_top : Tendsto L atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem U_top : Tendsto U atTop atTop := tendsto_log_atTop.comp L_top

theorem shape_eventually : ∀ᶠ y in atTop, Shape y := by
  filter_upwards [eventually_ge_atTop (2:ℕ), U_top.eventually_ge_atTop 16,
    L_top.eventually_ge_atTop 16,
    L_top.eventually ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).bound
      (by norm_num : (0:ℝ) < 1))] with y hy hu hl he
  have hl₀ : 0 < L y := by linarith
  have hu₀ : 0 < U y := by linarith
  let t := (L y)^(1/4 : ℝ)
  have ht₀ : 0 ≤ t := by unfold t; positivity
  have hut : U y ≤ t := by
    change ‖U y‖ ≤ 1 * ‖t‖ at he
    simpa only [norm_of_nonneg hu₀.le, norm_of_nonneg ht₀, one_mul] using he
  have ht : 16 ≤ t := hu.trans hut
  have heq : t^4 = L y := by
    unfold t
    rw [← rpow_mul_natCast hl₀.le]
    norm_num
  have hkt : (K y:ℝ) + 1 ≤ 2*t := by
    have hk : (K y:ℝ) ≤ t := Nat.floor_le ht₀
    linarith
  have hku : ((K y:ℝ)+1) * U y ^ 2 ≤ L y := by
    calc
      _ ≤ 2*t * t^2 := by gcongr
      _ = 2*t^3 := by ring
      _ ≤ t*t^3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by rw [← pow_succ', heq]
  refine ⟨hy,hu,hl,?_,hku,?_⟩
  · have h : t ^ 2 = √(L y) := by
      rw [← heq, show t^4 = (t^2)^2 by ring, sqrt_sq (by positivity)]
    rw [← h]
    gcongr
  · have h : (4:ℝ)*((K y:ℝ)+1) ≤ (y:ℝ) := by
      calc
        _ ≤ ((K y:ℝ)+1) * U y ^ 2 := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ ≤ _ := hku.trans (log_le_self (Nat.cast_nonneg y))
    exact_mod_cast h

theorem Shape.harm {y j : ℕ} (g : Shape y) (hj : j ∈ Icc 1 (K y)) :
    (harmonic j:ℝ) ≤ 1 + U y/4 := by
  have hl := g.hL
  have hl₀ : 0 < L y := by linarith
  obtain ⟨hj₁,hjk⟩ := mem_Icc.mp hj
  have hj₀ : 0 < j := hj₁
  have hk : (K y:ℝ) ≤ (L y)^(1/4:ℝ) := Nat.floor_le (by positivity)
  apply (harmonic_le_one_add_log _).trans
  have h := log_le_log (by positivity : (0:ℝ) < j) ((Nat.cast_le.mpr hjk).trans hk)
  rw [log_rpow hl₀] at h
  unfold U
  linarith

theorem Shape.dvd {y : ℕ} (g : Shape y) (i : ℕ) (hi : i ∈ Icc 1 (K y+1)) :
    4*i ∣ A y := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
  have := g.hdiv
  exact dvd_base (mem_Icc.mpr ⟨by omega, by omega⟩)

theorem Shape.h_small {y : ℕ} (g : Shape y) : 2 * √(U y) / L y ≤ 1/2 := by
  have hu := g.hU
  have hl := g.hL
  have hlu : U y ^ 2 ≤ L y := by
    refine g.hsq.trans ?_
    nlinarith [sq_sqrt (by linarith : 0 ≤ L y), sqrt_nonneg (L y)]
  have hs : √(U y) ≤ U y := by
    nlinarith [sq_sqrt (by linarith : 0 ≤ U y), sqrt_nonneg (U y)]
  rw [div_le_iff₀ (by linarith : 0 < L y)]
  nlinarith

end P468Cover
end

noncomputable section
namespace P468Cover
open P468Spec P468Check Finset Filter Real
open scoped Classical

theorem euler_sandwich (y m : ℕ) :
    W y.primesLE ≤ euler y m ∧ euler y m ≤ W y.primesLE * exp (2 * V y m) := by
  let T := m.primeFactors.filter fun p => y < p
  have hp (p) (h : p ∈ T) := Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  have he : support y m = y.primesLE ∪ T := by
    ext p
    simp only [support, T, mem_union, mem_filter, Nat.mem_primesLE]
    constructor
    · rintro (h|h)
      · exact .inl h
      by_cases h' : y < p
      · exact .inr ⟨h,h'⟩
      exact .inl ⟨le_of_not_gt h',Nat.prime_of_mem_primeFactors h⟩
    · tauto
  have dis : Disjoint y.primesLE T := disjoint_left.mpr fun p h h' =>
    (not_lt.mpr (Nat.mem_primesLE.mp h).1) (mem_filter.mp h').2
  have hW : 0 < W y.primesLE := P468Sieve.W_pos fun _ h => Nat.prime_of_mem_primesLE h
  have hT : 1 ≤ W T := by
    have h : (∏ _p ∈ T, (1:ℝ)) ≤ ∏ p ∈ T, weight p :=
      prod_le_prod₀ (fun _ _ => by norm_num) fun p h => P468Finite.factor_ge (hp p h)
    simpa only [prod_const_one,W] using h
  have hT' : W T ≤ exp (2 * V y m) := by
    rw [← log_le_iff_le_exp (P468Sieve.W_pos hp), W,
        log_prod (fun p h => (log_local (hp p h)).1.ne'), V, mul_sum]
    refine sum_le_sum fun p h => (P468Sieve.log_weight_le (hp p h)).trans_eq ?_
    ring
  have he' : euler y m = W y.primesLE * W T := by
    rw [euler, he, W, prod_union dis]; rfl
  rw [he']
  exact ⟨le_mul_of_one_le_right hW.le hT, mul_le_mul_of_nonneg_left hT' hW.le⟩

theorem Shape.euler_cost {y m : ℕ} (g : Shape y) {C : ℝ}
    (hw : W y.primesLE ≤ C * L y) (hv : V y m ≤ √(U y) / L y) :
    euler y m ≤ W y.primesLE + 4*C*√(U y) := by
  have hl : 0 < L y := by linarith [g.hL]
  have h₀ : 0 < W y.primesLE := P468Sieve.W_pos fun _ h => Nat.prime_of_mem_primesLE h
  let t := 2 * √(U y) / L y
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1/2 := g.h_small
  have hex : exp (2 * V y m) ≤ 1 + 2*t := by
    have hh : 2 * V y m ≤ t := by unfold t; rw [mul_div_assoc]; gcongr
    refine (exp_le_exp.mpr hh).trans ((exp_bound_div_one_sub_of_interval ht (by linarith)).trans ?_)
    rw [div_le_iff₀ (by linarith : 0 < 1-t)]
    nlinarith [mul_nonneg ht (by linarith : 0 ≤ 1-2*t)]
  calc
    _ ≤ W y.primesLE * (1 + 2*t) :=
      (euler_sandwich y m).2.trans (mul_le_mul_of_nonneg_left hex h₀.le)
    _ = W y.primesLE + W y.primesLE * (2*t) := by ring
    _ ≤ W y.primesLE + C * L y * (2*t) := by gcongr
    _ = _ := by unfold t; field_simp; ring

structure Regular (y : ℕ) : Prop extends Shape y where
  hr : L y / 2 ≤ r y
  hW : L y ≤ W y.primesLE
  hF : ∀ m, V y m ≤ √(U y) / L y → euler y m ≤ r y + U y / 16

theorem regular_eventually : ∀ᶠ y in atTop, Regular y := by
  obtain ⟨C,hC,hw⟩ := W_bounds
  obtain ⟨D,hD,hg⟩ := rGap_of_lossSum
  filter_upwards [shape_eventually, hg, U_top.eventually_ge_atTop (32*D),
    (tendsto_sqrt_atTop.comp U_top).eventually_ge_atTop (128*C)] with y g hgap hD' hC'
  have hy := g.hy
  have hl : 0 < L y := by linarith [g.hL]
  have hu : 0 < U y := by linarith [g.hU]
  have hl' : U y ≤ L y := log_le_self hl.le
  have hy₀ : (0:ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  obtain ⟨h₁,h₂⟩ := hw y (by exact_mod_cast hy)
  unfold primesAt at h₁ h₂
  rw [Nat.floor_natCast] at h₁ h₂
  have he : finiteEuler y = W y.primesLE := by unfold finiteEuler; rw [Nat.floor_natCast]; rfl
  rw [he] at hgap
  change L y ≤ W y.primesLE at h₁
  have hd : W y.primesLE - r y ≤ D := by
    refine hgap.2.trans ((div_le_iff₀ hy₀).mpr ?_)
    exact mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg y)) hD.le
  refine ⟨g,by linarith,h₁,?_⟩
  intro m hv
  have hc : 128*C ≤ √(U y) := hC'
  have he' := mul_le_mul_of_nonneg_right hc (sqrt_nonneg (U y))
  rw [mul_self_sqrt hu.le] at he'
  linarith only [g.euler_cost h₂ hv, he', hd, hD']

end P468Cover
end

noncomputable section
namespace P468Cover
open P468Spec P468Check Finset Filter Real
open scoped Classical

theorem Regular.harm_lt {y j : ℕ} (g : Regular y) (hj : j ∈ Icc 1 (K y)) :
    2 < r y - (harmonic j:ℝ) := by
  have hu : U y ≤ L y := log_le_self (by linarith [g.hL] : 0 ≤ L y)
  linarith [g.harm hj, g.hL, g.hr]

theorem Shape.base_dvd {y j : ℕ} (g : Shape y) (hjk : j ≤ K y) :
    ∀ i ∈ Icc 1 j, i ∣ A y := by
  intro i hi
  exact (dvd_mul_left i 4).trans (g.dvd i (mem_Icc.mpr
    ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans (by omega)⟩))

theorem removed_four {y j : ℕ} (g : Shape y) (hj : j ∈ Icc 1 (K y)) :
    4 ∣ removed (A y) j := by
  refine dvd_sum fun i hi => ?_
  have hi' := mem_Icc.mp hi
  have hj' := mem_Icc.mp hj
  rw [Nat.dvd_div_iff_mul_dvd (g.base_dvd hj'.2 i hi), mul_comm]
  exact g.dvd i (mem_Icc.mpr ⟨hi'.1, by omega⟩)

theorem removed_lt {y j : ℕ} (g : Regular y) (hj : j ∈ Icc 1 (K y)) :
    removed (A y) j < sig (A y) := by
  have hA := A_pos y
  have hR : (harmonic j:ℝ) < r y := by linarith [g.harm_lt hj]
  rw [r, lt_div_iff₀ (by positivity), mul_comm,
    ← removed_eq (g.base_dvd (mem_Icc.mp hj).2)] at hR
  exact_mod_cast hR

theorem coeff_pos {y j : ℕ} (g : Regular y) (hj : j ∈ Icc 1 (K y)) :
    0 < coeff y j := Nat.sub_pos_of_lt (removed_lt g hj)

theorem coeff_real {y j : ℕ} (g : Regular y) (hj : j ∈ Icc 1 (K y)) :
    (coeff y j:ℝ) = (A y:ℝ) * (r y - (harmonic j:ℝ)) := by
  have hA := A_pos y
  rw [coeff, Nat.cast_sub (removed_lt g hj).le,
    removed_eq (g.base_dvd (mem_Icc.mp hj).2), mul_sub, r, mul_div_cancel₀ _ (by positivity)]

theorem target_mod {y j P : ℕ} (g : Regular y) (hj : j ∈ Icc 1 (K y))
    (hp : P ∈ candidates (X y)) : target y P j % 4 = 2 := by
  have he := (mem_filter.mp hp).2.2
  have hco : coeff y j + removed (A y) j = sig (A y) :=
    Nat.sub_add_cancel (removed_lt g hj).le
  have h₁ := removed_four g.toShape hj
  have h₂ := odd_sig_A y
  have h₃ : target y P j ≡ sig (A y) + coeff y j [MOD 4] := by
    simpa only [target, mul_one] using (he.mul_left (coeff y j)).add_left (sig (A y))
  change target y P j % 4 = _ % 4 at h₃
  omega

theorem target_floor {y j P : ℕ} (g : Regular y) (hj : j ∈ Icc 1 (K y)) :
    (A y * P:ℝ) * (r y - (harmonic j:ℝ)) < target y P j := by
  have hσ : (0:ℝ) < sig (A y) := by exact_mod_cast sig_pos (A_pos y)
  rw [target, Nat.cast_add, Nat.cast_mul, coeff_real g hj]
  linarith

theorem target_large {y j P : ℕ} (g : Regular y) (hj : j ∈ Icc 1 (K y)) :
    2*(A y*P) < target y P j := by
  have ht : (2:ℝ)*(A y * P:ℝ) < target y P j := by
    rw [mul_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (g.harm_lt hj).le (by positivity))
      (target_floor g hj)
  exact_mod_cast ht

theorem collision_floor {y j m P : ℕ} (g : Regular y) (hj : j ∈ Icc 1 (K y))
    (hm : 0 < m) (hl : m < A y * P) :
    r y - 1 - U y / 4 < (target y P j:ℝ) / m := by
  have hmn : (m:ℝ) < (A y:ℝ) * P := by exact_mod_cast hl
  have ht : 0 < r y - (harmonic j:ℝ) := by linarith [g.harm_lt hj]
  rw [lt_div_iff₀ (by positivity), mul_comm]
  exact lt_of_le_of_lt (mul_le_mul (hmn.le) (by linarith [g.harm hj])
    (by linarith [g.hr,g.hL,show U y ≤ L y from log_le_self (by linarith [g.hL] : 0 ≤ L y)])
    (by positivity)) (target_floor g hj)

end P468Cover
end

noncomputable section
namespace P468Cover
open P468Spec P468Check Finset Filter Real
open scoped Classical

open P468Finite

def localSum (b p : ℕ) := factor p * (1 - loss p (b.factorization p))

theorem geo_nonneg {p : ℕ} (hp : p.Prime) (b : ℕ) : 0 ≤ localSum b p := by
  unfold localSum
  rw [← geom hp]
  positivity

theorem geo_le {p : ℕ} (hp : p.Prime) (b : ℕ) : localSum b p ≤ factor p :=
  mul_le_of_le_one_right (zero_le_one.trans (factor_ge hp))
    (sub_le_self _ (by unfold loss; positivity))

/-- Extend the finite geometric factors over the entire support, including
    primes of exponent zero. -/
theorem geo_prod {y m b : ℕ} (hm : 0 < m) (hb : 0 < b) (hd : b ∣ m) :
    (sig b : ℝ) / b = ∏ p ∈ support y m, localSum b p := by
  rw [sig, sigma_product hb.ne']
  change (∏ p ∈ b.primeFactors, localSum b p) = _
  refine prod_subset (prime_sub hm hd) ?_
  intro p hp hn
  have hpr := support_prime hp
  have hnd : ¬p ∣ b := fun h => hn (Nat.mem_primeFactors.mpr ⟨hpr,h,hb.ne'⟩)
  rw [localSum, Nat.factorization_eq_zero_of_not_dvd hnd, ← geom hpr]
  simp

/-- Keep the loss from a single prime power. This includes p = 2 even for odd m. -/
theorem geo_drop {y m b p : ℕ} (hm : 0 < m) (hb : 0 < b) (hd : b ∣ m)
    (hp : p ∈ support y m) :
    (sig b:ℝ) / b ≤ euler y m * (1 - 1 / (p:ℝ)^(b.factorization p + 1)) := by
  have hprod : (∏ q ∈ (support y m).erase p, localSum b q) ≤
      ∏ q ∈ (support y m).erase p, factor q :=
    prod_le_prod₀ (fun q h => geo_nonneg (support_prime (mem_erase.mp h).2) b)
      (fun q h => geo_le (support_prime (mem_erase.mp h).2) b)
  rw [geo_prod (y := y) hm hb hd, ← prod_erase_mul _ _ hp]
  refine (mul_le_mul_of_nonneg_right hprod (geo_nonneg (support_prime hp) b)).trans_eq ?_
  change _ * (factor p * _) = (∏ q ∈ support y m, factor q) * _
  rw [← mul_assoc, prod_erase_mul _ _ hp]
  rfl

theorem missing_loss {y m b d : ℕ} (hm : 0 < m) (hb : 0 < b) (hd : b ∣ m)
    (hd₀ : 0 < d) (hdy : d ≤ y) (hmiss : ¬ d ∣ b) :
    (sig b:ℝ) / b ≤ euler y m - euler y m / d := by
  rw [← Nat.factorization_prime_le_iff_dvd hd₀.ne' hb.ne'] at hmiss
  push Not at hmiss
  obtain ⟨p,hp,he⟩ := hmiss
  have hdv : p^(b.factorization p + 1) ∣ d :=
    (hp.pow_dvd_iff_le_factorization hd₀.ne').mpr he
  have hpd := (dvd_pow_self p (Nat.succ_ne_zero (b.factorization p))).trans hdv
  have hin : p ∈ support y m := mem_union.mpr (.inl
    (Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hd₀ hpd).trans hdy,hp⟩))
  have hp₀ := hp.pos
  refine (geo_drop hm hb hd hin).trans ?_
  rw [mul_sub, mul_one, ← mul_div_assoc, mul_one]
  exact sub_le_sub_left (div_le_div_of_nonneg_left (euler_pos y m).le (by positivity)
    (by exact_mod_cast Nat.le_of_dvd hd₀ hdv)) _

/-- The low 2-adic case. -/
theorem low_loss {y m : ℕ} (hy : 2 ≤ y) (hm : 0 < m)
    (hlo : (2:ℝ)^m.factorization 2 ≤ √(L y)) (hL : 0 < L y)
    (hw : L y ≤ euler y m) :
    (sig m:ℝ) / m ≤ euler y m - √(L y)/2 := by
  have hin : 2 ∈ support y m :=
    mem_union.mpr (.inl (Nat.mem_primesLE.mpr ⟨hy,Nat.prime_two⟩))
  refine (geo_drop hm hm (dvd_refl _) hin).trans ?_
  rw [mul_sub, mul_one, ← mul_div_assoc, mul_one, Nat.cast_ofNat, pow_succ]
  apply sub_le_sub_left
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ √(L y) / 2 * (√(L y) * 2) := by gcongr
    _ = L y := by nlinarith [sq_sqrt hL.le]
    _ ≤ _ := hw

end P468Cover
end

noncomputable section
namespace P468Cover
open P468Spec P468Check Finset Filter Real
open scoped Classical

/-- A divisor not divisible by four has a complementary divisor at least 2^(s-1). -/
theorem complement_large {m d : ℕ} (hm : 0 < m) (hd : d ∣ m) (h4 : ¬4 ∣ d) :
    2 ^ m.factorization 2 ≤ 2 * (m / d) := by
  have hd₀ := Nat.pos_of_dvd_of_pos hd hm
  have he : d.factorization 2 < 2 := by
    by_contra! hn
    exact h4 ((Nat.prime_two.pow_dvd_iff_le_factorization hd₀.ne').mpr hn)
  have hdiv := Nat.div_pos (Nat.le_of_dvd hm hd) hd₀
  have hpow : 2 ^ (m.factorization 2 - d.factorization 2) ∣ m / d := by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization hdiv.ne').mpr
    rw [Nat.factorization_div hd, Finsupp.tsub_apply]
  calc
    _ ≤ 2 ^ ((m.factorization 2 - d.factorization 2) + 1) :=
      pow_le_pow_right₀ (by decide) (by omega)
    _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hdiv hpow)

/-- If a small denominator were retained, every deleted divisor would be a multiple of four. -/
theorem kept_large {m c u : ℕ} (hm : 0 < m) (hs : 4 ∣ sig m)
    (ht : pref m c % 4 = 2) (hu : 2*u < 2^m.factorization 2) :
    ∀ i ∈ kept m c, u < i := by
  intro i hi
  by_contra! hiu
  obtain ⟨hid,hic⟩ := mem_filter.mp hi
  have hall : 4 ∣ (m.divisors.filter (fun d => ¬d ≤ c)).sum id := by
    apply dvd_sum
    intro d h
    obtain ⟨hd,hc⟩ := mem_filter.mp h
    have hdv := Nat.dvd_of_mem_divisors hd
    change 4 ∣ d
    by_contra hn
    have hlt : m/d < i :=
      (Nat.div_lt_div_left hm.ne' (Nat.dvd_of_mem_divisors hid) (Nat.div_dvd_of_dvd hdv)).mp
        (by rw [Nat.div_div_self hdv hm.ne']; exact lt_of_le_of_lt hic (lt_of_not_ge hc))
    have := complement_large hm hdv hn
    omega
  have hcut : pref m c + (m.divisors.filter (fun d => ¬d ≤ c)).sum id = sig m := by
    rw [sig_eq]
    exact sum_filter_add_sum_filter_not _ _ _
  omega

theorem high_loss {y m c u : ℕ} (hm : 0 < m) (hs : 4 ∣ sig m)
    (ht : pref m c % 4 = 2) (hu : 2*u < 2^m.factorization 2) (huy : u ≤ y) :
    (pref m c:ℝ) / m + (harmonic u:ℝ) ≤ euler y m := by
  rw [pref_ratio hm]
  refine P468Finite.full_harmonic (kept m c) (support y m) u (fun _ h => support_prime h) ?_ ?_
  · intro i hi
    exact ⟨kept_large hm hs ht hu i hi,
      prime_sub hm (Nat.dvd_of_mem_divisors (mem_filter.mp hi).1)⟩
  · intro p hp
    obtain ⟨h,hp⟩ := Nat.mem_primesLE.mp hp
    exact mem_union.mpr (.inl (Nat.mem_primesLE.mpr ⟨h.trans huy,hp⟩))

def cutoff (y : ℕ) := ⌊√(L y) / 2⌋₊

theorem cutoff_spec {y : ℕ} (hL : 1 ≤ L y) :
    cutoff y ≤ y ∧ U y / 2 - 1 ≤ (harmonic (cutoff y):ℝ) ∧
      2 * (cutoff y : ℝ) ≤ √(L y) := by
  have hs : (cutoff y:ℝ) ≤ √(L y)/2 := Nat.floor_le (by positivity)
  have hl : L y ≤ (y:ℝ) := log_le_self (Nat.cast_nonneg _)
  have hsq : √(L y) ≤ L y := by nlinarith [sq_sqrt (zero_le_one.trans hL), sqrt_nonneg (L y)]
  refine ⟨by exact_mod_cast (show (cutoff y:ℝ) ≤ (y:ℝ) by linarith),
    le_trans ?_ (log_add_one_le_harmonic _), by linarith⟩
  have hl₀ := zero_lt_one.trans_le hL
  have hlt : √(L y)/2 < ((cutoff y + 1:ℕ):ℝ) := by
    rw [Nat.cast_succ]
    exact Nat.lt_floor_add_one _
  have he := log_le_log (by positivity) hlt.le
  rw [log_div (by positivity) (by norm_num), log_sqrt hl₀.le] at he
  unfold U
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end P468Cover
end

noncomputable section
namespace P468Cover
open P468Spec P468Check Finset Filter Real
open scoped Classical

/-- Section 3. Both valuation branches apply to the same positive cutoff. -/
theorem mod_obstruction {y j P m : ℕ} (g : Regular y)
    (hp : P ∈ candidates (X y)) (hj : j ∈ Icc 1 (K y))
    (hm : 0 < m) (hl : m < A y * P) (ht : target y P j ∈ sums m)
    (hv : V y m ≤ √(U y) / L y) : ¬4 ∣ sig m := by
  intro h4
  have hw := g.hW.trans (euler_sandwich y m).1
  have hf := g.hF m hv
  have hb := collision_floor g hj hm hl
  have hu := g.hU
  have hL := g.hL
  rcases le_or_gt ((2:ℝ)^m.factorization 2) (√(L y)) with hlow | hhigh
  · have hσ := low_loss g.hy hm hlow (by linarith) hw
    have ht' : (target y P j:ℝ) / m ≤ (sig m:ℝ) / m :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (sums_bounds hm ht).2) (by positivity)
    have hsu : U y ≤ √(L y) := by nlinarith [g.hsq]
    linarith
  · obtain ⟨c,hc,hd,he⟩ := (mem_sums hm).mp ht
    obtain ⟨huy,hh,hcut⟩ := cutoff_spec (by linarith : 1 ≤ L y)
    have hv₂ : 2 * cutoff y < 2 ^ m.factorization 2 := by
      exact_mod_cast hcut.trans_lt hhigh
    have hmod : pref m c % 4 = 2 := he ▸ target_mod g hj hp
    have hd' := high_loss hm h4 hmod hv₂ huy
    rw [he] at hd'
    linarith

theorem obstruction_eventually :
    ∀ᶠ y : ℕ in atTop, ∀ P ∈ candidates (X y), ∀ j ∈ Icc 1 (K y),
      ∀ m : ℕ, 0 < m → m < A y * P → target y P j ∈ sums m →
        ¬4 ∣ sig m ∨ √(U y) / L y < V y m := by
  filter_upwards [regular_eventually] with y g
  intro P hp j hj m hm hl ht
  exact or_iff_not_imp_right.mpr fun h => mod_obstruction g hp hj hm hl ht (le_of_not_gt h)

end P468Cover
end

noncomputable section
namespace P468Cover
open P468Spec P468Check Finset Filter Real
open scoped Classical

theorem isBase_pos {b : ℕ} (hb : isBase b) : 0 < b := by
  obtain ⟨v,hv,rfl|rfl⟩ := hb <;> positivity

theorem odd_factor_dvd {m p : ℕ} (he : Odd (m.factorization p)) : p ∣ m := by
  by_contra h
  have := Nat.odd_iff.mp he
  rw [Nat.factorization_eq_zero_of_not_dvd h] at this
  omega

theorem base_of_even {m : ℕ} (hm : 0 < m)
    (he : ∀ p : ℕ, p.Prime → Odd p → Even (m.factorization p)) : isBase m := by
  by_cases ht : Even (m.factorization 2)
  · have hs : IsSquare m := by
      apply Nat.isSquare_iff_even_factorization.mpr
      intro p hp
      by_cases hh : p = 2
      · rwa [hh]
      exact he p hp (hp.odd_of_ne_two hh)
    obtain ⟨v,hv⟩ := hs
    exact ⟨v,Nat.pos_of_ne_zero (fun h => by simp [hv,h] at hm),.inl (by rw [sq,hv])⟩
  · have hx := Nat.not_even_iff_odd.mp ht
    have hd := odd_factor_dvd hx
    have hs : IsSquare (m/2) := by
      apply Nat.isSquare_iff_even_factorization.mpr
      intro p hp
      rw [Nat.factorization_div hd, Finsupp.tsub_apply]
      by_cases hh : p = 2
      · rw [hh, Nat.prime_two.factorization_self, Nat.even_iff]
        have := Nat.odd_iff.mp hx
        omega
      rw [Nat.prime_two.factorization, Finsupp.single_apply, ite_eq_right (Ne.symm hh), Nat.sub_zero]
      exact he p hp (hp.odd_of_ne_two hh)
    obtain ⟨v,hv⟩ := hs
    have hv' : m = 2*v^2 := by rw [sq, ← hv, Nat.mul_div_cancel' hd]
    exact ⟨v,Nat.pos_of_ne_zero (fun h => by simp [hv',h] at hm),.inr hv'⟩

theorem two_odd_factors {m p q : ℕ} (hm : 0 < m)
    (hp : p.Prime) (hop : Odd p) (hep : Odd (m.factorization p))
    (hq : q.Prime) (hoq : Odd q) (heq : Odd (m.factorization q))
    (hne : p ≠ q) : 4 ∣ sig m := by
  have hpm := Nat.mem_primeFactors.mpr ⟨hp,odd_factor_dvd hep,hm.ne'⟩
  have hqm := Nat.mem_primeFactors.mpr ⟨hq,odd_factor_dvd heq,hm.ne'⟩
  rw [sig_prod hm, ← prod_erase_mul _ _ hqm]
  exact Nat.mul_dvd_mul ((even_part hop hep).trans
    (dvd_prod_of_mem (part m) (mem_erase.mpr ⟨hne,hpm⟩))) (even_part hoq heq)

/-- An odd prime with odd exponent is removed just once. It may still divide b. -/
theorem classify {m : ℕ} (hm : 0 < m) (hs : ¬4 ∣ sig m) :
    isBase m ∨ ∃ b q : ℕ, isBase b ∧ q.Prime ∧ Odd q ∧ m = b*q := by
  by_cases hall : ∀ p : ℕ, p.Prime → Odd p → Even (m.factorization p)
  · exact .inl (base_of_even hm hall)
  push Not at hall
  obtain ⟨q,hq,ho,he⟩ := hall
  have hd := odd_factor_dvd he
  have hb := Nat.div_pos (Nat.le_of_dvd hm hd) hq.pos
  refine .inr ⟨m/q,q,base_of_even hb ?_,hq,ho,(Nat.div_mul_cancel hd).symm⟩
  intro p hp hop
  rw [Nat.factorization_div hd, Finsupp.tsub_apply]
  by_cases h : p = q
  · rw [h, hq.factorization_self, Nat.even_iff]
    have := Nat.odd_iff.mp he
    omega
  rw [hq.factorization, Finsupp.single_apply, ite_eq_right (Ne.symm h), Nat.sub_zero]
  by_contra hn
  exact hs (two_odd_factors hm hp hop (Nat.not_even_iff_odd.mp hn) hq ho he h)

end P468Cover
end

noncomputable section
namespace P468Cover
open P468Spec P468Check Finset Filter Real
open scoped Classical

theorem sig_harm {m : ℕ} (hm : 0 < m) :
    (sig m:ℝ) / m ≤ (harmonic m:ℝ) := by
  rw [sig, ← P468Finite.divisor_recip hm.ne', harmonic_eq_sum_Icc,
    Rat.cast_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro d hd
  exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)⟩

theorem sig_fourth {m : ℕ} (hm : 0 < m) : sig m ^ 4 ≤ 81 * (m^2)^3 := by
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hsq : 1 ≤ √(m:ℝ) := by simpa using sqrt_le_sqrt hm₁
  have he := log_le_self (sqrt_nonneg (m:ℝ))
  rw [log_sqrt (Nat.cast_nonneg _)] at he
  have hσ : (sig m:ℝ) ≤ 3 * √(m:ℝ) * m := by
    rw [← div_le_iff₀ (by positivity : (0:ℝ) < m)]
    linarith [sig_harm hm,harmonic_le_one_add_log m]
  have heq : (3 * √(m:ℝ) * m)^4 = 81 * ((m:ℝ)^2)^3 := by
    rw [mul_pow, mul_pow, show √(m:ℝ)^4 = (√(m:ℝ)^2)^2 by ring,
      sq_sqrt (Nat.cast_nonneg _)]
    ring
  exact_mod_cast (pow_le_pow_left₀ (by positivity) hσ 4).trans_eq heq

theorem X_growth : ∀ᶠ y in atTop, 648 * A y ^ 3 < X y := by
  filter_upwards [eventually_ge_atTop (100:ℕ)] with y hy
  have ha : 100 ≤ A y := by
    exact le_trans (by nlinarith : 100 ≤ y^2) (base_bounds (by omega)).1
  have h₀ : (100:ℝ) ≤ A y := by exact_mod_cast ha
  have hA₀ : (0:ℝ) < A y := by linarith
  have h₁ : (100:ℝ)^3 ≤ (A y:ℝ)^3 := by gcongr
  have he : (A y:ℝ)^2 / 3 ≤ exp ((A y:ℝ)^2 / 3) := by
    linarith [add_one_le_exp ((A y:ℝ)^2 / 3)]
  have hh : (648:ℝ) * (A y:ℝ)^3 < (X y:ℝ) := by
    calc
      _ < ((A y:ℝ)^2 / 3)^3 := by
        have h := mul_lt_mul_of_pos_right (by linarith : (648:ℝ)*27 < (A y:ℝ)^3)
          (by positivity : (0:ℝ) < (A y:ℝ)^3)
        linarith only [h]
      _ ≤ exp ((A y:ℝ)^2 / 3)^3 := pow_le_pow_left₀ (by positivity) he _
      _ = exp ((A y:ℝ)^2) := by rw [← exp_nat_mul]; push_cast; ring_nf
      _ ≤ _ := Nat.le_ceil _
  exact_mod_cast hh

theorem small_sig {m y : ℕ} (hx : 648 * A y ^ 3 < X y) (hm : 0 < m)
    (h : m^2 ≤ N y) : sig m < X y := by
  have hX := X_pos y
  have h4 : sig m ^ 4 < X y ^ 4 := by
    calc
      _ ≤ 81 * (m^2)^3 := sig_fourth hm
      _ ≤ 81 * (N y)^3 := by gcongr
      _ = 648 * A y ^ 3 * X y ^ 3 := by unfold N; ring
      _ < X y * X y ^ 3 := Nat.mul_lt_mul_of_pos_right hx (by positivity)
      _ = _ := by ring
  exact lt_of_not_ge fun h' => (not_le.mpr h4) (Nat.pow_le_pow_left h' _)

theorem size_X {y : ℕ} (hx : 648 * A y ^ 3 < X y) :
    2 * A y < X y ∧ N y < X y^4 := by
  have ha := A_pos y
  have hmn : A y ≤ A y^3 := by simpa using
    (Nat.pow_le_pow_right (show 0 < A y from ha) (by decide : 1 ≤ 3))
  have h : 2 * A y < X y := by omega
  have ht := Nat.mul_lt_mul_of_pos_right h (X_pos y)
  exact ⟨h, lt_of_lt_of_le ht ((sq (X y)).symm.le.trans
    (Nat.pow_le_pow_right (X_pos y) (by decide : 2 ≤ 4)))⟩

theorem small_bq {y b q : ℕ} (hb : b^4 ≤ N y) (hq : q^4 ≤ N y) :
    (b*q)^2 ≤ N y := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul, show 2*2 = 4 by rfl, mul_pow, sq]
  exact Nat.mul_le_mul hb hq

end P468Cover
end

noncomputable section
namespace P468Cover
open P468Spec P468Check Finset Filter Real
open scoped Classical

theorem divisor_cases {d b q : ℕ} (hq : q.Prime) (hd : d ∣ b*q) :
    d ∣ b ∨ ∃ a, a ∣ b ∧ d = a*q := by
  by_cases h : q ∣ d
  · exact .inr ⟨d/q, Nat.dvd_of_mul_dvd_mul_right hq.pos
      (by rw [Nat.div_mul_cancel h]; exact hd), (Nat.div_mul_cancel h).symm⟩
  exact .inl ((hq.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_right hd)

theorem first_block {b q c : ℕ} (hb : 0 < b) (hq : q.Prime) (hc : c < q) :
    pref (b*q) c ≤ sig b := by
  rw [sig_eq]
  apply sum_le_sum_of_subset
  intro d hd
  obtain ⟨hd,hdc⟩ := mem_filter.mp hd
  rcases divisor_cases hq (Nat.dvd_of_mem_divisors hd) with h | ⟨a,_,he⟩
  · exact Nat.mem_divisors.mpr ⟨h,hb.ne'⟩
  · have h : q ≤ d := Nat.le_of_dvd (Nat.pos_of_mem_divisors hd)
      (by rw [he]; exact dvd_mul_left _ _)
    omega

theorem two_blocks {b q a : ℕ} (hb : 0 < b) (hq : q.Prime) (hqb : b < q) (ha : 0 < a) :
    pref (b*q) (a*q) = sig b + pref b a * q := by
  let T := b.divisors.filter fun i => i ≤ a
  have hq₀ := hq.pos
  have hsmall {d : ℕ} (hd : d ∈ b.divisors) : d < q :=
    lt_of_le_of_lt (Nat.le_of_dvd hb (Nat.dvd_of_mem_divisors hd)) hqb
  have hbig {d : ℕ} (hd : d ∈ T) : q ≤ d*q :=
    Nat.le_mul_of_pos_left _ (Nat.pos_of_mem_divisors (mem_filter.mp hd).1)
  have dis : Disjoint b.divisors (T.image (fun i => i*q)) := by
    refine disjoint_left.mpr ?_
    rintro _ hd he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact not_lt_of_ge (hbig hi) (hsmall hd)
  have heq : (b*q).divisors.filter (fun d => d ≤ a*q) =
      b.divisors ∪ T.image (fun i => i*q) := by
    ext d
    rw [mem_filter, mem_union]
    constructor
    · rintro ⟨hd,hle⟩
      rcases divisor_cases hq (Nat.dvd_of_mem_divisors hd) with h | ⟨i,hi,rfl⟩
      · exact .inl (Nat.mem_divisors.mpr ⟨h,hb.ne'⟩)
      · exact .inr (mem_image.mpr ⟨i,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hi,hb.ne'⟩,
          Nat.le_of_mul_le_mul_right hle hq₀⟩,rfl⟩)
    · rintro (h | h)
      · exact ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors h).trans
          (Nat.dvd_mul_right b q), by positivity⟩,
          (hsmall h).le.trans (Nat.le_mul_of_pos_left _ ha)⟩
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        obtain ⟨hi,hia⟩ := mem_filter.mp hi
        exact ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hi)
          (dvd_refl q), by positivity⟩,Nat.mul_le_mul_right _ hia⟩
  have hinj : Set.InjOn (fun i => i*q) ↑T := fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hq₀ h
  rw [pref, heq, sum_union dis, sum_image hinj, sig_eq, pref, sum_mul]
  rfl

theorem pref_one {b : ℕ} (hb : 0 < b) : pref b 1 = 1 := by
  have he : b.divisors.filter (fun i => i ≤ 1) = {1} := by
    ext i
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hi,h⟩
      have := Nat.pos_of_mem_divisors hi
      omega
    · rintro rfl
      exact ⟨Nat.one_mem_divisors.mpr hb.ne',le_rfl⟩
  rw [pref,he,sum_singleton]; rfl

/-- A strict lower bound rules out both the first block and the single term q. -/
theorem extract_second {b q t : ℕ} (hb : 0 < b) (hq : q.Prime) (hqb : b < q)
    (ht : t ∈ sums (b*q)) (hlarge : sig b + q < t) :
    ∃ B ∈ sums b, t = sig b + B*q := by
  obtain ⟨c,hc,hd,rfl⟩ := (mem_sums (mul_pos hb hq.pos)).mp ht
  rcases divisor_cases hq hd with h | ⟨a,ha,rfl⟩
  · have he := first_block hb hq ((Nat.le_of_dvd hb h).trans_lt hqb)
    omega
  have ha₀ := Nat.pos_of_dvd_of_pos ha hb
  have he := two_blocks hb hq hqb ha₀
  have ha₁ : 1 < a := by
    by_contra! h
    have h1 : a = 1 := by omega
    rw [he,h1,pref_one hb,one_mul] at hlarge
    omega
  exact ⟨pref b a,(mem_sums hb).mpr ⟨a,ha₁,ha,rfl⟩,he⟩

end P468Cover
end

noncomputable section
namespace P468Cover
open P468Spec P468Check Finset Filter Real
open scoped Classical

theorem candidate_bounds {y P : ℕ} (hp : P ∈ candidates (X y)) :
    P.Prime ∧ X y ≤ P ∧ X y ≤ A y*P ∧ A y*P ≤ N y := by
  obtain ⟨h,hp,_⟩ := mem_filter.mp hp
  obtain ⟨hX,hP⟩ := mem_Icc.mp h
  refine ⟨hp,hX,hX.trans (Nat.le_mul_of_pos_left _ (A_pos _)),?_⟩
  calc
    _ ≤ A y * (2*X y) := Nat.mul_le_mul_left _ hP
    _ = N y := by unfold N; ring

theorem mem_bad₁ {P y : ℕ} : P ∈ bad₁ y ↔ P ∈ candidates (X y) ∧
    ∃ j ∈ Icc 1 (K y), ∃ m ∈ exceptional y, m < A y * P ∧ target y P j ∈ sums m :=
  @mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _

theorem not_exceptional {y P m j : ℕ} (hp : P ∈ candidates (X y))
    (hj : j ∈ Icc 1 (K y)) (hm : 0 < m) (hl : m < A y * P)
    (ht : target y P j ∈ sums m) (hn : P ∉ bad₁ y) :
    V y m ≤ √(U y)/L y ∧ ¬isBase m ∧
      ∀ b q : ℕ, isBase b → q.Prime → Odd q → m = b*q → b^4 ≤ N y := by
  have hmN := hl.le.trans (candidate_bounds hp).2.2.2
  have he : m ∉ exceptional y := by
    intro h
    apply hn
    rw [mem_bad₁]
    exact ⟨hp,j,hj,m,h,hl,ht⟩
  have hx := mem_Ioc.mpr ⟨hm,hmN⟩
  refine ⟨le_of_not_gt (fun h => he (mem_filter.mpr ⟨hx,.inl h⟩)),
    fun h => he (mem_filter.mpr ⟨hx,.inr (.inl h)⟩),?_⟩
  intro b q hb hq ho heq
  exact le_of_not_gt fun h => he (mem_filter.mpr ⟨hx,.inr (.inr ⟨b,q,hb,h,hq,ho,heq⟩)⟩)

theorem b_square {b n : ℕ} (h : b^4 ≤ n) : b^2 ≤ n :=
  by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    exact (Nat.pow_le_pow_right hb (by decide : 2 ≤ 4)).trans h

theorem decompose {y P j m : ℕ} (g : Regular y) (hx : 648 * A y ^ 3 < X y)
    (hp : P ∈ candidates (X y)) (hj : j ∈ Icc 1 (K y))
    (hm : 0 < m) (hl : m < A y * P) (ht : target y P j ∈ sums m)
    (hn : P ∉ bad₁ y) :
    ∃ b q B : ℕ, m = b*q ∧ isBase b ∧ b^4 ≤ N y ∧ q.Prime ∧ Odd q ∧ N y < q^4 ∧
      B ∈ sums b ∧ target y P j = sig b + B*q ∧
      (coeff y j : ℤ) * P = (B:ℤ) * q + offset y b := by
  obtain ⟨hv,hb',hsmall⟩ := not_exceptional hp hj hm hl ht hn
  obtain ⟨b,q,hb,hq,ho,rfl⟩ :=
    (classify hm (mod_obstruction g hp hj hm hl ht hv)).resolve_left hb'
  have hb₀ := isBase_pos hb
  have hbN := hsmall b q hb hq ho rfl
  have hX := (candidate_bounds hp).2.2.1
  have htl := target_large (P := P) g hj
  have hqN : N y < q^4 := by
    by_contra! h
    have hσ := small_sig hx hm (small_bq hbN h)
    have hle := (sums_bounds hm ht).2
    omega
  have hqb : b < q := lt_of_not_ge fun h =>
    (not_le_of_gt hqN) ((Nat.pow_le_pow_left h _).trans hbN)
  have hs := small_sig hx hb₀ (b_square hbN)
  have hq' := (Nat.le_mul_of_pos_left q hb₀).trans_lt hl
  have h12 : sig b + q < target y P j := by omega
  obtain ⟨B,hB,he⟩ := extract_second hb₀ hq hqb ht h12
  refine ⟨b,q,B,rfl,hb,hbN,hq,ho,hqN,hB,he,?_⟩
  have he' := congrArg (fun t : ℕ => (t:ℤ)) he
  unfold target at he'
  push_cast at he'
  unfold offset
  linarith only [he']

end P468Cover
end

noncomputable section
namespace P468Cover
open P468Spec P468Check Finset Filter Real
open scoped Classical

/-- A top deletion either stops at or before j, or includes all of 1,...,j+1
    on the denominator side. There is no intermediate deletion sum. -/
theorem deletion_dichotomy {b c j : ℕ} (hb : 0 < b)
    (hd : ∀ i ∈ Icc 1 (j+1), i ∣ b) :
    sig b - pref b c ≤ removed b j ∨ removed b (j+1) ≤ sig b - pref b c := by
  let S := b.divisors.filter fun i => c < b/i
  have he : sig b - pref b c = ∑ i ∈ S, b / i := by
    have hcut : pref b c + (b.divisors.filter (fun d => ¬d ≤ c)).sum id = sig b := by
      rw [sig_eq]
      exact sum_filter_add_sum_filter_not _ _ _
    rw [← hcut,Nat.add_sub_cancel_left, sum_filter,
      ← Nat.sum_div_divisors b (fun d => if ¬ d ≤ c then id d else 0)]
    simp only [S, sum_filter, not_le, id_eq]
  rw [he]
  rcases le_or_gt (b/(j+1)) c with h | h
  · left
    apply sum_le_sum_of_subset
    intro i hi
    obtain ⟨hi,hc⟩ := mem_filter.mp hi
    refine mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hi, ?_⟩
    by_contra! hh
    exact not_lt_of_ge ((Nat.div_le_div_left hh (by omega)).trans h) hc
  · right
    apply sum_le_sum_of_subset
    intro i hi
    obtain ⟨h₀,h₁⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd i hi,hb.ne'⟩,
      h.trans_le (Nat.div_le_div_left h₁ h₀)⟩

theorem equal_sig_ratio {y b : ℕ} (hb : 0 < b) (hba : b < A y) (he : sig b = sig (A y)) :
    r y < (sig b:ℝ) / b := by
  have hs := sig_pos (A_pos y)
  rw [he, r]
  exact div_lt_div_of_pos_left (by positivity) (by positivity) (by exact_mod_cast hba)

/-- If d is absent, one of its prime powers is absent. The lost geometric
    factor is at least 1/d. The support from m also bounds its divisor b. -/
theorem force_small_dvd {y b m : ℕ} (g : Regular y) (hm : 0 < m) (hb : 0 < b)
    (hd : b ∣ m) (hv : V y m ≤ √(U y)/L y) (hba : b < A y) (he : sig b = sig (A y)) :
    ∀ d ∈ Icc 1 (K y+1), d ∣ b := by
  intro d hi
  obtain ⟨hd₀,hdk⟩ := mem_Icc.mp hi
  have hy := g.hdiv
  have hdy : d ≤ y := by omega
  by_contra hn
  have h₁ := missing_loss hm hb hd hd₀ hdy hn
  have h₂ := equal_sig_ratio hb hba he
  have h₃ := g.hF m hv
  have h₄ := g.hW.trans (euler_sandwich y m).1
  have hU := g.hU
  have hd' : (d:ℝ) ≤ (K y:ℝ)+1 := by exact_mod_cast hdk
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd₀
  have h₅ : U y / 16 ≤ euler y m / d := by
    rw [le_div_iff₀ hdpos,mul_comm]
    have hu : U y / 16 ≤ U y ^ 2 := by nlinarith
    exact (mul_le_mul hd' hu (by linarith) (by positivity)).trans (g.hKU.trans h₄)
  linarith

theorem ratio_excess {y b m : ℕ} (g : Regular y) (hm : 0 < m) (hb : 0 < b)
    (hd : b ∣ m) (hv : V y m ≤ √(U y)/L y) (he : sig b = sig (A y)) :
    ((A y:ℝ) - b) * r y ≤ (b:ℝ) * (U y/16) := by
  have hbound : (sig b:ℝ)/b ≤ euler y m := by
    rw [geo_prod hm hb hd]
    exact prod_le_prod₀ (fun _ hp => geo_nonneg (support_prime hp) b)
      (fun _ hp => geo_le (support_prime hp) b)
  have hh := hbound.trans (g.hF m hv)
  rw [div_le_iff₀ (by positivity), he] at hh
  have hA := A_pos y
  have hσ : (A y:ℝ) * r y = sig (A y) := by rw [r]; field_simp
  linarith only [hσ,hh]

theorem StrictH {y j b : ℕ} (g : Regular y) (hj : j ∈ Icc 1 (K y))
    (hb : 0 < b) (hba : b < A y) (hr : ((A y:ℝ) - b) * r y ≤ (b:ℝ) * (U y/16)) :
    (b:ℝ) * harmonic j < (A y:ℝ) * harmonic j ∧
    (A y:ℝ) * harmonic j < (b:ℝ) * harmonic (j+1) := by
  obtain ⟨hj₁,hjk⟩ := mem_Icc.mp hj
  have hH : (0:ℝ) < harmonic j :=
    lt_of_lt_of_le (log_pos (by exact_mod_cast (show 1 < j+1 by omega))) (log_add_one_le_harmonic j)
  have hA : (b:ℝ) < A y := by exact_mod_cast hba
  refine ⟨mul_lt_mul_of_pos_right hA hH, ?_⟩
  have hu := g.hU
  have hl := g.hL
  have hr₀ : 0 < r y := by linarith [g.hr]
  have hU₀ : 0 < U y := by linarith
  have hh : (harmonic j:ℝ) ≤ U y := by linarith [g.harm hj]
  have hj' : ((j+1:ℕ):ℝ) ≤ (K y:ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hjk
  have hsmall : (U y/16) * (harmonic j:ℝ) * ((j+1:ℕ):ℝ) < r y := by
    calc
      _ ≤ U y/16 * U y * ((K y:ℝ) + 1) := by gcongr
      _ = ((K y:ℝ)+1)*U y^2/16 := by ring
      _ < _ := by linarith [g.hKU,g.hr]
  have hb₀ : (0:ℝ) < b := by positivity
  have ht : ((A y:ℝ) - b) * (harmonic j:ℝ) * ((j+1:ℕ):ℝ) < b := by
    apply lt_of_mul_lt_mul_right _ hr₀.le
    calc
      _ = ((A y:ℝ) - b) * r y * ((harmonic j:ℝ) * ((j+1:ℕ):ℝ)) := by ring
      _ ≤ (b:ℝ) * (U y/16) * ((harmonic j:ℝ) * ((j+1:ℕ):ℝ)) :=
        mul_le_mul_of_nonneg_right hr (by positivity)
      _ = (b:ℝ) * (U y/16 * (harmonic j:ℝ) * ((j+1:ℕ):ℝ)) := by ring
      _ < _ := mul_lt_mul_of_pos_left hsmall hb₀
  rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, mul_add]
  rw [← lt_div_iff₀ (by positivity : (0:ℝ) < ((j+1:ℕ):ℝ)), div_eq_mul_inv] at ht
  linarith only [ht]

end P468Cover
end

noncomputable section
namespace P468Cover
open P468Spec P468Check Finset Filter Real
open scoped Classical

theorem deletion_gap {y j b m : ℕ} (g : Regular y) (hj : j ∈ Icc 1 (K y))
    (hm : 0 < m) (hb : 0 < b) (hd : b ∣ m) (hv : V y m ≤ √(U y)/L y)
    (hba : b < A y) (he : sig b = sig (A y)) :
    removed b j < removed (A y) j ∧ removed (A y) j < removed b (j+1) := by
  have hf := force_small_dvd g hm hb hd hv hba he
  have hjk := (mem_Icc.mp hj).2
  have hd₁ : ∀ i ∈ Icc 1 (j+1), i ∣ b := fun i hi =>
    hf i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans (by omega)⟩)
  have hd₂ : ∀ i ∈ Icc 1 j, i ∣ b := fun i hi =>
    hf i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans (by omega)⟩)
  have h := StrictH g hj hb hba (ratio_excess g hm hb hd hv he)
  rw [← removed_eq hd₂, ← removed_eq (g.base_dvd hjk), ← removed_eq hd₁] at h
  exact_mod_cast h

/-- Equal divisor sums force the same prime and hence a forbidden deletion sum. -/
theorem offset_ne {y P j b q B : ℕ} (g : Regular y)
    (hp : P ∈ candidates (X y)) (hj : j ∈ Icc 1 (K y))
    (hb : 0 < b) (hq : q.Prime) (hlt : b*q < A y*P)
    (hv : V y (b*q) ≤ √(U y)/L y) (hσ : sig b < X y)
    (hB : B ∈ sums b) (ht : target y P j = sig b + B*q) :
    offset y b ≠ 0 := by
  intro hz
  have he : sig b = sig (A y) := by unfold offset at hz; omega
  obtain ⟨hp',hPX,_⟩ := candidate_bounds hp
  have heq : coeff y j * P = B*q := by unfold target at ht; omega
  have hpos := sums_bounds hb hB
  have hBP : B < P := hpos.2.trans_lt (hσ.trans_le hPX)
  have hnd := Nat.not_dvd_of_pos_of_lt (by omega : 0 < B) hBP
  have hdiv : P ∣ B*q := by rw [← heq]; exact dvd_mul_left _ _
  have hPQ := (Nat.prime_dvd_prime_iff_eq hp' hq).mp ((hp'.dvd_mul.mp hdiv).resolve_left hnd)
  subst q
  have hbc := Nat.eq_of_mul_eq_mul_right hp'.pos heq
  have hba := Nat.lt_of_mul_lt_mul_right hlt
  have hm := mul_pos hb hp'.pos
  have hd := Nat.dvd_mul_right b P
  have hgap := deletion_gap g hj hm hb hd hv hba he
  have hforce := force_small_dvd g hm hb hd hv hba he
  obtain ⟨c,hc,hcb,hcB⟩ := (mem_sums hb).mp hB
  have hd' : ∀ i ∈ Icc 1 (j+1), i ∣ b := by
    intro i hi
    have hjk := (mem_Icc.mp hj).2
    obtain ⟨h₀,h₁⟩ := mem_Icc.mp hi
    exact hforce i (mem_Icc.mpr ⟨h₀,by omega⟩)
  have hdich := deletion_dichotomy (c := c) hb hd'
  have hr := removed_lt g hj
  unfold coeff at hbc
  omega

end P468Cover
end

noncomputable section
namespace P468Cover
open P468Spec P468Check Finset Filter Real
open scoped Classical

theorem mem_bad₂ {P y : ℕ} : P ∈ bad₂ y ↔ P ∈ candidates (X y) ∧
    P ∉ bad₁ y ∧ ∃ j ∈ Icc 1 (K y), ∃ b q B : ℕ,
      isBase b ∧ b^4 ≤ N y ∧ q.Prime ∧ Odd q ∧ N y < q^4 ∧ N y < P^4 ∧
      b*q < A y * P ∧ target y P j ∈ sums (b*q) ∧ B ∈ sums b ∧
      offset y b ≠ 0 ∧ (coeff y j : ℤ) * P = (B:ℤ) * q + offset y b :=
  by
    unfold bad₂
    exact @mem_filter _ _ _ _ _

/-- Every collision before AP is covered by one of the two fixed bad sets. -/
theorem collision_cover :
    ∀ᶠ y : ℕ in atTop, ∀ P ∈ candidates (X y), ∀ j ∈ Icc 1 (K y),
      ∀ m : ℕ, 0 < m → m < A y * P → target y P j ∈ sums m →
        P ∈ bad₁ y ∪ bad₂ y := by
  filter_upwards [regular_eventually,X_growth] with y g hx
  intro P hp j hj m hm hl ht
  rw [mem_union]
  by_cases hn : P ∈ bad₁ y
  · exact .inl hn
  obtain ⟨b,q,B,rfl,hb,hbN,hq,ho,hqN,hB,he,heq⟩ := decompose g hx hp hj hm hl ht hn
  have hv := (not_exceptional hp hj hm hl ht hn).1
  have hb₀ := isBase_pos hb
  have hσ := small_sig hx hb₀ (b_square hbN)
  have hne := offset_ne g hp hj hb₀ hq hl hv hσ hB he
  have hP : N y < P^4 := (size_X hx).2.trans_le
    (Nat.pow_le_pow_left (candidate_bounds hp).2.1 _)
  exact .inr (mem_bad₂.mpr ⟨hp,hn,j,hj,b,q,B,hb,hbN,hq,ho,hqN,hP,hl,ht,hB,hne,heq⟩)

/-- Direct input to the positive-m collision argument of P468Check.finish. -/
theorem collision_cover_D :
    ∀ᶠ y : ℕ in atTop, ∀ P ∈ candidates (X y), ∀ j ∈ Icc 1 (K y),
      ∀ m : ℕ, 0 < m → m < A y * P → target y P j - 1 ∈ D m →
        P ∈ bad₁ y ∪ bad₂ y := by
  filter_upwards [regular_eventually,collision_cover] with y g h
  intro P hp j hj m hm hl ht
  have ht' := (sums_D hm).mpr ht
  have hpos := target_large (P := P) g hj
  rw [Nat.add_sub_of_le (by omega : 1 ≤ target y P j)] at ht'
  exact h P hp j hj m hm hl ht'

end P468Cover
end

end P468Collision

