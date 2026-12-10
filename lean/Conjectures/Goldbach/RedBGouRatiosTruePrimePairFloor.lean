import Mathlib
import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.Parent

namespace RedBTruePrimePairFloor

noncomputable def g (n : ℕ) : ℝ := if 3 ≤ n then 1 - 1 / ((n : ℝ) - 1) ^ 2 else 1

theorem g_pos (n : ℕ) : 0 < g n := by
  unfold g
  split_ifs with h
  · have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    have hsq : (4 : ℝ) ≤ ((n : ℝ) - 1) ^ 2 := by nlinarith
    have hq : 1 / ((n : ℝ) - 1) ^ 2 ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) hsq
    linarith
  · exact one_pos

theorem g_le_one (n : ℕ) : g n ≤ 1 := by
  unfold g
  split_ifs with h
  · have hq : 0 ≤ 1 / ((n : ℝ) - 1) ^ 2 := by positivity
    linarith
  · exact le_rfl

theorem g_le_f (p : ℕ) :
    g p ≤ (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) := by
  unfold g
  split_ifs with h1 h2 h2
  · exact le_rfl
  · have hq : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    linarith
  · exact absurd h2.2 (by omega)
  · exact le_rfl

theorem g_prod (M : ℕ) :
    ∏ n ∈ Finset.range (M + 3), g n = ((M : ℝ) + 2) / (2 * ((M : ℝ) + 1)) := by
  induction M with
  | zero => norm_num [Finset.prod_range_succ, g]
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by ring, Finset.prod_range_succ, ih]
    have h3 : 3 ≤ k + 3 := by omega
    have hg : g (k + 3) = 1 - 1 / ((k : ℝ) + 2) ^ 2 := by
      unfold g
      split_ifs
      push_cast
      ring_nf
    rw [hg]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem half_le_finprod (s : Finset ℕ) :
    (1 / 2 : ℝ) ≤ ∏ p ∈ s, (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) := by
  have hsub : s ⊆ Finset.range (s.sup id + 3) := by
    intro p hp
    have hle : id p ≤ s.sup id := Finset.le_sup hp
    have hle' : p ≤ s.sup id := hle
    exact Finset.mem_range.mpr (by omega)
  have h1 : ∏ p ∈ s, g p ≤
      ∏ p ∈ s, (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) :=
    Finset.prod_le_prod₀ (fun p _ => (g_pos p).le) (fun p _ => g_le_f p)
  have h2 : ∏ p ∈ Finset.range (s.sup id + 3), g p ≤ ∏ p ∈ s, g p := by
    rw [← Finset.prod_sdiff hsub]
    have hle : ∏ p ∈ Finset.range (s.sup id + 3) \ s, g p ≤ 1 := by
      calc ∏ p ∈ Finset.range (s.sup id + 3) \ s, g p
          ≤ ∏ p ∈ Finset.range (s.sup id + 3) \ s, (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun p _ => (g_pos p).le) (fun p _ => g_le_one p)
        _ = 1 := Finset.prod_const_one
    have hnn : 0 ≤ ∏ p ∈ s, g p := Finset.prod_nonneg (fun p _ => (g_pos p).le)
    calc (∏ p ∈ Finset.range (s.sup id + 3) \ s, g p) * ∏ p ∈ s, g p
        ≤ 1 * ∏ p ∈ s, g p := mul_le_mul_of_nonneg_right hle hnn
      _ = ∏ p ∈ s, g p := one_mul _
  have h3 : (1 / 2 : ℝ) ≤ ∏ p ∈ Finset.range (s.sup id + 3), g p := by
    rw [g_prod]
    have hM0 : (0 : ℝ) ≤ ((s.sup id : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  linarith

theorem half_le_twin :
    (1 / 2 : ℝ) ≤ ∏' p : ℕ, (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) := by
  by_cases hm : Multipliable
      (fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1)
  · exact le_hasProd_of_le_prod hm.hasProd (fun s => half_le_finprod s)
  · rw [tprod_eq_one_of_not_multipliable hm]
    norm_num

theorem one_le_local (N : ℕ) :
    (1 : ℝ) ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  calc (1 : ℝ) = ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), (1 : ℝ) :=
        Finset.prod_const_one.symm
    _ ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      apply Finset.prod_le_prod₀ (fun p _ => zero_le_one)
      intro p hp
      have h2 : 2 < p := (Finset.mem_filter.mp hp).2
      have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2
      rw [le_div_iff₀ (by linarith)]
      linarith

theorem one_le_SS (N : ℕ) :
    (1 : ℝ) ≤ 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
      ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  have h1 := half_le_twin
  have h2 := one_le_local N
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

theorem log_le_of_le {k N : ℕ} (hk : k ≤ N) : Real.log (k : ℝ) ≤ Real.log (N : ℝ) := by
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg N
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hk)

theorem vm_le {k N : ℕ} (hk : k ≤ N) :
    (ArithmeticFunction.vonMangoldt k : ℝ) ≤ Real.log (N : ℝ) :=
  ArithmeticFunction.vonMangoldt_le_log.trans (log_le_of_le hk)

theorem pointwise (N m : ℕ) (hm : m ≤ N) :
    (ArithmeticFunction.vonMangoldt m : ℝ) * (ArithmeticFunction.vonMangoldt (N - m) : ℝ) ≤
      (if m.Prime ∧ (N - m).Prime then Real.log (m : ℝ) * Real.log ((N - m : ℕ) : ℝ) else 0)
      + Real.log (N : ℝ) * (if ¬ m.Prime then (ArithmeticFunction.vonMangoldt m : ℝ) else 0)
      + Real.log (N : ℝ) *
        (if ¬ (N - m).Prime then (ArithmeticFunction.vonMangoldt (N - m) : ℝ) else 0) := by
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have ha : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt m := ArithmeticFunction.vonMangoldt_nonneg
  have hb : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt (N - m) :=
    ArithmeticFunction.vonMangoldt_nonneg
  have ha' : (ArithmeticFunction.vonMangoldt m : ℝ) ≤ Real.log (N : ℝ) := vm_le hm
  have hb' : (ArithmeticFunction.vonMangoldt (N - m) : ℝ) ≤ Real.log (N : ℝ) :=
    vm_le (Nat.sub_le N m)
  by_cases h1 : m.Prime
  · by_cases h2 : (N - m).Prime
    · have e1 := ArithmeticFunction.vonMangoldt_apply_prime h1
      have e2 := ArithmeticFunction.vonMangoldt_apply_prime h2
      simp only [h1, h2, and_self, not_true_eq_false, ↓reduceIte, mul_zero, add_zero]
      rw [e1, e2]
    · simp only [h1, h2, and_false, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        mul_zero, add_zero, zero_add]
      nlinarith [mul_nonneg (sub_nonneg.mpr ha') hb]
  · have hc : (0 : ℝ) ≤
        (if ¬ (N - m).Prime then (ArithmeticFunction.vonMangoldt (N - m) : ℝ) else 0) := by
      split_ifs
      · exact le_rfl
      · exact hb
    simp only [h1, false_and, not_false_eq_true, ↓reduceIte, zero_add]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb') ha, mul_nonneg hL hc]

theorem reflect_sum (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1),
        (if ¬ (N - m).Prime then (ArithmeticFunction.vonMangoldt (N - m) : ℝ) else 0)
      = ∑ m ∈ Finset.range (N + 1),
        (if ¬ m.Prime then (ArithmeticFunction.vonMangoldt m : ℝ) else 0) :=
  Finset.sum_flip
    (fun m : ℕ => if ¬ m.Prime then (ArithmeticFunction.vonMangoldt m : ℝ) else 0)

theorem notprime_sum (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1),
        (if ¬ m.Prime then (ArithmeticFunction.vonMangoldt m : ℝ) else 0)
      = Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ) := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
  symm
  apply Finset.sum_subset
  · intro x hx
    rw [Finset.mem_Ioc] at hx
    exact Finset.mem_range.mpr (by omega)
  · intro x hx hx'
    have hx0 : x = 0 := by
      rw [Finset.mem_range] at hx
      rw [Finset.mem_Ioc] at hx'
      omega
    subst hx0
    simp

theorem conv_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.range (N + 1),
        (ArithmeticFunction.vonMangoldt m : ℝ) * (ArithmeticFunction.vonMangoldt (N - m) : ℝ) ≤
      (∑ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime ∧ (N-p).Prime),
          Real.log (p : ℝ)*Real.log ((N-p : ℕ) : ℝ))
      + 4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hSle : ∑ m ∈ Finset.range (N + 1),
      (if ¬ m.Prime then (ArithmeticFunction.vonMangoldt m : ℝ) else 0)
      ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    rw [notprime_sum N]
    exact (le_abs_self _).trans
      (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by exact_mod_cast hN))
  have hT : ∑ m ∈ Finset.range (N + 1),
      (if m.Prime ∧ (N - m).Prime then Real.log (m : ℝ) * Real.log ((N - m : ℕ) : ℝ) else 0)
      = ∑ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime ∧ (N-p).Prime),
          Real.log (p : ℝ)*Real.log ((N-p : ℕ) : ℝ) :=
    (Finset.sum_filter _ _).symm
  have hstep : ∑ m ∈ Finset.range (N + 1),
      (ArithmeticFunction.vonMangoldt m : ℝ) * (ArithmeticFunction.vonMangoldt (N - m) : ℝ) ≤
      ∑ m ∈ Finset.range (N + 1),
        ((if m.Prime ∧ (N - m).Prime then Real.log (m : ℝ) * Real.log ((N - m : ℕ) : ℝ) else 0)
        + Real.log (N : ℝ) * (if ¬ m.Prime then (ArithmeticFunction.vonMangoldt m : ℝ) else 0)
        + Real.log (N : ℝ) *
          (if ¬ (N - m).Prime then (ArithmeticFunction.vonMangoldt (N - m) : ℝ) else 0)) :=
    Finset.sum_le_sum
      (fun m hm => pointwise N m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    reflect_sum N, hT] at hstep
  nlinarith [mul_le_mul_of_nonneg_left hSle hL]

theorem one_le_log (N : ℕ) (hN : 4 ≤ N) : (1 : ℝ) ≤ Real.log (N : ℝ) := by
  have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by linarith)]
  have he := Real.exp_one_lt_d9
  linarith

theorem rpow_small (C ω : ℝ) (hω : 0 < ω) :
    ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → C * (n : ℝ) ^ (1 - ω + ω / 2) ≤ (1 / 4) * (n : ℝ) := by
  have hev : ∀ᶠ x : ℝ in Filter.atTop, 4 * C ≤ x ^ (ω / 2) :=
    (tendsto_rpow_atTop (by positivity : 0 < ω / 2)).eventually_ge_atTop (4 * C)
  obtain ⟨X, hX⟩ :=
    Filter.eventually_atTop.mp (hev.and (Filter.eventually_ge_atTop (1 : ℝ)))
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge X
  refine ⟨N₁, ?_⟩
  intro n hn
  have hx : X ≤ (n : ℝ) := hN₁.trans (by exact_mod_cast hn)
  obtain ⟨h4, h1⟩ := hX (n : ℝ) hx
  have hx0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hy : 0 < (n : ℝ) ^ (ω / 2) := Real.rpow_pos_of_pos hx0 _
  have e : (1 - ω + ω / 2) = 1 + (-(ω / 2)) := by ring
  rw [e, Real.rpow_add hx0, Real.rpow_one, Real.rpow_neg hx0.le]
  have hc : C * ((n : ℝ) ^ (ω / 2))⁻¹ ≤ 1 / 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hy]
    linarith
  calc C * ((n : ℝ) * ((n : ℝ) ^ (ω / 2))⁻¹)
      = (C * ((n : ℝ) ^ (ω / 2))⁻¹) * (n : ℝ) := by ring
    _ ≤ (1 / 4) * (n : ℝ) := mul_le_mul_of_nonneg_right hc hx0.le

theorem power_sublinear :
    ∀ C e : ℝ, 0<e → ∃ N : ℕ, ∀ n : ℕ, N≤n →
      C*Real.sqrt (n:ℝ)*(Real.log (n:ℝ))^3 ≤ e*(n:ℝ) := by
  intro C e he
  have hsmall : ∀ᶠ x : ℝ in Filter.atTop,
      C * Real.sqrt x * (Real.log x) ^ 3 ≤ e * x := by
    filter_upwards [
      ((isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ)
        (show 0 < (1 / 2 : ℝ) by norm_num)).const_mul_left (C / e)).eventuallyLE,
      Filter.eventually_ge_atTop (0 : ℝ)] with x hx hx0
    have hbound : (C / e) * (Real.log x) ^ 3 ≤ Real.sqrt x := by
      rw [Real.sqrt_eq_rpow]
      exact (le_abs_self _).trans (by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 (1 / 2)),
          Real.rpow_natCast] using hx)
    calc
      C * Real.sqrt x * (Real.log x) ^ 3 =
          ((C / e) * (Real.log x) ^ 3) * (e * Real.sqrt x) := by
        field_simp [he.ne']
      _ ≤ Real.sqrt x * (e * Real.sqrt x) :=
        mul_le_mul_of_nonneg_right hbound (mul_nonneg he.le (Real.sqrt_nonneg x))
      _ = e * x := by
        calc
          Real.sqrt x * (e * Real.sqrt x) = e * (Real.sqrt x * Real.sqrt x) := by ring
          _ = e * x := by rw [Real.mul_self_sqrt hx0]
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hsmall
  obtain ⟨N, hN⟩ := exists_nat_ge X
  refine ⟨N, ?_⟩
  intro n hn
  exact hX (n : ℝ) (hN.trans (by exact_mod_cast hn))

end RedBTruePrimePairFloor

theorem Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor : (by
  classical
  exact let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let SS := fun N : ℕ => 2 * C₀ * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let Zq := fun (q : ℕ) (a b c d : ℂ) => ζq q (a + b) * ζq q (c + d) / (ζq q (a + d) * ζq q (b + c)) * Aq q a b c d
    let prim := fun (q : ℕ) [NeZero q] => Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let Me := fun (q : ℕ) [NeZero q] (e : ℕ) => ((prim q).filter (fun χ => χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card
    let Xqe := fun (q e : ℕ) (s : ℂ) => ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) * Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)
    let Hq := fun (q : ℕ) [NeZero q] (a b : ℂ) => (Me q 0 : ℂ) * Xqe q 0 a * Xqe q 0 b + (Me q 1 : ℂ) * Xqe q 1 a * Xqe q 1 b
    let raw := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ) * Zq q a b s t + Hq q a b * Zq q (1-b) (1-a) s t
    let box := fun (q : ℕ) (η : ℝ) (a b s t : ℂ) =>
      a.re = 1/2 ∧ b.re = 1/2 ∧ s.re = 1/2+η ∧ t.re = 1/2+η ∧
      max (max |a.im| |b.im|) (max |s.im| |t.im|) ≤ 100 * Real.log (2 * (q : ℝ))
    let M := fun (q : ℕ) [NeZero q] (a b s t V : ℂ) =>
      if a+b=1 then Filter.Tendsto (fun z : ℂ => raw q z b s t)
        (nhdsWithin a {a}ᶜ) (nhds V) else V = raw q a b s t
    let RC := fun (ω : ℝ) =>
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (q : ℕ) [NeZero q], 1 < q → ∀ a b s t : ℂ, box q η a b s t → ∃ V : ℂ,
          M q a b s t V ∧
          ‖(∑ χ ∈ prim q, DirichletCharacter.LFunction χ a * DirichletCharacter.LFunction (star χ) b /
              (DirichletCharacter.LFunction χ s * DirichletCharacter.LFunction (star χ) t)) - V‖ ≤
            C * (q : ℝ) ^ (1 - ω + ε) * (1 + max (max |a.im| |b.im|) (max |s.im| |t.im|)) ^ B
    ∀ ω : ℝ, 0 < ω → ω ≤ 1/2 → RC ω → (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (z : ℂ), 0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 → z.re = 1 / 2) →
      ∃ c : ℝ, 0<c ∧ ∃ N₀ : ℕ, 4≤N₀ ∧ ∀ N≥N₀, Even N →
        c*(N : ℝ) ≤
          ∑ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime ∧ (N-p).Prime),
            Real.log (p : ℝ)*Real.log ((N-p : ℕ) : ℝ)) := by
  classical
  dsimp only
  intro ω hω0 hω hRC hGRH
  have hpar := GouB2.parent_frozen
  dsimp only at hpar
  obtain ⟨C, hC, N₀, hb⟩ := hpar ω hω0 hω hRC hGRH (ω / 2) (by positivity)
  obtain ⟨N₁, hN₁⟩ := RedBTruePrimePairFloor.rpow_small C ω hω0
  obtain ⟨N₂, hN₂⟩ := RedBTruePrimePairFloor.power_sublinear 4 (1 / 4) (by norm_num)
  refine ⟨1 / 2, by norm_num, max (max N₀ N₁) (max N₂ 4),
    le_max_of_le_right (le_max_right _ _), ?_⟩
  intro N hN hev
  have hN0 : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN4 : 4 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have habs := hb N hN0 hev
  have hlow := (abs_le.mp habs).1
  have hsmall := hN₁ N hN1
  have hpow := hN₂ N hN2
  have hconv := RedBTruePrimePairFloor.conv_le N (by omega)
  have hSS := RedBTruePrimePairFloor.one_le_SS N
  have hlog := RedBTruePrimePairFloor.one_le_log N hN4
  have hNR : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hmain := le_mul_of_one_le_right hNR hSS
  have hcube : 4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤
      4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (by norm_num)) (by positivity)
  linarith
