import Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.PolyaVinogradov
import Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.WeilStepanov

/-!
# Burgess Short Character Sum Bound (`burgess_r_step`)

Proves Conjunct 2 of `PostgrhPolyaVinogradovBurgessShortChars`: for every `r ≥ 1` and `ε > 0`,
there exists `C_B > 0` such that for every prime `q`, nonprincipal `χ : DirichletCharacter ℂ q`,
and `M, N : ℕ` with `1 ≤ N`,
```
‖∑ n ∈ Finset.Icc (M + 1) (M + N), χ (n : ZMod q)‖ ≤
  C_B * N ^ (1 - 1 / r) * q ^ ((r + 1) / (4 * r ^ 2) + ε).
```
-/

namespace Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars

noncomputable section

open Finset BigOperators Real
open scoped Classical

section BasicCharSumLemmas

lemma log_le_rpow_div_of_pos {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have h1 : Real.log (x ^ δ) ≤ x ^ δ - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hδ]
  linarith

lemma dirichlet_norm_eq_one_of_isUnit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x : ZMod q} (hx : IsUnit x) : ‖χ x‖ = 1 := by
  rcases hx with ⟨u, rfl⟩
  have h1 : ‖χ (u : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
  have h2 : ‖χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
  have hmul : ‖χ (u : ZMod q)‖ * ‖χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q)‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  nlinarith [norm_nonneg (χ (u : ZMod q)), norm_nonneg (χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q))]

lemma dirichlet_sum_univ_eq_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : ∑ x : ZMod q, χ x = 0 := by
  have hex : ∃ u : (ZMod q)ˣ, χ (u : ZMod q) ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hχ
    ext u
    rw [MulChar.one_apply u.isUnit]
    exact hall u
  obtain ⟨u, hu⟩ := hex
  have hmul : χ (u : ZMod q) * ∑ x : ZMod q, χ x = ∑ x : ZMod q, χ x := by
    rw [Finset.mul_sum]
    let eU : ZMod q ≃ ZMod q :=
      { toFun := fun x => (u : ZMod q) * x
        invFun := fun x => ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * x
        left_inv := fun x => by dsimp; rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
        right_inv := fun x => by dsimp; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] }
    refine Fintype.sum_equiv eU _ _ fun x => ?_
    simp [eU, map_mul]
  have hsub : (χ (u : ZMod q) - 1) * ∑ x : ZMod q, χ x = 0 := by
    linear_combination hmul
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hu)

lemma charSum_Icc_add_q {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (M : ℕ) :
    ∑ n ∈ Finset.Icc (M + 1) (M + q), χ (n : ZMod q) = 0 := by
  have hq_pos : 0 < q := NeZero.pos q
  have hbij : ∑ n ∈ Finset.Icc (M + 1) (M + q), χ (n : ZMod q) = ∑ x : ZMod q, χ x := by
    refine Finset.sum_nbij (fun n : ℕ => (n : ZMod q)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
      have hdiv : (q : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        exact sub_eq_zero.mpr hab
      rcases hdiv with ⟨k, hk⟩
      have hlt : |(a : ℤ) - (b : ℤ)| < (q : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      have hk0 : k = 0 := by
        by_contra hkne
        have h1 : 1 ≤ |k| := Int.one_le_abs hkne
        have h2 : (q : ℤ) ≤ |(a : ℤ) - (b : ℤ)| := by
          rw [hk, abs_mul, abs_of_pos (by exact_mod_cast hq_pos)]
          nlinarith
        omega
      rw [hk0, mul_zero] at hk
      omega
    · intro x _
      let k := ((x - (M + 1 : ZMod q)).val)
      have hk_lt : k < q := ZMod.val_lt _
      refine ⟨M + 1 + k, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_Icc]; omega
      · push_cast
        simp only [k, ZMod.natCast_zmod_val]
        ring
  rw [hbij, dirichlet_sum_univ_eq_zero hχ]

lemma charSum_Icc_mod {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (M N : ℕ) :
    ∑ n ∈ Finset.Icc (M + 1) (M + N), χ (n : ZMod q) =
      ∑ n ∈ Finset.Icc (M + 1) (M + N % q), χ (n : ZMod q) := by
  have hq_pos : 0 < q := NeZero.pos q
  induction hlen : N / q generalizing M N with
  | zero =>
    have hlt : N < q := (Nat.div_eq_zero_iff.mp hlen).resolve_left (by omega)
    rw [Nat.mod_eq_of_lt hlt]
  | succ k ih =>
    have hge : q ≤ N := by
      by_contra hlt
      have : N / q = 0 := Nat.div_eq_of_lt (by omega)
      omega
    have hsplit : Finset.Icc (M + 1) (M + N) =
        Finset.Icc (M + 1) (M + (N - q)) ∪ Finset.Icc (M + (N - q) + 1) (M + (N - q) + q) := by
      ext n
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.Icc (M + 1) (M + (N - q)))
        (Finset.Icc (M + (N - q) + 1) (M + (N - q) + q)) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_Icc] at hn1 hn2
      omega
    rw [hsplit, Finset.sum_union hdisj, charSum_Icc_add_q hχ (M + (N - q)), add_zero]
    have hdiv_sub : (N - q) / q = k := by
      have : N = (N - q) + q := by omega
      rw [this, Nat.add_div_right _ hq_pos] at hlen
      omega
    have hmod_sub : (N - q) % q = N % q := by
      have : N = (N - q) + q := by omega
      conv_rhs => rw [this, Nat.add_mod_right]
    rw [ih M (N - q) hdiv_sub, hmod_sub]

lemma norm_charSum_Icc_le_length {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (M N : ℕ) :
    ‖∑ n ∈ Finset.Icc (M + 1) (M + N), χ (n : ZMod q)‖ ≤ (N : ℝ) := by
  calc
    ‖∑ n ∈ Finset.Icc (M + 1) (M + N), χ (n : ZMod q)‖
      ≤ ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc (M + 1) (M + N), (1 : ℝ) :=
        Finset.sum_le_sum fun n _ => DirichletCharacter.norm_le_one χ _
    _ = ((Finset.Icc (M + 1) (M + N)).card : ℝ) := by simp
    _ = (N : ℝ) := by
        have : (Finset.Icc (M + 1) (M + N)).card = N := by simp [Nat.card_Icc]
        exact_mod_cast this

lemma charSum_Icc_shift {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (M N s : ℕ) (hs : s ≤ N) :
    ∑ n ∈ Finset.Icc (M + 1) (M + N), χ (n : ZMod q) =
      ∑ n ∈ Finset.Icc (M + 1) (M + N), χ ((n + s : ℕ) : ZMod q) +
        ∑ n ∈ Finset.Icc (M + 1) (M + s), χ (n : ZMod q) -
        ∑ n ∈ Finset.Icc (M + N + 1) (M + N + s), χ (n : ZMod q) := by
  have hshift : ∑ n ∈ Finset.Icc (M + 1) (M + N), χ ((n + s : ℕ) : ZMod q) =
      ∑ n ∈ Finset.Icc (M + s + 1) (M + N + s), χ (n : ZMod q) := by
    refine Finset.sum_nbij (fun n => n + s) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega
    · intro a _ b _ h; dsimp at h; omega
    · intro y hy; rw [Finset.mem_coe, Finset.mem_Icc] at hy
      exact ⟨y - s, by rw [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp; omega⟩
  rw [hshift]
  have hU1 : Finset.Icc (M + 1) (M + N + s) =
      Finset.Icc (M + 1) (M + N) ∪ Finset.Icc (M + N + 1) (M + N + s) := by
    ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hD1 : Disjoint (Finset.Icc (M + 1) (M + N)) (Finset.Icc (M + N + 1) (M + N + s)) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hU2 : Finset.Icc (M + 1) (M + N + s) =
      Finset.Icc (M + 1) (M + s) ∪ Finset.Icc (M + s + 1) (M + N + s) := by
    ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hD2 : Disjoint (Finset.Icc (M + 1) (M + s)) (Finset.Icc (M + s + 1) (M + N + s)) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have heq : ∑ n ∈ Finset.Icc (M + 1) (M + N), χ (n : ZMod q) +
        ∑ n ∈ Finset.Icc (M + N + 1) (M + N + s), χ (n : ZMod q) =
      ∑ n ∈ Finset.Icc (M + 1) (M + s), χ (n : ZMod q) +
        ∑ n ∈ Finset.Icc (M + s + 1) (M + N + s), χ (n : ZMod q) := by
    rw [← Finset.sum_union hD1, ← hU1, hU2, Finset.sum_union hD2]
  linear_combination heq

end BasicCharSumLemmas

section PrimeDensityInDyadicInterval

lemma exists_dyadic_primes_lower_bound :
    ∃ A₀ : ℕ, 1000 ≤ A₀ ∧ ∀ A : ℕ, A₀ ≤ A →
      (A : ℝ) / (10 * Real.log (A : ℝ)) ≤
        (((Finset.Icc (A / 2 + 1) A).filter Nat.Prime).card : ℝ) := by
  have hequiv := Nat.isEquivalent_primeCounting
  have htend : Filter.Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x))
      Filter.atTop (nhds 1) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one] at hequiv
    · exact hequiv
    · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_ne_zero (by linarith) (Real.log_pos hx).ne'
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      (9 : ℝ) / 10 < (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) ∧
      (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) < (11 : ℝ) / 10 := by
    have hmem : Set.Ioo ((9 : ℝ) / 10) ((11 : ℝ) / 10) ∈ nhds (1 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    exact htend.eventually hmem
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀, hX₀⟩ := hev
  let A₀ := max 1000 (3 * ⌈max X₀ 10⌉₊ + 10)
  refine ⟨A₀, le_max_left _ _, fun A hA => ?_⟩
  have hA1000 : 1000 ≤ A := (le_max_left _ _).trans hA
  have hA_ge_X : X₀ ≤ (A : ℝ) := by
    have h1 : 3 * ⌈max X₀ 10⌉₊ + 10 ≤ A := (le_max_right _ _).trans hA
    have h2 : max X₀ 10 ≤ (⌈max X₀ 10⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈max X₀ 10⌉₊ : ℝ) ≤ (A : ℝ) := by exact_mod_cast (by omega : ⌈max X₀ 10⌉₊ ≤ A)
    linarith [le_max_left X₀ 10]
  have hAhalf_ge_X : X₀ ≤ ((A / 2 : ℕ) : ℝ) := by
    have h1 : 3 * ⌈max X₀ 10⌉₊ + 10 ≤ A := (le_max_right _ _).trans hA
    have h2 : max X₀ 10 ≤ (⌈max X₀ 10⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈max X₀ 10⌉₊ : ℝ) ≤ ((A / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : ⌈max X₀ 10⌉₊ ≤ A / 2)
    linarith [le_max_left X₀ 10]
  have hA_gt1 : (1 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 1 < A)
  have hAhalf_gt1 : (1 : ℝ) < ((A / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < A / 2)
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos hA_gt1
  have hlogAhalf_pos : 0 < Real.log ((A / 2 : ℕ) : ℝ) := Real.log_pos hAhalf_gt1
  have hboundA := hX₀ (A : ℝ) hA_ge_X
  have hboundHalf := hX₀ ((A / 2 : ℕ) : ℝ) hAhalf_ge_X
  rw [Nat.floor_natCast] at hboundA hboundHalf
  have hpiA : (9 : ℝ) / 10 * ((A : ℝ) / Real.log (A : ℝ)) ≤ (Nat.primeCounting A : ℝ) := by
    have hpos : 0 < (A : ℝ) / Real.log (A : ℝ) := div_pos (by linarith) hlogA_pos
    exact (lt_div_iff₀ hpos).mp hboundA.1 |>.le
  have hpiHalf : (Nat.primeCounting (A / 2) : ℝ) ≤
      (11 : ℝ) / 10 * (((A / 2 : ℕ) : ℝ) / Real.log ((A / 2 : ℕ) : ℝ)) := by
    have hpos : 0 < ((A / 2 : ℕ) : ℝ) / Real.log ((A / 2 : ℕ) : ℝ) :=
      div_pos (by linarith) hlogAhalf_pos
    exact (div_lt_iff₀ hpos).mp hboundHalf.2 |>.le
  have hcard_eq : (((Finset.Icc (A / 2 + 1) A).filter Nat.Prime).card : ℝ) =
      (Nat.primeCounting A : ℝ) - (Nat.primeCounting (A / 2) : ℝ) := by
    have hU : (Finset.range (A + 1)).filter Nat.Prime =
        (Finset.range (A / 2 + 1)).filter Nat.Prime ∪ (Finset.Icc (A / 2 + 1) A).filter Nat.Prime := by
      ext p
      by_cases hp : Nat.Prime p
      · simp [hp]; omega
      · simp [hp]
    have hD : Disjoint ((Finset.range (A / 2 + 1)).filter Nat.Prime)
        ((Finset.Icc (A / 2 + 1) A).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
    have hsum_card : ((Finset.range (A + 1)).filter Nat.Prime).card =
        ((Finset.range (A / 2 + 1)).filter Nat.Prime).card +
          ((Finset.Icc (A / 2 + 1) A).filter Nat.Prime).card := by
      rw [hU, Finset.card_union_of_disjoint hD]
    have hpc : ∀ m : ℕ, ((Finset.range (m + 1)).filter Nat.Prime).card = Nat.primeCounting m := by
      intro m
      rw [Nat.primeCounting_eq_primeCounting'_succ, ← Nat.primesBelow_card_eq_primeCounting']
      rfl
    rw [hpc A, hpc (A / 2)] at hsum_card
    have hcast : (Nat.primeCounting A : ℝ) =
        (Nat.primeCounting (A / 2) : ℝ) + (((Finset.Icc (A / 2 + 1) A).filter Nat.Prime).card : ℝ) := by
      exact_mod_cast hsum_card
    linarith
  have hlog_lb : (7 : ℝ) / 10 * Real.log (A : ℝ) ≤ Real.log ((A / 2 : ℕ) : ℝ) := by
    have h3_le : (A : ℝ) / 3 ≤ ((A / 2 : ℕ) : ℝ) := by
      have : A ≤ 3 * (A / 2) := by omega
      have hR : (A : ℝ) ≤ 3 * ((A / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hlog3_le : Real.log 3 ≤ (3 : ℝ) / 10 * Real.log (A : ℝ) := by
      have hpow : (3 : ℝ) ^ (10 : ℕ) ≤ (A : ℝ) ^ (3 : ℕ) := by
        have h1 : (3 : ℕ) ^ 10 ≤ A ^ 3 := by
          calc (3 : ℕ) ^ 10 = 59049 := by norm_num
            _ ≤ 1000 ^ 3 := by norm_num
            _ ≤ A ^ 3 := Nat.pow_le_pow_left hA1000 3
        exact_mod_cast h1
      have hlog_pow := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow] at hlog_pow
      push_cast at hlog_pow
      linarith
    have hlog_div : Real.log ((A : ℝ) / 3) ≤ Real.log ((A / 2 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) h3_le
    rw [Real.log_div (by positivity) (by positivity)] at hlog_div
    linarith
  have hAhalf_le : ((A / 2 : ℕ) : ℝ) ≤ (A : ℝ) / 2 := by
    have : 2 * (A / 2) ≤ A := Nat.mul_div_le A 2
    have hR : 2 * ((A / 2 : ℕ) : ℝ) ≤ (A : ℝ) := by exact_mod_cast this
    linarith
  have hhalf_ub : (Nat.primeCounting (A / 2) : ℝ) ≤ (11 : ℝ) / 14 * ((A : ℝ) / Real.log (A : ℝ)) := by
    have h1 : ((A / 2 : ℕ) : ℝ) / Real.log ((A / 2 : ℕ) : ℝ) ≤
        ((A : ℝ) / 2) / ((7 : ℝ) / 10 * Real.log (A : ℝ)) := by
      exact div_le_div₀ (by positivity) hAhalf_le (by positivity) hlog_lb
    calc
      (Nat.primeCounting (A / 2) : ℝ)
        ≤ (11 : ℝ) / 10 * (((A / 2 : ℕ) : ℝ) / Real.log ((A / 2 : ℕ) : ℝ)) := hpiHalf
      _ ≤ (11 : ℝ) / 10 * (((A : ℝ) / 2) / ((7 : ℝ) / 10 * Real.log (A : ℝ))) := by gcongr
      _ = (11 : ℝ) / 14 * ((A : ℝ) / Real.log (A : ℝ)) := by ring
  rw [hcard_eq]
  have hdiff : (1 : ℝ) / 10 * ((A : ℝ) / Real.log (A : ℝ)) ≤
      (9 : ℝ) / 10 * ((A : ℝ) / Real.log (A : ℝ)) -
        (11 : ℝ) / 14 * ((A : ℝ) / Real.log (A : ℝ)) := by
    have hpos : 0 ≤ (A : ℝ) / Real.log (A : ℝ) := div_nonneg (by positivity) hlogA_pos.le
    nlinarith
  calc
    (A : ℝ) / (10 * Real.log (A : ℝ)) = (1 : ℝ) / 10 * ((A : ℝ) / Real.log (A : ℝ)) := by ring
    _ ≤ (9 : ℝ) / 10 * ((A : ℝ) / Real.log (A : ℝ)) -
          (11 : ℝ) / 14 * ((A : ℝ) / Real.log (A : ℝ)) := hdiff
    _ ≤ (Nat.primeCounting A : ℝ) - (Nat.primeCounting (A / 2) : ℝ) := by linarith

end PrimeDensityInDyadicInterval

section MultiplicityMoments

lemma burgess_off_diag_fiber_le {q M N A p₁ p₂ : ℕ} [NeZero q] (hq : Nat.Prime q)
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hne : p₁ ≠ p₂)
    (hp₁_lo : A / 2 + 1 ≤ p₁) (hp₁_hi : p₁ ≤ A) (hp₂_hi : p₂ ≤ A)
    (h2AN : 2 * A * N < q) (h2A_le_N : 2 * A ≤ N) :
    let F := (Finset.Icc (M + 1) (M + N) ×ˢ Finset.Icc (M + 1) (M + N)).filter fun nn =>
      (nn.1 : ZMod q) * (p₁ : ZMod q)⁻¹ = (nn.2 : ZMod q) * (p₂ : ZMod q)⁻¹
    A * F.card ≤ 3 * N := by
  intro F
  have hA_lt_q : A < q := by
    have h1 : 1 ≤ N := by omega
    nlinarith
  have hp1_nz : (p₁ : ZMod q) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff p₁ q).mp h0
    have := Nat.le_of_dvd hp₁.pos hdvd
    omega
  have hp2_nz : (p₂ : ZMod q) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff p₂ q).mp h0
    have := Nat.le_of_dvd hp₂.pos hdvd
    omega
  have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  by_cases hemp : F.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hemp
    have ha₀_mem := Finset.mem_filter.mp ha₀
    have ha₀_1 := Finset.mem_Icc.mp (Finset.mem_product.mp ha₀_mem.1).1
    have ha₀_2 := Finset.mem_Icc.mp (Finset.mem_product.mp ha₀_mem.1).2
    have hcross : ∀ c ∈ F, (p₂ : ZMod q) * (c.1 : ZMod q) = (p₁ : ZMod q) * (c.2 : ZMod q) := by
      intro c hc
      have h1 := (Finset.mem_filter.mp hc).2
      have : Fact q.Prime := ⟨hq⟩
      have hmul := congrArg (fun z => z * ((p₁ : ZMod q) * (p₂ : ZMod q))) h1
      calc
        (p₂ : ZMod q) * (c.1 : ZMod q)
          = (c.1 : ZMod q) * (p₁ : ZMod q)⁻¹ * ((p₁ : ZMod q) * (p₂ : ZMod q)) := by
              rw [← mul_assoc, mul_assoc (c.1 : ZMod q), inv_mul_cancel₀ hp1_nz, mul_one, mul_comm]
        _ = (c.2 : ZMod q) * (p₂ : ZMod q)⁻¹ * ((p₁ : ZMod q) * (p₂ : ZMod q)) := hmul
        _ = (p₁ : ZMod q) * (c.2 : ZMod q) := by
              have : (c.2 : ZMod q) * (p₂ : ZMod q)⁻¹ * ((p₁ : ZMod q) * (p₂ : ZMod q)) =
                  (p₁ : ZMod q) * (c.2 : ZMod q) * ((p₂ : ZMod q)⁻¹ * (p₂ : ZMod q)) := by ring
              rw [this, inv_mul_cancel₀ hp2_nz, mul_one]
    have hrel : ∀ a ∈ F,
        (p₂ : ℤ) * ((a.1 : ℤ) - (a₀.1 : ℤ)) = (p₁ : ℤ) * ((a.2 : ℤ) - (a₀.2 : ℤ)) := by
      intro a ha
      have ha_mem := Finset.mem_filter.mp ha
      have ha_1 := Finset.mem_Icc.mp (Finset.mem_product.mp ha_mem.1).1
      have ha_2 := Finset.mem_Icc.mp (Finset.mem_product.mp ha_mem.1).2
      have hmod0 : (((p₂ : ℤ) * ((a.1 : ℤ) - (a₀.1 : ℤ)) -
          (p₁ : ℤ) * ((a.2 : ℤ) - (a₀.2 : ℤ)) : ℤ) : ZMod q) = 0 := by
        push_cast
        have hc1 := hcross a ha
        have hc0 := hcross a₀ ha₀
        linear_combination hc1 - hc0
      have hdvd : (q : ℤ) ∣ (p₂ : ℤ) * ((a.1 : ℤ) - (a₀.1 : ℤ)) -
          (p₁ : ℤ) * ((a.2 : ℤ) - (a₀.2 : ℤ)) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod0
      have hsmall : |(p₂ : ℤ) * ((a.1 : ℤ) - (a₀.1 : ℤ)) -
          (p₁ : ℤ) * ((a.2 : ℤ) - (a₀.2 : ℤ))| < (q : ℤ) := by
        have hd1 : |(a.1 : ℤ) - (a₀.1 : ℤ)| ≤ (N : ℤ) := by rw [abs_le]; constructor <;> omega
        have hd2 : |(a.2 : ℤ) - (a₀.2 : ℤ)| ≤ (N : ℤ) := by rw [abs_le]; constructor <;> omega
        have hp1A : (p₁ : ℤ) ≤ (A : ℤ) := by exact_mod_cast hp₁_hi
        have hp2A : (p₂ : ℤ) ≤ (A : ℤ) := by exact_mod_cast hp₂_hi
        have h2AN_Z : 2 * (A : ℤ) * (N : ℤ) < (q : ℤ) := by exact_mod_cast h2AN
        calc
          |(p₂ : ℤ) * ((a.1 : ℤ) - (a₀.1 : ℤ)) - (p₁ : ℤ) * ((a.2 : ℤ) - (a₀.2 : ℤ))|
            ≤ |(p₂ : ℤ) * ((a.1 : ℤ) - (a₀.1 : ℤ))| + |(p₁ : ℤ) * ((a.2 : ℤ) - (a₀.2 : ℤ))| :=
              abs_sub _ _
          _ = (p₂ : ℤ) * |(a.1 : ℤ) - (a₀.1 : ℤ)| + (p₁ : ℤ) * |(a.2 : ℤ) - (a₀.2 : ℤ)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg p₂ : (0 : ℤ) ≤ (p₂ : ℤ)),
                abs_of_nonneg (Nat.cast_nonneg p₁ : (0 : ℤ) ≤ (p₁ : ℤ))]
          _ ≤ (A : ℤ) * (N : ℤ) + (A : ℤ) * (N : ℤ) := by gcongr
          _ < (q : ℤ) := by linarith
      rcases hdvd with ⟨k, hk⟩
      have hk0 : k = 0 := by
        by_contra hkne
        have h1 : 1 ≤ |k| := Int.one_le_abs hkne
        have h2 : (q : ℤ) ≤ |(p₂ : ℤ) * ((a.1 : ℤ) - (a₀.1 : ℤ)) -
            (p₁ : ℤ) * ((a.2 : ℤ) - (a₀.2 : ℤ))| := by
          rw [hk, abs_mul, abs_of_pos (by exact_mod_cast hq.pos)]
          nlinarith
        omega
      rw [hk0, mul_zero] at hk
      linarith
    have hcard_le : F.card ≤ N / p₁ + 1 := by
      let f_idx : ℕ × ℕ → ℕ := fun a => (a.1 - (M + 1)) / p₁
      have hmaps : Set.MapsTo f_idx F (Finset.range (N / p₁ + 1)) := by
        intro a ha
        rw [Finset.mem_coe, Finset.mem_range]
        have ha_1 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1
        have hdiv : (a.1 - (M + 1)) / p₁ ≤ N / p₁ := Nat.div_le_div_right (by omega)
        dsimp [f_idx]; omega
      have hinj : Set.InjOn f_idx F := by
        intro a ha b hb hab
        have ha_1 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1
        have hb_1 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).1
        have hsub : (p₂ : ℤ) * ((a.1 : ℤ) - (b.1 : ℤ)) =
            (p₁ : ℤ) * ((a.2 : ℤ) - (b.2 : ℤ)) := by linarith [hrel a ha, hrel b hb]
        have hdvd1 : (p₁ : ℤ) ∣ (p₂ : ℤ) * ((a.1 : ℤ) - (b.1 : ℤ)) := ⟨(a.2 : ℤ) - (b.2 : ℤ), hsub⟩
        have hdvd_ab : (p₁ : ℤ) ∣ (a.1 : ℤ) - (b.1 : ℤ) :=
          (Nat.isCoprime_iff_coprime.mpr hcop).dvd_of_dvd_mul_left hdvd1
        have hmod_eq : (a.1 - (M + 1)) % p₁ = (b.1 - (M + 1)) % p₁ := by
          have ha1 : M + 1 ≤ a.1 := ha_1.1
          have hb1 : M + 1 ≤ b.1 := hb_1.1
          have hdiff : ((a.1 - (M + 1) : ℕ) : ℤ) - ((b.1 - (M + 1) : ℕ) : ℤ) =
              (a.1 : ℤ) - (b.1 : ℤ) := by omega
          rw [← hdiff] at hdvd_ab
          have hZ : ((a.1 - (M + 1) : ℕ) : ZMod p₁) = ((b.1 - (M + 1) : ℕ) : ZMod p₁) := by
            apply sub_eq_zero.mp
            have hcast : (((a.1 - (M + 1) : ℕ) : ZMod p₁) - ((b.1 - (M + 1) : ℕ) : ZMod p₁)) =
                ((((a.1 - (M + 1) : ℕ) : ℤ) - ((b.1 - (M + 1) : ℕ) : ℤ) : ℤ) : ZMod p₁) := by
              push_cast; rfl
            rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
            exact hdvd_ab
          exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hZ
        have hn1_eq : a.1 = b.1 := by
          have ha1 : M + 1 ≤ a.1 := ha_1.1
          have hb1 : M + 1 ≤ b.1 := hb_1.1
          have h1 := Nat.div_add_mod (a.1 - (M + 1)) p₁
          have h2 := Nat.div_add_mod (b.1 - (M + 1)) p₁
          dsimp [f_idx] at hab
          rw [hab, hmod_eq] at h1
          omega
        have hn2_eq : a.2 = b.2 := by
          rw [hn1_eq, sub_self, mul_zero] at hsub
          have hp1_ne : (p₁ : ℤ) ≠ 0 := by exact_mod_cast hp₁.ne_zero
          have : (a.2 : ℤ) - (b.2 : ℤ) = 0 := (mul_eq_zero.mp hsub.symm).resolve_left hp1_ne
          omega
        exact Prod.ext hn1_eq hn2_eq
      have hle := Finset.card_le_card_of_injOn f_idx hmaps hinj
      rwa [Finset.card_range] at hle
    have hA_le_2p : A ≤ 2 * p₁ := by omega
    calc
      A * F.card ≤ (2 * p₁) * (N / p₁ + 1) := Nat.mul_le_mul hA_le_2p hcard_le
      _ = 2 * (p₁ * (N / p₁)) + 2 * p₁ := by ring
      _ ≤ 2 * N + 2 * A := by have := Nat.mul_div_le N p₁; omega
      _ ≤ 3 * N := by omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, mul_zero]
    exact Nat.zero_le _

lemma burgess_nu_first_and_second_moment {q M N A : ℕ} [NeZero q] (hq : Nat.Prime q)
    (hA_pos : 0 < A) (hNq : N < q) (h2AN : 2 * A * N < q) (h2A_le_N : 2 * A ≤ N) :
    let P_set := (Finset.Icc (A / 2 + 1) A).filter Nat.Prime
    let S := P_set ×ˢ Finset.Icc (M + 1) (M + N)
    let ν : ZMod q → ℕ := fun x => (S.filter fun pn => (pn.2 : ZMod q) * (pn.1 : ZMod q)⁻¹ = x).card
    (∑ x : ZMod q, ν x = P_set.card * N) ∧
    (∑ x : ZMod q, (ν x) ^ 2 ≤ 4 * P_set.card * N) := by
  intro P_set S ν
  have hS_card : S.card = P_set.card * N := by
    dsimp [S]
    rw [Finset.card_product]
    congr 1
    simp [Nat.card_Icc]
  have hsum1 : ∑ x : ZMod q, ν x = P_set.card * N := by
    rw [← hS_card]
    dsimp [ν]
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun pn : ℕ × ℕ => (pn.2 : ZMod q) * (pn.1 : ZMod q)⁻¹)
      (t := (Finset.univ : Finset (ZMod q))) (fun _ _ => Finset.mem_univ _)]
  have hA_lt_q : A < q := by
    have hN1 : 1 ≤ N := by omega
    nlinarith
  have hp_ne0 : ∀ p ∈ P_set, (p : ZMod q) ≠ 0 := by
    intro p hp
    have hp_mem := Finset.mem_filter.mp hp
    have hp_le : p ≤ A := (Finset.mem_Icc.mp hp_mem.1).2
    have hp_pos : 0 < p := hp_mem.2.pos
    intro h0
    have hdvd : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp h0
    have : q ≤ p := Nat.le_of_dvd hp_pos hdvd
    omega
  have hsum2_eq : ∑ x : ZMod q, (ν x) ^ 2 =
      ((S ×ˢ S).filter fun a =>
        (a.1.2 : ZMod q) * (a.1.1 : ZMod q)⁻¹ = (a.2.2 : ZMod q) * (a.2.1 : ZMod q)⁻¹).card := by
    have hsq : ∀ x : ZMod q, (ν x) ^ 2 =
        ((S.filter fun pn => (pn.2 : ZMod q) * (pn.1 : ZMod q)⁻¹ = x) ×ˢ
          (S.filter fun pn => (pn.2 : ZMod q) * (pn.1 : ZMod q)⁻¹ = x)).card := by
      intro x; rw [Finset.card_product, sq]
    simp_rw [hsq]
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨a, b⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨haS, hax⟩, ⟨hbS, hbx⟩⟩
        exact ⟨⟨haS, hbS⟩, hax.trans hbx.symm⟩
      · rintro ⟨⟨haS, hbS⟩, hab⟩
        exact ⟨(a.2 : ZMod q) * (a.1 : ZMod q)⁻¹, ⟨haS, rfl⟩, ⟨hbS, hab.symm⟩⟩
    · intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
      exact hxy (h1.1.2.symm.trans h2.1.2)
  let Pairs := (S ×ˢ S).filter fun a =>
    (a.1.2 : ZMod q) * (a.1.1 : ZMod q)⁻¹ = (a.2.2 : ZMod q) * (a.2.1 : ZMod q)⁻¹
  let Diag := Pairs.filter fun a => a.1.1 = a.2.1
  let Off := Pairs.filter fun a => a.1.1 ≠ a.2.1
  have hsplit : Pairs.card = Diag.card + Off.card := by
    have hU : Pairs = Diag ∪ Off := by
      ext a; simp only [Diag, Off, Finset.mem_union, Finset.mem_filter]; tauto
    have hD : Disjoint Diag Off := by
      rw [Finset.disjoint_left]; intro a h1 h2
      simp only [Diag, Off, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
    rw [hU, Finset.card_union_of_disjoint hD]
  have hDiag_le : Diag.card ≤ P_set.card * N := by
    rw [← hS_card]
    refine Finset.card_le_card_of_injOn (fun a => a.1) (fun a ha => ?_) (fun a ha b hb hab => ?_)
    · exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).1
    · have hsame : ∀ c ∈ Diag, c.2 = c.1 := by
        intro c hc
        have hcP := Finset.mem_filter.mp (Finset.mem_filter.mp hc).1
        have hc1 : c.1.1 = c.2.1 := (Finset.mem_filter.mp hc).2
        have hp1 : c.1.1 ∈ P_set := (Finset.mem_product.mp (Finset.mem_product.mp hcP.1).1).1
        have hn1 : c.1.2 ∈ Finset.Icc (M + 1) (M + N) :=
          (Finset.mem_product.mp (Finset.mem_product.mp hcP.1).1).2
        have hn2 : c.2.2 ∈ Finset.Icc (M + 1) (M + N) :=
          (Finset.mem_product.mp (Finset.mem_product.mp hcP.1).2).2
        have hne : (c.1.1 : ZMod q) ≠ 0 := hp_ne0 _ hp1
        have : Fact q.Prime := ⟨hq⟩
        have hinv_ne : (c.1.1 : ZMod q)⁻¹ ≠ 0 := inv_ne_zero hne
        have heq_mod : (c.1.2 : ZMod q) = (c.2.2 : ZMod q) := by
          have h2 : (c.1.2 : ZMod q) * (c.1.1 : ZMod q)⁻¹ = (c.2.2 : ZMod q) * (c.1.1 : ZMod q)⁻¹ := by
            simpa [hc1] using hcP.2
          exact mul_right_cancel₀ hinv_ne h2
        have hdiv : (q : ℤ) ∣ (c.1.2 : ℤ) - (c.2.2 : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; exact sub_eq_zero.mpr heq_mod
        rcases hdiv with ⟨k, hk⟩
        rw [Finset.mem_Icc] at hn1 hn2
        have hlt : |(c.1.2 : ℤ) - (c.2.2 : ℤ)| < (q : ℤ) := by
          rw [abs_lt]; constructor <;> omega
        have hk0 : k = 0 := by
          by_contra hkne
          have h1 : 1 ≤ |k| := Int.one_le_abs hkne
          have h2 : (q : ℤ) ≤ |(c.1.2 : ℤ) - (c.2.2 : ℤ)| := by
            rw [hk, abs_mul, abs_of_pos (by exact_mod_cast hq.pos)]
            nlinarith
          omega
        rw [hk0, mul_zero] at hk
        have hn_eq : c.1.2 = c.2.2 := by omega
        exact Prod.ext hc1.symm hn_eq.symm
      exact Prod.ext hab ((hsame a ha).trans (hab.trans (hsame b hb).symm))
  have hOff_le : Off.card ≤ 3 * P_set.card * N := by
    let P_off := (P_set ×ˢ P_set).filter fun pp => pp.1 ≠ pp.2
    let fiber : ℕ × ℕ → Finset ((ℕ × ℕ) × (ℕ × ℕ)) := fun pp =>
      Off.filter fun a => a.1.1 = pp.1 ∧ a.2.1 = pp.2
    have hOff_sum : Off.card = ∑ pp ∈ P_off, (fiber pp).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext a
        simp only [Finset.mem_biUnion, P_off, fiber, Finset.mem_filter, Finset.mem_product, Off,
          Pairs, S]
        constructor
        · intro ha
          exact ⟨(a.1.1, a.2.1), ⟨⟨ha.1.1.1.1, ha.1.1.2.1⟩, ha.2⟩, ha, rfl, rfl⟩
        · rintro ⟨pp, _, ha, _, _⟩
          exact ha
      · intro x _ y _ hxy
        rw [Function.onFun, Finset.disjoint_left]
        intro a h1 h2
        simp only [fiber, Finset.mem_filter] at h1 h2
        exact hxy (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2))
    have hfiber_bound : ∀ pp ∈ P_off, A * (fiber pp).card ≤ 3 * N := by
      intro pp hpp
      have hpp_mem := Finset.mem_filter.mp hpp
      have hp1_mem := Finset.mem_filter.mp (Finset.mem_product.mp hpp_mem.1).1
      have hp2_mem := Finset.mem_filter.mp (Finset.mem_product.mp hpp_mem.1).2
      have hp1_bounds := Finset.mem_Icc.mp hp1_mem.1
      have hp2_bounds := Finset.mem_Icc.mp hp2_mem.1
      let F := (Finset.Icc (M + 1) (M + N) ×ˢ Finset.Icc (M + 1) (M + N)).filter fun nn =>
        (nn.1 : ZMod q) * (pp.1 : ZMod q)⁻¹ = (nn.2 : ZMod q) * (pp.2 : ZMod q)⁻¹
      have hcard_le : (fiber pp).card ≤ F.card := by
        refine Finset.card_le_card_of_injOn (fun a => (a.1.2, a.2.2)) (fun a ha => ?_) (fun a ha b hb hab => ?_)
        · have ha_f := Finset.mem_filter.mp ha
          have ha_P := Finset.mem_filter.mp (Finset.mem_filter.mp ha_f.1).1
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
          refine ⟨⟨(Finset.mem_product.mp (Finset.mem_product.mp ha_P.1).1).2,
            (Finset.mem_product.mp (Finset.mem_product.mp ha_P.1).2).2⟩, ?_⟩
          simpa [ha_f.2.1, ha_f.2.2] using ha_P.2
        · have ha_f := Finset.mem_filter.mp ha
          have hb_f := Finset.mem_filter.mp hb
          dsimp at hab
          exact Prod.ext
            (Prod.ext (ha_f.2.1.trans hb_f.2.1.symm) (Prod.mk.inj hab).1)
            (Prod.ext (ha_f.2.2.trans hb_f.2.2.symm) (Prod.mk.inj hab).2)
      exact (Nat.mul_le_mul_left A hcard_le).trans
        (burgess_off_diag_fiber_le hq hp1_mem.2 hp2_mem.2 hpp_mem.2 hp1_bounds.1 hp1_bounds.2
          hp2_bounds.2 h2AN h2A_le_N)
    have hP_le_A : P_set.card ≤ A := by
      have h1 : P_set.card ≤ (Finset.Icc (A / 2 + 1) A).card := Finset.card_filter_le _ _
      simp [Nat.card_Icc] at h1
      omega
    have hPoff_le : P_off.card ≤ P_set.card * A := by
      have h1 : P_off.card ≤ (P_set ×ˢ P_set).card := Finset.card_filter_le _ _
      rw [Finset.card_product] at h1
      exact h1.trans (Nat.mul_le_mul_left P_set.card hP_le_A)
    have hmulA : A * Off.card ≤ A * (3 * P_set.card * N) := by
      rw [hOff_sum, Finset.mul_sum]
      calc
        ∑ pp ∈ P_off, A * (fiber pp).card
          ≤ ∑ _pp ∈ P_off, (3 * N) := Finset.sum_le_sum fun pp hpp => hfiber_bound pp hpp
        _ = P_off.card * (3 * N) := by simp
        _ ≤ (P_set.card * A) * (3 * N) := Nat.mul_le_mul_right (3 * N) hPoff_le
        _ = A * (3 * P_set.card * N) := by ring
    exact Nat.le_of_mul_le_mul_left hmulA hA_pos
  refine ⟨hsum1, ?_⟩
  rw [hsum2_eq]
  change Pairs.card ≤ 4 * P_set.card * N
  linarith [hsplit, hDiag_le, hOff_le]

end MultiplicityMoments

section MomentBoundViaWeil

lemma star_dirichlet_eq_pow {q : ℕ} [NeZero q] (hq : Nat.Prime q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (z : ZMod q) :
    star (χ z) = χ (z ^ (orderOf χ - 1)) := by
  have hd_pos : 0 < orderOf χ := orderOf_pos_iff.mpr (isOfFinOrder_of_finite χ)
  have hd_ge2 : 2 ≤ orderOf χ := by
    by_contra hlt
    have h1 : orderOf χ = 1 := by omega
    exact hχ (orderOf_eq_one_iff.mp h1)
  have hd1_pos : 1 ≤ orderOf χ - 1 := by omega
  have : Fact q.Prime := ⟨hq⟩
  by_cases hz : z = 0
  · subst hz
    rw [zero_pow (by omega), MulChar.map_zero, star_zero]
  · have hunit : IsUnit z := isUnit_iff_ne_zero.mpr hz
    have hnorm : ‖χ z‖ = 1 := dirichlet_norm_eq_one_of_isUnit χ hunit
    have hpow : (χ z) ^ (orderOf χ) = 1 := by
      have h1 : (χ ^ orderOf χ) z = 1 := by
        rw [pow_orderOf_eq_one, MulChar.one_apply hunit]
      rw [← h1]
      rcases hunit with ⟨u, rfl⟩
      exact (mulChar_pow_apply_unit χ (orderOf χ) u).symm
    have hstar_mul : star (χ z) * χ z = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hnorm]
      simp
    have hpow_mul : (χ z) ^ (orderOf χ - 1) * χ z = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ orderOf χ), hpow]
    have hne : χ z ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hstar_mul; exact zero_ne_one hstar_mul
    have hstar_eq : star (χ z) = (χ z) ^ (orderOf χ - 1) :=
      mul_right_cancel₀ hne (hstar_mul.trans hpow_mul.symm)
    rw [hstar_eq, mulChar_map_pow_of_pos χ hd1_pos z]

lemma card_bad_tuples_le (r B : ℕ) (hr : 1 ≤ r) :
    let I := Finset.Icc 1 B
    let Bad := (Fintype.piFinset fun _ : Fin (2 * r) => I).filter fun w =>
      ∀ i : Fin (2 * r), ∃ j : Fin (2 * r), j ≠ i ∧ w j = w i
    Bad.card ≤ r ^ (2 * r) * B ^ r := by
  intro I Bad
  by_cases hB : B = 0
  · subst hB
    have hI : I = ∅ := by simp [I]
    have hBad : Bad = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      have h0 := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hw).1) ⟨0, by omega⟩
      rw [hI] at h0
      exact Finset.notMem_empty _ h0
    rw [hBad, Finset.card_empty]
    exact Nat.zero_le _
  have hI_card : I.card = B := by simp [I, Nat.card_Icc]
  let Dom := (Fintype.piFinset fun _ : Fin r => I) ×ˢ
    (Finset.univ : Finset (Fin (2 * r) → Fin r))
  let compFn : ((Fin r → ℕ) × (Fin (2 * r) → Fin r)) → (Fin (2 * r) → ℕ) :=
    fun p => p.1 ∘ p.2
  have hsub : Bad ⊆ Dom.image compFn := by
    intro w hw
    have hw_mem := Finset.mem_filter.mp hw
    have hw_pi := Fintype.mem_piFinset.mp hw_mem.1
    have hw_pair := hw_mem.2
    let Img : Finset ℕ := Finset.univ.image w
    have hImg_ne : Img.Nonempty := ⟨w ⟨0, by omega⟩, Finset.mem_image_of_mem w (Finset.mem_univ _)⟩
    have hImg_card : Img.card ≤ r := by
      have hfib : ∀ y ∈ Img, 2 ≤ (Finset.univ.filter fun i : Fin (2 * r) => w i = y).card := by
        intro y hy
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨j, hji, hwij⟩ := hw_pair i
        have hpair_sub : ({i, j} : Finset (Fin (2 * r))) ⊆
            Finset.univ.filter fun k : Fin (2 * r) => w k = w i := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hk with rfl | rfl
          · rfl
          · exact hwij
        have h2 : ({i, j} : Finset (Fin (2 * r))).card = 2 := Finset.card_pair hji.symm
        exact h2.symm.le.trans (Finset.card_le_card hpair_sub)
      have hsum_le : 2 * Img.card ≤ 2 * r := by
        calc
          2 * Img.card = ∑ _y ∈ Img, 2 := by simp [mul_comm]
          _ ≤ ∑ y ∈ Img, (Finset.univ.filter fun i : Fin (2 * r) => w i = y).card :=
              Finset.sum_le_sum hfib
          _ = (Finset.univ : Finset (Fin (2 * r))).card := by
              rw [← Finset.card_eq_sum_card_fiberwise (f := w) (t := Img)
                (fun i _ => Finset.mem_image_of_mem w (Finset.mem_univ i))]
          _ = 2 * r := by simp
      omega
    let eImg := Img.equivFin
    let w0 := w ⟨0, by omega⟩
    let vals : Fin r → ℕ := fun k =>
      if hk : (k : ℕ) < Img.card then (eImg.symm ⟨k, hk⟩).1 else w0
    have hvals_mem : vals ∈ Fintype.piFinset fun _ : Fin r => I := by
      rw [Fintype.mem_piFinset]
      intro k
      dsimp [vals]
      split_ifs with hk
      · have hmem : (eImg.symm ⟨k, hk⟩).1 ∈ Img := (eImg.symm ⟨k, hk⟩).2
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
        rw [← hi]; exact hw_pi i
      · exact hw_pi ⟨0, by omega⟩
    let idx : Fin (2 * r) → Fin r := fun i =>
      ⟨(eImg ⟨w i, Finset.mem_image_of_mem w (Finset.mem_univ i)⟩ : ℕ),
        (eImg ⟨w i, Finset.mem_image_of_mem w (Finset.mem_univ i)⟩).2.trans_le hImg_card⟩
    rw [Finset.mem_image]
    refine ⟨(vals, idx), Finset.mem_product.mpr ⟨hvals_mem, Finset.mem_univ _⟩, ?_⟩
    funext i
    dsimp [compFn, vals, idx]
    have hlt : (eImg ⟨w i, Finset.mem_image_of_mem w (Finset.mem_univ i)⟩ : ℕ) < Img.card :=
      (eImg ⟨w i, Finset.mem_image_of_mem w (Finset.mem_univ i)⟩).2
    simp only [hlt, ite_true, Equiv.symm_apply_apply]
  calc
    Bad.card ≤ (Dom.image compFn).card := Finset.card_le_card hsub
    _ ≤ Dom.card := Finset.card_image_le
    _ = (Fintype.piFinset fun _ : Fin r => I).card *
          (Finset.univ : Finset (Fin (2 * r) → Fin r)).card := Finset.card_product _ _
    _ = B ^ r * r ^ (2 * r) := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hI_card,
          Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    _ = r ^ (2 * r) * B ^ r := mul_comm _ _

lemma burgess_2r_moment_bound {q r B : ℕ} [NeZero q] (hq : Nat.Prime q)
    (hr : 1 ≤ r) (hBq : B < q) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ∑ x : ZMod q, ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖ ^ (2 * r) ≤
      (r ^ (2 * r) : ℝ) * (B : ℝ) ^ r * (q : ℝ) +
        (2 * r : ℝ) * (B : ℝ) ^ (2 * r) * Real.sqrt (q : ℝ) := by
  let I := Finset.Icc 1 B
  let S_B : ZMod q → ℂ := fun x => ∑ b ∈ I, χ (x + (b : ZMod q))
  let W := Fintype.piFinset fun _ : Fin (2 * r) => I
  have hnorm_eq : ∀ x : ZMod q, ((‖S_B x‖ ^ (2 * r) : ℝ) : ℂ) =
      ∑ w ∈ W, (∏ i : Fin r, χ (x + (w ⟨i.1, by omega⟩ : ZMod q))) *
        (∏ j : Fin r, star (χ (x + (w ⟨r + j.1, by omega⟩ : ZMod q)))) := by
    intro x
    have hsq : ((‖S_B x‖ ^ (2 * r) : ℝ) : ℂ) = (S_B x) ^ r * (star (S_B x)) ^ r := by
      rw [pow_mul, ← mul_pow, Complex.ofReal_pow]
      congr 1
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hsq]
    have hSr : (S_B x) ^ r = ∑ u ∈ Fintype.piFinset (fun _ : Fin r => I),
        ∏ i : Fin r, χ (x + (u i : ZMod q)) := by
      dsimp [S_B]
      have hcard_r : (Finset.univ : Finset (Fin r)).card = r := by simp
      conv_lhs => rw [← hcard_r, ← Finset.prod_const (s := (Finset.univ : Finset (Fin r)))]
      have hcoe : (∑ b ∈ I, χ (x + (b : ZMod q))) = ∑ b : I, χ (x + (b.1 : ZMod q)) :=
        (Finset.sum_coe_sort I (fun b => χ (x + (b : ZMod q)))).symm
      rw [hcoe, Fintype.prod_sum]
      refine Finset.sum_nbij (fun f => fun i => (f i).1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro f _; rw [Fintype.mem_piFinset]; intro i; exact (f i).2
      · intro f _ g _ hfg; funext i; exact Subtype.ext (congrFun hfg i)
      · intro u hu; rw [Finset.mem_coe, Fintype.mem_piFinset] at hu
        exact ⟨fun i => ⟨u i, hu i⟩, Finset.mem_univ _, rfl⟩
    have hSr_star : (star (S_B x)) ^ r = ∑ v ∈ Fintype.piFinset (fun _ : Fin r => I),
        ∏ j : Fin r, star (χ (x + (v j : ZMod q))) := by
      rw [← star_pow, hSr, star_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [star_prod]
    rw [hSr, hSr_star, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    let splitEquiv : (Fin (2 * r) → ℕ) ≃ (Fin r → ℕ) × (Fin r → ℕ) :=
      { toFun := fun w => (fun i => w ⟨i.1, by omega⟩, fun j => w ⟨r + j.1, by omega⟩)
        invFun := fun uv => fun k =>
          if hk : (k : ℕ) < r then uv.1 ⟨k.1, hk⟩ else uv.2 ⟨k.1 - r, by omega⟩
        left_inv := fun w => by
          funext k
          by_cases hk : (k : ℕ) < r
          · simp only [hk, dite_true]
          · simp only [hk, dite_false]
            congr 1; ext; dsimp; omega
        right_inv := fun ⟨u, v⟩ => by
          ext i
          · simp [i.2]
          · have hnot : ¬ r + (i : ℕ) < r := by omega
            simp only [hnot, dite_false]
            congr 1; ext; dsimp; omega }
    refine (Finset.sum_nbij splitEquiv ?_ ?_ ?_ ?_).symm
    · intro w hw
      rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
      have hw' := Fintype.mem_piFinset.mp hw
      exact ⟨fun i => hw' _, fun j => hw' _⟩
    · intro w₁ _ w₂ _ h; exact splitEquiv.injective h
    · intro uv huv
      rw [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at huv
      refine ⟨splitEquiv.symm uv, ?_, splitEquiv.apply_symm_apply uv⟩
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro k
      dsimp [splitEquiv]
      split_ifs
      · exact huv.1 _
      · exact huv.2 _
    · intro w _; rfl
  have hsum_cast : ((∑ x : ZMod q, ‖S_B x‖ ^ (2 * r) : ℝ) : ℂ) =
      ∑ w ∈ W, ∑ x : ZMod q, (∏ i : Fin r, χ (x + (w ⟨i.1, by omega⟩ : ZMod q))) *
        (∏ j : Fin r, star (χ (x + (w ⟨r + j.1, by omega⟩ : ZMod q)))) := by
    rw [Complex.ofReal_sum]
    simp_rw [hnorm_eq]
    rw [Finset.sum_comm]
  have hnonneg : 0 ≤ ∑ x : ZMod q, ‖S_B x‖ ^ (2 * r) :=
    Finset.sum_nonneg fun x _ => pow_nonneg (norm_nonneg _) _
  have hnorm_sum : ∑ x : ZMod q, ‖S_B x‖ ^ (2 * r) ≤
      ∑ w ∈ W, ‖∑ x : ZMod q, (∏ i : Fin r, χ (x + (w ⟨i.1, by omega⟩ : ZMod q))) *
        (∏ j : Fin r, star (χ (x + (w ⟨r + j.1, by omega⟩ : ZMod q))))‖ := by
    have h1 : ∑ x : ZMod q, ‖S_B x‖ ^ (2 * r) =
        ‖((∑ x : ZMod q, ‖S_B x‖ ^ (2 * r) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
    rw [h1, hsum_cast]
    exact norm_sum_le _ _
  let Bad := W.filter fun w => ∀ i : Fin (2 * r), ∃ j : Fin (2 * r), j ≠ i ∧ w j = w i
  let Good := W.filter fun w => ¬ ∀ i : Fin (2 * r), ∃ j : Fin (2 * r), j ≠ i ∧ w j = w i
  have hW_split : W = Bad ∪ Good := by
    ext w; simp only [Bad, Good, Finset.mem_union, Finset.mem_filter]; tauto
  have hW_disj : Disjoint Bad Good := by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [Bad, Good, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
  have htriv : ∀ w ∈ Bad,
      ‖∑ x : ZMod q, (∏ i : Fin r, χ (x + (w ⟨i.1, by omega⟩ : ZMod q))) *
        (∏ j : Fin r, star (χ (x + (w ⟨r + j.1, by omega⟩ : ZMod q))))‖ ≤ (q : ℝ) := by
    intro w _
    calc
      ‖∑ x : ZMod q, (∏ i : Fin r, χ (x + (w ⟨i.1, by omega⟩ : ZMod q))) *
          (∏ j : Fin r, star (χ (x + (w ⟨r + j.1, by omega⟩ : ZMod q))))‖
        ≤ ∑ x : ZMod q, ‖(∏ i : Fin r, χ (x + (w ⟨i.1, by omega⟩ : ZMod q))) *
            (∏ j : Fin r, star (χ (x + (w ⟨r + j.1, by omega⟩ : ZMod q))))‖ := norm_sum_le _ _
      _ ≤ ∑ _x : ZMod q, (1 : ℝ) := by
          have hprod_le1 : ∀ (s : Finset (Fin r)) (f : Fin r → ℝ),
              (∀ i, 0 ≤ f i) → (∀ i, f i ≤ 1) → ∏ i ∈ s, f i ≤ 1 := by
            intro s f h0 h1
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              rw [Finset.prod_insert ha]
              have ha1 := h1 a
              have hp0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i _ => h0 i
              nlinarith [h0 a]
          refine Finset.sum_le_sum fun x _ => ?_
          rw [norm_mul, norm_prod, norm_prod]
          have h1 : ∏ i : Fin r, ‖χ (x + (w ⟨i.1, by omega⟩ : ZMod q))‖ ≤ 1 :=
            hprod_le1 Finset.univ _ (fun _ => norm_nonneg _) (fun _ => DirichletCharacter.norm_le_one χ _)
          have h2 : ∏ j : Fin r, ‖star (χ (x + (w ⟨r + j.1, by omega⟩ : ZMod q)))‖ ≤ 1 :=
            hprod_le1 Finset.univ _ (fun _ => norm_nonneg _) (fun _ => by
              rw [norm_star]; exact DirichletCharacter.norm_le_one χ _)
          have h10 : 0 ≤ ∏ i : Fin r, ‖χ (x + (w ⟨i.1, by omega⟩ : ZMod q))‖ :=
            Finset.prod_nonneg fun _ _ => norm_nonneg _
          have h20 : 0 ≤ ∏ j : Fin r, ‖star (χ (x + (w ⟨r + j.1, by omega⟩ : ZMod q)))‖ :=
            Finset.prod_nonneg fun _ _ => norm_nonneg _
          nlinarith
      _ = (q : ℝ) := by simp [ZMod.card]
  have hgood_bound : ∀ w ∈ Good,
      ‖∑ x : ZMod q, (∏ i : Fin r, χ (x + (w ⟨i.1, by omega⟩ : ZMod q))) *
        (∏ j : Fin r, star (χ (x + (w ⟨r + j.1, by omega⟩ : ZMod q))))‖ ≤
        (2 * r : ℝ) * Real.sqrt (q : ℝ) := by
    intro w hw
    have hw_mem := Finset.mem_filter.mp hw
    have hw_pi := Fintype.mem_piFinset.mp hw_mem.1
    have huniq := hw_mem.2
    push Not at huniq
    obtain ⟨i₀, hi₀⟩ := huniq
    let d := orderOf χ
    have hd_ge2 : 2 ≤ d := by
      have hd_pos : 0 < d := orderOf_pos_iff.mpr (isOfFinOrder_of_finite χ)
      by_contra hlt; have h1 : d = 1 := by omega
      exact hχ (orderOf_eq_one_iff.mp h1)
    let pts : Fin (2 * r) → ZMod q := fun k => -(w k : ZMod q)
    let A : Finset (ZMod q) := Finset.univ.image pts
    have hA_ne : A.Nonempty := ⟨pts ⟨0, by omega⟩, Finset.mem_image_of_mem pts (Finset.mem_univ _)⟩
    have hA_card : A.card ≤ 2 * r :=
      Finset.card_image_le.trans (by simp)
    let e_u : ZMod q → ℕ := fun a => (Finset.univ.filter fun i : Fin r => pts ⟨i.1, by omega⟩ = a).card
    let e_v : ZMod q → ℕ := fun a => (Finset.univ.filter fun j : Fin r => pts ⟨r + j.1, by omega⟩ = a).card
    let e : ZMod q → ℕ := fun a => e_u a + (d - 1) * e_v a
    have hpts_inj : ∀ k₁ k₂ : Fin (2 * r), pts k₁ = pts k₂ → w k₁ = w k₂ := by
      intro k₁ k₂ h
      have h1 : (w k₁ : ZMod q) = (w k₂ : ZMod q) := neg_inj.mp h
      have hk1 := Finset.mem_Icc.mp (hw_pi k₁)
      have hk2 := Finset.mem_Icc.mp (hw_pi k₂)
      have h2 := (ZMod.natCast_eq_natCast_iff' (w k₁) (w k₂) q).mp h1
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
      exact h2
    have hrew : ∀ x : ZMod q,
        (∏ i : Fin r, χ (x + (w ⟨i.1, by omega⟩ : ZMod q))) *
          (∏ j : Fin r, star (χ (x + (w ⟨r + j.1, by omega⟩ : ZMod q)))) =
          χ (∏ a ∈ A, (x - a) ^ e a) := by
      intro x
      have hprod_u : ∏ i : Fin r, χ (x + (w ⟨i.1, by omega⟩ : ZMod q)) =
          χ (∏ a ∈ A, (x - a) ^ e_u a) := by
        rw [← map_prod]
        congr 1
        have hsub_u : ∀ i : Fin r, x + (w ⟨i.1, by omega⟩ : ZMod q) = x - pts ⟨i.1, by omega⟩ := by
          intro i; dsimp [pts]; ring
        simp_rw [hsub_u]
        rw [← Finset.prod_fiberwise_of_maps_to (g := fun i : Fin r => pts ⟨i.1, by omega⟩)
          (fun i _ => Finset.mem_image_of_mem pts (Finset.mem_univ _))]
        refine Finset.prod_congr rfl fun a _ => ?_
        have hconst : ∏ i ∈ Finset.univ.filter (fun i : Fin r => pts ⟨i.1, by omega⟩ = a),
            (x - pts ⟨i.1, by omega⟩) =
            ∏ _i ∈ Finset.univ.filter (fun i : Fin r => pts ⟨i.1, by omega⟩ = a), (x - a) :=
          Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
        rw [hconst, Finset.prod_const]
      have hprod_v : ∏ j : Fin r, star (χ (x + (w ⟨r + j.1, by omega⟩ : ZMod q))) =
          χ (∏ a ∈ A, (x - a) ^ ((d - 1) * e_v a)) := by
        simp_rw [star_dirichlet_eq_pow hq hχ]
        rw [← map_prod]
        congr 1
        change (∏ j : Fin r, (x + (w ⟨r + j.1, by omega⟩ : ZMod q)) ^ (d - 1)) = _
        have hsub_v : ∀ j : Fin r, (x + (w ⟨r + j.1, by omega⟩ : ZMod q)) ^ (d - 1) =
            (x - pts ⟨r + j.1, by omega⟩) ^ (d - 1) := by
          intro j; dsimp [pts]; congr 1; ring
        simp_rw [hsub_v]
        rw [← Finset.prod_fiberwise_of_maps_to (g := fun j : Fin r => pts ⟨r + j.1, by omega⟩)
          (fun j _ => Finset.mem_image_of_mem pts (Finset.mem_univ _))]
        refine Finset.prod_congr rfl fun a _ => ?_
        have hconst : ∏ j ∈ Finset.univ.filter (fun j : Fin r => pts ⟨r + j.1, by omega⟩ = a),
            (x - pts ⟨r + j.1, by omega⟩) ^ (d - 1) =
            ∏ _j ∈ Finset.univ.filter (fun j : Fin r => pts ⟨r + j.1, by omega⟩ = a),
              (x - a) ^ (d - 1) :=
          Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
        rw [hconst, Finset.prod_const, ← pow_mul]
      rw [hprod_u, hprod_v, ← map_mul, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun a _ => by rw [← pow_add]
    have hnot : ¬ (∀ a ∈ A, d ∣ e a) := by
      intro hall
      have hmem : pts i₀ ∈ A := Finset.mem_image_of_mem pts (Finset.mem_univ i₀)
      have hdvd_i₀ : d ∣ e (pts i₀) := hall (pts i₀) hmem
      have hsum_uv : e_u (pts i₀) + e_v (pts i₀) = 1 := by
        by_cases hlt : (i₀ : ℕ) < r
        · have hu1 : e_u (pts i₀) = 1 := by
            dsimp [e_u]
            rw [Finset.card_eq_one]
            refine ⟨⟨i₀.1, hlt⟩, ?_⟩
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro h
              have hweq := hpts_inj ⟨i.1, by omega⟩ i₀ h
              by_contra hne
              have hne2 : (⟨i.1, by omega⟩ : Fin (2 * r)) ≠ i₀ := by
                intro he; apply hne; ext
                have hval : (i : ℕ) = (i₀ : ℕ) := congrArg Fin.val he
                exact hval
              exact hi₀ ⟨i.1, by omega⟩ hne2 hweq
            · rintro rfl; rfl
          have hv0 : e_v (pts i₀) = 0 := by
            dsimp [e_v]
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro j hj
            have h := (Finset.mem_filter.mp hj).2
            have hweq := hpts_inj ⟨r + j.1, by omega⟩ i₀ h
            have hne2 : (⟨r + j.1, by omega⟩ : Fin (2 * r)) ≠ i₀ := by
              intro he; have := congrArg Fin.val he; dsimp at this; omega
            exact hi₀ ⟨r + j.1, by omega⟩ hne2 hweq
          omega
        · have hu0 : e_u (pts i₀) = 0 := by
            dsimp [e_u]
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro i hi
            have h := (Finset.mem_filter.mp hi).2
            have hweq := hpts_inj ⟨i.1, by omega⟩ i₀ h
            have hne2 : (⟨i.1, by omega⟩ : Fin (2 * r)) ≠ i₀ := by
              intro he; have := congrArg Fin.val he; dsimp at this; omega
            exact hi₀ ⟨i.1, by omega⟩ hne2 hweq
          have hv1 : e_v (pts i₀) = 1 := by
            dsimp [e_v]
            rw [Finset.card_eq_one]
            refine ⟨⟨i₀.1 - r, by omega⟩, ?_⟩
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro h
              have hweq := hpts_inj ⟨r + j.1, by omega⟩ i₀ h
              by_contra hne
              have hne2 : (⟨r + j.1, by omega⟩ : Fin (2 * r)) ≠ i₀ := by
                intro he; apply hne; ext
                have hval : r + (j : ℕ) = (i₀ : ℕ) := congrArg Fin.val he
                dsimp; omega
              exact hi₀ ⟨r + j.1, by omega⟩ hne2 hweq
            · rintro rfl
              congr 1; ext; dsimp; omega
          omega
      dsimp [e] at hdvd_i₀
      have hcases : e_u (pts i₀) = 1 ∧ e_v (pts i₀) = 0 ∨ e_u (pts i₀) = 0 ∧ e_v (pts i₀) = 1 := by
        omega
      rcases hcases with ⟨h1, h0⟩ | ⟨h0, h1⟩
      · rw [h1, h0, mul_zero, add_zero] at hdvd_i₀
        have := Nat.le_of_dvd Nat.one_pos hdvd_i₀; omega
      · rw [h0, h1, zero_add, mul_one] at hdvd_i₀
        have := Nat.le_of_dvd (by omega) hdvd_i₀; omega
    simp_rw [hrew]
    have hweil := weil_poly_char_sum hq hχ hA_ne e hnot
    have hA_le_R : (A.card : ℝ) - 1 ≤ (2 * r : ℝ) := by
      have : (A.card : ℝ) ≤ (2 * r : ℝ) := by exact_mod_cast hA_card
      linarith
    exact hweil.trans (mul_le_mul_of_nonneg_right hA_le_R (Real.sqrt_nonneg _))
  have hBad_card : (Bad.card : ℝ) ≤ (r ^ (2 * r) : ℝ) * (B : ℝ) ^ r := by
    exact_mod_cast card_bad_tuples_le r B hr
  have hGood_card : (Good.card : ℝ) ≤ (B : ℝ) ^ (2 * r) := by
    have h1 : Good.card ≤ W.card := Finset.card_filter_le _ _
    have hW_card : W.card = B ^ (2 * r) := by
      dsimp [W]
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have : I.card = B := by simp [I, Nat.card_Icc]
      rw [this]
    rw [hW_card] at h1
    exact_mod_cast h1
  calc
    ∑ x : ZMod q, ‖S_B x‖ ^ (2 * r)
      ≤ ∑ w ∈ W, ‖∑ x : ZMod q, (∏ i : Fin r, χ (x + (w ⟨i.1, by omega⟩ : ZMod q))) *
          (∏ j : Fin r, star (χ (x + (w ⟨r + j.1, by omega⟩ : ZMod q))))‖ := hnorm_sum
    _ = ∑ w ∈ Bad, ‖∑ x : ZMod q, (∏ i : Fin r, χ (x + (w ⟨i.1, by omega⟩ : ZMod q))) *
          (∏ j : Fin r, star (χ (x + (w ⟨r + j.1, by omega⟩ : ZMod q))))‖ +
        ∑ w ∈ Good, ‖∑ x : ZMod q, (∏ i : Fin r, χ (x + (w ⟨i.1, by omega⟩ : ZMod q))) *
          (∏ j : Fin r, star (χ (x + (w ⟨r + j.1, by omega⟩ : ZMod q))))‖ := by
          rw [hW_split, Finset.sum_union hW_disj]
    _ ≤ ∑ _w ∈ Bad, (q : ℝ) + ∑ _w ∈ Good, ((2 * r : ℝ) * Real.sqrt (q : ℝ)) :=
        by exact add_le_add (Finset.sum_le_sum htriv) (Finset.sum_le_sum hgood_bound)
    _ = (Bad.card : ℝ) * (q : ℝ) + (Good.card : ℝ) * ((2 * r : ℝ) * Real.sqrt (q : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((r ^ (2 * r) : ℝ) * (B : ℝ) ^ r) * (q : ℝ) +
          ((B : ℝ) ^ (2 * r)) * ((2 * r : ℝ) * Real.sqrt (q : ℝ)) := by gcongr
    _ = (r ^ (2 * r) : ℝ) * (B : ℝ) ^ r * (q : ℝ) +
          (2 * r : ℝ) * (B : ℝ) ^ (2 * r) * Real.sqrt (q : ℝ) := by ring

end MomentBoundViaWeil


end

end Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars
