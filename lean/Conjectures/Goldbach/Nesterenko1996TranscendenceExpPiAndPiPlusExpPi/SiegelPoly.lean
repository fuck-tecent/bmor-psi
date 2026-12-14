import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.DLemma
import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.Criterion.HeightNorm

/-!
# Siegel's Lemma and Auxiliary Polynomial `A_N` for `q, P(q), Q(q), R(q)`

Constructs, for every `N ≥ 2`, a nonzero integer polynomial `A_N ∈ ℤ[X₀, X₁, X₂, X₃]` of
individual degree `≤ N` in each variable (hence `totalDegree ≤ 4 N`) such that
`f_N := evalZ4 A_N ∈ PowerSeries ℤ` satisfies:
1. `f_N ≠ 0`, with `M_N := f_N.order.toNat` satisfying `N ^ 4 / 2 ≤ M_N` and
   `M_N ^ 2 ≤ 57340 ^ 2 * N ^ 9` (via `nesterenko_zero_estimate_pos`),
2. `l1Norm (A_N.map (Int.castRingHom ℂ)) ≤ 2 * (N + 1) ^ 8 * (504 * (N ^ 4 + 1) ^ 7) ^ (3 * N)`.
-/

namespace Nesterenko1996.Siegel

open MvPolynomial Nesterenko1996 Nesterenko1996.ChowForm Nesterenko1996.ZeroEst Nesterenko1996.Criterion

section L1NormHelpers

lemma l1Norm_neg {σ : Type*} (P : MvPolynomial σ ℂ) : l1Norm (-P) = l1Norm P := by
  have h1 : -P = MvPolynomial.C (-1 : ℂ) * P := by rw [map_neg, map_one, neg_one_mul]
  rw [h1, l1Norm_C_mul]; simp

lemma l1Norm_sub_le {σ : Type*} (P Q : MvPolynomial σ ℂ) : l1Norm (P - Q) ≤ l1Norm P + l1Norm Q := by
  rw [sub_eq_add_neg]; exact (l1Norm_add_le P (-Q)).trans (by rw [l1Norm_neg])

lemma l1Norm_sum_le {ι σ : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℂ) :
    l1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1Norm_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1Norm_add_le _ _).trans (add_le_add le_rfl ih)

lemma l1Norm_monomial {σ : Type*} (e : σ →₀ ℕ) (c : ℂ) :
    l1Norm (MvPolynomial.monomial e c) = ‖c‖ := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [l1Norm_zero]
  · have hsupp : (MvPolynomial.monomial e c).support = {e} := by
      rw [MvPolynomial.support_monomial, ite_eq_right hc]
    dsimp only [l1Norm]; rw [hsupp, Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_eq_left rfl]

end L1NormHelpers

section SiegelLemma

/-- Elementary Siegel's Lemma over `ℤ` (pigeonhole on `[0, H]^n` with `H = 2 * n * B` when `2 * m ≤ n`). -/
theorem siegel_lemma_int {m n : ℕ} (hm : 1 ≤ m) (hmn : 2 * m ≤ n)
    (A : Fin m → Fin n → ℤ) {B : ℕ} (hB : 1 ≤ B) (hA : ∀ i j, |A i j| ≤ (B : ℤ)) :
    ∃ x : Fin n → ℤ, x ≠ 0 ∧ (∀ j, |x j| ≤ (2 * n * B : ℤ)) ∧
      (∀ i, ∑ j : Fin n, A i j * x j = 0) := by
  classical
  set H : ℕ := 2 * n * B
  have hn_pos : 1 ≤ n := by omega
  have hH_pos : 1 ≤ H := by dsimp only [H]; nlinarith
  let dom : Finset (Fin n → Fin (H + 1)) := Finset.univ
  let rng_i : Finset ℤ := Finset.Icc (-(n * B * H : ℤ)) (n * B * H : ℤ)
  let rng : Finset (Fin m → ℤ) := Fintype.piFinset fun _ : Fin m => rng_i
  let f : (Fin n → Fin (H + 1)) → (Fin m → ℤ) := fun y i => ∑ j : Fin n, A i j * (y j : ℤ)
  have hmaps : Set.MapsTo f (dom : Set _) (rng : Set _) := by
    intro y _
    simp only [Finset.mem_coe, rng, Fintype.mem_piFinset, rng_i, Finset.mem_Icc]
    intro i
    have habs : |f y i| ≤ (n * B * H : ℤ) := by
      dsimp only [f]
      calc |∑ j : Fin n, A i j * (y j : ℤ)|
          ≤ ∑ j : Fin n, |A i j * (y j : ℤ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin n, ((B : ℤ) * (H : ℤ)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
            have hy : ((y j : ℕ) : ℤ) ≤ (H : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (y j).2
            exact mul_le_mul (hA i j) hy (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        _ = (n : ℤ) * ((B : ℤ) * (H : ℤ)) := by simp
        _ = (n * B * H : ℤ) := by ring
    exact abs_le.mp habs
  have hcard_lt : rng.card < dom.card := by
    have hcard_dom : dom.card = (H + 1) ^ n := by simp [dom]
    have hcard_rngi : rng_i.card = 2 * (n * B * H) + 1 := by
      dsimp only [rng_i]
      rw [Int.card_Icc]
      have h1 : (n * B * H : ℤ) + 1 - -(n * B * H : ℤ) = ((2 * (n * B * H) + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [h1, Int.toNat_natCast]
    have hcard_rng : rng.card = (2 * (n * B * H) + 1) ^ m := by
      dsimp only [rng]; rw [Fintype.card_piFinset]; simp [hcard_rngi]
    rw [hcard_dom, hcard_rng]
    have hstep1 : 2 * (n * B * H) + 1 < (H + 1) ^ 2 := by
      have heq : 2 * (n * B * H) = H * H := by dsimp only [H]; ring
      rw [heq]; nlinarith
    have hstep2 : (2 * (n * B * H) + 1) ^ m < ((H + 1) ^ 2) ^ m :=
      Nat.pow_lt_pow_left hstep1 (by omega)
    rw [← pow_mul] at hstep2
    exact lt_of_lt_of_le hstep2 (Nat.pow_le_pow_right (by omega) hmn)
  obtain ⟨y₁, _, y₂, _, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
  refine ⟨fun j => (y₁ j : ℤ) - (y₂ j : ℤ), ?_, ?_, ?_⟩
  · intro h0
    apply hne; funext j
    have hj := congrFun h0 j
    have hEqZ : ((y₁ j : ℕ) : ℤ) = ((y₂ j : ℕ) : ℤ) := sub_eq_zero.mp hj
    exact Fin.ext (Int.ofNat.inj hEqZ)
  · intro j
    have h1 : (0 : ℤ) ≤ (y₁ j : ℤ) := Int.natCast_nonneg _
    have h2 : (0 : ℤ) ≤ (y₂ j : ℤ) := Int.natCast_nonneg _
    have h1u : (y₁ j : ℤ) ≤ (2 * n * B : ℤ) := by
      have : (y₁ j : ℕ) ≤ 2 * n * B := Nat.le_of_lt_succ (y₁ j).2
      exact_mod_cast this
    have h2u : (y₂ j : ℤ) ≤ (2 * n * B : ℤ) := by
      have : (y₂ j : ℕ) ≤ 2 * n * B := Nat.le_of_lt_succ (y₂ j).2
      exact_mod_cast this
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro i
    have hi := congrFun heq i
    dsimp only [f] at hi
    calc ∑ j : Fin n, A i j * ((y₁ j : ℤ) - (y₂ j : ℤ))
        = (∑ j : Fin n, A i j * (y₁ j : ℤ)) - (∑ j : Fin n, A i j * (y₂ j : ℤ)) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := sub_eq_zero.mpr hi

end SiegelLemma

section PowerSeriesCoeffBounds

/-- Integer evaluation `ℤ[X₀, X₁, X₂, X₃] →+* PowerSeries ℤ` sending `(X₀, X₁, X₂, X₃) ↦ (X, Pser, Qser, Rser)`. -/
noncomputable def evalZ4 : MvPolynomial (Fin 4) ℤ →+* PowerSeries ℤ :=
  MvPolynomial.eval₂Hom PowerSeries.C ![PowerSeries.X, Pser, Qser, Rser]

lemma map_evalZ4_eq_evalSer4 (F : MvPolynomial (Fin 4) ℤ) :
    PowerSeries.map (Int.castRingHom ℂ) (evalZ4 F) = evalSer4 (F.map (Int.castRingHom ℂ)) := by
  have hcomp : (PowerSeries.map (Int.castRingHom ℂ)).comp evalZ4 =
      evalSer4.toRingHom.comp (MvPolynomial.map (Int.castRingHom ℂ)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [evalZ4, evalSer4]
    · intro i
      fin_cases i <;> simp [evalZ4, evalSer4, PserC, QserC, RserC, PowerSeries.map_X]
  exact RingHom.congr_fun hcomp F

lemma evalZ4_injective : Function.Injective evalZ4 := by
  intro F G hFG
  have hC : evalSer4 (F.map (Int.castRingHom ℂ)) = evalSer4 (G.map (Int.castRingHom ℂ)) := by
    rw [← map_evalZ4_eq_evalSer4, ← map_evalZ4_eq_evalSer4, hFG]
  have hmap := evalSer4_injective hC
  ext e
  have := congrArg (fun p : MvPolynomial (Fin 4) ℂ => p.coeff e) hmap
  simp only [MvPolynomial.coeff_map, eq_intCast] at this
  exact Int.cast_injective this

/-- Uniform coefficient bound on `Pser`, `Qser`, `Rser`: `|coeff j| ≤ 504 * (j + 1)^6`. -/
lemma abs_coeff_PQR_le (k : ℕ) :
    (|PowerSeries.coeff k Pser| ≤ (504 * (k + 1) ^ 6 : ℤ)) ∧
    (|PowerSeries.coeff k Qser| ≤ (504 * (k + 1) ^ 6 : ℤ)) ∧
    (|PowerSeries.coeff k Rser| ≤ (504 * (k + 1) ^ 6 : ℤ)) := by
  have h1 : (1 : ℕ) ≤ k + 1 := Nat.succ_pos k
  have hpow2 : (k + 1) ^ 2 ≤ (k + 1) ^ 6 := Nat.pow_le_pow_right h1 (by norm_num)
  have hpow4 : (k + 1) ^ 4 ≤ (k + 1) ^ 6 := Nat.pow_le_pow_right h1 (by norm_num)
  have hP := coeff_Pser_norm_le k
  have hQ := coeff_Qser_norm_le k
  have hR := coeff_Rser_norm_le k
  have htoZ : ∀ (z : ℤ) (C : ℕ), ‖(z : ℂ)‖ ≤ (C : ℝ) → |z| ≤ (C : ℤ) := fun z C h => by
    rw [Complex.norm_intCast] at h; exact_mod_cast h
  refine ⟨?_, ?_, ?_⟩
  · have hP' : ‖((PowerSeries.coeff k Pser : ℤ) : ℂ)‖ ≤ ((504 * (k + 1) ^ 6 : ℕ) : ℝ) := by
      refine hP.trans ?_; push_cast; have : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 6 := by exact_mod_cast hpow2
      push_cast at this; nlinarith
    exact_mod_cast htoZ _ _ hP'
  · have hQ' : ‖((PowerSeries.coeff k Qser : ℤ) : ℂ)‖ ≤ ((504 * (k + 1) ^ 6 : ℕ) : ℝ) := by
      refine hQ.trans ?_; push_cast; have : ((k + 1 : ℕ) : ℝ) ^ 4 ≤ ((k + 1 : ℕ) : ℝ) ^ 6 := by exact_mod_cast hpow4
      push_cast at this; nlinarith
    exact_mod_cast htoZ _ _ hQ'
  · have hR' : ‖((PowerSeries.coeff k Rser : ℤ) : ℂ)‖ ≤ ((504 * (k + 1) ^ 6 : ℕ) : ℝ) := by
      refine hR.trans (le_of_eq ?_); push_cast; ring
    exact_mod_cast htoZ _ _ hR'

/-- Product coefficient bound for `PowerSeries ℤ` up to index `K`. -/
lemma abs_coeff_mul_le {f g : PowerSeries ℤ} {K M₁ M₂ : ℕ}
    (hf : ∀ j ≤ K, |PowerSeries.coeff j f| ≤ (M₁ : ℤ))
    (hg : ∀ j ≤ K, |PowerSeries.coeff j g| ≤ (M₂ : ℤ)) :
    ∀ j ≤ K, |PowerSeries.coeff j (f * g)| ≤ (((K + 1) * M₁ * M₂ : ℕ) : ℤ) := by
  intro j hj
  rw [PowerSeries.coeff_mul]
  calc |∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g|
      ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, |PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ Finset.HasAntidiagonal.antidiagonal j, ((M₁ : ℤ) * (M₂ : ℤ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hadd : p.1 + p.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [abs_mul]
        exact mul_le_mul (hf p.1 (by omega)) (hg p.2 (by omega)) (abs_nonneg _) (Int.natCast_nonneg _)
    _ = ((j + 1 : ℕ) : ℤ) * ((M₁ : ℤ) * (M₂ : ℤ)) := by
        rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
    _ ≤ ((K + 1 : ℕ) : ℤ) * ((M₁ : ℤ) * (M₂ : ℤ)) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hj) (by positivity)
    _ = (((K + 1) * M₁ * M₂ : ℕ) : ℤ) := by push_cast; ring

/-- Power coefficient bound: if `|coeff j f| ≤ M` for `j ≤ K` (`M ≥ 1`), then
`|coeff j (f^r)| ≤ ((K + 1) * M)^r` for `j ≤ K`. -/
lemma abs_coeff_pow_le {f : PowerSeries ℤ} {K M : ℕ} (_hM : 1 ≤ M)
    (hf : ∀ j ≤ K, |PowerSeries.coeff j f| ≤ (M : ℤ)) (r : ℕ) :
    ∀ j ≤ K, |PowerSeries.coeff j (f ^ r)| ≤ ((((K + 1) * M) ^ r : ℕ) : ℤ) := by
  induction r with
  | zero =>
    intro j _
    rw [pow_zero, pow_zero, PowerSeries.coeff_one]
    split_ifs <;> simp
  | succ r ih =>
    intro j hj
    rw [pow_succ]
    have h1 := abs_coeff_mul_le ih hf j hj
    refine h1.trans (le_of_eq ?_)
    push_cast; ring

/-- Coefficient bound on monomial `X^a * Pser^b * Qser^c * Rser^d` for `b, c, d ≤ N` and `j ≤ K`. -/
lemma abs_coeff_monom_PQR_le {K N a b c d : ℕ} (hb : b ≤ N) (hc : c ≤ N) (hd : d ≤ N) :
    ∀ j ≤ K,
      |PowerSeries.coeff j (PowerSeries.X ^ a * Pser ^ b * Qser ^ c * Rser ^ d)| ≤
        (((504 * (K + 1) ^ 7) ^ (3 * N) : ℕ) : ℤ) := by
  set M₀ : ℕ := 504 * (K + 1) ^ 6
  have hM₀ : 1 ≤ M₀ := Nat.succ_le_of_lt (by dsimp only [M₀]; positivity)
  have hP : ∀ j ≤ K, |PowerSeries.coeff j Pser| ≤ (M₀ : ℤ) := fun j hj => by
    refine (abs_coeff_PQR_le j).1.trans ?_
    have hpow : (j + 1) ^ 6 ≤ (K + 1) ^ 6 := Nat.pow_le_pow_left (Nat.succ_le_succ hj) 6
    dsimp only [M₀]; exact_mod_cast Nat.mul_le_mul_left 504 hpow
  have hQ : ∀ j ≤ K, |PowerSeries.coeff j Qser| ≤ (M₀ : ℤ) := fun j hj => by
    refine (abs_coeff_PQR_le j).2.1.trans ?_
    have hpow : (j + 1) ^ 6 ≤ (K + 1) ^ 6 := Nat.pow_le_pow_left (Nat.succ_le_succ hj) 6
    dsimp only [M₀]; exact_mod_cast Nat.mul_le_mul_left 504 hpow
  have hR : ∀ j ≤ K, |PowerSeries.coeff j Rser| ≤ (M₀ : ℤ) := fun j hj => by
    refine (abs_coeff_PQR_le j).2.2.trans ?_
    have hpow : (j + 1) ^ 6 ≤ (K + 1) ^ 6 := Nat.pow_le_pow_left (Nat.succ_le_succ hj) 6
    dsimp only [M₀]; exact_mod_cast Nat.mul_le_mul_left 504 hpow
  have hbase : (K + 1) * M₀ = 504 * (K + 1) ^ 7 := by dsimp only [M₀]; ring
  -- Inductively bound `Pser^b * Qser^c * Rser^d` as a product of `b + c + d ≤ 3 * N` factors!
  have hprod : ∀ (r : ℕ) (f : Fin r → PowerSeries ℤ),
      (∀ i, ∀ j ≤ K, |PowerSeries.coeff j (f i)| ≤ (M₀ : ℤ)) →
      ∀ j ≤ K, |PowerSeries.coeff j (∏ i : Fin r, f i)| ≤ ((((K + 1) * M₀) ^ r : ℕ) : ℤ) := by
    intro r
    induction r with
    | zero =>
      intro f _ j _
      simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, PowerSeries.coeff_one]
      split_ifs <;> simp
    | succ r ih =>
      intro f hf j hj
      rw [Fin.prod_univ_succ]
      have h1 := abs_coeff_mul_le (hf 0) (ih (fun i => f i.succ) (fun i => hf i.succ)) j hj
      refine h1.trans (le_of_eq ?_)
      push_cast; ring
  have hPQR : ∀ j ≤ K, |PowerSeries.coeff j (Pser ^ b * Qser ^ c * Rser ^ d)| ≤
      (((504 * (K + 1) ^ 7) ^ (b + c + d) : ℕ) : ℤ) := by
    intro j hj
    let g : Fin (b + c + d) → PowerSeries ℤ := fun i =>
      if (i : ℕ) < b then Pser else if (i : ℕ) < b + c then Qser else Rser
    have hg_eq : ∏ i : Fin (b + c + d), g i = Pser ^ b * Qser ^ c * Rser ^ d := by
      have hsplit : ∀ (u v : ℕ) (φ : Fin (u + v) → PowerSeries ℤ),
          ∏ i : Fin (u + v), φ i =
            (∏ i : Fin u, φ ⟨i.1, by omega⟩) * (∏ i : Fin v, φ ⟨u + i.1, by omega⟩) := by
        intro u v φ
        rw [Fin.prod_univ_add]; rfl
      rw [hsplit (b + c) d g, hsplit b c (fun i => g ⟨i.1, by omega⟩)]
      have h1 : ∏ i : Fin b, g ⟨i.1, by omega⟩ = Pser ^ b := by
        trans (∏ _i : Fin b, Pser)
        · refine Finset.prod_congr rfl fun i _ => by dsimp only [g]; rw [ite_eq_left i.2]
        · simp
      have h2 : ∏ i : Fin c, g ⟨b + i.1, by omega⟩ = Qser ^ c := by
        trans (∏ _i : Fin c, Qser)
        · refine Finset.prod_congr rfl fun i _ => by
            dsimp only [g]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        · simp
      have h3 : ∏ i : Fin d, g ⟨b + c + i.1, by omega⟩ = Rser ^ d := by
        trans (∏ _i : Fin d, Rser)
        · refine Finset.prod_congr rfl fun i _ => by
            dsimp only [g]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        · simp
      rw [h1, h2, h3]
    rw [← hg_eq, ← hbase]
    exact hprod (b + c + d) g (fun i j' hj' => by dsimp only [g]; split_ifs <;> [exact hP j' hj'; exact hQ j' hj'; exact hR j' hj']) j hj
  intro j hj
  have hmulX : PowerSeries.X ^ a * Pser ^ b * Qser ^ c * Rser ^ d =
      PowerSeries.X ^ a * (Pser ^ b * Qser ^ c * Rser ^ d) := by ring
  rw [hmulX]
  have hcoeffX : ∀ (f : PowerSeries ℤ) (a j : ℕ),
      PowerSeries.coeff j (PowerSeries.X ^ a * f) = if a ≤ j then PowerSeries.coeff (j - a) f else 0 := by
    intro f a j
    induction a generalizing j with
    | zero => simp
    | succ a ih =>
      rw [pow_succ', mul_assoc]
      cases j with
      | zero => simp [PowerSeries.coeff_zero_X_mul]
      | succ j =>
        rw [PowerSeries.coeff_succ_X_mul, ih j]
        by_cases h1 : a + 1 ≤ j + 1
        · have h2 : a ≤ j := by omega
          rw [ite_eq_left h2, ite_eq_left h1, Nat.succ_sub_succ]
        · have h2 : ¬ a ≤ j := by omega
          rw [ite_eq_right h2, ite_eq_right h1]
  rw [hcoeffX]
  split_ifs with haj
  · refine (hPQR (j - a) (by omega)).trans ?_
    have hpow : (504 * (K + 1) ^ 7) ^ (b + c + d) ≤ (504 * (K + 1) ^ 7) ^ (3 * N) :=
      Nat.pow_le_pow_right (Nat.succ_le_of_lt (show 0 < 504 * (K + 1) ^ 7 by positivity)) (by omega)
    exact_mod_cast hpow
  · rw [abs_zero]; exact Int.natCast_nonneg _

end PowerSeriesCoeffBounds

section AuxiliaryPolynomial

/-- For every `N ≥ 2`, builds a nonzero integer polynomial `A ∈ ℤ[X₀, X₁, X₂, X₃]` of
individual degree `≤ N` in each variable (hence `totalDegree ≤ 4 * N`) such that:
1. `f := evalZ4 A ≠ 0` has vanishing order `M := f.order.toNat` with
   `N ^ 4 / 2 ≤ M` and `M ^ 2 ≤ 57340 ^ 2 * N ^ 9`,
2. `l1Norm (A.map (Int.castRingHom ℂ)) ≤ 2 * (N + 1 : ℝ) ^ 8 * (504 * ((N : ℝ) ^ 4 + 1) ^ 7) ^ (3 * N)`,
3. Every monomial `e ∈ A.support` satisfies `e i ≤ N` for all `i : Fin 4`. -/
theorem exists_siegel_aux_poly {N : ℕ} (hN : 2 ≤ N) :
    ∃ (A : MvPolynomial (Fin 4) ℤ),
      A ≠ 0 ∧
      (∀ e ∈ A.support, ∀ i : Fin 4, e i ≤ N) ∧
      A.totalDegree ≤ 4 * N ∧
      evalZ4 A ≠ 0 ∧
      N ^ 4 / 2 ≤ (evalZ4 A).order.toNat ∧
      ((evalZ4 A).order.toNat) ^ 2 ≤ 57340 ^ 2 * N ^ 9 ∧
      l1Norm (A.map (Int.castRingHom ℂ)) ≤
        2 * ((N + 1 : ℝ) ^ 8) * (504 * ((N : ℝ) ^ 4 + 1) ^ 7) ^ (3 * N) := by
  classical
  set m : ℕ := N ^ 4 / 2
  set n : ℕ := (N + 1) ^ 4
  have hm1 : 1 ≤ m := by
    have : 2 ^ 4 ≤ N ^ 4 := Nat.pow_le_pow_left hN 4
    dsimp only [m]; omega
  have hmn : 2 * m ≤ n := by
    have hlt : N ^ 4 ≤ (N + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ N) 4
    dsimp only [m, n]; omega
  -- Equiv `Fin (N + 1)^4 ≃ Fin n`
  have hcard4 : Fintype.card (Fin (N + 1) × Fin (N + 1) × Fin (N + 1) × Fin (N + 1)) = n := by
    simp [Fintype.card_prod, n]; ring
  let idxEquiv : (Fin (N + 1) × Fin (N + 1) × Fin (N + 1) × Fin (N + 1)) ≃ Fin n :=
    Fintype.equivFinOfCardEq hcard4
  let monPS : Fin n → PowerSeries ℤ := fun j =>
    let p := idxEquiv.symm j
    PowerSeries.X ^ (p.1 : ℕ) * Pser ^ (p.2.1 : ℕ) * Qser ^ (p.2.2.1 : ℕ) * Rser ^ (p.2.2.2 : ℕ)
  set K : ℕ := N ^ 4
  set B : ℕ := (504 * (K + 1) ^ 7) ^ (3 * N)
  have hB1 : 1 ≤ B := Nat.succ_le_of_lt (by dsimp only [B]; positivity)
  let mat : Fin m → Fin n → ℤ := fun i j => PowerSeries.coeff (i : ℕ) (monPS j)
  have hmat : ∀ i j, |mat i j| ≤ (B : ℤ) := fun i j => by
    dsimp only [mat, monPS]
    set p := idxEquiv.symm j
    have hi : (i : ℕ) ≤ K := by
      have : (i : ℕ) < m := i.2
      dsimp only [m, K] at this ⊢; omega
    exact abs_coeff_monom_PQR_le (Nat.le_of_lt_succ p.2.1.2) (Nat.le_of_lt_succ p.2.2.1.2)
      (Nat.le_of_lt_succ p.2.2.2.2) (i : ℕ) hi
  obtain ⟨x, hx0, hx_bd, hx_van⟩ := siegel_lemma_int hm1 hmn mat hB1 hmat
  -- Assemble `A := ∑ j, C (x j) * X 0 ^ a * X 1 ^ b * X 2 ^ c * X 3 ^ d`!
  let monExp : Fin n → (Fin 4 →₀ ℕ) := fun j =>
    let p := idxEquiv.symm j
    Finsupp.single 0 (p.1 : ℕ) + Finsupp.single 1 (p.2.1 : ℕ) +
    Finsupp.single 2 (p.2.2.1 : ℕ) + Finsupp.single 3 (p.2.2.2 : ℕ)
  have hmonExp_eval : ∀ j : Fin n,
      (monExp j 0 = (idxEquiv.symm j).1) ∧ (monExp j 1 = (idxEquiv.symm j).2.1) ∧
      (monExp j 2 = (idxEquiv.symm j).2.2.1) ∧ (monExp j 3 = (idxEquiv.symm j).2.2.2) := fun j => by
    dsimp only [monExp]; simp
  have hmonExp_inj : Function.Injective monExp := fun j₁ j₂ heq => by
    apply idxEquiv.symm.injective
    have h0 := congrArg (fun f : Fin 4 →₀ ℕ => f 0) heq
    have h1 := congrArg (fun f : Fin 4 →₀ ℕ => f 1) heq
    have h2 := congrArg (fun f : Fin 4 →₀ ℕ => f 2) heq
    have h3 := congrArg (fun f : Fin 4 →₀ ℕ => f 3) heq
    rw [(hmonExp_eval j₁).1, (hmonExp_eval j₂).1] at h0
    rw [(hmonExp_eval j₁).2.1, (hmonExp_eval j₂).2.1] at h1
    rw [(hmonExp_eval j₁).2.2.1, (hmonExp_eval j₂).2.2.1] at h2
    rw [(hmonExp_eval j₁).2.2.2, (hmonExp_eval j₂).2.2.2] at h3
    ext <;> [exact h0; exact h1; exact h2; exact h3]
  let A : MvPolynomial (Fin 4) ℤ := ∑ j : Fin n, MvPolynomial.monomial (monExp j) (x j)
  have hA_coeff : ∀ j : Fin n, A.coeff (monExp j) = x j := fun j => by
    dsimp only [A]
    rw [MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h => hkj (hmonExp_inj h))]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hA_ne : A ≠ 0 := by
    intro h0; apply hx0; funext j
    have := congrArg (fun p : MvPolynomial (Fin 4) ℤ => p.coeff (monExp j)) h0
    rwa [hA_coeff j, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
  have hA_supp : ∀ e ∈ A.support, ∃ j : Fin n, e = monExp j := fun e he => by
    rw [MvPolynomial.mem_support_iff] at he
    dsimp only [A] at he
    rw [MvPolynomial.coeff_sum] at he
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    rw [MvPolynomial.coeff_monomial] at hj
    split_ifs at hj with heq
    · exact ⟨j, heq.symm⟩
    · exact (hj rfl).elim
  have hA_coord : ∀ e ∈ A.support, ∀ i : Fin 4, e i ≤ N := fun e he i => by
    obtain ⟨j, rfl⟩ := hA_supp e he
    fin_cases i
    · change (monExp j) 0 ≤ N; rw [(hmonExp_eval j).1]; exact Nat.le_of_lt_succ (idxEquiv.symm j).1.2
    · change (monExp j) 1 ≤ N; rw [(hmonExp_eval j).2.1]; exact Nat.le_of_lt_succ (idxEquiv.symm j).2.1.2
    · change (monExp j) 2 ≤ N; rw [(hmonExp_eval j).2.2.1]; exact Nat.le_of_lt_succ (idxEquiv.symm j).2.2.1.2
    · change (monExp j) 3 ≤ N; rw [(hmonExp_eval j).2.2.2]; exact Nat.le_of_lt_succ (idxEquiv.symm j).2.2.2.2
  have hA_deg : A.totalDegree ≤ 4 * N := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun e he => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]
    have h0 := hA_coord e he 0; have h1 := hA_coord e he 1
    have h2 := hA_coord e he 2; have h3 := hA_coord e he 3
    omega
  have heval_A : evalZ4 A = ∑ j : Fin n, PowerSeries.C (x j) * monPS j := by
    dsimp only [A]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [evalZ4, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_four]
    rw [(hmonExp_eval j).1, (hmonExp_eval j).2.1, (hmonExp_eval j).2.2.1, (hmonExp_eval j).2.2.2]
    simp [monPS, mul_assoc]
  have hf_ne : evalZ4 A ≠ 0 := fun h0 => hA_ne (evalZ4_injective (by rwa [map_zero]))
  have hord_ge : m ≤ (evalZ4 A).order.toNat := by
    have hnt : (evalZ4 A).order ≠ ⊤ := PowerSeries.order_eq_top.not.mpr hf_ne
    have hle : (m : ENat) ≤ (evalZ4 A).order := by
      refine PowerSeries.le_order (evalZ4 A) m fun k hk => ?_
      have hk' : k < m := by exact_mod_cast hk
      rw [heval_A, map_sum]
      have hterm : ∀ j : Fin n, PowerSeries.coeff k (PowerSeries.C (x j) * monPS j) =
          mat ⟨k, hk'⟩ j * x j := fun j => by
        rw [PowerSeries.coeff_C_mul, mul_comm]
      simp_rw [hterm]
      exact hx_van ⟨k, hk'⟩
    rw [← ENat.natCast_toNat hnt] at hle
    exact_mod_cast hle
  -- Zero estimate upper bound via `nesterenko_zero_estimate_pos` on homogenized `A_hom`!
  have hord_up : ((evalZ4 A).order.toNat) ^ 2 ≤ 57340 ^ 2 * N ^ 9 := by
    let A_hom : MvPolynomial (Fin 4) (Polynomial ℂ) :=
      ∑ j : Fin n,
        let p := idxEquiv.symm j
        MvPolynomial.C (Polynomial.C (x j : ℂ) * Polynomial.X ^ (p.1 : ℕ)) *
          MvPolynomial.X 0 ^ (3 * N - (p.2.1 : ℕ) - (p.2.2.1 : ℕ) - (p.2.2.2 : ℕ)) *
          MvPolynomial.X 1 ^ (p.2.1 : ℕ) * MvPolynomial.X 2 ^ (p.2.2.1 : ℕ) * MvPolynomial.X 3 ^ (p.2.2.2 : ℕ)
    have hAhom_hom : A_hom.IsHomogeneous (3 * N) := by
      dsimp only [A_hom]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
      set p := idxEquiv.symm j
      have hle : (p.2.1 : ℕ) + (p.2.2.1 : ℕ) + (p.2.2.2 : ℕ) ≤ 3 * N := by
        have h1 := Nat.le_of_lt_succ p.2.1.2
        have h2 := Nat.le_of_lt_succ p.2.2.1.2
        have h3 := Nat.le_of_lt_succ p.2.2.2.2
        omega
      have hC : (MvPolynomial.C (Polynomial.C (x j : ℂ) * Polynomial.X ^ (p.1 : ℕ)) :
          MvPolynomial (Fin 4) (Polynomial ℂ)).IsHomogeneous 0 := MvPolynomial.isHomogeneous_C _ _
      have hX0 : ((MvPolynomial.X 0 : MvPolynomial (Fin 4) (Polynomial ℂ)) ^
          (3 * N - (p.2.1 : ℕ) - (p.2.2.1 : ℕ) - (p.2.2.2 : ℕ))).IsHomogeneous
          (3 * N - (p.2.1 : ℕ) - (p.2.2.1 : ℕ) - (p.2.2.2 : ℕ)) := by
        simpa using (MvPolynomial.isHomogeneous_X (Polynomial ℂ) (0 : Fin 4)).pow
          (3 * N - (p.2.1 : ℕ) - (p.2.2.1 : ℕ) - (p.2.2.2 : ℕ))
      have hX1 : ((MvPolynomial.X 1 : MvPolynomial (Fin 4) (Polynomial ℂ)) ^ (p.2.1 : ℕ)).IsHomogeneous (p.2.1 : ℕ) := by
        simpa using (MvPolynomial.isHomogeneous_X (Polynomial ℂ) (1 : Fin 4)).pow (p.2.1 : ℕ)
      have hX2 : ((MvPolynomial.X 2 : MvPolynomial (Fin 4) (Polynomial ℂ)) ^ (p.2.2.1 : ℕ)).IsHomogeneous (p.2.2.1 : ℕ) := by
        simpa using (MvPolynomial.isHomogeneous_X (Polynomial ℂ) (2 : Fin 4)).pow (p.2.2.1 : ℕ)
      have hX3 : ((MvPolynomial.X 3 : MvPolynomial (Fin 4) (Polynomial ℂ)) ^ (p.2.2.2 : ℕ)).IsHomogeneous (p.2.2.2 : ℕ) := by
        simpa using (MvPolynomial.isHomogeneous_X (Polynomial ℂ) (3 : Fin 4)).pow (p.2.2.2 : ℕ)
      have htot := (((hC.mul hX0).mul hX1).mul hX2).mul hX3
      have hdeg : 0 + (3 * N - (p.2.1 : ℕ) - (p.2.2.1 : ℕ) - (p.2.2.2 : ℕ)) +
          (p.2.1 : ℕ) + (p.2.2.1 : ℕ) + (p.2.2.2 : ℕ) = 3 * N := by omega
      rwa [hdeg] at htot
    have hAhom_z : polyZDeg A_hom ≤ N := by
      have hXpow_z : ∀ (i : Fin 4) (k : ℕ),
          polyZDeg ((MvPolynomial.X i : MvPolynomial (Fin 4) (Polynomial ℂ)) ^ k) = 0 := fun i k => by
        induction k with
        | zero =>
          rw [pow_zero, show (1 : MvPolynomial (Fin 4) (Polynomial ℂ)) = MvPolynomial.C 1 from rfl, polyZDeg_C]
          simp
        | succ k ih =>
          rw [pow_succ]
          have h1 := polyZDeg_mul_le ((MvPolynomial.X i : MvPolynomial (Fin 4) (Polynomial ℂ)) ^ k) (MvPolynomial.X i)
          have h2 : polyZDeg (MvPolynomial.X i : MvPolynomial (Fin 4) (Polynomial ℂ)) = 0 := by
            rw [polyZDeg, MvPolynomial.X, MvPolynomial.support_monomial, ite_eq_right one_ne_zero,
              Finset.sup_singleton, MvPolynomial.coeff_monomial, ite_eq_left rfl]; simp
          omega
      have hterm_z : ∀ j : Fin n,
          polyZDeg ((
            MvPolynomial.C (Polynomial.C (x j : ℂ) * Polynomial.X ^ ((idxEquiv.symm j).1 : ℕ)) *
              MvPolynomial.X 0 ^ (3 * N - ((idxEquiv.symm j).2.1 : ℕ) - ((idxEquiv.symm j).2.2.1 : ℕ) - ((idxEquiv.symm j).2.2.2 : ℕ)) *
              MvPolynomial.X 1 ^ ((idxEquiv.symm j).2.1 : ℕ) * MvPolynomial.X 2 ^ ((idxEquiv.symm j).2.2.1 : ℕ) *
              MvPolynomial.X 3 ^ ((idxEquiv.symm j).2.2.2 : ℕ)) : MvPolynomial (Fin 4) (Polynomial ℂ)) ≤ N := by
        intro j
        set p := idxEquiv.symm j
        have hX0 := hXpow_z 0 (3 * N - (p.2.1 : ℕ) - (p.2.2.1 : ℕ) - (p.2.2.2 : ℕ))
        have hX1 := hXpow_z 1 (p.2.1 : ℕ)
        have hX2 := hXpow_z 2 (p.2.2.1 : ℕ)
        have hX3 := hXpow_z 3 (p.2.2.2 : ℕ)
        have hC : polyZDeg (MvPolynomial.C (Polynomial.C (x j : ℂ) * Polynomial.X ^ (p.1 : ℕ)) :
            MvPolynomial (Fin 4) (Polynomial ℂ)) ≤ N := by
          rw [polyZDeg_C]
          exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ p.1.2)
        refine (polyZDeg_mul_le _ _).trans ?_
        rw [hX3, add_zero]
        refine (polyZDeg_mul_le _ _).trans ?_
        rw [hX2, add_zero]
        refine (polyZDeg_mul_le _ _).trans ?_
        rw [hX1, add_zero]
        refine (polyZDeg_mul_le _ _).trans ?_
        rw [hX0, add_zero]
        exact hC
      dsimp only [A_hom]
      rw [polyZDeg]
      refine Finset.sup_le fun e _ => ?_
      rw [MvPolynomial.coeff_sum]
      exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
        (coeff_natDegree_le_polyZDeg _ e).trans (hterm_z j)
    have hAhom_ev : evalPQR4 A_hom = PowerSeries.map (Int.castRingHom ℂ) (evalZ4 A) := by
      rw [heval_A, map_sum]
      dsimp only [A_hom]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      set p := idxEquiv.symm j
      have hg0 : gammaPQR 0 = 1 := rfl
      have hg1 : gammaPQR 1 = PserC := rfl
      have hg2 : gammaPQR 2 = QserC := rfl
      have hg3 : gammaPQR 3 = RserC := rfl
      have hC : polyZToPS (Polynomial.C (x j : ℂ)) = PowerSeries.C (x j : ℂ) := by
        ext k; simp [polyZToPS]
      have hX : polyZToPS (Polynomial.X : Polynomial ℂ) = PowerSeries.X := by
        ext k; simp [polyZToPS, PowerSeries.coeff_X]
      have hCx : PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.C (x j)) = PowerSeries.C (x j : ℂ) := by
        rw [PowerSeries.map_C]; rfl
      simp only [evalPQR4, map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
        hg0, hg1, hg2, hg3, hC, hX, one_pow, mul_one, monPS, hCx, PowerSeries.map_X,
        PserC, QserC, RserC]
      dsimp only [p]; ring
    have hAhom_ne : A_hom ≠ 0 := fun h0 => by
      have h1 := hAhom_ev; rw [h0, map_zero] at h1
      apply hf_ne; ext k
      have hk := congrArg (PowerSeries.coeff k) h1
      simp only [PowerSeries.coeff_map, map_zero, eq_intCast] at hk
      exact Int.cast_injective hk.symm
    have hord_eq : (evalPQR4 A_hom).order = (evalZ4 A).order := by
      rw [hAhom_ev]
      have hnt : (evalZ4 A).order ≠ ⊤ := PowerSeries.order_eq_top.not.mpr hf_ne
      set d_ord := (evalZ4 A).order.toNat
      have hd_eq : (evalZ4 A).order = (d_ord : ENat) := (ENat.natCast_toNat hnt).symm
      rw [hd_eq]
      apply le_antisymm
      · refine PowerSeries.order_le d_ord ?_
        rw [PowerSeries.coeff_map]
        have hne_d : PowerSeries.coeff d_ord (evalZ4 A) ≠ 0 := by
          have := PowerSeries.coeff_order hf_ne
          rwa [hd_eq, ENat.toNat_natCast] at this
        simpa using hne_d
      · refine PowerSeries.le_order _ d_ord fun k hk => ?_
        rw [PowerSeries.coeff_map]
        have h0 : PowerSeries.coeff k (evalZ4 A) = 0 :=
          PowerSeries.coeff_of_lt_order k (by rw [hd_eq]; exact hk)
        simp [h0]
    have hze := nesterenko_zero_estimate_pos hAhom_ne (by omega : 1 ≤ N) (by omega : 1 ≤ 3 * N) hAhom_hom hAhom_z
    rw [hord_eq] at hze
    calc ((evalZ4 A).order.toNat) ^ 2
        ≤ 1220 ^ 2 * N ^ 2 * (3 * N) ^ 7 := hze
      _ = (1220 ^ 2 * 3 ^ 7) * N ^ 9 := by ring
      _ ≤ 57340 ^ 2 * N ^ 9 := Nat.mul_le_mul_right _ (by norm_num)
  -- `ℓ¹`-norm upper bound on `A`!
  have hl1_A : l1Norm (A.map (Int.castRingHom ℂ)) ≤
      2 * ((N + 1 : ℝ) ^ 8) * (504 * ((N : ℝ) ^ 4 + 1) ^ 7) ^ (3 * N) := by
    have hA_map : A.map (Int.castRingHom ℂ) = ∑ j : Fin n, MvPolynomial.monomial (monExp j) (x j : ℂ) := by
      dsimp only [A]; rw [map_sum]; refine Finset.sum_congr rfl fun j _ => by simp
    rw [hA_map]
    have htri := l1Norm_sum_le (Finset.univ : Finset (Fin n)) (fun j => MvPolynomial.monomial (monExp j) (x j : ℂ))
    refine htri.trans ?_
    have hterm : ∀ j : Fin n, l1Norm (MvPolynomial.monomial (monExp j) (x j : ℂ)) ≤ (2 * n * B : ℝ) := fun j => by
      rw [l1Norm_monomial, Complex.norm_intCast]
      have := hx_bd j
      exact_mod_cast this
    calc ∑ j : Fin n, l1Norm (MvPolynomial.monomial (monExp j) (x j : ℂ))
        ≤ ∑ _j : Fin n, (2 * n * B : ℝ) := Finset.sum_le_sum fun j _ => hterm j
      _ = (n : ℝ) * (2 * (n : ℝ) * (B : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 2 * ((N + 1 : ℝ) ^ 8) * (504 * ((N : ℝ) ^ 4 + 1) ^ 7) ^ (3 * N) := by
          dsimp only [n, B, K]; push_cast; ring
  exact ⟨A, hA_ne, hA_coord, hA_deg, hf_ne, hord_ge, hord_up, hl1_A⟩

end AuxiliaryPolynomial

end Nesterenko1996.Siegel
