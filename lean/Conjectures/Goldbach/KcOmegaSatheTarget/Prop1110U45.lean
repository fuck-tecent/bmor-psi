import Mathlib
import Conjectures.Goldbach.KcOmegaMertensSmooth
import Conjectures.Goldbach.KcOmegaWeightTail
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110UDefs
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110W
import Conjectures.Goldbach.KcOmegaSatheTarget.SieveUnif
import Conjectures.Goldbach.KcOmegaSatheTarget.SieveInterval

/-!
# Cases (4) and (5) of Section 11.9 (KOD)

(4) `p > (1 - η) N`: Lemma 11.11 with `X₁ = η N`, `u₀ = 2`, and Lemma 11.5(a).
(5) `p < η N`, `q > N^λ`, `r(e) ≠ 0`: Lemma 5.3(ii) on `((1-η) N/e, N/e]`, summed over `e`
    with Lemma 11.6 (`u₀ = 2`) and Lemma 11.5(a).
-/

namespace KcSatheTarget

namespace U1110

namespace KOD

noncomputable section

open Finset
open scoped Classical

/-! ## The pair `(e, q)` attached to a prime `p` -/

lemma Pplus_spec {n : ℕ} (hn : 2 ≤ n) :
    Pplus n ∈ n.primeFactors ∧ ∀ l ∈ n.primeFactors, l ≤ Pplus n := by
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  unfold Pplus
  rw [dif_pos hne]
  exact ⟨Finset.max'_mem _ _, fun l hl => Finset.le_max' _ _ hl⟩

lemma pair_spec {flat : Bool} {j N p : ℕ} (hp : p ∈ Pset flat j N) (hj : 2 ≤ j) :
    p < N ∧ p.Prime ∧ 1 ≤ cofE N p ∧ (Pplus (N - p)).Prime ∧
      cofE N p * Pplus (N - p) = N - p ∧
      (∀ l ∈ (cofE N p).primeFactors, l ≤ Pplus (N - p)) ∧
      ArithmeticFunction.cardFactors (cofE N p) = j - 1 ∧
      (flat = true → Squarefree (N - p)) := by
  obtain ⟨hpN, hpp, hΩ, hsq⟩ := Finset.mem_filter.mp hp
  rw [Finset.mem_range] at hpN
  set n := N - p with hn
  have hn2 : 2 ≤ n := by
    by_contra h
    have : n = 0 ∨ n = 1 := by omega
    rcases this with h0 | h1
    · rw [h0, ArithmeticFunction.cardFactors_zero] at hΩ; omega
    · rw [h1, ArithmeticFunction.cardFactors_one] at hΩ; omega
  obtain ⟨hqmem, hqmax⟩ := Pplus_spec hn2
  have hqp : (Pplus n).Prime := Nat.prime_of_mem_primeFactors hqmem
  have hqd : Pplus n ∣ n := Nat.dvd_of_mem_primeFactors hqmem
  have hn0 : n ≠ 0 := by omega
  have heq : cofE N p * Pplus n = n := Nat.div_mul_cancel hqd
  have he0 : cofE N p ≠ 0 := by
    intro h0; rw [h0, zero_mul] at heq; exact hn0 heq.symm
  refine ⟨hpN, hpp, Nat.one_le_iff_ne_zero.mpr he0, hqp, heq, ?_, ?_, hsq⟩
  · intro l hl
    apply hqmax
    exact Nat.primeFactors_mono (Dvd.intro _ heq) hn0 hl
  · have h := hΩ
    rw [← heq, ArithmeticFunction.cardFactors_mul he0 hqp.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hqp] at h
    omega

/-! ## The `o(H)` terms -/

lemma oterm (R A c : ℝ) (hR : 0 < R) (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ R * Real.log (Real.log (N : ℝ)) + 2 →
      2 * (j : ℝ) * (N : ℝ) ^ (1 - 1 / (j : ℝ)) ≤ c * (N : ℝ) * Real.log (N : ℝ) ^ (-A) := by
  set C0 : ℝ := (R + 2) * (2 * R + 4 + A + |Real.log c|) + 1 with hC0
  have hC0pos : 0 < C0 := by positivity
  have hlo := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (show 0 < 1 / C0 by positivity)
  obtain ⟨Lth, hLth⟩ := Filter.eventually_atTop.mp (hlo.and (Filter.eventually_ge_atTop (Real.exp 1)))
  refine ⟨⌈Real.exp (max Lth (Real.exp 1))⌉₊, fun N hN j hj1 hjR => ?_⟩
  have hNge : Real.exp (max Lth (Real.exp 1)) ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have hNpos : 0 < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hNge
  set L := Real.log (N : ℝ) with hL
  have hLge : max Lth (Real.exp 1) ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hNge
    rwa [Real.log_exp] at this
  obtain ⟨hLo, hLe⟩ := hLth L (le_trans (le_max_left _ _) hLge)
  have hLe1 : Real.exp 1 ≤ L := le_trans (le_max_right _ _) hLge
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hLe1
  set L2 := Real.log L with hL2
  have hL21 : 1 ≤ L2 := by
    rw [hL2, Real.le_log_iff_exp_le hLpos]; exact hLe1
  rw [Real.norm_of_nonneg (by positivity), id, Real.norm_of_nonneg hLpos.le] at hLo
  -- `C0 L2^2 ≤ L`
  have hkey : C0 * L2 ^ 2 ≤ L := by
    have := mul_le_mul_of_nonneg_left hLo hC0pos.le
    have he : C0 * (1 / C0 * L) = L := by field_simp
    linarith
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hJ : (j : ℝ) ≤ (R + 2) * L2 := by nlinarith
  -- `log (2j) + A L2 - log c ≤ L / j`
  have hlog2j : Real.log (2 * (j : ℝ)) ≤ 2 * (j : ℝ) := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 * j by positivity); linarith
  have hexpo : Real.log (2 * (j : ℝ)) + A * L2 - Real.log c ≤ L / (j : ℝ) := by
    rw [le_div_iff₀ hj0]
    have h1 : Real.log (2 * (j : ℝ)) + A * L2 - Real.log c ≤ (2 * R + 4 + A + |Real.log c|) * L2 := by
      have hab1 := neg_abs_le (Real.log c)
      have hab2 : 0 ≤ |Real.log c| := abs_nonneg _
      nlinarith
    have h2 : 0 ≤ Real.log (2 * (j : ℝ)) + A * L2 - Real.log c ∨
        Real.log (2 * (j : ℝ)) + A * L2 - Real.log c < 0 := le_or_gt _ _
    rcases h2 with h2 | h2
    · calc (Real.log (2 * (j : ℝ)) + A * L2 - Real.log c) * (j : ℝ)
          ≤ ((2 * R + 4 + A + |Real.log c|) * L2) * ((R + 2) * L2) :=
            mul_le_mul h1 hJ hj0.le (by positivity)
        _ ≤ C0 * L2 ^ 2 := by rw [hC0]; nlinarith
        _ ≤ L := hkey
    · nlinarith
  -- conclude
  have hrpow : (N : ℝ) ^ (1 - 1 / (j : ℝ)) = (N : ℝ) * Real.exp (-(L / (j : ℝ))) := by
    rw [Real.rpow_def_of_pos hNpos, ← hL, show L * (1 - 1 / (j : ℝ)) = L + (-(L / (j : ℝ))) by ring,
      Real.exp_add, Real.exp_log hNpos]
  have hLA : L ^ (-A) = Real.exp (-(A * L2)) := by
    rw [Real.rpow_def_of_pos hLpos, ← hL2]; ring_nf
  rw [hrpow, hLA]
  have h2j : 2 * (j : ℝ) = Real.exp (Real.log (2 * (j : ℝ))) := (Real.exp_log (by positivity)).symm
  have hc' : c = Real.exp (Real.log c) := (Real.exp_log hc).symm
  have : 2 * (j : ℝ) * Real.exp (-(L / (j : ℝ))) ≤ c * Real.exp (-(A * L2)) := by
    rw [h2j, hc', ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc 2 * (j : ℝ) * ((N : ℝ) * Real.exp (-(L / (j : ℝ))))
      = (2 * (j : ℝ) * Real.exp (-(L / (j : ℝ)))) * (N : ℝ) := by ring
    _ ≤ (c * Real.exp (-(A * L2))) * (N : ℝ) := mul_le_mul_of_nonneg_right this hNpos.le
    _ = c * (N : ℝ) * Real.exp (-(A * L2)) := by ring

/-! ## Comparison of the two smooth sums (`Mx` of Lemma 11.6 and `D1` of Lemma 11.5) -/

lemma Mx_le_D (x : ℝ) (hx : 1 ≤ x) (r : ℕ) (w : ℕ → ℝ) (hw : ∀ d, 0 ≤ w d) :
    (∑ d ∈ Finset.range (Nat.floor (x ^ (r : ℝ)) + 1),
        if 1 ≤ d ∧ True ∧ ArithmeticFunction.cardFactors d = r ∧ (∀ p ∈ d.primeFactors, ((p : ℕ) : ℝ) ≤ x)
        then w d / (d : ℝ) else 0) ≤
      ∑ d ∈ (Finset.range (Nat.floor ((3 * x) ^ (r : ℝ)) + 1)).filter
          (fun e : ℕ => ∀ p ∈ e.primeFactors, ((p : ℕ) : ℝ) ≤ x),
        if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = r then w d / (d : ℝ) else 0 := by
  rw [Finset.sum_filter]
  have hsub : Finset.range (Nat.floor (x ^ (r : ℝ)) + 1) ⊆
      Finset.range (Nat.floor ((3 * x) ^ (r : ℝ)) + 1) := by
    apply Finset.range_subset_range.mpr
    apply Nat.add_le_add_right
    apply Nat.floor_le_floor
    exact Real.rpow_le_rpow (by linarith) (by linarith) (Nat.cast_nonneg _)
  have hnn : ∀ d : ℕ, 0 ≤ (if (∀ p ∈ d.primeFactors, ((p : ℕ) : ℝ) ≤ x) then (if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = r
      then w d / (d : ℝ) else 0) else 0) := by
    intro d; split_ifs <;> first | exact le_rfl | exact div_nonneg (hw d) (Nat.cast_nonneg d)
  calc _ ≤ ∑ d ∈ Finset.range (Nat.floor (x ^ (r : ℝ)) + 1),
          (if (∀ p ∈ d.primeFactors, ((p : ℕ) : ℝ) ≤ x) then (if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = r then w d / (d : ℝ) else 0) else 0) := by
        apply Finset.sum_le_sum
        intro d _
        by_cases hc : 1 ≤ d ∧ True ∧ ArithmeticFunction.cardFactors d = r ∧
            (∀ p ∈ d.primeFactors, ((p : ℕ) : ℝ) ≤ x)
        · rw [if_pos hc, if_pos hc.2.2.2, if_pos ⟨hc.1, hc.2.2.1⟩]
        · rw [if_neg hc]; exact hnn d
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hnn d)

/-! ## `H⋆` in the normalisation of the sieve lemmas -/

lemma Hstar_eq (N r' : ℕ) :
    Hstar N r' = (2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1) *
        ∏ p ∈ (Int.natAbs (N : ℤ)).primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)) *
      (N : ℝ) / Real.log (N : ℝ) ^ 2 *
      ((Real.log (Real.log (N : ℝ)) -
          ∑ p ∈ (Int.natAbs (N : ℤ)).primeFactors.filter (fun p => 2 < p), 1/(p:ℝ)) ^ r' /
        (Nat.factorial r' : ℝ)) := by
  simp only [Hstar, Sstar, C2, mN, sN, Int.natAbs_natCast]
  rw [div_mul_div_comm, mul_comm (Real.log (N : ℝ) ^ 2)]

/-- the primes up to `R' = (R + p_R)/2` are the primes up to `R` -/
lemma prime_le_R {R : ℝ} {p : ℕ} (hp : p.Prime) (hpR : (p : ℝ) ≤ (R + (pR R : ℝ)) / 2) :
    (p : ℝ) ≤ R := by
  by_contra h
  push Not at h
  have hle : pR R ≤ p := Nat.sInf_le ⟨hp, h⟩
  have hle' : ((pR R : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hle
  have := lt_pR R
  linarith

lemma u4_arith {c NP SS N L MX TT K3 K4 OT H ε η : ℝ}
    (h1 : c ≤ NP)
    (h2 : NP ≤ 20 * SS * (η * N) / L ^ 2 * (2 ^ 2 * MX + K4 * 2 ^ 2 * Real.exp (-2) * TT) + OT)
    (h3 : MX ≤ K3 * TT) (h4 : OT ≤ ε * H) (h5 : H = SS * N / L ^ 2 * TT)
    (hSS : 0 ≤ SS) (hN : 0 ≤ N) (hTT : 0 ≤ TT) (hη : 0 ≤ η) (hK4 : 0 ≤ K4) :
    c ≤ (80 * (K3 + K4) * η + ε) * H := by
  set A : ℝ := SS * N / L ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  have he : Real.exp (-2) ≤ 1 := by
    have := Real.exp_le_exp.mpr (show (-2:ℝ) ≤ 0 by norm_num); rwa [Real.exp_zero] at this
  have hfac : 20 * SS * (η * N) / L ^ 2 = 20 * η * A := by rw [hA]; ring
  have hin : 2 ^ 2 * MX + K4 * 2 ^ 2 * Real.exp (-2) * TT ≤ 4 * (K3 + K4) * TT := by
    have : K4 * Real.exp (-2) * TT ≤ K4 * TT := by
      have := mul_le_mul_of_nonneg_left he hK4
      nlinarith
    nlinarith
  have h20 : 0 ≤ 20 * η * A := by positivity
  have := mul_le_mul_of_nonneg_left hin h20
  rw [hfac] at h2
  have hH : (80 * (K3 + K4) * η + ε) * H = 20 * η * A * (4 * (K3 + K4) * TT) + ε * H := by
    rw [h5]; ring
  rw [hH]
  linarith

/-! ## Case (4) -/

set_option maxHeartbeats 1000000 in
theorem u4_proof : U4Stmt := by
  intro R hR k _
  set R' : ℝ := (R + (pR R : ℝ)) / 2 with hR'
  have hRR' : R < R' := by have := lt_pR R; rw [hR']; linarith
  have hR'pos : 0 < R' := by linarith
  obtain ⟨K4, hK4, x0u, hSU⟩ := sieve_unif R' hR'pos
  obtain ⟨K3, hK3, x0m, hMS⟩ := Conjectures.Goldbach.KcOmegaMertensSmooth R' hR'pos
  refine ⟨1, one_pos, 80 * (K3 + K4), by nlinarith, ?_⟩
  intro η hη0 hη1 lam _ _
  refine ⟨4, le_rfl, fun Bs _ ε hε => ?_⟩
  set κ : ℝ := R * Real.log (2 * R + 1) with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg hR.le (Real.log_nonneg (by linarith))
  obtain ⟨N1, hN1⟩ := Hstar_lower R hR
  have hC2 := C2_pos
  obtain ⟨N2, hN2⟩ := oterm R (κ + 2) (ε * (2 * C2)) hR (by linarith) (by positivity)
  have hτ : 0 < 1 - R / R' := by
    rw [sub_pos, div_lt_one hR'pos]; exact hRR'
  obtain ⟨N3, hN3⟩ := sN_small (1 - R / R') hτ
  refine ⟨max (max N1 N2) (max N3 (max ⌈max x0u x0m⌉₊ (max ⌈1 / η ^ 2⌉₊ ⌈Real.exp 4⌉₊))),
    fun N hN flat hdiv j hj1 hjR => ?_⟩
  have hNN1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNN2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNN3 : N3 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNx : ⌈max x0u x0m⌉₊ ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  have hNη : ⌈1 / η ^ 2⌉₊ ≤ N := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hN
  have hNe : ⌈Real.exp 4⌉₊ ≤ N := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hN
  have hxR : max x0u x0m ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hNx)
  have hNe' : Real.exp 4 ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hNe)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hNe'
  have hL4 : 4 ≤ Real.log (N : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hNe'; rwa [Real.log_exp] at this
  obtain ⟨hL21, hHlow⟩ := hN1 N hNN1
  obtain ⟨_, hsN, _⟩ := hN3 N hNN3
  -- the indices
  set r' : ℕ := j - 1 - varpi N with hr'
  have hvarpi : (if Even (N : ℤ) then 0 else 1 : ℕ) = varpi N := by
    simp only [varpi, Int.even_natCast]
  have hv1 : varpi N ≤ 1 := by unfold varpi; split_ifs <;> omega
  have hr'1 : 1 ≤ r' := hj1
  have hj2 : 2 ≤ j := by omega
  have hjr : j - 1 = r' + varpi N := by omega
  have hr'R : (r' : ℝ) ≤ R * Real.log (Real.log (N : ℝ)) := by
    have h := hjR
    have hc : ((r' : ℕ) : ℝ) = (j : ℝ) - 1 - (varpi N : ℝ) := by
      rw [hr']; push_cast [show 1 + varpi N ≤ j by omega, Nat.sub_sub]; ring
    rw [hc]; exact h
  -- `r' ≤ R' m`
  have hr'm : (r' : ℝ) ≤ R' * (Real.log (Real.log (N : ℝ)) -
      ∑ p ∈ (Int.natAbs (N : ℤ)).primeFactors.filter (fun p => 2 < p), 1/(p:ℝ)) := by
    have hs : (∑ p ∈ (Int.natAbs (N : ℤ)).primeFactors.filter (fun p => 2 < p), 1/(p:ℝ)) = sN N := by
      simp only [sN, Int.natAbs_natCast]
    rw [hs]
    have h1 : R' * (Real.log (Real.log (N : ℝ)) - sN N) ≥
        R' * (Real.log (Real.log (N : ℝ)) - (1 - R / R') * Real.log (Real.log (N : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith only [hsN]) hR'pos.le
    have h2 : R' * (Real.log (Real.log (N : ℝ)) - (1 - R / R') * Real.log (Real.log (N : ℝ))) =
        R * Real.log (Real.log (N : ℝ)) := by field_simp; ring
    linarith only [hr'R, h1, h2]
  have hb0 : (N : ℤ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by rintro rfl; simp at hNpos)
  have hbx : ((Int.natAbs (N : ℤ) : ℕ) : ℝ) ≤ (N : ℝ) := by simp
  have hflat' : flat = true ∨ ∀ p : ℕ, Nat.Prime p → (p:ℝ) ≤ R' → (p:ℤ) ∣ (N:ℤ) := by
    rcases hdiv with h | h
    · exact Or.inl h
    · exact Or.inr fun p hp hpR => Int.natCast_dvd_natCast.mpr (h p hp (prime_le_R hp hpR))
  -- `X1 = η N`
  have hηN : (N : ℝ) ^ (1/2:ℝ) ≤ η * N := by
    have h1 : 1 / η ^ 2 ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hNη)
    have hs : (N : ℝ) ^ (1/2:ℝ) = Real.sqrt N := (Real.sqrt_eq_rpow _).symm
    rw [hs]
    have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
    have hsp : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
    have h2 : 1 ≤ η ^ 2 * N := by
      rw [div_le_iff₀ (by positivity)] at h1; linarith only [h1]
    have h3 : 1 ≤ η * Real.sqrt N := by
      have hsq2 : (η * Real.sqrt N) ^ 2 = η ^ 2 * N := by rw [mul_pow, Real.sq_sqrt hNpos.le]
      have hpos : 0 ≤ η * Real.sqrt N := by positivity
      nlinarith only [h2, hsq2, hpos]
    nlinarith only [h3, hsq, hsp]
  have hηN3 : η * (N : ℝ) ≤ 3 * N := by nlinarith only [hη1, hNpos]
  have hu0 : (2 : ℝ) ≤ Real.log (N : ℝ) ^ (1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by linarith only [hL4])]; linarith only [hL4]
  obtain ⟨A1, -⟩ := hSU (N : ℝ) (le_trans (le_max_left _ _) hxR) (N : ℤ) hb0 hbx (-1) (Or.inr rfl)
    r' hr'm (η * N) 2 hηN hηN3 le_rfl hu0 flat hflat' (fun _ => True)
  have hH := hHlow r' hr'1 hr'R
  have hsN' : (∑ p ∈ (Int.natAbs (N : ℤ)).primeFactors.filter (fun p => 2 < p), 1/(p:ℝ)) = sN N := by
    simp only [sN, Int.natAbs_natCast]
  have hτ1 : 1 - R / R' < 1 := by have hdivpos : 0 < R / R' := div_pos hR hR'pos; linarith only [hdivpos]
  have hm0 : 0 ≤ Real.log (Real.log (N : ℝ)) -
      ∑ p ∈ (Int.natAbs (N : ℤ)).primeFactors.filter (fun p => 2 < p), 1/(p:ℝ) := by
    rw [hsN']; nlinarith only [hsN, hL21, hτ1]
  have hSS0 : 0 ≤ 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1) *
        ∏ p ∈ (Int.natAbs (N : ℤ)).primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2) := by
    have := Sstar_nonneg N
    simpa only [Sstar, C2, Int.natAbs_natCast] using this
  have hxm : x0m ≤ (N : ℝ) := le_trans (le_max_right _ _) hxR
  have hjj : r' + (if Even (N : ℤ) then 0 else 1) + 1 = j := by rw [hvarpi]; omega
  have hjR2 : (j : ℝ) ≤ R * Real.log (Real.log (N : ℝ)) + 2 := by
    have hjeq : (j : ℝ) = (r' : ℝ) + (varpi N : ℝ) + 1 := by
      have h := hjr; norm_cast; omega
    have hv : (varpi N : ℝ) ≤ 1 := by exact_mod_cast hv1
    linarith only [hjeq, hr'R, hv]
  refine u4_arith ?_ A1 ?_ ?_ (Hstar_eq N r') hSS0 hNpos.le
    (div_nonneg (pow_nonneg hm0 _) (by positivity)) hη0.le (by linarith only [hK4])
  · -- the primes of case (4) inject into the pairs `(e, q)` with `e q ≤ η N`
    exact_mod_cast Finset.card_le_card_of_injOn (fun p => (cofE N p, Pplus (N - p)))
      (by
        intro p hp
        rw [Finset.mem_coe] at hp
        obtain ⟨hpP, hb4⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpN, hpp, he1, hqp, heq, hle, hΩ, hsq⟩ := pair_spec hpP hj2
        have hb4' : (1 - η) * (N : ℝ) < (p : ℝ) := hb4
        have hnR : ((N - p : ℕ) : ℝ) = (N : ℝ) - (p : ℝ) := by rw [Nat.cast_sub hpN.le]
        have heqR : (cofE N p : ℝ) * (Pplus (N - p) : ℝ) = (N : ℝ) - (p : ℝ) := by
          rw [← hnR]; exact_mod_cast heq
        have hq1 : (1 : ℝ) ≤ (Pplus (N - p) : ℝ) := by exact_mod_cast hqp.one_lt.le
        have he1R : (1 : ℝ) ≤ (cofE N p : ℝ) := by exact_mod_cast he1
        have hprod : (cofE N p : ℝ) * (Pplus (N - p) : ℝ) ≤ η * N := by rw [heqR]; linarith only [hb4']
        have heX : (cofE N p : ℝ) ≤ η * N := by nlinarith only [hprod, hq1, he1R]
        have hqX : (Pplus (N - p) : ℝ) ≤ η * N := by nlinarith only [hprod, hq1, he1R]
        have hz : (N : ℤ) + -1 * ((cofE N p : ℕ) : ℤ) * ((Pplus (N - p) : ℕ) : ℤ) = (p : ℤ) := by
          have h := congrArg (fun t : ℕ => (t : ℤ)) heq
          push_cast [Nat.cast_sub hpN.le] at h
          linarith only [h]
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        refine ⟨⟨Nat.lt_succ_of_le (Nat.le_floor heX), Nat.lt_succ_of_le (Nat.le_floor hqX)⟩,
          he1, hqp, Finset.sup_le hle, ?_, ?_, trivial, trivial, ?_, ?_⟩
        · push_cast; exact hprod
        · rw [hΩ]; unfold varpi at hjr; exact hjr
        · intro hf; rw [heq]; exact hsq hf
        · have hz' : (N : ℤ) + Int.negSucc 0 * (cofE N p : ℤ) * (Pplus (N - p) : ℤ) = (p : ℤ) := hz
          rw [hz', Int.toNat_natCast]; exact hpp)
      (by
        intro p1 hp1 p2 hp2 h
        rw [Finset.mem_coe] at hp1 hp2
        obtain ⟨hp1N, -, -, -, heq1, -⟩ := pair_spec (Finset.mem_filter.mp hp1).1 hj2
        obtain ⟨hp2N, -, -, -, heq2, -⟩ := pair_spec (Finset.mem_filter.mp hp2).1 hj2
        simp only [Prod.mk.injEq] at h
        rw [h.1, h.2] at heq1
        omega)
  · -- Lemma 11.5(a)
    have hN1R : (1 : ℝ) ≤ (N : ℝ) := by linarith only [hNe', Real.add_one_le_exp (4:ℝ)]
    cases flat
    · simp only [Bool.false_eq_true, if_false]
      have hdZ : ∀ p : ℕ, Nat.Prime p → (p:ℝ) ≤ R' → (p:ℤ) ∣ (N:ℤ) := by
        rcases hflat' with h | h
        · exact absurd h (by decide)
        · exact h
      obtain ⟨_, _, _, hgen⟩ := hMS (N : ℝ) hxm (N : ℤ) hb0 hbx r' hr'm
      have hw0 : ∀ d : ℕ, 0 ≤ (if Nat.Coprime d (Int.natAbs (N : ℤ)) ∧ Even ((N : ℤ) * (d : ℤ))
          then SieveUnifAux.rho d else 0) := by
        intro d; split_ifs
        · exact SieveUnifAux.rho_nonneg d
        · exact le_rfl
      exact le_trans (Mx_le_D (N : ℝ) hN1R (r' + if Even (N : ℤ) then 0 else 1) _ hw0) (hgen hdZ).1
    · simp only [if_true]
      obtain ⟨hD1, _⟩ := hMS (N : ℝ) hxm (N : ℤ) hb0 hbx r' hr'm
      have hw0 : ∀ d : ℕ, 0 ≤ (if Squarefree d then (1 : ℝ) else 0) *
          (if Nat.Coprime d (Int.natAbs (N : ℤ)) ∧ Even ((N : ℤ) * (d : ℤ))
            then SieveUnifAux.rho d else 0) := by
        intro d; apply mul_nonneg
        · split_ifs <;> norm_num
        · split_ifs
          · exact SieveUnifAux.rho_nonneg d
          · exact le_rfl
      exact le_trans (Mx_le_D (N : ℝ) hN1R (r' + if Even (N : ℤ) then 0 else 1) _ hw0) hD1
  · -- the term `2 j (η N)^(1 - 1/j)`
    rw [hjj]
    have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    have hexp0 : 0 ≤ 1 - 1 / (j : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith only [hj1R])]; exact hj1R
    have hO := hN2 N hNN2 j (by omega) hjR2
    have hstep : (η * (N : ℝ)) ^ (1 - 1 / (j : ℝ)) ≤ (N : ℝ) ^ (1 - 1 / (j : ℝ)) :=
      Real.rpow_le_rpow (by positivity) (by nlinarith only [hη1, hNpos]) hexp0
    have hκe : -(κ + 2) = -(R * Real.log (2 * R + 1)) - 2 := by rw [hκ]; ring
    rw [hκe] at hO
    calc 2 * (j : ℝ) * (η * (N : ℝ)) ^ (1 - 1 / (j : ℝ))
        ≤ 2 * (j : ℝ) * (N : ℝ) ^ (1 - 1 / (j : ℝ)) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ ≤ ε * (2 * C2) * (N : ℝ) * Real.log (N : ℝ) ^ (-(R * Real.log (2 * R + 1)) - 2) := hO
      _ = ε * (2 * C2 * (N : ℝ) * Real.log (N : ℝ) ^ (-(R * Real.log (2 * R + 1)) - 2)) := by ring
      _ ≤ ε * Hstar N r' := mul_le_mul_of_nonneg_left hH hε.le

/-! ## Case (5) -/

lemma u5_arith {c Y SS N L MX TT K3 K4 H ε η : ℝ}
    (h1 : c ≤ 5 * η * (SS * N / L ^ 2) * Y)
    (h2 : Y ≤ 2 ^ 2 * MX + K4 * 2 ^ 2 * Real.exp (-2) * TT)
    (h3 : MX ≤ K3 * TT) (h5 : H = SS * N / L ^ 2 * TT)
    (hSS : 0 ≤ SS) (hN : 0 ≤ N) (hTT : 0 ≤ TT) (hη : 0 ≤ η) (hK4 : 0 ≤ K4) (hε : 0 ≤ ε) :
    c ≤ (20 * (K3 + K4) * η + ε) * H := by
  set A : ℝ := SS * N / L ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  have he : Real.exp (-2) ≤ 1 := by
    have := Real.exp_le_exp.mpr (show (-2:ℝ) ≤ 0 by norm_num); rwa [Real.exp_zero] at this
  have hin : Y ≤ 4 * (K3 + K4) * TT := by
    have : K4 * Real.exp (-2) * TT ≤ K4 * TT := by
      have := mul_le_mul_of_nonneg_left he hK4
      nlinarith
    nlinarith
  have h5A : 0 ≤ 5 * η * A := by positivity
  have := mul_le_mul_of_nonneg_left hin h5A
  have hH0 : 0 ≤ H := by rw [h5]; positivity
  have hH : (20 * (K3 + K4) * η + ε) * H = 5 * η * A * (4 * (K3 + K4) * TT) + ε * H := by
    rw [h5]; ring
  rw [hH]
  have : 0 ≤ ε * H := mul_nonneg hε hH0
  linarith

lemma u5_core (N r j : ℕ) (η lam lam0 Xm : ℝ) (B k : ℕ) (flat : Bool) (hN : 1 ≤ (N : ℝ))
    (hXm : 1 < Xm) (hNlam : Xm ≤ (N : ℝ) ^ lam)
    (w : ℕ → ℝ) (hw0 : ∀ e, 0 ≤ w e)
    (hw : ∀ e : ℕ, Nat.Coprime e N → Even (N * e) → (flat = true → Squarefree e) →
      w e = SieveUnifAux.rho e)
    (SS : ℝ) (hSS : 0 ≤ SS) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hsieve : ∀ e : ℕ, 1 ≤ e → Nat.Coprime e N → Even (N * e) → Xm ≤ (N : ℝ) / (e : ℝ) →
      (((Finset.Ioc (Nat.floor ((1 - η) * ((N : ℝ) / (e : ℝ)))) (Nat.floor ((N : ℝ) / (e : ℝ)))).filter
        (fun q => Nat.Prime q ∧ Nat.Prime (Int.toNat ((N : ℤ) + (-1) * (e : ℤ) * (q : ℤ))))).card : ℝ) ≤
        (4 + 1) * SS * SieveUnifAux.rho e * (η * ((N : ℝ) / (e : ℝ))) / Real.log ((N : ℝ) / (e : ℝ)) ^ 2)
    (hj : 2 ≤ j) (hr : r = j - 1) :
    (((Pset flat j N).filter (fun p => bad5 flat η lam lam0 B k N j p)).card : ℝ) ≤
      5 * η * (SS * N / Real.log (N : ℝ) ^ 2) * SieveUnifAux.ysum (N : ℝ) r (fun _ => True) w 1 := by
  classical
  set L := Real.log (N : ℝ) with hL
  have hNpos : (0 : ℝ) < N := by linarith
  have hLnn : 0 ≤ L := Real.log_nonneg hN
  let Econd : ℕ → Prop := fun e => 1 ≤ e ∧ ArithmeticFunction.cardFactors e = r ∧
    (e : ℝ) * ((e.primeFactors.sup id : ℕ) : ℝ) ≤ N ∧ Nat.Coprime e N ∧ Even (N * e) ∧
    Xm ≤ (N : ℝ) / (e : ℝ) ∧ (flat = true → Squarefree e)
  let Eset : Finset ℕ := (Finset.range (N + 1)).filter Econd
  let Q : ℕ → Finset ℕ := fun e => (Finset.Ioc (Nat.floor ((1 - η) * ((N : ℝ) / (e : ℝ))))
    (Nat.floor ((N : ℝ) / (e : ℝ)))).filter
      (fun q => Nat.Prime q ∧ Nat.Prime (Int.toNat ((N : ℤ) + (-1) * (e : ℤ) * (q : ℤ))))
  -- Step A: every prime of case (5) is `N - e q` with `e ∈ Eset`, `q ∈ Q e`
  have hsub : (Pset flat j N).filter (fun p => bad5 flat η lam lam0 B k N j p) ⊆
      Eset.biUnion (fun e => (Q e).image (fun q => N - e * q)) := by
    intro p hp
    obtain ⟨hpP, hb5⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpη, hqlam, hcop, hev⟩ := hb5
    obtain ⟨hpN, hpp, he1, hqp, heq, hle, hΩ, hsq⟩ := pair_spec hpP hj
    set e := cofE N p
    set q := Pplus (N - p)
    have hnR : ((N - p : ℕ) : ℝ) = (N : ℝ) - (p : ℝ) := by rw [Nat.cast_sub hpN.le]
    have heqR : (e : ℝ) * (q : ℝ) = (N : ℝ) - (p : ℝ) := by
      rw [← hnR, ← heq]; push_cast; ring
    have he1R : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
    have hepos : (0 : ℝ) < (e : ℝ) := by linarith
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hqNe : (q : ℝ) ≤ (N : ℝ) / (e : ℝ) := by
      rw [le_div_iff₀ hepos]; nlinarith
    have hXmq : Xm ≤ (N : ℝ) / (e : ℝ) := le_trans hNlam (le_trans hqlam.le hqNe)
    have hsupR : (e : ℝ) * ((e.primeFactors.sup id : ℕ) : ℝ) ≤ N := by
      have h1 : ((e.primeFactors.sup id : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Finset.sup_le hle
      nlinarith
    have heN : e ≤ N := by
      have : (e : ℝ) ≤ N := by
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.one_lt.le
        nlinarith
      exact_mod_cast this
    have hz : (N : ℤ) + -1 * ((e : ℕ) : ℤ) * ((q : ℕ) : ℤ) = (p : ℤ) := by
      have h := congrArg (fun t : ℕ => (t : ℤ)) heq
      push_cast [Nat.cast_sub hpN.le] at h
      linarith
    rw [Finset.mem_biUnion]
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le heN),
      he1, by rw [hΩ, hr], hsupR, hcop, hev, hXmq, fun hf => ?_⟩, ?_⟩
    · have := hsq hf; rw [← heq] at this; exact this.of_mul_left
    · rw [Finset.mem_image]
      refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, Nat.le_floor hqNe⟩, hqp, ?_⟩, ?_⟩
      · have h1η : 0 ≤ 1 - η := by linarith
        rw [Nat.floor_lt (by positivity)]
        rw [mul_div_assoc', div_lt_iff₀ hepos]
        nlinarith
      · rw [hz, Int.toNat_natCast]; exact hpp
      · omega
  -- Step B, C
  have hcard : (((Pset flat j N).filter (fun p => bad5 flat η lam lam0 B k N j p)).card : ℝ) ≤
      ∑ e ∈ Eset, ((Q e).card : ℝ) := by
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∑ e ∈ Eset, ((Q e).image (fun q => N - e * q)).card ≤ ∑ e ∈ Eset, (Q e).card :=
      Finset.sum_le_sum fun e _ => Finset.card_image_le
    exact_mod_cast h1.trans h2
  let term : ℕ → ℝ := fun e => w e * (L / Real.log ((N : ℝ) / (e : ℝ))) ^ 2 / (e : ℝ)
  have hterm : ∀ e ∈ Eset, ((Q e).card : ℝ) ≤ 5 * η * (SS * N / L ^ 2) * term e := by
    intro e he
    obtain ⟨_, he1, _, _, hcop, hev, hXme, hsqe⟩ := Finset.mem_filter.mp he
    have he1R : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
    have hepos : (0 : ℝ) < (e : ℝ) := by linarith
    have hlg : 0 < Real.log ((N : ℝ) / (e : ℝ)) := Real.log_pos (by linarith)
    have h1 := hsieve e he1 hcop hev hXme
    have hL0 : 0 < L := by
      have : Real.log ((N : ℝ) / (e : ℝ)) ≤ L := by
        rw [hL]; apply Real.log_le_log (by positivity)
        rw [div_le_iff₀ hepos]; nlinarith
      linarith
    have heq : (4 + 1) * SS * SieveUnifAux.rho e * (η * ((N : ℝ) / (e : ℝ))) /
        Real.log ((N : ℝ) / (e : ℝ)) ^ 2 = 5 * η * (SS * N / L ^ 2) * term e := by
      simp only [term]
      rw [hw e hcop hev hsqe]
      field_simp
      ring
    linarith
  -- Step D
  have hysum : ∑ e ∈ Eset, term e ≤ SieveUnifAux.ysum (N : ℝ) r (fun _ => True) w 1 := by
    unfold SieveUnifAux.ysum
    rw [Nat.floor_natCast, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro e _
    by_cases hc : Econd e
    · have ⟨he1, hΩ, hsupR, _, _, hXme, _⟩ := hc
      have he1R : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
      have hepos : (0 : ℝ) < (e : ℝ) := by linarith
      have hlg : 0 < Real.log ((N : ℝ) / (e : ℝ)) := Real.log_pos (by linarith)
      have hv : 1 ≤ Real.log (N : ℝ) / Real.log ((N : ℝ) / (e : ℝ)) := by
        rw [one_le_div hlg]
        apply Real.log_le_log (by positivity)
        rw [div_le_iff₀ hepos]; nlinarith
      rw [if_pos hc, if_pos ⟨he1, trivial, hΩ, hsupR, hv⟩]
    · rw [if_neg hc]
      split_ifs
      · exact div_nonneg (mul_nonneg (hw0 e) (sq_nonneg _)) (Nat.cast_nonneg e)
      · exact le_rfl
  have hfac : 0 ≤ 5 * η * (SS * N / L ^ 2) := by positivity
  calc _ ≤ ∑ e ∈ Eset, ((Q e).card : ℝ) := hcard
    _ ≤ ∑ e ∈ Eset, 5 * η * (SS * N / L ^ 2) * term e := Finset.sum_le_sum hterm
    _ = 5 * η * (SS * N / L ^ 2) * ∑ e ∈ Eset, term e := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hysum hfac

set_option maxHeartbeats 1000000 in
theorem u5_proof : U5Stmt := by
  intro R hR k _
  set R' : ℝ := (R + (pR R : ℝ)) / 2 with hR'
  have hRR' : R < R' := by have := lt_pR R; rw [hR']; linarith
  have hR'pos : 0 < R' := by linarith
  obtain ⟨K4, hK4, x0w, hWT⟩ := Conjectures.Goldbach.KcOmegaWeightTail R' hR'pos
  obtain ⟨K3, hK3, x0m, hMS⟩ := Conjectures.Goldbach.KcOmegaMertensSmooth R' hR'pos
  refine ⟨1, one_pos, 20 * (K3 + K4), by nlinarith, ?_⟩
  intro η hη0 hη1 lam hlam0 _
  obtain ⟨X0, hX0⟩ := KcSatheTarget.sieve_interval η hη0 (by linarith) 1 one_pos
  refine ⟨4, le_rfl, fun Bs _ ε hε => ?_⟩
  have hτ : 0 < 1 - R / R' := by
    rw [sub_pos, div_lt_one hR'pos]; exact hRR'
  obtain ⟨N3, hN3⟩ := sN_small (1 - R / R') hτ
  set Xm : ℝ := max X0 2 with hXm
  refine ⟨max N3 (max ⌈max x0w x0m⌉₊ (max ⌈Xm ^ (1 / lam)⌉₊ ⌈Real.exp 4⌉₊)),
    fun N hN flat hdiv j hj1 hjR => ?_⟩
  have hNN3 : N3 ≤ N := le_trans (le_max_left _ _) hN
  have hNx : ⌈max x0w x0m⌉₊ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNl : ⌈Xm ^ (1 / lam)⌉₊ ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  have hNe : ⌈Real.exp 4⌉₊ ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  have hxR : max x0w x0m ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hNx)
  have hNe' : Real.exp 4 ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hNe)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hNe'
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by linarith only [hNe', Real.add_one_le_exp (4:ℝ)]
  have hL4 : 4 ≤ Real.log (N : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hNe'; rwa [Real.log_exp] at this
  have hLpos : 0 < Real.log (N : ℝ) := by linarith only [hL4]
  -- `N^λ ≥ max X0 2`
  have hXm2 : 2 ≤ Xm := le_max_right _ _
  have hNlam : Xm ≤ (N : ℝ) ^ lam := by
    have h1 : Xm ^ (1 / lam) ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hNl)
    have h2 := Real.rpow_le_rpow (by positivity) h1 hlam0.le
    rwa [← Real.rpow_mul (by linarith only [hXm2]), one_div, inv_mul_cancel₀ hlam0.ne', Real.rpow_one] at h2
  obtain ⟨_, hsN, _⟩ := hN3 N hNN3
  set r' : ℕ := j - 1 - varpi N with hr'
  have hvarpi : (if Even (N : ℤ) then 0 else 1 : ℕ) = varpi N := by
    simp only [varpi, Int.even_natCast]
  have hr'1 : 1 ≤ r' := hj1
  have hj2 : 2 ≤ j := by omega
  have hr'R : (r' : ℝ) ≤ R * Real.log (Real.log (N : ℝ)) := by
    have h := hjR
    have hc : ((r' : ℕ) : ℝ) = (j : ℝ) - 1 - (varpi N : ℝ) := by
      rw [hr']; push_cast [show 1 + varpi N ≤ j by omega, Nat.sub_sub]; ring
    rw [hc]; exact h
  have hsN' : (∑ p ∈ (Int.natAbs (N : ℤ)).primeFactors.filter (fun p => 2 < p), 1/(p:ℝ)) = sN N := by
    simp only [sN, Int.natAbs_natCast]
  have hr'm : (r' : ℝ) ≤ R' * (Real.log (Real.log (N : ℝ)) -
      ∑ p ∈ (Int.natAbs (N : ℤ)).primeFactors.filter (fun p => 2 < p), 1/(p:ℝ)) := by
    rw [hsN']
    have h1 : R' * (Real.log (Real.log (N : ℝ)) - sN N) ≥
        R' * (Real.log (Real.log (N : ℝ)) - (1 - R / R') * Real.log (Real.log (N : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith only [hsN]) hR'pos.le
    have h2 : R' * (Real.log (Real.log (N : ℝ)) - (1 - R / R') * Real.log (Real.log (N : ℝ))) =
        R * Real.log (Real.log (N : ℝ)) := by field_simp; ring
    linarith only [hr'R, h1, h2]
  have hL21 : 1 ≤ Real.log (Real.log (N : ℝ)) := by
    rw [Real.le_log_iff_exp_le hLpos]
    have h1 := Real.exp_one_lt_d9
    linarith only [hL4, h1]
  have hτ1 : 1 - R / R' < 1 := by have hdivpos : 0 < R / R' := div_pos hR hR'pos; linarith only [hdivpos]
  have hm0 : 0 ≤ Real.log (Real.log (N : ℝ)) -
      ∑ p ∈ (Int.natAbs (N : ℤ)).primeFactors.filter (fun p => 2 < p), 1/(p:ℝ) := by
    rw [hsN']; nlinarith only [hsN, hL21, hτ1]
  have hSS0 : 0 ≤ 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1) *
        ∏ p ∈ (Int.natAbs (N : ℤ)).primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2) := by
    have := Sstar_nonneg N
    simpa only [Sstar, C2, Int.natAbs_natCast] using this
  have hb0 : (N : ℤ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by rintro rfl; simp at hNpos)
  have hbx : ((Int.natAbs (N : ℤ) : ℕ) : ℝ) ≤ (N : ℝ) := by simp
  have hxm : x0m ≤ (N : ℝ) := le_trans (le_max_right _ _) hxR
  have hxw : x0w ≤ (N : ℝ) := le_trans (le_max_left _ _) hxR
  have hN12 : (N : ℝ) ^ (1/2:ℝ) ≤ (N : ℝ) := by
    calc (N : ℝ) ^ (1/2:ℝ) ≤ (N : ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)
      _ = N := Real.rpow_one _
  have hu0 : (2 : ℝ) ≤ Real.log (N : ℝ) ^ (1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by linarith only [hL4])]; linarith only [hL4]
  have hdivZ : flat = false → ∀ p : ℕ, Nat.Prime p → (p:ℝ) ≤ R' → (p:ℤ) ∣ (N:ℤ) := by
    intro hf p hp hpR
    rcases hdiv with h | h
    · rw [hf] at h; exact absurd h (by decide)
    · exact Int.natCast_dvd_natCast.mpr (h p hp (prime_le_R hp hpR))
  obtain ⟨⟨_, hWfl⟩, hWgen⟩ := hWT (N : ℝ) hxw (N : ℤ) hb0 hbx r' hr'm (N : ℝ) 2 hN12 (by linarith only [hNpos])
    le_rfl hu0 (fun _ => True) 2 (Or.inr rfl)
  have hjr : r' + (if Even (N : ℤ) then 0 else 1) = j - 1 := by rw [hvarpi]; omega
  have hTT : 0 ≤ (Real.log (Real.log (N : ℝ)) -
      ∑ p ∈ (Int.natAbs (N : ℤ)).primeFactors.filter (fun p => 2 < p), 1/(p:ℝ)) ^ r' /
        (Nat.factorial r' : ℝ) := div_nonneg (pow_nonneg hm0 _) (by positivity)
  have hsieve : ∀ e : ℕ, 1 ≤ e → Nat.Coprime e N → Even (N * e) → Xm ≤ (N : ℝ) / (e : ℝ) →
      (((Finset.Ioc (Nat.floor ((1 - η) * ((N : ℝ) / (e : ℝ)))) (Nat.floor ((N : ℝ) / (e : ℝ)))).filter
        (fun q => Nat.Prime q ∧ Nat.Prime (Int.toNat ((N : ℤ) + (-1) * (e : ℤ) * (q : ℤ))))).card : ℝ) ≤
        (4 + 1) * (2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1) *
          ∏ p ∈ (Int.natAbs (N : ℤ)).primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)) *
          SieveUnifAux.rho e * (η * ((N : ℝ) / (e : ℝ))) / Real.log ((N : ℝ) / (e : ℝ)) ^ 2 := by
    intro e he1 hcop hev hXe
    have hX : X0 ≤ (N : ℝ) / (e : ℝ) := le_trans (le_max_left _ _) hXe
    have hcop' : Nat.Coprime e (Int.natAbs (N : ℤ)) := by simpa using hcop
    have hev' : Even ((N : ℤ) * (e : ℤ)) := by exact_mod_cast hev
    exact hX0 ((N : ℝ) / (e : ℝ)) hX e (N : ℤ) (-1) he1 hb0 hcop' hev' (Or.inr rfl)
  have hMX : ∀ (w : ℕ → ℝ), (∀ d, 0 ≤ w d) →
      (∑ d ∈ (Finset.range (Nat.floor (((3 : ℝ) * N) ^ (((r' + (if Even (N : ℤ) then 0 else 1) : ℕ)) : ℝ)) + 1)).filter
          (fun e : ℕ => ∀ p ∈ e.primeFactors, ((p : ℕ) : ℝ) ≤ (N : ℝ)),
        if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = r' + (if Even (N : ℤ) then 0 else 1)
        then w d / (d : ℝ) else 0) ≤ K3 * ((Real.log (Real.log (N : ℝ)) -
          ∑ p ∈ (Int.natAbs (N : ℤ)).primeFactors.filter (fun p => 2 < p), 1/(p:ℝ)) ^ r' /
            (Nat.factorial r' : ℝ)) →
      (∑ d ∈ Finset.range (Nat.floor ((N : ℝ) ^ (((r' + (if Even (N : ℤ) then 0 else 1) : ℕ)) : ℝ)) + 1),
        if 1 ≤ d ∧ (fun _ => True) d ∧ ArithmeticFunction.cardFactors d = r' + (if Even (N : ℤ) then 0 else 1) ∧
          (∀ p ∈ d.primeFactors, ((p : ℕ) : ℝ) ≤ (N : ℝ)) then w d / (d : ℝ) else 0) ≤
        K3 * ((Real.log (Real.log (N : ℝ)) -
          ∑ p ∈ (Int.natAbs (N : ℤ)).primeFactors.filter (fun p => 2 < p), 1/(p:ℝ)) ^ r' /
            (Nat.factorial r' : ℝ)) := by
    intro w hw h
    exact le_trans (Mx_le_D (N : ℝ) hN1R (r' + if Even (N : ℤ) then 0 else 1) w hw) h
  have hrho_nn := SieveUnifAux.rho_nonneg
  cases flat
  · have hdZ := hdivZ rfl
    obtain ⟨_, _, _, hgen⟩ := hMS (N : ℝ) hxm (N : ℤ) hb0 hbx r' hr'm
    have hw0 : ∀ d, 0 ≤ (if Nat.Coprime d (Int.natAbs (N : ℤ)) ∧ Even ((N : ℤ) * (d : ℤ))
        then SieveUnifAux.rho d else 0) := by
      intro d; split_ifs
      · exact hrho_nn d
      · exact le_rfl
    refine u5_arith (u5_core N _ j η lam (lam0Of Bs N) Xm (BOf Bs N) k false hN1R (by linarith only [hXm2]) hNlam
      _ hw0 ?_ _ hSS0 hη0.le (by linarith only [hη1]) hsieve hj2 hjr) (hWgen hdZ).2
      (by convert hMX _ hw0 (hgen hdZ).1; rfl) (Hstar_eq N r') hSS0 hNpos.le hTT hη0.le (by linarith only [hK4]) hε.le
    intro e hcop hev _
    have h1 : Nat.Coprime e (Int.natAbs (N : ℤ)) := by simpa using hcop
    have h2 : Even ((N : ℤ) * (e : ℤ)) := by exact_mod_cast hev
    rw [if_pos ⟨h1, h2⟩]
  · obtain ⟨hD1, _⟩ := hMS (N : ℝ) hxm (N : ℤ) hb0 hbx r' hr'm
    have hw0 : ∀ d, 0 ≤ (if Squarefree d then (1 : ℝ) else 0) *
        (if Nat.Coprime d (Int.natAbs (N : ℤ)) ∧ Even ((N : ℤ) * (d : ℤ))
          then SieveUnifAux.rho d else 0) := by
      intro d
      apply mul_nonneg
      · split_ifs <;> norm_num
      · split_ifs
        · exact hrho_nn d
        · exact le_rfl
    refine u5_arith (u5_core N _ j η lam (lam0Of Bs N) Xm (BOf Bs N) k true hN1R (by linarith only [hXm2]) hNlam
      _ hw0 ?_ _ hSS0 hη0.le (by linarith only [hη1]) hsieve hj2 hjr) hWfl
      (by convert hMX _ hw0 hD1; rfl) (Hstar_eq N r') hSS0 hNpos.le hTT hη0.le (by linarith only [hK4]) hε.le
    intro e hcop hev hsq
    have h1 : Nat.Coprime e (Int.natAbs (N : ℤ)) := by simpa using hcop
    have h2 : Even ((N : ℤ) * (e : ℤ)) := by exact_mod_cast hev
    rw [if_pos (hsq rfl), if_pos ⟨h1, h2⟩, one_mul]

end

end KOD

end U1110

end KcSatheTarget
