import Mathlib
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.Major.MeanVal
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Arith
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Decomp
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.F.Lem41
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.Common

/-!
# Proof of `Prop33XStmt` (Major-arc bound for size-x shifts)

Proves `Prop33XStmt`: uniformly for `0 < |N| <= M₁ M₂ / 250`,
`‖QmajYX ...‖ <= C₃ * VmassX^2 * (M₁ * M₂) * Y * (log x)^(-E)`.
-/

noncomputable section

open scoped BigOperators
open Finset Complex MeasureTheory

namespace KcShift148.Major

open KcShiftTII KcShiftTII.HB
open Classical

/-! ## `QmajYX` as an integral over `majorArcs` -/

/-- Six-variable integrand `GθX` over `AYX`. -/
def GθX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (h : ℕ → ℂ)
    (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y : ℕ) (θ : ℝ) : ℂ :=
  ∑ a ∈ AYX x N k lam Y, ∑ b ∈ AYX x N k lam Y, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
    ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * star (h b) *
      α m * star (α r) * β n * star (β s) *
      kerθ N ψ Y θ ((b : ℤ) * m * n - (a : ℤ) * r * s) a b

lemma QmajYX_eq_int (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y : ℕ) :
    QmajYX x N k lam η ψ A₀ h I₁ I₂ α β Y =
      ∫ θ in majorArcs (Real.log x) A₀ Y, GθX x N k lam η ψ h I₁ I₂ α β Y θ := by
  have hM : majorArcs (Real.log x) A₀ Y ⊆ Set.Icc 0 1 := fun θ hθ => ⟨hθ.1, hθ.2.1⟩
  have hc := continuous_kerθ N ψ Y
  symm
  unfold GθX QmajYX
  rw [integral_finsetSum _ (fun i _ => integrable_of_cont hM (by
    repeat (first | exact continuous_const.mul (hc _ _ _) |
      refine continuous_finsetSum _ fun _ _ => ?_)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun i _ => integrable_of_cont hM (by
    repeat (first | exact continuous_const.mul (hc _ _ _) |
      refine continuous_finsetSum _ fun _ _ => ?_)))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ (fun i _ => integrable_of_cont hM (by
    repeat (first | exact continuous_const.mul (hc _ _ _) |
      refine continuous_finsetSum _ fun _ _ => ?_)))]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum _ (fun i _ => integrable_of_cont hM (by
    repeat (first | exact continuous_const.mul (hc _ _ _) |
      refine continuous_finsetSum _ fun _ _ => ?_)))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_finsetSum _ (fun i _ => integrable_of_cont hM (by
    repeat (first | exact continuous_const.mul (hc _ _ _) |
      refine continuous_finsetSum _ fun _ _ => ?_)))]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_finsetSum _ (fun i _ => integrable_of_cont hM (by
    exact continuous_const.mul (hc _ _ _)))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_const_mul, Hmaj_eq]

/-! ## Elementary helper lemmas -/

private def rhoFX (w : ℝ) : ℝ :=
  Real.smoothTransition (2 * w - 1) * Real.smoothTransition ((32 - w) / 16)

private lemma isRho_rhoFX : IsRho rhoFX := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rhoFX
    exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  · intro w
    unfold rhoFX
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  · intro w h1 h2
    unfold rhoFX
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith), mul_one]
  · intro w h
    unfold rhoFX
    rcases h with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    · rw [Real.smoothTransition.zero_of_nonpos (x := (32 - w) / 16) (by linarith), mul_zero]

private lemma rhoFX_one {w : ℝ} (h1 : 1 ≤ w) (h2 : w ≤ 16) : rhoFX w = 1 :=
  isRho_rhoFX.2.2.1 w h1 h2

private lemma polylog_leX (K c : ℝ) (hK : 0 ≤ K) (hc : 0 < c) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → c * Real.log x ^ K ≤ x := by
  set L₀ := max (max (16 * K ^ 2) (2 * |Real.log c|)) 1 with hL₀
  refine ⟨max 3 (Real.exp L₀), le_max_left _ _, fun x hx => ?_⟩
  have hxpos : 0 < x := by linarith [le_max_left 3 (Real.exp L₀)]
  set L := Real.log x with hL
  have hLL₀ : L₀ ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hxpos]; exact le_trans (le_max_right _ _) hx
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hLL₀
  have hLpos : 0 < L := by linarith
  have hsq : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have hlogL : Real.log L ≤ 2 * Real.sqrt L := by
    have h1 := Real.log_le_sub_one_of_pos hsq
    rw [Real.log_sqrt hLpos.le] at h1
    linarith
  have h4K : 4 * K ≤ Real.sqrt L := by
    have : Real.sqrt (16 * K ^ 2) ≤ Real.sqrt L :=
      Real.sqrt_le_sqrt (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLL₀)
    rwa [show (16 : ℝ) * K ^ 2 = (4 * K) ^ 2 by ring, Real.sqrt_sq (by positivity)] at this
  have hKL : K * Real.log L ≤ L / 2 := by
    have hss : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hLpos.le
    calc K * Real.log L ≤ K * (2 * Real.sqrt L) := mul_le_mul_of_nonneg_left hlogL hK
      _ = (4 * K) * Real.sqrt L / 2 := by ring
      _ ≤ Real.sqrt L * Real.sqrt L / 2 := by gcongr
      _ = L / 2 := by rw [hss]
  have hc' : Real.log c ≤ L / 2 := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLL₀
    have := le_abs_self (Real.log c)
    linarith
  calc c * L ^ K = Real.exp (Real.log c + K * Real.log L) := by
        rw [Real.exp_add, Real.exp_log hc, Real.rpow_def_of_pos hLpos, mul_comm K]
    _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
    _ = x := Real.exp_log hxpos

private lemma vol_majorX (L A₀ : ℝ) (Y : ℕ) (hY : 1 ≤ Y) (hL : 1 ≤ L) (hA₀ : 0 < A₀) :
    volume (majorArcs L A₀ Y) ≤ ENNReal.ofReal (16 * L ^ (3 * A₀) / (Y : ℝ)) := by
  have hLA : 1 ≤ L ^ A₀ := Real.one_le_rpow hL hA₀.le
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY
  have hδ : 0 ≤ 2 * L ^ A₀ / (Y : ℝ) := by positivity
  have h := (KcThm26.MinRed.major_arc_measurable_and_vol ⌊L ^ A₀⌋₊ (2 * L ^ A₀ / (Y : ℝ)) hδ).2.2
  refine le_trans h (ENNReal.ofReal_le_ofReal ?_)
  have hQ : (⌊L ^ A₀⌋₊ : ℝ) ≤ L ^ A₀ := Nat.floor_le (by positivity)
  have h3 : L ^ (3 * A₀) = L ^ A₀ * L ^ A₀ * L ^ A₀ := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; ring_nf
  rw [h3]
  have hle : (⌊L ^ A₀⌋₊ : ℝ) * (3 * (⌊L ^ A₀⌋₊ : ℝ) + 1) ≤ L ^ A₀ * (4 * L ^ A₀) :=
    mul_le_mul hQ (by linarith) (by positivity) (by positivity)
  calc (⌊L ^ A₀⌋₊ : ℝ) * (3 * (⌊L ^ A₀⌋₊ : ℝ) + 1) * (2 * (2 * L ^ A₀ / (Y : ℝ)))
      ≤ L ^ A₀ * (4 * L ^ A₀) * (2 * (2 * L ^ A₀ / (Y : ℝ))) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = 16 * (L ^ A₀ * L ^ A₀ * L ^ A₀) / (Y : ℝ) := by ring

private lemma wt_zero_eqX {T : ℝ} (hT : 0 < T) (s : ℝ) : wt T 0 s = ((1 + |s| / T) ^ 4)⁻¹ := by
  unfold wt
  rw [sub_zero, Real.rpow_neg (by positivity), show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

private lemma prod_Icc_div_sub_one (K : ℕ) (hK : 1 ≤ K) :
    ∏ m ∈ Finset.Icc 2 K, ((m : ℝ) / ((m : ℝ) - 1)) = (K : ℝ) := by
  induction K with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · have hn1 : 1 ≤ n := by omega
      have hIcc : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), ih hn1]
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      push_cast; field_simp [hn0]; ring

lemma nat_div_totient_le_24_log {x : ℝ} (hx : 3 ≤ x) {n : ℕ} (hn : 0 < n) (hnx : (n : ℝ) ≤ x) :
    (n : ℝ) / (n.totient : ℝ) ≤ 24 * Real.log x := by
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hL1 : 1 ≤ Real.log x := by
    have : Real.exp 1 ≤ x := le_trans Real.exp_one_lt_d9.le (by linarith)
    exact (Real.le_log_iff_exp_le (by linarith)).mpr this
  have hφpos : (0 : ℝ) < (n.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  -- `n / φ(n) = ∏_{p ∈ n.primeFactors} p / (p - 1)`
  have hratio : (n : ℝ) / (n.totient : ℝ) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    have hid := Nat.totient_mul_prod_primeFactors n
    have hprod_ne : (∏ p ∈ n.primeFactors, ((p : ℝ) - 1)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      linarith
    have hidR : (n.totient : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ) =
        (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
      have hcast : ((n.totient * ∏ p ∈ n.primeFactors, p : ℕ) : ℝ) =
          ((n * ∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℝ) := by exact_mod_cast hid
      push_cast at hcast
      rw [hcast]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
    rw [Finset.prod_div_distrib, div_eq_div_iff hφpos.ne' hprod_ne]
    linarith
  rw [hratio]
  set K : ℕ := Nat.floor (Real.log x) + 1 with hKdef
  have hK1 : 1 ≤ K := by omega
  have hKR : Real.log x < (K : ℝ) ∧ (K : ℝ) ≤ Real.log x + 1 := by
    rw [hKdef]; push_cast
    exact ⟨Nat.lt_floor_add_one _, by linarith [Nat.floor_le hLpos.le]⟩
  rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p ≤ K)]
  -- Small primes `p ≤ K`: bounded by telescoping product `∏_{m=2}^K m/(m-1) = K`.
  have hsmall : (∏ p ∈ n.primeFactors.filter (fun p => p ≤ K), ((p : ℝ) / ((p : ℝ) - 1))) ≤ (K : ℝ) := by
    have hsub : n.primeFactors.filter (fun p => p ≤ K) ⊆ Finset.Icc 2 K := by
      intro p hp
      rw [Finset.mem_filter] at hp
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp.1).two_le, hp.2⟩
    have hge1 : ∀ m ∈ Finset.Icc 2 K, (1 : ℝ) ≤ (m : ℝ) / ((m : ℝ) - 1) := by
      intro m hm
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      rw [one_le_div (by linarith)]; linarith
    calc _ ≤ ∏ m ∈ Finset.Icc 2 K, ((m : ℝ) / ((m : ℝ) - 1)) := by
          rw [← Finset.prod_sdiff hsub]
          have h1s : (1 : ℝ) ≤ ∏ m ∈ Finset.Icc 2 K \ n.primeFactors.filter (fun p => p ≤ K),
              ((m : ℝ) / ((m : ℝ) - 1)) := by
            calc (1 : ℝ) = ∏ _m ∈ Finset.Icc 2 K \ n.primeFactors.filter (fun p => p ≤ K), (1 : ℝ) := by simp
              _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
                  (fun m hm => hge1 m (Finset.mem_sdiff.mp hm).1)
          refine le_mul_of_one_le_left (Finset.prod_nonneg fun p hp => ?_) h1s
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
          exact div_nonneg (by linarith) (by linarith)
      _ = (K : ℝ) := prod_Icc_div_sub_one K hK1
  -- Large primes `p > K`: each `p/(p-1) ≤ exp(1 / log x)`, and count `≤ log x / log 2 ≤ 2 log x`.
  have hcard : (n.primeFactors.card : ℝ) ≤ 2 * Real.log x := by
    have h2pow : 2 ^ n.primeFactors.card ≤ n := by
      calc 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
        _ ≤ ∏ p ∈ n.primeFactors, p :=
            Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
        _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
    have h2R : (2 : ℝ) ^ n.primeFactors.card ≤ x := le_trans (by exact_mod_cast h2pow) hnx
    have hlog2 : (n.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log x := by
      have := Real.log_le_log (by positivity) h2R
      rwa [Real.log_pow] at this
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have he1 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      exact (Real.le_log_iff_exp_le (by norm_num)).mpr this
    nlinarith [Nat.cast_nonneg (α := ℝ) n.primeFactors.card]
  have hlarge : (∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ K), ((p : ℝ) / ((p : ℝ) - 1))) ≤ 8 := by
    have hterm : ∀ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ K),
        (p : ℝ) / ((p : ℝ) - 1) ≤ Real.exp (1 / Real.log x) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hpK : K + 1 ≤ p := by omega
      have hp1 : Real.log x ≤ (p : ℝ) - 1 := by
        have : (K : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hpK
        linarith
      have hdiv : (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) := by
        field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]; ring
      rw [hdiv]
      calc 1 + 1 / ((p : ℝ) - 1) ≤ 1 + 1 / Real.log x := by
            gcongr
        _ ≤ Real.exp (1 / Real.log x) := by linarith [Real.add_one_le_exp (1 / Real.log x)]
    have hc_le : ((n.primeFactors.filter (fun p => ¬ p ≤ K)).card : ℝ) ≤ (n.primeFactors.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    calc _ ≤ ∏ _p ∈ n.primeFactors.filter (fun p => ¬ p ≤ K), Real.exp (1 / Real.log x) :=
          Finset.prod_le_prod₀ (fun p hp => by
            have := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
            have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
            exact div_nonneg (by linarith) (by linarith)) hterm
      _ = Real.exp (((n.primeFactors.filter (fun p => ¬ p ≤ K)).card : ℝ) * (1 / Real.log x)) := by
          rw [Finset.prod_const, ← Real.exp_nat_mul]
      _ ≤ Real.exp 2 := by
          apply Real.exp_le_exp.mpr
          rw [mul_one_div, div_le_iff₀ hLpos]
          linarith
      _ ≤ 8 := by
          have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
            rw [← Real.exp_add]; norm_num
          have h2 := Real.exp_one_lt_d9
          have h3 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
          nlinarith
  calc (∏ p ∈ n.primeFactors.filter (fun p => p ≤ K), ((p : ℝ) / ((p : ℝ) - 1))) *
        (∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ K), ((p : ℝ) / ((p : ℝ) - 1)))
      ≤ (K : ℝ) * 8 := mul_le_mul hsmall hlarge (Finset.prod_nonneg fun p hp => by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
        exact div_nonneg (by linarith) (by linarith)) (by positivity)
    _ ≤ (Real.log x + 1) * 8 := by linarith
    _ ≤ 24 * Real.log x := by linarith

lemma norm_sum_AYX_le {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x)
    (Y : ℕ) (wB : ℕ → ℂ) (hw : ∀ b, ‖wB b‖ ≤ 1) (τ : ℝ) :
    ‖∑ b ∈ AYX x N k lam Y, wB b * (b : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤
      4 * (Y : ℝ) * VmassX x N k lam := by
  calc ‖∑ b ∈ AYX x N k lam Y, wB b * (b : ℂ) ^ (Complex.I * (τ : ℂ))‖
      ≤ ∑ b ∈ AYX x N k lam Y, ‖wB b * (b : ℂ) ^ (Complex.I * (τ : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ _b ∈ AYX x N k lam Y, (1 : ℝ) := Finset.sum_le_sum fun b hb => by
        have hb0 : 0 < b := Nat.pos_of_ne_zero (Finset.mem_filter.mp hb).2.1.ne_zero
        rw [norm_mul, norm_natCpowI hb0, mul_one]
        exact hw b
    _ = ((AYX x N k lam Y).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ 4 * (Y : ℝ) * VmassX x N k lam := card_AYX_le hF hB hL Y

lemma AYX_coprime_Qmod {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x)
    {Y b q : ℕ} (hb : b ∈ AYX x N k lam Y)
    (hq0 : 0 < q) (hq : (q : ℝ) < Real.exp (lam 1)) :
    Nat.Coprime b (Qmod N q) := by
  have hbA := (Finset.mem_filter.mp hb).2
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetX x N k lam i) (markSetX x N k lam j) :=
    fun i j hij => markSetX_disjoint hF hB hL hij
  obtain ⟨f, hf, rfl⟩ := inAX_prod hdisj hbA
  have hpos : 0 < lam 1 := KcShiftTII.HA.lam_one_pos hF hB hL
  apply Nat.coprime_of_dvd
  intro p hp hpb hpQ
  obtain ⟨i, _, hi⟩ := hp.prime.exists_mem_finset_dvd hpb
  have hfi := mem_markSetX.mp (hf i)
  have hpe : p = f i := (Nat.prime_dvd_prime_iff_eq hp hfi.2.1).mp hi
  rcases hp.dvd_mul.mp hpQ with hpN | hpq
  · exact hfi.2.2.2.2 (hpe ▸ hpN)
  · have h1 : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_dvd hq0 hpq
    have h2 : Real.exp (lam 1) < (p : ℝ) := by
      rw [hpe]
      exact lt_of_le_of_lt (Real.exp_le_exp.mpr (lam_ge_oneX hpos hF.2.2 i)) hfi.2.2.1
    linarith

lemma star_sum_dpoly {I : Finset ℕ} (hI : ∀ n ∈ I, 0 < n) (g : ℕ → ℂ) (τ : ℝ) :
    ‖∑ n ∈ I, star (g n) * (n : ℂ) ^ (Complex.I * ((-τ : ℝ) : ℂ))‖ =
      ‖∑ n ∈ I, g n * (n : ℂ) ^ (Complex.I * (τ : ℂ))‖ := by
  rw [← norm_star, star_sum]
  refine congr_arg norm (Finset.sum_congr rfl fun n hn => ?_)
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hI n hn
  rw [star_mul, star_star, mul_comm]
  have hs := star_cpowI hn0 (-τ)
  simp only [Complex.ofReal_natCast, neg_neg] at hs
  rw [hs, mul_comm]

lemma polylog_le_rpow (K c α : ℝ) (hK : 0 ≤ K) (hc : 0 < c) (hα : 0 < α) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → c * Real.log x ^ K ≤ x ^ α := by
  obtain ⟨y₀, hy₀, hpl⟩ := polylog_leX K (c * (1 / α) ^ K) hK (by positivity)
  refine ⟨max 3 (y₀ ^ (1 / α)), le_max_left _ _, fun x hx => ?_⟩
  have hx3 : 3 ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := by linarith
  have hy : y₀ ≤ x ^ α := by
    have h1 := Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hx) hα.le
    rwa [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ y₀), one_div_mul_cancel hα.ne', Real.rpow_one] at h1
  have hlog : Real.log (x ^ α) = α * Real.log x := Real.log_rpow hx0 α
  have h2 := hpl (x ^ α) hy
  rw [hlog, Real.mul_rpow hα.le (Real.log_nonneg (by linarith))] at h2
  have hcancel : (1 / α) ^ K * α ^ K = 1 := by
    rw [← Real.mul_rpow (by positivity) hα.le, one_div_mul_cancel hα.ne', Real.one_rpow]
  calc c * Real.log x ^ K = c * ((1 / α) ^ K * α ^ K) * Real.log x ^ K := by rw [hcancel, mul_one]
    _ = c * (1 / α) ^ K * (α ^ K * Real.log x ^ K) := by ring
    _ ≤ x ^ α := h2

/-! ## Algebraic bookkeeping for one point `θ` of a major arc -/

set_option maxHeartbeats 600000 in
lemma arith_pointX {L x V Y Xr M₁ M₂ Na φQ₁ Λ C A₀ A₁ D₁ Ktail E C31 Cρ q2 T H U S : ℝ}
    (hL : 1 ≤ L) (hx : 3 ≤ x) (hV : 0 ≤ V) (hY : 0 < Y) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hXr : Xr = M₁ * M₂) (hXx : Xr ≤ x) (hNa : 1 ≤ Na) (hφQ₁ : 0 < φQ₁)
    (hNaφ : Na / φQ₁ ≤ 24 * L) (hΛ1 : 1 ≤ Λ) (hΛ : Λ ≤ 3 * L ^ A₀)
    (hA0 : 0 < A₀) (hC : 0 < C) (hE : 0 < E) (hC31 : 0 < C31) (hCρ : 0 < Cρ)
    (hA1 : 2 * A₁ = E + 9 * A₀ + 1 + 2 * C + 2)
    (hD1 : 2 * D₁ = E + 9 * A₀ + 1 + 2 * A₀ + 4 * C + 3)
    (hKt : Ktail = E + 10 * A₀ + 4 * C + 20)
    (hbig : L ^ (E + 9 * A₀ + 4 * C + 3) ≤ x)
    (hT : T = Λ * (Xr / Na) / 2) (hH : H = T * L ^ Ktail)
    (hU : U = 4 * Xr)
    (hTU : T + U / (Na) ≤ 6 * L ^ A₀ * (Xr / Na))
    (hlogU : Real.log U ≤ 2 * L)
    (hS : S = (L ^ C) ^ 4 * (C31 * U * Real.log U ^ 3))
    (hq2 : q2 ≤ (L ^ A₀) ^ 2) (hq20 : 0 ≤ q2) :
    ∀ Q1r : ℝ, Na ≤ Q1r →
    (q2 / φQ₁) * (Cρ / (Xr / Na) *
      ((( (4 * Y * V) ^ 2 * (304 * (T / H) ^ 3 * φQ₁ * (T + U / Q1r) * S) +
          (V * Y * L ^ (-D₁)) ^ 2 * (80 * φQ₁ * (T + U / Q1r) * S) +
          (4 * Y * V) ^ 2 * (M₁ * L ^ (-A₁)) ^ 2 * (15 * M₂ * L * (M₂ * (L ^ C) ^ 2)) ) +
        2 * (Λ / x) ^ 2 *
          ((4 * Y * V) ^ 2 * (80 * φQ₁ * (T + U / Q1r) * S))) *
        (Λ * Real.pi))) ≤
      (3 * Real.pi * Cρ * (12000000 * C31 + 5760)) * V ^ 2 * Y ^ 2 * Xr * L ^ (-(E + 3 * A₀)) := by
  intro Q1r hQ1r
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  have hXr1 : 1 ≤ Xr := by rw [hXr]; nlinarith
  have hXr0 : 0 < Xr := by linarith
  have hNa0 : 0 < Na := by linarith
  have hQ1r0 : 0 < Q1r := lt_of_lt_of_le hNa0 hQ1r
  have hΞ0 : 0 < Xr / Na := div_pos hXr0 hNa0
  set lA := L ^ A₀ with hlA
  set lC := L ^ C with hlC
  have hlA1 : 1 ≤ lA := Real.one_le_rpow hL hA0.le
  have hlC1 : 1 ≤ lC := Real.one_le_rpow hL hC.le
  have hU4 : 4 ≤ U := by rw [hU]; linarith
  have hlogU0 : 0 ≤ Real.log U := Real.log_nonneg (by linarith)
  have hlog3 : Real.log U ^ 3 ≤ 8 * L ^ 3 := by
    calc Real.log U ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ hlogU0 hlogU 3
      _ = 8 * L ^ 3 := by ring
  have hSb : S ≤ 32 * C31 * lC ^ 4 * L ^ 3 * Xr := by
    rw [hS, hU]
    have : C31 * (4 * Xr) * Real.log (4 * Xr) ^ 3 ≤ C31 * (4 * Xr) * (8 * L ^ 3) := by
      rw [← hU]; exact mul_le_mul_of_nonneg_left hlog3 (by positivity)
    calc lC ^ 4 * (C31 * (4 * Xr) * Real.log (4 * Xr) ^ 3)
        ≤ lC ^ 4 * (C31 * (4 * Xr) * (8 * L ^ 3)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 32 * C31 * lC ^ 4 * L ^ 3 * Xr := by ring
  have hTU1 : T + U / Q1r ≤ 6 * lA * (Xr / Na) := by
    have h1 : U / Q1r ≤ U / Na := div_le_div_of_nonneg_left (by positivity) hNa0 hQ1r
    linarith
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have hTUS : (T + U / Q1r) * S ≤ 192 * C31 * lA * lC ^ 4 * L ^ 3 * (Xr / Na) * Xr := by
    calc (T + U / Q1r) * S ≤ (6 * lA * (Xr / Na)) * (32 * C31 * lC ^ 4 * L ^ 3 * Xr) :=
          mul_le_mul hTU1 hSb hS0 (by positivity)
      _ = 192 * C31 * lA * lC ^ 4 * L ^ 3 * (Xr / Na) * Xr := by ring
  have hTpos : 0 < T := by rw [hT]; positivity
  have hTH : T / H = L ^ (-Ktail) := by
    rw [hH, div_mul_eq_div_div, div_self hTpos.ne', one_div, Real.rpow_neg hL0.le]
  have hpow_le : ∀ a b : ℝ, a ≤ b → L ^ a ≤ L ^ b := fun a b hab =>
    Real.rpow_le_rpow_of_exponent_le hL hab
  -- Bound each of the 4 terms AFTER multiplying by `(q2 / φQ₁) * (Cρ / (Xr / Na)) * (Λ * π)`.
  set F0 : ℝ := (q2 / φQ₁) * (Cρ / (Xr / Na)) * (Λ * Real.pi)
  have hF0_nonneg : 0 ≤ F0 := by positivity
  have hF0_le : F0 ≤ 3 * Real.pi * Cρ * lA ^ 3 / (φQ₁ * (Xr / Na)) := by
    dsimp [F0]
    have hqΛ : q2 * Λ ≤ 3 * lA ^ 3 := by
      calc q2 * Λ ≤ lA ^ 2 * (3 * lA) := mul_le_mul hq2 hΛ (by positivity) (by positivity)
        _ = 3 * lA ^ 3 := by ring
    have h1 : (q2 / φQ₁) * (Cρ / (Xr / Na)) * (Λ * Real.pi) =
        Real.pi * Cρ * (q2 * Λ) / (φQ₁ * (Xr / Na)) := by ring
    rw [h1]
    have h2 : Real.pi * Cρ * (q2 * Λ) ≤ 3 * Real.pi * Cρ * lA ^ 3 := by
      have : 0 ≤ Real.pi * Cρ := by positivity
      nlinarith
    exact div_le_div_of_nonneg_right h2 (by positivity)
  set Z : ℝ := V ^ 2 * Y ^ 2 * Xr * L ^ (-(E + 3 * A₀))
  -- Common factor: `F0 * (φQ₁ * (T + U / Q1r) * S)`
  have hcore : F0 * (φQ₁ * (T + U / Q1r) * S) ≤
      3 * Real.pi * Cρ * (192 * C31) * Xr * (lA ^ 4 * lC ^ 4 * L ^ 3) := by
    calc F0 * (φQ₁ * (T + U / Q1r) * S)
        ≤ (3 * Real.pi * Cρ * lA ^ 3 / (φQ₁ * (Xr / Na))) *
            (φQ₁ * (192 * C31 * lA * lC ^ 4 * L ^ 3 * (Xr / Na) * Xr)) := by
          refine mul_le_mul hF0_le ?_ (by positivity) (by positivity)
          have := mul_le_mul_of_nonneg_left hTUS hφQ₁.le
          linarith [show φQ₁ * (T + U / Q1r) * S = φQ₁ * ((T + U / Q1r) * S) by ring]
      _ = 3 * Real.pi * Cρ * (192 * C31) * Xr * (lA ^ 4 * lC ^ 4 * L ^ 3) := by
          field_simp [hφQ₁.ne', hΞ0.ne']
  -- Term 1: H-tail
  have hHpos : 0 < H := by rw [hH]; positivity
  have ht1 : F0 * ((4 * Y * V) ^ 2 * (304 * (T / H) ^ 3 * φQ₁ * (T + U / Q1r) * S)) ≤
      3 * Real.pi * Cρ * (933888 * C31) * Z := by
    have hre : F0 * ((4 * Y * V) ^ 2 * (304 * (T / H) ^ 3 * φQ₁ * (T + U / Q1r) * S)) =
        (4 * Y * V) ^ 2 * 304 * (T / H) ^ 3 * (F0 * (φQ₁ * (T + U / Q1r) * S)) := by ring
    rw [hre]
    have h1 := mul_le_mul_of_nonneg_left hcore (by positivity : 0 ≤ (4 * Y * V) ^ 2 * 304 * (T / H) ^ 3)
    have hexp : (T / H) ^ 3 * (lA ^ 4 * lC ^ 4 * L ^ 3) ≤ L ^ (-(E + 3 * A₀)) := by
      rw [hTH, rp_pow hL0, rp_pow hL0, rp_pow hL0, rp_nat, rp_mul hL0, rp_mul hL0, rp_mul hL0]
      apply hpow_le
      push_cast; linarith
    calc (4 * Y * V) ^ 2 * 304 * (T / H) ^ 3 * (F0 * (φQ₁ * (T + U / Q1r) * S))
        ≤ (4 * Y * V) ^ 2 * 304 * (T / H) ^ 3 *
            (3 * Real.pi * Cρ * (192 * C31) * Xr * (lA ^ 4 * lC ^ 4 * L ^ 3)) := h1
      _ = 3 * Real.pi * Cρ * (933888 * C31) * V ^ 2 * Y ^ 2 * Xr *
            ((T / H) ^ 3 * (lA ^ 4 * lC ^ 4 * L ^ 3)) := by ring
      _ ≤ 3 * Real.pi * Cρ * (933888 * C31) * V ^ 2 * Y ^ 2 * Xr * L ^ (-(E + 3 * A₀)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 3 * Real.pi * Cρ * (933888 * C31) * Z := by dsimp [Z]; ring
  -- Term 2: small B
  have ht2 : F0 * ((V * Y * L ^ (-D₁)) ^ 2 * (80 * φQ₁ * (T + U / Q1r) * S)) ≤
      3 * Real.pi * Cρ * (15360 * C31) * Z := by
    have hre : F0 * ((V * Y * L ^ (-D₁)) ^ 2 * (80 * φQ₁ * (T + U / Q1r) * S)) =
        (V * Y * L ^ (-D₁)) ^ 2 * 80 * (F0 * (φQ₁ * (T + U / Q1r) * S)) := by ring
    rw [hre]
    have h1 := mul_le_mul_of_nonneg_left hcore (by positivity : 0 ≤ (V * Y * L ^ (-D₁)) ^ 2 * 80)
    have hexp : (L ^ (-D₁)) ^ 2 * (lA ^ 4 * lC ^ 4 * L ^ 3) ≤ L ^ (-(E + 3 * A₀)) := by
      rw [rp_pow hL0, rp_pow hL0, rp_pow hL0, rp_nat, rp_mul hL0, rp_mul hL0, rp_mul hL0]
      apply hpow_le
      push_cast; linarith
    calc (V * Y * L ^ (-D₁)) ^ 2 * 80 * (F0 * (φQ₁ * (T + U / Q1r) * S))
        ≤ (V * Y * L ^ (-D₁)) ^ 2 * 80 *
            (3 * Real.pi * Cρ * (192 * C31) * Xr * (lA ^ 4 * lC ^ 4 * L ^ 3)) := h1
      _ = 3 * Real.pi * Cρ * (15360 * C31) * V ^ 2 * Y ^ 2 * Xr *
            ((L ^ (-D₁)) ^ 2 * (lA ^ 4 * lC ^ 4 * L ^ 3)) := by ring
      _ ≤ 3 * Real.pi * Cρ * (15360 * C31) * V ^ 2 * Y ^ 2 * Xr * L ^ (-(E + 3 * A₀)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 3 * Real.pi * Cρ * (15360 * C31) * Z := by dsimp [Z]; ring
  -- Term 3: large B
  have ht3 : F0 * ((4 * Y * V) ^ 2 * (M₁ * L ^ (-A₁)) ^ 2 * (15 * M₂ * L * (M₂ * lC ^ 2))) ≤
      3 * Real.pi * Cρ * 5760 * Z := by
    have hX2 : M₁ ^ 2 * M₂ ^ 2 / (φQ₁ * (Xr / Na)) = Xr * (Na / φQ₁) := by
      rw [hXr]; field_simp [hφQ₁.ne', hNa0.ne', (by linarith : M₁ ≠ 0), (by linarith : M₂ ≠ 0)]
    have hexp : lA ^ 3 * (L ^ (-A₁)) ^ 2 * L * lC ^ 2 * L ≤ L ^ (-(E + 3 * A₀)) := by
      have hre : lA ^ 3 * (L ^ (-A₁)) ^ 2 * L * lC ^ 2 * L =
          L ^ ((3 : ℝ) * A₀) * L ^ ((2 : ℝ) * (-A₁)) * L ^ ((2 : ℝ) * C) * L ^ (2 : ℝ) := by
        rw [hlA, hlC, rp_pow hL0, rp_pow hL0, rp_pow hL0]
        have hL2 : L * L = L ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        push_cast
        linear_combination L ^ ((3 : ℝ) * A₀) * L ^ ((2 : ℝ) * -A₁) * L ^ ((2 : ℝ) * C) * hL2
      rw [hre, rp_mul hL0, rp_mul hL0, rp_mul hL0]
      apply hpow_le
      linarith only [hA1, hA0, hC, hE]
    calc F0 * ((4 * Y * V) ^ 2 * (M₁ * L ^ (-A₁)) ^ 2 * (15 * M₂ * L * (M₂ * lC ^ 2)))
        ≤ (3 * Real.pi * Cρ * lA ^ 3 / (φQ₁ * (Xr / Na))) *
            ((4 * Y * V) ^ 2 * (M₁ * L ^ (-A₁)) ^ 2 * (15 * M₂ * L * (M₂ * lC ^ 2))) :=
          mul_le_mul_of_nonneg_right hF0_le (by positivity)
      _ = 3 * Real.pi * Cρ * 240 * V ^ 2 * Y ^ 2 * (M₁ ^ 2 * M₂ ^ 2 / (φQ₁ * (Xr / Na))) *
            (lA ^ 3 * (L ^ (-A₁)) ^ 2 * L * lC ^ 2) := by ring
      _ = 3 * Real.pi * Cρ * 240 * V ^ 2 * Y ^ 2 * (Xr * (Na / φQ₁)) *
            (lA ^ 3 * (L ^ (-A₁)) ^ 2 * L * lC ^ 2) := by rw [hX2]
      _ ≤ 3 * Real.pi * Cρ * 240 * V ^ 2 * Y ^ 2 * (Xr * (24 * L)) *
            (lA ^ 3 * (L ^ (-A₁)) ^ 2 * L * lC ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNaφ hXr0.le) (by positivity))
            (by positivity)
      _ = 3 * Real.pi * Cρ * 5760 * V ^ 2 * Y ^ 2 * Xr *
            (lA ^ 3 * (L ^ (-A₁)) ^ 2 * L * lC ^ 2 * L) := by ring
      _ ≤ 3 * Real.pi * Cρ * 5760 * V ^ 2 * Y ^ 2 * Xr * L ^ (-(E + 3 * A₀)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 3 * Real.pi * Cρ * 5760 * Z := by dsimp [Z]; ring
  -- Term 4: `|s| > x` tail
  have ht4 : F0 * (2 * (Λ / x) ^ 2 * ((4 * Y * V) ^ 2 * (80 * φQ₁ * (T + U / Q1r) * S))) ≤
      3 * Real.pi * Cρ * (4423680 * C31) * Z := by
    have hre : F0 * (2 * (Λ / x) ^ 2 * ((4 * Y * V) ^ 2 * (80 * φQ₁ * (T + U / Q1r) * S))) =
        2 * (Λ / x) ^ 2 * (4 * Y * V) ^ 2 * 80 * (F0 * (φQ₁ * (T + U / Q1r) * S)) := by ring
    rw [hre]
    have hΛx2 : (Λ / x) ^ 2 ≤ 9 * lA ^ 2 / x ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right
        (by calc Λ ^ 2 ≤ (3 * lA) ^ 2 := pow_le_pow_left₀ (by linarith) hΛ 2
            _ = 9 * lA ^ 2 := by ring) (by positivity)
    have h1 : 2 * (Λ / x) ^ 2 * (4 * Y * V) ^ 2 * 80 * (F0 * (φQ₁ * (T + U / Q1r) * S)) ≤
        2 * (9 * lA ^ 2 / x ^ 2) * (4 * Y * V) ^ 2 * 80 *
          (3 * Real.pi * Cρ * (192 * C31) * Xr * (lA ^ 4 * lC ^ 4 * L ^ 3)) := by
      gcongr
    have hexp : lA ^ 6 * lC ^ 4 * L ^ 3 / x ^ 2 ≤ L ^ (-(E + 3 * A₀)) := by
      rw [div_le_iff₀ (by positivity)]
      have hl6 : lA ^ 6 * lC ^ 4 * L ^ 3 = L ^ (6 * A₀ + 4 * C + 3) := by
        rw [hlA, hlC, rp_pow hL0, rp_pow hL0, rp_nat, rp_mul hL0, rp_mul hL0]
        push_cast; rfl
      rw [hl6]
      have hprod : L ^ (-(E + 3 * A₀)) * x ^ 2 = L ^ (-(E + 3 * A₀)) * x * x := by ring
      have hLge : L ^ (6 * A₀ + 4 * C + 3) ≤ L ^ (-(E + 3 * A₀)) * x := by
        calc L ^ (6 * A₀ + 4 * C + 3)
            = L ^ (-(E + 3 * A₀)) * L ^ (E + 9 * A₀ + 4 * C + 3) := by
              rw [rp_mul hL0]; congr 1; ring
          _ ≤ L ^ (-(E + 3 * A₀)) * x :=
              mul_le_mul_of_nonneg_left hbig (Real.rpow_nonneg hL0.le _)
      have hx1 : (1 : ℝ) ≤ x := by linarith
      calc L ^ (6 * A₀ + 4 * C + 3) ≤ L ^ (-(E + 3 * A₀)) * x := hLge
        _ ≤ L ^ (-(E + 3 * A₀)) * x * x := le_mul_of_one_le_right (by positivity) hx1
        _ = L ^ (-(E + 3 * A₀)) * x ^ 2 := by ring
    calc 2 * (Λ / x) ^ 2 * (4 * Y * V) ^ 2 * 80 * (F0 * (φQ₁ * (T + U / Q1r) * S))
        ≤ 2 * (9 * lA ^ 2 / x ^ 2) * (4 * Y * V) ^ 2 * 80 *
            (3 * Real.pi * Cρ * (192 * C31) * Xr * (lA ^ 4 * lC ^ 4 * L ^ 3)) := h1
      _ = 3 * Real.pi * Cρ * (4423680 * C31) * V ^ 2 * Y ^ 2 * Xr *
            (lA ^ 6 * lC ^ 4 * L ^ 3 / x ^ 2) := by ring
      _ ≤ 3 * Real.pi * Cρ * (4423680 * C31) * V ^ 2 * Y ^ 2 * Xr * L ^ (-(E + 3 * A₀)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 3 * Real.pi * Cρ * (4423680 * C31) * Z := by dsimp [Z]; ring
  -- Combine all 4 terms.
  have hZ0 : 0 ≤ Z := by dsimp [Z]; positivity
  have hpiC : 0 ≤ 3 * Real.pi * Cρ := by positivity
  have hsum : F0 * ((( (4 * Y * V) ^ 2 * (304 * (T / H) ^ 3 * φQ₁ * (T + U / Q1r) * S) +
          (V * Y * L ^ (-D₁)) ^ 2 * (80 * φQ₁ * (T + U / Q1r) * S) +
          (4 * Y * V) ^ 2 * (M₁ * L ^ (-A₁)) ^ 2 * (15 * M₂ * L * (M₂ * lC ^ 2)) ) +
        2 * (Λ / x) ^ 2 *
          ((4 * Y * V) ^ 2 * (80 * φQ₁ * (T + U / Q1r) * S)))) ≤
      3 * Real.pi * Cρ * (12000000 * C31 + 5760) * Z := by
    rw [mul_add, mul_add, mul_add]
    have hcoeff : (933888 : ℝ) + 15360 + 4423680 ≤ 12000000 := by norm_num
    have hmul : 3 * Real.pi * Cρ * ((933888 + 15360 + 4423680) * C31 + 5760) * Z ≤
        3 * Real.pi * Cρ * (12000000 * C31 + 5760) * Z := by
      have : ((933888 : ℝ) + 15360 + 4423680) * C31 + 5760 ≤ 12000000 * C31 + 5760 := by nlinarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hpiC) hZ0
    linarith [ht1, ht2, ht3, ht4, hmul]
  convert hsum using 1 <;> dsimp [F0, Z] <;> ring

/-! ## Pointwise bound on `GθX` -/

set_option maxHeartbeats 1200000 in
lemma theta_boundX {x : ℝ} (hx : 3 ≤ x) {N : ℤ} (hN : N ≠ 0) {k : ℕ} {lam : ℕ → ℝ}
    {B₀ θ₂ : ℝ} (hF : Family x k lam B₀ θ₂) (hB0 : 0 < B₀) (hL1gt : 1 < Real.log x)
    (η ψ : ℝ → ℝ) (hη : IsBump η) (h : ℕ → ℂ)
    (hh : ∀ a, ‖h a‖ ≤ 1) {M₁ M₂ a b c₂ d₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (ha : M₁ ≤ a) (hb : b ≤ 2 * M₁) (hc : M₂ ≤ c₂) (hd : d₂ ≤ 2 * M₂)
    (α β : ℕ → ℂ) {K : ℝ} (hK0 : 0 ≤ K) (hα : ∀ m, ‖α m‖ ≤ K) (hβ : ∀ n, ‖β n‖ ≤ K)
    {Y : ℕ} (hY : 1 ≤ Y) (hαN : ∀ m, α m ≠ 0 → Nat.Coprime m N.natAbs)
    (hβN : ∀ n, β n ≠ 0 → Nat.Coprime n N.natAbs)
    {q : ℕ} (hq : 0 < q) (j : ℤ) (θ : ℝ)
    (hbQ : ∀ b' ∈ AYX x N k lam Y, Nat.Coprime b' (Qmod N q))
    (hmQ : ∀ m, α m ≠ 0 → Nat.Coprime m (Qmod N q))
    (F : ℝ × ℝ → ℂ) (hFc : Continuous F) (hFi : Integrable F) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hrep : ∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
      Kf ψ (((M₁ * M₂ : ℕ) : ℝ) / N) ((θ - (j : ℝ) / q) * Y) w w' =
        ∫ p : ℝ × ℝ, F p * ((w : ℝ) : ℂ) ^ (Complex.I * (p.1 : ℂ)) *
          ((w' : ℝ) : ℂ) ^ (Complex.I * (p.2 : ℂ)))
    {Λ Ξa H ρ mT KM KN C31 : ℝ}
    (hΛ : Λ = 1 + |(θ - (j : ℝ) / q) * Y|) (hΞa : Ξa = |((M₁ * M₂ : ℕ) : ℝ) / N|)
    (hΞ1 : 1 ≤ Ξa) (hΛx : Λ ≤ x)
    (hFb : ∀ τ₁ τ₂ : ℝ, ‖F (τ₁, τ₂)‖ ≤ Cρ / Ξa * wt Λ 0 (τ₁ + τ₂) * wt (Λ * Ξa) 0 (τ₁ - τ₂))
    (hTH : Λ * Ξa / 2 ≤ H) (hHx3 : x / 2 + H ≤ x ^ 3)
    (hρ : 0 ≤ ρ) (hKM : 0 ≤ KM) (hKN : 0 ≤ KN) (hC31 : 0 < C31)
    (hdiv : ∀ y : ℝ, 3 ≤ y →
      ∑ u ∈ Finset.Icc 1 ⌊y⌋₊, ((u.divisors.card : ℝ) ^ 2) ≤ C31 * y * Real.log y ^ 3)
    (hM_all : ∀ (ξ : DirichletCharacter ℂ (Qmod N q)), ∀ t : ℝ, |t| ≤ x ^ 3 →
      ‖∑ m ∈ Finset.Ioc a b, α m * ξ (m : ZMod (Qmod N q)) * (m : ℂ) ^ (Complex.I * (t : ℂ))‖ ≤ KM)
    (hExc_all : ∀ [NeZero (Qmod N (qPartN N q))] (wB0 : ℕ → ℂ),
      (∀ b', ‖wB0 b'‖ ≤ 1) → (∀ b', ¬ (Y ≤ b' ∧ b' ≤ 4 * Y) → wB0 b' = 0) →
      ∀ s : ℝ, ∑ χ : DirichletCharacter ℂ (Qmod N (qPartN N q)),
        volume.real (Set.Icc (s / 2 - H) (s / 2 + H) ∩
          {τ | ρ < ‖∑ b' ∈ AYX x N k lam Y, wB0 b' * χ (b' : ZMod (Qmod N (qPartN N q))) *
            (b' : ℂ) ^ (Complex.I * (τ : ℂ))‖}) ≤ mT)
    (hLS_all : ∀ [NeZero (Qmod N (qPartN N q))] (g₀ : ℕ → ℂ), (∀ n, ‖g₀ n‖ ≤ K) →
      ∀ T₀ : ℝ, ∀ E : DirichletCharacter ℂ (Qmod N (qPartN N q)) → Set ℝ,
        (∀ χ, MeasurableSet (E χ)) → (∀ χ, E χ ⊆ Set.Icc T₀ (T₀ + 2 * H)) →
        (∑ χ : DirichletCharacter ℂ (Qmod N (qPartN N q)), volume.real (E χ)) ≤ mT →
        (∑ χ : DirichletCharacter ℂ (Qmod N (qPartN N q)), ∫ τ in E χ,
          ‖∑ n ∈ Finset.Ioc c₂ d₂, g₀ n * χ (n : ZMod (Qmod N (qPartN N q))) *
            (n : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2) ≤ KN) :
    let qN := qPartN N q
    let Q₁ := Qmod N qN
    let T := Λ * Ξa / 2
    let U : ℕ := 4 * M₁ * M₂
    let S := K ^ 4 * (C31 * (U : ℝ) * Real.log (U : ℝ) ^ 3)
    let CB := 4 * (Y : ℝ) * VmassX x N k lam
    ‖GθX x N k lam η ψ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y θ‖ ≤
      (((q : ℝ) ^ 2) / (Q₁.totient : ℝ)) *
        (Cρ / Ξa *
          (((CB ^ 2 * (304 * (T / H) ^ 3 * (Q₁.totient : ℝ) * (T + (U : ℝ) / (Q₁ : ℝ)) * S) +
             ρ ^ 2 * (80 * (Q₁.totient : ℝ) * (T + (U : ℝ) / (Q₁ : ℝ)) * S) +
             CB ^ 2 * KM ^ 2 * KN) +
            2 * (Λ / x) ^ 2 *
              (CB ^ 2 * (80 * (Q₁.totient : ℝ) * (T + (U : ℝ) / (Q₁ : ℝ)) * S))) *
            (Λ * Real.pi))) := by
  intro qN Q₁ T U S CB
  obtain ⟨j₁, c₂c, instQ₁, instqN, instqC, hPhi⟩ := Phi_split_expand hN hq j
  let qC := qPartC N q
  have hqN_pos : 0 < qN := qPartN_pos N hq
  have hqC_pos : 0 < qC := qPartC_pos N hq
  have hQ₁_pos : 0 < Q₁ := Qmod_pos hN hqN_pos
  have hcop : Nat.Coprime Q₁ qC := coprime_Qmod_qPartN_qPartC N q
  have hQmul : Q₁ * qC = Qmod N q := Qmod_qPartN_mul_qPartC N hq
  set Xr : ℝ := ((M₁ * M₂ : ℕ) : ℝ) with hXr
  have hXr0 : 0 < Xr := by rw [hXr]; exact_mod_cast Nat.pos_of_ne_zero (by positivity)
  have hYr0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; linarith [abs_nonneg ((θ - (j : ℝ) / q) * Y)]
  have hΛ0 : 0 < Λ := by linarith
  have hT₂ : 0 < Λ * Ξa := by positivity
  have hI1_pos : ∀ m ∈ Finset.Ioc a b, 0 < m := fun m hm => by have := (Finset.mem_Ioc.mp hm).1; omega
  have hI2_pos : ∀ n ∈ Finset.Ioc c₂ d₂, 0 < n := fun n hn => by have := (Finset.mem_Ioc.mp hn).1; omega
  have hAY_pos : ∀ b' ∈ AYX x N k lam Y, 0 < b' := fun b' hb' =>
    Nat.pos_of_ne_zero (Finset.mem_filter.mp hb').2.1.ne_zero
  -- Define left and right side Dirichlet polynomials.
  let wB1 : DirichletCharacter ℂ qC → ℕ → ℂ := fun ω₁ b' =>
    if Y ≤ b' ∧ b' ≤ 4 * Y then
      ((η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * star (h b') * ee (-(θ * (b' : ℝ))) * ω₁ (b' : ZMod qC)
    else 0
  let f1 : DirichletCharacter ℂ qC → ℕ → ℂ := fun ω₁ m => α m * ω₁ (m : ZMod qC)
  let g1 : DirichletCharacter ℂ qC → ℕ → ℂ := fun ω₁ n => β n * addCoeff qC c₂c n ω₁
  let P1 : DirichletCharacter ℂ qC → DirichletCharacter ℂ Q₁ → ℝ → ℂ := fun ω₁ χ τ =>
    P3 (AYX x N k lam Y) (Finset.Ioc a b) (Finset.Ioc c₂ d₂)
      (fun b' => wB1 ω₁ b' * χ (b' : ZMod Q₁))
      (fun m => f1 ω₁ m * χ (m : ZMod Q₁))
      (fun n => g1 ω₁ n * χ (n : ZMod Q₁)) (Y : ℝ) Xr τ
  let P2 : DirichletCharacter ℂ qC → DirichletCharacter ℂ Q₁ → ℝ → ℂ := fun ω₂ χ' τ =>
    P3 (AYX x N k lam Y) (Finset.Ioc a b) (Finset.Ioc c₂ d₂)
      (fun a' => star (wB1 ω₂ a' * χ' (a' : ZMod Q₁)))
      (fun r => star (f1 ω₂ r * χ' (r : ZMod Q₁)))
      (fun s => star (g1 ω₂ s * χ' (s : ZMod Q₁))) (Y : ℝ) Xr τ
  -- Step 1: Expand `GθX` into the sum of double integrals.
  have hGeq : GθX x N k lam η ψ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y θ =
      ∑ ψk ∈ kerChars N qN, ∑ ω₁ : DirichletCharacter ℂ qC, ∑ ω₂ : DirichletCharacter ℂ qC,
        ∑ χ : DirichletCharacter ℂ Q₁,
          phiCoeff N qN j₁ χ (χ * ψk) *
            ∫ p : ℝ × ℝ, F p * P1 ω₁ χ p.1 * P2 ω₂ (χ * ψk) p.2 := by
    have hterm : ∀ a' ∈ AYX x N k lam Y, ∀ b' ∈ AYX x N k lam Y,
        ∀ m ∈ Finset.Ioc a b, ∀ r ∈ Finset.Ioc a b,
        ∀ n ∈ Finset.Ioc c₂ d₂, ∀ s ∈ Finset.Ioc c₂ d₂,
        ((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
          α m * star (α r) * β n * star (β s) *
          kerθ N ψ Y θ ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' =
        ∑ pidx ∈ kerChars N qN ×ˢ ((Finset.univ : Finset (DirichletCharacter ℂ qC)) ×ˢ
            ((Finset.univ : Finset (DirichletCharacter ℂ qC)) ×ˢ
              (Finset.univ : Finset (DirichletCharacter ℂ Q₁)))),
          phiCoeff N qN j₁ pidx.2.2.2 (pidx.2.2.2 * pidx.1) *
            ((wB1 pidx.2.1 b' * pidx.2.2.2 (b' : ZMod Q₁)) *
              (f1 pidx.2.1 m * pidx.2.2.2 (m : ZMod Q₁)) *
              (g1 pidx.2.1 n * pidx.2.2.2 (n : ZMod Q₁))) *
            (star (wB1 pidx.2.2.1 a' * (pidx.2.2.2 * pidx.1) (a' : ZMod Q₁)) *
              star (f1 pidx.2.2.1 r * (pidx.2.2.2 * pidx.1) (r : ZMod Q₁)) *
              star (g1 pidx.2.2.1 s * (pidx.2.2.2 * pidx.1) (s : ZMod Q₁))) *
            ∫ p : ℝ × ℝ, F p *
              ((wfun (Y : ℝ) Xr b' m n : ℝ) : ℂ) ^ (Complex.I * (p.1 : ℂ)) *
              ((wfun (Y : ℝ) Xr a' r s : ℝ) : ℂ) ^ (Complex.I * (p.2 : ℂ)) := by
      intro a' ha' b' hb' m hm r hr n hn s hs
      by_cases hzero : α m = 0 ∨ α r = 0 ∨ β n = 0 ∨ β s = 0
      · have hL0 : ((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
            α m * star (α r) * β n * star (β s) *
            kerθ N ψ Y θ ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' = 0 := by
          rcases hzero with h0 | h0 | h0 | h0 <;> simp [h0]
        rw [hL0]
        symm
        refine Finset.sum_eq_zero fun pidx _ => ?_
        rcases hzero with h0 | h0 | h0 | h0 <;> simp [f1, g1, h0]
      · push Not at hzero
        obtain ⟨hαm, hαr, hβn, hβs⟩ := hzero
        have ha'I := Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1
        have hb'I := Finset.mem_Icc.mp (Finset.mem_filter.mp hb').1
        have hmI := Finset.mem_Ioc.mp hm
        have hrI := Finset.mem_Ioc.mp hr
        have hnI := Finset.mem_Ioc.mp hn
        have hsI := Finset.mem_Ioc.mp hs
        have hw1 : 1 ≤ wfun (Y : ℝ) Xr b' m n ∧ wfun (Y : ℝ) Xr b' m n ≤ 16 := by
          unfold wfun
          rw [hXr, one_le_div (by positivity), div_le_iff₀ (by positivity)]
          constructor
          · have hb1 : (Y : ℝ) ≤ (b' : ℝ) := by exact_mod_cast hb'I.1
            have hm1 : (M₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : M₁ ≤ m)
            have hn1 : (M₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : M₂ ≤ n)
            push_cast
            have : (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) ≤ (b' : ℝ) * (m : ℝ) * (n : ℝ) := by
              have h1 := mul_le_mul hb1 hm1 (by positivity) (by positivity)
              exact mul_le_mul h1 hn1 (by positivity) (by positivity)
            linarith
          · have hb2 : (b' : ℝ) ≤ 4 * (Y : ℝ) := by exact_mod_cast hb'I.2
            have hm2 : (m : ℝ) ≤ 2 * (M₁ : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * M₁)
            have hn2 : (n : ℝ) ≤ 2 * (M₂ : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * M₂)
            push_cast
            have h1 := mul_le_mul hb2 hm2 (by positivity) (by positivity)
            have h2 := mul_le_mul h1 hn2 (by positivity) (by positivity)
            linarith
        have hw2 : 1 ≤ wfun (Y : ℝ) Xr a' r s ∧ wfun (Y : ℝ) Xr a' r s ≤ 16 := by
          unfold wfun
          rw [hXr, one_le_div (by positivity), div_le_iff₀ (by positivity)]
          constructor
          · have ha1 : (Y : ℝ) ≤ (a' : ℝ) := by exact_mod_cast ha'I.1
            have hr1 : (M₁ : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : M₁ ≤ r)
            have hs1 : (M₂ : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : M₂ ≤ s)
            push_cast
            have h1 := mul_le_mul ha1 hr1 (by positivity) (by positivity)
            have h2 := mul_le_mul h1 hs1 (by positivity) (by positivity)
            linarith
          · have ha2 : (a' : ℝ) ≤ 4 * (Y : ℝ) := by exact_mod_cast ha'I.2
            have hr2 : (r : ℝ) ≤ 2 * (M₁ : ℝ) := by exact_mod_cast (by omega : r ≤ 2 * M₁)
            have hs2 : (s : ℝ) ≤ 2 * (M₂ : ℝ) := by exact_mod_cast (by omega : s ≤ 2 * M₂)
            push_cast
            have h1 := mul_le_mul ha2 hr2 (by positivity) (by positivity)
            have h2 := mul_le_mul h1 hs2 (by positivity) (by positivity)
            linarith
        have hΞw : (Xr / (N : ℝ)) * (wfun (Y : ℝ) Xr b' m n - wfun (Y : ℝ) Xr a' r s) =
            (((b' : ℤ) * m * n - (a' : ℤ) * r * s : ℤ) : ℝ) / ((N : ℝ) * (Y : ℝ)) := by
          unfold wfun
          have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
          push_cast
          field_simp [hXr0.ne', hYr0.ne', hNr]
        rw [ker_split hN ψ θ j (Xr / (N : ℝ)) (wfun (Y : ℝ) Xr b' m n) (wfun (Y : ℝ) Xr a' r s)
          _ a' b' hΞw hYr0.ne']
        rw [hrep _ _ hw1.1 hw1.2 hw2.1 hw2.2]
        have hbm : Nat.Coprime (b' * m) (Qmod N q) := (hbQ b' hb').mul_left (hmQ m hαm)
        have har : Nat.Coprime (a' * r) (Qmod N q) := (hbQ a' ha').mul_left (hmQ r hαr)
        have hPhi_eq := hPhi hbm har (hβN n hβn) (hβN s hβs)
        have hdiff_eq : ((b' : ℤ) * m * n - (a' : ℤ) * r * s) =
            ((((b' * m) * n : ℕ) : ℤ) - (((a' * r) * s : ℕ) : ℤ)) := by push_cast; ring
        rw [hdiff_eq, hPhi_eq]
        simp only [Finset.sum_product]
        have hpull0 :
            ((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
              α m * star (α r) * β n * star (β s) *
              (((∑ ψk ∈ kerChars N (qPartN N q),
                  ∑ ω₁ : DirichletCharacter ℂ (qPartC N q),
                  ∑ ω₂ : DirichletCharacter ℂ (qPartC N q),
                  ∑ χ : DirichletCharacter ℂ (Qmod N (qPartN N q)),
                    phiCoeff N (qPartN N q) j₁ χ (χ * ψk) *
                      (χ ((b' * m * n : ℕ) : ZMod (Qmod N (qPartN N q))) *
                        ω₁ ((b' * m : ℕ) : ZMod (qPartC N q)) *
                        addCoeff (qPartC N q) c₂c n ω₁) *
                      star ((χ * ψk) ((a' * r * s : ℕ) : ZMod (Qmod N (qPartN N q))) *
                        ω₂ ((a' * r : ℕ) : ZMod (qPartC N q)) *
                        addCoeff (qPartC N q) c₂c s ω₂)) *
                ∫ p : ℝ × ℝ, F p *
                  ((wfun (Y : ℝ) Xr b' m n : ℝ) : ℂ) ^ (Complex.I * (p.1 : ℂ)) *
                  ((wfun (Y : ℝ) Xr a' r s : ℝ) : ℂ) ^ (Complex.I * (p.2 : ℂ))) *
                ee (-(θ * (b' : ℝ))) * ee (θ * (a' : ℝ))) =
            (∑ ψk ∈ kerChars N (qPartN N q),
              ∑ ω₁ : DirichletCharacter ℂ (qPartC N q),
              ∑ ω₂ : DirichletCharacter ℂ (qPartC N q),
              ∑ χ : DirichletCharacter ℂ (Qmod N (qPartN N q)),
                phiCoeff N (qPartN N q) j₁ χ (χ * ψk) *
                  (χ ((b' * m * n : ℕ) : ZMod (Qmod N (qPartN N q))) *
                    ω₁ ((b' * m : ℕ) : ZMod (qPartC N q)) *
                    addCoeff (qPartC N q) c₂c n ω₁) *
                  star ((χ * ψk) ((a' * r * s : ℕ) : ZMod (Qmod N (qPartN N q))) *
                    ω₂ ((a' * r : ℕ) : ZMod (qPartC N q)) *
                    addCoeff (qPartC N q) c₂c s ω₂)) *
            (((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
              α m * star (α r) * β n * star (β s) *
              (∫ p : ℝ × ℝ, F p *
                ((wfun (Y : ℝ) Xr b' m n : ℝ) : ℂ) ^ (Complex.I * (p.1 : ℂ)) *
                ((wfun (Y : ℝ) Xr a' r s : ℝ) : ℂ) ^ (Complex.I * (p.2 : ℂ))) *
              ee (-(θ * (b' : ℝ))) * ee (θ * (a' : ℝ))) := by ring
        rw [hpull0]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ψk _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω₁ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω₂ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun χ _ => ?_
        have hstar_ee : star (ee (-(θ * (a' : ℝ)))) = ee (θ * (a' : ℝ)) := by
          rw [star_ee, neg_neg]
        have hχ1 : χ ((b' * m * n : ℕ) : ZMod Q₁) =
            χ (b' : ZMod Q₁) * χ (m : ZMod Q₁) * χ (n : ZMod Q₁) := by
          simp only [Nat.cast_mul, map_mul]
        have hχ2 : (χ * ψk) ((a' * r * s : ℕ) : ZMod Q₁) =
            (χ * ψk) (a' : ZMod Q₁) * (χ * ψk) (r : ZMod Q₁) * (χ * ψk) (s : ZMod Q₁) := by
          simp only [Nat.cast_mul, map_mul]
        have hω1 : ω₁ ((b' * m : ℕ) : ZMod qC) = ω₁ (b' : ZMod qC) * ω₁ (m : ZMod qC) := by
          simp only [Nat.cast_mul, map_mul]
        have hω2 : ω₂ ((a' * r : ℕ) : ZMod qC) = ω₂ (a' : ZMod qC) * ω₂ (r : ZMod qC) := by
          simp only [Nat.cast_mul, map_mul]
        rw [hχ1, hχ2, hω1, hω2]
        simp only [wB1, f1, g1, ha'I, hb'I, and_self, ↓reduceIte, star_mul,
          Complex.star_def, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
          Complex.ofReal_mul]
        simp only [← Complex.star_def, RingHom.id_apply, hstar_ee]
        dsimp only [qN, qC]
        ring
    unfold GθX
    have hrew : (∑ a' ∈ AYX x N k lam Y, ∑ b' ∈ AYX x N k lam Y,
        ∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
          ((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
            α m * star (α r) * β n * star (β s) *
            kerθ N ψ Y θ ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b') =
        ∑ a' ∈ AYX x N k lam Y, ∑ b' ∈ AYX x N k lam Y,
        ∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
        ∑ pidx ∈ kerChars N qN ×ˢ ((Finset.univ : Finset (DirichletCharacter ℂ qC)) ×ˢ
            ((Finset.univ : Finset (DirichletCharacter ℂ qC)) ×ˢ
              (Finset.univ : Finset (DirichletCharacter ℂ Q₁)))),
          phiCoeff N qN j₁ pidx.2.2.2 (pidx.2.2.2 * pidx.1) *
            ((wB1 pidx.2.1 b' * pidx.2.2.2 (b' : ZMod Q₁)) *
              (f1 pidx.2.1 m * pidx.2.2.2 (m : ZMod Q₁)) *
              (g1 pidx.2.1 n * pidx.2.2.2 (n : ZMod Q₁))) *
            (star (wB1 pidx.2.2.1 a' * (pidx.2.2.2 * pidx.1) (a' : ZMod Q₁)) *
              star (f1 pidx.2.2.1 r * (pidx.2.2.2 * pidx.1) (r : ZMod Q₁)) *
              star (g1 pidx.2.2.1 s * (pidx.2.2.2 * pidx.1) (s : ZMod Q₁))) *
            ∫ p : ℝ × ℝ, F p *
              ((wfun (Y : ℝ) Xr b' m n : ℝ) : ℂ) ^ (Complex.I * (p.1 : ℂ)) *
              ((wfun (Y : ℝ) Xr a' r s : ℝ) : ℂ) ^ (Complex.I * (p.2 : ℂ)) :=
      Finset.sum_congr rfl fun a' ha' => Finset.sum_congr rfl fun b' hb' =>
        Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun r hr =>
          Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun s hs =>
            hterm a' ha' b' hb' m hm r hr n hn s hs
    rw [hrew, sum6_pull]
    simp only [Finset.sum_product]
    refine Finset.sum_congr rfl fun ψk _ => Finset.sum_congr rfl fun ω₁ _ =>
      Finset.sum_congr rfl fun ω₂ _ => Finset.sum_congr rfl fun χ _ => ?_
    rw [reorder6]
    have hpull : (∑ p ∈ AYX x N k lam Y ×ˢ (Finset.Ioc a b ×ˢ Finset.Ioc c₂ d₂),
        ∑ p' ∈ AYX x N k lam Y ×ˢ (Finset.Ioc a b ×ˢ Finset.Ioc c₂ d₂),
          phiCoeff N qN j₁ χ (χ * ψk) *
            ((wB1 ω₁ p.1 * χ (p.1 : ZMod Q₁)) * (f1 ω₁ p.2.1 * χ (p.2.1 : ZMod Q₁)) *
              (g1 ω₁ p.2.2 * χ (p.2.2 : ZMod Q₁))) *
            (star (wB1 ω₂ p'.1 * (χ * ψk) (p'.1 : ZMod Q₁)) *
              star (f1 ω₂ p'.2.1 * (χ * ψk) (p'.2.1 : ZMod Q₁)) *
              star (g1 ω₂ p'.2.2 * (χ * ψk) (p'.2.2 : ZMod Q₁))) *
            ∫ q_ : ℝ × ℝ, F q_ *
              ((wfun (Y : ℝ) Xr p.1 p.2.1 p.2.2 : ℝ) : ℂ) ^ (Complex.I * (q_.1 : ℂ)) *
              ((wfun (Y : ℝ) Xr p'.1 p'.2.1 p'.2.2 : ℝ) : ℂ) ^ (Complex.I * (q_.2 : ℂ))) =
        phiCoeff N qN j₁ χ (χ * ψk) *
          ∑ p ∈ AYX x N k lam Y ×ˢ (Finset.Ioc a b ×ˢ Finset.Ioc c₂ d₂),
          ∑ p' ∈ AYX x N k lam Y ×ˢ (Finset.Ioc a b ×ˢ Finset.Ioc c₂ d₂),
            ((wB1 ω₁ p.1 * χ (p.1 : ZMod Q₁)) * (f1 ω₁ p.2.1 * χ (p.2.1 : ZMod Q₁)) *
              (g1 ω₁ p.2.2 * χ (p.2.2 : ZMod Q₁))) *
            (star (wB1 ω₂ p'.1 * (χ * ψk) (p'.1 : ZMod Q₁)) *
              star (f1 ω₂ p'.2.1 * (χ * ψk) (p'.2.1 : ZMod Q₁)) *
              star (g1 ω₂ p'.2.2 * (χ * ψk) (p'.2.2 : ZMod Q₁))) *
            ∫ q_ : ℝ × ℝ, F q_ *
              ((wfun (Y : ℝ) Xr p.1 p.2.1 p.2.2 : ℝ) : ℂ) ^ (Complex.I * (q_.1 : ℂ)) *
              ((wfun (Y : ℝ) Xr p'.1 p'.2.1 p'.2.2 : ℝ) : ℂ) ^ (Complex.I * (q_.2 : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p' _ => by ring
    rw [hpull]
    refine congrArg (phiCoeff N qN j₁ χ (χ * ψk) * ·) ?_
    have hwpos : ∀ p ∈ AYX x N k lam Y ×ˢ (Finset.Ioc a b ×ˢ Finset.Ioc c₂ d₂),
        0 < wfun (Y : ℝ) Xr p.1 p.2.1 p.2.2 := by
      intro p hp
      obtain ⟨hp1, hp23⟩ := Finset.mem_product.mp hp
      obtain ⟨hp2, hp3⟩ := Finset.mem_product.mp hp23
      unfold wfun
      have h1 := hAY_pos p.1 hp1; have h2 := hI1_pos p.2.1 hp2; have h3 := hI2_pos p.2.2 hp3
      have hprod : (0 : ℝ) < ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (by positivity)
      positivity
    rw [bilinear_integral _ _ _ _ _ _ hwpos hwpos F hFi]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [P1, P2, P3_eq_prod]
  -- Step 2: Uniform bounds on `wB1, f1, g1` and side mean values for each `ω : Char qC`.
  have hwB1_le : ∀ ω b', ‖wB1 ω b'‖ ≤ 1 := by
    intro ω b'
    dsimp [wB1]
    split_ifs
    · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        RCLike.norm_conj, norm_ee, mul_one]
      have h1 : |η ((b' : ℝ) / (Y : ℝ))| ≤ 1 := by
        have := hη.2.2 ((b' : ℝ) / (Y : ℝ))
        rw [abs_of_nonneg this.1]; exact this.2
      have h2 := hh b'
      have h3 := DirichletCharacter.norm_le_one ω (b' : ZMod qC)
      calc |η _| * ‖h b'‖ * ‖ω _‖ ≤ 1 * 1 * 1 :=
            mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) h3 (norm_nonneg _) (by positivity)
        _ = 1 := by ring
    · simp
  have hwB1_supp : ∀ ω b', ¬ (Y ≤ b' ∧ b' ≤ 4 * Y) → wB1 ω b' = 0 := by
    intro ω b' hnot; simp [wB1, hnot]
  have hf1_le : ∀ ω m, ‖f1 ω m‖ ≤ K := fun ω m => by
    dsimp [f1]; rw [norm_mul]
    calc ‖α m‖ * ‖ω _‖ ≤ K * 1 :=
          mul_le_mul (hα m) (DirichletCharacter.norm_le_one ω _) (norm_nonneg _) hK0
      _ = K := mul_one K
  have hg1_le : ∀ ω n, ‖g1 ω n‖ ≤ K := fun ω n => by
    dsimp [g1]; rw [norm_mul]
    calc ‖β n‖ * ‖addCoeff qC c₂c n ω‖ ≤ K * 1 :=
          mul_le_mul (hβ n) (norm_addCoeff_le qC c₂c n ω) (norm_nonneg _) hK0
      _ = K := mul_one K
  have hM_side : ∀ (ω : DirichletCharacter ℂ qC) (χ : DirichletCharacter ℂ Q₁) (t : ℝ),
      |t| ≤ x ^ 3 →
      ‖∑ m ∈ Finset.Ioc a b, f1 ω m * χ (m : ZMod Q₁) * (m : ℂ) ^ (Complex.I * (t : ℂ))‖ ≤ KM := by
    intro ω χ t ht
    let ξ0 : DirichletCharacter ℂ (Q₁ * qC) := mulCharProd hcop χ ω
    let ξ : DirichletCharacter ℂ (Qmod N q) := hQmul ▸ ξ0
    have heq : (∑ m ∈ Finset.Ioc a b, f1 ω m * χ (m : ZMod Q₁) * (m : ℂ) ^ (Complex.I * (t : ℂ))) =
        ∑ m ∈ Finset.Ioc a b, α m * ξ (m : ZMod (Qmod N q)) * (m : ℂ) ^ (Complex.I * (t : ℂ)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      have hξm : ξ (m : ZMod (Qmod N q)) = χ (m : ZMod Q₁) * ω (m : ZMod qC) := by
        have hcast : ∀ (n₁ n₂ : ℕ) (he : n₁ = n₂) (c : DirichletCharacter ℂ n₁),
            (he ▸ c) (m : ZMod n₂) = c (m : ZMod n₁) := by rintro n₁ _ rfl c; rfl
        rw [show ξ (m : ZMod (Qmod N q)) = ξ0 (m : ZMod (Q₁ * qC)) from hcast _ _ hQmul ξ0,
          mulCharProd_natCast]
      rw [hξm]; dsimp [f1]; ring
    rw [heq]
    exact hM_all ξ t ht
  set Kb := CB ^ 2 * (80 * (Q₁.totient : ℝ) * (T + (U : ℝ) / (Q₁ : ℝ)) * S)
  set Ks := CB ^ 2 * (304 * (T / H) ^ 3 * (Q₁.totient : ℝ) * (T + (U : ℝ) / (Q₁ : ℝ)) * S) +
      ρ ^ 2 * (80 * (Q₁.totient : ℝ) * (T + (U : ℝ) / (Q₁ : ℝ)) * S) +
      CB ^ 2 * KM ^ 2 * KN
  have hCB0 : 0 ≤ CB := by
    have hV0 : 0 ≤ VmassX x N k lam :=
      Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    positivity
  have hS0 : 0 ≤ S := by
    have hU1 : (1 : ℝ) ≤ (U : ℝ) := by
      have : 1 ≤ U := by dsimp [U]; nlinarith
      exact_mod_cast this
    have hlogU0 : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg hU1
    positivity
  have hT0 : 0 < T := by dsimp [T]; positivity
  have hH0 : 0 < H := lt_of_lt_of_le hT0 hTH
  have hKb0 : 0 ≤ Kb := by positivity
  have hKs0 : 0 ≤ Ks := by positivity
  have hP1_bounds : ∀ ω₁ : DirichletCharacter ℂ qC,
      (∀ s, ∑ χ : DirichletCharacter ℂ Q₁, ∫ τ, wt T (s / 2) τ * ‖P1 ω₁ χ τ‖ ^ 2 ≤ Kb) ∧
      (∀ s, |s| ≤ x → ∑ χ : DirichletCharacter ℂ Q₁, ∫ τ, wt T (s / 2) τ * ‖P1 ω₁ χ τ‖ ^ 2 ≤ Ks) := by
    intro ω₁
    refine sum_side_boundsX (Q₁ := Q₁) hQ₁_pos hM₁ hM₂ ha hb hc hd hK0
      hCB0 hKM hρ (by positivity) hTH hHx3 C31 hC31 hdiv
      (Bs := fun χ τ => ∑ b' ∈ AYX x N k lam Y, wB1 ω₁ b' * χ (b' : ZMod Q₁) *
        (b' : ℂ) ^ (Complex.I * (τ : ℂ)))
      (fun χ => continuous_dpoly _ hAY_pos _)
      (fun χ τ => norm_sum_AYX_le hF hB0 hL1gt Y _ (fun b' => by
        rw [norm_mul]
        exact mul_le_one₀ (hwB1_le ω₁ b') (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)) τ)
      (f1 ω₁) (g1 ω₁) (hf1_le ω₁) (hg1_le ω₁) (P1 ω₁)
      (fun χ τ => norm_P3 _ _ _ hAY_pos hI1_pos hI2_pos _ _ _ hYr0 hXr0 τ)
      (hM_side ω₁)
      (fun s => hExc_all (wB1 ω₁) (hwB1_le ω₁) (hwB1_supp ω₁) s)
      (fun T₀ E hEm hEs hEv => hLS_all (g1 ω₁) (hg1_le ω₁) T₀ E hEm hEs hEv)
  have hP2_norm_neg : ∀ ω₂ χ' τ, ‖P2 ω₂ χ' (-τ)‖ = ‖P1 ω₂ χ' τ‖ := by
    intro ω₂ χ' τ
    rw [norm_P3 _ _ _ hAY_pos hI1_pos hI2_pos _ _ _ hYr0 hXr0 (-τ),
        norm_P3 _ _ _ hAY_pos hI1_pos hI2_pos _ _ _ hYr0 hXr0 τ,
        norm_mul, norm_mul]
    rw [star_sum_dpoly hAY_pos, star_sum_dpoly hI1_pos, star_sum_dpoly hI2_pos]
  have hP2_bounds : ∀ (ψk : DirichletCharacter ℂ Q₁) (ω₂ : DirichletCharacter ℂ qC),
      (∀ s, ∑ χ : DirichletCharacter ℂ Q₁, ∫ τ, wt T (s / 2) τ * ‖P2 ω₂ (χ * ψk) τ‖ ^ 2 ≤ Kb) ∧
      (∀ s, |s| ≤ x → ∑ χ : DirichletCharacter ℂ Q₁, ∫ τ, wt T (s / 2) τ * ‖P2 ω₂ (χ * ψk) τ‖ ^ 2 ≤ Ks) := by
    intro ψk ω₂
    have hshift : ∀ s, (∑ χ : DirichletCharacter ℂ Q₁, ∫ τ, wt T (s / 2) τ * ‖P2 ω₂ (χ * ψk) τ‖ ^ 2) =
        ∑ χ : DirichletCharacter ℂ Q₁, ∫ τ, wt T ((-s) / 2) τ * ‖P1 ω₂ χ τ‖ ^ 2 := by
      intro s
      trans ∑ χ : DirichletCharacter ℂ Q₁, ∫ τ, wt T (s / 2) τ * ‖P2 ω₂ χ τ‖ ^ 2
      · exact Fintype.sum_equiv (Equiv.mulRight ψk) _ _ fun _ => rfl
      · refine Finset.sum_congr rfl fun χ _ => ?_
        rw [← MeasureTheory.integral_neg_eq_self (fun τ => wt T (s / 2) τ * ‖P2 ω₂ χ τ‖ ^ 2)]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
        dsimp only
        rw [hP2_norm_neg ω₂ χ τ]
        congr 1
        unfold wt
        congr 2
        rw [show -τ - s / 2 = -(τ - (-s) / 2) by ring, abs_neg]
    exact ⟨fun s => by rw [hshift s]; exact (hP1_bounds ω₂).1 (-s),
           fun s hs => by rw [hshift s]; exact (hP1_bounds ω₂).2 (-s) (by rwa [abs_neg])⟩
  -- Step 3: Apply `sum_fourier_bound` for each `(ψk, ω₁, ω₂)` and sum.
  have hCP_bound : ∀ ω χ τ, ‖P1 ω χ τ‖ ≤ (AYX x N k lam Y).card * (Finset.Ioc a b).card *
      (Finset.Ioc c₂ d₂).card * K ^ 2 := by
    intro ω χ τ
    refine (norm_P3_le _ _ _ _ _ _ hYr0 hXr0 hAY_pos hI1_pos hI2_pos τ).trans ?_
    calc ∑ b' ∈ AYX x N k lam Y, ∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
          ‖(wB1 ω b' * χ (b' : ZMod Q₁)) * (f1 ω m * χ (m : ZMod Q₁)) * (g1 ω n * χ (n : ZMod Q₁))‖
        ≤ ∑ _b' ∈ AYX x N k lam Y, ∑ _m ∈ Finset.Ioc a b, ∑ _n ∈ Finset.Ioc c₂ d₂, K ^ 2 := by
          refine Finset.sum_le_sum fun b' _ => Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => ?_
          rw [norm_mul, norm_mul, norm_mul (wB1 ω b'), norm_mul (f1 ω m), norm_mul (g1 ω n)]
          have h1 : ‖wB1 ω b'‖ * ‖χ (b' : ZMod Q₁)‖ ≤ 1 :=
            mul_le_one₀ (hwB1_le ω b') (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
          have h2 : ‖f1 ω m‖ * ‖χ (m : ZMod Q₁)‖ ≤ K :=
            (mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)).trans (hf1_le ω m)
          have h3 : ‖g1 ω n‖ * ‖χ (n : ZMod Q₁)‖ ≤ K :=
            (mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)).trans (hg1_le ω n)
          have h12 : (‖wB1 ω b'‖ * ‖χ (b' : ZMod Q₁)‖) * (‖f1 ω m‖ * ‖χ (m : ZMod Q₁)‖) ≤ 1 * K :=
            mul_le_mul h1 h2 (by positivity) zero_le_one
          calc (‖wB1 ω b'‖ * ‖χ (b' : ZMod Q₁)‖) * (‖f1 ω m‖ * ‖χ (m : ZMod Q₁)‖) *
                (‖g1 ω n‖ * ‖χ (n : ZMod Q₁)‖)
              ≤ (1 * K) * K := mul_le_mul h12 h3 (by positivity) (by positivity)
            _ = K ^ 2 := by ring
      _ = _ := by simp [nsmul_eq_mul]; ring
  set CP := ((AYX x N k lam Y).card : ℝ) * ((Finset.Ioc a b).card : ℝ) *
      ((Finset.Ioc c₂ d₂).card : ℝ) * K ^ 2
  have hinner_sum : ∀ (ψk : DirichletCharacter ℂ Q₁) (ω₁ ω₂ : DirichletCharacter ℂ qC),
      ∑ χ : DirichletCharacter ℂ Q₁, ‖∫ p : ℝ × ℝ, F p * P1 ω₁ χ p.1 * P2 ω₂ (χ * ψk) p.2‖ ≤
        Cρ / Ξa * ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi)) := by
    intro ψk ω₁ ω₂
    refine sum_fourier_bound Finset.univ F hFc (by positivity) hΛ0 hT₂ hΛx
      hKs0 hKb0 hFb
      (fun χ => P1 ω₁ χ) (fun χ => P2 ω₂ (χ * ψk))
      (fun χ _ => continuous_P3 _ _ _ hAY_pos hI1_pos hI2_pos _ _ _ hYr0 hXr0)
      (fun χ _ => continuous_P3 _ _ _ hAY_pos hI1_pos hI2_pos _ _ _ hYr0 hXr0)
      CP (fun χ _ τ => hCP_bound ω₁ χ τ)
      (fun χ _ τ => by
        have := hP2_norm_neg ω₂ (χ * ψk) (-τ)
        rw [neg_neg] at this; rw [this]; exact hCP_bound ω₂ (χ * ψk) (-τ))
      (hP1_bounds ω₁).1 (hP1_bounds ω₁).2 (hP2_bounds ψk ω₂).1 (hP2_bounds ψk ω₂).2
  rw [hGeq]
  calc ‖∑ ψk ∈ kerChars N qN, ∑ ω₁ : DirichletCharacter ℂ qC, ∑ ω₂ : DirichletCharacter ℂ qC,
        ∑ χ : DirichletCharacter ℂ Q₁,
          phiCoeff N qN j₁ χ (χ * ψk) *
            ∫ p : ℝ × ℝ, F p * P1 ω₁ χ p.1 * P2 ω₂ (χ * ψk) p.2‖
      ≤ ∑ ψk ∈ kerChars N qN, ∑ ω₁ : DirichletCharacter ℂ qC, ∑ ω₂ : DirichletCharacter ℂ qC,
        ∑ χ : DirichletCharacter ℂ Q₁,
          ‖phiCoeff N qN j₁ χ (χ * ψk) *
            ∫ p : ℝ × ℝ, F p * P1 ω₁ χ p.1 * P2 ω₂ (χ * ψk) p.2‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)))
    _ ≤ ∑ ψk ∈ kerChars N qN, ∑ ω₁ : DirichletCharacter ℂ qC, ∑ ω₂ : DirichletCharacter ℂ qC,
        ((qN : ℝ) / (Q₁.totient : ℝ)) *
          (∑ χ : DirichletCharacter ℂ Q₁, ‖∫ p : ℝ × ℝ, F p * P1 ω₁ χ p.1 * P2 ω₂ (χ * ψk) p.2‖) := by
        refine Finset.sum_le_sum fun ψk _ => Finset.sum_le_sum fun ω₁ _ => Finset.sum_le_sum fun ω₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun χ _ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_phiCoeff_le hN hqN_pos j₁ χ (χ * ψk)) (norm_nonneg _)
    _ ≤ ∑ _ψk ∈ kerChars N qN, ∑ _ω₁ : DirichletCharacter ℂ qC, ∑ _ω₂ : DirichletCharacter ℂ qC,
        ((qN : ℝ) / (Q₁.totient : ℝ)) *
          (Cρ / Ξa * ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi))) :=
        Finset.sum_le_sum fun ψk _ => Finset.sum_le_sum fun ω₁ _ => Finset.sum_le_sum fun ω₂ _ =>
          mul_le_mul_of_nonneg_left (hinner_sum ψk ω₁ ω₂) (by positivity)
    _ = ((kerChars N qN).card : ℝ) * (Fintype.card (DirichletCharacter ℂ qC) : ℝ) *
          (Fintype.card (DirichletCharacter ℂ qC) : ℝ) *
          (((qN : ℝ) / (Q₁.totient : ℝ)) *
            (Cρ / Ξa * ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi)))) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ (((q : ℝ) ^ 2) / (Q₁.totient : ℝ)) *
          (Cρ / Ξa * ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi))) := by
        have hker : ((kerChars N qN).card : ℝ) ≤ (qN : ℝ) := by
          exact_mod_cast card_kerChars_le hN hqN_pos
        have hcardC : (Fintype.card (DirichletCharacter ℂ qC) : ℝ) ≤ (qC : ℝ) := by
          have hch := card_chars_le qC
          rw [Finset.card_univ] at hch
          exact_mod_cast hch
        have hqmulR : (qN : ℝ) * (qC : ℝ) = (q : ℝ) := by exact_mod_cast qPartN_mul_qPartC N hq
        have hpre : ((kerChars N qN).card : ℝ) * (Fintype.card (DirichletCharacter ℂ qC) : ℝ) *
            (Fintype.card (DirichletCharacter ℂ qC) : ℝ) * ((qN : ℝ) / (Q₁.totient : ℝ)) ≤
            ((q : ℝ) ^ 2) / (Q₁.totient : ℝ) := by
          have h1 : ((kerChars N qN).card : ℝ) * (Fintype.card (DirichletCharacter ℂ qC) : ℝ) *
              (Fintype.card (DirichletCharacter ℂ qC) : ℝ) * (qN : ℝ) ≤ (q : ℝ) ^ 2 := by
            calc ((kerChars N qN).card : ℝ) * (Fintype.card (DirichletCharacter ℂ qC) : ℝ) *
                  (Fintype.card (DirichletCharacter ℂ qC) : ℝ) * (qN : ℝ)
                ≤ (qN : ℝ) * (qC : ℝ) * (qC : ℝ) * (qN : ℝ) := by gcongr
              _ = ((qN : ℝ) * (qC : ℝ)) ^ 2 := by ring
              _ = (q : ℝ) ^ 2 := by rw [hqmulR]
          calc ((kerChars N qN).card : ℝ) * (Fintype.card (DirichletCharacter ℂ qC) : ℝ) *
                (Fintype.card (DirichletCharacter ℂ qC) : ℝ) * ((qN : ℝ) / (Q₁.totient : ℝ))
              = (((kerChars N qN).card : ℝ) * (Fintype.card (DirichletCharacter ℂ qC) : ℝ) *
                  (Fintype.card (DirichletCharacter ℂ qC) : ℝ) * (qN : ℝ)) / (Q₁.totient : ℝ) := by ring
            _ ≤ (q : ℝ) ^ 2 / (Q₁.totient : ℝ) :=
                div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
        have hnonneg : 0 ≤ Cρ / Ξa * ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi)) := by
          positivity
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hpre hnonneg

/-! ## Main theorem: `Prop33XStmt` -/

set_option maxHeartbeats 1600000 in
theorem prop33X : Prop33XStmt := by
  intro θ₂ ζ ι ϱ C E ζβ k hP η ψ hη hψ
  have hP' := hP
  obtain ⟨hθ0, hθ12, hθζ, hζ1, hζ56, hι, hθι, hϱ, hC0, hE0, hζβ, hF0, hk, hιk⟩ := hP'
  obtain ⟨_, _, hA0_gt1, _, hD1_pos, _, _, _, hB0_ge_D1, hB0_ge_1000⟩ := paramHypX_facts hP
  set A₀ := A0par C E ζ ζβ ι ϱ k with hA₀
  set Es := EsParX E A₀ with hEs
  set D₁ := D1ParX C E A₀ with hD₁
  set A₁ := (Es + 2 * C + 2) / 2 with hA₁
  set B₀ := B0parX C E ζ ζβ ι ϱ k with hB₀
  set Ktail := E + 10 * A₀ + 4 * C + 20 with hKt
  have hA1e : 2 * A₁ = E + 9 * A₀ + 1 + 2 * C + 2 := by rw [hA₁, hEs]; unfold EsParX; ring
  have hD1e : 2 * D₁ = E + 9 * A₀ + 1 + 2 * A₀ + 4 * C + 3 := by rw [hD₁]; unfold D1ParX EsParX; ring
  have hB0_ge2 : 2 ≤ B₀ := by linarith only [hB0_ge_1000]
  have hB0_pos : 0 < B₀ := by linarith only [hB0_ge_1000]
  have hexpo143 : (8 * D₁ + 4 * (k : ℝ) + 5) / B₀ ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ hB0_pos (by norm_num)]; linarith only [hB0_ge_D1]
  -- Analytic inputs
  obtain ⟨Cρ, hCρ, h41'⟩ := KcShiftTII.L41.lem41 ψ rhoFX hψ isRho_rhoFX
  obtain ⟨C31, hC31, hdiv⟩ := divisor_moment
  obtain ⟨x142, hx142, h142⟩ := Conjectures.Goldbach.KcShiftLem142LargeSieveShortFrequency
  obtain ⟨x143, hx143, h143⟩ := exc_boundX θ₂ B₀ D₁ hθ0 hθ12 hB0_ge2 k hk hD1_pos
  -- Thresholds for polylog vs power comparisons
  obtain ⟨x₁, hx₁, hpl1⟩ := polylog_leX (E + 9 * A₀ + 4 * C + 3) 1 (by positivity) one_pos
  obtain ⟨x₂, hx₂, hpl2⟩ := polylog_leX A₀ 3 (by linarith) (by norm_num)
  obtain ⟨x₃, hx₃, hpl3⟩ := polylog_le_rpow (2 * A₀ + Ktail) 5 (1 / 1000 : ℝ) (by positivity)
    (by norm_num) (by norm_num)
  obtain ⟨x₄, hx₄, hpl4⟩ := polylog_leX (A₀ + Ktail) 3 (by positivity) (by norm_num)
  set c₀ : ℝ := 3 * Real.pi * Cρ * (12000000 * C31 + 5760) with hc₀
  refine ⟨16 * c₀ + 1, by positivity,
    max (max (max x142 x143) (max x₁ x₂)) (max (max x₃ x₄) 10),
    le_trans hx142 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), ?_⟩
  intro x hx N hN lam M₁ M₂ a b c₂ d₂ α β hD hMs h hh Y hY hne
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨hxx142, hxx143⟩, hxx₁, hxx₂⟩, ⟨hxx₃, hxx₄⟩, hx10⟩ := hx
  obtain ⟨hFam, hRan, hCo⟩ := hD
  obtain ⟨hM₁x, hM₂x, hXlow, hXx, hNX, ha, hb, hc, hd⟩ := hRan
  have hx3 : 3 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  set L := Real.log x with hL
  have hL1 : 1 ≤ L := by
    have : Real.exp 1 ≤ x := le_trans Real.exp_one_lt_d9.le (by linarith)
    rwa [hL, Real.le_log_iff_exp_le hx0]
  have hL0 : 0 < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos (by
    have : Real.exp 1 < x := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
    exact (Real.lt_log_iff_exp_lt hx0).mpr this)
  have hpos : 0 < lam 1 := lt_of_lt_of_le (by positivity) hFam.1
  have hM₁1 : 1 ≤ M₁ := by
    have : (1 : ℝ) ≤ (M₁ : ℝ) := (Real.one_le_rpow (by linarith) (by norm_num)).trans hM₁x
    exact_mod_cast this
  have hM₂1 : 1 ≤ M₂ := by
    have : (1 : ℝ) ≤ (M₂ : ℝ) := (Real.one_le_rpow (by linarith) (by norm_num)).trans hM₂x
    exact_mod_cast this
  have hM₁r : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁1
  have hM₂r : (1 : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hM₂1
  set Xr : ℝ := ((M₁ * M₂ : ℕ) : ℝ) with hXr
  have hXr' : Xr = (M₁ : ℝ) * (M₂ : ℝ) := by rw [hXr]; push_cast; ring
  have hXrx : Xr ≤ x := by rw [hXr']; exact hXx
  set Na : ℝ := (N.natAbs : ℝ) with hNa
  have hNpos : 0 < N.natAbs := Int.natAbs_pos.mpr hN
  have hNa1 : 1 ≤ Na := by rw [hNa]; exact_mod_cast hNpos
  have hNaX : Na ≤ Xr / 250 := by rw [hNa, hXr']; exact hNX
  have hNax : Na ≤ x := by linarith
  have hΞa : Xr / Na = |Xr / (N : ℝ)| := by
    rw [abs_div, abs_of_pos (by rw [hXr']; positivity), hNa, Nat.cast_natAbs, Int.cast_abs]
  have hΞ10 : 10 ≤ Xr / Na := by
    rw [le_div_iff₀ (by linarith)]; linarith
  set V := VmassX x N k lam with hV
  have hV0 : 0 ≤ V := by
    unfold V VmassX
    exact Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun ℓ _ => by positivity
  have hLB : L ^ B₀ ≤ Real.exp (lam 1) := by
    rw [Real.rpow_def_of_pos hL0]
    exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact hFam.1)
  have hlamζ : Real.exp (lam 1) ≤ Real.exp (L ^ ζ) := by
    apply Real.exp_le_exp.mpr
    have h1 := lam_le_topX hpos hFam.2.2 ⟨0, hk⟩
    simp only [Fin.val_mk, zero_add] at h1
    have h2 : L ^ θ₂ ≤ L ^ ζ := Real.rpow_le_rpow_of_exponent_le hL1 hθζ.le
    linarith [hFam.2.1]
  have hLA1 : 1 ≤ L ^ A₀ := Real.one_le_rpow hL1 (by linarith)
  have hLA_lt_exp : L ^ A₀ < Real.exp (lam 1) := by
    have h1 : L ^ A₀ < L ^ B₀ := Real.rpow_lt_rpow_of_exponent_lt (by
      have : Real.exp 1 < x := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
      exact (Real.lt_log_iff_exp_lt hx0).mpr this) (by linarith)
    linarith
  set Gb : ℝ := c₀ * V ^ 2 * (Y : ℝ) ^ 2 * Xr * L ^ (-(E + 3 * A₀)) with hGb
  have hpoint : ∀ θ ∈ majorArcs L A₀ Y,
      ‖GθX x N k lam η ψ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y θ‖ ≤ Gb := by
    intro θ hθ
    obtain ⟨_, _, q, hqI, j, _, _, hθj⟩ := hθ
    obtain ⟨hq1, hqL⟩ := Finset.mem_Icc.mp hqI
    have hq : 0 < q := hq1
    have hqLr : (q : ℝ) ≤ L ^ A₀ := le_trans (by exact_mod_cast hqL) (Nat.floor_le (by positivity))
    set lamv := (θ - (j : ℝ) / q) * Y with hlamv
    have hlamv_le : |lamv| ≤ 2 * L ^ A₀ := by
      rw [hlamv, abs_mul, abs_of_pos (by exact_mod_cast hY : (0 : ℝ) < (Y : ℝ))]
      calc |θ - (j : ℝ) / q| * (Y : ℝ) ≤ (2 * L ^ A₀ / (Y : ℝ)) * (Y : ℝ) :=
            mul_le_mul_of_nonneg_right hθj (by positivity)
        _ = 2 * L ^ A₀ := by field_simp
    set Λ := 1 + |lamv| with hΛ
    have hΛ1 : 1 ≤ Λ := by rw [hΛ]; linarith [abs_nonneg lamv]
    have hΛ3 : Λ ≤ 3 * L ^ A₀ := by rw [hΛ]; linarith
    have h3LA : 3 * L ^ A₀ ≤ x := hpl2 x hxx₂
    obtain ⟨F, hFc, hFi, hrep41, hFb41⟩ := h41' (Xr / (N : ℝ)) (by rw [← hΞa]; exact hΞ10) lamv
    have hrep : ∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
        Kf ψ (Xr / N) lamv w w' =
          ∫ p : ℝ × ℝ, F p * ((w : ℝ) : ℂ) ^ (Complex.I * (p.1 : ℂ)) *
            ((w' : ℝ) : ℂ) ^ (Complex.I * (p.2 : ℂ)) := by
      intro w w' h1 h2 h3 h4
      have := hrep41 w w' (by linarith) (by linarith)
      rw [rhoFX_one h1 h2, rhoFX_one h3 h4, mul_one, mul_one] at this
      unfold Kf; rw [this]
    have hFb : ∀ τ₁ τ₂ : ℝ, ‖F (τ₁, τ₂)‖ ≤
        Cρ / (Xr / Na) * wt Λ 0 (τ₁ + τ₂) * wt (Λ * (Xr / Na)) 0 (τ₁ - τ₂) := by
      intro τ₁ τ₂
      rw [wt_zero_eqX (by linarith), wt_zero_eqX (by positivity), hΞa, hΛ]
      exact hFb41 τ₁ τ₂
    set T := Λ * (Xr / Na) / 2 with hT
    set H := T * L ^ Ktail with hH
    have hTpos : 0 < T := by rw [hT]; positivity
    have hTH : T ≤ H := le_mul_of_one_le_right hTpos.le (Real.one_le_rpow hL1 (by positivity))
    have hH_le_x2 : H ≤ x ^ 2 := by
      have h1 : Xr / Na ≤ x := (div_le_self (by rw [hXr']; positivity) hNa1).trans hXrx
      have h2 : Λ * L ^ Ktail ≤ x := by
        calc Λ * L ^ Ktail ≤ (3 * L ^ A₀) * L ^ Ktail :=
              mul_le_mul_of_nonneg_right hΛ3 (Real.rpow_nonneg hL0.le _)
          _ = 3 * L ^ (A₀ + Ktail) := by rw [mul_assoc, ← Real.rpow_add hL0]
          _ ≤ x := hpl4 x hxx₄
      have h3 : T * L ^ Ktail = (Λ * L ^ Ktail) * (Xr / Na) / 2 := by rw [hT]; ring
      rw [hH, h3]
      nlinarith only [mul_le_mul h2 h1 (by positivity) hx0.le]
    have hHx3 : x / 2 + H ≤ x ^ 3 := by nlinarith only [hx10, hH_le_x2]
    have hD_ge1 : 1 ≤ 2 * H := by
      have hT5 : 5 ≤ T := by rw [hT]; nlinarith only [hΛ1, hΞ10]
      linarith only [hTH, hT5]
    have hD_le4x2 : 2 * H ≤ 4 * x ^ 2 := by nlinarith only [hH_le_x2, sq_nonneg x]
    -- Bounds on `Q₁ = Qmod N (qPartN N q)`
    set qN := qPartN N q with hqN
    set Q₁ := Qmod N qN with hQ₁
    have hqN_le : (qN : ℝ) ≤ (q : ℝ) := by exact_mod_cast qPartN_le N hq
    have hQ₁_le_Q : (Q₁ : ℝ) ≤ Na * L ^ A₀ := by
      rw [hQ₁, Qmod, Nat.cast_mul, ← hNa]
      exact mul_le_mul_of_nonneg_left (hqN_le.trans hqLr) (by positivity)
    have hQ₁_le_x2 : (Q₁ : ℝ) ≤ x ^ 2 := by
      have h1 : Na * L ^ A₀ ≤ x * x :=
        mul_le_mul hNax (by linarith only [h3LA, hΛ3, hΛ1]) (by positivity) hx0.le
      nlinarith only [hQ₁_le_Q, h1]
    have hQ₁D : (Q₁ : ℝ) * (2 * H + 2) ≤ x ^ (1 + 1 / 1000 : ℝ) := by
      have h1 : (Q₁ : ℝ) * (2 * H) ≤ 3 * L ^ (2 * A₀ + Ktail) * x := by
        have hQNa : (Q₁ : ℝ) = Na * (qN : ℝ) := by rw [hQ₁, Qmod, Nat.cast_mul, hNa]
        have h2H : 2 * H = Λ * (Xr / Na) * L ^ Ktail := by rw [hH, hT]; ring
        rw [hQNa, h2H]
        have hcancel : Na * (qN : ℝ) * (Λ * (Xr / Na) * L ^ Ktail) =
            ((qN : ℝ) * Λ * L ^ Ktail) * Xr := by field_simp [show Na ≠ 0 by linarith]
        rw [hcancel]
        have hfac : (qN : ℝ) * Λ * L ^ Ktail ≤ 3 * L ^ (2 * A₀ + Ktail) := by
          calc (qN : ℝ) * Λ * L ^ Ktail
              ≤ L ^ A₀ * (3 * L ^ A₀) * L ^ Ktail := by gcongr; exact hqN_le.trans hqLr
            _ = 3 * (L ^ A₀ * L ^ A₀ * L ^ Ktail) := by ring
            _ = 3 * L ^ (2 * A₀ + Ktail) := by
                rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]; congr 2; ring
        exact mul_le_mul hfac hXrx (by rw [hXr']; positivity) (by positivity)
      have h2 : (Q₁ : ℝ) * 2 ≤ 2 * L ^ (2 * A₀ + Ktail) * x := by
        have hLA_le : L ^ A₀ ≤ L ^ (2 * A₀ + Ktail) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        calc (Q₁ : ℝ) * 2 ≤ (Na * L ^ A₀) * 2 := by linarith
          _ ≤ (x * L ^ (2 * A₀ + Ktail)) * 2 := by gcongr
          _ = 2 * L ^ (2 * A₀ + Ktail) * x := by ring
      have h3 : 5 * L ^ (2 * A₀ + Ktail) ≤ x ^ (1 / 1000 : ℝ) := hpl3 x hxx₃
      calc (Q₁ : ℝ) * (2 * H + 2) = (Q₁ : ℝ) * (2 * H) + (Q₁ : ℝ) * 2 := by ring
        _ ≤ 5 * L ^ (2 * A₀ + Ktail) * x := by linarith
        _ ≤ x ^ (1 / 1000 : ℝ) * x := mul_le_mul_of_nonneg_right h3 hx0.le
        _ = x ^ (1 + 1 / 1000 : ℝ) := by
            rw [Real.rpow_add hx0, Real.rpow_one, mul_comm]
    have hL1gt : 1 < Real.log x := by
      have : Real.exp 1 < x := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
      exact (Real.lt_log_iff_exp_lt hx0).mpr this
    -- Apply `theta_boundX`
    have hth := theta_boundX hx3 hN hFam hB0_pos hL1gt η ψ hη h hh hM₁1 hM₂1 ha hb hc hd α β
      (K := L ^ C) (by positivity) hCo.1 hCo.2.1 hY
      (fun m hm => by
        by_contra hnc; exact hm (hCo.2.2.1 m (fun h => hnc h.2.2.2)))
      (fun n hn => by
        by_contra hnc; exact hn (hCo.2.2.2 n (fun h => hnc h.2.2.1)))
      hq j θ
      (fun b' hb' => AYX_coprime_Qmod hFam hB0_pos hL1gt hb' hq (lt_of_le_of_lt hqLr hLA_lt_exp))
      (fun m hm => by
        have hm' : a < m ∧ m ≤ b ∧ (m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)) ∧
            Nat.Coprime m N.natAbs := by
          by_contra hnot; exact hm (hCo.2.2.1 m hnot)
        apply Nat.Coprime.mul_right hm'.2.2.2
        rcases hm'.2.2.1 with rfl | hmin
        · exact Nat.coprime_one_left _
        · apply Nat.coprime_of_dvd
          intro p hp hpm hpq
          have e1 : m.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpm
          have e2 : p ≤ q := Nat.le_of_dvd hq hpq
          have e3 : ((m.minFac : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast e1.trans e2
          linarith [hlamζ, hLA_lt_exp])
      F hFc hFi hCρ.le hrep (Λ := Λ) (Ξa := Xr / Na) (H := H)
      (ρ := V * (Y : ℝ) * L ^ (-D₁)) (mT := x ^ ((8 * D₁ + 4 * (k : ℝ) + 5) / B₀))
      (KM := (M₁ : ℝ) * L ^ (-A₁)) (KN := 15 * (M₂ : ℝ) * L * ((M₂ : ℝ) * (L ^ C) ^ 2))
      (C31 := C31) rfl hΞa (by linarith) (by linarith) hFb hTH hHx3
      (by positivity) (by positivity) (by positivity) hC31 hdiv
      (fun ξ t ht =>
        letI : NeZero (Qmod N q) := ⟨(Qmod_pos hN hq).ne'⟩
        hMs (Qmod N q) ξ ⟨q, hq1, hqLr, rfl⟩ t ht a b ha hb)
      (fun wB0 hwB0 hsupp s => by
        have h1 := h143 x hxx143 N hN hNax lam Y hFam hne wB0 hwB0 hsupp Q₁
          (Qmod_pos hN (qPartN_pos N hq)) hQ₁_le_x2 (s / 2 - H) (2 * H) (by positivity) hD_le4x2
        have hIcc : s / 2 - H + 2 * H = s / 2 + H := by ring
        rwa [hIcc] at h1)
      (fun g₀ hg₀ T₀ E hEm hEs hEv => by
        by_cases hcd : c₂ ≤ d₂
        · have hvol' : ∑ χ : DirichletCharacter ℂ Q₁, volume.real (E χ) ≤ x ^ (1 / 1000 : ℝ) :=
            hEv.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hexpo143)
          have hM2x : (M₂ : ℝ) ≤ x :=
            le_trans (le_mul_of_one_le_left (by positivity) hM₁r) hXx
          have hls := h142 x hxx142 Q₁ (Qmod_pos hN (qPartN_pos N hq)) (2 * H) hD_ge1 hQ₁D
            (M₂ : ℝ) hM₂x hM2x (c₂ : ℝ) (d₂ : ℝ) (by exact_mod_cast hc) (by exact_mod_cast hcd)
            (by exact_mod_cast hd) T₀ E hEm hEs hvol' g₀
          simp only [Nat.floor_natCast] at hls
          refine hls.trans ?_
          rw [← hL]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∑ n ∈ Finset.Ioc c₂ d₂, ‖g₀ n‖ ^ 2 ≤ ∑ _n ∈ Finset.Ioc c₂ d₂, (L ^ C) ^ 2 :=
                Finset.sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (hg₀ n) 2
            _ = ((d₂ - c₂ : ℕ) : ℝ) * (L ^ C) ^ 2 := by
                rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
            _ ≤ (M₂ : ℝ) * (L ^ C) ^ 2 := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast (by omega : d₂ - c₂ ≤ M₂)
        · have hemp : Finset.Ioc c₂ d₂ = ∅ := Finset.Ioc_eq_empty (by omega)
          simp only [hemp, Finset.sum_empty, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, integral_zero, Finset.sum_const_zero]
          positivity)
    refine hth.trans ?_
    -- Apply `arith_pointX`
    have hφQ₁_pos : (0 : ℝ) < (Q₁.totient : ℝ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr (Qmod_pos hN (qPartN_pos N hq)))
    have hNaφ : Na / (Q₁.totient : ℝ) ≤ 24 * L := by
      have hdvd : N.natAbs.totient ∣ Q₁.totient :=
        Nat.totient_dvd_of_dvd (dvd_mul_right N.natAbs qN)
      have hle : (N.natAbs.totient : ℝ) ≤ (Q₁.totient : ℝ) :=
        Nat.cast_le.mpr (Nat.le_of_dvd (Nat.totient_pos.mpr (Qmod_pos hN (qPartN_pos N hq))) hdvd)
      have hNφ_pos : (0 : ℝ) < (N.natAbs.totient : ℝ) :=
        Nat.cast_pos.mpr (Nat.totient_pos.mpr hNpos)
      calc Na / (Q₁.totient : ℝ) ≤ Na / (N.natAbs.totient : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hNφ_pos hle
        _ ≤ 24 * L := nat_div_totient_le_24_log hx3 hNpos hNax
    have hQ₁_ge_Na : Na ≤ (Q₁ : ℝ) := by
      rw [hNa, hQ₁, Qmod]
      exact_mod_cast Nat.le_mul_of_pos_right N.natAbs (qPartN_pos N hq)
    have hTU_le : T + ((4 * M₁ * M₂ : ℕ) : ℝ) / Na ≤ 6 * L ^ A₀ * (Xr / Na) := by
      have hUeq : ((4 * M₁ * M₂ : ℕ) : ℝ) = 4 * Xr := by rw [hXr]; push_cast; ring
      rw [hUeq, hT]
      have h1 : Λ * (Xr / Na) / 2 ≤ 3 / 2 * L ^ A₀ * (Xr / Na) := by
        have := mul_le_mul_of_nonneg_right hΛ3 (by positivity : 0 ≤ Xr / Na)
        linarith
      have h2 : 4 * Xr / Na ≤ 4 * L ^ A₀ * (Xr / Na) := by
        have := mul_le_mul_of_nonneg_right hLA1 (by positivity : 0 ≤ Xr / Na)
        linarith [show 4 * Xr / Na = 4 * (Xr / Na) by ring]
      linarith
    have hlogU : Real.log ((4 * M₁ * M₂ : ℕ) : ℝ) ≤ 2 * L := by
      have hU4 : (0 : ℝ) < ((4 * M₁ * M₂ : ℕ) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (by positivity)
      have hUx : ((4 * M₁ * M₂ : ℕ) : ℝ) ≤ x ^ 2 := by
        have : ((4 * M₁ * M₂ : ℕ) : ℝ) = 4 * Xr := by rw [hXr]; push_cast; ring
        rw [this]; nlinarith only [hXrx, hx10]
      calc Real.log ((4 * M₁ * M₂ : ℕ) : ℝ) ≤ Real.log (x ^ 2) := Real.log_le_log hU4 hUx
        _ = 2 * L := by rw [Real.log_pow]; push_cast; ring
    have harith := arith_pointX (L := L) (x := x) (V := V) (Y := (Y : ℝ)) (Xr := Xr)
      (M₁ := (M₁ : ℝ)) (M₂ := (M₂ : ℝ)) (Na := Na) (φQ₁ := (Q₁.totient : ℝ))
      (Λ := Λ) (C := C) (A₀ := A₀) (A₁ := A₁) (D₁ := D₁) (Ktail := Ktail) (E := E)
      (C31 := C31) (Cρ := Cρ) (q2 := (q : ℝ) ^ 2) (T := T) (H := H)
      (U := ((4 * M₁ * M₂ : ℕ) : ℝ))
      (S := (L ^ C) ^ 4 * (C31 * ((4 * M₁ * M₂ : ℕ) : ℝ) *
        Real.log ((4 * M₁ * M₂ : ℕ) : ℝ) ^ 3))
      hL1 hx3 hV0 (by exact_mod_cast hY) hM₁r hM₂r hXr' hXrx hNa1 hφQ₁_pos hNaφ
      hΛ1 hΛ3 (by linarith) hC0 hE0 hC31 hCρ hA1e hD1e rfl
      (by have := hpl1 x hxx₁; linarith) rfl rfl (by rw [hXr]; push_cast; ring)
      hTU_le hlogU rfl (pow_le_pow_left₀ (Nat.cast_nonneg q) hqLr 2) (sq_nonneg _)
      (Q₁ : ℝ) hQ₁_ge_Na
    exact harith
  -- Integrate over `majorArcs L A₀ Y`.
  rw [QmajYX_eq_int]
  have hvol := vol_majorX L A₀ Y hY hL1 (by linarith)
  have hint := norm_setIntegral_le_of_norm_le_const
    (lt_of_le_of_lt hvol ENNReal.ofReal_lt_top) hpoint
  refine hint.trans ?_
  have hvr : volume.real (majorArcs L A₀ Y) ≤ 16 * L ^ (3 * A₀) / (Y : ℝ) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hvol
  have hGb0 : 0 ≤ Gb := by rw [hGb]; positivity
  calc Gb * volume.real (majorArcs L A₀ Y) ≤ Gb * (16 * L ^ (3 * A₀) / (Y : ℝ)) :=
        mul_le_mul_of_nonneg_left hvr hGb0
    _ = 16 * c₀ * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          (L ^ (-(E + 3 * A₀)) * L ^ (3 * A₀)) := by
        rw [hGb, hXr']; field_simp
    _ = 16 * c₀ * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
        congr 1
        rw [← Real.rpow_add hL0]
        congr 1; ring
    _ ≤ (16 * c₀ + 1) * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
        have hnn : 0 ≤ VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
          positivity
        rw [← hV]
        linarith only [hnn]

end KcShift148.Major
