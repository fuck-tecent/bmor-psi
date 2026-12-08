import Mathlib
import Main
import Conjectures.Goldbach.SingleNPrimeKthPowerGrh
import Conjectures.Goldbach.KcDeviationMomentInequality
import Conjectures.Goldbach.KcDeviationSquaresCount
import Conjectures.Goldbach.KcDeviationHigherPowers.C


open Finset Real MeasureTheory
open SingleN2sMain
open scoped BigOperators
noncomputable section
namespace KcHP

-- @@ rep_comb

theorem rep_comb_parseval_q (q : ℕ) (hq1 : 1 ≤ q) (Bf : ℕ → ℂ) :
    ∑ j ∈ Finset.range q, ‖∑ u ∈ Finset.range q, e (((u * j : ℕ) : ℝ) / (q : ℝ)) * Bf u‖ ^ 2 =
      (q : ℝ) * ∑ u ∈ Finset.range q, ‖Bf u‖ ^ 2 := by
  have hC : ((∑ j ∈ Finset.range q, ‖∑ u ∈ Finset.range q, e (((u * j : ℕ) : ℝ) / (q : ℝ)) * Bf u‖ ^ 2 : ℝ) : ℂ) =
      (((q : ℝ) * ∑ u ∈ Finset.range q, ‖Bf u‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
    have h1 : ∀ j : ℕ, ((‖∑ u ∈ Finset.range q, e (((u * j : ℕ) : ℝ) / (q : ℝ)) * Bf u‖ ^ 2 : ℝ) : ℂ) =
        ∑ u₁ ∈ Finset.range q, ∑ u₂ ∈ Finset.range q,
          Bf u₁ * starRingEnd ℂ (Bf u₂) * e (((((u₁ : ℤ) - (u₂ : ℤ)) * (j : ℤ) : ℤ) : ℝ) / (q : ℝ)) := fun j => by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u₂ _ => ?_
      rw [map_mul, ← e_neg]
      have he : e (((u₁ * j : ℕ) : ℝ) / (q : ℝ)) * e (-(((u₂ * j : ℕ) : ℝ) / (q : ℝ))) =
          e (((((u₁ : ℤ) - (u₂ : ℤ)) * (j : ℤ) : ℤ) : ℝ) / (q : ℝ)) := by
        rw [← e_add]; congr 1; push_cast; ring
      calc _ = (Bf u₁ * starRingEnd ℂ (Bf u₂)) * (e (((u₁ * j : ℕ) : ℝ) / (q : ℝ)) * e (-(((u₂ * j : ℕ) : ℝ) / (q : ℝ)))) := by ring
        _ = _ := by rw [he]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ u₁ ∈ Finset.range q,
        ∑ j ∈ Finset.range q, ∑ u₂ ∈ Finset.range q,
          Bf u₁ * starRingEnd ℂ (Bf u₂) * e (((((u₁ : ℤ) - (u₂ : ℤ)) * (j : ℤ) : ℤ) : ℝ) / (q : ℝ)) =
        (q : ℂ) * ((‖Bf u₁‖ ^ 2 : ℝ) : ℂ) := by
      intro u₁ hu₁
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single u₁]
      · simp only [sub_self, zero_mul, Int.cast_zero, zero_div, e_zero, mul_one,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · intro u₂ hu₂ hne
        rw [← Finset.mul_sum]
        set ζ : ℂ := e ((((u₁ : ℤ) - (u₂ : ℤ) : ℤ) : ℝ) / (q : ℝ))
        have hζ_ne : ζ ≠ 1 := by
          intro h1'
          have hnorm := norm_one_sub_e ((((u₁ : ℤ) - (u₂ : ℤ) : ℤ) : ℝ) / (q : ℝ))
          rw [show e _ = ζ from rfl, h1', sub_self, norm_zero] at hnorm
          have hsin0 : Real.sin (Real.pi * ((((u₁ : ℤ) - (u₂ : ℤ) : ℤ) : ℝ) / (q : ℝ))) = 0 := abs_eq_zero.mp (by linarith)
          rw [Real.sin_eq_zero_iff] at hsin0
          obtain ⟨k, hk⟩ := hsin0
          have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
          have hk' : (k : ℝ) * (q : ℝ) = (((u₁ : ℤ) - (u₂ : ℤ) : ℤ) : ℝ) := by
            have := mul_right_cancel₀ Real.pi_ne_zero (by linarith : (k : ℝ) * Real.pi = ((((u₁ : ℤ) - (u₂ : ℤ) : ℤ) : ℝ) / (q : ℝ)) * Real.pi)
            field_simp [hqR] at this; exact this
          have hkZ : k * (q : ℤ) = (u₁ : ℤ) - (u₂ : ℤ) := by exact_mod_cast hk'
          have hu1' := Finset.mem_range.mp hu₁
          have hu2' := Finset.mem_range.mp hu₂
          have hk0 : k = 0 := by
            by_contra hkne
            have habs : 1 ≤ |k| := Int.one_le_abs hkne
            have h1'' : (q : ℤ) ≤ |k| * (q : ℤ) := by nlinarith
            have h2'' : |k * (q : ℤ)| < (q : ℤ) := by rw [hkZ]; exact abs_lt.mpr ⟨by omega, by omega⟩
            rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ (q : ℤ) by omega)] at h2''; omega
          subst hk0; simp at hkZ; exact hne (by omega)
        have hpow : ∀ j : ℕ, e (((((u₁ : ℤ) - (u₂ : ℤ)) * (j : ℤ) : ℤ) : ℝ) / (q : ℝ)) = ζ ^ j := fun j => by
          induction j with
          | zero => simp [e_zero]
          | succ m ih => rw [pow_succ, ← ih]; dsimp [ζ]; rw [← e_add]; congr 1; push_cast; ring
        simp_rw [hpow]
        have hgeom : (1 - ζ) * ∑ j ∈ Finset.range q, ζ ^ j = 0 := by
          rw [mul_comm, geom_sum_mul_neg]
          have hζq : ζ ^ q = 1 := by
            rw [← hpow q]
            have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
            have harg : ((((u₁ : ℤ) - (u₂ : ℤ)) * (q : ℤ) : ℤ) : ℝ) / (q : ℝ) = (((u₁ : ℤ) - (u₂ : ℤ) : ℤ) : ℝ) := by
              push_cast; field_simp [hqR]
            rw [harg, e_int]
          rw [hζq, sub_self]
        rw [(mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne.symm), mul_zero]
      · intro h; exact absurd hu₁ h
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
  exact_mod_cast hC

theorem rep_comb_fiber_card (q N u : ℕ) (hq1 : 1 ≤ q) :
    (((Finset.Icc 1 N).filter (fun n => n % q = u)).card : ℝ) ≤ ((N / q + 1 : ℕ) : ℝ) := by
  have h : ((Finset.Icc 1 N).filter (fun n => n % q = u)).card ≤ N / q + 1 := by
    have hinj : ((Finset.Icc 1 N).filter (fun n => n % q = u)).card =
        (((Finset.Icc 1 N).filter (fun n => n % q = u)).image (fun n => n / q)).card := by
      symm
      refine Finset.card_image_of_injOn fun n₁ hn₁ n₂ hn₂ heq => ?_
      have hm1 : n₁ % q = u := (Finset.mem_filter.mp hn₁).2
      have hm2 : n₂ % q = u := (Finset.mem_filter.mp hn₂).2
      have hh : n₁ / q = n₂ / q := heq
      rw [← Nat.mod_add_div n₁ q, ← Nat.mod_add_div n₂ q, hm1, hm2, hh]
    rw [hinj]
    refine (Finset.card_le_card (t := Finset.range (N / q + 1)) ?_).trans (by simp)
    intro t ht
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ht
    have hnN : n ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hnN))
  exact_mod_cast h

theorem rep_comb_ls (q r c N : ℕ) (hq1 : 1 ≤ q) (hr1 : 1 ≤ r) (b : ℕ → ℂ) (θ : ℝ) :
    ∑ j ∈ Finset.range q,
        ‖∑ n ∈ Finset.Icc 1 N, b n * e ((n : ℝ) * ((((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ)) + θ))‖ ^ 2 ≤
      ((N : ℝ) + (q : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := by
  let b' (n : ℕ) : ℂ := b n * e ((n : ℝ) * ((c : ℝ) / ((q * r : ℕ) : ℝ) + θ))
  let Bf (u : ℕ) : ℂ := ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = u), b' n
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hgroup : ∀ j : ℕ,
      ∑ n ∈ Finset.Icc 1 N, b n * e ((n : ℝ) * ((((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ)) + θ)) =
      ∑ u ∈ Finset.range q, e (((u * j : ℕ) : ℝ) / (q : ℝ)) * Bf u := by
    intro j
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 N) (g := fun n => n % q)
      (t := Finset.range q) (fun n _ => Finset.mem_range.mpr (Nat.mod_lt _ hq1))]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [Bf]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hmod : n % q = u := (Finset.mem_filter.mp hn).2
    have hdiv : (n : ℝ) = (u : ℝ) + (q : ℝ) * ((n / q : ℕ) : ℝ) := by
      have := (Nat.mod_add_div n q).symm; rw [hmod] at this; exact_mod_cast this
    set sh : ℤ := (((n / q) * j : ℕ) : ℤ)
    have harg : (n : ℝ) * ((((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ)) + θ) =
        (((u * j : ℕ) : ℝ) / (q : ℝ) + (n : ℝ) * ((c : ℝ) / ((q * r : ℕ) : ℝ) + θ)) + (sh : ℝ) := by
      dsimp only [sh]
      rw [Int.cast_natCast]
      push_cast
      have h1 : (n : ℝ) * (((c : ℝ) + (r : ℝ) * (j : ℝ)) / ((q : ℝ) * (r : ℝ)) + θ) =
          (n : ℝ) * ((c : ℝ) / ((q : ℝ) * (r : ℝ)) + θ) + (n : ℝ) * (j : ℝ) / (q : ℝ) := by
        field_simp [hqR, hrR]; ring
      rw [h1]
      have h2 : (n : ℝ) * (j : ℝ) / (q : ℝ) = (u : ℝ) * (j : ℝ) / (q : ℝ) + ((n / q : ℕ) : ℝ) * (j : ℝ) := by
        rw [hdiv]; field_simp [hqR]
      rw [h2]; ring
    rw [harg, e_periodic, e_add]
    dsimp only [b']; ring
  simp_rw [hgroup]
  rw [rep_comb_parseval_q q hq1 Bf]
  have hfib : ∀ u ∈ Finset.range q,
      ‖Bf u‖ ^ 2 ≤ ((N / q + 1 : ℕ) : ℝ) * ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = u), ‖b n‖ ^ 2 := by
    intro u _
    set F := (Finset.Icc 1 N).filter (fun n => n % q = u)
    have htri : ‖Bf u‖ ≤ ∑ n ∈ F, ‖b n‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by
        dsimp only [b']; rw [norm_mul, norm_e, mul_one])
    have hcs : (∑ n ∈ F, ‖b n‖) ^ 2 ≤ (F.card : ℝ) * ∑ n ∈ F, ‖b n‖ ^ 2 := by
      simpa [one_mul, mul_one] using sq_sum_le_card_mul_sum_sq (s := F) (f := fun n => ‖b n‖)
    calc ‖Bf u‖ ^ 2 ≤ (∑ n ∈ F, ‖b n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (F.card : ℝ) * ∑ n ∈ F, ‖b n‖ ^ 2 := hcs
      _ ≤ ((N / q + 1 : ℕ) : ℝ) * ∑ n ∈ F, ‖b n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (rep_comb_fiber_card q N u hq1) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsumfib : ∑ u ∈ Finset.range q, ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = u), ‖b n‖ ^ 2 =
      ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 :=
    Finset.sum_fiberwise_of_maps_to (g := fun n => n % q) (t := Finset.range q)
      (fun n _ => Finset.mem_range.mpr (Nat.mod_lt _ hq1)) _
  have hqN : (q : ℝ) * ((N / q + 1 : ℕ) : ℝ) ≤ (N : ℝ) + (q : ℝ) := by
    have : q * (N / q + 1) ≤ N + q := by
      have := Nat.mul_div_le N q; nlinarith
    exact_mod_cast this
  have hnn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc (q : ℝ) * ∑ u ∈ Finset.range q, ‖Bf u‖ ^ 2
      ≤ (q : ℝ) * ∑ u ∈ Finset.range q, ((N / q + 1 : ℕ) : ℝ) *
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = u), ‖b n‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfib) (Nat.cast_nonneg q)
    _ = (q : ℝ) * ((N / q + 1 : ℕ) : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := by
        rw [← Finset.mul_sum, hsumfib, mul_assoc]
    _ ≤ ((N : ℝ) + (q : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hqN hnn

theorem rep_comb_char_pt (Y q r c : ℕ) [NeZero (q * r)] (W : ℕ → ℝ) (θ : ℝ) (hq1 : 1 ≤ q) (hr1 : 1 ≤ r) :
    ∑ j ∈ Finset.range q, ‖∑ n ∈ (Finset.Icc 1 Y).filter (fun n => Nat.Coprime n (q * r)),
        ((W n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          e ((n : ℝ) * ((((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ)) + θ)) -
        ((combCoef q r c j : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 1 Y, ((W n : ℝ) : ℂ) * e ((n : ℝ) * θ)‖ ^ 2 ≤
      ((q * r : ℕ) : ℝ) / (Nat.totient (q * r) : ℝ) * ∑ χ : DirichletCharacter ℂ (q * r),
        ‖∑ n ∈ Finset.Icc 1 Y, ((W n : ℝ) : ℂ) *
          (χ (n : ZMod (q * r)) * (ArithmeticFunction.vonMangoldt n : ℂ) - (if χ = 1 then (1 : ℂ) else 0)) *
            e ((n : ℝ) * θ)‖ ^ 2 := by
  classical
  set M : ℕ := q * r
  have hM1 : 1 ≤ M := Nat.mul_pos hq1 hr1
  let S_χ (χ : DirichletCharacter ℂ M) (θ : ℝ) : ℂ :=
    ∑ n ∈ Finset.Icc 1 Y,
      ((W n : ℝ) : ℂ) *
        (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ) - if χ = 1 then 1 else 0) * e ((n : ℝ) * θ)
  let V (θ : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 Y, ((W n : ℝ) : ℂ) * e ((n : ℝ) * θ)
  let P_cop (j : ℕ) (θ : ℝ) : ℂ :=
    ∑ n ∈ (Finset.Icc 1 Y).filter (fun n => Nat.Coprime n M),
      ((W n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        e ((n : ℝ) * ((((c + r * j : ℕ) : ℝ) / (M : ℝ)) + θ))
  let coef (j : ℕ) : ℂ :=
    ((ArithmeticFunction.moebius (M / Nat.gcd (c + r * j) M) : ℝ) /
      (Nat.totient (M / Nat.gcd (c + r * j) M) : ℝ) : ℂ)
  let A (θ : ℝ) (v : (ZMod M)ˣ) : ℂ :=
    (1 / (Nat.totient M : ℂ)) * ∑ χ : DirichletCharacter ℂ M, χ (v : ZMod M)⁻¹ * S_χ χ θ
  have hcop_expand : ∀ (j : ℕ) (θ : ℝ),
      P_cop j θ - coef j * V θ =
      ∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * A θ v := by
    intro j θ
    -- Expand RHS by swapping v and χ
    have hRHS : ∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * A θ v =
        (1 / (Nat.totient M : ℂ)) * ∑ χ : DirichletCharacter ℂ M,
          (∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * χ (v : ZMod M)⁻¹) * S_χ χ θ := by
      dsimp only [A]
      simp_rw [← mul_assoc, mul_comm (e _) (1 / (Nat.totient M : ℂ)), mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun χ _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => by ring
    -- Compute P_cop j θ using character orthogonality
    have hPcop_eq : P_cop j θ =
        (1 / (Nat.totient M : ℂ)) * ∑ χ : DirichletCharacter ℂ M,
          (∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * χ (v : ZMod M)⁻¹) *
          (∑ n ∈ Finset.Icc 1 Y, ((W n : ℝ) : ℂ) * (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)) * e ((n : ℝ) * θ)) := by
      -- Swap χ and n, then use DirichletCharacter.sum_char_inv_mul_char_eq!
      have hswap :
          (1 / (Nat.totient M : ℂ)) * ∑ χ : DirichletCharacter ℂ M,
            (∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * χ (v : ZMod M)⁻¹) *
            (∑ n ∈ Finset.Icc 1 Y, ((W n : ℝ) : ℂ) * (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)) * e ((n : ℝ) * θ)) =
          ∑ n ∈ Finset.Icc 1 Y,
            ((W n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * e ((n : ℝ) * θ) *
            ((1 / (Nat.totient M : ℂ)) * ∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) *
              (∑ χ : DirichletCharacter ℂ M, χ (v : ZMod M)⁻¹ * χ (n : ZMod M))) := by
        have hLHS :
            (1 / (Nat.totient M : ℂ)) * ∑ χ : DirichletCharacter ℂ M,
              (∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * χ (v : ZMod M)⁻¹) *
              (∑ n ∈ Finset.Icc 1 Y, ((W n : ℝ) : ℂ) * (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)) * e ((n : ℝ) * θ)) =
            ∑ χ : DirichletCharacter ℂ M, ∑ v : (ZMod M)ˣ, ∑ n ∈ Finset.Icc 1 Y,
              (1 / (Nat.totient M : ℂ)) *
                (e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * χ (v : ZMod M)⁻¹ *
                  (((W n : ℝ) : ℂ) * (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)) * e ((n : ℝ) * θ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
        have hRHS' :
            ∑ n ∈ Finset.Icc 1 Y,
              ((W n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * e ((n : ℝ) * θ) *
              ((1 / (Nat.totient M : ℂ)) * ∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) *
                (∑ χ : DirichletCharacter ℂ M, χ (v : ZMod M)⁻¹ * χ (n : ZMod M))) =
            ∑ n ∈ Finset.Icc 1 Y, ∑ v : (ZMod M)ˣ, ∑ χ : DirichletCharacter ℂ M,
              (1 / (Nat.totient M : ℂ)) *
                (e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * χ (v : ZMod M)⁻¹ *
                  (((W n : ℝ) : ℂ) * (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)) * e ((n : ℝ) * θ))) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ => by rw [Complex.ofReal_mul]; ring
        rw [hLHS, hRHS']
        calc ∑ χ : DirichletCharacter ℂ M, ∑ v : (ZMod M)ˣ, ∑ n ∈ Finset.Icc 1 Y,
              (1 / (Nat.totient M : ℂ)) *
                (e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * χ (v : ZMod M)⁻¹ *
                  (((W n : ℝ) : ℂ) * (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)) * e ((n : ℝ) * θ)))
            = ∑ v : (ZMod M)ˣ, ∑ χ : DirichletCharacter ℂ M, ∑ n ∈ Finset.Icc 1 Y, _ := Finset.sum_comm
          _ = ∑ v : (ZMod M)ˣ, ∑ n ∈ Finset.Icc 1 Y, ∑ χ : DirichletCharacter ℂ M, _ :=
              Finset.sum_congr rfl fun v _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hswap]
      dsimp only [P_cop]
      have hred_sum :
          ∑ n ∈ Finset.Icc 1 Y,
            ((W n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * e ((n : ℝ) * θ) *
            ((1 / (Nat.totient M : ℂ)) * ∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) *
              (∑ χ : DirichletCharacter ℂ M, χ (v : ZMod M)⁻¹ * χ (n : ZMod M))) =
          ∑ n ∈ (Finset.Icc 1 Y).filter (fun n => Nat.Coprime n M),
            ((W n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * e ((n : ℝ) * θ) *
            ((1 / (Nat.totient M : ℂ)) * ∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) *
              (∑ χ : DirichletCharacter ℂ M, χ (v : ZMod M)⁻¹ * χ (n : ZMod M))) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnc => ?_
        have hncop : ¬ Nat.Coprime n M := fun hc => hnc (Finset.mem_filter.mpr ⟨hn, hc⟩)
        have hzero : ∀ v : (ZMod M)ˣ, (∑ χ : DirichletCharacter ℂ M, χ (v : ZMod M)⁻¹ * χ (n : ZMod M)) = 0 := fun v => by
          rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) v.isUnit (n : ZMod M), if_neg]
          intro heq
          have hu : IsUnit (n : ZMod M) := heq ▸ v.isUnit
          exact hncop ((ZMod.isUnit_iff_coprime n M).mp hu)
        simp only [hzero, mul_zero, Finset.sum_const_zero]
      rw [hred_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hcop : Nat.Coprime n M := (Finset.mem_filter.mp hn).2
      have htot_ne : (Nat.totient M : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hM1).ne'
      let v_n : (ZMod M)ˣ := ZMod.unitOfCoprime n hcop
      have hsum_v : (1 / (Nat.totient M : ℂ)) * ∑ v : (ZMod M)ˣ,
          e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) *
            (∑ χ : DirichletCharacter ℂ M, χ (v : ZMod M)⁻¹ * χ (n : ZMod M)) =
          e (((n : ℝ) * ((c + r * j : ℕ) : ℝ)) / (M : ℝ)) := by
        have horth : ∀ v : (ZMod M)ˣ,
            (∑ χ : DirichletCharacter ℂ M, χ (v : ZMod M)⁻¹ * χ (n : ZMod M)) =
            if v = v_n then (Nat.totient M : ℂ) else 0 := fun v => by
          rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) v.isUnit (n : ZMod M)]
          have hiff : (v : ZMod M) = (n : ZMod M) ↔ v = v_n := by
            constructor
            · intro heq; apply Units.ext; rw [heq]; simp [v_n]
            · intro heq; rw [heq]; simp [v_n]
          simp only [hiff]
        simp_rw [horth]
        rw [Finset.sum_eq_single v_n]
        · rw [if_pos rfl, ← mul_assoc, mul_comm (1 / _) _, mul_assoc, one_div_mul_cancel htot_ne, mul_one]
          have hmod : ((v_n : (ZMod M)ˣ) : ZMod M).val = n % M := by simp [v_n, ZMod.val_natCast]
          rw [hmod]
          have hdiv : (n : ℝ) = ((n % M : ℕ) : ℝ) + (M : ℝ) * ((n / M : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mod_add_div n M).symm
          have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
          set sh : ℤ := (((n / M) * (c + r * j) : ℕ) : ℤ)
          have harg : ((n : ℝ) * ((c + r * j : ℕ) : ℝ)) / (M : ℝ) =
              ((((n % M) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) + (sh : ℝ) := by
            dsimp only [sh]
            rw [Int.cast_natCast, hdiv, Nat.cast_mul (n % M) (c + r * j), Nat.cast_mul (n / M) (c + r * j)]
            field_simp [hMR]
          rw [harg, e_periodic]
        · intro v _ hne; rw [if_neg hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ v_n) h
      rw [hsum_v, mul_add, e_add, mul_div_assoc]; ring
    -- Compute the χ = 1 subtraction: (1 / φ(M)) * (∑ v, e(v a_j / M)) * V θ = coef j * V θ!
    have hmain_sub :
        (1 / (Nat.totient M : ℂ)) * (∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * (1 : DirichletCharacter ℂ M) (v : ZMod M)⁻¹) =
        coef j := by
      have hv_inv_unit : ∀ v : (ZMod M)ˣ, IsUnit ((v : ZMod M)⁻¹) := fun v =>
        isUnit_iff_exists_inv.mpr ⟨(v : ZMod M), by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ v.isUnit⟩
      have h1 : ∀ v : (ZMod M)ˣ, (1 : DirichletCharacter ℂ M) (v : ZMod M)⁻¹ = 1 := fun v => by
        rw [MulChar.one_apply (hv_inv_unit v)]
      simp_rw [h1, mul_one]
      have hram_eq : ∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) =
          ramanujanSum M (c + r * j) := by
        unfold ramanujanSum
        symm
        refine Finset.sum_bij (fun k hk => ZMod.unitOfCoprime k (Finset.mem_filter.mp hk).2)
          (fun _ _ => Finset.mem_univ _) (fun x hx y hy hxy => ?_) (fun v _ => ?_) (fun k hk => ?_)
        · have hval := congrArg (fun u : (ZMod M)ˣ => (u : ZMod M)) hxy
          simp only [ZMod.coe_unitOfCoprime] at hval
          have hxI := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
          have hyI := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
          by_cases hM_eq : M = 1
          · omega
          · have hxlt : x < M := by
              by_contra hge; have hxM : x = M := by omega
              have hcop := (Finset.mem_filter.mp hx).2; rw [hxM] at hcop
              have := (Nat.coprime_self M).mp hcop; omega
            have hylt : y < M := by
              by_contra hge; have hyM : y = M := by omega
              have hcop := (Finset.mem_filter.mp hy).2; rw [hyM] at hcop
              have := (Nat.coprime_self M).mp hcop; omega
            have h1' := congrArg ZMod.val hval
            rwa [ZMod.val_natCast_of_lt hxlt, ZMod.val_natCast_of_lt hylt] at h1'
        · let k := if (v : ZMod M).val = 0 then M else (v : ZMod M).val
          have hk_cop : Nat.Coprime k M := by
            have hv_cop : Nat.Coprime (v : ZMod M).val M := (ZMod.isUnit_iff_coprime _ M).mp (by simpa using v.isUnit)
            dsimp only [k]; split_ifs with h0
            · rw [h0] at hv_cop; have hM1' := (Nat.coprime_zero_left M).mp hv_cop; rw [hM1']; exact Nat.coprime_one_left 1
            · exact hv_cop
          refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hk_cop⟩, ?_⟩
          · dsimp only [k]; split_ifs <;> omega
          · dsimp only [k]; split_ifs with h0
            · exact le_rfl
            · exact (ZMod.val_lt (v : ZMod M)).le
          · apply Units.ext; simp only [ZMod.coe_unitOfCoprime]
            dsimp only [k]; split_ifs with h0
            · rw [ZMod.natCast_self, ← ZMod.natCast_zmod_val (v : ZMod M), h0, Nat.cast_zero]
            · exact ZMod.natCast_zmod_val (v : ZMod M)
        · have hmod : (((ZMod.unitOfCoprime k (Finset.mem_filter.mp hk).2 : (ZMod M)ˣ) : ZMod M).val) = k % M := by
            simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
          rw [hmod]
          have hdiv : (k : ℝ) = ((k % M : ℕ) : ℝ) + (M : ℝ) * ((k / M : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mod_add_div k M).symm
          have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
          set sh : ℤ := (((k / M) * (c + r * j) : ℕ) : ℤ)
          have harg : (((k * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) =
              (((((k % M) * (c + r * j) : ℕ) : ℝ) / (M : ℝ))) + (sh : ℝ) := by
            dsimp only [sh]
            rw [Int.cast_natCast, Nat.cast_mul k (c + r * j), hdiv, Nat.cast_mul (k % M) (c + r * j), Nat.cast_mul (k / M) (c + r * j)]
            field_simp [hMR]
          rw [harg, e_periodic]
      rw [hram_eq, one_div_mul_eq_div, ramanujanSum_div_totient_eq hM1 (c + r * j)]
    rw [hRHS, hPcop_eq]
    have hS_split : ∀ χ : DirichletCharacter ℂ M,
        S_χ χ θ = (∑ n ∈ Finset.Icc 1 Y, ((W n : ℝ) : ℂ) * (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)) * e ((n : ℝ) * θ)) -
          (if χ = 1 then V θ else 0) := by
      intro χ
      dsimp only [S_χ, vSum]
      split_ifs with h1
      · rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ => by ring
      · rw [sub_zero]; refine Finset.sum_congr rfl fun n _ => by ring
    simp_rw [hS_split, mul_sub, Finset.sum_sub_distrib, mul_sub]
    congr 1
    rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ M)]
    · rw [if_pos rfl, ← mul_assoc, hmain_sub]
    · intro χ _ hne; rw [if_neg hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Step 3: Exact Parseval in j ∈ Finset.range q + fiber Cauchy-Schwarz (valid for ALL q, r including gcd(q, r) > 1!)
  have hcomb_pt : ∀ θ : ℝ,
      ∑ j ∈ Finset.range q, ‖P_cop j θ - coef j * V θ‖ ^ 2 ≤
      ((q * r : ℕ) : ℝ) / (Nat.totient M : ℝ) * ∑ χ : DirichletCharacter ℂ M, ‖S_χ χ θ‖ ^ 2 := by
    intro θ
    simp_rw [hcop_expand]
    -- Group v : (ZMod M)ˣ by its residue u = (v : ZMod M).val % q ∈ Finset.range q!
    let B (u : ℕ) : ℂ :=
      ∑ v ∈ Finset.univ.filter (fun v : (ZMod M)ˣ => (v : ZMod M).val % q = u),
        e (((((v : ZMod M).val) * c : ℕ) : ℝ) / (M : ℝ)) * A θ v
    have hgroup : ∀ j ∈ Finset.range q,
        ∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * A θ v =
        ∑ u ∈ Finset.range q, e (((u * j : ℕ) : ℝ) / (q : ℝ)) * B u := by
      intro j _
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := fun v : (ZMod M)ˣ => (v : ZMod M).val % q)
        (t := Finset.range q) (fun v _ => Finset.mem_range.mpr (Nat.mod_lt _ hq1))]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [B]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hmod : (v : ZMod M).val % q = u := (Finset.mem_filter.mp hv).2
      have hdiv : ((v : ZMod M).val : ℝ) = (u : ℝ) + (q : ℝ) * (((v : ZMod M).val / q : ℕ) : ℝ) := by
        have := (Nat.mod_add_div (v : ZMod M).val q).symm; rw [hmod] at this; exact_mod_cast this
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
      set sh : ℤ := ((((v : ZMod M).val / q) * j : ℕ) : ℤ)
      have harg : (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) =
          (((u * j : ℕ) : ℝ) / (q : ℝ) + (((((v : ZMod M).val) * c : ℕ) : ℝ) / (M : ℝ))) + (sh : ℝ) := by
        dsimp only [M, sh]
        rw [Int.cast_natCast, Nat.cast_mul ((v : ZMod M).val) (c + r * j), Nat.cast_add, Nat.cast_mul r j,
          Nat.cast_mul q r, Nat.cast_mul u j, Nat.cast_mul ((v : ZMod M).val) c, Nat.cast_mul ((v : ZMod M).val / q) j]
        have h1 : ((v : ZMod M).val : ℝ) * ((c : ℝ) + (r : ℝ) * (j : ℝ)) / ((q : ℝ) * (r : ℝ)) =
            ((v : ZMod M).val : ℝ) * (c : ℝ) / ((q : ℝ) * (r : ℝ)) + ((v : ZMod M).val : ℝ) * (j : ℝ) / (q : ℝ) := by
          field_simp [hqR, hrR]
        rw [h1, hdiv]; field_simp [hqR, hrR]; ring
      have heq : e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) =
          e (((u * j : ℕ) : ℝ) / (q : ℝ)) * e (((((v : ZMod M).val) * c : ℕ) : ℝ) / (M : ℝ)) := by
        rw [harg, e_periodic, e_add]
      rw [heq, mul_assoc]
    have hparseval_j :
        ∑ j ∈ Finset.range q, ‖∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * A θ v‖ ^ 2 =
        (q : ℝ) * ∑ u ∈ Finset.range q, ‖B u‖ ^ 2 := by
      have hcongr :
          ∑ j ∈ Finset.range q, ‖∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * A θ v‖ ^ 2 =
          ∑ j ∈ Finset.range q, ‖∑ u ∈ Finset.range q, e (((u * j : ℕ) : ℝ) / (q : ℝ)) * B u‖ ^ 2 :=
        Finset.sum_congr rfl fun j hj => by rw [hgroup j hj]
      rw [hcongr]
      have hC : ((∑ j ∈ Finset.range q, ‖∑ u ∈ Finset.range q, e (((u * j : ℕ) : ℝ) / (q : ℝ)) * B u‖ ^ 2 : ℝ) : ℂ) =
          (((q : ℝ) * ∑ u ∈ Finset.range q, ‖B u‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
        have h1 : ∀ j : ℕ, ((‖∑ u ∈ Finset.range q, e (((u * j : ℕ) : ℝ) / (q : ℝ)) * B u‖ ^ 2 : ℝ) : ℂ) =
            ∑ u₁ ∈ Finset.range q, ∑ u₂ ∈ Finset.range q,
              B u₁ * starRingEnd ℂ (B u₂) * e (((((u₁ : ℤ) - (u₂ : ℤ)) * (j : ℤ) : ℤ) : ℝ) / (q : ℝ)) := fun j => by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u₁ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u₂ _ => ?_
          rw [map_mul, ← e_neg]
          have he : e (((u₁ * j : ℕ) : ℝ) / (q : ℝ)) * e (-(((u₂ * j : ℕ) : ℝ) / (q : ℝ))) =
              e (((((u₁ : ℤ) - (u₂ : ℤ)) * (j : ℤ) : ℤ) : ℝ) / (q : ℝ)) := by
            rw [← e_add]; congr 1; push_cast; ring
          calc _ = (B u₁ * starRingEnd ℂ (B u₂)) * (e (((u₁ * j : ℕ) : ℝ) / (q : ℝ)) * e (-(((u₂ * j : ℕ) : ℝ) / (q : ℝ)))) := by ring
            _ = _ := by rw [he]
        simp_rw [h1]
        rw [Finset.sum_comm]
        have h2 : ∀ u₁ ∈ Finset.range q,
            ∑ j ∈ Finset.range q, ∑ u₂ ∈ Finset.range q,
              B u₁ * starRingEnd ℂ (B u₂) * e (((((u₁ : ℤ) - (u₂ : ℤ)) * (j : ℤ) : ℤ) : ℝ) / (q : ℝ)) =
            (q : ℂ) * ((‖B u₁‖ ^ 2 : ℝ) : ℂ) := by
          intro u₁ hu₁
          rw [Finset.sum_comm]
          rw [Finset.sum_eq_single u₁]
          · simp only [sub_self, zero_mul, Int.cast_zero, zero_div, e_zero, mul_one,
              Finset.sum_const, Finset.card_range, nsmul_eq_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          · intro u₂ hu₂ hne
            rw [← Finset.mul_sum]
            set ζ : ℂ := e ((((u₁ : ℤ) - (u₂ : ℤ) : ℤ) : ℝ) / (q : ℝ))
            have hζ_ne : ζ ≠ 1 := by
              intro h1'
              have hnorm := norm_one_sub_e ((((u₁ : ℤ) - (u₂ : ℤ) : ℤ) : ℝ) / (q : ℝ))
              rw [show e _ = ζ from rfl, h1', sub_self, norm_zero] at hnorm
              have hsin0 : Real.sin (Real.pi * ((((u₁ : ℤ) - (u₂ : ℤ) : ℤ) : ℝ) / (q : ℝ))) = 0 := abs_eq_zero.mp (by linarith)
              rw [Real.sin_eq_zero_iff] at hsin0
              obtain ⟨k, hk⟩ := hsin0
              have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
              have hk' : (k : ℝ) * (q : ℝ) = (((u₁ : ℤ) - (u₂ : ℤ) : ℤ) : ℝ) := by
                have := mul_right_cancel₀ Real.pi_ne_zero (by linarith : (k : ℝ) * Real.pi = ((((u₁ : ℤ) - (u₂ : ℤ) : ℤ) : ℝ) / (q : ℝ)) * Real.pi)
                field_simp [hqR] at this; exact this
              have hkZ : k * (q : ℤ) = (u₁ : ℤ) - (u₂ : ℤ) := by exact_mod_cast hk'
              have hu1' := Finset.mem_range.mp hu₁
              have hu2' := Finset.mem_range.mp hu₂
              have hk0 : k = 0 := by
                by_contra hkne
                have habs : 1 ≤ |k| := Int.one_le_abs hkne
                have h1'' : (q : ℤ) ≤ |k| * (q : ℤ) := by nlinarith
                have h2'' : |k * (q : ℤ)| < (q : ℤ) := by rw [hkZ]; exact abs_lt.mpr ⟨by omega, by omega⟩
                rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ (q : ℤ) by omega)] at h2''; omega
              subst hk0; simp at hkZ; exact hne (by omega)
            have hpow : ∀ j : ℕ, e (((((u₁ : ℤ) - (u₂ : ℤ)) * (j : ℤ) : ℤ) : ℝ) / (q : ℝ)) = ζ ^ j := fun j => by
              induction j with
              | zero => simp [e_zero]
              | succ m ih => rw [pow_succ, ← ih]; dsimp [ζ]; rw [← e_add]; congr 1; push_cast; ring
            simp_rw [hpow]
            have hgeom : (1 - ζ) * ∑ j ∈ Finset.range q, ζ ^ j = 0 := by
              rw [mul_comm, geom_sum_mul_neg]
              have hζq : ζ ^ q = 1 := by
                rw [← hpow q]
                have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
                have harg : ((((u₁ : ℤ) - (u₂ : ℤ)) * (q : ℤ) : ℤ) : ℝ) / (q : ℝ) = (((u₁ : ℤ) - (u₂ : ℤ) : ℤ) : ℝ) := by
                  push_cast; field_simp [hqR]
                rw [harg, e_int]
              rw [hζq, sub_self]
            rw [(mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne.symm), mul_zero]
          · intro h; exact absurd hu₁ h
        rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
      exact_mod_cast hC
    -- Fiber size ≤ r for EVERY u < q!
    have hfib_le : ∀ u ∈ Finset.range q,
        ‖B u‖ ^ 2 ≤ (r : ℝ) * ∑ v ∈ Finset.univ.filter (fun v : (ZMod M)ˣ => (v : ZMod M).val % q = u), ‖A θ v‖ ^ 2 := by
      intro u _
      let F := Finset.univ.filter (fun v : (ZMod M)ˣ => (v : ZMod M).val % q = u)
      have hcard_F : F.card ≤ r := by
        have hinj : F.card = (F.image (fun v : (ZMod M)ˣ => (v : ZMod M).val / q)).card := by
          symm; refine Finset.card_image_of_injOn fun v₁ hv₁ v₂ hv₂ heq => ?_
          have hm1 : (v₁ : ZMod M).val % q = u := (Finset.mem_filter.mp hv₁).2
          have hm2 : (v₂ : ZMod M).val % q = u := (Finset.mem_filter.mp hv₂).2
          have hval_eq : (v₁ : ZMod M).val = (v₂ : ZMod M).val := by
            rw [← Nat.mod_add_div (v₁ : ZMod M).val q, ← Nat.mod_add_div (v₂ : ZMod M).val q, hm1, hm2, heq]
          exact Units.ext ((ZMod.val_injective M) hval_eq)
        rw [hinj]
        refine (Finset.card_le_card (s := F.image (fun v : (ZMod M)ˣ => (v : ZMod M).val / q)) (t := Finset.range r) ?_).trans (by simp)
        intro t ht
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ht
        have hvlt : (v : ZMod M).val < q * r := ZMod.val_lt (v : ZMod M)
        exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hvlt)
      have htri : ‖B u‖ ≤ ∑ v ∈ F, ‖A θ v‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => by rw [norm_mul, norm_e, one_mul])
      have hcs : (∑ v ∈ F, ‖A θ v‖) ^ 2 ≤ (F.card : ℝ) * ∑ v ∈ F, ‖A θ v‖ ^ 2 := by
        simpa [one_mul, mul_one] using sq_sum_le_card_mul_sum_sq (s := F) (f := fun v => ‖A θ v‖)
      calc ‖B u‖ ^ 2 ≤ (∑ v ∈ F, ‖A θ v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ (F.card : ℝ) * ∑ v ∈ F, ‖A θ v‖ ^ 2 := hcs
        _ ≤ (r : ℝ) * ∑ v ∈ F, ‖A θ v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_F) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    -- Character Plancherel: ∑ v : (ZMod M)ˣ, ‖A θ v‖^2 = (1 / φ(M)) * ∑ χ, ‖S_χ χ θ‖^2!
    have hplanch : ∑ v : (ZMod M)ˣ, ‖A θ v‖ ^ 2 =
        (1 / (Nat.totient M : ℝ)) * ∑ χ : DirichletCharacter ℂ M, ‖S_χ χ θ‖ ^ 2 := by
      have htot_ne : (Nat.totient M : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hM1).ne'
      have hC : ((∑ v : (ZMod M)ˣ, ‖A θ v‖ ^ 2 : ℝ) : ℂ) =
          (((1 / (Nat.totient M : ℝ)) * ∑ χ : DirichletCharacter ℂ M, ‖S_χ χ θ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_natCast, Complex.ofReal_sum]
        have hv_inv_unit : ∀ v : (ZMod M)ˣ, IsUnit ((v : ZMod M)⁻¹) := fun v =>
          isUnit_iff_exists_inv.mpr ⟨(v : ZMod M), by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ v.isUnit⟩
        have hnorm_unit : ∀ (χ : DirichletCharacter ℂ M) (x : ZMod M), IsUnit x → ‖χ x‖ = 1 := by
          intro χ x hx
          have hle : ‖χ x‖ ≤ 1 := DirichletCharacter.norm_le_one χ x
          have hge : 1 ≤ ‖χ x‖ := by
            have h1 : χ x * χ ((hx.unit⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
              rw [← map_mul]; have hm : x * ((hx.unit⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
                have := Units.mul_inv hx.unit; rwa [hx.unit_spec] at this
              rw [hm, map_one]
            have h2 := congrArg norm h1
            rw [norm_mul, norm_one] at h2
            have h3 := DirichletCharacter.norm_le_one χ ((hx.unit⁻¹ : (ZMod M)ˣ) : ZMod M)
            nlinarith [norm_nonneg (χ x), norm_nonneg (χ ((hx.unit⁻¹ : (ZMod M)ˣ) : ZMod M))]
          exact le_antisymm hle hge
        have h1 : ∀ v : (ZMod M)ˣ, ((‖A θ v‖ ^ 2 : ℝ) : ℂ) =
            (1 / ((Nat.totient M : ℂ) ^ 2)) *
              ∑ χ₁ : DirichletCharacter ℂ M, ∑ χ₂ : DirichletCharacter ℂ M,
                S_χ χ₁ θ * starRingEnd ℂ (S_χ χ₂ θ) * (χ₁ (v : ZMod M)⁻¹ * starRingEnd ℂ (χ₂ (v : ZMod M)⁻¹)) := fun v => by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
          dsimp only [A]
          rw [map_mul, map_sum, map_div₀, map_one, Complex.conj_natCast]
          have hpull : ∀ f : DirichletCharacter ℂ M → ℂ,
              (1 / (Nat.totient M : ℂ)) * (∑ χ₁, f χ₁) * ((1 / (Nat.totient M : ℂ)) * ∑ χ₂, starRingEnd ℂ (f χ₂)) =
              (1 / ((Nat.totient M : ℂ) ^ 2)) * ∑ χ₁, ∑ χ₂, f χ₁ * starRingEnd ℂ (f χ₂) := fun f => by
            have hprod : (∑ χ₁, f χ₁) * (∑ χ₂, starRingEnd ℂ (f χ₂)) = ∑ χ₁, ∑ χ₂, f χ₁ * starRingEnd ℂ (f χ₂) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun χ₁ _ => Finset.mul_sum _ _ _
            rw [← hprod]; ring
          have h' := hpull (fun χ => χ (v : ZMod M)⁻¹ * S_χ χ θ)
          calc _ = (1 / ((Nat.totient M : ℂ) ^ 2)) *
                ∑ χ₁ : DirichletCharacter ℂ M, ∑ χ₂ : DirichletCharacter ℂ M,
                  (χ₁ (v : ZMod M)⁻¹ * S_χ χ₁ θ) * starRingEnd ℂ (χ₂ (v : ZMod M)⁻¹ * S_χ χ₂ θ) := h'
            _ = _ := by
                apply congrArg ((1 / ((Nat.totient M : ℂ) ^ 2)) * ·)
                refine Finset.sum_congr rfl fun χ₁ _ => Finset.sum_congr rfl fun χ₂ _ => by rw [map_mul]; ring
        simp_rw [h1, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have h2 : ∀ χ₁ : DirichletCharacter ℂ M,
            ∑ v : (ZMod M)ˣ, ∑ χ₂ : DirichletCharacter ℂ M,
              S_χ χ₁ θ * starRingEnd ℂ (S_χ χ₂ θ) * (χ₁ (v : ZMod M)⁻¹ * starRingEnd ℂ (χ₂ (v : ZMod M)⁻¹)) =
            (Nat.totient M : ℂ) * ((‖S_χ χ₁ θ‖ ^ 2 : ℝ) : ℂ) := by
          intro χ₁
          rw [Finset.sum_comm]
          rw [Finset.sum_eq_single χ₁]
          · rw [← Finset.mul_sum]
            have hunit : ∀ v : (ZMod M)ˣ, χ₁ (v : ZMod M)⁻¹ * starRingEnd ℂ (χ₁ (v : ZMod M)⁻¹) = 1 := fun v => by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_unit χ₁ _ (hv_inv_unit v)]; norm_num
            simp_rw [hunit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
              ZMod.card_units_eq_totient, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast; ring
          · intro χ₂ _ hne
            rw [← Finset.mul_sum]
            -- ∑_{v ∈ (ZMod M)ˣ} (χ₁ * χ₂⁻¹)(v⁻¹) = 0 since χ₁ * χ₂⁻¹ ≠ 1!
            have hconj : ∀ v : (ZMod M)ˣ, starRingEnd ℂ (χ₂ (v : ZMod M)⁻¹) = χ₂⁻¹ (v : ZMod M)⁻¹ := fun v => by
              have hmul : χ₂ (v : ZMod M)⁻¹ * χ₂⁻¹ (v : ZMod M)⁻¹ = 1 := by
                rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply (hv_inv_unit v)]
              have hunit : χ₂ (v : ZMod M)⁻¹ * starRingEnd ℂ (χ₂ (v : ZMod M)⁻¹) = 1 := by
                rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_unit χ₂ _ (hv_inv_unit v)]; norm_num
              have hnz : χ₂ (v : ZMod M)⁻¹ ≠ 0 := fun hz => by rw [hz, zero_mul] at hunit; exact zero_ne_one hunit
              exact mul_left_cancel₀ hnz (hunit.trans hmul.symm)
            simp_rw [hconj, ← MulChar.mul_apply]
            have hne1 : χ₁ * χ₂⁻¹ ≠ 1 := fun heq => hne (mul_inv_eq_one.mp heq).symm
            have hsum0 : ∑ v : (ZMod M)ˣ, (χ₁ * χ₂⁻¹) (v : ZMod M)⁻¹ = 0 := by
              have hsum_all : ∑ v : (ZMod M)ˣ, (χ₁ * χ₂⁻¹) (v : ZMod M) = 0 := by
                have hnz : ∃ u : (ZMod M)ˣ, (χ₁ * χ₂⁻¹) (u : ZMod M) ≠ 1 := by
                  by_contra hall; push_neg at hall
                  apply hne1; ext a
                  exact (hall a).trans (MulChar.one_apply a.isUnit).symm
                obtain ⟨u, hu⟩ := hnz
                refine eq_zero_of_mul_eq_self_left hu ?_
                rw [Finset.mul_sum]
                refine Finset.sum_bij (fun v _ => u * v) (fun _ _ => Finset.mem_univ _)
                  (fun a _ b _ h => mul_left_cancel h) (fun w _ => ⟨u⁻¹ * w, Finset.mem_univ _, by simp⟩) (fun v _ => ?_)
                rw [Units.val_mul, map_mul]
              rw [← hsum_all]
              refine Finset.sum_bij (fun v _ => v⁻¹) (fun _ _ => Finset.mem_univ _)
                (fun a _ b _ h => inv_injective h) (fun w _ => ⟨w⁻¹, Finset.mem_univ _, inv_inv w⟩) (fun v _ => ?_)
              have hinv_eq : (v : ZMod M)⁻¹ = ((v⁻¹ : (ZMod M)ˣ) : ZMod M) := by
                have h1 : (v : ZMod M) * (v : ZMod M)⁻¹ = 1 := ZMod.mul_inv_of_unit _ v.isUnit
                have h2 : (v : ZMod M) * ((v⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := Units.mul_inv v
                exact v.isUnit.mul_left_cancel (h1.trans h2.symm)
              rw [hinv_eq]
            rw [hsum0, mul_zero]
          · intro h; exact absurd (Finset.mem_univ χ₁) h
        rw [Finset.sum_congr rfl (fun χ₁ _ => h2 χ₁), ← Finset.mul_sum]
        field_simp [htot_ne]
      exact_mod_cast hC
    calc ∑ j ∈ Finset.range q, ‖∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * A θ v‖ ^ 2
        = (q : ℝ) * ∑ u ∈ Finset.range q, ‖B u‖ ^ 2 := hparseval_j
      _ ≤ (q : ℝ) * ∑ u ∈ Finset.range q,
            (r : ℝ) * ∑ v ∈ Finset.univ.filter (fun v : (ZMod M)ˣ => (v : ZMod M).val % q = u), ‖A θ v‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfib_le) (Nat.cast_nonneg q)
      _ = ((q * r : ℕ) : ℝ) * ∑ v : (ZMod M)ˣ, ‖A θ v‖ ^ 2 := by
          rw [← Finset.mul_sum, ← mul_assoc, Nat.cast_mul]
          congr 1
          exact Finset.sum_fiberwise_of_maps_to (g := fun v : (ZMod M)ˣ => (v : ZMod M).val % q)
            (t := Finset.range q) (fun v _ => Finset.mem_range.mpr (Nat.mod_lt _ hq1)) _
      _ = ((q * r : ℕ) : ℝ) / (Nat.totient M : ℝ) * ∑ χ : DirichletCharacter ℂ M, ‖S_χ χ θ‖ ^ 2 := by
          rw [hplanch]; ring
  have hfin := hcomb_pt θ
  convert hfin using 4
  dsimp only [P_cop, coef, V, M]
  unfold combCoef
  congr 1
  rw [Complex.ofReal_div]

theorem rep_comb_rampW_nonneg (B n : ℕ) : 0 ≤ rampW B B n := by
  unfold rampW; positivity

theorem rep_comb_rampW_le_one (B n : ℕ) (hB : 1 ≤ B) : rampW B B n ≤ 1 := by
  unfold rampW
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  rw [div_le_one hBR]
  have h1 : ((Finset.Ico B (B + B)).filter (fun b => b < n)).card ≤ B := by
    refine (Finset.card_filter_le _ _).trans ?_
    simp
  exact_mod_cast h1

theorem rep_comb_rampW_eq_one (B n : ℕ) (hB : 1 ≤ B) (hn : 2 * B ≤ n) : rampW B B n = 1 := by
  unfold rampW
  have hBR : (B : ℝ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
  have h1 : (Finset.Ico B (B + B)).filter (fun b => b < n) = Finset.Ico B (B + B) := by
    apply Finset.filter_true_of_mem
    intro b hb
    have := (Finset.mem_Ico.mp hb).2; omega
  rw [h1]
  simp only [Nat.card_Ico, Nat.add_sub_cancel]
  exact div_self hBR

theorem rep_comb_vm_sq_sum (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n) ^ 2 ≤ 6 * (N : ℝ) * Real.log (N : ℝ) := by
  have hle : ∀ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n) ^ 2 ≤
      Real.log (N : ℝ) * ArithmeticFunction.vonMangoldt n := by
    intro n hn
    have hn1 := (Finset.mem_Icc.mp hn)
    have h0 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have h1 : ArithmeticFunction.vonMangoldt n ≤ Real.log (N : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hn1.2))
    rw [sq]; exact mul_le_mul_of_nonneg_right h1 h0
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  calc _ ≤ ∑ n ∈ Finset.Icc 1 N, Real.log (N : ℝ) * ArithmeticFunction.vonMangoldt n := Finset.sum_le_sum hle
    _ = Real.log (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.log (N : ℝ) * (6 * (N : ℝ)) := mul_le_mul_of_nonneg_left (chebyshev_psi_le N) hlog_nn
    _ = 6 * (N : ℝ) * Real.log (N : ℝ) := by ring

theorem rep_comb_coef_sq (q r c X : ℕ) (hq1 : 1 ≤ q) (hr1 : 1 ≤ r) (hcr : Nat.Coprime c r)
    (hqX : q ≤ X) (hX : 2 ≤ X) :
    ∑ j ∈ Finset.range q, (combCoef q r c j) ^ 2 ≤ 12 * Real.log (X : ℝ) := by
  have hlogX : 0 ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg X
  by_cases hqr : Nat.Coprime q r
  · rw [comb_coef_sq_sum_coprime hq1 hr1 hqr hcr]
    have hmu : ∀ m : ℕ, ((ArithmeticFunction.moebius m : ℝ)) ^ 2 ≤ 1 := by
      intro m
      have h := ArithmeticFunction.abs_moebius_le_one (n := m)
      have h' : |((ArithmeticFunction.moebius m : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h
      have := sq_abs ((ArithmeticFunction.moebius m : ℤ) : ℝ)
      nlinarith [abs_nonneg ((ArithmeticFunction.moebius m : ℤ) : ℝ)]
    have h1 : ((ArithmeticFunction.moebius r : ℝ)) ^ 2 / (Nat.totient r : ℝ) ^ 2 ≤ 1 := by
      have hphi : (1 : ℝ) ≤ (Nat.totient r : ℝ) := by
        exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < r))
      have hphi2 : (1 : ℝ) ≤ (Nat.totient r : ℝ) ^ 2 := by nlinarith
      rw [div_le_one (by linarith)]
      linarith [hmu r]
    set Q := max q 2
    have hQ2 : 2 ≤ Q := le_max_right _ _
    have hQX : Q ≤ X := max_le hqX hX
    have hterm_nn : ∀ u : ℕ, 0 ≤ ((ArithmeticFunction.moebius u : ℝ)) ^ 2 / (Nat.totient u : ℝ) :=
      fun u => by positivity
    have h2 : ∑ u ∈ q.divisors, ((ArithmeticFunction.moebius u : ℝ)) ^ 2 / (Nat.totient u : ℝ) ≤
        12 * Real.log (X : ℝ) := by
      have hsub : q.divisors ⊆ Finset.Icc 1 Q := by
        intro u hu
        have hu' := Nat.mem_divisors.mp hu
        have hupos : 0 < u := Nat.pos_of_dvd_of_pos hu'.1 (by omega)
        have hle : u ≤ q := Nat.le_of_dvd (by omega) hu'.1
        exact Finset.mem_Icc.mpr ⟨hupos, hle.trans (le_max_left _ _)⟩
      calc _ ≤ ∑ u ∈ Finset.Icc 1 Q, ((ArithmeticFunction.moebius u : ℝ)) ^ 2 / (Nat.totient u : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hterm_nn u)
        _ ≤ 12 * Real.log (Q : ℝ) := sum_mu_sq_div_totient_le hQ2
        _ ≤ 12 * Real.log (X : ℝ) := by
            have : Real.log (Q : ℝ) ≤ Real.log (X : ℝ) :=
              Real.log_le_log (by exact_mod_cast (show 0 < Q by omega)) (by exact_mod_cast hQX)
            linarith
    have hS_nn : 0 ≤ ∑ u ∈ q.divisors, ((ArithmeticFunction.moebius u : ℝ)) ^ 2 / (Nat.totient u : ℝ) :=
      Finset.sum_nonneg fun u _ => hterm_nn u
    have hA_nn : 0 ≤ ((ArithmeticFunction.moebius r : ℝ)) ^ 2 / (Nat.totient r : ℝ) ^ 2 := by positivity
    nlinarith
  · have h0 : ∀ j ∈ Finset.range q, (combCoef q r c j) ^ 2 = 0 := fun j _ => by
      rw [combCoef_eq_zero_of_not_coprime hq1 hr1 hcr hqr j]; ring
    rw [Finset.sum_congr rfl h0, Finset.sum_const_zero]
    linarith

theorem rep_comb_norm4 (z₁ z₂ z₃ z₄ : ℂ) (a : ℝ) :
    ‖z₁ + z₂ + z₃ - (a : ℂ) * z₄‖ ^ 2 ≤ 4 * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2 + a ^ 2 * ‖z₄‖ ^ 2) := by
  have h1 : ‖z₁ + z₂ + z₃ - (a : ℂ) * z₄‖ ≤ ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + |a| * ‖z₄‖ := by
    calc ‖z₁ + z₂ + z₃ - (a : ℂ) * z₄‖ ≤ ‖z₁ + z₂ + z₃‖ + ‖(a : ℂ) * z₄‖ := norm_sub_le _ _
      _ ≤ ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖(a : ℂ) * z₄‖ := by
          have := norm_add₃_le (a := z₁) (b := z₂) (c := z₃); linarith
      _ = ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + |a| * ‖z₄‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h0 : 0 ≤ ‖z₁ + z₂ + z₃ - (a : ℂ) * z₄‖ := norm_nonneg _
  have h2 := pow_le_pow_left₀ h0 h1 2
  have ha : |a| ^ 2 = a ^ 2 := sq_abs a
  set A := ‖z₁‖; set B := ‖z₂‖; set C := ‖z₃‖; set D := |a| * ‖z₄‖
  have hD : D ^ 2 = a ^ 2 * ‖z₄‖ ^ 2 := by simp only [D]; rw [mul_pow, ha]
  nlinarith [sq_nonneg (A - B), sq_nonneg (A - C), sq_nonneg (A - D), sq_nonneg (B - C), sq_nonneg (B - D),
    sq_nonneg (C - D)]

theorem rep_comb_pt (X Y q r c B : ℕ) [NeZero (q * r)] (θ : ℝ) (hX : 100 ≤ X) (hq1 : 1 ≤ q) (hr1 : 1 ≤ r)
    (hcr : Nat.Coprime c r) (hqrX : q * r ≤ X) (hB1 : 1 ≤ B) (h2BY : 2 * B ≤ Y) (hYX : Y ≤ 4 * X)
    (h2BX : 2 * B ≤ X) :
    ∑ j ∈ Finset.range q,
        ‖PS Y (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ) -
          ((combCoef q r c j : ℝ) : ℂ) * VS Y θ‖ ^ 2 ≤
      4 * (((q * r : ℕ) : ℝ) / (Nat.totient (q * r) : ℝ) * ∑ χ : DirichletCharacter ℂ (q * r),
        ‖∑ n ∈ Finset.Icc 1 Y, ((rampW B B n : ℝ) : ℂ) *
          (χ (n : ZMod (q * r)) * (ArithmeticFunction.vonMangoldt n : ℂ) - (if χ = 1 then (1 : ℂ) else 0)) *
            e ((n : ℝ) * θ)‖ ^ 2) +
      4 * ((q : ℝ) * (4 * (Real.log (X : ℝ)) ^ 2) ^ 2 +
        (((2 * B : ℕ) : ℝ) + (q : ℝ)) * (6 * ((2 * B : ℕ) : ℝ) * Real.log ((2 * B : ℕ) : ℝ)) +
        12 * Real.log (X : ℝ) * ((2 * B : ℕ) : ℝ) ^ 2) := by
  set W : ℕ → ℝ := fun n => rampW B B n with hWdef
  have hW0 : ∀ n, 0 ≤ W n := fun n => rep_comb_rampW_nonneg B n
  have hW1 : ∀ n, W n ≤ 1 := fun n => rep_comb_rampW_le_one B n hB1
  have hWeq : ∀ n, 2 * B ≤ n → W n = 1 := fun n hn => rep_comb_rampW_eq_one B n hB1 hn
  have hsub : Finset.Icc 1 (2 * B) ⊆ Finset.Icc 1 Y := Finset.Icc_subset_Icc_right h2BY
  -- decomposition of PS
  have hPS : ∀ t : ℝ, PS Y t =
      ∑ n ∈ (Finset.Icc 1 Y).filter (fun n => Nat.Coprime n (q * r)),
        ((W n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * e ((n : ℝ) * t) +
      ∑ n ∈ (Finset.Icc 1 Y).filter (fun n => ¬ Nat.Coprime n (q * r)),
        ((W n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * e ((n : ℝ) * t) +
      ∑ n ∈ Finset.Icc 1 (2 * B), (((1 - W n) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * e ((n : ℝ) * t) := by
    intro t
    unfold PS
    rw [Finset.sum_filter_add_sum_filter_not]
    have hbot : ∑ n ∈ Finset.Icc 1 (2 * B), (((1 - W n) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * e ((n : ℝ) * t) =
        ∑ n ∈ Finset.Icc 1 Y, (((1 - W n) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * e ((n : ℝ) * t) := by
      refine Finset.sum_subset hsub fun n hn hn' => ?_
      have hn1 := Finset.mem_Icc.mp hn
      have hn2 : 2 * B ≤ n := by
        by_contra hlt; exact hn' (Finset.mem_Icc.mpr ⟨hn1.1, by omega⟩)
      rw [hWeq n hn2]; simp
    rw [hbot, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast; ring
  have hVS : VS Y θ =
      ∑ n ∈ Finset.Icc 1 Y, ((W n : ℝ) : ℂ) * e ((n : ℝ) * θ) +
      ∑ n ∈ Finset.Icc 1 (2 * B), (((1 - W n) : ℝ) : ℂ) * e ((n : ℝ) * θ) := by
    unfold VS
    have hbot : ∑ n ∈ Finset.Icc 1 (2 * B), (((1 - W n) : ℝ) : ℂ) * e ((n : ℝ) * θ) =
        ∑ n ∈ Finset.Icc 1 Y, (((1 - W n) : ℝ) : ℂ) * e ((n : ℝ) * θ) := by
      refine Finset.sum_subset hsub fun n hn hn' => ?_
      have hn1 := Finset.mem_Icc.mp hn
      have hn2 : 2 * B ≤ n := by
        by_contra hlt; exact hn' (Finset.mem_Icc.mpr ⟨hn1.1, by omega⟩)
      rw [hWeq n hn2]; simp
    rw [hbot, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast; ring
  -- the four pieces
  let x : ℕ → ℝ := fun j => ((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ
  let T1 : ℕ → ℂ := fun j =>
    ∑ n ∈ (Finset.Icc 1 Y).filter (fun n => Nat.Coprime n (q * r)),
        ((W n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          e ((n : ℝ) * ((((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ)) + θ)) -
      ((combCoef q r c j : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 1 Y, ((W n : ℝ) : ℂ) * e ((n : ℝ) * θ)
  let T2 : ℕ → ℂ := fun j =>
    ∑ n ∈ (Finset.Icc 1 Y).filter (fun n => ¬ Nat.Coprime n (q * r)),
        ((W n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * e ((n : ℝ) * x j)
  let T3 : ℕ → ℂ := fun j =>
    ∑ n ∈ Finset.Icc 1 (2 * B), (((1 - W n) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      e ((n : ℝ) * ((((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ)) + θ))
  let T4 : ℂ := ∑ n ∈ Finset.Icc 1 (2 * B), (((1 - W n) : ℝ) : ℂ) * e ((n : ℝ) * θ)
  have hdecomp : ∀ j, PS Y (x j) - ((combCoef q r c j : ℝ) : ℂ) * VS Y θ =
      T1 j + T2 j + T3 j - ((combCoef q r c j : ℝ) : ℂ) * T4 := by
    intro j
    rw [hPS (x j), hVS]
    dsimp only [T1, T2, T3, T4, x]
    ring
  have hpt : ∀ j, ‖PS Y (x j) - ((combCoef q r c j : ℝ) : ℂ) * VS Y θ‖ ^ 2 ≤
      4 * (‖T1 j‖ ^ 2 + ‖T2 j‖ ^ 2 + ‖T3 j‖ ^ 2 + (combCoef q r c j) ^ 2 * ‖T4‖ ^ 2) := by
    intro j; rw [hdecomp j]; exact rep_comb_norm4 _ _ _ _ _
  -- bounds
  have hT1 : ∑ j ∈ Finset.range q, ‖T1 j‖ ^ 2 ≤
      ((q * r : ℕ) : ℝ) / (Nat.totient (q * r) : ℝ) * ∑ χ : DirichletCharacter ℂ (q * r),
        ‖∑ n ∈ Finset.Icc 1 Y, ((rampW B B n : ℝ) : ℂ) *
          (χ (n : ZMod (q * r)) * (ArithmeticFunction.vonMangoldt n : ℂ) - (if χ = 1 then (1 : ℂ) else 0)) *
            e ((n : ℝ) * θ)‖ ^ 2 :=
    rep_comb_char_pt Y q r c W θ hq1 hr1
  have hlogX : 0 ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg X
  have hT2 : ∀ j, ‖T2 j‖ ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
    intro j
    refine (norm_sum_le _ _).trans ?_
    have hM1 : 1 ≤ q * r := Nat.mul_pos hq1 hr1
    calc _ ≤ ∑ n ∈ (Finset.Icc 1 Y).filter (fun n => ¬ Nat.Coprime n (q * r)), ArithmeticFunction.vonMangoldt n := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_mul, norm_e, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (hW0 n) ArithmeticFunction.vonMangoldt_nonneg)]
          exact (mul_le_mul_of_nonneg_right (hW1 n) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
      _ ≤ ∑ n ∈ (Finset.Icc 1 (4 * X)).filter (fun n => ¬ Nat.Coprime n (q * r)), ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hYX))
            (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ _ := euler_loss_sum_le hX hM1 hqrX
  have hT2s : ∑ j ∈ Finset.range q, ‖T2 j‖ ^ 2 ≤ (q : ℝ) * (4 * (Real.log (X : ℝ)) ^ 2) ^ 2 := by
    calc _ ≤ ∑ j ∈ Finset.range q, (4 * (Real.log (X : ℝ)) ^ 2) ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hT2 j) 2
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hT3s : ∑ j ∈ Finset.range q, ‖T3 j‖ ^ 2 ≤
      (((2 * B : ℕ) : ℝ) + (q : ℝ)) * (6 * ((2 * B : ℕ) : ℝ) * Real.log ((2 * B : ℕ) : ℝ)) := by
    have hls := rep_comb_ls q r c (2 * B) hq1 hr1
      (fun n => (((1 - W n) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) θ
    refine hls.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine le_trans ?_ (rep_comb_vm_sq_sum (2 * B))
    refine Finset.sum_le_sum fun n _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    have h0 : 0 ≤ 1 - W n := by linarith [hW1 n]
    have h1 : 1 - W n ≤ 1 := by linarith [hW0 n]
    have h2 : (1 - W n) ^ 2 ≤ 1 := by nlinarith
    have h3 : 0 ≤ (ArithmeticFunction.vonMangoldt n) ^ 2 := sq_nonneg _
    nlinarith
  have hT4 : ‖T4‖ ≤ ((2 * B : ℕ) : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ n ∈ Finset.Icc 1 (2 * B), (1 : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hW1 n])]
          linarith [hW0 n]
      _ = ((2 * B : ℕ) : ℝ) := by simp
  have hT4s : ∑ j ∈ Finset.range q, (combCoef q r c j) ^ 2 * ‖T4‖ ^ 2 ≤
      12 * Real.log (X : ℝ) * ((2 * B : ℕ) : ℝ) ^ 2 := by
    rw [← Finset.sum_mul]
    have hc := rep_comb_coef_sq q r c X hq1 hr1 hcr (le_trans (Nat.le_mul_of_pos_right q hr1) hqrX) (by omega)
    have hT4sq : ‖T4‖ ^ 2 ≤ ((2 * B : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hT4 2
    have hcnn : 0 ≤ ∑ j ∈ Finset.range q, (combCoef q r c j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc _ ≤ (∑ j ∈ Finset.range q, (combCoef q r c j) ^ 2) * ((2 * B : ℕ) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hT4sq hcnn
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  calc ∑ j ∈ Finset.range q,
        ‖PS Y (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ) -
          ((combCoef q r c j : ℝ) : ℂ) * VS Y θ‖ ^ 2
      ≤ ∑ j ∈ Finset.range q,
          4 * (‖T1 j‖ ^ 2 + ‖T2 j‖ ^ 2 + ‖T3 j‖ ^ 2 + (combCoef q r c j) ^ 2 * ‖T4‖ ^ 2) :=
        Finset.sum_le_sum fun j _ => hpt j
    _ = 4 * (∑ j ∈ Finset.range q, ‖T1 j‖ ^ 2) + 4 * (∑ j ∈ Finset.range q, ‖T2 j‖ ^ 2 +
          ∑ j ∈ Finset.range q, ‖T3 j‖ ^ 2 + ∑ j ∈ Finset.range q, (combCoef q r c j) ^ 2 * ‖T4‖ ^ 2) := by
        rw [← Finset.mul_sum]; simp only [Finset.sum_add_distrib]; ring
    _ ≤ _ := by linarith

theorem rep_comb_log_aux (y z : ℝ) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z) (hy2 : y ^ 2 ≤ 4 * z) :
    (Real.log (2 + y)) ^ 2 ≤ 4 * (Real.log (2 + z)) ^ 2 := by
  have hyle : 2 + y ≤ (2 + z) ^ 2 := by
    by_contra hlt
    push_neg at hlt
    set u : ℝ := 2 + 4 * z + z ^ 2 with hu
    have hu1 : 1 ≤ u := by rw [hu]; nlinarith
    have huz : 4 * z ≤ u := by rw [hu]; nlinarith
    have hyt : u < y := by rw [hu]; nlinarith
    have h1 : u * u < y * y := mul_self_lt_mul_self (by linarith) hyt
    have h2 : 4 * z ≤ u * u := by nlinarith
    nlinarith
  have hl1 : Real.log (2 + y) ≤ 2 * Real.log (2 + z) := by
    have h2 : Real.log ((2 + z) ^ 2) = 2 * Real.log (2 + z) := by
      rw [Real.log_pow]; norm_num
    rw [← h2]; exact Real.log_le_log (by linarith) hyle
  have hl0 : 0 ≤ Real.log (2 + y) := Real.log_nonneg (by linarith)
  have h3 := pow_le_pow_left₀ hl0 hl1 2
  have h4 : (2 * Real.log (2 + z)) ^ 2 = 4 * (Real.log (2 + z)) ^ 2 := by ring
  linarith

theorem rep_comb_B_props (q r X : ℕ) (hq1 : 1 ≤ q) (hr1 : 1 ≤ r) (hX : 100000 ≤ X)
    (hqrX : 64 * (q * r) ≤ X) :
    ∃ B : ℕ, q * r ≤ B ∧ 1000 ≤ B ∧ 8 * B ≤ X ∧
      (B : ℝ) ^ 2 ≤ 12 * ((q : ℝ) * (r : ℝ)) * (X : ℝ) ∧
      (q : ℝ) * (r : ℝ) * (X : ℝ) ≤ 4 * (B : ℝ) ^ 2 := by
  set s : ℕ := Nat.sqrt (q * r * X) with hsdef
  have hs2 : s * s ≤ q * r * X := Nat.sqrt_le (q * r * X)
  have hs3 : q * r * X < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (q * r * X)
  have h3 : s ≤ X / 8 := by
    by_contra hlt
    push_neg at hlt
    have h8s : X < 8 * s := by omega
    have hXX : 64 * (q * r) * X ≤ X * X := Nat.mul_le_mul_right X hqrX
    nlinarith
  refine ⟨max 1000 (max (q * r) s), ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_max_left _ _
  · have h1 : 1000 ≤ X / 8 := by omega
    have h2 : q * r ≤ X / 8 := by omega
    have : max 1000 (max (q * r) s) ≤ X / 8 := max_le h1 (max_le h2 h3)
    omega
  · have hXR : (100000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have hqr1 : (1 : ℝ) ≤ (q : ℝ) * (r : ℝ) := by nlinarith
    have hqrXR : 64 * ((q : ℝ) * (r : ℝ)) ≤ (X : ℝ) := by
      have : ((64 * (q * r) : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hqrX
      push_cast at this; linarith
    have hBcases : max 1000 (max (q * r) s) = 1000 ∨ max 1000 (max (q * r) s) = q * r ∨
        max 1000 (max (q * r) s) = s := by
      rw [max_def, max_def]; split_ifs <;> simp
    rcases hBcases with hb | hb | hb
    · rw [hb]; push_cast; nlinarith
    · rw [hb]; push_cast; nlinarith
    · rw [hb]
      have : ((s * s : ℕ) : ℝ) ≤ ((q * r * X : ℕ) : ℝ) := by exact_mod_cast hs2
      push_cast at this; nlinarith
  · have hsB : s ≤ max 1000 (max (q * r) s) := le_trans (le_max_right _ _) (le_max_right _ _)
    have h1000 := le_max_left 1000 (max (q * r) s)
    set Bm := max 1000 (max (q * r) s) with hBm
    have h1 : q * r * X ≤ 4 * (Bm * Bm) := by
      have : s + 1 ≤ 2 * Bm := by omega
      have h2 : (s + 1) * (s + 1) ≤ (2 * Bm) * (2 * Bm) :=
        Nat.mul_le_mul this this
      nlinarith
    have : ((q * r * X : ℕ) : ℝ) ≤ ((4 * (Bm * Bm) : ℕ) : ℝ) := by
      exact_mod_cast h1
    have e : ((4 * (Bm * Bm) : ℕ) : ℝ) = 4 * (Bm : ℝ) ^ 2 := by push_cast; ring
    have e2 : ((q * r * X : ℕ) : ℝ) = (q : ℝ) * (r : ℝ) * (X : ℝ) := by push_cast; ring
    rw [e, e2] at this; exact this

theorem rep_comb_h_arith (X q r B : ℕ) (Δ : ℝ) (hX : 100000 ≤ X) (hq1 : 1 ≤ q) (hr1 : 1 ≤ r) (hΔ : 0 < Δ)
    (hBlow : (q : ℝ) * (r : ℝ) * (X : ℝ) ≤ 4 * (B : ℝ) ^ 2) (hB : 1000 ≤ B)
    (hcond : 3000 * (1 / (2 * Δ)) *
        (Real.log (2 + (1 / (2 * Δ)) ^ 2 / ((q : ℝ) * (r : ℝ) * (X : ℝ)))) ^ 2 ≤ (X : ℝ)) :
    1000 * (1 / (2 * Δ)) ≤ (X : ℝ) ∧
      (X : ℝ) / (1 / (2 * Δ)) + (Real.log (2 + (1 / (2 * Δ)) / (B : ℝ))) ^ 2 ≤ 4 * Δ * (X : ℝ) := by
  set h : ℝ := 1 / (2 * Δ) with hhdef
  have hhpos : 0 < h := by positivity
  have hΔh : 2 * Δ * h = 1 := by rw [hhdef]; field_simp
  have hXh : (X : ℝ) / h = 2 * Δ * (X : ℝ) := by rw [hhdef]; field_simp
  have hXR : (100000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hBR : (1000 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  set z : ℝ := h ^ 2 / ((q : ℝ) * (r : ℝ) * (X : ℝ)) with hzdef
  have hqrX0 : 0 < (q : ℝ) * (r : ℝ) * (X : ℝ) := by positivity
  have hz0 : 0 ≤ z := by positivity
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlogz : Real.log 2 ≤ Real.log (2 + z) := Real.log_le_log (by norm_num) (by linarith)
  have hl0 : 0 ≤ (Real.log (2 + z)) ^ 2 := sq_nonneg _
  refine ⟨?_, ?_⟩
  · have hsq : (0.69 : ℝ) ^ 2 ≤ (Real.log (2 + z)) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have h3 : 3000 * h * (0.69 : ℝ) ^ 2 ≤ 3000 * h * (Real.log (2 + z)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    nlinarith
  · have hy0 : 0 ≤ h / (B : ℝ) := by positivity
    have hy2 : (h / (B : ℝ)) ^ 2 ≤ 4 * z := by
      rw [hzdef, div_pow]
      have hh2 : 0 ≤ 4 * h ^ 2 := by positivity
      have e1 : h ^ 2 / (B : ℝ) ^ 2 = 4 * h ^ 2 / (4 * (B : ℝ) ^ 2) := by
        have : (B : ℝ) ≠ 0 := by linarith
        field_simp
      have e2 : 4 * (h ^ 2 / ((q : ℝ) * (r : ℝ) * (X : ℝ))) = 4 * h ^ 2 / ((q : ℝ) * (r : ℝ) * (X : ℝ)) := by
        ring
      rw [e1, e2]
      exact div_le_div_of_nonneg_left hh2 hqrX0 hBlow
    have hlogB := rep_comb_log_aux (h / (B : ℝ)) z hy0 hz0 hy2
    have hXh3 : 4 * (Real.log (2 + z)) ^ 2 ≤ 2 * Δ * (X : ℝ) := by
      have h4 : 3000 * h * (Real.log (2 + z)) ^ 2 ≤ (X : ℝ) := hcond
      have h5 : 2 * Δ * (3000 * h * (Real.log (2 + z)) ^ 2) ≤ 2 * Δ * (X : ℝ) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      have h6 : 2 * Δ * (3000 * h * (Real.log (2 + z)) ^ 2) = 3000 * (Real.log (2 + z)) ^ 2 := by
        rw [show 2 * Δ * (3000 * h * (Real.log (2 + z)) ^ 2) = 3000 * (Real.log (2 + z)) ^ 2 * (2 * Δ * h) by ring,
          hΔh, mul_one]
      nlinarith
    rw [hXh]; linarith

theorem rep_comb_int (X Y q r c B : ℕ) [NeZero (q * r)] (Δ : ℝ) (hΔ : 0 < Δ) (hX : 100 ≤ X) (hq1 : 1 ≤ q)
    (hr1 : 1 ≤ r) (hcr : Nat.Coprime c r) (hqrX : q * r ≤ X) (hB1 : 1 ≤ B) (h2BY : 2 * B ≤ Y)
    (hYX : Y ≤ 4 * X) (h2BX : 2 * B ≤ X) :
    ∑ j ∈ Finset.range q, ∫ θ in (-Δ)..Δ,
        ‖PS Y (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ) -
          ((combCoef q r c j : ℝ) : ℂ) * VS Y θ‖ ^ 2 ≤
      4 * (((q * r : ℕ) : ℝ) / (Nat.totient (q * r) : ℝ) * ∑ χ : DirichletCharacter ℂ (q * r),
        ∫ θ in (-Δ)..Δ, ‖∑ n ∈ Finset.Icc 1 Y, ((rampW B B n : ℝ) : ℂ) *
          (χ (n : ZMod (q * r)) * (ArithmeticFunction.vonMangoldt n : ℂ) - (if χ = 1 then (1 : ℂ) else 0)) *
            e ((n : ℝ) * θ)‖ ^ 2) +
      2 * Δ * (4 * ((q : ℝ) * (4 * (Real.log (X : ℝ)) ^ 2) ^ 2 +
        (((2 * B : ℕ) : ℝ) + (q : ℝ)) * (6 * ((2 * B : ℕ) : ℝ) * Real.log ((2 * B : ℕ) : ℝ)) +
        12 * Real.log (X : ℝ) * ((2 * B : ℕ) : ℝ) ^ 2)) := by
  set K : ℝ := 4 * ((q : ℝ) * (4 * (Real.log (X : ℝ)) ^ 2) ^ 2 +
        (((2 * B : ℕ) : ℝ) + (q : ℝ)) * (6 * ((2 * B : ℕ) : ℝ) * Real.log ((2 * B : ℕ) : ℝ)) +
        12 * Real.log (X : ℝ) * ((2 * B : ℕ) : ℝ) ^ 2) with hK
  set a : ℝ := ((q * r : ℕ) : ℝ) / (Nat.totient (q * r) : ℝ) with ha
  have hF : ∀ j : ℕ, Continuous (fun θ : ℝ => ‖PS Y (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ) -
          ((combCoef q r c j : ℝ) : ℂ) * VS Y θ‖ ^ 2) := fun j =>
    ((((ts_coeff_continuous_PS Y).comp (continuous_const.add continuous_id)).sub
      (continuous_const.mul (ts_fourier_continuous_VS Y))).norm.pow 2)
  have hS : ∀ χ : DirichletCharacter ℂ (q * r), Continuous (fun θ : ℝ =>
      ‖∑ n ∈ Finset.Icc 1 Y, ((rampW B B n : ℝ) : ℂ) *
          (χ (n : ZMod (q * r)) * (ArithmeticFunction.vonMangoldt n : ℂ) - (if χ = 1 then (1 : ℂ) else 0)) *
            e ((n : ℝ) * θ)‖ ^ 2) := fun χ =>
    (continuous_sum_finset _ _ fun n _ =>
      continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).norm.pow 2
  have hSsum : Continuous (fun θ : ℝ => ∑ χ : DirichletCharacter ℂ (q * r),
      ‖∑ n ∈ Finset.Icc 1 Y, ((rampW B B n : ℝ) : ℂ) *
          (χ (n : ZMod (q * r)) * (ArithmeticFunction.vonMangoldt n : ℂ) - (if χ = 1 then (1 : ℂ) else 0)) *
            e ((n : ℝ) * θ)‖ ^ 2) :=
    continuous_sum_finset _ _ fun χ _ => hS χ
  rw [← intervalIntegral_sum_finset _ _ _ _ (fun j _ => (hF j).intervalIntegrable _ _)]
  have hRint : IntervalIntegrable (fun θ : ℝ => 4 * (a * ∑ χ : DirichletCharacter ℂ (q * r),
      ‖∑ n ∈ Finset.Icc 1 Y, ((rampW B B n : ℝ) : ℂ) *
          (χ (n : ZMod (q * r)) * (ArithmeticFunction.vonMangoldt n : ℂ) - (if χ = 1 then (1 : ℂ) else 0)) *
            e ((n : ℝ) * θ)‖ ^ 2)) volume (-Δ) Δ :=
    ((continuous_const.mul (continuous_const.mul hSsum))).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on (by linarith : -Δ ≤ Δ)
    ((continuous_sum_finset _ _ fun j _ => hF j).intervalIntegrable (-Δ) Δ)
    (hRint.add (intervalIntegrable_const (μ := volume) (c := K)))
    (fun θ _ => rep_comb_pt X Y q r c B θ hX hq1 hr1 hcr hqrX hB1 h2BY hYX h2BX)
  rw [intervalIntegral.integral_add hRint (intervalIntegrable_const (μ := volume)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_sum_finset _ _ _ _ (fun χ _ => (hS χ).intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  have he : (Δ - -Δ) * K = 2 * Δ * K := by ring
  rw [he] at hmono
  exact hmono

theorem rep_comb_K_arith (qR rR XR BR L l2B : ℝ) (hq : 1 ≤ qR) (hr : 1 ≤ rR) (hqB : qR ≤ BR)
    (hBup : BR ^ 2 ≤ 12 * (qR * rR) * XR) (hL1 : 1 ≤ L) (hLX : L ^ 2 ≤ 4 * XR) (hl : 0 ≤ l2B)
    (hlL : l2B ≤ L) :
    qR * (4 * L ^ 2) ^ 2 + (2 * BR + qR) * (6 * (2 * BR) * l2B) + 12 * L * (2 * BR) ^ 2 ≤
      1072 * (qR * rR * XR * L ^ 2) := by
  have hB0 : 0 ≤ BR := by linarith
  have hX0 : 0 ≤ XR := by nlinarith
  have hqr : qR ≤ qR * rR := by nlinarith
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hP : 0 ≤ qR * rR * XR := by positivity
  have t1 : qR * (4 * L ^ 2) ^ 2 ≤ 64 * (qR * rR * XR * L ^ 2) := by
    have e : qR * (4 * L ^ 2) ^ 2 = 16 * qR * L ^ 2 * L ^ 2 := by ring
    rw [e]
    have h1 : 16 * qR * L ^ 2 * L ^ 2 ≤ 16 * qR * L ^ 2 * (4 * XR) :=
      mul_le_mul_of_nonneg_left hLX (by positivity)
    have h2 : 16 * qR * L ^ 2 * (4 * XR) = 64 * (qR * XR * L ^ 2) := by ring
    have h3 : qR * XR * L ^ 2 ≤ qR * rR * XR * L ^ 2 := by
      have : qR * XR ≤ qR * rR * XR := mul_le_mul_of_nonneg_right hqr hX0
      exact mul_le_mul_of_nonneg_right this (sq_nonneg L)
    linarith
  have t2 : (2 * BR + qR) * (6 * (2 * BR) * l2B) ≤ 432 * (qR * rR * XR * L ^ 2) := by
    have h1 : (2 * BR + qR) * (6 * (2 * BR) * l2B) ≤ (3 * BR) * (6 * (2 * BR) * L) := by
      apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hlL (by positivity)) (by positivity) (by positivity)
    have h2 : (3 * BR) * (6 * (2 * BR) * L) = 36 * L * BR ^ 2 := by ring
    have h3 : 36 * L * BR ^ 2 ≤ 36 * L * (12 * (qR * rR) * XR) :=
      mul_le_mul_of_nonneg_left hBup (by positivity)
    have h4 : 36 * L * (12 * (qR * rR) * XR) = 432 * (qR * rR * XR * L) := by ring
    have h5 : qR * rR * XR * L ≤ qR * rR * XR * L ^ 2 := mul_le_mul_of_nonneg_left hL2 hP
    linarith
  have t3 : 12 * L * (2 * BR) ^ 2 ≤ 576 * (qR * rR * XR * L ^ 2) := by
    have h2 : 12 * L * (2 * BR) ^ 2 = 48 * L * BR ^ 2 := by ring
    have h3 : 48 * L * BR ^ 2 ≤ 48 * L * (12 * (qR * rR) * XR) :=
      mul_le_mul_of_nonneg_left hBup (by positivity)
    have h4 : 48 * L * (12 * (qR * rR) * XR) = 576 * (qR * rR * XR * L) := by ring
    have h5 : qR * rR * XR * L ≤ qR * rR * XR * L ^ 2 := mul_le_mul_of_nonneg_left hL2 hP
    linarith
  linarith


/-- Sharp comb L^2 bound, averaged over the end point X' in [X, X + X/8): the analogue of
SingleN2sMain.comb_delta_L2_bound (CombL2.lean) for the sharp sums PS and VS. Proof route (see
PLAN.md): with M = q r and B = max 1000 (max M (Nat.sqrt (M * X))) split PS and VS with the ramp
weight rampW B B. Bottom part (n < 2B): for the q comb points (c + r j)/M (spacing 1/q) the
elementary large sieve sum over j of |sum_n a_n e(n x_j)|^2 <= (N + q) sum |a_n|^2 bounds the prime
part, and the sum over j of combCoef^2 (comb_coef_sq_sum_coprime, sum_mu_sq_div_totient_le, or 0 by
combCoef_eq_zero_of_not_coprime) bounds the model part. Top part: n not coprime to M is at most
4 (log X)^2 pointwise (euler_loss_sum_le); the coprime part is expanded in characters mod M exactly
as in CombL2 (ramanujanSum_div_totient_eq), the sum over j is at most M/phi(M) times the sum over
chi, and each chi is bounded by rep_char_L2 with h = 1/(2 Delta). -/
theorem rep_comb_L2 : ∃ C_G : ℝ, 0 < C_G ∧ ∀ (X q r c : ℕ) (Δ : ℝ),
    100000 ≤ X → 1 ≤ q → 1 ≤ r → Nat.Coprime c r → 64 * (q * r) ≤ X → 0 < Δ → 1 ≤ 1 / (2 * Δ) →
    3000 * (1 / (2 * Δ)) *
        (Real.log (2 + (1 / (2 * Δ)) ^ 2 / ((q : ℝ) * (r : ℝ) * (X : ℝ)))) ^ 2 ≤ (X : ℝ) →
    (1 / ((X / 8 : ℕ) : ℝ)) * ∑ i ∈ Finset.range (X / 8), ∑ j ∈ Finset.range q,
      ∫ θ in (-Δ)..Δ,
        ‖PS (X + i) (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ) -
          ((combCoef q r c j : ℝ) : ℂ) * VS (X + i) θ‖ ^ 2 ≤
      C_G * (q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨Cc, hCc, hchar⟩ := rep_char_L2
  refine ⟨16 * Cc + 10000, by positivity, ?_⟩
  intro X q r c Δ hX hq1 hr1 hcr hqrX hΔ hh1 hcond
  have hM1 : 1 ≤ q * r := Nat.mul_pos hq1 hr1
  haveI : NeZero (q * r) := ⟨by omega⟩
  obtain ⟨B, hMB, hB1000, h8B, hBup, hBlow⟩ := rep_comb_B_props q r X hq1 hr1 hX hqrX
  obtain ⟨h1000h, hharith⟩ := rep_comb_h_arith X q r B Δ hX hq1 hr1 hΔ hBlow hB1000 hcond
  have hN8 : 1 ≤ X / 8 := by omega
  have hN8R : (1 : ℝ) ≤ ((X / 8 : ℕ) : ℝ) := by exact_mod_cast hN8
  have hXR : (100000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  set L : ℝ := Real.log (X : ℝ) with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, ← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9; linarith
  have hlog_sq_le : L ^ 2 ≤ 4 * (X : ℝ) := by
    have hsq : L ≤ 2 * Real.sqrt (X : ℝ) := by
      have h1 : Real.log (Real.sqrt (X : ℝ)) ≤ Real.sqrt (X : ℝ) :=
        (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hXpos)).trans (by linarith)
      rw [Real.log_sqrt hXpos.le] at h1; rw [hLdef]; linarith
    have h2 := pow_le_pow_left₀ (by linarith) hsq 2
    rw [mul_pow, Real.sq_sqrt hXpos.le] at h2; linarith
  set a : ℝ := ((q * r : ℕ) : ℝ) / (Nat.totient (q * r) : ℝ) with ha
  set K : ℝ := 4 * ((q : ℝ) * (4 * (Real.log (X : ℝ)) ^ 2) ^ 2 +
        (((2 * B : ℕ) : ℝ) + (q : ℝ)) * (6 * ((2 * B : ℕ) : ℝ) * Real.log ((2 * B : ℕ) : ℝ)) +
        12 * Real.log (X : ℝ) * ((2 * B : ℕ) : ℝ) ^ 2) with hK
  set I : ℕ → DirichletCharacter ℂ (q * r) → ℝ := fun i χ =>
    ∫ θ in (-Δ)..Δ, ‖∑ n ∈ Finset.Icc 1 (X + i), ((rampW B B n : ℝ) : ℂ) *
          (χ (n : ZMod (q * r)) * (ArithmeticFunction.vonMangoldt n : ℂ) - (if χ = 1 then (1 : ℂ) else 0)) *
            e ((n : ℝ) * θ)‖ ^ 2 with hI
  have hi : ∀ i ∈ Finset.range (X / 8),
      ∑ j ∈ Finset.range q, ∫ θ in (-Δ)..Δ,
        ‖PS (X + i) (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ) -
          ((combCoef q r c j : ℝ) : ℂ) * VS (X + i) θ‖ ^ 2 ≤
        4 * (a * ∑ χ : DirichletCharacter ℂ (q * r), I i χ) + 2 * Δ * K := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact rep_comb_int X (X + i) q r c B Δ hΔ (by omega) hq1 hr1 hcr (by omega) (by omega) (by omega)
      (by omega) (by omega)
  have hchi : ∀ χ : DirichletCharacter ℂ (q * r),
      (1 / ((X / 8 : ℕ) : ℝ)) * ∑ i ∈ Finset.range (X / 8), I i χ ≤ Cc * L ^ 2 * (4 * Δ * (X : ℝ)) := by
    intro χ
    have hres := hchar X (q * r) B χ (1 / (2 * Δ)) hX hMB hB1000 h8B hh1 h1000h
    have hΔeq : 1 / (2 * (1 / (2 * Δ))) = Δ := by field_simp
    rw [hΔeq] at hres
    refine hres.trans ?_
    exact mul_le_mul_of_nonneg_left hharith (by positivity)
  have hcard : (Finset.univ : Finset (DirichletCharacter ℂ (q * r))).card = Nat.totient (q * r) := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ (q * r)]
  have htot_pos : (0 : ℝ) < (Nat.totient (q * r) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have ha_nn : 0 ≤ a := by positivity
  have hN8ne : ((X / 8 : ℕ) : ℝ) ≠ 0 := by linarith
  have hsumchi : ∑ χ : DirichletCharacter ℂ (q * r), (1 / ((X / 8 : ℕ) : ℝ)) * ∑ i ∈ Finset.range (X / 8), I i χ ≤
      (Nat.totient (q * r) : ℝ) * (Cc * L ^ 2 * (4 * Δ * (X : ℝ))) := by
    refine (Finset.sum_le_sum fun χ _ => hchi χ).trans_eq ?_
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hK_le : K ≤ 4 * (1072 * ((q : ℝ) * (r : ℝ) * (X : ℝ) * L ^ 2)) := by
    have hB2X : 2 * B ≤ X := by omega
    have hBpos : (0 : ℝ) < ((2 * B : ℕ) : ℝ) := by
      have : 0 < 2 * B := by omega
      exact_mod_cast this
    have hl0 : 0 ≤ Real.log ((2 * B : ℕ) : ℝ) := Real.log_nonneg (by
      have : 1 ≤ 2 * B := by omega
      exact_mod_cast this)
    have hlL : Real.log ((2 * B : ℕ) : ℝ) ≤ L :=
      Real.log_le_log hBpos (by exact_mod_cast hB2X)
    have hqB : (q : ℝ) ≤ (B : ℝ) := by
      have : q ≤ B := le_trans (Nat.le_mul_of_pos_right q hr1) hMB
      exact_mod_cast this
    have hk := rep_comb_K_arith (q : ℝ) (r : ℝ) (X : ℝ) (B : ℝ) L (Real.log ((2 * B : ℕ) : ℝ))
      hqR hrR hqB hBup hL1 hlog_sq_le hl0 hlL
    have e2 : ((2 * B : ℕ) : ℝ) = 2 * (B : ℝ) := by push_cast; ring
    rw [hK, e2, ← hLdef]
    rw [e2] at hk
    linarith
  calc (1 / ((X / 8 : ℕ) : ℝ)) * ∑ i ∈ Finset.range (X / 8), ∑ j ∈ Finset.range q, ∫ θ in (-Δ)..Δ,
        ‖PS (X + i) (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ) -
          ((combCoef q r c j : ℝ) : ℂ) * VS (X + i) θ‖ ^ 2
      ≤ (1 / ((X / 8 : ℕ) : ℝ)) * ∑ i ∈ Finset.range (X / 8),
          (4 * (a * ∑ χ : DirichletCharacter ℂ (q * r), I i χ) + 2 * Δ * K) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hi) (by positivity)
    _ = 4 * (a * ∑ χ : DirichletCharacter ℂ (q * r),
          (1 / ((X / 8 : ℕ) : ℝ)) * ∑ i ∈ Finset.range (X / 8), I i χ) + 2 * Δ * K := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm, ← Finset.mul_sum]
        field_simp
    _ ≤ 4 * (a * ((Nat.totient (q * r) : ℝ) * (Cc * L ^ 2 * (4 * Δ * (X : ℝ))))) +
          2 * Δ * (4 * (1072 * ((q : ℝ) * (r : ℝ) * (X : ℝ) * L ^ 2))) := by
        have h1 := mul_le_mul_of_nonneg_left hsumchi ha_nn
        have h2 := mul_le_mul_of_nonneg_left hK_le (by positivity : (0 : ℝ) ≤ 2 * Δ)
        linarith
    _ = 16 * Cc * ((q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * L ^ 2) +
          8576 * ((q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * L ^ 2) := by
        rw [ha]; push_cast; field_simp; ring
    _ ≤ (16 * Cc + 10000) * (q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * L ^ 2 := by
        have hP : 0 ≤ (q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * L ^ 2 := by positivity
        nlinarith

end KcHP
end
