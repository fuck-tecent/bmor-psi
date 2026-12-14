import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

namespace BTGRH

open Filter Finset

theorem psi_upper (θ δ : ℝ) (hθ : θ < 9/20) (hδ : 0 < δ) :
    ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X q a : ℕ, X₀ ≤ X → 2 ≤ q → Nat.Coprime a q →
      (q:ℝ) ≤ (X:ℝ)^θ →
      (∑ k ∈ (Finset.range (X+1)).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k) ≤ (1+δ)*(X:ℝ)/(Nat.totient q:ℝ) := by
  obtain ⟨C,hC,hψ⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  have hlog : ∀ᶠ x : ℝ in atTop, (Real.log x)^2 ≤ δ/(9*C) * x^(1/20:ℝ) := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1/20)).bound
      (show 0<δ/(9*C) by positivity), eventually_ge_atTop (1:ℝ)] with x h hx
    apply (le_abs_self _).trans
    simpa only [Real.rpow_natCast, Real.rpow_ofNat, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)] using h
  obtain ⟨T,hT⟩ := eventually_atTop.mp hlog
  refine ⟨max 16 ⌈T⌉₊, le_max_left .., ?_⟩
  intro X q a hX hq ha hqx
  have hX16 : 16 ≤ X := (le_max_left ..).trans hX
  have hx2 : (2:ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by omega)
  have hx : (0:ℝ) < X := by linarith
  have hx1 : (1:ℝ) ≤ X := by linarith
  have hXT : T ≤ (X:ℝ) := (Nat.le_ceil T).trans (by exact_mod_cast (le_max_right 16 ⌈T⌉₊).trans hX)
  have hq0 : 0 < q := by omega
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq0
  have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
  have hq9 : (q:ℝ) ≤ (X:ℝ)^(9/20:ℝ) :=
    hqx.trans (Real.rpow_le_rpow_of_exponent_le hx1 hθ.le)
  have hqX : (q:ℝ) ≤ X :=
    hq9.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (9/20:ℝ) ≤ 1))
  have hφX : (q.totient:ℝ) ≤ (X:ℝ)^(9/20:ℝ) :=
    (show (q.totient:ℝ) ≤ q by exact_mod_cast Nat.totient_le q).trans hq9
  have hlog3 : Real.log (2*(q:ℝ)*X) ≤ 3 * Real.log X := by
    calc Real.log (2*(q:ℝ)*X) ≤ Real.log ((X:ℝ)^3) := by
           apply Real.log_le_log (by positivity)
           calc 2*(q:ℝ)*X ≤ (X:ℝ)*X*X := by gcongr
                _ = _ := by ring
         _ = _ := by rw [Real.log_pow]; norm_num
  have hlog0 : 0 ≤ Real.log (2*(q:ℝ)*X) := Real.log_nonneg (by
    have : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    nlinarith only [mul_le_mul this hx1 (by norm_num) hqr.le])
  have habs := hψ q a X hq0 ha (by omega)
  have hweight : C * Real.sqrt X * (Real.log (2*(q:ℝ)*X))^2 * q.totient ≤ δ * X := by
    calc C * Real.sqrt X * (Real.log (2*(q:ℝ)*X))^2 * q.totient
        ≤ C * Real.sqrt X * (3 * Real.log X)^2 * (X:ℝ)^(9/20:ℝ) := by
          gcongr
      _ = (9*C) * ((Real.log X)^2) * (Real.sqrt X * (X:ℝ)^(9/20:ℝ)) := by ring
      _ ≤ (9*C) * (δ/(9*C) * (X:ℝ)^(1/20:ℝ)) * (Real.sqrt X * (X:ℝ)^(9/20:ℝ)) := by
          gcongr
          exact hT X hXT
      _ = δ * (X:ℝ) := by
          rw [Real.sqrt_eq_rpow]
          have hp : (X:ℝ)^(1/20:ℝ) * (X:ℝ)^(1/2:ℝ) * (X:ℝ)^(9/20:ℝ) = X := by
            rw [← Real.rpow_add hx, ← Real.rpow_add hx]
            norm_num
          calc 9*C*(δ/(9*C)*(X:ℝ)^(1/20:ℝ))*((X:ℝ)^(1/2:ℝ)*(X:ℝ)^(9/20:ℝ))
                 = δ * ((X:ℝ)^(1/20:ℝ)*(X:ℝ)^(1/2:ℝ)*(X:ℝ)^(9/20:ℝ)) := by field_simp
               _ = _ := by rw [hp]
  have hψ' := (abs_le.mp habs).2
  have hweight' := (le_div_iff₀ hφ).mpr hweight
  calc _ ≤ (X:ℝ)/q.totient + C * Real.sqrt X * (Real.log (2*(q:ℝ)*X))^2 := by linarith
       _ ≤ (X:ℝ)/q.totient + δ*X/q.totient := by linarith
       _ = _ := by ring

end BTGRH

namespace BTSmall

open Filter

theorem eventually_bound {θ δ : ℝ} (hθ : θ < 9 / 20) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, (X : ℝ) ^ θ * Real.sqrt X * Real.log X ≤ δ * X := by
  have hr : 0 < 1 / 2 - θ := by linarith
  have h := (isLittleO_log_rpow_atTop hr).bound hδ
  have hcast : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hcast.eventually h, eventually_ge_atTop 1] with X hX h1
  have hp : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hl : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast h1)
  simp only [Real.norm_eq_abs, abs_of_nonneg hl, abs_of_nonneg (Real.rpow_nonneg hp.le _)] at hX
  calc
    (X : ℝ) ^ θ * Real.sqrt X * Real.log X
        ≤ (X : ℝ) ^ θ * Real.sqrt X * (δ * (X : ℝ) ^ (1 / 2 - θ)) := by
          gcongr
    _ = δ * (X : ℝ) := by
      rw [Real.sqrt_eq_rpow, mul_mul_mul_comm, mul_comm ((X : ℝ) ^ θ) δ, mul_assoc,
        ← Real.rpow_add hp, ← Real.rpow_add hp, show θ + (1 / 2 + (1 / 2 - θ)) = 1 by ring,
        Real.rpow_one]

end BTSmall

namespace BTGRH

open Finset

theorem count_split (X q a : ℕ) (hX : 16 ≤ X) :
    (((Icc 2 X).filter (fun p : ℕ => p.Prime ∧ p % q = a % q)).card : ℝ) *
        Real.log (X : ℝ) ≤
      Real.sqrt (X : ℝ) * Real.log (X : ℝ) +
        2 * ∑ k ∈ (range (X + 1)).filter (fun k => k % q = a % q),
          ArithmeticFunction.vonMangoldt k := by
  classical
  let primes := (Icc 2 X).filter (fun p : ℕ => p.Prime ∧ p % q = a % q)
  let small := primes.filter (fun p : ℕ => (p : ℝ) ≤ Real.sqrt X)
  let large := primes.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Real.sqrt X)
  let residue := (range (X + 1)).filter (fun k => k % q = a % q)
  have hpartition : (small.card : ℝ) + (large.card : ℝ) = (primes.card : ℝ) := by
    exact_mod_cast primes.card_filter_add_card_filter_not (fun p : ℕ => (p : ℝ) ≤ Real.sqrt X)
  have hsub_small : small ⊆ Icc 1 ⌊Real.sqrt X⌋₊ := by
    intro p hp
    obtain ⟨hpp, hps⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(mem_filter.mp hpp).2.1.pos, Nat.le_floor hps⟩
  have hsmall_nat : small.card ≤ ⌊Real.sqrt X⌋₊ := by
    have h := card_le_card hsub_small
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using h
  have hsmall : (small.card : ℝ) ≤ Real.sqrt X :=
    (show (small.card : ℝ) ≤ (⌊Real.sqrt X⌋₊ : ℝ) by exact_mod_cast hsmall_nat).trans
      (Nat.floor_le (Real.sqrt_nonneg _))
  have hsub_large : large ⊆ residue := by
    intro p hp
    obtain ⟨hpI, hpr, hpq⟩ := mem_filter.mp (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp hpI).2; omega), hpq⟩
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlarge : (large.card : ℝ) * (Real.log X / 2) ≤
      ∑ k ∈ residue, ArithmeticFunction.vonMangoldt k := by
    calc
      _ = ∑ _p ∈ large, (Real.log X / 2) := by simp
      _ ≤ ∑ p ∈ large, ArithmeticFunction.vonMangoldt p := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hp', hsize⟩ := mem_filter.mp hp
        have hprime : p.Prime := (mem_filter.mp hp').2.1
        rw [ArithmeticFunction.vonMangoldt_apply_prime hprime, ← Real.log_sqrt hx.le]
        exact Real.log_le_log (Real.sqrt_pos.2 hx) (lt_of_not_ge hsize).le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub_large
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hs := mul_le_mul_of_nonneg_right hsmall (Real.log_natCast_nonneg X)
  change (primes.card : ℝ) * Real.log X ≤ _ + 2 * ∑ k ∈ residue, ArithmeticFunction.vonMangoldt k
  rw [← hpartition, add_mul]
  linarith

end BTGRH

theorem Conjectures.Goldbach.Iwaniec1982BrunTitchmarsh9over20 : (letI := Classical.propDecidable;
∀ (ε θ : ℝ), 0 < ε → 0 < θ → θ < (9 : ℝ) / 20 →
  ∃ (X₀ : ℕ), 16 ≤ X₀ ∧
    ∀ (X q a : ℕ), X₀ ≤ X → 2 ≤ q → Nat.Coprime a q →
      (q : ℝ) ≤ ((X : ℝ) ^ θ) →
      (((Finset.Icc 2 X).filter (fun p : ℕ => Nat.Prime p ∧ p % q = a % q)).card : ℝ) ≤
        ((16 / (8 - 3 * θ)) + ε) * (X : ℝ) / ((Nat.totient q : ℝ) * Real.log (X : ℝ))) := by
  classical
  intro ε θ hε hθ hθupper
  have hδ : 0 < ε / 4 := by linarith
  obtain ⟨N, hN, hpsi⟩ := BTGRH.psi_upper θ (ε / 4) hθupper hδ
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (BTSmall.eventually_bound hθupper hδ)
  refine ⟨max N M, hN.trans (le_max_left ..), ?_⟩
  intro X q a hX hq ha hrange
  have hXN := (le_max_left N M).trans hX
  have hXM := (le_max_right N M).trans hX
  have h16 : 16 ≤ X := hN.trans hXN
  have hx : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hlog := Real.log_pos hx
  have hφ : 0 < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  have hφle : (Nat.totient q : ℝ) ≤ (X : ℝ)^θ :=
    (show (q.totient : ℝ) ≤ q by exact_mod_cast Nat.totient_le q).trans hrange
  have hsmall : (Real.sqrt X * Real.log X) * (q.totient : ℝ) ≤ (ε / 4) * X := by
    calc
      _ ≤ Real.sqrt X * Real.log X * (X : ℝ)^θ :=
        mul_le_mul_of_nonneg_left hφle (mul_nonneg (Real.sqrt_nonneg _) hlog.le)
      _ = _ := by ring
      _ ≤ _ := hM X hXM
  let S := ∑ k ∈ (Finset.range (X+1)).filter (fun k => k % q = a % q),
    ArithmeticFunction.vonMangoldt k
  have hS : S * (q.totient : ℝ) ≤ (1 + ε / 4) * X :=
    (le_div_iff₀ hφ).mp (hpsi X q a hXN hq ha hrange)
  let P := (Finset.Icc 2 X).filter (fun p : ℕ => Nat.Prime p ∧ p % q = a % q)
  have hP : (P.card : ℝ) * Real.log X ≤ Real.sqrt X * Real.log X + 2 * S := by
    simpa [P, S] using BTGRH.count_split X q a h16
  have hden : 0 < 8 - 3 * θ := by linarith
  have hconst : 2 ≤ 16 / (8 - 3 * θ) := (le_div_iff₀ hden).mpr (by linarith)
  convert_to (P.card : ℝ) ≤ (16 / (8 - 3 * θ) + ε) * X /
    ((q.totient : ℝ) * Real.log X) using 1
  · congr 2
    ext p
    simp [P]
  apply (le_div_iff₀ (mul_pos hφ hlog)).mpr
  calc
    _ = ((P.card : ℝ) * Real.log X) * (q.totient : ℝ) := by ring
    _ ≤ (Real.sqrt X * Real.log X + 2 * S) * (q.totient : ℝ) :=
      mul_le_mul_of_nonneg_right hP hφ.le
    _ ≤ (2 + 3 * (ε / 4)) * X := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
