import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.Marks
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Bilinear.Struct
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Cells.G3

/-! Lemma 10.16 for an admissible family: the three structural inputs of
`lemma1016_measure_gen` are proved here.  Block (e), owner KTe.

* (P1) a label `c` (a product of `J+1` marks from each `P i`) has at most `(J+1)^k` divisors in
  `A`; so at most `2^k L^(kι)` for `J = ⌊L^ι⌋`.
* (P2) `ϖ(a) ≤ 30 exp(-λ₁) ≤ 30 L^(-B)` by `1/30 ≤ V_i` (`KcThm26.MinRed.Vi_bounds`).
* (P3) `∑_{a ∈ A ∩ [Y,4Y]} ϖ(a) ≤ 1` (`KcSec10.Bil.sum_varpi_le_one`). -/

namespace KcSec10.Cells

open Finset MeasureTheory
open Classical

/-- A family satisfies the admissibility used by `KcSec10.Bil`. -/
lemma adm_of_family {N k : ℕ} {lam : ℕ → ℝ} {B θ₂ : ℝ} (hF : KcThm26.Family N k lam B θ₂)
    (hB : 2 ≤ B) (hL : Real.exp 20 ≤ Real.log (N : ℝ)) : KcSec10.Bil.Adm k lam := by
  refine ⟨?_, hF.2.2⟩
  have hLpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hL
  have hlogL : 20 ≤ Real.log (Real.log (N : ℝ)) := by
    rw [Real.le_log_iff_exp_le hLpos]; exact hL
  have := hF.1
  nlinarith

lemma four_le_of_log {N : ℕ} (hL : Real.exp 20 ≤ Real.log (N : ℝ)) : 4 ≤ N := by
  by_contra h
  push Not at h
  have hN : (N : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp h
  have h21 : (21 : ℝ) ≤ Real.exp 20 := by
    have := Real.add_one_le_exp (20 : ℝ); linarith
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0; simp at hL; linarith
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast hpos
    have := Real.log_le_sub_one_of_pos hNpos
    linarith

/-- `1/30 ≤ V_i` for an admissible family at a large `N`. -/
lemma Vi_lower {N k : ℕ} {lam : ℕ → ℝ} {B θ₂ : ℝ} (hF : KcThm26.Family N k lam B θ₂)
    (hB : 2 ≤ B) (hθ₂ : θ₂ < 1 / 2) (hL : Real.exp 20 ≤ Real.log (N : ℝ)) (i : Fin k) :
    (1 : ℝ) / 30 ≤ ∑ p ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (p : ℝ) := by
  obtain ⟨h40, hlamk, hHsub⟩ := KcThm26.MinRed.family_large hF hB hθ₂ hL
  exact ((KcThm26.MinRed.Vi_bounds hF (by linarith) (four_le_of_log hL) h40 hlamk hHsub).1 i).1

/-- (P3) `∑_{a ∈ A_Y} ϖ(a) ≤ 1`. -/
theorem sum_varpi_AY_le_one {N k : ℕ} {lam : ℕ → ℝ} {B θ₂ : ℝ}
    (hF : KcThm26.Family N k lam B θ₂) (hB : 2 ≤ B) (hθ₂ : θ₂ < 1 / 2)
    (hL : Real.exp 20 ≤ Real.log (N : ℝ)) (Y : ℕ) :
    ∑ a ∈ KcThm26.AY N k lam Y, KcThm114.varpi N k lam a ≤ 1 := by
  refine KcSec10.Bil.sum_varpi_le_one (adm_of_family hF hB hL) _ ?_ ?_
  · intro a ha
    exact (Finset.mem_filter.mp ha).2
  · intro i
    have := Vi_lower hF hB hθ₂ hL i
    linarith

/-- (P2) `ϖ(a) ≤ 30 L^(-B)` for `a ∈ A`, `k ≥ 1`. -/
theorem varpi_le {N k : ℕ} {lam : ℕ → ℝ} {B θ₂ : ℝ} (hF : KcThm26.Family N k lam B θ₂)
    (hB : 2 ≤ B) (hθ₂ : θ₂ < 1 / 2) (hL : Real.exp 20 ≤ Real.log (N : ℝ)) (hk : 1 ≤ k)
    {a : ℕ} (ha : KcThm26.InA N k lam a) :
    KcThm114.varpi N k lam a ≤ 30 * Real.log (N : ℝ) ^ (-B) := by
  have hA := adm_of_family hF hB hL
  obtain ⟨h40, _, _⟩ := KcThm26.MinRed.family_large hF hB hθ₂ hL
  set e := Real.exp (lam 1)
  have he30 : 30 ≤ e := by
    have := Real.add_one_le_exp (lam 1); simp only [e]; linarith
  have hepos : 0 < e := Real.exp_pos _
  -- each term is at most `30 / e ≤ 1`
  have hterm : ∀ i : Fin k, ∀ p ∈ KcThm26.markSet N k lam i,
      0 ≤ (1 : ℝ) / ((∑ ℓ ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (ℓ : ℝ)) * ((p : ℝ) + 1)) ∧
      (1 : ℝ) / ((∑ ℓ ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (ℓ : ℝ)) * ((p : ℝ) + 1)) ≤
        30 / e := by
    intro i p hp
    have hV := Vi_lower hF hB hθ₂ hL i
    set V := ∑ ℓ ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (ℓ : ℝ)
    have hpe : e < (p : ℝ) := by
      have hpm := (Finset.mem_filter.mp hp).2.2.2.1
      have hmono : lam 1 ≤ lam ((i : ℕ) + 1) := by
        rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
        · rw [h0]
        · have h7 := KcSec10.Bil.lam_mono hA 1 ((i : ℕ) + 1) le_rfl (by omega) (by omega)
          have h1 := KcSec10.Bil.lam_pos hA 1 le_rfl (by omega)
          linarith
      exact lt_of_le_of_lt (Real.exp_le_exp.mpr hmono) hpm
    have hVp : 0 < V * ((p : ℝ) + 1) := by positivity
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ hVp hepos]
    nlinarith
  have hinner : ∀ i : Fin k, 0 ≤ ∏ p ∈ a.primeFactors.filter
      (fun p => p ∈ KcThm26.markSet N k lam i),
      (1 : ℝ) / ((∑ ℓ ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (ℓ : ℝ)) * ((p : ℝ) + 1)) ∧
      ∏ p ∈ a.primeFactors.filter (fun p => p ∈ KcThm26.markSet N k lam i),
      (1 : ℝ) / ((∑ ℓ ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (ℓ : ℝ)) * ((p : ℝ) + 1)) ≤
        30 / e := by
    intro i
    rw [KcSec10.Bil.filter_eq_singleton ha i, Finset.prod_singleton]
    exact hterm i _ (KcSec10.Bil.pr_mem_markSet ha i)
  have h30e : 30 / e ≤ 1 := by rw [div_le_one hepos]; exact he30
  set i0 : Fin k := ⟨0, by omega⟩
  have hprod : KcThm114.varpi N k lam a ≤ 30 / e := by
    unfold KcThm114.varpi
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have hrest : ∏ i ∈ Finset.univ.erase i0, ∏ p ∈ a.primeFactors.filter
        (fun p => p ∈ KcThm26.markSet N k lam i),
        (1 : ℝ) / ((∑ ℓ ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (ℓ : ℝ)) * ((p : ℝ) + 1)) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => (hinner i).1) (fun i _ => (hinner i).2.trans h30e)
    have hr0 := Finset.prod_nonneg (s := Finset.univ.erase i0) (fun i _ => (hinner i).1)
    have h0 := hinner i0
    calc _ ≤ 30 / e * 1 := mul_le_mul h0.2 hrest hr0 (by positivity)
      _ = 30 / e := mul_one _
  refine hprod.trans ?_
  -- `e = exp (lam 1) ≥ exp (B log L) = L^B`
  have hLpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hL
  have hLB : Real.log (N : ℝ) ^ B ≤ e := by
    rw [Real.rpow_def_of_pos hLpos]
    exact Real.exp_le_exp.mpr (by have := hF.1; linarith)
  rw [Real.rpow_neg hLpos.le, div_eq_mul_inv]
  have hLBpos : 0 < Real.log (N : ℝ) ^ B := Real.rpow_pos_of_pos hLpos _
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hLBpos hLB) (by norm_num)

/-- A label: a product of `J+1` marks from each `P i`. -/
def IsLabel (N k : ℕ) (lam : ℕ → ℝ) (J c : ℕ) : Prop :=
  ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (KcThm26.markSet N k lam i).powersetCard (J + 1)) ∧
    c = ∏ i, ∏ p ∈ S i, p

/-- (P1) A label has at most `(J+1)^k` divisors in `A`. -/
theorem card_G3divs_le {N k : ℕ} {lam : ℕ → ℝ} (hA : KcSec10.Bil.Adm k lam) (Y D J c : ℕ)
    (hc : IsLabel N k lam J c) : (G3divs N k lam Y D c).card ≤ (J + 1) ^ k := by
  obtain ⟨S, hS, rfl⟩ := hc
  have hSsub : ∀ i, S i ⊆ KcThm26.markSet N k lam i := fun i =>
    (Finset.mem_powersetCard.mp (hS i)).1
  have hScard : ∀ i, (S i).card = J + 1 := fun i => (Finset.mem_powersetCard.mp (hS i)).2
  have hInA : ∀ b ∈ G3divs N k lam Y D (∏ i, ∏ p ∈ S i, p), KcThm26.InA N k lam b := by
    intro b hb
    simp only [G3divs, KcThm26.AY, Finset.mem_filter] at hb
    exact hb.1.2
  have hmaps : Set.MapsTo (fun b => fun i : Fin k => KcSec10.Bil.pr N k lam b i)
      (G3divs N k lam Y D (∏ i, ∏ p ∈ S i, p) : Set ℕ) (Fintype.piFinset S : Set (Fin k → ℕ)) := by
    intro b hb
    simp only [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    have hbA := hInA b hb
    have hdvd : b ∣ ∏ i, ∏ p ∈ S i, p := by
      simp only [Finset.mem_coe, G3divs, Finset.mem_filter] at hb
      exact hb.2.1
    have hp := KcSec10.Bil.pr_mem_primeFactors hbA i
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hpb := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨j, _, hj⟩ := (Prime.dvd_finsetProd_iff hpprime.prime _).mp (hpb.trans hdvd)
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpprime.prime _).mp hj
    have hqprime : q.Prime := (Finset.mem_filter.mp (hSsub j hq)).2.1
    have hpqe : KcSec10.Bil.pr N k lam b i = q := (Nat.prime_dvd_prime_iff_eq hpprime hqprime).mp hpq
    by_cases hij : i = j
    · subst hij; rw [hpqe]; exact hq
    · exfalso
      have h1 := KcSec10.Bil.pr_mem_markSet hbA i
      rw [hpqe] at h1
      exact Finset.disjoint_left.mp (KcSec10.Bil.markSet_disjoint (N := N) hA hij) h1 (hSsub j hq)
  have hinj : Set.InjOn (fun b => fun i : Fin k => KcSec10.Bil.pr N k lam b i)
      (G3divs N k lam Y D (∏ i, ∏ p ∈ S i, p) : Set ℕ) := fun a ha b hb hab =>
    KcSec10.Bil.prVec_injOn hA (hInA a ha) (hInA b hb) hab
  calc (G3divs N k lam Y D (∏ i, ∏ p ∈ S i, p)).card ≤ (Fintype.piFinset S).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
    _ = (J + 1) ^ k := by
        rw [Fintype.card_piFinset]
        simp [hScard]

/-- (P1), real form: `(⌊L^ι⌋ + 1)^k ≤ 2^k L^(kι)` for `L ≥ 1`, `ι ≥ 0`. -/
lemma floor_succ_pow_le (L ι : ℝ) (hL : 1 ≤ L) (hι : 0 ≤ ι) (k : ℕ) :
    (((⌊L ^ ι⌋₊ + 1) ^ k : ℕ) : ℝ) ≤ 2 ^ k * L ^ ((k : ℝ) * ι) := by
  have h1 : 1 ≤ L ^ ι := Real.one_le_rpow hL hι
  have h2 : ((⌊L ^ ι⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * L ^ ι := by
    push_cast
    have := Nat.floor_le (le_trans zero_le_one h1)
    linarith
  calc (((⌊L ^ ι⌋₊ + 1) ^ k : ℕ) : ℝ) = ((⌊L ^ ι⌋₊ + 1 : ℕ) : ℝ) ^ k := by push_cast; ring
    _ ≤ (2 * L ^ ι) ^ k := pow_le_pow_left₀ (by positivity) h2 k
    _ = 2 ^ k * L ^ ((k : ℝ) * ι) := by
        rw [mul_pow, ← Real.rpow_natCast (L ^ ι), ← Real.rpow_mul (by linarith), mul_comm ι]

/-- **Lemma 10.16 (measure) for an admissible family** at a large `N`, for a label `c` with
`J = ⌊L^ι⌋`: the set of `ρ ∈ [0,1]` for which `c` and `ρ` fail (G3) has measure at most
`2^(k+9) L^(kι + 10K₀ + γ₀ + 3 - B)`. -/
theorem lemma1016_family {N k : ℕ} {lam : ℕ → ℝ} {B θ₂ : ℝ}
    (hF : KcThm26.Family N k lam B θ₂) (hB : 2 ≤ B) (hθ₂ : θ₂ < 1 / 2)
    (hL20 : Real.exp 20 ≤ Real.log (N : ℝ)) (hk : 1 ≤ k) (T : ℕ → ℝ × ℝ) (Y D : ℕ)
    (d₁ γ₀ X ι : ℝ) (hd₁ : 0 ≤ d₁) (hγ₀ : 0 ≤ γ₀) (hι : 0 ≤ ι) (hD : 1 ≤ D) (c : ℕ)
    (hc : IsLabel N k lam ⌊Real.log (N : ℝ) ^ ι⌋₊ c) :
    volume.real (Set.Icc (0 : ℝ) 1 ∩ {ρ | ¬ G3 N k lam T Y D d₁ γ₀ X c ρ}) ≤
      2 ^ (k + 9) * Real.log (N : ℝ) ^ ((k : ℝ) * ι + 10 * K0of d₁ + γ₀ + 3 - B) := by
  set L := Real.log (N : ℝ)
  have hL : 1 ≤ L := by have := Real.add_one_le_exp (20 : ℝ); linarith
  have hL0 : 0 < L := by linarith
  set K := K0of d₁
  have hK : 0 ≤ K := by simp only [K, K0of]; linarith
  have hΔ : 0 ≤ 30 * L ^ (-B) := by positivity
  have hmax : ∀ a ∈ KcThm26.AY N k lam Y, KcThm114.varpi N k lam a ≤ 30 * L ^ (-B) :=
    fun a ha => varpi_le hF hB hθ₂ hL20 hk (Finset.mem_filter.mp ha).2
  have hgen := lemma1016_measure_gen N k lam T Y D d₁ γ₀ X c hD hL _ hΔ hmax
    (sum_varpi_AY_le_one hF hB hθ₂ hL20 Y)
  refine hgen.trans ?_
  have hcard : ((G3divs N k lam Y D c).card : ℝ) ≤ 2 ^ k * L ^ ((k : ℝ) * ι) := by
    have h1 := card_G3divs_le (adm_of_family hF hB hL20) Y D _ c hc
    have h2 : ((G3divs N k lam Y D c).card : ℝ) ≤ (((⌊L ^ ι⌋₊ + 1) ^ k : ℕ) : ℝ) := by
      exact_mod_cast h1
    exact h2.trans (floor_succ_pow_le L ι hL hι k)
  set δ := deltaX N d₁ γ₀
  have hδ : 0 < δ := Real.rpow_pos_of_pos hL0 _
  have hδL : δ * L ^ (4 * K + γ₀ + 3) = 1 := by
    simp only [δ, deltaX]
    rw [← Real.rpow_add hL0]
    have : -4 * K0of d₁ - γ₀ - 3 + (4 * K + γ₀ + 3) = 0 := by simp only [K]; ring
    rw [this, Real.rpow_zero]
  have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)
  have h8 : 8 / δ + 1 ≤ 9 * L ^ (4 * K + γ₀ + 3) := by
    have hinv : 1 / δ = L ^ (4 * K + γ₀ + 3) := by
      rw [div_eq_iff hδ.ne', mul_comm, hδL]
    have h1 : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
    calc 8 / δ + 1 ≤ 8 / δ + 1 / δ := by linarith
      _ = 9 * (1 / δ) := by ring
      _ = _ := by rw [hinv]
  have hε : (L ^ (-(2 * K))) ^ 2 * L ^ (4 * K) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
    have : -(2 * K) * ((2 : ℕ) : ℝ) + 4 * K = 0 := by push_cast; ring
    rw [this, Real.rpow_zero]
  have hεpos : 0 < (L ^ (-(2 * K))) ^ 2 := by positivity
  have hdiv : 30 * L ^ (-B) / (L ^ (-(2 * K))) ^ 2 = 30 * L ^ (-B) * L ^ (4 * K) := by
    rw [div_eq_iff hεpos.ne']
    calc 30 * L ^ (-B) = 30 * L ^ (-B) * ((L ^ (-(2 * K))) ^ 2 * L ^ (4 * K)) := by
          rw [hε, mul_one]
      _ = _ := by ring
  have hexp : L ^ ((k : ℝ) * ι) * L ^ (2 * K) * L ^ (4 * K + γ₀ + 3) * L ^ (-B) * L ^ (4 * K) =
      L ^ ((k : ℝ) * ι + 10 * K + γ₀ + 3 - B) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    congr 1; ring
  rw [hdiv]
  calc ((G3divs N k lam Y D c).card : ℝ) * L ^ (2 * K) * (8 / δ + 1) *
        (30 * L ^ (-B) * L ^ (4 * K))
      ≤ (2 ^ k * L ^ ((k : ℝ) * ι)) * L ^ (2 * K) * (9 * L ^ (4 * K + γ₀ + 3)) *
          (30 * L ^ (-B) * L ^ (4 * K)) := by
        gcongr
    _ = 270 * 2 ^ k * (L ^ ((k : ℝ) * ι) * L ^ (2 * K) * L ^ (4 * K + γ₀ + 3) * L ^ (-B) *
          L ^ (4 * K)) := by ring
    _ ≤ 2 ^ (k + 9) * L ^ ((k : ℝ) * ι + 10 * K + γ₀ + 3 - B) := by
        rw [hexp, pow_add]
        have : (0 : ℝ) ≤ 2 ^ k * L ^ ((k : ℝ) * ι + 10 * K + γ₀ + 3 - B) := by positivity
        nlinarith

end KcSec10.Cells
