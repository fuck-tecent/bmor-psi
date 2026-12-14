import Mathlib
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L1Interface
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4Base

/-!
# PROB-L4 Module 1: Calibrated Model Properties and Telescoping Reduction (`L4Model`)

Defines `calModel` matching `L4Statement`'s `cal` verbatim, establishes:
1. `calModel_norm_le_one`: `‖g n‖ ≤ 1` for all `1 ≤ n ≤ X`.
2. `calModel_eq_b_mul_mult`: in the `¬ small` branch, `g n = b * g₁ n` on `1..X` where
   `‖b‖ ≤ 1`, `IsBoundedMult g₁`, and `g₁ 1 = 1`.
3. `CalFourierHyp`: the single global Fourier approximation bound on `Finset.Icc 1 (X / 2)`.
4. `l4_of_peluse_and_calFourier`: exact telescoping reduction
   `PeluseGlobalU2Hyp → CalFourierHyp → L4Statement`.
-/

namespace Conjectures.Goldbach.Ogp07.L4

open Finset
open Conjectures.Goldbach.Ogp07.Common
open scoped BigOperators Classical

noncomputable section

/-! ### Section 1: Exact Verbatim Definitions for `cal` -/

/-- Scale parameter `Y = (log X)^(1/1000000)` in `L4Statement`. -/
def calY (X : ℕ) : ℝ := Real.log (X : ℝ) ^ (1 / 1000000 : ℝ)

/-- Small-AP condition in `cal`. -/
def calSmall (X : ℕ) (f : ℕ → ℂ) : Prop :=
  ∀ u d k : ℕ, 0 < u → 0 < d → 0 < k → u + (k - 1) * d ≤ X →
    ‖∑ i ∈ Finset.range k, f (u + i * d)‖ ≤ (X : ℝ) / calY X

/-- Pretentious distance `D(q, χ, t)` on primes `2 ≤ p ≤ X` in `cal`. -/
def calDist (X : ℕ) (f : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime,
    (1 - (f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ)

/-- `4Y`-roughness predicate `R` in `cal`. -/
def calRough (X : ℕ) (n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, 4 * calY X < (p : ℝ)

/-- Set `S = {a ∈ [1, X] | R a}` of `4Y`-rough integers up to `X`. -/
def calS (X : ℕ) : Finset ℕ := (Finset.Icc 1 X).filter (calRough X)

/-- Completely multiplicative Euler-product modulus `A(v)` in `cal`. -/
def calA (X : ℕ) (f : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (v : ℝ) : ℝ :=
  ‖∑' n : ℕ, if 0 < n ∧ calRough X n then
    (∏ p ∈ n.primeFactors, (f p * star (χ p)) ^ (n.factorization p)) *
      Complex.exp ((-1 - 1 / (Real.log (X : ℝ) : ℂ) - Complex.I * v) * Real.log (n : ℝ))
    else 0‖

/-- Calibration constant `b` averaged over `calS X`. -/
def calB (X : ℕ) (f : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  (∑ a ∈ calS X, f a * star (χ a) * Complex.exp (-Complex.I * t * Real.log (a : ℝ))) /
    ((calS X).card : ℂ)

/-- Exact calibrated pretentious model predicate `cal X f g` from `L4Statement`. -/
def calModel (X : ℕ) (f g : ℕ → ℂ) : Prop :=
  if calSmall X f then (∀ n : ℕ, 1 ≤ n → n ≤ X → g n = 0)
  else
    ∃ (q : ℕ) (χ : DirichletCharacter ℂ q) (s t : ℝ),
      0 < q ∧ (q : ℝ) ≤ 2 * calY X ∧ |s| ≤ calY X ^ 10 ∧
      (∀ (r : ℕ) (ψ : DirichletCharacter ℂ r) (v : ℝ),
        0 < r → (r : ℝ) ≤ 2 * calY X → |v| ≤ calY X ^ 10 →
        calDist X f q χ s ≤ calDist X f r ψ v) ∧
      |t| ≤ Real.log (X : ℝ) ∧
      (∀ v : ℝ, |v| ≤ Real.log (X : ℝ) →
        calA X f q χ v ≤ calA X f q χ t ∧ (calA X f q χ v = calA X f q χ t → t ≤ v)) ∧
      ∀ d a : ℕ, 0 < d → a ∈ calS X → d * a ≤ X →
        (∀ p ∈ d.primeFactors, (p : ℝ) ≤ 4 * calY X) →
        g (d * a) = f d * calB X f q χ t * χ a * Complex.exp (Complex.I * t * Real.log (a : ℝ))

/-! ### Section 2: 1-Boundedness and Multiplicative Factorization of `g` -/

lemma one_mem_calS {X : ℕ} (hX : 1 ≤ X) : 1 ∈ calS X := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hX⟩, ?_⟩
  intro p hp
  simp at hp

lemma calS_card_pos {X : ℕ} (hX : 1 ≤ X) : 0 < (calS X).card :=
  Finset.card_pos.mpr ⟨1, one_mem_calS hX⟩

lemma norm_calB_le_one {X : ℕ} (hX : 1 ≤ X) {f : ℕ → ℂ} (hf : IsBoundedMult f)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖calB X f q χ t‖ ≤ 1 := by
  have hcard_pos : (0 : ℝ) < ((calS X).card : ℝ) := by exact_mod_cast calS_card_pos hX
  unfold calB
  rw [norm_div, Complex.norm_natCast, div_le_one hcard_pos]
  calc ‖∑ a ∈ calS X, f a * star (χ a) * Complex.exp (-Complex.I * t * Real.log (a : ℝ))‖
      ≤ ∑ a ∈ calS X, ‖f a * star (χ a) * Complex.exp (-Complex.I * t * Real.log (a : ℝ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _a ∈ calS X, (1 : ℝ) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have ha1 : 0 < a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
        rw [norm_mul, norm_mul, norm_star]
        have hexp : ‖Complex.exp (-Complex.I * (t : ℂ) * Real.log (a : ℝ))‖ = 1 := by
          have hrew : -Complex.I * (t : ℂ) * Real.log (a : ℝ) =
              ((-(t * Real.log (a : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hrew, Complex.norm_exp_ofReal_mul_I]
        rw [hexp, mul_one]
        exact (mul_le_mul (hf.1 a ha1) (norm_dirichletChar_le_one χ a) (norm_nonneg _) zero_le_one).trans
          (by norm_num)
    _ = ((calS X).card : ℝ) := by simp

lemma roughPart_mem_calS {X n : ℕ} (hn1 : 1 ≤ n) (hnX : n ≤ X) :
    roughPart (4 * calY X) n ∈ calS X := by
  have hpos := roughPart_pos (4 * calY X) n
  have hmul := smoothPart_mul_roughPart (4 * calY X) (by omega : 0 < n)
  have hle : roughPart (4 * calY X) n ≤ n := by
    have hs := smoothPart_pos (4 * calY X) n
    calc roughPart (4 * calY X) n = 1 * roughPart (4 * calY X) n := (one_mul _).symm
      _ ≤ smoothPart (4 * calY X) n * roughPart (4 * calY X) n := Nat.mul_le_mul_right _ hs
      _ = n := hmul
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle.trans hnX⟩,
    roughPart_primeFactors_gt (4 * calY X) n⟩

/-- Underlying 1-bounded multiplicative factor `g₁(d * a) = f(d) * χ(a) * a^(i t)` of `g`. -/
def calModelMult (X : ℕ) (f : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) : ℂ :=
  f (smoothPart (4 * calY X) n) * χ (roughPart (4 * calY X) n : ZMod q) *
    Complex.exp (Complex.I * (t : ℂ) * Real.log (roughPart (4 * calY X) n : ℝ))

lemma norm_calModelMult_le_one (X : ℕ) {f : ℕ → ℂ} (hf : IsBoundedMult f)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    ‖calModelMult X f q χ t n‖ ≤ 1 := by
  unfold calModelMult
  rw [norm_mul, norm_mul]
  have hexp : ‖Complex.exp (Complex.I * (t : ℂ) * Real.log (roughPart (4 * calY X) n : ℝ))‖ = 1 := by
    have hrew : Complex.I * (t : ℂ) * Real.log (roughPart (4 * calY X) n : ℝ) =
        ((t * Real.log (roughPart (4 * calY X) n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hrew, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, mul_one]
  exact (mul_le_mul (hf.1 _ (smoothPart_pos _ n)) (norm_dirichletChar_le_one χ _)
    (norm_nonneg _) zero_le_one).trans (by norm_num)

lemma calModelMult_one (X : ℕ) {f : ℕ → ℂ} (hf1 : f 1 = 1)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    calModelMult X f q χ t 1 = 1 := by
  unfold calModelMult
  rw [smoothPart_one, roughPart_one, hf1, Nat.cast_one, Nat.cast_one, map_one, Real.log_one]
  simp

lemma isBoundedMult_calModelMult (X : ℕ) {f : ℕ → ℂ} (hf : IsBoundedMult f)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    IsBoundedMult (calModelMult X f q χ t) := by
  refine ⟨fun n _ => norm_calModelMult_le_one X hf q χ t n, fun a b ha hb hcop => ?_⟩
  unfold calModelMult
  obtain ⟨hs, hr⟩ := smoothPart_mul_of_coprime (4 * calY X) ha hb hcop
  rw [hs, hr]
  have hs_cop : Nat.Coprime (smoothPart (4 * calY X) a) (smoothPart (4 * calY X) b) := by
    have ha_dvd : smoothPart (4 * calY X) a ∣ a :=
      ⟨roughPart (4 * calY X) a, (smoothPart_mul_roughPart _ ha).symm⟩
    have hb_dvd : smoothPart (4 * calY X) b ∣ b :=
      ⟨roughPart (4 * calY X) b, (smoothPart_mul_roughPart _ hb).symm⟩
    exact (hcop.coprime_dvd_left ha_dvd).coprime_dvd_right hb_dvd
  rw [hf.2 _ _ (smoothPart_pos _ a) (smoothPart_pos _ b) hs_cop]
  rw [Nat.cast_mul, map_mul]
  have hra_pos : (0 : ℝ) < (roughPart (4 * calY X) a : ℝ) := by exact_mod_cast roughPart_pos _ a
  have hrb_pos : (0 : ℝ) < (roughPart (4 * calY X) b : ℝ) := by exact_mod_cast roughPart_pos _ b
  have hlog : Real.log ((roughPart (4 * calY X) a * roughPart (4 * calY X) b : ℕ) : ℝ) =
      Real.log (roughPart (4 * calY X) a : ℝ) + Real.log (roughPart (4 * calY X) b : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul hra_pos.ne' hrb_pos.ne']
  rw [hlog]
  have hexp : Complex.exp (Complex.I * (t : ℂ) *
        ((Real.log (roughPart (4 * calY X) a : ℝ) + Real.log (roughPart (4 * calY X) b : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ) * Real.log (roughPart (4 * calY X) a : ℝ)) *
      Complex.exp (Complex.I * (t : ℂ) * Real.log (roughPart (4 * calY X) b : ℝ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  ring

lemma calModel_eq_b_mul_mult {X : ℕ} {f g : ℕ → ℂ} {q : ℕ} {χ : DirichletCharacter ℂ q} {t : ℝ}
    (hg_eq : ∀ d a : ℕ, 0 < d → a ∈ calS X → d * a ≤ X →
      (∀ p ∈ d.primeFactors, (p : ℝ) ≤ 4 * calY X) →
      g (d * a) = f d * calB X f q χ t * χ a * Complex.exp (Complex.I * t * Real.log (a : ℝ)))
    {n : ℕ} (hn1 : 1 ≤ n) (hnX : n ≤ X) :
    g n = calB X f q χ t * calModelMult X f q χ t n := by
  have hmul := smoothPart_mul_roughPart (4 * calY X) (by omega : 0 < n)
  have h1 := hg_eq (smoothPart (4 * calY X) n) (roughPart (4 * calY X) n)
    (smoothPart_pos _ n) (roughPart_mem_calS hn1 hnX) (hmul.le.trans hnX)
    (smoothPart_primeFactors_le _ n)
  rw [hmul] at h1
  rw [h1]
  unfold calModelMult
  ring

/-- Any calibrated model `g` satisfying `calModel X f g` is `1`-bounded on `1..X`. -/
lemma calModel_norm_le_one {X : ℕ} (hX : 1 ≤ X) {f g : ℕ → ℂ} (hf : IsBoundedMult f)
    (hcal : calModel X f g) :
    ∀ n : ℕ, 1 ≤ n → n ≤ X → ‖g n‖ ≤ 1 := by
  unfold calModel at hcal
  split_ifs at hcal with hsmall
  · intro n hn1 hnX
    rw [hcal n hn1 hnX, norm_zero]
    norm_num
  · rcases hcal with ⟨q, χ, s, t, _, _, _, _, _, _, hg_eq⟩
    intro n hn1 hnX
    rw [calModel_eq_b_mul_mult hg_eq hn1 hnX, norm_mul]
    exact (mul_le_mul (norm_calB_le_one hX hf χ t) (norm_calModelMult_le_one X hf q χ t n)
      (norm_nonneg _) zero_le_one).trans (by norm_num)

/-! ### Section 3: Global Fourier Approximation Contract and Telescoping Reduction -/

/-- Global Fourier approximation bound for `f - g` on `Finset.Icc 1 (X / 2)`. -/
def CalFourierHyp : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
    ∀ f g : ℕ → ℂ, IsBoundedMult f → f 1 = 1 → calModel X f g →
      ∀ α : ℝ,
        ‖∑ n ∈ Finset.Icc 1 (X / 2), (f n - g n) * eC (α * (n : ℝ))‖ ≤
          ((X / 2 : ℕ) : ℝ) * C * (Real.log ((X / 2 : ℕ) : ℝ)) ^ (-c)

/-- Reduction of `L4Statement` to `PeluseGlobalU2Hyp` and `CalFourierHyp`. -/
theorem l4_of_peluse_and_calFourier
    (hPeluse : PeluseGlobalU2Hyp) (hCal : CalFourierHyp) : L4Statement := by
  unfold L4Statement
  intro B cal k P hk hP0 hInj hEval0 D F G hG E
  have hDpos : 1 ≤ PolyDeg P := polyDeg_pos hk hP0 hInj hEval0
  obtain ⟨Cp, cp, hCp_pos, hcp_pos, Np, hPel⟩ := hPeluse k P hk hP0 hInj hEval0 hG
  obtain ⟨Cf, cf, hCf_pos, hcf_pos, Xf, hXf16, hFou⟩ := hCal
  have hsc16 : 16 ≤ polyScale P := polyScale_ge_16 P
  let c₀ : ℝ := min (cf * cp) cp
  have hc0_pos : 0 < c₀ := lt_min (mul_pos hcf_pos hcp_pos) hcp_pos
  -- Choose N₀ large enough so log M ≥ 2, M ≥ 8, (Cf / 2) * (log M)^(-cf) ≤ 1, and M ≤ N^2
  let N₁ : ℕ := max (max Np Xf) (max 100 (polyScale P + ⌈Real.exp ((max 1 Cf) ^ (1 / cf))⌉₊ + 1))
  let C₀ : ℝ := 2 * ((k + 1 : ℕ) : ℝ) * Cp * ((max 1 Cf) ^ cp + 1) * (2 : ℝ) ^ c₀
  have hC0_pos : 0 < C₀ := by positivity
  refine ⟨C₀, c₀, hC0_pos, hc0_pos, N₁, fun N hN => ?_⟩
  intro S v V L X_raw f g w hf_bdd hw_bdd hfg_spec_raw
  set X : ℕ := polyScale P * N
  set M : ℕ := X / 2
  have hfg_spec : ∀ j, g j = f j ∨
      ((∀ i, i ≠ j → (P j - P i).natDegree = PolyDeg P) ∧
        IsBoundedMult (f j) ∧ f j 1 = 1 ∧ calModel X (f j) (g j)) := by
    intro j
    rcases hfg_spec_raw j with hEq | ⟨hdegj, hBj, hf1j, hcal_raw⟩
    · exact Or.inl hEq
    · refine Or.inr ⟨hdegj, hBj, hf1j, ?_⟩
      have hXeq : X_raw = X := rfl
      rw [hXeq] at hcal_raw
      dsimp only [cal] at hcal_raw
      unfold calModel
      split_ifs at hcal_raw with hsm_raw
      · have hsm : calSmall X (f j) := hsm_raw
        simp only [hsm, ↓reduceIte]
        exact hcal_raw
      · have hsm : ¬ calSmall X (f j) := hsm_raw
        simp only [hsm, ↓reduceIte]
        rcases hcal_raw with ⟨q, χ, s, t, hq0, hqY, hsY, hmin, htlog, hmax, hg_eq⟩
        refine ⟨q, χ, s, t, hq0, hqY, hsY, ?_, htlog, ?_, ?_⟩
        · intro r ψ v hr0 hrY hvY
          have hle := hmin r ψ v hr0 hrY hvY
          have hcongr : ∀ (q' : ℕ) (χ' : DirichletCharacter ℂ q') (v' : ℝ)
              (inst : DecidablePred Nat.Prime),
              (∑ p ∈ @Finset.filter ℕ Nat.Prime inst (Finset.Icc 2 X),
                (1 - (f j p * star (χ' p) * Complex.exp (-Complex.I * v' * Real.log p)).re) / (p : ℝ)) =
              calDist X (f j) q' χ' v' := fun q' χ' v' inst => by
            unfold calDist
            exact Finset.sum_congr (by ext p; simp [Finset.mem_filter]) fun _ _ => rfl
          rw [hcongr q χ s _, hcongr r ψ v _] at hle
          exact hle
        · intro v hv
          have hAv : ∀ v' : ℝ, ∀ (inst : DecidablePred (fun n : ℕ => 0 < n ∧ ∀ p ∈ n.primeFactors, 4 * Real.log (X : ℝ) ^ (1 / 1000000 : ℝ) < (p : ℝ))),
              ‖∑' n : ℕ, @ite ℂ (0 < n ∧ ∀ p ∈ n.primeFactors, 4 * Real.log (X : ℝ) ^ (1 / 1000000 : ℝ) < (p : ℝ)) (inst n)
                ((∏ p ∈ n.primeFactors, (f j p * star (χ p)) ^ (n.factorization p)) *
                  Complex.exp ((-1 - 1 / (Real.log (X : ℝ) : ℂ) - Complex.I * v') * Real.log (n : ℝ))) 0‖ =
              calA X (f j) q χ v' := fun v' inst => by
            unfold calA calRough calY
            congr 1; congr 1; ext n; split_ifs <;> rfl
          have hm := hmax v hv
          rw [hAv v _, hAv t _] at hm
          exact hm
        · intro d a hd ha hda hds
          have hS_eq : ∀ (inst : DecidablePred (fun n : ℕ => ∀ p ∈ n.primeFactors, 4 * Real.log (X : ℝ) ^ (1 / 1000000 : ℝ) < (p : ℝ))),
              @Finset.filter ℕ (fun n : ℕ => ∀ p ∈ n.primeFactors, 4 * Real.log (X : ℝ) ^ (1 / 1000000 : ℝ) < (p : ℝ))
                inst (Finset.Icc 1 X) = calS X := fun inst => by
            ext x; simp [calS, calRough, calY, Finset.mem_filter]
          have hge := hg_eq d a hd (by rw [hS_eq]; exact ha) hda hds
          rw [hS_eq] at hge
          exact hge
  have hNp : Np ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hXf : Xf ≤ X := by
    have h1 : Xf ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    calc Xf ≤ N := h1
      _ = 1 * N := (one_mul N).symm
      _ ≤ polyScale P * N := Nat.mul_le_mul_right N (by omega)
  have hN100 : 100 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN_sc : polyScale P ≤ N := by
    have h1 : polyScale P + ⌈Real.exp ((max 1 Cf) ^ (1 / cf))⌉₊ + 1 ≤ N :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    omega
  have hM_ge_N : N ≤ M := by
    have h2M := two_mul_half_polyScale_mul P N
    change 2 * M = X at h2M
    have h16N : 16 * N ≤ X := Nat.mul_le_mul_right N hsc16
    omega
  have hM_le_X : M ≤ X := Nat.div_le_self X 2
  have hX_ge1 : 1 ≤ X := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    have h1 : Real.exp 1 < (N : ℝ) := by
      have : Real.exp 1 < 100 := Real.exp_one_lt_d9.trans (by norm_num)
      have hN100R : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN100
      linarith
    exact (Real.lt_log_iff_exp_lt hN_pos).mpr h1
  have hlogM_ge_logN : Real.log (N : ℝ) ≤ Real.log (M : ℝ) :=
    Real.log_le_log hN_pos (by exact_mod_cast hM_ge_N)
  have hlogM_gt1 : 1 < Real.log (M : ℝ) := lt_of_lt_of_le hlogN_gt1 hlogM_ge_logN
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith
  have hM_le_Nsq : (M : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h1 : M ≤ polyScale P * N := hM_le_X
    have h2 : polyScale P * N ≤ N * N := Nat.mul_le_mul_right N hN_sc
    have h3 : M ≤ N * N := h1.trans h2
    have h4 : (M : ℝ) ≤ ((N * N : ℕ) : ℝ) := by exact_mod_cast h3
    simpa [sq] using h4
  have hlogM_le_2logN : Real.log (M : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    calc Real.log (M : ℝ) ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log hM_pos hM_le_Nsq
      _ = 2 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num
  -- 1-boundedness of every g i on 1..M
  have hg_bdd : ∀ i n, 0 < n → n ≤ M → ‖g i n‖ ≤ 1 := by
    intro i n hn1 hnM
    rcases hfg_spec i with hEq | ⟨_, hBf, _, hcal⟩
    · rw [hEq]; exact hf_bdd i n hn1
    · exact calModel_norm_le_one hX_ge1 hBf hcal n hn1 (hnM.trans hM_le_X)
  -- Telescope ∏ f - ∏ g into ∑ j
  have htel : ∑ z ∈ polyValid P N,
      w z.2 * ((∏ i, f i (polyVal P z i).toNat) - (∏ i, g i (polyVal P z i).toNat)) =
      ∑ j : Fin (k + 1), ∑ z ∈ polyValid P N,
        w z.2 *
          ((∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => i < j), g i (polyVal P z i).toNat) *
           (f j (polyVal P z j).toNat - g j (polyVal P z j).toNat) *
           (∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => j < i), f i (polyVal P z i).toNat)) := by
    calc ∑ z ∈ polyValid P N,
          w z.2 * ((∏ i, f i (polyVal P z i).toNat) - (∏ i, g i (polyVal P z i).toNat))
        = ∑ z ∈ polyValid P N, ∑ j : Fin (k + 1),
            w z.2 *
              ((∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => i < j), g i (polyVal P z i).toNat) *
               (f j (polyVal P z j).toNat - g j (polyVal P z j).toNat) *
               (∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => j < i), f i (polyVal P z i).toNat)) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [fin_prod_sub_prod_eq, Finset.mul_sum]
      _ = _ := Finset.sum_comm
  -- Bound each j-slice individually using PeluseGlobalU2Hyp on (1/2) • (f j - g j)
  have hslice : ∀ j : Fin (k + 1),
      ‖∑ z ∈ polyValid P N,
        w z.2 *
          ((∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => i < j), g i (polyVal P z i).toNat) *
           (f j (polyVal P z j).toNat - g j (polyVal P z j).toNat) *
           (∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => j < i), f i (polyVal P z i).toNat))‖ ≤
        2 * ((polyBox P N).card : ℝ) * Cp * ((max 1 Cf) ^ cp + 1) * (Real.log (M : ℝ)) ^ (-c₀) := by
    intro j
    rcases hfg_spec j with hEq | ⟨hdegj, hBj, hf1j, hcalj⟩
    · have hzero : ∀ z ∈ polyValid P N,
          w z.2 *
            ((∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => i < j), g i (polyVal P z i).toNat) *
             (f j (polyVal P z j).toNat - g j (polyVal P z j).toNat) *
             (∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => j < i), f i (polyVal P z i).toNat)) = 0 := by
        intro z _; rw [hEq, sub_self, mul_zero, zero_mul, mul_zero]
      rw [Finset.sum_eq_zero hzero, norm_zero]
      positivity
    · let h : Fin (k + 1) → ℕ → ℂ := fun i n =>
        if i < j then g i n else if i = j then ((1 / 2 : ℝ) : ℂ) * (f j n - g j n) else f i n
      have hh_bdd : ∀ i n, 0 < n → n ≤ M → ‖h i n‖ ≤ 1 := by
        intro i n hn1 hnM
        dsimp only [h]
        split_ifs with hlt heq
        · exact hg_bdd i n hn1 hnM
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
          have hsub : ‖f j n - g j n‖ ≤ 2 :=
            (norm_sub_le _ _).trans (by linarith [hf_bdd j n hn1, hg_bdd j n hn1 hnM])
          linarith
        · exact hf_bdd i n hn1
      have hprod_eq : ∀ z ∈ polyValid P N,
          w z.2 *
            ((∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => i < j), g i (polyVal P z i).toNat) *
             (f j (polyVal P z j).toNat - g j (polyVal P z j).toNat) *
             (∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => j < i), f i (polyVal P z i).toNat)) =
          (2 : ℂ) * (w z.2 * ∏ i : Fin (k + 1), h i (polyVal P z i).toNat) := by
        intro z _
        let a : Fin (k + 1) → ℂ := fun i => h i (polyVal P z i).toNat
        have hpart : (Finset.univ : Finset (Fin (k + 1))) =
            insert j ((Finset.univ.filter (fun i : Fin (k + 1) => i < j)) ∪
              (Finset.univ.filter (fun i : Fin (k + 1) => j < i))) := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
            true_and, true_iff]
          rcases lt_trichotomy i j with hlt | heq | hgt
          · exact Or.inr (Or.inl hlt)
          · exact Or.inl heq
          · exact Or.inr (Or.inr hgt)
        have hj_not : j ∉ (Finset.univ.filter (fun i : Fin (k + 1) => i < j)) ∪
            (Finset.univ.filter (fun i : Fin (k + 1) => j < i)) := by
          simp
        have hdisj : Disjoint (Finset.univ.filter (fun i : Fin (k + 1) => i < j))
            (Finset.univ.filter (fun i : Fin (k + 1) => j < i)) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          exact lt_asymm (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2).2
        have hprod : ∏ i : Fin (k + 1), a i =
            a j * (∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => i < j), a i) *
              (∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => j < i), a i) := by
          conv_lhs => rw [hpart]
          rw [Finset.prod_insert hj_not, Finset.prod_union hdisj, mul_assoc]
        have hlt_eq : ∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => i < j), a i =
            ∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => i < j), g i (polyVal P z i).toNat := by
          refine Finset.prod_congr rfl fun i hi => ?_
          dsimp only [a, h]; simp only [(Finset.mem_filter.mp hi).2, ↓reduceIte]
        have hgt_eq : ∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => j < i), a i =
            ∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => j < i), f i (polyVal P z i).toNat := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hji := (Finset.mem_filter.mp hi).2
          dsimp only [a, h]
          simp only [not_lt.mpr hji.le, hji.ne', ↓reduceIte]
        have hj_eq : a j = ((1 / 2 : ℝ) : ℂ) * (f j (polyVal P z j).toNat - g j (polyVal P z j).toNat) := by
          dsimp only [a, h]; simp only [lt_irrefl j, ↓reduceIte]
        change w z.2 * _ = (2 : ℂ) * (w z.2 * ∏ i : Fin (k + 1), a i)
        rw [hprod, hlt_eq, hgt_eq, hj_eq]
        push_cast; ring
      rw [Finset.sum_congr rfl hprod_eq, ← Finset.mul_sum, norm_mul,
        show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
      -- Set δ = (max 1 Cf) * (log M)^(-cf) ≤ 1
      let δ : ℝ := (max 1 Cf) * (Real.log (M : ℝ)) ^ (-cf)
      have hδ_pos : 0 < δ := by positivity
      have hδ_le1 : δ ≤ 1 := by
        have hexp_le : Real.exp ((max 1 Cf) ^ (1 / cf)) ≤ (M : ℝ) := by
          have h1 : ⌈Real.exp ((max 1 Cf) ^ (1 / cf))⌉₊ ≤ N := by
            have h2 : polyScale P + ⌈Real.exp ((max 1 Cf) ^ (1 / cf))⌉₊ + 1 ≤ N :=
              le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
            omega
          exact (Nat.le_ceil _).trans (by exact_mod_cast (h1.trans hM_ge_N))
        have hlog_ge : (max 1 Cf) ^ (1 / cf) ≤ Real.log (M : ℝ) :=
          (Real.le_log_iff_exp_le hM_pos).mpr hexp_le
        have hpow_ge : max 1 Cf ≤ (Real.log (M : ℝ)) ^ cf := by
          have h1 := Real.rpow_le_rpow (by positivity) hlog_ge hcf_pos.le
          rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hcf_pos.ne', Real.rpow_one] at h1
        dsimp only [δ]
        rw [Real.rpow_neg hlogM_pos.le, ← div_eq_mul_inv, div_le_one (by positivity)]
        exact hpow_ge
      have hfou_j : ∀ α : ℝ, ‖∑ n ∈ Finset.Icc 1 M, h j n * eC (α * (n : ℝ))‖ ≤ δ * (M : ℝ) := by
        intro α
        have heq_sum : ∑ n ∈ Finset.Icc 1 M, h j n * eC (α * (n : ℝ)) =
            ((1 / 2 : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 1 M, (f j n - g j n) * eC (α * (n : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          dsimp only [h]; simp only [lt_irrefl j, ↓reduceIte]; ring
        rw [heq_sum, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
        have hfb := hFou X hXf (f j) (g j) hBj hf1j hcalj α
        change ‖∑ n ∈ Finset.Icc 1 M, (f j n - g j n) * eC (α * (n : ℝ))‖ ≤
          (M : ℝ) * Cf * (Real.log (M : ℝ)) ^ (-cf) at hfb
        calc (1 / 2 : ℝ) * ‖∑ n ∈ Finset.Icc 1 M, (f j n - g j n) * eC (α * (n : ℝ))‖
            ≤ 1 * ((M : ℝ) * Cf * (Real.log (M : ℝ)) ^ (-cf)) :=
              mul_le_mul (by norm_num) hfb (norm_nonneg _) (by norm_num)
          _ ≤ (M : ℝ) * max 1 Cf * (Real.log (M : ℝ)) ^ (-cf) := by
              rw [one_mul]; gcongr; exact le_max_right 1 Cf
          _ = δ * (M : ℝ) := by dsimp only [δ]; ring
      have hpel_j := hPel N hNp j h w δ hdegj hδ_pos hδ_le1 hh_bdd hw_bdd hfou_j
      have hδ_pow : δ ^ cp ≤ (max 1 Cf) ^ cp * (Real.log (M : ℝ)) ^ (-c₀) := by
        dsimp only [δ]
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hlogM_pos.le]
        have hexp_le : -cf * cp ≤ -c₀ := by
          have : c₀ ≤ cf * cp := min_le_left _ _
          linarith
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hlogM_gt1.le hexp_le) (by positivity)
      have hlog_pow : (Real.log (M : ℝ)) ^ (-cp) ≤ (Real.log (M : ℝ)) ^ (-c₀) :=
        Real.rpow_le_rpow_of_exponent_le hlogM_gt1.le (by linarith [min_le_right (cf * cp) cp])
      calc 2 * ‖∑ z ∈ polyValid P N, w z.2 * ∏ i, h i (polyVal P z i).toNat‖
          ≤ 2 * (((polyBox P N).card : ℝ) * Cp * (δ ^ cp + (Real.log (M : ℝ)) ^ (-cp))) :=
            mul_le_mul_of_nonneg_left hpel_j (by norm_num)
        _ ≤ 2 * (((polyBox P N).card : ℝ) * Cp *
              ((max 1 Cf) ^ cp * (Real.log (M : ℝ)) ^ (-c₀) + (Real.log (M : ℝ)) ^ (-c₀))) := by
            gcongr
        _ = 2 * ((polyBox P N).card : ℝ) * Cp * ((max 1 Cf) ^ cp + 1) * (Real.log (M : ℝ)) ^ (-c₀) := by
            ring
  -- Sum over j : Fin (k + 1) and convert (log M)^(-c₀) ≤ (2 * log N)^(-c₀) ≤ 2^c₀ * exp(-c₀ * log log N)
  have hlog_conv : (Real.log (M : ℝ)) ^ (-c₀) ≤ (2 : ℝ) ^ c₀ * Real.exp (-c₀ * Real.log (Real.log (N : ℝ))) := by
    have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
    have hexp_eq : Real.exp (-c₀ * Real.log (Real.log (N : ℝ))) = (Real.log (N : ℝ)) ^ (-c₀) := by
      rw [Real.rpow_def_of_pos hlogN_pos, mul_comm]
    rw [hexp_eq]
    have h1 : (Real.log (M : ℝ)) ^ (-c₀) ≤ (Real.log (N : ℝ)) ^ (-c₀) := by
      rw [Real.rpow_neg hlogM_pos.le, Real.rpow_neg hlogN_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hlogN_pos _)
        (Real.rpow_le_rpow hlogN_pos.le hlogM_ge_logN hc0_pos.le)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ c₀ := Real.one_le_rpow (by norm_num) hc0_pos.le
    calc (Real.log (M : ℝ)) ^ (-c₀) ≤ 1 * (Real.log (N : ℝ)) ^ (-c₀) := by rw [one_mul]; exact h1
      _ ≤ (2 : ℝ) ^ c₀ * (Real.log (N : ℝ)) ^ (-c₀) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
  have hFinal :
      ‖∑ z ∈ polyValid P N,
        w z.2 * ((∏ i, f i (polyVal P z i).toNat) - (∏ i, g i (polyVal P z i).toNat))‖ ≤
        ((polyBox P N).card : ℝ) * C₀ * Real.exp (-c₀ * Real.log (Real.log (N : ℝ))) := by
    rw [htel]
    calc ‖∑ j : Fin (k + 1), _‖
        ≤ ∑ j : Fin (k + 1), ‖∑ z ∈ polyValid P N, _‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin (k + 1),
            (2 * ((polyBox P N).card : ℝ) * Cp * ((max 1 Cf) ^ cp + 1) * (Real.log (M : ℝ)) ^ (-c₀)) :=
          Finset.sum_le_sum fun j _ => hslice j
      _ = ((k + 1 : ℕ) : ℝ) *
            (2 * ((polyBox P N).card : ℝ) * Cp * ((max 1 Cf) ^ cp + 1) * (Real.log (M : ℝ)) ^ (-c₀)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k + 1 : ℕ) : ℝ) *
            (2 * ((polyBox P N).card : ℝ) * Cp * ((max 1 Cf) ^ cp + 1) *
              ((2 : ℝ) ^ c₀ * Real.exp (-c₀ * Real.log (Real.log (N : ℝ))))) := by
          gcongr
      _ = ((polyBox P N).card : ℝ) * C₀ * Real.exp (-c₀ * Real.log (Real.log (N : ℝ))) := by
          dsimp only [C₀]; ring
  have h1div1 : (1 : ℝ) / (1 : ℝ) = 1 := by norm_num
  rw [h1div1, Real.rpow_one]
  convert hFinal using 2
  · exact Finset.sum_congr
      (by ext z; simp [V, S, v, D, polyValid, polyBox, polyVal, PolyDeg, Finset.mem_filter])
      fun _ _ => rfl
  · rfl

end

end Conjectures.Goldbach.Ogp07.L4
