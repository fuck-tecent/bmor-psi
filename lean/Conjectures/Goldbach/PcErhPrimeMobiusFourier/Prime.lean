import Conjectures.Goldbach.PcErhPrimeMobiusFourier.Character
import Conjectures.Goldbach.SingleNGeneral2sEnergyGrh.GallagherCore

noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.MinorArcs
open scoped Classical
namespace PCFourier

def coeff (q : ℕ) : ℂ := ((moebius q : ℤ) : ℂ) / (q.totient : ℂ)
def pw (n : ℕ) : ℂ := ((if n.Prime then Real.log n else 0 : ℝ) : ℂ)
def geom (A B : ℕ) (β : ℝ) : ℂ := ∑ n ∈ Ioc A B, ee (β * n)
def vm (n : ℕ) := (vonMangoldt n : ℂ)
def good (q n : ℕ) := if n.Coprime q then vm n else 0

theorem char_point {q : ℕ} [NeZero q] {a : ℤ} (ha : a.natAbs.Coprime q)
    (β : ℝ) {n : ℕ} (hn : 0 < n) :
    ee (((a : ℝ) / q + β) * n) * good q n - coeff q * ee (β * n) =
      (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
        tauA a χ * (ee (β * n) * err χ n) := by
  have h1 : ee (((a : ℝ) / q + β) * n) * good q n =
      (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
        tauA a χ * (ee (β * n) * (χ (n : ZMod q) * vm n)) := by
    by_cases hc : n.Coprime q
    · rw [good, ite_eq_left hc, show ((a : ℝ) / q + β) * n = (a : ℝ) * n / q + β*n by ring,
        ee_add, ee_div_eq_char_sum a hc, mul_sum, sum_mul, sum_mul, mul_sum]
      exact sum_congr rfl (fun χ _ => by ring)
    · rw [good, ite_eq_right hc, mul_zero, sum_eq_zero, mul_zero]
      intro χ _
      rw [MulChar.map_nonunit χ (fun h => hc ((ZMod.isUnit_iff_coprime n q).mp h))]
      ring
  rw [h1]
  simp only [err, ite_eq_right hn.ne', mul_sub, sum_sub_distrib, vm, coeff,
    mul_ite, mul_zero, mul_one, sum_ite_eq', mem_univ, ite_true, tauA_one ha]
  ring

theorem char_decomp {q : ℕ} [NeZero q] {a : ℤ} (ha : a.natAbs.Coprime q)
    (β : ℝ) (A B : ℕ) :
    block (good q) ((a : ℝ) / q + β) A B - coeff q * geom A B β =
      (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q, tauA a χ * block (err χ) β A B := by
  unfold block geom
  rw [mul_sum, ← sum_sub_distrib]
  have hpt := fun (n : ℕ) (hn : n ∈ Ioc A B) =>
    char_point ha β (Nat.zero_lt_of_lt (mem_Ioc.mp hn).1)
  rw [sum_congr rfl hpt, ← mul_sum, sum_comm]
  simp only [mul_sum]

theorem char_average {q : ℕ} [NeZero q] (a : ℤ) (F : DirichletCharacter ℂ q → ℂ)
    {T : ℝ} (hT : 0 ≤ T) (h : ∀ χ, Real.sqrt q * ‖F χ‖ ≤ T) :
    ‖(1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q, tauA a χ * F χ‖ ≤ T := by
  have hq : 0 < q := NeZero.pos q
  have hp : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hsq : ∑ χ, ‖F χ‖ ^ 2 ≤ T ^ 2 := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hq)
    rw [mul_sum]
    calc
      _ ≤ ∑ _χ : DirichletCharacter ℂ q, T ^ 2 := by
        apply sum_le_sum
        intro χ _
        have hs := pow_le_pow_left₀ (by positivity) (h χ) 2
        rwa [mul_pow, Real.sq_sqrt (by positivity)] at hs
      _ ≤ _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le q) (sq_nonneg _)
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, one_div, inv_mul_le_iff₀ hp]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_mul_sq_le_sq_mul_sq _ (fun χ => ‖tauA a χ‖) (fun χ => ‖F χ‖)).trans ?_
  rw [sum_norm_sq_tauA, mul_pow]
  exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)

theorem prime_power_cost :
    ∃ D : ℝ, 0 < D ∧ ∀ (X A B : ℕ) (θ : ℝ), B ≤ X →
      ‖block pw θ A B - block vm θ A B‖ ≤ D * Real.sqrt X := by
  obtain ⟨D,hD,h⟩ := SingleN2sMain.exists_prime_power_sum_le
  refine ⟨D,hD,?_⟩
  intro X A B θ hb
  unfold block
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (h X))
  have hpt : ∀ n : ℕ, ‖ee (θ * n) * pw n - ee (θ * n) * vm n‖ =
      if ¬ n.Prime then vonMangoldt n else 0 := by
    intro n
    by_cases hn : n.Prime
    · simp [pw,vm,hn,vonMangoldt_apply_prime hn]
    · simp [pw,vm,hn,norm_ee,abs_of_nonneg (vonMangoldt_nonneg (n := n))]
  simp_rw [hpt]
  rw [← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    rw [mem_filter,mem_Ioc] at hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hn.2⟩
  · exact fun _ _ _ => vonMangoldt_nonneg

theorem nc_cost {q X A B : ℕ} (hq : 1 ≤ q) (hqX : q ≤ X)
    (hX : 10 ≤ X) (hb : B ≤ X) (θ : ℝ) :
    ‖block vm θ A B - block (good q) θ A B‖ ≤ 6 * logs X ^ 3 := by
  have hsub : Ioc A B ⊆ Icc 1 X := by
    intro n hn
    rw [mem_Ioc] at hn
    rw [mem_Icc]
    omega
  have hsplit : block vm θ A B - block (good q) θ A B =
      ∑ n ∈ (Ioc A B).filter (fun n => ¬ n.Coprime q), ee (θ * n) * vm n := by
    rw [block,block,← sum_sub_distrib,sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : n.Coprime q
    · rw [good, ite_eq_left h, ite_eq_right (not_not.mpr h), sub_self]
    · rw [good, ite_eq_right h, ite_eq_left h, mul_zero, sub_zero]
  rw [hsplit]
  refine (norm_sum_vonMangoldt_noncoprime_le hq (by omega : 2 ≤ X) (Ioc A B) hsub
    (fun n => ee (θ * n)) (fun n => (norm_ee _).le)).trans ?_
  have h1 : (10:ℝ) ≤ X := by exact_mod_cast hX
  have h2 : (q:ℝ) ≤ X := by exact_mod_cast hqX
  have h3 : 0 ≤ Real.log ((X:ℝ)+2) := Real.log_nonneg (by linarith)
  have h4 : 0 ≤ Real.log ((q:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) q])
  have hR : 0 ≤ logs X := zero_le_one.trans (one_le_logs hX)
  have h5 : Real.log ((q:ℝ)+2) ≤ logs X := small_log hX (by positivity) (by nlinarith)
  have h6 : Real.log ((X:ℝ)+2) ≤ logs X := small_log hX (by positivity) (by nlinarith)
  calc
    _ ≤ 6 * logs X * logs X ^ 2 := by gcongr
    _ = _ := by ring

theorem prime_approx (grh : SingleN2sSelberg.GRHProp) :
    ∃ E : ℝ, 0 < E ∧ ∀ (X J q : ℕ) (a : ℤ) (β : ℝ) (A B : ℕ), 10 ≤ X →
      X ≤ 4 * J^2 → J ≤ X → 1 ≤ q → q ≤ J → a.natAbs.Coprime q →
      |β| ≤ 1 / ((q : ℝ) * J) → 1000 * J ≤ A → B ≤ X →
      ‖block pw ((a:ℝ) / q + β) A B - coeff q * geom A B β‖ ≤
        E * Real.sqrt J * Real.sqrt X * logs X ^ 3 := by
  obtain ⟨D,hD,hpp⟩ := prime_power_cost
  obtain ⟨E,hE,hc⟩ := char_interval grh
  refine ⟨D + 6 + E, by positivity, ?_⟩
  intro X J q a β A B hX hXJ hJX hq hqJ ha hβ hA hB
  have : NeZero q := ⟨by omega⟩
  have hR := one_le_logs hX
  have hR0 : 0 ≤ logs X := zero_le_one.trans hR
  have hJ : 1 ≤ Real.sqrt J := by
    exact Real.one_le_sqrt.mpr (by exact_mod_cast (hq.trans hqJ))
  have hx : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ X by omega))
  let θ := (a:ℝ) / q + β
  have hgood : ‖block (good q) θ A B - coeff q * geom A B β‖ ≤
      E * Real.sqrt J * Real.sqrt X * logs X ^ 3 := by
    unfold θ
    rw [char_decomp ha]
    refine char_average a _ (by positivity) ?_
    intro χ
    refine (hc X J q χ β A B hX hXJ hqJ hβ hA hB).trans ?_
    gcongr
  have hpp' : D * Real.sqrt X ≤ D * Real.sqrt J * Real.sqrt X * logs X ^ 3 := by
    calc
      _ = D * 1 * Real.sqrt X * (1:ℝ)^3 := by ring
      _ ≤ _ := by gcongr
  have hnc' : 6 * logs X ^ 3 ≤ 6 * Real.sqrt J * Real.sqrt X * logs X ^ 3 := by
    calc
      _ = 6 * 1 * 1 * logs X ^ 3 := by ring
      _ ≤ _ := by gcongr
  have h1 := norm_sub_le_norm_sub_add_norm_sub (block pw θ A B) (block vm θ A B)
    (coeff q * geom A B β)
  have h2 := norm_sub_le_norm_sub_add_norm_sub (block vm θ A B) (block (good q) θ A B)
    (coeff q * geom A B β)
  have h3 := nc_cost hq (hqJ.trans hJX) hX hB θ (A := A)
  change ‖block pw θ A B - _‖ ≤ _
  linarith only [h1,h2,h3,hgood,hpp X A B θ hB,hpp',hnc']

end PCFourier
