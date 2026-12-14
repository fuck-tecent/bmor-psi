import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.BufferHighDefs
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APPeriodRam

/-!
The centered model correlations on a fixed class. We use the Ramanujan expansion
and orthogonality of BlueLinnikSubpowerTripleVariance.ShiftAverage through
Five.AP.class_pair.
-/
noncomputable section
namespace Five.Line.Model
open Finset GBLin.ShiftDisp GBLin.ShiftSel ArithmeticFunction
open LinnikK3Outside.SteppedVariance (model)

def core (E : ℕ) (z : ℤ) : ℝ := model E z.natAbs - 1

def kernel (M E r : ℕ) (h : ℤ) (u : ℕ) : ℝ :=
  core E ((r+M*u : ℕ):ℤ) * core E (((r+M*u : ℕ):ℤ)+h)

def major (E : ℕ) (h : ℤ) : ℝ :=
  ∑ q ∈ E.divisors.erase 1, ((3:ℝ)^q.primeFactors.card / q.totient)^2 *
    |(ramSum q h.natAbs:ℝ)|

theorem major_nonneg (E : ℕ) (h : ℤ) : 0 ≤ major E h :=
  sum_nonneg fun _ _ => by positivity

theorem core_abs (E : ℕ) (z : ℤ) : |core E z| ≤ (E:ℝ) + 1 := by
  by_cases hE : E = 0
  · simp [core, hE, model]
  have h : (1:ℝ) ≤ E.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hE)
  have hp : (E:ℝ) / E.totient ≤ E :=
    div_le_self (by positivity) h
  have h0 : 0 ≤ (E:ℝ) / E.totient := by positivity
  rw [core, model, abs_le]
  split <;> constructor <;> linarith

theorem core_mul (E : ℕ) (x y : ℤ) : |core E x * core E y| ≤ ((E:ℝ)+1)^2 := by
  rw [abs_mul, sq]
  exact mul_le_mul (core_abs E x) (core_abs E y) (abs_nonneg _) (by positivity)

private theorem core_period {E d : ℕ} (hd : E ∣ d) (z : ℤ) :
    core E (z+d) = core E z := by
  have he (p : ℕ) (hp : p ∣ E) : p ∣ (z+d).natAbs ↔ p ∣ z.natAbs := by
    rw [← Int.natCast_dvd, ← Int.natCast_dvd, dvd_add_left (Int.natCast_dvd_natCast.mpr
      (hp.trans hd))]
  have hc : (z+d).natAbs.Coprime E ↔ z.natAbs.Coprime E := by
    apply not_iff_not.mp
    rw [Nat.Prime.not_coprime_iff_dvd, Nat.Prime.not_coprime_iff_dvd]
    exact ⟨fun ⟨p,hp,hpd,hpe⟩ => ⟨p,hp,(he p hpe).mp hpd,hpe⟩,
      fun ⟨p,hp,hpd,hpe⟩ => ⟨p,hp,(he p hpe).mpr hpd,hpe⟩⟩
  simp only [core, model, hc]

private theorem kernel_period (M E r : ℕ) (h : ℤ) (u : ℕ) :
    kernel M E r h (u+E) = kernel M E r h u := by
  have hd := dvd_mul_left E M
  simp only [kernel, mul_add, ← add_assoc, Nat.cast_add]
  rw [add_right_comm _ ((M*E:ℕ):ℤ) h, core_period hd, core_period hd]

private theorem core_eq_ram {E : ℕ} (hs : Squarefree E) (z : ℤ) :
    core E z = ∑ q ∈ E.divisors.erase 1, (moebius q:ℝ) / (q.totient:ℝ) *
      (ramSum q z.natAbs:ℝ) := by
  rw [core, model_eq_ram hs, ← sum_erase_add _ _
    (show 1 ∈ E.divisors from Nat.mem_divisors.mpr ⟨one_dvd _, hs.ne_zero⟩)]
  simp [ramSum]

private theorem sum_progression {M r : ℕ} (hr : r < M) (E : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (M*E), if (j:ZMod M) = r then f j else 0) =
      ∑ u ∈ range E, f (r+M*u) := by
  have hM : 0 < M := by omega
  rw [← sum_filter]
  symm
  refine sum_bij (fun u _ => r+M*u) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u hu
    have h := Nat.mul_le_mul_left M (show u+1 ≤ E from mem_range.mp hu)
    rw [Nat.mul_succ] at h
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by simp [ZMod.natCast_self]⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel he)
  · intro j hj
    obtain ⟨hje,hjr⟩ := mem_filter.mp hj
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hjr
    rw [Nat.mod_eq_of_lt hr] at hmod
    refine ⟨j / M, mem_range.mpr ((Nat.div_lt_iff_lt_mul hM).mpr ?_), ?_⟩
    · rw [mul_comm]
      exact mem_range.mp hje
    · rw [← hmod, Nat.mod_add_div]

private theorem period_bound {M E r : ℕ} (hc : E.Coprime M) (hs : Squarefree E)
    (hr : r < M) (h : ℤ) :
    ∑ u ∈ range E, kernel M E r h u ≤ E * major E h := by
  have hE := Nat.pos_of_ne_zero hs.ne_zero
  have hM : 0 < M := by omega
  have hS (q : ℕ) (hq : q ∈ E.divisors.erase 1) : q ∣ M*E ∧ q.Coprime M := by
    have hqE := Nat.dvd_of_mem_divisors (mem_erase.mp hq).2
    exact ⟨hqE.mul_left M, hc.of_dvd_left hqE⟩
  have H := AP.class_pair (s:=r) (Nat.mul_pos hM hE) hM (dvd_mul_right M E)
    0 h (E.divisors.erase 1) (fun q => (moebius q:ℝ) / (q.totient:ℝ)) hS
  simp_rw [← core_eq_ram hs, add_zero, zero_sub, Int.natAbs_neg] at H
  rw [sum_progression hr, Nat.cast_mul, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity :
    (M:ℝ) ≠ 0)] at H
  rw [mul_comm, ← div_le_iff₀ (by positivity : (0:ℝ) < E)]
  unfold kernel
  rw [H, major]
  refine sum_le_sum fun q hq => ?_
  apply le_trans (le_abs_self _)
  rw [abs_mul, abs_pow, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ q.totient)]
  have h₁ : |(moebius q:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n:=q)
  have h₂ : 1 ≤ (3:ℝ)^q.primeFactors.card := one_le_pow₀ (by norm_num)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (h₁.trans h₂)
      (by positivity)) 2) (abs_nonneg _)

theorem short_bound {M E r : ℕ} (hc : E.Coprime M) (hs : Squarefree E)
    (hr : r < M) (h : ℤ) (T : ℕ) :
    ∑ u ∈ range T, kernel M E r h u ≤ T * major E h + E * ((E:ℝ)+1)^2 := by
  have hE := Nat.pos_of_ne_zero hs.ne_zero
  induction T using Nat.strong_induction_on with
  | ind T ih =>
    by_cases ht : T < E
    · have hT : (T:ℝ) ≤ E := by exact_mod_cast ht.le
      have hp := major_nonneg E h
      calc
        _ ≤ ∑ _ ∈ range T, ((E:ℝ)+1)^2 := by
          exact sum_le_sum fun i _ => (le_abs_self _).trans (core_mul E _ _)
        _ = T * ((E:ℝ)+1)^2 := by simp
        _ ≤ _ := le_add_of_nonneg_of_le (by positivity)
          (mul_le_mul_of_nonneg_right hT (sq_nonneg _))
    · have he : E + (T-E) = T := by omega
      have h₁ := ih (T-E) (by omega)
      have h₂ := period_bound hc hs hr h
      have h₃ : (∑ u ∈ range T, kernel M E r h u) =
          (∑ u ∈ range E, kernel M E r h u) + ∑ u ∈ range (T-E), kernel M E r h u := by
        conv_lhs => rw [← he, sum_range_add]
        congr 1
        exact sum_congr rfl fun u _ => by rw [add_comm E u, kernel_period]
      have h₄ : (E:ℝ) + ((T-E:ℕ):ℝ) = T := by exact_mod_cast he
      rw [h₃, ← h₄]
      linarith only [h₁,h₂]

end Five.Line.Model
