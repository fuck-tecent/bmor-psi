import Conjectures.Goldbach.Anon13Zeros.ActiveIndex
import Conjectures.Goldbach.Anon13Zeros.Simulation
import Conjectures.Goldbach.Anon13Zeros.UniformRadical
import Conjectures.Erdos.SkolemCommonIndex

namespace Anon13Zeros

open Conjectures.Erdos

def PeriodEstimate : Prop :=
  ∃ C : ℕ → ℕ, Computable C ∧
    ∀ (k : ℕ), 1 ≤ k →
    let L := (Finset.Icc 1 (2 * (Nat.factorial k)^2)).lcm id
    ∀ (c : Fin k → ℤ) (u : ℕ → ℤ),
    (∀ n : ℕ, u (n+k) = ∑ i : Fin k, c i * u (n+i.val)) →
    ∀ M : ℕ, 2 ≤ M → (∀ i, (c i).natAbs ≤ M) → (∀ i < k, (u i).natAbs ≤ M) →
    ∀ j : ℕ, (M+1)^(C k) < j → (u j = 0 ↔ u (j+L) = 0)

theorem periodOfActive (active : ActiveEstimate) : PeriodEstimate := by
  classical
  obtain ⟨rate,hrate,hactive⟩ := active
  obtain ⟨common,hcommon,hboth⟩ := SkolemCommonIndex
  let exponent := fun order => order + rate order + 1 + common order
  refine ⟨exponent, ?_, ?_⟩
  · unfold exponent
    repeat' first | exact Computable.id | exact Computable.const _ | exact hrate | exact hcommon
                  | apply Primrec.nat_add.to_comp.comp
  intro order ho step coeffs seq hrec height hh hc hu idx hidx
  have hstep : 0 < step := period_pos order
  have hlarge : order ≤ (height+1)^(exponent order) :=
    (TailBound.leBase height order hh).trans
      (Nat.pow_le_pow_right (by omega) (by unfold exponent; omega))
  have hcommon' : (height+1)^(common order) ≤ (height+1)^(exponent order) :=
    Nat.pow_le_pow_right (by omega) (by unfold exponent; omega)
  have hactive' : (rate order : ℝ) * (1 + Real.log (height : ℝ)) ≤
      (((height+1)^(exponent order) : ℕ) : ℝ) := by
    have hnat : rate order * (height+1) ≤ (height+1)^(exponent order) := by
      refine (Nat.mul_le_mul_right _ (TailBound.leBase height (rate order) hh)).trans ?_
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by omega) (by unfold exponent; omega)
    refine le_trans ?_ (Nat.cast_le.mpr hnat)
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_self (Nat.cast_nonneg (α := ℝ) height)])
      (Nat.cast_nonneg _)
  let offset := (idx-order) % step
  let count := (idx-order) / step
  have hoff : offset < step := Nat.mod_lt _ hstep
  have hdecomp : order + offset + step*count = idx := by
    unfold offset count
    rw [Nat.add_assoc, Nat.mod_add_div, Nat.add_sub_of_le (by omega)]
  have hsucc : order + offset + step*(count+1) = idx + step := by
    rw [Nat.mul_succ, ← Nat.add_assoc, hdecomp]
  obtain ⟨arity,hle,roots,polys,hexp⟩ := SkolemMergedTail order ho coeffs seq hrec offset hoff
  by_cases hempty : arity = 0
  · subst arity
    have hem (num : ℕ) : seq (order + offset + step*num) = 0 := by
      have he := hexp.2.2.2 num
      simpa using he
    exact iff_of_true (hdecomp ▸ hem count) (hsucc ▸ hem (count+1))
  have ha : 1 ≤ arity := by omega
  have bound (num : ℕ) (hz : seq (order + offset + step*num) = 0) :
      order + offset + step*num ≤ (height+1)^(exponent order) := by
    by_cases hact : ∃ pos, (polys pos).eval (num : ℂ) ≠ 0
    · exact Nat.cast_le (α := ℝ) |>.mp ((hactive order ho coeffs seq hrec height hh hc hu
        offset hoff arity ha hle roots polys hexp num hz hact).trans hactive')
    push Not at hact
    exact (hboth order ho coeffs seq hrec height hh hc hu offset hoff arity ha hle roots
      polys hexp num hact).trans hcommon'
  apply iff_of_false
  · intro hz
    have := bound count (by rw [hdecomp]; exact hz)
    omega
  · intro hz
    have := bound (count+1) (by rw [hsucc]; exact hz)
    omega

theorem effectivePeriod : PeriodEstimate :=
  periodOfActive (activeIndex (orbitIndex uniformRadical))

end Anon13Zeros
