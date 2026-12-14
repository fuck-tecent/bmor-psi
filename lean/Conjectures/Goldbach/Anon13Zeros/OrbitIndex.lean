import Conjectures.Goldbach.Anon13Zeros.Bounds
import Conjectures.Erdos.SkolemOrbitContact
import Conjectures.Erdos.SkolemExplicitHeightGap
import Conjectures.Erdos.SkolemActiveSubsum

namespace Anon13Zeros

open Conjectures.Erdos Height NumberField Finset

def gapFactor (degree : ℕ) := degree * (2 * 6^degree + 1)^(degree+1)

theorem ratio_le {field : Type} [Field field] [NumberField field] {arity : ℕ}
    (values : Fin arity → field) (left right : Fin arity) :
    logHeight₁ (values left / values right) ≤ logHeight values := by
  rw [logHeight₁_div_eq_logHeight]
  have heq : ![values left, values right] = values ∘ ![left, right] := by
    funext idx
    fin_cases idx <;> rfl
  rw [heq]
  exact logHeight_comp_le _ _

theorem extract_power {field : Type} [Field field] [NumberField field]
    {first second fac other : field} (hfac : fac ≠ 0) (hother : other ≠ 0) (idx : ℕ) :
    (idx : ℝ) * logHeight₁ (first / second) ≤
      logHeight₁ ((fac * first^idx) / (other * second^idx)) + logHeight₁ other + logHeight₁ fac := by
  rw [← logHeight₁_pow]
  have heq : (first / second)^idx =
      ((fac * first^idx) / (other * second^idx)) * other * fac⁻¹ := by
    rw [div_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    calc
      _ = first^idx * (second^idx)⁻¹ * (fac * fac⁻¹) * (other * other⁻¹) := by
        rw [mul_inv_cancel₀ hfac, mul_inv_cancel₀ hother, mul_one, mul_one]
      _ = _ := by ring
  rw [heq]
  apply (logHeight₁_mul_le ..).trans
  rw [logHeight₁_inv]
  exact add_le_add (logHeight₁_mul_le ..) le_rfl

theorem orbit_arithmetic {rank disc total rad cost height gap scale cap idx : ℝ}
    (hr : 0 < rank) (hd : 0 ≤ disc) (ht : 0 ≤ total) (hg : 0 ≤ gap)
    (hs : 0 ≤ scale) (hc : scale ≤ cap) (hi : 0 ≤ idx)
    (hgap : rank ≤ gap * cost) (hlow : idx * cost ≤ height + total + total)
    (hrad : rad ≤ 2 * total)
    (hhigh : height / rank ≤ scale * (disc / rank + rad / rank) + scale) :
    idx ≤ gap * (2 * cap + 2) * (1 + (disc + total) / rank) := by
  have hup : height ≤ scale * (disc + 2 * total + rank) := by
    rw [← add_div, ← mul_div_assoc, div_add' _ _ _ hr.ne', div_le_div_iff_of_pos_right hr] at hhigh
    nlinarith only [hhigh, mul_le_mul_of_nonneg_left hrad hs]
  have hbound : idx * cost ≤ (2 * cap + 2) * (rank + (disc + total)) := by
    have he := mul_le_mul_of_nonneg_right hc (show 0 ≤ disc + 2 * total + rank by positivity)
    have hcap := hs.trans hc
    nlinarith only [hlow, hup, he, hd, hr, mul_nonneg hcap hd, mul_nonneg hcap hr.le]
  rw [← div_self hr.ne', ← add_div, ← mul_div_assoc, le_div_iff₀ hr, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hgap hi).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hbound hg)

set_option maxHeartbeats 1200000 in
theorem orbitIndex (uniform : UniformEstimate) : OrbitEstimate := by
  classical
  obtain ⟨scale,hscale,huniform⟩ := uniform
  obtain ⟨cap,hcap,hmaj⟩ := majorize hscale
  have hgap : Primrec gapFactor := by
    unfold gapFactor
    repeat' first | exact Primrec.id | exact Primrec.const _ | apply Primrec.nat_add.comp
                  | apply Primrec.nat_mul.comp | apply AP.Q.pr_pow.comp
  refine ⟨fun pair => gapFactor pair.2 * (2 * cap pair + 2), ?_, ?_⟩
  · exact Primrec.nat_mul.to_comp.comp (hgap.to_comp.comp Computable.snd)
      (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (.const 2) hcap) (.const 2))
  intro degree hd field _ _ hk arity idx base coeff hb hsep hzero hsome
  let term := fun pos => coeff pos * (base pos)^idx
  have hactive : ∃ pos, term pos ≠ 0 := by
    obtain ⟨pos,hpos⟩ := hsome
    exact ⟨pos,mul_ne_zero hpos (pow_ne_zero _ (hb pos))⟩
  obtain ⟨count,hcount,hle,sel,hnz,hsum,hmin⟩ := SkolemActiveSubsum field arity term hzero hactive
  let vals := term ∘ sel
  have hc (pos) : coeff (sel pos) ≠ 0 := left_ne_zero_of_mul (hnz pos)
  obtain ⟨places,hplaces,hhigh⟩ :=
    huniform count degree hcount hd field hk vals hnz hsum hmin
  let mass := fun pos => logHeight₁ (base pos) + logHeight₁ (coeff pos)
  have hmass (pos) : 0 ≤ mass pos := add_nonneg (zero_le_logHeight₁ _) (zero_le_logHeight₁ _)
  have hcoeff (pos) : logHeight₁ (coeff pos) ≤ ∑ item, mass item :=
    (le_add_of_nonneg_left (zero_le_logHeight₁ (base pos))).trans
      (single_le_sum (f := mass) (fun item _ => hmass item) (mem_univ pos))
  have hsub : (∑ pos, mass (sel pos)) ≤ ∑ pos, mass pos := by
    rw [← Finset.sum_map]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun item _ _ => hmass item)
  have hrad := SkolemOrbitContact field count idx (base ∘ sel) (coeff ∘ sel)
    (fun pos => ⟨hb _,hc pos⟩) places (fun place hp => (hplaces place).mp hp)
  rw [← Finset.sum_div] at hhigh
  let left : Fin count := ⟨0,by omega⟩
  let right : Fin count := ⟨1,by omega⟩
  have hne : sel left ≠ sel right := sel.injective.ne (by simp [left,right])
  have hratio := SkolemExplicitHeightGap degree hd field hk
    (base (sel left) / base (sel right)) (div_ne_zero (hb _) (hb _)) (by
      intro power hpower he
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (hb _))] at he
      exact hsep _ _ hne power hpower he)
  have hlow := (extract_power (first := base (sel left)) (second := base (sel right))
    (hc left) (hc right) idx).trans (add_le_add
      (add_le_add (ratio_le vals left right) (hcoeff _)) (hcoeff _))
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hr : 0 < (Module.finrank ℚ field : ℝ) := by exact_mod_cast Module.finrank_pos
  exact orbit_arithmetic hr (log_discr_nonneg field) (sum_nonneg fun pos _ => hmass pos)
    (Nat.cast_nonneg (gapFactor degree)) (Nat.cast_nonneg _) (Nat.cast_le.mpr (hmaj _ _ _ hle))
    (Nat.cast_nonneg idx) hratio hlow (hrad.trans (mul_le_mul_of_nonneg_left hsub zero_le_two)) hhigh

end Anon13Zeros
