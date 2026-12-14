import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Goldbach19.SampleArc
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Goldbach19.SampleRat

/-! Packing with arbitrary denominators and arbitrary positive integer tags.
The base rational depends only on the denominator, the tag is below it.
The actual sample can be perturbed independently in each row. -/

namespace Worst23
open Finset AddCircle WnqmGoldbach19.Sample
open scoped Classical

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem reciprocal_square (A : ℕ) :
    (∑ d ∈ Icc 1 A, (1:ℝ)/(d:ℝ)^2) ≤ 2 - 2/(A+1:ℝ) := by
  induction A with
  | zero => norm_num
  | succ a ih =>
    have he : Icc 1 (a+1) = insert (a+1) (Icc 1 a) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [he,sum_insert (by simp)]
    push_cast
    have hstep : 1/((a:ℝ)+1)^2 ≤ 2/((a:ℝ)+1) - 2/((a:ℝ)+1+1) := by
      field_simp
      linarith only [(a.cast_nonneg : (0:ℝ) ≤ a)]
    linarith only [ih,hstep]

variable {A : ℕ} {T W ρ : ℝ} {S : Finset (ℕ × ℕ)} {a : ℕ → ℕ} {z : (AddCircle (1:ℝ))}

def valid (a : ℕ → ℕ) (A : ℕ) (T : ℝ) (w : ℕ × ℕ) : Prop :=
  0 < w.2 ∧ w.2 ≤ A ∧ w.2 < w.1 ∧ (w.1:ℝ) ≤ T ∧ (a w.1).Coprime w.1

private theorem order_mul {p : ℕ × ℕ} (h : valid a A T p) :
    addOrderOf (ratImage id a p) * p.1.gcd p.2 = p.1 := by
  have hp : 0 < p.1 := h.1.trans h.2.2.1
  rw [ratImage, addOrderOf_nsmul' _ h.1.ne', ratPoint_order hp h.2.2.2.2]
  exact Nat.div_mul_cancel (Nat.gcd_dvd_left ..)

/-- At fixed gcd neither the denominator nor the tag has a multiplicity. -/
theorem recover {p r : ℕ × ℕ} (hp : valid a A T p) (hr : valid a A T r)
    (hg : p.1.gcd p.2 = r.1.gcd r.2) (he : ratImage id a p = ratImage id a r) : p = r := by
  have hq : p.1 = r.1 := by
    calc
      _ = _ := (order_mul hp).symm
      _ = _ := by rw [hg,he]
      _ = _ := order_mul hr
  apply Prod.ext hq
  have hO : addOrderOf (ratPoint id a r.1) = r.1 :=
    ratPoint_order (hr.1.trans hr.2.2.1) hr.2.2.2.2
  unfold ratImage at he
  rw [hq] at he
  exact nsmul_injOn_Iio_addOrderOf
    (show p.2 < addOrderOf (ratPoint id a r.1) by rw [hO, ← hq]; exact hp.2.2.1)
    (show r.2 < addOrderOf (ratPoint id a r.1) by rw [hO]; exact hr.2.2.1) he

theorem packing (hT : 0 < T) (hW : 0 ≤ W) (hv : ∀ p ∈ S, valid a A T p)
    (hz : ∀ p ∈ S, ‖ratImage id a p - z‖ ≤ W) :
    (S.card:ℝ) ≤ A + 4*W*T^2 := by
  let g (p : ℕ × ℕ) := p.1.gcd p.2
  let F (d : ℕ) := S.filter fun p => g p = d
  have hg (p) (hp : p ∈ S) : g p ∈ Icc 1 A := by
    obtain ⟨hl,hu,_⟩ := hv p hp
    exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_right _ hl, (Nat.gcd_le_right _ hl).trans hu⟩
  have hf (d : ℕ) (hd : d ∈ Icc 1 A) :
      ((F d).card:ℝ) ≤ 1 + (2*W*T^2) * (1/(d:ℝ)^2) := by
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    have hinj : Set.InjOn (ratImage id a) (F d) := by
      intro p hp r hr he
      obtain ⟨hp,hgp⟩ := mem_filter.mp hp
      obtain ⟨hr,hgr⟩ := mem_filter.mp hr
      exact recover (hv _ hp) (hv _ hr) (hgp.trans hgr.symm) he
    rw [← card_image_of_injOn hinj]
    apply (arc_count _ z (by positivity : 0 < T/d) hW ?_).trans_eq
    · rw [div_pow]
      ring
    intro u hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    obtain ⟨hp,hgp⟩ := mem_filter.mp hp
    have he := order_mul (hv p hp)
    change p.1.gcd p.2 = d at hgp
    rw [hgp] at he
    refine ⟨?_,?_,hz _ hp⟩
    · have h := (hv p hp).1.trans (hv p hp).2.2.1
      rw [← he] at h
      exact Nat.pos_of_mul_pos_right h
    · rw [le_div_iff₀ (by positivity), ← Nat.cast_mul, he]
      exact (hv p hp).2.2.2.1
  have hsum : (S.card:ℝ) = ∑ d ∈ Icc 1 A, ((F d).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast (card_eq_sum_card_fiberwise hg)
  rw [hsum]
  apply (sum_le_sum hf).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel,← mul_sum]
  have hu := (reciprocal_square A).trans (sub_le_self _ (by positivity))
  linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*W*T^2)]

theorem drift_packing (θ : ℕ → (AddCircle (1:ℝ))) (hT : 0 < T) (hW : 0 ≤ W) (hρ : 0 ≤ ρ)
    (hv : ∀ p ∈ S, valid a A T p)
    (hd : ∀ p ∈ S, ‖ratPoint id a p.1 - θ p.1‖ ≤ ρ)
    (hz : ∀ p ∈ S, ‖p.2 • θ p.1 - z‖ ≤ W) :
    (S.card:ℝ) ≤ A + 4*((A:ℝ)*ρ+W)*T^2 := by
  apply packing hT (by positivity) hv (z:=z)
  intro p hp
  apply (norm_sub_le_norm_sub_add_norm_sub _ (p.2 • θ p.1) _).trans
  refine add_le_add ?_ (hz p hp)
  rw [ratImage, ← smul_sub]
  exact norm_nsmul_le.trans (mul_le_mul (Nat.cast_le.mpr (hv p hp).2.1) (hd p hp)
    (norm_nonneg _) (Nat.cast_nonneg _))


end Worst23
