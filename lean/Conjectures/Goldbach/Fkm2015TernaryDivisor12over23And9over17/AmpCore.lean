import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpPhysical
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.RowDefs

/-! The linear twist of the third coordinate. The transform is supported on one
residue class modulo the auxiliary prime, with a projective row modulo p. -/

noncomputable section
namespace Dwork.FKM
open Dwork.Tau Finset

variable {p c : ℕ} [Fact p.Prime] [Fact c.Prime]

def mIndex (n : ZMod p) (l : ℕ) (a : ZMod p) (b : ZMod c) (t : (ZMod p)ˣ) : ZMod (p*c) :=
  glue (a*(l:ZMod p) - n/(t:ZMod p)) (b*(l:ZMod c))

theorem mTwist_units (M : ℝ) (n : ZMod p) (l : ℕ) (a : ZMod p) (b : ZMod c) :
    mTwist M n l a b =
      ∑ t : (ZMod p)ˣ, freq M 0 (-mIndex n l a b t) * kl (t:ZMod p) := by
  unfold mTwist freq
  simp only [K3_by_product, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun m _ => sum_congr rfl fun t _ => ?_
  have h :
      phase (n * (m:ZMod p) / (t:ZMod p)) *
        phase (-(glue a b * (l:ZMod (p*c)) * (m:ZMod (p*c)))) =
        phase (-mIndex n l a b t * (m:ZMod (p*c))) := by
    rw [mIndex, ← mul_neg, mul_assoc, glue_phase, neg_mul, ← mul_neg, glue_phase]
    simp only [map_mul, map_neg, map_natCast, map_intCast]
    rw [← mul_assoc, ← phase_add]
    congr 2 <;> ring
  rw [wave, zero_mul, expo_zero, mul_one, ← h]
  ring

theorem mIndex_eq (hc : p.Coprime c) (n : ZMod p) (l : ℕ)
    {a r : ZMod p} (ha : (c:ZMod p)^2 * a * r = 1) (b : ZMod c)
    (j : ZMod (p*c)) (t : (ZMod p)ˣ) :
    j = mIndex n l a b t ↔
      sndP p c j = (p:ZMod c) * (b*(l:ZMod c)) ∧
      ((l:ZMod p) - (c:ZMod p)*fstP p c j*r)*(t:ZMod p) = (c:ZMod p)^2*n*r := by
  have ht : (t:ZMod p) ≠ 0 := t.ne_zero
  have hc' : (c:ZMod p) ≠ 0 := fun h => by simp [h] at ha
  have hr : r ≠ 0 := fun h => by simp [h] at ha
  have hval : (c:ZMod p) * (a*(l:ZMod p) - n/(t:ZMod p)) *
      ((c:ZMod p)*r*(t:ZMod p)) = (l:ZMod p)*(t:ZMod p) - (c:ZMod p)^2*n*r := by
    rw [mul_sub, sub_mul]
    have e : (c:ZMod p) * (n/(t:ZMod p)) * ((c:ZMod p)*r*(t:ZMod p)) =
        (c:ZMod p)^2*n*r := by field_simp
    rw [e]
    linear_combination ((l:ZMod p)*(t:ZMod p))*ha
  constructor
  · rintro rfl
    rw [mIndex, snd_glue, fst_glue]
    exact ⟨rfl, by linear_combination -hval⟩
  · rintro ⟨hs, hf⟩
    apply eq_of_projections hc
    · rw [mIndex, fst_glue]
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hc' hr) ht)
      rw [hval]
      linear_combination -hf
    · rw [mIndex, snd_glue, hs]

theorem mIndex_row (hc : p.Coprime c) {n : ZMod p} (hn : n ≠ 0) (l : ℕ)
    {a r : ZMod p} (ha : (c:ZMod p)^2 * a * r = 1) (b : ZMod c)
    (j : ZMod (p*c)) :
    (∑ t : (ZMod p)ˣ, if j = mIndex n l a b t then kl (t:ZMod p) else 0) =
      if sndP p c j = (p:ZMod c) * (b*(l:ZMod c)) then
        traceRow ((c:ZMod p)^2*n) (l:ZMod p) ((c:ZMod p)*fstP p c j) r else 0 := by
  have hc' : (c:ZMod p) ≠ 0 := fun h => by simp [h] at ha
  have hr : r ≠ 0 := fun h => by simp [h] at ha
  have hnr := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hc') hn) hr
  simp_rw [mIndex_eq hc n l ha]
  by_cases hs : sndP p c j = (p:ZMod c) * (b*(l:ZMod c))
  · simp only [hs, true_and, ite_true, traceRow, hr, false_or]
    set y := (l:ZMod p) - (c:ZMod p)*fstP p c j*r
    by_cases hy : y = 0
    · simp [hy, Ne.symm hnr]
    rw [ite_eq_right hy]
    let t := Units.mk0 _ (div_ne_zero hnr hy)
    have he (v : (ZMod p)ˣ) :
        y*(v:ZMod p) = (c:ZMod p)^2*n*r ↔ v=t := by
      rw [← Units.val_inj, show (t:ZMod p) = (c:ZMod p)^2*n*r/y from rfl,
        eq_div_iff hy, mul_comm y]
    simp_rw [he]
    rw [sum_ite_eq' _ t, ite_eq_left (mem_univ _)]
    rfl
  · simp [hs]

theorem mTwist_band (hc : p.Coprime c) {D : ℕ} (hD : p*c ≤ D) (M : ℝ)
    {n : ZMod p} (hn : n ≠ 0) (l : ℕ)
    {a r : ZMod p} (ha : (c:ZMod p)^2 * a * r = 1) (b : ZMod c) :
    mTwist M n l a b =
      ∑ j ∈ Icc (-D:ℤ) D, twHat ((p:ℝ)*c) M 0 (-j) *
        (if (j:ZMod c) = (p:ZMod c) * (b*(l:ZMod c)) then
          traceRow ((c:ZMod p)^2*n) (l:ZMod p) ((c:ZMod p)*(j:ZMod p)) r else 0) := by
  have e :
      mTwist M n l a b =
        ∑ j : ZMod (p*c), freq M 0 (-j) *
          ∑ t : (ZMod p)ˣ, if j = mIndex n l a b t then kl (t:ZMod p) else 0 := by
    rw [mTwist_units]
    simp only [Finset.mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    simp [mul_ite]
  rw [e, sum_chi_period hD]
  refine sum_congr rfl fun j _ => ?_
  rw [mIndex_row hc hn l ha, map_intCast, map_intCast, ← Int.cast_neg, freq_int,
    twHat, chi_neg, Nat.cast_mul, mul_assoc]

end Dwork.FKM

end

noncomputable section
namespace Dwork.FKM
open Dwork.Tau Finset

variable {p c : ℕ} [Fact p.Prime] [Fact c.Prime]

omit [Fact p.Prime] in
theorem sum_matching (hp : (p:ZMod c) ≠ 0) {l : ℕ} (hl : (l:ZMod c) ≠ 0)
    (x : ZMod c) (f : ZMod c → ℂ) (z : ℂ) :
    (∑ b ∈ (univ : Finset (ZMod c)).erase 0,
      f b * (if x = (p:ZMod c) * (b*(l:ZMod c)) then z else 0)) =
    if x ≠ 0 then f (x/((p:ZMod c)*(l:ZMod c))) * z else 0 := by
  have e (b : ZMod c) :
      x = (p:ZMod c) * (b*(l:ZMod c)) ↔ x/((p:ZMod c)*(l:ZMod c)) = b := by
    rw [div_eq_iff (mul_ne_zero hp hl)]
    rw [show (p:ZMod c) * (b*(l:ZMod c)) = b * ((p:ZMod c)*(l:ZMod c)) by ring]
  simp_rw [e, mul_ite, mul_zero]
  rw [sum_ite_eq]
  by_cases hx : x = 0
  · simp [hx]
  · simp [hx, div_ne_zero hx (mul_ne_zero hp hl)]

omit [Fact c.Prime] in
theorem sum_invert (hc : (c:ZMod p) ≠ 0) (f : ZMod p → ℂ) :
    (∑ a ∈ (univ : Finset (ZMod p)).erase 0, f a) =
      ∑ r ∈ (univ : Finset (ZMod p)).erase 0, f (((c:ZMod p)^2*r)⁻¹) := by
  symm
  refine sum_bij (fun r _ => ((c:ZMod p)^2*r)⁻¹) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r hr
    exact mem_erase.mpr ⟨inv_ne_zero (mul_ne_zero (pow_ne_zero 2 hc) (mem_erase.mp hr).1),
      mem_univ _⟩
  · intro r _ s _ h
    exact mul_left_cancel₀ (pow_ne_zero 2 hc) (inv_injective h)
  · intro a ha
    have ha' := (mem_erase.mp ha).1
    refine ⟨((c:ZMod p)^2*a)⁻¹, mem_erase.mpr ⟨inv_ne_zero
      (mul_ne_zero (pow_ne_zero 2 hc) ha'), mem_univ _⟩, ?_⟩
    field_simp

theorem amp_core {p c : ℕ} [Fact p.Prime] [Fact c.Prime]
    (hp : p.Coprime c) {l D : ℕ} (hl : (l:ZMod c) ≠ 0) (hD : p*c ≤ D)
    {n : ZMod p} (hn : n ≠ 0) (P R M α β : ℝ) :
    (p:ℂ) * (c:ℂ) * ampMix n l c P R M α β =
      ∑ r ∈ (univ : Finset (ZMod p)).erase 0, ∑ j ∈ jset c D,
        boxTwist (P*l) R (α/l) β (glue (((c:ZMod p)^2*r)⁻¹) ((j:ZMod c)/((p:ZMod c)*(l:ZMod c)))) *
        ((p:ℂ) * (c:ℂ)) *
        (twHat ((p:ℝ)*c) (4*M) 0 (-j) *
          traceRow ((c:ZMod p)^2*n) (l:ZMod p) ((c:ZMod p)*(j:ZMod p)) r) := by
  have hpc := ((ZMod.isUnit_iff_coprime p c).mpr hp).ne_zero
  have hcp := ((ZMod.isUnit_iff_coprime c p).mpr hp.symm).ne_zero
  rw [ampMix, sum_invert hcp, Finset.mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have hr' := (mem_erase.mp hr).1
  have ha : (c:ZMod p)^2 * (((c:ZMod p)^2*r)⁻¹) * r = 1 := by field_simp
  simp_rw [mTwist_band hp hD (4*M) hn l ha]
  simp only [Finset.mul_sum]
  rw [sum_comm, jset, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  let F := fun b : ZMod c =>
    boxTwist (P*l) R (α/l) β (glue (((c:ZMod p)^2*r)⁻¹) b) *
      ((p:ℂ) * (c:ℂ)) * twHat ((p:ℝ)*c) (4*M) 0 (-j)
  have e := sum_matching hpc hl (j:ZMod c) F
    (traceRow ((c:ZMod p)^2*n) (l:ZMod p) ((c:ZMod p)*(j:ZMod p)) r)
  refine Eq.trans ?_ (e.trans ?_)
  · refine sum_congr rfl fun b _ => ?_
    unfold F
    ring
  · unfold F
    simp only [mul_assoc]

end Dwork.FKM

end
