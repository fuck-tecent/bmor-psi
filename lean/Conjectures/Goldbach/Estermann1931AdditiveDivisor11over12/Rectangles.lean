import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.Spectral

/- Unit rows allow any residue c. Adapted from HD8006 modular_indicator,
rectangle_fourier and rect_erase in the official Farey module. -/
open Finset HD8006 MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace Estermann
noncomputable section
variable {q : ℕ} [NeZero q]

def unitRectCount (q c l h a b : ℕ) : ℕ :=
  (((Icc l h).product (Icc a b)).filter (fun xy =>
    xy.1.Coprime q ∧ (xy.1 * xy.2) % q = c % q)).card

theorem unit_indicator (c : ℕ) (x y : ℕ) :
  (if x.Coprime q ∧ (x*y) % q=c % q then (1:ℂ) else 0) = (q:ℂ)⁻¹ *
    ∑ m : ZMod q, ZMod.stdAddChar (m*(y:ZMod q)) *
      reciprocalPhase q (-((m.val:ℤ)*(c:ℤ))) (x:ZMod q) := by
  classical
  have hyp : (x*y) % q=c % q ↔ (x:ZMod q)*(y:ZMod q)=(c:ZMod q) := by
    rw [←Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
  simp only [hyp]
  by_cases hx : IsUnit (x:ZMod q)
  · have hx' := ZMod.coe_mul_inv_eq_one x ((ZMod.isUnit_iff_coprime _ _).mp hx)
    have heq : (x:ZMod q)*(y:ZMod q)=(c:ZMod q) ↔ (y:ZMod q)-(c:ZMod q)*(x:ZMod q)⁻¹=0 := by
      rw [sub_eq_zero]
      constructor
      · intro h
        rw [←h, mul_right_comm, hx', one_mul]
      · intro h
        rw [h, mul_left_comm, hx', mul_one]
    have hxC : x.Coprime q := (ZMod.isUnit_iff_coprime _ _).mp hx
    simp only [heq]
    let t : ZMod q := (y:ZMod q)-(c:ZMod q)*(x:ZMod q)⁻¹
    have hsum : (∑ m : ZMod q, ZMod.stdAddChar (t*m)) = if t=0 then (q:ℂ) else 0 := by
      by_cases ht : t=0
      · simp [ht]
      · simp only [ht, ↓reduceIte]
        exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q ht)
    have hterm (m:ZMod q) : ZMod.stdAddChar (m*(y:ZMod q)) *
         reciprocalPhase q (-((m.val:ℤ)*(c:ℤ))) (x:ZMod q) = ZMod.stdAddChar (t*m) := by
      simp only [reciprocalPhase, hx, ↓reduceIte, ←AddChar.map_add_eq_mul]
      push_cast
      rw [ZMod.natCast_zmod_val]
      congr 1
      unfold t
      ring
    simp_rw [hterm]
    rw [hsum]
    change (if x.Coprime q ∧ t = 0 then (1 : ℂ) else 0) =
      (q : ℂ)⁻¹ * (if t = 0 then (q : ℂ) else 0)
    by_cases ht : t = 0
    · rw [ite_eq_left ⟨hxC,ht⟩, ite_eq_left ht]
      simp [NeZero.ne q]
    · rw [ite_eq_right (fun h => ht h.2), ite_eq_right ht, mul_zero]
  · have hn : ¬x.Coprime q := fun h => hx ((ZMod.isUnit_iff_coprime _ _).mpr h)
    simp [hn, reciprocalPhase, hx]

theorem unit_fourier (c l h a b : ℕ) :
    (unitRectCount q c l h a b:ℂ) = (q:ℂ)⁻¹ * ∑ m : ZMod q,
      intervalFourier q (a:ℤ) (Icc a b).card m *
      incompleteReciprocal q (-((m.val:ℤ)*(c:ℤ))) (l:ℤ) (Icc l h).card := by
  classical
  unfold unitRectCount
  rw [←sum_boole, Finset.product_eq_sprod]
  rw [sum_product (Icc l h) (Icc a b) (fun xy : ℕ × ℕ => if xy.1.Coprime q ∧ (xy.1 * xy.2) % q = c % q then (1:ℂ) else 0)]
  simp_rw [unit_indicator c]
  simp_rw [←mul_sum]
  congr 1
  calc
    _ = ∑ x ∈ Icc l h, ∑ m : ZMod q, ∑ y ∈ Icc a b, ZMod.stdAddChar (m*(y:ZMod q)) *
           reciprocalPhase q (-((m.val:ℤ)*(c:ℤ))) (x:ZMod q) := by
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
    _ = ∑ m : ZMod q, ∑ x ∈ Icc l h, ∑ y ∈ Icc a b, ZMod.stdAddChar (m*(y:ZMod q)) *
           reciprocalPhase q (-((m.val:ℤ)*(c:ℤ))) (x:ZMod q) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro m _
      simp_rw [←sum_mul, ←mul_sum]
      have h1 := sum_interval_cast a b (fun y : ZMod q => ZMod.stdAddChar (m*y))
      have h2 := sum_interval_cast l h (fun x : ZMod q => reciprocalPhase q (-((m.val:ℤ)*(c:ℤ))) x)
      simp only [Int.cast_natCast, intervalFourier, incompleteReciprocal, h1, h2]


theorem unit_erase (c l h a b : ℕ) :
    ‖(q:ℂ)⁻¹ * ∑ m ∈ univ.erase (0:ZMod q), intervalFourier q (a:ℤ) (Icc a b).card m *
      incompleteReciprocal q (-((m.val:ℤ)*(c:ℤ))) (l:ℤ) (Icc l h).card‖ =
      |(unitRectCount q c l h a b:ℝ) - ((Icc a b).card:ℝ)*(unitCount q l h:ℝ)/q| := by
  classical
  have ht := unit_fourier (q := q) c l h a b
  rw [←sum_erase_add _ _ (mem_univ (0:ZMod q)), zero_mode, mul_add] at ht
  have hh : (q:ℂ)⁻¹ * ∑ m ∈ univ.erase (0:ZMod q), intervalFourier q (a:ℤ) (Icc a b).card m *
       incompleteReciprocal q (-((m.val:ℤ)*(c:ℤ))) (l:ℤ) (Icc l h).card =
       ((unitRectCount q c l h a b:ℝ) - ((Icc a b).card:ℝ)*(unitCount q l h:ℝ)/(q:ℝ):ℝ) := by
    push_cast
    linear_combination -ht
  rw [hh, Complex.norm_real, Real.norm_eq_abs]


theorem unit_rectangle (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (c l h a b : ℕ), 0 < c →
      (Icc l h).card ≤ q →
      |(unitRectCount q c l h a b : ℝ) - ((Icc a b).card : ℝ)*unitCount q l h/q| ≤
        C * (q : ℝ)^(1/2+ε : ℝ) * Real.sqrt c := by
  obtain ⟨C,hC,H⟩ := spectral_fixed_shift ε hε
  exact ⟨C,hC,fun q _ c l h a b hc hlen =>
    (unit_erase c l h a b).symm.le.trans (H q c hc a l _ _ hlen)⟩

end
end Estermann
