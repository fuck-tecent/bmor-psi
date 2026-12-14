import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriTileDefs

/- TriRectBoundCore -/
section

/-! Character orthogonality on a full product of two tiles.
The discrepancy calculation follows Goldbach-Proofs, OC.Brick (BrickLow)
and logtrusoul's Dyadic2kLitHighModulusGhClosure.Part007, Apache-2.0.
We erase the principal character directly, without a conductor decomposition. -/

open Finset
open scoped Classical
noncomputable section
namespace Tri

private theorem delta_char {x q : ℕ} [NeZero q] (hc : (2*x).Coprime q) (n m : ℕ) :
    delta x q n m =
      (q.totient:ℂ)⁻¹ * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
        χ (((2*x:ℕ) : ZMod q)⁻¹) * χ ((m*n:ℕ) : ZMod q) := by
  have hu := (ZMod.isUnit_iff_coprime (2*x) q).mpr hc
  have hi : IsUnit (((2*x:ℕ) : ZMod q)⁻¹) := by
    obtain ⟨u,hu⟩ := hu
    rw [← hu, ZMod.inv_coe_unit]
    exact (u⁻¹).isUnit
  have hp : (1 : DirichletCharacter ℂ q) ((m*n:ℕ) : ZMod q) =
      if (m*n).Coprime q then 1 else 0 := by
    split
    · rename_i h
      exact MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr h)
    · rename_i h
      exact MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp h)
  have heq : (((2*x:ℕ) : ZMod q) = ((m*n:ℕ) : ZMod q)) ↔ Nat.ModEq q (m*n) (2*x) := by
    rw [ZMod.natCast_eq_natCast_iff', eq_comm]
    rfl
  have hφ : (q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [sum_erase_eq_sub (mem_univ _), DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,
    MulChar.one_apply hi, hp, one_mul, delta, hit]
  simp only [heq]
  split_ifs <;> field_simp <;> ring

private theorem rect_char_sum {x q i j : ℕ} [NeZero q] (hc : (2*x).Coprime q)
    (a b : Fin i → ℕ) (c d : Fin j → ℕ) (r : Fin i → ℕ) (s : Fin j → ℕ) :
    rect x q a b c d r s =
      (q.totient:ℂ)⁻¹ * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
        χ (((2*x:ℕ) : ZMod q)⁻¹) *
          ((∑ u ∈ tile x a b r, χ (val u : ZMod q)) *
            (∑ v ∈ tile x c d s, χ (val v : ZMod q))) := by
  simp only [rect, delta_char hc, ← mul_sum]
  congr 1
  rw [sum_comm (s := tile x a b r) (t := tile x c d s)]
  simp_rw [sum_comm (s := tile x a b r) (t := (univ : Finset (DirichletCharacter ℂ q)).erase 1)]
  rw [sum_comm (s := tile x c d s) (t := (univ : Finset (DirichletCharacter ℂ q)).erase 1)]
  refine sum_congr rfl fun χ _ => ?_
  simp only [Nat.cast_mul, map_mul, mul_sum, sum_mul]
  exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by ring

theorem rect_bound_of_char {x q i j : ℕ} [NeZero q] (hc : (2*x).Coprime q)
    {a b : Fin i → ℕ} {c d : Fin j → ℕ} {r : Fin i → ℕ} {s : Fin j → ℕ}
    {P Q : ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hu : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ u ∈ tile x a b r, χ (val u : ZMod q)‖ ≤ P)
    (hv : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ v ∈ tile x c d s, χ (val v : ZMod q)‖ ≤ Q) :
    ‖rect x q a b c d r s‖ ≤ P * Q := by
  let S := (univ : Finset (DirichletCharacter ℂ q)).erase 1
  have hcard : S.card ≤ q.totient := by
    apply (card_le_univ S).trans
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  rw [rect_char_sum hc, norm_mul, norm_inv, Complex.norm_natCast]
  apply (inv_mul_le_iff₀ hφ).mpr
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => P*Q) ?_).trans ?_)
  · intro χ hχ
    have hn := (mem_erase.mp hχ).1
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)).trans ?_
    rw [norm_mul]
    exact mul_le_mul (hu χ hn) (hv χ hn) (norm_nonneg _) hp
  · rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg hp hq)

private theorem rect_width {x m n : ℕ} (hm : m*n ≤ 2*x) (hl : 2 ≤ L x) :
    Real.sqrt (n:ℝ) * (L x)^30 * (Real.sqrt (m:ℝ) * (L x)^30)
      ≤ Real.sqrt (x:ℝ) * (L x)^65 := by
  have hL : 1 ≤ L x := by linarith
  have hs : Real.sqrt (n:ℝ) * Real.sqrt (m:ℝ) ≤ Real.sqrt (x:ℝ) * (L x)^5 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hu : (n:ℝ)*m ≤ (x:ℝ)*2 := by
      rw [mul_comm, mul_comm (x:ℝ)]
      exact_mod_cast hm
    apply (Real.sqrt_le_sqrt hu).trans
    rw [Real.sqrt_mul (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    exact (by norm_num : Real.sqrt 2 ≤ 2).trans (hl.trans (le_self_pow₀ hL (by decide)))
  calc
    _ = Real.sqrt (n:ℝ) * Real.sqrt (m:ℝ) * (L x)^60 := by ring
    _ ≤ Real.sqrt (x:ℝ) * (L x)^5 * (L x)^60 := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

open Filter

theorem rect_bound_of (hchar : ∀ᶠ x : ℕ in atTop, ∀ {q k : ℕ} [NeZero q],
    q ≤ 4*x → k ≤ 7 → ∀ (a b r u : Fin k → ℕ), u ∈ tile x a b r → val u ≤ 2*x →
    ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ v ∈ tile x a b r, χ (val v : ZMod q)‖ ≤ Real.sqrt (val u:ℝ) * (L x)^30) :
    ∀ᶠ x : ℕ in atTop, ∀ {D Q U y q i j : ℕ}
    {a b : Fin i → ℕ} {c d : Fin j → ℕ} {r : Fin i → ℕ} {s : Fin j → ℕ},
    Scale x D Q U → Window x y → q ∈ qset x Q → i+j ≤ 7 → active x y U a b c d r s →
    ‖rect x q a b c d r s‖ ≤ Real.sqrt (x:ℝ) * (L x)^65 := by
  have hlarge : ∀ᶠ x : ℕ in atTop, 2 ≤ L x :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.000001)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  filter_upwards [hchar,hlarge] with x hchar hL
  intro D Q U y q i j a b c d r s h hy hq hij ha
  obtain ⟨u,hu,v,hv,_,hm,_,hlt⟩ := ha
  have hvm := mem_Icc.mp hm
  have hp : val v * val u ≤ 2*x := by have := hy.hi; omega
  have hvm' := (Nat.le_mul_of_pos_left (val u) hvm.1).trans hp
  obtain ⟨hq,hcop⟩ := mem_filter.mp hq
  obtain ⟨hlo,hhi⟩ := mem_Ico.mp hq
  let : NeZero q := ⟨(h.hq.trans_le hlo).ne'⟩
  have hx : 1 ≤ (x:ℝ) := by exact_mod_cast (show 1 ≤ x by have := h.hx; omega)
  have hQ : Q ≤ x := by
    apply (Nat.le_mul_of_pos_left Q h.hd).trans
    have h₁ := h.qhi.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (0.547:ℝ) ≤ 1))
    rw [Real.rpow_one] at h₁
    exact_mod_cast h₁
  have hqx : q ≤ 4*x := by omega
  refine (rect_bound_of_char hcop.symm ?_ ?_
    (hchar hqx (by omega : i ≤ 7) a b r u hu hvm')
    (hchar hqx (by omega : j ≤ 7) c d s v hv hvm.2)).trans (rect_width hp hL)
  · positivity
  · positivity

end Tri
end

end
