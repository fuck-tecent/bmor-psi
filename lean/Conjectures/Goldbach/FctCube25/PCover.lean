import Conjectures.Goldbach.FctCube25.PData

/- The quartic covering in K. Z.-U. Hotta, Beal, Pillai and Fermat–Catalan,
   sections 8 and 13. Multiplicities are retained, so separability is unnecessary. -/
noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

namespace CubeTwentyFive.Price

section Algebra
open Polynomial

lemma split_quartic (k : Qbar) :
    ∃ T : Fin 4 → Qbar, ∀ u : Qbar,
      (∏ i, (u - T i)) = (u - 1) * (u - 9)^3 + k * u^3 := by
  let f : Qbar[X] := (X - C 1) * (X - C 9)^3
  let g : Qbar[X] := C k * X^3
  have m₁ : (X - C (1 : Qbar)).Monic := monic_X_sub_C _
  have m₂ : ((X - C (9 : Qbar))^3).Monic := (monic_X_sub_C _).pow _
  have mf : f.Monic := m₁.mul m₂
  have fd : f.natDegree = 4 := by
    unfold f
    rw [natDegree_mul m₁.ne_zero m₂.ne_zero, natDegree_X_sub_C, natDegree_pow,
        natDegree_X_sub_C]
  have lo : g.natDegree < f.natDegree := by
    rw [fd]
    exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rw [natDegree_X_pow]; decide)
  have mm : (f + g).Monic := by
    apply mf.add_of_left
    rw [degree_eq_natDegree mf.ne_zero]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast lo)
  have hd : (f+g).natDegree = 4 := (natDegree_add_eq_left_of_natDegree_lt lo).trans fd
  have sp := IsAlgClosed.splits (f+g)
  obtain ⟨a,b,c,d,eq⟩ := Multiset.card_eq_four.mp (sp.natDegree_eq_card_roots.symm.trans hd)
  refine ⟨![a,b,c,d], fun u => ?_⟩
  have ev := sp.eval_eq_prod_roots_of_monic mm u
  rw [eq] at ev
  simp [f, g] at ev
  rw [Fin.prod_univ_four]
  simp
  linear_combination -ev

end Algebra

def ratio (y z : ℤ) : Qbar := 64 * (y:Qbar)^3 / (z:Qbar)^25

structure Cover (y z : ℤ) where
  a : Fin 4 → Qbar
  b : Fin 4 → Qbar
  nb : ∀ i, b i ≠ 0
  scale : ∀ i, (a i)^6 * (b i)^2 = (z:Qbar)^25
  split : ∀ u : Qbar, (∏ i, (u - (a i / b i)^2)) =
    (u - 1) * (u - 9)^3 + ratio y z * u^3

variable {x y z : ℤ}

theorem base_nonzero (h : Core x y z) : (y:Qbar) ≠ 0 ∧ (z:Qbar) ≠ 0 := by
  obtain ⟨_,hy,hz,_⟩ := h
  constructor
  · exact_mod_cast (Int.natAbs_pos.mp (by omega : 0 < y.natAbs))
  · exact_mod_cast (Int.natAbs_pos.mp (by omega : 0 < z.natAbs))

theorem cover_exists (h : Core x y z) : Nonempty (Cover y z) := by
  obtain ⟨T,ht⟩ := split_quartic (ratio y z)
  have nz (i : Fin 4) : T i ≠ 0 := by
    intro e
    have f := ht 0
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [e,sub_zero])] at f
    norm_num at f
  choose t et using (fun i => IsAlgClosed.exists_pow_nat_eq (T i) (by decide : 0 < 2))
  have nt (i : Fin 4) : t i ≠ 0 := by
    intro e
    apply nz i
    rw [← et, e, zero_pow (by decide : 2 ≠ 0)]
  choose b eb using (fun i => IsAlgClosed.exists_pow_nat_eq
    ((z:Qbar)^25 / (t i)^6) (by decide : 0 < 8))
  have hz := (base_nonzero h).2
  have nb (i : Fin 4) : b i ≠ 0 := by
    intro e
    have g := eb i
    rw [e, zero_pow (by decide : 8 ≠ 0)] at g
    exact div_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ (nt i)) g.symm
  refine ⟨⟨fun i => t i * b i, b, nb, fun i => ?_, fun u => ?_⟩⟩
  · rw [mul_pow, mul_assoc, ← pow_add, show 6+2 = 8 by rfl, eb,
      mul_div_cancel₀ _ (pow_ne_zero _ (nt i))]
  · simp only [mul_div_cancel_right₀ _ (nb _), et]
    exact ht u

namespace Cover
variable (r : Cover y z)

lemma is_root (i : Fin 4) :
    ((r.a i / r.b i)^2 - 1) * ((r.a i / r.b i)^2 - 9)^3 +
      ratio y z * ((r.a i / r.b i)^2)^3 = 0 := by
  rw [← r.split]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

lemma scaled (h : Core x y z) (i : Fin 4) :
    ((r.a i)^2 - (r.b i)^2) * ((r.a i)^2 - 9*(r.b i)^2)^3 =
      -64 * (y:Qbar)^3 := by
  let a := r.a i
  let b := r.b i
  have hn : b ≠ 0 := r.nb i
  have hz := (base_nonzero h).2
  have h1 : (a^2 - b^2) * (a^2 - 9*b^2)^3 +
      ratio y z * (a^6*b^2) = 0 := by
    calc
      _ = (((a/b)^2 - 1) * ((a/b)^2 - 9)^3 + ratio y z * ((a/b)^2)^3) * b^8 := by
        field_simp
      _ = 0 := by rw [show ((a/b)^2 - 1) * ((a/b)^2 - 9)^3 +
        ratio y z * ((a/b)^2)^3 = 0 from r.is_root i, zero_mul]
  rw [show a^6*b^2 = (z:Qbar)^25 from r.scale i, ratio,
      div_mul_cancel₀ _ (pow_ne_zero _ hz)] at h1
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left h1

lemma square (h : Core x y z) (i : Fin 4) :
    ((r.a i)^4 + 18*(r.a i)^2*(r.b i)^2 - 27*(r.b i)^4)^2 =
      64 * (x:Qbar)^2 := by
  have eqn : (x:Qbar)^2 + (y:Qbar)^3 = (z:Qbar)^25 := by
    exact_mod_cast h.2.2.2.2.2.2
  linear_combination r.scaled h i + 64 * r.scale i - 64 * eqn

end Cover
end CubeTwentyFive.Price
