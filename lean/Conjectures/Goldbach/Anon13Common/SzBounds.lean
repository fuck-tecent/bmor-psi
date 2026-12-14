import Mathlib
import Conjectures.Erdos.SkolemExplicitHeightGap
import Conjectures.Erdos.SkolemNonunitMass

namespace Sz13
open Height Finset NumberField

/- Each bad place is already a nonunit place of a root or of an evaluated
   coefficient. Charging it there avoids a factor of n in the radical. -/
private theorem bound_places (K : Type) [Field K] [NumberField K]
    (m n : ℕ) (a P : Fin m → K) (ha : ∀ i, a i ≠ 0) (hp : ∀ i, P i ≠ 0)
    (e U V : ℝ) (he : 0 < e)
    (haH : ∀ i, logHeight₁ (a i) ≤ e * U)
    (hpH : ∀ i, logHeight₁ (P i) ≤ e * V)
    (T : Finset (FinitePlace K))
    (hT : ∀ w, w ∈ T ↔ ∃ i j, w (P i * a i ^ n) ≠ w (P j * a j ^ n)) :
    (∑ w ∈ T, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) / e) ≤
      2 * (m:ℝ) * (U + V) := by
  classical
  let c (w : FinitePlace K) := Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ)
  let t (w : FinitePlace K) (x : K) := if w x ≠ 1 then c w else 0
  have tc (w : FinitePlace K) : 0 ≤ c w := Real.log_natCast_nonneg _
  have tt (w : FinitePlace K) (x : K) : 0 ≤ t w x := by
    unfold t
    split
    · exact tc w
    · exact le_rfl
  have charge (w : FinitePlace K) (hw : w ∈ T) :
      c w ≤ ∑ i, (t w (a i) + t w (P i)) := by
    obtain ⟨i, hi⟩ : ∃ i, w (a i) ≠ 1 ∨ w (P i) ≠ 1 := by
      by_contra! h
      obtain ⟨i,j,hij⟩ := (hT w).mp hw
      apply hij
      simp [map_mul, map_pow,(h i).1,(h i).2,(h j).1,(h j).2]
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun i => t w (a i) + t w (P i))
      (fun i _ => add_nonneg (tt _ _) (tt _ _)) (Finset.mem_univ i))
    rcases hi with hi | hi
    · exact le_add_of_le_of_nonneg (by simp [t, hi]) (tt _ _)
    · exact le_add_of_nonneg_of_le (tt _ _) (by simp [t, hi])
  have cost (x : K) (hx : x ≠ 0) : (∑ w ∈ T, t w x) ≤ 2 * logHeight₁ x := by
    change (∑ w ∈ T, if w x ≠ 1 then c w else 0) ≤ _
    rw [← Finset.sum_filter]
    exact Conjectures.Erdos.SkolemNonunitMass K x hx _
      (fun _ hw => (Finset.mem_filter.mp hw).2)
  rw [← Finset.sum_div, div_le_iff₀ he]
  calc
    _ ≤ ∑ w ∈ T, ∑ i, (t w (a i) + t w (P i)) := Finset.sum_le_sum charge
    _ = ∑ i, ∑ w ∈ T, (t w (a i) + t w (P i)) := Finset.sum_comm
    _ ≤ ∑ _i : Fin m, (2 * (e * U) + 2 * (e * V)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_add_distrib]
      exact add_le_add ((cost _ (ha i)).trans (by gcongr; exact haH i))
        ((cost _ (hp i)).trans (by gcongr; exact hpH i))
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private theorem bound_ratio {K : Type} [Field K] [NumberField K] {m : ℕ}
    (a P : Fin m → K) (ha : ∀ i, a i ≠ 0) (hp : ∀ i, P i ≠ 0)
    (n : ℕ) (i j : Fin m) :
    (n:ℝ) * logHeight₁ (a i / a j) ≤
      logHeight (fun l => P l * a l ^ n) + (logHeight₁ (P i) + logHeight₁ (P j)) := by
  let y (l : Fin m) := P l * a l ^ n
  have hr : logHeight₁ (y i / y j) ≤ logHeight y := by
    rw [logHeight₁_div_eq_logHeight]
    have eq : ![y i, y j] = y ∘ ![i,j] := by
      funext k
      fin_cases k <;> rfl
    rw [eq]
    exact logHeight_comp_le _ _
  have heq : (a i / a j)^n = (y i / y j) * ((P i)⁻¹ * P j) := by
    unfold y
    rw [div_pow]
    have h₁ := hp i
    have h₂ := hp j
    have h₃ := ha j
    field_simp
  rw [← logHeight₁_pow, heq]
  refine (logHeight₁_mul_le _ _).trans (add_le_add hr ?_)
  simpa only [logHeight₁_inv] using logHeight₁_mul_le (P i)⁻¹ (P j)

theorem bound (K : Type) [Field K] [NumberField K] (D m n : ℕ)
    (hD : 1 ≤ D) (hd : Module.finrank ℚ K ≤ D) (hm : 2 ≤ m)
    (a P : Fin m → K) (ha : ∀ i, a i ≠ 0) (hp : ∀ i, P i ≠ 0)
    (hne : ∀ i j, i ≠ j → ∀ q : ℕ, 1 ≤ q → a i ^ q ≠ a j ^ q)
    (A B U V : ℝ) (hA : 0 ≤ A) (_hB : 0 ≤ B) (_hU : 0 ≤ U) (_hV : 0 ≤ V)
    (hdisc : Real.log |(NumberField.discr K : ℝ)| ≤ (Module.finrank ℚ K : ℝ) * U)
    (haH : ∀ i, Height.logHeight₁ (a i) ≤ (Module.finrank ℚ K : ℝ) * U)
    (hpH : ∀ i, Height.logHeight₁ (P i) ≤ (Module.finrank ℚ K : ℝ) * V)
    (hT : ∃ T : Finset (NumberField.FinitePlace K),
      (∀ w, w ∈ T ↔ ∃ i j, w (P i * a i ^ n) ≠ w (P j * a j ^ n)) ∧
      Height.logHeight (fun i => P i * a i ^ n) / (Module.finrank ℚ K : ℝ) ≤
        A * (Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) +
          ∑ w ∈ T, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) /
            (Module.finrank ℚ K : ℝ)) + B) :
    (n:ℝ) ≤ ((D * (2 * 6^D + 1)^(D+1) : ℕ) : ℝ) *
      (A * (U + 2*(m:ℝ)*(U+V)) + B + 2*V) := by
  classical
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have hij : i ≠ j := by intro eq; exact Nat.zero_ne_one (congrArg Fin.val eq)
  let e : ℝ := Module.finrank ℚ K
  have he : 0 < e := by
    unfold e
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)
  let L : ℝ := ((D * (2 * 6^D + 1)^(D+1) : ℕ) : ℝ)
  have hl : 0 ≤ L := by unfold L; positivity
  let R := A * (U + 2*(m:ℝ)*(U+V)) + B
  have hgap : e ≤ L * logHeight₁ (a i / a j) := by
    refine Conjectures.Erdos.SkolemExplicitHeightGap D hD K hd _ (div_ne_zero (ha i) (ha j)) ?_
    intro q hq eq
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero q (ha j))] at eq
    exact hne i j hij q hq eq
  obtain ⟨T,hmem,hθ⟩ := hT
  have hrad : logHeight (fun i => P i * a i ^ n) ≤ R * e := by
    refine (div_le_iff₀ he).mp (hθ.trans ?_)
    have hd' : Real.log |(NumberField.discr K : ℝ)| / e ≤ U :=
      (div_le_iff₀ he).mpr (by rw [mul_comm]; exact hdisc)
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (add_le_add hd' (bound_places K m n a P ha hp e U V he haH hpH T hmem)) hA) _
  have hpair : (n:ℝ) * logHeight₁ (a i / a j) ≤ (R + 2 * V) * e := by
    refine (bound_ratio a P ha hp n i j).trans ?_
    exact (add_le_add hrad (add_le_add (hpH i) (hpH j))).trans_eq (by unfold e; ring)
  apply le_of_mul_le_mul_right _ he
  calc
    (n:ℝ) * e ≤ n * (L * logHeight₁ (a i / a j)) :=
      mul_le_mul_of_nonneg_left hgap (by positivity)
    _ = L * ((n:ℝ) * logHeight₁ (a i / a j)) := mul_left_comm _ _ _
    _ ≤ L * ((R + 2 * V) * e) := mul_le_mul_of_nonneg_left hpair hl
    _ = _ := (mul_assoc L _ _).symm

end Sz13
