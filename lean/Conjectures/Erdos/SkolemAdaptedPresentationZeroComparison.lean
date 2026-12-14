import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Erdos.SkolemAdaptedPresentationZeroComparison : ((∀ (R : Type) [CommRing R] (b : ℕ) (u : Fin (b + 1) → R) (s Y : R),
  let U := Finset.univ.prod u
  let prodExcept := fun i : Fin (b + 1) => (Finset.univ.erase i).prod u
  let v := fun i : Fin b => prodExcept i.castSucc * u i.succ
  let last := prodExcept (Fin.last b) * s * Y * u 0
  Finset.univ.prod v * last = U ^ (b + 1) * s * Y) ∧
(∀ (R W : Type) [CommRing R] [Fintype W] (a : ℕ) (e : W → ℝ)
    (ν : W → R → NNReal) (s : R) (U V Y : Finset R),
  1 ≤ a → (∀ w, 0 < e w) → (∀ w x y, ν w (x * y) = ν w x * ν w y) →
  (∀ w, 0 < ν w s) → (Finset.univ.sum fun w => e w * Real.log (ν w s : ℝ)) = 0 →
  U.Nonempty → V.Nonempty → Y.Nonempty →
  let M := fun (L : Finset R) (w : W) => L.sup (ν w)
  let h := fun L => Finset.univ.sum fun w => e w * Real.log (M L w : ℝ)
  (∀ w, 0 < M U w ∧ 0 < M V w ∧ 0 < M Y w) →
  (∀ u ∈ U, ∀ y ∈ Y, ∃ v : Fin a → R, (∀ i, v i ∈ V) ∧
    Finset.univ.prod v = u ^ a * s * y) →
  h Y ≤ (a : ℝ) * (h V - h U) ∧
  ∀ D₀ C : ℝ, h V - h U ≤ D₀ + (1 / 2 : ℝ) * (h V - h U) + C →
    h Y ≤ 2 * (a : ℝ) * (D₀ + C))) := by
  constructor
  · intro R _ b u s Y
    let P := fun i : Fin (b + 1) => (Finset.univ.erase i).prod u
    let U := Finset.univ.prod u
    have h : (∏ i, P i) * U = U ^ (b + 1) := by
      change (∏ i, P i) * (∏ i, u i) = _
      rw [← Finset.prod_mul_distrib]
      have hP (i : Fin (b + 1)) : P i * u i = U :=
        Finset.prod_erase_mul _ u (Finset.mem_univ i)
      simp only [hP, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    change (∏ i : Fin b, P i.castSucc * u i.succ) *
      (P (Fin.last b) * s * Y * u 0) = U ^ (b + 1) * s * Y
    rw [Finset.prod_mul_distrib, ← h]
    change _ = (∏ i, P i) * (∏ i, u i) * s * Y
    rw [Fin.prod_univ_castSucc P, Fin.prod_univ_succ u]
    ac_rfl
  · intro R W _ _ a e ν s U V Y _ he hmul hs hsum hU _ hY
    intro M h hM hw
    have bound (w : W) :
        e w * Real.log (M Y w : ℝ) + e w * Real.log (ν w s : ℝ) ≤
          (a : ℝ) * (e w * Real.log (M V w : ℝ) - e w * Real.log (M U w : ℝ)) := by
      obtain ⟨u,hu,eu⟩ := Finset.exists_mem_eq_sup U hU (ν w)
      obtain ⟨y,hy,ey⟩ := Finset.exists_mem_eq_sup Y hY (ν w)
      obtain ⟨v,hv,hprod⟩ := hw u hu y hy
      let f : R →* NNReal :=
        { toFun := ν w
          map_one' := by
            apply mul_right_cancel₀ (hs w).ne'
            rw [← hmul, one_mul, one_mul]
          map_mul' := hmul w }
      have hb : (M U w) ^ a * ν w s * M Y w ≤ (M V w) ^ a := by
        change (U.sup (ν w)) ^ a * ν w s * Y.sup (ν w) ≤ _
        rw [eu,ey]
        change (f u) ^ a * f s * f y ≤ _
        rw [← map_pow, ← map_mul, ← map_mul, ← hprod, map_prod]
        calc
          _ ≤ ∏ _ : Fin a, M V w := Finset.prod_le_prod fun i _ =>
              (show ν w (v i) ≤ V.sup (ν w) from Finset.le_sup (hv i))
          _ = _ := by simp
      have hb' : (M U w : ℝ)^a * (ν w s : ℝ) * (M Y w : ℝ) ≤ (M V w : ℝ)^a := by
        exact_mod_cast hb
      have pu : 0 < (M U w : ℝ) := (hM w).1
      have py : 0 < (M Y w : ℝ) := (hM w).2.2
      have ps : 0 < (ν w s : ℝ) := hs w
      have pa := pow_pos pu a
      have hh := Real.log_le_log (mul_pos (mul_pos pa ps) py) hb'
      rw [Real.log_mul (mul_pos pa ps).ne' py.ne', Real.log_mul pa.ne' ps.ne',
          Real.log_pow, Real.log_pow] at hh
      linarith only [mul_le_mul_of_nonneg_left hh (he w).le]
    have total : h Y ≤ (a : ℝ) * (h V - h U) := by
      have heq := Finset.sum_le_sum (s := Finset.univ) fun w _ => bound w
      rw [Finset.sum_add_distrib, hsum, add_zero, ← Finset.mul_sum,
        Finset.sum_sub_distrib] at heq
      exact heq
    refine ⟨total, ?_⟩
    intro D C hD
    calc
      _ ≤ (a : ℝ) * (h V - h U) := total
      _ ≤ (a : ℝ) * (2 * (D + C)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hD]) (Nat.cast_nonneg _)
      _ = _ := by ring
