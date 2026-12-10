import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.SquarefreeProgressionMoment
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.BlomerPascadiReduction

section

open scoped BigOperators

namespace BlomerPascadiResearch

private theorem padded_progression_sum (T d : ℕ) (r : Fin d) (F : ℕ → ℂ) :
    (∑ k ∈ (Finset.range T).filter (fun k => k % d = r.val), F k) =
      ∑ j : Fin (T / d + 1), if r.val + d * j.val < T then F (r.val + d * j.val) else 0 := by
  classical
  have hd : 0 < d := Nat.zero_lt_of_lt r.isLt
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun (j : Fin (T / d + 1)) _ => r.val + d * j.val) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_filter.mp hj).2,
      by simp [Nat.add_mod, Nat.mod_eq_of_lt r.isLt]⟩
  · intro j _ k _ he
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he))
  · intro k hk
    obtain ⟨hkT, hkmod⟩ := Finset.mem_filter.mp hk
    have hlt := Finset.mem_range.mp hkT
    let j : Fin (T / d + 1) := ⟨k / d, Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le)⟩
    have he : r.val + d * j.val = k := by
      change r.val + d * (k / d) = k
      rw [← hkmod, Nat.mod_add_div]
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ hlt⟩, he⟩
  · intro _ _
    rfl

/-- Residue classes of offsets partition the translate a+[0,T); the numbering
of the classes therefore differs from that of the translated integers by a shift. -/
noncomputable def intervalResidueMoment (q d T : ℕ) [NeZero q] (a : ℤ) (w : ℤ → ℂ) : ℝ :=
  ∑ r : Fin d, ∑ z : ZMod q × ZMod q,
    ‖∑ k ∈ (Finset.range T).filter (fun k => k % d = r.val), w (a + k) *
      (residueJacobi q ((z.1 * ((a + k : ℤ) : ZMod q) + z.2) ^ 2 - 4) : ℂ)‖ ^ 4

theorem interval_residue_moment_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], Squarefree q → (¬ 2 ∣ q) →
      ∀ (d T : ℕ), d.Coprime q → ∀ (a : ℤ) (w : ℤ → ℂ), (∀ k : ℕ, k < T → ‖w (a + k)‖ ≤ 1) →
        let L := (T / d + 1 : ℕ)
        intervalResidueMoment q d T a w ≤ (d : ℝ) * (C * (q : ℝ) ^ (1 + ε) *
          (q * (L : ℝ) ^ 2 + (L : ℝ) ^ 4)) := by
  obtain ⟨C, hC, hbound⟩ := squarefree_progression_fourth_moment hε
  refine ⟨C, hC, ?_⟩
  intro q _ hq ho d T hcop a w hw L
  unfold intervalResidueMoment
  calc
    _ ≤ ∑ _r : Fin d, C * (q : ℝ) ^ (1 + ε) * (q * (L : ℝ) ^ 2 + (L : ℝ) ^ 4) := by
      apply Finset.sum_le_sum
      intro r _
      let idx (j : Fin L) := r.val + d * j.val
      let v (j : Fin L) := if idx j < T then w (a + idx j) else 0
      have hv (j : Fin L) : ‖v j‖ ≤ 1 := by
        by_cases hj : idx j < T
        · simpa only [v, ite_eq_left hj] using hw _ hj
        · simp [v, hj]
      have hrow := hbound q hq ho d L hcop (a + r.val) v hv
      apply le_trans (le_of_eq ?_) hrow
      unfold progressionMoment
      apply Finset.sum_congr rfl
      intro z _
      rw [padded_progression_sum]
      congr 2
      apply Finset.sum_congr rfl
      intro j _
      have hid : (a + r.val) + d * (j.val : ℤ) = a + idx j := by dsimp [idx]; ring
      rw [hid]
      by_cases hk : idx j < T <;> simp only [v, idx] at hk ⊢ <;> simp [hk]
    _ = _ := by simp

end BlomerPascadiResearch

end

section

open scoped BigOperators

namespace BlomerPascadiResearch

private theorem centered_class_sum (d H : ℕ) [NeZero d] (r : Fin d) (g : ℤ → ℂ) :
    (∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h : ℤ => (h : ZMod d) = r.val - (H : ZMod d)), g h) =
      ∑ k ∈ (Finset.range (2 * H + 1)).filter (fun k => k % d = r.val), g (-(H : ℤ) + k) := by
  classical
  have hmod (k : ℕ) : (((-(H : ℤ) + k : ℤ) : ZMod d) = r.val - (H : ZMod d)) ↔ k % d = r.val := by
    calc
      _ ↔ (k : ZMod d) = (r.val : ZMod d) := by push_cast; simp [sub_eq_add_neg, add_comm]
      _ ↔ _ := by
        rw [ZMod.natCast_eq_natCast_iff]
        change k % d = r.val % d ↔ _
        rw [Nat.mod_eq_of_lt r.isLt]
  symm
  refine Finset.sum_bij (fun (k : ℕ) _ => -(H : ℤ) + k) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hkT, hkr⟩ := Finset.mem_filter.mp hk
    have hlt := Finset.mem_range.mp hkT
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, (hmod k).mpr hkr⟩
  · intro k _ l _ he
    omega
  · intro z hz
    obtain ⟨hI, hr⟩ := Finset.mem_filter.mp hz
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
    let k := (z + H).toNat
    have hk : (k : ℤ) = z + H := Int.toNat_of_nonneg (by omega)
    have hrec : -(H : ℤ) + k = z := by omega
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (hmod k).mp ?_⟩, hrec⟩
    rwa [hrec]
  · intro _ _
    rfl

/-- The sum C₂ in equation (3.14) with q=c/d. -/
noncomputable def centeredCharacterMoment (q d H : ℕ) [NeZero q] [NeZero d] (w : ℤ → ℂ) : ℝ :=
  ∑ r : ZMod d, ∑ z : ZMod q × ZMod q,
    ‖∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h : ℤ => (h : ZMod d) = r),
      w h * (residueJacobi q ((z.1 * (h : ZMod q) + z.2) ^ 2 - 4) : ℂ)‖ ^ 4

theorem centeredCharacterMoment_eq (q d H : ℕ) [NeZero q] [NeZero d] (w : ℤ → ℂ) :
    centeredCharacterMoment q d H w = intervalResidueMoment q d (2 * H + 1) (-(H : ℤ)) w := by
  classical
  let e₀ : Fin d ≃ ZMod d :=
    { toFun := fun r => (r.val : ZMod d)
      invFun := fun z => ⟨z.val, ZMod.val_lt _⟩
      left_inv := fun r => Fin.ext (ZMod.val_natCast_of_lt r.isLt)
      right_inv := fun z => ZMod.natCast_zmod_val z }
  let e := e₀.trans (Equiv.addRight (-(H : ZMod d)))
  have he (r : Fin d) : e r = (r.val : ZMod d) - (H : ZMod d) := by
    change (r.val : ZMod d) + -(H : ZMod d) = _
    exact (sub_eq_add_neg _ _).symm
  let g (z : ZMod q × ZMod q) (h : ℤ) :=
    w h * (residueJacobi q ((z.1 * (h : ZMod q) + z.2) ^ 2 - 4) : ℂ)
  let V (r : ZMod d) := ∑ z : ZMod q × ZMod q,
    ‖∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h : ℤ => (h : ZMod d) = r), g z h‖ ^ 4
  calc
    _ = ∑ r : Fin d, V (e r) := (e.sum_comp V).symm
    _ = _ := by
      unfold intervalResidueMoment
      apply Finset.sum_congr rfl
      intro r _
      unfold V
      apply Finset.sum_congr rfl
      intro z _
      rw [he r]
      exact congrArg (fun x : ℂ => ‖x‖ ^ 4) (centered_class_sum d H r (g z))

/-- Proposition 4.5 for |w|≤1, with q=c/d. The displayed error factor is q^ε.
The two terms are d q² (H/d)² and d q (H/d)⁴. -/
theorem centered_character_fourth_moment {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q d H : ℕ) [NeZero q] [NeZero d],
      Squarefree q → (¬ 2 ∣ q) → d.Coprime q → d ≤ H → ∀ w : ℤ → ℂ,
      (∀ h ∈ Finset.Icc (-(H : ℤ)) H, ‖w h‖ ≤ 1) →
      centeredCharacterMoment q d H w ≤ C * (q : ℝ) ^ ε *
        (d * (q : ℝ) ^ 2 * ((H : ℝ) / d) ^ 2 + d * (q : ℝ) * ((H : ℝ) / d) ^ 4) := by
  obtain ⟨C, hC, hbound⟩ := interval_residue_moment_bound hε
  refine ⟨C * 256, by positivity, ?_⟩
  intro q d H _ _ hq ho hcop hdH w hw
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne _)
  have hd : 0 < (d : ℝ) := by exact_mod_cast hd0
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  let X : ℝ := (H : ℝ) / d
  let L : ℕ := (2 * H + 1) / d + 1
  have hXL : 1 ≤ X := (one_le_div hd).mpr (by exact_mod_cast hdH)
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast hd0.trans_le hdH
  have hL : (L : ℝ) ≤ 4 * X := by
    have hnum : ((2 * H + 1 : ℕ) : ℝ) ≤ 3 * H := by push_cast; linarith
    have hquot := (Nat.cast_div_le (m := 2 * H + 1) (n := d) (α := ℝ)).trans (div_le_div_of_nonneg_right hnum hd.le)
    dsimp only [L]
    push_cast
    dsimp only [X] at hXL ⊢
    rw [mul_div_assoc] at hquot
    linarith
  have hp : (q : ℝ) * (L : ℝ) ^ 2 + (L : ℝ) ^ 4 ≤ 256 * (q * X ^ 2 + X ^ 4) := by
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hL 2) hq0.le
    have h₄ := pow_le_pow_left₀ (Nat.cast_nonneg _) hL 4
    nlinarith [mul_nonneg hq0.le (sq_nonneg X)]
  have hweights (k : ℕ) (hk : k < 2 * H + 1) : ‖w (-(H : ℤ) + k)‖ ≤ 1 :=
    hw _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hb := hbound q hq ho d (2 * H + 1) hcop (-(H : ℤ)) w hweights
  rw [centeredCharacterMoment_eq]
  refine hb.trans ?_
  change (d : ℝ) * (C * (q : ℝ) ^ (1 + ε) * (q * (L : ℝ) ^ 2 + (L : ℝ) ^ 4)) ≤ _
  calc
    _ ≤ (d : ℝ) * (C * (q : ℝ) ^ (1 + ε) * (256 * (q * X ^ 2 + X ^ 4))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity)) hd.le
    _ = _ := by rw [Real.rpow_add hq0, Real.rpow_one]; dsimp only [X]; ring

end BlomerPascadiResearch

end

section

open scoped BigOperators

namespace BlomerPascadiResearch

/-- Fibers of the triple-to-coefficient map are counted with multiplicity. -/
def fiberCount {I U : Type*} [DecidableEq U] (s : Finset I) (k : I → U) (y : U) : ℕ :=
  (s.filter (fun i => k i = y)).card

theorem grouped_fourth_bound {I U : Type*} [Fintype U] [DecidableEq U]
    (s : Finset I) (k : I → U) (a : I → ℂ) (v : U → ℂ) (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) :
    ‖∑ i ∈ s, a i * v (k i)‖ ^ 4 ≤
      (s.card : ℝ) ^ 2 * (∑ y, (fiberCount s k y : ℝ) ^ 2) * ∑ y, ‖v y‖ ^ 4 := by
  classical
  have hnorm : ‖∑ i ∈ s, a i * v (k i)‖ ≤ ∑ i ∈ s, ‖v (k i)‖ := by
    apply (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i hi
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha i hi)
  have hfirst : (∑ i ∈ s, ‖v (k i)‖) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖v (k i)‖ ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖v (k i)‖)
  have hgroup : (∑ i ∈ s, ‖v (k i)‖ ^ 2) = ∑ y, (fiberCount s k y : ℝ) * ‖v y‖ ^ 2 := by
    simpa only [fiberCount, Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_fiberwise_of_maps_to' (s := s) (t := Finset.univ) (g := k)
        (fun _ _ => Finset.mem_univ _) (fun y => ‖v y‖ ^ 2)).symm
  have hsecond : (∑ i ∈ s, ‖v (k i)‖ ^ 2) ^ 2 ≤
      (∑ y, (fiberCount s k y : ℝ) ^ 2) * ∑ y, ‖v y‖ ^ 4 := by
    rw [hgroup]
    calc
      _ ≤ (∑ y, (fiberCount s k y : ℝ) ^ 2) * ∑ y, (‖v y‖ ^ 2) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y => (fiberCount s k y : ℝ)) (fun y => ‖v y‖ ^ 2)
      _ = _ := by
        congr 1
        exact Finset.sum_congr rfl fun y _ => by ring
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hfirst
  calc
    _ = (‖∑ i ∈ s, a i * v (k i)‖ ^ 2) ^ 2 := by ring
    _ ≤ ((s.card : ℝ) * ∑ i ∈ s, ‖v (k i)‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hsq 2
    _ = (s.card : ℝ) ^ 2 * (∑ i ∈ s, ‖v (k i)‖ ^ 2) ^ 2 := mul_pow _ _ _
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsecond (sq_nonneg _)

end BlomerPascadiResearch

end
