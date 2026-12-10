import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.PrimeWordDiscriminant

section

open scoped Classical BigOperators

namespace BlomerPascadiResearch

def badTripleBox (H : ℕ) := (tripleBox H).filter (fun t => ¬ (t.2.1 ≠ 0 ∧ t.1 + t.2.2 ≠ 0))

theorem bad_triples_card (H : ℕ) : (badTripleBox H).card ≤ 2 * (symmetricInterval H).card ^ 2 := by
  classical
  let I := symmetricInterval H
  let e (v : ShiftTriple) : Bool × (ℤ × ℤ) := if v.2.1 = 0 then (true, v.1, v.2.2) else (false, v.1, v.2.1)
  have hmem {v : ShiftTriple} (hv : v ∈ badTripleBox H) : v.1 ∈ I ∧ v.2.1 ∈ I ∧ v.2.2 ∈ I := by
    simpa only [I, tripleBox, Finset.mem_product] using (Finset.mem_filter.mp hv).1
  calc
    _ ≤ ((Finset.univ : Finset Bool) ×ˢ (I ×ˢ I)).card := by
      apply Finset.card_le_card_of_injOn e
      · intro v hv
        obtain ⟨hx, hy, hz⟩ := hmem hv
        by_cases he : v.2.1 = 0 <;> simp [e, he, hx, hy, hz]
      · intro u hu v hv he
        have h1 := (Finset.mem_filter.mp hu).2
        have h2 := (Finset.mem_filter.mp hv).2
        by_cases hu0 : u.2.1 = 0 <;> by_cases hv0 : v.2.1 = 0 <;> simp [e, hu0, hv0] at he
        · exact Prod.ext he.1 (Prod.ext (hu0.trans hv0.symm) he.2)
        · exact Prod.ext he.1 (Prod.ext he.2 (by omega))
    _ = _ := by simp [I, pow_two]

theorem jacobi_norm_le (q : ℕ) (x : ZMod q) : ‖(residueJacobi q x : ℂ)‖ ≤ 1 := by
  unfold residueJacobi
  rcases jacobiSym.trichotomy (x.val : ℤ) q with h | h | h <;> rw [h] <;> norm_num

theorem triple_jacobi_remainder (q H : ℕ) (w : ℤ → ℂ) (hw : ∀ h ∈ symmetricInterval H, ‖w h‖ ≤ 1) :
    ‖∑ t ∈ badTripleBox H, jacobiRowSum q H w t‖ ≤ 2 * ((symmetricInterval H).card : ℝ) ^ 3 := by
  let I := symmetricInterval H
  have hrow (t : ShiftTriple) (ht : t ∈ badTripleBox H) : ‖jacobiRowSum q H w t‖ ≤ I.card := by
    have hmem : t.1 ∈ I ∧ t.2.1 ∈ I ∧ t.2.2 ∈ I := by
      simpa only [I, tripleBox, Finset.mem_product] using (Finset.mem_filter.mp ht).1
    let f (r : ℤ) := w r * (residueJacobi q ((traceArgument t r : ZMod q) ^ 2 - 4) : ℂ)
    have hsum : ‖∑ r ∈ I, f r‖ ≤ I.card := by
      have hn (r : ℤ) (hr : r ∈ I) : ‖f r‖ ≤ 1 := by
        change ‖w r * _‖ ≤ 1
        rw [norm_mul]
        simpa using mul_le_mul (hw r hr) (jacobi_norm_le q _) (norm_nonneg _) zero_le_one
      simpa using norm_sum_le_card_times I f 1 hn
    change ‖(w t.1 * w t.2.1 * w t.2.2) * ∑ r ∈ I, f r‖ ≤ _
    simp only [norm_mul]
    calc
      _ ≤ (1 : ℝ) * 1 * 1 * I.card := by
        apply mul_le_mul _ hsum (norm_nonneg _) (by positivity)
        exact mul_le_mul (mul_le_mul (hw _ hmem.1) (hw _ hmem.2.1) (norm_nonneg _) zero_le_one)
          (hw _ hmem.2.2) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hc : ((badTripleBox H).card : ℝ) ≤ 2 * (I.card : ℝ) ^ 2 := by exact_mod_cast bad_triples_card H
  calc
    _ ≤ (badTripleBox H).card * (I.card : ℝ) := norm_sum_le_card_times _ _ _ hrow
    _ ≤ (2 * (I.card : ℝ) ^ 2) * I.card := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
    _ = _ := by dsimp only [I]; ring

def quadrupleWeight (w : ℤ → ℂ) (v : Quadruple) : ℂ := w v.1 * w v.2.1 * w v.2.2.1 * w v.2.2.2

private theorem three_part_triangle (a b c : ℂ) : ‖(a + b) + c‖ ≤ (‖a‖ + ‖b‖) + ‖c‖ :=
  (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) (le_refl ‖c‖))

theorem prime_shift_main_error {p H : ℕ} [Fact p.Prime] (ho : ¬ 2 ∣ p) (hH : 0 < H) (hwidth : 2 * H < p) :
    ‖projectiveShiftMoment (ZMod p) H‖ ≤
      ‖∑ t ∈ goodTripleBox H, jacobiRowSum p H (normalizedBoxWeight H) t‖ +
      2 * ((symmetricInterval H).card : ℝ) ^ 3 + 4 * p * ((symmetricInterval H).card : ℝ) := by
  classical
  let I := symmetricInterval H
  let w := normalizedBoxWeight H
  let S := (shiftBox H).filter (scalarWord p)
  let J (v : Quadruple) := (residueJacobi p ((traceArgument (v.1, v.2.1, v.2.2.1) v.2.2.2 : ZMod p) ^ 2 - 4) : ℂ)
  let P (v : Quadruple) := (projectiveReducedTrace (fourProjectiveSteps (F := ZMod p)
    v.1 v.2.1 v.2.2.1 v.2.2.2) : ℂ)
  have he (v : Quadruple) : P v = J v + if scalarWord p v then (p : ℂ) else 0 := by
    dsimp only [P, J]; rw [prime_word_discriminant ho v]
    push_cast; rfl
  have hsplit : projectiveShiftMoment (ZMod p) H = (∑ t ∈ tripleBox H, jacobiRowSum p H w t) +
      (p : ℂ) * ∑ t ∈ S, quadrupleWeight w t := by
    change (∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ r ∈ I, quadrupleWeight w (i,j,k,r) * P (i,j,k,r)) = _
    have hprod : (∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ r ∈ I, quadrupleWeight w (i,j,k,r) * P (i,j,k,r)) =
        ∑ t ∈ shiftBox H, quadrupleWeight w t * P t := by simp only [shiftBox, I, Finset.sum_product]
    rw [hprod]
    simp_rw [he, mul_add]
    rw [Finset.sum_add_distrib]
    congr 1
    · simp only [shiftBox, tripleBox, jacobiRowSum, Finset.sum_product, Finset.mul_sum, J, quadrupleWeight, mul_assoc]
    · rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : scalarWord p t <;> simp [h, mul_comm]
  have hw (t : Quadruple) : ‖quadrupleWeight w t‖ ≤ 1 := by
    simp only [quadrupleWeight, norm_mul]
    calc
      _ ≤ (1 : ℝ) * 1 * 1 * 1 := by gcongr <;> exact box_weight_le_one hH _
      _ = _ := by norm_num
  have hS : ‖∑ t ∈ S, quadrupleWeight w t‖ ≤ 4 * (I.card : ℝ) := by
    have hb : ‖∑ t ∈ S, quadrupleWeight w t‖ ≤ (S.card : ℝ) := by
      simpa using norm_sum_le_card_times S _ 1 (fun t _ => hw t)
    exact hb.trans (by exact_mod_cast scalar_words_card hwidth)
  have hmain := (Finset.sum_filter_add_sum_filter_not (tripleBox H)
    (fun t => t.2.1 ≠ 0 ∧ t.1 + t.2.2 ≠ 0) (jacobiRowSum p H w)).symm
  have hdecomp : projectiveShiftMoment (ZMod p) H = ((∑ t ∈ goodTripleBox H, jacobiRowSum p H w t) +
      ∑ t ∈ badTripleBox H, jacobiRowSum p H w t) + (p : ℂ) * ∑ t ∈ S, quadrupleWeight w t :=
    hsplit.trans (congrArg (fun z : ℂ => z + (p : ℂ) * ∑ t ∈ S, quadrupleWeight w t) hmain)
  calc
    _ = _ := congrArg norm hdecomp
    _ ≤ (‖∑ t ∈ goodTripleBox H, jacobiRowSum p H w t‖ +
        ‖∑ t ∈ badTripleBox H, jacobiRowSum p H w t‖) + ‖(p : ℂ) * ∑ t ∈ S, quadrupleWeight w t‖ :=
      three_part_triangle (∑ t ∈ goodTripleBox H, jacobiRowSum p H w t)
        (∑ t ∈ badTripleBox H, jacobiRowSum p H w t) ((p : ℂ) * ∑ t ∈ S, quadrupleWeight w t)
    _ ≤ _ := by
      rw [norm_mul, Complex.norm_natCast]
      have hbad := triple_jacobi_remainder p H w (fun t _ => box_weight_le_one hH t)
      have hex := mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg p)
      dsimp only [w, I] at hbad hex ⊢
      linarith

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical

namespace BlomerPascadiResearch

theorem scalar_coordinates_necessary {d : ℕ} {γ : ZMod d} (hγ : γ ^ 2 = 1)
    {v : Quadruple} (h : scalarAt d γ v) :
    (v.1 : ZMod d) * v.2.1 = 1 - γ ∧
    (v.2.2.1 : ZMod d) = -γ * v.1 ∧ (v.2.2.2 : ZMod d) = -γ * v.2.1 := by
  change (v.1 : ZMod d) * v.2.1 - 1 = -γ ∧ (v.2.1 : ZMod d) * v.2.2.1 - 1 = -γ ∧
     (v.1 : ZMod d) * v.2.1 * v.2.2.1 - v.1 - v.2.2.1 = 0 ∧ (v.2.1 : ZMod d) = -γ * v.2.2.2 at h
  obtain ⟨hxy, hyz, hxz, hr⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · linear_combination hxy
  · linear_combination (v.1 : ZMod d) * hyz - hxz
  · linear_combination γ * hr - (v.2.2.2 : ZMod d) * hγ

theorem fixed_class_size (d H : ℕ) (r : ZMod d) :
    ((symmetricInterval H).filter (fun x : ℤ => (x : ZMod d) = r)).card ≤ 2 * H / d + 1 := by
  apply same_class_card d H _ (Finset.filter_subset ..)
  intro x hx y hy
  exact (ZMod.intCast_eq_intCast_iff ..).mp ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)

theorem level_degenerate_count (d H : ℕ) (γ : ZMod d) (hγ : γ ^ 2 = 1) (s : Finset Quadruple)
    (hs : ∀ v ∈ s, v ∈ shiftBox H ∧ (v.2.1 = 0 ∨ v.1 + v.2.2.1 = 0) ∧ scalarAt d γ v) :
    s.card ≤ 2 * (symmetricInterval H).card ^ 2 * (2 * H / d + 1) := by
  let I := symmetricInterval H
  let S := badTripleBox H
  let f (v : Quadruple) : ShiftTriple := (v.1, v.2.1, v.2.2.1)
  let R (v : ShiftTriple) := I.filter (fun r : ℤ => (r : ZMod d) = -γ * (v.2.1 : ZMod d))
  let e (v : Quadruple) : Σ _ : ShiftTriple, ℤ := ⟨f v, v.2.2.2⟩
  have hm {v : Quadruple} (hv : v ∈ s) : f v ∈ S ∧ v.2.2.2 ∈ R (f v) := by
    obtain ⟨hi, hbad, hsc⟩ := hs v hv
    obtain ⟨hx, hy, hz, hr⟩ := by simpa only [shiftBox, Finset.mem_product] using hi
    constructor
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_product.mpr ⟨hy, hz⟩⟩, ?_⟩
      change ¬ (v.2.1 ≠ 0 ∧ v.1 + v.2.2.1 ≠ 0)
      tauto
    · exact Finset.mem_filter.mpr ⟨hr, (scalar_coordinates_necessary hγ hsc).2.2⟩
  have hc : s.card ≤ (S.sigma R).card := by
    apply Finset.card_le_card_of_injOn e (fun _ hv => Finset.mem_sigma.mpr (hm hv))
    intro u _ v _ he
    have hf : f u = f v := congrArg Sigma.fst he
    have hr := congrArg (fun z : Σ _ : ShiftTriple, ℤ => z.2) he
    exact Prod.ext (congrArg (fun t : ShiftTriple => t.1) hf) (Prod.ext (congrArg (fun t : ShiftTriple => t.2.1) hf)
      (Prod.ext (congrArg (fun t : ShiftTriple => t.2.2) hf) hr))
  calc
    _ ≤ _ := hc
    _ = ∑ v ∈ S, (R v).card := Finset.card_sigma _ _
    _ ≤ ∑ _v ∈ S, (2 * H / d + 1) := Finset.sum_le_sum fun v _ => fixed_class_size d H _
    _ = S.card * (2 * H / d + 1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (bad_triples_card H)

end BlomerPascadiResearch

end

section

open scoped BigOperators

namespace BlomerPascadiResearch

theorem centered_interval_card (H : ℕ) : (symmetricInterval H).card = 2 * H + 1 := by
  rw [symmetricInterval, Int.card_Icc]
  omega

/-- At the square-root scale, the four-shift trace has exponent 15/8 for
every odd prime, up to an arbitrarily small power. -/
theorem prime_shift_moment_exponent {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p H : ℕ) [Fact p.Prime], (¬ 2 ∣ p) → 0 < H →
      H ^ 2 ≤ p → 2 * H < p →
      ‖projectiveShiftMoment (ZMod p) H‖ ≤ C * (p : ℝ) ^ (15 / 8 + η) := by
  obtain ⟨C, hC, hrows⟩ := good_jacobi_rows_bound (show 0 < 4 * η by positivity)
  let D := max 1 C
  have hD : 1 ≤ D := le_max_left _ _
  have hCD : C ≤ D ^ 4 := (le_max_right _ _).trans (le_self_pow₀ hD (by decide : (4 : ℕ) ≠ 0))
  refine ⟨D + 66, by linarith, ?_⟩
  intro p H hp ho hH hs hw
  let R : ℝ := (p : ℝ) ^ (15 / 8 + η)
  let U : ℝ := (p : ℝ) ^ (1 / 2 : ℝ)
  let I := symmetricInterval H
  let S := ∑ t ∈ goodTripleBox H, jacobiRowSum p H (normalizedBoxWeight H) t
  have hpp : Nat.Prime p := hp.out
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.pos
  have hR : 0 ≤ R := Real.rpow_nonneg hp0.le _
  have hU : 0 ≤ U := Real.rpow_nonneg hp0.le _
  have hHU : (H : ℝ) ≤ U := by
    dsimp only [U]; rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast hs)
  have hI : (I.card : ℝ) ≤ 3 * H := by
    dsimp only [I]; rw [centered_interval_card]; push_cast
    linarith [show (1 : ℝ) ≤ H by exact_mod_cast hH]
  have hrow := hrows p H hpp.squarefree ho hH hs (normalizedBoxWeight H) (fun i _ => box_weight_le_one hH i)
  have hexp : (p : ℝ) ^ (4 * η) * U ^ 11 * (p : ℝ) ^ 2 = R ^ 4 := by
    dsimp only [U, R]
    rw [← Real.rpow_mul_natCast hp0.le (1 / 2) 11, ← Real.rpow_natCast (p : ℝ) 2,
      ← Real.rpow_add hp0, ← Real.rpow_add hp0, ← Real.rpow_mul_natCast hp0.le (15 / 8 + η) 4]
    congr 1
    push_cast; ring
  have hgood : ‖S‖ ≤ D * R := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (mul_nonneg (by linarith) hR)
    calc
      _ ≤ _ := hrow
      _ ≤ D ^ 4 * (p : ℝ) ^ (4 * η) * U ^ 11 * (p : ℝ) ^ 2 := by gcongr
      _ = (D * R) ^ 4 := by rw [mul_pow, ← hexp]; ring
  have hthree : U ^ 3 = (p : ℝ) ^ (3 / 2 : ℝ) := by
    dsimp only [U]; rw [← Real.rpow_mul_natCast hp0.le]; norm_num
  have hpU : (p : ℝ) * U = (p : ℝ) ^ (3 / 2 : ℝ) := by
    dsimp only [U]
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp0, Real.rpow_one]
  have hupper : (p : ℝ) ^ (3 / 2 : ℝ) ≤ R := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hHcube : (H : ℝ) ^ 3 ≤ R := (pow_le_pow_left₀ (Nat.cast_nonneg _) hHU 3).trans (hthree.trans_le hupper)
  have hpH : (p : ℝ) * H ≤ R := (mul_le_mul_of_nonneg_left hHU hp0.le).trans (hpU.trans_le hupper)
  have hcub := pow_le_pow_left₀ (Nat.cast_nonneg _) hI 3
  have hlin := mul_le_mul_of_nonneg_left hI hp0.le
  have htot := prime_shift_main_error ho hH hw
  change ‖projectiveShiftMoment (ZMod p) H‖ ≤ ‖S‖ + 2 * (I.card : ℝ) ^ 3 + 4 * p * I.card at htot
  change _ ≤ (D + 66) * R
  nlinarith

end BlomerPascadiResearch

end
