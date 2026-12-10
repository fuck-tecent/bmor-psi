import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.UniformTraceCollisions
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.PrimeScalarLevel

section

open scoped BigOperators

namespace BlomerPascadiResearch

/-- The nondegenerate four-step term when both shift intervals have radius H ≤ sqrt(dq).
The explicit factor d^9 is what makes the later sum over levels inexpensive. -/
theorem balanced_scalar_trace_fourth {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q d H : ℕ) [NeZero q] [NeZero d], Squarefree q →
      (¬ 2 ∣ q) → d.Coprime q → d ≤ H → H ^ 2 ≤ d * q →
      ∀ (γ : ZMod d), γ ^ 2 = 1 → ∀ (s : Finset (Triple d)),
      (∀ t ∈ s, admissibleTriple d H H γ t) →
      ∀ (a : Triple d → ℂ) (w : ℤ → ℂ), (∀ t ∈ s, ‖a t‖ ≤ 1) →
      (∀ h ∈ symmetricInterval H, ‖w h‖ ≤ 1) →
        (d : ℝ) ^ 9 * ‖traceClassSum q d H s a w‖ ^ 4 ≤
          C * ((d : ℝ) * q) ^ ε * (H : ℝ) ^ 11 * ((d : ℝ) * q) ^ 2 := by
  let δ := ε / 5
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨CA, hCA, hτ⟩ :=
    Conjectures.Goldbach.LinnikK3EhOnly.BundledOutside.LinnikK3Outside.MinorDivisorBounds.divisor_card_le_rpow hδ
  obtain ⟨CB, hCB, hcoll⟩ := scalar_trace_collision_uniform hδ
  obtain ⟨CT, hCT, hmom⟩ := centered_character_fourth_moment hδ
  refine ⟨(18 * CA) ^ 2 * (15 * CB * (2 : ℝ) ^ δ) * (2 * CT), by positivity, ?_⟩
  intro q d H _ _ hq ho hcop hdH hsq γ hγ s hs a w ha hw
  let c : ℝ := (d : ℝ) * q
  let A : ℝ := s.card
  let B := ∑ y, (fiberCount s (traceCoordinates q d) y : ℝ) ^ 2
  let T := centeredCharacterMoment q d H w
  have hdN := Nat.pos_of_ne_zero (NeZero.ne d)
  have hqN := Nat.pos_of_ne_zero (NeZero.ne q)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hdN
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqN
  have hd : 0 < (d : ℝ) := by positivity
  have hq' : 0 < (q : ℝ) := by positivity
  have hc : 0 < c := mul_pos hd hq'
  have hdc : (d : ℝ) ≤ c := le_mul_of_one_le_right hd.le hq1
  have hqc : (q : ℝ) ≤ c := le_mul_of_one_le_left hq'.le hd1
  have hdH' : (d : ℝ) ≤ H := by exact_mod_cast hdH
  have hH2 : (H : ℝ) ^ 2 ≤ c := by dsimp only [c]; exact_mod_cast hsq
  have hHq : (H : ℝ) ≤ q := by
    apply le_of_mul_le_mul_left (a := (d : ℝ)) _ hd
    exact (mul_le_mul_of_nonneg_right hdH' (Nat.cast_nonneg _)).trans (by simpa [sq] using hH2)
  have hA0 := scalar_triple_count d H H hdN hdH γ hγ s (fun t ht =>
    ⟨(hs t ht).1, (hs t ht).2.1, (hs t ht).2.2.1, (hs t ht).2.2.2.1⟩)
  have hA : A * (d : ℝ) ^ 2 ≤ (18 * CA) * c ^ δ * (H : ℝ) ^ 3 := by
    have hcast : A * (d : ℝ) ^ 2 ≤ 18 * (d.divisors.card : ℝ) * (H : ℝ) ^ 2 * H := by
      dsimp only [A]
      exact_mod_cast hA0
    have hτ' := (hτ d hdN).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hd.le hdc hδ.le) hCA.le)
    calc
      _ ≤ _ := hcast
      _ ≤ 18 * (CA * c ^ δ) * (H : ℝ) ^ 2 * H := by gcongr
      _ = _ := by ring
  have hB0 := hcoll q d H H hq hcop hdH (hdN.trans_le hdH) γ hγ s hs
  have hU : 1 + 4 * (H : ℝ) * H / c ≤ 5 := by
    have h : 4 * (H : ℝ) * H / c ≤ 4 := (div_le_iff₀ hc).mpr (by nlinarith)
    linarith
  have hW : 1 + 2 * (H : ℝ) / q ≤ 3 := by
    have h : 2 * (H : ℝ) / q ≤ 2 := (div_le_iff₀ hq').mpr (by linarith)
    linarith
  have hscale : (c * (2 * H * H)) ^ δ ≤ (2 : ℝ) ^ δ * c ^ (2 * δ) := by
    calc
      _ ≤ (2 * c ^ 2) ^ δ := by
        apply Real.rpow_le_rpow (by positivity) _ hδ.le
        nlinarith [mul_le_mul_of_nonneg_left hH2 hc.le]
      _ = _ := by
        rw [Real.mul_rpow (by norm_num) (sq_nonneg c), ← Real.rpow_natCast c 2,
          ← Real.rpow_mul hc.le]
        norm_num
  have hB : B * (d : ℝ) ^ 2 ≤ (15 * CB * (2 : ℝ) ^ δ) * c ^ (2 * δ) * (H : ℝ) ^ 3 := by
    change B * (d : ℝ) ^ 2 ≤ CB * (c * (2 * H * H)) ^ δ * (H : ℝ) ^ 2 * H *
      (1 + 4 * H * H / c) * (1 + 2 * H / (q : ℝ)) at hB0
    calc
      _ ≤ _ := hB0
      _ ≤ CB * ((2 : ℝ) ^ δ * c ^ (2 * δ)) * (H : ℝ) ^ 2 * H * 5 * 3 := by gcongr
      _ = _ := by ring
  have hT0 := hmom q d H hq ho hcop hdH w hw
  have hT : T * d ≤ (2 * CT) * c ^ δ * (q : ℝ) ^ 2 * (H : ℝ) ^ 2 := by
    have hcomp : (H : ℝ) ^ 2 ≤ q * (d : ℝ) ^ 2 := hH2.trans (by
      dsimp only [c]; nlinarith [mul_le_mul_of_nonneg_left hd1 (mul_nonneg hd.le hq'.le)])
    have hterms : ((d : ℝ) * (q : ℝ) ^ 2 * ((H : ℝ) / d) ^ 2 +
        d * (q : ℝ) * ((H : ℝ) / d) ^ 4) * d ≤ 2 * (q : ℝ) ^ 2 * (H : ℝ) ^ 2 := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hcomp (mul_nonneg hq'.le (sq_nonneg (H : ℝ)))]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right hT0 hd.le
      _ = (CT * (q : ℝ) ^ δ) * ((d * (q : ℝ) ^ 2 * ((H : ℝ) / d) ^ 2 +
          d * (q : ℝ) * ((H : ℝ) / d) ^ 4) * d) := by ring
      _ ≤ (CT * c ^ δ) * (2 * (q : ℝ) ^ 2 * (H : ℝ) ^ 2) := by
        gcongr
      _ = _ := by ring
  have hcombine : (c ^ δ) ^ 2 * c ^ (2 * δ) * c ^ δ = c ^ ε := by
    rw [← Real.rpow_natCast (c ^ δ) 2, ← Real.rpow_mul hc.le,
      ← Real.rpow_add hc, ← Real.rpow_add hc]
    congr 1
    dsimp only [δ]; push_cast; ring
  have htrace := traceClassSum_fourth (q := q) (d := d) (H := H) s a w ha
  have hBnon : 0 ≤ B := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hTnon : 0 ≤ T := by
    unfold T centeredCharacterMoment
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ (d : ℝ) ^ 9 * (A ^ 2 * B * T) := mul_le_mul_of_nonneg_left htrace (by positivity)
    _ = (A * (d : ℝ) ^ 2) ^ 2 * (B * (d : ℝ) ^ 2) * (T * d) * d ^ 2 := by ring
    _ ≤ ((18 * CA) * c ^ δ * (H : ℝ) ^ 3) ^ 2 *
        ((15 * CB * (2 : ℝ) ^ δ) * c ^ (2 * δ) * (H : ℝ) ^ 3) *
        ((2 * CT) * c ^ δ * (q : ℝ) ^ 2 * (H : ℝ) ^ 2) * d ^ 2 := by
      have hAnn : 0 ≤ A := Nat.cast_nonneg _
      gcongr
    _ = ((18 * CA) ^ 2 * (15 * CB * (2 : ℝ) ^ δ) * (2 * CT)) *
        ((c ^ δ) ^ 2 * c ^ (2 * δ) * c ^ δ) * (H : ℝ) ^ 11 * c ^ 2 := by dsimp only [c]; ring
    _ = _ := by rw [hcombine]

end BlomerPascadiResearch

end

section

open scoped BigOperators
open Matrix

namespace BlomerPascadiResearch

abbrev ShiftTriple := ℤ × ℤ × ℤ

def tripleBox (H : ℕ) : Finset ShiftTriple :=
  symmetricInterval H ×ˢ (symmetricInterval H ×ˢ symmetricInterval H)

def goodTripleBox (H : ℕ) : Finset ShiftTriple :=
  (tripleBox H).filter (fun t => t.2.1 ≠ 0 ∧ t.1 + t.2.2 ≠ 0)

def levelOneTriple (v : ShiftTriple) : Triple 1 := (![v.1, v.2.1, v.2.2], 0)

private theorem levelOneTriple_injective : Function.Injective levelOneTriple := by
  intro u v h
  exact Prod.ext (congrArg (fun t : Triple 1 => t.1 0) h)
    (Prod.ext (congrArg (fun t : Triple 1 => t.1 1) h) (congrArg (fun t : Triple 1 => t.1 2) h))

def traceArgument (t : ShiftTriple) (r : ℤ) : ℤ :=
  (t.1 * t.2.1 * t.2.2 - t.1 - t.2.2) * r + (2 - (t.1 + t.2.2) * t.2.1)

noncomputable def jacobiRowSum (q H : ℕ) (w : ℤ → ℂ) (t : ShiftTriple) : ℂ :=
  (w t.1 * w t.2.1 * w t.2.2) * ∑ r ∈ symmetricInterval H,
    w r * (residueJacobi q ((traceArgument t r : ZMod q) ^ 2 - 4) : ℂ)

theorem good_triples_at_level_one {H : ℕ} {t : ShiftTriple} (ht : t ∈ goodTripleBox H) :
    admissibleTriple 1 H H 1 (levelOneTriple t) := by
  obtain ⟨hbox, hy, hsum⟩ := Finset.mem_filter.mp ht
  obtain ⟨hx, hy', hz⟩ := by simpa only [tripleBox, Finset.mem_product] using hbox
  refine ⟨hx, Finset.mem_erase.mpr ⟨hy, hy'⟩, hz, ?_, hsum⟩
  exact ⟨Subsingleton.elim .., Subsingleton.elim .., Subsingleton.elim .., Subsingleton.elim ..⟩

/-- The exact nondegenerate row sum in the Jacobi discriminant expansion satisfies
the balanced fourth-moment bound at level one. -/
theorem good_jacobi_rows_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q H : ℕ) [NeZero q], Squarefree q → (¬ 2 ∣ q) →
      0 < H → H ^ 2 ≤ q → ∀ (w : ℤ → ℂ), (∀ h ∈ symmetricInterval H, ‖w h‖ ≤ 1) →
        ‖∑ t ∈ goodTripleBox H, jacobiRowSum q H w t‖ ^ 4 ≤
          C * (q : ℝ) ^ ε * (H : ℝ) ^ 11 * (q : ℝ) ^ 2 := by
  obtain ⟨C, hC, hest⟩ := balanced_scalar_trace_fourth hε
  refine ⟨C, hC, ?_⟩
  intro q H _ hq ho hH hHq w hw
  let s := (goodTripleBox H).image levelOneTriple
  let a (t : Triple 1) := w (t.1 0) * w (t.1 1) * w (t.1 2)
  have hs (t : Triple 1) (ht : t ∈ s) : admissibleTriple 1 H H 1 t := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
    exact good_triples_at_level_one hv
  have ha (t : Triple 1) (ht : t ∈ s) : ‖a t‖ ≤ 1 := by
    obtain ⟨hx, hy, hz, _, _⟩ := hs t ht
    have h0 := hw _ hx
    have h1 := hw _ (Finset.mem_erase.mp hy).2
    have h2 := hw _ hz
    simp only [a, norm_mul]
    calc
      _ ≤ (1 : ℝ) * 1 * 1 := by gcongr
      _ = 1 := by norm_num
  have hid : traceClassSum q 1 H s a w = ∑ t ∈ goodTripleBox H, jacobiRowSum q H w t := by
    rw [traceClassSum, Finset.sum_image levelOneTriple_injective.injOn]
    apply Finset.sum_congr rfl
    intro t _
    have hfilter : (Finset.Icc (-(H : ℤ)) H).filter
        (fun h : ℤ => (h : ZMod 1) = (levelOneTriple t).2) = symmetricInterval H := by
      ext h
      simp [symmetricInterval, Subsingleton.elim (h : ZMod 1) (levelOneTriple t).2]
    rw [hfilter]
    rfl
  have hb := hest q 1 H hq ho (by simp) hH (by simpa using hHq)
    (1 : ZMod 1) (by simp) s hs a w ha hw
  simpa only [hid, Nat.cast_one, one_pow, one_mul] using hb

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical
open Matrix

namespace BlomerPascadiResearch

def scalarWord (p : ℕ) (v : Quadruple) : Prop := scalarAt p 1 v ∨ scalarAt p (-1) v

theorem four_steps_scalar_iff (p : ℕ) [Fact p.Prime] (v : Quadruple) (γ : ZMod p) :
    (fourProjectiveSteps (F := ZMod p) v.1 v.2.1 v.2.2.1 v.2.2.2).val =
        γ • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) ↔ scalarAt p γ v := by
  rw [four_projective_steps_val]
  exact four_step_is_scalar γ (firstShifts v, v.2.2.2)

private theorem scalar_entries_iff {F : Type*} [Field F] (g : Matrix (Fin 2) (Fin 2) F)
    (hg : g.det = 1) :
    (g 1 0 = 0 ∧ g 1 1 = g 0 0 ∧ g 0 1 = 0) ↔
      g = (1 : F) • (1 : Matrix (Fin 2) (Fin 2) F) ∨ g = (-1 : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by
  constructor
  · rintro ⟨h10, h11, h01⟩
    have he : g = g 0 0 • (1 : Matrix (Fin 2) (Fin 2) F) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h10, h11, h01]
    have hsq : g 0 0 ^ 2 = 1 := by
      rw [Matrix.det_fin_two, h10, h11] at hg
      simpa [sq] using hg
    rcases sq_eq_one_iff.mp hsq with h | h <;> rw [h] at he
    · exact Or.inl he
    · exact Or.inr he
  · rintro (rfl | rfl) <;> simp

theorem prime_word_discriminant {p : ℕ} [Fact p.Prime] (ho : ¬ 2 ∣ p) (v : Quadruple) :
    projectiveReducedTrace (fourProjectiveSteps (F := ZMod p) v.1 v.2.1 v.2.2.1 v.2.2.2) =
      residueJacobi p ((traceArgument (v.1, v.2.1, v.2.2.1) v.2.2.2 : ZMod p) ^ 2 - 4) +
        (if scalarWord p v then (p : ℤ) else 0) := by
  classical
  let g := fourProjectiveSteps (F := ZMod p) v.1 v.2.1 v.2.2.1 v.2.2.2
  have hdetstep (x : ZMod p) : (stepMatrix x).det = 1 := by simp [stepMatrix, Matrix.det_fin_two_of]
  have hdet : g.val.det = 1 := by simp only [g, four_projective_steps_val, Matrix.det_mul, hdetstep, mul_one]
  have htrace : g.val.trace = (traceArgument (v.1, v.2.1, v.2.2.1) v.2.2.2 : ZMod p) := by
    simp only [g, four_projective_steps_val, trace_matrix_affine, traceArgument, Int.cast_sub,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  have hcond : (g.val 1 0 = 0 ∧ g.val 1 1 = g.val 0 0 ∧ g.val 0 1 = 0) ↔ scalarWord p v := by
    rw [scalar_entries_iff g.val hdet]
    exact or_congr (four_steps_scalar_iff p v 1) (four_steps_scalar_iff p v (-1))
  have hj (z : ZMod p) : residueJacobi p z = quadraticChar (ZMod p) z := by
    simp only [residueJacobi, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym,
      Int.cast_natCast, ZMod.natCast_zmod_val]
  change projectiveReducedTrace g = _
  have hp2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    rintro rfl
    exact ho (dvd_refl 2)
  rw [projective_reduced_trace hp2 g, if_congr hcond rfl rfl, ZMod.card, hj,
    ← htrace, hdet, mul_one]
  by_cases hv : scalarWord p v
  · obtain ⟨h10, h11, h01⟩ := hcond.mpr hv
    have he : g.val.trace ^ 2 - 4 = 0 := by
      rw [Matrix.trace_fin_two, h11]
      rw [Matrix.det_fin_two, h10, h11] at hdet
      linear_combination 4 * hdet
    simp [hv, he]
  · simp [hv]

theorem scalar_words_card {p H : ℕ} [Fact p.Prime] (hwidth : 2 * H < p) :
    ((shiftBox H).filter (scalarWord p)).card ≤ 4 * (symmetricInterval H).card := by
  classical
  let S (γ : ZMod p) := (shiftBox H).filter (scalarAt p γ)
  have hS (γ : ZMod p) (hγ : γ ^ 2 = 1) : (S γ).card ≤ 2 * (symmetricInterval H).card :=
    prime_scalar_level_count hwidth γ hγ _ (Finset.filter_subset ..) (fun _ h => (Finset.mem_filter.mp h).2)
  have hunion : (shiftBox H).filter (scalarWord p) = S 1 ∪ S (-1) := by
    ext t
    simp [S, scalarWord, and_or_left]
  rw [hunion]
  exact (Finset.card_union_le ..).trans ((Nat.add_le_add (hS 1 (by simp)) (hS (-1) (by simp))).trans (by omega))

end BlomerPascadiResearch

end
