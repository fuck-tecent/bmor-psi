import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriFiber
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriPoisson

/- TriPhaseLink -/
section

/-! Move the exceptional factor from the shift to the coefficient, and
choose the representatives used in the two completed sums. -/

namespace Tri
noncomputable section

theorem phaseOne_peel (A s t n y E j : ℕ) (h : ℤ) :
    phaseOne A s t n y (E*j) h = phaseOne (A*E) s t n y j h := by
  by_cases hc : 0 < n*t
  · let : NeZero (n*t) := ⟨hc.ne'⟩
    rw [phaseOne_eq, phaseOne_eq]
    congr 1
    push_cast
    ring
  · simp only [phaseOne, dite_eq_right hc]

theorem phase_residue {n y q f : ℕ} (r : ℕ) (he : n = y + q*f) :
    (n:ZMod r) - (q:ZMod r) * (f:ZMod r) = (y:ZMod r) := by
  rw [he, Nat.cast_add, Nat.cast_mul, add_sub_cancel_right]

theorem phaseOne_mod {n y q f : ℕ} (A s t : ℕ) (h : ℤ) (he : n = y + q*f) :
    phaseOne A s t n y f h =
      phaseOne A s t n ((n:ZMod (n*t)) - (q:ZMod (n*t)) * f).val f h := by
  by_cases hc : 0 < n*t
  · let : NeZero (n*t) := ⟨hc.ne'⟩
    rw [phaseOne_eq, phaseOne_eq, ZMod.natCast_zmod_val, phase_residue _ he]
  · simp only [phaseOne, dite_eq_right hc]

theorem phaseOne_peel_mod {n y q E j : ℕ} (A s t : ℕ) (h : ℤ)
    (he : n = y + q*(E*j)) :
    phaseOne A s t n y (E*j) h =
      phaseOne (A*E) s t n ((n:ZMod (n*t)) - ((q*E:ℕ):ZMod (n*t)) * j).val j h := by
  rw [phaseOne_peel]
  exact phaseOne_mod (q:=q*E) _ _ _ _ (by rw [mul_assoc]; exact he)

theorem phaseP_mod {v w q j : ℕ} (A s t p : ℕ) (h : ℤ) (he : v = w + q*j) :
    phaseP A q s t p v w j h =
      phaseP A q s t p v ((v:ZMod (v*t)) - (q:ZMod (v*t)) * j).val j h := by
  by_cases hc : 0 < v*t
  · by_cases hp : 0 < p
    · let : NeZero (v*t) := ⟨hc.ne'⟩
      let : NeZero p := ⟨hp.ne'⟩
      rw [phaseP_eq, phaseP_eq, ZMod.natCast_zmod_val, phase_residue _ he]
    · simp only [phaseP, dite_eq_left hc, dite_eq_right hp]
  · simp only [phaseP, dite_eq_right hc]

theorem phase_divisor_val {d r : ℕ} [NeZero r] (hd : d ∣ r) (q : ℕ) :
    ((q:ZMod r).val : ZMod d) = q := by
  rw [ZMod.natCast_val, ZMod.cast_natCast hd]

theorem phaseP_complete {v w q j : ℕ} (A s t p : ℕ) (h : ℤ) (he : v = w + q*j) :
    phaseP A q s t p v w j h =
      let a := (q:ZMod (p*(v*t))).val
      phaseP A a s t p v ((v:ZMod (v*t)) - (a:ZMod (v*t)) * j).val j h := by
  dsimp only
  by_cases hc : 0 < v*t
  · by_cases hp : 0 < p
    · let : NeZero (v*t) := ⟨hc.ne'⟩
      let : NeZero p := ⟨hp.ne'⟩
      rw [phaseP_mod A s t p h he, phaseP_eq, phaseP_eq,
        phase_divisor_val (dvd_mul_right p (v*t)), phase_divisor_val (dvd_mul_left (v*t) p)]
    · simp only [phaseP, dite_eq_left hc, dite_eq_right hp]
  · simp only [phaseP, dite_eq_right hc]

end
end Tri

end

/- TriPhaseOscVal -/
section

/-! Periodicity of the cut-off phase in the second dispersion. -/

namespace Tri
noncomputable section

theorem osc_val (A q s t p v j : ℕ) (h : ℤ) :
    osc A (q:ZMod (p*(v*t))).val s t p v j h = osc A q s t p v j h := by
  classical
  by_cases hc : 0 < v*t
  · by_cases hp : 0 < p
    · let : NeZero (v*t) := ⟨hc.ne'⟩
      let : NeZero p := ⟨hp.ne'⟩
      simp only [osc, goodQ, phaseP_eq, phase_divisor_val (dvd_mul_right p (v*t)),
        phase_divisor_val (dvd_mul_left (v*t) p)]
    · simp only [osc, phaseP, dite_eq_left hc, dite_eq_right hp, ite_self]
  · simp only [osc, phaseP, dite_eq_right hc, ite_self]

end
end Tri

end

/- TriEntry -/
section

/-! Second completion of a single matrix entry. The full period is used
also when the exceptional factor equals one. -/

open Finset Filter
noncomputable section
namespace Tri

private theorem entry_sizes {x D Q U E p t j v : ℕ} (hx : 8 ≤ (x:ℝ))
    (hL : 8 ≤ (x:ℝ)^(0.0000005:ℝ))
    (hc : Cluster x D Q U E p t j) (hv : v ∈ vs U p t j) :
    1 ≤ (E:ℝ)*Q ∧ (E:ℝ)*Q ≤ (x:ℝ)^2 ∧ ((p*(v*t):ℕ):ℝ) ≤ (x:ℝ)^2 ∧
    (x:ℝ)^(0.0000005:ℝ) * ((p*(v*t):ℕ):ℝ) / ((E:ℝ)*Q) ≤ L x * F Q U * D / E := by
  have hx1 : 1 ≤ (x:ℝ) := by linarith
  have hxp : 0 < (x:ℝ) := zero_lt_one.trans_le hx1
  have hq : 0 < (Q:ℝ) := Nat.cast_pos.mpr hc.hq
  have hE : 0 < (E:ℝ) := Nat.cast_pos.mpr hc.he
  have hR : 1 ≤ (E:ℝ)*Q := by exact_mod_cast Nat.mul_pos hc.he hc.hq
  have hU : (E:ℝ)*Q ≤ U := by
    have hp : 1 ≤ (p:ℝ) := by exact_mod_cast hc.hp
    have hj : 1 ≤ (j:ℝ) := by exact_mod_cast hc.hj
    apply (le_div_iff₀ hq).mp
    exact (le_mul_of_one_le_right hE.le hp).trans
      ((le_mul_of_one_le_right (by positivity) hj).trans hc.size)
  have hUs : (U:ℝ) ≤ (x:ℝ)^2 := by
    apply hc.uhi.trans
    rw [← Real.rpow_natCast (x:ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hpv : (p:ℝ)*v ≤ 4*U := by
    suffices p*v ≤ 4*U by exact_mod_cast this
    obtain ⟨hv, h⟩ := mem_filter.mp hv
    rcases h with h | h
    · rw [h,one_mul]
      exact (mem_Icc.mp hv).2
    · exact h.2.1.le.trans (by omega)
  have ht : (t:ℝ) ≤ 2*D := by
    exact_mod_cast (mem_Ico.mp (mem_filter.mp hc.ht).1).2.le
  have hc' : ((p*(v*t):ℕ):ℝ) ≤ 8*U*D := by
    push_cast
    rw [← mul_assoc]
    calc
      _ ≤ 4*(U:ℝ) * (2*D) := by gcongr
      _ = _ := by ring
  refine ⟨hR, hU.trans hUs, hc'.trans ?_, ?_⟩
  · have hud : (U:ℝ)*D ≤ x := by
      calc
        _ ≤ (x:ℝ)^(0.435:ℝ) * (x:ℝ)^(0.151:ℝ) :=
          mul_le_mul hc.uhi hc.dhi (by positivity) (by positivity)
        _ = (x:ℝ)^((0.435:ℝ) + 0.151) := (Real.rpow_add hxp _ _).symm
        _ ≤ (x:ℝ)^((1:ℝ)) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        _ = _ := Real.rpow_one _
    rw [mul_assoc, sq]
    exact mul_le_mul hx hud (by positivity) hxp.le
  · have hl : 8*(x:ℝ)^(0.0000005:ℝ) ≤ L x := by
      calc
        _ ≤ (x:ℝ)^(0.0000005:ℝ) * (x:ℝ)^(0.0000005:ℝ) :=
          mul_le_mul_of_nonneg_right hL (by positivity)
        _ = _ := by rw [← Real.rpow_add hxp]; norm_num [L]
    calc
      _ ≤ (x:ℝ)^(0.0000005:ℝ) * (8*U*D) / ((E:ℝ)*Q) := by gcongr
      _ = (8*(x:ℝ)^(0.0000005:ℝ))*F Q U * D / E := by unfold F; ring
      _ ≤ _ := by unfold F; gcongr

private def entry_test (A s s' t p v j : ℕ) (h h' : ℤ) (z : ZMod (p*(v*t))) : ℂ :=
  osc A z.val s t p v j h * star (osc A z.val s' t p v j h')

private theorem entry_test_bound (A s s' t p v j : ℕ) [NeZero p] [NeZero (v*t)]
    (h h' : ℤ) (z : ZMod (p*(v*t))) : ‖entry_test A s s' t p v j h h' z‖ ≤ 1 := by
  classical
  by_cases hz : goodQ z.val p t v j <;> simp [entry_test, osc, hz, phaseP_eq]

private theorem entry_transform (A s s' t p v j : ℕ) [NeZero p] [NeZero (v*t)]
    (h h' m : ℤ) :
    (∑ z : ZMod (p*(v*t)), ZMod.stdAddChar ((m : ZMod (p*(v*t))) * z) *
      entry_test A s s' t p v j h h' z) = completeP A s s' t p v j h h' m := by
  classical
  rw [completeP_eq]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : goodQ z.val p t v j
  · simp only [entry_test, osc, ite_eq_left hz]
    unfold goodQ at hz
    rw [ite_eq_left hz]
  · simp only [entry_test, osc, ite_eq_right hz, zero_mul]
    unfold goodQ at hz
    rw [ite_eq_right hz]

private theorem entry_terms (x D Q U E p t j v s s' : ℕ) (h h' : ℤ) :
    ((E:ℂ)*Q) * (term x Q U E p t j v s s' h h' 0 +
        ∑ m ∈ ks x D Q U E, term x Q U E p t j v s s' h h' m) =
      Wc ((p:ℝ)*v/U) *
        ((((E:ℝ)*Q / ((p*(v*t):ℕ):ℝ) : ℝ) : ℂ) *
          ∑ m ∈ Icc (-(⌊L x * F Q U * D / E⌋₊:ℤ)) (⌊L x * F Q U * D / E⌋₊:ℤ),
            Wh ((m:ℝ) * ((E:ℝ)*Q) / ((p*(v*t):ℕ):ℝ)) *
            completeP (E*(2*x)) s s' t p v j h h' m) := by
  have hz : (0:ℤ) ∈ Icc (-(⌊L x * F Q U * D / E⌋₊:ℤ)) (⌊L x * F Q U * D / E⌋₊:ℤ) :=
    mem_Icc.mpr ⟨neg_nonpos.mpr (by positivity), by positivity⟩
  rw [ks, Slope.freq, add_sum_erase _ _ hz, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [term]
  push_cast
  rw [show (m:ℝ)*E*Q/((p:ℝ)*v*t) = (m:ℝ)*(E*Q)/(p*(v*t)) by ring]
  ring

/-- Matrix entries in the second dispersion, with the zero mode separated. -/
theorem entry_poisson :
    ∀ᶠ x : ℕ in atTop, ∀ {D Q U E p t j v s s' : ℕ} {h h' : ℤ},
      Cluster x D Q U E p t j → v ∈ vs U p t j →
      ‖Wc ((p:ℝ)*v/U) * entry x Q E p t j v s s' h h' -
        ((E:ℂ)*Q) * (term x Q U E p t j v s s' h h' 0 +
          ∑ m ∈ ks x D Q U E, term x Q U E p t j v s s' h h' m)‖ ≤ (x:ℝ)^(-15:ℝ) := by
  have hlarge : ∀ᶠ x : ℕ in atTop, 8 ≤ (x:ℝ)^(0.0000005:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.0000005)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 8)
  filter_upwards [poisson_trunc, hlarge, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (8:ℝ))] with x htr hL hx
  intro D Q U E p t j v s s' h h' hc hv
  obtain ⟨hR,hu,hc',hJ⟩ := entry_sizes hx hL hc hv
  have hvp : 0 < v := (mem_Icc.mp (mem_filter.mp hv).1).1
  have htp : 0 < t := (mem_filter.mp hc.ht).2.1.pos
  let : NeZero p := ⟨hc.hp.ne'⟩
  let : NeZero (v*t) := ⟨(mul_pos hvp htp).ne'⟩
  have he := htr (p*(v*t)) _ _ hR hu hc' hJ (entry_test (E*(2*x)) s s' t p v j h h')
    (entry_test_bound _ _ _ _ _ _ _ _ _)
  simp only [entry_transform] at he
  rw [entry_terms, ← mul_sub, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (Wc_norm_le _)).trans ?_
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (x:ℝ))
    (by norm_num : (-20:ℝ) ≤ -15))
  simpa only [entry, wide, entry_test, osc_val, mul_assoc] using he

end Tri
end

end
