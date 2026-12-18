import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Rosser

namespace SignedDebit
open Filter Finset MidpointRows MidpointWindow MidpointSeed MidpointWorkbench MidpointDebit
open scoped Classical
noncomputable section

def rowLevel (D r t : ℕ) := D / marked r t

def rosser (N D r t : ℕ) :=
  let L := rowLevel D r t
  if r = t then liftWeight N (marked r t) L (baseCut N r) (upperRosserSetWeight L)
  else liftWeight N (marked r t) L (aCut N r) (lowerRosserSetWeight L)

theorem active_bounds {N q r : ℕ} [Fact q.Prime] (hN : 2 ≤ N) (hr : r ∈ active N q) :
    r.Prime ∧ (N:ℝ)^x₀ ≤ (r:ℝ) ∧ (r:ℝ) ≤ (N:ℝ)^(186/1000:ℝ) := by
  have hx : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  obtain ⟨_,hp,hl,hh⟩ := mem_filter.mp hr
  refine ⟨hp,hl,?_⟩
  rcases hh with h|h
  · exact h.le.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num [k]))
  · exact h.2.le.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num [yStar]))

theorem inner_bounds {N r t : ℕ} (hN : 2 ≤ N) (ht : t ∈ inner N r) :
    modified N r ∧ r ≠ t ∧ t.Prime ∧ aCut N r ≤ (t:ℝ) ∧
    (t:ℝ) ≤ (N:ℝ)^(98/1000:ℝ) ∧ aCut N r ≤ (N:ℝ)^(85/1000:ℝ) := by
  have hx : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  unfold inner at ht
  split at ht
  · rename_i hm
    obtain ⟨hne,h⟩ := mem_erase.mp ht
    obtain ⟨_,hp,hl,hu⟩ := mem_filter.mp h
    have hh := hm.1
    unfold x₀ at hh
    refine ⟨hm,Ne.symm hne,hp,hl,hu.le.trans ?_,?_⟩
    · apply Real.rpow_le_rpow_of_exponent_le hx
      unfold c z
      linarith
    · apply Real.rpow_le_rpow_of_exponent_le hx
      unfold c u
      linarith
  · simp at ht

theorem level_ready (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ 2 ≤ (N:ℝ)^cutoff ∧
      2*(N:ℝ)^(369/1000:ℝ) ≤ seedLevel B N := by
  filter_upwards [eventually_ge_atTop (2:ℕ),
    ((tendsto_rpow_atTop (show 0 < cutoff by norm_num [cutoff])).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 2,
    ((tendsto_rpow_atTop (show (0:ℝ) < 1/1000 by norm_num)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 2,
    seedLevel_covers B (37/100) (by norm_num [c]) (by norm_num)] with N hN ha hb hc
  have hn : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  change 2 ≤ (N:ℝ)^(1/1000:ℝ) at hb
  refine ⟨hN,ha,?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hn.le (369/1000:ℝ)))
  rw [← Real.rpow_add hn, show (1/1000+369/1000:ℝ) = 37/100 by norm_num]
  exact hc

theorem ready_params {N D r t : ℕ} {X : ℝ} (ha : 2 ≤ (N:ℝ)^cutoff)
    (hd : 2*(N:ℝ)^(369/1000:ℝ) ≤ D) (hr : r.Prime) (ht : t.Prime)
    (hx : (N:ℝ)^cutoff ≤ X) (hl : X ≤ r) (hu : X ≤ t)
    (hb : (marked r t:ℝ)*X ≤ (N:ℝ)^(369/1000:ℝ)) :
    Parameters N D (rowLevel D r t) r t X := by
  have hp : 0 < marked r t := by
    unfold marked
    split
    · exact hr.pos
    · exact Nat.mul_pos hr.pos ht.pos
  have h2 : 2 ≤ X := ha.trans hx
  have hceil : ⌈X⌉₊ ≤ rowLevel D r t := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    have hceil : (⌈X⌉₊:ℝ) ≤ 2*X := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ X)]
    have hc := mul_le_mul_of_nonneg_right hceil (Nat.cast_nonneg (α := ℝ) (marked r t))
    exact_mod_cast (show (⌈X⌉₊:ℝ) * (marked r t:ℝ) ≤ D by linarith only [hc,hb,hd])
  have hs := (Nat.le_ceil X).trans (Nat.cast_le.mpr hceil)
  have hL : 2 ≤ rowLevel D r t := by exact_mod_cast h2.trans hs
  refine ⟨hr,ht,hx,hl,hu,hs,hL,?_⟩
  rw [mul_comm]
  exact Nat.div_mul_le_self _ _

theorem params {N q D : ℕ} [Fact q.Prime] (hN : 2 ≤ N) (ha : 2 ≤ (N:ℝ)^cutoff)
    (hd : 2*(N:ℝ)^(369/1000:ℝ) ≤ D) {r : ℕ} (hr : r ∈ active N q) :
    Parameters N D (rowLevel D r r) r r (baseCut N r) ∧
    ∀ t ∈ inner N r, Parameters N D (rowLevel D r t) r t (aCut N r) := by
  obtain ⟨hp,hl,hu⟩ := active_bounds hN hr
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hn' : 0 < (N:ℝ) := by linarith
  have h₁ : (N:ℝ)^cutoff ≤ (N:ℝ)^x₀ := Real.rpow_le_rpow_of_exponent_le hn.le
    (by norm_num [cutoff,x₀])
  have h₂ : (N:ℝ)^x₀ ≤ (N:ℝ)^k := Real.rpow_le_rpow_of_exponent_le hn.le
    (by norm_num [x₀,k])
  constructor
  · have hcut : (N:ℝ)^cutoff ≤ baseCut N r ∧ baseCut N r ≤ (r:ℝ) ∧
        baseCut N r ≤ (N:ℝ)^k := by
      unfold baseCut
      split
      · obtain ⟨h,h'⟩ := modified_cuts hN ‹_›
        exact ⟨h,h'.trans hl,h'.trans h₂⟩
      · exact ⟨le_min (h₁.trans hl) (h₁.trans h₂),min_le_left _ _,min_le_right _ _⟩
    apply ready_params ha hd hp hp hcut.1 hcut.2.1 hcut.2.1
    simp only [marked,ite_true]
    have hh := mul_le_mul hu hcut.2.2 (hcut.1.trans' (by positivity)) (by positivity)
    rw [← Real.rpow_add hn'] at hh
    exact hh.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by norm_num [k]))
  · intro t ht
    obtain ⟨hm,hne,htp,hlo,hup,hw⟩ := inner_bounds hN ht
    obtain ⟨ha',hr'⟩ := modified_cuts hN hm
    apply ready_params ha hd hp htp ha' (hr'.trans hl) hlo
    rw [marked,ite_eq_right hne,Nat.cast_mul]
    have hh := mul_le_mul (mul_le_mul hu hup (by positivity) (by positivity))
      hw (ha'.trans' (by positivity)) (by positivity)
    rw [← Real.rpow_add hn',← Real.rpow_add hn',
      show (186/1000+98/1000+85/1000:ℝ) = 369/1000 by norm_num] at hh
    exact hh

theorem rosser_system (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ (q : ℕ) [Fact q.Prime], system B N q (rosser N (seedLevel B N)) := by
  filter_upwards [level_ready B] with N h
  intro q inst r hr
  obtain ⟨h₁,h₂⟩ := params h.1 h.2.1 h.2.2 hr
  constructor
  · simpa only [rosser,ite_true] using rosser_upper h₁
  · intro t ht
    have hne := (inner_bounds h.1 ht).2.1
    simpa only [rosser,ite_eq_right hne] using rosser_lower (h₂ t ht)

end
end SignedDebit
