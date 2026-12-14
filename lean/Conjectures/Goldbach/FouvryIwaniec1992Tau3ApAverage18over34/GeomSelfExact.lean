import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomEntry
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomSelfSplit
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomCollapse
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomMod

/-!
Both heights can vary. The shifts of the two horizontal tests are
independent of the choice of residue after extracting its two base points.
-/
noncomputable section
open MeasureTheory Finset ComplexConjugate
namespace Dwork.Tau.Mean.Geom

def plainX (T₁ T₂ : ℝ) (c : ℤ) (d : ℕ) (u u' : ℝ) : ℝ :=
  -(d : ℝ) / c + Real.sqrt T₂ * u' / (Real.sqrt T₁ * c * u)

def plainY (T₁ T₂ : ℝ) (c : ℤ) (d : ℕ) (u u' : ℝ) : ℝ :=
  (d.gcdA c.natAbs : ℝ) / c - Real.sqrt T₁ * u / (Real.sqrt T₂ * c * u')

def plainBlock (T₁ T₂ T : ℝ) (β₁ β₂ : Beta) (φ₁ φ₂ : ℝ → ℂ) (c : ℤ) : ℂ :=
  ∑ d ∈ units c.natAbs,
    mixed β₁ β₂ φ₁ φ₂ ((c:ℝ)/T) (plainX T₁ T₂ c d) (plainY T₁ T₂ c d)

private theorem plain_entry_eq (T₁ T₂ : ℝ)
    (c : CuspC 1) (d : ↥(units c.val.natAbs)) (i j : ℤ) :
    let g := realSL (plainMatrix (tripleEquiv 1 ⟨c,d,i,j⟩))
    g 1 0 = (c.val:ℝ) ∧
    (fun u u' : ℝ => -g 1 1 / g 1 0 + Real.sqrt T₂ * u' / (Real.sqrt T₁ * g 1 0 * u)) =
      (fun u u' => plainX T₁ T₂ c.val d.val u u' - j) ∧
    (fun u u' : ℝ => g 0 0 / g 1 0 - Real.sqrt T₁ * u / (Real.sqrt T₂ * g 1 0 * u')) =
      (fun u u' => plainY T₁ T₂ c.val d.val u u' + i) := by
  have hn : (c.val:ℝ) ≠ 0 := by exact_mod_cast c.property.1
  let g := realSL (plainMatrix (tripleEquiv 1 ⟨c,d,i,j⟩))
  have hh : g 1 0 = (c.val:ℝ) := rfl
  have hx : g 1 1 = (d.val:ℝ) + (c.val:ℝ) * j := by
    change (((d.val:ℤ)+c.val*j:ℤ):ℝ) = _
    push_cast
    rfl
  have hy : g 0 0 = (d.val.gcdA c.val.natAbs : ℝ) + (c.val:ℝ) * i := by
    change (((d.val*1).gcdA c.val.natAbs+c.val*i:ℤ):ℝ) = _
    rw [mul_one]
    push_cast
    rfl
  refine ⟨hh,?_,?_⟩
  · funext u u'
    rw [hx,hh,neg_div,add_div,mul_div_cancel_left₀ _ hn]
    unfold plainX
    ring
  · funext u u'
    rw [hy,hh,add_div,mul_div_cancel_left₀ _ hn]
    unfold plainY
    ring

private theorem plain_hasSum {T₁ T₂ T : ℝ} (h₁ : 0 < T₁) (h₂ : 0 < T₂)
    (hT : T = Real.sqrt T₁ * Real.sqrt T₂)
    {β₁ β₂ : Beta} (hb₁ : GoodBeta β₁) (hb₂ : GoodBeta β₂)
    {φ₁ φ₂ : ℝ → ℂ} (hf₁ : Measurable φ₁) (hf₂ : Measurable φ₂)
    (hI : ∃ K : ℝ, ∀ x, ‖φ₁ x‖ ≤ K ∧ ‖φ₂ x‖ ≤ K)
    (hper₁ : Function.Periodic φ₁ 1) (hper₂ : Function.Periodic φ₂ 1)
    (c : CuspC 1) (d : ↥(units c.val.natAbs)) :
    HasSum (fun z : ℤ × ℤ => ∫ w, seed T₁ φ₁ β₁ w *
      conj (seed T₂ φ₂ β₂ (act (realSL (plainMatrix (tripleEquiv 1 ⟨c,d,z⟩))) w)) ∂μ)
      (((T / |(c.val:ℝ)| : ℝ) : ℂ) * mixed β₁ β₂ φ₁ φ₂ ((c.val:ℝ)/T)
        (plainX T₁ T₂ c.val d.val) (plainY T₁ T₂ c.val d.val)) := by
  have hs := mixed_hasSum hb₁ hb₂ hf₁ hf₂ hI hper₁ hper₂ ((c.val:ℝ)/T)
    (plainX T₁ T₂ c.val d.val) (plainY T₁ T₂ c.val d.val)
    (by unfold Function.uncurry plainX; fun_prop)
    (by unfold Function.uncurry plainY; fun_prop)
  refine (hs.mul_left _).congr_fun ?_
  rintro ⟨i,j⟩
  obtain ⟨hc,hx,hy⟩ := plain_entry_eq T₁ T₂ c d i j
  have hn : (c.val:ℝ) ≠ 0 := by exact_mod_cast c.property.1
  rw [entry_formula h₁ h₂ hb₁ hb₂ hf₁ hf₂ hI _ (hc.trans_ne hn), hx, hy, hc, ← hT]

theorem abs_modulus_large {r : ℕ} {T : ℝ} (hT : 0 < T) {c : ℤ}
    (hc : c ≠ 0) (hd : (r:ℤ) ∣ c) (hn : c ∉ mods T r) :
    200000 < |(c:ℝ) / T| := by
  rw [abs_div, abs_of_pos hT, lt_div_iff₀ hT]
  by_contra! h
  have hl : c.natAbs ≤ ⌊200000*T⌋₊ := Nat.le_floor (by
    rw [← Int.cast_natCast (R:=ℝ), Int.natCast_natAbs, Int.cast_abs]
    exact h)
  exact hn (mem_filter.mpr ⟨mem_Icc.mpr (by omega),hc,hd⟩)

theorem plain_tsum (r : ℕ) {T₁ T₂ T : ℝ} (h₁ : 0 < T₁) (h₂ : 0 < T₂)
    (hT : T = Real.sqrt T₁ * Real.sqrt T₂)
    {β₁ β₂ : Beta} (hb₁ : GoodBeta β₁) (hb₂ : GoodBeta β₂)
    {φ₁ φ₂ : ℝ → ℂ} (hf₁ : Measurable φ₁) (hf₂ : Measurable φ₂)
    (hI : ∃ K : ℝ, ∀ x, ‖φ₁ x‖ ≤ K ∧ ‖φ₂ x‖ ≤ K)
    (hper₁ : Function.Periodic φ₁ 1) (hper₂ : Function.Periodic φ₂ 1)
    (hs : Summable (fun g : Γ r => ∫ w, seed T₁ φ₁ β₁ w *
      conj (seed T₂ φ₂ β₂ (act (realSL g.val) w)) ∂μ)) :
    (∑' g : Γ r, ∫ w, seed T₁ φ₁ β₁ w * conj (seed T₂ φ₂ β₂ (act (realSL g.val) w)) ∂μ) =
      (∫ w, seed T₁ φ₁ β₁ w * conj (seed T₂ φ₂ β₂ w) ∂μ) +
      ∑ c ∈ mods T r, ((T / |(c:ℝ)| : ℝ):ℂ) * plainBlock T₁ T₂ T β₁ β₂ φ₁ φ₂ c := by
  let F := fun g : SLZ => ∫ w, seed T₁ φ₁ β₁ w * conj (seed T₂ φ₂ β₂ (act (realSL g) w)) ∂μ
  obtain ⟨ht,he⟩ := split_plain r F hs (plain_no_overlap h₁ h₂ hb₁ hb₂ φ₁ φ₂)
  let V := fun (c : ℤ) (d : ℕ) => if (r:ℤ) ∣ c then
    ((T / |(c:ℝ)|:ℝ):ℂ) * mixed β₁ β₂ φ₁ φ₂ ((c:ℝ)/T) (plainX T₁ T₂ c d) (plainY T₁ T₂ c d)
    else 0
  have hm (c : ℤ) (hc : c ∈ mods T r) : c ≠ 0 ∧ Nat.Coprime 1 c.natAbs :=
    ⟨(mem_filter.mp hc).2.1, Nat.coprime_one_left _⟩
  refine he.trans (congrArg₂ (· + ·) ?_ ?_)
  · simp only [F,map_one,act_one]
  refine (triple_collapse ht _ hm V ?_ ?_).trans ?_
  · intro c d
    by_cases hd : (r:ℤ) ∣ c.val
    · have hx (z : ℤ × ℤ) : tripleEquiv 1 ⟨c,d,z⟩ ∈ admissible r := hd
      simp only [Function.comp_apply, Set.indicator_of_mem (hx _), V, ite_eq_left hd]
      exact plain_hasSum h₁ h₂ hT hb₁ hb₂ hf₁ hf₂ hI hper₁ hper₂ c d
    · have hx (z : ℤ × ℤ) : tripleEquiv 1 ⟨c,d,z⟩ ∉ admissible r := hd
      simp only [Function.comp_apply, Set.indicator_of_notMem (hx _), V, ite_eq_right hd]
      exact hasSum_zero
  · intro c hc d _
    unfold V
    split
    · rename_i hd
      have hT' : 0 < T := by rw [hT]; positivity
      rw [mixed_eq_zero hb₁ hb₂ _ _ (abs_modulus_large hT' c.property.1 hd hc),mul_zero]
    · rfl
  · refine Finset.sum_congr rfl (fun c hc => ?_)
    have hd := (mem_filter.mp hc).2.2
    simp only [V, ite_eq_left hd, plainBlock, Finset.mul_sum]

end Dwork.Tau.Mean.Geom
