import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.EnergyRows

/- SplitGeoMixedDefs -/
section

/-! Complementary heights in the mixed orbital integral. The horizontal
arguments have the common scale C/B. The vertical scale and Jacobian stay C.
The definitions specialize those of GeomMod to the box used in the energy. -/

noncomputable section
namespace GBLin.SplitGeo
open MeasureTheory Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom Finset

def scaledCross (r : ℕ) (C B : ℝ) (φ ψ : ℝ → ℂ) : ℂ :=
  ∑ c ∈ crossMods r C, ∑ d ∈ units c.natAbs,
    ((C / |(c:ℝ)|:ℝ):ℂ) * mixed β₀ β₀ φ ψ ((c:ℝ)/C)
      (crossX r (C/B) c d) (crossY (C/B) c d)

def fullTrig (a : ℤ) (U H : ℕ) (α : ℕ → ℕ → ℂ) (r : ℕ) : ℝ → ℂ :=
  trig (insert 0 (ns a U H)) (cSum a U H α r)

def gc (M x : ℝ) : ℂ := g M x

def blockIntegral (a : ℤ) (Q V H U : ℕ) (B : ℝ) (α : ℕ → ℕ → ℂ) : ℝ :=
  ∑ c ∈ Ioc (Q/2) Q, ∑ d ∈ Recip.units c 0 V,
    ∫ t in Set.Icc (1:ℝ) 2, ‖shifted a c d U H α (t/B)‖^2

end GBLin.SplitGeo

end

end

/- SplitGeoFricke -/
section

/-!
Fricke expansion with complementary heights. Adapted from GeomCrossEntry
and GeomFrickeMixed in Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.
The two horizontal scales change by the same factor B, leaving the support
cutoff and the Jacobian unchanged.
-/

noncomputable section
open MeasureTheory Finset ComplexConjugate
namespace GBLin.SplitGeo
open Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom

private theorem cross_coeffs {r : ℕ} (hr : 2 ≤ r)
    (c : CuspC r) (d : ↥(units c.val.natAbs)) (i j : ℤ) :
    let g := τ r * realSL (crossEquiv hr ⟨c,d,i,j⟩).val
    g 0 0 = Real.sqrt (r:ℝ) * ((d.val:ℝ) + (c.val:ℝ) * j) ∧
    g 1 0 = Real.sqrt (r:ℝ) * (c.val:ℝ) ∧
    g 1 1 = Real.sqrt (r:ℝ) * (((d.val*r).gcdA c.val.natAbs:ℝ) + (c.val:ℝ) * i) := by
  let t := tripleEquiv r ⟨c,d,i,j⟩
  let t' : Triple r := ⟨(t.val.2.2,t.val.2.1,t.val.1),t.property.1,by
    have h := t.property.2
    rwa [mul_right_comm] at h⟩
  have he : crossEquiv hr ⟨c,d,i,j⟩ = frickeTriple hr t' := rfl
  simp only [he, frickeTriple_a, frickeTriple_c, frickeTriple_d]
  simp only [t', t, tripleEquiv_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast, and_self]

private theorem cross_entry_algebra {r : ℕ} (hr : 2 ≤ r)
    {C B : ℝ} (hC : 0 < C) (hB : 0 < B)
    (c : CuspC r) (d : ↥(units c.val.natAbs)) (i j : ℤ) :
    let g := τ r * realSL (crossEquiv hr ⟨c,d,i,j⟩).val
    let S := Real.sqrt ((r:ℝ)*B)
    let T := Real.sqrt (C^2/B)
    g 1 0 ≠ 0 ∧ S * T / |g 1 0| = C / |(c.val:ℝ)| ∧ g 1 0 / (S*T) = (c.val:ℝ)/C ∧
      (fun u u' : ℝ => -g 1 1 / g 1 0 + T * u' / (S * g 1 0 * u)) =
        (fun u u' => crossX r (C/B) c.val d.val u u' - i) ∧
      (fun u u' : ℝ => g 0 0 / g 1 0 - S * u / (T * g 1 0 * u')) =
        (fun u u' => crossY (C/B) c.val d.val u u' + j) := by
  have hr' : 0 < r := by omega
  have hs : 0 < Real.sqrt (r:ℝ) := by positivity
  have ht : 0 < Real.sqrt B := by positivity
  have hc : (c.val:ℝ) ≠ 0 := by exact_mod_cast c.property.1
  obtain ⟨ha,hb,hd⟩ := cross_coeffs hr c d i j
  dsimp only
  rw [ha,hb,hd, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq hC.le, mul_assoc, mul_div_cancel₀ _ ht.ne']
  refine ⟨mul_ne_zero hs.ne' hc, ?_, mul_div_mul_left _ _ hs.ne', ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hs, mul_div_mul_left _ _ hs.ne']
  · funext u u'
    rw [neg_div, mul_div_mul_left _ _ hs.ne',add_div,mul_div_cancel_left₀ _ hc]
    unfold crossX
    have hu : C / Real.sqrt B * u' /
        (Real.sqrt (r:ℝ) * Real.sqrt B * (Real.sqrt (r:ℝ) * c.val) * u) =
        C/B * u' / ((c.val:ℝ)*r*u) := by
      rw [show Real.sqrt (r:ℝ) * Real.sqrt B * (Real.sqrt (r:ℝ) * c.val) =
          Real.sqrt B * (c.val:ℝ) * Real.sqrt r ^ 2 by ring,
        Real.sq_sqrt (by positivity)]
      by_cases hu : u = 0
      · simp [hu]
      field_simp
      rw [Real.sq_sqrt hB.le, mul_comm]
    rw [hu]
    ring
  · funext u u'
    rw [mul_div_mul_left _ _ hs.ne',add_div,mul_div_cancel_left₀ _ hc]
    unfold crossY
    have hu : Real.sqrt (r:ℝ) * Real.sqrt B * u /
        (C / Real.sqrt B * (Real.sqrt (r:ℝ) * c.val) * u') =
        u / ((c.val:ℝ)*(C/B)*u') := by
      by_cases hu : u' = 0
      · simp [hu]
      field_simp
      rw [Real.sq_sqrt hB.le, mul_comm]
    rw [hu]
    ring

private theorem cross_hasSum {r : ℕ} (hr : 2 ≤ r) {C B : ℝ} (hC : 0 < C) (hB : 0 < B)
    {β₁ β₂ : Beta} (hb₁ : GoodBeta β₁) (hb₂ : GoodBeta β₂)
    {φ₁ φ₂ : ℝ → ℂ} (hf₁ : Measurable φ₁) (hf₂ : Measurable φ₂)
    (hI : ∃ K : ℝ, ∀ x, ‖φ₁ x‖ ≤ K ∧ ‖φ₂ x‖ ≤ K)
    (hper₁ : Function.Periodic φ₁ 1) (hper₂ : Function.Periodic φ₂ 1)
    (c : CuspC r) (d : ↥(units c.val.natAbs)) :
    HasSum (fun z : ℤ × ℤ => ∫ w, seed (r*B) φ₁ β₁ w *
      conj (seed (C ^ 2 / B) φ₂ β₂ (act (τ r * realSL (crossEquiv hr ⟨c,d,z⟩).val) w)) ∂μ)
      (((C / |(c.val:ℝ)| : ℝ) : ℂ) * mixed β₁ β₂ φ₁ φ₂ ((c.val:ℝ)/C)
        (crossX r (C/B) c.val d.val) (crossY (C/B) c.val d.val)) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hs := mixed_hasSum_rev hb₁ hb₂ hf₁ hf₂ hI hper₁ hper₂ ((c.val:ℝ)/C)
    (crossX r (C/B) c.val d.val) (crossY (C/B) c.val d.val)
    (by unfold Function.uncurry crossX; fun_prop)
    (by unfold Function.uncurry crossY; fun_prop)
  refine (hs.mul_left _).congr_fun ?_
  rintro ⟨i,j⟩
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := cross_entry_algebra hr hC hB c d i j
  rw [entry_formula (mul_pos hr' hB) (div_pos (pow_pos hC _) hB) hb₁ hb₂ hf₁ hf₂ hI _ h₀, h₁,h₂,h₃,h₄]

private theorem cross_large {r : ℕ} {C : ℝ} (hC : 0 < C) (c : CuspC r)
    (hc : c.val ∉ crossMods r C) : 200000 < |(c.val:ℝ) / C| := by
  rw [abs_div, abs_of_pos hC, lt_div_iff₀ hC]
  by_contra! h
  have h' : c.val.natAbs ≤ ⌊200000*C⌋₊ := Nat.le_floor (by
    rw [← Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,Int.cast_abs]
    exact h)
  apply hc
  exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),c.property⟩

private theorem cross_tsum {r : ℕ} (hr : 2 ≤ r) {C B : ℝ} (hC : 0 < C) (hB : 0 < B)
    {φ₁ φ₂ : ℝ → ℂ} (hf₁ : Measurable φ₁) (hf₂ : Measurable φ₂)
    (hI : ∃ K : ℝ, ∀ x, ‖φ₁ x‖ ≤ K ∧ ‖φ₂ x‖ ≤ K)
    (hper₁ : Function.Periodic φ₁ 1) (hper₂ : Function.Periodic φ₂ 1)
    (hs : Summable (fun γ : Γ r => ∫ w, seed (r*B) φ₁ β₀ w *
      conj (seed (C^2/B) φ₂ β₀ (act (τ r * realSL γ) w)) ∂μ)) :
    (∑' γ : Γ r, ∫ w, seed (r*B) φ₁ β₀ w *
      conj (seed (C^2/B) φ₂ β₀ (act (τ r * realSL γ) w)) ∂μ) =
      scaledCross r C B φ₁ φ₂ := by
  let V := fun (c : ℤ) (d : ℕ) =>
    ((C / |(c:ℝ)|:ℝ):ℂ) * mixed β₀ β₀ φ₁ φ₂ ((c:ℝ)/C) (crossX r (C/B) c d) (crossY (C/B) c d)
  refine ((crossEquiv hr).tsum_eq _).symm.trans ?_
  refine triple_collapse (hs.comp_injective (crossEquiv hr).injective)
    (crossMods r C) (fun c hc => (mem_filter.mp hc).2) V ?_ ?_
  · exact cross_hasSum hr hC hB β₀_good β₀_good hf₁ hf₂ hI hper₁ hper₂
  · intro c hc d _
    unfold V
    rw [mixed_eq_zero β₀_good β₀_good _ _ (cross_large hC c hc),mul_zero]

theorem scaled_fricke {r : ℕ} (hr : 2 ≤ r) {C B : ℝ} (hC : 0 < C) (hB : 0 < B)
    {φ₁ φ₂ : ℝ → ℂ} (hf₁ : Measurable φ₁) (hf₂ : Measurable φ₂)
    (hI : ∃ K : ℝ, ∀ x, ‖φ₁ x‖ ≤ K ∧ ‖φ₂ x‖ ≤ K)
    (hper₁ : Function.Periodic φ₁ 1) (hper₂ : Function.Periodic φ₂ 1) :
    dot r (seed (r*B) φ₁ β₀) (seed (C ^ 2 / B) φ₂ β₀ ∘ act (τ r)) =
      scaledCross r C B φ₁ φ₂ := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hF := chartTest_seed (mul_pos hr' hB) β₀_good hf₁ (by
    obtain ⟨K,hK⟩ := hI
    exact ⟨K,fun x => (hK x).1⟩)
  have hG := chartTest_seed (T := C^2/B) (by positivity) β₀_good hf₂ (by
    obtain ⟨K,hK⟩ := hI
    exact ⟨K,fun x => (hK x).2⟩)
  rw [fricke_dot_eq_tsum r hF hG]
  exact cross_tsum hr hC hB hf₁ hf₂ hI hper₁ hper₂
    (summable_of_hasFiniteSupport (fricke_dot_integral_finite r hF hG))

end GBLin.SplitGeo

end

end

/- SplitGeoRemove -/
section

/-!
Removing the short phase at the entrance to the geometric estimate. Maximize
the quadratic form over the full coefficient polydisc. A fixed compensation
at t=1 leaves a uniformly small perturbation on a short interval, so its
quadratic contribution is absorbed by maximality. The elementary exponential
distance bound follows GeomEShift from the Fouvry-Iwaniec library.
-/

noncomputable section
namespace GBLin.SplitGeo
open MeasureTheory Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom Finset

private theorem exists_maximal (a : ℤ) (Q V H U : ℕ) :
    ∃ α : ℕ → ℕ → ℂ, (∀ k l, ‖α k l‖ ≤ 1) ∧
      ∀ β : ℕ → ℕ → ℂ, (∀ k l, ‖β k l‖ ≤ 1) →
        energy a Q V H U β ≤ energy a Q V H U α := by
  let s := {α : ℕ → ℕ → ℂ | ∀ k l, ‖α k l‖ ≤ 1}
  have hc : IsCompact s := by
    have h : IsCompact {z : ℂ | ‖z‖ ≤ 1} := by
      simpa [Metric.closedBall] using isCompact_closedBall (0:ℂ) 1
    exact isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => h
  have hs : s.Nonempty := ⟨fun _ _ => 0, by intro k l; simp⟩
  have he : Continuous (energy a Q V H U) := by unfold energy; fun_prop
  obtain ⟨α,hα,ha⟩ := hc.exists_isMaxOn hs he.continuousOn
  exact ⟨α,hα,fun _ h => ha h⟩

private theorem expo_distance (x : ℝ) : ‖1 - expo x‖ ≤ 2 * Real.pi * |x| := by
  have he : expo x = Complex.exp (Complex.I * (↑(2 * Real.pi * x) : ℂ)) := by
    unfold expo
    push_cast
    ring_nf
  rw [norm_sub_rev, he]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)])

private def turn (a : ℤ) (B : ℝ) (α : ℕ → ℕ → ℂ) (k l : ℕ) : ℂ :=
  α k l * expo ((a:ℝ)*k*(1/B)/l)

private def residue (a : ℤ) (H U : ℕ) (B : ℝ) (α : ℕ → ℕ → ℂ) (t : ℝ)
    (k l : ℕ) : ℂ :=
  if k ≤ H ∧ U/2 < l then
    4 * (α k l * (1 - expo ((a:ℝ)*k*((1-t)/B)/l)))
  else 0

private theorem residue_le {a : ℤ} {U H : ℕ} {B : ℝ} (hB : 0 < B)
    (ha : (a.natAbs:ℝ)*H ≤ B*U) {α : ℕ → ℕ → ℂ} (hα : ∀ k l, ‖α k l‖ ≤ 1)
    {t : ℝ} (ht : t ∈ Set.Icc (1:ℝ) (101/100)) (k l : ℕ) :
    ‖residue a H U B α t k l‖ ≤ 1 := by
  unfold residue
  split
  · rename_i h
    obtain ⟨hk,hl⟩ := h
    have h₀ : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
    have hu : (U:ℝ) ≤ 2*l := by exact_mod_cast (show U ≤ 2*l by omega)
    have ht' : |1-t| ≤ 1/100 := by
      rw [abs_le]
      constructor <;> linarith only [ht.1, ht.2]
    have habs : |(a:ℝ)| = (a.natAbs:ℝ) := by
      rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
    have hd : |(a:ℝ)*k*((1-t)/B)/l| ≤ 1/50 := by
      rw [abs_div,abs_mul,abs_mul,abs_div,abs_of_pos hB, Nat.abs_cast, Nat.abs_cast,habs]
      calc
        _ ≤ B*(2*l) * (1/100/B) / l := by
          have hm : (a.natAbs:ℝ)*k ≤ B*(2*l) := by
            exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by positivity)).trans
              (ha.trans (mul_le_mul_of_nonneg_left hu hB.le))
          gcongr
        _ = _ := by field_simp; ring
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    calc
      _ ≤ (4:ℝ) * (1 * (2 * 4 * (1/50))) := by
        have h := (expo_distance ((a:ℝ)*k*((1-t)/B)/l)).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left Real.pi_lt_four.le (by norm_num)) hd
            (abs_nonneg _) (by norm_num))
        gcongr
        exact hα k l
      _ ≤ _ := by norm_num
  · simp

private def packet (a : ℤ) (c d U H : ℕ) (α : ℕ → ℕ → ℂ) : ℂ :=
  ∑ k ∈ Icc 1 H, ∑ l ∈ Recip.units c (U/2) U, α k l * wave a c d k l

private theorem packet_decomp (a : ℤ) (c d U H : ℕ) (α : ℕ → ℕ → ℂ) (B t : ℝ) :
    packet a c d U H α =
      shifted a c d U H (turn a B α) (t/B) +
      (1/4:ℂ) * packet a c d U H (residue a H U B α t) := by
  unfold packet shifted
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => sum_congr rfl fun l hl => ?_
  rw [turn, residue, ite_eq_left ⟨(mem_Icc.mp hk).2, (Recip.mem_units.mp hl).1.1⟩]
  have he : expo ((a:ℝ)*k*((1-t)/B)/l) =
      expo ((a:ℝ)*k*(1/B)/l) * expo (-(a:ℝ)*k*(t/B)/l) := by
    rw [← expo_add]
    congr 1
    ring
  rw [he]
  ring

private theorem packet_cost (x y : ℂ) :
    ‖x + (1/4:ℂ)*y‖^2 ≤ 2*‖x‖^2 + (1/8:ℝ)*‖y‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
  nlinarith only [sq_nonneg (‖x‖-‖y‖/4)]

private def avgShift (a : ℤ) (Q V H U : ℕ) (B : ℝ) (α : ℕ → ℕ → ℂ) (t : ℝ) : ℝ :=
  ∑ c ∈ Ioc (Q/2) Q, ∑ d ∈ Recip.units c 0 V,
    ‖shifted a c d U H α (t/B)‖^2

private theorem avgShift_bound {a : ℤ} {Q V H U : ℕ} {B : ℝ} (hB : 0 < B)
    (ha : (a.natAbs:ℝ)*H ≤ B*U) {α : ℕ → ℕ → ℂ} (hα : ∀ k l, ‖α k l‖ ≤ 1)
    (hmax : ∀ β : ℕ → ℕ → ℂ, (∀ k l, ‖β k l‖ ≤ 1) →
      energy a Q V H U β ≤ energy a Q V H U α)
    {t : ℝ} (ht : t ∈ Set.Icc (1:ℝ) (101/100)) :
    energy a Q V H U α ≤ 4 * avgShift a Q V H U B (turn a B α) t := by
  have hb := hmax _ (residue_le hB ha hα ht)
  have hl : energy a Q V H U α ≤
      2 * avgShift a Q V H U B (turn a B α) t +
      (1/8:ℝ) * energy a Q V H U (residue a H U B α t) := by
    simp only [energy, avgShift, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun c _ => sum_le_sum fun d _ => ?_
    rw [← packet, packet_decomp a c d U H α B t]
    exact packet_cost _ _
  have h₀ : 0 ≤ energy a Q V H U α := by unfold energy; positivity
  linarith only [hl, hb, h₀]

private theorem avgShift_integral (a : ℤ) (Q V H U : ℕ) (B : ℝ) (α : ℕ → ℕ → ℂ) :
    (∫ t in (1:ℝ)..2, avgShift a Q V H U B α t) = blockIntegral a Q V H U B α := by
  have hf (c d : ℕ) : Continuous (fun t : ℝ => ‖shifted a c d U H α (t/B)‖^2) := by
    unfold shifted expo
    fun_prop
  unfold avgShift blockIntegral
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun c _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun d _ => (hf c d).intervalIntegrable _ _)]
    refine sum_congr rfl fun d _ => ?_
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]
  · intro c _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

private theorem absorb {E : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (h₀ : ∀ t, 0 ≤ f t)
    (h : ∀ t ∈ Set.Icc (1:ℝ) (101/100), E ≤ 4*f t) :
    E ≤ 400 * (∫ t in (1:ℝ)..2, f t) := by
  have hl := intervalIntegral.integral_mono_on (by norm_num : (1:ℝ) ≤ 101/100)
    (μ := volume) (f := fun _ => E) (g := fun t => 4 * f t)
    intervalIntegrable_const ((continuous_const.mul hf).intervalIntegrable _ _) h
  have hu := intervalIntegral.integral_mono_interval (μ := volume) (le_refl (1:ℝ))
    (by norm_num : (1:ℝ) ≤ 101/100) (by norm_num : (101:ℝ)/100 ≤ 2)
    (Filter.Eventually.of_forall h₀) (hf.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hl
  linarith only [hl,hu]

theorem remove_phase {a : ℤ} {Q V H U : ℕ} {B : ℝ} (hB : 0 < B)
    (ha : (a.natAbs:ℝ)*H ≤ B*U) {Z : ℝ}
    (hb : ∀ β : ℕ → ℕ → ℂ, (∀ k l, ‖β k l‖ ≤ 1) → blockIntegral a Q V H U B β ≤ Z)
    (α : ℕ → ℕ → ℂ) (hα : ∀ k l, ‖α k l‖ ≤ 1) :
    energy a Q V H U α ≤ 400 * Z := by
  obtain ⟨β,hβ,hmax⟩ := exists_maximal a Q V H U
  have ht : ∀ k l, ‖turn a B β k l‖ ≤ 1 := by
    intro k l
    rw [turn, norm_mul, norm_expo, mul_one]
    exact hβ _ _
  refine (hmax α hα).trans ?_
  let f := avgShift a Q V H U B (turn a B β)
  have hf : Continuous f := by unfold f avgShift shifted expo; fun_prop
  have h₀ : ∀ t, 0 ≤ f t := by intro t; unfold f avgShift; positivity
  refine (absorb hf h₀ (fun _ h => avgShift_bound hB ha hβ hmax h)).trans ?_
  unfold f
  rw [avgShift_integral]
  exact mul_le_mul_of_nonneg_left (hb _ ht) (by norm_num)

end GBLin.SplitGeo

end

end

/- SplitGeoSecond -/
section

/-! Complementary height estimate. The three level bands and their bounds
are adapted from #2711, FouvryIwaniec1992Tau3ApAverage18over34/GeomRows.lean. -/

noncomputable section
open Finset Dwork.Tau.Mean.Geom
namespace GBLin.SplitGeo

private lemma mem_level {r : ℕ} (hr : 1 ≤ r) {R : ℝ} (hl : R ≤ (r:ℝ))
    (hu : (r:ℝ) < 2*R) : r ∈ levels R := by
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hr, Nat.le_floor hu.le⟩,hl,hu⟩

private lemma rows_subset (U : ℕ) :
    rows U ⊆ (levels ((U:ℝ)^2 / 4) ∪ levels ((U:ℝ)^2 / 2)) ∪ levels ((U:ℝ)^2) := by
  intro r hr
  obtain ⟨hi,hl⟩ := mem_filter.mp hr
  obtain ⟨hr₁,hu⟩ := mem_Icc.mp hi
  have h₁ : 1 ≤ (r:ℝ) := by exact_mod_cast hr₁
  have h₂ : (r:ℝ) ≤ (U:ℝ)^2 := by exact_mod_cast hu
  have h₃ : (U:ℝ)^2 ≤ 4*(r:ℝ) := by exact_mod_cast hl
  rcases lt_or_ge (r:ℝ) ((U:ℝ)^2/2) with h | h
  · exact mem_union_left _ (mem_union_left _ (mem_level hr₁ (by linarith) (by linarith)))
  rcases lt_or_ge (r:ℝ) ((U:ℝ)^2) with h' | h'
  · exact mem_union_left _ (mem_union_right _ (mem_level hr₁ h (by linarith)))
  · exact mem_union_right _ (mem_level hr₁ h' (by linarith))

private lemma union_cost (s t : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ r, 0 ≤ w r) :
    ∑ r ∈ s ∪ t, w r ≤ (∑ r ∈ s, w r) + ∑ r ∈ t, w r := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => hw i)

private lemma rows_cost (U : ℕ) (w : ℕ → ℝ) (hw : ∀ r, 0 ≤ w r)
    {B : ℝ} (h : ∀ R : ℝ, (U:ℝ)^2/4 ≤ R → R ≤ (U:ℝ)^2 →
      ∑ r ∈ levels R, w r ≤ B) :
    ∑ r ∈ rows U, w r ≤ 3*B := by
  have hsum := sum_le_sum_of_subset_of_nonneg (rows_subset U)
    (fun r _ _ => hw r)
  refine hsum.trans ((union_cost _ _ w hw).trans ?_)
  rw [show (3:ℝ) * B = B+B+B by ring]
  refine add_le_add ((union_cost _ _ w hw).trans (add_le_add ?_ ?_)) ?_
  all_goals exact h _ (by nlinarith [sq_nonneg (U:ℝ)]) (by nlinarith [sq_nonneg (U:ℝ)])

private lemma price_band {Q V U : ℕ} (hV : 1 ≤ V) (hQV : 256 * V ≤ Q) (hUV : U ≤ V)
    (hQU : Q ≤ U ^ 2 * V) :
    32 ≤ (Q:ℝ)/(4*V) ∧ (Q:ℝ)/(4*V) ≤ (U:ℝ)^2/4 ∧ (Q:ℝ)/(4*V) ≤ (Q:ℝ) ∧
      1 ≤ (Q:ℝ) ∧ (U:ℝ) ≤ (Q:ℝ) := by
  have hv : 1 ≤ (V:ℝ) := by exact_mod_cast hV
  have hq : 256*(V:ℝ) ≤ Q := by exact_mod_cast hQV
  have hu : (Q:ℝ) ≤ (U:ℝ)^2*V := by exact_mod_cast hQU
  refine ⟨?_,?_,?_,by linarith,by exact_mod_cast (show U ≤ Q by omega)⟩
  · rw [le_div_iff₀ (by positivity : 0 < (4:ℝ)*V)]
    linarith
  · rw [div_le_iff₀ (by positivity : 0 < (4:ℝ)*V)]
    linarith
  · exact div_le_self (by positivity) (by linarith)

private lemma estimate_short_power {ε q m R u : ℝ} (hε : 0 < ε)
    (hq : 1 ≤ q) (hm : 32 ≤ m) (hmq : m ≤ q) (hr : m ≤ R)
    (hu : 0 ≤ u) (huq : u ≤ q) (hR : R ≤ u^2) :
    (m * R * q^2) ^ (ε/5) ≤ q ^ ε := by
  have hre : 0 ≤ R := by linarith
  have hbase : m * R * q^2 ≤ q^5 := by
    calc
      _ ≤ q * q^2 * q^2 := by
        gcongr
        exact hR.trans (by gcongr)
      _ = _ := by ring
  calc
    _ ≤ (q^5)^ (ε/5) := Real.rpow_le_rpow (by positivity) hbase (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ q)]
      norm_num
      ring_nf

theorem second_energy (ε : ℝ) (hε : 0 < ε) :
  ∃ K : ℝ, 0 < K ∧ ∀ {Q V U : ℕ} {B:ℝ},
    1 ≤ V → 256 * V ≤ Q → 1 ≤ U → U ≤ V → Q ≤ U^2 * V →
    1 ≤ B → B ≤ Q →
    (∑ r ∈ rows U, (dot r (seed ((Q:ℝ)^2/B) (fc ((Q:ℝ)/(4*V))) β₀)
      (seed ((Q:ℝ)^2/B) (fc ((Q:ℝ)/(4*V))) β₀)).re) ≤
    K * (Q:ℝ)^ε * ((Q:ℝ)*V/B) * ((U:ℝ)^2 + Q) := by
  have ha : ApproxSelf := @has_approx
  obtain ⟨A,hA,hs⟩ := ha.large_sieve (ε/5) (by positivity)
  refine ⟨3*(4*A), by positivity, ?_⟩
  intro Q V U B hV hQV _ hUV hQU hB hBQ
  obtain ⟨hm,hmu,hmq,hq,huq⟩ := price_band hV hQV hUV hQU
  have hv : 1 ≤ (V:ℝ) := by exact_mod_cast hV
  have hq₀ : 0 < (Q:ℝ) := by linarith
  have hB₀ : 0 < B := by linarith
  have ht : 1 ≤ (Q:ℝ)^2/B := by
    rw [le_div_iff₀ hB₀]
    nlinarith
  have hu : (Q:ℝ)^2/B ≤ (Q:ℝ)^2 := div_le_self (by positivity) hB
  have hct := chart_fc hm ht β₀_good
  let M : ℝ := Q/(4*(V:ℝ))
  let T : ℝ := (Q:ℝ)^2/B
  have hb (R : ℝ) (hr : (U:ℝ)^2/4 ≤ R) (hR : R ≤ (U:ℝ)^2) :
      (∑ r ∈ levels R, (dot r (seed T (fc M) β₀)
        (seed T (fc M) β₀)).re) ≤
        4 * A * (Q:ℝ)^ε * ((Q:ℝ)*V/B) * ((U:ℝ)^2 + Q) := by
    have hmR := hmu.trans hr
    have hR₁ : 1 ≤ R := by linarith
    have hp : (M*R*T)^(ε/5) ≤ (Q:ℝ)^ε := by
      refine le_trans ?_ (estimate_short_power hε hq hm hmq hmR (Nat.cast_nonneg U) huq hR)
      exact Real.rpow_le_rpow (by unfold M T; positivity)
        (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity)
    have hl : selfMass M R T β₀ ≤ profile M R T :=
      (le_add_of_nonneg_left (by unfold M; positivity : 0 ≤ R+M)).trans (ha.mass_le hm hR₁ ht β₀_good)
    have hh := hl.trans (hs _ R _ hm hmR ht)
    have hsqrt : Real.sqrt T ≤ (Q:ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity, hu⟩
    calc
      _ = 4*((Q:ℝ)*V/B) * selfMass M R T β₀ := by
        unfold selfMass
        rw [Finset.mul_sum]
        refine sum_congr rfl fun r _ => ?_
        rw [mass_eq, ← mul_assoc,
            show 4*((Q:ℝ)*V/B)*(M/T)=1 by unfold M T; field_simp, one_mul]
      _ ≤ 4*((Q:ℝ)*V/B)*(A * (Q:ℝ)^ε * ((U:ℝ)^2 + Q)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine hh.trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left hp hA.le) (add_le_add hR hsqrt)
          (by positivity) (by positivity)
      _ = _ := by ring
  refine (rows_cost U _ (fun r => dot_nonneg r hct) hb).trans_eq ?_
  ring

end GBLin.SplitGeo

end

end

/- SplitGeoCenter -/
section

/-! Centering the translated trapezoid. The compact support and integral
comparison below adapt GeomCrossError from the Goldbach library's
FouvryIwaniec1992Tau3ApAverage18over34. Here both tests keep the exact
translation. Only the mean of the trapezoid remains to be estimated, and
we retain the full zero frequency in the horizontal test. -/

noncomputable section
namespace GBLin.SplitGeo
open Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom Finset MeasureTheory
open scoped ComplexConjugate

private def region : Set ((ℝ × ℝ) × ℝ) :=
  (Set.Icc (1 / 8 : ℝ) 8 ×ˢ Set.Icc (1 / 8 : ℝ) 8) ×ˢ Set.Icc (-1000 : ℝ) 1000

private def frame (v : ℝ) (t : (ℝ × ℝ) × ℝ) : ℂ :=
  β₀ (t.1.1, t.2) * conj (β₀ (t.1.2, t.2 - v / (t.1.1 * t.1.2)))

private theorem frame_support {v : ℝ} {t : (ℝ × ℝ) × ℝ} (h : frame v t ≠ 0) : t ∈ region := by
  have h1 := β₀_good.support (t.1.1,t.2) (left_ne_zero_of_mul h)
  have h2 := β₀_good.support (t.1.2,t.2-v/(t.1.1*t.1.2)) (fun he => h (by
    unfold frame
    rw [he, map_zero, mul_zero]))
  exact ⟨⟨⟨h1.1, h1.2.1⟩, h2.1, h2.2.1⟩, abs_le.mp h1.2.2⟩

private theorem frame_bound (v : ℝ) (t : (ℝ × ℝ) × ℝ) : ‖frame v t‖ ≤ 1 := by
  rw [frame, norm_mul, RCLike.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (β₀_good.bound _)).trans (β₀_good.bound _)

private theorem mixed_mean {r : ℕ} {M : ℝ} (hM : 16 ≤ M)
    {c : ℤ} (hc : c ≠ 0) (hr : r.Coprime c.natAbs) (v D : ℝ)
    (s : Finset ℤ) (b : ℤ → ℂ) :
    ‖∑ d ∈ units c.natAbs,
      (mixed β₀ β₀ (trig s b) (gc M) v (crossX r D c d) (crossY D c d) -
       mixed β₀ β₀ (trig s b) (fc M) v (crossX r D c d) (crossY D c d))‖ ≤
      ((∑ n ∈ s, ‖b n‖ * (c.natAbs.gcd n.natAbs : ℝ)) * (8/M)) * volume.real region := by
  let Φ (d : ℕ) (ξ : ℝ → ℂ) :=
    mixedFn β₀ β₀ (trig s b) ξ v (crossX r D c d) (crossY D c d)
  have hi (d : ℕ) (ξ : ℝ → ℂ) (hξ : Measurable ξ) (h : ∀ x, ‖ξ x‖ ≤ 2) :
      Integrable (Φ d ξ) := by
    apply mixed_integrable β₀_good β₀_good (trig_continuous s b).measurable hξ
    · exact ⟨max (∑ n ∈ s, ‖b n‖) 2, fun x =>
        ⟨(trig_bound s b x).trans (le_max_left _ _), (h x).trans (le_max_right _ _)⟩⟩
    · unfold Function.uncurry crossX
      fun_prop
    · unfold Function.uncurry crossY
      fun_prop
  have hf (d : ℕ) : Integrable (Φ d (fc M)) := by
    refine hi d _ (Complex.continuous_ofReal.measurable.comp (f_measurable M)) (fun x => ?_)
    rw [fc, Complex.norm_real, Real.norm_eq_abs]
    exact f_bound hM x
  have hg (d : ℕ) : Integrable (Φ d (gc M)) := by
    refine hi d _ (Complex.continuous_ofReal.measurable.comp
      ((f_measurable M).add measurable_const)) (fun x => ?_)
    rw [gc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (g_nonneg _ _)]
    exact (g_le_one _ _).trans (by norm_num)
  let W (t : (ℝ × ℝ) × ℝ) := ∑ d ∈ units c.natAbs, (Φ d (gc M) t - Φ d (fc M) t)
  have he : (∑ d ∈ units c.natAbs,
      (mixed β₀ β₀ (trig s b) (gc M) v (crossX r D c d) (crossY D c d) -
       mixed β₀ β₀ (trig s b) (fc M) v (crossX r D c d) (crossY D c d))) = ∫ t, W t := by
    dsimp only [W]
    rw [integral_finsetSum (f := fun d t => Φ d (gc M) t - Φ d (fc M) t) _
      (fun d _ => (hg d).sub (hf d))]
    refine sum_congr rfl fun d _ => ?_
    exact (congrArg₂ (· - ·) (mixed_eq_integral (hg d)) (mixed_eq_integral (hf d))).trans
      (integral_sub (hg d) (hf d)).symm
  have hw (t : (ℝ × ℝ) × ℝ) :
      W t = frame v t * ((∑ d ∈ units c.natAbs,
        trig s b (crossX r D c d t.1.1 t.1.2)) * ((8 / M : ℝ) : ℂ)) := by
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    dsimp only [Φ, mixedFn, frame, gc, fc, g]
    rw [Complex.ofReal_add, map_add, Complex.conj_ofReal, ← mul_sub, ← mul_sub, add_sub_cancel_left,
      Complex.conj_ofReal]
  have hs : ∀ t ∉ region, W t = 0 := by
    intro t ht
    rw [hw, not_ne_iff.mp (mt frame_support ht), zero_mul]
  have hcp : IsCompact region := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hp : 0 < M := by linarith
  rw [he, ← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  refine norm_setIntegral_le_of_norm_le_const hcp.measure_lt_top (fun t _ => ?_)
  rw [hw, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (frame_bound _ _)).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (CrossRam.trig_sum hc hr s b D _ _) (by positivity)

private def ramWeight (r : ℕ) (Q : ℝ) (n : ℤ) : ℝ :=
  ∑ c ∈ crossMods r Q, (c.natAbs.gcd n.natAbs : ℝ) / |(c:ℝ)|

private theorem mean_row {r : ℕ} {Q V : ℝ} (hV : 1 ≤ V) (hQ : 256 * V ≤ Q)
    (B : ℝ) (s : Finset ℤ) (b : ℤ → ℂ) :
    ‖scaledCross r Q B (trig s b) (gc (Q/(4*V))) -
      scaledCross r Q B (trig s b) (fc (Q/(4*V)))‖ ≤
      32 * V * volume.real region * ∑ n ∈ s, ‖b n‖ * ramWeight r Q n := by
  have hv : 0 < V := by linarith
  have hq : 0 < Q := by linarith
  have hm : 16 ≤ Q/(4*V) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  rw [scaledCross, scaledCross, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  unfold ramWeight
  simp_rw [mul_sum]
  rw [sum_comm (s := s)]
  refine sum_le_sum fun c hc => ?_
  obtain ⟨hc₀,hr⟩ := (mem_filter.mp hc).2
  rw [← mul_sum, ← mul_sum, ← mul_sub, ← sum_sub_distrib, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mixed_mean hm hc₀ hr _ _ s b) (by positivity)).trans_eq ?_
  rw [sum_mul, sum_mul, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  have hc' : 0 < |(c:ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hc₀)
  field_simp
  ring

private theorem ramWeight_zero (r : ℕ) {Q : ℝ} (hq : 1 ≤ Q) :
    ramWeight r Q 0 ≤ 400001 * Q := by
  calc
    _ ≤ ∑ _ ∈ crossMods r Q, (1:ℝ) := by
      refine sum_le_sum fun c hc => ?_
      rw [Int.natAbs_zero, Nat.gcd_zero_right, ← Int.cast_natCast (R := ℝ) c.natAbs,
        Int.natCast_natAbs, Int.cast_abs]
      exact div_self_le_one _
    _ ≤ ((Icc (-⌊200000*Q⌋₊ : ℤ) ⌊200000*Q⌋₊).card : ℝ) := by
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_filter_le _ _
    _ ≤ _ := by
      rw [Int.card_Icc, show ((⌊200000*Q⌋₊ : ℤ) + 1 - -⌊200000*Q⌋₊).toNat =
        2 * ⌊200000*Q⌋₊ + 1 by omega]
      push_cast
      linarith [Nat.floor_le (by linarith : 0 ≤ 200000*Q)]

private theorem row_weights (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {X Q U H : ℕ} {a : ℤ}, 1 ≤ Q → Q ≤ X →
      H ≤ U → U ≤ X → a.natAbs ≤ X → ∀ (r : ℕ) (b : ℤ → ℂ),
        (∑ n ∈ insert 0 (ns a U H), ‖b n‖ * ramWeight r Q n) ≤
          K * ((X:ℝ)^δ)^4 * ((Q:ℝ)*‖b 0‖ + ∑ n ∈ ns a U H, ‖b n‖) := by
  obtain ⟨D,hD,hd⟩ := CrossRam.sum_bound δ hδ
  let K := max 400001 D
  have hK : (400001:ℝ) ≤ K := le_max_left _ _
  have hK' : 0 < K := by linarith
  refine ⟨K, hK', ?_⟩
  intro X Q U H a hQ hQX hHU hUX haX r b
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hQ.trans hQX
  have hcost : 400001 ≤ K * ((X:ℝ)^δ)^4 :=
    hK.trans (le_mul_of_one_le_right hK'.le (one_le_pow₀ (Real.one_le_rpow hx hδ.le)))
  rw [sum_insert (by exact notMem_erase _ _ : (0:ℤ) ∉ ns a U H), mul_add, mul_sum]
  refine add_le_add ?_ (sum_le_sum fun n hn => ?_)
  · refine (mul_le_mul_of_nonneg_left (ramWeight_zero r hq) (norm_nonneg _)).trans ?_
    rw [mul_comm ‖b 0‖, mul_assoc]
    exact mul_le_mul_of_nonneg_right hcost (by positivity)
  · have h : |n| ≤ ((a.natAbs * U * H : ℕ) : ℤ) :=
      abs_le.mpr (mem_Icc.mp (mem_erase.mp hn).2)
    have h' : |(n:ℝ)| ≤ (X:ℝ)^3 := by
      have hi : |(n:ℝ)| ≤ (a.natAbs:ℝ) * U * H := by
        simpa using (Int.cast_le (R := ℝ)).mpr h
      rw [show (X:ℝ)^3 = (X:ℝ)*X*X by ring]
      exact hi.trans (by gcongr; exact hHU.trans hUX)
    rw [mul_comm ‖b n‖]
    refine mul_le_mul_of_nonneg_right ((hd r hq n (mem_erase.mp hn).1).trans ?_) (norm_nonneg _)
    calc
      _ ≤ K * (X:ℝ)^δ * ((X:ℝ)^3)^δ := by
        have hD' : D ≤ K := le_max_right _ _
        gcongr
      _ = _ := by
        rw [← Real.rpow_natCast_mul (by positivity), mul_comm ((3:ℕ):ℝ) δ,
          Real.rpow_mul_natCast (by positivity)]
        ring

private theorem cost_total {V Q H U E Z K A : ℝ}
    (hv : 0 ≤ V) (hq : V ≤ Q) (hh : 0 ≤ H) (hu : 0 ≤ U) (he : 0 ≤ E) (hk : 0 ≤ K) :
    32 * V * E * (K * Z^4) *
      (Q * (2 * (A * Z^2)^2 * H * U) + 2 * (A * Z^2)^2 * H^2 * U^2) ≤
        64 * (E + 1) * K * A^2 * Z^8 * (Q * H^2 * U^2 + Q * V * H * U) := by
  have hq' := hv.trans hq
  calc
    _ = 64 * E * K * A^2 * Z^8 * (V * H^2 * U^2 + Q * V * H * U) := by ring
    _ ≤ _ := by
      gcongr
      · linarith

theorem center_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {X Q V H U : ℕ} {B : ℝ} {a : ℤ},
      3 ≤ X → Q ≤ X → 1 ≤ V → 256*V ≤ Q → 1 ≤ H → H ≤ U → U ≤ V →
      1 ≤ B → B ≤ Q → a ≠ 0 → a.natAbs ≤ X →
      ∀ α : ℕ → ℕ → ℂ, (∀ k l, ‖α k l‖ ≤ 1) →
      (∑ r ∈ rows U,
        ‖scaledCross r Q B (fullTrig a U H α r) (gc ((Q:ℝ)/(4*V))) -
          scaledCross r Q B (fullTrig a U H α r) (fc ((Q:ℝ)/(4*V)))‖) ≤
        K * (X:ℝ)^ε * ((Q:ℝ)*(H:ℝ)^2*(U:ℝ)^2 + (Q:ℝ)*V*H*U) := by
  let δ := ε / 8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K,hK,hk⟩ := row_weights δ hδ
  obtain ⟨A,hA,ha⟩ := InverseCompletion.farey_divisors_card_le_rpow δ hδ
  let E := volume.real region
  have hE : 0 ≤ E := measureReal_nonneg
  refine ⟨64 * (E + 1) * K * A^2, by positivity, ?_⟩
  intro X Q V H U B a hX hQX hV hQV hH hHU hUV _ _ ha₀ haX α hα
  have hQ : 1 ≤ Q := by omega
  have hU := hH.trans hHU
  have hUX : U ≤ X := by omega
  have hq : (V:ℝ) ≤ Q := by exact_mod_cast (show V ≤ Q by omega)
  have hv : (1:ℝ) ≤ V := by exact_mod_cast hV
  have hvq : 256 * (V:ℝ) ≤ Q := by exact_mod_cast hQV
  let Z := (X:ℝ)^δ
  have hz : 1 ≤ Z := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) hδ.le
  have hz8 : (X:ℝ)^ε = Z^8 := by
    unfold Z
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    dsimp only [δ]
    push_cast
    ring
  have hdiv (n : ℕ) (hn : 1 ≤ n) (hnu : n ≤ U^2) : (n.divisors.card:ℝ) ≤ A * Z^2 := by
    have hn' : (n:ℝ) ≤ (X:ℝ)^2 := by exact_mod_cast hnu.trans (Nat.pow_le_pow_left hUX _)
    refine (ha n hn).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (Real.rpow_le_rpow (by positivity) hn' hδ.le).trans_eq ?_
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm ((2:ℕ):ℝ) δ,
      Real.rpow_mul_natCast (by positivity)]
  have hD := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (n := 2) hz)
  obtain ⟨hzero,_,hall⟩ := Collisions.moments ha₀ hU hHU hα hD hdiv (ns a U H)
  rw [hz8]
  refine le_trans ?_ (cost_total (H := (H:ℝ)) (U := (U:ℝ)) (Z := Z) (A := A)
    (by positivity) hq (by positivity) (by positivity) hE hK.le)
  let L := 32 * (V:ℝ) * E
  calc
    _ ≤ ∑ r ∈ rows U, L * (K * Z^4) *
        ((Q:ℝ) * ‖cSum a U H α r 0‖ + ∑ n ∈ ns a U H, ‖cSum a U H α r n‖) := by
      refine sum_le_sum fun r _ => ?_
      rw [mul_assoc L]
      exact (mean_row (r := r) hv hvq B (insert 0 (ns a U H)) (cSum a U H α r)).trans
        (mul_le_mul_of_nonneg_left (hk hQ hQX hHU hUX haX r (cSum a U H α r))
          (show 0 ≤ L by unfold L; positivity))
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hzero
        (by positivity)) hall) (by unfold L; positivity)

end GBLin.SplitGeo

end

end

/- SplitGeoTarget -/
section

/-!
Adapted from GeomShiftedMain.lean, FouvryIwaniec1992Tau3ApAverage18over34.
Both horizontal coordinates now use C/B. Keep the exact shifted argument
of the second test and the zero frequency of the first. Positivity follows
only after recombining all the rows for each signed modulus.
-/
noncomputable section

open Finset MeasureTheory ComplexConjugate Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom
namespace GBLin.SplitGeo
private def signedMods (C : ℝ) : Finset ℤ :=
  (Icc (-⌊200000*C⌋₊ : ℤ) ⌊200000*C⌋₊).erase 0

private theorem cross_eq_filter (r : ℕ) (C : ℝ) :
    crossMods r C = (signedMods C).filter (fun c => r.Coprime c.natAbs) := by
  ext c
  simp only [crossMods, signedMods, mem_filter, mem_erase]
  tauto

private def entry (a : ℤ) (C M B : ℝ) (H U : ℕ) (α : ℕ → ℕ → ℂ)
    (c : ℤ) (d r : ℕ) : JPoint → ℂ :=
  mixedFn β₀ β₀ (fullTrig a U H α r) (gc M)
    (c/C) (crossX r (C/B) c d) (crossY (C/B) c d)

private theorem entry_int (a : ℤ) (C M B : ℝ) (H U : ℕ) (α : ℕ → ℕ → ℂ)
    (c : ℤ) (d r : ℕ) : Integrable (entry a C M B H U α c d r) := by
  have hm : Measurable (gc M) :=
    Complex.continuous_ofReal.measurable.comp ((f_measurable M).add measurable_const)
  unfold entry fullTrig
  apply mixed_integrable β₀_good β₀_good (trig_continuous _ _).measurable hm
  · refine ⟨max (∑ n ∈ insert 0 (ns a U H), ‖cSum a U H α r n‖) 1, fun x =>
      ⟨(trig_bound _ _ x).trans (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩⟩
    rw [gc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (g_nonneg M x)]
    exact g_le_one M x
  · unfold crossX Function.uncurry
    fun_prop
  · unfold crossY Function.uncurry
    fun_prop

private theorem row_eq (a : ℤ) (C M B : ℝ) (H U : ℕ) (α : ℕ → ℕ → ℂ) (r : ℕ) :
    scaledCross r C B (fullTrig a U H α r) (gc M) =
      ∑ c ∈ signedMods C, if r.Coprime c.natAbs then
        ∑ d ∈ units c.natAbs, ((C / |(c:ℝ)| : ℝ) : ℂ) *
          ∫ w, entry a C M B H U α c d r w
        else 0 := by
  rw [← sum_filter, ← cross_eq_filter, scaledCross]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  exact congrArg (fun z : ℂ => ((C / |(c:ℝ)| : ℝ) : ℂ) * z)
    (mixed_eq_integral (entry_int a C M B H U α c d r))

private def combined (a : ℤ) (C M B : ℝ) (H U : ℕ) (α : ℕ → ℕ → ℂ)
    (c : ℤ) (d : ℕ) (w : JPoint) : ℝ :=
  (∑ r ∈ (rows U).filter (fun r => r.Coprime c.natAbs), entry a C M B H U α c d r w).re

private theorem combined_int (a : ℤ) (C M B : ℝ) (H U : ℕ) (α : ℕ → ℕ → ℂ)
    (c : ℤ) (d : ℕ) : Integrable (combined a C M B H U α c d) := by
  unfold combined
  exact (integrable_finsetSum _ (fun r _ => entry_int a C M B H U α c d r)).re

private theorem sum_rows_eq (a : ℤ) (C M B : ℝ) (H U : ℕ) (α : ℕ → ℕ → ℂ) :
    (∑ r ∈ rows U, (scaledCross r C B (fullTrig a U H α r) (gc M)).re) =
      ∑ c ∈ signedMods C, ∑ d ∈ units c.natAbs,
        C / |(c : ℝ)| * ∫ w, combined a C M B H U α c d w := by
  rw [← Complex.re_sum]
  simp_rw [row_eq a C M B H U α]
  rw [sum_comm, Complex.re_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_filter, sum_comm, Complex.re_sum]
  refine sum_congr rfl fun d _ => ?_
  let S := (rows U).filter (fun r => r.Coprime c.natAbs)
  have hi : ∀ r ∈ S, Integrable (entry a C M B H U α c d r) :=
    fun r _ => entry_int a C M B H U α c d r
  rw [← mul_sum, ← integral_finsetSum S hi, Complex.re_ofReal_mul]
  exact congrArg (fun x : ℝ => C / |(c:ℝ)| * x)
    (integral_re (𝕜 := ℂ) (integrable_finsetSum S hi)).symm

private theorem fullTrig_eq (a : ℤ) (U H : ℕ) (α : ℕ → ℕ → ℂ) (r : ℕ) (x : ℝ) :
    fullTrig a U H α r x = cSum a U H α r 0 + trig (ns a U H) (cSum a U H α r) x := by
  rw [fullTrig, trig, sum_insert (by simp [ns] : (0:ℤ) ∉ ns a U H), trig]
  simp [expo]

private theorem entry_eq (a : ℤ) (C M B : ℝ) (H U : ℕ) (α : ℕ → ℕ → ℂ)
    (c : ℤ) (d r : ℕ) (w : JPoint) :
    entry a C M B H U α c d r w =
      (JFn β₀ β₀ (c/C) w * (g M (crossY (C/B) c d w.1.1 w.1.2) : ℂ)) *
      (cSum a U H α r 0 + trig (ns a U H) (cSum a U H α r)
        (-((d*r).gcdA c.natAbs:ℝ)/(c:ℝ) + C/B * w.1.2 / ((c:ℝ)*w.1.1) / r)) := by
  have hx : crossX r (C/B) c d w.1.1 w.1.2 = -((d*r).gcdA c.natAbs:ℝ)/(c:ℝ) +
      C/B * w.1.2 / ((c:ℝ)*w.1.1) / r := by
    unfold crossX
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  simp only [entry, mixedFn, JFn, hx, gc, fullTrig_eq, Complex.conj_ofReal]
  ring

private theorem combined_eq {c : ℤ} {d U : ℕ} (a : ℤ) (C M B : ℝ) (H : ℕ)
    (α : ℕ → ℕ → ℂ) (hc : 1 ≤ c.natAbs) (hd : d ∈ units c.natAbs)
    (hU : 1 ≤ U) (w : JPoint) :
    combined a C M B H U α c d w =
      (JFn β₀ β₀ (c/C) w).re * g M (crossY (C/B) c d w.1.1 w.1.2) *
      ‖shifted (if 0 < c then a else -a) c.natAbs d U H α
        (if 0 < c then C/B * w.1.2 / ((c:ℝ)*w.1.1) else -(C/B * w.1.2 / ((c:ℝ)*w.1.1)))‖ ^ 2 := by
  unfold combined
  simp_rw [entry_eq]
  rw [← mul_sum, shifted_eq a H hc hd hU α]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem combined_nonneg {c : ℤ} {d U : ℕ} (a : ℤ) (C M B : ℝ) (H : ℕ)
    (α : ℕ → ℕ → ℂ) (hc : 1 ≤ c.natAbs) (hd : d ∈ units c.natAbs)
    (hU : 1 ≤ U) (w : JPoint) :
    0 ≤ combined a C M B H U α c d w := by
  rw [combined_eq a C M B H α hc hd hU]
  refine mul_nonneg (mul_nonneg ?_ (g_nonneg _ _)) (sq_nonneg _)
  unfold JFn β₀
  split_ifs <;> simp

private theorem units_sub {Q V c : ℕ} (hQV : 256*V ≤ Q)
    (hc : c ∈ Ioc (Q/2) Q) : Recip.units c 0 V ⊆ units c := by
  intro d hd
  obtain ⟨⟨_, hd⟩, hd'⟩ := Recip.mem_units.mp hd
  have := (mem_Ioc.mp hc).1
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), hd'⟩

private theorem mods_sub (Q : ℕ) :
    (Ioc (Q/2) Q).image (fun c : ℕ => (c : ℤ)) ⊆ signedMods Q := by
  intro i hi
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hi
  obtain ⟨hc,hc'⟩ := mem_Ioc.mp hc
  have hfl : Q ≤ ⌊200000 * (Q : ℝ)⌋₊ :=
    Nat.le_floor (by linarith [(Nat.cast_nonneg (α := ℝ) Q)])
  exact mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩

private theorem half_scale {Q c : ℕ} (hc : c ∈ Ioc (Q/2) Q) :
    1/2 ≤ (c:ℝ)/Q ∧ (c:ℝ)/Q ≤ 1 := by
  obtain ⟨hc,hc'⟩ := mem_Ioc.mp hc
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast show 0 < Q by omega
  rw [le_div_iff₀ hQ, div_le_iff₀ hQ, one_mul]
  have h : (Q:ℝ) ≤ 2 * c := by exact_mod_cast show Q ≤ 2*c by omega
  exact ⟨by linarith, by exact_mod_cast hc'⟩

private theorem hJbox {z u t y : ℝ} (hz : 1/2 ≤ z) (hz' : z ≤ 1)
    (hu : u ∈ Set.Icc (1:ℝ) 2) (ht : t ∈ Set.Icc (1:ℝ) 2)
    (hy : y ∈ Set.Icc (0:ℝ) 1) : JFn β₀ β₀ z ((u,z*u*t),y) = 1 := by
  obtain ⟨hu,hu'⟩ := hu
  obtain ⟨ht,ht'⟩ := ht
  obtain ⟨hy,hy'⟩ := hy
  have hz0 : 0 < z := by linarith
  have hu0 : 0 < u := by linarith
  have ht0 : 0 < t := by linarith
  have hu1 : 1/2 ≤ z*u*t := calc
    _ ≤ z*1*1 := by simpa using hz
    _ ≤ z*u*t := by gcongr
  have hu2 : z*u*t ≤ 1*2*2 := by gcongr
  have hd : z / (u*(z*u*t)) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ z*u*t by positivity)]
  have hd0 : 0 ≤ z / (u*(z*u*t)) := by positivity
  have hb₁ : β₀ (u,y) = 1 := by
    rw [β₀, ite_eq_left]
    exact ⟨by dsimp; linarith, by dsimp; linarith, abs_le.mpr ⟨by dsimp; linarith, by dsimp; linarith⟩⟩
  have hb₂ : β₀ (z*u*t,y-z/(u*(z*u*t))) = 1 := by
    rw [β₀, ite_eq_left]
    exact ⟨by dsimp; linarith, by dsimp; linarith, abs_le.mpr ⟨by dsimp; linarith, by dsimp; linarith⟩⟩
  simp only [JFn, hb₁, hb₂, map_one, mul_one]


private theorem hgbox {Q V c d : ℕ} {u t B : ℝ} (hV : 1 ≤ V) (hQV : 256*V ≤ Q)
    (hc : c ∈ Ioc (Q/2) Q) (hd : d ≤ V) (hB : 1 ≤ B) (hBQ : B ≤ Q)
    (hu : 1 ≤ u) (ht : 1 ≤ t) :
    g ((Q:ℝ)/(4*V)) (crossY ((Q:ℝ)/B) (c:ℤ) d u ((c:ℝ)/Q * u * t)) = 1 := by
  have hc0 : 0 < c := by have := (mem_Ioc.mp hc).1; omega
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast show 0 < Q by omega
  have h1 : (Q:ℝ) ≤ 2 * c := by
    have := (mem_Ioc.mp hc).1
    exact_mod_cast show Q ≤ 2*c by omega
  have hV0 : (1:ℝ) ≤ V := by exact_mod_cast hV
  have hu0 := zero_lt_one.trans_le hu
  have ht0 := zero_lt_one.trans_le ht
  have hB0 := zero_lt_one.trans_le hB
  have hy : crossY ((Q:ℝ)/B) (c:ℤ) d u ((c:ℝ)/Q * u * t) =
      (d:ℝ)/c - B / ((c:ℝ)^2 * t) := by
    rw [crossY, Int.cast_natCast]
    field_simp
  rw [hy]
  apply g_one
  · rw [le_div_iff₀ (by positivity)]
    exact_mod_cast show 16*(4*V) ≤ Q by omega
  · have h₁ : (d:ℝ)/c ≤ 2*V/Q := by
      rw [div_le_div_iff₀ (by positivity) hQ]
      calc
        _ ≤ (V:ℝ) * (2*c) := by gcongr
        _ = _ := by ring
    have h₂ : B / ((c:ℝ)^2 * t) ≤ 4/Q := by
      rw [div_le_div_iff₀ (by positivity) hQ]
      calc
        _ ≤ (2*(c:ℝ)) * (2*c) := by gcongr; exact hBQ.trans h1
        _ = 4 * ((c:ℝ)^2 * 1) := by ring
        _ ≤ _ := by gcongr
    rw [div_div_eq_mul_div, abs_le]
    have h₃ : 2*(V:ℝ)/Q ≤ 3*(4*V)/Q :=
      div_le_div_of_nonneg_right (by linarith) hQ.le
    have h₄ : (4:ℝ)/Q ≤ 3*(4*V)/Q :=
      div_le_div_of_nonneg_right (by linarith) hQ.le
    constructor
    · linarith only [h₂,h₄,show 0 ≤ (d:ℝ)/c by positivity]
    · linarith only [h₁,h₃,show 0 ≤ B / ((c:ℝ)^2 * t) by positivity]

private theorem combined_target (a : ℤ) {Q V c d U : ℕ} {B : ℝ} (H : ℕ) (α : ℕ → ℕ → ℂ)
    (hV : 1 ≤ V) (hQV : 256*V ≤ Q) (hU : 1 ≤ U) (hB : 1 ≤ B) (hBQ : B ≤ Q)
    (hc : c ∈ Ioc (Q/2) Q) (hd : d ∈ Recip.units c 0 V) (u : ℝ) (hu : u ∈ Set.Icc (1:ℝ) 2)
    (t : ℝ) (ht : t ∈ Set.Icc (1:ℝ) 2) (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    combined a Q ((Q:ℝ)/(4*V)) B H U α c d ((u, (c:ℝ)/Q * u * t),y) =
      ‖shifted a c d U H α (t/B)‖ ^ 2 := by
  have hm := half_scale hc
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast show 0 < Q by omega
  have hc0 : 0 < c := by have := (mem_Ioc.mp hc).1; omega
  have hc1 : 1 ≤ (c:ℤ).natAbs := by omega
  have hd1 : d ∈ units (c:ℤ).natAbs := by simpa using units_sub hQV hc hd
  have he : (Q:ℝ)/B * ((c:ℝ)/Q * u * t) / ((c:ℝ)*u) = t/B := by
    have hu0 := zero_lt_one.trans_le hu.1
    have hB0 := zero_lt_one.trans_le hB
    field_simp
  rw [combined_eq a _ _ B H α hc1 hd1 hU]
  simp only [Int.cast_natCast, Int.natAbs_natCast, ite_eq_left (show (0 : ℤ) < c by omega),
    hJbox hm.1 hm.2 hu ht hy, hgbox hV hQV hc (Recip.mem_units.mp hd).1.2 hB hBQ hu.1 ht.1,
    Complex.one_re, one_mul, he]

private theorem single_bound (a : ℤ) {Q V c d U : ℕ} {B : ℝ} (H : ℕ) (α : ℕ → ℕ → ℂ)
    (hV : 1 ≤ V) (hQV : 256*V ≤ Q) (hU : 1 ≤ U) (hB : 1 ≤ B) (hBQ : B ≤ Q)
    (hc : c ∈ Ioc (Q/2) Q) (hd : d ∈ Recip.units c 0 V) :
    (∫ t in Set.Icc (1:ℝ) 2, ‖shifted a c d U H α (t/B)‖ ^ 2) ≤
      (Q:ℝ) / |((c:ℤ):ℝ)| * ∫ w, combined a Q ((Q:ℝ)/(4*V)) B H U α c d w := by
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast show 0 < Q by omega
  have hc0 : 0 < c := by have := (mem_Ioc.mp hc).1; omega
  have hc1 : 1 ≤ (c:ℤ).natAbs := by omega
  have hd1 : d ∈ units (c:ℤ).natAbs := by simpa using units_sub hQV hc hd
  have hz : 0 < (c:ℝ)/Q := by positivity
  have hl := shifted_lower_aux hz (combined_int a Q ((Q:ℝ)/(4*V)) B H U α c d)
    (combined_nonneg a _ _ B H α hc1 hd1 hU) (f := fun t => ‖shifted a c d U H α (t/B)‖ ^ 2)
    (fun t => sq_nonneg _)
    (fun u hu t ht y hy => (combined_target a H α hV hQV hU hB hBQ hc hd u hu t ht y hy).ge)
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (show 0 ≤ (Q:ℝ)/c by positivity))
  rw [← mul_assoc, div_mul_div_cancel₀ (by positivity : (c:ℝ) ≠ 0), div_self hQ.ne', one_mul]

theorem mixed_lower (a : ℤ) {Q V H U : ℕ} {B : ℝ} (hV : 1 ≤ V)
    (hQV : 256*V ≤ Q) (hU : 1 ≤ U) (hB : 1 ≤ B) (hBQ : B ≤ Q)
    (α : ℕ → ℕ → ℂ) :
    blockIntegral a Q V H U B α ≤
      ∑ r ∈ rows U, (scaledCross r Q B (fullTrig a U H α r) (gc ((Q:ℝ)/(4*V)))).re := by
  rw [blockIntegral, sum_rows_eq]
  let f (c : ℤ) (d : ℕ) := (Q : ℝ) / |(c:ℝ)| *
    ∫ w, combined a Q ((Q:ℝ)/(4*V)) B H U α c d w
  have hn (c : ℤ) (hc : c ∈ signedMods Q) (d : ℕ) (hd : d ∈ units c.natAbs) : 0 ≤ f c d := by
    have h := (mem_erase.mp hc).1
    have hc' : 1 ≤ c.natAbs := by omega
    exact mul_nonneg (by positivity) (integral_nonneg (combined_nonneg a _ _ B H α hc' hd hU))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (mods_sub Q)
    (fun c hc _ => sum_nonneg (hn c hc)))
  rw [sum_image (show Set.InjOn (fun c : ℕ => (c:ℤ)) (↑(Ioc (Q/2) Q)) by
    intro x _ y _ h; exact Int.ofNat_inj.mp h)]
  refine sum_le_sum fun c hc => ?_
  have hm : (c:ℤ) ∈ signedMods Q := mods_sub Q (mem_image_of_mem _ hc)
  have hs : Recip.units c 0 V ⊆ units (c:ℤ).natAbs := by simpa using units_sub hQV hc
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun d hd _ => hn c hm d hd))
  exact sum_le_sum fun d hd => single_bound a H α hV hQV hU hB hBQ hc hd

end GBLin.SplitGeo

end

end

/- SplitGeoMix -/
section

/-! A uniform energy estimate with a free saving parameter. The paired sum
uses the Fricke Cauchy bound from the Fouvry-Iwaniec mean theorem.
All oscillations, including the zero mode, are retained until after
the orbital integrals have been expanded. -/

noncomputable section
namespace GBLin.SplitGeo
open MeasureTheory Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom Finset

private theorem paired_sq {Q B M : ℝ} {U : ℕ} (hQ : 0 < Q) (hB : 0 < B)
    (hM : 32 ≤ M) (hU : 256 ≤ U^2) (s : Finset ℤ) (b : ℕ → ℤ → ℂ) :
    let F := fun r : ℕ => seed (r * B) (trig s (b r)) β₀
    let G := seed (Q^2/B) (fc M) β₀
    0 ≤ (∑ r ∈ rows U, (dot r G G).re) ∧
    (∑ r ∈ rows U, ‖scaledCross r Q B (trig s (b r)) (fc M)‖)^2 ≤
      (∑ r ∈ rows U, (dot r (F r) (F r)).re) * ∑ r ∈ rows U, (dot r G G).re := by
  have hf : Measurable (fc M) := Complex.measurable_ofReal.comp (f_measurable M)
  have hb (x : ℝ) : ‖fc M x‖ ≤ 2 := by
    rw [fc, Complex.norm_real, Real.norm_eq_abs]
    exact f_bound (by linarith) x
  have hp : Function.Periodic (fc M) 1 := fun x => congrArg Complex.ofReal (f_periodic M x)
  have hG := chartTest_seed (T := Q^2/B) (by positivity) β₀_good hf ⟨2,hb⟩
  have hF (r : ℕ) (hr : r ∈ rows U) :
      ChartTest (seed (r*B) (trig s (b r)) β₀) := by
    have hr₀ := (mem_Icc.mp (mem_filter.mp hr).1).1
    exact chartTest_seed (by positivity) β₀_good (trig_continuous _ _).measurable ⟨_,trig_bound _ _⟩
  refine ⟨sum_nonneg fun r _ => dot_nonneg r hG,
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun r hr => dot_nonneg r (hF r hr))
      (fun r _ => dot_nonneg r hG) ?_⟩
  intro r hr
  have h₂ : 2 ≤ r := by have := (mem_filter.mp hr).2; omega
  have hI : ∃ K : ℝ, ∀ x, ‖trig s (b r) x‖ ≤ K ∧ ‖fc M x‖ ≤ K :=
    ⟨max (∑ n ∈ s, ‖b r n‖) 2, fun x => ⟨(trig_bound s (b r) x).trans (le_max_left _ _),
      (hb x).trans (le_max_right _ _)⟩⟩
  rw [← scaled_fricke h₂ hQ hB (trig_continuous _ _).measurable hf hI (trig_periodic _ _) hp]
  exact fricke_norm_dot_sq_le r (hF r hr) hG

private theorem cross_cost {C D A B Q U V H z F G S : ℝ}
    (hC : 0 < C) (hD : 0 < D) (hA : 0 ≤ A) (hB : 0 < B) (hQ : 0 ≤ Q)
    (hV : 0 ≤ V) (hz : 0 ≤ z)
    (h₁ : H^2 ≤ z^2 * V) (h₂ : H^2*U^2 ≤ z^2 * Q * V)
    (hf : F ≤ C*A*B*U^4*H^2) (hg : G ≤ D*A*(Q*V/B)*(U^2+Q))
    (hg₀ : 0 ≤ G) (hs : S^2 ≤ F*G) :
    S ≤ Real.sqrt (2*C*D)*A*z*Q*V*U^2 := by
  have hsum : H^2*U^2 + H^2*Q ≤ 2*(z^2*Q*V) :=
    (add_le_add h₂ (mul_le_mul_of_nonneg_right h₁ hQ)).trans_eq (by ring)
  apply le_of_sq_le_sq _ (by positivity)
  refine (hs.trans (mul_le_mul hf hg hg₀ (by positivity))).trans ?_
  calc
    _ = C*D*A^2*Q*V*U^4 * (H^2*U^2 + H^2*Q) := by field_simp
    _ ≤ C*D*A^2*Q*V*U^4 * (2*(z^2*Q*V)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by
      simp only [mul_pow, Real.sq_sqrt (show 0 ≤ 2*C*D by positivity)]
      ring

private theorem error_cost {E A Q U V H z : ℝ}
    (hE : 0 < E) (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hU : 0 ≤ U)
    (hV : 0 ≤ V) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (h₁ : H^2 ≤ z^2 * V) (h₂ : H ≤ z*U) :
    E*A*(Q*H^2*U^2 + Q*V*H*U) ≤ 2*E*A*z*Q*V*U^2 := by
  have ht := h₁.trans (mul_le_mul_of_nonneg_right (pow_le_of_le_one hz hz' (by decide : 2 ≠ 0)) hV)
  calc
    _ ≤ E*A*(Q*(z*V)*U^2 + Q*V*(z*U)*U) := by gcongr
    _ = _ := by ring

private theorem core_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Q V H U : ℕ} {B z : ℝ} {a : ℤ},
      3 ≤ X → Q ≤ X → 1 ≤ V → 256*V ≤ Q → 1 ≤ H → H^2 ≤ U → U ≤ V →
      Q ≤ U^2*V → 1 ≤ B → B*H ≤ U → a ≠ 0 → a.natAbs ≤ X →
      0 ≤ z → z ≤ 1 → (H:ℝ)^2 ≤ z^2*V →
      (H:ℝ)^2*(U:ℝ)^2 ≤ z^2*Q*V → (H:ℝ) ≤ z*U →
      ∀ α : ℕ → ℕ → ℂ, (∀ k l, ‖α k l‖ ≤ 1) →
        blockIntegral a Q V H U B α ≤ C * (X:ℝ)^ε * z * Q * V * (U:ℝ)^2 := by
  obtain ⟨C,hC,hf⟩ := first_energy ε hε
  obtain ⟨D,hD,hg⟩ := second_energy ε hε
  obtain ⟨E,hE,he⟩ := center_bound ε hε
  refine ⟨2*E + Real.sqrt (2*C*D), by positivity, ?_⟩
  intro X Q V H U B z a hX hQX hV hQV hH hHU hUV hQU hB hBU ha haX hz hz' hz₁ hz₂ hz₃ α hα
  have hHU' : H ≤ U := (Nat.le_self_pow (by decide : 2 ≠ 0) H).trans hHU
  have hU := hH.trans hHU'
  have hUQ : U ≤ Q := by omega
  have hQ : 0 < Q := by omega
  have hQ' : 0 < (Q:ℝ) := by positivity
  have hB' : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hBQ : B ≤ (Q:ℝ) :=
    (le_mul_of_one_le_right hB'.le (by exact_mod_cast hH : 1 ≤ (H:ℝ))).trans
      (hBU.trans (by exact_mod_cast hUQ))
  have hU₂ : 256 ≤ U^2 := Nat.le_of_mul_le_mul_right (hQV.trans hQU) hV
  let M := (Q:ℝ)/(4*V)
  have hM : 32 ≤ M := by
    apply (le_div_iff₀ (by positivity : 0 < (4:ℝ)*V)).mpr
    linarith only [show (256:ℝ)*V ≤ Q by exact_mod_cast hQV, Nat.cast_nonneg (α := ℝ) V]
  let P := fun r => scaledCross r Q B (fullTrig a U H α r) (gc M)
  let R := fun r => scaledCross r Q B (fullTrig a U H α r) (fc M)
  have h₁ := hf hX (hUQ.trans hQX) hH hHU hB hBU ha haX α hα
  have h₂ := hg hV hQV hU hUV hQU hB hBQ
  have h₃ := he hX hQX hV hQV hH hHU' hUV hB hBQ ha haX α hα
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg Q) (by exact_mod_cast hQX : (Q:ℝ) ≤ X) hε.le
  obtain ⟨hpos,hcross⟩ := paired_sq hQ' hB' hM hU₂ (insert 0 (ns a U H)) (cSum a U H α)
  have hc : (∑ r ∈ rows U, ‖R r‖) ≤
      Real.sqrt (2*C*D)*(X:ℝ)^ε*z*Q*V*(U:ℝ)^2 := by
    exact cross_cost hC hD (by positivity) hB' hQ'.le (by positivity) hz hz₁ hz₂
      h₁ (h₂.trans (by gcongr)) hpos hcross
  have hd : (∑ r ∈ rows U, ‖P r - R r‖) ≤
      2*E*(X:ℝ)^ε*z*Q*V*(U:ℝ)^2 :=
    h₃.trans (error_cost hE (by positivity) hQ'.le (by positivity)
      (by positivity) hz hz' hz₁ hz₃)
  calc
    _ ≤ ∑ r ∈ rows U, (P r).re := mixed_lower a hV hQV hU hB hBQ α
    _ ≤ ∑ r ∈ rows U, (‖P r - R r‖ + ‖R r‖) := by
      refine sum_le_sum fun r _ => (Complex.re_le_norm _).trans ?_
      exact norm_le_norm_sub_add _ _
    _ ≤ _ := by rw [sum_add_distrib]; exact (add_le_add hd hc).trans_eq (by ring)

/-- A version convenient for choosing powers of the large parameter.
The final hypotheses control the slope of the compact averaging interval,
the two self-energies, and the constant Fourier mode. -/
theorem energy_core (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Q V H U : ℕ} {z : ℝ} {a : ℤ},
      3 ≤ X → Q ≤ X → 1 ≤ V → 256*V ≤ Q → 1 ≤ H → H^2 ≤ U → U ≤ V →
      Q ≤ U^2*V → a ≠ 0 → a.natAbs ≤ X → (a.natAbs:ℝ)*(H:ℝ)^2 ≤ (U:ℝ)^2 →
      0 ≤ z → z ≤ 1 → (H:ℝ)^2 ≤ z^2*V →
      (H:ℝ)^2*(U:ℝ)^2 ≤ z^2*Q*V → (H:ℝ) ≤ z*U →
      ∀ α : ℕ → ℕ → ℂ, (∀ k l, ‖α k l‖ ≤ 1) →
        energy a Q V H U α ≤ C * (X:ℝ)^ε * z * Q * V * (U:ℝ)^2 := by
  obtain ⟨C,hC,hc⟩ := core_bound ε hε
  refine ⟨400*C, by positivity, ?_⟩
  intro X Q V H U z a hX hQX hV hQV hH hHU hUV hQU ha haX hsl hz hz' hz₁ hz₂ hz₃ α hα
  have hh : H ≤ U := (Nat.le_self_pow (by decide : 2 ≠ 0) H).trans hHU
  have hu : 0 < (U:ℝ) := by exact_mod_cast hH.trans hh
  let B := max 1 ((a.natAbs:ℝ)*H/U)
  have hB : 1 ≤ B := le_max_left _ _
  have h₁ : (a.natAbs:ℝ)*H ≤ B*U := (div_le_iff₀ hu).mp (le_max_right _ _)
  have h₂ : B*H ≤ (U:ℝ) := by
    unfold B
    rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg H), one_mul]
    refine max_le (by exact_mod_cast hh) ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hu, mul_assoc, ← sq, ← sq]
    exact hsl
  have hb := hc hX hQX hV hQV hH hHU hUV hQU hB h₂ ha haX hz hz' hz₁ hz₂ hz₃
  exact (remove_phase (lt_of_lt_of_le zero_lt_one hB) h₁ hb α hα).trans_eq (by ring)

end GBLin.SplitGeo

end

end

/- SplitGeoRange -/
section

/-! The mixed energy on the dyadic ranges of the two sieves. The variable g
allows the common divisor to be extracted before applying the estimate. -/

noncomputable section
namespace GBLin.SplitGeo
open Filter Real

private theorem exponent_budget {X Q V H U G A : ℝ}
    (hX : 1 ≤ X) (hx : log 256 ≤ 0.000001 * log X)
    (hQ : 0 < Q) (hV : 0 < V) (hH : 1 ≤ H) (hU : 0 < U) (hG : 1 ≤ G)
    (ha : 0 < A) (huv : U ≤ V)
    (hq : Q*G ≤ 2*X^(0.5714:ℝ))
    (hv : V ≤ 2*X^(0.2857:ℝ))
    (hu : U*V*G ≤ 4*X^(0.5714:ℝ))
    (hh : H*X ≤ 2*X^(0.000001:ℝ)*Q*U*V*G)
    (ha' : A ≤ X^(0.281:ℝ)) :
    let z := X^(-(0.00004:ℝ))
    Q ≤ X ∧ 256*V ≤ Q ∧ H^2 ≤ U ∧ Q ≤ U^2*V ∧ A ≤ X ∧ A*H^2 ≤ U^2 ∧
      z ≤ 1 ∧ H^2 ≤ z^2*V ∧ H^2*U^2 ≤ z^2*Q*V ∧ H ≤ z*U := by
  have x := log_nonneg hX
  have t := log_nonneg hH
  have g := log_nonneg hG
  have m : log 2 ≤ 0.000001 * log X :=
    (log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 256)).trans hx
  have m' : log 4 ≤ 0.000001 * log X :=
    (log_le_log (by norm_num : (0:ℝ) < 4) (by norm_num : (4:ℝ) ≤ 256)).trans hx
  have uv := log_le_log hU huv
  have q := log_le_log (by positivity) hq
  have v := log_le_log hV hv
  have u := log_le_log (by positivity) hu
  have h := log_le_log (by positivity) hh
  have a := log_le_log ha ha'
  simp (disch := positivity) only [log_mul, log_rpow] at q v u h a
  have d : log H - log U ≤ -(0.14289:ℝ) * log X := by
    linarith only [x, m, q, v, h]
  have l : log U ≤ (0.285701:ℝ) * log X := by
    linarith only [uv,v,m]
  have l' : 2 * log H - log U ≤ -(0.00009:ℝ) * log X := by
    linarith only [x, m, q, v, h, l]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    try simp (disch := positivity) only [log_mul, log_pow, log_rpow, log_one, Nat.cast_ofNat]
  · linarith only [x,q,g,m]
  · linarith only [x,t,v,m,m',u,h,hx]
  · linarith only [x,l']
  · linarith only [x,t,q,g,h,v,m]
  · linarith only [x,a]
  · linarith only [x,d,a]
  · linarith only [x]
  · linarith only [x,l',uv]
  · linarith only [x,h,l,q,u,m,m']
  · linarith only [x,d]

theorem energy_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in Filter.atTop,
    ∀ {Q V H U g : ℕ} {a : ℤ},
      1 ≤ Q → 1 ≤ V → 1 ≤ H → 1 ≤ U → 1 ≤ g → U ≤ V →
      (Q:ℝ)*g ≤ 2*(X:ℝ)^(0.5714:ℝ) →
      (V:ℝ) ≤ 2*(X:ℝ)^(0.2857:ℝ) →
      (U:ℝ)*V*g ≤ 4*(X:ℝ)^(0.5714:ℝ) →
      (H:ℝ)*X ≤ 2*(X:ℝ)^(0.000001:ℝ)*Q*U*V*g →
      a ≠ 0 → (a.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) →
      ∀ α : ℕ → ℕ → ℂ, (∀ k l, ‖α k l‖ ≤ 1) →
      Dwork.Tau.Mean.energy a Q V H U α ≤
        C * (X:ℝ)^(-(0.00003:ℝ)) * Q * V * (U:ℝ)^2 := by
  obtain ⟨C,hC,hc⟩ := energy_core 0.00001 (by norm_num)
  refine ⟨C,hC,?_⟩
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3, ht.eventually (eventually_ge_atTop
    (1000000*log 256))] with X hX hx'
  intro Q V H U g a hQ hV hH hU hg hUV hq hv hu hh ha ha' α hα
  have hx : log 256 ≤ 0.000001 * log (X:ℝ) := by
    change 1000000 * log 256 ≤ log (X:ℝ) at hx'
    linarith
  have x₁ : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have x₀ := zero_lt_one.trans_le x₁
  have a₀ := Int.natAbs_pos.mpr ha
  obtain ⟨hqX,hQV,hhU,hQU,haX,haH,hz,hz₁,hz₂,hz₃⟩ :=
    exponent_budget x₁ hx (by positivity) (by positivity) (by exact_mod_cast hH)
      (by positivity) (by exact_mod_cast hg) (by positivity) (by exact_mod_cast hUV)
      hq hv hu hh ha'
  refine (hc hX (by exact_mod_cast hqX) hV (by exact_mod_cast hQV)
    hH (by exact_mod_cast hhU) hUV (by exact_mod_cast hQU) ha (by exact_mod_cast haX)
    haH (by positivity) hz hz₁ hz₂ hz₃ α hα).trans_eq ?_
  rw [mul_assoc C, ← Real.rpow_add x₀, show (0.00001:ℝ) + -0.00004 = -0.00003 by norm_num]

end GBLin.SplitGeo

end

end
