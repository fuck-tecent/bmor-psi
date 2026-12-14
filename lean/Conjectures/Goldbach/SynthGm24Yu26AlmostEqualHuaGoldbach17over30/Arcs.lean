import Conjectures.Goldbach.SynthGm24Yu26AlmostEqualHuaGoldbach17over30.Base

open Finset MeasureTheory
open scoped Classical

noncomputable section

namespace YuAlmostEqual

def arc (Δ : ℝ) (qa : ℕ × ℕ) : Set ℝ :=
  Set.Ioc (ratCenter qa.1 qa.2 - Δ) (ratCenter qa.1 qa.2 + Δ)

def majorSet (Q : ℕ) (Δ : ℝ) : Set ℝ := ⋃ qa ∈ arcReps Q, arc Δ qa

def minorSet (Q : ℕ) (Δ : ℝ) : Set ℝ := Set.Ioc Δ (Δ+1) \ majorSet Q Δ

theorem measurable_minorSet (Q : ℕ) (Δ : ℝ) : MeasurableSet (minorSet Q Δ) :=
  measurableSet_Ioc.diff (Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_Ioc))

theorem arc_subset {Q : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (hsize : 2*Δ*(Q:ℝ)^2 < 1)
    {qa : ℕ × ℕ} (hqa : qa ∈ arcReps Q) : arc Δ qa ⊆ Set.Ioc Δ (Δ+1) := by
  obtain ⟨hq, hqQ, ha, haq, _⟩ := mem_arcReps.mp hqa
  have hq' : (0 : ℝ) < qa.1 := by positivity
  have hqQ' : (qa.1 : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hq.trans hqQ
  have hQsq : (Q : ℝ) ≤ (Q : ℝ)^2 := by nlinarith
  have ha' : (1 : ℝ) ≤ qa.2 := by exact_mod_cast ha
  have hlow : 2*Δ < ratCenter qa.1 qa.2 := by
    apply (lt_div_iff₀ hq').2
    have := mul_le_mul_of_nonneg_left (hqQ'.trans hQsq) (by positivity : 0 ≤ 2*Δ)
    linarith
  have hhigh : ratCenter qa.1 qa.2 ≤ 1 :=
    (div_le_one hq').2 (by exact_mod_cast haq)
  intro x ⟨hlo, hhi⟩
  exact ⟨by linarith, by linarith⟩

theorem arcs_disjoint {Q : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (hsize : 2*Δ*(Q:ℝ)^2 < 1)
    {x y : ℕ × ℕ} (hx : x ∈ arcReps Q) (hy : y ∈ arcReps Q) (hne : x ≠ y) :
    Disjoint (arc Δ x) (arc Δ y) := by
  obtain ⟨hx1, hxQ, _, _, hxc⟩ := mem_arcReps.mp hx
  obtain ⟨hy1, hyQ, _, _, hyc⟩ := mem_arcReps.mp hy
  have hxpos : (0 : ℝ) < x.1 := by positivity
  have hypos : (0 : ℝ) < y.1 := by positivity
  have hnum : (x.2 : ℤ)*(y.1 : ℤ) ≠ (y.2 : ℤ)*(x.1 : ℤ) := by
    intro h
    have hnat : x.2*y.1 = y.2*x.1 := by exact_mod_cast h
    have hxy : x.1 ∣ y.1 := hxc.symm.dvd_of_dvd_mul_left ⟨y.2, by linarith⟩
    have hyx : y.1 ∣ x.1 := hyc.symm.dvd_of_dvd_mul_left ⟨x.2, by linarith⟩
    have hq := Nat.dvd_antisymm hxy hyx
    have ha := Nat.eq_of_mul_eq_mul_right (by omega : 0 < y.1) (by simpa [hq] using hnat)
    exact hne (Prod.ext hq ha)
  have hsep : 1/((x.1 : ℝ)*(y.1:ℝ)) ≤ |ratCenter x.1 x.2 - ratCenter y.1 y.2| := by
    rw [show ratCenter x.1 x.2 - ratCenter y.1 y.2 =
        (↑((x.2 : ℤ)*(y.1:ℤ)-(y.2:ℤ)*(x.1:ℤ)) : ℝ)/((x.1:ℝ)*(y.1:ℝ)) by
      unfold ratCenter
      push_cast
      field_simp]
    rw [abs_div, abs_of_pos (mul_pos hxpos hypos)]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hnum)) (by positivity)
  have hxy : (x.1:ℝ)*(y.1:ℝ) ≤ (Q:ℝ)^2 := by
    rw [pow_two]
    gcongr <;> assumption_mod_cast
  have hrad : 2*Δ < 1/((x.1:ℝ)*(y.1:ℝ)) :=
    (lt_div_iff₀ (mul_pos hxpos hypos)).2
      ((mul_le_mul_of_nonneg_left hxy (by positivity)).trans_lt hsize)
  rw [Set.disjoint_left]
  intro z ⟨hzx₁, hzx₂⟩ ⟨hzy₁, hzy₂⟩
  exact (not_lt_of_ge hsep) ((abs_lt.mpr ⟨by linarith, by linarith⟩).trans hrad)

theorem integral_major_minor {Q : ℕ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hsize : 2*Δ*(Q:ℝ)^2 < 1) {F : ℝ → ℂ}
    (hcont : Continuous F) (hper : Function.Periodic F 1) :
    (∫ α in (0 : ℝ)..1, F α) =
      (∑ qa ∈ arcReps Q, ∫ β in (-Δ)..Δ, F (ratCenter qa.1 qa.2 + β)) +
      ∫ α in minorSet Q Δ, F α := by
  have hper' := hper.intervalIntegral_add_eq Δ 0
  rw [zero_add] at hper'
  rw [← hper', intervalIntegral.integral_of_le (by linarith)]
  have hsub : majorSet Q Δ ⊆ Set.Ioc Δ (Δ+1) := by
    intro z hz
    obtain ⟨qa, hqa, hz⟩ := Set.mem_iUnion₂.mp hz
    exact arc_subset hΔ hsize hqa hz
  have hF : IntegrableOn F (Set.Ioc Δ (Δ+1)) := hcont.integrableOn_Ioc
  rw [← Set.union_sdiff_cancel hsub, setIntegral_union disjoint_sdiff_self_right
    (measurable_minorSet Q Δ) (hF.mono_set hsub) (hF.mono_set Set.sdiff_subset)]
  congr 1
  rw [majorSet, integral_biUnion_finset (s := arc Δ) (arcReps Q) (fun _ _ => measurableSet_Ioc)
    (fun _ hx _ hy hxy => arcs_disjoint hΔ hsize hx hy hxy)
    (fun _ hx => hF.mono_set (arc_subset hΔ hsize hx))]
  apply sum_congr rfl
  intro qa _
  rw [arc, intervalIntegral.integral_comp_add_left]
  simp only [sub_eq_add_neg]
  rw [intervalIntegral.integral_of_le (show ratCenter qa.1 qa.2 + -Δ ≤ ratCenter qa.1 qa.2 + Δ
    by linarith)]

theorem minor_approx {Q D : ℕ} {Δ α : ℝ} (hD : 0 < D) (hΔ : 0 < Δ)
    (hsize : 2*Δ*(Q:ℝ)^2 < 1) (hα : α ∈ minorSet Q Δ) :
    ∃ (q : ℕ) (a : ℤ) (β : ℝ), 1 ≤ q ∧ q ≤ D ∧ Nat.Coprime a.natAbs q ∧
      α = (a:ℝ)/q + β ∧ |β| ≤ 1/((q:ℝ)*(D+1:ℝ)) ∧ (Q < q ∨ Δ/2 < |β|) := by
  obtain ⟨r, hr, hrd⟩ := Real.exists_rat_abs_sub_le_and_den_le α hD
  rw [Rat.cast_def, mul_comm] at hr
  have hq : 1 ≤ r.den := r.den_pos
  refine ⟨r.den, r.num, α-(r.num:ℝ)/r.den, hq, hrd, r.reduced, by ring, hr, ?_⟩
  by_contra! hb
  have ha := abs_le.mp hb.2
  have hc0 : (0:ℝ) < r.den := by positivity
  have hc1 : (1:ℝ) ≤ r.den := by exact_mod_cast hq
  have hqQ : (r.den:ℝ) ≤ Q := by exact_mod_cast hb.1
  have hqQ₂ : (r.den:ℝ) ≤ (Q:ℝ)^2 := by
    have hQ : (1:ℝ) ≤ Q := hc1.trans hqQ
    nlinarith
  have hloc : Δ < α ∧ α ≤ Δ+1 := hα.1
  have hapos : (0:ℝ) < r.num := by
    have hs : 0 < (r.num:ℝ)/r.den := by linarith [hloc.1, ha.2]
    exact (div_pos_iff_of_pos_right hc0).mp hs
  have hau : (r.num:ℝ) ≤ r.den := by
    by_contra! hlt
    have hn0 : (r.den:ℤ) < r.num := by exact_mod_cast hlt
    have hn : (r.den:ℝ)+1 ≤ r.num := by exact_mod_cast (show (r.den:ℤ)+1 ≤ r.num by omega)
    have hs1 : (r.num:ℝ)/r.den ≤ 1 + 2*Δ := by linarith [hloc.2, ha.1]
    have hs2 := (div_le_iff₀ hc0).1 hs1
    have hs3 := mul_le_mul_of_nonneg_left hqQ₂ (by positivity : 0 ≤ 2*Δ)
    nlinarith
  have hn : (r.num.toNat : ℤ) = r.num :=
    Int.toNat_of_nonneg (by exact_mod_cast hapos.le)
  have hcast : (r.num.toNat : ℝ) = r.num := by exact_mod_cast hn
  have hu : r.num.toNat ≤ r.den := by exact_mod_cast (hcast.trans_le hau)
  have hl : 1 ≤ r.num.toNat := by exact_mod_cast (hcast ▸ hapos)
  have hgcd : r.num.toNat.Coprime r.den := by
    have hnum : r.num.natAbs = r.num.toNat := by
      calc r.num.natAbs = (r.num.toNat : ℤ).natAbs := congrArg Int.natAbs hn.symm
        _ = _ := Int.natAbs_natCast _
    simpa only [hnum] using r.reduced
  apply hα.2
  apply Set.mem_iUnion₂.mpr
  refine ⟨(r.den, r.num.toNat), mem_arcReps.mpr ⟨hq, hb.1, hl, hu, hgcd⟩, ?_⟩
  change (r.num.toNat:ℝ)/r.den-Δ < α ∧ α ≤ (r.num.toNat:ℝ)/r.den+Δ
  rw [hcast]
  constructor <;> linarith [ha.1, ha.2]

end YuAlmostEqual
