import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APGeomBase
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APLeftSelfWeil
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomSeedL2
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomPositive
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomExtra

/-!
Unfold the filtered self-correlation in the ordinary SL₂ chart. Adapted from
GeomSelfExact and GeomKernel of the Goldbach-Proofs contributors' #2711,
FouvryIwaniec1992Tau3ApAverage18over34 (Apache-2.0).
The bottom-right residue condition depends only on d, since H divides c.
-/

noncomputable section
open Dwork.Tau.Mean.Geom MeasureTheory Finset
open scoped ComplexConjugate Classical
namespace TDAP.Geo

open private Dwork.Tau.Mean.Geom.plain_hasSum from Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomSelfExact

private lemma left_unfold (P H : ℕ) {T : ℝ} (hT : 0 < T) {β : Beta} (hb : GoodBeta β)
    {φ : ℝ → ℂ} (hf : Measurable φ) (hi : ∀ x, ‖φ x‖ ≤ 1) (hper : Function.Periodic φ 1) :
    left P H (seed T φ β) = (∫ w, seed T φ β w * conj (seed T φ β w) ∂μ) +
      ∑ c ∈ mods T (P*H), ((T / |(c:ℝ)| : ℝ):ℂ) *
        ∑ d ∈ units c.natAbs, if (H:ℤ) ∣ (d:ℤ)-1 then
          mixed β β φ φ ((c:ℝ)/T) (plainX T T c d) (plainY T T c d) else 0 := by
  let F := fun g : SLZ => if (H:ℤ) ∣ g 1 1 - 1 then
    corr (seed T φ β) (seed T φ β) (realSL g) else 0
  have hs : Summable (fun g : Γ (P*H) => F g.val) := by
    have htest := chartTest_seed hT hb hf ⟨1,hi⟩
    apply summable_of_hasFiniteSupport
    refine (dot_integral_finite (P*H) htest htest).subset ?_
    intro g hg
    change F g.val ≠ 0 at hg
    unfold F at hg
    split at hg
    · exact hg
    · contradiction
  have hz (g : SLZ) (hc : g 1 0 = 0) (hg : g ≠ 1) : F g = 0 := by
    unfold F
    split
    · exact plain_no_overlap hT hT hb hb φ φ g hc hg
    · rfl
  obtain ⟨ht,he⟩ := split_plain (P*H) F hs hz
  let V := fun (c : ℤ) (d : ℕ) => if ((P*H:ℕ):ℤ) ∣ c then
    ((T / |(c:ℝ)|:ℝ):ℂ) * (if (H:ℤ) ∣ (d:ℤ)-1 then
      mixed β β φ φ ((c:ℝ)/T) (plainX T T c d) (plainY T T c d) else 0)
    else 0
  have hm (c : ℤ) (hc : c ∈ mods T (P*H)) : c ≠ 0 ∧ Nat.Coprime 1 c.natAbs :=
    ⟨(mem_filter.mp hc).2.1,Nat.coprime_one_left _⟩
  refine he.trans (congrArg₂ (· + ·) ?_ ?_)
  · have hu : (1 : SLZ) 1 1 = 1 := by simp
    simp only [F,hu,sub_self,dvd_zero,ite_true,corr,map_one,act_one]
  refine (triple_collapse ht _ hm V ?_ ?_).trans ?_
  · intro c d
    by_cases hd : ((P*H:ℕ):ℤ) ∣ c.val
    · have hx (z : ℤ × ℤ) : tripleEquiv 1 ⟨c,d,z⟩ ∈ admissible (P*H) := hd
      have hH : (H:ℤ) ∣ c.val := dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_left _ _) hd
      have hg (z : ℤ × ℤ) :
          ((H:ℤ) ∣ (plainMatrix (tripleEquiv 1 ⟨c,d,z⟩)) 1 1 - 1) ↔
            (H:ℤ) ∣ (d.val:ℤ) - 1 := by
        change (H:ℤ) ∣ (d.val:ℤ) + c.val*z.2 - 1 ↔ _
        rw [add_sub_right_comm, dvd_add_left (dvd_mul_of_dvd_left hH _)]
      simp only [Function.comp_apply,Set.indicator_of_mem (hx _),V,ite_eq_left hd,F,hg]
      by_cases h : (H:ℤ) ∣ (d.val:ℤ) - 1
      · simp only [ite_eq_left h]
        exact Dwork.Tau.Mean.Geom.plain_hasSum hT hT (Real.mul_self_sqrt hT.le).symm
          hb hb hf hf ⟨1, fun x => ⟨hi x,hi x⟩⟩ hper hper c d
      · simp only [ite_eq_right h,mul_zero]
        exact hasSum_zero
    · have hx (z : ℤ × ℤ) : tripleEquiv 1 ⟨c,d,z⟩ ∉ admissible (P*H) := hd
      simp only [Function.comp_apply,Set.indicator_of_notMem (hx _),V,ite_eq_right hd]
      exact hasSum_zero
  · intro c hc d _
    unfold V
    split
    · rename_i hd
      rw [mixed_eq_zero hb hb _ _ (abs_modulus_large hT c.property.1 hd hc)]
      simp
    · rfl
  · refine sum_congr rfl fun c hc => ?_
    have hd := (mem_filter.mp hc).2.2
    simp only [V,ite_eq_left hd,Finset.mul_sum]

private def wave (l : ℕ) (x : ℝ) : ℂ := expo (-(l:ℝ)*x)

private lemma wave_norm (l : ℕ) (x : ℝ) : ‖wave l x‖ = 1 := norm_expo _

private lemma wave_measurable (l : ℕ) : Measurable (wave l) :=
  expo_continuous.measurable.comp (measurable_const.mul measurable_id)

private lemma wave_periodic (l : ℕ) : Function.Periodic (wave l) 1 := by
  intro x
  have h : expo (-(l:ℝ)) = 1 := by simpa using expo_integer (-(l:ℤ))
  rw [wave,mul_add,mul_one,expo_add,h,mul_one]
  rfl

private lemma diag_bound {T : ℝ} (hT : 0 < T) {β : Beta} (hb : GoodBeta β) (l : ℕ) :
    ‖∫ w, seed T (wave l) β w * conj (seed T (wave l) β w) ∂μ‖ ≤ 128000*T := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul,RCLike.norm_conj,← sq]
  have h := seed_L2 hT hb (wave_measurable l) ⟨1, fun x => (wave_norm l x).le⟩
  simpa [wave_norm,setIntegral_const,Real.volume_real_Ico] using h

private def core (T : ℝ) (β : Beta) (l : ℕ) (c : ℤ) : ℂ :=
  mixed β β (wave l) (wave l) ((c:ℝ)/T)
    (fun u u' => Real.sqrt T * u' / (Real.sqrt T * c * u))
    (fun u u' => -(Real.sqrt T * u / (Real.sqrt T * c * u')))

private theorem core_bound (T : ℝ) {β : Beta} (hb : GoodBeta β) (l : ℕ) (c : ℤ) :
    ‖core T β l c‖ ≤ 128000 := by
  let v := (c:ℝ)/T
  let x := fun u u' : ℝ => Real.sqrt T * u' / (Real.sqrt T * c * u)
  let x' := fun u u' : ℝ => -(Real.sqrt T * u / (Real.sqrt T * c * u'))
  have hi := mixed_integrable hb hb (wave_measurable l) (wave_measurable l)
    ⟨1, fun r => ⟨(wave_norm l r).le,(wave_norm l r).le⟩⟩ v x x'
    (by unfold Function.uncurry x; fun_prop) (by unfold Function.uncurry x'; fun_prop)
  let S := (Set.Icc (1/8:ℝ) 8 ×ˢ Set.Icc (1/8:ℝ) 8) ×ˢ Set.Icc (-1000:ℝ) 1000
  have hc : IsCompact S := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hs : ∀ t ∉ S, mixedFn β β (wave l) (wave l) v x x' t = 0 := by
    rintro ⟨⟨u,u'⟩,y⟩ ht
    by_contra hw
    have h := left_ne_zero_of_mul hw
    obtain ⟨hu,hu',hy⟩ := hb.support _ (left_ne_zero_of_mul h)
    obtain ⟨hv,hv',_⟩ := hb.support (u',y-v/(u*u')) (fun he =>
      (right_ne_zero_of_mul h) (by rw [he,map_zero]))
    exact ht ⟨⟨⟨hu,hu'⟩,hv,hv'⟩,abs_le.mp hy⟩
  change ‖mixed β β (wave l) (wave l) v x x'‖ ≤ 128000
  rw [mixed_eq_integral hi, ← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  refine (norm_setIntegral_le_of_norm_le_const (C := 1) hc.measure_lt_top ?_).trans ?_
  · intro t _
    simp only [mixedFn,norm_mul,RCLike.norm_conj,wave_norm,mul_one]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hb.bound _)).trans (hb.bound _)
  · unfold S
    rw [Measure.volume_eq_prod,measureReal_prod_prod,
      Measure.volume_eq_prod,measureReal_prod_prod]
    norm_num [Real.volume_real_Icc]

private lemma extract_phase (l d : ℕ) (T : ℝ) (c : ℤ) (β : Beta) :
    mixed β β (wave l) (wave l) ((c:ℝ)/T) (plainX T T c d) (plainY T T c d) =
      expo (((l:ℝ)*d + (l:ℝ)*(d.gcdA c.natAbs:ℝ))/c) * core T β l c := by
  unfold core mixed
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u' => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [wave,← expo_sub]
  rw [mul_left_comm (expo _) (_ * _) (expo _), ← expo_add]
  unfold plainX plainY
  congr 2
  ring

private theorem one_block {H : ℕ} (hH : 0 < H) (T : ℝ) {β : Beta} (hb : GoodBeta β)
    (l : ℕ) {c : ℤ} (hc : c ≠ 0) (hd : (H:ℤ) ∣ c) :
    ‖∑ d ∈ units c.natAbs, if (H:ℤ) ∣ (d:ℤ)-1 then
          mixed β β (wave l) (wave l) ((c:ℝ)/T) (plainX T T c d) (plainY T T c d) else 0‖ ≤
      (c.natAbs.divisors.card:ℝ) * Real.sqrt ((l.gcd c.natAbs:ℝ)*c.natAbs) * 128000 := by
  have hp (p : Prop) [Decidable p] (z : ℂ) :
      (if p then z*core T β l c else 0) = (if p then z else 0) * core T β l c := by
    split <;> simp
  simp_rw [extract_phase,hp,← Finset.sum_mul]
  rw [norm_mul]
  exact mul_le_mul (left_weil hH l hc hd) (core_bound T hb l c) (norm_nonneg _) (by positivity)

theorem left_initial_bound (P : ℕ) {H : ℕ} (hH : 0 < H) {T : ℝ} (hT : 0 < T)
    {β : Beta} (hb : GoodBeta β) (l : ℕ) :
    (left P H (seed T (fun x => expo (-(l:ℝ)*x)) β)).re ≤ 128000*T + 128000 *
      ∑ c ∈ mods T (P*H), T / |(c:ℝ)| *
        ((c.natAbs.divisors.card:ℝ) * Real.sqrt ((l.gcd c.natAbs:ℝ)*c.natAbs)) := by
  change (left P H (seed T (wave l) β)).re ≤ _
  rw [left_unfold P H hT hb (wave_measurable l) (fun x => (wave_norm l x).le)
    (wave_periodic l)]
  refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans
    (add_le_add (diag_bound hT hb l) ((norm_sum_le _ _).trans ?_)))
  rw [Finset.mul_sum]
  refine sum_le_sum fun c hc => ?_
  have hh := (mem_filter.mp hc).2
  have hd : (H:ℤ) ∣ c := dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_left _ _) hh.2
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (one_block hH T hb l hh.1 hd) (by positivity)).trans_eq ?_
  ring

end TDAP.Geo
