import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ArcGeometry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set Finset
namespace SignedArcs

def arcPairs (N : ℕ) : Finset (ℕ×ℕ) :=
  ((Finset.Icc 1 N) ×ˢ (Finset.range (N+1))).filter
    (fun p => p.2 ≤ p.1 ∧ p.2.Coprime p.1)

noncomputable def closedRationalArc (r : ℕ → ℝ) (p : ℕ×ℕ) : Set ℝ :=
  {t : ℝ | |t - (p.2:ℝ)/(p.1:ℝ)| ≤ r p.1}

theorem mem_arcPairs_iff {N q a : ℕ} :
    (q,a) ∈ arcPairs N ↔ 1≤q ∧ q≤N ∧ a≤q ∧ a.Coprime q := by
  simp only [arcPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,Finset.mem_range]
  omega

theorem arcPairs_eq_frozen (N : ℕ) (r : ℕ → ℝ) :
    (⋃ p ∈ arcPairs N, closedRationalArc r p) =
      {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤N ∧ a≤q ∧ a.Coprime q ∧
        |t-(a:ℝ)/(q:ℝ)|≤r q} := by
  ext t
  simp only [Set.mem_iUnion,closedRationalArc,Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨q,a⟩,hp,ht⟩
    obtain ⟨hq,hN,ha,hco⟩ := mem_arcPairs_iff.mp hp
    exact ⟨q,a,hq,hN,ha,hco,ht⟩
  · rintro ⟨q,a,hq,hN,ha,hco,ht⟩
    exact ⟨(q,a),mem_arcPairs_iff.mpr ⟨hq,hN,ha,hco⟩,ht⟩

theorem arcPairs_pairwise_disjoint (r : ℕ → ℝ) {N : ℕ} {X K : ℝ}
    (hK : 0<K) (hN : (N:ℝ)≤K) (hwide : 4*K^2<X)
    (hr : ∀ q, 1≤q → q≤N → r q ≤ 2*K/((q:ℝ)*X)) :
    (↑(arcPairs N) : Set (ℕ×ℕ)).PairwiseDisjoint (closedRationalArc r) := by
  intro p hp v hv hneq
  obtain ⟨q,a⟩ := p
  obtain ⟨s,b⟩ := v
  obtain ⟨hq,hqN,ha,hac⟩ := mem_arcPairs_iff.mp hp
  obtain ⟨hs,hsN,hb,hbc⟩ := mem_arcPairs_iff.mp hv
  let Q : ℚ := Rat.mk' (a:ℤ) q (by omega) (by simpa using hac)
  let R : ℚ := Rat.mk' (b:ℤ) s (by omega) (by simpa using hbc)
  have hQR : Q≠R := by
    intro H
    apply hneq
    congr 1
    · exact congrArg Rat.den H
    · have hh : (a:ℤ)=(b:ℤ) := congrArg Rat.num H
      exact_mod_cast hh
  have hq' : (q:ℝ)≤K := (Nat.cast_le.mpr hqN).trans hN
  have hs' : (s:ℝ)≤K := (Nat.cast_le.mpr hsN).trans hN
  have hQ : (Q.den:ℝ)=(q:ℝ) := rfl
  have hR : (R.den:ℝ)=(s:ℝ) := rfl
  have hsep : 2*K*((Q.den:ℝ)+(R.den:ℝ))<X := by
    rw [hQ,hR]
    have he : (q:ℝ)+(s:ℝ)≤2*K := by linarith only [hq',hs']
    have h := mul_le_mul_of_nonneg_left he (show 0≤2*K by positivity)
    nlinarith only [h,hwide]
  change Disjoint (closedRationalArc r (q,a)) (closedRationalArc r (s,b))
  rw [Set.disjoint_left]
  intro x hx hy
  change |x-(a:ℝ)/(q:ℝ)|≤r q at hx
  change |x-(b:ℝ)/(s:ℝ)|≤r s at hy
  have hX : 0<X := by nlinarith only [hwide,sq_nonneg K]
  apply disjoint_enlarged_rational_arcs hQR hX hsep
  · rw [hQ]
    simpa only [Rat.cast_def,Q,Int.cast_natCast] using hx.trans (hr q hq hqN)
  · rw [hR]
    simpa only [Rat.cast_def,R,Int.cast_natCast] using hy.trans (hr s hs hsN)

end SignedArcs

open scoped Interval
namespace SignedArcs

theorem measurable_closedRationalArc (r : ℕ → ℝ) (p : ℕ×ℕ) :
    MeasurableSet (closedRationalArc r p) :=
  measurableSet_le (continuous_id.sub continuous_const).abs.measurable measurable_const

theorem clip_one_arc_integral {c w : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1) (hw : 0≤w) (f : ℝ → ℂ) :
    (∫ t in Set.Ioc (0:ℝ) 1 ∩ {t : ℝ | |t-c|≤w}, f t) =
      ∫ t in (max 0 (c-w))..(min 1 (c+w)), f t := by
  let U := {t : ℝ | |t-c|≤w}
  have hU : MeasurableSet U :=
    measurableSet_le (continuous_id.sub continuous_const).abs.measurable measurable_const
  change (∫ t in Set.Ioc (0:ℝ) 1 ∩ U, f t) = _
  rw [← setIntegral_indicator hU, ← integral_Icc_eq_integral_Ioc, setIntegral_indicator hU]
  have he : Set.Icc (0:ℝ) 1 ∩ U = Set.Icc (max 0 (c-w)) (min 1 (c+w)) := by
    ext t
    simp only [Set.mem_inter_iff,Set.mem_Icc, U, Set.mem_setOf_eq,abs_le,max_le_iff,le_min_iff]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3,h4⟩
      exact ⟨⟨h1,by linarith⟩, h2, by linarith⟩
    · rintro ⟨⟨h1,h2⟩,h3,h4⟩
      exact ⟨⟨h1,h3⟩,by linarith,by linarith⟩
  have hle : max 0 (c-w)≤min 1 (c+w) :=
    (max_le hc₀ (by linarith : c-w≤c)).trans (le_min hc₁ (by linarith : c≤c+w))
  rw [he,intervalIntegral.integral_of_le hle]
  exact integral_Icc_eq_integral_Ioc

theorem integral_unit_arcPairs (N : ℕ) (r : ℕ → ℝ) (f : ℝ → ℂ) (hf : Continuous f)
    (hr₀ : ∀ q, 1≤q → q≤N → 0≤r q)
    (hd : (↑(arcPairs N) : Set (ℕ×ℕ)).PairwiseDisjoint (closedRationalArc r)) :
    (∫ t in Set.Ioc (0:ℝ) 1 ∩ {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤N ∧ a≤q ∧ a.Coprime q ∧
      |t-(a:ℝ)/(q:ℝ)|≤r q}, f t) =
    ∑ p ∈ arcPairs N, ∫ t in
      (max 0 ((p.2:ℝ)/p.1-r p.1))..(min 1 ((p.2:ℝ)/p.1+r p.1)), f t := by
  let U := Set.Ioc (0:ℝ) 1
  have hs : ∀ p∈arcPairs N, MeasurableSet (U ∩ closedRationalArc r p) :=
    fun p _ => measurableSet_Ioc.inter (measurable_closedRationalArc r p)
  have hpd : (↑(arcPairs N) : Set (ℕ×ℕ)).PairwiseDisjoint (fun p => U ∩ closedRationalArc r p) :=
    fun p hp v hv hn => (hd hp hv hn).mono Set.inter_subset_right Set.inter_subset_right
  have hfi : ∀ p∈arcPairs N, IntegrableOn f (U ∩ closedRationalArc r p) :=
    fun _ _ => hf.integrableOn_Icc.mono_set (Set.inter_subset_left.trans Set.Ioc_subset_Icc_self)
  have he : U ∩ (⋃ p ∈ arcPairs N, closedRationalArc r p) =
      ⋃ p ∈ arcPairs N, U ∩ closedRationalArc r p := by
    simp_rw [Set.inter_iUnion]
  rw [← arcPairs_eq_frozen N r,he,integral_biUnion_finset (arcPairs N) hs hpd hfi]
  apply sum_congr rfl
  rintro ⟨q,a⟩ hp
  obtain ⟨hq,hqN,ha,_⟩ := mem_arcPairs_iff.mp hp
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  exact clip_one_arc_integral (by positivity) ((div_le_iff₀ hq0).2 (by simpa using (Nat.cast_le.mpr ha : (a:ℝ)≤q)))
    (hr₀ q hq hqN) f

end SignedArcs
