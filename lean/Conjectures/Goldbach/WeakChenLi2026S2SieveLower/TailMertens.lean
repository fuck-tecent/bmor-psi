import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Density
import Conjectures.Goldbach.ChenProgressionsNThirtieth.MertensCore
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailMeasure

/-!
Adapted from WangSieve.prime_harmonic in
Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Density,
goldbach-proofs 535756d182695a46dcc52db63def774131db933d, Apache-2.0.
Use the true logarithms of primes at an arbitrary scale, including
singletons and intervals with moving endpoints.
-/

noncomputable section
namespace Wang2.Tail
open Finset Filter WangSieve

open private WangSieve.harmonic_ratio from
  Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Density

theorem harmonic {ε a₀ : ℝ} (he : 0 < ε) (ha₀ : 0 < a₀) :
    ∀ᶠ N : ℕ in atTop, ∀ Q : Finset ℕ,
      (∀ p ∈ Q, p.Prime ∧ 2 < p) → ∀ a b : ℝ, a₀ ≤ a → a ≤ b →
      (∀ p ∈ Q, a ≤ Real.log p / Real.log N ∧ Real.log p / Real.log N ≤ b) →
      (∑ p ∈ Q, phiWeight p) ≤ Real.log (b/a) + ε := by
  let δ := ε/3
  have hδ : 0 < δ := by unfold δ; positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨M,hM,hgap⟩ := phiWeight_gap hδ
  let C := max (Real.log M + 2 * Real.log 2) (2 * Real.log 2 * (1+δ) / δ)
  have hlen := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlen.eventually_ge_atTop (C/a₀), eventually_gt_atTop 1]
    with N hbig hN Q hp a b h₀ hab hb
  have ht : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have ha := ha₀.trans_le h₀
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · rw [sum_empty]
    exact add_nonneg (Real.log_nonneg ((one_le_div ha).mpr hab)) he.le
  let p := Q.min' hne
  let Y := Q.max' hne
  let X := p-1
  have hmin : p ∈ Q := Q.min'_mem hne
  have hmax : Y ∈ Q := Q.max'_mem hne
  have hpx := (hp p hmin).2
  have hpy := (hp Y hmax).2
  have hx : 0 < Real.log X := Real.log_pos
    (by exact_mod_cast (show 1 < X by unfold X; omega))
  have hy : 0 < Real.log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hc : C ≤ a * Real.log N := by
    change C/a₀ ≤ Real.log N at hbig
    rw [div_le_iff₀ ha₀, mul_comm] at hbig
    exact hbig.trans (mul_le_mul_of_nonneg_right h₀ ht.le)
  have hlo : a * Real.log N ≤ Real.log X + 2 * Real.log 2 := by
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
    have hX0 : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by unfold X; omega)
    have h₂ : Real.log p ≤ Real.log 2 + Real.log X := by
      rw [← Real.log_mul (by norm_num) hX0.ne']
      exact Real.log_le_log hp0 (by exact_mod_cast (show p ≤ 2*X by unfold X; omega))
    linarith only [h2, h₂, (le_div_iff₀ ht).mp (hb p hmin).1]
  have hhi := (div_le_iff₀ ht).mp (hb Y hmax).2
  have hMX : M ≤ X := by
    have h₁ : Real.log M + 2 * Real.log 2 ≤ a * Real.log N := (le_max_left _ _).trans hc
    have hM0 : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hX0 : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by unfold X; omega)
    refine (Nat.cast_le (α := ℝ)).mp ((Real.log_le_log_iff hM0 hX0).mp ?_)
    exact le_of_add_le_add_right (h₁.trans hlo)
  have hXY : X ≤ Y := (Nat.sub_le _ _).trans (Q.le_max' p hmin)
  have hlow (r) (hr : r ∈ Q) : X < r :=
    lt_of_lt_of_le (Nat.sub_lt (by omega : 0 < p) (by decide : 0 < 1)) (Q.min'_le r hr)
  have hratio : 2 * Real.log 2 * (1+δ) ≤ δ * (a * Real.log N) := by
    rw [mul_comm δ]
    exact (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hc)
  have h₁ := WangSieve.harmonic_ratio ha hab hδ hx hy hlo hhi hratio
  have h₂ := hgap X Y hMX hXY Q hp hlow (fun r hr => Q.le_max' r hr)
  unfold δ at *
  linarith only [h₁,h₂]

private lemma first_window :
    ∃ C : ℝ, ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime ∧ 2 < p) →
      ∀ u v : ℝ, u ≤ v → (∀ p ∈ Q, u ≤ Real.log p ∧ Real.log p ≤ v) →
      (∑ p ∈ Q, Real.log p / (p:ℝ)) ≤ v - u + C := by
  obtain ⟨C,hC⟩ : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |ChenMertens.primeLogDivSum x - Real.log x| ≤ C :=
    ⟨_,fun _ hx => ChenMertens.mertens_first hx⟩
  have hC0 := (abs_nonneg _).trans (hC 1 le_rfl)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2*C+Real.log 2,?_⟩
  intro Q hp u v huv hQ
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · rw [sum_empty]; linarith
  let p := Q.min' hne
  let Y := Q.max' hne
  let X := p-1
  have hmin : p ∈ Q := Q.min'_mem hne
  have hmax : Y ∈ Q := Q.max'_mem hne
  have hpx := (hp _ hmin).2
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by unfold X; omega)
  have hxy : X ≤ Y := (Nat.sub_le _ _).trans (Q.le_max' p hmin)
  have hy := hx.trans (Nat.cast_le.mpr hxy)
  have hlo : u ≤ Real.log 2 + Real.log X := by
    rw [← Real.log_mul (by norm_num) (by linarith : (X:ℝ) ≠ 0)]
    refine (hQ p hmin).1.trans (Real.log_le_log ?_ ?_)
    · exact_mod_cast (show 0 < p by omega)
    · exact_mod_cast (show p ≤ 2*X by unfold X; omega)
  have h₀ : (∑ p ∈ Q, Real.log p / (p:ℝ)) ≤
      ChenMertens.primeLogDivSum Y - ChenMertens.primeLogDivSum X := by
    unfold ChenMertens.primeLogDivSum
    rw [Nat.floor_natCast, Nat.floor_natCast, ← sum_sdiff_eq_sub
      (filter_subset_filter _ (range_mono (Nat.add_le_add_right hxy 1)))]
    apply sum_le_sum_of_subset_of_nonneg
    · intro r hr
      have hr' : X < r :=
        lt_of_lt_of_le (Nat.sub_lt (by omega : 0 < p) (by decide : 0 < 1)) (Q.min'_le r hr)
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Q.le_max' r hr)),
        (hp _ hr).1⟩,fun hs => hr'.not_ge
          (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hs).1))⟩
    · intro r _ _
      exact div_nonneg (Real.log_natCast_nonneg _) (by positivity)
  linarith only [h₀,hlo,(hQ Y hmax).2,(abs_le.mp (hC X hx)).1,(abs_le.mp (hC Y hy)).2]

private lemma log_price (p : ℕ) (hp : 2 < p) :
    phiWeight p * Real.log p ≤ Real.log p / (p:ℝ) + phiWeight p := by
  have h : 2 < (p:ℝ) := by exact_mod_cast hp
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h0 : 0 < (p:ℝ) := by linarith
  unfold phiWeight
  field_simp
  linarith only [Real.log_le_sub_one_of_pos h0]

theorem measure_band :
    ∀ᶠ N : ℕ in atTop, ∀ {η z Z : ℝ} {P : Finset ℕ}, z ≤ Z → P ⊆ band η z N →
      Measure P (fun p => Real.log p / Real.log N) phiWeight Z := by
  obtain ⟨C,hC⟩ := first_window
  have hlen := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [harmonic (by norm_num : (0 : ℝ) < 1/10^10) (by norm_num : (0:ℝ) < 0.01),
    hlen.eventually_ge_atTop ((C+101)*10^10),eventually_gt_atTop 1]
    with N hw hbig hN η z Z P hz hP
  have hln : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hp : ∀ p ∈ P, p.Prime ∧ 2 < p := fun _ h => band_gt (hP h)
  refine ⟨fun p h => (phiWeight_bounds (hp p h).2).1, ?_, ?_, ?_⟩
  · intro p h
    apply le_trans _ hz
    rw [div_le_iff₀ hln, ← Real.log_rpow (by exact_mod_cast (show 0 < N by omega) :
      0 < (N:ℝ))]
    exact Real.log_le_log (by exact_mod_cast (hp p h).1.pos) (band_mem.mp (hP h)).2.2.2.2
  · intro a b ha hab _
    exact hw _ (fun p h => hp p (mem_filter.mp h).1) a b ha hab (fun _ h => (mem_filter.mp h).2)
  · intro a b ha hab hb
    let Q := P.filter fun p : ℕ => a ≤ Real.log p / Real.log N ∧ Real.log p / Real.log N ≤ b
    have hpr : ∀ p ∈ Q, p.Prime ∧ 2 < p := fun p h => hp p (mem_filter.mp h).1
    have he := hw Q hpr a b ha hab (fun _ h => (mem_filter.mp h).2)
    have ha0 : 0 < a := by linarith
    have h₁ : (∑ p ∈ Q, phiWeight p) ≤ 101 := by
      have hratio : b/a ≤ 100 := (div_le_iff₀ ha0).mpr (by linarith)
      have hb0 := ha0.trans_le hab
      linarith only [he,hratio,Real.log_le_sub_one_of_pos (div_pos hb0 ha0)]
    have h₂ := hC Q hpr (a*Real.log N) (b*Real.log N) (mul_le_mul_of_nonneg_right hab hln.le)
      (fun p h => ⟨(le_div_iff₀ hln).mp (mem_filter.mp h).2.1,
        (div_le_iff₀ hln).mp (mem_filter.mp h).2.2⟩)
    have h₃ := sum_le_sum (s := Q) (fun p h => log_price p (hpr p h).2)
    rw [sum_add_distrib] at h₃
    change (C+101)*10^10 ≤ Real.log N at hbig
    change (∑ p ∈ Q, phiWeight p * (Real.log p / Real.log N)) ≤ _
    simp only [← mul_div_assoc, ← sum_div]
    rw [div_le_iff₀ hln]
    linarith only [h₁,h₂,h₃,hbig]

end Wang2.Tail
end
