import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart067
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart068
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart069

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.MotherPairMassKernel

namespace Wu2008DoubleSieve.MotherPair

open Finset Set Real Filter MeasureTheory

open scoped Classical Topology Interval

noncomputable def clipH (U t u : ℝ) : ℝ := 1 / (1 - min U t - min U u)

noncomputable def kernelSection (U C D t : ℝ) : ℝ :=
  ∫ u in gamma5MassSectionStart C D t..D, clipH U t u / u

theorem clipH_bounds {U : ℝ} (hU : U < 1/2) (t u : ℝ) :
    0 < clipH U t u ∧ clipH U t u ≤ 1/(1-2*U) := by
  have ht := min_le_left U t
  have hu := min_le_left U u
  have hg : 0 < 1-2*U := by linarith
  have hd : 1-2*U ≤ 1-min U t-min U u := by linarith
  exact ⟨one_div_pos.mpr (hg.trans_le hd), one_div_le_one_div_of_le hg hd⟩

theorem clipH_lipschitz {U : ℝ} (hU : U < 1/2) (x y u : ℝ) :
    |clipH U x u - clipH U y u| ≤ (1/(1-2*U)^2) * |x-y| := by
  have hg : 0 < 1-2*U := by linarith
  have hx : 1-2*U ≤ 1-min U x-min U u := by linarith [min_le_left U x, min_le_left U u]
  have hy : 1-2*U ≤ 1-min U y-min U u := by linarith [min_le_left U y, min_le_left U u]
  have hdx := hg.trans_le hx
  have hdy := hg.trans_le hy
  have hd : (1-2*U)^2 ≤ (1-min U x-min U u)*(1-min U y-min U u) := by
    nlinarith [mul_le_mul hx hy hg.le hdx.le]
  have he : clipH U x u - clipH U y u = (min U x-min U y) /
      ((1-min U x-min U u)*(1-min U y-min U u)) := by
    unfold clipH
    field_simp
    ring
  rw [he, abs_div, abs_of_pos (mul_pos hdx hdy)]
  calc
    _ ≤ |x-y| / ((1-min U x-min U u)*(1-min U y-min U u)) :=
      div_le_div_of_nonneg_right (gamma5Mass_min_lipschitz U x y) (mul_pos hdx hdy).le
    _ ≤ |x-y| / (1-2*U)^2 := div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hg) hd
    _ = _ := by ring

theorem clipH_comm (U t u : ℝ) : clipH U t u = clipH U u t := by
  unfold clipH
  congr 1
  ring

theorem clipH_second_lipschitz {U : ℝ} (hU : U < 1/2) (t x y : ℝ) :
    |clipH U t x - clipH U t y| ≤ (1/(1-2*U)^2) * |x-y| := by
  rw [clipH_comm U t x, clipH_comm U t y]
  exact clipH_lipschitz hU x y t

theorem clipH_continuous {U : ℝ} (hU : U < 1/2) (t : ℝ) :
    ContinuousOn (clipH U t) (Icc (1/10:ℝ) (1/2)) :=
  primeOrdered_continuous_of_lipschitz (fun x _ y _ => clipH_second_lipschitz hU t x y)

theorem clipH_eq {U t u : ℝ} (ht : t ≤ U) (hu : u ≤ U) :
    clipH U t u = 1/(1-t-u) := by
  simp only [clipH, min_eq_right ht, min_eq_right hu]

theorem kernelSection_regular {U C D : ℝ} (hU : U < 1/2)
    (hC : 1/10 ≤ C) (hCD : C ≤ D) (hD : D ≤ 1/2) :
    (∀ t : ℝ, |kernelSection U C D t| ≤ 4*(1/(1-2*U))) ∧
    (∀ x y : ℝ, |kernelSection U C D x-kernelSection U C D y| ≤
      (4*(1/(1-2*U)^2)+10*(1/(1-2*U)))*|x-y|) := by
  have hg : 0 < 1-2*U := by linarith
  have hDm : D ∈ Icc (1/10:ℝ) (1/2) := ⟨hC.trans hCD,hD⟩
  have hm (t : ℝ) : gamma5MassSectionStart C D t ∈ Icc (1/10:ℝ) (1/2) :=
    ⟨hC.trans (gamma5Mass_start_bounds hCD t).1,(gamma5Mass_start_bounds hCD t).2.trans hD⟩
  have hb (t u : ℝ) : |clipH U t u| ≤ 1/(1-2*U) := by
    rw [abs_of_pos (clipH_bounds hU t u).1]
    exact (clipH_bounds hU t u).2
  constructor
  · intro t
    exact primeOrdered_integral_norm_le_four (hm t) hDm (by positivity) (fun u _ => hb t u)
  · intro x y
    have h1 := primeOrdered_integral_sub_bound
      (clipH_continuous hU x) (clipH_continuous hU y) (hm x) hDm
      (show 0 ≤ (1/(1-2*U)^2)*|x-y| by positivity)
      (fun u _ => clipH_lipschitz hU x y u)
    have h2 := primeOrdered_integral_norm_le (hm x) (hm y) (fun u _ => hb y u)
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (primeOrdered_integrable (clipH_continuous hU y) (hm x) (hm y))
      (primeOrdered_integrable (clipH_continuous hU y) (hm y) hDm)
    have he : (∫ u in gamma5MassSectionStart C D x..D, clipH U y u/u) -
        (∫ u in gamma5MassSectionStart C D y..D, clipH U y u/u) =
        ∫ u in gamma5MassSectionStart C D x..gamma5MassSectionStart C D y,
          clipH U y u/u := by linarith only [ha]
    have ht := abs_sub_le (kernelSection U C D x)
      (∫ u in gamma5MassSectionStart C D x..D, clipH U y u/u) (kernelSection U C D y)
    dsimp only [kernelSection] at ht ⊢
    rw [he] at ht
    rw [abs_sub_comm (gamma5MassSectionStart C D y)] at h2
    have hl := mul_le_mul_of_nonneg_left (gamma5Mass_start_lipschitz C D x y)
      (show 0 ≤ 10*(1/(1-2*U)) by positivity)
    nlinarith

theorem rectIntegral_eq {U A B C D : ℝ}
    (hAB : A ≤ B) (hB : B ≤ U) (hCD : C ≤ D) (hD : D ≤ U) :
    rectIntegral A B C D = ∫ t in A..B, kernelSection U C D t/t := by
  unfold rectIntegral kernelSection
  change (∫ t in A..B, ∫ u in gamma5MassSectionStart C D t..D, 1/(t*u*(1-t-u))) = _
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc A B := by simpa only [uIcc_of_le hAB] using ht
  dsimp only
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro u hu
  have hs := gamma5Mass_start_bounds hCD t
  have hu' : u ∈ Icc (gamma5MassSectionStart C D t) D := by
    simpa only [uIcc_of_le hs.2] using hu
  dsimp only
  rw [clipH_eq (ht'.2.trans hB) (hu'.2.trans hD)]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem rectIntegral_bounds {U A B C D : ℝ} (hU : U < 1/2)
    (hA : 1/10 ≤ A) (hAB : A ≤ B) (hB : B ≤ U)
    (hC : 1/10 ≤ C) (hCD : C ≤ D) (hD : D ≤ U) :
    0 ≤ rectIntegral A B C D ∧ rectIntegral A B C D ≤ 16*(1/(1-2*U)) := by
  have hg : 0 < 1-2*U := by linarith
  rw [rectIntegral_eq hAB hB hCD hD]
  constructor
  · apply intervalIntegral.integral_nonneg hAB
    intro t ht
    apply div_nonneg _ (by linarith [ht.1])
    apply intervalIntegral.integral_nonneg (gamma5Mass_start_bounds hCD t).2
    intro u hu
    apply div_nonneg (clipH_bounds hU t u).1.le
    have hs := (gamma5Mass_start_bounds hCD t).1
    linarith [hu.1]
  · have hh := (le_abs_self _).trans
      (primeOrdered_integral_norm_le_four ⟨hA,(hAB.trans hB).trans hU.le⟩
        ⟨hA.trans hAB,hB.trans hU.le⟩ (by positivity : 0 ≤ 4*(1/(1-2*U)))
        (fun t _ => (kernelSection_regular hU hC hCD (hD.trans hU.le)).1 t))
    exact hh.trans_eq (by ring)

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.MotherPairMassFinite

namespace Wu2008DoubleSieve.MotherPair

open Finset Set Real Filter MeasureTheory LiLiuPrereqBuchstab

open scoped Classical Topology Interval

noncomputable def rowPrimes (N : ℕ) (R C D : ℝ) (p : ℕ) : Finset ℕ :=
  (gamma5MassPrimes R (gamma5MassSectionStart C D (gamma5MassCoordinate R p)) D).filter
    (fun q => p < q ∧ (q:ℝ) < R^D ∧ q.Coprime N)

noncomputable def primePairs (N : ℕ) (R A B C D : ℝ) : Finset (ℕ × ℕ) :=
  (gamma5MassPrimes R A B ×ˢ gamma5MassPrimes R C D).filter
    (fun x => x.1 < x.2 ∧ (x.2:ℝ) < R^D ∧ x.1.Coprime N ∧ x.2.Coprime N ∧ (x.1:ℝ) < R^B)

noncomputable def reciprocalPairs (U : ℝ) (N : ℕ) (R A B C D : ℝ) : ℝ :=
  ∑ x ∈ primePairs N R A B C D,
    clipH U (gamma5MassCoordinate R x.1) (gamma5MassCoordinate R x.2) / ((x.1:ℝ)*x.2)

theorem row_mem_iff {N p q : ℕ} {R C D : ℝ}
    (hR : 1 < R) (hCD : C ≤ D) (hp : p.Prime) :
    q ∈ rowPrimes N R C D p ↔
      q ∈ gamma5MassPrimes R C D ∧ p < q ∧
        (q : ℝ) < R ^ D ∧ q.Coprime N := by
  simp only [rowPrimes, mem_filter, gamma5Mass_coordinate_mem_iff hR]
  constructor
  · rintro ⟨⟨hq, hlo, hhi⟩, hpq, hqb, hc⟩
    exact ⟨⟨hq, (gamma5Mass_start_bounds hCD _).1.trans hlo, hhi⟩, hpq, hqb, hc⟩
  · rintro ⟨⟨hq, hlo, hhi⟩, hpq, hqb, hc⟩
    have ht := (gamma5Mass_coordinate_le_iff hR hp hq).mpr hpq.le
    refine ⟨⟨hq, ?_, hhi⟩, hpq, hqb, hc⟩
    exact (min_le_right _ _).trans (max_le hlo ht)

theorem pairs_eq_rows (U : ℝ) {N : ℕ} {R A B C D : ℝ}
    (hR : 1 < R) (hCD : C ≤ D) :
    reciprocalPairs U N R A B C D =
      ∑ p ∈ (gamma5MassPrimes R A B).filter (fun p : ℕ => p.Coprime N ∧ (p:ℝ) < R^B),
        (∑ q ∈ rowPrimes N R C D p,
          clipH U (gamma5MassCoordinate R p) (gamma5MassCoordinate R q) / q) / p := by
  unfold reciprocalPairs primePairs
  rw [sum_filter, sum_product, sum_filter]
  apply sum_congr rfl
  intro p hp
  dsimp only
  have hpp := ((gamma5Mass_coordinate_mem_iff hR p).mp hp).1
  by_cases hpN : p.Coprime N ∧ (p:ℝ) < R^B
  · rw [ite_eq_left hpN]
    rw [sum_div]
    have he : rowPrimes N R C D p =
        (gamma5MassPrimes R C D).filter
          (fun q => p < q ∧ (q : ℝ) < R ^ D ∧ q.Coprime N) := by
      ext q
      rw [Finset.mem_filter]
      exact row_mem_iff hR hCD hpp
    rw [he, sum_filter]
    apply sum_congr rfl
    intro q _
    by_cases hq : p < q ∧ (q : ℝ) < R ^ D ∧ q.Coprime N
    · rw [ite_eq_left ⟨hq.1, hq.2.1, hpN.1, hq.2.2, hpN.2⟩, ite_eq_left hq]
      ring
    · rw [ite_eq_right (by tauto), ite_eq_right hq]
  · rw [ite_eq_right hpN]
    apply sum_eq_zero
    intro q _
    rw [ite_eq_right (by tauto)]

theorem row_boundary {p : ℕ} {R C D Z M : ℝ}
    (hR : 1 < R) (hp : p.Prime) (hCD : C ≤ D)
    (hZ : 0 < Z) (hZC : Z ≤ R ^ C) (hM : 0 ≤ M)
    (g : ℕ → ℝ)
    (hg : ∀ q ∈ gamma5MassPrimes R
        (gamma5MassSectionStart C D (gamma5MassCoordinate R p)) D, |g q| ≤ M / q) :
    |(∑ q ∈ gamma5MassPrimes R (gamma5MassSectionStart C D (gamma5MassCoordinate R p)) D,
        g q) -
      ∑ q ∈ (gamma5MassPrimes R (gamma5MassSectionStart C D (gamma5MassCoordinate R p)) D).filter
        (fun q => p < q ∧ (q : ℝ) < R ^ D), g q| ≤ 3 * M / Z := by
  let P := gamma5MassPrimes R (gamma5MassSectionStart C D (gamma5MassCoordinate R p)) D
  let E := P.filter (fun q => ¬(p < q ∧ (q : ℝ) < R ^ D))
  have hsub : E ⊆ {p, ⌊R ^ D⌋₊, ⌊R ^ D⌋₊} := by
    intro q hq
    obtain ⟨hq, hn⟩ := mem_filter.mp hq
    obtain ⟨hqq, hlo, hhi⟩ := (gamma5Mass_coordinate_mem_iff hR q).mp hq
    have ht := gamma5Mass_start_bounds hCD (gamma5MassCoordinate R p)
    by_cases htD : gamma5MassCoordinate R p ≤ D
    · have hpcoord : gamma5MassCoordinate R p ≤ gamma5MassCoordinate R q :=
        (le_min htD (le_max_right _ _)).trans hlo
      have hpq := (gamma5Mass_coordinate_le_iff hR hp hqq).mp hpcoord
      by_cases he : q = p
      · simp [he]
      · have hqb : (q : ℝ) ≤ R ^ D := by
          have hm := (gamma5Mass_coordinate_mem_iff hR q).mpr
            ⟨hqq, le_rfl, hhi⟩
          exact ((mem_primesIcc (rpow_nonneg (by linarith : 0 ≤ R) _)).mp hm).2.2
        have heqb : (q : ℝ) = R ^ D := by
          by_contra hnq
          exact hn ⟨lt_of_le_of_ne hpq (Ne.symm he), hqb.lt_of_ne hnq⟩
        have hfloor : q = ⌊R ^ D⌋₊ := by rw [← heqb, Nat.floor_natCast]
        simp [hfloor]
    · have hs : gamma5MassSectionStart C D (gamma5MassCoordinate R p) = D :=
        min_eq_left ((le_of_lt (lt_of_not_ge htD)).trans (le_max_right _ _))
      rw [hs] at hlo
      have heq : gamma5MassCoordinate R q = D := le_antisymm hhi hlo
      have hpow := primeOrdered_coordinate_rpow hR hqq
      change R ^ gamma5MassCoordinate R q = (q : ℝ) at hpow
      rw [heq] at hpow
      have hfloor : q = ⌊R ^ D⌋₊ := by rw [hpow, Nat.floor_natCast]
      simp [hfloor]
  have hcard : E.card ≤ 3 :=
    (Finset.card_le_card hsub).trans (by
      calc
        _ ≤ ({⌊R ^ D⌋₊, ⌊R ^ D⌋₊} : Finset ℕ).card + 1 := card_insert_le _ _
        _ ≤ 3 := by simp)
  have he := sum_filter_add_sum_filter_not P
    (fun q => p < q ∧ (q : ℝ) < R ^ D) g
  have heq : (∑ q ∈ P, g q) - ∑ q ∈ P.filter
      (fun q => p < q ∧ (q : ℝ) < R ^ D), g q = ∑ q ∈ E, g q := by
    dsimp [E]
    linarith
  change |(∑ q ∈ P, g q) - _| ≤ _
  rw [heq]
  calc
    _ ≤ ∑ q ∈ E, |g q| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ E, M / Z := by
      apply sum_le_sum
      intro q hq
      have hqm := (mem_filter.mp hq).1
      have hqc := (gamma5Mass_coordinate_mem_iff hR q).mp hqm
      have hqC := (gamma5Mass_coordinate_mem_iff hR q).mpr
        ⟨hqc.1, (gamma5Mass_start_bounds hCD _).1.trans hqc.2.1, hqc.2.2⟩
      have hlow := ((mem_primesIcc (rpow_nonneg (by linarith : 0 ≤ R) _)).mp hqC).2.1
      exact (hg q hqm).trans (div_le_div_of_nonneg_left hM hZ (hZC.trans hlow))
    _ = (E.card : ℝ) * (M / Z) := by simp
    _ ≤ 3 * (M / Z) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

theorem upper_deletion {Z M H : ℝ} (hZ : 0 < Z) (hM : 0 ≤ M)
    (P : Finset ℕ) (hP : ∀ p ∈ P, Z ≤ (p:ℝ) ∧ (p:ℝ) ≤ H)
    (f : ℕ → ℝ) (hf : ∀ p ∈ P, |f p| ≤ M/p) :
    |(∑ p ∈ P, f p) - ∑ p ∈ P.filter (fun p : ℕ => (p:ℝ)<H), f p| ≤ M/Z := by
  let E := P.filter (fun p : ℕ => ¬(p:ℝ)<H)
  have hsub : E ⊆ {⌊H⌋₊} := by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_filter.mp hp
    have he : (p:ℝ)=H := le_antisymm (hP p hp).2 (le_of_not_gt hn)
    have he' : p=⌊H⌋₊ := by rw [← he, Nat.floor_natCast]
    simp [he']
  have hc : E.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
  have he := sum_filter_add_sum_filter_not P (fun p : ℕ => (p:ℝ)<H) f
  have heq : (∑ p ∈ P, f p) - ∑ p ∈ P.filter (fun p : ℕ => (p:ℝ)<H), f p = ∑ p ∈ E, f p := by
    dsimp [E]
    linarith
  rw [heq]
  calc
    _ ≤ ∑ p ∈ E, |f p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ E, M/Z := by
      apply sum_le_sum
      intro p hp
      have hp' := (mem_filter.mp hp).1
      exact (hf p hp').trans (div_le_div_of_nonneg_left hM hZ (hP p hp').1)
    _ = (E.card:ℝ)*(M/Z) := by simp
    _ ≤ 1*(M/Z) := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := one_mul _

theorem prime_lower {N : ℕ} {a R A B α : ℝ}
    (hR : 1<R) (hA : a ≤ A) (hZ : (N:ℝ)^α ≤ R^a) :
    ∀ p ∈ gamma5MassPrimes R A B, p.Prime ∧ (N:ℝ)^α ≤ (p:ℝ) := by
  intro p hp
  obtain ⟨hpp,hlo,_⟩ := (mem_primesIcc (rpow_nonneg (by linarith : 0 ≤ R) B)).mp hp
  exact ⟨hpp,hZ.trans ((rpow_le_rpow_of_exponent_le hR.le hA).trans hlo)⟩

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.MotherPairMassQuadrature

namespace Wu2008DoubleSieve.MotherPair

open Finset Set Real Filter MeasureTheory LiLiuPrereqBuchstab

open scoped Classical Topology Interval

theorem row_discrepancy {a U : ℝ} (ha : 1/10 ≤ a) (hU : U < 1/2) {N p : ℕ} {R C D α e : ℝ}
    (hN : 1 < N) (hα : 0 < α) (hR : 1 < R) (hp : p.Prime)
    (hC : a ≤ C) (hCD : C ≤ D) (hD : D ≤ U)
    (hZ : (N : ℝ) ^ α ≤ R ^ a)
    (hquad : ∀ (f : ℝ → ℝ) (A B : ℝ),
      ContinuousOn f (Icc (1 / 10 : ℝ) (1 / 2)) →
      (∀ t ∈ Icc (1 / 10 : ℝ) (1 / 2), |f t| ≤ (1/(1-2*U))) →
      (∀ x ∈ Icc (1 / 10 : ℝ) (1 / 2), ∀ y ∈ Icc (1 / 10 : ℝ) (1 / 2),
        |f x - f y| ≤ (1/(1-2*U)^2) * |x - y|) →
      1 / 10 ≤ A → A ≤ B → B ≤ 1 / 2 →
      |primeOrderedClosedSum R A B f - ∫ t in A..B, f t / t| < e) :
    |(∑ q ∈ rowPrimes N R C D p,
        clipH U (gamma5MassCoordinate R p) (gamma5MassCoordinate R q) / q) -
      kernelSection U C D (gamma5MassCoordinate R p)| ≤
        e + 3*(1/(1-2*U)) / (N : ℝ) ^ α + (1/(1-2*U)) / (α * (N : ℝ) ^ α) := by
  have hg : 0 < 1-2*U := by linarith
  let t := gamma5MassCoordinate R p
  let P := gamma5MassPrimes R (gamma5MassSectionStart C D t) D
  let P' := P.filter (fun q => p < q ∧ (q : ℝ) < R ^ D)
  let g := fun q : ℕ => clipH U t (gamma5MassCoordinate R q) / q
  have hpow : 0 < (N : ℝ) ^ α := rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hg (q : ℕ) : |g q| ≤ (1/(1-2*U)) / q := by
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q),
      abs_of_pos (clipH_bounds hU _ _).1]
    exact div_le_div_of_nonneg_right (clipH_bounds hU _ _).2 (Nat.cast_nonneg _)
  have hCpow := hZ.trans (rpow_le_rpow_of_exponent_le hR.le hC)
  have hb := row_boundary hR hp hCD hpow hCpow
    (by positivity : (0 : ℝ) ≤ (1/(1-2*U))) g (fun q _ => hg q)
  have hdel := gamma5Mass_divisor_deletion hN hα (by positivity : (0 : ℝ) ≤ (1/(1-2*U)))
    P' (fun q hq => prime_lower hR
      (hC.trans (gamma5Mass_start_bounds hCD t).1) hZ q (mem_filter.mp hq).1)
    g (fun q _ => hg q)
  have he : P'.filter (fun q => q.Coprime N) = rowPrimes N R C D p := by
    ext q
    simp only [P', P, rowPrimes, mem_filter, t, and_assoc]
  rw [he] at hdel
  have hs := gamma5Mass_start_bounds hCD t
  have hq := hquad (clipH U t) (gamma5MassSectionStart C D t) D
    (clipH_continuous hU t)
    (fun u _ => by rw [abs_of_pos (clipH_bounds hU t u).1]; exact (clipH_bounds hU t u).2)
    (fun u _ v _ => clipH_second_lipschitz hU t u v)
    ((ha.trans hC).trans hs.1) hs.2
    (hD.trans hU.le)
  change |(∑ q ∈ P, g q) - kernelSection U C D t| < e at hq
  change |(∑ q ∈ P, g q) - ∑ q ∈ P', g q| ≤ 3 * (1/(1-2*U)) / (N : ℝ) ^ α at hb
  have h1 := abs_sub_le (∑ q ∈ rowPrimes N R C D p, g q)
    (∑ q ∈ P', g q) (kernelSection U C D t)
  have h2 := abs_sub_le (∑ q ∈ P', g q) (∑ q ∈ P, g q) (kernelSection U C D t)
  rw [abs_sub_comm] at hb hdel
  change |(∑ q ∈ rowPrimes N R C D p, g q) - kernelSection U C D t| ≤ _
  linarith

theorem pair_quadrature_finite {a U : ℝ} (ha : 1/10 ≤ a) (hU : U < 1/2) {e : ℝ} (he : 0 < e) :
    ∀ᶠ R : ℝ in atTop, ∀ N : ℕ, 1 < N → ∀ α : ℝ, 0 < α →
      (N : ℝ) ^ α ≤ R ^ a →
      ∀ A B C D : ℝ,
      a ≤ A → A ≤ B → B ≤ U →
      a ≤ C → C ≤ D → D ≤ U →
      |reciprocalPairs U N R A B C D - rectIntegral A B C D| ≤
        6 * e + (19*(1/(1-2*U)) + 9*(1/(1-2*U)) / α) / (N : ℝ) ^ α := by
  have hg : 0 < 1-2*U := by linarith
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    primeOrdered_weighted_uniform (1/(1-2*U)) (1/(1-2*U)^2) e (by positivity) (by positivity) he,
    primeOrdered_weighted_uniform (4*(1/(1-2*U))) (4*(1/(1-2*U)^2)+10*(1/(1-2*U))) e (by positivity) (by positivity) he,
    primeOrdered_reciprocal_uniform 1 (by norm_num)] with R hR hinner houter hmass
  intro N hN α hα hZ A B C D hA hAB hB hC hCD hD
  have hAa := ha.trans hA
  have hBb := hB.trans hU.le
  have hCc := ha.trans hC
  have hDd := hD.trans hU.le
  have hr := kernelSection_regular hU hCc hCD hDd
  let P := gamma5MassPrimes R A B
  let P0 := P.filter (fun p => p.Coprime N)
  let P' := P.filter (fun p : ℕ => p.Coprime N ∧ (p:ℝ)<R^B)
  let I := ∫ t in A..B, kernelSection U C D t / t
  let E := e + 3*(1/(1-2*U)) / (N : ℝ) ^ α + (1/(1-2*U)) / (α * (N : ℝ) ^ α)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hmassP : (∑ p ∈ P, 1 / (p : ℝ)) ≤ 5 := by
    have h := (le_abs_self _).trans (hmass A B hAa hAB hBb).le
    have hi := (primeOrdered_exponent_density_bounds hAa hAB hBb).2
    dsimp [P, gamma5MassPrimes]
    linarith
  have hmassP' : (∑ p ∈ P', 1 / (p : ℝ)) ≤ 5 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => by positivity)).trans hmassP
  have hrow :
      |reciprocalPairs U N R A B C D -
        ∑ p ∈ P', kernelSection U C D (gamma5MassCoordinate R p) / p| ≤ 5 * E := by
    rw [pairs_eq_rows U hR hCD]
    change |(∑ p ∈ P', _) - ∑ p ∈ P', _| ≤ _
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ p ∈ P', E / p := by
        apply sum_le_sum
        intro p hp
        rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        exact row_discrepancy ha hU hN hα hR
          ((gamma5Mass_coordinate_mem_iff hR p).mp (mem_filter.mp hp).1).1
          hC hCD hD hZ hinner
      _ = E * ∑ p ∈ P', 1 / (p : ℝ) := by rw [mul_sum]; simp only [mul_one_div]
      _ ≤ 5 * E := by nlinarith [mul_le_mul_of_nonneg_left hmassP' hE]
  have hdel := gamma5Mass_divisor_deletion hN hα (by positivity : (0 : ℝ) ≤ 4*(1/(1-2*U)))
    P (prime_lower hR hA hZ)
    (fun p => kernelSection U C D (gamma5MassCoordinate R p) / p)
    (fun p _ => by
      rw [abs_div, abs_of_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
      exact div_le_div_of_nonneg_right (hr.1 _) (Nat.cast_nonneg _))
  have hupper := upper_deletion (rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) α)
    (show 0 ≤ 4*(1/(1-2*U)) by positivity) P0
    (fun p hp => ⟨(prime_lower hR hA hZ p (mem_filter.mp hp).1).2,
      ((mem_primesIcc (rpow_nonneg (by linarith : 0≤R) B)).mp (mem_filter.mp hp).1).2.2⟩)
    (fun p => kernelSection U C D (gamma5MassCoordinate R p)/p)
    (fun p _ => by
      rw [abs_div, abs_of_nonneg (Nat.cast_nonneg p : (0:ℝ)≤p)]
      exact div_le_div_of_nonneg_right (hr.1 _) (Nat.cast_nonneg _))
  have heP : P0.filter (fun p : ℕ => (p:ℝ)<R^B) = P' := by
    ext p
    simp only [P0, P', mem_filter, and_assoc]
  rw [heP] at hupper
  have hdel' := abs_sub_le (∑ p ∈ P, kernelSection U C D (gamma5MassCoordinate R p)/p)
    (∑ p ∈ P0, kernelSection U C D (gamma5MassCoordinate R p)/p)
    (∑ p ∈ P', kernelSection U C D (gamma5MassCoordinate R p)/p)
  have hdelboth : |(∑ p ∈ P, kernelSection U C D (gamma5MassCoordinate R p)/p)-
      ∑ p ∈ P', kernelSection U C D (gamma5MassCoordinate R p)/p| ≤
      4*(1/(1-2*U))/(α*(N:ℝ)^α)+4*(1/(1-2*U))/(N:ℝ)^α := by
    linarith
  have hquad := houter (kernelSection U C D) A B
    (primeOrdered_continuous_of_lipschitz (fun x _ y _ => hr.2 x y))
    (fun t _ => hr.1 t) (fun x _ y _ => hr.2 x y) hAa hAB hBb
  change |(∑ p ∈ P, kernelSection U C D (gamma5MassCoordinate R p) / p) - I| < e at hquad
  have h1 := abs_sub_le (reciprocalPairs U N R A B C D)
    (∑ p ∈ P', kernelSection U C D (gamma5MassCoordinate R p) / p) I
  have h2 := abs_sub_le (∑ p ∈ P', kernelSection U C D (gamma5MassCoordinate R p) / p)
    (∑ p ∈ P, kernelSection U C D (gamma5MassCoordinate R p) / p) I
  rw [abs_sub_comm] at hdelboth
  rw [rectIntegral_eq hAB hB hCD hD]
  change |reciprocalPairs U N R A B C D - I| ≤ _
  have heq : 5 * E + 4*(1/(1-2*U)) / (α * (N : ℝ) ^ α) + 4*(1/(1-2*U))/(N:ℝ)^α + e =
      6 * e + (19*(1/(1-2*U)) + 9*(1/(1-2*U)) / α) / (N : ℝ) ^ α := by dsimp [E]; ring
  linarith

theorem pair_quadrature_uniform {a U : ℝ} (ha : 1/10 ≤ a) (hU : U < 1/2) {α β ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≤ β * a) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ R : ℝ, (N : ℝ) ^ β ≤ R →
      ∀ A B C D : ℝ,
      a ≤ A → A ≤ B → B ≤ U →
      a ≤ C → C ≤ D → D ≤ U →
      |reciprocalPairs U N R A B C D - rectIntegral A B C D| < ε := by
  obtain ⟨R0, hR0⟩ := eventually_atTop.mp
    (pair_quadrature_finite ha hU (show 0 < ε / 12 by positivity))
  have hlarge := ((tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop R0)
  have hdecay : Tendsto (fun N : ℕ => (19*(1/(1-2*U))+9*(1/(1-2*U))/α) / (N : ℝ) ^ α) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hlarge, hdecay.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity)),
    eventually_ge_atTop (2 : ℕ)] with N hlargeN herr hN
  intro R hR A B C D hA hAB hB hC hCD hD
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hZ : (N : ℝ) ^ α ≤ R ^ a := by
    calc
      _ ≤ (N : ℝ) ^ (β * a) := rpow_le_rpow_of_exponent_le hN1 hαβ
      _ = ((N : ℝ) ^ β) ^ a := rpow_mul (Nat.cast_nonneg _) _ _
      _ ≤ _ := rpow_le_rpow (rpow_nonneg (Nat.cast_nonneg _) _) hR
        (by linarith)
  have h := hR0 R (hlargeN.trans hR) N (by omega) α hα hZ A B C D hA hAB hB hC hCD hD
  linarith

noncomputable def arithmeticPairs (U : ℝ) (N d : ℕ) (R A B C D : ℝ) : ℝ :=
  ∑ x ∈ primePairs N R A B C D,
    gamma5MassAtom d x.1 * gamma5MassAtom (d * x.1) x.2 *
      clipH U (gamma5MassCoordinate R x.1) (gamma5MassCoordinate R x.2)

theorem mask_bilateral {U : ℝ} (hU : U < 1/2) (d : ℕ) (R Z : ℝ) (X : Finset (ℕ × ℕ))
    (hZ : 4 ≤ Z) (hX : ∀ x ∈ X, Z ≤ (x.1 : ℝ) ∧ Z ≤ (x.2 : ℝ)) :
    (∑ x ∈ X, clipH U (gamma5MassCoordinate R x.1) (gamma5MassCoordinate R x.2) /
        ((x.1 : ℝ) * x.2)) ≤
      ∑ x ∈ X, gamma5MassAtom d x.1 * gamma5MassAtom (d * x.1) x.2 *
        clipH U (gamma5MassCoordinate R x.1) (gamma5MassCoordinate R x.2) ∧
    (∑ x ∈ X, gamma5MassAtom d x.1 * gamma5MassAtom (d * x.1) x.2 *
        clipH U (gamma5MassCoordinate R x.1) (gamma5MassCoordinate R x.2)) ≤
      (1 + 4 / Z) ^ 2 *
        ∑ x ∈ X, clipH U (gamma5MassCoordinate R x.1) (gamma5MassCoordinate R x.2) /
          ((x.1 : ℝ) * x.2) := by
  constructor
  · apply sum_le_sum
    intro x hx
    have h := mul_le_mul_of_nonneg_right
      (gamma5Mass_atoms_bilateral (d := d) hZ (hX x hx).1 (hX x hx).2).1
      (clipH_bounds hU (gamma5MassCoordinate R x.1) (gamma5MassCoordinate R x.2)).1.le
    convert h using 1
    ring
  · rw [mul_sum]
    apply sum_le_sum
    intro x hx
    have h := mul_le_mul_of_nonneg_right
      (gamma5Mass_atoms_bilateral (d := d) hZ (hX x hx).1 (hX x hx).2).2
      (clipH_bounds hU (gamma5MassCoordinate R x.1) (gamma5MassCoordinate R x.2)).1.le
    exact h.trans_eq (by ring)

theorem pairs_bilateral {a U : ℝ} (hU : U < 1/2) {N : ℕ} (d : ℕ) {R A B C D α : ℝ}
    (hR : 1 < R) (hA : a ≤ A) (hC : a ≤ C)
    (hZ : (N : ℝ) ^ α ≤ R ^ a) (hfour : 4 ≤ (N : ℝ) ^ α) :
    reciprocalPairs U N R A B C D ≤ arithmeticPairs U N d R A B C D ∧
      arithmeticPairs U N d R A B C D ≤
        (1 + 4 / (N : ℝ) ^ α) ^ 2 * reciprocalPairs U N R A B C D := by
  apply mask_bilateral hU d R ((N : ℝ) ^ α) _ hfour
  intro x hx
  obtain ⟨hp, hq⟩ := mem_product.mp (mem_filter.mp hx).1
  exact ⟨(prime_lower hR hA hZ x.1 hp).2,
    (prime_lower hR hC hZ x.2 hq).2⟩

theorem arithmetic_pair_uniform {a U : ℝ} (ha : 1/10 ≤ a) (hU : U < 1/2) {α β ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≤ β * a) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ R : ℝ, (N : ℝ) ^ β ≤ R → ∀ d : ℕ,
      ∀ A B C D : ℝ,
      a ≤ A → A ≤ B → B ≤ U →
      a ≤ C → C ≤ D → D ≤ U →
      |arithmeticPairs U N d R A B C D - rectIntegral A B C D| < ε := by
  have hg : 0 < 1-2*U := by linarith
  let τ := min 1 (ε / 4)
  have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hτε : τ ≤ ε / 4 := min_le_right _ _
  have hdecay : Tendsto (fun N : ℕ => (1 + 4 / (N : ℝ) ^ α) ^ (2 : ℕ) - 1)
      atTop (𝓝 0) := by
    have h := tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop) (a := (4 : ℝ))
    simpa only [Function.comp_apply, add_zero, one_pow, sub_self] using
      ((h.const_add 1).pow 2).sub_const 1
  filter_upwards [pair_quadrature_uniform ha hU hα hβ hαβ hτ,
    ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (4 : ℝ)),
    hdecay.eventually (gt_mem_nhds (show (0 : ℝ) < ε / (2*(16*(1/(1-2*U))+1)) by positivity)),
    eventually_ge_atTop (2 : ℕ)] with N hquad hfour hsmall hN
  intro R hNR d A B C D hA hAB hB hC hCD hD
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hR : 1 < R := (one_lt_rpow hN1 hβ).trans_le hNR
  have hZ : (N : ℝ) ^ α ≤ R ^ a := by
    calc
      _ ≤ (N : ℝ) ^ (β * a) := rpow_le_rpow_of_exponent_le hN1.le hαβ
      _ = ((N : ℝ) ^ β) ^ a := rpow_mul (Nat.cast_nonneg _) _ _
      _ ≤ _ := rpow_le_rpow (rpow_nonneg (Nat.cast_nonneg _) _) hNR
        (by linarith)
  have hb := pairs_bilateral (B := B) (D := D) hU d hR hA hC hZ hfour
  have hq := hquad R hNR A B C D hA hAB hB hC hCD hD
  have hi := rectIntegral_bounds hU (ha.trans hA) hAB hB (ha.trans hC) hCD hD
  have hq' := abs_lt.mp hq
  have hU : reciprocalPairs U N R A B C D ≤ 16*(1/(1-2*U))+1 := by linarith
  have hF : 0 ≤ (1 + 4 / (N : ℝ) ^ α) ^ (2 : ℕ) - 1 := by
    have h : 0 ≤ 4 / (N : ℝ) ^ α := by positivity
    nlinarith
  have hcost := mul_le_mul_of_nonneg_left hU hF
  have hsmall' : ((1+4/(N:ℝ)^α)^2-1)*(2*(16*(1/(1-2*U))+1)) < ε :=
    (lt_div_iff₀ (by positivity)).mp hsmall
  rw [abs_lt]
  constructor <;> nlinarith

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.MotherPairMassMain

namespace Wu2008DoubleSieve.MotherPair

open Finset Set Real Filter MeasureTheory LiLiuPrereqBuchstab

open scoped Classical Topology Interval

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem rect_mem_iff {i k N : ℕ} {δ Δ U A B C D : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (hU : U < 1/2) (hB : B ≤ U) (hD : D ≤ U)
    (x : Gamma5ClassicalLabel) :
    x ∈ rectLabels N δ (convolutionWuWindows N Δ V) A B C D ↔
    x.1 ∈ boxConvolutionSupport (convolutionWuWindows N Δ V) ∧
    x.2 ∈ primePairs N ((N:ℝ)^(1/2-δ)/x.1) A B C D := by
  have hpowers (hd : x.1 ∈ boxConvolutionSupport (convolutionWuWindows N Δ V))
      (E : ℝ) (hE : E ≤ U) : ((N:ℝ)^(1/2-δ)/x.1)^E ≤ N := by
    have hg := gamma5Mass_support_geometry hN hδ hδhi hb hd
    have hQ : 0 ≤ (N:ℝ)^(1/2-δ) := rpow_nonneg (Nat.cast_nonneg _) _
    calc
      _ ≤ ((N:ℝ)^(1/2-δ)/x.1)^1 := rpow_le_rpow_of_exponent_le hg.2.2.1.le (by linarith)
      _ = (N:ℝ)^(1/2-δ)/x.1 := rpow_one _
      _ ≤ (N:ℝ)^(1/2-δ) := div_le_self hQ (by exact_mod_cast hg.1)
      _ ≤ (N:ℝ)^1 := rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith)
      _ = N := rpow_one _
  constructor
  · intro hx
    obtain ⟨hx,hp,hq,hpN,hqN,hpa,hpb,hqc,hqd,hpq⟩ := mem_filter.mp hx
    have hd := (mem_product.mp hx).1
    have hR := (gamma5Mass_support_geometry hN hδ hδhi hb hd).2.2.1
    refine ⟨hd,mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,hpq,hqd,hpN,hqN,hpb⟩⟩
    · exact (mem_primesIcc (rpow_nonneg (by linarith : 0 ≤ (N:ℝ)^(1/2-δ)/x.1) B)).mpr ⟨hp,hpa,hpb.le⟩
    · exact (mem_primesIcc (rpow_nonneg (by linarith : 0 ≤ (N:ℝ)^(1/2-δ)/x.1) D)).mpr ⟨hq,hqc,hqd.le⟩
  · rintro ⟨hd,hx⟩
    obtain ⟨hpair,hpq,hqd,hpN,hqN,hpb⟩ := mem_filter.mp hx
    obtain ⟨hpm,hqm⟩ := mem_product.mp hpair
    have hR := (gamma5Mass_support_geometry hN hδ hδhi hb hd).2.2.1
    obtain ⟨hp,hpa,_⟩ := (mem_primesIcc (rpow_nonneg (by linarith : 0 ≤ (N:ℝ)^(1/2-δ)/x.1) B)).mp hpm
    obtain ⟨hq,hqc,_⟩ := (mem_primesIcc (rpow_nonneg (by linarith : 0 ≤ (N:ℝ)^(1/2-δ)/x.1) D)).mp hqm
    have hpN' : x.2.1 ≤ N := by exact_mod_cast (hpb.le.trans (hpowers hd B hB))
    have hqN' : x.2.2 ≤ N := by exact_mod_cast (hqd.le.trans (hpowers hd D hD))
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hd,mem_product.mpr
      ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩⟩,
      hp,hq,hpN,hqN,hpa,hpb,hqc,hqd,hpq⟩

theorem sum_rect {i k N : ℕ} {δ Δ U A B C D : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (hU : U < 1/2) (hB : B ≤ U) (hD : D ≤ U)
    (f : Gamma5ClassicalLabel → ℝ) :
    (∑ x ∈ rectLabels N δ (convolutionWuWindows N Δ V) A B C D, f x) =
    ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      ∑ pq ∈ primePairs N ((N:ℝ)^(1/2-δ)/d) A B C D, f (d,pq) := by
  let P := fun d => primePairs N ((N:ℝ)^(1/2-δ)/d) A B C D
  have he : rectLabels N δ (convolutionWuWindows N Δ V) A B C D =
      (boxConvolutionSupport (convolutionWuWindows N Δ V)).biUnion
        (fun d => (P d).image (fun pq => (d,pq))) := by
    ext x
    rw [rect_mem_iff hN hδ hδhi hb hU hB hD, Finset.mem_biUnion]
    constructor
    · rintro ⟨hd,hx⟩
      exact ⟨x.1,hd,mem_image.mpr ⟨x.2,hx,Prod.eta x⟩⟩
    · rintro ⟨d,hd,hx⟩
      obtain ⟨pq,hpq,heq⟩ := mem_image.mp hx
      cases heq
      exact ⟨hd,hpq⟩
  have hdis : ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      ∀ e ∈ boxConvolutionSupport (convolutionWuWindows N Δ V), d ≠ e →
      Disjoint ((P d).image (fun pq => (d,pq))) ((P e).image (fun pq => (e,pq))) := by
    intro d _ e _ hde
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨pq,_,heq⟩ := mem_image.mp hx
    obtain ⟨rs,_,heq'⟩ := mem_image.mp hy
    exact hde (congrArg Prod.fst (heq.trans heq'.symm))
  rw [he,sum_biUnion hdis]
  apply sum_congr rfl
  intro d _
  exact sum_image (fun pq _ rs _ heq => congrArg Prod.snd heq)

theorem main_rect_identity_eventually {a U : ℝ} (ha : 1/10 ≤ a) (hU : U < 1/2)
    (k : ℕ) {δ : ℝ} (hδ : 0<δ) (hδhi : δ<1/2) :
    ∀ᶠ N : ℕ in atTop, ∀ i : ℕ, ∀ Δ : ℝ, ∀ V : Fin i → ℝ,
      wuSourceBox k δ N i Δ V → ∀ A B C D : ℝ,
      a ≤ A → B ≤ U → a ≤ C → D ≤ U →
      gamma5ClassicalMainMass N δ (convolutionWuWindows N Δ V)
        (rectLabels N δ (convolutionWuWindows N Δ V) A B C D) =
      4*logarithmicIntegral N * ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
        (convolutionCoeff (convolutionWuWindows N Δ V) d:ℝ)*
          gamma5MassOldWeight N d ((N:ℝ)^(1/2-δ))*
          arithmeticPairs U N d ((N:ℝ)^(1/2-δ)/d) A B C D := by
  have ha0 : 0<a := by linarith
  have hα : 0<wuLocalExponent k δ*a := mul_pos (wuLocalExponent_pos k hδ hδhi) ha0
  filter_upwards [eventually_ge_atTop (2:ℕ),
    ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (4:ℝ))] with N hN hfour
  intro i Δ V hb A B C D hA hB hC hD
  unfold gamma5ClassicalMainMass
  rw [sum_rect hN hδ hδhi hb hU hB hD]
  congr 1
  apply sum_congr rfl
  intro d hd
  have hg := gamma5Mass_support_geometry hN hδ hδhi hb hd
  have hZ : (N:ℝ)^(wuLocalExponent k δ*a) ≤ ((N:ℝ)^(1/2-δ)/d)^a := by
    rw [rpow_mul (Nat.cast_nonneg _)]
    exact rpow_le_rpow (rpow_nonneg (Nat.cast_nonneg _) _) hg.2.1 ha0.le
  rw [arithmeticPairs,mul_sum]
  apply sum_congr rfl
  intro pq hpq
  obtain ⟨hpair,_hpq,_hqd,hpN,hqN,_hpb⟩ := mem_filter.mp hpq
  obtain ⟨hp,hq⟩ := mem_product.mp hpair
  have hpc := (gamma5Mass_coordinate_mem_iff hg.2.2.1 pq.1).mp hp
  have hqc := (gamma5Mass_coordinate_mem_iff hg.2.2.1 pq.2).mp hq
  have hp4 := hfour.trans (prime_lower hg.2.2.1 hA hZ pq.1 hp).2
  have hq4 := hfour.trans (prime_lower hg.2.2.1 hC hZ pq.2 hq).2
  have hp2 : 2<pq.1 := by exact_mod_cast (show (2:ℝ)<pq.1 by linarith)
  have hq2 : 2<pq.2 := by exact_mod_cast (show (2:ℝ)<pq.2 by linarith)
  have hid := gamma5Mass_two_insertions (by omega : 0<N) hg.1 hpc.1 hqc.1 hp2 hq2 hpN hqN hg.2.2.1
  have hH := clipH_eq (hpc.2.2.trans hB) (hqc.2.2.trans hD)
  dsimp only [gamma5ClassicalProduct]
  simp only [Nat.cast_mul]
  rw [mul_div_assoc,hid,hH]
  ring

theorem rectangle_mass {a U : ℝ} (ha : 1/10 ≤ a) (_haU : a ≤ U) (hU : U < 1/2) (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ i : ℕ, ∀ Δ : ℝ, ∀ V : Fin i → ℝ, wuSourceBox k δ N i Δ V →
      ∀ A B C D : ℝ,
      a ≤ A → A ≤ B → B ≤ U →
      a ≤ C → C ≤ D → D ≤ U →
      |gamma5ClassicalMainMass N δ (convolutionWuWindows N Δ V)
          (rectLabels N δ (convolutionWuWindows N Δ V) A B C D) -
        rectIntegral A B C D *
          boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V)| ≤
        ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  have hδhalf : δ < 1 / 2 := by linarith
  have hβ := wuLocalExponent_pos k hδ hδhalf
  have hα : 0 < wuLocalExponent k δ*a := mul_pos hβ (by linarith)
  have hαβ : wuLocalExponent k δ*a ≤ wuLocalExponent k δ*a := le_rfl
  obtain ⟨T1, hmass⟩ := eventually_atTop.mp
    (arithmetic_pair_uniform ha hU hα hβ hαβ hε)
  obtain ⟨T2, hid⟩ := eventually_atTop.mp (main_rect_identity_eventually ha hU k hδ hδhalf)
  refine ⟨max 4 (max T1 T2), le_max_left _ _, ?_⟩
  intro N hNT i Δ V hb A B C D hA hAB hB hC hCD hD
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hNT
  have hN : 2 ≤ N := by omega
  have hT1 : T1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hNT)
  have hT2 : T2 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hNT)
  let W := convolutionWuWindows N Δ V
  let Q := (N : ℝ) ^ (1 / 2 - δ)
  let w := fun d => (convolutionCoeff W d : ℝ) * gamma5MassOldWeight N d Q
  let J := rectIntegral A B C D
  let P := fun d => arithmeticPairs U N d (Q / d) A B C D
  have hw : ∀ d ∈ boxConvolutionSupport W, 0 ≤ w d := by
    intro d hd
    exact mul_nonneg (Nat.cast_nonneg _) (gamma5Mass_support_geometry hN hδ hδhalf hb hd).2.2.2.le
  have hp : ∀ d ∈ boxConvolutionSupport W, |P d - J| ≤ ε := by
    intro d hd
    exact (hmass N hT1 (Q / d) (gamma5Mass_support_geometry hN hδ hδhalf hb hd).2.1
      d A B C D hA hAB hB hC hCD hD).le
  have hsum :
      |(∑ d ∈ boxConvolutionSupport W, w d * P d) - J * ∑ d ∈ boxConvolutionSupport W, w d| ≤
        ε * ∑ d ∈ boxConvolutionSupport W, w d := by
    rw [mul_sum, ← sum_sub_distrib, mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro d hd
    rw [show w d * P d - J * w d = w d * (P d - J) by ring,
      abs_mul, abs_of_nonneg (hw d hd)]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hp d hd) (hw d hd)
  have hli : 0 ≤ 4 * logarithmicIntegral N := by
    have h := MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 (by norm_num)
      (by exact_mod_cast hN : (2 : ℝ) ≤ N)
    change 0 ≤ 4 * logarithmicIntegral N
    exact mul_nonneg (by norm_num) h
  rw [hid N hT2 i Δ V hb A B C D hA hB hC hD, gamma5Mass_theta_eq]
  change |4 * logarithmicIntegral N * (∑ d ∈ boxConvolutionSupport W, w d * P d) -
    J * (4 * logarithmicIntegral N * ∑ d ∈ boxConvolutionSupport W, w d)| ≤
    ε * (4 * logarithmicIntegral N * ∑ d ∈ boxConvolutionSupport W, w d)
  have hh := mul_le_mul_of_nonneg_left hsum hli
  rw [← abs_of_nonneg hli, ← abs_mul] at hh
  rw [abs_of_nonneg hli] at hh
  calc
    _ = |4 * logarithmicIntegral N *
        ((∑ d ∈ boxConvolutionSupport W, w d * P d) -
          J * ∑ d ∈ boxConvolutionSupport W, w d)| := by
      congr 1
      ring
    _ ≤ 4 * logarithmicIntegral N * (ε * ∑ d ∈ boxConvolutionSupport W, w d) := hh
    _ = _ := mul_left_comm _ _ _

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.MotherPairClassicalGeometry

namespace Wu2008DoubleSieve.MotherPair

open Finset Real Filter

open scoped Classical Topology

noncomputable def classicalAlpha (S : ℝ) (k : ℕ) (δ : ℝ) : ℝ :=
  wuLocalExponent k δ / (2 * S)

noncomputable def classicalZeta (S U : ℝ) (k : ℕ) (δ : ℝ) : ℝ :=
  wuLocalExponent k δ * min (1 / S) ((1 - 2 * U) / 2)

noncomputable def classicalCutoff (S : ℝ) (N : ℕ) (δ : ℝ)
    (x : Gamma5ClassicalLabel) : ℝ :=
  min (wuLocalCutoff N δ x.1 S)
    (sqrt (gamma5ClassicalLevel N δ x))

theorem classical_exponents_pos {S U : ℝ} (hcap : CapAdmissible S U) (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) :
    0 < classicalAlpha S k δ ∧ 0 < classicalZeta S U k δ := by
  have h := wuLocalExponent_pos k hδ hδhi
  have hS : 0 < S := by linarith [hcap.three_le_S]
  have hU : 0 < (1 - 2 * U) / 2 := by linarith [hcap.cap_lt_half]
  exact ⟨div_pos h (mul_pos (by norm_num) hS),
    mul_pos h (lt_min (one_div_pos.mpr hS) hU)⟩

theorem classical_pair_geometry {S U R p q : ℝ} (hcap : CapAdmissible S U)
    (hR : 1 < R) (hp0 : 0 < p) (hq0 : 0 < q)
    (hp : R ^ (1 / S) ≤ p) (hpq : p ≤ q)
    (hq : q ≤ R ^ U) :
    R ^ (1 - 2 * U) ≤ R / (p * q) ∧
      S * (1 - 2 * U) ≤
        log (R / (p * q)) / log (R ^ (1 / S)) ∧
      log (R / (p * q)) / log (R ^ (1 / S)) ≤
        S - 2 := by
  have hS : 0 < S := by linarith [hcap.three_le_S]
  have hR0 : 0 < R := by linarith
  have hlR : 0 < log R := log_pos hR
  have hlp := log_le_log (rpow_pos_of_pos hR0 _) hp
  have hlq := log_le_log hq0 hq
  have hlpq := log_le_log hp0 hpq
  rw [log_rpow hR0] at hlp hlq
  have he : log (R / (p * q)) = log R - log p - log q := by
    rw [log_div hR0.ne' (mul_pos hp0 hq0).ne', log_mul hp0.ne' hq0.ne']
    ring
  have hlz : 0 < log (R ^ (1 / S)) := by
    rw [log_rpow hR0]
    positivity
  constructor
  · apply (log_le_log_iff (rpow_pos_of_pos hR0 _) (div_pos hR0 (mul_pos hp0 hq0))).mp
    rw [log_rpow hR0, he]
    nlinarith
  constructor
  · apply (le_div_iff₀ hlz).mpr
    rw [he, log_rpow hR0]
    field_simp
    nlinarith
  · apply (div_le_iff₀ hlz).mpr
    rw [he, log_rpow hR0]
    have hinv : S * (1 / S) = 1 := mul_one_div_cancel hS.ne'
    nlinarith

theorem classical_ratio2_cutoff_bridge {L z : ℝ}
    (hL : 1 < L) (hz : 1 < z)
    (hv : log L / log z ≤ 3) :
    1 < min z (sqrt L) ∧ min z (sqrt L) ≤ L ∧
      log L / log (min z (sqrt L)) = max (log L / log z) 2 ∧
      2 ≤ log L / log (min z (sqrt L)) ∧
      log L / log (min z (sqrt L)) ≤ 3 := by
  have hL0 : 0 < L := by linarith
  have hlL : 0 < log L := log_pos hL
  have hlz : 0 < log z := log_pos hz
  have hsqrt : 1 < sqrt L := by
    rw [sqrt_eq_rpow]
    exact one_lt_rpow hL (by norm_num)
  have hsqrtL : sqrt L ≤ L := by
    rw [sqrt_eq_rpow]
    simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_le hL.le (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  have hlogsqrt : log (sqrt L) = log L / 2 := by
    rw [sqrt_eq_rpow, log_rpow hL0]
    ring
  have hratio : log L / log (sqrt L) = 2 := by
    rw [hlogsqrt]
    field_simp
  have heq : log L / log (min z (sqrt L)) = max (log L / log z) 2 := by
    by_cases h : z ≤ sqrt L
    · rw [min_eq_left h, max_eq_left]
      apply (le_div_iff₀ hlz).mpr
      have hh := log_le_log (by linarith : 0 < z) h
      rw [hlogsqrt] at hh
      linarith
    · have h' := le_of_lt (lt_of_not_ge h)
      rw [min_eq_right h', hratio, max_eq_right]
      apply (div_le_iff₀ hlz).mpr
      have hh := log_le_log (by linarith : 0 < sqrt L) h'
      rw [hlogsqrt] at hh
      linarith
  refine ⟨lt_min hz hsqrt, (min_le_right _ _).trans hsqrtL, heq, ?_, ?_⟩
  · rw [heq]
    exact le_max_right _ _
  · rw [heq]
    exact max_le hv (by norm_num)

structure ClassicalGeometry (S U : ℝ) (k N : ℕ) (δ : ℝ) (x : Gamma5ClassicalLabel) : Prop where
  product_pos : 0 < gamma5ClassicalProduct x
  product_le : (gamma5ClassicalProduct x : ℝ) ≤ N
  level_gt_one : 1 < gamma5ClassicalLevel N δ x
  cutoff_gt_one : 1 < classicalCutoff S N δ x
  cutoff_le_level : classicalCutoff S N δ x ≤ gamma5ClassicalLevel N δ x
  cutoff_lower : (N : ℝ) ^ (classicalZeta S U k δ) ≤ classicalCutoff S N δ x
  prime_lower : (N : ℝ) ^ (classicalAlpha S k δ) ≤ (x.2.1 : ℝ)
  ratio_eq : log (gamma5ClassicalLevel N δ x) / log (classicalCutoff S N δ x) =
    max (log (gamma5ClassicalLevel N δ x) /
      log (wuLocalCutoff N δ x.1 S)) 2
  ratio_lower : 2 ≤ log (gamma5ClassicalLevel N δ x) / log (classicalCutoff S N δ x)
  ratio_upper : log (gamma5ClassicalLevel N δ x) / log (classicalCutoff S N δ x) ≤ 3
  original_ratio_lower : S * (1 - 2 * U) ≤
    log (gamma5ClassicalLevel N δ x) / log (wuLocalCutoff N δ x.1 S)
  original_ratio_upper : log (gamma5ClassicalLevel N δ x) /
    log (wuLocalCutoff N δ x.1 S) ≤ S - 2

theorem classical_label_geometry {S U : ℝ} (hcap : CapAdmissible S U) {i k N : ℕ} {δ Δ : ℝ}
    {V : Fin i → ℝ} (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hbox : wuSourceBox k δ N i Δ V) {x : Gamma5ClassicalLabel}
    (hx : x ∈ capLabels S U N δ (convolutionWuWindows N Δ V)) :
    ClassicalGeometry S U k N δ x := by
  have hS : 0 < S := by linarith [hcap.three_le_S]
  have hU : 0 < 1 - 2 * U := by linarith [hcap.cap_lt_half]
  obtain ⟨hxambient, hp, hq, _hpN, _hqN, hzp, hpq, hqu⟩ := mem_filter.mp hx
  have hd := (mem_product.mp hxambient).1
  have hb := wuLocal_support_bounds (by omega) hδ hδhi hbox.2.2.2.2.1
    ((boxSquaredPrefixes_iff _ _).mp hbox.2.2.2.2.2) hd
  let R : ℝ := (N : ℝ) ^ (1 / 2 - δ) / x.1
  let L : ℝ := gamma5ClassicalLevel N δ x
  let z : ℝ := wuLocalCutoff N δ x.1 S
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hβ := wuLocalExponent_pos k hδ hδhi
  have hR : 1 < R := (one_lt_rpow hN1 hβ).trans_le hb.2.2
  have hR0 : 0 < R := by linarith
  have hd0 : (0 : ℝ) < x.1 := by exact_mod_cast hb.1
  have hp0 : (0 : ℝ) < x.2.1 := by exact_mod_cast hp.pos
  have hq0 : (0 : ℝ) < x.2.2 := by exact_mod_cast hq.pos
  have hpq' : (x.2.1 : ℝ) ≤ x.2.2 := by exact_mod_cast hpq.le
  have hLdef : L = R / ((x.2.1 : ℝ) * x.2.2) := by
    dsimp [L, R, gamma5ClassicalLevel, gamma5ClassicalProduct]
    push_cast
    ring
  have hpair := classical_pair_geometry hcap hR hp0 hq0 hzp hpq' hqu.le
  rw [← hLdef] at hpair
  have hL : 1 < L := (one_lt_rpow hR (by positivity)).trans_le hpair.1
  have hz : 1 < z := one_lt_rpow hR (by positivity)
  have hbridge := classical_ratio2_cutoff_bridge hL hz (hpair.2.2.trans (by linarith [hcap.S_le_five]))
  have hM : 0 < gamma5ClassicalProduct x := Nat.mul_pos (Nat.mul_pos hb.1 hp.pos) hq.pos
  have hM0 : (0 : ℝ) < gamma5ClassicalProduct x := by exact_mod_cast hM
  have hMN : (gamma5ClassicalProduct x : ℝ) ≤ N := by
    have hMQ : (gamma5ClassicalProduct x : ℝ) ≤ (N : ℝ) ^ (1 / 2 - δ) := by
      have hh := (lt_div_iff₀ hM0).mp hL
      linarith
    exact hMQ.trans (by
      simpa only [rpow_one] using
        rpow_le_rpow_of_exponent_le hN1.le (show 1 / 2 - δ ≤ 1 by linarith))
  have hpow (e : ℝ) (he : 0 ≤ e) :
      (N : ℝ) ^ (wuLocalExponent k δ * e) ≤ R ^ e := by
    rw [rpow_mul hN0.le]
    exact rpow_le_rpow (rpow_nonneg hN0.le _) hb.2.2 he
  have hprime : (N : ℝ) ^ (classicalAlpha S k δ) ≤ (x.2.1 : ℝ) := by
    calc
      _ ≤ (N : ℝ) ^ (wuLocalExponent k δ * (1 / S)) := by
        apply rpow_le_rpow_of_exponent_le hN1.le
        unfold classicalAlpha
        apply (div_le_iff₀ (mul_pos (by norm_num) hS)).mpr
        have he : wuLocalExponent k δ * (1 / S) * (2 * S) =
            2 * wuLocalExponent k δ := by field_simp
        rw [he]
        linarith
      _ ≤ R ^ (1 / S) := hpow _ (by positivity)
      _ ≤ _ := hzp
  have hcut : (N : ℝ) ^ (classicalZeta S U k δ) ≤ min z (sqrt L) := by
    apply le_min
    · calc
        _ ≤ (N : ℝ) ^ (wuLocalExponent k δ * (1 / S)) :=
          rpow_le_rpow_of_exponent_le hN1.le
            (mul_le_mul_of_nonneg_left (min_le_left _ _) hβ.le)
        _ ≤ z := hpow _ (by positivity)
    · calc
        _ ≤ (N : ℝ) ^ (wuLocalExponent k δ * ((1 - 2 * U) / 2)) :=
          rpow_le_rpow_of_exponent_le hN1.le
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hβ.le)
        _ ≤ R ^ ((1 - 2 * U) / 2) :=
          hpow _ (by positivity)
        _ = sqrt (R ^ (1 - 2 * U)) := by
          rw [sqrt_eq_rpow, ← rpow_mul hR0.le]
          congr 1
          ring
        _ ≤ sqrt L := sqrt_le_sqrt hpair.1
  exact ⟨hM, hMN, hL, hbridge.1, hbridge.2.1, hcut, hprime,
    hbridge.2.2.1, hbridge.2.2.2.1, hbridge.2.2.2.2, hpair.2.1, hpair.2.2⟩

theorem classical_polynomial_envelope {S U : ℝ} {k N : ℕ} {δ : ℝ}
    {x : Gamma5ClassicalLabel}
    (hζ : 0 < classicalZeta S U k δ) (hg : ClassicalGeometry S U k N δ x) :
    ((gamma5ClassicalProduct x * N : ℕ) : ℝ) ≤
      classicalCutoff S N δ x ^ (2 / classicalZeta S U k δ) := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  calc
    _ ≤ (N : ℝ) ^ (2 : ℝ) := by
      rw [Nat.cast_mul, rpow_two]
      nlinarith [mul_le_mul_of_nonneg_right hg.product_le hN0]
    _ = ((N : ℝ) ^ (classicalZeta S U k δ)) ^ (2 / classicalZeta S U k δ) := by
      rw [← rpow_mul hN0]
      congr 1
      field_simp
    _ ≤ _ := rpow_le_rpow (rpow_nonneg hN0 _) hg.cutoff_lower (by positivity)

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.MotherPairClassicalBV

namespace Wu2008DoubleSieve.MotherPair

open Finset Real Filter

open scoped Classical Topology

theorem classical_windows_eventually {S U : ℝ} (hcap : CapAdmissible S U) (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) :
    ∀ᶠ N : ℕ in atTop, ∀ i : ℕ, ∀ Δ : ℝ, ∀ V : Fin i → ℝ,
      wuSourceBox k δ N i Δ V →
      (∀ j p, p ∈ convolutionWuWindows N Δ V j →
        p.Prime ∧ p.Coprime N ∧ (N : ℝ) ^ (classicalAlpha S k δ) ≤ (p : ℝ)) ∧
      capLabels S U N δ (convolutionWuWindows N Δ V) ⊆
        boxConvolutionSupport (convolutionWuWindows N Δ V) ×ˢ
          (gamma5ClassicalLargePrimes N (classicalAlpha S k δ) ×ˢ
            gamma5ClassicalLargePrimes N (classicalAlpha S k δ)) := by
  filter_upwards [convolutionWuWindows_eventually_lower_cutoff (pow_pos hδ (k + 1)),
    eventually_ge_atTop (2 : ℕ)] with N hlow hN
  intro i Δ V hbox
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hβ := wuLocalExponent_pos k hδ hδhi
  have hβle : wuLocalExponent k δ ≤ δ ^ (k + 1) := min_le_left _ _
  have hαle : classicalAlpha S k δ ≤ δ ^ (k + 1) / 2 := by
    have hS : 1 ≤ S := by linarith [hcap.three_le_S]
    calc
      classicalAlpha S k δ ≤ wuLocalExponent k δ / 2 := by
        unfold classicalAlpha
        exact div_le_div_of_nonneg_left hβ.le (by norm_num) (by linarith)
      _ ≤ δ ^ (k + 1) / 2 := div_le_div_of_nonneg_right hβle (by norm_num)
  constructor
  · intro j p hp
    obtain ⟨hp, hc, hlo, _⟩ := mem_convolutionWuWindows.mp hp
    exact ⟨hp, hc, (rpow_le_rpow_of_exponent_le hN1 hαle).trans
      ((hlow Δ hbox.2.1 hbox.2.2.1 (V j) (hbox.2.2.2.2.1 j)).trans hlo)⟩
  · intro x hx
    have hg := classical_label_geometry hcap hN hδ hδhi hbox hx
    obtain ⟨ha, hp, hq, hpN, hqN, _hz, hpq, _hu⟩ := mem_filter.mp hx
    obtain ⟨hd, hpqrange⟩ := mem_product.mp ha
    obtain ⟨hprange, hqrange⟩ := mem_product.mp hpqrange
    exact mem_product.mpr ⟨hd, mem_product.mpr
      ⟨mem_filter.mpr ⟨hprange, hp, hpN, hg.prime_lower⟩,
        mem_filter.mpr ⟨hqrange, hq, hqN,
          hg.prime_lower.trans (by exact_mod_cast hpq.le)⟩⟩⟩

theorem classical_masked_bombieri_vinogradov {S U : ℝ} (hcap : CapAdmissible S U) (k : ℕ) {δ A : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ N : ℕ, T ≤ N →
      ∀ i : ℕ, ∀ Δ : ℝ, ∀ V : Fin i → ℝ, wuSourceBox k δ N i Δ V →
      ∀ X : Finset Gamma5ClassicalLabel,
        X ⊆ capLabels S U N δ (convolutionWuWindows N Δ V) →
      ∀ z : Gamma5ClassicalLabel → ℝ,
        |gamma5ClassicalRemainder N δ (convolutionWuWindows N Δ V) X z| ≤
          C * (N : ℝ) / log N ^ A := by
  have hα := (classical_exponents_pos hcap k hδ hδhi).1
  obtain ⟨C, hC, T, hBV⟩ := convolution_bombieri_vinogradov (k + 2) hα hδ hA
  refine ⟨C, hC, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop T, classical_windows_eventually hcap k hδ hδhi]
    with N hT hw
  intro i Δ V hbox X hX z
  obtain ⟨hW, hlabels⟩ := hw i Δ V hbox
  let P := gamma5ClassicalLargePrimes N (classicalAlpha S k δ)
  have hP : ∀ p ∈ P, p.Prime ∧ p.Coprime N ∧
      (N : ℝ) ^ classicalAlpha S k δ ≤ (p : ℝ) :=
    fun p hp => (mem_filter.mp hp).2
  apply (gamma5Classical_masked_remainder_le N δ _ P X (hX.trans hlabels) z).trans
  apply hBV N hT (i + 1 + 1) (by have := hbox.1; omega)
  intro j
  exact Fin.cases hP (fun j => Fin.cases hP hW j) j

theorem classical_remainder_relative {S U : ℝ} (hcap : CapAdmissible S U) (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ N : ℕ, T ≤ N →
      ∀ i : ℕ, ∀ Δ : ℝ, ∀ V : Fin i → ℝ, wuSourceBox k δ N i Δ V →
      ∀ X : Finset Gamma5ClassicalLabel,
        X ⊆ capLabels S U N δ (convolutionWuWindows N Δ V) →
      ∀ z : Gamma5ClassicalLabel → ℝ,
        |gamma5ClassicalRemainder N δ (convolutionWuWindows N Δ V) X z| ≤
          ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨C, hC, T1, hBV⟩ := classical_masked_bombieri_vinogradov hcap k hδ hδhi
    (show (0 : ℝ) < (5 * k + 6 : ℕ) by positivity)
  obtain ⟨c, hc, T2, hTheta⟩ := wu_boxTheta_lower k hδ hδhi
  have hlogTop : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog4 := (tendsto_pow_atTop (show (4 : ℕ) ≠ 0 by norm_num)).comp hlogTop
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop T1, eventually_ge_atTop T2,
    eventually_ge_atTop (2 : ℕ),
    hlog4.eventually (eventually_ge_atTop (C / (ε * c)))]
      with N hT1 hT2 hN hbudget
  intro i Δ V hbox X hX z
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hB := hBV N hT1 i Δ V hbox X hX z
  rw [rpow_natCast] at hB
  have hT := hTheta N hT2 i hbox.1 Δ hbox.2.1 hbox.2.2.1 V
    hbox.2.2.2.2.1 hbox.2.2.2.2.2
  have hpay : C / log N ^ 4 ≤ ε * c := by
    apply (div_le_iff₀ (pow_pos hlog 4)).mpr
    have h := (div_le_iff₀ (mul_pos hε hc)).mp hbudget
    simpa only [Function.comp_apply, mul_comm] using h
  calc
    _ ≤ C * N / log N ^ (5 * k + 6) := hB
    _ = (C / log N ^ 4) * ((N : ℝ) / log N ^ (5 * k + 2)) := by
      rw [show 5 * k + 6 = (5 * k + 2) + 4 by omega, pow_add]
      ring
    _ ≤ (ε * c) * ((N : ℝ) / log N ^ (5 * k + 2)) :=
      mul_le_mul_of_nonneg_right hpay (by positivity)
    _ = ε * (c * (N : ℝ) / log N ^ (5 * k + 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hT hε.le

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.MotherPairClassicalUpper

namespace Wu2008DoubleSieve.MotherPair

open Finset Real Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem classical_density_eventually {S U : ℝ} (hcap : CapAdmissible S U) (k : ℕ) {δ η : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hη : 0 < η) :
    ∃ T : ℕ, ∀ N : ℕ, T ≤ N → Even N →
      ∀ i : ℕ, ∀ Δ : ℝ, ∀ V : Fin i → ℝ, wuSourceBox k δ N i Δ V →
      ∀ x ∈ capLabels S U N δ (convolutionWuWindows N Δ V),
        ordinaryRosserMainSum true N (gamma5ClassicalProduct x)
          (wuVariableRosserLevel N δ (gamma5ClassicalProduct x))
          (classicalCutoff S N δ x) ≤
        (1 + η) ^ 2 * (4 * wuSingularSeries (gamma5ClassicalProduct x * N) /
          log (gamma5ClassicalLevel N δ x)) := by
  let ρ : ℝ := 2 * exp eulerMascheroniConstant * η / 3
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hζ := (classical_exponents_pos hcap k hδ hδhi).2
  obtain ⟨ZD, hden⟩ := ordinaryRosser_upper_density_canonical_bounded_local hρ
  obtain ⟨ZE, hEuler⟩ := eventually_atTop.mp
    (eventually_localSieveProduct_relative (2 / classicalZeta S U k δ) η
      (by positivity) hη)
  have hlarge : ∀ᶠ N : ℕ in atTop,
      max 2 (max ZD ZE) ≤ (N : ℝ) ^ classicalZeta S U k δ :=
    ((tendsto_rpow_atTop hζ).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  apply eventually_atTop.mp
  filter_upwards [hlarge, eventually_ge_atTop (2 : ℕ)] with N hlargeN hN
  intro he i Δ V hbox x hx
  have hg := classical_label_geometry hcap hN hδ hδhi hbox hx
  let L := gamma5ClassicalLevel N δ x
  let z := classicalCutoff S N δ x
  let r := log L / log z
  have hlL : 0 < log L := log_pos hg.level_gt_one
  have hlz : 0 < log z := log_pos hg.cutoff_gt_one
  have hr0 : 0 < r := div_pos hlL hlz
  have hr3 : r ≤ 3 := hg.ratio_upper
  have hzlarge : max 2 (max ZD ZE) ≤ z := hlargeN.trans hg.cutoff_lower
  have hz2 : 2 ≤ z := (le_max_left _ _).trans hzlarge
  have hzD : ZD ≤ z := (le_max_left _ _).trans ((le_max_right _ _).trans hzlarge)
  have hzE : ZE ≤ z := (le_max_right _ _).trans ((le_max_right _ _).trans hzlarge)
  have hdensity := hden N (gamma5ClassicalProduct x) he z L r hzD hz2
    (by linarith [hg.level_gt_one]) rfl
    (by have := hg.ratio_lower; change 2 ≤ r at this; linarith) (by linarith)
  have hMN : 0 < gamma5ClassicalProduct x * N :=
    Nat.mul_pos hg.product_pos (by omega)
  have hC : 0 < wuSingularSeries (gamma5ClassicalProduct x * N) :=
    wuSingularSeries_pos _ hMN
  have hnorm := hEuler z hzE (gamma5ClassicalProduct x * N) hMN
    (he.mul_left _) (classical_polynomial_envelope hζ hg)
  have hbase : 0 < 2 * exp (-eulerMascheroniConstant) *
      wuSingularSeries (gamma5ClassicalProduct x * N) / log z := by positivity
  have hprod : localSieveProduct (gamma5ClassicalProduct x * N) z ≤
      (1 + η) * (2 * r * wuSingularSeries (gamma5ClassicalProduct x * N) /
        (exp eulerMascheroniConstant * log L)) := by
    have hratio :
        localSieveProduct (gamma5ClassicalProduct x * N) z /
          (2 * exp (-eulerMascheroniConstant) *
            wuSingularSeries (gamma5ClassicalProduct x * N) / log z) ≤ 1 + η := by
      linarith [(le_abs_self (_ : ℝ)).trans hnorm]
    have h := (div_le_iff₀ hbase).mp hratio
    have heq : 2 * exp (-eulerMascheroniConstant) *
        wuSingularSeries (gamma5ClassicalProduct x * N) / log z =
      2 * r * wuSingularSeries (gamma5ClassicalProduct x * N) /
        (exp eulerMascheroniConstant * log L) := by
      rw [exp_neg]
      dsimp [r]
      field_simp
    rwa [heq] at h
  have hF : 0 ≤ jr1965F r + ρ := by
    rw [jr1965F_eq_of_le_three hr3]
    positivity
  exact hdensity.trans ((mul_le_mul_of_nonneg_left hprod hF).trans
    (canonical_upper_normalization_budget hr0 hr3 hC.le hlL hη.le))

theorem classical_label_finite_upper {S U : ℝ} (hcap : CapAdmissible S U) {i k N : ℕ} {δ Δ : ℝ}
    {V : Fin i → ℝ} (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hbox : wuSourceBox k δ N i Δ V) {x : Gamma5ClassicalLabel}
    (hx : x ∈ capLabels S U N δ (convolutionWuWindows N Δ V)) :
    (sourceSieveCount N (gamma5ClassicalProduct x) (x.1 * N)
      (wuLocalCutoff N δ x.1 S) : ℝ) ≤
      (logarithmicIntegral N / (Nat.totient (gamma5ClassicalProduct x) : ℝ)) *
        ordinaryRosserMainSum true N (gamma5ClassicalProduct x)
          (wuVariableRosserLevel N δ (gamma5ClassicalProduct x))
          (classicalCutoff S N δ x) +
        ordinaryRosserRemainder true N (gamma5ClassicalProduct x)
          (wuVariableRosserLevel N δ (gamma5ClassicalProduct x))
          (classicalCutoff S N δ x) := by
  have hg := classical_label_geometry hcap hN hδ hδhi hbox hx
  obtain ⟨_ha, hp, hq, _hpN, _hqN, hzp, hpq, _hqu⟩ := mem_filter.mp hx
  have hsame := gamma5Classical_source_count_eq (N := N) (d := x.1) hp hq hzp
    (hzp.trans (by exact_mod_cast hpq.le))
  change sourceSieveCount N (gamma5ClassicalProduct x) (x.1 * N) _ =
    sourceSieveCount N (gamma5ClassicalProduct x) (gamma5ClassicalProduct x * N) _ at hsame
  rw [hsame]
  have hfloor : gamma5ClassicalLevel N δ x <
      (wuVariableRosserLevel N δ (gamma5ClassicalProduct x) : ℝ) := by
    exact_mod_cast Nat.lt_floor_add_one (gamma5ClassicalLevel N δ x)
  have hD : 1 < wuVariableRosserLevel N δ (gamma5ClassicalProduct x) := by
    exact_mod_cast hg.level_gt_one.trans hfloor
  apply (gamma5Classical_source_count_antitone N (gamma5ClassicalProduct x)
    (gamma5ClassicalProduct x * N) (min_le_left _ _)).trans
  exact ordinaryRosser_upper_finite hD (hg.cutoff_le_level.trans hfloor.le)

theorem classical_mask_upper {S U : ℝ} (hcap : CapAdmissible S U) (k : ℕ) (_hk : 1 ≤ k) {δ η ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hη : 0 < η) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ i : ℕ, ∀ Δ : ℝ, ∀ V : Fin i → ℝ, wuSourceBox k δ N i Δ V →
      ∀ X : Finset Gamma5ClassicalLabel,
        X ⊆ capLabels S U N δ (convolutionWuWindows N Δ V) →
        fixedCount S N δ (convolutionWuWindows N Δ V) X ≤
          (1 + η) ^ 2 * gamma5ClassicalMainMass N δ (convolutionWuWindows N Δ V) X +
            ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  have hδhalf : δ < 1 / 2 := by linarith
  obtain ⟨TD, hden⟩ := classical_density_eventually hcap k hδ hδhalf hη
  obtain ⟨TR, hrem⟩ := classical_remainder_relative hcap k hδ hδhalf hε
  refine ⟨max 4 (max TD TR), le_max_left _ _, ?_⟩
  intro N hNT he i Δ V hbox X hX
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hNT
  have hN : 2 ≤ N := by omega
  have hND : TD ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hNT)
  have hNR : TR ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hNT)
  have hli : 0 ≤ logarithmicIntegral N :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 (by norm_num)
      (by exact_mod_cast hN)
  have hpoint : ∀ x ∈ X,
      (sourceSieveCount N (gamma5ClassicalProduct x) (x.1 * N)
        (wuLocalCutoff N δ x.1 S) : ℝ) ≤
        (logarithmicIntegral N / (Nat.totient (gamma5ClassicalProduct x) : ℝ)) *
          ((1 + η) ^ 2 * (4 * wuSingularSeries (gamma5ClassicalProduct x * N) /
            log (gamma5ClassicalLevel N δ x))) +
          ordinaryRosserRemainder true N (gamma5ClassicalProduct x)
            (wuVariableRosserLevel N δ (gamma5ClassicalProduct x))
            (classicalCutoff S N δ x) := by
    intro x hx
    apply (classical_label_finite_upper hcap hN hδ hδhalf hbox (hX hx)).trans
    exact add_le_add (mul_le_mul_of_nonneg_left
      (hden N hND he i Δ V hbox x (hX hx)) (div_nonneg hli (Nat.cast_nonneg _))) le_rfl
  have hfinite :
      fixedCount S N δ (convolutionWuWindows N Δ V) X ≤
        (1 + η) ^ 2 * gamma5ClassicalMainMass N δ (convolutionWuWindows N Δ V) X +
          gamma5ClassicalRemainder N δ (convolutionWuWindows N Δ V) X
            (classicalCutoff S N δ) := by
    unfold fixedCount gamma5ClassicalMainMass gamma5ClassicalRemainder
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    have h := mul_le_mul_of_nonneg_left (hpoint x hx)
      (Nat.cast_nonneg (convolutionCoeff (convolutionWuWindows N Δ V) x.1))
    convert h using 1
    dsimp only [gamma5ClassicalLevel]
    ring
  exact hfinite.trans (add_le_add le_rfl
    ((le_abs_self _).trans (hrem N hNR i Δ V hbox X hX (classicalCutoff S N δ))))

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthClosureEnvelope

namespace Wu2008DoubleSieve

open Set Real Filter MeasureTheory

open scoped Classical Topology

noncomputable def truncatedSixthClosureInf (g : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sInf (g '' Icc a b)

theorem truncatedSixthClosure_inf_bounds {g : ℝ → ℝ} {M a b : ℝ}
    (hg : ∀ t, 0 ≤ g t ∧ g t ≤ M) (hab : a ≤ b) :
    0 ≤ truncatedSixthClosureInf g a b ∧ truncatedSixthClosureInf g a b ≤ M := by
  have hne : (g '' Icc a b).Nonempty := ⟨g a, mem_image_of_mem g ⟨le_rfl, hab⟩⟩
  have hbd : BddBelow (g '' Icc a b) := ⟨0, by
    rintro _ ⟨t, _, rfl⟩
    exact (hg t).1⟩
  exact ⟨le_csInf hne (by rintro _ ⟨t, _, rfl⟩; exact (hg t).1),
    (csInf_le hbd (mem_image_of_mem g ⟨le_rfl, hab⟩)).trans (hg a).2⟩

theorem truncatedSixthClosure_inf_le {g : ℝ → ℝ} {a b t : ℝ}
    (hg : ∀ t, 0 ≤ g t) (ht : t ∈ Icc a b) :
    truncatedSixthClosureInf g a b ≤ g t :=
  csInf_le ⟨0, by rintro _ ⟨s, _, rfl⟩; exact hg s⟩ (mem_image_of_mem g ht)

theorem truncatedSixthClosure_inf_tendsto {g : ℝ → ℝ} {a b : ℕ → ℝ} {s : ℝ}
    (hg : ∀ t, 0 ≤ g t) (hc : ContinuousAt g s)
    (hab : ∀ n, a n ≤ b n) (ha : Tendsto a atTop (𝓝 s)) (hb : Tendsto b atTop (𝓝 s)) :
    Tendsto (fun n => truncatedSixthClosureInf g (a n) (b n)) atTop (𝓝 (g s)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨r, hr, hclose⟩ := Metric.continuousAt_iff.mp hc (ε / 2) (half_pos hε)
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((ha.eventually (Metric.ball_mem_nhds s hr)).and (hb.eventually (Metric.ball_mem_nhds s hr)))
  refine ⟨T, fun n hn => ?_⟩
  have ha' := abs_lt.mp (show |a n - s| < r by simpa [Real.dist_eq] using (hT n hn).1)
  have hb' := abs_lt.mp (show |b n - s| < r by simpa [Real.dist_eq] using (hT n hn).2)
  have hgclose (t : ℝ) (ht : t ∈ Icc (a n) (b n)) : |g t - g s| < ε / 2 := by
    apply hclose
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hne : (g '' Icc (a n) (b n)).Nonempty :=
    ⟨g (a n), mem_image_of_mem g ⟨le_rfl, hab n⟩⟩
  have hlo : g s - ε / 2 ≤ truncatedSixthClosureInf g (a n) (b n) := by
    apply le_csInf hne
    rintro _ ⟨t, ht, rfl⟩
    linarith [(abs_lt.mp (hgclose t ht)).1]
  have hhi := (truncatedSixthClosure_inf_le hg ⟨le_rfl, hab n⟩).trans
    (show g (a n) ≤ g s + ε / 2 by linarith [(abs_lt.mp (hgclose (a n) ⟨le_rfl, hab n⟩)).2])
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

noncomputable def truncatedSixthClosureRegion (gain : Bool) (δ : ℝ) : Set (ℝ × ℝ) :=
  if gain then {v | truncatedSixthLowerAdmissibleRegion δ v.1 v.2}
  else {v | truncatedSixthLowerWedge δ v.1 v.2}

noncomputable def truncatedSixthClosureCoefficient (gain : Bool) (δ : ℝ) (s : ℝ) : ℝ :=
  if gain then truncatedSixthMassEffective δ s
  else wuLowerCoefficient (truncatedSixthMassClip s)

noncomputable def truncatedSixthClosureInner (gain : Bool) (δ : ℝ) (n : ℕ) :
    Finset (ℕ × ℕ) :=
  (truncatedSixthClosureCells n).filter (fun j =>
    truncatedSixthClosureLower n j ∈ truncatedSixthClosureRegion gain δ ∧
    truncatedSixthClosureUpper n j ∈ truncatedSixthClosureRegion gain δ)

noncomputable def truncatedSixthClosureWeight (gain : Bool) (δ : ℝ) (n : ℕ) (j : ℕ × ℕ) : ℝ :=
  truncatedSixthClosureInf (truncatedSixthClosureCoefficient gain δ)
    (truncatedSixthLowerS δ (truncatedSixthClosureUpper n j).1 (truncatedSixthClosureUpper n j).2)
    (truncatedSixthLowerS δ (truncatedSixthClosureLower n j).1 (truncatedSixthClosureLower n j).2)

theorem truncatedSixthClosure_s_order {δ : ℝ} {l u : ℝ × ℝ} (h : l ≤ u) :
    truncatedSixthLowerS δ u.1 u.2 ≤ truncatedSixthLowerS δ l.1 l.2 := by
  unfold truncatedSixthLowerS
  apply div_le_div_of_nonneg_right _ truncatedSixthLower_parameters.1.le
  linarith [h.1, h.2]

theorem truncatedSixthClosure_corners_order (n : ℕ) (j : ℕ × ℕ) :
    truncatedSixthClosureLower n j ≤ truncatedSixthClosureUpper n j :=
  ⟨(truncatedSixthClosure_lo_lt_hi _ _).le, (truncatedSixthClosure_lo_lt_hi _ _).le⟩

theorem truncatedSixthClosure_region_between {gain : Bool} {δ : ℝ} {l u v : ℝ × ℝ}
    (hl : l ∈ truncatedSixthClosureRegion gain δ) (hu : u ∈ truncatedSixthClosureRegion gain δ)
    (hv : l ≤ v ∧ v ≤ u) : v ∈ truncatedSixthClosureRegion gain δ := by
  have hR {l u : ℝ × ℝ}
      (hl : truncatedSixthLowerRegion δ l.1 l.2) (hu : truncatedSixthLowerRegion δ u.1 u.2)
      (hvl : l ≤ v) (hvu : v ≤ u) : truncatedSixthLowerRegion δ v.1 v.2 :=
    ⟨hl.1.trans hvl.1, hvu.1.trans hu.2.1, hl.2.2.1.trans hvl.2,
      hvu.2.trans hu.2.2.2.1, (add_le_add hvu.1 hvu.2).trans hu.2.2.2.2⟩
  cases gain
  · exact ⟨hR hl.1 hu.1 hv.1 hv.2, hl.2.trans_le hv.1.2⟩
  · exact ⟨hR hl.1 hu.1 hv.1 hv.2, hv.2.2.trans hu.2⟩

theorem truncatedSixthClosure_region_bounds {gain : Bool} {δ : ℝ} {v : ℝ × ℝ}
    (hv : v ∈ truncatedSixthClosureRegion gain δ) :
    truncatedSixthLowerRegion δ v.1 v.2 := by
  cases gain <;> exact hv.1

theorem truncatedSixthClosure_region_frontier (gain : Bool) (δ : ℝ) :
    volume (frontier (truncatedSixthClosureRegion gain δ)) = 0 := by
  cases gain
  · apply Convex.addHaar_frontier
    intro v hv w hw A B hA hB hsum
    refine ⟨(truncatedSixthMass_regions_convex δ).1 hv.1 hw.1 hA hB hsum, ?_⟩
    change truncatedSixthLowerC δ / 2 < A * v.2 + B * w.2
    have hEq : A * (truncatedSixthLowerC δ / 2) + B * (truncatedSixthLowerC δ / 2) =
        truncatedSixthLowerC δ / 2 := by rw [← add_mul, hsum, one_mul]
    by_cases ha : A = 0
    · have hb : B = 1 := by linarith
      simpa [ha, hb] using hw.2
    · have hlt := mul_lt_mul_of_pos_left hv.2 (lt_of_le_of_ne hA (Ne.symm ha))
      have hle := mul_le_mul_of_nonneg_left hw.2.le hB
      linarith
  · exact (truncatedSixthMass_regions_convex δ).2.addHaar_frontier volume

theorem truncatedSixthClosure_coefficient_bounds {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 100) (gain : Bool) (s : ℝ) :
    0 ≤ truncatedSixthClosureCoefficient gain δ s ∧
      truncatedSixthClosureCoefficient gain δ s ≤ 10 := by
  have hs := truncatedSixthMass_clip_bounds s
  have he := truncatedSixthLower_effective_bounds hδ hδhi hs
  cases gain
  · have ha : 0 ≤ wuLowerCoefficient (truncatedSixthMassClip s) := by
      unfold wuLowerCoefficient
      have hf := MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965f_nonneg
        (show 0 < truncatedSixthMassClip s by linarith [hs.1])
      have hs0 : 0 ≤ truncatedSixthMassClip s := by linarith [hs.1]
      positivity
    have hh := wuImprovementLimit_nonneg false hδ (by linarith)
      (s := truncatedSixthMassClip s) (by linarith [hs.1]) (by linarith [hs.2])
    exact ⟨ha, by dsimp [truncatedSixthClosureCoefficient]; linarith [he.2]⟩
  · exact he

theorem truncatedSixthClosure_weight_bounds {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 100) (gain : Bool) (n : ℕ) (j : ℕ × ℕ) :
    0 ≤ truncatedSixthClosureWeight gain δ n j ∧ truncatedSixthClosureWeight gain δ n j ≤ 10 :=
  truncatedSixthClosure_inf_bounds (truncatedSixthClosure_coefficient_bounds hδ hδhi gain)
    (truncatedSixthClosure_s_order (truncatedSixthClosure_corners_order n j))

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthClosureDCT

namespace Wu2008DoubleSieve

open Finset Set Real Filter MeasureTheory

open scoped Classical Topology

noncomputable def truncatedSixthClosureDensity (gain : Bool) (δ : ℝ) (n : ℕ) (j : ℕ × ℕ) : ℝ :=
  truncatedSixthClosureWeight gain δ n j /
    (max truncatedSixthLowerAlpha (truncatedSixthClosureUpper n j).1 *
      max truncatedSixthLowerBeta (truncatedSixthClosureUpper n j).2 *
      max (2 * truncatedSixthLowerAlpha)
        (truncatedSixthLowerC δ - (truncatedSixthClosureLower n j).1 -
          (truncatedSixthClosureLower n j).2))

noncomputable def truncatedSixthClosureStep (gain : Bool) (δ : ℝ) (n : ℕ) (v : ℝ × ℝ) : ℝ :=
  ∑ j ∈ truncatedSixthClosureInner gain δ n,
    (truncatedSixthClosureCell n j).indicator (fun _ => truncatedSixthClosureDensity gain δ n j) v

noncomputable def truncatedSixthClosureKernel (gain : Bool) (δ : ℝ) (v : ℝ × ℝ) : ℝ :=
  if v ∈ truncatedSixthClosureRegion gain δ then
    truncatedSixthClosureCoefficient gain δ (truncatedSixthLowerS δ v.1 v.2) /
      (v.1 * v.2 * (truncatedSixthLowerC δ - v.1 - v.2)) else 0

theorem truncatedSixthClosure_kernel_eq {δ : ℝ} (hδ : 0 ≤ δ) (gain : Bool) :
    truncatedSixthClosureKernel gain δ =
      if gain then truncatedSixthMassAdmissibleKernel δ else truncatedSixthMassWedgeKernel δ := by
  funext v
  have he (hr : truncatedSixthLowerRegion δ v.1 v.2) :=
    truncatedSixthMass_clip_eq (truncatedSixthLower_region_bounds hδ hr).2.2.2
  cases gain
  · by_cases hv : truncatedSixthLowerWedge δ v.1 v.2
    · simp [truncatedSixthClosureKernel, truncatedSixthClosureRegion,
        truncatedSixthClosureCoefficient, truncatedSixthMassWedgeKernel,
        truncatedSixthMassAKernel, hv, hv.1, he hv.1]
    · simp [truncatedSixthClosureKernel, truncatedSixthClosureRegion,
        truncatedSixthMassWedgeKernel, hv]
  · by_cases hv : truncatedSixthLowerAdmissibleRegion δ v.1 v.2
    · simp [truncatedSixthClosureKernel, truncatedSixthClosureRegion,
        truncatedSixthClosureCoefficient, truncatedSixthMassAdmissibleKernel,
        truncatedSixthMassAKernel, truncatedSixthMassHKernel, truncatedSixthMassEffective,
        hv, hv.1, he hv.1, add_div]
    · simp [truncatedSixthClosureKernel, truncatedSixthClosureRegion,
        truncatedSixthMassAdmissibleKernel, hv]

theorem truncatedSixthClosure_density_bounds {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 100) (gain : Bool) (n : ℕ) (j : ℕ × ℕ) :
    0 ≤ truncatedSixthClosureDensity gain δ n j ∧
      truncatedSixthClosureDensity gain δ n j ≤ truncatedSixthMassKernelBound := by
  have hα := truncatedSixthLower_parameters.1
  have hβ := hα.trans truncatedSixthLower_parameters.2.1
  have hw := truncatedSixthClosure_weight_bounds hδ hδhi gain n j
  have hx : 0 < max truncatedSixthLowerAlpha (truncatedSixthClosureUpper n j).1 :=
    hα.trans_le (le_max_left _ _)
  have hy : 0 < max truncatedSixthLowerBeta (truncatedSixthClosureUpper n j).2 :=
    hβ.trans_le (le_max_left _ _)
  have hz : 0 < max (2 * truncatedSixthLowerAlpha)
      (truncatedSixthLowerC δ - (truncatedSixthClosureLower n j).1 -
        (truncatedSixthClosureLower n j).2) :=
    (mul_pos (by norm_num) hα).trans_le (le_max_left _ _)
  refine ⟨div_nonneg hw.1 (mul_nonneg (mul_nonneg hx.le hy.le) hz.le), ?_⟩
  apply div_le_div₀ (by norm_num : (0 : ℝ) ≤ 10) hw.2 (by positivity)
  exact mul_le_mul (mul_le_mul (le_max_left _ _) (le_max_left _ _) hβ.le hx.le)
    (le_max_left _ _) (by positivity) (mul_nonneg hx.le hy.le)

theorem truncatedSixthClosure_step_at_cell {gain : Bool} {δ : ℝ} {n : ℕ}
    {j : ℕ × ℕ} {v : ℝ × ℝ} (hj : j ∈ truncatedSixthClosureInner gain δ n)
    (hv : v ∈ truncatedSixthClosureCell n j) :
    truncatedSixthClosureStep gain δ n v = truncatedSixthClosureDensity gain δ n j := by
  unfold truncatedSixthClosureStep
  rw [sum_eq_single j]
  · exact Set.indicator_of_mem hv _
  · intro k _ hkj
    exact Set.indicator_of_notMem (fun hk => hkj (truncatedSixthClosure_cell_unique hk hv)) _
  · exact fun hn => False.elim (hn hj)

theorem truncatedSixthClosure_step_zero {gain : Bool} {δ : ℝ} {n : ℕ} {v : ℝ × ℝ}
    (h : ∀ j ∈ truncatedSixthClosureInner gain δ n, v ∉ truncatedSixthClosureCell n j) :
    truncatedSixthClosureStep gain δ n v = 0 := by
  exact sum_eq_zero (fun j hj => Set.indicator_of_notMem (h j hj) _)

theorem truncatedSixthClosure_step_outside {gain : Bool} {δ : ℝ} {v : ℝ × ℝ}
    (hv : v ∉ truncatedSixthClosureRegion gain δ) (n : ℕ) :
    truncatedSixthClosureStep gain δ n v = 0 := by
  apply truncatedSixthClosure_step_zero
  intro j hj hvj
  have hinner := (Finset.mem_filter.mp hj).2
  exact hv (truncatedSixthClosure_region_between hinner.1 hinner.2
    ⟨⟨hvj.1.1, hvj.2.1⟩, ⟨hvj.1.2.le, hvj.2.2.le⟩⟩)

theorem truncatedSixthClosure_step_measurable (gain : Bool) (δ : ℝ) (n : ℕ) :
    Measurable (truncatedSixthClosureStep gain δ n) := by
  apply Finset.measurable_sum
  intro j _
  exact measurable_const.indicator (truncatedSixthClosure_cell_measurable n j)

theorem truncatedSixthClosure_step_bound {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 100) (gain : Bool) (n : ℕ) (v : ℝ × ℝ) :
    ‖truncatedSixthClosureStep gain δ n v‖ ≤
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator
        (fun _ => truncatedSixthMassKernelBound) v := by
  have hK : 0 ≤ truncatedSixthMassKernelBound := by
    have hα := truncatedSixthLower_parameters.1
    have hβ := hα.trans truncatedSixthLower_parameters.2.1
    unfold truncatedSixthMassKernelBound
    positivity
  by_cases hex : ∃ j ∈ truncatedSixthClosureInner gain δ n, v ∈ truncatedSixthClosureCell n j
  · obtain ⟨j, hj, hv⟩ := hex
    have hunit := truncatedSixthClosure_cell_mem (Finset.mem_filter.mp hj).1 hv
    have hunit' : v ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
      ⟨⟨hunit.1.1, hunit.1.2.le⟩, ⟨hunit.2.1, hunit.2.2.le⟩⟩
    rw [truncatedSixthClosure_step_at_cell hj hv, Set.indicator_of_mem
      hunit']
    have hb := truncatedSixthClosure_density_bounds hδ hδhi gain n j
    simpa [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2
  · rw [truncatedSixthClosure_step_zero (by simpa only [not_exists, not_and] using hex), norm_zero]
    exact Set.indicator_nonneg (fun _ _ => hK) _

theorem truncatedSixthClosure_density_tendsto {δ : ℝ} {gain : Bool} {v : ℝ × ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 100)
    (hv : v ∈ truncatedSixthClosureRegion gain δ)
    (hc : ContinuousAt (truncatedSixthClosureCoefficient gain δ) (truncatedSixthLowerS δ v.1 v.2)) :
    Tendsto (fun n => truncatedSixthClosureDensity gain δ n
      (truncatedSixthClosureIndex n v.1, truncatedSixthClosureIndex n v.2))
      atTop (𝓝 (truncatedSixthClosureKernel gain δ v)) := by
  let j := fun n => (truncatedSixthClosureIndex n v.1, truncatedSixthClosureIndex n v.2)
  have hr := truncatedSixthClosure_region_bounds hv
  have hb := truncatedSixthLower_region_bounds hδ.le hr
  have hx := truncatedSixthClosure_corner_tendsto hb.1.le
  have hy := truncatedSixthClosure_corner_tendsto hb.2.1.le
  have hscont : Continuous (fun v : ℝ × ℝ => truncatedSixthLowerS δ v.1 v.2) := by
    unfold truncatedSixthLowerS
    fun_prop
  have hlo : Tendsto (fun n => truncatedSixthClosureLower n (j n)) atTop (𝓝 v) :=
    hx.1.prodMk_nhds hy.1
  have hup : Tendsto (fun n => truncatedSixthClosureUpper n (j n)) atTop (𝓝 v) :=
    hx.2.prodMk_nhds hy.2
  have hw := truncatedSixthClosure_inf_tendsto
    (fun t => (truncatedSixthClosure_coefficient_bounds hδ hδhi gain t).1) hc
    (fun n => truncatedSixthClosure_s_order (truncatedSixthClosure_corners_order n (j n)))
    (hscont.continuousAt.tendsto.comp hup) (hscont.continuousAt.tendsto.comp hlo)
  have hd := (((tendsto_const_nhds (x := truncatedSixthLowerAlpha)).max hx.2).mul
    ((tendsto_const_nhds (x := truncatedSixthLowerBeta)).max hy.2)).mul
    ((tendsto_const_nhds (x := 2 * truncatedSixthLowerAlpha)).max
      (((tendsto_const_nhds (x := truncatedSixthLowerC δ)).sub hx.1).sub hy.1))
  have hde : max truncatedSixthLowerAlpha v.1 * max truncatedSixthLowerBeta v.2 *
      max (2 * truncatedSixthLowerAlpha) (truncatedSixthLowerC δ - v.1 - v.2) =
      v.1 * v.2 * (truncatedSixthLowerC δ - v.1 - v.2) := by
    rw [max_eq_right hr.1, max_eq_right hr.2.2.1, max_eq_right hb.2.2.1]
  have hden : v.1 * v.2 * (truncatedSixthLowerC δ - v.1 - v.2) ≠ 0 := by
    have hα := truncatedSixthLower_parameters.1
    have hz : 0 < truncatedSixthLowerC δ - v.1 - v.2 := by linarith [hb.2.2.1]
    exact (mul_pos (mul_pos hb.1 hb.2.1) hz).ne'
  have hlim := hw.div hd (by rw [hde]; exact hden)
  change Tendsto (fun n => truncatedSixthClosureDensity gain δ n (j n)) atTop
    (𝓝 (truncatedSixthClosureCoefficient gain δ (truncatedSixthLowerS δ v.1 v.2) /
      (max truncatedSixthLowerAlpha v.1 * max truncatedSixthLowerBeta v.2 *
        max (2 * truncatedSixthLowerAlpha) (truncatedSixthLowerC δ - v.1 - v.2)))) at hlim
  rw [hde] at hlim
  simpa only [truncatedSixthClosureKernel, ite_eq_left hv] using hlim

theorem truncatedSixthClosure_step_tendsto {δ : ℝ} {gain : Bool} {v : ℝ × ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 100)
    (hfront : v ∉ frontier (truncatedSixthClosureRegion gain δ))
    (hc : ContinuousAt (truncatedSixthClosureCoefficient gain δ) (truncatedSixthLowerS δ v.1 v.2)) :
    Tendsto (fun n => truncatedSixthClosureStep gain δ n v)
      atTop (𝓝 (truncatedSixthClosureKernel gain δ v)) := by
  by_cases hv : v ∈ truncatedSixthClosureRegion gain δ
  · have hr := truncatedSixthClosure_region_bounds hv
    have hb := truncatedSixthLower_region_bounds hδ.le hr
    have hp := truncatedSixthLower_parameters
    have hx1 : v.1 < 1 := by linarith [hr.2.1, hp.2.2.1, hp.2.2.2.1]
    have hy1 : v.2 < 1 := by linarith [hr.2.2.2.1, hp.2.2.2.1]
    have hin : v ∈ interior (truncatedSixthClosureRegion gain δ) := by
      by_contra h
      exact hfront ⟨subset_closure hv, h⟩
    let j := fun n => (truncatedSixthClosureIndex n v.1, truncatedSixthClosureIndex n v.2)
    have hx := truncatedSixthClosure_corner_tendsto hb.1.le
    have hy := truncatedSixthClosure_corner_tendsto hb.2.1.le
    have hlo : Tendsto (fun n => truncatedSixthClosureLower n (j n)) atTop (𝓝 v) :=
      hx.1.prodMk_nhds hy.1
    have hup : Tendsto (fun n => truncatedSixthClosureUpper n (j n)) atTop (𝓝 v) :=
      hx.2.prodMk_nhds hy.2
    apply (truncatedSixthClosure_density_tendsto hδ hδhi hv hc).congr'
    filter_upwards [hlo.eventually (mem_of_superset (isOpen_interior.mem_nhds hin) interior_subset),
      hup.eventually (mem_of_superset (isOpen_interior.mem_nhds hin) interior_subset)] with n hnlo hnup
    apply (truncatedSixthClosure_step_at_cell ?_ ?_).symm
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨mem_range.mpr (truncatedSixthClosure_index_lt n hb.1.le hx1),
          mem_range.mpr (truncatedSixthClosure_index_lt n hb.2.1.le hy1)⟩, hnlo, hnup⟩
    · exact ⟨truncatedSixthClosure_index_bounds n hb.1.le, truncatedSixthClosure_index_bounds n hb.2.1.le⟩
  · simp only [truncatedSixthClosure_step_outside hv, truncatedSixthClosureKernel, ite_eq_right hv]
    exact tendsto_const_nhds

theorem truncatedSixthClosure_integral_tendsto {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 100) (gain : Bool) :
    Tendsto (fun n => ∫ v : ℝ × ℝ, truncatedSixthClosureStep gain δ n v) atTop
      (𝓝 (∫ v : ℝ × ℝ, truncatedSixthClosureKernel gain δ v)) := by
  have hcoeff : ∀ᵐ v : ℝ × ℝ, ContinuousAt (truncatedSixthClosureCoefficient gain δ)
      (truncatedSixthLowerS δ v.1 v.2) := by
    cases gain
    · exact Eventually.of_forall (fun _ => truncatedSixthMass_clipped_classical_continuous.continuousAt)
    · exact truncatedSixthMass_effective_pullback_ae hδ hδhi
  apply tendsto_integral_of_dominated_convergence
    ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator (fun _ => truncatedSixthMassKernelBound))
  · exact fun n => (truncatedSixthClosure_step_measurable gain δ n).aestronglyMeasurable
  · exact (integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne).integrable_indicator
      (measurableSet_Icc.prod measurableSet_Icc)
  · exact fun n => Eventually.of_forall (truncatedSixthClosure_step_bound hδ hδhi gain n)
  · filter_upwards [hcoeff, compl_mem_ae_iff.mpr (truncatedSixthClosure_region_frontier gain δ)]
      with v hc hf
    exact truncatedSixthClosure_step_tendsto hδ hδhi hf hc

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthClosureSufficiency

namespace Wu2008DoubleSieve

open Finset Set Real Filter MeasureTheory

open scoped Classical Topology

noncomputable def truncatedSixthClosureRcoef (δ : ℝ) (n : ℕ) (j : ℕ × ℕ) : ℝ :=
  truncatedSixthMassRectangleCoefficient δ
    (truncatedSixthClosureLo n j.1) (truncatedSixthClosureHi n j.1)
    (truncatedSixthClosureLo n j.2) (truncatedSixthClosureHi n j.2)

noncomputable def truncatedSixthClosureSum (gain : Bool) (δ : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ truncatedSixthClosureInner gain δ n,
    truncatedSixthClosureWeight gain δ n j * truncatedSixthClosureRcoef δ n j

theorem truncatedSixthClosure_inner_geometry {gain : Bool} {δ : ℝ} {n : ℕ} {j : ℕ × ℕ}
    (hj : j ∈ truncatedSixthClosureInner gain δ n) :
    truncatedSixthLowerAlpha ≤ truncatedSixthClosureLo n j.1 ∧
      truncatedSixthLowerBeta ≤ truncatedSixthClosureLo n j.2 ∧
      truncatedSixthLowerRegion δ (truncatedSixthClosureHi n j.1) (truncatedSixthClosureHi n j.2) := by
  have hl := truncatedSixthClosure_region_bounds (Finset.mem_filter.mp hj).2.1
  exact ⟨hl.1, hl.2.2.1, truncatedSixthClosure_region_bounds (Finset.mem_filter.mp hj).2.2⟩

theorem truncatedSixthClosure_rcoef_nonneg {gain : Bool} {δ : ℝ} {n : ℕ} {j : ℕ × ℕ}
    (hj : j ∈ truncatedSixthClosureInner gain δ n) :
    0 ≤ truncatedSixthClosureRcoef δ n j := by
  have hg := truncatedSixthClosure_inner_geometry hj
  have hα := truncatedSixthLower_parameters.1
  have ha := hα.trans_le hg.1
  have hc := (hα.trans truncatedSixthLower_parameters.2.1).trans_le hg.2.1
  have hab := (truncatedSixthClosure_lo_lt_hi n j.1).le
  have hcd := (truncatedSixthClosure_lo_lt_hi n j.2).le
  have hden : 0 < truncatedSixthLowerC δ - truncatedSixthClosureLo n j.1 -
      truncatedSixthClosureLo n j.2 := by linarith [hg.2.2.2.2.2.2]
  have hlog1 := log_nonneg ((one_le_div ha).mpr hab)
  have hlog2 := log_nonneg ((one_le_div hc).mpr hcd)
  unfold truncatedSixthClosureRcoef truncatedSixthMassRectangleCoefficient
  positivity

theorem truncatedSixthClosure_log_lower {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ≤ log (b / a) := by
  have hb := ha.trans_le hab
  have h := one_sub_inv_le_log_of_pos (div_pos hb ha)
  calc
    _ = 1 - (b / a)⁻¹ := by field_simp
    _ ≤ _ := h

theorem truncatedSixthClosure_density_mass_le {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 100) {gain : Bool} {n : ℕ} {j : ℕ × ℕ}
    (hj : j ∈ truncatedSixthClosureInner gain δ n) :
    4 * (volume.real (truncatedSixthClosureCell n j) *
      truncatedSixthClosureDensity gain δ n j) ≤
      truncatedSixthClosureWeight gain δ n j * truncatedSixthClosureRcoef δ n j := by
  have hg := truncatedSixthClosure_inner_geometry hj
  have hα := truncatedSixthLower_parameters.1
  have ha := hα.trans_le hg.1
  have hc := (hα.trans truncatedSixthLower_parameters.2.1).trans_le hg.2.1
  have hab := (truncatedSixthClosure_lo_lt_hi n j.1).le
  have hcd := (truncatedSixthClosure_lo_lt_hi n j.2).le
  have hb := ha.trans_le hab
  have hd := hc.trans_le hcd
  have hden : 2 * truncatedSixthLowerAlpha ≤ truncatedSixthLowerC δ -
      truncatedSixthClosureLo n j.1 - truncatedSixthClosureLo n j.2 := by
    linarith [hg.2.2.2.2.2.2]
  have hden0 : 0 < truncatedSixthLowerC δ -
      truncatedSixthClosureLo n j.1 - truncatedSixthClosureLo n j.2 := by linarith
  have hw := (truncatedSixthClosure_weight_bounds hδ hδhi gain n j).1
  have hlogs := mul_le_mul (truncatedSixthClosure_log_lower ha hab)
    (truncatedSixthClosure_log_lower hc hcd)
    (div_nonneg (sub_nonneg.mpr hcd) hd.le)
    (log_nonneg ((one_le_div ha).mpr hab))
  have hbound := mul_le_mul_of_nonneg_left hlogs
    (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hw) hden0.le)
  rw [truncatedSixthClosure_cell_volume]
  unfold truncatedSixthClosureDensity truncatedSixthClosureRcoef truncatedSixthMassRectangleCoefficient
  simp only [truncatedSixthClosureLower, truncatedSixthClosureUpper,
    max_eq_right (hg.1.trans hab), max_eq_right (hg.2.1.trans hcd), max_eq_right hden]
  convert hbound using 1
  · simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · ring

theorem truncatedSixthClosure_step_integral (gain : Bool) (δ : ℝ) (n : ℕ) :
    (∫ v : ℝ × ℝ, truncatedSixthClosureStep gain δ n v) =
      ∑ j ∈ truncatedSixthClosureInner gain δ n,
        volume.real (truncatedSixthClosureCell n j) * truncatedSixthClosureDensity gain δ n j := by
  unfold truncatedSixthClosureStep
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro j _
    rw [integral_indicator_const _ (truncatedSixthClosure_cell_measurable n j), smul_eq_mul]
  · intro j _
    apply IntegrableOn.integrable_indicator _ (truncatedSixthClosure_cell_measurable n j)
    exact integrableOn_const ((measure_mono (show truncatedSixthClosureCell n j ⊆
      Set.Icc (truncatedSixthClosureLower n j) (truncatedSixthClosureUpper n j) from
        fun _ hv => ⟨⟨hv.1.1, hv.2.1⟩, ⟨hv.1.2.le, hv.2.2.le⟩⟩)).trans_lt
      isCompact_Icc.measure_lt_top |>.ne)

theorem truncatedSixthClosure_sum_sufficient {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 100) (hε : 0 < ε) :
    ∃ n : ℕ, truncatedSixthLowerFdelta δ + truncatedSixthLowerHadmdelta δ - ε <
      truncatedSixthClosureSum false δ n + truncatedSixthClosureSum true δ n := by
  have hlim := ((truncatedSixthClosure_integral_tendsto hδ hδhi false).const_mul 4).add
    ((truncatedSixthClosure_integral_tendsto hδ hδhi true).const_mul 4)
  have hid : 4 * (∫ v : ℝ × ℝ, truncatedSixthClosureKernel false δ v) +
      4 * (∫ v : ℝ × ℝ, truncatedSixthClosureKernel true δ v) =
      truncatedSixthLowerFdelta δ + truncatedSixthLowerHadmdelta δ := by
    simp only [truncatedSixthClosure_kernel_eq hδ.le, Bool.false_eq_true, ite_false, ite_true]
    exact (truncatedSixthMass_literal_disjoint_integral hδ hδhi).symm
  rw [hid] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds (sub_lt_self _ hε))).exists
  refine ⟨n, hn.trans_le (add_le_add ?_ ?_)⟩
  all_goals
    rw [truncatedSixthClosure_step_integral, mul_sum]
    exact sum_le_sum (fun j hj => truncatedSixthClosure_density_mass_le hδ hδhi hj)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthClosureClassical

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable def truncatedSixthClosurePairs (N : ℕ) (a b c d : ℝ) : Finset (ℕ × ℕ) :=
  primeWindow N ((N : ℝ) ^ a) ((N : ℝ) ^ b) ×ˢ
    primeWindow N ((N : ℝ) ^ c) ((N : ℝ) ^ d)

noncomputable def truncatedSixthClosureCount (N : ℕ) (a b c d : ℝ) : ℝ :=
  ∑ p ∈ truncatedSixthClosurePairs N a b c d,
    (sieveCount N (p.1 * p.2) N ((N : ℝ) ^ truncatedSixthLowerAlpha) : ℝ)

theorem truncatedSixthClosure_count_nonneg (N : ℕ) (a b c d : ℝ) :
    0 ≤ truncatedSixthClosureCount N a b c d := by
  exact sum_nonneg (fun _ _ => by
    exact_mod_cast (show (0 : ℤ) ≤ sieveCount N _ N _ from Int.natCast_nonneg _))

theorem truncatedSixthClosure_pairs_subset {N : ℕ} {δ a b c d : ℝ}
    (hN : 1 < N) (ha : truncatedSixthLowerAlpha ≤ a) (hc : truncatedSixthLowerBeta ≤ c)
    (hbd : truncatedSixthLowerRegion δ b d) :
    truncatedSixthClosurePairs N a b c d ⊆ truncatedSixthLowerPairs N δ := by
  intro p hp
  obtain ⟨hp1, hp2⟩ := mem_product.mp hp
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  have hN0 : (0 : ℝ) < N := by linarith
  have hp' := mem_primeWindow.mp hp1
  have hq' := mem_primeWindow.mp hp2
  refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_⟩
  · exact mem_primeWindow.mpr ⟨hp'.1, hp'.2.1,
      (rpow_le_rpow_of_exponent_le hNR ha).trans hp'.2.2.1,
      hp'.2.2.2.trans_le (rpow_le_rpow_of_exponent_le hNR hbd.2.1)⟩
  · exact mem_primeWindow.mpr ⟨hq'.1, hq'.2.1,
      (rpow_le_rpow_of_exponent_le hNR hc).trans hq'.2.2.1,
      hq'.2.2.2.trans_le (rpow_le_rpow_of_exponent_le hNR hbd.2.2.2.1)⟩
  · calc
      (p.1 : ℝ) * p.2 ≤ (N : ℝ) ^ b * (N : ℝ) ^ d :=
        mul_le_mul hp'.2.2.2.le hq'.2.2.2.le (Nat.cast_nonneg _) (rpow_nonneg hN0.le _)
      _ = (N : ℝ) ^ (b + d) := (rpow_add hN0 b d).symm
      _ ≤ _ := rpow_le_rpow_of_exponent_le hNR hbd.2.2.2.2

theorem truncatedSixthClosure_classical_theta_lower {N : ℕ} {δ a b c d : ℝ}
    (hN : 4 ≤ N)
    (hbd : truncatedSixthLowerRegion δ b d) :
    (4 * logarithmicIntegral N * wuSingularSeries N /
      ((truncatedSixthLowerC δ - a - c) * log N)) *
      (∑ p ∈ truncatedSixthClosurePairs N a b c d, 1 / ((p.1 : ℝ) * p.2)) ≤
    ∑ p ∈ truncatedSixthClosurePairs N a b c d, truncatedSixthLowerClassicalTheta N δ p := by
  have hN1 : 1 < N := by omega
  have hNR : (1 : ℝ) < N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  have hli : 0 ≤ logarithmicIntegral N :=
    (show (0 : ℝ) ≤ N / (2 * log N) by positivity).trans (box_trueLi_lower hN)
  have hC := wuSingularSeries_pos N (by omega)
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hp1, hp2⟩ := mem_product.mp hp
  have hp' := mem_primeWindow.mp hp1
  have hq' := mem_primeWindow.mp hp2
  have hp0 : (0 : ℝ) < p.1 := by exact_mod_cast hp'.1.pos
  have hq0 : (0 : ℝ) < p.2 := by exact_mod_cast hq'.1.pos
  have he0 : 0 < p.1 * p.2 := mul_pos hp'.1.pos hq'.1.pos
  have heR : (0 : ℝ) < (p.1 * p.2 : ℕ) := by exact_mod_cast he0
  have hlo : (N : ℝ) ^ (a + c) ≤ (p.1 * p.2 : ℕ) := by
    rw [Nat.cast_mul, rpow_add hN0]
    exact mul_le_mul hp'.2.2.1 hq'.2.2.1 (rpow_nonneg hN0.le _) hp0.le
  have hup : (p.1 * p.2 : ℕ) < (N : ℝ) ^ truncatedSixthLowerC δ := by
    have hprod : (p.1 * p.2 : ℕ) ≤ (N : ℝ) ^ (b + d) := by
      rw [Nat.cast_mul, rpow_add hN0]
      exact mul_le_mul hp'.2.2.2.le hq'.2.2.2.le hq0.le (rpow_nonneg hN0.le _)
    apply hprod.trans_lt (rpow_lt_rpow_of_exponent_lt hNR ?_)
    linarith [hbd.2.2.2.2, truncatedSixthLower_parameters.1]
  have hlpos : 0 < log ((N : ℝ) ^ truncatedSixthLowerC δ / (p.1 * p.2 : ℕ)) :=
    log_pos ((one_lt_div heR).mpr hup)
  have hlup : log ((N : ℝ) ^ truncatedSixthLowerC δ / (p.1 * p.2 : ℕ)) ≤
      (truncatedSixthLowerC δ - a - c) * log N := by
    have hlogprod := log_le_log (rpow_pos_of_pos hN0 _) hlo
    rw [log_rpow hN0] at hlogprod
    rw [log_div (rpow_pos_of_pos hN0 _).ne' heR.ne', log_rpow hN0]
    nlinarith
  have htpos : (0 : ℝ) < Nat.totient (p.1 * p.2) := by exact_mod_cast Nat.totient_pos.mpr he0
  have htot : (Nat.totient (p.1 * p.2) : ℝ) ≤ (p.1 * p.2 : ℕ) := by
    exact_mod_cast Nat.totient_le (p.1 * p.2)
  calc
    _ = 4 * logarithmicIntegral N * wuSingularSeries N /
      ((p.1 * p.2 : ℕ) * ((truncatedSixthLowerC δ - a - c) * log N)) := by
        push_cast
        simp only [div_eq_mul_inv, mul_inv]
        ring
    _ ≤ _ := by
      unfold truncatedSixthLowerClassicalTheta
      gcongr

theorem truncatedSixthClosure_classical_theta_sharp {δ a b c d ε : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (ha : truncatedSixthLowerAlpha ≤ a) (hc : truncatedSixthLowerBeta ≤ c)
    (hbd : truncatedSixthLowerRegion δ b d) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (truncatedSixthMassRectangleCoefficient δ a b c d - ε) * truncatedSixthMassScale N ≤
        ∑ p ∈ truncatedSixthClosurePairs N a b c d, truncatedSixthLowerClassicalTheta N δ p := by
  have ha0 := truncatedSixthLower_parameters.1.trans_le ha
  have hc0 := (truncatedSixthLower_parameters.1.trans truncatedSixthLower_parameters.2.1).trans_le hc
  have hL1 := log_nonneg ((one_le_div ha0).mpr hab)
  have hL2 := log_nonneg ((one_le_div hc0).mpr hcd)
  have hD : 0 < truncatedSixthLowerC δ - a - c := by
    linarith [hbd.2.2.2.2, truncatedSixthLower_parameters.1]
  let K := truncatedSixthMassRectangleCoefficient δ a b c d
  have hK : 0 ≤ K := by dsimp [K, truncatedSixthMassRectangleCoefficient]; positivity
  let τ := ε / (4 * (K + 1))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτeq : τ * (4 * (K + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  have hKτ : K * τ < ε / 2 := by nlinarith
  have hrat : K - ε / 2 < K / (1 + τ) := by
    apply (lt_div_iff₀ (by positivity : 0 < 1 + τ)).mpr
    nlinarith
  obtain ⟨T, hT4, hli⟩ := omega3X_trueLi_sharp_lower hτ
  have hmass := (truncatedSixthMass_rectangle_tendsto ha0 hab hc0 hcd).const_mul
    (4 / ((1 + τ) * (truncatedSixthLowerC δ - a - c)))
  have hlimit : 4 / ((1 + τ) * (truncatedSixthLowerC δ - a - c)) *
      (log (b / a) * log (d / c)) = K / (1 + τ) := by
    dsimp [K, truncatedSixthMassRectangleCoefficient]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hlimit] at hmass
  filter_upwards [hmass.eventually (lt_mem_nhds (show K - ε < K / (1 + τ) by linarith)),
    eventually_ge_atTop T] with N hm hN
  have hN4 := hT4.trans hN
  have hlog := log_pos (show (1 : ℝ) < N by exact_mod_cast (show 1 < N by omega))
  have hC := wuSingularSeries_pos N (by omega)
  let P := ∑ p ∈ truncatedSixthClosurePairs N a b c d, 1 / ((p.1 : ℝ) * p.2)
  have hP : 0 ≤ P := sum_nonneg (fun _ _ => by positivity)
  have hscale : 0 ≤ truncatedSixthMassScale N := by unfold truncatedSixthMassScale; positivity
  change K - ε < 4 / ((1 + τ) * (truncatedSixthLowerC δ - a - c)) * P at hm
  calc
    _ ≤ (4 / ((1 + τ) * (truncatedSixthLowerC δ - a - c)) * P) * truncatedSixthMassScale N :=
      mul_le_mul_of_nonneg_right hm.le hscale
    _ = (4 * wuSingularSeries N / ((1 + τ) * (truncatedSixthLowerC δ - a - c) * log N) * P) *
        ((N : ℝ) / log N) := by
      dsimp [truncatedSixthMassScale]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ ≤ (4 * wuSingularSeries N / ((1 + τ) * (truncatedSixthLowerC δ - a - c) * log N) * P) *
        ((1 + τ) * logarithmicIntegral N) :=
      mul_le_mul_of_nonneg_left (hli N hN) (by positivity)
    _ = (4 * logarithmicIntegral N * wuSingularSeries N /
        ((truncatedSixthLowerC δ - a - c) * log N)) * P := by field_simp
    _ ≤ _ := truncatedSixthClosure_classical_theta_lower hN4 hbd

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthClosureCount

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem truncatedSixthClosure_scale_nonneg {N : ℕ} (hN : 4 ≤ N) :
    0 ≤ truncatedSixthMassScale N := by
  have hC := wuSingularSeries_pos N (by omega)
  unfold truncatedSixthMassScale
  positivity

theorem truncatedSixthClosure_classical_theta_nonneg {N : ℕ} {δ : ℝ} {p : ℕ × ℕ}
    (hN : 4 ≤ N) (hδ : 0 ≤ δ) (hp : p ∈ truncatedSixthLowerPairs N δ) :
    0 ≤ truncatedSixthLowerClassicalTheta N δ p := by
  have hs := truncatedSixthLower_prime_s_bounds (by omega) hδ hp
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log ((N : ℝ) ^ truncatedSixthLowerAlpha) := by
    rw [log_rpow hN0]
    exact mul_pos truncatedSixthLower_parameters.1
      (log_pos (by exact_mod_cast (show 1 < N by omega)))
  have hl : 0 ≤ log ((N : ℝ) ^ truncatedSixthLowerC δ / (p.1 * p.2 : ℕ)) := by
    have h := (le_div_iff₀ hlog).mp hs.1
    linarith
  have hC := wuSingularSeries_pos N (by omega)
  have hli : 0 ≤ logarithmicIntegral N :=
    (show (0 : ℝ) ≤ N / (2 * log N) by positivity).trans (box_trueLi_lower hN)
  unfold truncatedSixthLowerClassicalTheta
  positivity

theorem truncatedSixthClosure_classical_weight_le {N n : ℕ} {δ : ℝ} {j p : ℕ × ℕ}
    (hN : 1 < N) (hδ : 0 < δ) (hδhi : δ < 1 / 100)
    (hj : j ∈ truncatedSixthClosureInner false δ n)
    (hp : p ∈ truncatedSixthClosurePairs N
      (truncatedSixthClosureLo n j.1) (truncatedSixthClosureHi n j.1)
      (truncatedSixthClosureLo n j.2) (truncatedSixthClosureHi n j.2)) :
    truncatedSixthClosureWeight false δ n j ≤ wuLowerCoefficient (truncatedSixthLowerPrimeS N δ p) := by
  have hg := truncatedSixthClosure_inner_geometry hj
  have hsub := truncatedSixthClosure_pairs_subset hN hg.1 hg.2.1 hg.2.2 hp
  have hs := truncatedSixthLower_prime_s_bounds hN hδ.le hsub
  have hx := truncatedSixthLower_coordinate_window hN (mem_product.mp hp).1
  have hy := truncatedSixthLower_coordinate_window hN (mem_product.mp hp).2
  have hslow := truncatedSixthClosure_s_order (δ := δ) (show
      (log (p.1 : ℝ) / log N, log (p.2 : ℝ) / log N) ≤ truncatedSixthClosureUpper n j from
      ⟨hx.2.le, hy.2.le⟩)
  have hshi := truncatedSixthClosure_s_order (δ := δ) (show truncatedSixthClosureLower n j ≤
      (log (p.1 : ℝ) / log N, log (p.2 : ℝ) / log N) from ⟨hx.1, hy.1⟩)
  rw [← truncatedSixthLower_prime_s_eq hN hsub] at hslow hshi
  have h := truncatedSixthClosure_inf_le
    (fun t => (truncatedSixthClosure_coefficient_bounds hδ hδhi false t).1) ⟨hslow, hshi⟩
  change truncatedSixthClosureWeight false δ n j ≤
    truncatedSixthClosureCoefficient false δ (truncatedSixthLowerPrimeS N δ p) at h
  simpa only [truncatedSixthClosureCoefficient, Bool.false_eq_true, ite_false,
    truncatedSixthMass_clip_eq hs] using h

theorem truncatedSixthClosure_classical_count {δ η ε : ℝ} {n : ℕ} {j : ℕ × ℕ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 100) (hη : 0 < η) (hηhi : η ≤ 1) (hε : 0 < ε)
    (hj : j ∈ truncatedSixthClosureInner false δ n) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (max 0 (truncatedSixthClosureWeight false δ n j - 15 * η) *
        truncatedSixthClosureRcoef δ n j - ε) * truncatedSixthMassScale N ≤
      truncatedSixthClosureCount N
        (truncatedSixthClosureLo n j.1) (truncatedSixthClosureHi n j.1)
        (truncatedSixthClosureLo n j.2) (truncatedSixthClosureHi n j.2) := by
  let L := truncatedSixthClosureWeight false δ n j - 15 * η
  by_cases hL : L ≤ 0
  · filter_upwards [eventually_ge_atTop (4 : ℕ)] with N hN _
    rw [max_eq_left hL, zero_mul, zero_sub]
    exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le)
      (truncatedSixthClosure_scale_nonneg hN)).trans (truncatedSixthClosure_count_nonneg _ _ _ _ _)
  · have hL0 : 0 < L := lt_of_not_ge hL
    have hg := truncatedSixthClosure_inner_geometry hj
    obtain ⟨T, hT, hclass⟩ :=
      truncatedSixthLower_normalized_masked_relative hδ hη hηhi (half_pos hε)
    filter_upwards [eventually_ge_atTop T,
      truncatedSixthClosure_classical_theta_sharp
        (truncatedSixthClosure_lo_lt_hi n j.1).le (truncatedSixthClosure_lo_lt_hi n j.2).le
        hg.1 hg.2.1 hg.2.2 (show 0 < ε / (2 * L) by positivity)] with N hN hmass he
    have hN4 := hT.trans hN
    let S := truncatedSixthClosurePairs N
      (truncatedSixthClosureLo n j.1) (truncatedSixthClosureHi n j.1)
      (truncatedSixthClosureLo n j.2) (truncatedSixthClosureHi n j.2)
    have hS : S ⊆ truncatedSixthLowerPairs N δ :=
      truncatedSixthClosure_pairs_subset (by omega) hg.1 hg.2.1 hg.2.2
    have hmain : L * (∑ p ∈ S, truncatedSixthLowerClassicalTheta N δ p) ≤
        truncatedSixthLowerNormalizedMain N δ η S := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_right
        (sub_le_sub_right (truncatedSixthClosure_classical_weight_le (by omega) hδ hδhi hj hp) _)
        (truncatedSixthClosure_classical_theta_nonneg hN4 hδ.le (hS hp))
    have hact := hclass N hN he S hS
    have hm := mul_le_mul_of_nonneg_left hmass hL0.le
    have heq : L * ((truncatedSixthClosureRcoef δ n j - ε / (2 * L)) * truncatedSixthMassScale N) =
        (L * truncatedSixthClosureRcoef δ n j - ε / 2) * truncatedSixthMassScale N := by field_simp
    change L * ((truncatedSixthClosureRcoef δ n j - ε / (2 * L)) * truncatedSixthMassScale N) ≤ _ at hm
    rw [heq] at hm
    have hact' : truncatedSixthLowerNormalizedMain N δ η S -
        ε / 2 * truncatedSixthMassScale N ≤ truncatedSixthClosureCount N
        (truncatedSixthClosureLo n j.1) (truncatedSixthClosureHi n j.1)
        (truncatedSixthClosureLo n j.2) (truncatedSixthClosureHi n j.2) := by
      simpa only [truncatedSixthMassScale, truncatedSixthClosureCount, S, mul_div_assoc, mul_assoc] using hact
    rw [max_eq_right hL0.le]
    change (L * truncatedSixthClosureRcoef δ n j - ε) * truncatedSixthMassScale N ≤ _
    linarith

theorem truncatedSixthClosure_gain_count {δ η ε : ℝ} {n : ℕ} {j : ℕ × ℕ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 100) (hη : 0 < η) (hε : 0 < ε)
    (hj : j ∈ truncatedSixthClosureInner true δ n) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (max 0 (truncatedSixthClosureWeight true δ n j - 15 * η) *
        truncatedSixthClosureRcoef δ n j - ε) * truncatedSixthMassScale N ≤
      truncatedSixthClosureCount N
        (truncatedSixthClosureLo n j.1) (truncatedSixthClosureHi n j.1)
        (truncatedSixthClosureLo n j.2) (truncatedSixthClosureHi n j.2) := by
  let L := truncatedSixthClosureWeight true δ n j - 15 * η
  by_cases hL : L ≤ 0
  · filter_upwards [eventually_ge_atTop (4 : ℕ)] with N hN _
    rw [max_eq_left hL, zero_mul, zero_sub]
    exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le)
      (truncatedSixthClosure_scale_nonneg hN)).trans (truncatedSixthClosure_count_nonneg _ _ _ _ _)
  · have hL0 : 0 < L := lt_of_not_ge hL
    have hg := truncatedSixthClosure_inner_geometry hj
    have hbd : truncatedSixthLowerAdmissibleRegion δ
        (truncatedSixthClosureHi n j.1) (truncatedSixthClosureHi n j.2) :=
      (mem_filter.mp hj).2.2
    let s := truncatedSixthLowerS δ (truncatedSixthClosureHi n j.1) (truncatedSixthClosureHi n j.2)
    have hs := (truncatedSixthLower_region_bounds hδ.le hbd.1).2.2.2
    change 2 ≤ s ∧ s ≤ 5 at hs
    let E := wuLowerCoefficient s + wuImprovementLimit false δ s
    have hwE : truncatedSixthClosureWeight true δ n j ≤ E := by
      have h := truncatedSixthClosure_inf_le
        (fun t => (truncatedSixthClosure_coefficient_bounds hδ hδhi true t).1)
        ⟨le_rfl, truncatedSixthClosure_s_order (δ := δ) (truncatedSixthClosure_corners_order n j)⟩
      change truncatedSixthClosureWeight true δ n j ≤ truncatedSixthClosureCoefficient true δ s at h
      change truncatedSixthClosureWeight true δ n j ≤
        wuLowerCoefficient s + wuImprovementLimit false δ s
      simpa only [truncatedSixthClosureCoefficient, ite_true, truncatedSixthMassEffective,
        truncatedSixthMass_clip_eq hs] using h
    have htol : 0 < E - L := by dsimp [L]; linarith
    obtain ⟨T, hT, hgain⟩ := truncatedSixthMass_packing_gain_count hδ hδhi htol
      (truncatedSixthClosure_lo_lt_hi n j.1).le (truncatedSixthClosure_lo_lt_hi n j.2).le
      hg.1 hg.2.1 hbd hs.1 hs.2 le_rfl
    filter_upwards [eventually_ge_atTop T,
      truncatedSixthMass_packing_theta_sharp
        (truncatedSixthClosure_lo_lt_hi n j.1).le (truncatedSixthClosure_lo_lt_hi n j.2).le
        hg.1 hg.2.1 hbd (show 0 < ε / L by positivity)] with N hN hmass he
    have hN1 : 1 < N := by omega
    have hact := hgain N hN he
    have hEL : wuLowerCoefficient s + wuImprovementLimit false δ s - (E - L) = L := by
      dsimp [E]
      ring
    rw [hEL] at hact
    let J := truncatedSixthMassPacking N
      (truncatedSixthClosureLo n j.1) (truncatedSixthClosureHi n j.1)
      (truncatedSixthClosureLo n j.2) (truncatedSixthClosureHi n j.2)
    let B := truncatedSixthMassPackingBox N (truncatedSixthClosureLo n j.1) (truncatedSixthClosureLo n j.2)
    have hdisj : Set.PairwiseDisjoint (J : Set (ℕ × ℕ)) B := by
      intro i _ k _ hik
      exact truncatedSixthMass_packing_disjoint hN1 _ _ hik
    have hsub : J.biUnion B ⊆ truncatedSixthClosurePairs N
        (truncatedSixthClosureLo n j.1) (truncatedSixthClosureHi n j.1)
        (truncatedSixthClosureLo n j.2) (truncatedSixthClosureHi n j.2) := by
      intro p hp
      obtain ⟨k, hk, hp⟩ := mem_biUnion.mp hp
      exact truncatedSixthMass_packing_box_subset hN1
        (truncatedSixthClosure_lo_lt_hi n j.1).le (truncatedSixthClosure_lo_lt_hi n j.2).le hk hp
    have hsum : (∑ k ∈ J, ∑ p ∈ B k,
        (sieveCount N (p.1 * p.2) N ((N : ℝ) ^ truncatedSixthLowerAlpha) : ℝ)) ≤
        truncatedSixthClosureCount N
          (truncatedSixthClosureLo n j.1) (truncatedSixthClosureHi n j.1)
          (truncatedSixthClosureLo n j.2) (truncatedSixthClosureHi n j.2) := by
      rw [← sum_biUnion hdisj]
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro p _ _
      exact_mod_cast (show (0 : ℤ) ≤ sieveCount N _ N _ from Int.natCast_nonneg _)
    have hm := mul_le_mul_of_nonneg_left hmass hL0.le
    have heq : L * ((truncatedSixthClosureRcoef δ n j - ε / L) * truncatedSixthMassScale N) =
        (L * truncatedSixthClosureRcoef δ n j - ε) * truncatedSixthMassScale N := by field_simp
    change L * ((truncatedSixthClosureRcoef δ n j - ε / L) * truncatedSixthMassScale N) ≤ _ at hm
    rw [heq] at hm
    rw [max_eq_right hL0.le]
    exact hm.trans (hact.trans hsum)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9RemainderMajorantDiscrepancy

noncomputable section

open Finset

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

theorem fouvryG9RemainderMajorant_discrepancy
    (U V : Finset ℕ) (α β : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N)
    (J : ℝ) (hJ : 0 ≤ J)
    (hw : ∀ p ∈ U ×ˢ V, 0 ≤ α p.1*β p.2)
    (ha : ∀ p ∈ U ×ˢ V, ((N : ℤ)-(p.1 : ℤ)*p.2).natAbs ≤ 4*N)
    (hf : ∀ r ≤ 4*N, (∑ p ∈ U ×ˢ V,
      if ((N : ℤ)-(p.1 : ℤ)*p.2).natAbs = r then α p.1*β p.2 else 0) ≤ J)
    (d : ℕ) (hd : 0 < d) (hdN : d ≤ N) :
    |bilinearDiscrepancy U V α β N d| ≤ 10*J*(N : ℝ)/(d.totient : ℝ) := by
  classical
  let S := U ×ˢ V
  let a := fun p : ℕ × ℕ => ((N : ℤ)-(p.1 : ℤ)*p.2).natAbs
  let w := fun p : ℕ × ℕ => α p.1*β p.2
  have hcount : ∀ q : ℕ, 0 < q → q ≤ N →
      (∑ p ∈ S, if q ∣ a p then w p else 0) ≤ 5*J*(N : ℝ)/q := by
    intro q hq hqN
    have h := fouvryG9RemainderMajorant_divCount S a w (4*N) q hq J ha hf
    have hc := fouvryG9RemainderMajorant_multipleCount hq hqN
    calc
      _ ≤ J*(((4*N)/q : ℕ)+1 : ℕ) := h
      _ ≤ J*(5*(N : ℝ)/q) := mul_le_mul_of_nonneg_left hc hJ
      _ = _ := by ring
  have hmass : (∑ p ∈ S, w p) ≤ 5*J*(N : ℝ) := by
    simpa only [one_dvd, ite_true, Nat.cast_one, div_one] using hcount 1 (by omega) hN
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hφd : (d.totient : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
  have hA0 : 0 ≤ g9IntegerFibreDivisibility U V α β N d := by
    apply sum_nonneg
    intro p hp
    split_ifs
    · exact hw p hp
    · exact le_rfl
  have hA : g9IntegerFibreDivisibility U V α β N d ≤ 5*J*(N : ℝ)/(d.totient : ℝ) := by
    exact (hcount d hd hdN).trans
      (div_le_div_of_nonneg_left (by positivity) hφ hφd)
  have hB0 : 0 ≤ g9IntegerFibreCenter U V α β d := by
    apply div_nonneg _ hφ.le
    apply sum_nonneg
    intro m hm
    apply sum_nonneg
    intro n hn
    split_ifs
    · exact hw (m,n) (mem_product.mpr ⟨hm,hn⟩)
    · exact le_rfl
  have hB : g9IntegerFibreCenter U V α β d ≤ 5*J*(N : ℝ)/(d.totient : ℝ) := by
    apply div_le_div_of_nonneg_right _ hφ.le
    calc
      _ ≤ ∑ m ∈ U, ∑ n ∈ V, α m*β n := by
        apply sum_le_sum
        intro m hm
        apply sum_le_sum
        intro n hn
        split_ifs
        · exact le_rfl
        · exact hw (m,n) (mem_product.mpr ⟨hm,hn⟩)
      _ = ∑ p ∈ S, w p := (sum_product U V w).symm
      _ ≤ _ := hmass
  rw [← g9IntegerFibre_centered_eq]
  have htwice : 10*J*(N : ℝ)/(d.totient : ℝ) =
      5*J*(N : ℝ)/(d.totient : ℝ) + 5*J*(N : ℝ)/(d.totient : ℝ) := by ring
  rw [htwice]
  apply abs_le.mpr
  constructor <;> linarith only [hA0, hA, hB0, hB]

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

end

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9MotherSieve

noncomputable section

open Finset Filter

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open MathlibNt.SieveTheory.LiLiuPrereqWF

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

def fouvryG9SievePrimes (N : ℕ) (z : ℝ) : Finset ℕ :=
  (range ⌈z⌉₊).filter (fun p => p.Prime ∧ p.Coprime N)

theorem fouvryG9SievePrimes_mem (N p : ℕ) (z : ℝ) :
    p ∈ fouvryG9SievePrimes N z ↔ p.Prime ∧ p.Coprime N ∧ (p : ℝ) < z := by
  simp only [fouvryG9SievePrimes,mem_filter,mem_range,Nat.lt_ceil]
  tauto

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

end

end
