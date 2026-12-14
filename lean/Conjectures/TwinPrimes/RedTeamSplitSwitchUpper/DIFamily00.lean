import Mathlib
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack02
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack33
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack62
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack63
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIAux00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIAux01
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBilin00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIProbe00

/-
Adapted for version 4.36 from github.com/Galuisss/erdos-287-lean,
revision 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef.
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
Selected declarations, adjusted proofs and imports.
-/

-- Adapted from Erdos287.DIAverage.CoprimeCarrier
section
namespace Erdos287.DIAverage

noncomputable section

open DIBilinear

set_option maxHeartbeats 2600000 in
def coprimeDyadicPairs (U V : ℝ) : Finset (dyadicPairWindow U V) :=
  Finset.univ.filter (fun q => q.val.1.Coprime q.val.2)

set_option maxHeartbeats 2600000 in
lemma mem_coprimeDyadicPairs {U V : ℝ} (q : dyadicPairWindow U V) :
    q ∈ coprimeDyadicPairs U V ↔ q.val.1.Coprime q.val.2 := by
  simp only [coprimeDyadicPairs, Finset.mem_filter, Finset.mem_univ, true_and]

set_option maxHeartbeats 2600000 in
lemma coprimePair_coprime {U V : ℝ} (q : coprimeDyadicPairs U V) :
    q.val.val.1.Coprime q.val.val.2 :=
  (mem_coprimeDyadicPairs q.val).mp q.property

set_option maxHeartbeats 2600000 in
def coprimeNormalizer {U V : ℝ} (q : coprimeDyadicPairs U V) :
    CuspNormalizer.Data q.val.val.1 q.val.val.2 :=
  CuspNormalizer.cuspData _ _ (coprimePair_coprime q)

set_option maxHeartbeats 2600000 in
lemma coprimePair_left_pos {U V : ℝ} (q : coprimeDyadicPairs U V) : 0 < q.val.val.1 := by
  have hp := Finset.mem_product.mp q.val.property
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.1).1).1

set_option maxHeartbeats 2600000 in
lemma coprimePair_right_pos {U V : ℝ} (q : coprimeDyadicPairs U V) : 0 < q.val.val.2 := by
  have hp := Finset.mem_product.mp q.val.property
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.2).1).1

end

end Erdos287.DIAverage
end

-- Adapted from Erdos287.DIAverage.Subfamily.FiniteCauchy
section
namespace Erdos287.DIAverage

open DIBilinear

set_option maxHeartbeats 2600000 in
theorem norm_dyadic_subfamily_sum_le {U V D P Q K : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q) (hK : 0 ≤ K)
    (S : Finset (dyadicPairWindow U V)) (a b : S → ℝ) (F : S → ℂ)
    (ha : ∀ p, 0 ≤ a p) (hb : ∀ p, 0 ≤ b p) (hPa : ∀ p, a p ≤ 2 * P)
    (hF : ∀ p, ‖F p‖ ≤ K * Real.sqrt ((1 + P / (U * V)) * a p) *
      Real.sqrt ((1 + Q / (U * V)) * b p)) :
    ‖∑ p : S, ((D * Real.sqrt (p.val.val.1 : ℝ) : ℝ) : ℂ) * F p‖ ≤
      4 * K * D * U * Real.sqrt (V * P) * Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) *
        Real.sqrt (∑ p : S, b p) := by
  let E : ℝ := 1 + P / (U * V)
  let H : ℝ := 1 + Q / (U * V)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let d : S → ℝ := fun p => D * Real.sqrt (p.val.val.1 : ℝ)
  let A : S → ℝ := fun p => E * a p
  let B : S → ℝ := fun p => H * b p
  have hs := norm_weighted_sum_le d A B F hK (fun p => by dsimp [d]; positivity)
    (fun p => mul_nonneg hE (ha p)) (fun p => mul_nonneg hH (hb p)) hF
  have hterm (p : S) : d p ^ 2 * A p ≤ 4 * D ^ 2 * U * P * E := by
    change (D * Real.sqrt (p.val.val.1 : ℝ)) ^ 2 * (E * a p) ≤ _
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hu := (dyadicPairWindow_bounds hU.le hV.le p.val).1.2
    calc
      _ ≤ D ^ 2 * (2 * U) * (E * (2 * P)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hu (sq_nonneg D))
          (mul_le_mul_of_nonneg_left (hPa p) hE) (mul_nonneg hE (ha p)) (by positivity)
      _ = _ := by ring
  have hcard : (S.card : ℝ) ≤ 4 * U * V := by
    have hh := Nat.cast_le (α := ℝ).mpr (Finset.card_le_card (Finset.subset_univ S))
    simp only [Finset.card_univ, Fintype.card_coe] at hh
    exact hh.trans (dyadicPairWindow_card hU.le hV.le)
  have hsum : (∑ p, d p ^ 2 * A p) ≤ 16 * D ^ 2 * U ^ 2 * V * P * E := by
    calc
      _ ≤ ∑ _p : S, 4 * D ^ 2 * U * P * E := Finset.sum_le_sum (fun p _ => hterm p)
      _ = (S.card : ℝ) * (4 * D ^ 2 * U * P * E) := by simp
      _ ≤ (4 * U * V) * (4 * D ^ 2 * U * P * E) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  have hsumB : (∑ p, B p) = H * ∑ p, b p := (Finset.mul_sum ..).symm
  have hnorm : ‖∑ p, (d p : ℂ) * F p‖ ≤
      K * Real.sqrt (16 * D ^ 2 * U ^ 2 * V * P * E) * Real.sqrt (H * ∑ p, b p) := by
    apply hs.trans
    rw [hsumB]
    gcongr
  have hS : 0 ≤ ∑ p, b p := Finset.sum_nonneg (fun p _ => hb p)
  have heq : Real.sqrt (16 * D ^ 2 * U ^ 2 * V * P * E) * Real.sqrt (H * ∑ p, b p) =
      4 * D * U * Real.sqrt (V * P) * Real.sqrt (E * H) * Real.sqrt (∑ p, b p) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 16 * D ^ 2 * U ^ 2 * V * P * E),
      Real.sq_sqrt (mul_nonneg hH hS), Real.sq_sqrt (mul_pos hV hP).le,
      Real.sq_sqrt (mul_nonneg hE hH), Real.sq_sqrt hS]
    ring
  rw [mul_assoc K, heq] at hnorm
  convert hnorm using 1 <;> dsimp only [d, E, H] <;> ring

end Erdos287.DIAverage
end

-- Adapted from Erdos287.DIAverage.ClosedProductEnergy.Multiplicity
section
namespace Erdos287.DIAverage

open DIBilinear SpectralProbe

noncomputable section

set_option maxHeartbeats 2600000 in
lemma closedPair_fst_pos {U V : ℝ} (q : dyadicPairWindow U V) : 0 < q.val.1 := by
  have hp := Finset.mem_product.mp q.property
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.1).1).1

set_option maxHeartbeats 2600000 in
lemma closedPair_snd_pos {U V : ℝ} (q : dyadicPairWindow U V) : 0 < q.val.2 := by
  have hp := Finset.mem_product.mp q.property
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.2).1).1

set_option maxHeartbeats 2600000 in
def closedPairLevel {U V : ℝ} (q : dyadicPairWindow U V) : ℕ+ :=
  ⟨q.val.1 * q.val.2, Nat.mul_pos (closedPair_fst_pos q) (closedPair_snd_pos q)⟩

set_option maxHeartbeats 2600000 in
lemma closedPairLevel_coe {U V : ℝ} (q : dyadicPairWindow U V) :
    ((closedPairLevel q : ℕ+) : ℝ) = (q.val.1 : ℝ) * (q.val.2 : ℝ) := by
  change ((q.val.1 * q.val.2 : ℕ) : ℝ) = _
  exact Nat.cast_mul _ _

set_option maxHeartbeats 2600000 in
lemma closedPairLevel_bounds {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (q : dyadicPairWindow U V) :
    U * V ≤ (closedPairLevel q : ℝ) ∧ (closedPairLevel q : ℝ) ≤ 4 * (U * V) := by
  have hb := dyadicPairWindow_bounds hU hV q
  rw [closedPairLevel_coe]
  refine ⟨mul_le_mul hb.1.1 hb.2.1 hV (hU.trans hb.1.1), ?_⟩
  have hh := mul_le_mul hb.1.2 hb.2.2 (Nat.cast_nonneg _) (by positivity : (0 : ℝ) ≤ 2 * U)
  nlinarith

set_option maxHeartbeats 2600000 in
lemma closedPairLevel_fiber_card_le {U V : ℝ} (l : ℕ+) :
    ((Finset.univ : Finset (dyadicPairWindow U V)).filter (fun q => closedPairLevel q = l)).card ≤
      (l : ℕ).divisors.card := by
  classical
  apply Finset.card_le_card_of_injOn (fun q : dyadicPairWindow U V => q.val.1)
  · intro q hq
    have he := (Finset.mem_filter.mp hq).2
    apply Nat.mem_divisors.mpr
    refine ⟨⟨q.val.2, ?_⟩, l.pos.ne'⟩
    exact (congrArg (fun n : ℕ+ => (n : ℕ)) he).symm
  · intro q hq r hr he
    change q.val.1 = r.val.1 at he
    apply Subtype.ext
    apply Prod.ext he
    have hprod := congrArg (fun n : ℕ+ => (n : ℕ))
      ((Finset.mem_filter.mp hq).2.trans (Finset.mem_filter.mp hr).2.symm)
    change q.val.1 * q.val.2 = r.val.1 * r.val.2 at hprod
    rw [he] at hprod
    exact Nat.eq_of_mul_eq_mul_left (closedPair_fst_pos r) hprod

set_option maxHeartbeats 2600000 in
theorem closedPair_sum_levels_le {U V : ℝ} (J : Finset ℕ+) (f : ℕ+ → ℝ) {F : ℝ}
    (hmap : ∀ q : dyadicPairWindow U V, closedPairLevel q ∈ J)
    (hf : ∀ l ∈ J, 0 ≤ f l) (hdiv : ∀ l ∈ J, ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : dyadicPairWindow U V, f (closedPairLevel q)) ≤ F * ∑ l ∈ J, f l := by
  classical
  have hmap' : ∀ q ∈ (Finset.univ : Finset (dyadicPairWindow U V)), closedPairLevel q ∈ J := fun q _ => hmap q
  rw [← Finset.sum_fiberwise_of_maps_to' hmap' f]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l hl
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (closedPairLevel_fiber_card_le (U := U) (V := V) l)).trans (hdiv l hl)) (hf l hl)

end

end Erdos287.DIAverage
end

-- Adapted from Erdos287.DIAverage.ClosedProductEnergy.Windows
section
namespace Erdos287.DIAverage

noncomputable section

open DIBilinear SpectralProbe SpectralProbe.TwoExchange

set_option maxHeartbeats 2600000 in
def closedLevelEndpoint (L : ℝ) : Finset ℕ+ :=
  (positiveLevelRange ⌊L⌋₊).filter (fun l => (l : ℝ) = L)

set_option maxHeartbeats 2600000 in
lemma mem_closedLevelEndpoint (L : ℝ) (l : ℕ+) :
    l ∈ closedLevelEndpoint L ↔ (l : ℝ) = L := by
  simp only [closedLevelEndpoint, Finset.mem_filter, mem_positiveLevelRange_floor]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

set_option maxHeartbeats 2600000 in
def closedProductLevelWindow (L : ℝ) : Finset ℕ+ :=
  (positiveSpectralWindow L ∪ positiveSpectralWindow (2 * L)) ∪ closedLevelEndpoint L

set_option maxHeartbeats 2600000 in
lemma closedProductLevelWindow_bounds {L : ℝ} (hL : 0 ≤ L) (l : ℕ+)
    (hl : l ∈ closedProductLevelWindow L) : L ≤ (l : ℝ) ∧ (l : ℝ) ≤ 4 * L := by
  rcases Finset.mem_union.mp hl with hwin | hend
  · rcases Finset.mem_union.mp hwin with hlo | hhi
    · have hh := (mem_positiveSpectralWindow_real L l).mp hlo
      exact ⟨hh.1.le, hh.2.trans (by linarith)⟩
    · have hh := (mem_positiveSpectralWindow_real (2 * L) l).mp hhi
      exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  · have he := (mem_closedLevelEndpoint L l).mp hend
    rw [he]
    exact ⟨le_rfl, by linarith⟩

set_option maxHeartbeats 2600000 in
lemma closedPairLevel_mem_window {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (q : dyadicPairWindow U V) : closedPairLevel q ∈ closedProductLevelWindow (U * V) := by
  have hb := closedPairLevel_bounds hU hV q
  by_cases he : (closedPairLevel q : ℝ) = U * V
  · exact Finset.mem_union_right _ ((mem_closedLevelEndpoint _ _).mpr he)
  · have hlo : U * V < (closedPairLevel q : ℝ) := lt_of_le_of_ne hb.1 (Ne.symm he)
    apply Finset.mem_union_left
    by_cases hmid : (closedPairLevel q : ℝ) ≤ 2 * (U * V)
    · exact Finset.mem_union_left _ ((mem_positiveSpectralWindow_real _ _).mpr ⟨hlo, hmid⟩)
    · exact Finset.mem_union_right _ ((mem_positiveSpectralWindow_real _ _).mpr
        ⟨lt_of_not_ge hmid, by linarith [hb.2]⟩)

end

end Erdos287.DIAverage
end

-- Adapted from Erdos287.DIAverage.SameSignGeometry.Support
section
namespace Erdos287.DIAverage

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralProbe DIBilinear

open scoped ComplexConjugate

set_option maxHeartbeats 1600000 in
lemma natCoefficient_conj (a : ℕ → ℂ) : natCoefficient (fun n => conj (a n)) =
    fun n => conj (natCoefficient a n) := rfl

end

end Erdos287.DIAverage
end

-- Adapted from Erdos287.DIAverage.SameSignGeometry.Holomorphic
section
namespace Erdos287.DIAverage

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DIBilinear

open scoped ComplexConjugate

set_option maxHeartbeats 1800000 in
def sameSignHolomorphicTerm {U V Y : ℝ} (hU : 1 < U) (hV : 0 < V)
    (S : Finset (dyadicPairWindow U V))
    (w : ∀ q : S, CuspNormalizer.Data q.val.val.1 q.val.val.2)
    (I J : Finset ℕ) (a : ℕ → ℂ) (b : S → ℕ → ℂ)
    (g : S → LogTest Y) (q : S) : ℂ := by
  letI : NeZero (q.val.val.1 * q.val.val.2) := ⟨(dyadicPairLevel_pos hU hV q.val).ne'⟩
  exact mixedHolomorphicPairing (w q)
    (by have hh := dyadicPairWindow_left_gt_one hU hV.le q.val; omega) (g q) I J
    (fun n => conj (a n)) (b q)

set_option maxHeartbeats 1800000 in
def sameSignHolomorphicFamily {U V Y : ℝ} (hU : 1 < U) (hV : 0 < V)
    (S : Finset (dyadicPairWindow U V))
    (w : ∀ q : S, CuspNormalizer.Data q.val.val.1 q.val.val.2)
    (D : ℝ) (I J : Finset ℕ) (a : ℕ → ℂ) (b : S → ℕ → ℂ) (g : S → LogTest Y) : ℂ :=
  ∑ q : S, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
    sameSignHolomorphicTerm hU hV S w I J a b g q

set_option maxHeartbeats 1800000 in
theorem sameSignHolomorphicFamily_bound {U V P Q D Y d : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (S : Finset (dyadicPairWindow U V))
    (w : ∀ q : S, CuspNormalizer.Data q.val.val.1 q.val.val.2)
    (I J : Finset ℕ) (a : ℕ → ℂ) (b : S → ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    (g : S → LogTest Y) (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hmP : ∀ m ∈ I, (m : ℝ) ≤ 2 * P) (hnQ : ∀ n ∈ J, (n : ℝ) ≤ 2 * Q)
    (hA : (∑ n ∈ I, ‖a n‖ ^ 2) ≤ 2 * P) :
    ‖sameSignHolomorphicFamily hU hV S w D I J a b g‖ ≤
      1600 * d * D * U * Real.sqrt (V * P) * Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) *
        Real.sqrt (∑ q : S, ∑ n ∈ J, ‖b q n‖ ^ 2) := by
  have hU0 := zero_lt_one.trans hU
  have hpoint (q : S) :
      ‖sameSignHolomorphicTerm hU hV S w I J a b g q‖ ≤
        (400 * d) * Real.sqrt ((1 + P / (U * V)) * ∑ n ∈ I, ‖a n‖ ^ 2) *
          Real.sqrt ((1 + Q / (U * V)) * ∑ n ∈ J, ‖b q n‖ ^ 2) := by
    letI : NeZero (q.val.val.1 * q.val.val.2) := ⟨(dyadicPairLevel_pos hU hV q.val).ne'⟩
    have hleft : 0 < q.val.val.1 := by have hh := dyadicPairWindow_left_gt_one hU hV.le q.val; omega
    have hh := mixedHolomorphicPairing_bound (w q) hleft (g q) I J (fun n => conj (a n)) (b q)
      hP hQ hm hn hmP hnQ
    simp only [Complex.norm_conj] at hh
    change ‖mixedHolomorphicPairing (w q) hleft (g q) I J (fun n => conj (a n)) (b q)‖ ≤ _
    apply hh.trans
    have hb := dyadicPairWindow_bounds hU0.le hV.le q.val
    have hlevel : U * V ≤ (q.val.val.1 * q.val.val.2 : ℕ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul hb.1.1 hb.2.1 hV.le (hU0.trans_le hb.1.1).le
    have hp := div_le_div_of_nonneg_left hP.le (mul_pos hU0 hV) hlevel
    have hq := div_le_div_of_nonneg_left hQ.le (mul_pos hU0 hV) hlevel
    have hder := hg q
    gcongr
  have hh := norm_dyadic_subfamily_sum_le hU0 hV hD hP hQ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 400) hd) S
    (fun _q : S => ∑ n ∈ I, ‖a n‖ ^ 2)
    (fun q : S => ∑ n ∈ J, ‖b q n‖ ^ 2)
    (sameSignHolomorphicTerm hU hV S w I J a b g)
    (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (fun _ => hA) hpoint
  unfold sameSignHolomorphicFamily
  convert hh using 1 <;> ring

end

end Erdos287.DIAverage
end

-- Adapted from Erdos287.DIAverage.SameSignGeometry.Trace
section
namespace Erdos287.DIAverage

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform DIBilinear

open SpectralProbe.ExchangeBudget

open scoped Topology ComplexConjugate

set_option maxHeartbeats 1800000 in
def sameSignSubfamilyPhysicalTerm {U V Y : ℝ} (hU : 1 < U) (hV : 0 < V)
    (S : Finset (dyadicPairWindow U V)) (I J : Finset ℕ) (a : ℕ → ℂ) (b : S → ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n) (g : S → LogTest Y) (hY : 0 < Y) (p : S) : ℂ :=
  sameSignMixedGeometry (u := p.val.val.1) (v := p.val.val.2)
    (by have hh := dyadicPairWindow_left_gt_one hU hV.le p.val; omega)
    (dyadicPairWindow_right_pos (zero_lt_one.trans hU).le hV p.val)
    I J (fun n => conj (a n)) (b p) hm hn (g p) hY

set_option maxHeartbeats 1800000 in
def sameSignSubfamilyGeometry {U V Y : ℝ} (hU : 1 < U) (hV : 0 < V)
    (S : Finset (dyadicPairWindow U V)) (D : ℝ) (I J : Finset ℕ) (a : ℕ → ℂ) (b : S → ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n) (g : S → LogTest Y) (hY : 0 < Y) : ℂ :=
  ∑ p : S, ((D * Real.sqrt (p.val.val.1 : ℝ) : ℝ) : ℂ) *
    sameSignSubfamilyPhysicalTerm hU hV S I J a b hm hn g hY p

end

end Erdos287.DIAverage
end

-- Adapted from Erdos287.DIAverage.SubfamilyOpposite
section
namespace Erdos287.DIAverage

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform DIBilinear DoubleHeight

open scoped ComplexConjugate Topology

set_option maxHeartbeats 1800000 in
def subfamilyOppositeGeometry {U V Y : ℝ} (hU : 1 < U) (hV : 0 < V)
    (S : Finset (dyadicPairWindow U V)) (I J : Finset ℤ) (a : ℤ → ℂ) (b : S → ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    (g : S → LogTest Y) (hY : 0 < Y) (q : S) : ℂ :=
  mixedOppositeBilinearGeometry (u := q.val.val.1) (v := q.val.val.2)
    (by have hh := dyadicPairWindow_left_gt_one hU hV.le q.val; omega)
    (dyadicPairWindow_right_pos (zero_lt_one.trans hU).le hV q.val)
    I J (fun n => conj (a n)) (b q) hm hn (g q) hY

end

end Erdos287.DIAverage
end

-- Adapted from Erdos287.DIAverage.SubfamilyOppositeExplicit
section
namespace Erdos287.DIAverage

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DIBilinear DoubleHeight

open SpectralProbe.ExchangeBudget

open scoped ComplexConjugate

set_option maxHeartbeats 1800000 in
def subfamilyOppositeRawGeometry {U V Y : ℝ} (hU : 1 < U) (hV : 0 < V)
    (S : Finset (dyadicPairWindow U V))
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : S → ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    (g : S → LogTest Y) (hY : 0 < Y) (q : S) : ℂ :=
  mixedOppositeRawGeometry (u := q.val.val.1) (v := q.val.val.2)
    (by have hh := dyadicPairWindow_left_gt_one hU hV.le q.val; omega)
    (dyadicPairWindow_right_pos (zero_lt_one.trans hU).le hV q.val)
    I J (fun n => conj (a n)) (b q) hm hn (g q) hY

end

end Erdos287.DIAverage
end
