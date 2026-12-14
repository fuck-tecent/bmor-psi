import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalLatticeAndIncidenceGeometry
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalLatticeAndIncidenceDivisor2D

open scoped BigOperators
open Real Finset

namespace Maynard2019PrimesMissingDecimalDigit

section Lemma15_2

/-- Structure packaging a scale-`V1` witness for `(a1, a2, a2')` so `Classical.choice` is invoked once. -/
structure ScaleWitness (X V V1 a1 a2 a2' : ℕ) where
  d : ℕ
  vt1 : ℤ
  vt1' : ℤ
  v2 : ℤ
  v3 : ℤ
  v4 : ℤ
  v2' : ℤ
  v3' : ℤ
  v4' : ℤ
  hd1 : 1 ≤ d
  hvt1_ne : vt1 ≠ 0
  hvt1'_ne : vt1' ≠ 0
  hv2_ne : v2 ≠ 0
  hv3_ne : v3 ≠ 0
  hv4_ne : v4 ≠ 0
  hv2'_ne : v2' ≠ 0
  hv3'_ne : v3' ≠ 0
  hv4'_ne : v4' ≠ 0
  hcop : Nat.Coprime vt1.natAbs vt1'.natAbs
  hvt1_lo : (V1 : ℤ) ≤ |vt1|
  hvt1_hi : |vt1| < 2 * (V1 : ℤ)
  hvt1'_le : |vt1'| ≤ |vt1|
  hd_vt1 : |(d : ℤ) * vt1| ≤ (V : ℤ)
  hd_vt1' : |(d : ℤ) * vt1'| ≤ (V : ℤ)
  hv2_le : |v2| ≤ (V : ℤ)
  hv3_le : |v3| ≤ (V : ℤ)
  hv4_le : |v4| ≤ (V : ℤ)
  hv2'_le : |v2'| ≤ (V : ℤ)
  hv3'_le : |v3'| ≤ (V : ℤ)
  hv4'_le : |v4'| ≤ (V : ℤ)
  heq1 : (d : ℤ) * vt1 * (a1 : ℤ) + v2 * (a2 : ℤ) + v3 * (X : ℤ) + v4 = 0
  heq2 : (d : ℤ) * vt1' * (a1 : ℤ) + v2' * (a2' : ℤ) + v3' * (X : ℤ) + v4' = 0

/-- Predicate asserting that `(a1, a2, a2')` has a pair of nondegenerate plane witnesses with
reduced `v1`-scale `V1 <= |vt1| < 2 * V1` and `|vt1'| <= |vt1|`. -/
def HasScaleWitness (X V V1 a1 a2 a2' : ℕ) : Prop :=
  ∃ (d : ℕ) (vt1 vt1' v2 v3 v4 v2' v3' v4' : ℤ),
    1 ≤ d ∧
    vt1 ≠ 0 ∧ vt1' ≠ 0 ∧ v2 ≠ 0 ∧ v3 ≠ 0 ∧ v4 ≠ 0 ∧ v2' ≠ 0 ∧ v3' ≠ 0 ∧ v4' ≠ 0 ∧
    Nat.Coprime vt1.natAbs vt1'.natAbs ∧
    (V1 : ℤ) ≤ |vt1| ∧ |vt1| < 2 * (V1 : ℤ) ∧ |vt1'| ≤ |vt1| ∧
    |(d : ℤ) * vt1| ≤ (V : ℤ) ∧ |(d : ℤ) * vt1'| ≤ (V : ℤ) ∧
    |v2| ≤ (V : ℤ) ∧ |v3| ≤ (V : ℤ) ∧ |v4| ≤ (V : ℤ) ∧
    |v2'| ≤ (V : ℤ) ∧ |v3'| ≤ (V : ℤ) ∧ |v4'| ≤ (V : ℤ) ∧
    (d : ℤ) * vt1 * (a1 : ℤ) + v2 * (a2 : ℤ) + v3 * (X : ℤ) + v4 = 0 ∧
    (d : ℤ) * vt1' * (a1 : ℤ) + v2' * (a2' : ℤ) + v3' * (X : ℤ) + v4' = 0

/-- Choose a canonical `ScaleWitness` from `HasScaleWitness`. -/
noncomputable def pickWitness {X V V1 a1 a2 a2' : ℕ}
    (h : HasScaleWitness X V V1 a1 a2 a2') : ScaleWitness X V V1 a1 a2 a2' :=
  Classical.choice (by
    rcases h with ⟨d, vt1, vt1', v2, v3, v4, v2', v3', v4',
      hd1, hvt1_ne, hvt1'_ne, hv2_ne, hv3_ne, hv4_ne, hv2'_ne, hv3'_ne, hv4'_ne,
      hcop, hvt1_lo, hvt1_hi, hvt1'_le, hd_vt1, hd_vt1',
      hv2_le, hv3_le, hv4_le, hv2'_le, hv3'_le, hv4'_le, heq1, heq2⟩
    exact ⟨⟨d, vt1, vt1', v2, v3, v4, v2', v3', v4',
      hd1, hvt1_ne, hvt1'_ne, hv2_ne, hv3_ne, hv4_ne, hv2'_ne, hv3'_ne, hv4'_ne,
      hcop, hvt1_lo, hvt1_hi, hvt1'_le, hd_vt1, hd_vt1',
      hv2_le, hv3_le, hv4_le, hv2'_le, hv3'_le, hv4'_le, heq1, heq2⟩⟩)

/-- Set `S3(A, M, V1)` of triples `(a1, a2, a2')` in `(C \ {0}) x C(A, M) x C(A, M)`
admitting a scale-`V1` witness. -/
noncomputable def witnessS3 (X V A M V1 : ℕ) (C : Finset ℕ) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact ((C.erase 0) ×ˢ (dyadicSlice X A M C ×ˢ dyadicSlice X A M C)).filter
    (fun t => HasScaleWitness X V V1 t.1 t.2.1 t.2.2)

/-- Extract the canonical 6-tuple `(a2, a2', b1, b2, b3, b4)` from a triple in `witnessS3`. -/
noncomputable def witnessBMap (X V V1 : ℕ) (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℤ × ℤ × ℤ × ℤ := by
  classical
  exact if h : HasScaleWitness X V V1 t.1 t.2.1 t.2.2 then
    let w := pickWitness h
    (t.2.1, t.2.2, w.vt1' * w.v2, -(w.vt1 * w.v2'), w.vt1' * w.v3 - w.vt1 * w.v3', w.vt1' * w.v4 - w.vt1 * w.v4')
  else (0, 0, 0, 0, 0, 0)

/-- Properties of `(a2, a2', b1, b2, b3, b4) = witnessBMap X V V1 t` for `t in witnessS3`. -/
lemma witnessBMap_props {X V A M V1 : ℕ} {C : Finset ℕ} {t : ℕ × ℕ × ℕ}
    (ht : t ∈ witnessS3 X V A M V1 C) :
    let u := witnessBMap X V V1 t
    u.1 = t.2.1 ∧ u.2.1 = t.2.2 ∧
    u.2.2.1 ≠ 0 ∧ u.2.2.2.1 ≠ 0 ∧
    |u.2.2.1| ≤ 4 * (V1 : ℤ) * (V : ℤ) ∧
    |u.2.2.2.1| ≤ 4 * (V1 : ℤ) * (V : ℤ) ∧
    |u.2.2.2.2.1| ≤ 4 * (V1 : ℤ) * (V : ℤ) ∧
    |u.2.2.2.2.2| ≤ 4 * (V1 : ℤ) * (V : ℤ) ∧
    u.2.2.1 * (u.1 : ℤ) + u.2.2.2.1 * (u.2.1 : ℤ) + u.2.2.2.2.1 * (X : ℤ) + u.2.2.2.2.2 = 0 := by
  classical
  have htf := Finset.mem_filter.mp ht
  have hw : HasScaleWitness X V V1 t.1 t.2.1 t.2.2 := htf.2
  simp only [witnessBMap, hw, dite_true]
  set w := pickWitness hw
  refine ⟨trivial, trivial, mul_ne_zero w.hvt1'_ne w.hv2_ne, neg_ne_zero.mpr (mul_ne_zero w.hvt1_ne w.hv2'_ne),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_mul]; nlinarith [abs_nonneg w.vt1', abs_nonneg w.v2, w.hvt1_hi, w.hvt1'_le, w.hv2_le]
  · rw [abs_neg, abs_mul]; nlinarith [abs_nonneg w.vt1, abs_nonneg w.v2', w.hvt1_hi, w.hv2'_le]
  · calc
      |w.vt1' * w.v3 - w.vt1 * w.v3'| ≤ |w.vt1' * w.v3| + |w.vt1 * w.v3'| := abs_sub _ _
      _ = |w.vt1'| * |w.v3| + |w.vt1| * |w.v3'| := by rw [abs_mul, abs_mul]
      _ ≤ 4 * (V1 : ℤ) * (V : ℤ) := by
          nlinarith [abs_nonneg w.vt1, abs_nonneg w.vt1', abs_nonneg w.v3, abs_nonneg w.v3',
            w.hvt1_hi, w.hvt1'_le, w.hv3_le, w.hv3'_le]
  · calc
      |w.vt1' * w.v4 - w.vt1 * w.v4'| ≤ |w.vt1' * w.v4| + |w.vt1 * w.v4'| := abs_sub _ _
      _ = |w.vt1'| * |w.v4| + |w.vt1| * |w.v4'| := by rw [abs_mul, abs_mul]
      _ ≤ 4 * (V1 : ℤ) * (V : ℤ) := by
          nlinarith [abs_nonneg w.vt1, abs_nonneg w.vt1', abs_nonneg w.v4, abs_nonneg w.v4',
            w.hvt1_hi, w.hvt1'_le, w.hv4_le, w.hv4'_le]
  · have hlin := congrArg (w.vt1' * ·) w.heq1
    have hlin2 := congrArg (w.vt1 * ·) w.heq2
    linarith

set_option maxHeartbeats 400000 in
/-- Shared fiber bound over `(a2, a2', b1, b2, b3, b4)`:
at most `4 * D_div^3 * (2 * V / V1 + 1)^2` triples in `witnessS3` map to the same 6-tuple. -/
lemma card_witnessS3_fiber_over_B {X V A M V1 D_div : ℕ} {C : Finset ℕ}
    (hV1 : 1 ≤ V1) (hV1V : V1 ≤ V) (hVX : V ≤ X) (hC : ∀ a ∈ C, a < X)
    (hdiv : ∀ n : ℕ, 1 ≤ n → n ≤ 16 * V ^ 2 * X → n.divisors.card ≤ D_div)
    (u : ℕ × ℕ × ℤ × ℤ × ℤ × ℤ)
    (hu : u ∈ (witnessS3 X V A M V1 C).image (witnessBMap X V V1)) :
    (((witnessS3 X V A M V1 C).filter (fun t => witnessBMap X V V1 t = u)).card : ℝ) ≤
      4 * (D_div : ℝ) ^ 3 * (2 * (V : ℝ) / (V1 : ℝ) + 1) ^ 2 := by
  classical
  let F := (witnessS3 X V A M V1 C).filter (fun t => witnessBMap X V V1 t = u)
  rcases Finset.mem_image.mp hu with ⟨t0, ht0, rfl⟩
  have hprops0 := witnessBMap_props ht0
  set b1 := (witnessBMap X V V1 t0).2.2.1
  set b2 := (witnessBMap X V V1 t0).2.2.2.1
  set b3 := (witnessBMap X V V1 t0).2.2.2.2.1
  set b4 := (witnessBMap X V V1 t0).2.2.2.2.2
  -- Map each t in F to ((vt1', v2), (vt1, v2'), v3, v4).
  let g1 : ℕ × ℕ × ℕ → (ℤ × ℤ) × (ℤ × ℤ) := fun t =>
    if h : HasScaleWitness X V V1 t.1 t.2.1 t.2.2 then
      let w := pickWitness h
      ((w.vt1', w.v2), (w.vt1, w.v2'))
    else ((0, 0), (0, 0))
  let g2 : ℕ × ℕ × ℕ → ((ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ) := fun t =>
    if h : HasScaleWitness X V V1 t.1 t.2.1 t.2.2 then
      let w := pickWitness h
      (g1 t, (w.v3, w.v4))
    else (((0, 0), (0, 0)), (0, 0))
  -- Step 1: Bound (F.image g1).card <= 4 * D_div^2.
  have hg1_card : ((F.image g1).card : ℝ) ≤ 4 * (D_div : ℝ) ^ 2 := by
    let P1 := (F.image g1).image Prod.fst
    let P2 := (F.image g1).image Prod.snd
    have hsub : F.image g1 ⊆ P1 ×ˢ P2 := fun p hp =>
      Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
    have hP1 : P1.card ≤ 2 * D_div := by
      have hfac := card_int_factorizations_le b1 hprops0.2.2.1 P1 (by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩
        have htf := Finset.mem_filter.mp ht
        have hw : HasScaleWitness X V V1 t.1 t.2.1 t.2.2 := (Finset.mem_filter.mp htf.1).2
        have hbeq := htf.2
        simp only [g1, hw, dite_true]
        have hb1_eq : (witnessBMap X V V1 t).2.2.1 = b1 := congrArg (fun x => x.2.2.1) hbeq
        simp only [witnessBMap, hw, dite_true] at hb1_eq
        exact hb1_eq)
      have hb1_le : b1.natAbs ≤ 16 * V ^ 2 * X := by
        have h1 : |b1| ≤ 4 * (V1 : ℤ) * (V : ℤ) := hprops0.2.2.2.2.1
        have h2 : (b1.natAbs : ℤ) ≤ 16 * (V : ℤ) ^ 2 * (X : ℤ) := by
          rw [← Int.abs_eq_natAbs]; nlinarith
        exact_mod_cast h2
      exact hfac.trans (by gcongr; exact hdiv b1.natAbs (Int.natAbs_pos.mpr hprops0.2.2.1) hb1_le)
    have hP2 : P2.card ≤ 2 * D_div := by
      have hfac := card_int_factorizations_le (-b2) (neg_ne_zero.mpr hprops0.2.2.2.1) P2 (by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩
        have htf := Finset.mem_filter.mp ht
        have hw : HasScaleWitness X V V1 t.1 t.2.1 t.2.2 := (Finset.mem_filter.mp htf.1).2
        have hbeq := htf.2
        simp only [g1, hw, dite_true]
        have hb2_eq : (witnessBMap X V V1 t).2.2.2.1 = b2 := congrArg (fun x => x.2.2.2.1) hbeq
        simp only [witnessBMap, hw, dite_true] at hb2_eq
        linarith)
      have hb2_le : (-b2).natAbs ≤ 16 * V ^ 2 * X := by
        rw [Int.natAbs_neg]
        have h1 : |b2| ≤ 4 * (V1 : ℤ) * (V : ℤ) := hprops0.2.2.2.2.2.1
        have h2 : (b2.natAbs : ℤ) ≤ 16 * (V : ℤ) ^ 2 * (X : ℤ) := by
          rw [← Int.abs_eq_natAbs]; nlinarith
        exact_mod_cast h2
      exact hfac.trans (by
        gcongr; exact hdiv (-b2).natAbs (Int.natAbs_pos.mpr (neg_ne_zero.mpr hprops0.2.2.2.1)) hb2_le)
    have hc : (F.image g1).card ≤ (2 * D_div) * (2 * D_div) :=
      (Finset.card_le_card hsub).trans ((Finset.card_product P1 P2).le.trans (Nat.mul_le_mul hP1 hP2))
    have hR : ((F.image g1).card : ℝ) ≤ (2 * (D_div : ℝ)) * (2 * (D_div : ℝ)) := by exact_mod_cast hc
    linarith
  -- Step 2: Over each y in F.image g1, bound the image of g2 by (2*V/V1 + 1)^2.
  have hg2_card : ((F.image g2).card : ℝ) ≤ 4 * (D_div : ℝ) ^ 2 * (2 * (V : ℝ) / (V1 : ℝ) + 1) ^ 2 := by
    have hfib : ∀ y ∈ (F.image g2).image Prod.fst,
        (((F.image g2).filter (fun z => z.1 = y)).card : ℝ) ≤ (2 * (V : ℝ) / (V1 : ℝ) + 1) ^ 2 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨z0, hz0, rfl⟩
      rcases Finset.mem_image.mp hz0 with ⟨t1, ht1, rfl⟩
      have ht1f := Finset.mem_filter.mp ht1
      have hw1 : HasScaleWitness X V V1 t1.1 t1.2.1 t1.2.2 := (Finset.mem_filter.mp ht1f.1).2
      set w1 := pickWitness hw1
      let Fz := (F.image g2).filter (fun z => z.1 = (g2 t1).1)
      let S3z := Fz.image (fun z => z.2.1)
      let S4z := Fz.image (fun z => z.2.2)
      have hinj : Set.InjOn Prod.snd (Fz : Set (((ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ))) := by
        intro z1 hz1 z2 hz2 heq
        rw [Finset.mem_coe] at hz1 hz2
        exact Prod.ext ((Finset.mem_filter.mp hz1).2.trans (Finset.mem_filter.mp hz2).2.symm) heq
      have hsub : Fz.image Prod.snd ⊆ S3z ×ˢ S4z := fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨z, hz, rfl⟩, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
      have hS3 : (S3z.card : ℝ) ≤ 2 * (V : ℝ) / (V1 : ℝ) + 1 := by
        apply card_congr_interval_le V V1 hV1 w1.vt1 w1.vt1' b3 w1.hvt1_lo w1.hcop.symm
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
        have hzf := Finset.mem_filter.mp hz
        rcases Finset.mem_image.mp hzf.1 with ⟨t, ht, rfl⟩
        have htf := Finset.mem_filter.mp ht
        have hw : HasScaleWitness X V V1 t.1 t.2.1 t.2.2 := (Finset.mem_filter.mp htf.1).2
        set w := pickWitness hw
        have hgeq := hzf.2
        simp only [g2, g1, hw, hw1, dite_true] at hgeq ⊢
        have hvt1'_eq : w.vt1' = w1.vt1' := congrArg (fun p => p.1.1) hgeq
        have hvt1_eq : w.vt1 = w1.vt1 := congrArg (fun p => p.2.1) hgeq
        have hb3_eq : (witnessBMap X V V1 t).2.2.2.2.1 = b3 := congrArg (fun x => x.2.2.2.2.1) htf.2
        simp only [witnessBMap, hw, dite_true] at hb3_eq
        refine ⟨w.hv3_le, w.v3', ?_⟩
        rw [← hvt1'_eq, ← hvt1_eq]; linarith
      have hS4 : (S4z.card : ℝ) ≤ 2 * (V : ℝ) / (V1 : ℝ) + 1 := by
        apply card_congr_interval_le V V1 hV1 w1.vt1 w1.vt1' b4 w1.hvt1_lo w1.hcop.symm
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
        have hzf := Finset.mem_filter.mp hz
        rcases Finset.mem_image.mp hzf.1 with ⟨t, ht, rfl⟩
        have htf := Finset.mem_filter.mp ht
        have hw : HasScaleWitness X V V1 t.1 t.2.1 t.2.2 := (Finset.mem_filter.mp htf.1).2
        set w := pickWitness hw
        have hgeq := hzf.2
        simp only [g2, g1, hw, hw1, dite_true] at hgeq ⊢
        have hvt1'_eq : w.vt1' = w1.vt1' := congrArg (fun p => p.1.1) hgeq
        have hvt1_eq : w.vt1 = w1.vt1 := congrArg (fun p => p.2.1) hgeq
        have hb4_eq : (witnessBMap X V V1 t).2.2.2.2.2 = b4 := congrArg (fun x => x.2.2.2.2.2) htf.2
        simp only [witnessBMap, hw, dite_true] at hb4_eq
        refine ⟨w.hv4_le, w.v4', ?_⟩
        rw [← hvt1'_eq, ← hvt1_eq]; linarith
      have hcardFz : (Fz.card : ℝ) ≤ (S3z.card : ℝ) * (S4z.card : ℝ) := by
        have hc : Fz.card ≤ S3z.card * S4z.card := by
          rw [← Finset.card_image_of_injOn hinj]
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_product])
        exact_mod_cast hc
      have hnn : 0 ≤ 2 * (V : ℝ) / (V1 : ℝ) + 1 := by positivity
      calc
        (Fz.card : ℝ) ≤ (S3z.card : ℝ) * (S4z.card : ℝ) := hcardFz
        _ ≤ (2 * (V : ℝ) / (V1 : ℝ) + 1) * (2 * (V : ℝ) / (V1 : ℝ) + 1) :=
            mul_le_mul hS3 hS4 (Nat.cast_nonneg _) hnn
        _ = (2 * (V : ℝ) / (V1 : ℝ) + 1) ^ 2 := by ring
    have himg_fst : ((F.image g2).image Prod.fst).card ≤ (F.image g1).card := by
      apply Finset.card_le_card
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
      rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
      have hw : HasScaleWitness X V V1 t.1 t.2.1 t.2.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
      simp only [g2, hw, dite_true]
      exact Finset.mem_image.mpr ⟨t, ht, rfl⟩
    have himg_fstR : (((F.image g2).image Prod.fst).card : ℝ) ≤ 4 * (D_div : ℝ) ^ 2 :=
      (by exact_mod_cast himg_fst : (((F.image g2).image Prod.fst).card : ℝ) ≤ ((F.image g1).card : ℝ)).trans hg1_card
    exact (card_le_mul_of_fiber_bound (F.image g2) Prod.fst hfib).trans (by gcongr)
  -- Step 3: Over each z in F.image g2, a1 divides -(v2 * a2 + v3 * X + v4) != 0, so <= D_div choices!
  have hfib_a1 : ∀ z ∈ F.image g2, ((F.filter (fun t => g2 t = z)).card : ℝ) ≤ (D_div : ℝ) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨t1, ht1, rfl⟩
    let Fa := F.filter (fun t => g2 t = g2 t1)
    have ht1f := Finset.mem_filter.mp ht1
    have ht1S := Finset.mem_filter.mp ht1f.1
    have hw1 : HasScaleWitness X V V1 t1.1 t1.2.1 t1.2.2 := ht1S.2
    set w1 := pickWitness hw1
    let target : ℤ := -(w1.v2 * (t1.2.1 : ℤ) + w1.v3 * (X : ℤ) + w1.v4)
    have htarget_ne : target ≠ 0 := by
      have ha1_ne : (t1.1 : ℤ) ≠ 0 := by
        have := (Finset.mem_erase.mp (Finset.mem_product.mp ht1S.1).1).1; omega
      have hmul : (w1.d : ℤ) * w1.vt1 * (t1.1 : ℤ) = target := by
        dsimp only [target]; linarith [w1.heq1]
      rw [← hmul]
      exact mul_ne_zero (mul_ne_zero (by have := w1.hd1; omega) w1.hvt1_ne) ha1_ne
    have htarget_le : target.natAbs ≤ 16 * V ^ 2 * X := by
      have ha2_lt : t1.2.1 < X := hC t1.2.1 (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp ht1S.1).2).1).1
      have h1 : |target| ≤ 3 * (V : ℤ) * (X : ℤ) := by
        dsimp only [target]
        have htri : |-(w1.v2 * (t1.2.1 : ℤ) + w1.v3 * (X : ℤ) + w1.v4)| ≤
            |w1.v2 * (t1.2.1 : ℤ)| + |w1.v3 * (X : ℤ)| + |w1.v4| := by
          rw [abs_neg]
          exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
        rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg t1.2.1),
            abs_of_nonneg (Int.natCast_nonneg X)] at htri
        have ha2_leZ : (t1.2.1 : ℤ) ≤ (X : ℤ) := by omega
        have hX1 : (1 : ℤ) ≤ (X : ℤ) := by omega
        nlinarith [w1.hv2_le, w1.hv3_le, w1.hv4_le, abs_nonneg w1.v2]
      have h2 : (target.natAbs : ℤ) ≤ 16 * (V : ℤ) ^ 2 * (X : ℤ) := by
        have hV1Z : (1 : ℤ) ≤ (V : ℤ) := by omega
        have hVX_nn : (0 : ℤ) ≤ (V : ℤ) * (X : ℤ) := by positivity
        rw [← Int.abs_eq_natAbs]; nlinarith
      exact_mod_cast h2
    have hinj : Set.InjOn Prod.fst (Fa : Set (ℕ × ℕ × ℕ)) := by
      intro x1 hx1 x2 hx2 heq
      rw [Finset.mem_coe] at hx1 hx2
      have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1
      have h2 := Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1
      have hp1 := witnessBMap_props h1.1
      have hp2 := witnessBMap_props h2.1
      have hbe1 : witnessBMap X V V1 x1 = witnessBMap X V V1 x2 := h1.2.trans h2.2.symm
      have ha2 : x1.2.1 = x2.2.1 := by rw [← hp1.1, ← hp2.1, hbe1]
      have ha2' : x1.2.2 = x2.2.2 := by rw [← hp1.2.1, ← hp2.2.1, hbe1]
      exact Prod.ext heq (Prod.ext ha2 ha2')
    have hsub : Fa.image Prod.fst ⊆ target.natAbs.divisors := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨t, ht, rfl⟩
      have htf := Finset.mem_filter.mp ht
      have htF := Finset.mem_filter.mp htf.1
      have hw : HasScaleWitness X V V1 t.1 t.2.1 t.2.2 := (Finset.mem_filter.mp htF.1).2
      set w := pickWitness hw
      have hgeq := htf.2
      simp only [g2, g1, hw, hw1, dite_true] at hgeq
      have hv2_eq : w.v2 = w1.v2 := congrArg (fun p => p.1.1.2) hgeq
      have hv3_eq : w.v3 = w1.v3 := congrArg (fun p => p.2.1) hgeq
      have hv4_eq : w.v4 = w1.v4 := congrArg (fun p => p.2.2) hgeq
      have hpa := witnessBMap_props htF.1
      have hp1 := witnessBMap_props ht1f.1
      have ha2_eq : t.2.1 = t1.2.1 := by rw [← hpa.1, ← hp1.1, htF.2.trans ht1f.2.symm]
      have hdvdZ : (t.1 : ℤ) ∣ target := by
        refine ⟨(w.d : ℤ) * w.vt1, ?_⟩
        dsimp only [target]; rw [← hv2_eq, ← hv3_eq, ← hv4_eq, ← ha2_eq]
        linarith [w.heq1]
      have hdvdN : t.1 ∣ target.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hdvdZ
      exact Nat.mem_divisors.mpr ⟨hdvdN, Int.natAbs_ne_zero.mpr htarget_ne⟩
    have hcardFa : Fa.card ≤ D_div := by
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hsub).trans (hdiv target.natAbs (Int.natAbs_pos.mpr htarget_ne) htarget_le)
    exact_mod_cast hcardFa
  calc
    (F.card : ℝ) ≤ ((F.image g2).card : ℝ) * (D_div : ℝ) := card_le_mul_of_fiber_bound F g2 hfib_a1
    _ ≤ (4 * (D_div : ℝ) ^ 2 * (2 * (V : ℝ) / (V1 : ℝ) + 1) ^ 2) * (D_div : ℝ) := by gcongr
    _ = 4 * (D_div : ℝ) ^ 3 * (2 * (V : ℝ) / (V1 : ℝ) + 1) ^ 2 := by ring

/-- Maynard (15.4): small-`V1` bound on `witnessS3`. -/
lemma card_witnessS3_small_V1 {X V A M V1 D_div : ℕ} {C : Finset ℕ}
    (hV1 : 1 ≤ V1) (hV1V : V1 ≤ V) (hVX : V ≤ X) (hC : ∀ a ∈ C, a < X)
    (hdiv : ∀ n : ℕ, 1 ≤ n → n ≤ 16 * V ^ 2 * X → n.divisors.card ≤ D_div) :
    ((witnessS3 X V A M V1 C).card : ℝ) ≤
      26244 * (D_div : ℝ) ^ 4 * (C.card : ℝ) * (V1 : ℝ) * (V : ℝ) ^ 5 := by
  classical
  let S := witnessS3 X V A M V1 C
  let U := S.image (witnessBMap X V V1)
  have hS_le : (S.card : ℝ) ≤ (U.card : ℝ) * (4 * (D_div : ℝ) ^ 3 * (2 * (V : ℝ) / (V1 : ℝ) + 1) ^ 2) :=
    card_le_mul_of_fiber_bound S (witnessBMap X V V1)
      (fun u hu => card_witnessS3_fiber_over_B hV1 hV1V hVX hC hdiv u hu)
  -- Project U to (a2', b2, b3, b4).
  let proj : ℕ × ℕ × ℤ × ℤ × ℤ × ℤ → ℕ × ℤ × ℤ × ℤ := fun u => (u.2.1, u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2)
  let I := Finset.Icc (-(4 * (V1 : ℤ) * (V : ℤ))) (4 * (V1 : ℤ) * (V : ℤ))
  have himg : U.image proj ⊆ C ×ˢ (I ×ˢ (I ×ˢ I)) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
    have hp := witnessBMap_props ht
    have ha2' : t.2.2 ∈ C := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2).2).1
    dsimp only [proj]
    rw [hp.2.1]
    exact Finset.mem_product.mpr ⟨ha2', Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr (abs_le.mp hp.2.2.2.2.2.1),
       Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hp.2.2.2.2.2.2.1),
         Finset.mem_Icc.mpr (abs_le.mp hp.2.2.2.2.2.2.2.1)⟩⟩⟩
  have hfib : ∀ y ∈ U.image proj, ((U.filter (fun u => proj u = y)).card : ℝ) ≤ (D_div : ℝ) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u0, hu0, rfl⟩
    rcases Finset.mem_image.mp hu0 with ⟨t0, ht0, rfl⟩
    have hp0 := witnessBMap_props ht0
    let u0' := witnessBMap X V V1 t0
    let z : ℤ := -(u0'.2.2.2.1 * (u0'.2.1 : ℤ) + u0'.2.2.2.2.1 * (X : ℤ) + u0'.2.2.2.2.2)
    have hz_ne : z ≠ 0 := by
      have ha2_pos : 1 ≤ t0.2.1 :=
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht0).1).2).1).2.1
      have hmul : u0'.2.2.1 * (u0'.1 : ℤ) = z := by dsimp only [z, u0']; linarith [hp0.2.2.2.2.2.2.2.2]
      rw [← hmul]
      exact mul_ne_zero hp0.2.2.1 (by rw [hp0.1]; omega)
    have hz_le : z.natAbs ≤ 16 * V ^ 2 * X := by
      have ha2'_lt : u0'.2.1 < X := by
        rw [hp0.2.1]
        exact hC t0.2.2 (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht0).1).2).2).1
      have h1 : |z| ≤ 12 * (V1 : ℤ) * (V : ℤ) * (X : ℤ) := by
        dsimp only [z]
        have htri : |-(u0'.2.2.2.1 * (u0'.2.1 : ℤ) + u0'.2.2.2.2.1 * (X : ℤ) + u0'.2.2.2.2.2)| ≤
            |u0'.2.2.2.1 * (u0'.2.1 : ℤ)| + |u0'.2.2.2.2.1 * (X : ℤ)| + |u0'.2.2.2.2.2| := by
          rw [abs_neg]
          exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
        rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg u0'.2.1),
            abs_of_nonneg (Int.natCast_nonneg X)] at htri
        have ha2'_leZ : (u0'.2.1 : ℤ) ≤ (X : ℤ) := by omega
        have hX1 : (1 : ℤ) ≤ (X : ℤ) := by omega
        nlinarith [hp0.2.2.2.2.2.1, hp0.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.1, abs_nonneg u0'.2.2.2.1]
      have h2 : (z.natAbs : ℤ) ≤ 16 * (V : ℤ) ^ 2 * (X : ℤ) := by
        have hV1V_Z : (V1 : ℤ) ≤ (V : ℤ) := by omega
        have hVX_nn : (0 : ℤ) ≤ (V : ℤ) * (X : ℤ) := by positivity
        rw [← Int.abs_eq_natAbs]; nlinarith
      exact_mod_cast h2
    let Fu := U.filter (fun u => proj u = proj u0')
    have hinj : Set.InjOn (fun u : ℕ × ℕ × ℤ × ℤ × ℤ × ℤ => (u.2.2.1, u.1)) (Fu : Set _) := by
      intro x1 hx1 x2 hx2 heq
      rw [Finset.mem_coe] at hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2.trans (Finset.mem_filter.mp hx2).2.symm
      dsimp only [proj] at h1
      rcases Prod.mk.inj h1 with ⟨h11, h1'⟩
      rcases Prod.mk.inj h1' with ⟨h12, h1''⟩
      rcases Prod.mk.inj h1'' with ⟨h13, h14⟩
      rcases Prod.mk.inj heq with ⟨hb1, ha2⟩
      exact Prod.ext ha2 (Prod.ext h11 (Prod.ext hb1 (Prod.ext h12 (Prod.ext h13 h14))))
    have hcardF : Fu.card ≤ D_div := by
      rw [← Finset.card_image_of_injOn hinj]
      refine (card_int_nat_factorizations_le z hz_ne _ ?_).trans
        (hdiv z.natAbs (Int.natAbs_pos.mpr hz_ne) hz_le)
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
      have huf := Finset.mem_filter.mp hu
      rcases Finset.mem_image.mp huf.1 with ⟨t, ht, rfl⟩
      have hpt := witnessBMap_props ht
      have hpeq := huf.2
      dsimp only [proj] at hpeq
      rcases Prod.mk.inj hpeq with ⟨ha2', hpeq'⟩
      rcases Prod.mk.inj hpeq' with ⟨hb2, hpeq''⟩
      rcases Prod.mk.inj hpeq'' with ⟨hb3, hb4⟩
      dsimp only [z]
      rw [← ha2', ← hb2, ← hb3, ← hb4]
      linarith [hpt.2.2.2.2.2.2.2.2]
    exact_mod_cast hcardF
  have himg_card : ((U.image proj).card : ℝ) ≤ (C.card : ℝ) * (9 * (V1 : ℝ) * (V : ℝ)) ^ 3 := by
    have hI : I.card = 2 * (4 * V1 * V) + 1 := by
      have : 4 * (V1 : ℤ) * (V : ℤ) = ((4 * V1 * V : ℕ) : ℤ) := by push_cast; ring
      dsimp only [I]; rw [this, card_Icc_int_symm]
    have hle1 : I.card ≤ 9 * V1 * V := by
      rw [hI]; nlinarith
    have hc : (U.image proj).card ≤ C.card * ((9 * V1 * V) * ((9 * V1 * V) * (9 * V1 * V))) := by
      calc
        (U.image proj).card ≤ (C ×ˢ (I ×ˢ (I ×ˢ I))).card := Finset.card_le_card himg
        _ = C.card * (I.card * (I.card * I.card)) := by
            rw [Finset.card_product, Finset.card_product, Finset.card_product]
        _ ≤ C.card * ((9 * V1 * V) * ((9 * V1 * V) * (9 * V1 * V))) := by gcongr
    have hR : ((U.image proj).card : ℝ) ≤
        (C.card : ℝ) * ((9 * (V1 : ℝ) * (V : ℝ)) * ((9 * (V1 : ℝ) * (V : ℝ)) * (9 * (V1 : ℝ) * (V : ℝ)))) := by
      exact_mod_cast hc
    linarith [pow_three (9 * (V1 : ℝ) * (V : ℝ))]
  have hU_le : (U.card : ℝ) ≤ (C.card : ℝ) * (9 * (V1 : ℝ) * (V : ℝ)) ^ 3 * (D_div : ℝ) :=
    (card_le_mul_of_fiber_bound U proj hfib).trans (by gcongr)
  have hV1_pos : (0 : ℝ) < (V1 : ℝ) := by exact_mod_cast hV1
  have hV1_le_V : (V1 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV1V
  have hratio : 2 * (V : ℝ) / (V1 : ℝ) + 1 ≤ 3 * (V : ℝ) / (V1 : ℝ) := by
    have : (1 : ℝ) ≤ (V : ℝ) / (V1 : ℝ) := (one_le_div hV1_pos).mpr hV1_le_V
    rw [mul_div_assoc, mul_div_assoc]
    linarith
  have hsq : (2 * (V : ℝ) / (V1 : ℝ) + 1) ^ 2 ≤ (3 * (V : ℝ) / (V1 : ℝ)) ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ 2 * (V : ℝ) / (V1 : ℝ) + 1 by positivity]
  calc
    (S.card : ℝ) ≤ (U.card : ℝ) * (4 * (D_div : ℝ) ^ 3 * (2 * (V : ℝ) / (V1 : ℝ) + 1) ^ 2) := hS_le
    _ ≤ ((C.card : ℝ) * (9 * (V1 : ℝ) * (V : ℝ)) ^ 3 * (D_div : ℝ)) *
        (4 * (D_div : ℝ) ^ 3 * (3 * (V : ℝ) / (V1 : ℝ)) ^ 2) := by
        gcongr
    _ = 26244 * (D_div : ℝ) ^ 4 * (C.card : ℝ) * (V1 : ℝ) * (V : ℝ) ^ 5 := by
        field_simp [hV1_pos.ne']; ring

set_option maxHeartbeats 600000 in
/-- Maynard (15.5): large-`V1` bound on `witnessS3` using `lattice2D_dilated_ball_count`. -/
lemma card_witnessS3_large_V1 {X V A M V1 D_div : ℕ} {C : Finset ℕ}
    (hX : 2 ≤ X) (hA : 1 ≤ A) (hAX : A ≤ X) (hM : 1 ≤ M)
    (hV1 : 1 ≤ V1) (hV1V : V1 ≤ V) (hVX : V ≤ X) (hC : ∀ a ∈ C, a < X)
    (hdiv : ∀ n : ℕ, 1 ≤ n → n ≤ 16 * V ^ 2 * X → n.divisors.card ≤ D_div) :
    ((witnessS3 X V A M V1 C).card : ℝ) ≤
      324 * (D_div : ℝ) ^ 3 * (V : ℝ) ^ 3 / (V1 : ℝ) * ((dyadicSlice X A M C).card : ℝ) ^ 2 *
        (1 + 90 * (V1 : ℝ) * (V : ℝ) / (M : ℝ) + 16200 * ((V1 : ℝ) * (V : ℝ)) ^ 2 / (X : ℝ)) := by
  classical
  let S := witnessS3 X V A M V1 C
  let U := S.image (witnessBMap X V V1)
  have hS_le : (S.card : ℝ) ≤ (U.card : ℝ) * (4 * (D_div : ℝ) ^ 3 * (2 * (V : ℝ) / (V1 : ℝ) + 1) ^ 2) :=
    card_le_mul_of_fiber_bound S (witnessBMap X V V1)
      (fun u hu => card_witnessS3_fiber_over_B hV1 hV1V hVX hC hdiv u hu)
  -- Project U to (a2, a2', b1).
  let proj : ℕ × ℕ × ℤ × ℤ × ℤ × ℤ → ℕ × ℕ × ℤ := fun u => (u.1, u.2.1, u.2.2.1)
  let I := Finset.Icc (-(4 * (V1 : ℤ) * (V : ℤ))) (4 * (V1 : ℤ) * (V : ℤ))
  have himg : U.image proj ⊆ dyadicSlice X A M C ×ˢ (dyadicSlice X A M C ×ˢ I) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
    have hp := witnessBMap_props ht
    have htm := Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2
    dsimp only [proj]
    rw [hp.1, hp.2.1]
    exact Finset.mem_product.mpr ⟨htm.1, Finset.mem_product.mpr
      ⟨htm.2, Finset.mem_Icc.mpr (abs_le.mp hp.2.2.2.2.1)⟩⟩
  have hfib : ∀ y ∈ U.image proj,
      ((U.filter (fun u => proj u = y)).card : ℝ) ≤
        1 + 90 * (V1 : ℝ) * (V : ℝ) / (M : ℝ) + 16200 * ((V1 : ℝ) * (V : ℝ)) ^ 2 / (X : ℝ) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u0, hu0, rfl⟩
    rcases Finset.mem_image.mp hu0 with ⟨t0, ht0, rfl⟩
    let u0' := witnessBMap X V V1 t0
    have hp0 := witnessBMap_props ht0
    let Fu := U.filter (fun u => proj u = proj u0')
    have ha2'_mem : t0.2.2 ∈ dyadicSlice X A M C :=
      (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht0).1).2).2
    have ha2'_f := Finset.mem_filter.mp ha2'_mem
    have ha2'_ge1 : 1 ≤ t0.2.2 := ha2'_f.2.1
    have ha2'_geA : A ≤ t0.2.2 := ha2'_f.2.2.1
    have ha2'_lt2A : t0.2.2 < 2 * A := ha2'_f.2.2.2.1
    have hM_le : M ≤ minCongrNorm X t0.2.2 := ha2'_f.2.2.2.2.1
    have ha2_lt2A : t0.2.1 < 2 * A :=
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht0).1).2).1).2.2.2.1
    -- Map u in Fu to (b3 - b3_0, b4 - b4_0).
    let diffMap : ℕ × ℕ × ℤ × ℤ × ℤ × ℤ → ℤ × ℤ :=
      fun u => (u.2.2.2.2.1 - u0'.2.2.2.2.1, u.2.2.2.2.2 - u0'.2.2.2.2.2)
    have hinj : Set.InjOn diffMap (Fu : Set _) := by
      intro x1 hx1 x2 hx2 heq
      rw [Finset.mem_coe] at hx1 hx2
      have h1f := Finset.mem_filter.mp hx1
      have h2f := Finset.mem_filter.mp hx2
      rcases Finset.mem_image.mp h1f.1 with ⟨t1, ht1, rfl⟩
      rcases Finset.mem_image.mp h2f.1 with ⟨t2, ht2, rfl⟩
      have hp1 := witnessBMap_props ht1
      have hp2 := witnessBMap_props ht2
      have hpeq := h1f.2.trans h2f.2.symm
      dsimp only [proj] at hpeq
      rcases Prod.mk.inj hpeq with ⟨ha2, hpeq'⟩
      rcases Prod.mk.inj hpeq' with ⟨ha2', hb1⟩
      have hb3 : (witnessBMap X V V1 t1).2.2.2.2.1 = (witnessBMap X V V1 t2).2.2.2.2.1 := by
        have := congrArg Prod.fst heq; dsimp only [diffMap] at this; linarith
      have hb4 : (witnessBMap X V V1 t1).2.2.2.2.2 = (witnessBMap X V V1 t2).2.2.2.2.2 := by
        have := congrArg Prod.snd heq; dsimp only [diffMap] at this; linarith
      have hb2 : (witnessBMap X V V1 t1).2.2.2.1 = (witnessBMap X V V1 t2).2.2.2.1 := by
        have heq1 := hp1.2.2.2.2.2.2.2.2
        have heq2 := hp2.2.2.2.2.2.2.2
        have ha2'_ne : ((witnessBMap X V V1 t1).2.1 : ℤ) ≠ 0 := by
          have : (witnessBMap X V V1 t1).2.1 = t0.2.2 := by
            have := congrArg (fun p => p.2.1) h1f.2; dsimp only [proj] at this; rw [this, hp0.2.1]
          omega
        have hmul : (witnessBMap X V V1 t1).2.2.2.1 * ((witnessBMap X V V1 t1).2.1 : ℤ) =
            (witnessBMap X V V1 t2).2.2.2.1 * ((witnessBMap X V V1 t1).2.1 : ℤ) := by
          rw [ha2, ha2', hb1, hb3, hb4] at heq1
          rw [ha2']
          linarith
        exact mul_right_cancel₀ ha2'_ne hmul
      exact Prod.ext ha2 (Prod.ext ha2' (Prod.ext hb1 (Prod.ext hb2 (Prod.ext hb3 hb4))))
    have hR : (1 : ℝ) ≤ 45 * (V1 : ℝ) * (V : ℝ) := by
      have : (1 : ℝ) ≤ (V1 : ℝ) := by exact_mod_cast hV1
      have : (1 : ℝ) ≤ (V : ℝ) := by exact_mod_cast (hV1.trans hV1V)
      nlinarith
    have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
    have hmin_norm : ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → (t0.2.2 : ℤ) ∣ (x * (X : ℤ) + y) →
        (M : ℝ) ≤ Real.sqrt (((X : ℝ) / (A : ℝ) * (x : ℝ)) ^ 2 + (y : ℝ) ^ 2) := by
      intro x y hnz hdvd
      have hdvd' : (t0.2.2 : ℤ) ∣ (y - (-x) * (X : ℤ)) := by
        convert hdvd using 1; ring
      have hnz' : y ≠ 0 ∨ -x ≠ 0 := by rcases hnz with h | h; exact Or.inr (neg_ne_zero.mpr h); exact Or.inl h
      have hleZ := minCongrNorm_le_max ha2'_ge1 hnz' hdvd'
      rw [abs_neg] at hleZ
      have hMR : (M : ℝ) ≤ max |(y : ℝ)| |(x : ℝ)| := by
        have h1 : (M : ℤ) ≤ max |y| |x| := (Int.ofNat_le.mpr hM_le).trans hleZ
        have h2 : (M : ℝ) ≤ ((max |y| |x| : ℤ) : ℝ) := by exact_mod_cast h1
        simpa [Int.cast_max, Int.cast_abs] using h2
      have hlam : (1 : ℝ) ≤ (X : ℝ) / (A : ℝ) := (one_le_div hA_pos).mpr (by exact_mod_cast hAX)
      have hsq : (max |(y : ℝ)| |(x : ℝ)|) ^ 2 ≤ ((X : ℝ) / (A : ℝ) * (x : ℝ)) ^ 2 + (y : ℝ) ^ 2 := by
        rcases le_total |(y : ℝ)| |(x : ℝ)| with h | h
        · rw [max_eq_right h, sq_abs]
          have hlam2 : (1 : ℝ) ≤ ((X : ℝ) / (A : ℝ)) ^ 2 := by nlinarith
          rw [mul_pow]; nlinarith [sq_nonneg (x : ℝ), sq_nonneg (y : ℝ)]
        · rw [max_eq_left h, sq_abs]
          nlinarith [sq_nonneg ((X : ℝ) / (A : ℝ) * (x : ℝ))]
      calc
        (M : ℝ) ≤ max |(y : ℝ)| |(x : ℝ)| := hMR
        _ = Real.sqrt ((max |(y : ℝ)| |(x : ℝ)|) ^ 2) := (Real.sqrt_sq (le_trans (abs_nonneg _) (le_max_left _ _))).symm
        _ ≤ Real.sqrt (((X : ℝ) / (A : ℝ) * (x : ℝ)) ^ 2 + (y : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
    have hlat := lattice2D_dilated_ball_count (a := t0.2.2) (X := X) (A := A) (M := M)
      (R := 45 * (V1 : ℝ) * (V : ℝ)) ha2'_ge1 (by omega) hA ha2'_geA hAX hM hR hmin_norm
      (Fu.image diffMap) (by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
        have huf := Finset.mem_filter.mp hu
        rcases Finset.mem_image.mp huf.1 with ⟨t, ht, rfl⟩
        have hpt := witnessBMap_props ht
        have hpeq := huf.2
        dsimp only [proj] at hpeq
        have ha2_eq : (witnessBMap X V V1 t).1 = t0.2.1 := by
          rw [congrArg Prod.fst hpeq, hp0.1]
        have ha2'_eq : (witnessBMap X V V1 t).2.1 = t0.2.2 := by
          rw [congrArg (fun q => q.2.1) hpeq, hp0.2.1]
        have hb1_eq : (witnessBMap X V V1 t).2.2.1 = u0'.2.2.1 := congrArg (fun q => q.2.2) hpeq
        refine ⟨?_, ?_⟩
        · dsimp only [diffMap]
          refine ⟨u0'.2.2.2.1 - (witnessBMap X V V1 t).2.2.2.1, ?_⟩
          have heq1 := hpt.2.2.2.2.2.2.2.2
          have heq0 := hp0.2.2.2.2.2.2.2.2
          rw [ha2_eq, ha2'_eq, hb1_eq] at heq1
          rw [hp0.1, hp0.2.1] at heq0
          linarith
        · dsimp only [diffMap]
          -- Bound |b3| <= 20 * V1 * V * A / X for both u and u0'.
          have hb3_bound : ∀ (w : ℕ × ℕ × ℤ × ℤ × ℤ × ℤ),
              w.1 < 2 * A → w.2.1 < 2 * A →
              |w.2.2.1| ≤ 4 * (V1 : ℤ) * (V : ℤ) →
              |w.2.2.2.1| ≤ 4 * (V1 : ℤ) * (V : ℤ) →
              |w.2.2.2.2.2| ≤ 4 * (V1 : ℤ) * (V : ℤ) →
              w.2.2.1 * (w.1 : ℤ) + w.2.2.2.1 * (w.2.1 : ℤ) + w.2.2.2.2.1 * (X : ℤ) + w.2.2.2.2.2 = 0 →
              (X : ℝ) / (A : ℝ) * |(w.2.2.2.2.1 : ℝ)| ≤ 20 * (V1 : ℝ) * (V : ℝ) := by
            intro w hw1 hw2 hwb1 hwb2 hwb4 hweq
            have h1 : |w.2.2.2.2.1 * (X : ℤ)| ≤ 20 * (V1 : ℤ) * (V : ℤ) * (A : ℤ) := by
              have hrew : w.2.2.2.2.1 * (X : ℤ) = -(w.2.2.1 * (w.1 : ℤ) + w.2.2.2.1 * (w.2.1 : ℤ) + w.2.2.2.2.2) := by
                linarith
              rw [hrew, abs_neg]
              have htri : |w.2.2.1 * (w.1 : ℤ) + w.2.2.2.1 * (w.2.1 : ℤ) + w.2.2.2.2.2| ≤
                  |w.2.2.1 * (w.1 : ℤ)| + |w.2.2.2.1 * (w.2.1 : ℤ)| + |w.2.2.2.2.2| :=
                (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
              rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg w.1),
                  abs_of_nonneg (Int.natCast_nonneg w.2.1)] at htri
              have hw1Z : (w.1 : ℤ) ≤ 2 * (A : ℤ) := by omega
              have hw2Z : (w.2.1 : ℤ) ≤ 2 * (A : ℤ) := by omega
              have hA1Z : (1 : ℤ) ≤ (A : ℤ) := by omega
              nlinarith [abs_nonneg w.2.2.1, abs_nonneg w.2.2.2.1]
            rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ X)] at h1
            have h1R : |(w.2.2.2.2.1 : ℝ)| * (X : ℝ) ≤ 20 * (V1 : ℝ) * (V : ℝ) * (A : ℝ) := by
              exact_mod_cast h1
            rw [div_mul_eq_mul_div, div_le_iff₀ hA_pos]
            linarith
          have hb3_t := hb3_bound (witnessBMap X V V1 t) (by rw [ha2_eq]; exact ha2_lt2A)
            (by rw [ha2'_eq]; exact ha2'_lt2A) hpt.2.2.2.2.1 hpt.2.2.2.2.2.1 hpt.2.2.2.2.2.2.2.1 hpt.2.2.2.2.2.2.2.2
          have hb3_0 := hb3_bound u0' (by rw [hp0.1]; exact ha2_lt2A)
            (by rw [hp0.2.1]; exact ha2'_lt2A) hp0.2.2.2.2.1 hp0.2.2.2.2.2.1 hp0.2.2.2.2.2.2.2.1 hp0.2.2.2.2.2.2.2.2
          have hx_abs : |(X : ℝ) / (A : ℝ) * (((witnessBMap X V V1 t).2.2.2.2.1 - u0'.2.2.2.2.1 : ℤ) : ℝ)| ≤
              40 * (V1 : ℝ) * (V : ℝ) := by
            push_cast
            rw [abs_mul, abs_of_pos (div_pos hX_pos hA_pos)]
            calc
              (X : ℝ) / (A : ℝ) * |((witnessBMap X V V1 t).2.2.2.2.1 : ℝ) - (u0'.2.2.2.2.1 : ℝ)|
                  ≤ (X : ℝ) / (A : ℝ) * (|((witnessBMap X V V1 t).2.2.2.2.1 : ℝ)| + |(u0'.2.2.2.2.1 : ℝ)|) := by
                    gcongr; exact abs_sub _ _
              _ ≤ 40 * (V1 : ℝ) * (V : ℝ) := by linarith
          have hy_abs : |(((witnessBMap X V V1 t).2.2.2.2.2 - u0'.2.2.2.2.2 : ℤ) : ℝ)| ≤
              8 * (V1 : ℝ) * (V : ℝ) := by
            have h1 : |(witnessBMap X V V1 t).2.2.2.2.2 - u0'.2.2.2.2.2| ≤ 8 * (V1 : ℤ) * (V : ℤ) :=
              (abs_sub _ _).trans (by linarith [hpt.2.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.1])
            exact_mod_cast h1
          have hx_sq : ((X : ℝ) / (A : ℝ) * (((witnessBMap X V V1 t).2.2.2.2.1 - u0'.2.2.2.2.1 : ℤ) : ℝ)) ^ 2 ≤
              (40 * (V1 : ℝ) * (V : ℝ)) ^ 2 := by
            rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg ((X : ℝ) / (A : ℝ) * (((witnessBMap X V V1 t).2.2.2.2.1 - u0'.2.2.2.2.1 : ℤ) : ℝ))]) hx_abs
          have hy_sq : (((witnessBMap X V V1 t).2.2.2.2.2 - u0'.2.2.2.2.2 : ℤ) : ℝ) ^ 2 ≤
              (8 * (V1 : ℝ) * (V : ℝ)) ^ 2 := by
            rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (((witnessBMap X V V1 t).2.2.2.2.2 - u0'.2.2.2.2.2 : ℤ) : ℝ)]) hy_abs
          nlinarith)
    have hcard_eq : (Fu.card : ℝ) = ((Fu.image diffMap).card : ℝ) := by
      exact_mod_cast (Finset.card_image_of_injOn hinj).symm
    rw [hcard_eq]
    convert hlat using 1
    ring
  have himg_card : ((U.image proj).card : ℝ) ≤
      ((dyadicSlice X A M C).card : ℝ) ^ 2 * (9 * (V1 : ℝ) * (V : ℝ)) := by
    have hI : I.card = 2 * (4 * V1 * V) + 1 := by
      have : 4 * (V1 : ℤ) * (V : ℤ) = ((4 * V1 * V : ℕ) : ℤ) := by push_cast; ring
      dsimp only [I]; rw [this, card_Icc_int_symm]
    have hle1 : I.card ≤ 9 * V1 * V := by rw [hI]; nlinarith
    have hc : (U.image proj).card ≤ (dyadicSlice X A M C).card * ((dyadicSlice X A M C).card * (9 * V1 * V)) := by
      calc
        (U.image proj).card ≤ (dyadicSlice X A M C ×ˢ (dyadicSlice X A M C ×ˢ I)).card := Finset.card_le_card himg
        _ = (dyadicSlice X A M C).card * ((dyadicSlice X A M C).card * I.card) := by
            rw [Finset.card_product, Finset.card_product]
        _ ≤ (dyadicSlice X A M C).card * ((dyadicSlice X A M C).card * (9 * V1 * V)) := by gcongr
    have hR : ((U.image proj).card : ℝ) ≤
        ((dyadicSlice X A M C).card : ℝ) * (((dyadicSlice X A M C).card : ℝ) * (9 * (V1 : ℝ) * (V : ℝ))) := by
      exact_mod_cast hc
    linarith [sq ((dyadicSlice X A M C).card : ℝ)]
  have hU_le : (U.card : ℝ) ≤
      ((dyadicSlice X A M C).card : ℝ) ^ 2 * (9 * (V1 : ℝ) * (V : ℝ)) *
        (1 + 90 * (V1 : ℝ) * (V : ℝ) / (M : ℝ) + 16200 * ((V1 : ℝ) * (V : ℝ)) ^ 2 / (X : ℝ)) :=
    (card_le_mul_of_fiber_bound U proj hfib).trans (by gcongr)
  have hV1_pos : (0 : ℝ) < (V1 : ℝ) := by exact_mod_cast hV1
  have hV1_le_V : (V1 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV1V
  have hsq : (2 * (V : ℝ) / (V1 : ℝ) + 1) ^ 2 ≤ (3 * (V : ℝ) / (V1 : ℝ)) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (V : ℝ) / (V1 : ℝ) := (one_le_div hV1_pos).mpr hV1_le_V
    have hratio : 2 * (V : ℝ) / (V1 : ℝ) + 1 ≤ 3 * (V : ℝ) / (V1 : ℝ) := by
      rw [mul_div_assoc, mul_div_assoc]; linarith
    nlinarith [show (0 : ℝ) ≤ 2 * (V : ℝ) / (V1 : ℝ) + 1 by positivity]
  calc
    (S.card : ℝ) ≤ (U.card : ℝ) * (4 * (D_div : ℝ) ^ 3 * (2 * (V : ℝ) / (V1 : ℝ) + 1) ^ 2) := hS_le
    _ ≤ (((dyadicSlice X A M C).card : ℝ) ^ 2 * (9 * (V1 : ℝ) * (V : ℝ)) *
          (1 + 90 * (V1 : ℝ) * (V : ℝ) / (M : ℝ) + 16200 * ((V1 : ℝ) * (V : ℝ)) ^ 2 / (X : ℝ))) *
        (4 * (D_div : ℝ) ^ 3 * (3 * (V : ℝ) / (V1 : ℝ)) ^ 2) := by
        gcongr
    _ = 324 * (D_div : ℝ) ^ 3 * (V : ℝ) ^ 3 / (V1 : ℝ) * ((dyadicSlice X A M C).card : ℝ) ^ 2 *
        (1 + 90 * (V1 : ℝ) * (V : ℝ) / (M : ℝ) + 16200 * ((V1 : ℝ) * (V : ℝ)) ^ 2 / (X : ℝ)) := by
        field_simp [hV1_pos.ne']; ring

set_option maxHeartbeats 800000 in
/-- **Maynard Lemma 15.2 (Sparse sets restricted to low height planes)**:
For any `C ⊆ [0, X)`, `V >= 1`, and divisor bound `D_div >= 1` on `[1, 16 * V^2 * X + 4 * X^2]`,
`#(planePairs X V C) <= 10^6 * D_div^2 * (Nat.log 2 X + 1)^3 * ((#C)^(5/4) * V^2 + (#C)^(3/2) * V^3 / X^(1/2))`. -/
theorem low_height_plane_incidence {X V D_div : ℕ} {C : Finset ℕ}
    (hX : 2 ≤ X) (hV : 1 ≤ V) (hD : 1 ≤ D_div) (hC : ∀ a ∈ C, a < X)
    (hdiv : ∀ n : ℕ, 1 ≤ n → n ≤ 16 * V ^ 2 * X + 4 * X ^ 2 → n.divisors.card ≤ D_div) :
    ((planePairs X V C).card : ℝ) ≤
      1000000 * (D_div : ℝ) ^ 2 * ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 3 *
        ((C.card : ℝ) ^ ((5 : ℝ) / 4) * (V : ℝ) ^ 2 +
         (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 3 / Real.sqrt (X : ℝ)) := by
  classical
  have hD_ge1 : (1 : ℝ) ≤ (D_div : ℝ) := by exact_mod_cast hD
  have hV_ge1 : (1 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hL_ge1 : (1 : ℝ) ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos _)
  by_cases hC0 : C.card = 0
  · have hCempty : C = ∅ := Finset.card_eq_zero.mp hC0
    have hP0 : (planePairs X V C).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      rw [hCempty] at this; exact Finset.notMem_empty _ this
    rw [hP0, Nat.cast_zero]; positivity
  have hC_ge1 : (1 : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hC0)
  have hC_pos : (0 : ℝ) < (C.card : ℝ) := lt_of_lt_of_le zero_lt_one hC_ge1
  -- Trivial case: (#C)^3 <= V^8, so (#C)^2 <= (#C)^(5/4) * V^2.
  by_cases htriv : C.card ^ 3 ≤ V ^ 8
  · have htrivR : (C.card : ℝ) ^ 3 ≤ (V : ℝ) ^ 8 := by exact_mod_cast htriv
    have hpow : (C.card : ℝ) ^ ((3 : ℝ) / 4) ≤ (V : ℝ) ^ 2 := by
      have h1 : ((C.card : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) ≤ ((V : ℝ) ^ 2) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hC_pos.le]
        norm_num
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h1
    have hcard_le : ((planePairs X V C).card : ℝ) ≤ (C.card : ℝ) ^ 2 := by
      have hc : (planePairs X V C).card ≤ C.card * C.card :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Finset.card_product])
      have hR : ((planePairs X V C).card : ℝ) ≤ (C.card : ℝ) * (C.card : ℝ) := by exact_mod_cast hc
      linarith [sq (C.card : ℝ)]
    have hC2 : (C.card : ℝ) ^ 2 ≤ (C.card : ℝ) ^ ((5 : ℝ) / 4) * (V : ℝ) ^ 2 := by
      have hsplit : (C.card : ℝ) ^ 2 = (C.card : ℝ) ^ ((5 : ℝ) / 4) * (C.card : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hC_pos]; norm_num
      rw [hsplit]; gcongr
    have hcoeff : (1 : ℝ) ≤ 1000000 * (D_div : ℝ) ^ 2 * ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 3 := by
      have hD2 : (1 : ℝ) ≤ (D_div : ℝ) ^ 2 := by nlinarith
      have hL3 : (1 : ℝ) ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 3 := one_le_pow₀ hL_ge1
      nlinarith
    have hnn2 : 0 ≤ (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 3 / Real.sqrt (X : ℝ) := by positivity
    calc
      ((planePairs X V C).card : ℝ) ≤ (C.card : ℝ) ^ 2 := hcard_le
      _ ≤ (C.card : ℝ) ^ ((5 : ℝ) / 4) * (V : ℝ) ^ 2 := hC2
      _ ≤ 1 * ((C.card : ℝ) ^ ((5 : ℝ) / 4) * (V : ℝ) ^ 2 +
          (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 3 / Real.sqrt (X : ℝ)) := by linarith
      _ ≤ 1000000 * (D_div : ℝ) ^ 2 * ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 3 *
          ((C.card : ℝ) ^ ((5 : ℝ) / 4) * (V : ℝ) ^ 2 +
          (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 3 / Real.sqrt (X : ℝ)) := by gcongr
  -- Main case: V^8 < (#C)^3, so V < #C <= X.
  push Not at htriv
  have hC_le_X : C.card ≤ X :=
    (Finset.card_le_card (fun a ha => Finset.mem_range.mpr (hC a ha))).trans (by rw [Finset.card_range])
  have hVX : V < X := by
    by_contra hge; push Not at hge
    have : C.card ^ 3 ≤ V ^ 8 := by
      have h1 : C.card ≤ V := hC_le_X.trans hge
      have h2 : C.card ^ 3 ≤ V ^ 3 := Nat.pow_le_pow_left h1 3
      have h3 : V ^ 3 ≤ V ^ 8 := Nat.pow_le_pow_right hV (by omega)
      exact h2.trans h3
    omega
  -- Split planePairs into degenerate + nondegenerate.
  have hsplit_card : ((planePairs X V C).card : ℝ) ≤
      ((planePairs X V C \ planePairsNondeg X V C).card : ℝ) + ((planePairsNondeg X V C).card : ℝ) := by
    have hsub : planePairs X V C ⊆ (planePairs X V C \ planePairsNondeg X V C) ∪ planePairsNondeg X V C :=
      fun p hp => by by_cases h : p ∈ planePairsNondeg X V C; exact Finset.mem_union_right _ h; exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, h⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hdegen : ((planePairs X V C \ planePairsNondeg X V C).card : ℝ) ≤
      (2 + 4 * (2 * (V : ℝ) + 1) ^ 2 * (D_div : ℝ)) * (C.card : ℝ) :=
    card_planePairs_sdiff_nondeg_le hV hVX hC (fun n hn1 hn2 => hdiv n hn1 (by nlinarith))
  -- Dyadic cover of C \ {0} by dyadicSlice X (2^i) (2^j) C for i, j <= Nat.log 2 X.
  let L : ℕ := Nat.log 2 X + 1
  let P2 := planePairsNondeg X V C
  have hslice_bound : ∀ i ∈ Finset.range L, ∀ j ∈ Finset.range L,
      let A := 2 ^ i
      let M := 2 ^ j
      ((P2.filter (fun p => p.2 ∈ dyadicSlice X A M C)).card : ℝ) ≤
        500000 * (D_div : ℝ) ^ 2 * Real.sqrt (L : ℝ) *
          ((C.card : ℝ) ^ ((5 : ℝ) / 4) * (V : ℝ) ^ 2 +
           (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 3 / Real.sqrt (X : ℝ)) := by
    intro i hi j hj
    dsimp only
    let A := 2 ^ i
    let M := 2 ^ j
    let Pf := P2.filter (fun p => p.2 ∈ dyadicSlice X A M C)
    by_cases hAX : X < A
    · -- dyadicSlice is empty since all a in C have a < X < A.
      have hemp : Pf = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have hm := (Finset.mem_filter.mp hp).2
        have h1 := (Finset.mem_filter.mp hm).1
        have h2 := (Finset.mem_filter.mp hm).2.2.1
        have h3 := hC p.2 h1
        omega
      dsimp only [Pf] at hemp
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
    push Not at hAX
    have hA_ge1 : 1 ≤ A := Nat.one_le_pow i 2 (by norm_num)
    have hM_ge1 : 1 ≤ M := Nat.one_le_pow j 2 (by norm_num)
    -- Cauchy-Schwarz on a1 in C.erase 0:
    -- #Pf = sum_{a1 in C.erase 0} deg(a1) <= sqrt(#C) * sqrt(sum deg(a1)^2).
    let deg : ℕ → ℕ := fun a1 => (Pf.filter (fun p => p.1 = a1)).card
    have hPf_sum : Pf.card = ∑ a1 ∈ C.erase 0, deg a1 := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hp
          have hp2 := (Finset.mem_filter.mp hp).1
          exact ⟨p.1, (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).1, hp, rfl⟩
        · rintro ⟨_, _, hp, _⟩; exact hp
      · intro a1 _ a2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    -- Relate sum deg(a1)^2 to sum over r < L of (witnessS3 X V A M (2^r) C).card.
    let N2set : Finset (ℕ × ℕ × ℕ) :=
      ((C.erase 0) ×ˢ (dyadicSlice X A M C ×ˢ dyadicSlice X A M C)).filter
        (fun t => (t.1, t.2.1) ∈ Pf ∧ (t.1, t.2.2) ∈ Pf)
    have hsum_sq : ∑ a1 ∈ C.erase 0, (deg a1) ^ 2 = N2set.card := by
      have hbi : N2set.card = ∑ a1 ∈ C.erase 0, (N2set.filter (fun t => t.1 = a1)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext t; simp only [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · intro ht; exact ⟨t.1, (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1, ht, rfl⟩
          · rintro ⟨_, _, ht, _⟩; exact ht
        · intro a1 _ a2 _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro t ht1 ht2
          exact hne ((Finset.mem_filter.mp ht1).2.symm.trans (Finset.mem_filter.mp ht2).2)
      rw [hbi]
      apply Finset.sum_congr rfl
      intro a1 ha1
      let Fa := Pf.filter (fun p => p.1 = a1)
      let f : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ × ℕ := fun pq => (a1, pq.1.2, pq.2.2)
      have hbij : (Fa ×ˢ Fa).image f = N2set.filter (fun t => t.1 = a1) := by
        ext t
        simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, Fa, N2set, f]
        constructor
        · rintro ⟨⟨p, q⟩, ⟨⟨hp, rfl⟩, ⟨hq, hq1⟩⟩, rfl⟩
          have hp2 := (Finset.mem_filter.mp hp).2
          have hq2 := (Finset.mem_filter.mp hq).2
          exact ⟨⟨⟨ha1, hp2, hq2⟩, hp, by rwa [← hq1]⟩, rfl⟩
        · rintro ⟨⟨⟨_, ht2, ht3⟩, h1, h2⟩, rfl⟩
          exact ⟨((t.1, t.2.1), (t.1, t.2.2)), ⟨⟨h1, rfl⟩, ⟨h2, rfl⟩⟩, rfl⟩
      let PFa := Fa ×ˢ Fa
      have hinj : Set.InjOn f (PFa : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
        intro x1 hx1 x2 hx2 heq
        rw [Finset.mem_coe] at hx1 hx2
        have h1 := Finset.mem_product.mp hx1
        have h2 := Finset.mem_product.mp hx2
        have hp1 : x1.1.1 = a1 := (Finset.mem_filter.mp h1.1).2
        have hq1 : x1.2.1 = a1 := (Finset.mem_filter.mp h1.2).2
        have hp2 : x2.1.1 = a1 := (Finset.mem_filter.mp h2.1).2
        have hq2 : x2.2.1 = a1 := (Finset.mem_filter.mp h2.2).2
        dsimp only [f] at heq
        have he1 : x1.1.2 = x2.1.2 := congrArg (fun z => z.2.1) heq
        have he2 : x1.2.2 = x2.2.2 := congrArg (fun z => z.2.2) heq
        exact Prod.ext (Prod.ext (hp1.trans hp2.symm) he1) (Prod.ext (hq1.trans hq2.symm) he2)
      rw [← hbij, Finset.card_image_of_injOn hinj, Finset.card_product, sq]
    -- Cover N2set by union of witnessS3(V1) and swapped witnessS3(V1) over r in range L.
    let swap23 : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t => (t.1, t.2.2, t.2.1)
    have hN2_cover : N2set ⊆ (Finset.range L).biUnion (fun r =>
        witnessS3 X V A M (2 ^ r) C ∪ (witnessS3 X V A M (2 ^ r) C).image swap23) := by
      intro t ht
      have htf := Finset.mem_filter.mp ht
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp htf.2.1).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp htf.2.2).1).2
      obtain ⟨v1, v2, v3, v4, hv1, hv2, hv3, hv4, hv1_ne, hv2_ne, hv3_ne, hv4_ne, heq1⟩ := h1
      obtain ⟨v1', v2', v3', v4', hv1', hv2', hv3', hv4', hv1'_ne, hv2'_ne, hv3'_ne, hv4'_ne, heq2⟩ := h2
      let d := Nat.gcd v1.natAbs v1'.natAbs
      have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left v1'.natAbs (Int.natAbs_pos.mpr hv1_ne)
      have hd_dvd1 : (d : ℤ) ∣ v1 := Int.natAbs_dvd_natAbs.mp (by simpa using Nat.gcd_dvd_left v1.natAbs v1'.natAbs)
      have hd_dvd2 : (d : ℤ) ∣ v1' := Int.natAbs_dvd_natAbs.mp (by simpa using Nat.gcd_dvd_right v1.natAbs v1'.natAbs)
      let vt1 := v1 / (d : ℤ)
      let vt1' := v1' / (d : ℤ)
      have hvt1_mul : (d : ℤ) * vt1 = v1 := Int.mul_ediv_cancel' hd_dvd1
      have hvt1'_mul : (d : ℤ) * vt1' = v1' := Int.mul_ediv_cancel' hd_dvd2
      have hvt1_ne : vt1 ≠ 0 := by intro h0; rw [h0, mul_zero] at hvt1_mul; exact hv1_ne hvt1_mul.symm
      have hvt1'_ne : vt1' ≠ 0 := by intro h0; rw [h0, mul_zero] at hvt1'_mul; exact hv1'_ne hvt1'_mul.symm
      have hcop : Nat.Coprime vt1.natAbs vt1'.natAbs := by
        have h1 : vt1.natAbs = v1.natAbs / d := by
          have := congrArg Int.natAbs hvt1_mul
          rw [Int.natAbs_mul, Int.natAbs_natCast] at this
          exact Nat.eq_div_of_mul_eq_right (by omega) this
        have h2 : vt1'.natAbs = v1'.natAbs / d := by
          have := congrArg Int.natAbs hvt1'_mul
          rw [Int.natAbs_mul, Int.natAbs_natCast] at this
          exact Nat.eq_div_of_mul_eq_right (by omega) this
        rw [h1, h2]
        exact Nat.coprime_div_gcd_div_gcd hd_pos
      have hmax_le : max vt1.natAbs vt1'.natAbs ≤ V := by
        have h1 : vt1.natAbs ≤ v1.natAbs := by
          have := congrArg Int.natAbs hvt1_mul
          rw [Int.natAbs_mul, Int.natAbs_natCast] at this
          have hle : 1 * vt1.natAbs ≤ d * vt1.natAbs := Nat.mul_le_mul_right _ hd_pos
          omega
        have h2 : vt1'.natAbs ≤ v1'.natAbs := by
          have := congrArg Int.natAbs hvt1'_mul
          rw [Int.natAbs_mul, Int.natAbs_natCast] at this
          have hle : 1 * vt1'.natAbs ≤ d * vt1'.natAbs := Nat.mul_le_mul_right _ hd_pos
          omega
        have hv1N : v1.natAbs ≤ V := by rw [Int.abs_eq_natAbs] at hv1; exact_mod_cast hv1
        have hv1'N : v1'.natAbs ≤ V := by rw [Int.abs_eq_natAbs] at hv1'; exact_mod_cast hv1'
        exact max_le (h1.trans hv1N) (h2.trans hv1'N)
      let m := max vt1.natAbs vt1'.natAbs
      have hm_pos : 1 ≤ m := le_trans (Int.natAbs_pos.mpr hvt1_ne) (le_max_left _ _)
      let r := Nat.log 2 m
      have hr_lt : r < L := by
        have hmlt : m ≤ X := hmax_le.trans hVX.le
        have : Nat.log 2 m ≤ Nat.log 2 X := Nat.log_mono_right hmlt
        omega
      have hpow_lo : 2 ^ r ≤ m := Nat.pow_log_le_self 2 (by omega)
      have hpow_hi : m < 2 * 2 ^ r := by
        have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
        rw [pow_succ'] at this; exact this
      rw [Finset.mem_biUnion]
      refine ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
      by_cases hcmp : |vt1'| ≤ |vt1|
      · apply Finset.mem_union_left
        have hm_eq : m = vt1.natAbs := by
          dsimp only [m]
          have : vt1'.natAbs ≤ vt1.natAbs := by
            rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hcmp; exact_mod_cast hcmp
          exact max_eq_left this
        refine Finset.mem_filter.mpr ⟨htf.1, d, vt1, vt1', v2, v3, v4, v2', v3', v4',
          hd_pos, hvt1_ne, hvt1'_ne, hv2_ne, hv3_ne, hv4_ne, hv2'_ne, hv3'_ne, hv4'_ne,
          hcop, ?_, ?_, hcmp, by rwa [hvt1_mul], by rwa [hvt1'_mul],
          hv2, hv3, hv4, hv2', hv3', hv4', by rwa [hvt1_mul], by rwa [hvt1'_mul]⟩
        · rw [Int.abs_eq_natAbs, ← hm_eq]; exact_mod_cast hpow_lo
        · rw [Int.abs_eq_natAbs, ← hm_eq]; exact_mod_cast hpow_hi
      · push Not at hcmp
        apply Finset.mem_union_right
        rw [Finset.mem_image]
        refine ⟨(t.1, t.2.2, t.2.1), ?_, by simp [swap23]⟩
        have hm_eq : m = vt1'.natAbs := by
          dsimp only [m]
          have : vt1.natAbs ≤ vt1'.natAbs := by
            rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hcmp; exact_mod_cast hcmp.le
          exact max_eq_right this
        have ht_swap : (t.1, t.2.2, t.2.1) ∈
            (C.erase 0) ×ˢ (dyadicSlice X A M C ×ˢ dyadicSlice X A M C) := by
          have hp := Finset.mem_product.mp htf.1
          have hp2 := Finset.mem_product.mp hp.2
          exact Finset.mem_product.mpr ⟨hp.1, Finset.mem_product.mpr ⟨hp2.2, hp2.1⟩⟩
        refine Finset.mem_filter.mpr ⟨ht_swap, d, vt1', vt1, v2', v3', v4', v2, v3, v4,
          hd_pos, hvt1'_ne, hvt1_ne, hv2'_ne, hv3'_ne, hv4'_ne, hv2_ne, hv3_ne, hv4_ne,
          hcop.symm, ?_, ?_, hcmp.le, by rwa [hvt1'_mul], by rwa [hvt1_mul],
          hv2', hv3', hv4', hv2, hv3, hv4, by rwa [hvt1'_mul], by rwa [hvt1_mul]⟩
        · rw [Int.abs_eq_natAbs, ← hm_eq]; exact_mod_cast hpow_lo
        · rw [Int.abs_eq_natAbs, ← hm_eq]; exact_mod_cast hpow_hi
    -- Bound each witnessS3 X V A M (2^r) C by balancing (15.4) and (15.5).
    have hS3_bound : ∀ r ∈ Finset.range L,
        ((witnessS3 X V A M (2 ^ r) C).card : ℝ) ≤
          100000000 * (D_div : ℝ) ^ 4 *
            ((C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 4 +
             (C.card : ℝ) ^ 2 * (V : ℝ) ^ 6 / (X : ℝ)) := by
      intro r hr
      let V1 := 2 ^ r
      by_cases hV1V : V < V1
      · -- If V1 > V, then witnessS3 is empty since V1 <= |vt1| <= |d * vt1| <= V.
        have hemp : witnessS3 X V A M V1 C = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro t ht
          obtain ⟨d, vt1, _, _, _, _, _, _, _, hd1, _, _, _, _, _, _, _, _, _, _, hlo, _, _, hdv, _⟩ :=
            (Finset.mem_filter.mp ht).2
          have h1 : |vt1| ≤ |(d : ℤ) * vt1| := by
            rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ d)]
            nlinarith [abs_nonneg vt1]
          omega
        rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
      push Not at hV1V
      have hV1_ge1 : 1 ≤ V1 := Nat.one_le_pow r 2 (by norm_num)
      have hb1 := card_witnessS3_small_V1 (A := A) (M := M) hV1_ge1 hV1V hVX.le hC
        (fun n hn1 hn2 => hdiv n hn1 (by omega))
      have hb2 := card_witnessS3_large_V1 hX hA_ge1 hAX hM_ge1 hV1_ge1 hV1V hVX.le hC
        (fun n hn1 hn2 => hdiv n hn1 (by omega))
      have hslice := card_dyadicSlice_le (A := A) hX hM_ge1 hD hC
        (fun n hn1 hn2 => hdiv n hn1 (by omega))
      -- Bound (card slice)^2 / M <= 4 * D_div^(1/2) * (card C)^(3/2).
      have hslice_le_C : ((dyadicSlice X A M C).card : ℝ) ≤ (C.card : ℝ) :=
        hslice.trans (min_le_left _ _)
      have hslice_le_M : ((dyadicSlice X A M C).card : ℝ) ≤ 16 * (D_div : ℝ) * (M : ℝ) ^ 2 :=
        hslice.trans (min_le_right _ _)
      have hslice_M : ((dyadicSlice X A M C).card : ℝ) ^ 2 / (M : ℝ) ≤
          4 * (D_div : ℝ) * (C.card : ℝ) ^ ((3 : ℝ) / 2) := by
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_ge1
        have hs_nn : 0 ≤ ((dyadicSlice X A M C).card : ℝ) := Nat.cast_nonneg _
        have hsqrt : ((dyadicSlice X A M C).card : ℝ) ^ ((1 : ℝ) / 2) ≤
            4 * Real.sqrt (D_div : ℝ) * (M : ℝ) := by
          have h1 : ((dyadicSlice X A M C).card : ℝ) ^ ((1 : ℝ) / 2) =
              Real.sqrt ((dyadicSlice X A M C).card : ℝ) := by rw [Real.sqrt_eq_rpow]
          rw [h1]
          calc
            Real.sqrt ((dyadicSlice X A M C).card : ℝ)
                ≤ Real.sqrt (16 * (D_div : ℝ) * (M : ℝ) ^ 2) := Real.sqrt_le_sqrt hslice_le_M
            _ = 4 * Real.sqrt (D_div : ℝ) * (M : ℝ) := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
                  Real.sqrt_sq hM_pos.le]
                have h16 : Real.sqrt (16 : ℝ) = 4 := by
                  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
                rw [h16]
        have hD_sqrt : Real.sqrt (D_div : ℝ) ≤ (D_div : ℝ) := by
          calc
            Real.sqrt (D_div : ℝ) ≤ Real.sqrt ((D_div : ℝ) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
            _ = (D_div : ℝ) := Real.sqrt_sq (by positivity)
        by_cases hs0 : (dyadicSlice X A M C).card = 0
        · rw [hs0, Nat.cast_zero, zero_pow (by norm_num), zero_div]; positivity
        have hs_pos : 0 < ((dyadicSlice X A M C).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs0
        have hsplit : ((dyadicSlice X A M C).card : ℝ) ^ 2 =
            ((dyadicSlice X A M C).card : ℝ) ^ ((3 : ℝ) / 2) *
            ((dyadicSlice X A M C).card : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_add hs_pos]; norm_num
        rw [hsplit, div_le_iff₀ hM_pos]
        calc
          ((dyadicSlice X A M C).card : ℝ) ^ ((3 : ℝ) / 2) *
              ((dyadicSlice X A M C).card : ℝ) ^ ((1 : ℝ) / 2)
              ≤ (C.card : ℝ) ^ ((3 : ℝ) / 2) * (4 * Real.sqrt (D_div : ℝ) * (M : ℝ)) := by
                gcongr
          _ ≤ (C.card : ℝ) ^ ((3 : ℝ) / 2) * (4 * (D_div : ℝ) * (M : ℝ)) := by gcongr
          _ = 4 * (D_div : ℝ) * (C.card : ℝ) ^ ((3 : ℝ) / 2) * (M : ℝ) := by ring
      -- Simplify hb2 using hslice_le_C and hslice_M.
      have hV1_pos : (0 : ℝ) < (V1 : ℝ) := by exact_mod_cast hV1_ge1
      have hb2' : ((witnessS3 X V A M V1 C).card : ℝ) ≤
          324 * (D_div : ℝ) ^ 4 * (C.card : ℝ) ^ 2 * (V : ℝ) ^ 3 / (V1 : ℝ) +
          116640 * (D_div : ℝ) ^ 4 * (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 4 +
          5248800 * (D_div : ℝ) ^ 4 * (C.card : ℝ) ^ 2 * (V : ℝ) ^ 6 / (X : ℝ) := by
        have hV1V_R : (V1 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV1V
        have hD34 : (D_div : ℝ) ^ 3 ≤ (D_div : ℝ) ^ 4 := by
          have : (D_div : ℝ) ^ 3 * 1 ≤ (D_div : ℝ) ^ 3 * (D_div : ℝ) := by gcongr
          linarith [pow_succ (D_div : ℝ) 3]
        have hexp :
            324 * (D_div : ℝ) ^ 3 * (V : ℝ) ^ 3 / (V1 : ℝ) * ((dyadicSlice X A M C).card : ℝ) ^ 2 *
              (1 + 90 * (V1 : ℝ) * (V : ℝ) / (M : ℝ) + 16200 * ((V1 : ℝ) * (V : ℝ)) ^ 2 / (X : ℝ)) =
            324 * (D_div : ℝ) ^ 3 * ((dyadicSlice X A M C).card : ℝ) ^ 2 * (V : ℝ) ^ 3 / (V1 : ℝ) +
            29160 * (D_div : ℝ) ^ 3 * (((dyadicSlice X A M C).card : ℝ) ^ 2 / (M : ℝ)) * (V : ℝ) ^ 4 +
            5248800 * (D_div : ℝ) ^ 3 * ((dyadicSlice X A M C).card : ℝ) ^ 2 * (V1 : ℝ) * (V : ℝ) ^ 5 / (X : ℝ) := by
          field_simp [hV1_pos.ne', hX_pos.ne']; ring
        rw [hexp] at hb2
        have ht1 : 324 * (D_div : ℝ) ^ 3 * ((dyadicSlice X A M C).card : ℝ) ^ 2 * (V : ℝ) ^ 3 / (V1 : ℝ) ≤
            324 * (D_div : ℝ) ^ 4 * (C.card : ℝ) ^ 2 * (V : ℝ) ^ 3 / (V1 : ℝ) := by gcongr
        have ht2 : 29160 * (D_div : ℝ) ^ 3 * (((dyadicSlice X A M C).card : ℝ) ^ 2 / (M : ℝ)) * (V : ℝ) ^ 4 ≤
            116640 * (D_div : ℝ) ^ 4 * (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 4 := by
          calc
            _ ≤ 29160 * (D_div : ℝ) ^ 3 * (4 * (D_div : ℝ) * (C.card : ℝ) ^ ((3 : ℝ) / 2)) * (V : ℝ) ^ 4 := by gcongr
            _ = 116640 * (D_div : ℝ) ^ 4 * (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 4 := by ring
        have ht3 : 5248800 * (D_div : ℝ) ^ 3 * ((dyadicSlice X A M C).card : ℝ) ^ 2 * (V1 : ℝ) * (V : ℝ) ^ 5 / (X : ℝ) ≤
            5248800 * (D_div : ℝ) ^ 4 * (C.card : ℝ) ^ 2 * (V : ℝ) ^ 6 / (X : ℝ) := by
          have hV6 : (V1 : ℝ) * (V : ℝ) ^ 5 ≤ (V : ℝ) ^ 6 := by
            calc
              (V1 : ℝ) * (V : ℝ) ^ 5 ≤ (V : ℝ) * (V : ℝ) ^ 5 := by gcongr
              _ = (V : ℝ) ^ 6 := by ring
          calc
            5248800 * (D_div : ℝ) ^ 3 * ((dyadicSlice X A M C).card : ℝ) ^ 2 * (V1 : ℝ) * (V : ℝ) ^ 5 / (X : ℝ)
                = 5248800 * (D_div : ℝ) ^ 3 * ((dyadicSlice X A M C).card : ℝ) ^ 2 * ((V1 : ℝ) * (V : ℝ) ^ 5) / (X : ℝ) := by ring
            _ ≤ 5248800 * (D_div : ℝ) ^ 4 * (C.card : ℝ) ^ 2 * (V : ℝ) ^ 6 / (X : ℝ) := by gcongr
        linarith
      -- Combine hb1 and hb2' using min(a, b + c) <= sqrt(a * b) + c.
      let a_t := 26244 * (D_div : ℝ) ^ 4 * (C.card : ℝ) * (V1 : ℝ) * (V : ℝ) ^ 5
      let b_t := 324 * (D_div : ℝ) ^ 4 * (C.card : ℝ) ^ 2 * (V : ℝ) ^ 3 / (V1 : ℝ)
      let c_t := 116640 * (D_div : ℝ) ^ 4 * (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 4 +
          5248800 * (D_div : ℝ) ^ 4 * (C.card : ℝ) ^ 2 * (V : ℝ) ^ 6 / (X : ℝ)
      have hmin_bc : ((witnessS3 X V A M V1 C).card : ℝ) ≤ Real.sqrt (a_t * b_t) + c_t := by
        by_cases hcmp : a_t ≤ b_t
        · have : a_t ≤ Real.sqrt (a_t * b_t) := by
            calc
              a_t = Real.sqrt (a_t * a_t) := (Real.sqrt_mul_self (by positivity)).symm
              _ ≤ Real.sqrt (a_t * b_t) := Real.sqrt_le_sqrt (by gcongr)
          linarith [show 0 ≤ c_t by positivity]
        · push Not at hcmp
          have : b_t ≤ Real.sqrt (a_t * b_t) := by
            calc
              b_t = Real.sqrt (b_t * b_t) := (Real.sqrt_mul_self (by positivity)).symm
              _ ≤ Real.sqrt (a_t * b_t) := Real.sqrt_le_sqrt (by nlinarith [show 0 ≤ b_t by positivity])
          linarith
      have hgeom : Real.sqrt (a_t * b_t) = 2916 * (D_div : ℝ) ^ 4 * (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 4 := by
        have hprod : a_t * b_t = (2916 * (D_div : ℝ) ^ 4 * (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 4) ^ 2 := by
          dsimp only [a_t, b_t]
          have hC3 : ((C.card : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (C.card : ℝ) ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hC_pos.le]; norm_num
          rw [mul_pow, mul_pow, mul_pow, hC3]
          field_simp [hV1_pos.ne']
          ring
        rw [hprod, Real.sqrt_sq (by positivity)]
      rw [hgeom] at hmin_bc
      dsimp only [c_t] at hmin_bc
      have hterm1_nn : 0 ≤ (D_div : ℝ) ^ 4 * (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 4 := by positivity
      have hterm2_nn : 0 ≤ (D_div : ℝ) ^ 4 * (C.card : ℝ) ^ 2 * (V : ℝ) ^ 6 / (X : ℝ) := by positivity
      calc
        ((witnessS3 X V A M V1 C).card : ℝ)
            ≤ 2916 * (D_div : ℝ) ^ 4 * (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 4 +
              (116640 * (D_div : ℝ) ^ 4 * (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 4 +
               5248800 * (D_div : ℝ) ^ 4 * (C.card : ℝ) ^ 2 * (V : ℝ) ^ 6 / (X : ℝ)) := hmin_bc
        _ = 119556 * ((D_div : ℝ) ^ 4 * (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 4) +
            5248800 * ((D_div : ℝ) ^ 4 * (C.card : ℝ) ^ 2 * (V : ℝ) ^ 6 / (X : ℝ)) := by ring
        _ ≤ 100000000 * ((D_div : ℝ) ^ 4 * (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 4) +
            100000000 * ((D_div : ℝ) ^ 4 * (C.card : ℝ) ^ 2 * (V : ℝ) ^ 6 / (X : ℝ)) := by nlinarith
        _ = 100000000 * (D_div : ℝ) ^ 4 *
            ((C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 4 +
             (C.card : ℝ) ^ 2 * (V : ℝ) ^ 6 / (X : ℝ)) := by ring
    -- Sum hS3_bound over r in range L to bound N2set.card.
    have hN2_le : (N2set.card : ℝ) ≤
        2 * (L : ℝ) * (100000000 * (D_div : ℝ) ^ 4 *
          ((C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 4 +
           (C.card : ℝ) ^ 2 * (V : ℝ) ^ 6 / (X : ℝ))) := by
      have hcard_nat : N2set.card ≤ ∑ r ∈ Finset.range L, 2 * (witnessS3 X V A M (2 ^ r) C).card := by
        calc
          N2set.card ≤ ((Finset.range L).biUnion (fun r =>
              witnessS3 X V A M (2 ^ r) C ∪ (witnessS3 X V A M (2 ^ r) C).image swap23)).card :=
            Finset.card_le_card hN2_cover
          _ ≤ ∑ r ∈ Finset.range L,
              (witnessS3 X V A M (2 ^ r) C ∪ (witnessS3 X V A M (2 ^ r) C).image swap23).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ r ∈ Finset.range L, 2 * (witnessS3 X V A M (2 ^ r) C).card := by
            apply Finset.sum_le_sum; intro r _
            have h1 := Finset.card_union_le (witnessS3 X V A M (2 ^ r) C) ((witnessS3 X V A M (2 ^ r) C).image swap23)
            have h2 := Finset.card_image_le (s := witnessS3 X V A M (2 ^ r) C) (f := swap23)
            omega
      have hR : (N2set.card : ℝ) ≤ ∑ r ∈ Finset.range L, 2 * ((witnessS3 X V A M (2 ^ r) C).card : ℝ) := by
        exact_mod_cast hcard_nat
      calc
        (N2set.card : ℝ) ≤ ∑ r ∈ Finset.range L, 2 * ((witnessS3 X V A M (2 ^ r) C).card : ℝ) := hR
        _ ≤ ∑ _r ∈ Finset.range L, 2 * (100000000 * (D_div : ℝ) ^ 4 *
            ((C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 4 +
             (C.card : ℝ) ^ 2 * (V : ℝ) ^ 6 / (X : ℝ))) :=
          Finset.sum_le_sum (fun r hr => by gcongr; exact hS3_bound r hr)
        _ = 2 * (L : ℝ) * (100000000 * (D_div : ℝ) ^ 4 *
            ((C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 4 +
             (C.card : ℝ) ^ 2 * (V : ℝ) ^ 6 / (X : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    -- Apply Cauchy-Schwarz: (#Pf)^2 <= #C * N2set.card.
    have hcs : ((Pf.card : ℝ)) ^ 2 ≤ (C.card : ℝ) * (N2set.card : ℝ) := by
      have h1 : (Pf.card : ℝ) = ∑ a1 ∈ C.erase 0, (deg a1 : ℝ) := by exact_mod_cast hPf_sum
      have h2 : ∑ a1 ∈ C.erase 0, (deg a1 : ℝ) ^ 2 = (N2set.card : ℝ) := by exact_mod_cast hsum_sq
      have h3 := sq_sum_le_card_mul_sum_sq (s := C.erase 0) (f := fun a1 => (deg a1 : ℝ))
      rw [← h1, h2] at h3
      have hCe : ((C.erase 0).card : ℝ) ≤ (C.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.erase_subset 0 C)
      calc
        (Pf.card : ℝ) ^ 2 ≤ ((C.erase 0).card : ℝ) * (N2set.card : ℝ) := h3
        _ ≤ (C.card : ℝ) * (N2set.card : ℝ) := by gcongr
    -- Take square roots and use sqrt(a + b) <= sqrt(a) + sqrt(b).
    have hsqrt_le : (Pf.card : ℝ) ≤ Real.sqrt ((C.card : ℝ) * (N2set.card : ℝ)) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg Pf.card)]
      exact Real.sqrt_le_sqrt hcs
    have hsqrt_sum : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
      intro x y hx hy
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt x + Real.sqrt y)]
      apply Real.sqrt_le_sqrt
      nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_nonneg x, Real.sqrt_nonneg y]
    have hprod_le : (C.card : ℝ) * (N2set.card : ℝ) ≤
        (500000 * (D_div : ℝ) ^ 2 * Real.sqrt (L : ℝ)) ^ 2 *
          ((C.card : ℝ) ^ ((5 : ℝ) / 2) * (V : ℝ) ^ 4 +
           (C.card : ℝ) ^ 3 * (V : ℝ) ^ 6 / (X : ℝ)) := by
      have hC_52 : (C.card : ℝ) * (C.card : ℝ) ^ ((3 : ℝ) / 2) = (C.card : ℝ) ^ ((5 : ℝ) / 2) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (C.card : ℝ)]
        rw [← Real.rpow_add hC_pos]; norm_num
      have hLsq : (Real.sqrt (L : ℝ)) ^ 2 = (L : ℝ) := Real.sq_sqrt (Nat.cast_nonneg L)
      have h1 : (C.card : ℝ) * (N2set.card : ℝ) ≤
          200000000 * (L : ℝ) * (D_div : ℝ) ^ 4 *
            ((C.card : ℝ) ^ ((5 : ℝ) / 2) * (V : ℝ) ^ 4 +
             (C.card : ℝ) ^ 3 * (V : ℝ) ^ 6 / (X : ℝ)) := by
        calc
          (C.card : ℝ) * (N2set.card : ℝ)
              ≤ (C.card : ℝ) * (2 * (L : ℝ) * (100000000 * (D_div : ℝ) ^ 4 *
                  ((C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 4 +
                   (C.card : ℝ) ^ 2 * (V : ℝ) ^ 6 / (X : ℝ)))) := by gcongr
          _ = 200000000 * (L : ℝ) * (D_div : ℝ) ^ 4 *
                ((C.card : ℝ) * (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 4 +
                 (C.card : ℝ) ^ 3 * (V : ℝ) ^ 6 / (X : ℝ)) := by ring
          _ = 200000000 * (L : ℝ) * (D_div : ℝ) ^ 4 *
                ((C.card : ℝ) ^ ((5 : ℝ) / 2) * (V : ℝ) ^ 4 +
                 (C.card : ℝ) ^ 3 * (V : ℝ) ^ 6 / (X : ℝ)) := by rw [hC_52]
      have hcoeff : 200000000 * (L : ℝ) * (D_div : ℝ) ^ 4 ≤
          (500000 * (D_div : ℝ) ^ 2 * Real.sqrt (L : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, hLsq]; nlinarith [show 0 ≤ (L : ℝ) * (D_div : ℝ) ^ 4 by positivity]
      exact h1.trans (by gcongr)
    have hsqrt1 : Real.sqrt ((C.card : ℝ) ^ ((5 : ℝ) / 2) * (V : ℝ) ^ 4) =
        (C.card : ℝ) ^ ((5 : ℝ) / 4) * (V : ℝ) ^ 2 := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul hC_pos.le,
        show (V : ℝ) ^ 4 = ((V : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      norm_num
    have hsqrt2 : Real.sqrt ((C.card : ℝ) ^ 3 * (V : ℝ) ^ 6 / (X : ℝ)) =
        (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 3 / Real.sqrt (X : ℝ) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow,
        ← Real.rpow_natCast (C.card : ℝ) 3, ← Real.rpow_mul hC_pos.le,
        show (V : ℝ) ^ 6 = ((V : ℝ) ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      norm_num
    calc
      (Pf.card : ℝ) ≤ Real.sqrt ((C.card : ℝ) * (N2set.card : ℝ)) := hsqrt_le
      _ ≤ Real.sqrt ((500000 * (D_div : ℝ) ^ 2 * Real.sqrt (L : ℝ)) ^ 2 *
            ((C.card : ℝ) ^ ((5 : ℝ) / 2) * (V : ℝ) ^ 4 +
             (C.card : ℝ) ^ 3 * (V : ℝ) ^ 6 / (X : ℝ))) := Real.sqrt_le_sqrt hprod_le
      _ = 500000 * (D_div : ℝ) ^ 2 * Real.sqrt (L : ℝ) *
            Real.sqrt ((C.card : ℝ) ^ ((5 : ℝ) / 2) * (V : ℝ) ^ 4 +
             (C.card : ℝ) ^ 3 * (V : ℝ) ^ 6 / (X : ℝ)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      _ ≤ 500000 * (D_div : ℝ) ^ 2 * Real.sqrt (L : ℝ) *
            ((C.card : ℝ) ^ ((5 : ℝ) / 4) * (V : ℝ) ^ 2 +
             (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 3 / Real.sqrt (X : ℝ)) := by
          gcongr
          calc
            Real.sqrt ((C.card : ℝ) ^ ((5 : ℝ) / 2) * (V : ℝ) ^ 4 +
                (C.card : ℝ) ^ 3 * (V : ℝ) ^ 6 / (X : ℝ))
                ≤ Real.sqrt ((C.card : ℝ) ^ ((5 : ℝ) / 2) * (V : ℝ) ^ 4) +
                  Real.sqrt ((C.card : ℝ) ^ 3 * (V : ℝ) ^ 6 / (X : ℝ)) :=
                  hsqrt_sum _ _ (by positivity) (by positivity)
            _ = (C.card : ℝ) ^ ((5 : ℝ) / 4) * (V : ℝ) ^ 2 +
                (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 3 / Real.sqrt (X : ℝ) := by
                  rw [hsqrt1, hsqrt2]
  -- Sum hslice_bound over (i, j) in range L x range L.
  have hP2_cover : P2 ⊆ (Finset.range L ×ˢ Finset.range L).biUnion
      (fun ij => P2.filter (fun p => p.2 ∈ dyadicSlice X (2 ^ ij.1) (2 ^ ij.2) C)) := by
    intro p hp
    have hpf := Finset.mem_filter.mp hp
    have hp2_er := (Finset.mem_product.mp hpf.1).2
    have hp2_mem : p.2 ∈ C := Finset.mem_of_mem_erase hp2_er
    have hp2_pos : 1 ≤ p.2 := Nat.pos_of_ne_zero (Finset.mem_erase.mp hp2_er).1
    have hp2_lt : p.2 < X := hC p.2 hp2_mem
    have hM_bds := minCongrNorm_bounds (X := X) hp2_pos
    let i := Nat.log 2 p.2
    let j := Nat.log 2 (minCongrNorm X p.2)
    have hi : i < L := by
      have : Nat.log 2 p.2 ≤ Nat.log 2 X := Nat.log_mono_right hp2_lt.le
      omega
    have hj : j < L := by
      have : Nat.log 2 (minCongrNorm X p.2) ≤ Nat.log 2 X := Nat.log_mono_right (hM_bds.2.trans hp2_lt.le)
      omega
    rw [Finset.mem_biUnion]
    refine ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩,
      Finset.mem_filter.mpr ⟨hp, Finset.mem_filter.mpr ⟨hp2_mem, hp2_pos,
        Nat.pow_log_le_self 2 (by omega), ?_, Nat.pow_log_le_self 2 (by omega), ?_⟩⟩⟩
    · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p.2; rw [pow_succ'] at this; exact this
    · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (minCongrNorm X p.2); rw [pow_succ'] at this; exact this
  have hP2_le : (P2.card : ℝ) ≤
      500000 * (D_div : ℝ) ^ 2 * (L : ℝ) ^ 3 *
        ((C.card : ℝ) ^ ((5 : ℝ) / 4) * (V : ℝ) ^ 2 +
         (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 3 / Real.sqrt (X : ℝ)) := by
    have hnat : P2.card ≤ ∑ ij ∈ Finset.range L ×ˢ Finset.range L,
        (P2.filter (fun p => p.2 ∈ dyadicSlice X (2 ^ ij.1) (2 ^ ij.2) C)).card :=
      (Finset.card_le_card hP2_cover).trans Finset.card_biUnion_le
    have hR : (P2.card : ℝ) ≤ ∑ ij ∈ Finset.range L ×ˢ Finset.range L,
        ((P2.filter (fun p => p.2 ∈ dyadicSlice X (2 ^ ij.1) (2 ^ ij.2) C)).card : ℝ) := by
      exact_mod_cast hnat
    have hsqrtL_le : Real.sqrt (L : ℝ) ≤ (L : ℝ) := by
      calc
        Real.sqrt (L : ℝ) ≤ Real.sqrt ((L : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (L : ℝ) := Real.sqrt_sq (Nat.cast_nonneg L)
    calc
      (P2.card : ℝ) ≤ ∑ ij ∈ Finset.range L ×ˢ Finset.range L,
          ((P2.filter (fun p => p.2 ∈ dyadicSlice X (2 ^ ij.1) (2 ^ ij.2) C)).card : ℝ) := hR
      _ ≤ ∑ _ij ∈ Finset.range L ×ˢ Finset.range L,
          (500000 * (D_div : ℝ) ^ 2 * Real.sqrt (L : ℝ) *
            ((C.card : ℝ) ^ ((5 : ℝ) / 4) * (V : ℝ) ^ 2 +
             (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 3 / Real.sqrt (X : ℝ))) :=
        Finset.sum_le_sum (fun ij hij =>
          hslice_bound ij.1 (Finset.mem_product.mp hij).1 ij.2 (Finset.mem_product.mp hij).2)
      _ = (L : ℝ) ^ 2 * (500000 * (D_div : ℝ) ^ 2 * Real.sqrt (L : ℝ) *
            ((C.card : ℝ) ^ ((5 : ℝ) / 4) * (V : ℝ) ^ 2 +
             (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 3 / Real.sqrt (X : ℝ))) := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]; ring
      _ ≤ (L : ℝ) ^ 2 * (500000 * (D_div : ℝ) ^ 2 * (L : ℝ) *
            ((C.card : ℝ) ^ ((5 : ℝ) / 4) * (V : ℝ) ^ 2 +
             (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 3 / Real.sqrt (X : ℝ))) := by gcongr
      _ = 500000 * (D_div : ℝ) ^ 2 * (L : ℝ) ^ 3 *
            ((C.card : ℝ) ^ ((5 : ℝ) / 4) * (V : ℝ) ^ 2 +
             (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 3 / Real.sqrt (X : ℝ)) := by ring
  -- Combine degenerate + nondegenerate bounds.
  have hdegen2 : ((planePairs X V C \ planePairsNondeg X V C).card : ℝ) ≤
      500000 * (D_div : ℝ) ^ 2 * (L : ℝ) ^ 3 *
        ((C.card : ℝ) ^ ((5 : ℝ) / 4) * (V : ℝ) ^ 2 +
         (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 3 / Real.sqrt (X : ℝ)) := by
    have hC_le_54 : (C.card : ℝ) ≤ (C.card : ℝ) ^ ((5 : ℝ) / 4) := by
      conv_lhs => rw [← Real.rpow_one (C.card : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hC_ge1 (by norm_num)
    have hV2 : (2 * (V : ℝ) + 1) ^ 2 ≤ 9 * (V : ℝ) ^ 2 := by nlinarith
    have hD_le_D2 : (D_div : ℝ) ≤ (D_div : ℝ) ^ 2 := by nlinarith
    have hL3 : (1 : ℝ) ≤ (L : ℝ) ^ 3 := one_le_pow₀ hL_ge1
    have hnn2 : 0 ≤ (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 3 / Real.sqrt (X : ℝ) := by positivity
    calc
      ((planePairs X V C \ planePairsNondeg X V C).card : ℝ)
          ≤ (2 + 4 * (2 * (V : ℝ) + 1) ^ 2 * (D_div : ℝ)) * (C.card : ℝ) := hdegen
      _ ≤ (2 * (V : ℝ) ^ 2 * (D_div : ℝ) ^ 2 + 4 * (9 * (V : ℝ) ^ 2) * (D_div : ℝ) ^ 2) *
            (C.card : ℝ) ^ ((5 : ℝ) / 4) := by
          have h1 : 2 + 4 * (2 * (V : ℝ) + 1) ^ 2 * (D_div : ℝ) ≤
              2 * (V : ℝ) ^ 2 * (D_div : ℝ) ^ 2 + 4 * (9 * (V : ℝ) ^ 2) * (D_div : ℝ) ^ 2 := by
            have hV2_ge1 : (1 : ℝ) ≤ (V : ℝ) ^ 2 := by nlinarith
            have hD2_ge1 : (1 : ℝ) ≤ (D_div : ℝ) ^ 2 := by nlinarith
            nlinarith
          exact mul_le_mul h1 hC_le_54 (by positivity) (by positivity)
      _ = 38 * (D_div : ℝ) ^ 2 * ((C.card : ℝ) ^ ((5 : ℝ) / 4) * (V : ℝ) ^ 2) := by ring
      _ ≤ 500000 * (D_div : ℝ) ^ 2 * (L : ℝ) ^ 3 *
            ((C.card : ℝ) ^ ((5 : ℝ) / 4) * (V : ℝ) ^ 2 +
             (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 3 / Real.sqrt (X : ℝ)) := by
          have hbase : 0 ≤ (D_div : ℝ) ^ 2 * ((C.card : ℝ) ^ ((5 : ℝ) / 4) * (V : ℝ) ^ 2) := by positivity
          have h1 : 38 * (D_div : ℝ) ^ 2 * ((C.card : ℝ) ^ ((5 : ℝ) / 4) * (V : ℝ) ^ 2) ≤
              500000 * (D_div : ℝ) ^ 2 * (L : ℝ) ^ 3 * ((C.card : ℝ) ^ ((5 : ℝ) / 4) * (V : ℝ) ^ 2) := by
            nlinarith
          have h2 : 0 ≤ 500000 * (D_div : ℝ) ^ 2 * (L : ℝ) ^ 3 *
              ((C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 3 / Real.sqrt (X : ℝ)) := by positivity
          linarith
  linarith

end Lemma15_2

section B2LineConcentratedIncidence

/-- Rank-1 (line-concentrated) bad set `B2(X, N, delta, K)` of pairs `(a1, a2)` in `E' x E'`
from Maynard 2019 Sections 13 and 15: pairs admitting a nonzero integer direction `v0` and a
set `Mset` of at least `delta * N^2 * K` integer multiples inside the thickened disc. -/
noncomputable def lineConcentratedPairs (X : ℕ) (N delta K : ℝ) (E' : Finset ℕ) :
    Finset (ℕ × ℕ) := by
  classical
  exact (E' ×ˢ E').filter (fun p =>
    ∃ (v0 : IVec3) (Mset : Finset ℤ),
      v0 ≠ (0, 0, 0) ∧
      (∀ m ∈ Mset,
        norm3 (smul3 (m : ℝ) (toVec3 v0)) ≤ N ∧
        |(m : ℝ) * ((v0.1 : ℝ) * (p.1 : ℝ) + (v0.2.1 : ℝ) * (p.2 : ℝ) +
          (v0.2.2 : ℝ) * (X : ℝ))| ≤ delta * (X : ℝ)) ∧
      delta * N ^ 2 * K ≤ (Mset.card : ℝ))

/-- Inclusion of `lineConcentratedPairs X N delta K E'` into `planePairs X V E'` whenever
`3 * X / (N^2 * K) <= V` (combining Maynard Lemma 15.1 with `planePairs`). -/
lemma lineConcentratedPairs_subset_planePairs {X V : ℕ} {N delta K : ℝ} {E' : Finset ℕ}
    (hX : 1 ≤ X) (hN : 1 ≤ N) (hd : N / (X : ℝ) ≤ delta) (hK : 1 ≤ K)
    (h3 : 3 ≤ delta * N ^ 2 * K) (hV_ge : 3 * (X : ℝ) / (N ^ 2 * K) ≤ (V : ℝ)) :
    lineConcentratedPairs X N delta K E' ⊆ planePairs X V E' := by
  classical
  intro p hp
  have hpf := Finset.mem_filter.mp hp
  obtain ⟨v0, Mset, hv0, hM, hcard⟩ := hpf.2
  have hX_R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  obtain ⟨v1, v2, v3, v4, hnz, hv1, hv2, hv3, hv4, heq⟩ :=
    line_low_height_plane (X := (X : ℝ)) (N := N) (delta := delta) (K := K)
      (a1 := (p.1 : ℤ)) (a2 := (p.2 : ℤ)) (Xint := (X : ℤ))
      (by simp) hX_R hN hd hK h3 v0 hv0 Mset (by
        intro m hm
        simpa using hM m hm) hcard
  refine Finset.mem_filter.mpr ⟨hpf.1, v1, v2, v3, v4, ?_, ?_, ?_, ?_, hnz, heq⟩
  · exact_mod_cast (hv1.trans hV_ge)
  · exact_mod_cast (hv2.trans hV_ge)
  · exact_mod_cast (hv3.trans hV_ge)
  · exact_mod_cast (hv4.trans hV_ge)

/-- **Maynard Section 15 bound on `#(B2(N, K, delta) ∩ (E')^2)`**:
Combines Lemma 15.1 (`line_low_height_plane`) and Lemma 15.2 (`low_height_plane_incidence`)
for any `E' ⊆ [0, X)` and `V >= 1` with `3 * X / (N^2 * K) <= V`. -/
theorem card_lineConcentratedPairs_le {X V D_div : ℕ} {N delta K : ℝ} {E' : Finset ℕ}
    (hX : 2 ≤ X) (hN : 1 ≤ N) (hd : N / (X : ℝ) ≤ delta) (hK : 1 ≤ K)
    (h3 : 3 ≤ delta * N ^ 2 * K) (hV : 1 ≤ V) (hV_ge : 3 * (X : ℝ) / (N ^ 2 * K) ≤ (V : ℝ))
    (hD : 1 ≤ D_div) (hE' : ∀ a ∈ E', a < X)
    (hdiv : ∀ n : ℕ, 1 ≤ n → n ≤ 16 * V ^ 2 * X + 4 * X ^ 2 → n.divisors.card ≤ D_div) :
    ((lineConcentratedPairs X N delta K E').card : ℝ) ≤
      1000000 * (D_div : ℝ) ^ 2 * ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 3 *
        ((E'.card : ℝ) ^ ((5 : ℝ) / 4) * (V : ℝ) ^ 2 +
         (E'.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 3 / Real.sqrt (X : ℝ)) := by
  have hsub := lineConcentratedPairs_subset_planePairs (E' := E') (by omega : 1 ≤ X) hN hd hK h3 hV_ge
  have hle : ((lineConcentratedPairs X N delta K E').card : ℝ) ≤
      ((planePairs X V E').card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hle.trans (low_height_plane_incidence hX hV hD hE' hdiv)

/-- Convenience corollary of `low_height_plane_incidence` with the divisor bound `D_div`
eliminated via `exists_divisor_bound_rpow`: for any `eps > 0`, there is `C_eps >= 1` such that
`#(planePairs X V C) <= 10^6 * C_eps^2 * (20 * V^2 * X^2)^(2*eps) * (log2 X + 1)^3 * (...)`. -/
theorem exists_low_height_plane_incidence_rpow {eps : ℝ} (heps : 0 < eps) :
    ∃ C_eps : ℝ, 1 ≤ C_eps ∧
      ∀ (X V : ℕ) (C : Finset ℕ),
        2 ≤ X → 1 ≤ V → (∀ a ∈ C, a < X) →
        ((planePairs X V C).card : ℝ) ≤
          1000000 * (C_eps * ((16 * V ^ 2 * X + 4 * X ^ 2 : ℕ) : ℝ) ^ eps + 1) ^ 2 *
            ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 3 *
            ((C.card : ℝ) ^ ((5 : ℝ) / 4) * (V : ℝ) ^ 2 +
             (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 3 / Real.sqrt (X : ℝ)) := by
  obtain ⟨C_eps, hC1, hCbd⟩ := exists_divisor_bound_rpow heps
  refine ⟨C_eps, hC1, fun X V C hX hV hC => ?_⟩
  let M : ℕ := 16 * V ^ 2 * X + 4 * X ^ 2
  let D_div : ℕ := Nat.ceil (C_eps * (M : ℝ) ^ eps)
  have hM_pos : 1 ≤ M := by
    dsimp only [M]; nlinarith
  have hD_ge1 : 1 ≤ D_div := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro h0
    have hle0 : C_eps * (M : ℝ) ^ eps ≤ 0 := by
      have := Nat.le_ceil (C_eps * (M : ℝ) ^ eps)
      rw [show Nat.ceil (C_eps * (M : ℝ) ^ eps) = D_div from rfl, h0, Nat.cast_zero] at this
      exact this
    have hpos : 0 < C_eps * (M : ℝ) ^ eps := by positivity
    linarith
  have hdiv : ∀ n : ℕ, 1 ≤ n → n ≤ M → n.divisors.card ≤ D_div := by
    intro n hn1 hnM
    have h1 : (n.divisors.card : ℝ) ≤ C_eps * (n : ℝ) ^ eps := hCbd n hn1
    have h2 : C_eps * (n : ℝ) ^ eps ≤ C_eps * (M : ℝ) ^ eps := by
      have : (n : ℝ) ^ eps ≤ (M : ℝ) ^ eps :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hnM) heps.le
      exact mul_le_mul_of_nonneg_left this (by linarith)
    have h3 : (n.divisors.card : ℝ) ≤ (D_div : ℝ) := (h1.trans h2).trans (Nat.le_ceil _)
    exact_mod_cast h3
  have hinc := low_height_plane_incidence hX hV hD_ge1 hC hdiv
  have hD_upper : (D_div : ℝ) ≤ C_eps * (M : ℝ) ^ eps + 1 := by
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ C_eps * (M : ℝ) ^ eps)).le
  calc
    ((planePairs X V C).card : ℝ)
        ≤ 1000000 * (D_div : ℝ) ^ 2 * ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 3 *
          ((C.card : ℝ) ^ ((5 : ℝ) / 4) * (V : ℝ) ^ 2 +
           (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 3 / Real.sqrt (X : ℝ)) := hinc
    _ ≤ 1000000 * (C_eps * (M : ℝ) ^ eps + 1) ^ 2 * ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 3 *
          ((C.card : ℝ) ^ ((5 : ℝ) / 4) * (V : ℝ) ^ 2 +
           (C.card : ℝ) ^ ((3 : ℝ) / 2) * (V : ℝ) ^ 3 / Real.sqrt (X : ℝ)) := by
        gcongr

end B2LineConcentratedIncidence

end Maynard2019PrimesMissingDecimalDigit
