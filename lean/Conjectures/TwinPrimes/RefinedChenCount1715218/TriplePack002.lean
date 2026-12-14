import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveBoxes
import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchLayerGeometry

open Finset TwinSwitch.Sieve
open scoped Classical

namespace Chen1715.Triple

noncomputable def pascadiLevel (t : ℝ) : ℝ :=
  min (1 - t) ((2 + 3 * t) / 5)

noncomputable def liLevel (t : ℝ) : ℝ :=
  min ((1 + 3 * t) / 4) ((2 + 2 * t) / 5)

 
noncomputable def tripleLevel (t : ℝ) : ℝ :=
  if t ≤ 3 / 7 then pascadiLevel t else liLevel t

 
noncomputable def paidLevel (t : ℝ) : ℝ := tripleLevel t - 1 / 100000

theorem pascadi_caps {δ t D q r : ℝ} (hδ : 0 ≤ δ)
    (hD : D + 2 * δ ≤ pascadiLevel t) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hq' : q ≤ t - δ) (hr' : r ≤ D - t + δ) :
    ChenTriangle.TripleShape δ t q 0 r := by
  have h := le_min_iff.mp hD
  exact ⟨hq, le_rfl, hr, by linarith, by linarith, by linarith⟩

theorem li_caps {δ t D q r s : ℝ} (hδ : 0 ≤ δ)
    (hD : D + 2 * δ + 2 * s ≤ liLevel t) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hq' : q ≤ t - δ)
    (hr' : r ≤ D - t + δ) (hc : s + δ ≤ 1 - 2 * t) :
    AnalyticShape δ t q r s := by
  have h := le_min_iff.mp hD
  exact ⟨hq, hr, hs, by linarith, hc, by linarith, by linarith⟩

 
theorem split_two {P : Finset ℝ} {D L R : ℝ}
    (hP : ∀ x ∈ P, 0 ≤ x) (hros : RosserSupport P D)
    (hm : mass P ≤ D) (hL : 0 ≤ L) (hR : 0 ≤ R) (hcap : D ≤ L + R) :
    ∃ A B : Finset ℝ, A ∪ B = P ∧ Disjoint A B ∧ mass A ≤ L ∧ mass B ≤ R := by
  by_cases hleft : mass P ≤ L
  · exact ⟨P, ∅, by simp, by simp, hleft, by simpa using hR⟩
  obtain ⟨B, hB, hb, hb'⟩ :=
    exists_mass_in_Icc (sub_nonneg.mpr hm) hP (hros.gapBound hP)
      (show 0 ≤ mass P - L by linarith) (show mass P - L ≤ mass P by linarith)
  have hdis : Disjoint (P \ B) B := by
    rw [Finset.disjoint_left]
    exact fun _ ha hb => (Finset.mem_sdiff.mp ha).2 hb
  have hu : (P \ B) ∪ B = P := Finset.sdiff_union_of_subset hB
  have hsum : mass (P \ B) + mass B = mass P := by
    rw [← Finset.sum_union hdis, hu]
  exact ⟨P \ B, B, hu, hdis, by linarith, by linarith⟩

private theorem prod_pow {X : ℝ} (hX : 1 < X) {P : Finset ℕ}
    (hp : ∀ p ∈ P, 0 < p) :
    ((∏ p ∈ P, p : ℕ) : ℝ) = X ^ (∑ p ∈ P, primeExp X p) := by
  have hsum : (∑ p ∈ P, primeExp X p) * Real.log X =
      ∑ p ∈ P, Real.log (p : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact div_mul_cancel₀ _ (Real.log_pos hX).ne'
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hX), mul_comm (Real.log X), hsum,
    Real.exp_sum, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro p hmem
  exact (Real.exp_log (Nat.cast_pos.mpr (hp p hmem))).symm

 
theorem split_prime_two {X D₀ L R : ℝ} {D : ℕ} {P : Finset ℕ}
    (hX : 1 < X) (hD : 2 ≤ D) (hDa : (D : ℝ) ≤ X ^ D₀)
    (hP : ∀ p ∈ P, 0 < p) (hros : BuchstabSwitching.DPlus (D : ℝ) P)
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hcap : D₀ ≤ L + R) :
    ∃ A B : Finset ℕ, A ∪ B = P ∧ Disjoint A B ∧
      ((∏ p ∈ A, p : ℕ) : ℝ) ≤ X ^ L ∧ ((∏ p ∈ B, p : ℕ) : ℝ) ≤ X ^ R := by
  obtain ⟨hpos, hmass, hsup⟩ := prime_rosser_support hX hD hDa hP hros
  obtain ⟨A, B, hU, hdis, ha, hb⟩ := split_two hpos hsup hmass hL hR hcap
  let left := P.filter fun p => primeExp X p ∈ A
  let right := P.filter fun p => primeExp X p ∈ B
  have hdis' : Disjoint left right := by
    rw [Finset.disjoint_left] at hdis ⊢
    intro p hp hq
    exact hdis (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  have hU' : left ∪ right = P := by
    ext p
    simp only [left, right, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      have hm : primeExp X p ∈ A ∪ B := hU ▸ Finset.mem_image_of_mem _ h
      exact (Finset.mem_union.mp hm).imp (fun ha => ⟨h, ha⟩) (fun hb => ⟨h, hb⟩)
  have bound (S : Finset ℝ) (hS : S ⊆ P.image (primeExp X)) {K : ℝ}
      (hK : mass S ≤ K) :
      ((∏ p ∈ P.filter (fun p => primeExp X p ∈ S), p : ℕ) : ℝ) ≤ X ^ K := by
    let T := P.filter (fun p => primeExp X p ∈ S)
    have hposT : ∀ p ∈ T, 0 < p := fun p hp => hP p (Finset.mem_filter.mp hp).1
    have hST : T.image (primeExp X) = S := by
      ext x
      classical
      constructor
      · intro hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp hp).2
      · intro hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (hS hx)
        exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hx⟩, rfl⟩
    have hInj : Set.InjOn (primeExp X) (T : Set ℕ) :=
      (primeExp_strict hX).injOn.mono fun p hp => hposT p hp
    have hs : (∑ p ∈ T, primeExp X p) = mass S := by
      change (∑ p ∈ T, primeExp X p) = ∑ x ∈ S, x
      rw [← hST]
      exact (Finset.sum_image (f := fun x : ℝ => x) hInj).symm
    change ((∏ p ∈ T, p : ℕ) : ℝ) ≤ X ^ K
    rw [prod_pow hX hposT, hs]
    exact Real.rpow_le_rpow_of_exponent_le hX.le hK
  exact ⟨left, right, hU', hdis',
    bound A (fun x hx => hU ▸ Finset.mem_union_left _ hx) ha,
    bound B (fun x hx => hU ▸ Finset.mem_union_right _ hx) hb⟩

end Chen1715.Triple
