import Mathlib
import Conjectures.Goldbach.KcOmegaBeyondPb.AnalyticLocal
import Conjectures.Goldbach.KcOmegaBeyondPbClt.Common
import Conjectures.Goldbach.KcOmegaBeyondPb.SrBounds

/-!
# Sieve and `Sr` bounds on non-peak slices (`BadSliceTail`)

Uses `KcBeyondPb.Sieve` (`B_main`, `main_term`, `big`, `junk_le`) and `KcSieve.euler_bound`
together with `SrBounds` to bound both the prime count `∑_{h ∈ Bad} sliceCount b h (r-h) x`
and the theoretical sum `∑_{h ∈ Bad} tS P L2 r h` uniformly for `(P - η₀) L2 ≤ r ≤ C L2`.
-/

namespace KcBeyondPb

noncomputable section

open Finset Real KcBeyondPb.Sieve KcBeyondPbClt
open scoped BigOperators Classical

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s t : Finset α)
    {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s ∪ t, f a ≤ (∑ a ∈ s, f a) + ∑ a ∈ t, f a := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ a ∈ s ∩ t, f a := Finset.sum_nonneg fun a _ => hf a
  linarith

/-- Main-peak slice indices `1 ≤ h ≤ r` with `|(r - h) - P L2| ≤ 2 η₀ L2`. -/
def GoodSliceSet (b : ℤ) (η₀ : ℝ) (x r : ℕ) : Finset ℕ :=
  let P := KcSatheShift.Pb b
  let L2 := Real.log (Real.log (x : ℝ))
  (Finset.range (r + 1)).filter (fun h =>
    1 ≤ h ∧ ((P : ℝ) - 2 * η₀) * L2 ≤ ((r - h : ℕ) : ℝ) ∧
      ((r - h : ℕ) : ℝ) ≤ ((P : ℝ) + 2 * η₀) * L2)

/-- Non-peak slice indices in `0..r` (complement of `GoodSliceSet`). -/
def BadSliceSet (b : ℤ) (η₀ : ℝ) (x r : ℕ) : Finset ℕ :=
  let P := KcSatheShift.Pb b
  let L2 := Real.log (Real.log (x : ℝ))
  (Finset.range (r + 1)).filter (fun h =>
    ¬ (1 ≤ h ∧ ((P : ℝ) - 2 * η₀) * L2 ≤ ((r - h : ℕ) : ℝ) ∧
      ((r - h : ℕ) : ℝ) ≤ ((P : ℝ) + 2 * η₀) * L2))

lemma range_eq_good_union_bad (b : ℤ) (η₀ : ℝ) (x r : ℕ) :
    Finset.range (r + 1) = GoodSliceSet b η₀ x r ∪ BadSliceSet b η₀ x r := by
  ext h
  simp only [GoodSliceSet, BadSliceSet, Finset.mem_union, Finset.mem_filter]
  tauto

lemma disjoint_good_bad (b : ℤ) (η₀ : ℝ) (x r : ℕ) :
    Disjoint (GoodSliceSet b η₀ x r) (BadSliceSet b η₀ x r) := by
  rw [Finset.disjoint_left]
  intro h h1 h2
  exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

/-! ### 1. Combinatorial cover of any subset of slices by `Bset` -/

lemma sum_sliceCount_subset_le_Bset {b : ℤ} (hb : b ≠ 0) (x r : ℕ)
    (H : Finset ℕ) (hH : H ⊆ Finset.range (r + 1)) :
    ∑ h ∈ H, sliceCount b h (r - h) x ≤
      (b.natAbs + 1) + ∑ h ∈ H, ∑ d ∈ Dset b x, (Bset b x r h d).card := by
  set P := KcSatheShift.Pb b
  have hP_eq : KcBeyondPb.Sieve.Pb b = P := rfl
  have hPp : P.Prime := (KcBeyondPb.Sieve.Pb_mem b hb).1
  let S : ℕ → Finset ℕ := fun h =>
    (Finset.range (x + 1)).filter (fun p =>
      Nat.Prime p ∧ (KcSatheShift.shiftNat b p).factorization P = h ∧
        ArithmeticFunction.cardFactors (KcSatheShift.shiftNat b p) = h + (r - h) + 1)
  have hdisj : Set.PairwiseDisjoint (H : Set ℕ) S := by
    intro h1 _ h2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have e1 := (Finset.mem_filter.mp hp1).2.2.1
    have e2 := (Finset.mem_filter.mp hp2).2.2.1
    exact hne (e1.symm.trans e2)
  have hsum_eq : ∑ h ∈ H, sliceCount b h (r - h) x = (H.biUnion S).card := by
    rw [Finset.card_biUnion hdisj]; rfl
  rw [hsum_eq]
  have hsub : H.biUnion S ⊆ Finset.range (b.natAbs + 1) ∪
      (H ×ˢ Dset b x).biUnion (fun hd => Bset b x r hd.1 hd.2) := by
    intro p hp
    obtain ⟨h, hhH, hpS⟩ := Finset.mem_biUnion.mp hp
    have hhr : h ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hH hhH))
    obtain ⟨hpx, hpP, hfac, hΩ⟩ := Finset.mem_filter.mp hpS
    have hΩr : ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = r + 1 := by
      change ArithmeticFunction.cardFactors (KcSatheShift.shiftNat b p) = r + 1; omega
    have hpA : p ∈ Aset b x r := Finset.mem_filter.mpr ⟨hpx, hpP, hΩr⟩
    by_cases hpβ : p ≤ b.natAbs
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
    · apply Finset.mem_union_right
      have hβp : b.natAbs < p := not_le.mp hpβ
      have hn0 : Int.natAbs ((p : ℤ) - b) ≠ 0 := by omega
      have hPh_dvd : P ^ h ∣ Int.natAbs ((p : ℤ) - b) := by
        have := Nat.ordProj_dvd (Int.natAbs ((p : ℤ) - b)) P
        rwa [show (Int.natAbs ((p : ℤ) - b)).factorization P = h from hfac] at this
      set m := Int.natAbs ((p : ℤ) - b) / P ^ h
      have hnm : P ^ h * m = Int.natAbs ((p : ℤ) - b) := Nat.mul_div_cancel' hPh_dvd
      have hPm : ¬ P ∣ m := by
        intro hd
        have hd1 : P ^ (h + 1) ∣ Int.natAbs ((p : ℤ) - b) := by
          rw [← hnm, pow_succ]; exact mul_dvd_mul_left (P ^ h) hd
        have hle := (hPp.pow_dvd_iff_le_factorization hn0).mp hd1
        change (Int.natAbs ((p : ℤ) - b)).factorization P = h at hfac
        omega
      obtain ⟨d, e, hde, hesq⟩ := exists_sq_mul_squarefree m
      have hPd : ¬ P ∣ d := fun hd => hPm (by rw [← hde]; exact Dvd.dvd.mul_right (Dvd.dvd.pow hd two_ne_zero) e)
      have hn : Int.natAbs ((p : ℤ) - b) = (KcBeyondPb.Sieve.Pb b) ^ h * (d * d) * e := by
        rw [hP_eq, ← hnm, ← hde]; ring
      have hd0 : d ≠ 0 := by intro h0; rw [h0] at hn; simp at hn; omega
      have hpB : p ∈ Bset b x r h d := Finset.mem_filter.mpr ⟨hpA, hβp, e, hesq, hn⟩
      obtain ⟨-, e', -, -, hn', -, hnle', hncop', -⟩ := B_spec b hb x r h d p hd0 hpB
      refine Finset.mem_biUnion.mpr ⟨(h, d), Finset.mem_product.mpr ⟨hhH, ?_⟩, hpB⟩
      have hdn : d ∣ (KcBeyondPb.Sieve.Pb b) ^ h * (d * d) * e' :=
        Dvd.dvd.mul_right (Dvd.dvd.mul_left (Dvd.intro_left d rfl) _) e'
      have hne : (KcBeyondPb.Sieve.Pb b) ^ h * (d * d) * e' ≠ 0 := by rw [hn']; exact hn0
      have hdcop : Nat.Coprime d b.natAbs := Nat.Coprime.coprime_dvd_left hdn hncop'
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd0,
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdn).trans hnle'⟩, hdcop, ?_⟩
      intro q hq
      have hqP := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hqb : ¬ q ∣ b.natAbs := fun hqb =>
        hqP.one_lt.ne' (Nat.dvd_one.mp (hdcop ▸ Nat.dvd_gcd hqd hqb))
      have h2 := Pb_le b q hqP hqb
      rcases Nat.eq_or_lt_of_le h2 with h3 | h3
      · rw [← h3] at hqd; exact absurd hqd hPd
      · exact h3
  calc (H.biUnion S).card
      ≤ (Finset.range (b.natAbs + 1) ∪ (H ×ˢ Dset b x).biUnion (fun hd => Bset b x r hd.1 hd.2)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range (b.natAbs + 1)).card +
        ((H ×ˢ Dset b x).biUnion (fun hd => Bset b x r hd.1 hd.2)).card := Finset.card_union_le _ _
    _ ≤ (b.natAbs + 1) + ∑ hd ∈ H ×ˢ Dset b x, (Bset b x r hd.1 hd.2).card := by
        rw [Finset.card_range]; exact Nat.add_le_add_left Finset.card_biUnion_le _
    _ = _ := by rw [Finset.sum_product]

/-! ### 2. `tS` sum on `BadSliceSet` for small `2 * k < η₀ * L2` -/

lemma sum_tS_badSlice_le {b : ℤ} (hb : b ≠ 0) (hbe : Even b) {η₀ ε_lo ε_hi : ℝ}
    (hη₀ : 0 < η₀) {x r k : ℕ} (hL2pos : 0 < Real.log (Real.log (x : ℝ)))
    (hk_small : (2 * k : ℝ) < η₀ * Real.log (Real.log (x : ℝ)))
    (hsingle : ∀ j ≤ r, ((KcSatheShift.Pb b : ℝ) ^ r)⁻¹ *
      ((KcSatheShift.Pb b : ℝ) * Real.log (Real.log (x : ℝ))) ^ j / (j.factorial : ℝ) ≤
      (4 * η₀ / (KcSatheShift.Pb b : ℝ)) * Sr (KcSatheShift.Pb b) (Real.log (Real.log (x : ℝ))) r)
    (hlo : (∑ j ∈ (Finset.range (r + 1)).filter (fun j : ℕ =>
        (j : ℝ) < ((KcSatheShift.Pb b : ℝ) - 2 * η₀) * Real.log (Real.log (x : ℝ))),
      ((KcSatheShift.Pb b : ℝ) ^ r)⁻¹ *
        ((KcSatheShift.Pb b : ℝ) * Real.log (Real.log (x : ℝ))) ^ j / (j.factorial : ℝ)) ≤
      ε_lo * Sr (KcSatheShift.Pb b) (Real.log (Real.log (x : ℝ))) r)
    (hhi : (∑ j ∈ (Finset.range (r + 1)).filter (fun j : ℕ =>
        ((KcSatheShift.Pb b : ℝ) + η₀) * Real.log (Real.log (x : ℝ)) < (j : ℝ)),
      ((KcSatheShift.Pb b : ℝ) ^ r)⁻¹ *
        ((KcSatheShift.Pb b : ℝ) * Real.log (Real.log (x : ℝ))) ^ j / (j.factorial : ℝ)) ≤
      ε_hi * Sr (KcSatheShift.Pb b) (Real.log (Real.log (x : ℝ))) r) :
    ∑ h ∈ BadSliceSet b η₀ x r,
        (if h + 2 * k ≤ r then tS (KcSatheShift.Pb b) (Real.log (Real.log (x : ℝ))) (r - 2 * k) h else 0) ≤
      (KcSatheShift.Pb b : ℝ) ^ (2 * k) * gP b * (4 * η₀ / (KcSatheShift.Pb b : ℝ) + ε_lo + ε_hi) *
        Sr (KcSatheShift.Pb b) (Real.log (Real.log (x : ℝ))) r := by
  set P := KcSatheShift.Pb b
  set L2 := Real.log (Real.log (x : ℝ))
  have hP3 : 3 ≤ P := KcBeyondPb.Sieve.Pb_ge_three b hb hbe
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hg1 : 1 ≤ gP b := (gP_gt_one hb hbe).le
  have hterm_le : ∀ h : ℕ, h + 2 * k ≤ r →
      tS P L2 (r - 2 * k) h ≤ (P : ℝ) ^ (2 * k) * gP b *
        (((P : ℝ) ^ r)⁻¹ * ((P : ℝ) * L2) ^ (r - 2 * k - h) / ((r - 2 * k - h).factorial : ℝ)) := by
    intro h hle
    unfold tS
    have hw : (if h = 0 then (1 : ℝ) else ((P : ℝ) - 1) / ((P : ℝ) - 2)) ≤ gP b := by
      unfold gP at hg1 ⊢; split_ifs <;> linarith
    have hpow : ((P : ℝ) ^ h)⁻¹ * L2 ^ (r - 2 * k - h) =
        (P : ℝ) ^ (2 * k) * (((P : ℝ) ^ r)⁻¹ * ((P : ℝ) * L2) ^ (r - 2 * k - h)) := by
      rw [mul_pow]
      have hPr : (P : ℝ) ^ r = (P : ℝ) ^ h * (P : ℝ) ^ (2 * k) * (P : ℝ) ^ (r - 2 * k - h) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hPr]; field_simp [hPpos.ne']
    have hnn : 0 ≤ ((P : ℝ) ^ h)⁻¹ * L2 ^ (r - 2 * k - h) / ((r - 2 * k - h).factorial : ℝ) := by positivity
    calc (if h = 0 then 1 else ((P : ℝ) - 1) / ((P : ℝ) - 2)) * ((P : ℝ) ^ h)⁻¹ *
          L2 ^ (r - 2 * k - h) / ((r - 2 * k - h).factorial : ℝ)
        = (if h = 0 then 1 else ((P : ℝ) - 1) / ((P : ℝ) - 2)) *
            (((P : ℝ) ^ h)⁻¹ * L2 ^ (r - 2 * k - h) / ((r - 2 * k - h).factorial : ℝ)) := by ring
      _ ≤ gP b * (((P : ℝ) ^ h)⁻¹ * L2 ^ (r - 2 * k - h) / ((r - 2 * k - h).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hw hnn
      _ = _ := by
          have : (((P : ℝ) ^ h)⁻¹ * L2 ^ (r - 2 * k - h)) / ((r - 2 * k - h).factorial : ℝ) =
              ((P : ℝ) ^ (2 * k) * (((P : ℝ) ^ r)⁻¹ * ((P : ℝ) * L2) ^ (r - 2 * k - h))) /
                ((r - 2 * k - h).factorial : ℝ) := by rw [hpow]
          rw [this]; ring
  set B0 := (BadSliceSet b η₀ x r).filter (fun h => h = 0 ∧ h + 2 * k ≤ r)
  set Blo := (BadSliceSet b η₀ x r).filter (fun h => 1 ≤ h ∧ ((r - h : ℕ) : ℝ) < ((P : ℝ) - 2 * η₀) * L2 ∧ h + 2 * k ≤ r)
  set Bhi := (BadSliceSet b η₀ x r).filter (fun h => 1 ≤ h ∧ ((P : ℝ) + 2 * η₀) * L2 < ((r - h : ℕ) : ℝ) ∧ h + 2 * k ≤ r)
  let f : ℕ → ℝ := fun h => if h + 2 * k ≤ r then tS P L2 (r - 2 * k) h else 0
  have hf_nn : ∀ h, 0 ≤ f h := fun h => by
    dsimp only [f]; split_ifs; exact tS_nonneg P hP3 L2 hL2pos.le _ _; exact le_rfl
  have hsplit : ∑ h ∈ BadSliceSet b η₀ x r, f h ≤
      (∑ h ∈ B0, f h) + (∑ h ∈ Blo, f h) + (∑ h ∈ Bhi, f h) := by
    have hsub : (BadSliceSet b η₀ x r).filter (fun h => h + 2 * k ≤ r) ⊆ B0 ∪ (Blo ∪ Bhi) := by
      intro h hh
      obtain ⟨hbad, hle⟩ := Finset.mem_filter.mp hh
      have hnot := (Finset.mem_filter.mp hbad).2
      by_cases h0 : h = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbad, h0, hle⟩)
      · have h1 : 1 ≤ h := by omega
        by_cases hlo' : ((r - h : ℕ) : ℝ) < ((P : ℝ) - 2 * η₀) * L2
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbad, h1, hlo', hle⟩))
        · have hhi' : ((P : ℝ) + 2 * η₀) * L2 < ((r - h : ℕ) : ℝ) := by
            by_contra hc; exact hnot ⟨h1, not_lt.mp hlo', not_lt.mp hc⟩
          exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbad, h1, hhi', hle⟩))
    have hfilt : ∑ h ∈ BadSliceSet b η₀ x r, f h =
        ∑ h ∈ (BadSliceSet b η₀ x r).filter (fun h => h + 2 * k ≤ r), f h := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun h _ => ?_; dsimp only [f]; split_ifs <;> rfl
    rw [hfilt]
    have hsub_sum := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hsub fun a _ _ => hf_nn a
    have hu1 := sum_union_le_of_nonneg B0 (Blo ∪ Bhi) hf_nn
    have hu2 := sum_union_le_of_nonneg Blo Bhi hf_nn
    linarith only [hsub_sum, hu1, hu2]
  have hB0 : ∑ h ∈ B0, f h ≤ (P : ℝ) ^ (2 * k) * gP b * (4 * η₀ / (P : ℝ)) * Sr P L2 r := by
    by_cases h2kr : 2 * k ≤ r
    · have hsub0 : B0 ⊆ {0} := fun h hh => Finset.mem_singleton.mpr (Finset.mem_filter.mp hh).2.1
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub0 fun _ _ _ => hf_nn _).trans ?_
      rw [Finset.sum_singleton]; dsimp only [f]; rw [if_pos (by omega)]
      exact (hterm_le 0 (by omega)).trans (by
        have := mul_le_mul_of_nonneg_left (hsingle (r - 2 * k - 0) (by omega)) (by positivity : 0 ≤ (P : ℝ) ^ (2 * k) * gP b)
        linarith only [this])
    · have hemp : B0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun h hh => by
        have := (Finset.mem_filter.mp hh).2; omega
      rw [hemp, Finset.sum_empty]
      have := Sr_nonneg P hP3 L2 hL2pos.le r; positivity
  let termJ : ℕ → ℝ := fun j => ((P : ℝ) ^ r)⁻¹ * ((P : ℝ) * L2) ^ j / (j.factorial : ℝ)
  have hBlo : ∑ h ∈ Blo, f h ≤ (P : ℝ) ^ (2 * k) * gP b * ε_lo * Sr P L2 r := by
    have h1 : ∑ h ∈ Blo, f h ≤ (P : ℝ) ^ (2 * k) * gP b * ∑ h ∈ Blo, termJ (r - 2 * k - h) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun h hh => ?_
      have hle := (Finset.mem_filter.mp hh).2.2.2
      dsimp only [f]; rw [if_pos hle]; exact hterm_le h hle
    have h2 : ∑ h ∈ Blo, termJ (r - 2 * k - h) ≤
        ∑ j ∈ (Finset.range (r + 1)).filter (fun j : ℕ => (j : ℝ) < ((P : ℝ) - 2 * η₀) * L2), termJ j := by
      rw [← Finset.sum_image (f := termJ) (g := fun h => r - 2 * k - h) (by
        intro a ha b hb hab
        dsimp only at hab
        have := (Finset.mem_filter.mp ha).2.2.2; have := (Finset.mem_filter.mp hb).2.2.2; omega)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => by dsimp only [termJ]; positivity)
      intro j hj; obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hj
      have hh' := (Finset.mem_filter.mp hh).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      have hle' : ((r - 2 * k - h : ℕ) : ℝ) ≤ ((r - h : ℕ) : ℝ) := by exact_mod_cast (show r - 2 * k - h ≤ r - h by omega)
      linarith only [hle', hh'.2.1]
    exact h1.trans (by
      have := mul_le_mul_of_nonneg_left (h2.trans hlo) (by positivity : 0 ≤ (P : ℝ) ^ (2 * k) * gP b)
      linarith only [this])
  have hBhi : ∑ h ∈ Bhi, f h ≤ (P : ℝ) ^ (2 * k) * gP b * ε_hi * Sr P L2 r := by
    have h1 : ∑ h ∈ Bhi, f h ≤ (P : ℝ) ^ (2 * k) * gP b * ∑ h ∈ Bhi, termJ (r - 2 * k - h) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun h hh => ?_
      have hle := (Finset.mem_filter.mp hh).2.2.2
      dsimp only [f]; rw [if_pos hle]; exact hterm_le h hle
    have h2 : ∑ h ∈ Bhi, termJ (r - 2 * k - h) ≤
        ∑ j ∈ (Finset.range (r + 1)).filter (fun j : ℕ => ((P : ℝ) + η₀) * L2 < (j : ℝ)), termJ j := by
      rw [← Finset.sum_image (f := termJ) (g := fun h => r - 2 * k - h) (by
        intro a ha b hb hab
        dsimp only at hab
        have := (Finset.mem_filter.mp ha).2.2.2; have := (Finset.mem_filter.mp hb).2.2.2; omega)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => by dsimp only [termJ]; positivity)
      intro j hj; obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hj
      have hh' := (Finset.mem_filter.mp hh).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      have hsub : ((r - 2 * k - h : ℕ) : ℝ) = ((r - h : ℕ) : ℝ) - (2 * k : ℝ) := by
        have h1' : 2 * k ≤ r - h := by omega
        rw [show r - 2 * k - h = (r - h) - 2 * k by omega, Nat.cast_sub h1']; push_cast; ring
      linarith only [hsub, hh'.2.1, hk_small]
    exact h1.trans (by
      have := mul_le_mul_of_nonneg_left (h2.trans hhi) (by positivity : 0 ≤ (P : ℝ) ^ (2 * k) * gP b)
      linarith only [this])
  linarith only [hsplit, hB0, hBlo, hBhi]

/-! ### 3. Main theorem: uniform bound on non-peak slices for both `sliceCount` and `Sr` -/

private lemma badSlices_pt_bound {b : ℤ} (hb : b ≠ 0) (hbe : Even b) {K1 c C E_coef ρ : ℝ}
    (hK1 : 0 < K1) (hc : 1 ≤ c)
    (hH : ∀ k a Y : ℕ, 1 ≤ a → Nat.Coprime a b.natAbs →
      ((Nf b a (k + 1) Y).card : ℝ) ≤ K1 * CentralSelberg.singular a * (Y : ℝ) /
        (Real.log ((Y : ℝ) + 16)) ^ 2 * (Real.log (Real.log ((Y : ℝ) + 16)) + c) ^ k /
          (k.factorial : ℝ))
    (hEcoef_def : E_coef = 8 * K1 * Real.exp ((c + 1) * C))
    (hρ_def : ρ = (KcSatheShift.Pb b : ℝ) / ((KcSatheShift.Pb b : ℝ) - 1))
    {x r h d T : ℕ} (hT_eq : T = Nat.sqrt (Nat.sqrt x)) (hxβ : b.natAbs + 16 ≤ x)
    (hL2pos : 0 < Real.log (Real.log (x : ℝ)))
    (hrC : (r : ℝ) ≤ C * Real.log (Real.log (x : ℝ)))
    (hT0 : (0 : ℝ) < (T : ℝ)) (hd : d ∈ Dset b x) :
    ((Bset b x r h d).card : ℝ) ≤
      (E_coef * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2)) * (ρ ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) *
        (if h + 2 * ArithmeticFunction.cardFactors d ≤ r then
          tS (KcSatheShift.Pb b) (Real.log (Real.log (x : ℝ))) (r - 2 * ArithmeticFunction.cardFactors d) h else 0) +
      (if d ≤ T then (1 : ℝ) else 0) +
      ((x + b.natAbs : ℕ) : ℝ) * ((KcSatheShift.Pb b : ℝ) ^ r / (T : ℝ)) * (1 / (d : ℝ)) := by
  set P := KcSatheShift.Pb b
  set L := Real.log (x : ℝ)
  set L2 := Real.log L
  have hP3 : 3 ≤ P := KcBeyondPb.Sieve.Pb_ge_three b hb hbe
  have hPp : P.Prime := (KcBeyondPb.Sieve.Pb_mem b hb).1
  have hP3r : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP3
  have hρ0 : 0 ≤ ρ := by rw [hρ_def]; exact div_nonneg (by linarith) (by linarith)
  have hE0 : 0 ≤ E_coef * ((x : ℝ) / L ^ 2) := by rw [hEcoef_def]; positivity
  obtain ⟨hdI, hdc, hdP⟩ := Finset.mem_filter.mp hd
  have hd1 := (Finset.mem_Icc.mp hdI).1
  have hd0 : d ≠ 0 := by omega
  have hdr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hU1 : 0 ≤ (E_coef * ((x : ℝ) / L ^ 2)) * (ρ ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) *
      (if h + 2 * ArithmeticFunction.cardFactors d ≤ r then
        tS P L2 (r - 2 * ArithmeticFunction.cardFactors d) h else 0) := by
    refine mul_nonneg (mul_nonneg hE0 (by positivity)) ?_
    split_ifs; exact tS_nonneg P hP3 L2 hL2pos.le _ _; exact le_rfl
  have hU2 : (0 : ℝ) ≤ (if d ≤ T then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hU3 : 0 ≤ ((x + b.natAbs : ℕ) : ℝ) * ((P : ℝ) ^ r / (T : ℝ)) * (1 / (d : ℝ)) := by positivity
  by_cases hTd : d * P ^ r ≤ T
  · have hdT : d ≤ T := le_trans (Nat.le_mul_of_pos_right d (pow_pos hPp.pos r)) hTd
    by_cases hle : h + 2 * ArithmeticFunction.cardFactors d ≤ r
    · have h1 : ((Bset b x r h d).card : ℝ) ≤
          ((Nf b (P ^ h * (d * d)) (r - h - 2 * ArithmeticFunction.cardFactors d + 1)
            ((x + b.natAbs) / (P ^ h * (d * d)))).card : ℝ) := by
        exact_mod_cast B_main b hb x r h d hd0 hle
      have h2 := main_term b hb hbe K1 c C hK1 hc hH x r h d hxβ hL2pos hrC hd0 hdc hdP (hT_eq ▸ hTd) hle
      change ((Nf b (P ^ h * (d * d)) (r - h - 2 * ArithmeticFunction.cardFactors d + 1)
          ((x + b.natAbs) / (P ^ h * (d * d)))).card : ℝ) ≤
        8 * K1 * Real.exp ((c + 1) * C) * ((x : ℝ) / L ^ 2) *
          ((((P : ℝ) / ((P : ℝ) - 1)) ^ (ArithmeticFunction.cardFactors d)) / (d : ℝ) ^ 2) *
          tS P L2 (r - 2 * ArithmeticFunction.cardFactors d) h at h2
      rw [if_pos hle, hEcoef_def, hρ_def]
      linarith only [h1, h2, hU2, hU3]
    · have h1 : ((Bset b x r h d).card : ℝ) ≤ 1 := by
        exact_mod_cast B_one b hb x r h d hd0 (not_le.mp hle)
      rw [if_pos hdT]; linarith only [h1, hU1, hU3]
  · have h3 : ((Bset b x r h d).card : ℝ) ≤ ((x + b.natAbs : ℕ) : ℝ) / ((d * d : ℕ) : ℝ) :=
      le_trans (by exact_mod_cast B_triv b hb x r h d hd0) Nat.cast_div_le
    have hTd' : (T : ℝ) < (d : ℝ) * (P : ℝ) ^ r := by exact_mod_cast (not_le.mp hTd)
    have h5 : 1 / (d : ℝ) ≤ (P : ℝ) ^ r / (T : ℝ) := by rw [div_le_div_iff₀ hdr hT0]; linarith only [hTd']
    have h6 : ((x + b.natAbs : ℕ) : ℝ) / ((d * d : ℕ) : ℝ) =
        ((x + b.natAbs : ℕ) : ℝ) * (1 / (d : ℝ)) * (1 / (d : ℝ)) := by push_cast; field_simp
    have h7 : ((x + b.natAbs : ℕ) : ℝ) * (1 / (d : ℝ)) * (1 / (d : ℝ)) ≤
        ((x + b.natAbs : ℕ) : ℝ) * ((P : ℝ) ^ r / (T : ℝ)) * (1 / (d : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)) (by positivity)
    linarith only [h3, h6, h7, hU1, hU2]

private lemma badSlices_main_dsum {b : ℤ} (hb : b ≠ 0) (hbe : Even b)
    {η₀ ε₁ ε_t E_coef M Mθ θ K_sv ρ : ℝ}
    (hη₀ : 0 < η₀) (hε₁ : 0 < ε₁) (hεt : 0 < ε_t) (hEcoef : 0 < E_coef)
    (hM : 0 < M) (hMθ : 0 < Mθ) (hθ_gt1 : 1 < θ) (hρ0 : 0 ≤ ρ)
    (hKsv_def : K_sv = E_coef * M * gP b * (4 / (KcSatheShift.Pb b : ℝ)))
    (hεt_le : ε_t ≤ ε₁ / (8 * E_coef * M * gP b))
    {x r : ℕ} (hL2pos : 0 < Real.log (Real.log (x : ℝ)))
    (hsingle : ∀ j ≤ r, ((KcSatheShift.Pb b : ℝ) ^ r)⁻¹ *
      ((KcSatheShift.Pb b : ℝ) * Real.log (Real.log (x : ℝ))) ^ j / (j.factorial : ℝ) ≤
      (4 * η₀ / (KcSatheShift.Pb b : ℝ)) * Sr (KcSatheShift.Pb b) (Real.log (Real.log (x : ℝ))) r)
    (hlo : (∑ j ∈ (Finset.range (r + 1)).filter (fun j : ℕ =>
        (j : ℝ) < ((KcSatheShift.Pb b : ℝ) - 2 * η₀) * Real.log (Real.log (x : ℝ))),
      ((KcSatheShift.Pb b : ℝ) ^ r)⁻¹ *
        ((KcSatheShift.Pb b : ℝ) * Real.log (Real.log (x : ℝ))) ^ j / (j.factorial : ℝ)) ≤
      ε_t * Sr (KcSatheShift.Pb b) (Real.log (Real.log (x : ℝ))) r)
    (hhi : (∑ j ∈ (Finset.range (r + 1)).filter (fun j : ℕ =>
        ((KcSatheShift.Pb b : ℝ) + η₀) * Real.log (Real.log (x : ℝ)) < (j : ℝ)),
      ((KcSatheShift.Pb b : ℝ) ^ r)⁻¹ *
        ((KcSatheShift.Pb b : ℝ) * Real.log (Real.log (x : ℝ))) ^ j / (j.factorial : ℝ)) ≤
      ε_t * Sr (KcSatheShift.Pb b) (Real.log (Real.log (x : ℝ))) r)
    (hMsum : ∑ d ∈ Dset b x, (ρ * (KcSatheShift.Pb b : ℝ) ^ 2) ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2 ≤ M)
    (hMθsum : ∑ d ∈ Dset b x, (θ * (ρ * (KcSatheShift.Pb b : ℝ) ^ 2)) ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2 ≤ Mθ)
    (hθ_small : E_coef * Mθ * θ ^ (-(η₀ * Real.log (Real.log (x : ℝ)) / 2)) ≤ ε₁ / 4) :
    ∑ d ∈ Dset b x, (E_coef * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2)) *
        (ρ ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) *
        ∑ h ∈ BadSliceSet b η₀ x r,
          (if h + 2 * ArithmeticFunction.cardFactors d ≤ r then
            tS (KcSatheShift.Pb b) (Real.log (Real.log (x : ℝ))) (r - 2 * ArithmeticFunction.cardFactors d) h else 0) ≤
      (K_sv * η₀ + ε₁ / 2) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) *
        Sr (KcSatheShift.Pb b) (Real.log (Real.log (x : ℝ))) r := by
  set P := KcSatheShift.Pb b
  set L := Real.log (x : ℝ)
  set L2 := Real.log L
  set E : ℝ := E_coef * ((x : ℝ) / L ^ 2)
  have hP3 : 3 ≤ P := KcBeyondPb.Sieve.Pb_ge_three b hb hbe
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hgP_pos : 0 < gP b := gP_pos hb hbe
  have hSr_nn : 0 ≤ Sr P L2 r := Sr_nonneg P hP3 L2 hL2pos.le r
  have hE0 : 0 ≤ E := by dsimp only [E]; positivity
  set D_sm := (Dset b x).filter (fun d => (2 * ArithmeticFunction.cardFactors d : ℝ) < η₀ * L2)
  set D_lg := (Dset b x).filter (fun d => η₀ * L2 ≤ (2 * ArithmeticFunction.cardFactors d : ℝ))
  have hsplitD : (∑ d ∈ Dset b x, E * (ρ ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) *
        ∑ h ∈ BadSliceSet b η₀ x r,
          (if h + 2 * ArithmeticFunction.cardFactors d ≤ r then
            tS P L2 (r - 2 * ArithmeticFunction.cardFactors d) h else 0)) =
      (∑ d ∈ D_sm, E * (ρ ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) *
        ∑ h ∈ BadSliceSet b η₀ x r,
          (if h + 2 * ArithmeticFunction.cardFactors d ≤ r then
            tS P L2 (r - 2 * ArithmeticFunction.cardFactors d) h else 0)) +
      (∑ d ∈ D_lg, E * (ρ ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) *
        ∑ h ∈ BadSliceSet b η₀ x r,
          (if h + 2 * ArithmeticFunction.cardFactors d ≤ r then
            tS P L2 (r - 2 * ArithmeticFunction.cardFactors d) h else 0)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Dset b x)
      (fun d => (2 * ArithmeticFunction.cardFactors d : ℝ) < η₀ * L2)]
    congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d; simp [D_lg, not_lt]
  rw [hsplitD]
  have hsm : ∑ d ∈ D_sm, E * (ρ ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) *
        ∑ h ∈ BadSliceSet b η₀ x r,
          (if h + 2 * ArithmeticFunction.cardFactors d ≤ r then
            tS P L2 (r - 2 * ArithmeticFunction.cardFactors d) h else 0) ≤
      (K_sv * η₀ + ε₁ / 4) * ((x : ℝ) / L ^ 2) * Sr P L2 r := by
    have hper : ∀ d ∈ D_sm, E * (ρ ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) *
          ∑ h ∈ BadSliceSet b η₀ x r,
            (if h + 2 * ArithmeticFunction.cardFactors d ≤ r then
              tS P L2 (r - 2 * ArithmeticFunction.cardFactors d) h else 0) ≤
        E * (gP b * (4 * η₀ / (P : ℝ) + ε_t + ε_t)) * Sr P L2 r *
          ((ρ * (P : ℝ) ^ 2) ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) := by
      intro d hd
      have hlt := (Finset.mem_filter.mp hd).2
      have h1 := sum_tS_badSlice_le hb hbe hη₀ hL2pos hlt hsingle hlo hhi
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ E * (ρ ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) by positivity)
      refine h2.trans_eq ?_; rw [mul_pow, ← pow_mul]; ring
    have hsum1 : ∑ d ∈ D_sm, E * (ρ ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) *
          ∑ h ∈ BadSliceSet b η₀ x r,
            (if h + 2 * ArithmeticFunction.cardFactors d ≤ r then
              tS P L2 (r - 2 * ArithmeticFunction.cardFactors d) h else 0) ≤
        E * (gP b * (4 * η₀ / (P : ℝ) + ε_t + ε_t)) * Sr P L2 r * M := by
      have hM' : ∑ d ∈ D_sm, (ρ * (P : ℝ) ^ 2) ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2 ≤ M :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans hMsum
      calc _ ≤ ∑ d ∈ D_sm, E * (gP b * (4 * η₀ / (P : ℝ) + ε_t + ε_t)) * Sr P L2 r *
              ((ρ * (P : ℝ) ^ 2) ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) := Finset.sum_le_sum hper
        _ = E * (gP b * (4 * η₀ / (P : ℝ) + ε_t + ε_t)) * Sr P L2 r *
              ∑ d ∈ D_sm, (ρ * (P : ℝ) ^ 2) ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hM' (by positivity)
    have hcoef : E_coef * M * (gP b * (4 * η₀ / (P : ℝ) + ε_t + ε_t)) ≤ K_sv * η₀ + ε₁ / 4 := by
      have h2 : E_coef * M * gP b * (ε_t + ε_t) ≤ ε₁ / 4 := by
        have := (le_div_iff₀ (show 0 < 8 * E_coef * M * gP b by positivity)).mp hεt_le
        linarith
      rw [hKsv_def]
      linarith only [h2, show E_coef * M * (gP b * (4 * η₀ / (P : ℝ) + ε_t + ε_t)) =
        E_coef * M * gP b * (4 / (P : ℝ)) * η₀ + E_coef * M * gP b * (ε_t + ε_t) by ring]
    have hrew : E * (gP b * (4 * η₀ / (P : ℝ) + ε_t + ε_t)) * Sr P L2 r * M =
        (E_coef * M * (gP b * (4 * η₀ / (P : ℝ) + ε_t + ε_t))) * ((x : ℝ) / L ^ 2) * Sr P L2 r := by
      dsimp only [E]; ring
    rw [hrew] at hsum1
    exact hsum1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) hSr_nn)
  have hlg : ∑ d ∈ D_lg, E * (ρ ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) *
        ∑ h ∈ BadSliceSet b η₀ x r,
          (if h + 2 * ArithmeticFunction.cardFactors d ≤ r then
            tS P L2 (r - 2 * ArithmeticFunction.cardFactors d) h else 0) ≤
      (ε₁ / 4) * ((x : ℝ) / L ^ 2) * Sr P L2 r := by
    have hper : ∀ d ∈ D_lg, E * (ρ ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) *
          ∑ h ∈ BadSliceSet b η₀ x r,
            (if h + 2 * ArithmeticFunction.cardFactors d ≤ r then
              tS P L2 (r - 2 * ArithmeticFunction.cardFactors d) h else 0) ≤
        E * θ ^ (-(η₀ * L2 / 2)) * Sr P L2 r *
          ((θ * (ρ * (P : ℝ) ^ 2)) ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) := by
      intro d hd
      have hge : η₀ * L2 ≤ (2 * ArithmeticFunction.cardFactors d : ℝ) := (Finset.mem_filter.mp hd).2
      have hsub_r : BadSliceSet b η₀ x r ⊆ Finset.range (r + 2) :=
        (Finset.filter_subset _ _).trans (Finset.range_mono (by omega))
      have h1 : ∑ h ∈ BadSliceSet b η₀ x r,
          (if h + 2 * ArithmeticFunction.cardFactors d ≤ r then
            tS P L2 (r - 2 * ArithmeticFunction.cardFactors d) h else 0) ≤
          (P : ℝ) ^ (2 * ArithmeticFunction.cardFactors d) * Sr P L2 r :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_r fun _ _ _ => by
          split_ifs; exact tS_nonneg P hP3 L2 hL2pos.le _ _; exact le_rfl).trans
            (sum_h P hP3 L2 hL2pos.le r (2 * ArithmeticFunction.cardFactors d))
      have hθpow : (1 : ℝ) ≤ θ ^ (-(η₀ * L2 / 2)) * θ ^ (ArithmeticFunction.cardFactors d) := by
        rw [← Real.rpow_natCast θ, ← Real.rpow_add (by linarith)]
        exact Real.one_le_rpow hθ_gt1.le (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ E * (ρ ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) by positivity)
      have h3 := le_mul_of_one_le_right
        (show 0 ≤ E * (ρ ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) *
          ((P : ℝ) ^ (2 * ArithmeticFunction.cardFactors d) * Sr P L2 r) by positivity) hθpow
      refine (h2.trans h3).trans_eq ?_; rw [mul_pow, mul_pow, ← pow_mul]; ring
    have hsum1 : ∑ d ∈ D_lg, E * (ρ ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) *
          ∑ h ∈ BadSliceSet b η₀ x r,
            (if h + 2 * ArithmeticFunction.cardFactors d ≤ r then
              tS P L2 (r - 2 * ArithmeticFunction.cardFactors d) h else 0) ≤
        E * θ ^ (-(η₀ * L2 / 2)) * Sr P L2 r * Mθ := by
      have hM' : ∑ d ∈ D_lg, (θ * (ρ * (P : ℝ) ^ 2)) ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2 ≤ Mθ :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans hMθsum
      calc _ ≤ ∑ d ∈ D_lg, E * θ ^ (-(η₀ * L2 / 2)) * Sr P L2 r *
              ((θ * (ρ * (P : ℝ) ^ 2)) ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) := Finset.sum_le_sum hper
        _ = E * θ ^ (-(η₀ * L2 / 2)) * Sr P L2 r *
              ∑ d ∈ D_lg, (θ * (ρ * (P : ℝ) ^ 2)) ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hM' (by positivity)
    have hrew : E * θ ^ (-(η₀ * L2 / 2)) * Sr P L2 r * Mθ =
        (E_coef * Mθ * θ ^ (-(η₀ * L2 / 2))) * ((x : ℝ) / L ^ 2) * Sr P L2 r := by dsimp only [E]; ring
    rw [hrew] at hsum1
    exact hsum1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθ_small (by positivity)) hSr_nn)
  linarith only [hsm, hlg]

private lemma badSlices_sieve_tail {b : ℤ} (hb : b ≠ 0) (hbe : Even b)
    {K1 c C η₀ ε₁ ε_t E_coef M Mθ θ K_sv ρ : ℝ}
    (hC : 1 ≤ C) (hK1 : 0 < K1) (hc : 1 ≤ c)
    (hH : ∀ k a Y : ℕ, 1 ≤ a → Nat.Coprime a b.natAbs →
      ((Nf b a (k + 1) Y).card : ℝ) ≤ K1 * CentralSelberg.singular a * (Y : ℝ) /
        (Real.log ((Y : ℝ) + 16)) ^ 2 * (Real.log (Real.log ((Y : ℝ) + 16)) + c) ^ k /
          (k.factorial : ℝ))
    (hη₀ : 0 < η₀) (hε₁ : 0 < ε₁) (hεt : 0 < ε_t) (hEcoef : 0 < E_coef)
    (hEcoef_def : E_coef = 8 * K1 * Real.exp ((c + 1) * C))
    (hρ_def : ρ = (KcSatheShift.Pb b : ℝ) / ((KcSatheShift.Pb b : ℝ) - 1))
    (hρ0 : 0 ≤ ρ) (hM : 0 < M) (hMθ : 0 < Mθ) (hθ_gt1 : 1 < θ)
    (hKsv_def : K_sv = E_coef * M * gP b * (4 / (KcSatheShift.Pb b : ℝ)))
    (hεt_le : ε_t ≤ ε₁ / (8 * E_coef * M * gP b))
    {x r : ℕ} (hxβ : b.natAbs + 16 ≤ x) (hr1 : 1 ≤ r)
    (hL1 : 1 < Real.log (x : ℝ)) (hL2pos : 0 < Real.log (Real.log (x : ℝ)))
    (hL2_θ : (2 / (η₀ * Real.log θ)) * Real.log (4 * E_coef * Mθ / ε₁ + 1) ≤ Real.log (Real.log (x : ℝ)))
    (hL2_12 : 12 / ε₁ ≤ Real.log (Real.log (x : ℝ)))
    (hrC : (r : ℝ) ≤ C * Real.log (Real.log (x : ℝ)))
    (hBIG : 8 * ((b.natAbs : ℝ) + 1) * (C + 2) * (Real.log (x : ℝ)) ^ 4 * ((KcSatheShift.Pb b : ℝ) ^ r) ^ 2 ≤
      ((Nat.sqrt (Nat.sqrt x) : ℕ) : ℝ))
    (hsingle : ∀ j ≤ r, ((KcSatheShift.Pb b : ℝ) ^ r)⁻¹ *
      ((KcSatheShift.Pb b : ℝ) * Real.log (Real.log (x : ℝ))) ^ j / (j.factorial : ℝ) ≤
      (4 * η₀ / (KcSatheShift.Pb b : ℝ)) * Sr (KcSatheShift.Pb b) (Real.log (Real.log (x : ℝ))) r)
    (hlo : (∑ j ∈ (Finset.range (r + 1)).filter (fun j : ℕ =>
        (j : ℝ) < ((KcSatheShift.Pb b : ℝ) - 2 * η₀) * Real.log (Real.log (x : ℝ))),
      ((KcSatheShift.Pb b : ℝ) ^ r)⁻¹ *
        ((KcSatheShift.Pb b : ℝ) * Real.log (Real.log (x : ℝ))) ^ j / (j.factorial : ℝ)) ≤
      ε_t * Sr (KcSatheShift.Pb b) (Real.log (Real.log (x : ℝ))) r)
    (hhi : (∑ j ∈ (Finset.range (r + 1)).filter (fun j : ℕ =>
        ((KcSatheShift.Pb b : ℝ) + η₀) * Real.log (Real.log (x : ℝ)) < (j : ℝ)),
      ((KcSatheShift.Pb b : ℝ) ^ r)⁻¹ *
        ((KcSatheShift.Pb b : ℝ) * Real.log (Real.log (x : ℝ))) ^ j / (j.factorial : ℝ)) ≤
      ε_t * Sr (KcSatheShift.Pb b) (Real.log (Real.log (x : ℝ))) r)
    (hMsum : ∑ d ∈ Dset b x, (ρ * (KcSatheShift.Pb b : ℝ) ^ 2) ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2 ≤ M)
    (hMθsum : ∑ d ∈ Dset b x, (θ * (ρ * (KcSatheShift.Pb b : ℝ) ^ 2)) ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2 ≤ Mθ) :
    (∑ h ∈ BadSliceSet b η₀ x r, (sliceCount b h (r - h) x : ℝ)) ≤
      (K_sv * η₀ + ε₁) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) *
        Sr (KcSatheShift.Pb b) (Real.log (Real.log (x : ℝ))) r := by
  set P := KcSatheShift.Pb b
  set L : ℝ := Real.log (x : ℝ)
  set L2 : ℝ := Real.log L
  have hP3 : 3 ≤ P := KcBeyondPb.Sieve.Pb_ge_three b hb hbe
  have hP3r : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP3
  have hLpos : 0 < L := by linarith only [hL1]
  have hxr : (16 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 16 ≤ x by omega)
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith only [hxr]
  have hβx : (b.natAbs : ℝ) + 16 ≤ (x : ℝ) := by exact_mod_cast hxβ
  have hPr1 : (1 : ℝ) ≤ (P : ℝ) ^ r := one_le_pow₀ (by linarith only [hP3r])
  set T : ℕ := Nat.sqrt (Nat.sqrt x)
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by
    have hL4 : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ hL1.le
    have hPr2 : (1 : ℝ) ≤ ((P : ℝ) ^ r) ^ 2 := one_le_pow₀ hPr1
    have h8 : (8 : ℝ) ≤ 8 * ((b.natAbs : ℝ) + 1) * (C + 2) := by
      have : (0 : ℝ) ≤ (b.natAbs : ℝ) := Nat.cast_nonneg _; nlinarith
    calc (1 : ℝ) ≤ 8 * ((b.natAbs : ℝ) + 1) * (C + 2) := by linarith
      _ ≤ 8 * ((b.natAbs : ℝ) + 1) * (C + 2) * L ^ 4 := le_mul_of_one_le_right (by linarith) hL4
      _ ≤ 8 * ((b.natAbs : ℝ) + 1) * (C + 2) * L ^ 4 * ((P : ℝ) ^ r) ^ 2 := le_mul_of_one_le_right (by positivity) hPr2
      _ ≤ (T : ℝ) := hBIG
  have hT0 : (0 : ℝ) < (T : ℝ) := by linarith only [hT1]
  have hT4 : (T : ℝ) ^ 4 ≤ (x : ℝ) := by
    have h4 : T ^ 4 ≤ x := by
      calc T ^ 4 = (T ^ 2) ^ 2 := by ring
        _ ≤ (Nat.sqrt x) ^ 2 := Nat.pow_le_pow_left (Nat.sqrt_le' (Nat.sqrt x)) 2
        _ ≤ x := Nat.sqrt_le' x
    exact_mod_cast h4
  set E : ℝ := E_coef * ((x : ℝ) / L ^ 2)
  have hcov : (∑ h ∈ BadSliceSet b η₀ x r, (sliceCount b h (r - h) x : ℝ)) ≤
      ((b.natAbs : ℝ) + 1) +
      ∑ h ∈ BadSliceSet b η₀ x r, ∑ d ∈ Dset b x, ((Bset b x r h d).card : ℝ) := by
    exact_mod_cast sum_sliceCount_subset_le_Bset hb x r (BadSliceSet b η₀ x r) (Finset.filter_subset _ _)
  have hpt : ∀ h ∈ BadSliceSet b η₀ x r, ∀ d ∈ Dset b x, ((Bset b x r h d).card : ℝ) ≤
      E * (ρ ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) *
        (if h + 2 * ArithmeticFunction.cardFactors d ≤ r then
          tS P L2 (r - 2 * ArithmeticFunction.cardFactors d) h else 0) +
      (if d ≤ T then (1 : ℝ) else 0) +
      ((x + b.natAbs : ℕ) : ℝ) * ((P : ℝ) ^ r / (T : ℝ)) * (1 / (d : ℝ)) :=
    fun _ _ _ hd => badSlices_pt_bound hb hbe hK1 hc hH hEcoef_def hρ_def rfl hxβ hL2pos hrC hT0 hd
  have hDsub : Dset b x ⊆ Finset.Icc 1 (x + b.natAbs) := Finset.filter_subset _ _
  have hlogθ : 0 < Real.log θ := Real.log_pos hθ_gt1
  have hθ_small : E_coef * Mθ * θ ^ (-(η₀ * L2 / 2)) ≤ ε₁ / 4 := by
    have h2 : Real.log (4 * E_coef * Mθ / ε₁ + 1) ≤ (η₀ * L2 / 2) * Real.log θ := by
      have := mul_le_mul_of_nonneg_left hL2_θ (show 0 ≤ η₀ * Real.log θ / 2 by positivity)
      have he : η₀ * Real.log θ / 2 * (2 / (η₀ * Real.log θ) * Real.log (4 * E_coef * Mθ / ε₁ + 1)) =
          Real.log (4 * E_coef * Mθ / ε₁ + 1) := by field_simp
      linarith
    have h3 : 4 * E_coef * Mθ / ε₁ + 1 ≤ θ ^ (η₀ * L2 / 2) := by
      rw [Real.rpow_def_of_pos (by linarith)]
      exact (Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr (by linarith))
    have h4 : θ ^ (-(η₀ * L2 / 2)) ≤ ε₁ / (4 * E_coef * Mθ) := by
      rw [Real.rpow_neg (by linarith)]
      have : (4 * E_coef * Mθ / ε₁ + 1)⁻¹ ≤ ε₁ / (4 * E_coef * Mθ) := by
        rw [show ε₁ / (4 * E_coef * Mθ) = (4 * E_coef * Mθ / ε₁)⁻¹ by field_simp]
        exact inv_anti₀ (by positivity) (by linarith)
      exact (inv_anti₀ (by positivity) h3).trans this
    calc E_coef * Mθ * θ ^ (-(η₀ * L2 / 2))
        ≤ E_coef * Mθ * (ε₁ / (4 * E_coef * Mθ)) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = ε₁ / 4 := by field_simp
  have hmain_d := badSlices_main_dsum hb hbe hη₀ hε₁ hεt hEcoef hM hMθ hθ_gt1 hρ0 hKsv_def
    hεt_le hL2pos hsingle hlo hhi hMsum hMθsum hθ_small
  have hcard_bad : ((BadSliceSet b η₀ x r).card : ℝ) ≤ (r : ℝ) + 2 := by
    have h1 : (BadSliceSet b η₀ x r).card ≤ r + 1 := (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    have h2 : ((BadSliceSet b η₀ x r).card : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hsum_all : ∑ h ∈ BadSliceSet b η₀ x r, ∑ d ∈ Dset b x, ((Bset b x r h d).card : ℝ) ≤
      (K_sv * η₀ + ε₁ / 2) * ((x : ℝ) / L ^ 2) * Sr P L2 r +
      ((r : ℝ) + 2) * (T : ℝ) +
      ((r : ℝ) + 2) * ((x + b.natAbs : ℕ) : ℝ) * ((P : ℝ) ^ r / (T : ℝ)) *
        (1 + Real.log ((x + b.natAbs : ℕ) : ℝ)) := by
    have h1 := Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun d hd => hpt h hh d hd
    have h2 : ∑ h ∈ BadSliceSet b η₀ x r, ∑ d ∈ Dset b x,
          (E * (ρ ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) *
            (if h + 2 * ArithmeticFunction.cardFactors d ≤ r then
              tS P L2 (r - 2 * ArithmeticFunction.cardFactors d) h else 0) +
          (if d ≤ T then (1 : ℝ) else 0) +
          ((x + b.natAbs : ℕ) : ℝ) * ((P : ℝ) ^ r / (T : ℝ)) * (1 / (d : ℝ))) =
        (∑ d ∈ Dset b x, E * (ρ ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) *
            ∑ h ∈ BadSliceSet b η₀ x r,
              (if h + 2 * ArithmeticFunction.cardFactors d ≤ r then
                tS P L2 (r - 2 * ArithmeticFunction.cardFactors d) h else 0)) +
        ((BadSliceSet b η₀ x r).card : ℝ) * ∑ d ∈ Dset b x, (if d ≤ T then (1 : ℝ) else 0) +
        ((BadSliceSet b η₀ x r).card : ℝ) *
          (((x + b.natAbs : ℕ) : ℝ) * ((P : ℝ) ^ r / (T : ℝ)) * ∑ d ∈ Dset b x, (1 / (d : ℝ))) := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hcnt := cnt_le (Dset b x) (x + b.natAbs) T hDsub
    have hharm := harm_le (Dset b x) (x + b.natAbs) hDsub
    have hN1 : (1 : ℝ) ≤ ((x + b.natAbs : ℕ) : ℝ) := by push_cast; linarith
    have hlogN0 : 0 ≤ Real.log ((x + b.natAbs : ℕ) : ℝ) := Real.log_nonneg hN1
    have h3 : ((BadSliceSet b η₀ x r).card : ℝ) * ∑ d ∈ Dset b x, (if d ≤ T then (1 : ℝ) else 0) ≤
        ((r : ℝ) + 2) * (T : ℝ) :=
      mul_le_mul hcard_bad hcnt (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)
    have h4 : ((BadSliceSet b η₀ x r).card : ℝ) *
          (((x + b.natAbs : ℕ) : ℝ) * ((P : ℝ) ^ r / (T : ℝ)) * ∑ d ∈ Dset b x, (1 / (d : ℝ))) ≤
        ((r : ℝ) + 2) * ((x + b.natAbs : ℕ) : ℝ) * ((P : ℝ) ^ r / (T : ℝ)) *
          (1 + Real.log ((x + b.natAbs : ℕ) : ℝ)) := by
      have h4a := mul_le_mul hcard_bad
        (mul_le_mul_of_nonneg_left hharm (show 0 ≤ ((x + b.natAbs : ℕ) : ℝ) * ((P : ℝ) ^ r / (T : ℝ)) by positivity))
        (by positivity) (by positivity)
      linarith only [h4a, show ((r : ℝ) + 2) * (((x + b.natAbs : ℕ) : ℝ) * ((P : ℝ) ^ r / (T : ℝ)) *
          (1 + Real.log ((x + b.natAbs : ℕ) : ℝ))) =
        ((r : ℝ) + 2) * ((x + b.natAbs : ℕ) : ℝ) * ((P : ℝ) ^ r / (T : ℝ)) *
          (1 + Real.log ((x + b.natAbs : ℕ) : ℝ)) by ring]
    linarith only [h1, h2, hmain_d, h3, h4]
  have hNle : ((x + b.natAbs : ℕ) : ℝ) ≤ 2 * (x : ℝ) := by push_cast; linarith
  have hN1 : (1 : ℝ) ≤ ((x + b.natAbs : ℕ) : ℝ) := by push_cast; linarith
  have hlogN : Real.log ((x + b.natAbs : ℕ) : ℝ) ≤ 1 + L := by
    have h1 : Real.log ((x + b.natAbs : ℕ) : ℝ) ≤ Real.log (2 * (x : ℝ)) := Real.log_le_log (by linarith) hNle
    rw [Real.log_mul (by norm_num) hxpos.ne'] at h1; linarith [Real.log_two_lt_d9]
  have hrL : (r : ℝ) + 2 ≤ (C + 2) * L := by
    have h1 := Real.log_le_sub_one_of_pos hLpos
    have h2 := mul_le_mul_of_nonneg_left (show L2 ≤ L by linarith) (show 0 ≤ C by linarith)
    linarith
  have hjunk := junk_le ((b.natAbs : ℝ) + 1) (C + 2) L ((P : ℝ) ^ r) (T : ℝ) (x : ℝ)
    ((r : ℝ) + 2) ((x + b.natAbs : ℕ) : ℝ) (1 + Real.log ((x + b.natAbs : ℕ) : ℝ))
    (by have : (0 : ℝ) ≤ (b.natAbs : ℝ) := Nat.cast_nonneg _; linarith) (by linarith) hL1.le hPr1 hT1 hxpos
    (by positivity) (by positivity) (by have := Real.log_nonneg hN1; linarith) hBIG hT4 hrL hNle (by linarith)
  have hPr_le_Sr : 3 * ((P : ℝ) ^ r)⁻¹ ≤ (ε₁ / 2) * Sr P L2 r := by
    have h1 := Sr_ge_term_j P hP3 hL2pos.le hr1
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
    have h2 : 3 / L2 ≤ ε₁ / 2 := by rw [div_le_iff₀ hL2pos]; have := (div_le_iff₀ hε₁).mp hL2_12; linarith
    have h3 : 3 * ((P : ℝ) ^ r)⁻¹ ≤ (3 / L2) * (((P : ℝ) ^ r)⁻¹ * ((P : ℝ) * L2)) := by
      have hPge1 : (1 : ℝ) ≤ (P : ℝ) := by linarith
      rw [show (3 / L2) * (((P : ℝ) ^ r)⁻¹ * ((P : ℝ) * L2)) = (3 * ((P : ℝ) ^ r)⁻¹) * (P : ℝ) by field_simp [hL2pos.ne']]
      exact le_mul_of_one_le_right (by positivity) hPge1
    exact h3.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans (mul_le_mul_of_nonneg_left h1 (by positivity)))
  have hjunk2 : 3 * ((x : ℝ) / L ^ 2) * ((P : ℝ) ^ r)⁻¹ ≤ (ε₁ / 2) * ((x : ℝ) / L ^ 2) * Sr P L2 r := by
    have := mul_le_mul_of_nonneg_left hPr_le_Sr (show 0 ≤ (x : ℝ) / L ^ 2 by positivity)
    linarith only [this,
      show (x : ℝ) / L ^ 2 * (3 * ((P : ℝ) ^ r)⁻¹) = 3 * ((x : ℝ) / L ^ 2) * ((P : ℝ) ^ r)⁻¹ by ring,
      show (x : ℝ) / L ^ 2 * ((ε₁ / 2) * Sr P L2 r) = (ε₁ / 2) * ((x : ℝ) / L ^ 2) * Sr P L2 r by ring]
  linarith only [hcov, hsum_all, hjunk, hjunk2]

theorem badSlices_bound (b : ℤ) (hb : b ≠ 0) (hbe : Even b) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K_sv : ℝ, 0 < K_sv ∧
    ∀ η₀ : ℝ, 0 < η₀ → η₀ ≤ 1 / 4 →
    ∀ ε₁ : ℝ, 0 < ε₁ →
    ∃ x₀ : ℕ, 16 ≤ x₀ ∧ ∀ x : ℕ, x₀ ≤ x →
    ∀ r : ℕ, ((KcSatheShift.Pb b : ℝ) - η₀) * Real.log (Real.log (x : ℝ)) ≤ (r : ℝ) →
      (r : ℝ) ≤ C * Real.log (Real.log (x : ℝ)) →
      (∑ h ∈ BadSliceSet b η₀ x r, (sliceCount b h (r - h) x : ℝ)) ≤
        (K_sv * η₀ + ε₁) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) *
          Sr (KcSatheShift.Pb b) (Real.log (Real.log (x : ℝ))) r ∧
      (∑ h ∈ BadSliceSet b η₀ x r, tS (KcSatheShift.Pb b) (Real.log (Real.log (x : ℝ))) r h) ≤
        (4 * gP b * η₀ / (KcSatheShift.Pb b : ℝ) + ε₁) *
          Sr (KcSatheShift.Pb b) (Real.log (Real.log (x : ℝ))) r := by
  set P := KcSatheShift.Pb b
  have hP3 : 3 ≤ P := KcBeyondPb.Sieve.Pb_ge_three b hb hbe
  have hPp : P.Prime := (KcBeyondPb.Sieve.Pb_mem b hb).1
  have hP3r : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP3
  have hPpos : (0 : ℝ) < (P : ℝ) := by linarith
  have hgP_pos : 0 < gP b := gP_pos hb hbe
  obtain ⟨K1, hK1, c, hc, hH⟩ := hardy b hb hbe
  set ρ : ℝ := (P : ℝ) / ((P : ℝ) - 1)
  have hρ0 : 0 ≤ ρ := div_nonneg (by linarith) (by linarith)
  have hz0 : 0 ≤ ρ * (P : ℝ) ^ 2 := by positivity
  have hz : ρ * (P : ℝ) ^ 2 < ((P : ℝ) + 1) ^ 2 := by
    dsimp only [ρ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
  obtain ⟨M, hM, hEu⟩ := KcSieve.euler_bound P (ρ * (P : ℝ) ^ 2) hz0 hz
  set θ : ℝ := 1 + 1 / (2 * (P : ℝ) ^ 2)
  have hθ_gt1 : 1 < θ := by
    dsimp only [θ]
    have : 0 < 1 / (2 * (P : ℝ) ^ 2) := by positivity
    linarith
  have hθz : θ * (ρ * (P : ℝ) ^ 2) < ((P : ℝ) + 1) ^ 2 := by
    dsimp only [θ, ρ]
    have h1 : (1 + 1 / (2 * (P : ℝ) ^ 2)) * ((P : ℝ) / ((P : ℝ) - 1) * (P : ℝ) ^ 2) =
        (2 * (P : ℝ) ^ 3 + (P : ℝ)) / (2 * ((P : ℝ) - 1)) := by field_simp
    rw [h1, div_lt_iff₀ (by linarith)]; nlinarith
  obtain ⟨Mθ, hMθ, hEuθ⟩ := KcSieve.euler_bound P (θ * (ρ * (P : ℝ) ^ 2)) (by positivity) hθz
  obtain ⟨x_big, hx_big⟩ := big b.natAbs P hP3 C hC
  set E_coef : ℝ := 8 * K1 * Real.exp ((c + 1) * C)
  have hEcoef : 0 < E_coef := by positivity
  set K_sv : ℝ := E_coef * M * gP b * (4 / (P : ℝ))
  refine ⟨K_sv, by positivity, ?_⟩
  intro η₀ hη₀ hη14 ε₁ hε₁
  set ε_t : ℝ := min (ε₁ / 4) (ε₁ / (8 * E_coef * M * gP b))
  have hεt : 0 < ε_t := lt_min (by positivity) (by positivity)
  obtain ⟨L_s, hLs4, hsingle⟩ := single_term_le_Sr P hP3 hη₀ hη14
  obtain ⟨L_lo, hLlo4, hlo⟩ := lower_tail_le_Sr P hP3 hη₀ hη14 hεt
  obtain ⟨L_hi, hLhi4, hhi⟩ := upper_tail_le_Sr P hP3 hC hη₀ hη14 hεt
  have hlogθ : 0 < Real.log θ := Real.log_pos hθ_gt1
  set L_θ : ℝ := (2 / (η₀ * Real.log θ)) * Real.log (4 * E_coef * Mθ / ε₁ + 1)
  set L_req : ℝ := max (max L_s L_lo) (max L_hi (max L_θ (max 4 (12 / ε₁))))
  set x_L2 : ℕ := Nat.ceil (Real.exp (Real.exp L_req)) + 16
  refine ⟨max x_big x_L2, by omega, fun x hx r hrlo hrC => ?_⟩
  have hx_b : x_big ≤ x := le_trans (le_max_left _ _) hx
  have hx_l : x_L2 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hxβ, hbig⟩ := hx_big x hx_b
  have hBIG := hbig r hrC
  have hx_ee : Real.exp (Real.exp L_req) ≤ (x : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (Real.exp (Real.exp L_req)) ≤ x by omega))
  set L : ℝ := Real.log (x : ℝ)
  set L2 : ℝ := Real.log L
  have hxpos : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hx_ee
  have hL_ge_e : Real.exp L_req ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hx_ee; rwa [Real.log_exp] at this
  have hL2_ge : L_req ≤ L2 := by
    have := Real.log_le_log (Real.exp_pos _) hL_ge_e; rwa [Real.log_exp] at this
  have hL2_s : L_s ≤ L2 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL2_ge
  have hL2_lo : L_lo ≤ L2 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL2_ge
  have hL2_hi : L_hi ≤ L2 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL2_ge
  have hL2_θ : L_θ ≤ L2 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL2_ge
  have hL2_4 : 4 ≤ L2 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hL2_ge
  have hL2_12 : 12 / ε₁ ≤ L2 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hL2_ge
  have hL2pos : 0 < L2 := by linarith
  have hL1 : 1 < L := by
    have : (1 : ℝ) < Real.exp L_req := Real.one_lt_exp_iff.mpr (by
      have : 4 ≤ L_req := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))
      linarith)
    linarith
  have hLpos : 0 < L := by linarith
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ (r : ℝ) := by nlinarith
    exact_mod_cast this
  have hSr_nn : 0 ≤ Sr P L2 r := Sr_nonneg P hP3 L2 hL2pos.le r
  have hSr_tail : ∑ h ∈ BadSliceSet b η₀ x r, tS P L2 r h ≤
      (4 * gP b * η₀ / (P : ℝ) + ε₁) * Sr P L2 r := by
    have h0 := sum_tS_badSlice_le hb hbe hη₀ (k := 0) hL2pos (by simp; positivity)
      (hsingle L2 hL2_s r hrlo) (hlo L2 hL2_lo r hrlo) (hhi L2 hL2_hi r hrlo hrC)
    simp only [mul_zero, add_zero, Nat.sub_zero, pow_zero, one_mul] at h0
    have h0eq : ∑ h ∈ BadSliceSet b η₀ x r, (if h ≤ r then tS P L2 r h else 0) =
        ∑ h ∈ BadSliceSet b η₀ x r, tS P L2 r h := by
      refine Finset.sum_congr rfl fun h hh => ?_
      have hhr : h ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hh).1)
      exact ite_eq_left_iff.mpr fun hnot => absurd hhr hnot
    rw [h0eq] at h0
    have hg2 : gP b ≤ 2 := by unfold gP; rw [div_le_iff₀ (by linarith)]; linarith
    have hε_t4 : ε_t ≤ ε₁ / 4 := min_le_left _ _
    have hε_sr : gP b * (4 * η₀ / (P : ℝ) + ε_t + ε_t) ≤ 4 * gP b * η₀ / (P : ℝ) + ε₁ := by
      have h1 : gP b * (ε_t + ε_t) ≤ 2 * (ε₁ / 2) := by nlinarith
      have h2 : gP b * (4 * η₀ / (P : ℝ) + ε_t + ε_t) = 4 * gP b * η₀ / (P : ℝ) + gP b * (ε_t + ε_t) := by ring
      linarith only [h1, h2]
    exact h0.trans (mul_le_mul_of_nonneg_right hε_sr hSr_nn)
  have hMsum : ∑ d ∈ Dset b x, (ρ * (P : ℝ) ^ 2) ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2 ≤ M := by
    refine le_trans ?_ (hEu (x + b.natAbs))
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun _ _ _ => by positivity)
    obtain ⟨hdI, _, hdP⟩ := Finset.mem_filter.mp hd; exact Finset.mem_filter.mpr ⟨hdI, hdP⟩
  have hMθsum : ∑ d ∈ Dset b x, (θ * (ρ * (P : ℝ) ^ 2)) ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2 ≤ Mθ := by
    refine le_trans ?_ (hEuθ (x + b.natAbs))
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun _ _ _ => by positivity)
    obtain ⟨hdI, _, hdP⟩ := Finset.mem_filter.mp hd; exact Finset.mem_filter.mpr ⟨hdI, hdP⟩
  have hSieve_tail := badSlices_sieve_tail hb hbe hC hK1 hc hH hη₀ hε₁ hεt hEcoef rfl rfl hρ0
    hM hMθ hθ_gt1 rfl (min_le_right _ _) hxβ hr1 hL1 hL2pos hL2_θ hL2_12 hrC hBIG
    (hsingle L2 hL2_s r hrlo) (hlo L2 hL2_lo r hrlo) (hhi L2 hL2_hi r hrlo hrC) hMsum hMθsum
  exact ⟨hSieve_tail, hSr_tail⟩

end

end KcBeyondPb
