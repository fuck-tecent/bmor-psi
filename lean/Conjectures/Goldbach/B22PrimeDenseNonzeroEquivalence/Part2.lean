import Conjectures.Goldbach.B22PrimeDenseNonzeroEquivalence.Part1

section

-- B22PrimeDenseNonzeroProof.B22PrimeLiftBound

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- Lift indices admitting an integer in the scaled denominator window. -/
def arcDenominatorHits (r q : ℕ) (w u : ℝ) : Finset ℕ :=
  (range r).filter fun j => ∃ a : ℤ,
    |(q : ℝ) * u + (((q : ℤ) * j - (r : ℤ) * a : ℤ) : ℝ)| ≤ (r : ℝ) * w

theorem arcDenominatorHits_card_le_coprime {r q : ℕ} {w u : ℝ}
    (hw : 0 ≤ w) (hCop : q.Coprime r) :
    ((arcDenominatorHits r q w u).card : ℝ) ≤ 2 * (r : ℝ) * w + 2 := by
  let S := arcDenominatorHits r q w u
  let a (j : ℕ) : ℤ := if h : j ∈ S then Classical.choose (mem_filter.mp h).2 else 0
  let k (j : ℕ) : ℤ := (q : ℤ) * j - (r : ℤ) * a j
  let f (j : ℕ) : ℝ := (k j : ℝ)
  let K := ⌈2 * ((r : ℝ) * w)⌉₊
  have ha (j : ℕ) (hj : j ∈ S) : |(q : ℝ) * u + f j| ≤ (r : ℝ) * w := by
    simpa only [f, k, a, dite_eq_left hj] using Classical.choose_spec (mem_filter.mp hj).2
  have hMap (j : ℕ) (hj : j ∈ S) :
      f j ∈ (S.image f).filter (fun x => |x - (-(q : ℝ) * u)| ≤ (r : ℝ) * w) := by
    refine mem_filter.mpr ⟨mem_image_of_mem _ hj, ?_⟩
    rw [show f j - (-(q : ℝ) * u) = (q : ℝ) * u + f j by ring]
    exact ha j hj
  have hInj : Set.InjOn f (S : Set ℕ) := by
    intro j hj l hl hEq
    have hjR := mem_range.mp (mem_filter.mp hj).1
    have hlR := mem_range.mp (mem_filter.mp hl).1
    have hInt : k j = k l := Int.cast_injective hEq
    have hMod := congrArg (fun x : ℤ => (x : ZMod r)) hInt
    dsimp only [k] at hMod
    push_cast at hMod
    simp only [ZMod.natCast_self, zero_mul, sub_zero] at hMod
    obtain ⟨e, he⟩ := (ZMod.isUnit_iff_coprime q r).2 hCop
    have hInv : (↑(e⁻¹) : ZMod r) * (q : ZMod r) = 1 := by
      rw [← he, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hCancel : (j : ZMod r) = (l : ZMod r) := by
      have h := congrArg (fun z : ZMod r => (↑(e⁻¹) : ZMod r) * z) hMod
      simpa only [← mul_assoc, hInv, one_mul] using h
    have hJL := congrArg ZMod.val hCancel
    simpa only [ZMod.val_natCast_of_lt hjR, ZMod.val_natCast_of_lt hlR] using hJL
  have hSep : ∀ x ∈ S.image f, ∀ y ∈ S.image f, x ≠ y → (1 : ℝ) ≤ |x - y| := by
    intro x hx y hy hNe
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    obtain ⟨l, _, rfl⟩ := mem_image.mp hy
    have hn : k j ≠ k l := fun heq => hNe (congrArg (fun x : ℤ => (x : ℝ)) heq)
    have hab : (1 : ℤ) ≤ |k j - k l| := by
      have h := abs_pos.mpr (sub_ne_zero.mpr hn)
      omega
    change (1 : ℝ) ≤ |(k j : ℝ) - (k l : ℝ)|
    exact_mod_cast hab
  have hWidth : 2 * ((r : ℝ) * w) ≤ (K : ℝ) * 1 := by rw [mul_one]; exact Nat.le_ceil _
  have hC : S.card ≤ K + 1 := (card_le_card_of_injOn f hMap hInj).trans
    (card_real_band_le_of_spacing (S.image f) zero_lt_one hWidth hSep)
  have hC' : (S.card : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast hC
  have hK : (K : ℝ) < 2 * ((r : ℝ) * w) + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith only [hC', hK]

/-- Positive multiples of `r` below `Q` are indexed by their quotients. -/
theorem card_multiples_in_Icc_le (r Q : ℕ) (hr : 0 < r) :
    ((Icc 1 Q).filter fun q => r ∣ q).card ≤ Q / r := by
  let S := (Icc 1 Q).filter fun q => r ∣ q
  have hMaps (q : ℕ) (hq : q ∈ S) : q / r ∈ Icc 1 (Q / r) := by
    obtain ⟨hqCap, hqD⟩ := mem_filter.mp hq
    obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hqCap
    have hqr := Nat.le_of_dvd hq1 hqD
    refine mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hr).mpr (by simpa using hqr),
      Nat.div_le_div_right hqQ⟩
  have hInj : Set.InjOn (fun q : ℕ => q / r) (S : Set ℕ) := by
    intro q hq t ht heq
    exact (Nat.div_mul_cancel (mem_filter.mp hq).2).symm.trans
      ((congrArg (fun x : ℕ => x * r) heq).trans (Nat.div_mul_cancel (mem_filter.mp ht).2))
  simpa [Nat.card_Icc] using card_le_card_of_injOn (fun q : ℕ => q / r) hMaps hInj

private theorem primeArcCover_hits_card_le_large {r Q : ℕ} {w u : ℝ}
    (hr : r.Prime) (hLarge : 1 ≤ (r : ℝ) * w) :
    (((range r).filter fun (j : ℕ) => (u + (j : ℝ)) / r ∈ rationalArcCover Q w).card : ℝ) ≤
      5 * (r : ℝ) * w * Q := by
  let J := (range r).filter fun (j : ℕ) => (u + (j : ℝ)) / r ∈ rationalArcCover Q w
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hw : 0 ≤ w := by
    by_contra! hw
    have h := mul_neg_of_pos_of_neg hrR hw
    linarith only [h, hLarge]
  have hSub : J ⊆ (Icc 1 Q).biUnion (fun q => arcDenominatorHits r q w u) := by
    intro j hj
    obtain ⟨hjR, q, a, hqa, hArc⟩ := mem_filter.mp hj
    refine mem_biUnion.mpr ⟨q, mem_Icc.mpr ⟨hqa.1, hqa.2.1⟩, mem_filter.mpr ⟨hjR, ?_⟩⟩
    refine ⟨(a : ℤ), ?_⟩
    have hEq : (q : ℝ) * u + (((q : ℤ) * j - (r : ℤ) * (a : ℤ) : ℤ) : ℝ) =
        (r : ℝ) * ((q : ℝ) * ((u + (j : ℝ)) / r) - a) := by
      push_cast
      field_simp [hrR.ne']
      ring
    rw [hEq, abs_mul, abs_of_pos hrR]
    exact mul_le_mul_of_nonneg_left ((mem_rationalArcWindow_scaled_iff hqa.1).mp hArc) hrR.le
  have hUnion : (J.card : ℝ) ≤ ∑ q ∈ Icc 1 Q, ((arcDenominatorHits r q w u).card : ℝ) := by
    exact_mod_cast (card_le_card hSub).trans card_biUnion_le
  have hEach (q : ℕ) : ((arcDenominatorHits r q w u).card : ℝ) ≤
      (2 * (r : ℝ) * w + 2) + if r ∣ q then (r : ℝ) else 0 := by
    by_cases hD : r ∣ q
    · rw [ite_eq_left hD]
      have hCard : (arcDenominatorHits r q w u).card ≤ r := by
        apply (card_le_card (filter_subset _ _)).trans
        simp
      have hBase : 0 ≤ 2 * (r : ℝ) * w + 2 := by positivity
      exact (show ((arcDenominatorHits r q w u).card : ℝ) ≤ r by exact_mod_cast hCard).trans
        (by linarith only [hBase])
    · simpa only [ite_eq_right hD, add_zero] using arcDenominatorHits_card_le_coprime hw (hr.coprime_iff_not_dvd.mpr hD).symm
  have hMultiple : (r : ℝ) * (((Icc 1 Q).filter fun q => r ∣ q).card : ℝ) ≤ Q := by
    have hCount : (((Icc 1 Q).filter fun q => r ∣ q).card : ℝ) ≤ ↑(Q / r : ℕ) := by
      exact_mod_cast card_multiples_in_Icc_le r Q hr.pos
    have hDiv : (r : ℝ) * ↑(Q / r : ℕ) ≤ Q := by
      exact_mod_cast (show r * (Q / r) ≤ Q by
        rw [mul_comm]
        exact Nat.div_mul_le_self Q r)
    exact (mul_le_mul_of_nonneg_left hCount hrR.le).trans hDiv
  have hNQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  calc
    _ ≤ _ := hUnion
    _ ≤ ∑ q ∈ Icc 1 Q, ((2 * (r : ℝ) * w + 2) + if r ∣ q then (r : ℝ) else 0) :=
      sum_le_sum fun q _ => hEach q
    _ = (Q : ℝ) * (2 * (r : ℝ) * w + 2) +
        (r : ℝ) * (((Icc 1 Q).filter fun q => r ∣ q).card : ℝ) := by
      rw [sum_add_distrib, ← sum_filter]
      simp [Nat.card_Icc, nsmul_eq_mul, mul_comm]
      ring
    _ ≤ (Q : ℝ) * (2 * (r : ℝ) * w + 2) + Q := add_le_add le_rfl hMultiple
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hLarge hNQ
      nlinarith only [h]

/-- The unnormalised signed mask is bounded by the arc measure term and a
logarithmic number of exceptional projected centres. -/
theorem primeArcCover_weighted_lifts_bound {r Q : ℕ} {w u : ℝ} (ω : ℕ → ℂ)
    (hr : r.Prime) (hQ : 0 < Q) (hw : 0 ≤ w) (hDisjoint : 2 * w * Q < 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hω : ∀ j < r, ‖ω j‖ ≤ 1)
    (hZero : ∑ j ∈ range r, ω j = 0) :
    ‖∑ j ∈ range r, if (u + (j : ℝ)) / r ∈ rationalArcCover Q w then ω j else 0‖ ≤
      16 * (r : ℝ) * w * Q + 2 * ((Nat.log 2 Q : ℝ) + 1) := by
  by_cases h : (r : ℝ) * w < 1
  · exact (primeArcCover_norm_weighted_lifts_le ω hr hw hDisjoint h hu0 hu1 hω hZero).trans
      (nearbyArcCenters_card_le r Q hw hQ)
  · rw [← sum_filter]
    let J := (range r).filter fun (j : ℕ) => (u + (j : ℝ)) / r ∈ rationalArcCover Q w
    have hJ : ‖∑ j ∈ J, ω j‖ ≤ (J.card : ℝ) := calc
      _ ≤ ∑ j ∈ J, ‖ω j‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ J, (1 : ℝ) := sum_le_sum fun j hj => hω j (mem_range.mp (mem_filter.mp hj).1)
      _ = _ := by simp
    refine (hJ.trans (primeArcCover_hits_card_le_large hr (le_of_not_gt h))).trans ?_
    have hProd : 0 ≤ (r : ℝ) * w * Q := by positivity
    have hLog : 0 ≤ (Nat.log 2 Q : ℝ) := Nat.cast_nonneg _
    nlinarith only [hProd, hLog]

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.Frozen

namespace B22PrimeDenseNonzeroProof.Frozen

open Finset MeasureTheory

noncomputable section

def B11 : Prop :=
  let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊; let τ₁ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => U n < a ∧ a ≤ B₁ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖Jdeep n (τ₁ n) (τ₁ n)‖ ≤ e * (n : ℝ)

def B12 : Prop :=
  let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊; let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let τ₁ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => U n < a ∧ a ≤ B₁ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let τ₂ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₁ n < a ∧ a ≤ B₂ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖Jdeep n (τ₁ n) (τ₂ n)‖ ≤ e * (n : ℝ)

def B13 : Prop :=
  let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊; let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B₃ := fun n : ℕ => ⌊(n:ℝ)^(2/3:ℝ)⌋₊; let τ₁ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => U n < a ∧ a ≤ B₁ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let τ₃ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₂ n < a ∧ a ≤ B₃ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖Jdeep n (τ₁ n) (τ₃ n)‖ ≤ e * (n : ℝ)

def B22 : Prop :=
  let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊; let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let τ₂ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₁ n < a ∧ a ≤ B₂ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖Jdeep n (τ₂ n) (τ₂ n)‖ ≤ e * (n : ℝ)

def B23 : Prop :=
  let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊; let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B₃ := fun n : ℕ => ⌊(n:ℝ)^(2/3:ℝ)⌋₊; let τ₂ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₁ n < a ∧ a ≤ B₂ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let τ₃ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₂ n < a ∧ a ≤ B₃ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖Jdeep n (τ₂ n) (τ₃ n)‖ ≤ e * (n : ℝ)

def B33 : Prop :=
  let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B₃ := fun n : ℕ => ⌊(n:ℝ)^(2/3:ℝ)⌋₊; let τ₃ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₂ n < a ∧ a ≤ B₃ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n : ℝ)) ≤ (Jdeep n (τ₃ n) (τ₃ n)).re

end

end B22PrimeDenseNonzeroProof.Frozen

end

section

-- B22PrimeDenseNonzeroProof.Splits

open Finset MeasureTheory
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-! B11 partitions the original deep kernel by the long-cofactor gap. -/

def closeLong (n : ℕ) (r t : Atom) : Prop :=
  Int.natAbs ((r.long : ℤ) - t.long) ≤ ⌊(n : ℝ) ^ (23 / 32 : ℝ)⌋₊

def B11Near : Prop := Saving (deepPart .first .first closeLong)
def B11Far : Prop := Saving (deepPart .first .first (fun n r t => ¬ closeLong n r t))

theorem b11_recovery (hNear : B11Near) (hFar : B11Far) : Frozen.B11 :=
  Savings_to_cell .first .first closeLong hNear hFar

/-! B12 uses a second exact Vaughan split on the long weights. -/

def truncate (f : ArithmeticFunction ℝ) (D : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun m => if m ≤ D then f m else 0, by simp⟩

def vaughanMain (D : ℕ) : ArithmeticFunction ℝ :=
  (truncate (μ : ArithmeticFunction ℝ) D) * ArithmeticFunction.log -
  ((truncate (μ : ArithmeticFunction ℝ) D) * truncate ArithmeticFunction.vonMangoldt D) *
    (ζ : ArithmeticFunction ℝ) + truncate ArithmeticFunction.vonMangoldt D

def vaughanRest (D : ℕ) : ArithmeticFunction ℝ :=
  (((μ : ArithmeticFunction ℝ) - truncate (μ : ArithmeticFunction ℝ) D) *
    (ArithmeticFunction.vonMangoldt - truncate ArithmeticFunction.vonMangoldt D)) *
    (ζ : ArithmeticFunction ℝ)

theorem secondary_vaughan (D : ℕ) :
    vaughanMain D + vaughanRest D = ArithmeticFunction.vonMangoldt := by
  let M := (μ : ArithmeticFunction ℝ)
  let u := truncate M D
  let v := truncate ArithmeticFunction.vonMangoldt D
  let Z := (ζ : ArithmeticFunction ℝ)
  change u * ArithmeticFunction.log - (u * v) * Z + v +
    ((M - u) * (ArithmeticFunction.vonMangoldt - v)) * Z = ArithmeticFunction.vonMangoldt
  rw [← ArithmeticFunction.vonMangoldt_mul_zeta]
  change u * (ArithmeticFunction.vonMangoldt * Z) - (u * v) * Z + v +
    ((M - u) * (ArithmeticFunction.vonMangoldt - v)) * Z = ArithmeticFunction.vonMangoldt
  have inv : M * Z = 1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
  calc
    _ = (M * Z) * ArithmeticFunction.vonMangoldt + (1 - M * Z) * v := by ring
    _ = _ := by rw [inv]; simp

theorem coefficient_add (n : ℕ) (band : Band) (u v : ℕ → ℝ) :
    upperCoefficient n band (fun k => u k + v k) =
      fun m => upperCoefficient n band u m + upperCoefficient n band v m := by
  funext m
  simp only [upperCoefficient, mul_add, sum_add_distrib]

theorem pair_add_left (s : Set ℝ) (hs : MeasurableSet s) (n : ℕ) (u v w : ℕ → ℝ) :
    pairIntegral s n (fun m => u m + v m) w =
      pairIntegral s n u w + pairIntegral s n v w := by
  simp only [pairIntegral_eq s hs, Complex.ofReal_add, add_mul, sum_add_distrib]

theorem pair_add_right (s : Set ℝ) (hs : MeasurableSet s) (n : ℕ) (u v w : ℕ → ℝ) :
    pairIntegral s n u (fun m => v m + w m) =
      pairIntegral s n u v + pairIntegral s n u w := by
  simp only [pairIntegral_eq s hs, Complex.ofReal_add, mul_add, add_mul, sum_add_distrib]

def b12Main (n : ℕ) : ℕ → ℝ := vaughanMain (cutoff n)
def b12Rest (n : ℕ) : ℕ → ℝ := vaughanRest (cutoff n)

theorem b12_vaughan_weights (n : ℕ) (band : Band) :
    upperCoefficient n band lambda = fun m =>
      upperCoefficient n band (b12Main n) m + upperCoefficient n band (b12Rest n) m := by
  have heq : lambda = fun k => b12Main n k + b12Rest n k := by
    funext k
    exact DFunLike.congr_fun (secondary_vaughan (cutoff n)).symm k
  rw [← coefficient_add, ← heq]

def b12Mixed (n : ℕ) : ℂ :=
  pairIntegral (wideArcs n)ᶜ n
      (upperCoefficient n .first (b12Main n)) (upperCoefficient n .second lambda) +
    pairIntegral (wideArcs n)ᶜ n
      (upperCoefficient n .first (b12Rest n)) (upperCoefficient n .second (b12Main n))

def b12Bilateral (n : ℕ) : ℂ :=
  pairIntegral (wideArcs n)ᶜ n
    (upperCoefficient n .first (b12Rest n)) (upperCoefficient n .second (b12Rest n))

theorem b12_partition (n : ℕ) : b12Mixed n + b12Bilateral n = cell .first .second n := by
  unfold cell b12Mixed b12Bilateral
  rw [b12_vaughan_weights n .first, pair_add_left _ (wideArcs_measurable n).compl, add_assoc]
  congr 1
  rw [b12_vaughan_weights n .second, pair_add_right _ (wideArcs_measurable n).compl]

def B12Mixed : Prop := Saving b12Mixed
def B12Bilateral : Prop := Saving b12Bilateral

theorem b12_recovery (hMixed : B12Mixed) (hBilateral : B12Bilateral) : Frozen.B12 :=
  Saving.add hMixed hBilateral (fun n _ => b12_partition n)

/-! B22 uses one scale boundary and complementary subsets of the same finite sum. -/

def balancedShorts (n : ℕ) (r t : Atom) : Prop :=
  (max r.short t.short : ℝ) ≤
    Real.exp ((1 + Real.log n) ^ (3 / 50 : ℝ)) * (min r.short t.short : ℝ)

def B22Balanced : Prop := Saving (deepPart .second .second balancedShorts)
def B22Separated : Prop :=
  Saving (deepPart .second .second (fun n r t => ¬ balancedShorts n r t))

theorem b22_recovery (hBalanced : B22Balanced) (hSeparated : B22Separated) : Frozen.B22 :=
  Savings_to_cell .second .second balancedShorts hBalanced hSeparated

/-! B23 retains exactly the verified short-step cutoff. -/

def verifiedStepCap (n : ℕ) : ℕ := cutoff n * ⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊

def b23Short (n m : ℕ) : ℝ :=
  ∑ a ∈ m.divisors.filter (fun a => edgeTwo n < a ∧ cutoff n < m / a),
    ∑ d ∈ a.divisors.filter
        (fun d => d ≤ cutoff n ∧ d * (m / a) ≤ verifiedStepCap n ∧ a ≤ edgeThree n),
      -mu d * lambda (m / a)

def b23Long (n m : ℕ) : ℝ :=
  ∑ a ∈ m.divisors.filter (fun a => edgeTwo n < a ∧ cutoff n < m / a),
    ∑ d ∈ a.divisors.filter
        (fun d => d ≤ cutoff n ∧ verifiedStepCap n < d * (m / a) ∧ a ≤ edgeThree n),
      -mu d * lambda (m / a)

theorem step_coefficient_eq (n : ℕ) (hn : 1 ≤ n) :
    upperCoefficient n .third lambda = fun m => b23Short n m + b23Long n m := by
  funext m
  unfold upperCoefficient b23Short b23Long shortDivisors lower upper
  rw [← sum_add_distrib]
  rw [Finset.sum_filter]
  simp only [Finset.sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases hlow : edgeTwo n < a <;> by_cases hhi : a ≤ edgeThree n <;>
    by_cases hp : cutoff n < m / a
  all_goals try simp [hlow, hhi, hp]
  have ha : 1 < a := (one_le_lower n hn .third).trans_lt hlow
  have hw := mobiusWeight_eq n ha
  rw [Finset.sum_filter] at hw
  rw [← hw]
  unfold mobiusWeight
  simp only [Finset.sum_filter, Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d ≤ cutoff n
  · by_cases hstep : d * (m / a) ≤ verifiedStepCap n
    · have hNot : ¬ verifiedStepCap n < d * (m / a) := not_lt_of_ge hstep
      simp [hhi, hd, hstep, hNot, ite_mul]
    · have hLarge : verifiedStepCap n < d * (m / a) := lt_of_not_ge hstep
      simp [hhi, hd, hstep, hLarge, ite_mul]
  · simp [hhi, hd]

def B23Short : Prop :=
  Saving (fun n => pairIntegral (wideArcs n)ᶜ n (upperCoefficient n .second lambda) (b23Short n))

def B23Long : Prop :=
  Saving (fun n => pairIntegral (wideArcs n)ᶜ n (upperCoefficient n .second lambda) (b23Long n))

theorem b23_recovery_of_short (hShort : B23Short) (hLong : B23Long) : Frozen.B23 := by
  change Saving (cell .second .third)
  apply Saving.add hShort hLong
  intro n hn
  unfold cell
  rw [step_coefficient_eq n hn, pair_add_right _ (wideArcs_measurable n).compl]

/-! B33 keeps the original one-sided target on both complementary parts. -/

def smallMarkers (n : ℕ) (r t : Atom) : Prop :=
  min r.long t.long ≤ ⌊(n : ℝ) ^ (7 / 16 : ℝ)⌋₊ ∨
  max r.long t.long ≤ ⌊(n : ℝ) ^ (59 / 128 : ℝ)⌋₊

def B33Small : Prop := LowerSaving (deepPart .third .third smallMarkers)
def B33Rest : Prop :=
  LowerSaving (deepPart .third .third (fun n r t => ¬ smallMarkers n r t))

theorem b33_recovery (hSmall : B33Small) (hRest : B33Rest) : Frozen.B33 :=
  lowerSavings_to_cell .third .third smallMarkers hSmall hRest

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22SeparatedVaughan

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- The auxiliary cutoff depends on the actual short factor. -/
def b22SecondaryCutoff (n a : ℕ) : ℕ := Nat.sqrt (verifiedStepCap n / a)

def b22VaughanMain (n a k : ℕ) : ℝ := vaughanMain (b22SecondaryCutoff n a) k

def b22VaughanRest (n a k : ℕ) : ℝ := vaughanRest (b22SecondaryCutoff n a) k

/-- The two factors retained by the secondary remainder cross the original step cap. -/
theorem b22Secondary_step_gt {n a d r : ℕ} (ha : 0 < a)
    (hd : b22SecondaryCutoff n a < d) (hr : b22SecondaryCutoff n a < r) :
    verifiedStepCap n < a * d * r := by
  have hs : verifiedStepCap n / a < (b22SecondaryCutoff n a + 1) *
      (b22SecondaryCutoff n a + 1) :=
    Nat.sqrt_lt.mp (Nat.lt_succ_self (b22SecondaryCutoff n a))
  have h := (Nat.div_lt_iff_lt_mul ha).mp (hs.trans_le (Nat.mul_le_mul hd hr))
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

/-- The remaining free multiplier is restricted by the step cap. -/
theorem b22Secondary_free_le {n a d r h : ℕ} (ha : 0 < a)
    (hd : b22SecondaryCutoff n a < d) (hr : b22SecondaryCutoff n a < r)
    (hProduct : a * d * r * h ≤ n) : h ≤ n / (verifiedStepCap n + 1) := by
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).2
  refine (Nat.mul_le_mul_left h (Nat.succ_le_of_lt (b22Secondary_step_gt ha hd hr))).trans ?_
  simpa only [mul_comm h] using hProduct

/-- Evaluate replacement long weights on the original atoms and sharp scale condition. -/
def b22SeparatedWeighted (n : ℕ) (u v : ℕ → ℕ → ℝ) : ℂ :=
  ∑ r ∈ atoms n .second, ∑ t ∈ atoms n .second,
    if ¬ balancedShorts n r t then
      (r.weight (u r.short) : ℂ) * (t.weight (v t.short) : ℂ) *
        kernel (wideArcs n)ᶜ ((r.physical : ℤ) + t.physical - n)
    else 0

def b22SeparatedMixedValue (n : ℕ) : ℂ :=
  b22SeparatedWeighted n (b22VaughanMain n) (fun _ => lambda) +
    b22SeparatedWeighted n (fun _ => lambda) (b22VaughanMain n) -
    b22SeparatedWeighted n (b22VaughanMain n) (b22VaughanMain n)

def b22SeparatedBilateralValue (n : ℕ) : ℂ :=
  b22SeparatedWeighted n (b22VaughanRest n) (b22VaughanRest n)

private theorem b22Vaughan_at (n a k : ℕ) :
    b22VaughanMain n a k + b22VaughanRest n a k = lambda k :=
  DFunLike.congr_fun (secondary_vaughan (b22SecondaryCutoff n a)) k

/-- Exact partition at each target, with the original wide-arc complement, both
original short weights, and the strict ratio test. -/
theorem b22Separated_vaughan_partition (n : ℕ) :
    b22SeparatedMixedValue n + b22SeparatedBilateralValue n =
      deepPart .second .second (fun n r t => ¬ balancedShorts n r t) n := by
  change _ = b22SeparatedWeighted n (fun _ => lambda) (fun _ => lambda)
  unfold b22SeparatedMixedValue b22SeparatedBilateralValue b22SeparatedWeighted
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
  by_cases h : ¬ balancedShorts n r t
  · simp only [ite_eq_left h, Atom.weight, ← b22Vaughan_at n r.short r.long,
      ← b22Vaughan_at n t.short t.long]
    push_cast
    ring
  · simp [h]

/-- An analytic input for the terms with at least one Vaughan main weight. -/
def B22SeparatedMixed : Prop := Saving b22SeparatedMixedValue

/-- The fixed-target correlation of the two secondary Vaughan remainders. -/
def B22SeparatedBilateral : Prop := Saving b22SeparatedBilateralValue

theorem b22Separated_recovery (hMixed : B22SeparatedMixed)
    (hBilateral : B22SeparatedBilateral) : B22Separated :=
  hMixed.add hBilateral (fun n _ => b22Separated_vaughan_partition n)

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22DivisorMoments

open Finset

namespace B22PrimeDenseNonzeroProof

/-- The number of positive divisors of a natural number. -/
def natDivisorCount (n : ℕ) : ℕ := n.divisors.card

theorem natDivisorCount_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    natDivisorCount (a * b) ≤ natDivisorCount a * natDivisorCount b := by
  let pairs := a.divisors ×ˢ b.divisors
  let product (p : ℕ × ℕ) := p.1 * p.2
  have hsub : (a * b).divisors ⊆ pairs.image product := by
    intro d hd
    obtain ⟨s, t, hs, ht, hst⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hd).1
    exact mem_image.mpr ⟨(s, t), mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hs, ha⟩, Nat.mem_divisors.mpr ⟨ht, hb⟩⟩, hst.symm⟩
  calc
    _ ≤ (pairs.image product).card := card_le_card hsub
    _ ≤ pairs.card := card_image_le
    _ = _ := card_product _ _

theorem natDivisorCount_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (h : a ∣ b) :
    natDivisorCount a ≤ natDivisorCount b :=
  card_le_card (Nat.divisors_subset_of_dvd hb h)

theorem natDivisorCount_mul_le_of_bounds {a b A B : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hA : natDivisorCount a ≤ A) (hB : natDivisorCount b ≤ B) :
    natDivisorCount (a * b) ≤ A * B :=
  (natDivisorCount_mul_le ha.ne' hb.ne').trans (Nat.mul_le_mul hA hB)

theorem natDivisorCount_prod_le_of_bounds {ι : Type*} (F : Finset ι) (f : ι → ℕ) {S : ℕ}
    (hPos : ∀ i ∈ F, 0 < f i) (hCount : ∀ i ∈ F, natDivisorCount (f i) ≤ S) :
    natDivisorCount (∏ i ∈ F, f i) ≤ S ^ F.card := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [natDivisorCount]
  | @insert i F hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    have hPosF : ∀ j ∈ F, 0 < f j := fun j hj => hPos j (mem_insert_of_mem hj)
    have hCountF : ∀ j ∈ F, natDivisorCount (f j) ≤ S := fun j hj => hCount j (mem_insert_of_mem hj)
    exact natDivisorCount_mul_le_of_bounds (hPos i (mem_insert_self i F))
      (Finset.prod_pos hPosF) (hCount i (mem_insert_self i F)) (ih hPosF hCountF)

/-- Reindex the divisor sum by the two positive factors of each integer. -/
theorem sum_divisorSplits_eq {A : Type*} [AddCommMonoid A] (M : ℕ) (f : ℕ → ℕ → A) :
    (∑ m ∈ Icc 1 M, ∑ d ∈ m.divisors, f d (m / d)) =
      ∑ d ∈ Icc 1 M, ∑ e ∈ Icc 1 (M / d), f d e := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij (fun x _ => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨m, d⟩ h
    obtain ⟨hm, hmM⟩ := mem_Icc.mp (mem_sigma.mp h).1
    have hd : d ∣ m := (Nat.mem_divisors.mp (mem_sigma.mp h).2).1
    have hd0 := Nat.pos_of_dvd_of_pos hd hm
    have hdm := Nat.le_of_dvd hm hd
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd0, hdm.trans hmM⟩,
      mem_Icc.mpr ⟨Nat.div_pos hdm hd0, Nat.div_le_div_right hmM⟩⟩
  · rintro ⟨m, d⟩ hm ⟨m', d'⟩ hm' heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    obtain ⟨hd, he⟩ := heq
    have h1 : d * (m / d) = m := Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_sigma.mp hm).2).1
    have h2 : d' * (m' / d') = m' := Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_sigma.mp hm').2).1
    have hFactor : m = m' :=
      h1.symm.trans ((congrArg₂ (· * ·) hd he).trans h2)
    exact Sigma.ext hFactor (heq_of_eq hd)
  · rintro ⟨d, e⟩ h
    obtain ⟨hd, _⟩ := mem_Icc.mp (mem_sigma.mp h).1
    obtain ⟨he, heM⟩ := mem_Icc.mp (mem_sigma.mp h).2
    have hPos : 0 < d * e := Nat.mul_pos hd he
    have hBound : d * e ≤ M := (Nat.mul_le_mul_left d heM).trans (Nat.mul_div_le M d)
    refine ⟨⟨d * e, d⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hPos, hBound⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right d e, hPos.ne'⟩⟩, ?_⟩
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left e hd))
  · intro _ _
    rfl

/-- A divisor of a positive integer splits the next moment between two factors. -/
theorem natDivisorCount_pow_succ_le {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (natDivisorCount m : ℝ) ^ (k + 1) ≤
      ∑ d ∈ m.divisors, (natDivisorCount d : ℝ) ^ k * (natDivisorCount (m / d) : ℝ) ^ k := by
  calc
    _ = ∑ _d ∈ m.divisors, (natDivisorCount m : ℝ) ^ k := by
      rw [sum_const, nsmul_eq_mul, pow_succ, mul_comm]
      rfl
    _ ≤ _ := by
      refine sum_le_sum fun d hd => ?_
      have hdiv := (Nat.mem_divisors.mp hd).1
      have hPos := Nat.pos_of_dvd_of_pos hdiv hm
      have he := Nat.div_pos (Nat.le_of_dvd hm hdiv) hPos
      have hc : natDivisorCount m ≤ natDivisorCount d * natDivisorCount (m / d) := by
        simpa only [Nat.mul_div_cancel' hdiv] using natDivisorCount_mul_le hPos.ne' he.ne'
      have hR : (natDivisorCount m : ℝ) ≤
          (natDivisorCount d : ℝ) * (natDivisorCount (m / d) : ℝ) := by exact_mod_cast hc
      simpa only [mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg _) hR k

private theorem weightedDivisorMoment_step (M k : ℕ) :
    (∑ m ∈ Icc 1 M, (natDivisorCount m : ℝ) ^ (k + 1) / m) ≤
      (∑ m ∈ Icc 1 M, (natDivisorCount m : ℝ) ^ k / m) ^ 2 := by
  let w (d : ℕ) : ℝ := (natDivisorCount d : ℝ) ^ k / d
  have hw (d : ℕ) : 0 ≤ w d := by dsimp [w]; positivity
  calc
    _ ≤ ∑ m ∈ Icc 1 M, ∑ d ∈ m.divisors, w d * w (m / d) := by
      refine sum_le_sum fun m hm => ?_
      have hm0 : 0 < m := (mem_Icc.mp hm).1
      have h := div_le_div_of_nonneg_right (natDivisorCount_pow_succ_le hm0 k) (Nat.cast_nonneg m)
      rw [sum_div] at h
      refine h.trans_eq (sum_congr rfl fun d hd => ?_)
      have hprod : (d : ℝ) * (m / d : ℕ) = m := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
      simp only [w, div_mul_div_comm, hprod]
    _ = ∑ d ∈ Icc 1 M, ∑ e ∈ Icc 1 (M / d), w d * w e :=
      sum_divisorSplits_eq M fun d e => w d * w e
    _ ≤ (∑ m ∈ Icc 1 M, w m) ^ 2 := by
      rw [pow_two, sum_mul_sum]
      refine sum_le_sum fun d _ => sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ =>
        mul_nonneg (hw d) (hw e)
      intro e he
      exact mem_Icc.mpr ⟨(mem_Icc.mp he).1, (mem_Icc.mp he).2.trans (Nat.div_le_self _ _)⟩

/-- Every fixed reciprocal-weighted divisor moment has a logarithmic bound. -/
theorem weightedDivisorMoment_le (M k : ℕ) :
    (∑ m ∈ Icc 1 M, (natDivisorCount m : ℝ) ^ k / m) ≤
      (1 + Real.log (M : ℝ)) ^ (2 ^ k) := by
  have hL : 0 ≤ 1 + Real.log (M : ℝ) := by
    by_cases h0 : M = 0
    · simp [h0]
    · have hm : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
      exact add_nonneg zero_le_one (Real.log_nonneg hm)
  induction k with
  | zero =>
    simp only [pow_zero, one_div, pow_one]
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log M
  | succ k ih =>
    have h0 : 0 ≤ ∑ m ∈ Icc 1 M, (natDivisorCount m : ℝ) ^ k / m :=
      sum_nonneg fun _ _ => by positivity
    calc
      _ ≤ (∑ m ∈ Icc 1 M, (natDivisorCount m : ℝ) ^ k / m) ^ 2 :=
        weightedDivisorMoment_step M k
      _ ≤ ((1 + Real.log (M : ℝ)) ^ (2 ^ k)) ^ 2 := pow_le_pow_left₀ h0 ih 2
      _ = _ := by rw [pow_succ (2 : ℕ), pow_mul]

/-- The unweighted divisor moment, with explicit exponent and constant. -/
theorem divisorMoment_le (M k : ℕ) (hM : 1 ≤ M) :
    (∑ m ∈ Icc 1 M, (natDivisorCount m : ℝ) ^ k) ≤
      (M : ℝ) * (1 + Real.log (M : ℝ)) ^ (2 ^ k - 1) := by
  induction k generalizing M with
  | zero => simp [Nat.card_Icc]
  | succ k ih =>
    let L := 1 + Real.log (M : ℝ)
    have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hL : 0 ≤ L := add_nonneg zero_le_one (Real.log_nonneg hMR)
    have hsplit : (∑ m ∈ Icc 1 M, (natDivisorCount m : ℝ) ^ (k + 1)) ≤
        ∑ d ∈ Icc 1 M, (natDivisorCount d : ℝ) ^ k *
          ∑ e ∈ Icc 1 (M / d), (natDivisorCount e : ℝ) ^ k := by
      calc
        _ ≤ ∑ m ∈ Icc 1 M, ∑ d ∈ m.divisors,
            (natDivisorCount d : ℝ) ^ k * (natDivisorCount (m / d) : ℝ) ^ k :=
          sum_le_sum fun _ hm => natDivisorCount_pow_succ_le (mem_Icc.mp hm).1 k
        _ = _ := by
          rw [sum_divisorSplits_eq M (fun d e => (natDivisorCount d : ℝ) ^ k * (natDivisorCount e : ℝ) ^ k)]
          simp only [mul_sum]
    calc
      _ ≤ _ := hsplit
      _ ≤ ∑ d ∈ Icc 1 M, (natDivisorCount d : ℝ) ^ k *
          ((M : ℝ) / d * L ^ (2 ^ k - 1)) := by
        refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_left ?_ (by positivity)
        obtain ⟨hd0, hdM⟩ := mem_Icc.mp hd
        have hU : 1 ≤ M / d := Nat.div_pos hdM hd0
        have hUM : M / d ≤ M := Nat.div_le_self _ _
        have hUR : (0 : ℝ) < (M / d : ℕ) := by exact_mod_cast hU
        have hUR' : ((M / d : ℕ) : ℝ) ≤ M := by exact_mod_cast hUM
        have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
        have hUL : 1 + Real.log (↑(M / d) : ℝ) ≤ L :=
          by exact add_le_add le_rfl (Real.log_le_log hUR hUR')
        have hUL0 : 0 ≤ 1 + Real.log (↑(M / d) : ℝ) :=
          by exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hU))
        refine (ih (M / d) hU).trans ?_
        refine mul_le_mul ((le_div_iff₀ hdR).2 ?_) (pow_le_pow_left₀ hUL0 hUL _)
          (pow_nonneg hUL0 _) (by positivity)
        exact_mod_cast Nat.div_mul_le_self M d
      _ = ((M : ℝ) * L ^ (2 ^ k - 1)) *
          ∑ d ∈ Icc 1 M, (natDivisorCount d : ℝ) ^ k / d := by
        rw [mul_sum]
        exact sum_congr rfl fun d _ => by simp only [div_eq_mul_inv]; ring
      _ ≤ ((M : ℝ) * L ^ (2 ^ k - 1)) * L ^ (2 ^ k) :=
        mul_le_mul_of_nonneg_left (weightedDivisorMoment_le M k) (by positivity)
      _ = _ := by
        rw [mul_assoc, ← pow_add]
        have hPow : (0 : ℕ) < 2 ^ k := pow_pos (by decide) _
        have hExp : 2 ^ k - 1 + 2 ^ k = 2 ^ (k + 1) - 1 := by
          rw [pow_succ]
          omega
        rw [hExp]

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanRestWeights

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- The first free factor of the genuine Vaughan remainder. -/
def b22VaughanMuFactor (V : ℕ) : ArithmeticFunction ℝ :=
  ((μ : ArithmeticFunction ℝ) - truncate (μ : ArithmeticFunction ℝ) V) * (ζ : ArithmeticFunction ℝ)

/-- The second free factor of the genuine Vaughan remainder. -/
def b22VaughanLambdaFactor (V : ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.vonMangoldt - truncate ArithmeticFunction.vonMangoldt V

theorem vaughanRest_eq_twoFactors (V : ℕ) :
    vaughanRest V = b22VaughanMuFactor V * b22VaughanLambdaFactor V := by
  unfold vaughanRest b22VaughanMuFactor b22VaughanLambdaFactor
  ac_rfl

theorem vaughanRest_apply_eq_divisorSum (V p : ℕ) :
    vaughanRest V p = ∑ u ∈ p.divisors, b22VaughanMuFactor V u * b22VaughanLambdaFactor V (p / u) := by
  rw [vaughanRest_eq_twoFactors, ArithmeticFunction.mul_apply]
  exact Nat.sum_divisorsAntidiagonal (fun u v => b22VaughanMuFactor V u * b22VaughanLambdaFactor V v)

theorem b22VaughanMuFactor_apply (V u : ℕ) :
    b22VaughanMuFactor V u = ∑ d ∈ u.divisors, if V < d then mu d else 0 := by
  rw [b22VaughanMuFactor, mul_comm]
  change ((ζ : ArithmeticFunction ℝ) • ((μ : ArithmeticFunction ℝ) - truncate (μ : ArithmeticFunction ℝ) V)) u = _
  rw [ArithmeticFunction.coe_zeta_smul_apply]
  refine sum_congr rfl fun d _ => ?_
  change mu d - (if d ≤ V then mu d else 0) = _
  by_cases h : d ≤ V
  · rw [ite_eq_left h, ite_eq_right (not_lt_of_ge h), sub_self]
  · rw [ite_eq_right h, ite_eq_left (lt_of_not_ge h), sub_zero]

theorem b22VaughanMuFactor_eq_zero {V u : ℕ} (hu : u ≤ V) :
    b22VaughanMuFactor V u = 0 := by
  rw [b22VaughanMuFactor_apply]
  refine sum_eq_zero fun d hd => ?_
  obtain ⟨hDiv, hne⟩ := Nat.mem_divisors.mp hd
  exact ite_eq_right (not_lt_of_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hDiv).trans hu))

theorem norm_b22VaughanMuFactor_le (V u : ℕ) :
    ‖b22VaughanMuFactor V u‖ ≤ (natDivisorCount u : ℝ) := by
  rw [b22VaughanMuFactor_apply]
  calc
    _ ≤ ∑ d ∈ u.divisors, ‖if V < d then mu d else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ u.divisors, (1 : ℝ) := by
      refine sum_le_sum fun d _ => ?_
      split_ifs
      · have habs : |mu d| ≤ 1 := by
          unfold mu
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
        simpa only [Real.norm_eq_abs] using habs
      · simp
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one, natDivisorCount]

theorem b22VaughanLambdaFactor_apply (V v : ℕ) :
    b22VaughanLambdaFactor V v = if V < v then lambda v else 0 := by
  change lambda v - (if v ≤ V then lambda v else 0) = _
  by_cases h : v ≤ V
  · rw [ite_eq_left h, ite_eq_right (not_lt_of_ge h), sub_self]
  · rw [ite_eq_right h, ite_eq_left (lt_of_not_ge h), sub_zero]

theorem b22VaughanLambdaFactor_eq_zero {V v : ℕ} (hv : v ≤ V) :
    b22VaughanLambdaFactor V v = 0 := by
  rw [b22VaughanLambdaFactor_apply, ite_eq_right (not_lt_of_ge hv)]

theorem norm_b22VaughanLambdaFactor_le_log (V v : ℕ) :
    ‖b22VaughanLambdaFactor V v‖ ≤ Real.log (v : ℝ) := by
  rw [b22VaughanLambdaFactor_apply]
  split_ifs
  · change ‖ArithmeticFunction.vonMangoldt v‖ ≤ Real.log (v : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact ArithmeticFunction.vonMangoldt_le_log
  · simpa only [norm_zero] using Real.log_natCast_nonneg v

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanMarks

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- Read a single von Mangoldt divisor of the genuine secondary Vaughan
remainder, with the actual cutoff at the short factor. -/
def b22VaughanMarkedRest (n r a k : ℕ) : ℝ :=
  if r ∈ k.divisors then b22VaughanLambdaFactor (b22SecondaryCutoff n a) r *
    b22VaughanMuFactor (b22SecondaryCutoff n a) (k / r) else 0

theorem b22VaughanMarkedRest_eq_zero_of_not_dvd {n r a k : ℕ} (h : ¬r ∣ k) :
    b22VaughanMarkedRest n r a k = 0 := by
  unfold b22VaughanMarkedRest
  exact ite_eq_right (fun hm => h (Nat.mem_divisors.mp hm).1)

theorem b22VaughanMarkedRest_eq_zero_of_cutoff {n r a k : ℕ} (h : r ≤ b22SecondaryCutoff n a) :
    b22VaughanMarkedRest n r a k = 0 := by
  simp [b22VaughanMarkedRest, b22VaughanLambdaFactor_eq_zero h]

theorem b22VaughanRest_eq_sum_divisor_marks (n a k : ℕ) :
    b22VaughanRest n a k = ∑ r ∈ k.divisors, b22VaughanMarkedRest n r a k := by
  let V := b22SecondaryCutoff n a
  let term (r : ℕ) := b22VaughanLambdaFactor V r * b22VaughanMuFactor V (k / r)
  have hExact : b22VaughanRest n a k = ∑ r ∈ k.divisors, term r := by
    unfold b22VaughanRest
    rw [vaughanRest_eq_twoFactors, mul_comm, ArithmeticFunction.mul_apply]
    exact Nat.sum_divisorsAntidiagonal fun r d => b22VaughanLambdaFactor V r * b22VaughanMuFactor V d
  rw [hExact]
  exact sum_congr rfl fun r hr => by simp [b22VaughanMarkedRest, term, V, hr]

/-- Every mark is an original divisor, and reassembling the marks is exactly
the original signed arithmetic function. -/
theorem b22VaughanRest_eq_sum_marks (n a k : ℕ) (hk : k ≤ n) :
    b22VaughanRest n a k = ∑ r ∈ Icc 1 n, b22VaughanMarkedRest n r a k := by
  have hSub : k.divisors ⊆ Icc 1 n := by
    intro r hr
    obtain ⟨hd, hk0⟩ := Nat.mem_divisors.mp hr
    have hkP := Nat.pos_of_ne_zero hk0
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hkP, (Nat.le_of_dvd hkP hd).trans hk⟩
  rw [b22VaughanRest_eq_sum_divisor_marks]
  exact sum_subset hSub (fun r _ hr => ite_eq_right hr)

theorem b22SecondaryCutoff_ge_cutoff {n a : ℕ} (hn : 1 ≤ n) (ha : 0 < a)
    (hCap : a ≤ edgeTwo n) : cutoff n ≤ b22SecondaryCutoff n a := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have haR : (a : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    (show (a : ℝ) ≤ edgeTwo n by exact_mod_cast hCap).trans
      (Nat.floor_le (by positivity))
  have hCutR : (cutoff n : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) :=
    Nat.floor_le (by positivity)
  have hPow : (↑(a * cutoff n : ℕ) : ℝ) ≤ (n : ℝ) ^ (111 / 256 : ℝ) := by
    push_cast
    calc
      _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) :=
        mul_le_mul haR hCutR (Nat.cast_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add (zero_lt_one.trans_le hnR)]
        exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  have hProd : a * cutoff n ≤ ⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊ := Nat.le_floor hPow
  apply Nat.le_sqrt.mpr
  apply (Nat.le_div_iff_mul_le ha).mpr
  calc
    _ = cutoff n * (a * cutoff n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hProd

theorem b22Atom_long_le {n : ℕ} {a : Atom} (ha : a ∈ atoms n .second) : a.long ≤ n :=
  (Nat.div_le_self _ _).trans (Nat.le_of_lt_succ (mem_range.mp (mem_sigma.mp ha).1))

theorem b22Atom_physical_eq_mul {n : ℕ} {a : Atom} (ha : a ∈ atoms n .second) :
    a.physical = a.short * a.long := by
  have haD := (Nat.mem_divisors.mp (mem_filter.mp (mem_sigma.mp (mem_sigma.mp ha).2).1).1).1
  exact (Nat.mul_div_cancel' haD).symm

theorem b22Atom_short_le_edgeTwo {n : ℕ} {a : Atom} (ha : a ∈ atoms n .second) :
    a.short ≤ edgeTwo n :=
  (mem_filter.mp (mem_sigma.mp (mem_sigma.mp ha).2).1).2.2.1

/-- Finite exact partition of the frozen bilateral kernel by both genuine
Vaughan divisor marks. -/
theorem b22SeparatedBilateral_eq_mark_pairs (n : ℕ) :
    b22SeparatedBilateralValue n = ∑ r ∈ Icc 1 n, ∑ s ∈ Icc 1 n,
      b22SeparatedWeighted n (b22VaughanMarkedRest n r) (b22VaughanMarkedRest n s) := by
  let A := atoms n .second
  let W (r : ℕ) (a : Atom) : ℂ := (a.weight (b22VaughanMarkedRest n r a.short) : ℂ)
  let K (a b : Atom) := kernel (wideArcs n)ᶜ ((a.physical : ℤ) + b.physical - n)
  let pair (a b : Atom) (r s : ℕ) : ℂ :=
    if ¬ balancedShorts n a b then W r a * W s b * K a b else 0
  have hAtom (a : Atom) (ha : a ∈ A) :
      (a.weight (b22VaughanRest n a.short) : ℂ) = ∑ r ∈ Icc 1 n, W r a := by
    simp only [W, Atom.weight, b22VaughanRest_eq_sum_marks n _ _ (b22Atom_long_le ha),
      Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
  calc
    _ = ∑ a ∈ A, ∑ b ∈ A, ∑ r ∈ Icc 1 n, ∑ s ∈ Icc 1 n, pair a b r s := by
      unfold b22SeparatedBilateralValue b22SeparatedWeighted
      refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
      by_cases h : ¬ balancedShorts n a b
      · rw [ite_eq_left h, hAtom a ha, hAtom b hb, sum_mul_sum, sum_mul]
        refine sum_congr rfl fun r _ => ?_
        rw [sum_mul]
        simp only [pair, ite_eq_left h, K]
      · simp [h, pair]
    _ = ∑ a ∈ A, ∑ r ∈ Icc 1 n, ∑ b ∈ A, ∑ s ∈ Icc 1 n, pair a b r s :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ r ∈ Icc 1 n, ∑ a ∈ A, ∑ b ∈ A, ∑ s ∈ Icc 1 n, pair a b r s := sum_comm
    _ = ∑ r ∈ Icc 1 n, ∑ a ∈ A, ∑ s ∈ Icc 1 n, ∑ b ∈ A, pair a b r s :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ r ∈ Icc 1 n, ∑ s ∈ Icc 1 n, ∑ a ∈ A, ∑ b ∈ A, pair a b r s :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := rfl

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PhysicalSupport

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

def b22PhysicalCutoff (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 48 : ℝ)⌋₊

/-- Remove physical addends with a large divisor shared with the target, or
with a square of a large integer. -/
def b22GoodPhysical (n m : ℕ) : Prop :=
  m.gcd n ≤ b22PhysicalCutoff n ∧ ∀ b > b22PhysicalCutoff n, ¬b ^ 2 ∣ m

def b22BadPhysicalSet (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun m => ¬b22GoodPhysical n m

theorem b22PhysicalCutoff_pos {n : ℕ} (hn : 1 ≤ n) : 0 < b22PhysicalCutoff n :=
  Nat.le_floor (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))

theorem b22PhysicalCutoff_le_self {n : ℕ} (hn : 1 ≤ n) : b22PhysicalCutoff n ≤ n :=
  Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num))

theorem b22PhysicalCutoff_cube_le_cutoff {n : ℕ} (hn : 1 ≤ n) :
    b22PhysicalCutoff n ^ 3 ≤ cutoff n := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  apply Nat.le_floor
  push_cast
  calc
    _ ≤ ((n : ℝ) ^ (1 / 48 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 3
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num

theorem b22PhysicalCutoff_rpow_le_two_mul {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (1 / 48 : ℝ) ≤ 2 * (b22PhysicalCutoff n : ℝ) := by
  have h := Nat.lt_floor_add_one ((n : ℝ) ^ (1 / 48 : ℝ))
  have hOne : (1 : ℝ) ≤ (b22PhysicalCutoff n : ℝ) := by exact_mod_cast b22PhysicalCutoff_pos hn
  change (n : ℝ) ^ (1 / 48 : ℝ) < (b22PhysicalCutoff n : ℝ) + 1 at h
  linarith only [h, hOne]

theorem b22Atom_physical_mem_Icc {n : ℕ} {a : Atom} (ha : a ∈ atoms n .second) :
    a.physical ∈ Icc 1 n := by
  have hP := (mem_sigma.mp (mem_sigma.mp ha).2).1
  have hNonzero := (Nat.mem_divisors.mp (mem_filter.mp hP).1).2
  exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hNonzero,
    Nat.le_of_lt_succ (mem_range.mp (mem_sigma.mp ha).1)⟩

theorem b22Atom_short_pos {n : ℕ} {a : Atom} (ha : a ∈ atoms n .second) : 0 < a.short := by
  have h := (mem_filter.mp (mem_sigma.mp (mem_sigma.mp ha).2).1).2.1
  exact (Nat.zero_le _).trans_lt h

theorem card_multiples_in_Icc_le_div {n d : ℕ} (hd : 0 < d) :
    (((Icc 1 n).filter fun m => d ∣ m).card : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hCast : (↑(n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) :=
    (le_div_iff₀ hdR).2 (by exact_mod_cast Nat.div_mul_le_self n d)
  exact (show (((Icc 1 n).filter fun m => d ∣ m).card : ℝ) ≤ ↑(n / d : ℕ) by
    exact_mod_cast card_multiples_in_Icc_le d n hd).trans hCast

/-- The inverse-square tail above a positive integer telescopes. -/
theorem reciprocal_square_tail_le {Y n : ℕ} (hY : 0 < Y) (hYn : Y ≤ n) :
    (∑ b ∈ Ico (Y + 1) (n + 1), ((b : ℝ) ^ 2)⁻¹) ≤ (Y : ℝ)⁻¹ := by
  let f (b : ℕ) := ((b : ℝ) - 1)⁻¹
  have hStep (b : ℕ) (hb : b ∈ Ico (Y + 1) (n + 1)) :
      ((b : ℝ) ^ 2)⁻¹ ≤ f b - f (b + 1) := by
    have hB : (1 : ℝ) < b := by
      exact_mod_cast (show 1 < b by have := (mem_Ico.mp hb).1; omega)
    have hB0 : (0 : ℝ) < b := zero_lt_one.trans hB
    have hB1 : 0 < (b : ℝ) - 1 := sub_pos.mpr hB
    dsimp only [f]
    push_cast
    rw [show (b : ℝ) + 1 - 1 = b by ring]
    field_simp [hB0.ne', hB1.ne']
    nlinarith only [hB]
  calc
    _ ≤ ∑ b ∈ Ico (Y + 1) (n + 1), (f b - f (b + 1)) := sum_le_sum hStep
    _ = -(∑ b ∈ Ico (Y + 1) (n + 1), (f (b + 1) - f b)) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ = (Y : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
      rw [sum_Ico_sub f (Nat.add_le_add_right hYn 1)]
      simp [f]
    _ ≤ _ := sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg _))

private theorem large_square_count_le {Y n : ℕ} (hY : 0 < Y) (hYn : Y ≤ n) :
    (((Icc 1 n).filter fun m => ∃ b > Y, b ^ 2 ∣ m).card : ℝ) ≤ (n : ℝ) / Y := by
  let I := Ico (Y + 1) (n + 1)
  let S (b : ℕ) := (Icc 1 n).filter fun m => b ^ 2 ∣ m
  have hSub : ((Icc 1 n).filter fun m => ∃ b > Y, b ^ 2 ∣ m) ⊆ I.biUnion S := by
    intro m hm
    obtain ⟨hmI, b, hb, hD⟩ := mem_filter.mp hm
    have hm0 := (mem_Icc.mp hmI).1
    have hb0 := (Nat.zero_le Y).trans_lt hb
    have hSquare := Nat.le_of_dvd hm0 hD
    have hle : b ≤ b ^ 2 := by
      have h := Nat.pow_le_pow_right hb0 (show 1 ≤ 2 by decide)
      simpa only [pow_one] using h
    have hbn : b ≤ n := hle.trans (hSquare.trans (mem_Icc.mp hmI).2)
    exact mem_biUnion.mpr ⟨b, mem_Ico.mpr ⟨hb, by omega⟩, mem_filter.mpr ⟨hmI, hD⟩⟩
  calc
    _ ≤ ∑ b ∈ I, ((S b).card : ℝ) := by exact_mod_cast (card_le_card hSub).trans card_biUnion_le
    _ ≤ ∑ b ∈ I, (n : ℝ) * (((b : ℝ) ^ 2)⁻¹) := by
      refine sum_le_sum fun b hb => ?_
      have hb0 : 0 < b := by have := (mem_Ico.mp hb).1; omega
      have h := card_multiples_in_Icc_le_div (n := n) (pow_pos hb0 2)
      simpa only [S, Nat.cast_pow, div_eq_mul_inv] using h
    _ = (n : ℝ) * ∑ b ∈ I, ((b : ℝ) ^ 2)⁻¹ := (mul_sum _ _ _).symm
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (reciprocal_square_tail_le hY hYn) (Nat.cast_nonneg _)

private theorem large_gcd_count_le {Y n : ℕ} (hY : 0 < Y) (hn : 1 ≤ n) :
    (((Icc 1 n).filter fun m => Y < m.gcd n).card : ℝ) ≤
      (n : ℝ) / Y * n.divisors.card := by
  let I := n.divisors.filter fun d => Y < d
  let S (d : ℕ) := (Icc 1 n).filter fun m => d ∣ m
  have hSub : ((Icc 1 n).filter fun m => Y < m.gcd n) ⊆ I.biUnion S := by
    intro m hm
    obtain ⟨hmI, hmG⟩ := mem_filter.mp hm
    exact mem_biUnion.mpr ⟨m.gcd n,
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right m n, by omega⟩, hmG⟩,
      mem_filter.mpr ⟨hmI, Nat.gcd_dvd_left m n⟩⟩
  have hYR : (0 : ℝ) < Y := by exact_mod_cast hY
  calc
    _ ≤ ∑ d ∈ I, ((S d).card : ℝ) := by exact_mod_cast (card_le_card hSub).trans card_biUnion_le
    _ ≤ ∑ _ ∈ I, (n : ℝ) / Y := by
      refine sum_le_sum fun d hd => ?_
      have hD := (mem_filter.mp hd).2
      exact (card_multiples_in_Icc_le_div (n := n) ((Nat.zero_le _).trans_lt hD)).trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hYR (by exact_mod_cast hD.le))
    _ = (I.card : ℝ) * ((n : ℝ) / Y) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card (filter_subset _ _))
        (by positivity)

/-- The removed positive physical frequencies have the claimed reciprocal
density, with the actual divisor count of the target. -/
theorem b22BadPhysicalSet_card_le {n : ℕ} (hn : 1 ≤ n) :
    ((b22BadPhysicalSet n).card : ℝ) ≤
      (n : ℝ) * ((n.divisors.card : ℝ) + 1) / (b22PhysicalCutoff n : ℝ) := by
  let Y := b22PhysicalCutoff n
  let A := (Icc 1 n).filter fun m => Y < m.gcd n
  let B := (Icc 1 n).filter fun m => ∃ b > Y, b ^ 2 ∣ m
  have hSub : b22BadPhysicalSet n ⊆ A ∪ B := by
    intro m hm
    obtain ⟨hmI, hmN⟩ := mem_filter.mp hm
    by_cases hG : m.gcd n ≤ Y
    · have hBad : ∃ b > Y, b ^ 2 ∣ m := by
        by_contra! h
        exact hmN ⟨hG, h⟩
      exact mem_union_right _ (mem_filter.mpr ⟨hmI, hBad⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hmI, lt_of_not_ge hG⟩)
  have hCard : ((b22BadPhysicalSet n).card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast (card_le_card hSub).trans (card_union_le A B)
  have hY : 0 < Y := b22PhysicalCutoff_pos hn
  calc
    _ ≤ _ := hCard
    _ ≤ (n : ℝ) / Y * n.divisors.card + (n : ℝ) / Y :=
      (add_le_add) (large_gcd_count_le hY hn) (large_square_count_le hY (b22PhysicalCutoff_le_self hn))
    _ = _ := by dsimp only [Y]; ring

def b22RestrictPhysical (P : ℕ → Prop) (u : ℕ → ℕ → ℝ) (a k : ℕ) : ℝ :=
  if P (a * k) then u a k else 0

def b22GoodVaughanRest (n : ℕ) : ℕ → ℕ → ℝ :=
  b22RestrictPhysical (b22GoodPhysical n) (b22VaughanRest n)

def b22GoodVaughanMark (n r : ℕ) : ℕ → ℕ → ℝ :=
  b22RestrictPhysical (b22GoodPhysical n) (b22VaughanMarkedRest n r)

def b22GoodPrimeMarks (n : ℕ) : Finset ℕ :=
  (Icc (cutoff n + 1) n).filter fun r => r.Prime ∧ ¬r ∣ n

/-- The physical cuts force every surviving Vaughan marker to be a true prime
above the original cutoff, coprime to the target and occurring once. -/
theorem b22GoodVaughanMark_support {n r : ℕ} {a : Atom}
    (hn : 1 ≤ n) (ha : a ∈ atoms n .second)
    (hMark : b22GoodVaughanMark n r a.short a.long ≠ 0) :
    r ∈ b22GoodPrimeMarks n ∧ r ∣ a.physical ∧ ¬r ^ 2 ∣ a.physical := by
  have hGood : b22GoodPhysical n a.physical := by
    by_contra hg
    exact hMark (by simp [b22GoodVaughanMark, b22RestrictPhysical, ← b22Atom_physical_eq_mul ha, hg])
  have hM : b22VaughanMarkedRest n r a.short a.long ≠ 0 := by
    simpa [b22GoodVaughanMark, b22RestrictPhysical, ← b22Atom_physical_eq_mul ha, hGood] using hMark
  have hDivMem : r ∈ a.long.divisors := by
    by_contra hd
    exact hM (by simp [b22VaughanMarkedRest, hd])
  have hrD := (Nat.mem_divisors.mp hDivMem).1
  have hrN := (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hDivMem).2) hrD).trans
    (b22Atom_long_le ha)
  have hrM : r ∣ a.physical := by
    rw [b22Atom_physical_eq_mul ha]
    exact dvd_mul_of_dvd_right hrD a.short
  have hrCut : b22SecondaryCutoff n a.short < r := by
    by_contra! h
    exact hM (b22VaughanMarkedRest_eq_zero_of_cutoff h)
  have hrLower := (b22PhysicalCutoff_cube_le_cutoff hn).trans_lt
    ((b22SecondaryCutoff_ge_cutoff hn (b22Atom_short_pos ha) (b22Atom_short_le_edgeTwo ha)).trans_lt hrCut)
  have hY0 := b22PhysicalCutoff_pos hn
  have hYleCube : b22PhysicalCutoff n ≤ b22PhysicalCutoff n ^ 3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hY0 (show 1 ≤ 3 by decide)
  have hYr := hYleCube.trans_lt hrLower
  have hNotN : ¬r ∣ n := by
    intro hd
    have hm0 : 0 < a.physical := (mem_Icc.mp (b22Atom_physical_mem_Icc ha)).1
    exact (not_le_of_gt hYr) ((Nat.le_of_dvd (Nat.gcd_pos_of_pos_left n hm0) (Nat.dvd_gcd hrM hd)).trans hGood.1)
  have hLam : lambda r ≠ 0 := by
    intro h
    exact hM (by simp [b22VaughanMarkedRest, b22VaughanLambdaFactor_apply, h])
  have hPP : IsPrimePow r := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hLam
  have hPrime : r.Prime := by
    by_contra hNp
    obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff r).mp hPP
    have hk2 : 2 ≤ k := by
      by_contra! h
      have he : k = 1 := by omega
      have hpEq : p = r := by simpa [he] using hpk
      exact hNp (hpEq ▸ hp)
    let b := p ^ (k / 2)
    have hBadSq : b ^ 2 ∣ r := by
      rw [← hpk]
      dsimp only [b]
      rw [← pow_mul]
      exact Nat.pow_dvd_pow p (by omega)
    have hLarge : r ≤ b ^ 3 := by
      rw [← hpk]
      dsimp only [b]
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hp.pos (by omega)
    have hbY : b22PhysicalCutoff n < b := by
      by_contra! h
      exact (not_le_of_gt hrLower) (hLarge.trans (Nat.pow_le_pow_left h 3))
    exact hGood.2 b hbY (hBadSq.trans hrM)
  exact ⟨mem_filter.mpr ⟨mem_Icc.mpr
    ⟨by have := (b22SecondaryCutoff_ge_cutoff hn (b22Atom_short_pos ha) (b22Atom_short_le_edgeTwo ha)).trans_lt hrCut
        omega, hrN⟩, hPrime, hNotN⟩, hrM, hGood.2 r hYr⟩

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22SharpRatioLabels

open Finset

namespace B22PrimeDenseNonzeroProof

/-- Rounding each endpoint separately changes their difference by less than one. -/
theorem floorDifference_error_lt_one (x y : ℝ) :
    |((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) - (x - y)| < 1 := by
  push_cast
  exact abs_lt.mpr ⟨by linarith [Int.floor_le y, Int.lt_floor_add_one x],
    by linarith [Int.floor_le x, Int.lt_floor_add_one y]⟩

/-- A gap in the real readings preserves a strict threshold under integer labels. -/
theorem floorDifference_strictCut_iff {x y t : ℝ} (hgap : 1 ≤ abs (|x - y| - t)) :
    ⌊t⌋ < |(⌊x⌋ - ⌊y⌋ : ℤ)| ↔ t < |x - y| := by
  rw [Int.floor_lt, Int.cast_abs]
  let z : ℝ := ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ)
  have hUpper : |z| - |x - y| < 1 :=
    (abs_sub_abs_le_abs_sub _ _).trans_lt (floorDifference_error_lt_one x y)
  have hLower : |x - y| - |z| < 1 := by
    refine (abs_sub_abs_le_abs_sub _ _).trans_lt ?_
    rw [abs_sub_comm]
    exact floorDifference_error_lt_one x y
  change t < |z| ↔ t < |x - y|
  constructor
  · intro h
    by_contra! hn
    rw [abs_of_nonpos (sub_nonpos.mpr hn)] at hgap
    linarith
  · intro h
    rw [abs_of_pos (sub_pos.mpr h)] at hgap
    linarith

/-- Moving the threshold between its adjacent readings preserves ties and
places it at least half the separation distance from every reading. -/
theorem finiteThreshold_with_margin (S : Finset ℝ) {δ t : ℝ}
    (hSep : ∀ x ∈ S, ∀ y ∈ S, x < y → δ ≤ y - x)
    (hLeft : ∃ x ∈ S, x ≤ t) (hRight : ∃ x ∈ S, t < x) :
    ∃ t' : ℝ, ∀ x ∈ S, (x ≤ t ↔ x ≤ t') ∧ δ / 2 ≤ |x - t'| := by
  let left := S.filter fun x => x ≤ t
  let right := S.filter fun x => t < x
  have hl : left.Nonempty := by simpa [left, Finset.Nonempty] using hLeft
  have hr : right.Nonempty := by simpa [right, Finset.Nonempty] using hRight
  let l := left.max' hl
  let r := right.min' hr
  have hlmem := mem_filter.mp (max'_mem left hl)
  have hrmem := mem_filter.mp (min'_mem right hr)
  have hGap : δ ≤ r - l := hSep l hlmem.1 r hrmem.1 (hlmem.2.trans_lt hrmem.2)
  refine ⟨(l + r) / 2, fun x hx => ?_⟩
  rcases le_or_gt x t with hx' | hx'
  · have hxl : x ≤ l := le_max' left x (mem_filter.mpr ⟨hx, hx'⟩)
    have hxmid : x ≤ (l + r) / 2 := by linarith
    refine ⟨iff_of_true hx' hxmid, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hxmid)]
    linarith
  · have hxr : r ≤ x := min'_le right x (mem_filter.mpr ⟨hx, hx'⟩)
    have hmid : (l + r) / 2 < x := by linarith
    refine ⟨iff_of_false hx'.not_ge hmid.not_ge, ?_⟩
    rw [abs_of_pos (sub_pos.mpr hmid)]
    linarith

/-- Distinct positive ratios with bounded numerator and denominator give
uniformly separated logarithmic readings. -/
theorem logRatio_sub_logRatio_ge {a b c d B : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (haB : a ≤ B) (hdB : d ≤ B) (hRatio : c * b < a * d) :
    1 / (B : ℝ) ^ 2 ≤ Real.log ((a : ℝ) / b) - Real.log ((c : ℝ) / d) := by
  let u := (a : ℝ) * d
  let v := (c : ℝ) * b
  have hu : 0 < u := mul_pos (by exact_mod_cast ha) (by exact_mod_cast hd)
  have hv : 0 < v := mul_pos (by exact_mod_cast hc) (by exact_mod_cast hb)
  have huB : u ≤ (B : ℝ) ^ 2 := by
    dsimp [u]
    exact_mod_cast (Nat.mul_le_mul haB hdB).trans_eq (pow_two B).symm
  have huv : v + 1 ≤ u := by
    dsimp [v, u]
    exact_mod_cast (show c * b + 1 ≤ a * d from hRatio)
  have hLogs : Real.log ((a : ℝ) / b) - Real.log ((c : ℝ) / d) = -Real.log (v / u) := by
    dsimp [v, u]
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    ring
  calc
    _ ≤ 1 / u := one_div_le_one_div_of_le hu huB
    _ ≤ (u - v) / u := div_le_div_of_nonneg_right (by linarith) hu.le
    _ = 1 - v / u := by rw [sub_div, div_self hu.ne']
    _ ≤ _ := by
      rw [hLogs]
      linarith [Real.log_le_sub_one_of_pos (div_pos hv hu)]

/-- A short-factor label at resolution finer than the gap between rational readings. -/
noncomputable def shortLogLabel (B a : ℕ) : ℤ :=
  ⌊(8 * (B : ℝ) ^ 2) * Real.log (a : ℝ)⌋

private theorem abs_log_ratio (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    |Real.log ((a : ℝ) / b)| = Real.log (((max a b : ℕ) : ℝ) / (min a b : ℕ)) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rcases le_total b a with h | h
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg]
    exact Real.log_nonneg ((le_div_iff₀ hb').2 (by simpa only [one_mul, Nat.cast_le] using h))
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos]
    · rw [Real.log_div ha'.ne' hb'.ne', Real.log_div hb'.ne' ha'.ne']
      ring
    · exact Real.log_nonpos (div_nonneg ha'.le hb'.le)
        ((div_le_iff₀ hb').2 (by simpa only [one_mul, Nat.cast_le] using h))

/-- Uniform bounds for all labels in the original short-factor range. -/
theorem shortLogLabel_bounds {B a : ℕ} (ha : 1 ≤ a) (hB : a ≤ B) :
    0 ≤ shortLogLabel B a ∧ shortLogLabel B a ≤ shortLogLabel B B := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hB' : (a : ℝ) ≤ B := by exact_mod_cast hB
  exact ⟨Int.floor_nonneg.mpr (mul_nonneg (by positivity) (Real.log_nonneg ha')),
    Int.floor_mono (mul_le_mul_of_nonneg_left
      (Real.log_le_log (zero_lt_one.trans_le ha') hB') (by positivity))⟩

/-- An odd period with room for all signed differences of the short labels. -/
noncomputable def shortRatioModulus (B : ℕ) : ℕ :=
  4 * ((shortLogLabel B B).toNat + 1) + 1

instance (B : ℕ) : NeZero (shortRatioModulus B) := ⟨by unfold shortRatioModulus; omega⟩

theorem shortRatioModulus_properties {B : ℕ} (hB : 0 < B) :
    2 * shortLogLabel B B < (shortRatioModulus B : ℤ) ∧
      shortRatioModulus B % 2 = 1 ∧ 3 ≤ shortRatioModulus B := by
  have hD := (shortLogLabel_bounds hB le_rfl).1
  unfold shortRatioModulus
  omega

theorem shortRatioModulus_log_le {B : ℕ} (hB : 0 < B) :
    Real.log (shortRatioModulus B : ℝ) ≤ Real.log 37 + 3 * Real.log B := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hD := (shortLogLabel_bounds hB le_rfl).1
  have hDUpper : (shortLogLabel B B : ℝ) ≤ 8 * (B : ℝ) ^ 3 := calc
    _ ≤ 8 * (B : ℝ) ^ 2 * Real.log B := Int.floor_le _
    _ ≤ 8 * (B : ℝ) ^ 2 * (B : ℝ) :=
      mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hB').trans (by linarith)) (by positivity)
    _ = _ := by ring
  have hCast : ((shortLogLabel B B).toNat : ℝ) = (shortLogLabel B B : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hD
  have hPow : (1 : ℝ) ≤ (B : ℝ) ^ 3 := one_le_pow₀ hB1
  have hBound : (shortRatioModulus B : ℝ) ≤ 37 * (B : ℝ) ^ 3 := by
    unfold shortRatioModulus
    push_cast
    rw [hCast]
    linarith
  have hN : (0 : ℝ) < shortRatioModulus B := by exact_mod_cast NeZero.pos (shortRatioModulus B)
  apply (Real.log_le_log hN hBound).trans_eq
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ hB'.ne'), Real.log_pow]
  norm_num

set_option maxHeartbeats 800000 in
/-- Every real threshold on the full short-factor grid is exactly an integer cut
on differences of one common set of labels. A threshold of `-1` admits every pair. -/
theorem shortLogLabel_realCut (B : ℕ) (hB : 0 < B) (s : ℝ) :
    ∃ d : ℤ, -1 ≤ d ∧ d ≤ shortLogLabel B B ∧
      ∀ a b : ℕ, 1 ≤ a → a ≤ B → 1 ≤ b → b ≤ B →
        (d < |shortLogLabel B a - shortLogLabel B b| ↔
          Real.exp s * ((min a b : ℕ) : ℝ) < ((max a b : ℕ) : ℝ)) := by
  classical
  let S := Icc 1 B ×ˢ Icc 1 B
  let reading : ℕ × ℕ → ℝ := fun p => |Real.log ((p.1 : ℝ) / p.2)|
  let R := S.image reading
  let K : ℝ := 8 * (B : ℝ) ^ 2
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hK : 0 < K := by dsimp [K]; positivity
  have hD : 0 ≤ shortLogLabel B B := (shortLogLabel_bounds hB le_rfl).1
  have hmem (a b : ℕ) (ha : 1 ≤ a) (haB : a ≤ B) (hb : 1 ≤ b) (hbB : b ≤ B) :
      reading (a, b) ∈ R :=
    mem_image_of_mem reading (mem_product.mpr ⟨mem_Icc.mpr ⟨ha, haB⟩, mem_Icc.mpr ⟨hb, hbB⟩⟩)
  have hReal (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
      s < reading (a, b) ↔ Real.exp s * ((min a b : ℕ) : ℝ) < ((max a b : ℕ) : ℝ) := by
    have hm : (0 : ℝ) < (min a b : ℕ) := by exact_mod_cast lt_min ha hb
    have hM : (0 : ℝ) < (max a b : ℕ) := by exact_mod_cast ha.trans (le_max_left a b)
    change s < |Real.log ((a : ℝ) / b)| ↔ _
    rw [abs_log_ratio a b ha hb, ← lt_div_iff₀ hm]
    exact Real.exp_lt_exp.symm.trans (by rw [Real.exp_log (div_pos hM hm)])
  have hRange : ∀ x ∈ R, 0 ≤ x ∧ x ≤ Real.log B := by
    intro x hx
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨⟨ha, haB⟩, ⟨hb, hbB⟩⟩ :=
      (mem_product.mp hp).imp (fun h => mem_Icc.mp h) (fun h => mem_Icc.mp h)
    refine ⟨abs_nonneg _, ?_⟩
    have hm : (1 : ℝ) ≤ (min a b : ℕ) := by exact_mod_cast le_min ha hb
    have hM : (0 : ℝ) < (max a b : ℕ) := by exact_mod_cast ha.trans (le_max_left a b)
    have hMB : ((max a b : ℕ) : ℝ) ≤ B := by exact_mod_cast max_le haB hbB
    change |Real.log ((a : ℝ) / b)| ≤ _
    rw [abs_log_ratio a b ha hb]
    exact Real.log_le_log (div_pos hM (by positivity))
      ((div_le_self hM.le hm).trans hMB)
  have hSep : ∀ x ∈ R, ∀ y ∈ R, x < y → 1 / (B : ℝ) ^ 2 ≤ y - x := by
    intro x hx y hy hxy
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨⟨c, e⟩, hq, rfl⟩ := mem_image.mp hy
    obtain ⟨⟨ha, haB⟩, ⟨hb, hbB⟩⟩ :=
      (mem_product.mp hp).imp (fun h => mem_Icc.mp h) (fun h => mem_Icc.mp h)
    obtain ⟨⟨hc, hcB⟩, ⟨he, heB⟩⟩ :=
      (mem_product.mp hq).imp (fun h => mem_Icc.mp h) (fun h => mem_Icc.mp h)
    change |Real.log ((a : ℝ) / b)| < |Real.log ((c : ℝ) / e)| at hxy
    rw [abs_log_ratio a b ha hb, abs_log_ratio c e hc he] at hxy
    have hLowPos : (0 : ℝ) < (min a b : ℕ) := by exact_mod_cast lt_min ha hb
    have hHighPos : (0 : ℝ) < (min c e : ℕ) := by exact_mod_cast lt_min hc he
    have haPos : (0 : ℝ) < (max a b : ℕ) := by exact_mod_cast ha.trans (le_max_left a b)
    have hcPos : (0 : ℝ) < (max c e : ℕ) := by exact_mod_cast hc.trans (le_max_left c e)
    have hRat := (Real.log_lt_log_iff (div_pos haPos hLowPos) (div_pos hcPos hHighPos)).mp hxy
    have hCross := (div_lt_div_iff₀ hLowPos hHighPos).mp hRat
    change 1 / (B : ℝ) ^ 2 ≤ |Real.log ((c : ℝ) / e)| - |Real.log ((a : ℝ) / b)|
    rw [abs_log_ratio a b ha hb, abs_log_ratio c e hc he]
    exact logRatio_sub_logRatio_ge (hc.trans (le_max_left c e)) (lt_min hc he)
      (ha.trans (le_max_left a b)) (lt_min ha hb) (max_le hcB heB) (le_trans (min_le_left a b) haB)
      (by exact_mod_cast hCross)
  by_cases hL : ∃ x ∈ R, x ≤ s
  · by_cases hR : ∃ x ∈ R, s < x
    · obtain ⟨t, ht⟩ := finiteThreshold_with_margin R hSep hL hR
      obtain ⟨l, hl, hl'⟩ := hL
      obtain ⟨r, hr, hr'⟩ := hR
      have htB : t ≤ Real.log B := (lt_of_not_ge (fun h => hr'.not_ge ((ht r hr).1.mpr h))).le.trans
        (hRange r hr).2
      refine ⟨⌊K * t⌋, ?_, Int.floor_mono (mul_le_mul_of_nonneg_left htB hK.le), ?_⟩
      · have ht0 := (hRange l hl).1.trans ((ht l hl).1.mp hl')
        exact (by omega : (-1 : ℤ) ≤ 0).trans (Int.floor_nonneg.mpr (mul_nonneg hK.le ht0))
      · intro a b ha haB hb hbB
        have hT := ht _ (hmem a b ha haB hb hbB)
        have hscaled : |K * Real.log (a : ℝ) - K * Real.log (b : ℝ)| = K * reading (a, b) := by
          change _ = K * |Real.log ((a : ℝ) / b)|
          rw [← mul_sub, abs_mul, abs_of_pos hK, Real.log_div (by positivity) (by positivity)]
        have hgap : 1 ≤ abs (|K * Real.log (a : ℝ) - K * Real.log (b : ℝ)| - K * t) := by
          rw [hscaled, ← mul_sub, abs_mul, abs_of_pos hK]
          refine le_trans ?_ (mul_le_mul_of_nonneg_left hT.2 hK.le)
          dsimp [K]
          field_simp [hB'.ne']
          norm_num
        change ⌊K * t⌋ < |(⌊K * Real.log (a : ℝ)⌋ - ⌊K * Real.log (b : ℝ)⌋ : ℤ)| ↔ _
        rw [floorDifference_strictCut_iff hgap, hscaled, mul_lt_mul_iff_right₀ hK, ← hReal a b ha hb]
        simpa only [not_le] using hT.1.not.symm
    · refine ⟨shortLogLabel B B, (by omega), le_rfl, ?_⟩
      intro a b ha haB hb hbB
      have ha' := shortLogLabel_bounds ha haB
      have hb' := shortLogLabel_bounds hb hbB
      have hab : |shortLogLabel B a - shortLogLabel B b| ≤ shortLogLabel B B := abs_le.mpr
        ⟨by omega, by omega⟩
      exact iff_of_false hab.not_gt (fun h => hR ⟨_, hmem _ _ ha haB hb hbB, (hReal _ _ ha hb).mpr h⟩)
  · refine ⟨-1, le_rfl, by omega, ?_⟩
    intro a b ha haB hb hbB
    rw [← hReal a b ha hb]
    exact iff_of_true ((by omega : (-1 : ℤ) < 0).trans_le (abs_nonneg _))
      (lt_of_not_ge fun h => hL ⟨_, hmem _ _ ha haB hb hbB, h⟩)

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22RatioFourier

open Finset

namespace B22PrimeDenseNonzeroProof

noncomputable section

variable {N : ℕ} [NeZero N]

/-- Normalize the discrete Fourier coefficients so inversion is a sum of characters. -/
def normalizedDFT (f : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  (N : ℂ)⁻¹ * ZMod.dft f k

theorem normalizedDFT_sub (f : ZMod N → ℂ) (a b : ZMod N) :
    f (a - b) = ∑ k : ZMod N, normalizedDFT f k *
      ZMod.stdAddChar (k * a) * ZMod.stdAddChar (-(k * b)) := by
  have h := congrFun (ZMod.dft.symm_apply_apply f) (a - b)
  rw [ZMod.invDFT_apply] at h
  rw [← h]
  simp only [smul_eq_mul, mul_sum, normalizedDFT]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
  ring

/-- The indicator of the part outside the centered interval `[-d,d]`. -/
def centeredShortCut (d : ℤ) (x : ZMod N) : ℂ :=
  if d < |x.valMinAbs| then 1 else 0

/-- A single envelope for all centered cuts at this modulus. -/
def centeredCutEnvelope (k : ZMod N) : ℝ :=
  if k.valMinAbs = 0 then 1 else 1 / (2 * |(k.valMinAbs : ℝ)|)

omit [NeZero N] in
theorem centeredCutEnvelope_nonneg (k : ZMod N) : 0 ≤ centeredCutEnvelope k := by
  unfold centeredCutEnvelope
  split_ifs <;> positivity

private theorem sum_centeredInterval {A : Type*} [AddCommMonoid A]
    (f : ZMod N → A) {d : ℤ} (hd : 2 * d < (N : ℤ)) :
    ∑ x : ZMod N, (if |x.valMinAbs| ≤ d then f x else 0) =
      ∑ x ∈ Icc (-d) d, f (x : ZMod N) := by
  classical
  rw [← sum_filter]
  refine sum_bij (fun x _ => x.valMinAbs) ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_Icc.mpr (abs_le.mp (mem_filter.mp hx).2)
  · exact fun _ _ _ _ h => ZMod.injective_valMinAbs h
  · intro x hx
    obtain ⟨hl, hu⟩ := mem_Icc.mp hx
    have hv : (x : ZMod N).valMinAbs = x := (ZMod.valMinAbs_spec _ _).2
      ⟨rfl, ⟨by omega, by omega⟩⟩
    refine ⟨(x : ZMod N), mem_filter.mpr ⟨mem_univ _, ?_⟩, hv⟩
    rw [hv]
    exact abs_le.mpr ⟨hl, hu⟩
  · intro x _
    rw [ZMod.coe_valMinAbs]

private theorem norm_stdAddChar (x : ZMod N) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  simp

private theorem centeredInterval_geometric (d : ℤ) (k : ZMod N) :
    ∑ x ∈ Icc (-d) d, ZMod.stdAddChar (-( (x : ZMod N) * k)) =
      ZMod.stdAddChar ((d : ZMod N) * k) *
        ∑ j ∈ range (2 * d + 1).toNat, (ZMod.stdAddChar (-k)) ^ j := by
  rw [mul_sum]
  symm
  refine sum_bij (fun j _ => (j : ℤ) - d) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := mem_range.mp hj
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i _ j _ hij
    omega
  · intro x hx
    obtain ⟨hl, hu⟩ := mem_Icc.mp hx
    exact ⟨(x + d).toNat, mem_range.mpr (by omega), by omega⟩
  · intro j _
    rw [← (ZMod.stdAddChar (N := N)).map_nsmul_eq_pow, nsmul_eq_mul,
      ← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    ring

private theorem centeredCut_dft_mul_chord_le {d : ℤ} (hd : 2 * d < (N : ℤ))
    {k : ZMod N} (hk : k ≠ 0) :
    ‖ZMod.dft (centeredShortCut d) k‖ * ‖ZMod.stdAddChar (-k) - 1‖ ≤ 2 := by
  have hZero : ∑ x : ZMod N, ZMod.stdAddChar (-(x * k)) = 0 := by
    simp only [mul_comm _ k, ← neg_mul]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N (neg_ne_zero.mpr hk))
  have hCut : ZMod.dft (centeredShortCut d) k =
      -(∑ x ∈ Icc (-d) d, ZMod.stdAddChar (-( (x : ZMod N) * k))) := by
    rw [ZMod.dft_apply]
    calc
      _ = ∑ x : ZMod N, (ZMod.stdAddChar (-(x * k)) -
          if |x.valMinAbs| ≤ d then ZMod.stdAddChar (-(x * k)) else 0) := by
        refine sum_congr rfl fun x _ => ?_
        by_cases hx : |x.valMinAbs| ≤ d
        · simp [centeredShortCut, hx, not_lt_of_ge hx]
        · simp [centeredShortCut, hx, lt_of_not_ge hx]
      _ = _ := by rw [sum_sub_distrib, hZero, zero_sub, sum_centeredInterval _ hd]
  rw [hCut, norm_neg, centeredInterval_geometric, norm_mul, norm_stdAddChar, one_mul, ← norm_mul,
    geom_sum_mul]
  exact (norm_sub_le _ _).trans_eq (by rw [norm_pow, norm_stdAddChar, one_pow, norm_one]; norm_num)

private theorem stdAddChar_chord_lower (k : ZMod N) :
    4 * |(k.valMinAbs : ℝ)| / (N : ℝ) ≤ ‖ZMod.stdAddChar k - 1‖ := by
  let u : ℝ := k.valMinAbs
  let r : ℝ := Real.pi * u / N
  have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hPos : u * 2 ≤ (N : ℝ) := by
    dsimp only [u]
    exact_mod_cast (ZMod.valMinAbs_mem_Ioc k).2
  have hNeg : -(N : ℝ) < u * 2 := by
    dsimp only [u]
    exact_mod_cast (ZMod.valMinAbs_mem_Ioc k).1
  have hU : |u| ≤ (N : ℝ) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hr : |r| ≤ Real.pi / 2 := by
    dsimp [r]
    rw [abs_div, abs_mul, abs_of_pos hN, abs_of_pos Real.pi_pos]
    exact (div_le_iff₀ hN).2 (by
      have h := mul_le_mul_of_nonneg_left hU Real.pi_pos.le
      linarith only [h, (show Real.pi * (↑N / 2) = Real.pi / 2 * ↑N by ring)])
  have hExp : ZMod.stdAddChar k = Complex.exp (Complex.I * ((2 * r : ℝ) : ℂ)) := by
    calc
      _ = ZMod.stdAddChar (k.valMinAbs : ZMod N) := by rw [ZMod.coe_valMinAbs]
      _ = _ := by
        rw [ZMod.stdAddChar_coe]
        congr 1
        dsimp [r, u]
        push_cast
        ring
  have hSin := Real.mul_abs_le_abs_sin hr
  rw [hExp, Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ (by norm_num),
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ = 2 * (2 / Real.pi * |r|) := by
      dsimp [r, u]
      rw [abs_div, abs_mul, abs_of_pos hN, abs_of_pos Real.pi_pos]
      field_simp [Real.pi_ne_zero]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hSin (by norm_num)

theorem normalizedDFT_centeredShortCut_le {d : ℤ} (hd : 2 * d < (N : ℤ)) (k : ZMod N) :
    ‖normalizedDFT (centeredShortCut d) k‖ ≤ centeredCutEnvelope k := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  by_cases hk : k = 0
  · subst k
    rw [centeredCutEnvelope, ZMod.valMinAbs_zero, ite_eq_left rfl, normalizedDFT, norm_mul,
      norm_inv, Complex.norm_natCast, ZMod.dft_apply_zero]
    have hSum : ‖∑ x : ZMod N, centeredShortCut d x‖ ≤ N := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _x : ZMod N, (1 : ℝ) := by
          refine sum_le_sum fun x _ => ?_
          unfold centeredShortCut
          split_ifs <;> simp
        _ = _ := by simp
    exact (mul_le_mul_of_nonneg_left hSum (inv_nonneg.mpr hN.le)).trans_eq
      (inv_mul_cancel₀ hN.ne')
  · have hval : k.valMinAbs ≠ 0 := fun h => hk (ZMod.valMinAbs_inj.mp (by simpa using h))
    have hD : 0 < |(k.valMinAbs : ℝ)| := abs_pos.mpr (by exact_mod_cast hval)
    have hChord := stdAddChar_chord_lower (-k)
    have hAbs : |((-k).valMinAbs : ℝ)| = |(k.valMinAbs : ℝ)| := by
      simp only [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, ZMod.natAbs_valMinAbs_neg]
    rw [hAbs] at hChord
    have hProd := centeredCut_dft_mul_chord_le hd hk
    have hDft := (le_div_iff₀ (show 0 < 4 * |(k.valMinAbs : ℝ)| / (N : ℝ) by positivity)).2
      ((mul_le_mul_of_nonneg_left hChord (norm_nonneg _)).trans hProd)
    rw [centeredCutEnvelope, ite_eq_right hval, normalizedDFT, norm_mul, norm_inv, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left hDft (inv_nonneg.mpr hN.le)).trans_eq ?_
    field_simp [hD.ne', hN.ne']
    ring

private theorem sum_symmetric_integer_interval (M : ℕ) (f : ℤ → ℝ) :
    (∑ i ∈ Icc (-(M : ℤ)) (M : ℤ), f i) =
      f 0 + ∑ j ∈ Icc 1 M, (f (j : ℤ) + f (-(j : ℤ))) := by
  let P : Finset ℤ := Icc 1 (M : ℤ)
  let Q := P.map (Equiv.neg ℤ).toEmbedding
  have memQ (i : ℤ) : i ∈ Q ↔ -i ∈ P := by
    change i ∈ P.map (Equiv.neg ℤ).toEmbedding ↔ _
    rw [mem_map]
    constructor
    · rintro ⟨j, hj, heq⟩
      change -j = i at heq
      rwa [show -i = j by omega]
    · exact fun hi => ⟨-i, hi, neg_neg i⟩
  have hSplit : Icc (-(M : ℤ)) (M : ℤ) = insert 0 (P ∪ Q) := by
    ext i
    simp only [mem_insert, mem_union, memQ, P, mem_Icc]
    have hM : (0 : ℤ) ≤ M := by positivity
    omega
  have hZero : (0 : ℤ) ∉ P ∪ Q := by
    simp [memQ, P]
  have hDisjoint : Disjoint P Q := disjoint_left.mpr fun i hi hj => by
    have hi' := (mem_Icc.mp hi).1
    have hj' := (mem_Icc.mp ((memQ i).mp hj)).1
    omega
  have hCast :
      (∑ j ∈ Icc 1 M, (f (j : ℤ) + f (-(j : ℤ)))) = ∑ i ∈ P, (f i + f (-i)) := by
    refine sum_bij (fun j _ => (j : ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      obtain ⟨hl, hr⟩ := mem_Icc.mp hj
      exact mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
    · exact fun _ _ _ _ h => Int.ofNat_inj.mp h
    · intro i hi
      obtain ⟨hl, hr⟩ := mem_Icc.mp hi
      exact ⟨i.toNat, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  rw [hSplit, sum_insert hZero, sum_union hDisjoint, hCast, sum_add_distrib]
  simp only [Q, sum_map, Equiv.toEmbedding_apply, Equiv.neg_apply]

/-- The common envelope has logarithmic mass. The modulus used by the short-factor
labels is odd, so every centered integer up to its half-range occurs exactly once. -/
theorem centeredCutEnvelope_sum_le (hOdd : N % 2 = 1) (hN : 3 ≤ N) :
    ∑ k : ZMod N, centeredCutEnvelope k ≤ 2 + Real.log N := by
  let M := N / 2
  let f : ℤ → ℝ := fun j => if j = 0 then 1 else 1 / (2 * |(j : ℝ)|)
  have hMN : 2 * (M : ℤ) < (N : ℤ) := by dsimp [M]; omega
  have hFull (x : ZMod N) : |x.valMinAbs| ≤ (M : ℤ) := by
    have h : (x.valMinAbs.natAbs : ℤ) ≤ (M : ℤ) := by
      exact_mod_cast ZMod.natAbs_valMinAbs_le x
    simpa only [Int.natCast_natAbs] using h
  have hExpand : (∑ k : ZMod N, centeredCutEnvelope k) = ∑ j ∈ Icc (-(M : ℤ)) (M : ℤ), f j := by
    calc
      _ = ∑ j ∈ Icc (-(M : ℤ)) (M : ℤ), centeredCutEnvelope (j : ZMod N) := by
        simpa only [hFull, ite_true] using sum_centeredInterval centeredCutEnvelope hMN
      _ = _ := by
        refine sum_congr rfl fun j hj => ?_
        obtain ⟨hl, hr⟩ := mem_Icc.mp hj
        have hv : (j : ZMod N).valMinAbs = j := (ZMod.valMinAbs_spec _ _).2
          ⟨rfl, ⟨by omega, by omega⟩⟩
        rw [centeredCutEnvelope, hv]
  have hPair (j : ℕ) (hj : j ∈ Icc 1 M) :
      f (j : ℤ) + f (-(j : ℤ)) = (j : ℝ)⁻¹ := by
    have hj' := (mem_Icc.mp hj).1
    have hj0 : (j : ℤ) ≠ 0 := by omega
    have hjR : (0 : ℝ) < j := by exact_mod_cast hj'
    simp only [f, hj0, neg_eq_zero, ite_false, Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg hjR.le]
    field_simp
    ring
  have hM : 0 < M := by dsimp [M]; omega
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hML : Real.log M ≤ Real.log N := Real.log_le_log hM'
    (by exact_mod_cast (Nat.div_le_self N 2))
  have hH : (∑ j ∈ Icc 1 M, (j : ℝ)⁻¹) ≤ 1 + Real.log M := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log M
  rw [hExpand, sum_symmetric_integer_interval, show f 0 = 1 by simp [f],
    sum_congr rfl hPair]
  linarith only [hH, hML]

open scoped Classical in
/-- A sharp ratio cutoff factors exactly into fixed phases on the two coordinates.
The coefficient envelope is independent of the real threshold. -/
theorem shortLogLabel_fourierCut (B : ℕ) (hB : 0 < B) (s : ℝ)
    (hN : 2 * shortLogLabel B B < (N : ℤ)) :
    ∃ c : ZMod N → ℂ, (∀ k, ‖c k‖ ≤ centeredCutEnvelope k) ∧
      ∀ a b : ℕ, 1 ≤ a → a ≤ B → 1 ≤ b → b ≤ B →
        (if Real.exp s * min (a : ℝ) b < max (a : ℝ) b then (1 : ℂ) else 0) =
          ∑ k : ZMod N, c k * ZMod.stdAddChar (k * (shortLogLabel B a : ZMod N)) *
            ZMod.stdAddChar (-(k * (shortLogLabel B b : ZMod N))) := by
  obtain ⟨d, _, hd, hcut⟩ := shortLogLabel_realCut B hB s
  refine ⟨normalizedDFT (centeredShortCut d), normalizedDFT_centeredShortCut_le (by omega), ?_⟩
  intro a b ha haB hb hbB
  have ha' := shortLogLabel_bounds ha haB
  have hb' := shortLogLabel_bounds hb hbB
  let z := shortLogLabel B a - shortLogLabel B b
  have hz : (z : ZMod N).valMinAbs = z := (ZMod.valMinAbs_spec _ _).2
    ⟨rfl, ⟨by dsimp [z]; omega, by dsimp [z]; omega⟩⟩
  have hCondition : (Real.exp s * min (a : ℝ) b < max (a : ℝ) b) ↔ d < |z| := by
    simpa only [Nat.cast_min, Nat.cast_max, z] using (hcut a b ha haB hb hbB).symm
  rw [← normalizedDFT_sub, ← Int.cast_sub]
  change _ = centeredShortCut d (z : ZMod N)
  simp only [hCondition, centeredShortCut, hz]

/-- A logarithmic common envelope at the uniform short-label modulus. -/
theorem shortRatioEnvelope_sum_le (B : ℕ) (hB : 0 < B) :
    ∑ k : ZMod (shortRatioModulus B), centeredCutEnvelope k ≤ 2 + Real.log 37 + 3 * Real.log B := by
  have hMod := shortRatioModulus_properties hB
  exact (centeredCutEnvelope_sum_le hMod.2.1 hMod.2.2).trans (by
    linarith only [shortRatioModulus_log_le hB])

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22TargetEnergy

open Finset MeasureTheory Set

namespace B22PrimeDenseNonzeroProof

/-- A uniform finite cover transfers targetwise coefficients to the second moments
of a common collection of coefficients. Each target may choose different terms. -/
theorem varyingTargetEnergy_le {ι κ : Type*}
    (T : Finset ι) (boxes : Finset κ) (use : ι → Finset κ) (limit : ℕ)
    (F : ι → ℂ) (coeff : κ → ι → ℂ) (w : ι → κ → ℂ) (mass : κ → ℝ)
    (hSub : ∀ n ∈ T, use n ⊆ boxes)
    (hSize : ∀ n ∈ T, (use n).card ≤ limit)
    (hWeight : ∀ n ∈ T, ∀ k ∈ use n, ‖w n k‖ ≤ 1)
    (hF : ∀ n ∈ T, F n = ∑ k ∈ use n, w n k * coeff k n)
    (hMass : ∀ k ∈ boxes, ∑ n ∈ T, ‖coeff k n‖ ^ 2 ≤ mass k) :
    ∑ n ∈ T, ‖F n‖ ^ 2 ≤ (limit : ℝ) * ∑ k ∈ boxes, mass k := by
  calc
    _ ≤ ∑ n ∈ T, (limit : ℝ) * ∑ k ∈ boxes, ‖coeff k n‖ ^ 2 := by
      refine sum_le_sum fun n hn => ?_
      have hNorm : ‖F n‖ ≤ ∑ k ∈ use n, ‖coeff k n‖ := by
        rw [hF n hn]
        refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hWeight n hn k hk)
      have hCauchy := sum_mul_sq_le_sq_mul_sq (use n) (fun _ => (1 : ℝ)) (fun k => ‖coeff k n‖)
      have hSize' : ((use n).card : ℝ) ≤ limit := by exact_mod_cast hSize n hn
      calc
        _ ≤ (∑ k ∈ use n, ‖coeff k n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
        _ ≤ ((use n).card : ℝ) * ∑ k ∈ use n, ‖coeff k n‖ ^ 2 := by simpa using hCauchy
        _ ≤ _ := mul_le_mul hSize'
          (sum_le_sum_of_subset_of_nonneg (hSub n hn) (fun k _ _ => sq_nonneg ‖coeff k n‖))
          (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    _ = (limit : ℝ) * ∑ k ∈ boxes, ∑ n ∈ T, ‖coeff k n‖ ^ 2 := by
      rw [← mul_sum, sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum hMass) (Nat.cast_nonneg _)

/-- Bessel's inequality after a target-dependent choice from a fixed family of functions. -/
theorem varyingFourierTargetEnergy_le {κ : Type*}
    (T : Finset ℤ) (boxes : Finset κ) (use : ℤ → Finset κ) (limit : ℕ)
    (F : ℤ → ℂ) (g : κ → ℝ → ℂ) (w : ℤ → κ → ℂ)
    (hSub : ∀ n ∈ T, use n ⊆ boxes)
    (hSize : ∀ n ∈ T, (use n).card ≤ limit)
    (hWeight : ∀ n ∈ T, ∀ k ∈ use n, ‖w n k‖ ≤ 1)
    (hF : ∀ n ∈ T, F n =
      ∑ k ∈ use n, w n k * fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) (g k) n)
    (hL2 : ∀ k ∈ boxes, MemLp (g k) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    ∑ n ∈ T, ‖F n‖ ^ 2 ≤
      (limit : ℝ) * ∑ k ∈ boxes, ∫ t in (0 : ℝ)..1, ‖g k t‖ ^ 2 := by
  refine varyingTargetEnergy_le T boxes use limit F
    (fun k => fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) (g k)) w
    (fun k => ∫ t in (0 : ℝ)..1, ‖g k t‖ ^ 2) hSub hSize hWeight hF ?_
  intro k hk
  have hParseval := hasSum_sq_fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) (hL2 k hk)
  exact (hParseval.summable.sum_le_tsum T (fun i _ => sq_nonneg _)).trans_eq
    (by simpa using hParseval.tsum_eq)

/-- A common absolute envelope allows the Fourier coefficients of the cutoff to
vary with the target, at the cost of the square of the envelope's mass. -/
theorem varyingWeightedTargetEnergy_le {ι κ : Type*}
    (T : Finset ι) (frequencies : Finset κ) (F : ι → ℂ)
    (coeff w : ι → κ → ℂ) (envelope : κ → ℝ) (budget : ℝ)
    (hWeight : ∀ n ∈ T, ∀ k ∈ frequencies, ‖w n k‖ ≤ envelope k)
    (hEnvelope : ∀ k ∈ frequencies, 0 ≤ envelope k)
    (hF : ∀ n ∈ T, F n = ∑ k ∈ frequencies, w n k * coeff n k)
    (hBudget : ∀ k ∈ frequencies, ∑ n ∈ T, ‖coeff n k‖ ^ 2 ≤ budget) :
    ∑ n ∈ T, ‖F n‖ ^ 2 ≤ (∑ k ∈ frequencies, envelope k) ^ 2 * budget := by
  let W := ∑ k ∈ frequencies, envelope k
  have hW : 0 ≤ W := sum_nonneg hEnvelope
  have hLocal (n : ι) (hn : n ∈ T) :
      ‖F n‖ ^ 2 ≤ W * ∑ k ∈ frequencies, envelope k * ‖coeff n k‖ ^ 2 := by
    have hNorm : ‖F n‖ ≤ ∑ k ∈ frequencies, envelope k * ‖coeff n k‖ := by
      rw [hF n hn]
      refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hWeight n hn k hk) (norm_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans ?_
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul frequencies hEnvelope
      (fun k hk => mul_nonneg (hEnvelope k hk) (sq_nonneg _)) fun k _ => by
        rw [mul_pow]
        ring_nf
        exact le_rfl
  calc
    _ ≤ ∑ n ∈ T, W * ∑ k ∈ frequencies, envelope k * ‖coeff n k‖ ^ 2 := sum_le_sum hLocal
    _ = W * ∑ k ∈ frequencies, envelope k * ∑ n ∈ T, ‖coeff n k‖ ^ 2 := by
      rw [← mul_sum, sum_comm]
      congr 1
      exact sum_congr rfl fun k _ => (mul_sum ..).symm
    _ ≤ W * ∑ k ∈ frequencies, envelope k * budget :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_left (hBudget k hk) (hEnvelope k hk)) hW
    _ = _ := by rw [← sum_mul, ← mul_assoc, ← pow_two]

/-- An energy budget bounds the number of targets exceeding a fixed threshold. -/
theorem count_large_targets_mul_sq_le {ι : Type*} (T : Finset ι) (F : ι → ℂ)
    {threshold : ℝ} (hThreshold : 0 ≤ threshold) :
    ((T.filter fun n => threshold ≤ ‖F n‖).card : ℝ) * threshold ^ 2 ≤
      ∑ n ∈ T, ‖F n‖ ^ 2 := by
  let S := T.filter fun n => threshold ≤ ‖F n‖
  calc
    _ = ∑ _n ∈ S, threshold ^ 2 := by simp [S, sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ S, ‖F n‖ ^ 2 := by
      exact sum_le_sum fun n hn => pow_le_pow_left₀ hThreshold (mem_filter.mp hn).2 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

/-- The quantitative exception bound obtained from an `X ^ (8 / 3)` budget. -/
theorem count_large_targets_le_of_eightThirds_energy {ι : Type*} (T : Finset ι) (F : ι → ℂ)
    {X L C : ℝ} (K J : ℕ) (hX : 0 < X) (hL : 0 < L)
    (hEnergy : ∑ n ∈ T, ‖F n‖ ^ 2 ≤ C * X ^ (8 / 3 : ℝ) * L ^ K) :
    ((T.filter fun n => X / L ^ J ≤ ‖F n‖).card : ℝ) ≤
      C * X ^ (2 / 3 : ℝ) * L ^ (K + 2 * J) := by
  have hcut : 0 < X / L ^ J := div_pos hX (pow_pos hL J)
  have hExp : X ^ (8 / 3 : ℝ) = X ^ (2 / 3 : ℝ) * X ^ 2 := by
    rw [← Real.rpow_natCast X 2, ← Real.rpow_add hX]
    norm_num
  have hLog : L ^ (2 * J) = (L ^ J) ^ 2 := by rw [mul_comm 2 J, pow_mul]
  apply (mul_le_mul_iff_left₀ (pow_pos hcut 2)).mp
  calc
    _ ≤ C * X ^ (8 / 3 : ℝ) * L ^ K :=
      (count_large_targets_mul_sq_le T F hcut.le).trans hEnergy
    _ = (C * X ^ (2 / 3 : ℝ) * L ^ (K + 2 * J)) * (X / L ^ J) ^ 2 := by
      rw [hExp, pow_add, hLog, div_pow]
      field_simp

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22RatioTransfer

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

variable {N : ℕ} [NeZero N]

/-- Fixed short-factor phases replace the comparison after Fourier expansion. -/
def b22PhaseValue (n : ℕ) (u v : ℕ → ℕ → ℝ) (lhs rhs : ℕ → ℂ) : ℂ :=
  ∑ r ∈ atoms n .second, ∑ t ∈ atoms n .second,
    (r.weight (u r.short) : ℂ) * lhs r.short * (t.weight (v t.short) : ℂ) * rhs t.short *
      kernel (wideArcs n)ᶜ ((r.physical : ℤ) + t.physical - n)

private theorem b22Second_short_bounds {n : ℕ} {r : Atom} (hr : r ∈ atoms n .second) :
    1 ≤ r.short ∧ r.short ≤ edgeTwo n := by
  have hm := (mem_sigma.mp (mem_sigma.mp hr).2).1
  have hf := (mem_filter.mp hm).2
  exact ⟨Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hf.1), hf.2.1⟩

/-- Exact expansion of the frozen comparison. The same modulus and phase functions
work for all targets sharing the bound `B` on their short factors. -/
theorem b22Separated_fourier_expansion (B n : ℕ) (hB : 0 < B) (hEdge : edgeTwo n ≤ B)
    (hN : 2 * shortLogLabel B B < (N : ℤ)) :
    ∃ c : ZMod N → ℂ, (∀ k, ‖c k‖ ≤ centeredCutEnvelope k) ∧
      ∀ u v : ℕ → ℕ → ℝ, b22SeparatedWeighted n u v =
        ∑ k : ZMod N, c k * b22PhaseValue n u v
          (fun a => ZMod.stdAddChar (k * (shortLogLabel B a : ZMod N)))
          (fun b => ZMod.stdAddChar (-(k * (shortLogLabel B b : ZMod N)))) := by
  let s := (1 + Real.log n) ^ (3 / 50 : ℝ)
  obtain ⟨c, hc, hcut⟩ := shortLogLabel_fourierCut B hB s hN
  refine ⟨c, hc, ?_⟩
  intro u v
  have hMask (r t : Atom) (hr : r ∈ atoms n .second) (ht : t ∈ atoms n .second) :
      (if ¬ balancedShorts n r t then (1 : ℂ) else 0) =
        ∑ k : ZMod N, c k * ZMod.stdAddChar (k * (shortLogLabel B r.short : ZMod N)) *
          ZMod.stdAddChar (-(k * (shortLogLabel B t.short : ZMod N))) := by
    have hR := b22Second_short_bounds hr
    have hT := b22Second_short_bounds ht
    simpa only [balancedShorts, not_le, s] using
      hcut r.short t.short hR.1 (hR.2.trans hEdge) hT.1 (hT.2.trans hEdge)
  unfold b22SeparatedWeighted b22PhaseValue
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset (ZMod N))) (t := atoms n .second)]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_comm (s := (univ : Finset (ZMod N))) (t := atoms n .second)]
  refine sum_congr rfl fun t ht => ?_
  let term : ℂ := (r.weight (u r.short) : ℂ) * (t.weight (v t.short) : ℂ) *
    kernel (wideArcs n)ᶜ ((r.physical : ℤ) + t.physical - n)
  calc
    _ = (if ¬ balancedShorts n r t then (1 : ℂ) else 0) * term := by
      by_cases h : ¬ balancedShorts n r t <;> simp [h, term]
    _ = _ := by
      rw [hMask r t hr ht, sum_mul]
      exact sum_congr rfl fun k _ => by dsimp [term]; ring

/-- Weighted finite Fourier transfer of any common phase-energy budget to the
original separated coefficients over a finite collection of targets. -/
theorem b22Separated_energy_le_of_phaseEnergy (T : Finset ℕ) (B : ℕ) (hB : 0 < B)
    (hEdge : ∀ n ∈ T, edgeTwo n ≤ B) (hN : 2 * shortLogLabel B B < (N : ℤ))
    (u v : ℕ → ℕ → ℕ → ℝ) (budget : ℝ)
    (hBudget : ∀ k : ZMod N, ∑ n ∈ T, ‖b22PhaseValue n (u n) (v n)
        (fun a => ZMod.stdAddChar (k * (shortLogLabel B a : ZMod N)))
        (fun b => ZMod.stdAddChar (-(k * (shortLogLabel B b : ZMod N))))‖ ^ 2 ≤ budget) :
    ∑ n ∈ T, ‖b22SeparatedWeighted n (u n) (v n)‖ ^ 2 ≤
      (∑ k : ZMod N, centeredCutEnvelope k) ^ 2 * budget := by
  choose c hc hExact using fun n hn =>
    b22Separated_fourier_expansion (N := N) B n hB (hEdge n hn) hN
  let weights (n : ℕ) : ZMod N → ℂ := if hn : n ∈ T then c n hn else fun _ => 0
  refine varyingWeightedTargetEnergy_le T univ
    (fun n => b22SeparatedWeighted n (u n) (v n)) (fun n k =>
      b22PhaseValue n (u n) (v n)
        (fun a => ZMod.stdAddChar (k * (shortLogLabel B a : ZMod N)))
        (fun b => ZMod.stdAddChar (-(k * (shortLogLabel B b : ZMod N)))))
    weights centeredCutEnvelope budget ?_ (fun k _ => centeredCutEnvelope_nonneg k) ?_
    (fun k _ => hBudget k)
  · intro n hn k _
    simpa only [weights, dite_eq_left hn] using hc n hn k
  · intro n hn
    simpa only [weights, dite_eq_left hn] using hExact n hn (u n) (v n)


/-- A uniform bound for a pair of short phases transfers pointwise to the
original strict inequality of the short-factor scales. -/
theorem b22Separated_norm_le_of_phaseBound (n B : ℕ) (hB : 0 < B) (hEdge : edgeTwo n ≤ B)
    (u v : ℕ → ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ lhs rhs : ℕ → ℂ, (∀ a, ‖lhs a‖ ≤ 1) → (∀ a, ‖rhs a‖ ≤ 1) →
      ‖b22PhaseValue n u v lhs rhs‖ ≤ K) :
    ‖b22SeparatedWeighted n u v‖ ≤ (2 + Real.log 37 + 3 * Real.log B) * K := by
  let Q := shortRatioModulus B
  have hChar (x : ZMod Q) : ‖ZMod.stdAddChar x‖ ≤ 1 := by
    rw [ZMod.stdAddChar_apply]
    simp
  obtain ⟨c, hc, hEq⟩ := b22Separated_fourier_expansion (N := Q) B n hB hEdge
    (shortRatioModulus_properties hB).1
  rw [hEq u v]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k : ZMod Q, centeredCutEnvelope k * K := by
      refine sum_le_sum fun k _ => ?_
      rw [norm_mul]
      exact mul_le_mul (hc k) (hBound _ _ (fun _ => hChar _) (fun _ => hChar _))
        (norm_nonneg _) (centeredCutEnvelope_nonneg k)
    _ = (∑ k : ZMod Q, centeredCutEnvelope k) * K := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (shortRatioEnvelope_sum_le B hB) hK

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PhaseBoxes

open Finset MeasureTheory AddCircle

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- The same divisor records can be used for every target up to a common bound. -/
def b22AmbientAtoms (M : ℕ) : Finset Atom :=
  (range (M + 1)).sigma fun m => m.divisors.sigma fun a => a.divisors

/-- The original atom set is the intersection of four coordinate cuts on the
common records. The short interval uses both endpoints. -/
theorem b22Atoms_eq_ambientFilter {n M : ℕ} (hn : n ≤ M) :
    atoms n .second =
      (b22AmbientAtoms M).filter fun r =>
        r.physical ≤ n ∧ edgeOne n < r.short ∧ r.short ≤ edgeTwo n ∧
          cutoff n < r.long ∧ r.divisor ≤ cutoff n := by
  classical
  ext r
  rcases r with ⟨m, a, d⟩
  constructor
  · intro h
    obtain ⟨hm, hrest⟩ := mem_sigma.mp h
    obtain ⟨ha, hd⟩ := mem_sigma.mp hrest
    obtain ⟨haDiv, haLow, haHi, haLong⟩ := mem_filter.mp ha
    obtain ⟨hdDiv, hdCut⟩ := mem_filter.mp hd
    have hm' := mem_range.mp hm
    have hmLow := Nat.le_of_lt_succ hm'
    exact mem_filter.mpr
      ⟨mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hmLow.trans hn)),
        mem_sigma.mpr ⟨haDiv, hdDiv⟩⟩, ⟨hmLow, haLow, haHi, haLong, hdCut⟩⟩
  · intro h
    obtain ⟨hm, hmLow, haLow, haHi, haLong, hdCut⟩ := mem_filter.mp h
    obtain ⟨_, hrest⟩ := mem_sigma.mp hm
    obtain ⟨haDiv, hdDiv⟩ := mem_sigma.mp hrest
    exact mem_sigma.mpr
      ⟨mem_range.mpr (by simpa [Atom.physical] using Nat.lt_succ_of_le hmLow),
        mem_sigma.mpr ⟨mem_filter.mpr ⟨haDiv, haLow, haHi, haLong⟩, mem_filter.mpr ⟨hdDiv, hdCut⟩⟩⟩

/-- A fixed finite collection of B22 records gives a trigonometric polynomial. -/
def atomFourierSeries (A : Finset Atom) (w : Atom → ℂ) (t : ℝ) : ℂ :=
  ∑ r ∈ A, w r * mode r.physical t

private theorem norm_mode_eq_one (h : ℤ) (t : ℝ) : ‖mode h t‖ = 1 := by
  simp [mode, phase, Complex.norm_exp]

private theorem norm_atomFourierSeries_le (A : Finset Atom) (w : Atom → ℂ) (t : ℝ) :
    ‖atomFourierSeries A w t‖ ≤ ∑ r ∈ A, ‖w r‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
  rw [norm_mul, norm_mode_eq_one, mul_one]

/-- The product attached to one fixed box and one fixed arc mask is square
integrable on the period interval. -/
theorem memLp_atomFourierProduct {s : Set ℝ} (hs : MeasurableSet s)
    (A B : Finset Atom) (u v : Atom → ℂ) :
    MemLp (s.indicator fun t => atomFourierSeries A u t * atomFourierSeries B v t)
      2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have hSeries (S : Finset Atom) (w : Atom → ℂ) : Continuous (atomFourierSeries S w) := by
    unfold atomFourierSeries mode phase
    fun_prop
  have hCont : Continuous (fun t => atomFourierSeries A u t * atomFourierSeries B v t) :=
    (hSeries A u).mul (hSeries B v)
  refine MemLp.of_bound (hCont.aestronglyMeasurable.indicator hs)
    ((∑ r ∈ A, ‖u r‖) * ∑ t ∈ B, ‖v t‖) (Filter.Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ s
  · rw [Set.indicator_of_mem ht, norm_mul]
    exact mul_le_mul (norm_atomFourierSeries_le A u t) (norm_atomFourierSeries_le B v t)
      (norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)
  · rw [Set.indicator_of_notMem ht, norm_zero]
    exact mul_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)

private theorem maskedAtomFourierProduct_intervalIntegral {s : Set ℝ} (hs : MeasurableSet s) (n : ℤ)
    (A B : Finset Atom) (u v : Atom → ℂ) :
    (∫ x in (0 : ℝ)..1, mode (-n) x *
      s.indicator (fun t => atomFourierSeries A u t * atomFourierSeries B v t) x) =
      ∑ r ∈ A, ∑ t ∈ B, u r * v t * kernel s ((r.physical : ℤ) + t.physical - n) := by
  let f (r t : Atom) : ℝ → ℂ := fun x =>
    u r * v t * s.indicator (mode ((r.physical : ℤ) + t.physical - n)) x
  have hf (r t : Atom) : IntervalIntegrable (f r t) volume 0 1 :=
    (kernel_integrable s hs _).const_mul _
  calc
    _ = ∫ x in (0 : ℝ)..1, ∑ r ∈ A, ∑ t ∈ B, f r t x := by
      apply intervalIntegral.integral_congr
      intro x _
      change mode (-n) x *
        s.indicator (fun t => atomFourierSeries A u t * atomFourierSeries B v t) x =
        ∑ r ∈ A, ∑ t ∈ B, f r t x
      by_cases hx : x ∈ s
      · simp only [Set.indicator_of_mem hx, atomFourierSeries, f]
        rw [sum_mul_sum, mul_sum]
        refine sum_congr rfl fun r _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun t _ => ?_
        calc
          _ = u r * v t * (mode r.physical x * mode t.physical x * mode (-n) x) := by ring
          _ = _ := by
            congr 1
            unfold mode
            rw [phase_add, phase_add]
            congr 1
            push_cast
            ring
      · simp [f, hx]
    _ = ∑ r ∈ A, ∑ t ∈ B, ∫ x in (0 : ℝ)..1, f r t x := by
      rw [intervalIntegral.integral_finsetSum]
      · exact sum_congr rfl fun r _ => intervalIntegral.integral_finsetSum fun t _ => hf r t
      · intro r _
        convert IntervalIntegrable.sum (f := f r) B (fun t _ => hf r t) using 1
        ext x
        simp
    _ = _ := by simp only [f, intervalIntegral.integral_const_mul, kernel]

/-- On a fixed arc mask, the finite atom kernel sum is exactly the target
Fourier coefficient of the product of the two box polynomials. -/
theorem fourierCoeffOn_atomFourierProduct {s : Set ℝ} (hs : MeasurableSet s) (n : ℤ)
    (A B : Finset Atom) (u v : Atom → ℂ) :
    fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
        (s.indicator fun t => atomFourierSeries A u t * atomFourierSeries B v t) n =
      ∑ r ∈ A, ∑ t ∈ B, u r * v t * kernel s ((r.physical : ℤ) + t.physical - n) := by
  have hPhase (x : ℝ) : fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) = mode (-n) x := by
    rw [fourier_coe_apply, mode, phase]
    simp only [sub_zero, Complex.ofReal_one, div_one]
    congr 1
    push_cast
    ring
  rw [fourierCoeffOn_eq_integral, show (1 : ℝ) / (1 - 0) = 1 by norm_num, one_smul]
  simpa only [hPhase, smul_eq_mul] using maskedAtomFourierProduct_intervalIntegral hs n A B u v

/-- The unfrozen phase coefficients in the sharp-cut expansion already have
the correct Fourier normalization for Bessel on a common target set. -/
theorem b22PhaseValue_eq_fourierCoeffOn (n : ℕ) (u v : ℕ → ℕ → ℝ)
    (lhs rhs : ℕ → ℂ) :
    b22PhaseValue n u v lhs rhs = fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
      ((wideArcs n)ᶜ.indicator fun t =>
        atomFourierSeries (atoms n .second) (fun r => (r.weight (u r.short) : ℂ) * lhs r.short) t *
          atomFourierSeries (atoms n .second) (fun r => (r.weight (v r.short) : ℂ) * rhs r.short) t)
      (n : ℤ) := by
  rw [fourierCoeffOn_atomFourierProduct (wideArcs_measurable n).compl]
  unfold b22PhaseValue
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22AtomParseval

open Finset MeasureTheory AddCircle

namespace B22PrimeDenseNonzeroProof

noncomputable section

private def zeroAtom : Atom := ⟨0, 0, 0⟩

private theorem atomFourierSeries_zeroAtom (x : ℝ) :
    atomFourierSeries {zeroAtom} (fun _ => 1) x = 1 := by
  simp [atomFourierSeries, zeroAtom, Atom.physical, mode, phase]

private theorem kernel_univ_eq (k : ℤ) :
    kernel Set.univ k = if k = 0 then 1 else 0 := by
  let this : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hMode (x : ℝ) : fourier k (x : AddCircle (1 : ℝ)) = mode k x := by
    rw [fourier_coe_apply, mode, phase]
    simp only [Complex.ofReal_one, div_one]
    congr 1
    push_cast
    ring
  have hCoeff : fourierCoeff (fourier (T := (1 : ℝ)) k) 0 = kernel Set.univ k := by
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, kernel, Set.indicator_univ]
    simp only [zero_add, div_one, one_smul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simpa using hMode x
  rw [← hCoeff, fourierCoeff_fourier]
  by_cases hk : k = 0 <;> simp [hk, eq_comm]

/-- The ordinary Fourier coefficient groups exactly the atoms of the same frequency. -/
theorem fourierCoeffOn_atomFourierSeries (A : Finset Atom) (w : Atom → ℂ) (k : ℤ) :
    fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) (atomFourierSeries A w) k =
      ∑ r ∈ A.filter (fun r => (r.physical : ℤ) = k), w r := by
  have h := fourierCoeffOn_atomFourierProduct (s := Set.univ) MeasurableSet.univ k
    A {zeroAtom} w (fun _ => 1)
  have hSeries : fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) (atomFourierSeries A w) k =
      ∑ r ∈ A, w r * kernel Set.univ ((r.physical : ℤ) - k) := by
    simp only [Set.indicator_univ, atomFourierSeries_zeroAtom, mul_one, sum_singleton] at h
    simpa only [Atom.physical, zeroAtom, Nat.cast_zero, add_zero] using h
  rw [hSeries, sum_filter]
  exact sum_congr rfl fun r _ => by simp [kernel_univ_eq, sub_eq_zero, mul_ite]

theorem memLp_atomFourierSeries (A : Finset Atom) (w : Atom → ℂ) :
    MemLp (atomFourierSeries A w) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  simpa only [Set.indicator_univ, atomFourierSeries_zeroAtom, mul_one] using
    memLp_atomFourierProduct (s := Set.univ) MeasurableSet.univ A {zeroAtom} w (fun _ => 1)

theorem intervalIntegrable_sq_norm_atomFourierSeries (A : Finset Atom) (w : Atom → ℂ) :
    IntervalIntegrable (fun x => ‖atomFourierSeries A w x‖ ^ 2) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
    ((memLp_atomFourierSeries A w).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))

/-- Parseval for an atom series supported on frequencies from zero to M. -/
theorem integral_sq_norm_atomFourierSeries (A : Finset Atom) (w : Atom → ℂ) (M : ℕ)
    (hSupport : ∀ r ∈ A, r.physical ≤ M) :
    (∫ x in (0 : ℝ)..1, ‖atomFourierSeries A w x‖ ^ 2) =
      ∑ m ∈ range (M + 1), ‖∑ r ∈ A.filter (fun r => r.physical = m), w r‖ ^ 2 := by
  have hP := tsum_sq_fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) (memLp_atomFourierSeries A w)
  have hP' : (∑' k : ℤ, ‖fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
      (atomFourierSeries A w) k‖ ^ 2) = ∫ x in (0 : ℝ)..1, ‖atomFourierSeries A w x‖ ^ 2 := by
    simpa only [sub_zero, inv_one, one_smul] using hP
  let T := (range (M + 1)).image (fun m : ℕ => (m : ℤ))
  rw [← hP', tsum_eq_sum (s := T)]
  · dsimp only [T]
    rw [sum_image]
    · refine sum_congr rfl fun m _ => ?_
      simpa only [Int.natCast_inj] using congrArg (fun z : ℂ => ‖z‖ ^ 2)
        (fourierCoeffOn_atomFourierSeries A w (m : ℤ))
    · intro i _ j _ h
      change (i : ℤ) = (j : ℤ) at h
      exact_mod_cast h
  · intro k hk
    rw [fourierCoeffOn_atomFourierSeries]
    have hEmpty : A.filter (fun r => (r.physical : ℤ) = k) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun r hr => hk ?_
      obtain ⟨hr, hrk⟩ := mem_filter.mp hr
      exact mem_image.mpr ⟨r.physical, mem_range.mpr (Nat.lt_succ_of_le (hSupport r hr)), hrk⟩
    simp [hEmpty]

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22FiniteFrequency

open Finset MeasureTheory
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

def b22FiniteFrequencySeries (M : ℕ) (c : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ m ∈ range (M + 1), c m * mode (m : ℤ) x

theorem continuous_b22FiniteFrequencySeries (M : ℕ) (c : ℕ → ℂ) :
    Continuous (b22FiniteFrequencySeries M c) := by
  unfold b22FiniteFrequencySeries mode phase
  fun_prop

theorem b22FiniteFrequencySeries_translate (M : ℕ) (c : ℕ → ℂ) (x : ℝ) (j : ℕ) :
    b22FiniteFrequencySeries M c (x + j) = b22FiniteFrequencySeries M c x := by
  unfold b22FiniteFrequencySeries
  refine sum_congr rfl fun m _ => ?_
  have hInt : (m : ℝ) * (j : ℝ) = (((m * j : ℕ) : ℤ) : ℝ) := by norm_cast
  have hPhase : phase (↑(m * j : ℕ) : ℝ) = 1 := by
    simpa only [Int.cast_natCast] using phase_intCast ((m * j : ℕ) : ℤ)
  simp only [mode, Int.cast_natCast, mul_add, ← phase_add, hInt, hPhase, mul_one]

private def frequencyAtom (m : ℕ) : Atom := ⟨m, 1, 1⟩

private def frequencyEmbedding : ℕ ↪ Atom :=
  ⟨frequencyAtom, fun _ _ h => congrArg Atom.physical h⟩

/-- Parseval with each coefficient placed at one natural frequency. -/
theorem integral_sq_norm_b22FiniteFrequencySeries (M : ℕ) (c : ℕ → ℂ) :
    (∫ x in 0..1, ‖b22FiniteFrequencySeries M c x‖ ^ 2) =
      ∑ m ∈ range (M + 1), ‖c m‖ ^ 2 := by
  let A := (range (M + 1)).map frequencyEmbedding
  let w (a : Atom) := c a.physical
  have hSupp : ∀ a ∈ A, a.physical ≤ M := by
    intro a ha
    obtain ⟨m, hm, rfl⟩ := mem_map.mp ha
    exact Nat.le_of_lt_succ (mem_range.mp hm)
  have hSeries (x : ℝ) : atomFourierSeries A w x = b22FiniteFrequencySeries M c x := by
    rw [atomFourierSeries, b22FiniteFrequencySeries]
    change (∑ a ∈ (range (M + 1)).map frequencyEmbedding, w a * mode a.physical x) = _
    rw [sum_map]
    rfl
  calc
    _ = ∫ x in 0..1, ‖atomFourierSeries A w x‖ ^ 2 := by
      exact intervalIntegral.integral_congr fun x _ => by rw [hSeries]
    _ = _ := by
      rw [integral_sq_norm_atomFourierSeries A w M hSupp]
      refine sum_congr rfl fun m hm => ?_
      have hFiber : A.filter (fun a => a.physical = m) = {frequencyAtom m} := by
        ext a
        constructor
        · intro ha
          obtain ⟨ha, hmA⟩ := mem_filter.mp ha
          obtain ⟨k, _, rfl⟩ := mem_map.mp ha
          change k = m at hmA
          exact mem_singleton.mpr (congrArg frequencyAtom hmA)
        · intro ha
          rw [mem_singleton.mp ha]
          exact mem_filter.mpr ⟨mem_map.mpr ⟨m, hm, rfl⟩, rfl⟩
      rw [hFiber, sum_singleton]
      rfl

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22CommonDeepArcApprox

namespace B22PrimeDenseNonzeroProof

/-- Outside a common inner cover on the unit interval, the reduced
Dirichlet approximant lies strictly above the covered denominators. -/
theorem exists_reduced_approx_of_not_mem_rationalArcCover {α width : ℝ} {Q N : ℕ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hN : 0 < N)
    (hWidth : 1 / ((N : ℝ) + 1) ≤ width) (hOut : α ∉ rationalArcCover Q width) :
    ∃ q : ℕ, ∃ r : ℤ, 0 < q ∧ Q < q ∧ q ≤ N ∧ 0 ≤ r ∧ r ≤ (q : ℤ) ∧ IsCoprime (q : ℤ) r ∧
      |α - (r : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) := by
  obtain ⟨t, hDirichlet, hDen⟩ := Real.exists_rat_abs_sub_le_and_den_le α hN
  let q := t.den
  let r := t.num
  have hq : 0 < q := t.pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : 0 < (N : ℝ) + 1 := by positivity
  have hDist : |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (((N : ℝ) + 1) * (q : ℝ)) := by
    simpa only [Rat.cast_def, q, r] using hDirichlet
  have hScaled : (q : ℝ) * |α - (r : ℝ) / (q : ℝ)| ≤ 1 / ((N : ℝ) + 1) := by
    calc
      _ ≤ (q : ℝ) * (1 / (((N : ℝ) + 1) * (q : ℝ))) := mul_le_mul_of_nonneg_left hDist hqR.le
      _ = _ := by field_simp [hqR.ne', hN1.ne']
  have hOne : 1 / ((N : ℝ) + 1) < 1 := (div_lt_one hN1).mpr (by linarith)
  have hScaledEq : (q : ℝ) * |α - (r : ℝ) / (q : ℝ)| = |(q : ℝ) * α - (r : ℝ)| := by
    have hMul : (q : ℝ) * (α - (r : ℝ) / (q : ℝ)) = (q : ℝ) * α - (r : ℝ) := by
      field_simp [hqR.ne']
    rw [← hMul, abs_mul, abs_of_pos hqR]
  have hNear : |(q : ℝ) * α - (r : ℝ)| < 1 := by
    rw [← hScaledEq]
    exact hScaled.trans_lt hOne
  have hαlo : 0 ≤ (q : ℝ) * α := mul_nonneg hqR.le hα.1
  have hαhi : (q : ℝ) * α ≤ q := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hα.2 hqR.le
  have hr0 : 0 ≤ r := by
    by_contra! hneg
    have hNeg : (r : ℝ) ≤ -1 := by exact_mod_cast (show r ≤ -1 by omega)
    linarith only [(abs_lt.mp hNear).2, hαlo, hNeg]
  have hrq : r ≤ (q : ℤ) := by
    by_contra! hLarge
    have hLargeR : (q : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (show (q : ℤ) + 1 ≤ r by omega)
    linarith only [(abs_lt.mp hNear).1, hαhi, hLargeR]
  have hNat : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
  have hAbs : r.natAbs = r.toNat := (congrArg Int.natAbs hNat.symm).trans (Int.natAbs_natCast _)
  have hC : Nat.Coprime r.toNat q := by
    rw [← hAbs]
    exact t.reduced
  have hSmall : Q < q := by
    by_contra! hle
    have ha : r.toNat ≤ q := by exact_mod_cast (hNat.trans_le hrq)
    have haR : (r.toNat : ℝ) = (r : ℝ) := by exact_mod_cast hNat
    exact hOut ⟨q, r.toNat, ⟨hq, hle, ha, hC⟩, by
      change (q : ℝ) * |α - (r.toNat : ℝ) / (q : ℝ)| ≤ width
      rw [haR]
      exact hScaled.trans hWidth⟩
  have hCI : IsCoprime (q : ℤ) r := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, hAbs]
    exact hC.symm
  refine ⟨q, r, hq, hSmall, hDen, hr0, hrq, hCI, hDist.trans ?_⟩
  have hqN : (q : ℝ) ≤ N := by exact_mod_cast hDen
  exact one_div_le_one_div_of_le (by positivity) (by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (by linarith only [hqN]) hqR.le)

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22CommonDeepArcScales

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- The common inner arc complement for the targets between X and 2X. -/
def b22CommonDeepArcs (X : ℕ) : Set ℝ :=
  (rationalArcCover (edgeTwo X) (1 / ((edgeThree X : ℝ) + 1)))ᶜ

theorem measurableSet_b22CommonDeepArcs (X : ℕ) : MeasurableSet (b22CommonDeepArcs X) :=
  (measurableSet_rationalArcCover _ _).compl

/-- The actual frozen width contains the common Dirichlet-width cover of
denominator at most the cube root of the base target. -/
theorem b22_deepArcs_subset_commonDeepArcs {X n : ℕ} (hX : 1 ≤ X) (hXn : X ≤ n) (hn : n ≤ 2 * X) :
    (wideArcs n)ᶜ ⊆ b22CommonDeepArcs X := by
  have hXR1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hXR : (0 : ℝ) < X := zero_lt_one.trans_le hXR1
  have hXRn : (X : ℝ) ≤ n := by exact_mod_cast hXn
  have hnR : (0 : ℝ) < n := hXR.trans_le hXRn
  have hQ : edgeTwo X ≤ edgeTwo n := by
    unfold edgeTwo
    exact Nat.floor_mono (Real.rpow_le_rpow hXR.le hXRn (by norm_num))
  have hQ1 : 1 ≤ edgeTwo X := by
    exact Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hXR1 (by norm_num : 0 ≤ (1 / 3 : ℝ)))
  have hQ1R : (1 : ℝ) ≤ edgeTwo X := by exact_mod_cast hQ1
  have hFloor : (X : ℝ) ^ (1 / 3 : ℝ) < (edgeTwo X : ℝ) + 1 := Nat.lt_floor_add_one _
  have hNFloor : (X : ℝ) ^ (2 / 3 : ℝ) ≤ (edgeThree X : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hLog : 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by decide) (by simp)
  have hLogSq : 1 ≤ (Nat.log 2 (n + 2)) ^ 2 := Nat.succ_le_of_lt (pow_pos hLog _)
  have hHeightNat : 4 * edgeTwo X ≤ height n := calc
    _ ≤ 256 * edgeTwo n := Nat.mul_le_mul (by decide) hQ
    _ ≤ _ := by simpa only [height, Nat.mul_one] using Nat.mul_le_mul_left (256 * edgeTwo n) hLogSq
  have hHeightR : (4 : ℝ) * (edgeTwo X : ℝ) ≤ height n := by exact_mod_cast hHeightNat
  have hHeight : 2 * (X : ℝ) ^ (1 / 3 : ℝ) ≤ height n := by
    linarith only [hFloor, hQ1R, hHeightR]
  have hPower : (X : ℝ) ^ (2 / 3 : ℝ) * (X : ℝ) ^ (1 / 3 : ℝ) = X := by
    rw [← Real.rpow_add hXR, show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
  have hProduct : (n : ℝ) ≤ ((edgeThree X : ℝ) + 1) * (height n : ℝ) := calc
    _ ≤ 2 * (X : ℝ) := by exact_mod_cast hn
    _ = 2 * ((X : ℝ) ^ (2 / 3 : ℝ) * (X : ℝ) ^ (1 / 3 : ℝ)) := congrArg (2 * ·) hPower.symm
    _ = (X : ℝ) ^ (2 / 3 : ℝ) * (2 * (X : ℝ) ^ (1 / 3 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul hNFloor hHeight (by positivity) (by positivity)
  unfold b22CommonDeepArcs
  apply b22_deepArcs_subset_of_innerCover hQ
  unfold b22NormalizedArcWidth
  exact (div_le_div_iff₀ (by positivity) hnR).mpr (by simpa only [one_mul, mul_one, mul_comm] using hProduct)

/-- The reduced approximant for the common B22 deep arcs has the actual
one-third to two-thirds denominator range. -/
theorem b22CommonDeepArcs_exists_reduced_approx {X : ℕ} (hX : 1 ≤ X) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hDeep : α ∈ b22CommonDeepArcs X) :
    ∃ q : ℕ, ∃ r : ℤ, 0 < q ∧ (X : ℝ) ^ (1 / 3 : ℝ) ≤ q ∧ q ≤ (X : ℝ) ^ (2 / 3 : ℝ) ∧
      IsCoprime (q : ℤ) r ∧ |α - (r : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) := by
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hN : 0 < edgeThree X := by
    exact Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hX1 (by norm_num : 0 ≤ (2 / 3 : ℝ)))
  obtain ⟨q, r, hq, hQ, hqN, _, _, hC, hError⟩ :=
    exists_reduced_approx_of_not_mem_rationalArcCover hα hN le_rfl hDeep
  have hLower : (X : ℝ) ^ (1 / 3 : ℝ) ≤ q := calc
    _ ≤ (edgeTwo X : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    _ ≤ _ := by exact_mod_cast Nat.succ_le_of_lt hQ
  have hUpper : (q : ℝ) ≤ (X : ℝ) ^ (2 / 3 : ℝ) := calc
    _ ≤ (edgeThree X : ℝ) := by exact_mod_cast hqN
    _ ≤ _ := Nat.floor_le (by positivity)
  exact ⟨q, r, hq, hLower, hUpper, hC, hError⟩

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22DivisorSubpower

open Finset Filter

namespace B22PrimeDenseNonzeroProof

private theorem eventually_one_add_log_pow_le_self (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, (1 + Real.log x) ^ k ≤ x := by
  have hBound := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (show (0 : ℝ) < 1 by norm_num)).bound
    (show (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹ by positivity)
  filter_upwards [hBound, Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (1 : ℝ)] with x hx hLog hx1
  have h0 : 0 ≤ Real.log x := zero_le_one.trans hLog
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hLogPow : (Real.log x) ^ k ≤ ((2 : ℝ) ^ k)⁻¹ * x := by
    simpa only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg h0 _), abs_of_nonneg hx0] using hx
  calc
    _ ≤ (2 * Real.log x) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = (2 : ℝ) ^ k * (Real.log x) ^ k := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ k * (((2 : ℝ) ^ k)⁻¹ * x) :=
      mul_le_mul_of_nonneg_left hLogPow (by positivity)
    _ = x := by rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ k ≠ 0), one_mul]

/-- The divisor moments give eventual subpower bounds on each fixed power of the
divisor count. This is useful for the few terms closest to an integer phase. -/
theorem eventually_natDivisorCount_pow_le_rpow (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (natDivisorCount n : ℝ) ^ k ≤ (n : ℝ) ^ ε := by
  obtain ⟨j, hj⟩ := exists_nat_gt (2 / ε)
  have hjR : (0 : ℝ) < j := (show (0 : ℝ) < 2 / ε by positivity).trans hj
  have hj0 : 0 < j := by exact_mod_cast hjR
  have hExp : (2 : ℝ) ≤ ε * j := by
    simpa only [mul_comm] using ((div_lt_iff₀ hε).mp hj).le
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := hCast.eventually (eventually_one_add_log_pow_le_self (2 ^ (k * j) - 1))
  filter_upwards [hLog, eventually_ge_atTop (1 : ℕ)] with n hnLog hn1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) ≤ n := zero_le_one.trans hnR
  have hSelf : (natDivisorCount n : ℝ) ^ (k * j) ≤
      ∑ m ∈ Icc 1 n, (natDivisorCount m : ℝ) ^ (k * j) :=
    single_le_sum (f := fun m : ℕ => (natDivisorCount m : ℝ) ^ (k * j))
      (fun _ _ => by positivity) (mem_Icc.mpr ⟨hn1, le_rfl⟩)
  have hPow : ((natDivisorCount n : ℝ) ^ k) ^ j ≤ ((n : ℝ) ^ ε) ^ j := calc
    _ = (natDivisorCount n : ℝ) ^ (k * j) := (pow_mul _ _ _).symm
    _ ≤ (n : ℝ) * (1 + Real.log (n : ℝ)) ^ (2 ^ (k * j) - 1) :=
      hSelf.trans (divisorMoment_le n (k * j) hn1)
    _ ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_left hnLog hn0
    _ = (n : ℝ) ^ (2 : ℝ) := (pow_two (n : ℝ)).symm.trans (Real.rpow_two _).symm
    _ ≤ (n : ℝ) ^ (ε * j) := Real.rpow_le_rpow_of_exponent_le hnR hExp
    _ = _ := by rw [Real.rpow_mul hn0, Real.rpow_natCast]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) hj0.ne').mp hPow

end B22PrimeDenseNonzeroProof

end
