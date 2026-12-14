import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Basic
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Direct

/-! The construction and congruence choices in this module are adapted from
PosSplit.Large in AlgfPolyPoscoeffEqualDegreeConjecture.Direct. We retain
the endpoint of valuation one, including when reversing the coefficients. -/

namespace CapelliSplit
open Finset Polynomial PosSplit

private def Guarded (g : ℤ[X]) : Prop :=
  Irreducible g ∧ ∀ a b : ℤ, g.coeff 0 = a^2 → g.leadingCoeff = b^2 → False

private lemma guardStrong {g : ℤ[X]} {n : ℕ} (hd : g.natDegree = n)
    (hc : ∀ i ≤ n, 0 < g.coeff i) (h : Guarded g) : Strong g := by
  apply strongOfEnds h.1 (hc _ (Nat.zero_le n))
  · rw [leadingCoeff,hd]
    exact hc n le_rfl
  · exact fun a b ha hb _ => h.2 a b ha hb

namespace Large

/-- An irreducibility criterion expressed only in terms of the coefficient list. -/
private def Cert (n : ℕ) (x : ℕ → ℤ) : Prop :=
  ∀ g : Polynomial ℤ, g.natDegree = n → (∀ i ≤ n, g.coeff i = x i) → Guarded g

private def Pair (n : ℕ) (f : ℕ → ℤ) : Prop :=
  ∃ x y : ℕ → ℤ, (∀ i ≤ n, 1 ≤ x i ∧ 1 ≤ y i ∧ x i + y i = f i) ∧
    Cert n x ∧ Cert n y

private def back (n : ℕ) (x : ℕ → ℤ) (i : ℕ) := x (n-i)

variable {n : ℕ} {x y f : ℕ → ℤ}

private theorem cert_back (h : Cert n (back n x)) (h0 : x 0 ≠ 0) : Cert n x := by
  intro g hg hg'
  have hne : g.coeff 0 ≠ 0 := (hg' 0 (Nat.zero_le n)).symm ▸ h0
  have ht := h g.reverse ((reverse_deg hne).trans hg) (by
    intro i hi
    rw [coeff_reverse, hg, revAt_le hi, hg' _ (Nat.sub_le _ _)]
    rfl)
  refine ⟨irr_of_reverse hne ht.1, ?_⟩
  intro a b ha hb
  apply ht.2 b a
  · rw [coeff_zero_reverse]; exact hb
  · rw [leadingCoeff,reverse_deg hne,coeff_reverse,revAt_le le_rfl,Nat.sub_self]
    exact ha

private theorem cert_flip (h : Cert n x) (hn : x n ≠ 0) : Cert n (back n x) := by
  apply cert_back
  · intro g hg hg'
    apply h g hg
    intro i hi
    rw [hg' i hi, back, back, Nat.sub_sub_self hi]
  · simpa only [back, Nat.sub_zero] using hn

private theorem pair_flip (h : Pair n (back n f)) : Pair n f := by
  obtain ⟨x, y, hxy, hx, hy⟩ := h
  refine ⟨back n x, back n y, ?_, cert_flip hx ?_, cert_flip hy ?_⟩
  · intro i hi
    simpa only [back, Nat.sub_sub_self hi] using hxy (n-i) (Nat.sub_le _ _)
  · have := (hxy n le_rfl).1
    omega
  · have := (hxy n le_rfl).2.1
    omega

/-- A coefficient dividing p*r limits the possible content to these two primes.
The leading coefficient excludes p and a separate coefficient excludes r. -/
private theorem certify {p r : ℤ} (hp : Prime p) (hr : Prime r)
    (hn : 0 < n) (ht : ¬p ∣ x n) (hl : ∀ i < n, p ∣ x i)
    (hs : ¬p^2 ∣ x 0) (hc : ∃ i ≤ n, x i ∣ p*r)
    (hw : ¬∀ i ≤ n, r ∣ x i) : Cert n x := by
  intro g hg hg'
  refine ⟨?_, ?_⟩
  case refine_2 =>
    intro a b ha _
    rw [hg' _ (Nat.zero_le n)] at ha
    have hd := hl 0 hn
    rw [ha] at hd
    exact hs (ha.symm ▸ pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) 2)
  apply irreducible_of_eisenstein_criterion ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
  · rw [Ideal.mem_span_singleton, ← coeff_natDegree, hg, hg' _ le_rfl]
    exact ht
  · intro i hi
    have hlt : i < n := (coe_lt_degree.mp hi).trans_eq hg
    rw [Ideal.mem_span_singleton, hg' _ hlt.le]
    exact hl i hlt
  · rw [← natDegree_pos_iff_degree_pos, hg]
    exact hn
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, hg' _ (Nat.zero_le n)]
    exact hs
  · rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro d hd
    have hd' (i : ℕ) (hi : i ≤ n) : d ∣ x i := by
      rw [← hg' i hi]
      exact (C_dvd_iff_dvd_coeff d g).mp hd i
    have hdp : IsRelPrime d p :=
      (hp.coprime_iff_not_dvd.mpr (fun h => ht (h.trans (hd' n le_rfl)))).symm.isRelPrime
    have hdr : IsRelPrime d r :=
      (hr.coprime_iff_not_dvd.mpr (fun h => hw (fun i hi => h.trans (hd' i hi)))).symm.isRelPrime
    obtain ⟨i, hi, hdiv⟩ := hc
    exact hdr dvd_rfl (hdp.dvd_of_dvd_mul_left ((hd' i hi).trans hdiv))

private theorem two : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
private theorem three : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
private theorem five : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)

/-- With the first polynomial tested at two, only three may divide its content. -/
private def Left (n : ℕ) (f : ℕ → ℤ) : Prop :=
  f 0 % 3 = 2 ∧ ∀ i : ℕ, 0 < i → i ≤ n → 3 ∣ f i

/-- With the reversed second polynomial tested at three, only two may divide its content. -/
private def Right (n : ℕ) (f : ℕ → ℤ) : Prop :=
  f n % 2 = 1 ∧ ∀ i : ℕ, i < n → 2 ∣ f i

private def lo (z : ℤ) : ℤ := if z % 3 = 2 then 6 else 2
private def hi (z : ℤ) : ℤ := if z % 2 = 0 then 3 else 6
private def mid (z : ℤ) : ℤ :=
  if z % 3 = 0 then 6 else if z % 3 = 1 then 4 else 2

private theorem lo_spec (z : ℤ) :
    (lo z = 2 ∨ lo z = 6) ∧ ¬3 ∣ z - lo z ∧ (3 ∣ lo z → z % 3 = 2) := by
  unfold lo
  split <;> omega

private theorem hi_spec (z : ℤ) :
    (hi z = 3 ∨ hi z = 6) ∧ ¬2 ∣ z - hi z ∧ (2 ∣ hi z → z % 2 = 1) := by
  unfold hi
  split <;> omega

private theorem mid_spec (z : ℤ) :
    1 ≤ mid z ∧ mid z ≤ 6 ∧ 2 ∣ mid z ∧ 3 ∣ z - mid z := by
  unfold mid
  split_ifs <;> omega

private theorem regular (hn : 2 ≤ n) (hu : ∀ i ≤ n, 7 ≤ f i)
    (hl : ¬ Left n f) (hr : ¬ Right n f) : Pair n f := by
  let x (i : ℕ) := if i = 0 then lo (f i) else if i = n then f i - hi (f i) else mid (f i)
  let y (i : ℕ) := f i - x i
  have hn0 : n ≠ 0 := by omega
  have x0 : x 0 = lo (f 0) := by simp only [x, ite_true]
  have xn : x n = f n - hi (f n) := by simp only [x, ite_eq_right hn0, ite_true]
  have yn : y n = hi (f n) := by simp only [y, xn, sub_sub_cancel]
  have xi (i : ℕ) (hi₀ : i ≠ 0) (hin : i ≠ n) : x i = mid (f i) := by
    simp only [x, ite_eq_right hi₀, ite_eq_right hin]
  have xe (i : ℕ) (hin : i < n) : 2 ∣ x i := by
    by_cases hi₀ : i = 0
    · subst i
      rw [x0]
      rcases (lo_spec (f 0)).1 with h | h <;> omega
    rw [xi i hi₀ hin.ne]
    exact (mid_spec _).2.2.1
  have yt (i : ℕ) (hi₀ : 0 < i) (hin : i ≤ n) : 3 ∣ y i := by
    rcases hin.eq_or_lt with h | h
    · subst i
      rw [yn]
      rcases (hi_spec (f n)).1 with h | h <;> omega
    rw [show y i = f i - x i from rfl, xi i hi₀.ne' h.ne]
    exact (mid_spec _).2.2.2
  have pos (i : ℕ) (hin : i ≤ n) : 1 ≤ x i ∧ 1 ≤ y i ∧ x i + y i = f i := by
    have h := hu i hin
    change 1 ≤ x i ∧ 1 ≤ f i - x i ∧ x i + (f i - x i) = f i
    by_cases hi₀ : i = 0
    · subst i
      have := (lo_spec (f 0)).1
      omega
    by_cases hni : i = n
    · subst i
      have := (hi_spec (f n)).1
      omega
    rw [xi i hi₀ hni]
    have := mid_spec (f i)
    omega
  refine ⟨x, y, pos, ?_, cert_back ?_ (by have := (pos 0 (Nat.zero_le n)).2.1; omega)⟩
  · apply certify two three (by omega) _ xe
    · rw [x0]
      rcases (lo_spec (f 0)).1 with h | h <;> rw [h] <;> decide
    · refine ⟨0, Nat.zero_le n, ?_⟩
      rw [x0]
      rcases (lo_spec (f 0)).1 with h | h <;> rw [h] <;> decide
    · intro hw
      apply hl
      refine ⟨(lo_spec (f 0)).2.2 (x0 ▸ hw 0 (Nat.zero_le n)), ?_⟩
      intro i hi₀ hin
      rw [← (pos i hin).2.2]
      exact dvd_add (hw i hin) (yt i hi₀ hin)
    · rw [xn]
      exact (hi_spec (f n)).2.1
  · apply certify three two (by omega)
    · rw [back, Nat.sub_self, show y 0 = f 0 - x 0 from rfl, x0]
      exact (lo_spec _).2.1
    · intro i hin
      exact yt (n-i) (by omega) (Nat.sub_le _ _)
    · rw [back, Nat.sub_zero, yn]
      rcases (hi_spec (f n)).1 with h | h <;> rw [h] <;> decide
    · refine ⟨0, Nat.zero_le n, ?_⟩
      rw [back, Nat.sub_zero, yn]
      rcases (hi_spec (f n)).1 with h | h <;> rw [h] <;> decide
    · intro hw
      have hy (i : ℕ) (hin : i ≤ n) : 2 ∣ y i := by
        simpa only [back, Nat.sub_sub_self hin] using hw (n-i) (Nat.sub_le _ _)
      apply hr
      refine ⟨(hi_spec (f n)).2.2 (yn ▸ hy n le_rfl), ?_⟩
      intro i hin
      rw [← (pos i hin.le).2.2]
      exact dvd_add (xe i hin) (hy i hin.le)

/-- When opposite orientations fail at the same endpoint, every other
coefficient is a multiple of six and hence at least twelve. -/
private def Special (n : ℕ) (f : ℕ → ℤ) : Prop :=
  f 0 % 6 = 5 ∧ ∀ i : ℕ, 0 < i → i ≤ n → 6 ∣ f i

private theorem special_of_both (hb : ∀ i ≤ n, y (n-i) = f i)
    (hx : Left n f) (hy : Right n y) : Special n f := by
  constructor
  · have ht := hy.1
    have hmod := hx.1
    have he := hb 0 (Nat.zero_le n)
    rw [Nat.sub_zero] at he
    omega
  · intro i hi hin
    have h₁ := hx.2 i hi hin
    have h₂ := hy.2 (n-i) (by omega)
    rw [hb i hin] at h₂
    omega

private def initial (z : ℤ) : ℤ := if z % 4 = 3 then 5 else 15
private def finalCoeff (z : ℤ) : ℤ := if z % 5 = 1 then 3 else 1

private theorem initial_spec (z : ℤ) (hz : 7 ≤ z) (hm : z % 6 = 5) :
    (initial z = 5 ∨ initial z = 15) ∧ 1 ≤ z - initial z ∧
    2 ∣ z - initial z ∧ ¬4 ∣ z - initial z := by
  unfold initial
  split <;> omega

private theorem final_spec (z : ℤ) :
    (finalCoeff z = 1 ∨ finalCoeff z = 3) ∧ ¬5 ∣ z - finalCoeff z := by
  unfold finalCoeff
  split <;> omega

/-- The two polynomials now satisfy the ordinary, forward Eisenstein tests
at two and five. Their coefficients at index one exclude content three. -/
private theorem exceptional (hn : 2 ≤ n) (hu : ∀ i ≤ n, 7 ≤ f i)
    (hf : Special n f) : Pair n f := by
  let y (i : ℕ) := if i = 0 then initial (f i) else
    if i = n then f i - finalCoeff (f i) else 10
  let x (i : ℕ) := f i - y i
  have hn0 : n ≠ 0 := by omega
  have y0 : y 0 = initial (f 0) := by simp only [y, ite_true]
  have yn : y n = f n - finalCoeff (f n) := by simp only [y, ite_eq_right hn0, ite_true]
  have xn : x n = finalCoeff (f n) := by simp only [x, yn, sub_sub_cancel]
  have hi (i : ℕ) (hi₀ : 0 < i) (hin : i < n) : y i = 10 := by
    simp only [y, ite_eq_right hi₀.ne', ite_eq_right hin.ne]
  have h₀ := initial_spec (f 0) (hu 0 (Nat.zero_le n)) hf.1
  have ht := final_spec (f n)
  have pos (i : ℕ) (hin : i ≤ n) : 1 ≤ x i ∧ 1 ≤ y i ∧ x i + y i = f i := by
    have h := hu i hin
    change 1 ≤ f i - y i ∧ 1 ≤ y i ∧ (f i - y i) + y i = f i
    by_cases hi₀ : i = 0
    · subst i
      omega
    rcases hin.eq_or_lt with hni | hni
    · subst i
      omega
    rw [hi i (by omega) hni]
    have := hf.2 i (by omega) hin
    omega
  have hi₁ : y 1 = 10 := hi _ (by omega) (by omega)
  refine ⟨x, y, pos, ?_, ?_⟩
  · apply certify two three (by omega)
    · rw [xn]
      omega
    · intro i hin
      unfold x
      by_cases hi₀ : i = 0
      · subst i
        omega
      rw [hi i (by omega) hin]
      have := hf.2 i (by omega) hin.le
      omega
    · change ¬(2 : ℤ)^2 ∣ f 0 - y 0
      rw [y0]
      exact h₀.2.2.2
    · refine ⟨n, le_rfl, ?_⟩
      rw [xn]
      rcases ht.1 with h | h <;> rw [h] <;> decide
    · intro hw
      have h := hw 1 (by omega)
      change 3 ∣ f 1 - y 1 at h
      have := hf.2 1 (by omega) (by omega)
      omega
  · apply certify five three (by omega)
    · rw [yn]
      exact ht.2
    · intro i hin
      by_cases hi₀ : i = 0
      · subst i
        omega
      rw [hi i (by omega) hin]
      decide
    · rw [y0]
      rcases h₀.1 with h | h <;> rw [h] <;> decide
    · refine ⟨0, Nat.zero_le n, ?_⟩
      rw [y0]
      rcases h₀.1 with h | h <;> rw [h] <;> decide
    · intro hw
      have h := hw 1 (by omega)
      omega

private theorem solve (hn : 2 ≤ n) (hu : ∀ i ≤ n, 7 ≤ f i) : Pair n f := by
  have hu' : ∀ i ≤ n, 7 ≤ back n f i := fun i _ => hu (n-i) (Nat.sub_le _ _)
  have hb (i : ℕ) (hi : i ≤ n) : back n f (n-i) = f i := by
    rw [back, Nat.sub_sub_self hi]
  by_cases hl : Left n f
  · by_cases hr' : Right n (back n f)
    · exact exceptional hn hu (special_of_both hb hl hr')
    apply pair_flip
    apply regular hn hu' _ hr'
    intro hl'
    have h := hl.2 n (by omega) le_rfl
    have h' := hl'.1
    rw [back, Nat.sub_zero] at h'
    omega
  by_cases hr : Right n f
  · apply pair_flip
    by_cases hl' : Left n (back n f)
    · exact exceptional hn hu' (special_of_both (fun _ _ => rfl) hl' hr)
    apply regular hn hu' hl'
    intro hr'
    have h := hr.2 0 (by omega)
    have h' := hr'.1
    rw [back, Nat.sub_self] at h'
    omega
  exact regular hn hu hl hr

end Large

/-- Coefficients at least seven have a simultaneous positive decomposition
into primitive Eisenstein polynomials, allowing coefficient reversal. -/
theorem large_coeff {f : Polynomial ℤ} {n : ℕ} (hn : 2 ≤ n) (hf : Good f n)
    (hu : ∀ i ≤ n, 7 ≤ f.coeff i) : Solved f n := by
  obtain ⟨x, y, hxy, hx, hy⟩ := Large.solve (f := f.coeff) hn hu
  have hxn : x n ≠ 0 := by have := (hxy n le_rfl).1; omega
  have hyn : y n ≠ 0 := by have := (hxy n le_rfl).2.1; omega
  have dx := natDegree_ofCoeffs hxn
  have dy := natDegree_ofCoeffs hyn
  refine ⟨ofCoeffs n x, ofCoeffs n y, dx, dy, ?_,
    guardStrong dx (fun i hi => by rw [coeff_ofCoeffs n x hi]; exact (hxy i hi).1)
      (hx _ dx (fun _ hi => coeff_ofCoeffs _ _ hi)),
    guardStrong dy (fun i hi => by rw [coeff_ofCoeffs n y hi]; exact (hxy i hi).2.1)
      (hy _ dy (fun _ hi => coeff_ofCoeffs _ _ hi)), ?_⟩
  · intro i hi
    rw [coeff_ofCoeffs n x hi, coeff_ofCoeffs n y hi]
    exact ⟨(hxy i hi).1, (hxy i hi).2.1⟩
  · ext i
    rw [coeff_add]
    by_cases hi : i ≤ n
    · rw [coeff_ofCoeffs n x hi, coeff_ofCoeffs n y hi]
      exact (hxy i hi).2.2
    have df := hf.1
    rw [coeff_eq_zero_of_natDegree_lt (show (ofCoeffs n x).natDegree < i by omega),
      coeff_eq_zero_of_natDegree_lt (show (ofCoeffs n y).natDegree < i by omega),
      coeff_eq_zero_of_natDegree_lt (show f.natDegree < i by omega), add_zero]

end CapelliSplit
