import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Foundations

/-! Reflection preserves irreducibility for polynomials with nonzero constant term. -/

namespace PosSplit
open Polynomial

theorem reverse_deg {g : Polynomial ℤ} (hg : g.coeff 0 ≠ 0) :
    g.reverse.natDegree = g.natDegree := by
  rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr hg), Nat.sub_zero]

theorem reverse_twice {g : Polynomial ℤ} (hg : g.coeff 0 ≠ 0) :
    g.reverse.reverse = g := by
  unfold reverse
  rw [show (reflect g.natDegree g).natDegree = g.natDegree from reverse_deg hg]
  exact reflect_reflect

private theorem unit_reverse {g : Polynomial ℤ} (hu : IsUnit g) : IsUnit g.reverse := by
  obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp hu
  rw [reverse_C]
  exact hr.map C

theorem irr_of_reverse {g : Polynomial ℤ} (hg : g.coeff 0 ≠ 0)
    (hr : Irreducible g.reverse) : Irreducible g := by
  refine ⟨fun hu => hr.not_isUnit (unit_reverse hu), ?_⟩
  intro a b hab
  rw [hab, mul_coeff_zero] at hg
  rw [hab, reverse_mul_of_domain] at hr
  rcases hr.isUnit_or_isUnit rfl with h | h
  · left
    simpa only [reverse_twice (left_ne_zero_of_mul hg)] using unit_reverse h
  · right
    simpa only [reverse_twice (right_ne_zero_of_mul hg)] using unit_reverse h

end PosSplit

/-!
For coefficients at least seven the internal coefficients can simultaneously
obey the divisibility conditions at two and three. If both orientations
would leave a nontrivial content, the exceptional shape allows a separate
construction at two and five.
-/

namespace PosSplit
open Polynomial Finset

namespace Large

/-- An irreducibility criterion expressed only in terms of the coefficient list. -/
private def Cert (n : ℕ) (x : ℕ → ℤ) : Prop :=
  ∀ g : Polynomial ℤ, g.natDegree = n → (∀ i ≤ n, g.coeff i = x i) → Irreducible g

private def Pair (n : ℕ) (f : ℕ → ℤ) : Prop :=
  ∃ x y : ℕ → ℤ, (∀ i ≤ n, 1 ≤ x i ∧ 1 ≤ y i ∧ x i + y i = f i) ∧
    Cert n x ∧ Cert n y

private def back (n : ℕ) (x : ℕ → ℤ) (i : ℕ) := x (n-i)

variable {n : ℕ} {x y f : ℕ → ℤ}

private theorem cert_back (h : Cert n (back n x)) (h0 : x 0 ≠ 0) : Cert n x := by
  intro g hg hg'
  have hne : g.coeff 0 ≠ 0 := (hg' 0 (Nat.zero_le n)).symm ▸ h0
  refine irr_of_reverse hne (h g.reverse ((reverse_deg hne).trans hg) ?_)
  intro i hi
  rw [coeff_reverse, hg, revAt_le hi, hg' _ (Nat.sub_le _ _)]
  rfl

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
    (hu : ∀ i ≤ n, 7 ≤ f.coeff i) : Split f n := by
  obtain ⟨x, y, hxy, hx, hy⟩ := Large.solve (f := f.coeff) hn hu
  have hxn : x n ≠ 0 := by have := (hxy n le_rfl).1; omega
  have hyn : y n ≠ 0 := by have := (hxy n le_rfl).2.1; omega
  have dx := natDegree_ofCoeffs hxn
  have dy := natDegree_ofCoeffs hyn
  refine ⟨ofCoeffs n x, ofCoeffs n y, dx, dy, ?_,
    hx _ dx (fun _ hi => coeff_ofCoeffs _ _ hi),
    hy _ dy (fun _ hi => coeff_ofCoeffs _ _ hi), ?_⟩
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

end PosSplit

/-! Avoiding integral roots in two complementary monic quadratics. -/

namespace PosSplit
open Finset Polynomial

/- Every bad middle coefficient is the sum of two positive factors of R.
The smaller factor is below half the available range. At the endpoint we
can shift this factor down by one, since 1 cannot then be a factor in range. -/
private def excluded (T R : ℤ) : Finset ℤ :=
  (Icc 1 ((T-2)/2)).image (fun i =>
    let d := if T-1 ≤ R then i+1 else i
    d + R/d)

private theorem mem_excluded {T R d e : ℤ} (hR : 2 ≤ R) (hd : 1 ≤ d)
    (he : d ≤ e) (hp : R = d*e) (hT : d+e ≤ T-1) : d+e ∈ excluded T R := by
  have hdn : d ≠ 0 := by omega
  have hdiv : R/d = e := by rw [hp, Int.mul_ediv_cancel_left e hdn]
  by_cases hb : T-1 ≤ R
  · have h2 : 2 ≤ d := by
      by_contra! h
      have h1 : d = 1 := by omega
      rw [h1, one_mul] at hp
      omega
    refine mem_image.mpr ⟨d-1, mem_Icc.mpr (by omega), ?_⟩
    simp only [ite_eq_left hb, sub_add_cancel, hdiv]
  · have h2 : 2*d ≤ T-2 := by
      by_cases h1 : d = 1
      · omega
      have h2 : 2 ≤ d := by omega
      have hl : 2*d ≤ R := by
        rw [hp, mul_comm d]
        exact mul_le_mul_of_nonneg_right (h2.trans he) (by omega)
      omega
    refine mem_image.mpr ⟨d, mem_Icc.mpr (by omega), ?_⟩
    simp only [ite_eq_right hb, hdiv]

private theorem root_excluded {T R u x : ℤ} (hR : 2 ≤ R)
    (hu : 1 ≤ u) (ht : u ≤ T-1) (hx : x^2 + u*x + R = 0) :
    u ∈ excluded T R := by
  let d := -x
  let e := u+x
  have hp : R = d*e := by dsimp [d,e]; nlinarith
  have hs : u = d+e := by dsimp [d,e]; ring
  have hd : 1 ≤ d := by
    by_contra! h
    have hl := mul_nonpos_of_nonpos_of_nonneg (show d ≤ 0 by omega) (show 0 ≤ e by omega)
    omega
  have he : 1 ≤ e := by
    by_contra! h
    have hl := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ d by omega) (show e ≤ 0 by omega)
    omega
  rcases le_total d e with h|h
  · rw [hs]
    exact mem_excluded hR hd h hp (by omega)
  · rw [hs, add_comm d e]
    exact mem_excluded hR he h (hp.trans (mul_comm _ _)) (by omega)

theorem quadratic_choice {T R S : ℤ} (hT : 3 ≤ T) (hR : 2 ≤ R) (hS : 2 ≤ S) :
    ∃ u : ℤ, 1 ≤ u ∧ 1 ≤ T-u ∧
      (∀ x : ℤ, x^2 + u*x + R ≠ 0) ∧ (∀ x : ℤ, x^2 + (T-u)*x + S ≠ 0) := by
  let bad := excluded T R ∪ (excluded T S).image (fun v => T-v)
  have bound (r : ℤ) : (excluded T r).card ≤ ((T-2)/2).toNat := by
    refine card_image_le.trans_eq ?_
    rw [Int.card_Icc, add_sub_cancel_right]
  have hb : bad.card < (Icc 1 (T-1)).card := by
    refine (card_union_le _ _).trans_lt ?_
    refine (Nat.add_le_add (bound R) (card_image_le.trans (bound S))).trans_lt ?_
    rw [Int.card_Icc]
    omega
  obtain ⟨u,hu,hn⟩ := exists_mem_notMem_of_card_lt_card hb
  obtain ⟨hl,hh⟩ := mem_Icc.mp hu
  refine ⟨u, hl, by omega, ?_, ?_⟩
  · intro x hx
    exact hn (mem_union_left _ (root_excluded hR hl hh hx))
  · intro x hx
    refine hn (mem_union_right _ (mem_image.mpr ⟨T-u, ?_, sub_sub_cancel _ _⟩))
    exact root_excluded hS (by omega) (by omega) hx

theorem split_of_reverse {f g h : Polynomial ℤ} {n : ℕ} (hf : Good f n)
    (hg : g.natDegree = n) (hh : h.natDegree = n)
    (ig : Irreducible g) (ih : Irreducible h)
    (hcoeff : ∀ i ≤ n, 1 ≤ g.coeff (n-i) ∧ 1 ≤ h.coeff i ∧
      g.coeff (n-i) + h.coeff i = f.coeff i) : Split f n := by
  have hg₀ : g.coeff 0 ≠ 0 := by
    have ht := (hcoeff n le_rfl).1
    rw [Nat.sub_self] at ht
    omega
  have hgr : g.reverse.natDegree = n := (reverse_deg hg₀).trans hg
  have hir : Irreducible g.reverse := by
    have hc : g.reverse.coeff 0 ≠ 0 := by
      rw [coeff_zero_reverse, leadingCoeff_ne_zero]
      exact fun he => hg₀ (by rw [he, coeff_zero])
    apply irr_of_reverse hc
    rwa [reverse_twice hg₀]
  have hval (i : ℕ) (hi : i ≤ n) : g.reverse.coeff i = g.coeff (n-i) := by
    rw [coeff_reverse, hg, revAt_le hi]
  refine ⟨g.reverse, h, hgr, hh, ?_, hir, ih, ?_⟩
  · intro i hi
    rw [hval i hi]
    exact ⟨(hcoeff i hi).1, (hcoeff i hi).2.1⟩
  · ext i
    rw [coeff_add]
    by_cases hi : i ≤ n
    · rw [hval i hi]
      exact (hcoeff i hi).2.2
    · rw [coeff_eq_zero_of_natDegree_lt (show g.reverse.natDegree < i by omega),
          coeff_eq_zero_of_natDegree_lt (show h.natDegree < i by omega),
          coeff_eq_zero_of_natDegree_lt (hf.1.trans_lt (lt_of_not_ge hi)), zero_add]

private theorem one_split {f : Polynomial ℤ} (hf : Good f 1) : Split f 1 := by
  have h₀ := hf.2 0 (by decide)
  have h₁ := hf.2 1 (by decide)
  have hir (r : ℤ) : Irreducible (X + C r) :=
    (monic_X_add_C r).irreducible_of_degree_eq_one (degree_X_add_C _)
  refine split_of_reverse hf (natDegree_X_add_C (f.coeff 1 - 1))
    (natDegree_X_add_C (f.coeff 0 - 1)) (hir _) (hir _) ?_
  intro i hi
  interval_cases i <;> simp only [coeff_add, coeff_X, coeff_C] <;> norm_num <;> omega

private noncomputable def quad (u r : ℤ) : Polynomial ℤ := X^2 + C u * X + C r

private theorem quad_deg (u r : ℤ) : (quad u r).natDegree = 2 := by
  simpa only [quad, map_one, one_mul] using
    (natDegree_quadratic (b := u) (c := r) (one_ne_zero : (1:ℤ) ≠ 0))

private theorem quad_irr {u r : ℤ} (hne : ∀ x : ℤ, x^2 + u*x + r ≠ 0) :
    Irreducible (quad u r) := by
  have hm : Monic (quad u r) := by
    rw [Monic.def, leadingCoeff, quad_deg]
    simp only [quad, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hd := quad_deg u r
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three hd.ge (by omega),
    roots_eq_zero_iff_not_isRoot hm.ne_zero]
  intro x
  simpa only [IsRoot, quad, eval_add, eval_pow, eval_X, eval_mul, eval_C] using hne x

private theorem two_split {f : Polynomial ℤ} (hf : Good f 2) : Split f 2 := by
  have h₀ := hf.2 0 (by decide)
  have h₁ := hf.2 1 (by decide)
  have h₂ := hf.2 2 (by decide)
  obtain ⟨u,hu,hv,hr,hs⟩ := quadratic_choice (R := f.coeff 2 - 1) (S := f.coeff 0 - 1)
    h₁ (by omega) (by omega)
  refine split_of_reverse hf (quad_deg _ _) (quad_deg _ _) (quad_irr hr) (quad_irr hs) ?_
  intro i hi
  interval_cases i <;> simp only [quad, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;>
    norm_num <;> omega

theorem small_degree {f : Polynomial ℤ} {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 2)
    (hf : Good f n) : Split f n := by
  interval_cases n
  · exact one_split hf
  · exact two_split hf

end PosSplit

/-!
The cubic case of positive splitting. For fixed endpoint coefficients the
forbidden choices of the two middle coefficients are described by the
possible negative integer roots of two monic cubics. The four initial
choices suffice unless one cubic forbids both corners and the other
forbids both remaining choices.
-/

namespace PosSplit

open Polynomial

namespace DegreeThree

/-- A root at `-d` of `X³ + u X² + (B - v) X + r`. -/
private def bad (B r u v : ℤ) : Prop :=
  ∃ d : ℤ, 1 ≤ d ∧ r = d^3 - u * d^2 + (B - v) * d

private def lo (B d : ℤ) := d^3 - 2 * d^2 + (B - 2) * d

private def hi (B d : ℤ) := d^3 - d^2 + (B - 1) * d

/-- The intervals of forbidden constants for different roots have disjoint
interiors. Equality at a shared endpoint requires `d = 1` and `B = 3`. -/
private theorem sep {B d e : ℤ} (hB : 3 ≤ B) (hd : 1 ≤ d) (hde : d < e) :
    hi B d + 2 * d * (d - 1) + (B - 3) ≤ lo B e := by
  have hlo (x : ℤ) : lo B x = x * (x - 1)^2 + (B - 3) * x := by unfold lo; ring
  have he : d + 1 ≤ e := by omega
  calc
    _ = lo B (d + 1) := by unfold lo hi; ring
    _ ≤ lo B e := by
      rw [hlo, hlo]
      gcongr <;> omega

private theorem interior {B d e r : ℤ} (hB : 3 ≤ B)
    (hd : 1 ≤ d) (hl : lo B d < r) (hu : r < hi B d)
    (he : 1 ≤ e) (hl' : lo B e ≤ r) (hu' : r ≤ hi B e) : d = e := by
  rcases lt_trichotomy d e with h | h | h
  · have hgap := sep hB hd h
    have : 0 ≤ 2 * d * (d - 1) := mul_nonneg (by omega) (by omega)
    omega
  · exact h
  · have hgap := sep hB he h
    have : 0 ≤ 2 * e * (e - 1) := mul_nonneg (by omega) (by omega)
    omega

private theorem ends {B d : ℤ} (hd : 1 ≤ d) : lo B d < hi B d := by
  unfold lo hi
  nlinarith only [hd, sq_nonneg d]

private theorem middle12 {B d r : ℤ} (hd : 1 ≤ d)
    (he : r = d^3 - 1 * d^2 + (B - 2) * d) : lo B d < r ∧ r < hi B d := by
  unfold lo hi
  constructor <;> nlinarith only [hd, he, sq_nonneg (d - 1)]

private theorem middle21 {B d r : ℤ} (hd : 1 ≤ d)
    (he : r = d^3 - 2 * d^2 + (B - 1) * d) : lo B d < r ∧ r < hi B d := by
  unfold lo hi
  constructor <;> nlinarith only [hd, he, sq_nonneg (d - 1)]

/-- A single cubic cannot exclude both a corner and an interior choice. -/
private theorem exclusive {B r : ℤ} (hB : 3 ≤ B) :
    (bad B r 1 1 ∨ bad B r 2 2) → ¬(bad B r 1 2 ∨ bad B r 2 1) := by
  intro hc hm
  have hex : ∃ d : ℤ, 1 ≤ d ∧ lo B d < r ∧ r < hi B d := by
    rcases hm with ⟨d, hd, he⟩ | ⟨d, hd, he⟩
    · exact ⟨d, hd, middle12 hd he⟩
    · exact ⟨d, hd, middle21 hd he⟩
  obtain ⟨d, hd, hl, hu⟩ := hex
  rcases hc with ⟨e, he, hr⟩ | ⟨e, he, hr⟩
  · have hr' : r = hi B e := by simpa only [hi, one_mul] using hr
    have hde := interior hB hd hl hu he ((ends he).le.trans_eq hr'.symm) hr'.le
    exact hu.ne (hde.symm ▸ hr')
  · have hr' : r = lo B e := hr
    have hde := interior hB hd hl hu he hr'.ge (hr'.le.trans (ends he).le)
    exact hl.ne (hde.symm ▸ hr'.symm)

private theorem corners {B r : ℤ} (hB : 3 ≤ B)
    (h₁ : bad B r 1 1) (h₂ : bad B r 2 2) : B = 3 ∧ r = 2 := by
  obtain ⟨d, hd, hr⟩ := h₁
  obtain ⟨e, he, he'⟩ := h₂
  have hr' : r = hi B d := by simpa only [hi, one_mul] using hr
  have he'' : r = lo B e := he'
  have hde : d < e := by
    rcases lt_trichotomy d e with h | h | h
    · exact h
    · subst e
      exact False.elim ((ends hd).ne (he''.symm.trans hr'))
    · have hgap := sep hB he h
      have h₀ : 0 ≤ 2 * e * (e - 1) := mul_nonneg (by omega) (by omega)
      have h₁ : lo B e < hi B e := ends he
      have h₂ : lo B d < hi B d := ends hd
      omega
  have hgap := sep hB hd hde
  have hprod : 2 * (d - 1) ≤ 2 * d * (d - 1) :=
    mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hd' : d = 1 := by omega
  have hB' : B = 3 := by omega
  exact ⟨hB', by rw [hr', hd', hB']; rfl⟩

private theorem middles {B r : ℤ} (hB : 3 ≤ B)
    (h₁ : bad B r 1 2) (h₂ : bad B r 2 1) : r = B - 2 := by
  obtain ⟨d, hd, hr⟩ := h₁
  obtain ⟨e, he, he'⟩ := h₂
  obtain ⟨hl, hu⟩ := middle12 hd hr
  obtain ⟨hl', hu'⟩ := middle21 he he'
  obtain rfl := interior hB hd hl hu he hl'.le hu'.le
  have hprod : d * (d - 1) = 0 := by linear_combination he' - hr
  have hd' : d = 1 := by rcases mul_eq_zero.mp hprod with h | h <;> omega
  rw [hr, hd']
  ring

/-- If both corners are excluded on one side and both interior choices on the
other, the choice `(3, 1)` works after interchanging the sides if necessary. -/
private theorem alternate {B r A s : ℤ} (hB : B = 3) (hr : r = 2)
    (hA : s = A - 2) (hs : 2 ≤ s) :
    3 < A ∧ 1 < B ∧ ¬bad B r 3 1 ∧ ¬bad A s 1 3 := by
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rintro ⟨d, hd, he⟩
    rw [hB, hr] at he
    have hd' : 3 ≤ d := by
      by_contra h
      interval_cases d <;> norm_num at he
    have hprod : (3 : ℤ) * 2 * 1 ≤ d * (d - 1) * (d - 2) := by gcongr <;> omega
    linarith only [hprod, he]
  · rintro ⟨d, hd, he⟩
    have hd' : 2 ≤ d := by
      by_contra h
      have : d = 1 := by omega
      rw [this] at he
      linarith
    have hprod : (2 : ℤ)^2 * 1 ≤ d^2 * (d - 1) := by gcongr; omega
    have hlin : (A - 3) * 2 ≤ (A - 3) * d := mul_le_mul_of_nonneg_left hd' (by omega)
    linarith only [hprod, hlin, he, hA, hs]

private theorem choose {A B r s : ℤ} (hA : 3 ≤ A) (hB : 3 ≤ B)
    (hr : 2 ≤ r) (hs : 2 ≤ s) :
    ∃ u v : ℤ, 1 ≤ u ∧ u < A ∧ 1 ≤ v ∧ v < B ∧
      ¬bad B r u v ∧ ¬bad A s v u := by
  by_contra! h
  have h0 (u v : ℤ) (hu : 1 ≤ u) (hu' : u < A) (hv : 1 ≤ v) (hv' : v < B) :
      bad B r u v ∨ bad A s v u := or_iff_not_imp_left.mpr (h u v hu hu' hv hv')
  have h11 := h0 1 1 (by decide) (by omega) (by decide) (by omega)
  have h12 := h0 1 2 (by decide) (by omega) (by decide) (by omega)
  have h21 := h0 2 1 (by decide) (by omega) (by decide) (by omega)
  have h22 := h0 2 2 (by decide) (by omega) (by decide) (by omega)
  have hx : (bad B r 1 1 ∧ bad B r 2 2 ∧ bad A s 1 2 ∧ bad A s 2 1) ∨
      (bad A s 1 1 ∧ bad A s 2 2 ∧ bad B r 1 2 ∧ bad B r 2 1) := by
    have hf := exclusive (r := r) hB
    have hg := exclusive (r := s) hA
    grind
  rcases hx with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · obtain ⟨hB', hr'⟩ := corners hB a b
    obtain ⟨hu, hv, hu', hv'⟩ := alternate hB' hr' (middles hA c d) hs
    exact hv' (h 3 1 (by decide) hu (by decide) hv hu')
  · obtain ⟨hA', hs'⟩ := corners hA a b
    obtain ⟨hu, hv, hu', hv'⟩ := alternate hA' hs' (middles hB c d) hr
    exact hu' (h 1 3 (by decide) hv (by decide) hu hv')

private noncomputable def cubic (u b r : ℤ) : Polynomial ℤ :=
  C 1 * X^3 + C u * X^2 + C b * X + C r

private theorem degree (u b r : ℤ) : (cubic u b r).natDegree = 3 :=
  natDegree_cubic (by decide : (1 : ℤ) ≠ 0)

private theorem coeff (u b r : ℤ) (i : ℕ) :
    (cubic u b r).coeff i = (if i = 3 then 1 else 0) +
      (if i = 2 then u else 0) + (if i = 1 then b else 0) + (if i = 0 then r else 0) := by
  simp only [cubic, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]

private theorem irr {B r u v : ℤ} (hr : 2 ≤ r) (hu : 1 ≤ u) (hv : v < B)
    (h : ¬bad B r u v) : Irreducible (cubic u (B - v) r) := by
  have hm : (cubic u (B - v) r).Monic := by
    rw [Monic.def, leadingCoeff, degree, coeff]
    norm_num
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [degree]; decide) (degree _ _ _).le, roots_eq_zero_iff_not_isRoot hm.ne_zero]
  intro x hx
  simp only [IsRoot.def, cubic, eval_add, eval_mul, eval_pow, eval_C, eval_X, one_mul] at hx
  obtain hneg | hpos := lt_or_ge x 0
  · exact h ⟨-x, by omega, by linear_combination hx⟩
  · have hb : 0 < B - v := sub_pos.mpr hv
    have : 0 < x^3 + u * x^2 + (B - v) * x + r := by positivity
    exact this.ne' hx

end DegreeThree

/-- Split a positive cubic by fixing the constant coefficient of its first
summand and the leading coefficient of its second summand at one. -/
theorem degree_three {f : Polynomial ℤ} (hf : Good f 3) : Split f 3 := by
  -- Write A = f₁, B = f₂, r = f₃ - 1 and s = f₀ - 1. The summands are
  -- 1 + uX + (B - v)X² + rX³ and s + (A - u)X + vX² + X³.
  have hA := hf.2 1 (by decide)
  have hB := hf.2 2 (by decide)
  have hr : 2 ≤ f.coeff 3 - 1 := by have := hf.2 3 le_rfl; omega
  have hs : 2 ≤ f.coeff 0 - 1 := by have := hf.2 0 (by decide); omega
  obtain ⟨u, v, hu, hu', hv, hv', hg, hh⟩ := DegreeThree.choose hA hB hr hs
  refine split_of_reverse hf (DegreeThree.degree _ _ _) (DegreeThree.degree _ _ _)
    (DegreeThree.irr hr hu hv' hg) (DegreeThree.irr hs hv hu' hh) ?_
  intro i hi
  interval_cases i <;> norm_num [DegreeThree.coeff] <;> omega

end PosSplit
