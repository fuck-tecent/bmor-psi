import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.PolynomialArcs
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumSieve
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumTests

open Finset

namespace BilateralAnchor.Cost

open Classical in
def SliceCharacters (x X : ℕ) (Q E : ℝ) (f : ℕ → ℝ) (d : ℝ) : Prop :=
  ∀ l u : ℕ, x ≤ l → l ≤ u → u ≤ X → ∀ q : ℕ, 0 < q → (q:ℝ) ≤ Q →
    ∀ χ : DirichletCharacter ℂ q,
    ‖(∑ n ∈ Ioc l u, (f n : ℂ) * χ (n : ZMod q)) -
      (if χ = 1 then ((u-l:ℕ):ℂ) * (d:ℂ) else 0)‖ ≤ E

def SliceUnits (x X : ℕ) (Q : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ n ∈ Ioc x X, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ Q → ¬ n.Coprime q → f n = 0

variable {x X l u q : ℕ} {Q E d : ℝ} {f : ℕ → ℝ}

theorem slice_coprime {n y : ℕ} (hy : n % q = y) : n.Coprime q ↔ y.Coprime q := by
  rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, hy, Nat.coprime_iff_gcd_eq_one]

open Classical in
private theorem slice_project [NeZero q] (S : Finset ℕ) (f : ℕ → ℝ) (m : ℝ)
    (y : ℕ) (hy : y < q) (hc : y.Coprime q) :
    (((∑ n ∈ S with n % q = y, f n) - m / (q.totient : ℝ) : ℝ) : ℂ) =
      (∑ χ : DirichletCharacter ℂ q, χ (y : ZMod q)⁻¹ *
        ((∑ n ∈ S, (f n : ℂ) * χ (n : ZMod q)) - (if χ = 1 then (m:ℂ) else 0))) /
          q.totient := by
  have hu : IsUnit (y : ZMod q) := (ZMod.isUnit_iff_coprime y q).mpr hc
  have hi : IsUnit (y : ZMod q)⁻¹ :=
    isUnit_of_dvd_one ⟨(y : ZMod q), (ZMod.inv_mul_of_unit _ hu).symm⟩
  have hp : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hsum : (∑ χ : DirichletCharacter ℂ q, χ (y : ZMod q)⁻¹ *
      ∑ n ∈ S, (f n : ℂ) * χ (n : ZMod q)) =
      (∑ n ∈ S with n % q = y, (f n : ℂ)) * (q.totient : ℂ) := by
    simp only [mul_sum]
    rw [sum_comm, sum_filter, sum_mul]
    refine sum_congr rfl fun v _ => ?_
    have hswap (χ : DirichletCharacter ℂ q) :
        χ (y : ZMod q)⁻¹ * ((f v : ℂ) * χ (v : ZMod q)) =
          (f v : ℂ) * (χ (y : ZMod q)⁻¹ * χ (v : ZMod q)) := mul_left_comm _ _ _
    simp_rw [hswap]
    rw [← mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
    simp only [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hy, eq_comm (a := y)]
    split_ifs <;> simp
  rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
  simp only [mul_sub, sum_sub_distrib, hsum]
  rw [sub_div, mul_div_cancel_right₀ _ hp,
    sum_eq_single_of_mem (1 : DirichletCharacter ℂ q) (mem_univ _)]
  · simp [MulChar.one_apply hi]
  · intro χ _ hχ
    simp [hχ]

theorem SliceCharacters.ap (h : SliceCharacters x X Q E f d) (hs : SliceUnits x X Q f)
    (hl : x ≤ l) (hlu : l ≤ u) (hu : u ≤ X) (hq : 0 < q) (hQ : (q:ℝ) ≤ Q)
    (y : ℕ) (hy : y < q) :
    |(∑ n ∈ Ioc l u with n % q = y, f n) -
      (if y.Coprime q then ((u-l:ℕ):ℝ) * d / q.totient else 0)| ≤ E := by
  classical
  have : NeZero q := ⟨hq.ne'⟩
  have he := h l u hl hlu hu q hq hQ
  split
  next hc =>
    have hn : (univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
      rw [card_univ, ← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    have hp : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
    rw [← Real.norm_eq_abs, ← Complex.norm_real, slice_project _ _ _ y hy hc,
      norm_div, Complex.norm_natCast, div_le_iff₀ hp]
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ E ?_).trans_eq ?_)
    · intro χ _
      rw [norm_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (he χ)
    · rw [hn, nsmul_eq_mul, mul_comm]
  next hc =>
    rw [sum_eq_zero, sub_zero, abs_zero]
    · exact (norm_nonneg _).trans (he 1)
    · intro n hn
      obtain ⟨hm,hmod⟩ := mem_filter.mp hn
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hm
      exact hs n (mem_Ioc.mpr ⟨hl.trans_lt h₁,h₂.trans hu⟩) q hq hQ
        (mt (slice_coprime hmod).mp hc)

end BilateralAnchor.Cost

open Finset

namespace BilateralAnchor.Cost

variable {x X l u q M : ℕ} {Q E d : ℝ} {f : ℕ → ℝ}

private theorem slice_qmodel_ap (l u : ℕ) (hq : 0 < q) (y : ℕ) (hy : y < q) (d : ℝ) :
    |(∑ n ∈ Ioc l u with n % q = y, d * qModel q n) -
      (if y.Coprime q then ((u-l:ℕ):ℝ) * d / q.totient else 0)| ≤ |d| * q := by
  let S := (Ioc l u).filter (fun n => n % q = y)
  have hc (n : ℕ) (hn : n ∈ S) : n.Coprime q ↔ y.Coprime q :=
    slice_coprime (mem_filter.mp hn).2
  split
  next hp =>
    have hn : (q:ℝ) ≠ 0 := by positivity
    have hh : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
    have hcnt : |(S.card:ℝ) - ((u-l:ℕ):ℝ) / q| ≤ 1 := by
      have he : S = (Icc (l+1) u).filter (fun n => n ≡ y [MOD q]) := by
        ext n
        simp only [S, mem_filter, mem_Ioc, mem_Icc, Nat.ModEq, Nat.mod_eq_of_lt hy,
          Nat.succ_le_iff]
      have h := arc_residue (l+1) u q y hq
      rwa [← he, Nat.card_Icc, Nat.add_sub_add_right] at h
    have he : (∑ n ∈ S, d * qModel q n) = (S.card:ℝ) * (d * ((q:ℝ) / q.totient)) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun n hn => by rw [qModel, ite_eq_left ((hc n hn).mpr hp)]
    change |(∑ n ∈ S, d * qModel q n) - _| ≤ _
    rw [he, show (S.card:ℝ) * (d * ((q:ℝ) / q.totient)) -
        ((u-l:ℕ):ℝ) * d / q.totient =
        ((S.card:ℝ) - ((u-l:ℕ):ℝ) / q) * (d * ((q:ℝ) / q.totient)) by
          field_simp,
      abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q:ℝ) / q.totient)]
    exact (mul_le_of_le_one_left (by positivity) hcnt).trans
      (mul_le_mul_of_nonneg_left (div_le_self (by positivity) hh) (abs_nonneg _))
  next hp =>
    rw [sum_eq_zero, sub_zero, abs_zero]
    · positivity
    · intro n hn
      rw [qModel, ite_eq_right (mt (hc n hn).mp hp), mul_zero]

theorem SliceCharacters.near [NeZero M] (h : SliceCharacters x X Q E f d)
    (hs : SliceUnits x X Q f) (hl : x ≤ l) (hlu : l ≤ u) (hu : u ≤ X)
    (hq : 0 < q) (hQ : (q:ℝ) ≤ Q) (r : ZMod M) :
    ‖arcSum r f (l+1) u - (d:ℂ) * arcSum r (qModel q) (l+1) u‖ ≤
      ((q:ℝ) + ((u-l:ℕ):ℝ) * ‖1 - ZMod.stdAddChar ((q:ZMod M)*r)‖) *
        (E + |d| * q) := by
  have hn : 0 ≤ E := (norm_nonneg _).trans (h l u hl hlu hu q hq hQ 1)
  have he : (d:ℂ) * arcSum r (qModel q) (l+1) u =
      arcSum r (fun n => d * qModel q n) (l+1) u := by
    simp only [arcSum, mul_sum, Complex.ofReal_mul, mul_assoc]
  rw [he, ← arcSum_sub]
  by_cases ht : l+1 ≤ u
  · have hf : ∀ v ∈ Icc (l+1) u, ∀ y ∈ range q,
        |∑ n ∈ Icc (l+1) v with n % q = y, (f n - d * qModel q n)| ≤ E + |d| * q := by
      intro v hv y hy
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hv
      have hs' : Icc (l+1) v = Ioc l v := by ext; simp
      rw [hs', sum_sub_distrib]
      refine (abs_sub_le _ _ _).trans (add_le_add (h.ap hs hl (by omega) (h₂.trans hu)
        hq hQ y (mem_range.mp hy)) ?_)
      rw [abs_sub_comm]
      exact slice_qmodel_ap l v hq y (mem_range.mp hy) d
    have ha := near_interval (l+1) u q M hq ht r (fun n => f n - d * qModel q n)
      (E + |d| * q) (by positivity) hf
    rwa [Nat.add_sub_add_right] at ha
  · rw [arcSum, Icc_eq_empty_of_lt (lt_of_not_ge ht), sum_empty, norm_zero]
    positivity

end BilateralAnchor.Cost

open Finset

namespace BilateralAnchor.Cost

variable {M q : ℕ} [NeZero M] {δ : ℝ}

/-- Inclusion-exclusion over a single denominator, as in PolynomialArcs. -/
private theorem slice_unit_expand (hq : 0 < q) (n : ℕ) :
    qModel q n = ((q:ℝ) / q.totient) * ∑ U ∈ q.primeFactors.powerset,
      (-1:ℝ)^U.card * (if (∏ p ∈ U, p) ∣ n then 1 else 0) := by
  let f (p : ℕ) : ℝ := if p ∣ n then -1 else 0
  have he : qModel q n = ((q:ℝ) / q.totient) * ∏ p ∈ q.primeFactors, (1 + f p) := by
    rw [qModel]
    split
    next hc =>
      have hp : (∏ p ∈ q.primeFactors, (1 + f p)) = 1 := by
        refine prod_eq_one fun p hp => ?_
        obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
        have hpn : ¬ p ∣ n := fun hv =>
          (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hpr,hv,hpd⟩) hc
        simp [f,hpn]
      rw [hp,mul_one]
    next hc =>
      obtain ⟨p,hpr,hpn,hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      rw [prod_eq_zero (hpr.mem_primeFactors hpd hq.ne') (by simp [f,hpn]), mul_zero]
  rw [he, prod_one_add]
  congr 1
  refine sum_congr rfl fun U hU => ?_
  by_cases hu : (∏ p ∈ U, p) ∣ n
  · rw [ite_eq_left hu, mul_one]
    have hf (p : ℕ) (hp : p ∈ U) : f p = -1 :=
      ite_eq_left (dvd_trans (dvd_prod_of_mem (fun p => p) hp) hu)
    rw [prod_congr rfl hf, prod_const]
  · have hb : ¬ ∀ p ∈ U, p ∣ n := fun hv => hu <|
      prod_primes_dvd n (fun p hp => (Nat.prime_of_mem_primeFactors
        (mem_powerset.mp hU hp)).prime) hv
    push Not at hb
    obtain ⟨p,hp,hn⟩ := hb
    rw [ite_eq_right hu, mul_zero, prod_eq_zero hp (by simp [f,hn])]

noncomputable def sliceMultSum (r : ZMod M) (q a b : ℕ) : ℂ :=
  ∑ n ∈ Icc a b with q ∣ n, ZMod.stdAddChar ((n:ZMod M)*r)

theorem sliceMultSum_bound (hq : 0 < q) (r : ZMod M) (a b : ℕ) :
    ‖sliceMultSum r q a b‖ ≤ 1 + ((Icc a b).card:ℝ)/q := by
  refine (norm_sum_le _ _).trans ?_
  have hmod := (abs_le.mp (arc_residue a b q 0 hq)).2
  simp only [Nat.modEq_zero_iff_dvd] at hmod
  have hχ (z : ZMod M) : ‖ZMod.stdAddChar z‖ = 1 := Circle.norm_coe _
  simp only [hχ, sum_const, nsmul_eq_mul, mul_one]
  exact sub_le_iff_le_add.mp hmod

/-- When q is the first near denominator, all proper divisors are far.
Only the subset whose product equals q can contribute a long sum. -/
theorem slice_qmodel_bound (hq : 0 < q) (r : ZMod M) (a b : ℕ)
    (hd : 0 < δ) (hfar : ∀ m : ℕ, 0 < m → m < q →
      δ ≤ ‖1 - ZMod.stdAddChar ((m:ZMod M)*r)‖) :
    ‖arcSum r (qModel q) a b‖ ≤
      (q:ℝ)^2 * (2/δ) + ((q:ℝ) / q.totient) * ‖sliceMultSum r q a b‖ := by
  let D (U : Finset ℕ) := ∏ p ∈ U, p
  let A : ℝ := (q:ℝ) / q.totient
  have hA : 0 ≤ A := by unfold A; positivity
  have hA' : A ≤ q := div_le_self (Nat.cast_nonneg _) (by
    exact_mod_cast (show 1 ≤ q.totient from Nat.totient_pos.mpr hq))
  have hexp : arcSum r (qModel q) a b =
      ∑ U ∈ q.primeFactors.powerset, (A:ℂ) * (-1:ℂ)^U.card *
        sliceMultSum r (D U) a b := by
    simp only [arcSum, slice_unit_expand hq, Complex.ofReal_mul, Complex.ofReal_sum,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, mul_sum, sum_mul,
      D, A, sliceMultSum]
    rw [sum_comm]
    refine sum_congr rfl fun U _ => ?_
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    split <;> simp [mul_assoc]
  have hu (U : Finset ℕ) (hU : U ∈ q.primeFactors.powerset) :
      ‖(A:ℂ) * (-1:ℂ)^U.card * sliceMultSum r (D U) a b‖ ≤
        (q:ℝ) * (2/δ) + (if U = q.primeFactors then A * ‖sliceMultSum r q a b‖ else 0) := by
    have hp (p : ℕ) (h : p ∈ U) := Nat.prime_of_mem_primeFactors (mem_powerset.mp hU h)
    have hpos : 0 < D U := prod_pos fun p h => (hp p h).pos
    have hdiv : D U ∣ q := prod_primes_dvd q (fun p h => (hp p h).prime)
      (fun p h => (Nat.mem_primeFactors.mp (mem_powerset.mp hU h)).2.1)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA,
      norm_pow, norm_neg, norm_one, one_pow, mul_one]
    by_cases he : D U = q
    · have he' : U = q.primeFactors := by
        rw [← he]
        exact (Nat.primeFactors_prod hp).symm
      rw [ite_eq_left he', he]
      exact le_add_of_nonneg_left (by positivity)
    · have hlt := lt_of_le_of_ne (Nat.le_of_dvd hq hdiv) he
      have h := far_divisor r δ hd (D U) hpos (hfar _ hpos hlt) a b
      exact (mul_le_mul hA' h (norm_nonneg _) (Nat.cast_nonneg _)).trans
        (le_add_of_nonneg_right (by split <;> positivity))
  rw [hexp]
  refine (norm_sum_le _ _).trans ((sum_le_sum hu).trans ?_)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq', ite_eq_left (mem_powerset.mpr
    (Subset.refl q.primeFactors)), ← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (q_card q hq) (Nat.cast_nonneg _)).trans_eq (sq _).symm)
      (by positivity)) le_rfl

end BilateralAnchor.Cost

open Finset

namespace BilateralAnchor.Cost

variable {x X l u q M : ℕ} {Q E d H C ε : ℝ} {f : ℕ → ℝ}

theorem slice_near_budget (hQ : 1 ≤ Q) (hH : Q^5 ≤ H) (hE : E ≤ H/Q^4)
    (he : 0 ≤ E) (hd : |d| ≤ C) (hq : (q:ℝ) ≤ Q) {r : ℝ} (hr : 0 ≤ r)
    (hn : ((u-l:ℕ):ℝ) ≤ 1100*H) (hf : H*r ≤ Q^3) :
    ((q:ℝ) + ((u-l:ℕ):ℝ) * r) * (E + |d| * q) ≤
      1101 * (1+C) * H / Q := by
  have hp : 0 < Q := zero_lt_one.trans_le hQ
  have hC := (abs_nonneg _).trans hd
  have h₁ : (q:ℝ) + ((u-l:ℕ):ℝ) * r ≤ 1101 * Q^3 := by
    have hq' : Q ≤ Q^3 := by simpa using (pow_le_pow_right₀ hQ (by decide : 1 ≤ 3))
    linarith [mul_le_mul_of_nonneg_right hn hr]
  have h₂ : E + |d| * q ≤ (1+C) * (H/Q^4) := by
    have hb : (q:ℝ) ≤ H/Q^4 := by
      refine hq.trans ?_
      rw [le_div_iff₀ (by positivity)]
      convert hH using 1
      ring
    rw [add_mul, one_mul]
    exact add_le_add hE (mul_le_mul hd hb (Nat.cast_nonneg _) hC)
  exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by field_simp)

theorem slice_budget (hQ : 1 ≤ Q) (hh : 0 < H) (hc : 0 ≤ C)
    (hq : (q:ℝ) ≤ Q) (hε : 2400 * (1+C) ≤ ε * Q) :
    1101 * (1+C) * H / Q + C * ((q:ℝ)^2 * (2/(Q^3/H))) ≤ ε * H / 2 := by
  have hp : 0 < Q := zero_lt_one.trans_le hQ
  have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg q : 0 ≤ (q:ℝ)) hq 2
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 2/(Q^3/H))) hc)).trans ?_
  field_simp
  linarith

theorem SliceCharacters.mult_peak [NeZero M] (h : SliceCharacters x X Q E f d)
    (hs : SliceUnits x X Q f) (hl : x ≤ l) (hlu : l ≤ u) (hu : u ≤ X)
    (hQ : 1 ≤ Q) (hH : Q^5 ≤ H) (hE : E ≤ H/Q^4) (hd : |d| ≤ C)
    (hε : 2400 * (1+C) ≤ ε * Q) (hn : ((u-l:ℕ):ℝ) ≤ 1100*H)
    (hq : 0 < q) (hqQ : (q:ℝ) ≤ Q) (r : ZMod M)
    (hf : H * ‖1 - ZMod.stdAddChar ((q:ZMod M)*r)‖ ≤ Q^3)
    (hfar : ∀ m : ℕ, 0 < m → m < q → Q^3/H ≤ ‖1 - ZMod.stdAddChar ((m:ZMod M)*r)‖)
    (hbig : ε * H ≤ ‖arcSum r f (l+1) u‖) :
    ε * H / 2 ≤ C * (((q:ℝ) / q.totient) * ‖sliceMultSum r q (l+1) u‖) := by
  have hp : 0 < Q := zero_lt_one.trans_le hQ
  have hh : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hc := (abs_nonneg _).trans hd
  have he : 0 ≤ E := (norm_nonneg _).trans (h l u hl hlu hu q hq hqQ 1)
  have hnear := (h.near hs hl hlu hu hq hqQ r).trans
    (slice_near_budget hQ hH hE he hd hqQ (norm_nonneg _) hn hf)
  have hmodel := slice_qmodel_bound hq r (l+1) u (by positivity : 0 < Q^3/H) hfar
  have hrest := slice_budget hQ hh hc hqQ hε
  have hall := hbig.trans ((norm_le_norm_sub_add _ _).trans (add_le_add hnear le_rfl))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hall
  have hbound := hall.trans (add_le_add le_rfl (mul_le_mul hd hmodel (norm_nonneg _) hc))
  linarith only [hbound,hrest]

end BilateralAnchor.Cost

open Finset

namespace BilateralAnchor.Cost

variable {M q a b : ℕ} [NeZero M] {C ε H : ℝ}

theorem slice_totient_order (hq : 0 < q) {B : ℕ} (hb : q.totient ≤ B) :
    q ≤ B * (B+2)^(B+2) := by
  have hp (p : ℕ) (h : p ∈ q.primeFactors) : p < B + 2 := by
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
    have he := Nat.le_of_dvd (Nat.totient_pos.mpr hq) (Nat.totient_dvd_of_dvd hd)
    rw [Nat.totient_prime hp] at he
    omega
  have hn : 0 < ∏ p ∈ q.primeFactors, (p-1) := by
    apply Finset.prod_pos
    intro p hm
    have := (Nat.prime_of_mem_primeFactors hm).two_le
    omega
  have hc : q.primeFactors.card ≤ B+2 := by
    have hs : q.primeFactors ⊆ range (B+2) := fun p h => mem_range.mpr (hp p h)
    simpa only [card_range] using card_le_card hs
  refine (Nat.le_mul_of_pos_right q hn).trans ?_
  rw [← Nat.totient_mul_prod_primeFactors]
  refine Nat.mul_le_mul hb ?_
  refine (prod_le_prod₀ (fun i _ => Nat.zero_le i)
    (fun p h => (hp p h).le)).trans ?_
  rw [prod_const]
  exact Nat.pow_le_pow_right (by omega) hc

noncomputable def sliceOrder (C ε : ℝ) : ℕ :=
  let B := ⌈2202 * C / ε⌉₊
  B * (B+2)^(B+2)

noncomputable def sliceLimit (C ε : ℝ) : ℕ :=
  sliceOrder C ε + ⌈4 * C * sliceOrder C ε / ε⌉₊

theorem slice_order_small (hq : 0 < q) (r : ZMod M) (hC : 0 ≤ C) (he : 0 < ε)
    (hh : 0 < H) (hqH : (q:ℝ) ≤ H) (hab : ((Icc a b).card:ℝ) ≤ 1100 * H)
    (hbig : ε * H / 2 ≤ C * (((q:ℝ) / q.totient) * ‖sliceMultSum r q a b‖)) :
    q ≤ sliceOrder C ε := by
  have hq' : 0 < (q:ℝ) := by positivity
  have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hu := hbig.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((sliceMultSum_bound hq r a b).trans
      (add_le_add le_rfl (div_le_div_of_nonneg_right hab hq'.le))) (by positivity)) hC)
  have hu' : (q.totient:ℝ) ≤ 2202 * C / ε := by
    rw [le_div_iff₀ he]
    field_simp at hu
    have ht := mul_le_mul_of_nonneg_left hqH hC
    apply le_of_mul_le_mul_right _ hh
    linarith
  exact slice_totient_order hq (Nat.cast_le (α:=ℝ) |>.mp (hu'.trans (Nat.le_ceil _)))

theorem slice_limit_small (hq : 0 < q) (r : ZMod M) (hC : 0 ≤ C) (he : 0 < ε)
    (hh : 0 < H) (hqH : (q:ℝ) ≤ H) (hab : ((Icc a b).card:ℝ) ≤ 1100 * H)
    (hbig : ε * H / 2 ≤ C * (((q:ℝ) / q.totient) * ‖sliceMultSum r q a b‖)) :
    q ≤ sliceLimit C ε ∧
      H * ‖1 - ZMod.stdAddChar ((q:ZMod M)*r)‖ ≤ (sliceLimit C ε:ℝ) := by
  have hs := slice_order_small hq r hC he hh hqH hab hbig
  refine ⟨hs.trans (Nat.le_add_right _ _), ?_⟩
  have hu : (q:ℝ) / q.totient ≤ sliceOrder C ε := by
    refine (div_le_self (by positivity) ?_).trans (Nat.cast_le.mpr hs)
    exact_mod_cast (show 1 ≤ q.totient from Nat.totient_pos.mpr hq)
  let D := ‖1 - ZMod.stdAddChar ((q:ZMod M)*r)‖
  by_cases hd : 0 < D
  · have h : ‖sliceMultSum r q a b‖ ≤ 2 / D := far_divisor r D hd q hq le_rfl a b
    have hv := hbig.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hu h (norm_nonneg _) (by positivity)) hC)
    have hf : H * D ≤ 4 * C * sliceOrder C ε / ε := by
      rw [le_div_iff₀ he]
      field_simp at hv
      linarith
    rw [sliceLimit, Nat.cast_add]
    exact hf.trans ((Nat.le_ceil _).trans (le_add_of_nonneg_left (by positivity)))
  · change H * D ≤ _
    exact (mul_nonpos_of_nonneg_of_nonpos hh.le (not_lt.mp hd)).trans (Nat.cast_nonneg _)

end BilateralAnchor.Cost

open Finset

namespace BilateralAnchor.Cost

variable {x X l u M : ℕ} {Q E d H C ε : ℝ} {f : ℕ → ℝ}

/-- A large Fourier coefficient near the growing family of rational points
is in fact close to one of a fixed finite set of rational points. -/
theorem SliceCharacters.compress [NeZero M] (h : SliceCharacters x X Q E f d)
    (hs : SliceUnits x X Q f) (hl : x ≤ l) (hlu : l ≤ u) (hu : u ≤ X)
    (hQ : 1 ≤ Q) (hH : Q^5 ≤ H) (hE : E ≤ H/Q^4) (hd : |d| ≤ C)
    (he : 0 < ε) (hε : 2400 * (1+C) ≤ ε * Q) (hn : ((u-l:ℕ):ℝ) ≤ 1100*H)
    (r : ZMod M) (hnear : ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ Q ∧
      H * ‖1 - ZMod.stdAddChar ((q:ZMod M)*r)‖ ≤ Q^3)
    (hbig : ε * H ≤ ‖arcSum r f (l+1) u‖) :
    ∃ q : ℕ, 0 < q ∧ q ≤ sliceLimit C ε ∧
      H * ‖1 - ZMod.stdAddChar ((q:ZMod M)*r)‖ ≤ (sliceLimit C ε:ℝ) := by
  classical
  let q := Nat.find hnear
  obtain ⟨hq,hqQ,hf⟩ := Nat.find_spec hnear
  have hp : 0 < Q := zero_lt_one.trans_le hQ
  have hh : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hfar : ∀ m : ℕ, 0 < m → m < q → Q^3/H ≤ ‖1 - ZMod.stdAddChar ((m:ZMod M)*r)‖ := by
    intro m hm hm'
    rw [div_le_iff₀ hh, mul_comm]
    exact le_of_not_gt fun ht => Nat.find_min hnear hm'
      ⟨hm,(Nat.cast_le.mpr hm'.le).trans hqQ,ht.le⟩
  have hqH : (q:ℝ) ≤ H := hqQ.trans ((by
    simpa using pow_le_pow_right₀ hQ (by decide : 1 ≤ 5) : Q ≤ Q^5).trans hH)
  have hab : ((Icc (l+1) u).card:ℝ) ≤ 1100*H := by
    rwa [Nat.card_Icc,Nat.add_sub_add_right]
  have hmul := h.mult_peak hs hl hlu hu hQ hH hE hd hε hn hq hqQ r hf hfar hbig
  exact ⟨q,hq,slice_limit_small hq r ((abs_nonneg _).trans hd) he hh hqH hab hmul⟩

end BilateralAnchor.Cost

namespace BilateralAnchor.Cost

variable {x X l u M : ℕ} {Q E d H C ε : ℝ} {f : ℕ → ℝ} [NeZero M]

theorem slice_val_gap (r : ZMod M) :
    (min r.val (-r).val : ℕ) ≤ (M:ℝ) * ‖1 - ZMod.stdAddChar r‖ := by
  by_cases h : r = 0
  · subst r
    simp
  have : NeZero r := ⟨h⟩
  have hf : ∀ a : ℤ, (min r.val (-r).val : ℕ) ≤ |(1:ℤ)*r.val - a*M| := by
    intro a
    rw [one_mul, ZMod.val_neg_of_ne_zero r, Nat.cast_min, Nat.cast_sub r.val_lt.le]
    by_cases ha : a ≤ 0
    · refine (min_le_left _ _).trans (le_trans ?_ (le_abs_self _))
      linarith [mul_nonpos_of_nonpos_of_nonneg ha (Nat.cast_nonneg M : (0:ℤ) ≤ M)]
    · have ha' : (1:ℤ) ≤ a := by omega
      refine (min_le_right _ _).trans (le_trans ?_ (neg_le_abs _))
      linarith [mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg M : (0:ℤ) ≤ M)]
  simpa only [Nat.cast_one, one_mul] using spec_far_raw M _ r 1 hf

theorem SliceCharacters.compress_val (h : SliceCharacters x X Q E f d)
    (hs : SliceUnits x X Q f) (hl : x ≤ l) (hlu : l ≤ u) (hu : u ≤ X)
    (hQ : 1 ≤ Q) (hH : Q^5 ≤ H) (hE : E ≤ H/Q^4) (hd : |d| ≤ C)
    (he : 0 < ε) (hε : 2400 * (1+C) ≤ ε * Q) (hn : ((u-l:ℕ):ℝ) ≤ 1100*H)
    (hM : (M:ℝ) ≤ 1100 * H) (r : ZMod M)
    (hnear : ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ Q ∧ H * ‖1 - ZMod.stdAddChar ((q:ZMod M)*r)‖ ≤ Q^3)
    (hbig : ε * H ≤ ‖arcSum r f (l+1) u‖) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 1100 * sliceLimit C ε ∧
      min (q • r).val (-(q • r)).val ≤ 1100 * sliceLimit C ε := by
  obtain ⟨q,hq,hq',hgap⟩ := h.compress hs hl hlu hu hQ hH hE hd he hε hn r hnear hbig
  refine ⟨q,hq,by omega,?_⟩
  have hh := (slice_val_gap (q • r)).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  rw [mul_assoc, nsmul_eq_mul] at hh
  have hf := hh.trans (mul_le_mul_of_nonneg_left hgap (by norm_num))
  rw [nsmul_eq_mul]
  exact_mod_cast hf

end BilateralAnchor.Cost

open Filter Finset MeasureTheory
open scoped Classical
namespace BilateralAnchor.Cost


private theorem slice_single_norm (q : ℕ) [NeZero q] :
    specUnitNorm q / (q:ℝ) = 1/(q.totient:ℝ) := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have ht : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hd : 0 < ∏ p ∈ q.primeFactors, ((p:ℝ)-1) :=
    prod_pos fun _ h => sub_pos.mpr (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_lt)
  have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors q)
  simp only [Nat.cast_mul,Nat.cast_prod] at he
  have he' : (∏ p ∈ q.primeFactors, ((↑(p - 1:ℕ)):ℝ)) =
      ∏ p ∈ q.primeFactors, ((p:ℝ)-1) :=
    prod_congr rfl fun p hp => by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).pos,
      Nat.cast_one]
  rw [he'] at he
  rw [specUnitNorm,prod_div_distrib,div_eq_div_iff hp.ne' ht.ne',one_mul,
    div_mul_eq_mul_div,div_eq_iff hd.ne',mul_comm]
  exact he

theorem slice_local_prod (d : specFrame) (j : Bool) {q : ℕ} [NeZero q] (b : ZMod q) :
    specLocalProd (specSingle (specBad (d.offset j))) q b / (q:ℝ) =
      if (if j then (d.N:ZMod q) - d.t - b else (d.t:ZMod q) + b).val.Coprime q
      then 1/(q.totient:ℝ) else 0 := by
  let y : ZMod q := if j then (d.N:ZMod q) - d.t - b else (d.t:ZMod q) + b
  have h (p : ℕ) [Fact p.Prime] (hp : p ∣ q) :
      ZMod.castHom hp (ZMod p) b = specMod p (d.offset j) ↔ p ∣ y.val := by
    rw [← ZMod.natCast_eq_zero_iff,← map_natCast (ZMod.castHom hp (ZMod p)),
      ZMod.natCast_zmod_val,specFrame.offset,specMod_integer]
    cases j <;> simp only [y,Bool.false_eq_true,ite_false,ite_true,map_add,map_sub,map_natCast,
      Int.cast_sub,Int.cast_neg,Int.cast_natCast]
    · rw [add_comm,add_eq_zero_iff_eq_neg]
    · rw [sub_eq_zero,eq_comm]
  have hv : specValid (d.offset j) b ↔ y.val.Coprime q := by
    refine ⟨fun hv => Nat.coprime_of_dvd fun p hp h₁ h₂ => ?_,fun hy p hp hq he => ?_⟩
    · let _ : Fact p.Prime := ⟨hp⟩
      exact hv p h₂ ((h p h₂).mpr h₁)
    · exact Nat.not_coprime_of_dvd_of_dvd hp.out.one_lt ((h p hq).mp he) hq hy
  rw [specSingle_value,ite_div,hv,slice_single_norm,zero_div]
  dsimp only [y]
  congr 1

end BilateralAnchor.Cost
