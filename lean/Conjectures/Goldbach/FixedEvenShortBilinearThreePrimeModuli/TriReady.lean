import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriFrontAll
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriOneBase

/- TriReady -/
section

/-! The row decomposition uses the entire common divisor of the two
arguments. A nontrivial common divisor must be a single large prime, and
only the case where its square divides the first argument is set aside. -/

open Finset Filter
namespace Tri

variable {x D Q U f t q n p : ℕ}

private theorem extra_shift (hx : 0 < x) (hf : 0 < f) :
    (f / extra x f).Coprime (extra x f * (2*x)) := by
  have ha : 0 < 2*x := by positivity
  have hd : extra x f ∣ f := Nat.gcd_dvd_left _ _
  have he : 0 < extra x f := Nat.gcd_pos_of_pos_left _ hf
  have hj : 0 < f / extra x f := Nat.div_pos (Nat.le_of_dvd hf hd) he
  have hcop : (f / extra x f).Coprime (2*x) := by
    refine Nat.coprime_of_dvd fun r hr hrj hra => ?_
    have heq := hr.factorization_pos_of_dvd hj.ne' hrj
    have hle : f.factorization r ≤ f * (2*x).factorization r :=
      (Nat.factorization_lt r hf.ne').le.trans
        (Nat.le_mul_of_pos_right f (hr.factorization_pos_of_dvd ha.ne' hra))
    rw [Nat.factorization_div hd, extra, Nat.factorization_gcd hf.ne' (pow_ne_zero _ ha.ne'),
      Nat.factorization_pow, Finsupp.tsub_apply, Finsupp.inf_apply, Finsupp.smul_apply,
      smul_eq_mul, inf_eq_left.mpr hle, Nat.sub_self] at heq
    exact lt_irrefl _ heq
  exact (Nat.Coprime.of_dvd_right (show extra x f ∣ (2*x)^f from Nat.gcd_dvd_right _ _)
    (hcop.pow_right f)).mul_right hcop

private theorem f_small (h : Scale x D Q U) (hf : (f:ℝ) ≤ F Q U)
    (ht : t ∈ sset x D) : f < t ∧ (f:ℝ) < (x:ℝ)^(0.0676:ℝ) * (x:ℝ)^(0.0676:ℝ) := by
  have hx : 1 < (x:ℝ) := by exact_mod_cast (show 1 < x from h.hx)
  constructor
  · have hDt := (mem_Ico.mp (mem_filter.mp ht).1).1
    have hlt : (f:ℝ) < (D:ℝ) :=
      (hf.trans h.f_upper).trans_lt
        ((Real.rpow_lt_rpow_of_exponent_lt hx (by norm_num : (0.086:ℝ) < 0.14868)).trans_le h.dlo)
    exact (show f < D by exact_mod_cast hlt).trans_le hDt
  · rw [← Real.rpow_add h.x_pos]
    exact (hf.trans h.f_upper).trans_lt (Real.rpow_lt_rpow_of_exponent_lt hx (by norm_num))

private theorem small_factor (hr : rough x n) (hf : 0 < f)
    (hsmall : (f:ℝ) < (x:ℝ)^(0.0676:ℝ) * (x:ℝ)^(0.0676:ℝ))
    (hp : 0 < p) (hne : p ≠ 1) (hpn : p ∣ n) (hpf : p ∣ f) :
    p.Prime ∧ (x:ℝ)^(0.0676:ℝ) ≤ p ∧ (f/p).Coprime (n/p) := by
  have hpp : p.Prime := by
    by_contra hnp
    have hrp := hr _ (Nat.minFac_prime hne) ((Nat.minFac_dvd p).trans hpn)
    have hle : (p.minFac:ℝ) * p.minFac ≤ f := by
      exact_mod_cast (show p.minFac*p.minFac ≤ f from by
        rw [← sq]
        exact (Nat.minFac_sq_le_self hp hnp).trans (Nat.le_of_dvd hf hpf))
    exact (not_le_of_gt hsmall) ((mul_self_le_mul_self (by positivity) hrp).trans hle)
  have hbig := hr p hpp hpn
  refine ⟨hpp, hbig, Nat.coprime_of_dvd fun r hpr hrj hrv => ?_⟩
  have hbr := hr r hpr (hrv.trans (Nat.div_dvd_of_dvd hpn))
  have hle : (p:ℝ)*r ≤ f := by
    exact_mod_cast (show p*r ≤ f from by
      have hj := Nat.div_pos (Nat.le_of_dvd hf hpf) hp
      exact (Nat.mul_le_mul_left p (Nat.le_of_dvd hj hrj)).trans_eq (Nat.mul_div_cancel' hpf))
  exact (not_le_of_gt hsmall) ((mul_le_mul hbig hbr (by positivity) (by positivity)).trans hle)

private theorem row_cluster (h : Scale x D Q U) (hf : 0 < f) (hF : (f:ℝ) ≤ F Q U)
    (ht : t ∈ sset x D) (hp : 0 < p) (hpf : p ∣ f)
    (hcase : p = 1 ∨ p.Prime ∧ (x:ℝ)^(0.0676:ℝ) ≤ p) :
    Cluster x D Q U (badPart x f p) p t (shiftPart x f p) ∧
      f = p*(badPart x f p * shiftPart x f p) := by
  have ha : 0 < f/p := Nat.div_pos (Nat.le_of_dvd hf hpf) hp
  have hb : badPart x f p ∣ f/p := by
    by_cases he : p = 1
    · subst p
      rw [badPart, ite_eq_left rfl, Nat.div_one, extra]
      exact Nat.gcd_dvd_left _ _
    · rw [badPart, ite_eq_right he]
      exact one_dvd _
  have hpos := Nat.pos_of_dvd_of_pos hb ha
  have hj : 0 < shiftPart x f p := Nat.div_pos (Nat.le_of_dvd ha hb) hpos
  have hdf : f = p*(badPart x f p * shiftPart x f p) := by
    rw [shiftPart, Nat.mul_div_cancel' hb, Nat.mul_div_cancel' hpf]
  refine ⟨⟨h,hpos,hp,hj,ht,?_,?_,?_⟩, hdf⟩
  · refine le_trans (le_of_eq ?_) hF
    rw [mul_comm _ (p:ℝ), mul_assoc]
    exact_mod_cast hdf.symm
  · intro r hr hrd
    by_cases he : p = 1
    · rw [badPart, ite_eq_left he, extra] at hrd
      exact hr.dvd_of_dvd_pow (hrd.trans (Nat.gcd_dvd_right _ _))
    · rw [badPart, ite_eq_right he] at hrd
      exact False.elim (hr.not_dvd_one hrd)
  · by_cases he : p = 1
    · subst p
      refine Or.inl ⟨rfl, ?_⟩
      rw [shiftPart, badPart, ite_eq_left rfl, Nat.div_one]
      exact extra_shift (lt_of_lt_of_le (by decide : 0 < 2) h.hx) hf
    · exact Or.inr ⟨ite_eq_right he, hcase.resolve_left he⟩

theorem ready_of_mem (h : Scale x D Q U) (hf : 0 < f) (hF : (f:ℝ) ≤ F Q U)
    (ht : t ∈ sset x D) (hmem : (q,n) ∈ rowSet x Q U f t) :
    ∃ p ∈ f.divisors, Ready x D Q U f t q n p ∨
      ((x:ℝ)^(0.0676:ℝ) ≤ p ∧ p^2 ∣ n) := by
  classical
  have htpr := (mem_filter.mp ht).2.1
  obtain ⟨hft, hsmall⟩ := f_small h hF ht
  let y := n - q*f
  obtain ⟨hqn, hy, hr, _, hnq, hyt⟩ := mem_filter.mp hmem
  have hy' : U ≤ y := hy
  have hn := mem_Ico.mp (mem_product.mp hqn).2
  have hq := (mem_filter.mp (mem_product.mp hqn).1).1
  have hnp : 0 < n := h.hu.trans_le hn.1
  have hnc : q*f ≤ n := by
    have : 0 < n - q*f := h.hu.trans_le hy'
    omega
  let p := n.gcd y
  have hp : 0 < p := Nat.gcd_pos_of_pos_left _ hnp
  have hpn : p ∣ n := Nat.gcd_dvd_left _ _
  have hpy : p ∣ y := Nat.gcd_dvd_right _ _
  have hpf : p ∣ f := by
    have hdiv := Nat.dvd_sub hpn hpy
    rw [show n-y = q*f from Nat.sub_sub_self hnc] at hdiv
    exact (Nat.Coprime.of_dvd_left hpn hnq).dvd_of_dvd_mul_left hdiv
  refine ⟨p, Nat.mem_divisors.mpr ⟨hpf,hf.ne'⟩, ?_⟩
  have hpcase : p = 1 ∨ p.Prime ∧ (x:ℝ)^(0.0676:ℝ) ≤ p ∧ (f/p).Coprime (n/p) :=
    or_iff_not_imp_left.mpr (fun he => small_factor hr hf hsmall hp he hpn hpf)
  have hcase : p = 1 ∨ p.Prime ∧ (x:ℝ)^(0.0676:ℝ) ≤ p :=
    hpcase.imp_right (fun hp' => ⟨hp'.1, hp'.2.1⟩)
  obtain ⟨hcl,hdf⟩ := row_cluster h hf hF ht hp hpf hcase
  have hdn := Nat.mul_div_cancel' hpn
  have hdy := Nat.mul_div_cancel' hpy
  have hyt' : y.Coprime t := (Nat.coprime_mul_iff_right.mp hyt).2
  have hcw : (y/p).Coprime (n/p*t) :=
    (Nat.coprime_div_gcd_div_gcd hp).symm.mul_right (hyt'.coprime_div_left hpy)
  by_cases hex : p ≠ 1 ∧ p^2 ∣ n
  · exact Or.inr ⟨(hcase.resolve_left hex.1).2, hex.2⟩
  have hcv : p.Coprime (n/p*t) := by
    refine Nat.Coprime.mul_right ?_ (Nat.Coprime.of_dvd_left hpy hyt')
    rcases hcase with he | ⟨hpp,_⟩
    · rw [he]
      exact Nat.coprime_one_left _
    refine hpp.coprime_iff_not_dvd.mpr fun hpd => hex ⟨hpp.ne_one,?_⟩
    rw [sq]
    exact (Nat.mul_dvd_mul_left p hpd).trans (dvd_of_eq hdn)
  refine Or.inl ⟨hcl,hmem,?_,hdn.symm,hdy.symm,hdf,hcv,hcw⟩
  have hvpos := Nat.div_pos (Nat.le_of_dvd hnp hpn) hp
  have hvle := (Nat.div_le_self n p).trans hn.2.le
  have hsize : U ≤ p*(n/p) ∧ p*(n/p) < 2*U := by rw [hdn]; exact hn
  refine mem_product.mpr ⟨hq,mem_filter.mpr ⟨?_,hsize⟩⟩
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hvpos,by omega⟩,?_⟩
  rcases hpcase with he | ⟨hpp,_,hfv⟩
  · exact Or.inl he
  · refine Or.inr ⟨hsize.1,hsize.2,hcv,?_⟩
    have htj : t.Coprime f :=
      htpr.coprime_iff_not_dvd.mpr fun htf => (not_le_of_gt hft) (Nat.le_of_dvd hf htf)
    rw [shiftPart, badPart, ite_eq_right hpp.ne_one, Nat.div_one]
    exact hfv.mul_right (htj.symm.coprime_div_left hpf)

theorem ready_cases : ∀ᶠ x : ℕ in atTop, ∀ {D Q U f t q n : ℕ},
    Scale x D Q U → 0 < f → (f:ℝ) ≤ F Q U → t ∈ sset x D →
    (q,n) ∈ rowSet x Q U f t →
    ∃ p ∈ f.divisors, Ready x D Q U f t q n p ∨
      ((x:ℝ)^(0.0676:ℝ) ≤ p ∧ p^2 ∣ n) :=
  Eventually.of_forall fun _ _ _ _ _ _ _ _ => ready_of_mem

end Tri

end
