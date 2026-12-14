import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

namespace Conjectures.Goldbach.OaildTwinRough_aux

open Finset Filter Topology
open scoped Classical
noncomputable section

/- Adapted from Conjectures.Goldbach.RoughFifthMass at 6c5c42b68,
   under Apache-2.0, with the relevant estimates separated from the
   character library to avoid duplicate declarations. -/
/- Below the half exponent we use the direct progression estimate as
   in KcShiftCor82ManyShiftsIntervals/P032. The finite bounds are from
   the project port by DFQDZZ of OpenAI openai/math PrimeGaps,
   f5702854040e97fa7675c21ba37a9608f5f92dd3, Apache-2.0. -/

open Finset Filter Asymptotics
open scoped BigOperators

noncomputable def residueSlice (f : ℕ → ℝ) (L U q c : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc L U).filter (fun n => n % q = c), f n

noncomputable def residuePrefix (f : ℕ → ℝ) (Y q c : ℕ) : ℝ :=
  residueSlice f 0 Y q c

noncomputable def endpointError (x : ℝ) (q : ℕ) : NNReal :=
  (Finset.range q).sup fun c => if Nat.Coprime c q then
    NNReal.mk (|residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c - x/q.totient|)
      (abs_nonneg _) else 0

theorem eventually_log_rpow_le_rpow (a : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, (Real.log x)^a ≤ x^s := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop (1:ℝ)] with x h hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0≤x) _), one_mul] using h

private lemma residuePrefix_eq_range (Y q c : ℕ) (hc : c < q) :
    residuePrefix ArithmeticFunction.vonMangoldt Y q c =
      ∑ n ∈ (Finset.range (Y + 1)).filter (fun n => n % q = c % q),
        ArithmeticFunction.vonMangoldt n := by
  classical
  unfold residuePrefix residueSlice
  rw [Nat.mod_eq_of_lt hc]
  apply Finset.sum_subset
  · intro n hn
    obtain ⟨hnI, hnq⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn0, hnY⟩ := Finset.mem_Ioc.mp hnI
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnq⟩
  · intro n hn hnot
    obtain ⟨hnI, hnq⟩ := Finset.mem_filter.mp hn
    have hnY := Finset.mem_range.mp hnI
    by_cases hn0 : n = 0
    · subst n
      exact ArithmeticFunction.map_zero
    · exact False.elim (hnot (Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hnq⟩))

private lemma endpointError_le_of_grh_bound
    (C : ℝ) (hC : 0 < C)
    (hProgression : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(∑ n ∈ (Finset.range (X + 1)).filter (fun n => n % q = a % q),
        ArithmeticFunction.vonMangoldt n) - (X : ℝ) / (q.totient : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (x : ℝ) (hx : 3 ≤ x) (q : ℕ) (hq : 1 ≤ q) (hqx : (q : ℝ) ≤ x) :
    (endpointError x q : ℝ) ≤ (9 * C + 1) * Real.sqrt x * (Real.log x) ^ 2 := by
  classical
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    linarith [Real.exp_one_lt_d9]
  have hX2 : 2 ≤ Nat.floor x := Nat.le_floor (by norm_num; linarith)
  have hXle : ((Nat.floor x : ℕ) : ℝ) ≤ x := Nat.floor_le hx0.le
  have hXpos : (0 : ℝ) < (Nat.floor x : ℕ) := by exact_mod_cast (by omega : 0 < Nat.floor x)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : 0 < q := by omega
  have hargpos : 0 < 2 * (q : ℝ) * (Nat.floor x : ℕ) := by positivity
  have harg1 : 1 ≤ 2 * (q : ℝ) * (Nat.floor x : ℕ) := by
    have hX2r : (2 : ℝ) ≤ (Nat.floor x : ℕ) := by exact_mod_cast hX2
    nlinarith
  have harg : 2 * (q : ℝ) * (Nat.floor x : ℕ) ≤ x ^ 3 := by
    calc _ ≤ 2 * x * x := by gcongr
      _ ≤ x ^ 3 := by nlinarith [mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ x - 2)]
  have hlogarg0 : 0 ≤ Real.log (2 * (q : ℝ) * (Nat.floor x : ℕ)) := Real.log_nonneg harg1
  have hlogarg : Real.log (2 * (q : ℝ) * (Nat.floor x : ℕ)) ≤ 3 * Real.log x := by
    have h := Real.log_le_log hargpos harg
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hsqrt : Real.sqrt ((Nat.floor x : ℕ) : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hXle
  have hsqrt1 : 1 ≤ Real.sqrt x := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hx1
  have hLsq1 : 1 ≤ (Real.log x) ^ 2 := by nlinarith
  have hscale1 : 1 ≤ Real.sqrt x * (Real.log x) ^ 2 := by
    calc 1 ≤ 1 * (Real.log x) ^ 2 := by linarith
      _ ≤ Real.sqrt x * (Real.log x) ^ 2 := mul_le_mul_of_nonneg_right hsqrt1 (sq_nonneg _)
  have hright0 : 0 ≤ (9 * C + 1) * Real.sqrt x * (Real.log x) ^ 2 := by positivity
  change (endpointError x q : ℝ) ≤
    (⟨(9 * C + 1) * Real.sqrt x * (Real.log x) ^ 2, hright0⟩ : NNReal)
  apply NNReal.coe_le_coe.mpr
  unfold endpointError
  apply Finset.sup_le
  intro c hc
  split_ifs with hcop
  · apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_mk]
    have hcq : c < q := Finset.mem_range.mp hc
    have hp := hProgression q c (Nat.floor x) hq0 hcop hX2
    rw [← residuePrefix_eq_range (Nat.floor x) q c hcq] at hp
    have hphi1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
    have hphipos : (0 : ℝ) < (q.totient : ℝ) := by linarith
    have hgap : |((Nat.floor x : ℕ) : ℝ) / (q.totient : ℝ) - x / (q.totient : ℝ)| ≤ 1 := by
      rw [← sub_div, abs_div, abs_of_nonpos (sub_nonpos.mpr hXle),
        abs_of_pos hphipos, neg_sub, div_le_iff₀ hphipos]
      have hround := Nat.lt_floor_add_one x
      linarith
    have hanalytic : C * Real.sqrt ((Nat.floor x : ℕ) : ℝ) *
        (Real.log (2 * (q : ℝ) * (Nat.floor x : ℕ))) ^ 2 ≤
        9 * C * Real.sqrt x * (Real.log x) ^ 2 := by
      calc _ ≤ C * Real.sqrt x * (3 * Real.log x) ^ 2 := by gcongr
        _ = _ := by ring
    calc |residuePrefix ArithmeticFunction.vonMangoldt (Nat.floor x) q c - x / (q.totient : ℝ)|
        ≤ |residuePrefix ArithmeticFunction.vonMangoldt (Nat.floor x) q c -
            ((Nat.floor x : ℕ) : ℝ) / (q.totient : ℝ)| +
          |((Nat.floor x : ℕ) : ℝ) / (q.totient : ℝ) - x / (q.totient : ℝ)| := abs_sub_le _ _ _
      _ ≤ 9 * C * Real.sqrt x * (Real.log x) ^ 2 + 1 := add_le_add (hp.trans hanalytic) hgap
      _ ≤ (9 * C + 1) * Real.sqrt x * (Real.log x) ^ 2 := by nlinarith
  · exact bot_le

theorem roughFifthBVSubHalf (σ A : ℝ) (hσ : σ < 1 / 2) (hA : 0 < A) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ x : ℝ in atTop,
      (∑ q ∈ Finset.Icc 1 ⌊x ^ σ⌋₊, (endpointError x q : ℝ)) ≤
        M * x * (Real.log x) ^ (-A) := by
  obtain ⟨C, hC, hProgression⟩ :=
    Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  let M := 9 * C + 1
  have hM : 0 < M := by dsimp [M]; linarith
  refine ⟨M, hM, ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℝ),
    eventually_log_rpow_le_rpow (A + 2) (sub_pos.mpr hσ)] with x hx hlogcost
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hcut : ((Finset.Icc 1 ⌊x ^ σ⌋₊).card : ℝ) ≤ x ^ σ := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Nat.floor_le (Real.rpow_nonneg hx0.le σ)
  have hpoint : ∀ q ∈ Finset.Icc 1 ⌊x ^ σ⌋₊,
      (endpointError x q : ℝ) ≤ M * Real.sqrt x * (Real.log x) ^ 2 := by
    intro q hq
    obtain ⟨hq1, hqcut⟩ := Finset.mem_Icc.mp hq
    have hqfloor : (q : ℝ) ≤ ((Nat.floor (x ^ σ) : ℕ) : ℝ) := by exact_mod_cast hqcut
    have hqpow : (q : ℝ) ≤ x ^ σ := hqfloor.trans (Nat.floor_le (Real.rpow_nonneg hx0.le σ))
    have hqx : (q : ℝ) ≤ x := hqpow.trans (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : σ ≤ 1))
    exact endpointError_le_of_grh_bound C hC hProgression x hx q hq1 hqx
  have hlogbound : (Real.log x) ^ 2 ≤ x ^ (1 / 2 - σ) * (Real.log x) ^ (-A) := by
    have h := mul_le_mul_of_nonneg_right hlogcost (Real.rpow_nonneg hL0.le (-A))
    rw [← Real.rpow_add hL0, show A + 2 + -A = 2 by ring, Real.rpow_two] at h
    exact h
  have hpowers : x ^ σ * Real.sqrt x * x ^ (1 / 2 - σ) = x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0, ← Real.rpow_add hx0,
      show σ + (1 / 2 : ℝ) + (1 / 2 - σ) = 1 by ring, Real.rpow_one]
  calc (∑ q ∈ Finset.Icc 1 ⌊x ^ σ⌋₊, (endpointError x q : ℝ))
      ≤ ∑ _q ∈ Finset.Icc 1 ⌊x ^ σ⌋₊, M * Real.sqrt x * (Real.log x) ^ 2 := Finset.sum_le_sum hpoint
    _ = ((Finset.Icc 1 ⌊x ^ σ⌋₊).card : ℝ) * (M * Real.sqrt x * (Real.log x) ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ x ^ σ * (M * Real.sqrt x * (Real.log x) ^ 2) := mul_le_mul_of_nonneg_right hcut (by positivity)
    _ ≤ x ^ σ * (M * Real.sqrt x * (x ^ (1 / 2 - σ) * (Real.log x) ^ (-A))) := by
      gcongr
    _ = M * (x ^ σ * Real.sqrt x * x ^ (1 / 2 - σ)) * (Real.log x) ^ (-A) := by ring
    _ = M * x * (Real.log x) ^ (-A) := by rw [hpowers]

theorem vonMangoldt_noncoprime_sum_le (X : ℕ) {q : ℕ} (hq : 0<q) :
    (∑ n∈(Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n)≤(Nat.log 2 X:ℝ)*Real.log q := by
  classical
  let S := (Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n≠0)
  have he : (∑ n∈(Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n)=∑ n∈S,ArithmeticFunction.vonMangoldt n := by
    simp only [S,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hcop : Nat.Coprime n q <;> by_cases hn : ArithmeticFunction.vonMangoldt n=0 <;> simp [hcop,hn]
  rw [he]
  have hsub : S⊆(q^(Nat.log 2 X)).divisors := by
    intro n hn
    obtain ⟨hnI,hnq,hnv⟩ := Finset.mem_filter.mp hn
    obtain ⟨p,k,hp,_hk,hpkn⟩ := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnv
    have hp' : p.Prime := Nat.prime_iff.mpr hp
    have hdp : p∣q := by
      by_contra hd
      have hc := (hp'.coprime_iff_not_dvd).mpr hd
      exact hnq (hpkn ▸ hc.pow_left k)
    have hkX : k≤Nat.log 2 X := by
      apply Nat.le_log_of_pow_le (by norm_num : 1<2)
      calc
        2^k≤p^k := Nat.pow_le_pow_left hp'.two_le k
        _ = n := hpkn
        _ ≤ X := (Finset.mem_Ioc.mp hnI).2
    apply Nat.mem_divisors.mpr
    refine ⟨?_,pow_ne_zero _ (ne_of_gt hq)⟩
    rw [←hpkn]
    exact (pow_dvd_pow_of_dvd hdp k).trans (pow_dvd_pow q hkX)
  calc
    _ ≤ ∑ n∈(q^(Nat.log 2 X)).divisors,ArithmeticFunction.vonMangoldt n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log ((q^(Nat.log 2 X):ℕ):ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ = _ := by rw [Nat.cast_pow,Real.log_pow]

def divisorMultiplicity (k n : ℕ) : ℕ := (ArithmeticFunction.zeta ^ k) n

theorem divisorMultiplicity_succ (k n : ℕ) :
    divisorMultiplicity (k+1) n = ∑ d ∈ n.divisors, divisorMultiplicity k d := by
  simp only [divisorMultiplicity, pow_succ, ArithmeticFunction.mul_zeta_apply]

theorem reciprocal_divisor_sum_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, (∑ d ∈ q.divisors, f d) / (q : ℝ)) ≤
      (∑ d ∈ Finset.Icc 1 Q, f d / (d : ℝ)) * (harmonic Q : ℝ) := by
  classical
  let s := (Finset.Icc 1 Q).sigma fun q => q.divisors
  let t := (Finset.Icc 1 Q) ×ˢ (Finset.Icc 1 Q)
  let e : (a : ℕ) × ℕ → ℕ × ℕ := fun x => (x.2, x.1/x.2)
  have he_mem : ∀ x ∈ s, e x ∈ t := by
    rintro ⟨q,d⟩ hx
    obtain ⟨hq, hd⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hq1,hqQ⟩ := Finset.mem_Icc.mp hq
    obtain ⟨hdq,hq0⟩ := Nat.mem_divisors.mp hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdq hq1
    have hdle : d ≤ q := Nat.le_of_dvd hq1 hdq
    have hdivpos : 0 < q/d := Nat.div_pos hdle hd0
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd0, hdle.trans hqQ⟩,
      Finset.mem_Icc.mpr ⟨hdivpos, (Nat.div_le_self q d).trans hqQ⟩⟩
  have he_inj : Set.InjOn e s := by
    rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
    obtain ⟨hq,hd⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hq',hd'⟩ := Finset.mem_sigma.mp hy
    have hed : d = d' := congrArg Prod.fst he
    have heq : q/d = q'/d' := congrArg Prod.snd he
    have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hdq' : d' ∣ q' := (Nat.mem_divisors.mp hd').1
    have hqq : q = q' := by
      rw [← Nat.div_mul_cancel hdq, ← Nat.div_mul_cancel hdq', heq, hed]
    subst d'
    subst q'
    rfl
  have hsum : (∑ q ∈ Finset.Icc 1 Q, (∑ d ∈ q.divisors, f d) / (q : ℝ)) =
      ∑ x ∈ s, f (e x).1 / (e x).1 / (e x).2 := by
    dsimp only [s]
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d hd
    have hdq := (Nat.mem_divisors.mp hd).1
    dsimp only [e]
    rw [div_div, ← Nat.cast_mul, Nat.mul_div_cancel' hdq]
  rw [hsum]
  calc
    _ = ∑ x ∈ s.image e, f x.1 / (x.1 : ℝ) / (x.2 : ℝ) := by
      rw [Finset.sum_image he_inj]
    _ ≤ ∑ x ∈ t, f x.1 / (x.1 : ℝ) / (x.2 : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr he_mem)
        (fun x _ _ => div_nonneg (div_nonneg (hf _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    _ = _ := by
      simp only [t, Finset.sum_product, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum,
        harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      rw [Finset.sum_comm]

theorem sum_divisorMultiplicity_reciprocal_le (k Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, (divisorMultiplicity k q : ℝ) / (q : ℝ)) ≤
      (harmonic Q : ℝ) ^ k := by
  induction k with
  | zero =>
    by_cases hQ : Q = 0
    · subst Q; simp
    · have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr hQ
      simp [divisorMultiplicity, ArithmeticFunction.one_apply, ite_div, hQ1]
  | succ k ih =>
    have h := reciprocal_divisor_sum_le (fun n => (divisorMultiplicity k n : ℝ))
      (fun n => Nat.cast_nonneg _) Q
    simp only [divisorMultiplicity_succ, Nat.cast_sum] at ⊢
    apply h.trans
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ih (by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      exact Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))

theorem endpointClassError_le (X : ℕ) {q c : ℕ} (hc : c < q) (hcop : Nat.Coprime c q) :
    |residuePrefix ArithmeticFunction.vonMangoldt X q c - (X:ℝ)/q.totient| ≤
      (endpointError X q : ℝ) := by
  have h := Finset.le_sup (f := fun c => if Nat.Coprime c q then
    NNReal.mk (|residuePrefix ArithmeticFunction.vonMangoldt ⌊(X:ℝ)⌋₊ q c -
      (X:ℝ)/q.totient|) (abs_nonneg _) else 0) (Finset.mem_range.mpr hc)
  have hr := NNReal.coe_le_coe.mpr h
  simpa only [ite_eq_left hcop, NNReal.coe_mk, Nat.floor_natCast, endpointError] using hr

theorem harmonic_le_twice_log {Q X : ℕ} (hQX : Q ≤ X) (hL : 1 ≤ Real.log (X:ℝ)) :
    (harmonic Q : ℝ) ≤ 2 * Real.log (X:ℝ) := by
  have hmono : (harmonic Q : ℝ) ≤ (harmonic X : ℝ) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hQX) (by intros; positivity)
  have hh := harmonic_le_one_add_log X
  linarith

theorem nat_le_card_divisors_mul_totient (q : ℕ) : q≤q.divisors.card*q.totient := by
  calc
    q = ∑ d∈q.divisors,d.totient := (Nat.sum_totient q).symm
    _ ≤ ∑ _d∈q.divisors,q.totient := by
      apply Finset.sum_le_sum
      intro d hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2))
        (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
    _ = _ := by simp

theorem divisorMultiplicity_two (q : ℕ) : divisorMultiplicity 2 q=q.divisors.card := by
  rw [show 2=1+1 from rfl,divisorMultiplicity_succ]
  calc
    _ = ∑ _d∈q.divisors,1 := by
      apply Finset.sum_congr rfl
      intro d hd
      simp [divisorMultiplicity,ArithmeticFunction.zeta_apply_ne
        (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)).ne']
    _ = _ := by simp

theorem sum_totient_reciprocal_le (Q : ℕ) :
    (∑ q∈Finset.Icc 1 Q,(1:ℝ)/(q.totient:ℝ))≤(harmonic Q:ℝ)^2 := by
  apply le_trans (Finset.sum_le_sum (g:=fun q => (divisorMultiplicity 2 q:ℝ)/(q:ℝ)) ?_)
    (sum_divisorMultiplicity_reciprocal_le 2 Q)
  intro q hq
  have hq0 : (0:ℝ)<q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
  have hp : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr (Finset.mem_Icc.mp hq).1
  rw [divisorMultiplicity_two,div_le_div_iff₀ hp hq0,one_mul]
  exact_mod_cast nat_le_card_divisors_mul_totient q

theorem log_nat_monotone : Monotone (fun n:ℕ=>Real.log n) := by
  intro n m hnm
  by_cases hn : n=0
  · subst n
    simp only [Nat.cast_zero,Real.log_zero]
    by_cases hm : m=0
    · simp [hm]
    · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)
  · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn) (by exact_mod_cast hnm)

theorem harmonic_real_nonneg (n : ℕ) : 0 ≤ (harmonic n:ℝ) := by
  by_cases hn:n=0
  · simp [hn]
  · exact_mod_cast (harmonic_pos hn).le

noncomputable def dyadicExponent (x : ℝ) : ℕ := Nat.log 2 ⌊x⌋₊+1
theorem dyadicUpper_bounds {x : ℝ} (hx : 1 ≤ x) :
    x < ((2^(dyadicExponent x):ℕ):ℝ) ∧ ((2^(dyadicExponent x):ℕ):ℝ) ≤ 2*x := by
  have hf : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hlo := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊x⌋₊
  have hup := Nat.pow_log_le_self 2 (by omega : ⌊x⌋₊ ≠ 0)
  constructor
  · apply (Nat.lt_floor_add_one x).trans_le
    exact_mod_cast hlo
  · unfold dyadicExponent
    rw [pow_succ]
    push_cast
    have hh : ((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ) ≤ x :=
      (by exact_mod_cast hup : ((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ) ≤ ⌊x⌋₊).trans
        (Nat.floor_le (by linarith))
    push_cast at hh
    nlinarith

theorem log_add_one_le_twice {X : ℕ} (hX : 2 ≤ X) :
    Real.log (X+1:ℕ) ≤ 2*Real.log (X:ℝ) := by
  have hx : (2:ℝ) ≤ X := by exact_mod_cast hX
  calc
    _ ≤ Real.log ((X:ℝ)^2) := Real.log_le_log (by positivity) (by push_cast; nlinarith)
    _ = _ := by rw [Real.log_pow]; ring

theorem vaughanBinaryExponent_bounds {X : ℕ} (hX : 2 ≤ X) (hL : 1 ≤ Real.log (X:ℝ)) :
    X+1 ≤ 2^(dyadicExponent (X+1:ℕ)) ∧
      (dyadicExponent (X+1:ℕ):ℝ) ≤ 6*Real.log (X:ℝ) := by
  constructor
  · exact_mod_cast (dyadicUpper_bounds (show (1:ℝ) ≤ (X+1:ℕ) by exact_mod_cast (by omega : 1 ≤ X+1))).1.le
  · rw [dyadicExponent, Nat.floor_natCast]
    push_cast
    have hn := Real.natLog_le_logb (X+1) 2
    have hl2 : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hd : Real.log (X+1:ℕ)/Real.log 2 ≤ 4*Real.log (X:ℝ) := by
      apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
      have h := log_add_one_le_twice hX
      nlinarith
    norm_num only [Real.logb, Nat.cast_ofNat] at hn
    linarith

theorem eventually_bvPrimePower_cost (A ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ D : ℕ, (D : ℝ) ≤ (N : ℝ)^(9/20 : ℝ) →
      (D : ℝ) * (Chebyshev.psi N - Chebyshev.theta N) ≤ ε * N / (Real.log N)^A := by
  have hg := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop (A + 1) (show 0 < (1/20 : ℝ) by norm_num)).bound
      (show 0 < ε / 2 by positivity))
  filter_upwards [hg, eventually_ge_atTop 2] with N hN htwo
  intro D hD
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hgt : 1 < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlog := Real.log_pos hgt
  have hLA := Real.rpow_pos_of_pos hlog A
  change ‖Real.log (N : ℝ) ^ (A+1)‖ ≤ ε/2 * ‖(N : ℝ) ^ (1/20 : ℝ)‖ at hN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hlog _),
    abs_of_pos (Real.rpow_pos_of_pos hpos _)] at hN
  apply (le_div_iff₀ hLA).mpr
  have h20 : (9/20 : ℝ) + 1/2 + 1/20 = 1 := by norm_num
  calc
    _ ≤ ((N : ℝ)^(9/20 : ℝ)) * (2 * Real.sqrt N * Real.log N) * (Real.log N)^A := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hD (Chebyshev.psi_sub_theta_le hgt.le)
        (sub_nonneg.mpr (Chebyshev.theta_le_psi _)) (Real.rpow_nonneg hpos.le _)) hLA.le
    _ = (2 * ((N : ℝ)^(9/20 : ℝ) * (N : ℝ)^(1/2 : ℝ))) * (Real.log N)^(A+1) := by
      rw [Real.rpow_add hlog, Real.rpow_one, ← Real.sqrt_eq_rpow]
      ring
    _ ≤ (2 * ((N : ℝ)^(9/20 : ℝ) * (N : ℝ)^(1/2 : ℝ))) * ((ε/2)*(N : ℝ)^(1/20 : ℝ)) := by
      gcongr
    _ = ε * (((N : ℝ)^(9/20 : ℝ) * (N : ℝ)^(1/2 : ℝ)) * (N : ℝ)^(1/20 : ℝ)) := by ring
    _ = ε * N := by rw [← Real.rpow_add hpos, ← Real.rpow_add hpos, h20, Real.rpow_one]

end
end Conjectures.Goldbach.OaildTwinRough_aux
