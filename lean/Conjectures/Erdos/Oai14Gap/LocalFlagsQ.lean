import Conjectures.Erdos.Oai14Gap.PointQ

/-
SPDX-License-Identifier: Apache-2.0
Local p-adic proximity, active/inactive jet guards (including denominator
primes p | D, 2-adic odd and singly even cases, and 3-adic cases), and
relative flag placement for PointQ i N D z.
-/

namespace Oai14Gap
open Real NumberField BealWork.Triples BealWork.Cover Oai14Neighbors
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
noncomputable section

section PAdicSection
variable {p : ℕ} [hp : Fact p.Prime] {s i z : PadicAlgCl p} {J : Jet p} {N D : ℕ}

lemma PointQ.d_exact_unit (h : PointQ i N D z) (hnd : ¬ p ∣ D) :
    VExact p (D : PadicAlgCl p) 0 := by
  have hd0 : D.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnd
  simpa [hd0] using val_nat (p := p) h.d_pos.ne'

lemma PointQ.exact_unit_of_not_dvd (h : PointQ i N D z) (hnd : ¬ p ∣ D) :
    VExact p z 0 := by
  have hmax := h.padic_norm_max
  have hgdvd : Nat.gcd 2 D ∣ D := Nat.gcd_dvd_right 2 D
  have hndQ : ¬ p ∣ D / Nat.gcd 2 D := fun hd => hnd (hd.trans (Nat.div_dvd_of_dvd hgdvd))
  have hQ0 : (D / Nat.gcd 2 D).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hndQ
  rw [hQ0, Nat.cast_zero, zero_div, Real.rpow_zero] at hmax
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr h.ne
  have hle1 : ‖z‖ ≤ 1 := (le_max_left _ _).trans_eq hmax
  have hge1 : 1 ≤ ‖z‖ := by
    have hinv : ‖z‖⁻¹ ≤ 1 := (le_max_right _ _).trans_eq hmax
    exact (inv_le_one_iff₀.mp hinv).resolve_left (not_le.mpr hzpos)
  simpa [VExact] using le_antisymm hle1 hge1

lemma Guard.power_root_gen {x : PadicAlgCl p} {a d w : ℝ} {r : ℕ} (_hr_pos : 0 < r)
    (hv : VExact p x a) (he : Guard J (x ^ r) ((r : ℝ) * a) d) (hd : d ≤ (r : ℝ) * a)
    (hr : VExact p (r : PadicAlgCl p) w) :
    Guard J x a (d - w - ((r - 1 : ℕ) : ℝ) * a) := by
  refine ⟨hv.bound, ?_⟩
  have ht := (J.proxy hv.bound).pow r
  have hc := hr.coe.mul (hv.coe.pow (r - 1))
  rw [PadicComplex.coe_eq, map_natCast] at hc
  apply hc.cancel_left
  rw [show w + ((r - 1 : ℕ) : ℝ) * a + (d - w - ((r - 1 : ℕ) : ℝ) * a) = d by ring]
  exact (ht.der_iff hd).mp he.der

lemma active_proximity_Q (a : Axis s i) (h : PointQ i N D z) (hm : 2 ≤ N.factorization p) :
    ∃ j : ℕ, j < 12 ∧ VBound p (z - phase s i ^ j) (proximity p (N.factorization p)) := by
  have hN0 : N ≠ 0 := by have := h.d_pos; have := h.lt; omega
  have hpN : p ∣ N := (hp.out.dvd_iff_one_le_factorization hN0).mpr (by omega)
  have hndD : ¬ p ∣ D := fun hD => hp.out.not_dvd_one (h.coprime.gcd_eq_one ▸ Nat.dvd_gcd hpN hD)
  have hDunit := h.d_exact_unit hndD
  have hzunit := h.exact_unit_of_not_dvd hndD
  obtain ⟨j, hj, hdist⟩ := root_distance a.phase_primitive z
  refine ⟨j, hj, ?_⟩
  have heq : z ^ 12 - 1 = 2 * i * ((N : PadicAlgCl p) / (D : PadicAlgCl p)) * z ^ 6 := by
    have hd := h.d_ne
    apply mul_left_cancel₀ hd
    field_simp
    linear_combination h.eqn
  have hrhs : VExact p (z ^ 12 - 1) (twoVal p + (N.factorization p : ℝ)) := by
    rw [heq]
    have h1 := ((two_exact (p := p)).mul (imag_exact h.imag_sq)).mul ((val_nat hN0).div hDunit)
    have h2 := h1.mul (hzunit.pow 6)
    simpa [add_zero, sub_zero] using h2
  have h12 : VExact p (12 : PadicAlgCl p) (2 * twoVal p + threeVal p) := twelve_exact
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp_gt : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  rw [VBound]
  have h12pos : 0 < ‖(12 : PadicAlgCl p)‖ := norm_pos_iff.mpr h12.ne
  have hle : ‖z - phase s i ^ j‖ ≤ ‖z ^ 12 - 1‖ / ‖(12 : PadicAlgCl p)‖ :=
    (le_div_iff₀ h12pos).mpr hdist
  have hrhs_n : ‖z ^ 12 - 1‖ = (p : ℝ) ^ (-(twoVal p + (N.factorization p : ℝ))) := hrhs
  have h12_n : ‖(12 : PadicAlgCl p)‖ = (p : ℝ) ^ (-(2 * twoVal p + threeVal p)) := h12
  rw [hrhs_n, h12_n, ← Real.rpow_sub hp_pos] at hle
  refine hle.trans (le_of_eq ?_)
  congr 1
  rw [proximity_eq p hm]
  ring

lemma active_guard_Q (a : Axis s i) (hJ : Guard J s 0 0) (h : PointQ i N D z)
    (hm : 2 ≤ N.factorization p) {t : PadicAlgCl p} (ht : t ^ 12 = 1) (hg : Guard J t 0 0)
    (hn : VBound p (z - t) (proximity p (N.factorization p))) :
    Guard J (z - t) (proximity p (N.factorization p))
      (proximity p (N.factorization p) - loss p) := by
  have hN0 : N ≠ 0 := by have := h.d_pos; have := h.lt; omega
  have hpN : p ∣ N := (hp.out.dvd_iff_one_le_factorization hN0).mpr (by omega)
  have hndD : ¬ p ∣ D := fun hD => hp.out.not_dvd_one (h.coprime.gcd_eq_one ▸ Nat.dvd_gcd hpN hD)
  have hDunit := h.d_exact_unit hndD
  let x := z / t
  have h₁ := root_unit ht
  have ht0 := h₁.ne
  have hp' := base_prime_guard a.real_sq hJ
  have hN := hp'.nat_factor (loss_nonneg p) N
  have hL := loss_nonneg p
  have hND : Guard J ((N : PadicAlgCl p) / (D : PadicAlgCl p))
      (N.factorization p) ((N.factorization p : ℝ) - loss p) :=
    hN.div_unit (Guard.nat D) hDunit (by linarith) le_rfl (by linarith)
  have hc := (hND.mul_left (imag_guard a hJ) (by linarith)).mul_right (hg.pow_unit 6) (by linarith)
  have hx : x * t = z := div_mul_cancel₀ _ ht0
  have he : x ^ 12 - 1 = 2 * (i * ((N : PadicAlgCl p) / (D : PadicAlgCl p)) * t ^ 6) * x ^ 6 := by
    have hh := h.eqn
    rw [← hx, mul_pow, mul_pow, ht, mul_one] at hh
    have hd := h.d_ne
    apply mul_left_cancel₀ hd
    field_simp
    linear_combination hh
  have hv := hn.div h₁
  rw [sub_div, div_self ht0, sub_zero] at hv
  have hk := normalized_derivative a.real_sq hJ hm hc he hv
  exact (hk.mul_right hg (by linarith)).congr (by rw [sub_mul, one_mul, hx])

theorem active_root_guard_Q (a : Axis s i) (hJ : Guard J s 0 0) (h : PointQ i N D z)
    (hm : 2 ≤ N.factorization p) (j r : ℕ)
    (hn : VBound p (z - phase s i ^ j) (proximity p (N.factorization p))) :
    Guard J (z - phase s i ^ j) (proximity p (N.factorization p))
      (BealWork.Triples.slope p (N.factorization p) r) := by
  rw [slope_eq hm]
  exact active_guard_Q a hJ h hm
    (by rw [← pow_mul, mul_comm j, pow_mul, a.phase_twelve, one_pow])
    ((phase_guard a hJ).pow_unit _) hn

-- Inactive guards away from D (p nmid D)
def etaQ (i z : PadicAlgCl p) (N D : ℕ) : PadicAlgCl p :=
  z ^ 6 - i * ((N : PadicAlgCl p) / (D : PadicAlgCl p))

lemma PointQ.etaQ_sq (h : PointQ i N D z) :
    (etaQ i z N D) ^ 2 = 1 - ((N : PadicAlgCl p) / (D : PadicAlgCl p)) ^ 2 := by
  have hd := h.d_ne
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  unfold etaQ
  field_simp
  linear_combination (D : PadicAlgCl p) * h.eqn + (N : PadicAlgCl p) ^ 2 * h.imag_sq

lemma sq_sub_sq_ne {N D : ℕ} (hlt : D < N) : N ^ 2 - D ^ 2 ≠ 0 := by
  have : D ^ 2 < N ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
  omega

lemma sq_sub_sq_cast (p : ℕ) [Fact p.Prime] {N D : ℕ} (hlt : D < N) :
    ((N ^ 2 - D ^ 2 : ℕ) : PadicAlgCl p) = (N : PadicAlgCl p) ^ 2 - (D : PadicAlgCl p) ^ 2 := by
  have hle : D ^ 2 ≤ N ^ 2 := (Nat.pow_lt_pow_left hlt (by decide)).le
  rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]

lemma PointQ.etaQ_val (h : PointQ i N D z) (hnd : ¬ p ∣ D) :
    VExact p (etaQ i z N D) ((rValQ p N D : ℝ) / 2) := by
  have hDunit := h.d_exact_unit hnd
  have he := ((val_nat (p := p) (sq_sub_sq_ne h.lt)).neg).div (hDunit.pow 2)
  have hd := h.d_ne
  have hsq : (-((N ^ 2 - D ^ 2 : ℕ) : PadicAlgCl p)) / (D : PadicAlgCl p) ^ 2 =
      (etaQ i z N D) ^ 2 := by
    rw [sq_sub_sq_cast p h.lt, h.etaQ_sq]
    field_simp
    ring
  rw [hsq] at he
  simpa [rValQ] using he.of_pow (by decide)

lemma etaQ_der (hs : s ^ 2 = 3) (hJ : Guard J s 0 0) (h : PointQ i N D z)
    (hp2 : p ≠ 2) (hnd : ¬ p ∣ D) :
    Guard J (etaQ i z N D) ((rValQ p N D : ℝ) / 2) ((rValQ p N D : ℝ) / 2 - loss p) := by
  have hDunit := h.d_exact_unit hnd
  have he1 := ((base_prime_guard hs hJ).nat_factor (loss_nonneg _) (N ^ 2 - D ^ 2)).neg
    (by linarith [loss_nonneg p])
  have he := he1.div_unit ((Guard.nat D).pow_unit 2) (by simpa using hDunit.pow 2)
    (by linarith [loss_nonneg p]) le_rfl (by linarith [loss_nonneg p])
  have hd := h.d_ne
  have hsq : (-((N ^ 2 - D ^ 2 : ℕ) : PadicAlgCl p)) / (D : PadicAlgCl p) ^ 2 =
      (etaQ i z N D) ^ 2 := by
    rw [sq_sub_sq_cast p h.lt, h.etaQ_sq]
    field_simp
    ring
  rw [hsq] at he
  let r := (rValQ p N D : ℝ)
  have hr : 2 * (r / 2) = (rValQ p N D : ℝ) := by dsimp [r]; ring
  have hg : Guard J (etaQ i z N D ^ 2) (2 * (r / 2)) (r - loss p) := by rw [hr]; exact he
  have hu := Guard.square_root (h.etaQ_val hnd) hg (by rw [hr]; unfold r; linarith [loss_nonneg p])
  convert hu using 1
  unfold twoVal r
  rw [ite_eq_right hp2]
  ring

lemma etaQ_zero (h : PointQ i N D z) (hp2 : p ≠ 2) (hnd : ¬ p ∣ D) (hr : rValQ p N D = 0) :
    Guard J (etaQ i z N D) 0 0 := by
  have hDunit := h.d_exact_unit hnd
  have ht : VExact p (etaQ i z N D) 0 := by simpa [hr] using h.etaQ_val hnd
  have hND : Guard J ((N : PadicAlgCl p) / (D : PadicAlgCl p)) 0 0 :=
    (Guard.nat N).div_unit (Guard.nat D) hDunit le_rfl le_rfl (by norm_num)
  have he : Guard J (etaQ i z N D ^ 2) (2 * 0) 0 := by
    rw [h.etaQ_sq, mul_zero]
    exact Guard.one.sub (hND.pow_unit _)
  simpa [twoVal, hp2] using Guard.square_root ht he (by norm_num)

lemma etaQ_three_integer (hs : s ^ 2 = 3) (hJ : Guard J s 0 0) (h : PointQ i N D z)
    (hp3 : p = 3) (hnd : ¬ p ∣ D) :
    Guard J (etaQ i z N D) 0 0 := by
  have hp2 : p ≠ 2 := by omega
  by_cases hr : rValQ p N D = 0
  · exact etaQ_zero h hp2 hnd hr
  · have hm : (1 : ℝ) ≤ rValQ p N D := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hr)
    have hl : loss p = 1 / 2 := by norm_num [loss, hp3]
    have hg := etaQ_der hs hJ h hp2 hnd
    rw [hl] at hg
    exact hg.mono (by positivity) (by linarith)

lemma inactive_large_Q (a : Axis s i) (hJ : Guard J s 0 0) (h : PointQ i N D z)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hnd : ¬ p ∣ D) :
    Guard J z 0 (-defectStar p (N.factorization p) (rValQ p N D)) := by
  have hDunit := h.d_exact_unit hnd
  have hzunit := h.exact_unit_of_not_dvd hnd
  let d := -defectStar p (N.factorization p) (rValQ p N D)
  have hd : d ≤ 0 := neg_nonpos.mpr (defectStar_nonneg _ _ _)
  have he : Guard J (etaQ i z N D) 0 d := by
    by_cases hr : rValQ p N D = 0
    · exact (etaQ_zero (J := J) h hp2 hnd hr).mono le_rfl hd
    · have hg := etaQ_der a.real_sq hJ h hp2 hnd
      apply hg.mono (by positivity)
      unfold d defectStar loss
      rw [ite_eq_right hp2, ite_eq_right hp3, ite_eq_right hp2, ite_eq_right hp3]
      split
      · next hr1 => rw [hr1]; norm_num
      · next hr1 =>
        have hr2 : (2 : ℝ) ≤ rValQ p N D := by exact_mod_cast (show 2 ≤ rValQ p N D by omega)
        linarith
  have hy : Guard J (z ^ 6) 0 d := by
    have hND : Guard J ((N : PadicAlgCl p) / (D : PadicAlgCl p)) 0 0 :=
      (Guard.nat N).div_unit (Guard.nat D) hDunit le_rfl le_rfl (by norm_num)
    have hn := ((imag_guard a hJ).mul_zero hND).mono le_rfl hd
    exact (he.add hn hd).congr (sub_add_cancel _ _)
  have h6 : VExact p (↑(6 : ℕ) : PadicAlgCl p) 0 := by
    have hf := (two_exact (p := p)).mul three_exact
    norm_num [twoVal, threeVal, hp2, hp3] at hf ⊢
    exact hf
  simpa only [sub_zero] using Guard.power_root hzunit hy hd h6

private lemma nat_shift_guard_Q (hJ : Guard J (p : PadicAlgCl p) 1 (1 - loss p))
    (h : PointQ i N D z) (hnd : ¬ p ∣ D) {t : PadicAlgCl p} {r : ℝ}
    (ht : t = 1 ∨ t = -1) (hr : VExact p ((N : PadicAlgCl p) / (D : PadicAlgCl p) - t) r) :
    Guard J ((N : PadicAlgCl p) / (D : PadicAlgCl p) - t) r (r - loss p) := by
  have hDunit := h.d_exact_unit hnd
  have hd := h.d_ne
  obtain ⟨m, hm, he⟩ : ∃ m : ℕ, m ≠ 0 ∧ (N : PadicAlgCl p) - t * (D : PadicAlgCl p) = m := by
    rcases ht with rfl | rfl
    · exact ⟨N - D, by have := h.lt; omega, by rw [one_mul, Nat.cast_sub h.lt.le]⟩
    · exact ⟨N + D, by have := h.d_pos; omega, by rw [Nat.cast_add]; ring⟩
  have hdiv : (N : PadicAlgCl p) / (D : PadicAlgCl p) - t = (m : PadicAlgCl p) / (D : PadicAlgCl p) := by
    rw [← he]; field_simp
  rw [hdiv] at hr ⊢
  have hv : VExact p ((m : PadicAlgCl p) / (D : PadicAlgCl p)) (m.factorization p : ℝ) := by
    simpa using (val_nat (p := p) hm).div hDunit
  rw [hr.unique hv]
  exact (hJ.nat_factor (loss_nonneg _) m).div_unit (Guard.nat D) hDunit
    (by linarith [loss_nonneg p]) le_rfl (by linarith [loss_nonneg p])

lemma sign_branch_Q (a : Axis s i) (hJ : Guard J s 0 0) (h : PointQ i N D z)
    (hp3 : p = 3) (hnd : ¬ p ∣ D) :
    ∃ w : PadicAlgCl p, VExact p w 0 ∧ Guard J w 0 0 ∧
      Guard J (z ^ 6 - w ^ 3) ((rValQ p N D : ℝ) / 2) ((rValQ p N D : ℝ) / 2 - 1 / 2) := by
  have hp2 : p ≠ 2 := by omega
  have hDunit := h.d_exact_unit hnd
  have hND_bound : VBound p ((N : PadicAlgCl p) / (D : PadicAlgCl p)) 0 := by
    simpa using (VBound.natCast (p := p) N).div hDunit
  have hv : VExact p (((N : PadicAlgCl p) / (D : PadicAlgCl p)) ^ 2 - 1) (rValQ p N D : ℝ) := by
    have hd := h.d_ne
    have h1 := (val_nat (p := p) (sq_sub_sq_ne h.lt)).div (hDunit.pow 2)
    rw [sq_sub_sq_cast p h.lt] at h1
    have h2 : ((N : PadicAlgCl p) ^ 2 - (D : PadicAlgCl p) ^ 2) / (D : PadicAlgCl p) ^ 2 =
        ((N : PadicAlgCl p) / (D : PadicAlgCl p)) ^ 2 - 1 := by field_simp
    rw [h2] at h1
    simpa [rValQ] using h1
  obtain ⟨t, ht, hr, _⟩ := sign_near hp2 hND_bound hv
  have hx := nat_shift_guard_Q (base_prime_guard a.real_sq hJ) h hnd ht hr
  have hy := etaQ_der a.real_sq hJ h hp2 hnd
  have hl : loss p = 1 / 2 := by norm_num [loss, hp3]
  rw [hl] at hx hy
  let r := (rValQ p N D : ℝ)
  have hn : 0 ≤ r := by unfold r; positivity
  have hu : Guard J ((N : PadicAlgCl p) / (D : PadicAlgCl p) - t) (r / 2) (r / 2 - 1 / 2) :=
    hx.mono (show r / 2 ≤ r by linarith) (show r / 2 - 1 / 2 ≤ r - 1 / 2 by linarith)
  have hi := imag_guard a hJ
  refine ⟨-i * t, ?_, hi.neg.mul_zero (sign_int ht), ?_⟩
  · simpa using (imag_exact a.imag_sq).neg.mul (sign_val ht)
  · have he : (-i * t) ^ 3 = i * t := by
      rw [mul_pow, neg_pow, show i ^ 3 = i ^ 2 * i by ring, a.imag_sq, sign_cube ht]
      norm_num
    rw [he]
    exact (hy.add (hu.mul_left hi (by linarith)) (by linarith)).congr (by unfold etaQ; ring)

lemma sign_center_Q (a : Axis s i) (hJ : Guard J s 0 0) (h : PointQ i N D z)
    (hp3 : p = 3) (hnd : ¬ p ∣ D) (hm : N.factorization p = 1) :
    ∃ w : PadicAlgCl p, VExact p w 0 ∧ Guard J w 0 0 ∧ Guard J (z ^ 6 - w ^ 3) 1 (1 / 2) := by
  have hDunit := h.d_exact_unit hnd
  have hu := etaQ_three_integer a.real_sq hJ h hp3 hnd
  have hN0 : N ≠ 0 := by have := h.d_pos; have := h.lt; omega
  have hv0 := (val_nat (p := p) hN0).div hDunit
  rw [hm, Nat.cast_one, sub_zero] at hv0
  have ht : VExact p (etaQ i z N D ^ 2 - 1) 2 := by
    rw [h.etaQ_sq, sub_right_comm, sub_self, zero_sub]
    simpa using (hv0.pow 2).neg
  obtain ⟨t, hs, _, hd⟩ := sign_near (by omega) hu.val ht
  refine ⟨t, sign_val hs, sign_int hs, ?_⟩
  have hN1 := (base_prime_guard a.real_sq hJ).nat_factor (loss_nonneg _) N
  rw [hm, Nat.cast_one, show 1 - loss p = 1 / 2 by norm_num [loss, hp3]] at hN1
  have hND : Guard J ((N : PadicAlgCl p) / (D : PadicAlgCl p)) 1 (1 / 2) :=
    hN1.div_unit (Guard.nat D) hDunit (by norm_num) le_rfl (by norm_num)
  have hf := (hND.mul hND (c := 1 / 2) (by norm_num) (by norm_num) (by norm_num)).neg (by norm_num)
  have hg := hf.div_unit (hu.add (sign_int hs)) hd (by norm_num) le_rfl (by norm_num)
  have he : Guard J (etaQ i z N D - t) 1 (1 / 2) := by
    apply (hg.mono (by norm_num : (1 : ℝ) ≤ 1 + 1) le_rfl).congr
    apply (div_eq_iff hd.ne).mpr
    have ht2 : t ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    linear_combination -h.etaQ_sq + ht2
  rw [sign_cube hs]
  exact (he.add (hND.mul_left (imag_guard a hJ) (by norm_num)) (by norm_num)).congr
    (by unfold etaQ; ring)

lemma inactive_three_Q (a : Axis s i) (hJ : Guard J s 0 0) (h : PointQ i N D z)
    (hp3 : p = 3) (hnd : ¬ p ∣ D) :
    Guard J z 0 (-defectStar p (N.factorization p) (rValQ p N D)) := by
  have hzunit := h.exact_unit_of_not_dvd hnd
  unfold defectStar
  rw [ite_eq_right (by omega : p ≠ 2), ite_eq_left hp3]
  split_ifs with hm
  · obtain ⟨w, hw, hg, hy⟩ := sign_center_Q a hJ h hp3 hnd hm
    have hu : Guard J (z ^ 6 - w ^ 3) 1 (1 - 1 / 2) := by convert hy using 1; norm_num
    convert sixth_guard a.real_sq hJ hp3 hzunit hw hg (by norm_num) hu using 1
    norm_num
  · obtain ⟨w, hw, hg, hy⟩ := sign_branch_Q a hJ h hp3 hnd
    let c := min (3 / 2 : ℝ) ((rValQ p N D : ℝ) / 2)
    have hc : c ≤ 3 / 2 := min_le_left _ _
    have hv : c ≤ (rValQ p N D : ℝ) / 2 := min_le_right _ _
    have hu := sixth_guard a.real_sq hJ hp3 hzunit hw hg hc (hy.mono hv (by linarith))
    rw [show -max 0 (3 / 2 - (rValQ p N D : ℝ) / 2) = c - 3 / 2 by unfold c; grind]
    exact hu

private lemma eight_dvd_sq_sub_sq {N D : ℕ} (hlt : D < N) (hN : ¬ 2 ∣ N) (hD : ¬ 2 ∣ D) :
    2 ^ 3 ∣ N ^ 2 - D ^ 2 := by
  obtain ⟨a, ha⟩ : ∃ a, N = 2 * a + 1 := ⟨N / 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, D = 2 * b + 1 := ⟨D / 2, by omega⟩
  have h1 : N ^ 2 - D ^ 2 = 4 * (a * (a + 1) - b * (b + 1)) := by
    have hle : b ≤ a := by omega
    have h2 : 4 * (b * (b + 1)) ≤ 4 * (a * (a + 1)) := by nlinarith
    have hN2 : N ^ 2 = 4 * (a * (a + 1)) + 1 := by rw [ha]; ring
    have hD2 : D ^ 2 = 4 * (b * (b + 1)) + 1 := by rw [hb]; ring
    omega
  rw [h1]
  have ha2 : 2 ∣ a * (a + 1) := by
    rcases Nat.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
  have hb2 : 2 ∣ b * (b + 1) := by
    rcases Nat.even_or_odd b with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
  obtain ⟨u, hu⟩ := Nat.dvd_sub ha2 hb2
  exact ⟨u, by rw [hu]; ring⟩

lemma inactive_two_odd_Q (a : Axis s i) (hJ : Guard J s 0 0) (h : PointQ i N D z)
    (hp2 : p = 2) (hnd : ¬ p ∣ D) (hm0 : N.factorization p = 0) :
    Guard J z 0 (-1) := by
  have hDunit := h.d_exact_unit hnd
  have hzunit := h.exact_unit_of_not_dvd hnd
  have hN0 : N ≠ 0 := by have := h.d_pos; have := h.lt; omega
  have hoddN : ¬ 2 ∣ N := by
    intro hd
    have hpos := Nat.prime_two.factorization_pos_of_dvd hN0 hd
    rw [← hp2] at hpos; omega
  have hoddD : ¬ 2 ∣ D := by rwa [← hp2]
  have h8 : p ^ 3 ∣ N ^ 2 - D ^ 2 := hp2 ▸ eight_dvd_sq_sub_sq h.lt hoddN hoddD
  have hr3 : 3 ≤ rValQ p N D :=
    (hp.out.pow_dvd_iff_le_factorization (sq_sub_sq_ne h.lt)).mp h8
  have hloss : loss p = 0 := by simp [loss, hp2]
  have he1 := ((base_prime_guard a.real_sq hJ).nat_factor (loss_nonneg _) (N ^ 2 - D ^ 2)).neg
    (by linarith [loss_nonneg p])
  have he := he1.div_unit ((Guard.nat D).pow_unit 2) (by simpa using hDunit.pow 2)
    (by linarith [loss_nonneg p]) le_rfl (by linarith [loss_nonneg p])
  have hd := h.d_ne
  have hsq : (-((N ^ 2 - D ^ 2 : ℕ) : PadicAlgCl p)) / (D : PadicAlgCl p) ^ 2 =
      (etaQ i z N D) ^ 2 := by
    rw [sq_sub_sq_cast p h.lt, h.etaQ_sq]; field_simp; ring
  rw [hsq, hloss, sub_zero] at he
  let r : ℝ := rValQ p N D
  have hr_eq : 2 * (r / 2) = (rValQ p N D : ℝ) := by dsimp [r]; ring
  have hg : Guard J (etaQ i z N D ^ 2) (2 * (r / 2)) r := by rw [hr_eq]; exact he
  have hsq_g := Guard.square_root (h.etaQ_val hnd) hg (by rw [hr_eq])
  have hr3' : (3 : ℝ) ≤ r := by dsimp [r]; exact_mod_cast hr3
  have h2val : twoVal p = 1 := by simp [twoVal, hp2]
  have heta : Guard J (etaQ i z N D) 0 0 := by
    apply hsq_g.mono (by linarith)
    rw [h2val]; linarith
  have hy : Guard J (z ^ 6) 0 0 := by
    have hND : Guard J ((N : PadicAlgCl p) / (D : PadicAlgCl p)) 0 0 :=
      (Guard.nat N).div_unit (Guard.nat D) hDunit le_rfl le_rfl (by norm_num)
    have hn := (imag_guard a hJ).mul_zero hND
    exact (heta.add hn le_rfl).congr (sub_add_cancel _ _)
  have h6 : VExact p ((6 : ℕ) : PadicAlgCl p) 1 := by
    have hf := (two_exact (p := p)).mul three_exact
    have h3val : threeVal p = 0 := by simp [threeVal, hp2]
    rw [h2val, h3val, add_zero] at hf
    rw [show ((6 : ℕ) : PadicAlgCl p) = 2 * 3 by norm_num]
    exact hf
  simpa using Guard.power_root hzunit hy le_rfl h6

private lemma shift_two_near_Q (hp2 : p = 2) {x : PadicAlgCl p}
    (hy : VBound p (x ^ 2 - 1) 1) : VBound p (x - 1) (1 / 2) := by
  by_cases h0 : x - 1 = 0
  · rw [h0]; exact VBound.zero
  · obtain ⟨a, ha⟩ := VExact.exists (p := p) h0
    apply ha.bound_iff.mpr
    by_contra! hh
    have h2 : VExact p (2 : PadicAlgCl p) 1 := by simpa [twoVal, hp2] using two_exact (p := p)
    have h1 := (ha.pow 2).add_of_lt (h2.mul ha).bound (by norm_num; linarith)
    rw [show (x - 1) ^ 2 + 2 * (x - 1) = x ^ 2 - 1 by ring] at h1
    have h2' := h1.bound_iff.mp hy
    norm_num at h2'
    linarith

lemma inactive_two_single_Q (a : Axis s i) (hJ : Guard J s 0 0) (h : PointQ i N D z)
    (hp2 : p = 2) (hnd : ¬ p ∣ D) (hm1 : N.factorization p = 1) :
    Guard J z 0 0 := by
  have hDunit := h.d_exact_unit hnd
  have hzunit := h.exact_unit_of_not_dvd hnd
  have h2val : twoVal p = 1 := by simp [twoVal, hp2]
  have h3val : threeVal p = 0 := by simp [threeVal, hp2]
  have hN0 : N ≠ 0 := by have := h.d_pos; have := h.lt; omega
  have hd2 : 2 ∣ N := by
    have : 2 ^ 1 ∣ N := (Nat.prime_two.pow_dvd_iff_le_factorization hN0).mpr (by rw [← hp2, hm1])
    simpa using this
  obtain ⟨k, hk⟩ := hd2
  have h2_ne : (2 : PadicAlgCl p) ≠ 0 := by norm_num
  let q : PadicAlgCl p := (k : PadicAlgCl p) / (D : PadicAlgCl p)
  let u : PadicAlgCl p := (etaQ i z N D - 1) / 2
  have hu_eq : u ^ 2 + u + q ^ 2 = 0 := by
    have h4 : (4 : PadicAlgCl p) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h4
    rw [mul_zero]
    have hcast : (N : PadicAlgCl p) / (D : PadicAlgCl p) = 2 * q := by
      dsimp [q]; rw [hk, Nat.cast_mul, Nat.cast_ofNat]; ring
    have hsq := h.etaQ_sq
    rw [hcast] at hsq
    have h2u : 2 * u = etaQ i z N D - 1 := mul_div_cancel₀ _ h2_ne
    have h4u2 : 4 * u ^ 2 = (etaQ i z N D - 1) ^ 2 := by
      rw [show (4 : PadicAlgCl p) * u ^ 2 = (2 * u) ^ 2 by ring, h2u]
    linear_combination h4u2 + 2 * h2u + hsq
  have hq_guard : Guard J q 0 0 :=
    (Guard.nat k).div_unit (Guard.nat D) hDunit le_rfl le_rfl (by norm_num)
  have hu_val : VBound p u 0 := by
    rw [VBound, neg_zero, rpow_zero]
    by_contra! hgt
    have hq_le : ‖q ^ 2‖ ≤ 1 := by
      have hq1 : ‖q‖ ≤ 1 := by simpa [VBound] using hq_guard.val
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hq1
    have hsum : ‖u ^ 2 + u‖ ≤ 1 := by
      have he : u ^ 2 + u = -(q ^ 2) := by linear_combination hu_eq
      rw [he, norm_neg]
      exact hq_le
    have htri : ‖u ^ 2‖ ≤ max ‖u ^ 2 + u‖ ‖-u‖ := by
      calc ‖u ^ 2‖ = ‖(u ^ 2 + u) + (-u)‖ := by congr 1; ring
        _ ≤ max ‖u ^ 2 + u‖ ‖-u‖ := IsUltrametricDist.norm_add_le_max _ _
    rw [norm_pow, norm_neg] at htri
    have hmax : max ‖u ^ 2 + u‖ ‖u‖ ≤ ‖u‖ := max_le (hsum.trans hgt.le) le_rfl
    have hsq_le : ‖u‖ ^ 2 ≤ ‖u‖ := htri.trans hmax
    nlinarith
  have h2e : VExact p (2 : PadicAlgCl p) 1 := by simpa [h2val] using two_exact (p := p)
  have h2u1 : VExact p (2 * u + 1) 0 := by
    have hlt := VExact.one.add_of_lt (h2e.bound.mul hu_val) (by norm_num : (0 : ℝ) < 1 + 0)
    simpa [add_comm] using hlt
  have hu_guard : Guard J u 0 0 := by
    have hp_u := J.proxy hu_val
    have hsq := hp_u.mul hp_u
    rw [zero_add] at hsq
    have htot := (hsq.add hp_u).add ((hq_guard.pow_unit 2).flat)
    have hd := proxy_zero htot (by simpa [sq] using hu_eq)
    refine ⟨hu_val, h2u1.coe.cancel_left ?_⟩
    change VBound p (((2 * u + 1 : PadicAlgCl p) : ℂ_[p]) * J.D u) (0 + 0)
    rw [zero_add]
    apply hd.congr
    simp only [PadicComplex.coe_eq, map_add, map_mul, map_ofNat, map_one]
    ring
  have h2g : Guard J (2 : PadicAlgCl p) 1 1 := by simpa [h2val] using two_guard a.real_sq hJ
  have heta1 : Guard J (etaQ i z N D - 1) 1 1 := by
    have hmul := h2g.mul hu_guard (c := 1) (by norm_num) (by norm_num) (by norm_num)
    rw [add_zero] at hmul
    exact hmul.congr (mul_div_cancel₀ _ h2_ne)
  have hin : Guard J (i * ((N : PadicAlgCl p) / (D : PadicAlgCl p))) 1 1 := by
    have hiq : Guard J (i * q) 0 0 := (imag_guard a hJ).mul_zero hq_guard
    have hmul := h2g.mul hiq (c := 1) (by norm_num) (by norm_num) (by norm_num)
    rw [add_zero] at hmul
    exact hmul.congr (by dsimp [q]; rw [hk, Nat.cast_mul, Nat.cast_ofNat]; ring)
  have hz6 : Guard J (z ^ 6 - 1) 1 1 :=
    (heta1.add hin le_rfl).congr (by unfold etaQ; ring)
  let x : PadicAlgCl p := z ^ 3
  have hx_unit : VExact p x 0 := by simpa [x] using hzunit.pow 3
  have hx2 : Guard J (x ^ 2 - 1) 1 1 := hz6.congr (by dsimp [x]; ring)
  have hx_near : VBound p (x - 1) (1 / 2) := shift_two_near_Q hp2 hx2.val
  have hsh := shift_square (J.proxy hx_near) h2g.flat (c := 1) (by norm_num) (by norm_num)
  have hdx : VBound p (J.D (x - 1)) 0 := by
    have hd := (hsh.der_iff le_rfl).mp hx2.der
    have hcoeff := h2e.coe.mul hx_unit.coe
    rw [PadicComplex.coe_eq, map_ofNat, add_zero] at hcoeff
    apply hcoeff.cancel_left
    rw [add_zero]
    simpa [mul_assoc] using hd
  have hx_guard : Guard J (z ^ 3) 0 0 := by
    have h1 : Guard J (x - 1) 0 0 := ⟨hx_unit.bound.sub VExact.one.bound, hdx⟩
    exact (h1.add Guard.one le_rfl).congr (by dsimp [x]; ring)
  have h3e : VExact p ((3 : ℕ) : PadicAlgCl p) 0 := by
    simpa [h3val, Nat.cast_ofNat] using three_exact (p := p)
  simpa using Guard.power_root hzunit hx_guard le_rfl h3e

-- Inactive guard at denominator primes p | D (assuming ‖z‖ ≤ 1)
lemma inactive_denom_Q (a : Axis s i) (hJ : Guard J s 0 0) (h : PointQ i N D z)
    (hdiv : p ∣ D) (hzle : ‖z‖ ≤ 1) :
    Guard J z 0 (-defectQ p (N.factorization p) (rValQ p N D) (dVal p D)) := by
  have hN0 : N ≠ 0 := by have := h.d_pos; have := h.lt; omega
  have hndN : ¬ p ∣ N := fun hN => hp.out.not_dvd_one (h.coprime.gcd_eq_one ▸ Nat.dvd_gcd hN hdiv)
  have hNunit : VExact p (N : PadicAlgCl p) 0 := by
    simpa [Nat.factorization_eq_zero_of_not_dvd hndN] using val_nat (p := p) hN0
  have hδ_pos : 1 ≤ dVal p D := hp.out.factorization_pos_of_dvd h.d_pos.ne' hdiv
  have hδ_ne : dVal p D ≠ 0 := by omega
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  -- Case 1: p = 2 and δ = 1 (2 || D, N odd)
  by_cases h21 : p = 2 ∧ dVal p D = 1
  · rcases h21 with ⟨hp2, hδ1⟩
    have h2val : twoVal p = 1 := by simp [twoVal, hp2]
    have h3val : threeVal p = 0 := by simp [threeVal, hp2]
    have h2D : 2 ∣ D := hp2 ▸ hdiv
    obtain ⟨k, hk⟩ := h2D
    have hk_ne : k ≠ 0 := by have := h.d_pos; omega
    have hodd_k : ¬ 2 ∣ k := by
      intro h2k
      have h4 : 2 ^ 2 ∣ D := by obtain ⟨m, rfl⟩ := h2k; exact ⟨m, by rw [hk]; ring⟩
      have hle2 : 2 ≤ D.factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization h.d_pos.ne').mp h4
      unfold dVal at hδ1; rw [hp2] at hδ1; omega
    have hk_unit : VExact p (k : PadicAlgCl p) 0 := by
      have h0 : k.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (hp2 ▸ hodd_k)
      simpa [h0] using val_nat (p := p) hk_ne
    -- z is a unit since D / gcd(2, D) = k is odd
    have hzunit : VExact p z 0 := by
      have hmax := h.padic_norm_max
      have hg : Nat.gcd 2 D = 2 := Nat.gcd_eq_left (hp2 ▸ hdiv)
      have hQ : D / Nat.gcd 2 D = k := by rw [hg, hk, Nat.mul_div_cancel_left _ (by decide)]
      have hQ0 : (D / Nat.gcd 2 D).factorization p = 0 := by
        rw [hQ]; exact Nat.factorization_eq_zero_of_not_dvd (hp2 ▸ hodd_k)
      rw [hQ0, Nat.cast_zero, zero_div, Real.rpow_zero] at hmax
      have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr h.ne
      have hge1 : 1 ≤ ‖z‖ := by
        have hinv : ‖z‖⁻¹ ≤ 1 := (le_max_right _ _).trans_eq hmax
        exact (inv_le_one_iff₀.mp hinv).resolve_left (not_le.mpr hzpos)
      simpa [VExact] using le_antisymm hzle hge1
    let y : PadicAlgCl p := z ^ 6
    have hyunit : VExact p y 0 := by simpa [y] using hzunit.pow 6
    have hyeq : (k : PadicAlgCl p) * y ^ 2 - i * (N : PadicAlgCl p) * y - (k : PadicAlgCl p) = 0 := by
      have h2ne : (2 : PadicAlgCl p) ≠ 0 := by norm_num
      apply mul_left_cancel₀ h2ne
      rw [mul_zero]
      have hh := h.eqn
      rw [hk, Nat.cast_mul, Nat.cast_ofNat] at hh
      dsimp [y]
      linear_combination hh
    have h2e : VExact p (2 : PadicAlgCl p) 1 := by simpa [h2val] using two_exact (p := p)
    have hderiv_unit : VExact p (2 * (k : PadicAlgCl p) * y - i * (N : PadicAlgCl p)) 0 := by
      have h1 : VBound p (2 * (k : PadicAlgCl p) * y) 1 := by
        have := ((h2e.bound.mul hk_unit.bound).mul hyunit.bound)
        simpa using this
      have h2 : VExact p (-(i * (N : PadicAlgCl p))) 0 := by
        simpa using ((imag_exact a.imag_sq).mul hNunit).neg
      have h3 := h2.add_of_lt h1 (by norm_num : (0 : ℝ) < 1)
      simpa [sub_eq_add_neg, add_comm] using h3
    have hy_guard : Guard J y 0 0 := by
      have hp_y := J.proxy hyunit.bound
      have hp_y2 := hp_y.mul hp_y
      rw [zero_add] at hp_y2
      have htk := (Guard.nat (J := J) k).flat
      have ht1 := htk.mul hp_y2
      have ht2 := ((imag_guard a hJ).mul_zero (Guard.nat N)).flat.mul hp_y
      simp only [zero_add] at ht1 ht2
      have htot := (ht1.sub ht2).sub htk
      have hd := proxy_zero htot (by simpa [sq] using hyeq)
      refine ⟨hyunit.bound, hderiv_unit.coe.cancel_left ?_⟩
      change VBound p (((2 * (k : PadicAlgCl p) * y - i * (N : PadicAlgCl p) : PadicAlgCl p) : ℂ_[p]) * J.D y) (0 + 0)
      rw [zero_add]
      apply hd.congr
      simp only [PadicComplex.coe_eq, map_sub, map_mul, map_ofNat, map_natCast]
      ring
    have h6 : VExact p ((6 : ℕ) : PadicAlgCl p) 1 := by
      have hf := (two_exact (p := p)).mul three_exact
      rw [h2val, h3val, add_zero] at hf
      rw [show ((6 : ℕ) : PadicAlgCl p) = 2 * 3 by norm_num]
      exact hf
    have hz_g := Guard.power_root hzunit hy_guard le_rfl h6
    have hdef : defectQ p (N.factorization p) (rValQ p N D) (dVal p D) = 1 := by
      unfold defectQ
      rw [ite_eq_right hδ_ne, ite_eq_left hp2, ite_eq_left hδ1]
    rw [hdef]
    simpa using hz_g
  · -- Case 2: dVal p D > twoVal p (either p > 2 with δ ≥ 1, or p = 2 with δ ≥ 2)
    have hgt_two : twoVal p < (dVal p D : ℝ) := by
      by_cases hp2 : p = 2
      · have hδ2 : 2 ≤ dVal p D := by
          have : dVal p D ≠ 1 := fun h1 => h21 ⟨hp2, h1⟩
          omega
        simp only [twoVal, ite_eq_left hp2]
        have : (2 : ℝ) ≤ dVal p D := by exact_mod_cast hδ2
        linarith
      · simp only [twoVal, ite_eq_right hp2]
        have : (1 : ℝ) ≤ dVal p D := by exact_mod_cast hδ_pos
        linarith
    let r : ℝ := ((dVal p D : ℝ) - twoVal p) / 6
    have hr_pos : 0 < r := by unfold r; linarith
    -- Exact valuation of z is r (since ‖z‖ ≤ 1 and max ‖z‖ ‖z‖⁻¹ = p^r)
    have hz_exact : VExact p z r := by
      have hmax := h.padic_norm_max
      have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr h.ne
      have hinv : 1 ≤ ‖z‖⁻¹ := one_le_inv_iff₀.mpr ⟨hzpos, hzle⟩
      rw [max_eq_right (hzle.trans hinv)] at hmax
      have hQ_eq : ((D / Nat.gcd 2 D).factorization p : ℝ) / 6 = r := by
        unfold r dVal
        have hgdvd : Nat.gcd 2 D ∣ D := Nat.gcd_dvd_right 2 D
        have hgne : Nat.gcd 2 D ≠ 0 := (Nat.gcd_pos_of_pos_left D (by decide)).ne'
        have hmul : D = Nat.gcd 2 D * (D / Nat.gcd 2 D) := (Nat.mul_div_cancel' hgdvd).symm
        have hf : D.factorization p = (Nat.gcd 2 D).factorization p + (D / Nat.gcd 2 D).factorization p := by
          conv_lhs => rw [hmul]
          rw [Nat.factorization_mul hgne (Nat.div_pos (Nat.le_of_dvd h.d_pos hgdvd) (Nat.gcd_pos_of_pos_left D (by decide))).ne',
            Finsupp.add_apply]
        by_cases hp2 : p = 2
        · subst hp2
          have hg : Nat.gcd 2 D = 2 := Nat.gcd_eq_left hdiv
          rw [hg, Nat.prime_two.factorization_self] at hf
          have h1 : ((D / 2).factorization 2 : ℝ) = (D.factorization 2 : ℝ) - 1 := by
            have : (D / 2).factorization 2 + 1 = D.factorization 2 := by omega
            have : ((D / 2).factorization 2 : ℝ) + 1 = (D.factorization 2 : ℝ) := by exact_mod_cast this
            linarith
          rw [hg, h1]; simp [twoVal]
        · have hg_nd : ¬ p ∣ Nat.gcd 2 D := fun hd => by
            have := Nat.le_of_dvd (by decide) (hd.trans (Nat.gcd_dvd_left 2 D))
            have := hp.out.two_le; omega
          have hg0 : (Nat.gcd 2 D).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hg_nd
          rw [hg0, zero_add] at hf
          rw [← hf]; simp [twoVal, hp2]
      rw [hQ_eq] at hmax
      unfold VExact
      rw [Real.rpow_neg hp_pos.le, ← hmax, inv_inv]
    let y : PadicAlgCl p := z ^ 6
    have hy_exact : VExact p y (6 * r) := by simpa [y] using hz_exact.pow 6
    have h6r : 6 * r = (dVal p D : ℝ) - twoVal p := by unfold r; ring
    have hyeq : (D : PadicAlgCl p) * y ^ 2 - 2 * i * (N : PadicAlgCl p) * y - (D : PadicAlgCl p) = 0 := by
      dsimp [y]; linear_combination h.eqn
    -- Proxy computation for D * y^2 - 2*i*N * y - D = 0 at precision δ - loss p
    have hD_guard : Guard J (D : PadicAlgCl p) (dVal p D : ℝ) ((dVal p D : ℝ) - loss p) :=
      (base_prime_guard a.real_sq hJ).nat_factor (loss_nonneg _) D
    have h2iN_guard : Guard J (2 * i * (N : PadicAlgCl p)) (twoVal p) (twoVal p) := by
      have h2g := two_guard a.real_sq hJ
      have hiN : Guard J (i * (N : PadicAlgCl p)) 0 0 := (imag_guard a hJ).mul_zero (Guard.nat N)
      have hm := h2g.mul hiN (c := twoVal p) (by linarith) (by linarith) (by linarith)
      rw [add_zero] at hm
      exact hm.congr (by ring)
    have hL := loss_nonneg p
    have hδL : (dVal p D : ℝ) - loss p ≤ (dVal p D : ℝ) := by linarith
    have hp_y := J.proxy hy_exact.bound
    have hp_y2 : J.Proxy (y ^ 2) (2 * (y : ℂ_[p]) * J.D y) (12 * r) := by
      have h1 := hp_y.mul hp_y
      rw [show 6 * r + 6 * r = 12 * r by ring] at h1
      refine proxy_eq (by simpa [sq] using h1) ?_
      ring
    have hp_D : J.Proxy (D : PadicAlgCl p) 0 ((dVal p D : ℝ) - loss p) := hD_guard.clear hδL le_rfl
    have hp_term1 : J.Proxy ((D : PadicAlgCl p) * y ^ 2)
        ((D : ℂ_[p]) * (2 * (y : ℂ_[p]) * J.D y)) ((dVal p D : ℝ) - loss p) := by
      have h1 := hp_D.mul hp_y2
      have h2 := h1.mono (by linarith : (dVal p D : ℝ) - loss p ≤ ((dVal p D : ℝ) - loss p) + 12 * r)
      refine proxy_eq h2 ?_
      simp [PadicComplex.coe_eq]
    have hp_2iN : J.Proxy (2 * i * (N : PadicAlgCl p)) 0 (twoVal p) := h2iN_guard.flat
    have hp_term2 : J.Proxy (2 * i * (N : PadicAlgCl p) * y)
        (((2 * i * (N : PadicAlgCl p) : PadicAlgCl p) : ℂ_[p]) * J.D y) ((dVal p D : ℝ) - loss p) := by
      have h1 := hp_2iN.mul hp_y
      have h2 := h1.mono (by rw [h6r]; linarith : (dVal p D : ℝ) - loss p ≤ twoVal p + 6 * r)
      refine proxy_eq h2 ?_
      simp [PadicComplex.coe_eq]
    have htot := (hp_term1.sub hp_term2).sub hp_D
    have hdz := proxy_zero htot hyeq
    have hderiv_exact : VExact p (2 * (D : PadicAlgCl p) * y - 2 * i * (N : PadicAlgCl p)) (twoVal p) := by
      have h2iN_ex : VExact p (-(2 * i * (N : PadicAlgCl p))) (twoVal p) := by
        have := (((two_exact (p := p)).mul (imag_exact a.imag_sq)).mul hNunit).neg
        simpa [add_zero] using this
      have h2Dy_bd : VBound p (2 * (D : PadicAlgCl p) * y) (twoVal p + (dVal p D : ℝ) + 6 * r) := by
        have := ((two_exact (p := p)).bound.mul (val_nat (p := p) h.d_pos.ne').bound).mul hy_exact.bound
        simpa [dVal] using this
      have hlt_v : twoVal p < twoVal p + (dVal p D : ℝ) + 6 * r := by
        have : (1 : ℝ) ≤ dVal p D := by exact_mod_cast hδ_pos
        linarith
      have hsum := h2iN_ex.add_of_lt h2Dy_bd hlt_v
      simpa [sub_eq_add_neg, add_comm] using hsum
    have hy_der : VBound p (J.D y) (6 * r - loss p) := by
      apply hderiv_exact.coe.cancel_left
      rw [show twoVal p + (6 * r - loss p) = (dVal p D : ℝ) - loss p by linarith [h6r]]
      apply hdz.congr
      simp only [PadicComplex.coe_eq, map_sub, map_mul, map_ofNat, map_natCast]
      ring
    have hy_guard : Guard J (z ^ 6) ((6 : ℕ) * r) (6 * r - loss p) := by
      refine ⟨by simpa using hy_exact.bound, hy_der⟩
    have h6_ex : VExact p ((6 : ℕ) : PadicAlgCl p) (twoVal p + threeVal p) := by
      have hf := (two_exact (p := p)).mul three_exact
      rw [show ((6 : ℕ) : PadicAlgCl p) = 2 * 3 by norm_num]
      exact hf
    have hz_g := Guard.power_root_gen (by decide : 0 < 6) hz_exact hy_guard
      (by norm_num; linarith) h6_ex
    refine hz_g.mono hr_pos.le ?_
    have hlin : (6 * r - loss p) - (twoVal p + threeVal p) - ((6 - 1 : ℕ) : ℝ) * r =
        r - loss p - twoVal p - threeVal p := by norm_num; ring
    rw [hlin]
    unfold defectQ
    rw [ite_eq_right hδ_ne]
    by_cases hp2 : p = 2
    · have hδ_ne1 : dVal p D ≠ 1 := fun h1 => h21 ⟨hp2, h1⟩
      rw [ite_eq_left hp2, ite_eq_right hδ_ne1]
      have hl0 : loss p = 0 := by simp [loss, hp2]
      have h2v : twoVal p = 1 := by simp [twoVal, hp2]
      have h3v : threeVal p = 0 := by simp [threeVal, hp2]
      rw [hl0, h2v, h3v]
      unfold r; rw [h2v]
      have := le_max_left (1 - ((dVal p D : ℝ) - 1) / 6) 0
      linarith
    · rw [ite_eq_right hp2]
      by_cases hp3 : p = 3
      · rw [ite_eq_left hp3]
        have hl3 : loss p = 1 / 2 := by norm_num [loss, hp3]
        have h2v : twoVal p = 0 := by simp [twoVal, hp2]
        have h3v : threeVal p = 1 := by simp [threeVal, hp3]
        rw [hl3, h2v, h3v]
        unfold r; rw [h2v]
        have := le_max_left (3 / 2 - (dVal p D : ℝ) / 6) 0
        linarith
      · rw [ite_eq_right hp3]
        have hlp : loss p = 1 := by simp [loss, hp2, hp3]
        have h2v : twoVal p = 0 := by simp [twoVal, hp2]
        have h3v : threeVal p = 0 := by simp [threeVal, hp3]
        rw [hlp, h2v, h3v]
        unfold r; rw [h2v]
        have := le_max_left (1 - (dVal p D : ℝ) / 6) 0
        linarith

theorem inactive_guard_Q (a : Axis s i) (hJ : Guard J s 0 0) (h : PointQ i N D z)
    (hm : ¬ 2 ≤ N.factorization p) (hzle : ‖z‖ ≤ 1) :
    Guard J z 0 (slopeQ p (N.factorization p) (rValQ p N D) (dVal p D)) := by
  rw [slopeQ_inactive hm]
  by_cases hdiv : p ∣ D
  · exact inactive_denom_Q a hJ h hdiv hzle
  · have hd0 : dVal p D = 0 := Nat.factorization_eq_zero_of_not_dvd hdiv
    rw [hd0, defectQ_zero_right]
    by_cases hp2 : p = 2
    · unfold defectStar
      rw [ite_eq_left hp2]
      have hlt : N.factorization p = 0 ∨ N.factorization p = 1 := by omega
      rcases hlt with h0 | h1
      · rw [ite_eq_left h0]
        exact inactive_two_odd_Q a hJ h hp2 hdiv h0
      · rw [ite_eq_right (by omega : N.factorization p ≠ 0), neg_zero]
        exact inactive_two_single_Q a hJ h hp2 hdiv h1
    · by_cases hp3 : p = 3
      · exact inactive_three_Q a hJ h hp3 hdiv
      · exact inactive_large_Q a hJ h hp2 hp3 hdiv

-- Pivot / Ordinary / slope_guard_Q for ‖z‖ ≤ 1
lemma plain_max_le (a : Axis s i) (hzle : ‖z‖ ≤ 1) :
    max ‖plainX z‖ ‖plainY s i z‖ = 1 := by
  rw [plain_max_general a z, max_eq_right hzle]

lemma lead_max_le (a : Axis s i) (hzle : ‖z‖ ≤ 1) (j : ℕ) :
    max ‖lead s i z j‖ ‖diff s i z j‖ = 1 := by
  obtain ⟨hx, hy, hu, hv⟩ := guard_flag (trivial_guard a.real_sq) j
  rw [lead, diff, flag_max _ (flag_det a.real_sq j), plain_max_le a hzle]
  · simpa [VBound] using hx.val
  · simpa [VBound] using hy.val
  · simpa [VBound] using hu.val
  · simpa [VBound] using hv.val

lemma pivot_of_small_le (a : Axis s i) (hzle : ‖z‖ ≤ 1) {j : ℕ} (hc : ‖diff s i z j‖ < 1) :
    VExact p (lead s i z j) 0 := by
  have hr := lead_max_le a hzle j
  have hv : ‖lead s i z j‖ = 1 := by grind
  simpa [VExact] using hv

lemma pivot_exists_le (a : Axis s i) (hzle : ‖z‖ ≤ 1) :
    ∃ j : ℕ, j < 12 ∧ VExact p (lead s i z j) 0 := by
  have hv : ‖plainY s i z‖ ≤ 1 := (le_max_right _ _).trans_eq (plain_max_le a hzle)
  rcases hv.eq_or_lt with he | he
  · refine ⟨6, by decide, ?_⟩
    simpa [VExact, lead, pivot, sixth_flag a.real_sq] using he
  · exact ⟨4, by decide, pivot_of_small_le a hzle (by simpa [diff, cross, fourth_flag a.real_sq] using he)⟩

lemma good_pivot_le (a : Axis s i) (hzle : ‖z‖ ≤ 1) {j : ℕ} (he : Ordinary s i z N j) :
    VExact p (lead s i z j) 0 ∧ VBound p (diff s i z j) (proxAt p N) := by
  have hv := he.2.mono (prox_value_bounds p (N.factorization p)).1
  have hp : 0 < ‖lead s i z j‖ := norm_pos_iff.mpr he.1
  have hw : ‖diff s i z j‖ ≤ ‖lead s i z j‖ := by
    simpa [VBound, ratioLocal, norm_div, div_le_iff₀ hp] using hv
  have ht := lead_max_le a hzle j
  rw [max_eq_left hw] at ht
  exact ⟨by simpa [VExact] using ht, by simpa [VBound, ratioLocal, norm_div, ht] using he.2⟩

theorem ordinary_exists_Q (a : Axis s i) (h : PointQ i N D z) (hzle : ‖z‖ ≤ 1) :
    ∃ j : ℕ, j < 12 ∧ Ordinary s i z N j := by
  by_cases hm : 2 ≤ N.factorization p
  · obtain ⟨j, hj, hv⟩ := active_proximity_Q a h hm
    have hd : VBound p (diff s i z j) (proxAt p N) := by rwa [VBound, diff_norm a]
    have hs := VExact.one.norm_lt hd (by exact (prox_active p 0 hm).1)
    rw [norm_one] at hs
    have hp := pivot_of_small_le a hzle hs
    exact ⟨j, hj, hp.ne, by simpa [ratioLocal] using hd.div hp⟩
  · obtain ⟨j, hj, hp⟩ := pivot_exists_le a hzle
    have hd : VBound p (diff s i z j) 0 := by
      simpa [VBound] using (le_max_right _ _).trans_eq (lead_max_le a hzle j)
    exact ⟨j, hj, hp.ne, by simpa [ratioLocal, proxAt, proximity, hm] using hd.div hp⟩

def slopeAtQ (p N D : ℕ) : ℝ :=
  slopeQ p (N.factorization p) (rValQ p N D) (dVal p D)

theorem slope_guard_Q (a : Axis s i) (hJ : Guard J s 0 0) (h : PointQ i N D z)
    (hzle : ‖z‖ ≤ 1) {j : ℕ} (he : Ordinary s i z N j) :
    Guard J (ratioLocal s i z j) (proxAt p N) (slopeAtQ p N D) := by
  obtain ⟨hu, hv⟩ := good_pivot_le a hzle he
  by_cases hm : 2 ≤ N.factorization p
  · have hseq : slopeAtQ p N D = BealWork.Triples.slope p (N.factorization p) (rValQ p N D) :=
      slopeQ_eq_slope hm
    rw [hseq]
    have hc : 0 ≤ proxAt p N := (prox_value_bounds _ _).1
    have hq : 0 ≤ BealWork.Triples.slope p (N.factorization p) (rValQ p N D) := by
      have ht := prox_active p (rValQ p N D) hm
      linarith [ht.1, ht.2.1]
    have hs : BealWork.Triples.slope p (N.factorization p) (rValQ p N D) ≤ proxAt p N :=
      slope_upper _ _ _
    have hx : VBound p (z - phase s i ^ j) (proxAt p N) := by
      rwa [VBound, diff_norm a] at hv
    have hk := active_root_guard_Q a hJ h hm j (rValQ p N D) hx
    have hz : Guard J z 0 0 := by
      simpa using (hk.mono hc hq).add ((phase_guard a hJ).pow_unit j)
    have hp' := (guard_coords a hJ hz le_rfl j).1
    have hf : Guard J (diff s i z j) (proxAt p N)
        (BealWork.Triples.slope p (N.factorization p) (rValQ p N D)) := by
      rw [diff_eq a]
      exact hk.mul_left (guard_factor a hJ j) hs
    exact hf.div_unit hp' hu hs le_rfl (by simpa using hs)
  · have hc : proxAt p N = 0 := by simp [proxAt, proximity, hm]
    have hs : slopeAtQ p N D ≤ 0 := (slopeQ_upper _ _ _ _).trans_eq hc
    have hz := inactive_guard_Q a hJ h hm hzle
    obtain ⟨hx, hy⟩ := guard_coords a hJ hz hs j
    rw [hc]
    exact hy.div_unit hx hu hs hs (by simp)

end PAdicSection

section RelativeFlagsQSection
variable {s i z : Ω} {N D : ℕ}

lemma chartQ_image_le {p : ℕ} [Fact p.Prime] (a : Axis s i) (h : PointQ i N D z)
    (σ : pointField s i z →+* PadicAlgCl p) :
    ∃ v w : PadicAlgCl p, Axis (σ (realEntry s i z)) v ∧ PointQ v N D w ∧ ‖w‖ ≤ 1 ∧
      σ (chartEntry s i z) * plainX w = plainY (σ (realEntry s i z)) v w := by
  obtain ⟨τ, ht⟩ := extend_embedding _ σ
  have hs : τ s = σ (realEntry s i z) := ht (realEntry s i z)
  have hr : τ (cayley i z) = σ (coordEntry s i z) := ht (coordEntry s i z)
  have ha0 : Axis (σ (realEntry s i z)) (τ i) := hs ▸ a.map τ
  have hw0 : PointQ (τ i) N D (τ z) := h.map τ
  have hch0 : σ (chartEntry s i z) * plainX (τ z) = plainY (σ (realEntry s i z)) (τ i) (τ z) := by
    rw [chartEntry, map_div₀, map_add, map_ofNat, ← hs, ← hr, cayley_map,
      ← hw0.chart_eq, chart, plainX, plainY]
    exact div_mul_cancel₀ _ hw0.add_one_ne
  by_cases hle : ‖τ z‖ ≤ 1
  · exact ⟨τ i, τ z, ha0, hw0, hle, hch0⟩
  · push Not at hle
    refine ⟨-τ i, (τ z)⁻¹, ⟨ha0.real_sq, by rw [neg_sq, ha0.imag_sq]⟩, hw0.invert,
      by rw [norm_inv]; exact (inv_lt_one_of_one_lt₀ hle).le, ?_⟩
    have hpx : plainX (τ z)⁻¹ = (τ z)⁻¹ * plainX (τ z) := by
      unfold plainX; rw [mul_add, inv_mul_cancel₀ hw0.ne, mul_one, add_comm]
    have hpy : plainY (σ (realEntry s i z)) (-τ i) (τ z)⁻¹ =
        (τ z)⁻¹ * plainY (σ (realEntry s i z)) (τ i) (τ z) := by
      unfold plainY
      rw [neg_neg, mul_add, ← mul_assoc, mul_comm (τ z)⁻¹, mul_assoc, inv_mul_cancel₀ hw0.ne,
        mul_one, add_comm]
      ring
    rw [hpx, hpy, ← mul_assoc, mul_comm (σ (chartEntry s i z)), mul_assoc, hch0]

lemma baseQ_ratio {p : ℕ} [Fact p.Prime] (σ : pointField s i z →+* PadicAlgCl p)
    {v w : PadicAlgCl p} (hw : PointQ v N D w)
    (hc : σ (chartEntry s i z) * plainX w = plainY (σ (realEntry s i z)) v w) (j : ℕ) :
    σ (baseSlope s i z j) = ratioLocal (σ (realEntry s i z)) v w j := by
  obtain ⟨hl, hd⟩ := base_transport σ hc j
  rw [baseSlope, map_div₀, ratioLocal, ← hl, ← hd,
    mul_div_mul_right _ _ (show plainX w ≠ 0 from hw.add_one_ne)]

lemma fitQ_transport {p : ℕ} [Fact p.Prime] (σ : pointField s i z →+* PadicAlgCl p)
    {v w : PadicAlgCl p} (hw : PointQ v N D w)
    (hc : σ (chartEntry s i z) * plainX w = plainY (σ (realEntry s i z)) v w) (j : ℕ) :
    (baseLead s i z j ≠ 0 ∧ VBound p (σ (baseSlope s i z j)) (proxAt p N)) ↔
      Ordinary (σ (realEntry s i z)) v w N j := by
  rw [baseQ_ratio σ hw hc, Ordinary, ← (base_transport σ hc j).1, mul_ne_zero_iff,
    map_ne_zero_iff σ σ.injective, and_iff_left (show plainX w ≠ 0 from hw.add_one_ne)]

theorem fitQ_exists {p : ℕ} [Fact p.Prime] (a : Axis s i) (h : PointQ i N D z)
    (σ : pointField s i z →+* PadicAlgCl p) :
    ∃ j : ℕ, j < 12 ∧ baseLead s i z j ≠ 0 ∧
      VBound p (σ (baseSlope s i z j)) (proxAt p N) := by
  obtain ⟨v, w, ha, hw, hle, hc⟩ := chartQ_image_le a h σ
  obtain ⟨j, hj, he⟩ := ordinary_exists_Q ha hw hle
  exact ⟨j, hj, (fitQ_transport σ hw hc j).mpr he⟩

def LocalJetQ (s i z : Ω) (N D : ℕ) (v : FinPlace (pointField s i z)) (j : ℕ) : Prop :=
  ∀ σ : pointField s i z →+* PadicAlgCl v.resPrime.val, (∀ x, ‖σ x‖ = v.abv x) →
    ∀ J : Jet v.resPrime.val, VBound v.resPrime.val (J.D (σ (realEntry s i z))) 0 →
      Guard J (σ (baseSlope s i z j)) (proxAt v.resPrime.val N) (slopeAtQ v.resPrime.val N D)

theorem fitQ_derivative {p : ℕ} [Fact p.Prime] (a : Axis s i) (h : PointQ i N D z)
    (σ : pointField s i z →+* PadicAlgCl p) {j : ℕ}
    (hl : baseLead s i z j ≠ 0) (hc : VBound p (σ (baseSlope s i z j)) (proxAt p N))
    (J : Jet p) (hJ : VBound p (J.D (σ (realEntry s i z))) 0) :
    Guard J (σ (baseSlope s i z j)) (proxAt p N) (slopeAtQ p N D) := by
  obtain ⟨v, w, ha, hw, hle, he⟩ := chartQ_image_le a h σ
  have hg := (fitQ_transport σ hw he j).mp ⟨hl, hc⟩
  rw [baseQ_ratio σ hw he]
  exact slope_guard_Q ha (axis_guard ha.real_sq hJ) hw hle hg

theorem fixed_flags_Q (a : Axis s i) (h : PointQ i N D z) :
    ∃ l : FinPlace (pointField s i z) → ℕ,
      (∀ v, l v < 12) ∧ (∀ v, AtPrime s i z N v (l v)) ∧ (∀ v, LocalJetQ s i z N D v (l v)) := by
  have hv (v : FinPlace (pointField s i z)) : ∃ j, j < 12 ∧ AtPrime s i z N v j := by
    obtain ⟨j, hj, hl, hv⟩ := fitQ_exists a h v.embedding
    rw [VBound, FinPlace.norm_embedding] at hv
    exact ⟨j, hj, hl, hv⟩
  choose l hl ha using hv
  refine ⟨l, hl, ha, ?_⟩
  intro v σ he J hJ
  apply fitQ_derivative a h σ (ha v).1 _ J hJ
  rw [VBound, he]
  exact (ha v).2

def rowLeadQ (s i z : Ω) (D m j : ℕ) : pointField s i z :=
  pivot (flag (realEntry s i z) j) (reprXQ s i z D m) (reprYQ s i z D m)

lemma rowLeadQ_eq (s i z : Ω) (D m j : ℕ) :
    rowLeadQ s i z D m j = reprXQ s i z D m * baseLead s i z j := by
  rw [rowLeadQ, baseLead, pivot, pivot, reprYQ_eq, chartEntry]
  ring

lemma wedgeQ_eq (s i z : Ω) (D m j : ℕ) :
    wedgeQ s i z D m j = reprXQ s i z D m * baseDiff s i z j := by
  rw [wedgeQ, baseDiff, cross, reprYQ_eq, chartEntry]
  ring

lemma wedgeQ_factored {j : ℕ} (hl : baseLead s i z j ≠ 0) (D m : ℕ) :
    wedgeQ s i z D m j = rowLeadQ s i z D m j * baseSlope s i z j := by
  rw [wedgeQ_eq, rowLeadQ_eq, baseSlope, mul_assoc, mul_div_cancel₀ _ hl]

lemma rowQ_decomposition {j : ℕ} (a : Axis s i) (hl : baseLead s i z j ≠ 0) (D m : ℕ) :
    let b := flag (realEntry s i z) j
    let r := rowLeadQ s i z D m j
    let t := baseSlope s i z j
    reprXQ s i z D m = r * (b.x + t * b.u) ∧ reprYQ s i z D m = r * (b.y + t * b.v) := by
  dsimp only
  rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← wedgeQ_factored hl]
  have ht := flag_det (entry_sq a z) j
  unfold BasisRow.det at ht
  unfold rowLeadQ pivot wedgeQ
  constructor
  · linear_combination -reprXQ s i z D m * ht
  · linear_combination -reprYQ s i z D m * ht

lemma leadQ_le (a : Axis s i) (D m j : ℕ) (v : FinPlace (pointField s i z)) :
    v.abv (rowLeadQ s i z D m j) ≤ max (v.abv (reprXQ s i z D m)) (v.abv (reprYQ s i z D m)) := by
  obtain ⟨_, _, hu, hv⟩ := integral_flag (int_sqrt (entry_sq a z)) j
  rw [rowLeadQ, pivot, sub_eq_add_neg]
  apply (v.isNonarchimedean _ _).trans
  rw [v.abv.map_neg, map_mul, map_mul]
  exact max_le
    ((mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one ⟨_, hv⟩)).trans (le_max_left _ _))
    ((mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one ⟨_, hu⟩)).trans (le_max_right _ _))

theorem improvedQ_all (a : Axis s i) (h : PointQ i N D z)
    {l : FinPlace (pointField s i z) → ℕ} (hf : ∀ v, AtPrime s i z N v (l v)) (m : ℕ) :
    ImprovedQ s i z N D m l := by
  intro v
  have hp : 0 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.pos
  have hx : 0 < max (v.abv (reprXQ s i z D m)) (v.abv (reprYQ s i z D m)) :=
    lt_of_lt_of_le (v.abv.pos (reprXQ_ne h m s)) (le_max_left _ _)
  have hw := v.abv.pos (wedgeQ_ne a h m (l v))
  have he : v.abv (wedgeQ s i z D m (l v)) ≤
      max (v.abv (reprXQ s i z D m)) (v.abv (reprYQ s i z D m)) *
        (v.resPrime.val : ℝ) ^ (-proxAt v.resPrime.val N) := by
    rw [wedgeQ_factored (hf v).1, map_mul]
    exact mul_le_mul (leadQ_le a _ _ _ _) (hf v).2 (v.abv.nonneg _) hx.le
  apply (Real.log_le_log hw he).trans
  rw [Real.log_mul hx.ne' (by positivity), log_rpow hp, deltaQ, neg_neg, neg_mul, sub_eq_add_neg]
  exact le_rfl

end RelativeFlagsQSection

end
end Oai14Gap
