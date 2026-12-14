import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriFiber
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriCorrRows
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriPoisson
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriOneBase
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriBumpMass

/- TriPhaseCore -/
section

/-! Integer quotients for the simultaneous congruences. The conversion
between additive characters and exponentials follows the proof of
FixedEvenWideTwoSlopeGroupedPowerSaving.PhaseReduce. -/

namespace Tri
open Slope
noncomputable section

theorem phase_char_int {r : ℕ} [NeZero r] (k : ℤ) :
    ZMod.stdAddChar (k : ZMod r) = e ((k:ℝ)/r) := by
  rw [ZMod.stdAddChar_coe, e]
  push_cast
  congr 1
  ring

private theorem e_add (x y : ℝ) : e (x+y) = e x * e y := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- Cancel q over the integers. This retains the entire v*t modulus
even when t divides v, and w need not be coprime to p. -/
theorem phase_quotient {A q s t p v w j m : ℕ} (hq : 0 < q)
    (he : v = w + q*j) (hmn : Nat.ModEq (q*s) (m*(p*v)) A)
    (hmy : Nat.ModEq (q*t) (m*(p*w)) A) :
    ∃ k : ℤ, (m:ℤ)*(p*v:ℕ) - A = (q:ℤ)*s*k ∧
      ((s*w:ℕ) : ZMod (v*t)) * (k : ZMod (v*t)) = ((A*j:ℕ) : ZMod (v*t)) := by
  obtain ⟨k,hk⟩ := Nat.modEq_iff_dvd.mp hmn.symm
  obtain ⟨l,hl⟩ := Nat.modEq_iff_dvd.mp hmy.symm
  push_cast at hk hl
  refine ⟨k,by push_cast; exact hk,?_⟩
  have he' : (v:ℤ) = w + (q:ℤ)*j := by exact_mod_cast he
  have h : (s:ℤ)*w*k = (A:ℤ)*j + (v:ℤ)*t*l := by
    apply mul_left_cancel₀ (show (q:ℤ) ≠ 0 by positivity)
    linear_combination -(w:ℤ) * hk + v * hl + A * he'
  rw [← Int.cast_natCast, ← Int.cast_mul, ← Int.cast_natCast (R := ZMod (v*t)) (A*j),
    ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine ⟨-l,?_⟩
  push_cast
  linear_combination -h

theorem phase_quotient_e {A q s t n m : ℕ} (h k : ℤ)
    (hq : 0 < q) (hs : 0 < s) (ht : 0 < t) (hn : 0 < n)
    (hk : (m:ℤ)*n - A = (q:ℤ)*s*k) :
    e ((h:ℝ)*m/((q:ℝ)*s*t)) =
      e ((h:ℝ)*A/((q:ℝ)*s*t*n)) * e (((h*k:ℤ):ℝ)/((n:ℝ)*t)) := by
  have hkr : (m:ℝ)*n - A = (q:ℝ)*s*k := by exact_mod_cast hk
  rw [← e_add, Int.cast_mul]
  congr 1
  field_simp
  linear_combination h * hkr

theorem phase_crt {p r : ℕ} [NeZero p] [NeZero r] (hc : p.Coprime r) (z : ℤ) :
    e ((z:ℝ)/((p:ℝ)*r)) =
      ZMod.stdAddChar ((z : ZMod r) * (p : ZMod r)⁻¹) *
      ZMod.stdAddChar ((z : ZMod p) * (r : ZMod p)⁻¹) := by
  obtain ⟨a,b,hab⟩ := hc.isCoprime
  have ha : (a:ZMod r) = (p:ZMod r)⁻¹ := by
    have h := congrArg (fun k : ℤ => (k:ZMod r)) hab
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      mul_zero, add_zero, Int.cast_one] at h
    rw [← one_mul ((p:ZMod r)⁻¹), ← h, mul_assoc, ZMod.coe_mul_inv_eq_one _ hc, mul_one]
  have hb : (b:ZMod p) = (r:ZMod p)⁻¹ := by
    have h := congrArg (fun k : ℤ => (k:ZMod p)) hab
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      mul_zero, zero_add, Int.cast_one] at h
    rw [← one_mul ((r:ZMod p)⁻¹), ← h, mul_assoc, ZMod.coe_mul_inv_eq_one _ hc.symm, mul_one]
  rw [← ha, ← hb, ← Int.cast_mul, ← Int.cast_mul, phase_char_int, phase_char_int, ← e_add]
  have hbr : (a:ℝ)*p + (b:ℝ)*r = 1 := by exact_mod_cast hab
  have hp := NeZero.pos p
  have hr := NeZero.pos r
  push_cast
  congr 1
  field_simp
  linear_combination -z * hbr

end
end Tri

end

/- TriCorrFourier -/
section

/-! Poisson summation on an individual residue, and the constant term
of the three lower-modulus contributions to the correlation. -/
namespace Tri.Corr
open Finset Filter
noncomputable section

def centre (R : ℝ) (c : ℕ) : ℂ := ((R / (c:ℝ) : ℝ) : ℂ) * Wh 0

def wave (R J : ℝ) (c a : ℕ) : ℂ :=
  ((R / (c:ℝ) : ℝ) : ℂ) * ∑ h ∈ Slope.freq ⌊J⌋₊,
    Wh ((h:ℝ)*R/c) * Slope.e ((h:ℝ)*a/c)

def At (x : ℕ) : Prop :=
  ∀ (c a : ℕ) (R J : ℝ), 0 < c → 1 ≤ R → R ≤ (x:ℝ)^2 → (c:ℝ) ≤ (x:ℝ)^2 →
    (x:ℝ)^(0.0000005:ℝ)*c/R ≤ J →
    ‖cell R c a - (centre R c + wave R J c a)‖ ≤ (x:ℝ)^(-20:ℝ)

theorem poisson_cell : ∀ᶠ x : ℕ in atTop, At x := by
  filter_upwards [poisson_trunc] with x hp
  intro c a R J hc hr hr' hc' hj
  let : NeZero c := ⟨hc.ne'⟩
  let f (z : ZMod c) : ℂ := if z = a then 1 else 0
  have hf (z : ZMod c) : ‖f z‖ ≤ 1 := by unfold f; split <;> simp
  have hsum (h : ℤ) :
      (∑ z : ZMod c, ZMod.stdAddChar ((h:ZMod c)*z) * f z) = Slope.e ((h:ℝ)*a/c) := by
    rw [sum_eq_single (a:ZMod c)]
    · simpa only [f, ite_true, mul_one, Int.cast_mul, Int.cast_natCast] using
        phase_char_int (r := c) (h * a)
    · intro z _ hz
      simp [f,hz]
    · simp
  have h := hp c R J hr hr' hc' hj f hf
  have hcell : (∑ m ∈ Icc 1 ⌊4*R⌋₊, Wc ((m:ℝ)/R) * f (m:ZMod c)) = cell R c a := by
    simp only [cell, wide, f, ZMod.natCast_eq_natCast_iff]
  rw [hcell] at h
  simp only [hsum] at h
  have hz : (0:ℤ) ∈ Icc (-(⌊J⌋₊ : ℤ)) (⌊J⌋₊ : ℤ) := mem_Icc.mpr ⟨by simp,by simp⟩
  rw [← add_sum_erase _ _ hz, mul_add] at h
  simpa only [Int.cast_zero, zero_mul, zero_div, show Slope.e 0 = 1 by simp [Slope.e],
    mul_one, centre, wave, Slope.freq] using h

theorem At.side_bound {x : ℕ} (hp : At x) {A c n : ℕ} {R : ℝ} (hc : 0 < c)
    (hn : n.Coprime c) (hr : 1 ≤ R) (hr' : R ≤ (x:ℝ)^2) (hc' : (c:ℝ) ≤ (x:ℝ)^2)
    (hj : (x:ℝ)^(0.0000005:ℝ)*c/R ≤ 1/2) :
    ‖side R A c n - centre R c‖ ≤ (x:ℝ)^(-20:ℝ) := by
  obtain ⟨a,ha⟩ := single_root (A := A) hc hn
  rw [side_eq R hn ha]
  have h := hp c a R (1/2) hc hr hr' hc' hj
  have hz : ⌊(1/2:ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  have hf : Slope.freq 0 = ∅ := by simp [Slope.freq]
  rw [wave, hz, hf, sum_empty, mul_zero, add_zero] at h
  exact h

private theorem norm_div_nat {a : ℂ} {d : ℕ} (hd : 0 < d) :
    ‖a / (d:ℂ)‖ ≤ ‖a‖ := by
  rw [norm_div, Complex.norm_natCast]
  exact div_le_self (norm_nonneg _) (by exact_mod_cast hd)

theorem centre_error {x q s t n y f : ℕ} {R δ : ℝ}
    (hs : 0 < s) (ht : 0 < t) (he : n = y + q*f)
    (hn : n.Coprime (q*s)) (hy : y.Coprime (q*t))
    (h₁ : ‖side R (2*x) (q*s) n - centre R (q*s)‖ ≤ δ)
    (h₂ : ‖side R (2*x) (q*t) y - centre R (q*t)‖ ≤ δ)
    (h₃ : ‖side R (2*x) q n - centre R q‖ ≤ δ) :
    ‖corr x q s t n y R - (both R (2*x) q s t n y - centre R (q*s*t))‖ ≤ 3*δ := by
  have h := norm_sub_le_of_le
    (norm_sub_le_of_le ((norm_div_nat (Nat.mul_pos hs ht)).trans h₃)
      ((norm_div_nat ht).trans h₁)) ((norm_div_nat hs).trans h₂)
  rw [expand R he hn hy]
  refine le_trans (le_of_eq (congrArg norm ?_)) (h.trans (by linarith))
  unfold centre
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end
end Tri.Corr

end

/- TriCorrScale -/
section

/-! The full modulus needs frequencies through L B. Each of the other
three moduli has just the zero frequency at the chosen precision. -/
namespace Tri.Corr
open Finset Filter
noncomputable section

variable {x D Q U : ℕ} {R : ℝ}

def Ready (x : ℕ) : Prop := At x ∧ 16 ≤ (x:ℝ)^(0.0000005:ℝ)

theorem eventually_ready : ∀ᶠ x : ℕ in atTop, Ready x :=
  poisson_cell.and (((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.0000005)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 16))

private theorem one_x (h : Scale x D Q U) : (1:ℝ) ≤ x :=
  Nat.one_le_cast.mpr ((by decide : 1 ≤ (2:ℕ)).trans h.hx)

theorem Ready.r_bounds (hx : Ready x) (h : Scale x D Q U) (hr : ValidR x U R) :
    1 ≤ R ∧ R ≤ (x:ℝ)^2 := by
  have h1 := one_x h
  constructor
  · have h2 := (hx.2.trans (Real.rpow_le_rpow_of_exponent_le h1
      (show (0.0000005:ℝ) ≤ 0.565 by norm_num))).trans h.m_lower
    linarith only [h2,hr.1]
  · rw [← Real.rpow_two]
    exact hr.2.trans (h.m_upper.trans (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)))

theorem Ready.small (hx : Ready x) (h : Scale x D Q U) (hr : ValidR x U R)
    {c : ℕ} (hc : c ≤ 4*Q*D) :
    (c:ℝ) ≤ (x:ℝ)^2 ∧ (x:ℝ)^(0.0000005:ℝ)*c/R ≤ 1/2 := by
  have hq := h.q_pos
  have hd := h.d_pos
  have hp := h.x_pos
  have hsm : 16*(x:ℝ)^(0.0000005:ℝ) ≤ (x:ℝ)^(0.018:ℝ) := by
    calc
      _ ≤ (x:ℝ)^(0.0000005:ℝ) * (x:ℝ)^(0.0000005:ℝ) :=
        mul_le_mul_of_nonneg_right hx.2 (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add hp]
        exact Real.rpow_le_rpow_of_exponent_le (one_x h) (by norm_num)
  have hc' : (c:ℝ) ≤ 4*(Q:ℝ)*D := by exact_mod_cast hc
  have hprod : 4*((x:ℝ)^(0.0000005:ℝ)*c) ≤ M x U := by
    calc
      _ ≤ 4*((x:ℝ)^(0.0000005:ℝ)*(4*(Q:ℝ)*D)) := by gcongr
      _ = 16*(x:ℝ)^(0.0000005:ℝ)*((Q:ℝ)*D) := by ring
      _ ≤ _ := (le_div_iff₀ (by positivity)).mp (hsm.trans h.mdq)
  obtain ⟨hl,hu⟩ := hx.r_bounds h hr
  have h0 : 0 < R := zero_lt_one.trans_le hl
  constructor
  · have hbig := mul_le_mul_of_nonneg_right hx.2 (Nat.cast_nonneg (α := ℝ) c)
    linarith only [hbig,hprod,hr.1,hu,Nat.cast_nonneg (α := ℝ) c]
  · rw [div_le_iff₀ h0]
    linarith only [hprod,hr.1]

theorem Ready.full (hx : Ready x) (h : Scale x D Q U) (hr : ValidR x U R)
    {c : ℕ} (hc : c ≤ 8*Q*D^2) :
    (c:ℝ) ≤ (x:ℝ)^2 ∧ (x:ℝ)^(0.0000005:ℝ)*c/R ≤ L x * B x D Q U := by
  have hp := h.x_pos
  have hm := h.m_pos
  have hb := h.b_pos
  have hl : 0 < L x := Real.rpow_pos_of_pos hp _
  have hc' : (c:ℝ) ≤ 8*(Q:ℝ)*D^2 := by exact_mod_cast hc
  have h0 : 0 < R := zero_lt_one.trans_le (hx.r_bounds h hr).1
  constructor
  · calc
      _ ≤ (x:ℝ)^(0.0000005:ℝ)*((x:ℝ)^(0.698:ℝ)) := by
        rw [mul_assoc] at hc'
        exact hc'.trans (mul_le_mul ((by norm_num : (8:ℝ) ≤ 16).trans hx.2)
          h.qdd (by positivity) (by positivity))
      _ ≤ _ := by
        rw [← Real.rpow_add hp, ← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_le (one_x h) (by norm_num)
  · have hbig : 16*(x:ℝ)^(0.0000005:ℝ) ≤ L x := by
      have ha := mul_le_mul_of_nonneg_right hx.2
        (Real.rpow_pos_of_pos hp (0.0000005:ℝ)).le
      rw [← Real.rpow_add hp, show (0.0000005:ℝ)+0.0000005 = 0.000001 by norm_num] at ha
      exact ha
    rw [div_le_iff₀ h0]
    calc
      _ ≤ (x:ℝ)^(0.0000005:ℝ) * (8*(Q:ℝ)*D^2) := by gcongr
      _ = 16 * (x:ℝ)^(0.0000005:ℝ) * B x D Q U * (M x U / 2) := by
        unfold B
        field_simp
        ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hbig hb.le) hr.1
        (by positivity) (by positivity)

theorem q_pos {q : ℕ} (h : Scale x D Q U) (hq : q ∈ qset x Q) : 0 < q :=
  h.hq.trans_le (mem_Ico.mp (mem_filter.mp hq).1).1

theorem qst_bound {q s t : ℕ} (hq : q ∈ qset x Q) (hs : s ∈ sset x D)
    (ht : t ∈ sset x D) : q*s*t ≤ 8*Q*D^2 := by
  have h₁ := (mem_Ico.mp (mem_filter.mp hq).1).2.le
  have h₂ := (mem_Ico.mp (mem_filter.mp hs).1).2.le
  have h₃ := (mem_Ico.mp (mem_filter.mp ht).1).2.le
  exact (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃).trans_eq (by ring)

private theorem qs_bound {q s : ℕ} (hq : q ∈ qset x Q) (hs : s ∈ sset x D) :
    q*s ≤ 4*Q*D := by
  have h₁ := (mem_Ico.mp (mem_filter.mp hq).1).2.le
  have h₂ := (mem_Ico.mp (mem_filter.mp hs).1).2.le
  exact (Nat.mul_le_mul h₁ h₂).trans_eq (by ring)

theorem Ready.error (hx : Ready x) (h : Scale x D Q U) (hr : ValidR x U R)
    {q s t n y f : ℕ} (hq : q ∈ qset x Q) (hs : s ∈ sset x D) (ht : t ∈ sset x D)
    (he : n = y + q*f) (hn : n.Coprime (q*s)) (hy : y.Coprime (q*t)) :
    ‖corr x q s t n y R - (both R (2*x) q s t n y - centre R (q*s*t))‖ ≤
      3*(x:ℝ)^(-20:ℝ) := by
  obtain ⟨hr1,hru⟩ := hx.r_bounds h hr
  have hq0 := q_pos h hq
  have hs0 := (mem_filter.mp hs).2.1.pos
  have ht0 := (mem_filter.mp ht).2.1.pos
  have hqs := qs_bound hq hs
  have hqt := qs_bound hq ht
  have aux {c n : ℕ} (hc : 0 < c) (hc' : c ≤ 4*Q*D) (hn' : n.Coprime c) :
      ‖side R (2*x) c n - centre R c‖ ≤ (x:ℝ)^(-20:ℝ) := by
    obtain ⟨hc2, hj⟩ := hx.small h hr hc'
    exact hx.1.side_bound hc hn' hr1 hru hc2 hj
  exact centre_error hs0 ht0 he hn hy (aux (by positivity) hqs hn)
    (aux (by positivity) hqt hy)
    (aux hq0 ((Nat.le_mul_of_pos_right q hs0).trans hqs) hn.symm.coprime_mul_right.symm)

theorem error_absorb (h : Scale x D Q U) :
    4*(x:ℝ)^(-20:ℝ) ≤ (x:ℝ)^(-15:ℝ) ∧ (x:ℝ)^(-15:ℝ) ≤ 1 := by
  constructor
  · have hl : (4:ℝ) ≤ (x:ℝ)^(5:ℝ) := by
      have h2 : (2:ℝ) ≤ x := by exact_mod_cast h.hx
      calc
        (4:ℝ) ≤ (2:ℝ)^(5:ℝ) := by norm_num
        _ ≤ _ := Real.rpow_le_rpow (by norm_num) h2 (by norm_num)
    refine (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (x:ℝ)^(-20:ℝ))).trans_eq ?_
    rw [← Real.rpow_add h.x_pos]
    norm_num
  · simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le (one_x h) (show (-15:ℝ) ≤ 0 by norm_num)

end
end Tri.Corr

end

/- TriCorr -/
section

/-! First Poisson expansion. For distinct primes, the constant coefficient
of the simultaneous residue cancels the centering terms. For a repeated
prime and a nonzero short difference, the simultaneous residue is absent. -/

namespace Tri
open Finset Filter

theorem corr_expansion :
    ∀ᶠ x : ℕ in atTop, ∀ {D Q U q s t n y f m₀ : ℕ} {R : ℝ},
      Scale x D Q U → ValidR x U R →
      q ∈ qset x Q → s ∈ sset x D → t ∈ sset x D → s ≠ t →
      n = y + q*f → n.Coprime (q*s) → y.Coprime (q*t) →
      Nat.ModEq (q*s) (m₀*n) (2*x) → Nat.ModEq (q*t) (m₀*y) (2*x) →
      ‖corr x q s t n y R - ((R / ((q:ℝ)*s*t) : ℝ) : ℂ) *
        ∑ h ∈ modes x D Q U, Wh ((h:ℝ)*R/((q:ℝ)*s*t)) *
          Slope.e ((h:ℝ)*m₀/((q:ℝ)*s*t))‖ ≤ (x:ℝ)^(-15:ℝ) := by
  filter_upwards [Corr.eventually_ready] with x hx
  intro D Q U q s t n y f m₀ R h hr hq hs ht hne he hn hy ha hb
  have hq0 := Corr.q_pos h hq
  have hs' := (mem_filter.mp hs).2.1
  have ht' := (mem_filter.mp ht).2.1
  have hst := (Nat.coprime_primes hs' ht').mpr hne
  have hfull := hx.full h hr (Corr.qst_bound hq hs ht)
  have hR := hx.r_bounds h hr
  have hc := hx.1 (q*s*t) m₀ R (L x * B x D Q U)
    (Nat.mul_pos (Nat.mul_pos hq0 hs'.pos) ht'.pos) hR.1 hR.2 hfull.1 hfull.2
  have herr := hx.error h hr hq hs ht he hn hy
  rw [Corr.both_eq R hst hn hy ha hb] at herr
  have htot := norm_add_le_of_le herr hc
  rw [show ∀ u a b v : ℂ, u - (a - b) + (a - (b + v)) = u - v by
    intros; abel, show ∀ e : ℝ, 3*e+e = 4*e by intro; ring] at htot
  simpa only [Corr.wave, Nat.cast_mul, modes] using htot.trans (Corr.error_absorb h).1

theorem corr_same :
    ∀ᶠ x : ℕ in atTop, ∀ {D Q U q s n y f : ℕ} {R : ℝ},
      Scale x D Q U → ValidR x U R →
      q ∈ qset x Q → s ∈ sset x D → n = y + q*f → 0 < f → f < s →
      ‖corr x q s s n y R‖ ≤ 4*R/((q:ℝ)*s^2) + 1 := by
  filter_upwards [Corr.eventually_ready] with x hx
  intro D Q U q s n y f R h hr hq hs he hf hfs
  have hR := zero_lt_one.trans_le (hx.r_bounds h hr).1
  have hnn : 0 ≤ 4*R/((q:ℝ)*s^2) + 1 := by positivity
  by_cases hn : n.Coprime (q*s)
  · by_cases hy : y.Coprime (q*s)
    · have hs' := (mem_filter.mp hs).2.2
      have herr := hx.error h hr hq hs hs he hn hy
      rw [Corr.both_zero R (Corr.q_pos h hq) hs' he hf hfs, zero_sub, sub_neg_eq_add] at herr
      have hctr : ‖Corr.centre R (q*s*s)‖ ≤ 4*R/((q:ℝ)*s^2) := by
        rw [Corr.centre, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity), Nat.cast_mul, Nat.cast_mul, mul_assoc (q:ℝ), ← sq]
        rw [mul_comm (4:ℝ), mul_div_right_comm]
        exact mul_le_mul_of_nonneg_left ((Wh_norm_le _).trans (by norm_num)) (by positivity)
      have ht := norm_sub_le_of_le herr hctr
      rw [add_sub_cancel_right] at ht
      refine ht.trans ?_
      have hsum := (Corr.error_absorb h).1.trans (Corr.error_absorb h).2
      linarith only [hsum, show (0:ℝ) ≤ (x:ℝ)^(-20:ℝ) by positivity]
    · simpa [corr, row, hy] using hnn
  · simpa [corr, row, hn] using hnn

end Tri

end
