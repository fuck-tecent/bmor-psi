import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part013
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part017
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part015
import Mathlib.NumberTheory.Harmonic.Bounds

section

/-!
Integer reciprocity for the two incomplete inverse phases in the moving
Goldbach rectangle. The moduli and the shift need not be prime.
-/

noncomputable section
namespace WangS1.Phase
open Goldbach.Dyadic2k.HighModulus
open scoped ComplexConjugate

theorem exp_add (x y : ℝ) :
    crossCuspExp (x+y) = crossCuspExp x * crossCuspExp y := by
  simp only [crossCuspExp, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem exp_int (a : ℤ) : crossCuspExp a = 1 := by
  rw [crossCuspExp, Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]

theorem exp_norm (x : ℝ) : ‖crossCuspExp x‖ = 1 := by
  rw [crossCuspExp, show 2 * (Real.pi:ℂ) * Complex.I * (x:ℂ) =
    (((2*Real.pi*x:ℝ):ℂ) * Complex.I) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem exp_neg (x : ℝ) : crossCuspExp (-x) = conj (crossCuspExp x) := by
  unfold crossCuspExp
  rw [← Complex.exp_conj]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  congr 1
  ring

theorem phase_neg {m : ℕ} (hm : 0 < m) (a : ℤ) (x : ℕ) :
    dispersionInversePhase m (-a) x = conj (dispersionInversePhase m a x) := by
  let : NeZero m := ⟨hm.ne'⟩
  simp only [dispersionInversePhase_eq_crossCuspExp, Int.cast_neg,
    neg_mul, neg_div, exp_neg]

theorem phase_norm {m : ℕ} (hm : 0 < m) (a : ℤ) (x : ℕ) :
    ‖dispersionInversePhase m a x‖ = 1 := by
  let : NeZero m := ⟨hm.ne'⟩
  rw [dispersionInversePhase_eq_crossCuspExp, exp_norm]

def inv (m t : ℕ) : ℤ := if h : m = 0 then 0 else
  let : NeZero m := ⟨h⟩
  (((t : ZMod m)⁻¹).val:ℤ)

theorem inv_eq (m t : ℕ) [NeZero m] : inv m t = (((t : ZMod m)⁻¹).val:ℤ) := by
  simp only [inv, dite_eq_right (NeZero.ne m)]

theorem inv_cast (m t : ℕ) [NeZero m] : ((inv m t):ZMod m) = (t:ZMod m)⁻¹ := by
  rw [inv_eq, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem inv_dvd {m t : ℕ} (hm : 0 < m) (ht : t.Coprime m) :
    (m:ℤ) ∣ (t:ℤ)*inv m t - 1 := by
  let : NeZero m := ⟨hm.ne'⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, inv_cast,
    ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime t m).mpr ht), sub_self]

theorem bezout {m x : ℕ} (hm : 0 < m) (hx : 0 < x) (hc : x.Coprime m) :
    ∃ k : ℤ, (x:ℤ)*inv m x + (m:ℤ)*inv x m - 1 = (m:ℤ)*x*k := by
  let D := (x:ℤ)*inv m x + (m:ℤ)*inv x m - 1
  have hd : (m:ℤ) ∣ D := by
    rw [show D = (x:ℤ)*inv m x - 1 + (m:ℤ)*inv x m by unfold D; ring]
    exact dvd_add (inv_dvd hm hc) (dvd_mul_right _ _)
  have he : (x:ℤ) ∣ D := by
    rw [show D = (m:ℤ)*inv x m - 1 + (x:ℤ)*inv m x by unfold D; ring]
    exact dvd_add (inv_dvd hx hc.symm) (dvd_mul_right _ _)
  have ht := Int.natCast_dvd.mpr (hc.symm.mul_dvd_of_dvd_of_dvd
    (Int.natCast_dvd.mp hd) (Int.natCast_dvd.mp he))
  rw [Nat.cast_mul] at ht
  exact ht

theorem reciprocity {m x : ℕ} (hm : 0 < m) (hx : 0 < x) (hc : x.Coprime m)
    (a : ℤ) :
    dispersionInversePhase m a x =
      dispersionInversePhase x (-a) m * crossCuspExp ((a:ℝ)/(m*x)) := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero x := ⟨hx.ne'⟩
  obtain ⟨k,hk⟩ := bezout hm hx hc
  have hkr : (x:ℝ)*(inv m x : ℝ) + (m:ℝ)*(inv x m:ℝ) - 1 = (m:ℝ)*x*k := by
    exact_mod_cast hk
  have hr : (a:ℝ)*(inv m x:ℝ)/m =
      ((-a:ℤ):ℝ)*(inv x m:ℝ)/x + (a:ℝ)/(m*x) + ((a*k:ℤ):ℝ) := by
    push_cast
    field_simp
    linear_combination (a:ℝ) * hkr
  rw [dispersionInversePhase_eq_crossCuspExp, dispersionInversePhase_eq_crossCuspExp]
  simp only [inv_eq, Int.cast_natCast] at hr
  rw [hr, exp_add, exp_int, mul_one, exp_add]

theorem absorb_inv {m c t : ℕ} (hm : 0 < m) (hc : c.Coprime m) (ht : t.Coprime m)
    (a : ℤ) :
    dispersionInversePhase m a (c*t) =
      dispersionInversePhase m (a*inv m t) c := by
  let : NeZero m := ⟨hm.ne'⟩
  rw [dispersionInversePhase_of_neZero, dispersionInversePhase_of_neZero,
    Int.cast_mul, inv_cast, Nat.cast_mul]
  have hc' := (ZMod.isUnit_iff_coprime c m).mpr hc
  have ht' := (ZMod.isUnit_iff_coprime t m).mpr ht
  have hi : ((c:ZMod m)*t)⁻¹ = (t:ZMod m)⁻¹ * (c:ZMod m)⁻¹ := by
    calc
      _ = ((c:ZMod m)*t)⁻¹ * (((c:ZMod m)*t) * ((t:ZMod m)⁻¹ * (c:ZMod m)⁻¹)) := by
        rw [mul_assoc (c:ZMod m), ← mul_assoc (t:ZMod m),
          ZMod.mul_inv_of_unit _ ht', one_mul, ZMod.mul_inv_of_unit _ hc', mul_one]
      _ = _ := by rw [← mul_assoc, ZMod.inv_mul_of_unit _ (hc'.mul ht'), one_mul]
  rw [hi, mul_assoc]

def freq (n r s t v : ℕ) (h j : ℤ) : ℤ :=
  dispersionSignedFrequency 1 1 r s (h * inv (n*r) t) (j * inv (n*s) v)

/-- Cross restrictions such as t coprime to s are unnecessary here. -/
theorem freq_dvd {n r s t v : ℕ} (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (ht : t.Coprime (n*r)) (hv : v.Coprime (n*s)) (h j : ℤ) :
    ((n*r.lcm s : ℕ) : ℤ) ∣
      freq n r s t v h j * t * v - dispersionSignedFrequency t v r s h j := by
  have hg : ((r.gcd s : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_left s hr).ne'
  obtain ⟨a,ha⟩ := inv_dvd (Nat.mul_pos hn hr) ht
  obtain ⟨b,hb⟩ := inv_dvd (Nat.mul_pos hn hs) hv
  refine ⟨h * v * a - j * t * b, ?_⟩
  apply mul_right_cancel₀ hg
  have hL : ((n*r.lcm s : ℕ) : ℤ) * ↑(r.gcd s) = (n:ℤ) * r * s := by
    rw [← Nat.cast_mul, mul_assoc, Nat.lcm_mul_gcd]
    push_cast
    ring
  rw [sub_mul, mul_right_comm _ _ (↑(r.gcd s):ℤ), mul_right_comm _ _ (↑(r.gcd s):ℤ),
    freq, dispersionSignedFrequency_mul_gcd, dispersionSignedFrequency_mul_gcd,
    mul_right_comm _ _ (↑(r.gcd s):ℤ), hL]
  push_cast at ha hb ⊢
  linear_combination (h * (v:ℤ) * s) * ha - (j * (t:ℤ) * r) * hb

theorem freq_gcd_dvd {n r s t v : ℕ} (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (ht : t.Coprime (n*r)) (hv : v.Coprime (n*s)) (A h j : ℤ) :
    (n*r.lcm s).gcd (A * freq n r s t v h j).natAbs ∣
      (n*r.lcm s).gcd (A * dispersionSignedFrequency t v r s h j).natAbs := by
  let D := n*r.lcm s
  let K := freq n r s t v h j
  let z := dispersionSignedFrequency t v r s h j
  let g := D.gcd (A*K).natAbs
  have hg : g ∣ D := Nat.gcd_dvd_left _ _
  have hg' : (g:ℤ) ∣ A*K := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  refine Nat.dvd_gcd hg (Int.natCast_dvd.mp ?_)
  have hz : (g:ℤ) ∣ K*t*v-z := dvd_trans (Int.natCast_dvd_natCast.mpr hg)
    (freq_dvd hn hr hs ht hv h j)
  rw [show A * dispersionSignedFrequency t v r s h j =
    A*K*(t*v:ℤ) - A*(K*t*v-z) by unfold z; ring]
  exact dvd_sub (dvd_mul_of_dvd_left hg' _) (dvd_mul_of_dvd_right hz _)

def drift (A h j : ℤ) (n r s t v : ℕ) : ℝ :=
  ((A*h:ℤ):ℝ)/(t*(n*r)) + ((-A*j:ℤ):ℝ)/(v*(n*s))

theorem pair {c n r s t v : ℕ}
    (hc : 0 < c) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (ht : 0 < t) (hv : 0 < v) (hcop : c.Coprime (n*r.lcm s))
    (ht' : t.Coprime (n*r)) (hv' : v.Coprime (n*s)) (A h j : ℤ) :
    dispersionInversePhase (c*t) (A*h) (n*r) *
      conj (dispersionInversePhase (c*v) (A*j) (n*s)) =
      dispersionInversePhase (n*r.lcm s) (-A * freq n r s t v h j) c *
        crossCuspExp (drift A h j n r s t v / c) := by
  have hcr := hcop.coprime_dvd_right (Nat.mul_dvd_mul_left n (Nat.dvd_lcm_left r s))
  have hcs := hcop.coprime_dvd_right (Nat.mul_dvd_mul_left n (Nat.dvd_lcm_right r s))
  have hm := dispersionInversePhase_merge (n₂ := c) (r₁ := 1) (r₁' := 1)
    hn hr hs (by simpa) (-A) (h * inv (n*r) t) (j * inv (n*s) v)
  simp only [mul_one, neg_neg, ← mul_assoc] at hm
  have hphase : ((A*h:ℤ):ℝ) / ((↑(c*t:ℕ):ℝ)*↑(n*r:ℕ)) +
      ((-(A*j):ℤ):ℝ) / ((↑(c*v:ℕ):ℝ)*↑(n*s:ℕ)) =
        drift A h j n r s t v / c := by
    unfold drift
    push_cast
    field_simp
  rw [← phase_neg (Nat.mul_pos hc hv),
    reciprocity (Nat.mul_pos hc ht) (Nat.mul_pos hn hr)
      (Nat.coprime_mul_iff_left.mpr ⟨hcr,ht'⟩).symm,
    reciprocity (Nat.mul_pos hc hv) (Nat.mul_pos hn hs)
      (Nat.coprime_mul_iff_left.mpr ⟨hcs,hv'⟩).symm,
    absorb_inv (Nat.mul_pos hn hr) hcr ht', absorb_inv (Nat.mul_pos hn hs) hcs hv',
    neg_neg, ← neg_mul, mul_mul_mul_comm, ← exp_add, hphase, hm]
  rfl

end WangS1.Phase

end
end

section

/-! Completion of the reciprocal phase after a change of summation variable. -/

noncomputable section
namespace WangS1.Phase
open Finset Goldbach.Dyadic2k.HighModulus
open scoped ComplexConjugate

theorem exp_diff (x y : ℝ) :
    ‖crossCuspExp x - crossCuspExp y‖ ≤ 16 * |x-y| := by
  have ha : ‖crossCuspExp x - crossCuspExp y‖ = ‖crossCuspExp (x-y) - 1‖ := by
    rw [show crossCuspExp x - crossCuspExp y =
        (crossCuspExp (x-y)-1)*crossCuspExp y by
      rw [sub_mul, one_mul, ← exp_add, sub_add_cancel], norm_mul, exp_norm, mul_one]
  rw [ha]
  have hb : ‖2 * (Real.pi:ℂ) * Complex.I * ((x-y:ℝ):ℂ)‖ ≤ 8 * |x-y| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)
  by_cases h : 8*|x-y| ≤ 1
  · exact (Complex.norm_exp_sub_one_le (hb.trans h)).trans
      (by linarith only [hb])
  · have h' := norm_sub_le (crossCuspExp (x-y)) 1
    rw [exp_norm,norm_one] at h'
    linarith

theorem exp_step (z : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖crossCuspExp (z / n) - crossCuspExp (z / (n+1:ℕ))‖ ≤
      16 * |z| * ((n:ℝ)⁻¹ - ((n+1:ℕ):ℝ)⁻¹) := by
  refine (exp_diff _ _).trans ?_
  rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_sub, abs_mul, mul_assoc]
  have h := one_div_le_one_div_of_le (Nat.cast_pos (α := ℝ) |>.mpr hn)
    (Nat.cast_le (α := ℝ) |>.mpr (Nat.le_succ n))
  simp only [one_div] at h
  rw [abs_of_nonneg (sub_nonneg.mpr h)]

theorem weighted_prefix {C D : ℕ} (hC : 0 < C) (hCD : C ≤ D)
    {a : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u, C ≤ u → u ≤ D → ‖∑ i ∈ Ico C u, a i‖ ≤ B)
    (z : ℝ) :
    ‖∑ i ∈ Ico C D, a i * crossCuspExp (z/i)‖ ≤ B * (1 + 16 * |z| / C) := by
  have hmain (u : ℕ) (hu : C ≤ u) (huD : u ≤ D) :
      ‖(∑ i ∈ Ico C u, a i * crossCuspExp (z/i)) -
        (∑ i ∈ Ico C u, a i) * crossCuspExp (z/u)‖ ≤
        B * (16*|z| *((C:ℝ)⁻¹ - (u:ℝ)⁻¹)) := by
    induction u,hu using Nat.le_induction with
    | base => simp
    | succ u hu ih =>
      have hu' : u ≤ D := by omega
      have hp := mul_le_mul (h (u+1) (by omega) huD) (exp_step z (hC.trans_le hu))
        (norm_nonneg _) hB
      rw [← norm_mul, sum_Ico_succ_top hu] at hp
      rw [sum_Ico_succ_top hu, sum_Ico_succ_top hu]
      let F := ∑ i ∈ Ico C u, a i * crossCuspExp (z/i)
      let G := ∑ i ∈ Ico C u, a i
      let E := fun v : ℕ => crossCuspExp (z/v)
      change ‖F + a u * E u - (G + a u) * E (u+1)‖ ≤ _
      rw [show F + a u * E u - (G + a u) * E (u+1) =
        (F - G * E u) + (G + a u) * (E u - E (u+1)) by ring]
      refine (norm_add_le _ _).trans ((add_le_add (ih hu') hp).trans (le_of_eq ?_))
      ring
  let z' := (∑ i ∈ Ico C D, a i) * crossCuspExp (z/D)
  have hz' : ‖z'‖ ≤ B := by
    unfold z'
    rw [norm_mul, exp_norm, mul_one]
    exact h D hCD le_rfl
  have ht := hmain D hCD le_rfl
  refine (norm_le_norm_sub_add _ z').trans ?_
  refine (add_le_add ht hz').trans ?_
  have hn : 0 ≤ B * 16 * |z| * (D:ℝ)⁻¹ := by positivity
  rw [div_eq_mul_inv]
  linarith only [hn]

theorem weil_prefix {m a b : ℕ} (hm : 0 < m) (hb : b-a ≤ m) (D : ℤ) :
    ‖∑ v ∈ Ico a b, r5Inv m 1 D v‖ ≤ r5Weil m D := by
  simpa only [Nat.cast_one, neg_mul_neg, one_mul, r5Weil, Int.natAbs_neg] using
    r5_inv_le hm (Nat.coprime_one_left m) 1 (-D) hb

theorem four_intervals {m a b : ℕ} (hm : 0 < m) (hb : b-a ≤ 4*m) (D : ℤ) :
    ‖∑ v ∈ Ico a b, r5Inv m 1 D v‖ ≤ 4 * r5Weil m D := by
  by_cases h : b ≤ a
  · rw [Ico_eq_empty_of_le h, sum_empty, norm_zero]
    exact mul_nonneg (by norm_num) (r5_weil_nn _ _)
  let x := min (a+m) b
  let y := min (x+m) b
  let z := min (y+m) b
  have hx : a ≤ x := by unfold x; omega
  have hy : x ≤ y := by unfold y x; omega
  have hz : y ≤ z := by unfold z y; omega
  have hb' : z ≤ b := min_le_right _ _
  rw [← sum_Ico_consecutive _ (hx.trans (hy.trans hz)) hb',
    ← sum_Ico_consecutive _ (hx.trans hy) hz, ← sum_Ico_consecutive _ hx hy]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (weil_prefix hm (by unfold x; omega) D)
      (weil_prefix hm (by unfold y; omega) D))) (weil_prefix hm (by unfold z; omega) D)))
    (weil_prefix hm (by unfold z y x; omega) D)).trans ?_
  exact le_of_eq (by ring)

theorem eight_intervals {m a b : ℕ} (hm : 0 < m) (hb : b-a ≤ 8*m) (D : ℤ) :
    ‖∑ v ∈ Ico a b, r5Inv m 1 D v‖ ≤ 8 * r5Weil m D := by
  by_cases h : b ≤ a
  · rw [Ico_eq_empty_of_le h, sum_empty, norm_zero]
    exact mul_nonneg (by norm_num) (r5_weil_nn _ _)
  let x := min (a+4*m) b
  have hx : a ≤ x := by unfold x; omega
  rw [← sum_Ico_consecutive _ hx (min_le_right _ _)]
  exact (norm_add_le _ _).trans ((add_le_add (four_intervals hm (by unfold x; omega) D)
    (four_intervals hm (by unfold x; omega) D)).trans (le_of_eq (by ring)))

theorem complete {m C D : ℕ} (hm : 0 < m) (hC : 0 < C) (hD : D-C ≤ 8*m)
    (a : ℤ) (z : ℝ) :
    ‖∑ c ∈ (Ico C D).filter (fun c => c.Coprime m),
      dispersionInversePhase m a c * crossCuspExp (z/c)‖ ≤
      r5Weil m a * (8 * (1 + 16 * |z| / C)) := by
  rw [sum_filter]
  have hf : (∑ c ∈ Ico C D, if c.Coprime m then
      dispersionInversePhase m a c * crossCuspExp (z/c) else 0) =
      ∑ c ∈ Ico C D, r5Inv m 1 a c * crossCuspExp (z/c) := by
    refine sum_congr rfl fun i _ => ?_
    simp only [r5Inv, one_mul, ite_mul, zero_mul]
  rw [hf]
  by_cases hd : D ≤ C
  · rw [Ico_eq_empty_of_le hd,sum_empty,norm_zero]
    exact mul_nonneg (r5_weil_nn _ _) (by positivity)
  rw [← mul_assoc, mul_comm (r5Weil m a)]
  have h : ∀ u, C ≤ u → u ≤ D → ‖∑ i ∈ Ico C u, r5Inv m 1 a i‖ ≤ 8 * r5Weil m a :=
    fun _ _ hu => eight_intervals hm (by omega) a
  exact weighted_prefix hC (le_of_not_ge hd) (mul_nonneg (by norm_num) (r5_weil_nn _ _)) h z

theorem pair_bound {n r s t v C D : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (ht : 0 < t) (hv : 0 < v)
    (ht' : t.Coprime (n*r)) (hv' : v.Coprime (n*s))
    (hC : 0 < C) (hD : D-C ≤ 8*(n*r.lcm s)) (A h j : ℤ) :
    ‖∑ c ∈ (Ico C D).filter (fun c => c.Coprime (n*r.lcm s)),
      dispersionInversePhase (c*t) (A*h) (n*r) *
        conj (dispersionInversePhase (c*v) (A*j) (n*s))‖ ≤
      r5Weil (n*r.lcm s) (A * dispersionSignedFrequency t v r s h j) *
        (8 * (1 + 16 * |drift A h j n r s t v| / C)) := by
  have hm := Nat.mul_pos hn (Nat.lcm_pos hr hs)
  have hg : (n*r.lcm s).gcd (-A * freq n r s t v h j).natAbs ≤
      (n*r.lcm s).gcd (A * dispersionSignedFrequency t v r s h j).natAbs := by
    rw [neg_mul, Int.natAbs_neg]
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm)
      (freq_gcd_dvd hn hr hs ht' hv' _ _ _)
  have hw : r5Weil (n*r.lcm s) (-A * freq n r s t v h j) ≤
      r5Weil (n*r.lcm s) (A * dispersionSignedFrequency t v r s h j) := by
    have hl := Real.log_natCast_nonneg (n*r.lcm s)
    unfold r5Weil
    gcongr
  let E := (Ico C D).filter fun c => c.Coprime (n*r.lcm s)
  have hf (c : ℕ) (hc : c ∈ E) :=
    pair (hC.trans_le (mem_Ico.mp (mem_filter.mp hc).1).1)
      hn hr hs ht hv (mem_filter.mp hc).2 ht' hv' A h j
  rw [sum_congr (rfl : E = E) hf]
  exact (complete hm hC hD _ _).trans (mul_le_mul_of_nonneg_right hw (by positivity))

end WangS1.Phase

end
end

section

/-! Divisor counting for the mixed reciprocal sums. The signed frequencies and
the divisor envelope are from Dyadic2kLitHighModulusGhClosure, Part 013. -/

noncomputable section
namespace WangS1.Phase
open Finset Goldbach.Dyadic2k.HighModulus

theorem signed_iff {B : ℕ} {h : ℤ} :
    h ∈ r3SignedFrequencies B ↔ h ≠ 0 ∧ h.natAbs ≤ B := by
  simp only [r3SignedFrequencies, mem_erase, mem_Icc]
  omega

theorem signed_mult {d B : ℕ} (hd : 0 < d) :
    ((r3SignedFrequencies B).filter fun h => d ∣ h.natAbs).card ≤ 2 * (B/d) := by
  rw [← r3_card_freq]
  have hq (h : ℤ) (hh : d ∣ h.natAbs) : h / (d:ℤ) * d = h :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr hh)
  refine card_le_card_of_injOn (fun h : ℤ => h / (d:ℤ)) ?_ ?_
  · intro h hh
    obtain ⟨hs,he⟩ := mem_filter.mp hh
    obtain ⟨hx,hB⟩ := signed_iff.mp hs
    refine signed_iff.mpr ⟨fun h0 => hx ((hq h he).symm.trans (by change h / (d:ℤ) = 0 at h0; rw [h0, zero_mul])),
      (Nat.le_div_iff_mul_le hd).mpr ?_⟩
    rw [← hq h he, Int.natAbs_mul, Int.natAbs_natCast] at hB
    exact hB
  · intro h hh j hj he
    exact (hq h (mem_filter.mp hh).2).symm.trans
      ((congrArg (fun x : ℤ => x * d) he).trans (hq j (mem_filter.mp hj).2))

theorem signed_progression {d B : ℕ} (hd : 0 < d) {S : Finset ℤ}
    (hS : S ⊆ r3SignedFrequencies B)
    (hmod : ∀ h ∈ S, ∀ j ∈ S, d ∣ (h-j).natAbs) :
    S.card ≤ 2*(2*B/d) + 1 := by
  obtain hs | ⟨j,hj⟩ := S.eq_empty_or_nonempty
  · simp [hs]
  let k : ℤ := ↑(2*B/d)
  have he : 2*(2*B/d)+1 = (Icc (-k) k).card := by
    rw [Int.card_Icc]
    unfold k
    omega
  rw [he]
  have hq (h : ℤ) (hh : h ∈ S) : (h-j) / (d:ℤ) * d = h-j :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr (hmod h hh j hj))
  refine card_le_card_of_injOn (fun h : ℤ => (h-j) / (d:ℤ)) ?_ ?_
  · intro h hh
    have hb : (h-j).natAbs ≤ 2*B := by
      have h₁ := (signed_iff.mp (hS hh)).2
      have h₂ := (signed_iff.mp (hS hj)).2
      omega
    rw [← hq h hh, Int.natAbs_mul, Int.natAbs_natCast] at hb
    have := (Nat.le_div_iff_mul_le hd).mpr hb
    change (h-j)/(d:ℤ) ∈ Icc (-k) k
    apply mem_Icc.mpr
    unfold k
    omega
  · intro h hh i hi heq
    exact sub_left_inj.mp ((hq h hh).symm.trans
      ((congrArg (fun x : ℤ => x * d) heq).trans (hq i hi)))

theorem pos_mult {d B : ℕ} (hd : 0 < d) :
    ((Icc 1 B).filter fun h => d ∣ h).card ≤ B/d := by
  have hs : B/d = (Icc 1 (B/d)).card := by simp
  rw [hs]
  refine card_le_card_of_injOn (fun h : ℕ => h/d) ?_ ?_
  · intro i hi
    obtain ⟨hs,he⟩ := mem_filter.mp hi
    obtain ⟨hp,hb⟩ := mem_Icc.mp hs
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp he) hd, Nat.div_le_div_right hb⟩
  · intro h hh i hi heq
    exact (Nat.div_mul_cancel (mem_filter.mp hh).2).symm.trans
      ((congrArg (fun x : ℕ => x*d) heq).trans (Nat.div_mul_cancel (mem_filter.mp hi).2))

theorem gcd_sum {ι : Type*} {m X Y : ℕ} (hm : 0 < m) (hX : m ≤ X)
    (S : Finset ι) (a : ι → ℕ) (hY : ∀ d ∈ m.divisors, (S.filter fun i => d ∣ a i).card * d ≤ Y) :
    ∑ i ∈ S, m.gcd (a i) ≤ Y * r3Tau X := by
  calc
    _ ≤ ∑ i ∈ S, ∑ d ∈ m.divisors, if d ∣ a i then d else 0 := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter]
      exact single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
        (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left m (a i), hm.ne'⟩,
          Nat.gcd_dvd_right m (a i)⟩)
    _ = ∑ d ∈ m.divisors, ∑ i ∈ S, if d ∣ a i then d else 0 := sum_comm
    _ ≤ ∑ _ ∈ m.divisors, Y := by
      refine sum_le_sum fun d hd => ?_
      rw [← sum_filter, sum_const, smul_eq_mul]
      exact hY d hd
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left Y (r3Tau_bound hm hX)

theorem gcd_avg {m X Y : ℕ} (hm : 0 < m) (hX : m ≤ X)
    {S : Finset ℕ} (hS : S ⊆ Icc 1 Y) :
    ∑ i ∈ S, (m.gcd i : ℝ) ≤ (Y:ℝ) * r3Tau X := by
  have h : ∑ i ∈ Icc 1 Y, m.gcd i ≤ Y * r3Tau X := by
    refine gcd_sum hm hX _ id fun d hd => ?_
    exact (Nat.mul_le_mul_right d (pos_mult (B := Y) (Nat.pos_of_mem_divisors hd))).trans
      (Nat.div_mul_le_self _ _)
  exact_mod_cast (sum_le_sum_of_subset (f := fun i => m.gcd i) hS).trans h

theorem gcd_signed {m X : ℕ} (hm : 0 < m) (hX : m ≤ X) (B : ℕ) :
    ∑ h ∈ r3SignedFrequencies B, (m.gcd h.natAbs : ℝ) ≤ 2 * (B:ℝ) * r3Tau X := by
  suffices h : ∑ h ∈ r3SignedFrequencies B, m.gcd h.natAbs ≤ 2 * B * r3Tau X by
    exact_mod_cast h
  refine gcd_sum hm hX _ Int.natAbs fun d hd => ?_
  refine (Nat.mul_le_mul_right d (signed_mult (B := B) (Nat.pos_of_mem_divisors hd))).trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)

def linear (A C : ℕ) (h j : ℤ) := h * A - j * C

theorem dvd_linear_left {A C d : ℕ} {h j : ℤ} (hc : (d.gcd A).Coprime C)
    (hdiv : d ∣ (linear A C h j).natAbs) : d.gcd A ∣ j.natAbs := by
  apply hc.dvd_of_dvd_mul_right
  have hl : ((d.gcd A : ℕ) : ℤ) ∣ linear A C h j :=
    Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_left _ _) hdiv)
  have hr : ((d.gcd A : ℕ) : ℤ) ∣ h * (A:ℤ) :=
    dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) _
  have := Int.natCast_dvd.mp ((dvd_sub_right hr).mp hl)
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this

theorem dvd_linear_diff {A C d : ℕ} (hd : 0 < d) {h i j : ℤ}
    (hh : d ∣ (linear A C h j).natAbs) (hi : d ∣ (linear A C i j).natAbs) :
    (d / d.gcd A) ∣ (h-i).natAbs := by
  have he : linear A C h j - linear A C i j = (h-i)*A := by unfold linear; ring
  have hz := dvd_sub (Int.natCast_dvd.mpr hh) (Int.natCast_dvd.mpr hi)
  rw [he, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at hz
  have hg := Nat.gcd_pos_of_pos_left A hd
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_right hg
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left d A), mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right d A)]
  exact hz

theorem linear_count {A C d : ℕ} (hd : 0 < d) (hc : (d.gcd A).Coprime C) (B : ℕ) :
    (((r3SignedFrequencies B) ×ˢ (r3SignedFrequencies B)).filter
      fun p => d ∣ (linear A C p.2 p.1).natAbs).card * d ≤ 2 * B * (4*B+d) := by
  let g := d.gcd A
  let m := d / g
  let S := r3SignedFrequencies B
  let K := fun j h => d ∣ (linear A C h j).natAbs
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left d A)) hg
  have hdgm : g*m = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d A)
  have hm' : m ≤ d := Nat.div_le_self _ _
  have hrow (j : ℤ) : (S.filter (K j)).card ≤
      (if g ∣ j.natAbs then 2*(2*B/m)+1 else 0) := by
    by_cases hj : g ∣ j.natAbs
    · rw [ite_eq_left hj]
      exact signed_progression hm (filter_subset _ S) fun _ hh _ hi =>
        dvd_linear_diff hd (mem_filter.mp hh).2 (mem_filter.mp hi).2
    · rw [ite_eq_right hj, filter_eq_empty_iff.mpr (fun h _ he => hj (dvd_linear_left hc he)), card_empty]
  have hrow' : (((S ×ˢ S).filter fun p => K p.1 p.2).card) ≤
      2*(B/g) * (2*(2*B/m)+1) := by
    calc
      _ = ∑ j ∈ S, (S.filter (K j)).card := by
        simp only [card_eq_sum_ones, sum_filter, sum_product]
      _ ≤ ∑ j ∈ S, if g ∣ j.natAbs then 2*(2*B/m)+1 else 0 :=
        sum_le_sum fun j _ => hrow j
      _ ≤ _ := by
        rw [← sum_filter, sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (signed_mult hg)
  refine (Nat.mul_le_mul_right d hrow').trans ?_
  calc
    _ = 2 * ((B/g)*g) * (2 * ((2*B/m)*m) + m) := by
      rw [← hdgm]
      ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
      (Nat.add_le_add (by rw [show 4*B = 2*(2*B) by ring]
                          exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) hm')

theorem gcd_linear {A C u X : ℕ} (hu : 0 < u) (hX : u ≤ X) (hc : (u.gcd A).Coprime C) (B : ℕ) :
    ∑ j ∈ r3SignedFrequencies B, ∑ h ∈ r3SignedFrequencies B, (u.gcd (linear A C h j).natAbs : ℝ) ≤
      2 * (B:ℝ) * (4*B+u) * r3Tau X := by
  rw [← sum_product']
  suffices h : ∑ p ∈ (r3SignedFrequencies B) ×ˢ (r3SignedFrequencies B),
      u.gcd (linear A C p.2 p.1).natAbs ≤ 2 * B * (4*B+u) * r3Tau X by exact_mod_cast h
  refine gcd_sum hu hX _ (fun p : ℤ × ℤ => (linear A C p.2 p.1).natAbs) fun d hd => ?_
  have hdu := (Nat.mem_divisors.mp hd).1
  exact (linear_count (A := A) (C := C) (Nat.pos_of_mem_divisors hd)
    (hc.coprime_dvd_left (Nat.gcd_dvd_gcd_of_dvd_left A hdu)) B).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_of_dvd hu hdu) _))

end WangS1.Phase

end
end

section

/-! Gcd separation after the common factor u is extracted from both rows. -/
noncomputable section
namespace WangS1.Phase
open Finset Goldbach.Dyadic2k.HighModulus

def reduce (r s : ℕ) := r / r.gcd s

theorem reduce_right (r s : ℕ) : reduce r s * r.gcd s = r :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left r s)

theorem reduce_dvd (r s : ℕ) : reduce r s ∣ r := ⟨r.gcd s,(reduce_right r s).symm⟩

theorem reduce_pos {r : ℕ} (hr : 0 < r) (s : ℕ) : 0 < reduce r s :=
  Nat.pos_of_dvd_of_pos (reduce_dvd r s) hr

theorem reduce_coprime {r : ℕ} (hr : 0 < r) (s : ℕ) :
    (reduce r s).Coprime (reduce s r) := by
  unfold reduce
  rw [Nat.gcd_comm s r]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left s hr)

theorem lcm_eq {r : ℕ} (hr : 0 < r) (s : ℕ) :
    r.lcm s = r.gcd s * (reduce r s * reduce s r) := by
  apply mul_right_cancel₀ (Nat.gcd_pos_of_pos_left s hr).ne'
  rw [Nat.lcm_mul_gcd, show r.gcd s * (reduce r s * reduce s r) * r.gcd s =
    (reduce r s * r.gcd s) * (reduce s r * s.gcd r) by rw [Nat.gcd_comm s]; ring,
    reduce_right, reduce_right]

theorem frequency_eq {r : ℕ} (hr : 0 < r) (s t v : ℕ) (h j : ℤ) :
    dispersionSignedFrequency t v r s h j =
      linear (v * reduce s r) (t * reduce r s) h j := by
  have hg : ((r.gcd s : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_left s hr).ne'
  apply mul_right_cancel₀ hg
  rw [dispersionSignedFrequency_mul_gcd, linear, sub_mul, mul_assoc, mul_assoc j, ← Nat.cast_mul,
    ← Nat.cast_mul, mul_assoc v, mul_assoc t, reduce_right,
    Nat.gcd_comm r s, reduce_right]

theorem gcd_mul {m n a : ℕ} (hm : 0 < m) :
    m.gcd (n*a) ≤ m.gcd n * m.gcd a :=
  Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hm) (Nat.gcd_pos_of_pos_left _ hm))
    (gcd_mul_dvd_mul_gcd m n a)

theorem gcd_mul' {m n a : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (m*n).gcd a ≤ m.gcd a * n.gcd a := by
  rw [Nat.gcd_comm, Nat.gcd_comm m, Nat.gcd_comm n]
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ hm) (Nat.gcd_pos_of_pos_right _ hn))
    (gcd_mul_dvd_mul_gcd a m n)

theorem linear_factor {A C a : ℕ} {h j : ℤ} (ha : 0 < a) (hac : a ∣ C) (haA : a.Coprime A) :
    a.gcd (linear A C h j).natAbs ≤ a.gcd h.natAbs := by
  let q := a.gcd (linear A C h j).natAbs
  have hq : q ∣ a := Nat.gcd_dvd_left _ _
  have hA : q.Coprime A := haA.coprime_dvd_left hq
  refine Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ ha) (Nat.dvd_gcd hq (hA.dvd_of_dvd_mul_right ?_))
  have hf : (q:ℤ) ∣ linear A C h j := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hc : (q:ℤ) ∣ j * (C:ℤ) :=
    dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (dvd_trans hq hac)) _
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natCast_dvd.mp ((dvd_sub_left hc).mp hf)

def Wt (u r s t v : ℕ) (h j : ℤ) : ℕ :=
  u.gcd (dispersionSignedFrequency t v r s h j).natAbs +
  (reduce r s).gcd h.natAbs * (reduce s r).gcd j.natAbs

theorem gcd_reduced {u r s t v : ℕ} (hu : 0 < u) (hr : 0 < r) (hs : 0 < s)
    (hur : u ∣ r) (hus : u ∣ s) (hc : (r*s).Coprime (t*v)) (h j : ℤ) :
    (r.lcm s).gcd (dispersionSignedFrequency t v r s h j).natAbs * u ≤
      r.gcd s * (Wt u r s t v h j)^2 := by
  let a := reduce r s
  let b := reduce s r
  let K := dispersionSignedFrequency t v r s h j
  have ha : 0 < a := reduce_pos hr _
  have hb : 0 < b := reduce_pos hs _
  have hab : a.Coprime b := reduce_coprime hr _
  have hav : a.Coprime v :=
    ((Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hc).1).2).coprime_dvd_left (reduce_dvd _ _)
  have hbt : b.Coprime t :=
    ((Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hc).2).1).coprime_dvd_left (reduce_dvd _ _)
  have hka : a.gcd K.natAbs ≤ a.gcd h.natAbs := by
    unfold K
    rw [frequency_eq hr]
    exact linear_factor ha (dvd_mul_left _ _) (hav.mul_right hab)
  have hkb : b.gcd K.natAbs ≤ b.gcd j.natAbs := by
    have he : -K = linear (t*a) (v*b) j h := by
      unfold K
      rw [frequency_eq hr, linear, neg_sub]
      rfl
    rw [← Int.natAbs_neg K, he]
    exact linear_factor hb (dvd_mul_left _ _) (hbt.mul_right hab.symm)
  have hg := Nat.gcd_pos_of_pos_left s hr
  let G := r.gcd s
  let d := G / u
  have hdu : d*u = G := Nat.div_mul_cancel (Nat.dvd_gcd hur hus)
  have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd hg (Nat.dvd_gcd hur hus)) hu
  have hkg : G.gcd K.natAbs * u ≤ G * u.gcd K.natAbs := by
    have hi : G.gcd K.natAbs ≤ d * u.gcd K.natAbs := by
      nth_rw 1 [← hdu]
      exact (gcd_mul' hd hu).trans (Nat.mul_le_mul_right _ (Nat.gcd_le_left _ hd))
    exact (Nat.mul_le_mul_right _ hi).trans_eq (by rw [mul_right_comm d, hdu])
  calc
    _ ≤ (G.gcd K.natAbs * (a.gcd h.natAbs * b.gcd j.natAbs)) * u := by
      rw [lcm_eq hr]
      exact Nat.mul_le_mul_right u ((gcd_mul' hg (Nat.mul_pos ha hb)).trans
        (Nat.mul_le_mul_left _ ((gcd_mul' ha hb).trans (Nat.mul_le_mul hka hkb))))
    _ = (G.gcd K.natAbs * u) * (a.gcd h.natAbs * b.gcd j.natAbs) := by ring
    _ ≤ _ := by
      refine (Nat.mul_le_mul_right _ hkg).trans ?_
      rw [mul_assoc, sq]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _))


theorem gcd_scaled {u r s t v n X : ℕ} (hu : 0 < u) (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (hur : u ∣ r) (hus : u ∣ s) (hc : (r*s).Coprime (t*v)) (hX : X.Coprime (r*s))
    (f : ℕ) (h j : ℤ) :
    let K := dispersionSignedFrequency t v r s h j
    let A := X*f*K.natAbs
    let l := r.lcm s
    n*l * (n*l).gcd A * u ≤ n*r*s * (A.gcd n * l.gcd f * Wt u r s t v h j)^2 := by
  intro K A l
  have hl : 0 < l := Nat.lcm_pos hr hs
  have hXl : X.Coprime l := hX.coprime_dvd_right (Nat.lcm_dvd_mul r s)
  have hlf : l.gcd A ≤ l.gcd f * l.gcd K.natAbs := by
    unfold A
    rw [mul_assoc X, mul_comm X, hXl.gcd_mul_right_cancel_right]
    exact gcd_mul hl
  have hna : (n*l).gcd A ≤ A.gcd n * (l.gcd f * l.gcd K.natAbs) := by
    rw [Nat.gcd_comm A]
    exact (gcd_mul' hn hl).trans (Nat.mul_le_mul_left _ hlf)
  calc
    _ ≤ n*l * (A.gcd n * (l.gcd f * l.gcd K.natAbs)) * u :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hna)
    _ = n*l * (A.gcd n * l.gcd f) * (l.gcd K.natAbs * u) := by ring
    _ ≤ n*l * (A.gcd n * l.gcd f)^2 * (r.gcd s * (Wt u r s t v h j)^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))
        (gcd_reduced hu hr hs hur hus hc h j)
    _ = n * (l * r.gcd s) * (A.gcd n * l.gcd f * Wt u r s t v h j)^2 := by ring
    _ = _ := by unfold l; rw [Nat.lcm_mul_gcd, ← mul_assoc n]

theorem wt_sum {u r s t v X : ℕ} (hu : 0 < u) (hr : 0 < r) (hs : 0 < s)
    (hur : u ∣ r) (hc : (r*s).Coprime (t*v))
    (hrX : r ≤ X) (hsX : s ≤ X) (B : ℕ) :
    ∑ h ∈ r3SignedFrequencies B, ∑ j ∈ r3SignedFrequencies B, (Wt u r s t v h j : ℝ) ≤
      2 * (B:ℝ) * (4*B+u) * r3Tau X + (2*(B:ℝ)*r3Tau X)^2 := by
  let a := reduce r s
  let b := reduce s r
  have ha : 0 < a := reduce_pos hr _
  have hb : 0 < b := reduce_pos hs _
  have hab : a.Coprime b := reduce_coprime hr _
  obtain ⟨ht,hv⟩ := Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hc).1
  have hgv : (u.gcd (v * b)).Coprime (t * a) := by
    refine Nat.Coprime.mul_right ((ht.coprime_dvd_left hur).coprime_dvd_left (Nat.gcd_dvd_left _ _)) ?_
    exact (((hv.coprime_dvd_left (reduce_dvd r s)).mul_right hab).symm).coprime_dvd_left
      (Nat.gcd_dvd_right _ _)
  simp only [Wt, Nat.cast_add, Nat.cast_mul, sum_add_distrib]
  refine add_le_add ?_ ?_
  · simp only [frequency_eq hr]
    rw [sum_comm]
    exact gcd_linear hu ((Nat.le_of_dvd hr hur).trans hrX) hgv B
  · simp only [← mul_sum, ← sum_mul, sq]
    exact mul_le_mul (gcd_signed ha ((Nat.le_of_dvd hr (reduce_dvd _ _)).trans hrX) B)
      (gcd_signed hb ((Nat.le_of_dvd hs (reduce_dvd _ _)).trans hsX) B)
      (by positivity) (by positivity)

end WangS1.Phase

end
end

section

noncomputable section
namespace WangS1.Phase
open Finset Goldbach.Dyadic2k.HighModulus

def squareCost (H L N R T e F B : ℕ) (U M₀ : ℝ) :=
  (10:ℝ)^8 * (r3Tau (H^128):ℝ)^8 * (1+Real.log ((H^128:ℕ):ℝ))^4 *
    ((F:ℝ)*N^2*R^2*B*U + (1 + (L:ℝ)*e*F*B/(N^2*R^2))*M₀*Real.sqrt N*N*F*
      ((R:ℝ)*T)^2*B*(B+U))

def physCost (H M N Q D R W T d F k : ℕ) (U V δ Z : ℝ) :=
  120 * Real.log H * (U^2 * V^3 * (
    r5CSCost (4*N*W) d M ((R:ℝ)*T) ((Q:ℝ)*W) ((H:ℝ)/((M:ℝ)*N)) Z
      (Icc 1 F) (r4Band Q) (Ioc N (2*N)) (Icc W (2*W)) +
    r5TruncCost r5DispersionSchwartzTest k (r5LengthCap M Q D R) δ
      (Icc 1 F) (r4Band Q) (Ioc N (2*N)) (Icc W (2*W))
      (Icc R (2*R) ×ˢ Icc T (2*T))))

end WangS1.Phase

end
end

section

/-! A finite envelope for the pair sums in a dyadic rectangle. -/

noncomputable section
namespace WangS1.Phase
open Finset Goldbach.Dyadic2k.HighModulus
open scoped ComplexConjugate

structure Scene where
  A : ℕ
  N : ℕ
  R : ℕ
  T : ℕ
  W : ℕ
  F : ℕ
  B : ℕ
  Z : ℕ
  U : ℝ
  M : ℝ
  a0 : 0 < A
  n0 : 0 < N
  r0 : 0 < R
  t0 : 0 < T
  w0 : 0 < W
  m0 : 0 ≤ M
  u0 : 1 ≤ U
  cover : R ≤ 4*W*T
  inside : W*T ≤ 2*R
  z₁ : 2*N*(2*R*(2*R)) ≤ Z
  z₂ : 4*R*T ≤ Z
  z₃ : 4*B*R*T ≤ Z
  z₄ : A*F*(8*B*R*T) ≤ Z

namespace Scene

def row (x : Scene) (p : ℕ × ℕ) : Prop :=
  x.R ≤ p.1 ∧ p.1 ≤ 2*x.R ∧ x.T ≤ p.2 ∧ p.2 ≤ 2*x.T ∧
    x.A.Coprime p.1 ∧ p.1.Coprime p.2

def tagged (x : Scene) (u : ℕ) (p : ℕ × ℕ) : Prop :=
  x.row p ∧ u ∣ p.1 ∧ (p.1:ℝ)*(2*x.R) ≤ x.M^2 * u

def Ns (x : Scene) := Ioc x.N (2*x.N)
def Cs (x : Scene) := Ico (x.N*x.W) (4*(x.N*x.W)+1)
def Fs (x : Scene) := Icc 1 x.F
def Bs (x : Scene) := r3SignedFrequencies x.B

def tau (x : Scene) : ℝ := r3Tau x.Z

def scale (x : Scene) : ℝ :=
  (3+2*Real.log x.Z) * x.tau * Real.sqrt (2*x.N) * x.M

def weightBound (x : Scene) : ℝ :=
  2 * (x.B:ℝ) * (4*x.B+x.U) * x.tau + (2*(x.B:ℝ)*x.tau)^2

def mean (x : Scene) : ℝ := x.scale * (2*x.N*x.tau) * (x.F*x.tau) * x.weightBound

variable {x : Scene} {u n f : ℕ} {p q : ℕ × ℕ}

theorem tau_nn (x : Scene) : 0 ≤ x.tau := Nat.cast_nonneg _
theorem scale_nn (x : Scene) : 0 ≤ x.scale := by
  have := Real.log_natCast_nonneg x.Z
  have := x.tau_nn
  have := x.m0
  unfold scale
  positivity

theorem weightBound_nn (x : Scene) : 0 ≤ x.weightBound := by
  have := x.tau_nn
  have hu : 0 ≤ x.U := le_trans zero_le_one x.u0
  unfold weightBound
  positivity

theorem mean_nn (x : Scene) : 0 ≤ x.mean := by
  have := x.scale_nn
  have := x.tau_nn
  have := x.weightBound_nn
  unfold mean
  positivity

theorem posN (hn : n ∈ x.Ns) : 0 < n := x.n0.trans (mem_Ioc.mp hn).1
theorem upperN (hn : n ∈ x.Ns) : n ≤ 2*x.N := (mem_Ioc.mp hn).2
theorem posR (hp : x.row p) : 0 < p.1 := x.r0.trans_le hp.1
theorem posT (hp : x.row p) : 0 < p.2 := x.t0.trans_le hp.2.2.1

theorem RZ (x : Scene) : 2*x.R ≤ x.Z := by
  have := x.t0
  exact (show 2*x.R ≤ 4*x.R*x.T from (show 2*x.R ≤ 4*x.R by omega).trans
    (Nat.le_mul_of_pos_right _ x.t0)).trans x.z₂

theorem lcmZ (hp : x.row p) (hq : x.row q) : p.1.lcm q.1 ≤ x.Z :=
  (Nat.le_of_dvd (Nat.mul_pos (posR hp) (posR hq)) (Nat.lcm_dvd_mul _ _)).trans
    ((Nat.mul_le_mul hp.2.1 hq.2.1).trans
      ((Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) x.n0)).trans x.z₁))

theorem modZ (hn : n ∈ x.Ns) (hp : x.row p) (hq : x.row q) : n*(p.1.lcm q.1) ≤ x.Z :=
  (Nat.mul_le_mul (upperN hn) ((Nat.le_of_dvd (Nat.mul_pos (posR hp) (posR hq))
    (Nat.lcm_dvd_mul _ _)).trans (Nat.mul_le_mul hp.2.1 hq.2.1))).trans x.z₁

def K (p q : ℕ × ℕ) (h j : ℤ) : ℤ := dispersionSignedFrequency p.2 q.2 p.1 q.1 h j

theorem triple_bound {h : ℤ} (hh : h ∈ x.Bs) (hp : x.row p) (hq : x.row q) :
    (h * (p.1*q.2:ℕ)).natAbs ≤ 4*x.B*x.R*x.T := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact (Nat.mul_le_mul (signed_iff.mp hh).2 (Nat.mul_le_mul hp.2.1 hq.2.2.2.1)).trans_eq (by ring)

theorem Kbound {h j : ℤ} (hh : h ∈ x.Bs) (hj : j ∈ x.Bs) (hp : x.row p) (hq : x.row q) :
    (K p q h j).natAbs ≤ 8*x.B*x.R*x.T := by
  have hg := Nat.gcd_pos_of_pos_left q.1 (posR hp)
  refine (Nat.le_mul_of_pos_right _ hg).trans ?_
  unfold K
  rw [← Int.natAbs_natCast (p.1.gcd q.1), ← Int.natAbs_mul, dispersionSignedFrequency_mul_gcd,
    mul_comm q.2 q.1, mul_comm p.2 p.1]
  exact (Int.natAbs_sub_le _ _).trans
    ((Nat.add_le_add (triple_bound hh hq hq) (triple_bound hj hp hp)).trans_eq (by ring))

theorem sqrt_scaled {h j : ℤ} (hu : 0 < u) (hn : n ∈ x.Ns)
    (hp : x.tagged u p) (hq : x.tagged u q)
    (hc : (p.1*q.1).Coprime (p.2*q.2)) (f : ℕ) :
    let k := K p q h j
    let a := x.A*f*k.natAbs
    let l := p.1.lcm q.1
    Real.sqrt ((n*l).gcd a) * Real.sqrt (n*l:ℕ) ≤
      Real.sqrt (2*x.N) * x.M * (a.gcd n * (l.gcd f:ℝ) * Wt u p.1 q.1 p.2 q.2 h j) := by
  intro k a l
  have hsc : n*l * (n*l).gcd a * u ≤
      n*p.1*q.1 * (a.gcd n * l.gcd f * Wt u p.1 q.1 p.2 q.2 h j)^2 :=
    gcd_scaled hu (posR hp.1) (posR hq.1) (posN hn) hp.2.1 hq.2.1 hc
      (hp.1.2.2.2.2.1.mul_right hq.1.2.2.2.2.1) f h j
  let Y := (a.gcd n : ℝ)*l.gcd f*Wt u p.1 q.1 p.2 q.2 h j
  have hsc' : ((n*l:ℕ):ℝ) * (n*l).gcd a * u ≤ n*(p.1:ℝ)*q.1 * Y^2 := by
    unfold Y
    exact_mod_cast hsc
  have hN : (n:ℝ) ≤ 2*x.N := by exact_mod_cast upperN hn
  have hR : (p.1:ℝ)*q.1 ≤ x.M^2 * u :=
    (mul_le_mul_of_nonneg_left (show (q.1:ℝ) ≤ 2*x.R by exact_mod_cast hq.1.2.1)
      (Nat.cast_nonneg _)).trans hp.2.2
  have hm := x.m0
  rw [← Real.sqrt_mul (by positivity), mul_comm (↑((n*l).gcd a):ℝ)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < u by positivity)
  refine hsc'.trans ?_
  rw [mul_assoc (n:ℝ), mul_pow (Real.sqrt _ * x.M) _ _, mul_pow (Real.sqrt _) x.M, Real.sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hN hR (by positivity) (by positivity))
    (sq_nonneg Y)).trans_eq (by unfold Y; ring)

end Scene
end WangS1.Phase

end
end

section

/-! A diagonal pair is determined by a factorization of the signed product
j * r * t, after fixing one row p = (r,t) and one frequency j. -/
noncomputable section
namespace WangS1.Phase.Scene
open Finset Goldbach.Dyadic2k.HighModulus
variable {x : Scene} {p q : ℕ × ℕ} {h j : ℤ} {P : Finset (ℕ × ℕ)}

theorem K_zero (he : K p q h j = 0) :
    h * (q.2*q.1:ℕ) = j * (p.2*p.1:ℕ) := by
  have h0 : K p q h j * ↑(p.1.gcd q.1) = 0 := by rw [he, zero_mul]
  unfold K at h0
  rw [dispersionSignedFrequency_mul_gcd] at h0
  exact sub_eq_zero.mp h0

theorem diag_count (hj : j ∈ x.Bs) (hp : x.row p) (hP : ∀ q ∈ P, x.row q) :
    ((P ×ˢ x.Bs).filter fun z => K p z.1 z.2 j = 0).card ≤ (r3Tau x.Z)^2 := by
  let m := (j * (p.2*p.1:ℕ)).natAbs
  have hm : 0 < m := Int.natAbs_pos.mpr (mul_ne_zero (signed_iff.mp hj).1
    (by exact_mod_cast (Nat.mul_pos (posT hp) (posR hp)).ne'))
  have hmZ : m ≤ x.Z := by
    unfold m
    rw [mul_comm p.2 p.1]
    exact (triple_bound hj hp hp).trans x.z₃
  have hcard : (m.divisors ×ˢ m.divisors).card ≤ (r3Tau x.Z)^2 := by
    rw [card_product, sq]
    exact Nat.mul_le_mul (r3Tau_bound hm hmZ) (r3Tau_bound hm hmZ)
  refine le_trans (card_le_card_of_injOn (fun z : (ℕ × ℕ) × ℤ => z.1) ?_ ?_) hcard
  · rintro ⟨q,h⟩ hz
    have he := K_zero (mem_filter.mp hz).2
    have hd : q.2*q.1 ∣ m := by
      unfold m
      rw [← he, Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_left _ _
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left _ _) hd,hm.ne'⟩,
      Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_right _ _) hd,hm.ne'⟩⟩
  · rintro ⟨q,h⟩ hz ⟨r,i⟩ hy he
    change q = r at he
    subst r
    have hq := hP q (mem_product.mp (mem_filter.mp hz).1).1
    have hn : (↑(q.2*q.1:ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.mul_pos (posT hq) (posR hq)).ne'
    have heq : h = i := mul_right_cancel₀ hn
      ((K_zero (mem_filter.mp hz).2).trans (K_zero (mem_filter.mp hy).2).symm)
    exact Prod.ext rfl heq

def diagonal (x : Scene) (p q : ℕ × ℕ) (h j : ℤ) :=
  if K p q h j = 0 then 4*(x.N:ℝ)*x.W else 0

def diag (x : Scene) :=
  2*(x.B:ℝ)*x.tau^2 * (4*x.N*x.W) * x.N * x.F

theorem diag_nn (x : Scene) : 0 ≤ x.diag := by unfold diag; positivity
theorem diagonal_nn (x : Scene) (p q : ℕ × ℕ) (h j : ℤ) :
    0 ≤ x.diagonal p q h j := by unfold diagonal; split <;> positivity

theorem diag_j (hj : j ∈ x.Bs) (hp : x.row p) (hP : ∀ q ∈ P, x.row q) :
    ∑ q ∈ P, ∑ h ∈ x.Bs, x.diagonal p q h j ≤
      x.tau^2 * (4*x.N*x.W) := by
  unfold diagonal
  rw [← sum_product', ← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold tau
  exact_mod_cast diag_count hj hp hP

theorem diag_row (hp : x.row p) (hP : ∀ q ∈ P, x.row q) :
    ∑ q ∈ P, ∑ h ∈ x.Bs, ∑ j ∈ x.Bs, ∑ _ ∈ x.Fs, ∑ _ ∈ x.Ns, x.diagonal p q h j ≤ x.diag := by
  have hcardN : x.Ns.card = x.N := by simp [Ns, two_mul]
  have hcardF : x.Fs.card = x.F := by simp [Fs]
  have hcardB : x.Bs.card = 2*x.B := r3_card_freq _
  have hsum : ∑ q ∈ P, ∑ h ∈ x.Bs, ∑ j ∈ x.Bs, x.diagonal p q h j ≤
      2*(x.B:ℝ) * (x.tau^2 * (4*x.N*x.W)) := by
    calc
      _ = ∑ j ∈ x.Bs, ∑ q ∈ P, ∑ h ∈ x.Bs, x.diagonal p q h j := by
        rw [sum_comm (s := x.Bs) (t := P)]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ _ ∈ x.Bs, x.tau^2 * (4*x.N*x.W) :=
        sum_le_sum fun _ hj => diag_j hj hp hP
      _ = _ := by rw [sum_const,hcardB,nsmul_eq_mul]; push_cast; ring
  simp only [sum_const, hcardF, hcardN, nsmul_eq_mul, ← mul_sum]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg x.N))
    (Nat.cast_nonneg x.F)).trans_eq (by unfold diag; ring)

end WangS1.Phase.Scene

end
end

section

noncomputable section
namespace WangS1.Phase.Scene
open Finset Goldbach.Dyadic2k.HighModulus
open scoped ComplexConjugate

variable {x : Scene} {u n f : ℕ} {p q : ℕ × ℕ} {h j : ℤ}

def off (x : Scene) (p q : ℕ × ℕ) (h j : ℤ) (f n : ℕ) : ℝ :=
  if K p q h j = 0 then 0 else
    r5Weil (n*p.1.lcm q.1) (((x.A*f:ℕ):ℤ) * K p q h j)

theorem off_nn (x : Scene) (p q : ℕ × ℕ) (h j : ℤ) (f n : ℕ) :
    0 ≤ x.off p q h j f n := by
  unfold off
  split
  · exact le_rfl
  · exact r5_weil_nn _ _

theorem off_term (hu : 0 < u) (hn : n ∈ x.Ns)
    (hp : x.tagged u p) (hq : x.tagged u q)
    (hc : (p.1*q.1).Coprime (p.2*q.2)) (h j : ℤ) (f : ℕ) :
    let a := x.A*f*(K p q h j).natAbs
    let l := p.1.lcm q.1
    x.off p q h j f n ≤ x.scale *
      (a.gcd n * (l.gcd f:ℝ) * Wt u p.1 q.1 p.2 q.2 h j) := by
  intro a l
  have h0 := x.scale_nn
  unfold off
  split
  · positivity
  have hm : 0 < n*l := Nat.mul_pos (posN hn) (Nat.lcm_pos (posR hp.1) (posR hq.1))
  have hmZ := modZ hn hp.1 hq.1
  have hlog : Real.log (n*l:ℕ) ≤ Real.log x.Z :=
    Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hmZ)
  have ht : ((n*l).divisors.card:ℝ) ≤ x.tau := Nat.cast_le.mpr (r3Tau_bound hm hmZ)
  have hnZ := Real.log_natCast_nonneg x.Z
  have hnm := Real.log_natCast_nonneg (n*l)
  have hnn := x.tau_nn
  have hs := sqrt_scaled (h := h) (j := j) hu hn hp hq hc f
  rw [r5Weil, Int.natAbs_mul, Int.natAbs_natCast, mul_assoc _ (Real.sqrt _)]
  refine (mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog (by norm_num)))
    (mul_le_mul ht hs (by positivity) hnn) (by positivity) (by positivity)).trans_eq ?_
  unfold scale a l
  ring

theorem off_n (hu : 0 < u) (hf : f ∈ x.Fs) (hh : h ∈ x.Bs) (hj : j ∈ x.Bs)
    (hp : x.tagged u p) (hq : x.tagged u q)
    (hc : (p.1*q.1).Coprime (p.2*q.2)) :
    ∑ n ∈ x.Ns, x.off p q h j f n ≤
      x.scale * (2*x.N*x.tau) * ((p.1.lcm q.1).gcd f : ℝ) * Wt u p.1 q.1 p.2 q.2 h j := by
  have h0 := x.scale_nn
  have ht := x.tau_nn
  by_cases he : K p q h j = 0
  · simp only [off, ite_eq_left he, sum_const_zero]
    positivity
  let a := x.A*f*(K p q h j).natAbs
  have ha : 0 < a :=
    Nat.mul_pos (Nat.mul_pos x.a0 (mem_Icc.mp hf).1) (Int.natAbs_pos.mpr he)
  have ha' : a ≤ x.Z :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (mem_Icc.mp hf).2)
      (Kbound hh hj hp.1 hq.1)).trans x.z₄
  have hn : x.Ns ⊆ Icc 1 (2*x.N) := fun n hn => mem_Icc.mpr ⟨posN hn, upperN hn⟩
  have hs := gcd_avg ha ha' hn
  push_cast at hs
  refine (sum_le_sum fun n hn => off_term hu hn hp hq hc h j f).trans ?_
  rw [← mul_sum, ← sum_mul, ← sum_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) h0).trans_eq
      (by unfold tau; ring)

theorem off_f (hu : 0 < u) (hh : h ∈ x.Bs) (hj : j ∈ x.Bs)
    (hp : x.tagged u p) (hq : x.tagged u q)
    (hc : (p.1*q.1).Coprime (p.2*q.2)) :
    ∑ f ∈ x.Fs, ∑ n ∈ x.Ns, x.off p q h j f n ≤
      x.scale * (2*x.N*x.tau) * (x.F*x.tau) * Wt u p.1 q.1 p.2 q.2 h j := by
  have h0 := x.scale_nn
  have ht := x.tau_nn
  have hs := gcd_avg (Nat.lcm_pos (posR hp.1) (posR hq.1)) (lcmZ hp.1 hq.1)
    (show x.Fs ⊆ Icc 1 x.F from Subset.rfl)
  refine (sum_le_sum fun f hf => off_n hu hf hh hj hp hq hc).trans ?_
  rw [← sum_mul, ← mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)

theorem off_bound (hu : 0 < u) (hu' : (u:ℝ) ≤ x.U)
    (hp : x.tagged u p) (hq : x.tagged u q)
    (hc : (p.1*q.1).Coprime (p.2*q.2)) :
    ∑ h ∈ x.Bs, ∑ j ∈ x.Bs, ∑ f ∈ x.Fs, ∑ n ∈ x.Ns, x.off p q h j f n ≤ x.mean := by
  have h0 := x.scale_nn
  have ht := x.tau_nn
  have hs := wt_sum hu (posR hp.1) (posR hq.1) hp.2.1 hc
    (hp.1.2.1.trans x.RZ) (hq.1.2.1.trans x.RZ) x.B
  refine (sum_le_sum fun h hh => sum_le_sum fun j hj => off_f hu hh hj hp hq hc).trans ?_
  simp only [← mul_sum, mean]
  refine mul_le_mul_of_nonneg_left (hs.trans ?_) (by positivity)
  unfold weightBound tau
  gcongr

end WangS1.Phase.Scene

end
end

section

noncomputable section
namespace WangS1.Phase.Scene
open Finset Goldbach.Dyadic2k.HighModulus
open scoped ComplexConjugate

variable {x : Scene} {u n f : ℕ} {p q : ℕ × ℕ} {h j : ℤ}

def bump (x : Scene) : ℝ := 8*(1 + 128*x.A*x.F*x.B / ((x.N:ℝ)^2*x.R^2))

theorem bump_nn (x : Scene) : 0 ≤ x.bump := by unfold bump; positivity

theorem drift_piece (hn : n ∈ x.Ns) (hf : f ∈ x.Fs) (hh : h ∈ x.Bs) (hp : x.row p) :
    |((((x.A*f:ℕ):ℤ)*h:ℤ):ℝ) / (p.2*(n*(p.1:ℝ)))| / ((x.N*x.W:ℕ):ℝ) ≤
    4*x.A*x.F*x.B / ((x.N:ℝ)^2*x.R^2) := by
  rw [abs_div, abs_of_nonneg (show (0:ℝ) ≤ p.2*(n*(p.1:ℝ)) by positivity),
    div_div]
  have hN := x.n0
  have hT := x.t0
  have hW := x.w0
  have hR := x.r0
  have hn' := posN hn
  have hp' := posR hp
  have ht' := posT hp
  have hh' : |(h:ℝ)| ≤ x.B := by exact_mod_cast (show |h| ≤ (x.B:ℤ) by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (signed_iff.mp hh).2)
  have hf' : (f:ℝ) ≤ x.F := Nat.cast_le.mpr (mem_Icc.mp hf).2
  have hT' : (x.T:ℝ) ≤ p.2 := Nat.cast_le.mpr hp.2.2.1
  have hN' : (x.N:ℝ) ≤ n := Nat.cast_le.mpr (mem_Ioc.mp hn).1.le
  have hR' : (x.R:ℝ) ≤ p.1 := Nat.cast_le.mpr hp.1
  have hc : (x.R:ℝ) ≤ 4*x.W*x.T := by exact_mod_cast x.cover
  push_cast
  rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ x.A*f by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ ((x.A:ℝ)*x.F*x.B) * (x.N^2 * ((x.R:ℝ)*(4*x.W*x.T))) := by rw [sq (x.R:ℝ)]; gcongr
    _ = 4*(x.A:ℝ)*x.F*x.B * (x.T*(x.N*x.R) * (x.N*x.W)) := by ring
    _ ≤ _ := by gcongr

theorem drift_small (hn : n ∈ x.Ns) (hf : f ∈ x.Fs) (hh : h ∈ x.Bs) (hj : j ∈ x.Bs)
    (hp : x.row p) (hq : x.row q) :
    8 * (1 + 16 * |drift (x.A*f:ℕ) h j n p.1 q.1 p.2 q.2| / ↑(x.N*x.W:ℕ)) ≤ x.bump := by
  let a := ((((x.A*f:ℕ):ℤ)*h:ℤ):ℝ) / (p.2*(n*(p.1:ℝ)))
  let b := ((((x.A*f:ℕ):ℤ)*j:ℤ):ℝ) / (q.2*(n*(q.1:ℝ)))
  have he : drift (x.A*f:ℕ) h j n p.1 q.1 p.2 q.2 = a - b := by
    unfold drift a b
    rw [neg_mul, Int.cast_neg, neg_div, sub_eq_add_neg]
  have hb := div_le_div_of_nonneg_right (abs_sub a b)
    (Nat.cast_nonneg (α := ℝ) (x.N*x.W))
  rw [add_div] at hb
  have hs := hb.trans (add_le_add (drift_piece hn hf hh hp) (drift_piece hn hf hj hq))
  rw [he, mul_div_assoc, bump]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num)
  exact (mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ 16 by norm_num)).trans_eq (by ring)

theorem Cpos (x : Scene) : 0 < x.N*x.W := Nat.mul_pos x.n0 x.w0

theorem Csize (hn : n ∈ x.Ns) (hp : x.row p) (hq : x.row q) :
    4*(x.N*x.W)+1 - x.N*x.W ≤ 8 * (n * p.1.lcm q.1) := by
  have hw : x.W ≤ 2 * (p.1.lcm q.1) :=
    ((Nat.le_mul_of_pos_right _ x.t0).trans x.inside).trans
      (Nat.mul_le_mul_left _ (hp.1.trans
        (Nat.le_of_dvd (Nat.lcm_pos (posR hp) (posR hq)) (Nat.dvd_lcm_left _ _))))
  have hl := Nat.mul_le_mul (mem_Ioc.mp hn).1.le hw
  rw [mul_left_comm n] at hl
  have := x.Cpos
  omega

def wave (x : Scene) (p : ℕ × ℕ) (h : ℤ) (f n c : ℕ) :=
  dispersionInversePhase (c*p.2) (((x.A*f:ℕ):ℤ)*h) (n*p.1)

theorem wave_norm (hp : x.row p) (h : ℤ) (f n : ℕ) {c : ℕ} (hc : c ∈ x.Cs) :
    ‖x.wave p h f n c‖ = 1 :=
  phase_norm (Nat.mul_pos (x.Cpos.trans_le (mem_Ico.mp hc).1) (posT hp)) _ _

theorem wave_pair (hn : n ∈ x.Ns) (hf : f ∈ x.Fs) (hh : h ∈ x.Bs) (hj : j ∈ x.Bs)
    (hp : x.row p) (hq : x.row q) (ht : n.Coprime p.2) (hv : n.Coprime q.2) :
    ‖∑ c ∈ x.Cs.filter (fun c => c.Coprime (n*p.1.lcm q.1)),
      x.wave p h f n c * conj (x.wave q j f n c)‖ ≤
      x.diagonal p q h j + x.bump * x.off p q h j f n := by
  by_cases he : K p q h j = 0
  · rw [diagonal, ite_eq_left he, off, ite_eq_left he, mul_zero, add_zero]
    have hcard : x.Cs.card ≤ 4*x.N*x.W := by
      rw [Cs, Nat.card_Ico, mul_assoc]
      have := x.Cpos
      omega
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (g := fun _ => (1:ℝ)) fun c hc => ?_).trans ?_
    · rw [norm_mul, RCLike.norm_conj, wave_norm hp h f n (mem_filter.mp hc).1,
        wave_norm hq j f n (mem_filter.mp hc).1, one_mul]
    · rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (card_filter_le _ _).trans hcard
  · rw [diagonal, ite_eq_right he, zero_add, off, ite_eq_right he, mul_comm x.bump]
    exact (pair_bound (posN hn) (posR hp) (posR hq) (posT hp) (posT hq)
      (ht.symm.mul_right hp.2.2.2.2.2.symm) (hv.symm.mul_right hq.2.2.2.2.2.symm)
      x.Cpos (Csize hn hp hq) (x.A*f:ℕ) h j).trans
        (mul_le_mul_of_nonneg_left (drift_small hn hf hh hj hp hq) (r5_weil_nn _ _))

end WangS1.Phase.Scene

end
end

section

/-! Expansion in the outer interval with an exact coprimality filter. -/
noncomputable section
namespace WangS1.Phase.Scene
open Finset Goldbach.Dyadic2k.HighModulus
open scoped ComplexConjugate

variable {x : Scene} {u n f : ℕ} {p q : ℕ × ℕ} {h j : ℤ} {P : Finset (ℕ × ℕ)}
  {ξ : ℤ → ℕ × ℕ → ℂ}

def scalar (x : Scene) (ξ : ℤ → ℕ × ℕ → ℂ) (p : ℕ × ℕ) (h : ℤ) (f n c : ℕ) :=
  if c.Coprime p.1 ∧ n.Coprime p.2 then ξ h p * x.wave p h f n c else 0

def corr (x : Scene) (ξ : ℤ → ℕ × ℕ → ℂ) (p q : ℕ × ℕ) (h j : ℤ) (f n : ℕ) :=
  ∑ c ∈ x.Cs.filter (fun c => c.Coprime n),
    x.scalar ξ p h f n c * conj (x.scalar ξ q j f n c)

def envelope (x : Scene) (p q : ℕ × ℕ) (h j : ℤ) (f n : ℕ) :=
  x.diagonal p q h j + x.bump * x.off p q h j f n

theorem envelope_nn (x : Scene) (p q : ℕ × ℕ) (h j : ℤ) (f n : ℕ) :
    0 ≤ x.envelope p q h j f n := by
  exact add_nonneg (x.diagonal_nn _ _ _ _) (mul_nonneg x.bump_nn (x.off_nn _ _ _ _ _ _))

theorem corr_bound (hn : n ∈ x.Ns) (hf : f ∈ x.Fs) (hh : h ∈ x.Bs) (hj : j ∈ x.Bs)
    (hp : x.row p) (hq : x.row q) (hξ : ‖ξ h p‖ ≤ 1) (hη : ‖ξ j q‖ ≤ 1) :
    ‖x.corr ξ p q h j f n‖ ≤ x.envelope p q h j f n := by
  by_cases ht : n.Coprime p.2
  swap
  · simpa [corr, scalar, ht] using x.envelope_nn p q h j f n
  by_cases hv : n.Coprime q.2
  swap
  · simpa [corr, scalar, hv] using x.envelope_nn p q h j f n
  have he : x.corr ξ p q h j f n =
      ξ h p * conj (ξ j q) * ∑ c ∈ x.Cs.filter (fun c => c.Coprime (n*p.1.lcm q.1)),
        x.wave p h f n c * conj (x.wave q j f n c) := by
    rw [corr, mul_sum, sum_filter, sum_filter]
    refine sum_congr rfl fun c _ => ?_
    have hc : c.Coprime (p.1.lcm q.1) ↔ c.Coprime p.1 ∧ c.Coprime q.1 :=
      ⟨fun h => ⟨h.coprime_dvd_right (Nat.dvd_lcm_left _ _),
        h.coprime_dvd_right (Nat.dvd_lcm_right _ _)⟩,
        fun h => (h.1.mul_right h.2).coprime_dvd_right (Nat.lcm_dvd_mul _ _)⟩
    have hcomb : c.Coprime (n*p.1.lcm q.1) ↔ c.Coprime n ∧ c.Coprime p.1 ∧ c.Coprime q.1 :=
      Nat.coprime_mul_iff_right.trans (and_congr_right' hc)
    by_cases ha : c.Coprime n
    · rw [ite_eq_left ha]
      by_cases hb : c.Coprime p.1
      · rw [scalar, ite_eq_left (And.intro hb ht)]
        by_cases hd : c.Coprime q.1
        · rw [scalar, ite_eq_left (And.intro hd hv), ite_eq_left (hcomb.mpr ⟨ha,hb,hd⟩), map_mul]
          ring
        · rw [scalar, ite_eq_right (fun H => hd H.1), ite_eq_right (fun H => hd (hcomb.mp H).2.2),
            map_zero,mul_zero]
      · rw [scalar, ite_eq_right (fun H => hb H.1), ite_eq_right (fun H => hb (hcomb.mp H).2.1), zero_mul]
    · rw [ite_eq_right ha, ite_eq_right (fun H => ha (hcomb.mp H).1)]
  rw [he, norm_mul, norm_mul, RCLike.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) hξ).trans hη)).trans (wave_pair hn hf hh hj hp hq ht hv)

def square (x : Scene) (P : Finset (ℕ × ℕ)) (ξ : ℤ → ℕ × ℕ → ℂ) :=
  r3SecondExponentialSquare x.B 1 x.A x.Fs (x.Cs ×ˢ x.Ns) P ξ (fun _ => 1)

theorem square_expand (x : Scene) (P : Finset (ℕ × ℕ)) (ξ : ℤ → ℕ × ℕ → ℂ) :
    x.square P ξ = ∑ f ∈ x.Fs, ∑ n ∈ x.Ns, ∑ c ∈ x.Cs.filter (fun c => c.Coprime n),
      ‖∑ p ∈ P, ∑ h ∈ x.Bs, x.scalar ξ p h f n c‖^2 := by
  unfold square r3SecondExponentialSquare
  refine sum_congr rfl fun f _ => ?_
  rw [sum_filter, sum_product, sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun c _ => ?_
  simp only [sum_filter, one_mul, Nat.cast_one, mul_one, scalar, wave, Bs, Nat.cast_mul,
    sum_ite_irrel, sum_const_zero]

theorem expand_one (x : Scene) (P : Finset (ℕ × ℕ)) (ξ : ℤ → ℕ × ℕ → ℂ) (f n c : ℕ) :
    ((‖∑ p ∈ P, ∑ h ∈ x.Bs, x.scalar ξ p h f n c‖^2 : ℝ) : ℂ) =
      ∑ p ∈ P, ∑ q ∈ P, ∑ h ∈ x.Bs, ∑ j ∈ x.Bs,
        x.scalar ξ p h f n c * conj (x.scalar ξ q j f n c) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [map_sum, sum_mul]
  exact sum_congr rfl fun h _ => mul_sum _ _ _

theorem move_four {α β γ δ ε ι : Type*} [AddCommMonoid ι] (U : Finset α) (V : Finset β)
    (P : Finset γ) (Q : Finset δ) (T : Finset ε) (g : α → β → γ → δ → ε → ι) :
    (∑ u ∈ U, ∑ v ∈ V, ∑ p ∈ P, ∑ q ∈ Q, ∑ t ∈ T, g u v p q t) =
      ∑ v ∈ V, ∑ p ∈ P, ∑ q ∈ Q, ∑ t ∈ T, ∑ u ∈ U, g u v p q t := by
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem expand_cs (x : Scene) (P : Finset (ℕ × ℕ)) (ξ : ℤ → ℕ × ℕ → ℂ) (f n : ℕ) :
    ((∑ c ∈ x.Cs.filter (fun c => c.Coprime n),
      ‖∑ p ∈ P, ∑ h ∈ x.Bs, x.scalar ξ p h f n c‖^2 : ℝ) : ℂ) =
      ∑ p ∈ P, ∑ q ∈ P, ∑ h ∈ x.Bs, ∑ j ∈ x.Bs, x.corr ξ p q h j f n := by
  simp only [Complex.ofReal_sum, expand_one, corr]
  exact move_four _ _ _ _ _ _

theorem expand_total (x : Scene) (P : Finset (ℕ × ℕ)) (ξ : ℤ → ℕ × ℕ → ℂ) :
    (x.square P ξ:ℂ) =
      ∑ p ∈ P, ∑ q ∈ P, ∑ h ∈ x.Bs, ∑ j ∈ x.Bs, ∑ f ∈ x.Fs, ∑ n ∈ x.Ns,
        x.corr ξ p q h j f n := by
  rw [square_expand,Complex.ofReal_sum]
  simp_rw [Complex.ofReal_sum (s := x.Ns), expand_cs]
  refine Eq.trans (sum_congr rfl fun f _ => move_four x.Ns P P x.Bs x.Bs
    (fun n p q h j => x.corr ξ p q h j f n)) ?_
  exact move_four _ _ _ _ _ _


theorem total_envelope (hP : ∀ p ∈ P, x.row p)
    (hξ : ∀ h ∈ x.Bs, ∀ p ∈ P, ‖ξ h p‖ ≤ 1) :
    x.square P ξ ≤ ∑ p ∈ P, ∑ q ∈ P, ∑ h ∈ x.Bs, ∑ j ∈ x.Bs,
      ∑ f ∈ x.Fs, ∑ n ∈ x.Ns, x.envelope p q h j f n := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, expand_total]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun h hh => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun f hf => ?_)
  exact (norm_sum_le _ _).trans (sum_le_sum fun n hn => corr_bound hn hf hh hj
    (hP _ hp) (hP _ hq) (hξ _ hh _ hp) (hξ _ hj _ hq))

theorem tagged_square (hu : 0 < u) (hu' : (u:ℝ) ≤ x.U)
    (hP : ∀ p ∈ P, x.tagged u p)
    (hC : ∀ p ∈ P, ∀ q ∈ P, (p.1*q.1).Coprime (p.2*q.2))
    (hξ : ∀ h ∈ x.Bs, ∀ p ∈ P, ‖ξ h p‖ ≤ 1) :
    x.square P ξ ≤ P.card * (x.diag + P.card * (x.bump * x.mean)) := by
  have hr := fun p hp => (hP p hp).1
  refine (total_envelope hr hξ).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  simp only [envelope, sum_add_distrib]
  refine add_le_add (diag_row (hr _ hp) hr) ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun q hq => ?_
  simp only [← mul_sum]
  exact mul_le_mul_of_nonneg_left (off_bound hu hu' (hP _ hp) (hP _ hq) (hC _ hp _ hq)) x.bump_nn

theorem tagged_count (hu : 0 < u) (hP : ∀ p ∈ P, x.tagged u p) :
    u*P.card ≤ 4*x.R*x.T := by
  let S := ((Icc 1 (2*x.R)).filter fun r => u ∣ r)
  have h : P ⊆ S ×ˢ Icc 1 (2*x.T) := by
    intro p hp
    have hh := hP p hp
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨posR hh.1, hh.1.2.1⟩,hh.2.1⟩,
      mem_Icc.mpr ⟨posT hh.1,hh.1.2.2.2.1⟩⟩
  refine (Nat.mul_le_mul_left _ (card_le_card h)).trans ?_
  rw [card_product, Nat.card_Icc, Nat.add_sub_cancel, ← mul_assoc, mul_comm u]
  exact (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right u (pos_mult hu)).trans
    (Nat.div_mul_le_self _ _))).trans_eq (by ring)

end WangS1.Phase.Scene

end
end

section

/-! Weighted Cauchy across the chosen divisors and a cross-coprime partition. -/

noncomputable section
namespace WangS1.Phase.Scene
open Finset Goldbach.Dyadic2k.HighModulus

variable {x : Scene} {u : ℕ} {p q : ℕ × ℕ} {P : Finset (ℕ × ℕ)}
  {ξ : ℤ → ℕ × ℕ → ℂ}

def taggedCost (x : Scene) : ℝ :=
  4*x.R*x.T * x.U * x.diag + (4*(x.R:ℝ)*x.T)^2 * (x.bump * x.mean)

theorem taggedCost_nn (x : Scene) : 0 ≤ x.taggedCost := by
  have hd := x.diag_nn
  have hb := x.bump_nn
  have hm := x.mean_nn
  have hu : 0 ≤ x.U := le_trans zero_le_one x.u0
  unfold taggedCost
  positivity

theorem tag_bound (hu : 0 < u) (hu' : (u:ℝ) ≤ x.U)
    (hP : ∀ p ∈ P, x.tagged u p)
    (hC : ∀ p ∈ P, ∀ q ∈ P, (p.1*q.1).Coprime (p.2*q.2))
    (hξ : ∀ h ∈ x.Bs, ∀ p ∈ P, ‖ξ h p‖ ≤ 1) :
    (u:ℝ) * x.square P ξ ≤ (u:ℝ)⁻¹ * x.taggedCost := by
  have hc : (u:ℝ)*P.card ≤ 4*x.R*x.T := by exact_mod_cast tagged_count hu hP
  have hd := x.diag_nn
  have hb := x.bump_nn
  have hm := x.mean_nn
  have hu₀ : 0 ≤ x.U := le_trans zero_le_one x.u0
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (u:ℝ) * (P.card * (x.diag + P.card * (x.bump * x.mean))) * u := by
      gcongr
      exact tagged_square hu hu' hP hC hξ
    _ = ((u:ℝ) * P.card) * u * x.diag + ((u:ℝ) * P.card)^2 * (x.bump*x.mean) := by ring
    _ ≤ _ := by unfold taggedCost; gcongr

theorem weighted_cauchy (S : Finset ℕ) (hs : ∀ u ∈ S, 0 < u) (v : ℕ → ℂ) :
    ‖∑ u ∈ S, v u‖^2 ≤ (∑ u ∈ S, (u:ℝ)⁻¹) * ∑ u ∈ S, (u:ℝ)*‖v u‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun _ _ => by positivity) (fun _ _ => by positivity) ?_
  intro u hu
  have h : (0:ℝ) < u := Nat.cast_pos.mpr (hs u hu)
  rw [← mul_assoc,inv_mul_cancel₀ h.ne',one_mul]

theorem sum_bound {ι : Type*} (S : Finset ℕ) (I : Finset ι)
    (g : ι → ℝ) (w : ℕ → ι → ℝ)
    (h : ∀ i ∈ I, g i ≤ (∑ u ∈ S, (u:ℝ)⁻¹) * ∑ u ∈ S, (u:ℝ)*w u i) :
    ∑ i ∈ I, g i ≤ (∑ u ∈ S, (u:ℝ)⁻¹) * ∑ u ∈ S, (u:ℝ)*∑ i ∈ I, w u i := by
  refine (sum_le_sum h).trans_eq ?_
  rw [← mul_sum, sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm

theorem weighted_split {S : Finset ℕ} (hs : ∀ u ∈ S, 0 < u)
    {d : ℕ × ℕ → ℕ} (hd : ∀ p ∈ P, d p ∈ S) :
    x.square P ξ ≤ (∑ u ∈ S, (u:ℝ)⁻¹) *
      ∑ u ∈ S, (u:ℝ)*x.square (P.filter fun p => d p = u) ξ := by
  simp_rw [square_expand]
  refine sum_bound S x.Fs _ _ fun f _ => ?_
  refine sum_bound S x.Ns _ _ fun n _ => ?_
  refine sum_bound S _ _ _ fun c _ => ?_
  rw [← sum_fiberwise_of_maps_to hd (fun p => ∑ h ∈ x.Bs, x.scalar ξ p h f n c)]
  exact weighted_cauchy S hs _

def supported (x : Scene) (p : ℕ × ℕ) :=
  ∃ u : ℕ, 0 < u ∧ (u:ℝ) ≤ x.U ∧ x.tagged u p

def logZ (x : Scene) : ℝ := 1+Real.log x.Z

theorem logZ_nn (x : Scene) : 0 ≤ x.logZ := add_nonneg zero_le_one (Real.log_natCast_nonneg _)

theorem split_bound (hP : ∀ p ∈ P, x.supported p)
    (hC : ∀ p ∈ P, ∀ q ∈ P, (p.1*q.1).Coprime (p.2*q.2))
    (hξ : ∀ h ∈ x.Bs, ∀ p ∈ P, ‖ξ h p‖ ≤ 1) :
    x.square P ξ ≤ x.logZ^2 * x.taggedCost := by
  let S := (Icc 1 x.Z).filter fun u : ℕ => (u:ℝ) ≤ x.U
  have hs (u : ℕ) (hu : u ∈ S) : 0 < u := (mem_Icc.mp (mem_filter.mp hu).1).1
  have hh (p : ℕ × ℕ) (hp : p ∈ P) : ∃ u ∈ S, x.tagged u p := by
    obtain ⟨u,hu,hu',hpu⟩ := hP _ hp
    have huz := (Nat.le_of_dvd (posR hpu.1) hpu.2.1).trans (hpu.1.2.1.trans x.RZ)
    exact ⟨u,mem_filter.mpr ⟨mem_Icc.mpr ⟨hu,huz⟩,hu'⟩,hpu⟩
  choose! d hd hd' using hh
  have hi : ∑ u ∈ S, (u:ℝ)⁻¹ ≤ x.logZ := by
    have he := harmonic_le_one_add_log x.Z
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at he
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans he
  have hnn : 0 ≤ ∑ u ∈ S, (u:ℝ)⁻¹ := by positivity
  refine (weighted_split hs hd).trans ?_
  have hv (u : ℕ) (hu : u ∈ S) :
      (u:ℝ) * x.square (P.filter fun p => d p = u) ξ ≤ (u:ℝ)⁻¹ * x.taggedCost := by
    refine tag_bound (hs _ hu) (mem_filter.mp hu).2 ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      exact he ▸ hd' _ hp
    · exact fun p hp q hq => hC _ (mem_filter.mp hp).1 _ (mem_filter.mp hq).1
    · exact fun h hh p hp => hξ _ hh _ (mem_filter.mp hp).1
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hv) hnn).trans ?_
  rw [← sum_mul, ← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hi _) x.taggedCost_nn


theorem zpos (x : Scene) : 0 < x.Z := (Nat.mul_pos (by decide) x.r0).trans_le x.RZ

theorem tau_one (x : Scene) : 1 ≤ x.tau :=
  (r3_tau_one (show 0 < x.Z from x.zpos)).trans (Nat.cast_le.mpr (r3Tau_bound x.zpos le_rfl))

theorem card_Z (hP : ∀ p ∈ P, x.row p) : P.card ≤ x.Z := by
  have hs : P ⊆ Icc 1 (2*x.R) ×ˢ Icc 1 (2*x.T) := by
    intro p hp
    have hh := hP p hp
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨posR hh,hh.2.1⟩,
      mem_Icc.mpr ⟨posT hh,hh.2.2.2.1⟩⟩
  refine (card_le_card hs).trans ?_
  simp only [card_product,Nat.card_Icc,Nat.add_sub_cancel]
  exact le_trans (le_of_eq (by ring)) x.z₂

theorem color_count {m J : ℕ} (hm : m ≤ x.Z)
    (hJ : J ≤ r3Tau x.Z * (Nat.log 2 m + 1)) :
    (J:ℝ)^2 ≤ 2*x.tau^3*x.logZ := by
  let a := Nat.log 2 m
  have hpow : 2^a ≤ x.Z := by
    by_cases h0 : m = 0
    · simpa [a,h0] using (show 1 ≤ x.Z from x.zpos)
    exact (Nat.pow_log_le_self _ h0).trans hm
  have hτ : ((a+1:ℕ):ℝ) ≤ x.tau := by
    have ht := r3Tau_bound (by positivity : 0 < 2^a) hpow
    rw [Nat.divisors_prime_pow Nat.prime_two, card_map, card_range] at ht
    exact Nat.cast_le.mpr ht
  have hlog : ((a+1:ℕ):ℝ) ≤ 2*x.logZ := by
    have ht := Real.log_le_log (by positivity : (0:ℝ) < ↑(2^a:ℕ)) (Nat.cast_le.mpr hpow)
    push_cast at ht ⊢
    rw [Real.log_pow] at ht
    have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    unfold logZ
    nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) a)]
  have ht : (J:ℝ) ≤ x.tau * ((a+1:ℕ):ℝ) := by unfold tau; exact_mod_cast hJ
  have hnn := x.tau_nn
  rw [sq]
  exact (mul_le_mul (ht.trans (mul_le_mul_of_nonneg_left hτ hnn))
    (ht.trans (mul_le_mul_of_nonneg_left hlog hnn)) (by positivity) (by positivity)).trans_eq (by ring)

def gross (x : Scene) := 2*x.tau^3*x.logZ^3*x.taggedCost

theorem square_le_gross (hP : ∀ p ∈ P, x.supported p)
    (hξ : ∀ h ∈ x.Bs, ∀ p ∈ P, ‖ξ h p‖ ≤ 1) :
    x.square P ξ ≤ x.gross := by
  have hr (p : ℕ × ℕ) (hp : p ∈ P) : x.row p := by
    obtain ⟨_,_,_,h⟩ := hP p hp
    exact h.1
  have hw (p : ℕ × ℕ) (hp : p ∈ P) : 0 < p.1*p.2 ∧ p.1*p.2 ≤ x.Z ∧ p.1.Coprime p.2 := by
    have h := hr _ hp
    exact ⟨Nat.mul_pos (posR h) (posT h),
      (Nat.mul_le_mul h.2.1 h.2.2.2.1).trans (le_trans (le_of_eq (by ring)) x.z₂),h.2.2.2.2.2⟩
  obtain ⟨J,hJ,C,hC,_,hc,hs⟩ := r3_square_partition hw x.B 1 x.A x.Fs
    (x.Cs ×ˢ x.Ns) ξ (fun _ => 1) (fun _ _ => zero_le_one)
  have ht (i : Fin J) : C i ⊆ P := by
    intro p hp
    rw [← hC]
    exact mem_biUnion.mpr ⟨i,mem_univ _, hp⟩
  have hs' : x.square P ξ ≤ (J:ℝ)*∑ i, x.square (C i) ξ := hs
  have hh (i : Fin J) : x.square (C i) ξ ≤ x.logZ^2 * x.taggedCost :=
    split_bound (fun _ hp => hP _ (ht _ hp)) (hc i) (fun _ hh _ hp => hξ _ hh _ (ht _ hp))
  refine hs'.trans ((mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hh i)
    (Nat.cast_nonneg _)).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,←sq]
  have h := x.taggedCost_nn
  exact (mul_le_mul_of_nonneg_right (color_count (card_Z hr) hJ) (by positivity)).trans_eq
    (by unfold gross; ring)

end WangS1.Phase.Scene

end
end

section

noncomputable section
namespace WangS1.Phase.Scene
open Finset Goldbach.Dyadic2k.HighModulus

def slack (x : Scene) :=
  (10:ℝ)^8 * x.tau^8 * x.logZ^4

def mainTerm (x : Scene) :=
  (x.F:ℝ)*x.N^2*x.R^2*x.B*x.U

def rest (x : Scene) :=
  (1 + (x.A:ℝ)*x.F*x.B / (x.N^2*x.R^2))

def otherTerm (x : Scene) :=
  x.rest*x.M*Real.sqrt x.N*x.N*x.F*((x.R:ℝ)*x.T)^2*x.B*(x.B+x.U)

theorem log_one (x : Scene) : 1 ≤ x.logZ := le_add_of_nonneg_right (Real.log_natCast_nonneg _)

theorem bump_le (x : Scene) : x.bump ≤ 1024*x.rest := by
  unfold bump rest
  apply le_trans (b := 8*(1+128*((x.A:ℝ)*x.F*x.B/(x.N^2*x.R^2))))
  · exact le_of_eq (by ring)
  · linarith

theorem scale_le (x : Scene) :
    x.scale ≤ 6*x.logZ*x.tau*Real.sqrt x.N*x.M := by
  have hn := Real.log_natCast_nonneg x.Z
  have ht := x.tau_nn
  have hm := x.m0
  have hs : Real.sqrt (2*x.N) ≤ 2*Real.sqrt x.N := by
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
      (Real.sqrt_nonneg _)
  unfold scale logZ
  calc
    _ ≤ 3*(1+Real.log x.Z)*x.tau * (2*Real.sqrt x.N)*x.M := by gcongr; linarith
    _ = _ := by ring

theorem weight_le (x : Scene) :
    x.weightBound ≤ 12*(x.B:ℝ)*(x.B+x.U)*x.tau^2 := by
  have hu : 0 ≤ x.U := le_trans zero_le_one x.u0
  have ht := x.tau_nn
  have hτ : x.tau ≤ x.tau^2 := by nlinarith [x.tau_one]
  calc
    _ ≤ 2*(x.B:ℝ)*(4*(x.B+x.U))*x.tau^2 + (2*(x.B:ℝ)*x.tau)^2 := by
      unfold weightBound
      gcongr
      linarith
    _ ≤ _ := by nlinarith [show 0 ≤ (x.B:ℝ)*x.U*x.tau^2 by positivity]

theorem mean_le (x : Scene) :
    x.mean ≤ 144*x.logZ*x.tau^5*x.M*Real.sqrt x.N*x.N*x.F*x.B*(x.B+x.U) := by
  have hu : 0 ≤ x.U := le_trans zero_le_one x.u0
  have ht := x.tau_nn
  have hl := x.logZ_nn
  have hm := x.m0
  have hw := x.weightBound_nn
  calc
    _ ≤ (6*x.logZ*x.tau*Real.sqrt x.N*x.M) * (2*x.N*x.tau) * (x.F*x.tau) *
        (12*(x.B:ℝ)*(x.B+x.U)*x.tau^2) := by
      unfold mean
      gcongr
      · exact x.scale_le
      · exact x.weight_le
    _ = _ := by ring

theorem diag_le (x : Scene) :
    2*x.tau^3*x.logZ^3 * (4*x.R*x.T*x.U*x.diag) ≤ x.slack*x.mainTerm := by
  have hu : 0 ≤ x.U := le_trans zero_le_one x.u0
  have ht := x.tau_nn
  have hl := x.logZ_nn
  have hw : (x.W:ℝ)*x.T ≤ 2*x.R := by exact_mod_cast x.inside
  calc
    _ = 64*x.tau^5*x.logZ^3 * ((x.F:ℝ)*x.N^2*x.R*(x.W*x.T)*x.B*x.U) := by
      unfold diag
      ring
    _ ≤ 50000000*x.tau^8*x.logZ^4 * ((x.F:ℝ)*x.N^2*x.R*(2*x.R)*x.B*x.U) := by
      gcongr
      all_goals first | exact x.tau_one | exact x.log_one | norm_num
    _ = _ := by unfold slack mainTerm; ring

theorem other_le (x : Scene) :
    2*x.tau^3*x.logZ^3 * ((4*(x.R:ℝ)*x.T)^2*(x.bump*x.mean)) ≤ x.slack*x.otherTerm := by
  have ht := x.tau_nn
  have hl := x.logZ_nn
  have hm := x.m0
  have hmean := x.mean_nn
  have hr : 0 ≤ x.rest := by unfold rest; positivity
  have hu : 0 ≤ x.U := le_trans zero_le_one x.u0
  calc
    _ ≤ 2*x.tau^3*x.logZ^3 * ((4*(x.R:ℝ)*x.T)^2 * (1024*x.rest*
      (144*x.logZ*x.tau^5*x.M*Real.sqrt x.N*x.N*x.F*x.B*(x.B+x.U)))) := by
        gcongr
        · exact x.bump_le
        · exact x.mean_le
    _ = 4718592*x.tau^8*x.logZ^4*x.otherTerm := by unfold otherTerm; ring
    _ ≤ _ := by
      have ho : 0 ≤ x.otherTerm := by unfold otherTerm; positivity
      unfold slack
      gcongr
      norm_num

theorem gross_le (x : Scene) : x.gross ≤ x.slack * (x.mainTerm + x.otherTerm) := by
  rw [gross, taggedCost, mul_add, mul_add]
  exact add_le_add x.diag_le x.other_le

theorem square_cost {H L N R T W e F B : ℕ} {U Y : ℝ} {P : Finset (ℕ × ℕ)}
    (hH : 64 ≤ H) (hL : 0 < L) (hLH : L ≤ H) (he : 0 < e) (heH : e ≤ H)
    (hN : 0 < N) (hNH : N ≤ H) (hR : 0 < R) (hRH : R ≤ H)
    (hT : 0 < T) (hW : 0 < W) (hF : F ≤ H) (hB : B ≤ H)
    (hU : 1 ≤ U) (hY : 0 ≤ Y) (hRT : R ≤ 4*W*T) (hTW : W*T ≤ 2*R)
    (hP : ∀ p ∈ P, R ≤ p.1 ∧ p.1 ≤ 2*R ∧ T ≤ p.2 ∧ p.2 ≤ 2*T ∧
      (L*e).Coprime p.1 ∧ p.1.Coprime p.2 ∧
      ∃ u : ℕ, 0 < u ∧ (u:ℝ) ≤ U ∧ u ∣ p.1 ∧ (p.1:ℝ) ≤ Y*u)
    (ξ : ℤ → ℕ × ℕ → ℂ)
    (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ p ∈ P, ‖ξ h p‖ ≤ 1) :
    r3SecondExponentialSquare B 1 ((L:ℤ)*e) (Icc 1 F)
      (Ico (N*W) (4*(N*W)+1) ×ˢ Ioc N (2*N)) P ξ (fun _ => 1) ≤
      squareCost H L N R T e F B U (Real.sqrt (2*R*Y)) := by
  have hT' : T ≤ 2*H := (Nat.le_mul_of_pos_left _ hW).trans (hTW.trans (Nat.mul_le_mul_left _ hRH))
  have hz (a : ℕ) (ha : a ≤ 127) : 16*H^a ≤ H^128 := by
    refine (Nat.mul_le_mul (show 16 ≤ H by omega) (Nat.pow_le_pow_right (by omega) ha)).trans_eq ?_
    exact (pow_succ' H 127).symm
  have h1 : 2*N*(2*R*(2*R)) ≤ H^128 := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hNH)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hRH) (Nat.mul_le_mul_left 2 hRH))
    exact h.trans ((show 2*H*(2*H*(2*H)) ≤ 16*H^3 by nlinarith only [Nat.zero_le (H^3)]).trans (hz _ (by decide)))
  have h2 : 4*R*T ≤ H^128 := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hRH) hT').trans ?_
    exact (show 4*H*(2*H) ≤ 16*H^2 by nlinarith).trans (hz _ (by decide))
  have h3 : 4*B*R*T ≤ H^128 := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hB) hRH) hT').trans ?_
    exact (show 4*H*H*(2*H) ≤ 16*H^3 by nlinarith only [Nat.zero_le (H^3)]).trans (hz _ (by decide))
  have h4 : L*e*F*(8*B*R*T) ≤ H^128 := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hLH heH) hF)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hB) hRH) hT')).trans ?_
    exact (le_of_eq (by ring)).trans (hz 6 (by decide))
  let x : Scene := ⟨L*e,N,R,T,W,F,B,H^128,U,Real.sqrt (2*R*Y),Nat.mul_pos hL he,hN,hR,hT,hW,
    Real.sqrt_nonneg _,hU,hRT,hTW,h1,h2,h3,h4⟩
  have hp (p : ℕ × ℕ) (hp : p ∈ P) : x.supported p := by
    obtain ⟨hr,hr',ht,ht',ha,hc,u,hu,hu',hd,hy⟩ := hP p hp
    refine ⟨u,hu,hu',⟨hr,hr',ht,ht',ha,hc⟩,hd,?_⟩
    change (p.1:ℝ)*(2*R) ≤ Real.sqrt (2*R*Y)^2*u
    rw [Real.sq_sqrt (by positivity)]
    exact (mul_le_mul_of_nonneg_right hy (by positivity)).trans_eq (by ring)
  have hs := (square_le_gross hp hξ).trans x.gross_le
  simpa only [x,square,Fs,Cs,Ns,slack,tau,logZ,mainTerm,otherTerm,rest,squareCost,Nat.cast_mul] using hs

end WangS1.Phase.Scene

end
end

section

/-!
The admissible outer sum and the paired estimate are adapted from
logtrusoul, Dyadic2kLitHighModulusGhClosure Parts 014 and 015, Apache-2.0.
Here p.w and e may both exceed one. The congruent output is enlarged to
the whole rectangle before the second exponential square is estimated.
-/
noncomputable section
namespace WangS1.Phase
open Finset MeasureTheory Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap

section Outer
variable {d e : ℕ} {t : ℤ} {A Q I W : Finset ℕ} {S : Finset R3Outer}

theorem outer_CS {X : ℕ} (hd : 0 < d) (he : 0 < e) (ht : t = 1 ∨ t = -1)
    (h : ∀ p ∈ S, R3Admissible d e t A Q I W p)
    (U T : Finset ℕ) (hv : ∀ p ∈ S, p.n*p.w ∈ U ∧ p.b ∈ T)
    (hx : ∀ p ∈ S, p.n*p.w ≤ X) (Ψ : ℕ × ℕ → ℝ)
    (hΨ : ∀ v ∈ U ×ˢ T, 0 ≤ Ψ v) (hm : ∀ p ∈ S, 1 ≤ Ψ p.v)
    (B : ℕ) (H : ℤ) (P : Finset (ℕ × ℕ)) (ξ : ℤ → ℕ × ℕ → ℂ)
    (u₀ : R3Outer → ℂ) (hu₀ : ∀ p ∈ S, ‖u₀ p‖ ≤ 1) :
    ‖∑ p ∈ S, u₀ p * r3Inner B (H*e*t) P ξ p.out‖^2 ≤
      ((A.card:ℝ) * Q.card * I.card * W.card) * ((r3Tau X:ℝ) *
        r3SecondExponentialSquare B 1 (H*e) A (U ×ˢ T) P
          (fun h r => ξ (t*h) r) Ψ) := by
  have htv (p : R3Outer) (hp : p ∈ S) : p.v ∈ U ×ˢ T :=
    mem_product.mpr (hv _ hp)
  have ht' : t ≠ 0 := by rcases ht with rfl|rfl <;> decide
  let f := r3Inner B (H*e) P (fun h r => ξ (t*h) r)
  have hEn := r3_outer_enlarge hd he ht' h _ htv hx Ψ hΨ hm f
  simp only [f, r3_inner_square] at hEn
  have hsum : ‖∑ p ∈ S, u₀ p * r3Inner B (H*e*t) P ξ p.out‖ ≤
      ∑ p ∈ S, ‖f p.out‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
    rw [norm_mul, r3_inner_sign B (H*e) P ξ p.out ht]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu₀ p hp)
  have hcs : (∑ p ∈ S, ‖f p.out‖)^2 ≤ (S.card:ℝ) * ∑ p ∈ S, ‖f p.out‖^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun p => ‖f p.out‖)
  exact ((pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans hcs).trans
    (mul_le_mul (by exact_mod_cast r3_outer_count h) hEn
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))


end Outer

variable {d e X : ℕ} {S : Finset R3Outer} {P : Finset (ℕ × ℕ)} {t : ℤ}
  {M R Q Y Z : ℝ} {G : 𝓢(ℝ, ℂ)} {A J I W : Finset ℕ}
  {a : R5Pair → ℂ} {c : ℕ × ℕ → ℂ}

set_option maxHeartbeats 600000 in
theorem nonzero_CS (hd : 0 < d) (he : 0 < e) (ht : t = 1 ∨ t = -1)
    (h : ∀ p ∈ S, R3Admissible d e t A J I W p) (H B : ℕ)
    (hg : ∀ x ∉ Set.Icc (1/2:ℝ) (5/2), G x = 0) (hG : ∀ x, ‖G x‖ ≤ 1)
    (hM : 0 < M) (hR : 0 < R) (hQ : 0 < Q) (hy : 0 ≤ Y)
    (hq : ∀ p ∈ S, Q/2 ≤ (p.q:ℝ)*p.w) (hY : ∀ p ∈ S, |(H:ℝ)/(M*p.n)| ≤ Y)
    (hr : ∀ r ∈ P, R ≤ (r.1:ℝ)*r.2)
    (ha : ∀ p ∈ S, ‖a p.original‖ ≤ 1) (hc : ∀ r ∈ P, ‖c r‖ ≤ 1)
    (U T : Finset ℕ) (hv : ∀ p ∈ S, p.n*p.w ∈ U ∧ p.b ∈ T)
    (hx : ∀ p ∈ S, p.n*p.w ≤ X) (Ψ : ℕ × ℕ → ℝ)
    (hΨ : ∀ v ∈ U ×ˢ T, 0 ≤ Ψ v) (hm : ∀ p ∈ S, 1 ≤ Ψ p.v)
    (hZ : ∀ ξ : ℤ → ℕ × ℕ → ℂ, (∀ j ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ j r‖ ≤ 1) →
      r3SecondExponentialSquare B 1 ((H:ℤ)*e) A (U ×ˢ T) P ξ Ψ ≤ Z) :
    ‖r5Nonzero H d e t S P a c G M B‖ ≤
      M/((d:ℝ)*R) * (2*((5+2*Y)/Q)) *
        Real.sqrt (((A.card:ℝ) * J.card * I.card * W.card) * ((r3Tau X:ℝ) * Z)) := by
  have hrp (r : ℕ × ℕ) (hr' : r ∈ P) : 0 < r.1 ∧ 0 < r.2 := by
    have hp : 0 < r.1*r.2 := by exact_mod_cast hR.trans_le (hr r hr')
    exact ⟨Nat.pos_of_ne_zero (fun hz => by simp [hz] at hp),
      Nat.pos_of_ne_zero (fun hz => by simp [hz] at hp)⟩
  rw [r5_nonzero_integral hd H e t hg hM hR hQ (fun p hp => (h _ hp).posn) hq hY hrp a c B,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), mul_assoc (M/((d:ℝ)*R))]
  refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ M/((d:ℝ)*R) by positivity)
  let L := (5+2*Y)/Q
  let C := ((A.card:ℝ) * J.card * I.card * W.card) * ((r3Tau X:ℝ) * Z)
  have hpt (x : ℝ) (_ : x ∈ Set.Icc (-L) L) :
      ‖∑ p ∈ S, (a p.original * r5Amp H G M x p) *
        r3Inner B ((H:ℤ)*e*t) P (r5Xi d M R c x) p.out‖ ≤ Real.sqrt C := by
    have hh (p : R3Outer) (hp : p ∈ S) : ‖a p.original * r5Amp H G M x p‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha _ hp)).trans (hG _)
    have hξ : ∀ j ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖r5Xi d M R c x j r‖ ≤ 1 :=
      fun j _ r hr' => r5_xi_norm d M hR x j r (hr r hr') (hc r hr')
    have hs := (outer_CS hd he ht h U T hv hx Ψ hΨ hm B H P _ _ hh).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hZ _ (r3_signed_weight ht hξ)) (by positivity)) (by positivity))
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hs
  have hi := norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top (μ := volume)) hpt
  refine hi.trans_eq ?_
  have hL : 0 ≤ L := by unfold L; positivity
  rw [Real.volume_real_Icc_of_le (neg_le_self hL)]
  unfold L C
  ring


set_option maxHeartbeats 550000 in
theorem paired_CS (hd : 0 < d) (he : 0 < e) (ht : t = 1 ∨ t = -1)
    (h : ∀ p ∈ S, R3Admissible d e t A J I W p) (H B : ℕ)
    (hg : ∀ x ∉ Set.Icc (1/2:ℝ) (5/2), G x = 0) (hG : ∀ x, ‖G x‖ ≤ 1)
    (hM : 0 < M) (hR : 0 < R) (hQ : 0 < Q) (hy : 0 ≤ Y)
    (hq : ∀ p ∈ S, Q/2 ≤ (p.q:ℝ)*p.w) (hY : ∀ p ∈ S, |(H:ℝ)/(M*p.n)| ≤ Y)
    (hr : ∀ r ∈ P, R ≤ (r.1:ℝ)*r.2) (hcop : ∀ r ∈ P, r.1.Coprime r.2)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : ∀ p ∈ S, ‖a p.original‖ ≤ α) (hc : ∀ r ∈ P, ‖c r‖ ≤ β)
    (U T : Finset ℕ) (hv : ∀ p ∈ S, p.n*p.w ∈ U ∧ p.b ∈ T)
    (hx : ∀ p ∈ S, p.n*p.w ≤ X) (Ψ : ℕ × ℕ → ℝ)
    (hΨ : ∀ v ∈ U ×ˢ T, 0 ≤ Ψ v) (hm : ∀ p ∈ S, 1 ≤ Ψ p.v)
    (hZ : ∀ ξ : ℤ → ℕ × ℕ → ℂ, (∀ j ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ j r‖ ≤ 1) →
      r3SecondExponentialSquare B 1 ((H:ℤ)*e) A (U ×ˢ T) P ξ Ψ ≤ Z)
    (V : Finset ℕ) (hg' : ∀ m : ℤ, G ((m:ℝ)/M) ≠ 0 → ∃ b ∈ V, m = b)
    (k : ℕ) {L D : ℝ} (hD : 0 < D) (hl : 0 ≤ L) (hb : D * L ≤ B)
    (hL : ∀ p ∈ S, ∀ r ∈ P, r5Length d M p r ≤ L) :
    ‖r5Paired S P a c (r5Sharp H d e he V G M) - r5Paired S P a c (r5Zero d G M)‖ ≤
    (α*β) * (r5CSCost X d M R Q Y Z A J I W + r5TruncCost G k L D A J I W P) := by
  have hq' (p : R3Outer) (hp : p ∈ S) : 0 < p.q := by
    exact_mod_cast pos_of_mul_pos_left ((half_pos hQ).trans_le (hq _ hp)) (by positivity)
  have hr' (r : ℕ × ℕ) (hrp : r ∈ P) : 0 < r.1 ∧ 0 < r.2 ∧ r.1.Coprime r.2 := by
    have hp : 0 < r.1*r.2 := by exact_mod_cast hR.trans_le (hr r hrp)
    exact ⟨Nat.pos_of_ne_zero (fun hz => by simp [hz] at hp),
      Nat.pos_of_ne_zero (fun hz => by simp [hz] at hp),hcop _ hrp⟩
  have ha' (p : R3Outer) (hp : p ∈ S) : ‖a p.original / α‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα, div_le_one hα]
    exact ha _ hp
  have hc' (r : ℕ × ℕ) (hrp : r ∈ P) : ‖c r / β‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ, div_le_one hβ]
    exact hc _ hrp
  have hcs : ‖r5Nonzero H d e t S P a c G M B‖ ≤ α*β*r5CSCost X d M R Q Y Z A J I W := by
    rw [r5_nonzero_scale H B hα hβ, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hα, abs_of_pos hβ]
    exact mul_le_mul_of_nonneg_left (nonzero_CS (a := fun u => a u / α)
      (c := fun r => c r / β) hd he ht h H B hg hG hM hR hQ hy hq hY hr ha' hc'
      U T hv hx Ψ hΨ hm hZ) (by positivity)
  have htr := r5_paired_trunc (H := H) h hd he hq' hr' G hM V hg' B k hD hl hb hL
    hα.le hβ.le ha hc
  generalize r5Paired S P a c (r5Sharp H d e he V G M) = E,
    r5Paired S P a c (r5Zero d G M) = E₀, r5Nonzero H d e t S P a c G M B = F at *
  rw [show E-E₀ = F + (E-(E₀+F)) by abel]
  refine (norm_add_le _ _).trans ((add_le_add hcs htr).trans_eq ?_)
  unfold r5TruncCost
  ring


end WangS1.Phase

end
end
