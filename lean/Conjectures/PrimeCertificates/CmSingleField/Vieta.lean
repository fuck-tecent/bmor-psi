import Mathlib
import Conjectures.PrimeCertificates.CmSingleField.Eis

namespace CmSingleFieldAux

namespace Vieta

open Eis

private theorem ratio_bound {r s z h : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsz : s ≤ z)
    (hk : h ≤ r ^ 2 + s ^ 2) (hb : h * (r * s - 1) ≤ r ^ 2 + s ^ 2)
    (hc : s * z ≤ r ^ 2 + h) : s < 3 * r ∧ h ≤ 8 := by
  have hsr : s < 3 * r := by
    by_contra hge
    push Not at hge
    have hm : 0 ≤ r * s - 1 := by nlinarith
    have ht : s ^ 2 - r ^ 2 ≤ h := by nlinarith
    have he := (mul_le_mul_of_nonneg_right ht hm).trans hb
    have ha : 5 * s / 2 ≤ s ^ 2 - r ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hge) (show 0 ≤ s + 3 * r - 5 / 2 by linarith),
        sq_nonneg (r - 1)]
    have hb2 : 5 * s / 2 ≤ r * (s ^ 2 - r ^ 2) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hb2 (show 0 ≤ s by linarith)]
  have hh : h ≤ 8 := by
    by_cases hlt : r * s < 2
    · nlinarith
    · push Not at hlt
      have hu : r ^ 2 + s ^ 2 ≤ 4 * (r * s) := by nlinarith
      by_contra hgt
      push Not at hgt
      nlinarith [mul_pos (sub_pos.mpr hgt) (show 0 < r * s - 1 by linarith)]
  exact ⟨hsr, hh⟩

private def boxProp (u v : Eis) : Bool :=
  let nu := normZ u
  let nv := normZ v
  if !(1 ≤ nu && nu ≤ 20 && nu ≤ nv && nv ≤ 28) then true else
  let den := 1 + u * v
  let nd := normZ den
  if nd == 0 then true else
  let p := (u ^ 2 + v ^ 2) * conj den
  if p.a % nd != 0 || p.b % nd != 0 then true else
  let k : Eis := ⟨p.a / nd, p.b / nd⟩
  if normZ k > 64 then true else
  let r0 := k.a % 4
  let r1 := k.b % 4
  if !((r0 == 0 && r1 == 0) || (r0 == 0 && r1 == 1) || (r0 == 1 && r1 == 0) || (r0 == 3 && r1 == 3)) then true else
  if normZ (k * u - v) < nv then true else
  k * v - u == 0

private def intsRange (lo hi : ℤ) : List ℤ :=
  (List.range (hi - lo + 1).toNat).map (fun (n : ℕ) => lo + (n : ℤ))

private def vList : List Eis :=
  ((intsRange (-6) 6).flatMap fun va => (intsRange (-6) 6).map fun vb => Eis.mk va vb).filter
    fun v => 1 ≤ normZ v && normZ v ≤ 28

private def uListFor (ua : ℤ) : List Eis :=
  ((intsRange (-5) 5).map fun ub => Eis.mk ua ub).filter
    fun u => 1 ≤ normZ u && normZ u ≤ 20

private theorem box_ua0 : (uListFor 0).all (fun u => vList.all fun v => boxProp u v) = true := by decide
private theorem box_ua1 : (uListFor 1).all (fun u => vList.all fun v => boxProp u v) = true := by decide
private theorem box_ua2 : (uListFor 2).all (fun u => vList.all fun v => boxProp u v) = true := by decide
private theorem box_ua3 : (uListFor 3).all (fun u => vList.all fun v => boxProp u v) = true := by decide
private theorem box_ua4 : (uListFor 4).all (fun u => vList.all fun v => boxProp u v) = true := by decide
private theorem box_ua5 : (uListFor 5).all (fun u => vList.all fun v => boxProp u v) = true := by decide

private theorem mem_intsRange {x lo hi : ℤ} (h1 : lo ≤ x) (h2 : x ≤ hi) :
    x ∈ intsRange lo hi := by
  simp only [intsRange, List.mem_map, List.mem_range]
  exact ⟨(x - lo).toNat, by omega, by omega⟩

private theorem no_sq_neg_one (z : Eis) : z ^ 2 ≠ -1 := by
  intro h
  have ha := congrArg Eis.a h
  have hb := congrArg Eis.b h
  simp only [sq, mul_a, mul_b, neg_a, neg_b, one_a, one_b, neg_zero] at ha hb
  have hfac : z.b * (2 * z.a - z.b) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h0
  · rw [h0] at ha; nlinarith
  · have hzb : z.b = 2 * z.a := by linarith
    rw [hzb] at ha
    have h3 : 3 * z.a ^ 2 = 1 := by linarith
    by_cases hza : z.a = 0
    · rw [hza] at h3; norm_num at h3
    · have : 1 ≤ z.a ^ 2 := by nlinarith [Int.one_le_abs hza, sq_abs z.a]
      nlinarith

private theorem finite_box_half {u v k : Eis}
    (hu0 : 0 ≤ u.a)
    (hu1 : 1 ≤ normN u) (hu20 : normN u ≤ 20)
    (huv : normN u ≤ normN v) (hv28 : normN v ≤ 28)
    (hk64 : normN k ≤ 64)
    (heq : u ^ 2 + v ^ 2 = k * (1 + u * v))
    (hmin : normN v ≤ normN (k * u - v))
    (hsq4 : (k.a % 4 = 0 ∧ k.b % 4 = 0) ∨ (k.a % 4 = 0 ∧ k.b % 4 = 1) ∨
            (k.a % 4 = 1 ∧ k.b % 4 = 0) ∨ (k.a % 4 = 3 ∧ k.b % 4 = 3)) :
    k * v - u = 0 := by
  have huZ : 1 ≤ normZ u ∧ normZ u ≤ 20 := by
    have := normN_cast u; omega
  have hvZ : normZ u ≤ normZ v ∧ normZ v ≤ 28 := by
    have := normN_cast u; have := normN_cast v; omega
  have hkZ : normZ k ≤ 64 := by
    have := normN_cast k; omega
  have hua : u.a ≤ 5 := by
    dsimp only [normZ] at huZ
    have h3 : 3 * u.a ^ 2 ≤ 80 := by nlinarith [sq_nonneg (2 * u.b - u.a)]
    nlinarith
  have hub : -5 ≤ u.b ∧ u.b ≤ 5 := by
    dsimp only [normZ] at huZ
    have h3 : 3 * u.b ^ 2 ≤ 80 := by nlinarith [sq_nonneg (2 * u.a - u.b)]
    constructor <;> nlinarith
  have hva : -6 ≤ v.a ∧ v.a ≤ 6 := by
    dsimp only [normZ] at hvZ
    have h3 : 3 * v.a ^ 2 ≤ 112 := by nlinarith [sq_nonneg (2 * v.b - v.a)]
    constructor <;> nlinarith
  have hvb : -6 ≤ v.b ∧ v.b ≤ 6 := by
    dsimp only [normZ] at hvZ
    have h3 : 3 * v.b ^ 2 ≤ 112 := by nlinarith [sq_nonneg (2 * v.a - v.b)]
    constructor <;> nlinarith
  have hall : boxProp u v = true := by
    have hvmem : v ∈ vList := by
      dsimp only [vList]
      rw [List.mem_filter]
      refine ⟨?_, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
      rw [List.mem_flatMap]
      refine ⟨v.a, mem_intsRange hva.1 hva.2, ?_⟩
      rw [List.mem_map]
      exact ⟨v.b, mem_intsRange hvb.1 hvb.2, rfl⟩
    have humem : u ∈ uListFor u.a := by
      dsimp only [uListFor]
      rw [List.mem_filter]
      refine ⟨?_, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
      rw [List.mem_map]
      exact ⟨u.b, mem_intsRange hub.1 hub.2, rfl⟩
    have hua_cases : u.a = 0 ∨ u.a = 1 ∨ u.a = 2 ∨ u.a = 3 ∨ u.a = 4 ∨ u.a = 5 := by omega
    rcases hua_cases with h | h | h | h | h | h
    · rw [h] at humem
      exact List.all_eq_true.mp (List.all_eq_true.mp box_ua0 u humem) v hvmem
    · rw [h] at humem
      exact List.all_eq_true.mp (List.all_eq_true.mp box_ua1 u humem) v hvmem
    · rw [h] at humem
      exact List.all_eq_true.mp (List.all_eq_true.mp box_ua2 u humem) v hvmem
    · rw [h] at humem
      exact List.all_eq_true.mp (List.all_eq_true.mp box_ua3 u humem) v hvmem
    · rw [h] at humem
      exact List.all_eq_true.mp (List.all_eq_true.mp box_ua4 u humem) v hvmem
    · rw [h] at humem
      exact List.all_eq_true.mp (List.all_eq_true.mp box_ua5 u humem) v hvmem
  have hd_ne : 1 + u * v ≠ 0 := by
    intro h0
    have huv1 : u * v = -1 := by linear_combination h0
    rw [h0, mul_zero] at heq
    have hu2 : (u ^ 2) ^ 2 = -1 := by
      have h1 : u ^ 2 * (u ^ 2 + v ^ 2) = 0 := by rw [heq, mul_zero]
      have h2 : (u * v) ^ 2 = 1 := by rw [huv1]; ring
      linear_combination h1 - h2
    exact no_sq_neg_one (u ^ 2) hu2
  have hnd_pos : 0 < normZ (1 + u * v) := by
    have := normN_pos hd_ne; have := normN_cast (1 + u * v); omega
  have hprod : (u ^ 2 + v ^ 2) * conj (1 + u * v) = ⟨normZ (1 + u * v) * k.a, normZ (1 + u * v) * k.b⟩ := by
    rw [heq, mul_assoc, mul_conj]
    apply Eis.ext <;> simp <;> ring
  have hpa : ((u ^ 2 + v ^ 2) * conj (1 + u * v)).a = normZ (1 + u * v) * k.a := congrArg Eis.a hprod
  have hpb : ((u ^ 2 + v ^ 2) * conj (1 + u * v)).b = normZ (1 + u * v) * k.b := congrArg Eis.b hprod
  have hmod_a : ((u ^ 2 + v ^ 2) * conj (1 + u * v)).a % normZ (1 + u * v) = 0 := by
    rw [hpa, Int.mul_emod_right]
  have hmod_b : ((u ^ 2 + v ^ 2) * conj (1 + u * v)).b % normZ (1 + u * v) = 0 := by
    rw [hpb, Int.mul_emod_right]
  have hdiv_a : ((u ^ 2 + v ^ 2) * conj (1 + u * v)).a / normZ (1 + u * v) = k.a := by
    rw [hpa, Int.mul_ediv_cancel_left _ hnd_pos.ne']
  have hdiv_b : ((u ^ 2 + v ^ 2) * conj (1 + u * v)).b / normZ (1 + u * v) = k.b := by
    rw [hpb, Int.mul_ediv_cancel_left _ hnd_pos.ne']
  have hdiv_eq : (⟨((u ^ 2 + v ^ 2) * conj (1 + u * v)).a / normZ (1 + u * v),
      ((u ^ 2 + v ^ 2) * conj (1 + u * v)).b / normZ (1 + u * v)⟩ : Eis) = k := by
    apply Eis.ext
    · exact hdiv_a
    · exact hdiv_b
  have hminZ : normZ v ≤ normZ (k * u - v) := by
    have := normN_cast v; have := normN_cast (k * u - v); omega
  have hcond1 : (1 ≤ normZ u && normZ u ≤ 20 && normZ u ≤ normZ v && normZ v ≤ 28) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hsq4_b : ((k.a % 4 == 0 && k.b % 4 == 0) || (k.a % 4 == 0 && k.b % 4 == 1) ||
      (k.a % 4 == 1 && k.b % 4 == 0) || (k.a % 4 == 3 && k.b % 4 == 3)) = true := by
    rcases hsq4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  dsimp only [boxProp] at hall
  rw [hcond1] at hall
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    show (normZ (1 + u * v) == 0) = false from by simp [hnd_pos.ne'],
    hmod_a, hmod_b, bne_self_eq_false, Bool.or_self, hdiv_a, hdiv_b,
    show ¬ (normZ k > 64) by omega, hsq4_b,
    show ¬ (normZ (k * u - v) < normZ v) by omega, beq_iff_eq] at hall
  exact hall

private theorem finite_box {u v k : Eis}
    (hu1 : 1 ≤ normN u) (hu20 : normN u ≤ 20)
    (huv : normN u ≤ normN v) (hv28 : normN v ≤ 28)
    (hk64 : normN k ≤ 64)
    (heq : u ^ 2 + v ^ 2 = k * (1 + u * v))
    (hmin : normN v ≤ normN (k * u - v))
    (hsq4 : (k.a % 4 = 0 ∧ k.b % 4 = 0) ∨ (k.a % 4 = 0 ∧ k.b % 4 = 1) ∨
            (k.a % 4 = 1 ∧ k.b % 4 = 0) ∨ (k.a % 4 = 3 ∧ k.b % 4 = 3)) :
    k * v - u = 0 := by
  by_cases hu0 : 0 ≤ u.a
  · exact finite_box_half hu0 hu1 hu20 huv hv28 hk64 heq hmin hsq4
  · have hneg := finite_box_half (u := -u) (v := -v) (k := k) (by simp; omega)
      (by rwa [normN_neg]) (by rwa [normN_neg]) (by rwa [normN_neg, normN_neg]) (by rwa [normN_neg])
      hk64 (by linear_combination heq)
      (by rw [normN_neg, show k * -u - -v = -(k * u - v) by ring, normN_neg]; exact hmin) hsq4
    linear_combination -hneg

private theorem sq_mod4 (x : Eis) :
    ((x ^ 2).a % 4 = 0 ∧ (x ^ 2).b % 4 = 0) ∨ ((x ^ 2).a % 4 = 0 ∧ (x ^ 2).b % 4 = 1) ∨
    ((x ^ 2).a % 4 = 1 ∧ (x ^ 2).b % 4 = 0) ∨ ((x ^ 2).a % 4 = 3 ∧ (x ^ 2).b % 4 = 3) := by
  set qa := x.a / 4
  set ra := x.a % 4
  set qb := x.b / 4
  set rb := x.b % 4
  have hxa : x.a = 4 * qa + ra := (Int.mul_ediv_add_emod x.a 4).symm
  have hxb : x.b = 4 * qb + rb := (Int.mul_ediv_add_emod x.b 4).symm
  have ha : (x ^ 2).a % 4 = (ra * ra - rb * rb) % 4 := by
    have h1 : (x ^ 2).a = (ra * ra - rb * rb) + 4 * (4 * qa ^ 2 + 2 * qa * ra - 4 * qb ^ 2 - 2 * qb * rb) := by
      simp only [sq, mul_a]; rw [hxa, hxb]; ring
    rw [h1, Int.add_mul_emod_self_left]
  have hb : (x ^ 2).b % 4 = (2 * ra * rb - rb * rb) % 4 := by
    have h1 : (x ^ 2).b = (2 * ra * rb - rb * rb) +
        4 * (8 * qa * qb + 2 * qa * rb + 2 * ra * qb - 4 * qb ^ 2 - 2 * qb * rb) := by
      simp only [sq, mul_b]; rw [hxa, hxb]; ring
    rw [h1, Int.add_mul_emod_self_left]
  rw [ha, hb]
  have h1 : ra = 0 ∨ ra = 1 ∨ ra = 2 ∨ ra = 3 := by omega
  have h2 : rb = 0 ∨ rb = 1 ∨ rb = 2 ∨ rb = 3 := by omega
  rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
    rw [h1, h2] <;> decide

private theorem k_mod4_of_eq {k x α : Eis} (h4 : (4 : Eis) ∣ α)
    (heq : x ^ 2 + α ^ 2 = k * (1 + α * x)) :
    (k.a % 4 = 0 ∧ k.b % 4 = 0) ∨ (k.a % 4 = 0 ∧ k.b % 4 = 1) ∨
    (k.a % 4 = 1 ∧ k.b % 4 = 0) ∨ (k.a % 4 = 3 ∧ k.b % 4 = 3) := by
  obtain ⟨w, rfl⟩ := h4
  have hdiff : k - x ^ 2 = (4 : Eis) * (w * (4 * w - k * x)) := by linear_combination -heq
  set z := w * (4 * w - k * x)
  have hda : k.a % 4 = (x ^ 2).a % 4 := by
    have h1 : k.a - (x ^ 2).a = 4 * z.a := by
      have := congrArg Eis.a hdiff
      simp only [sub_a, mul_a, four_a, four_b, zero_mul, sub_zero] at this
      exact this
    omega
  have hdb : k.b % 4 = (x ^ 2).b % 4 := by
    have h1 : k.b - (x ^ 2).b = 4 * z.b := by
      have := congrArg Eis.b hdiff
      simp only [sub_b, mul_b, four_a, four_b, zero_mul, add_zero, sub_zero] at this
      exact this
    omega
  rw [hda, hdb]
  exact sq_mod4 x

private inductive Reach (k : Eis) (p : Eis × Eis) : Eis × Eis → Prop
  | refl : Reach k p p
  | swap {u v} : Reach k p (u, v) → Reach k p (v, u)
  | jump {u v} : Reach k p (u, v) → Reach k p (u, k * u - v)

private theorem reach_trans {k : Eis} {p q r : Eis × Eis}
    (hpq : Reach k p q) (hqr : Reach k q r) : Reach k p r := by
  induction hqr with
  | refl => exact hpq
  | swap _ ih => exact Reach.swap ih
  | jump _ ih => exact Reach.jump ih

private theorem reach_symm {k : Eis} {p q : Eis × Eis} (h : Reach k p q) : Reach k q p := by
  induction h with
  | refl => exact Reach.refl
  | swap _ ih => exact reach_trans (Reach.swap Reach.refl) ih
  | @jump u v _ ih =>
    have h1 : Reach k (u, k * u - v) (u, v) := by
      have h2 := Reach.jump (k := k) (p := (u, k * u - v)) Reach.refl
      have heq : k * u - (k * u - v) = v := by ring
      rwa [heq] at h2
    exact reach_trans h1 ih

private theorem reach_eq {k u v u' v' : Eis} (h : Reach k (u, v) (u', v'))
    (hp : u ^ 2 + v ^ 2 = k * (1 + u * v)) :
    u' ^ 2 + v' ^ 2 = k * (1 + u' * v') := by
  have hgen : ∀ {p q : Eis × Eis}, Reach k p q →
      p.1 ^ 2 + p.2 ^ 2 = k * (1 + p.1 * p.2) →
      q.1 ^ 2 + q.2 ^ 2 = k * (1 + q.1 * q.2) := by
    intro p q hr
    induction hr with
    | refl => exact id
    | swap _ ih => intro h0; linear_combination ih h0
    | jump _ ih => intro h0; dsimp only; linear_combination ih h0
  exact hgen h hp

private theorem box_bound_imag {u v k : Eis}
    (hr1 : 1 ≤ ‖toC u‖) (hrs : ‖toC u‖ ≤ ‖toC v‖) (hh8 : ‖toC k‖ ≤ 8)
    (hhc : ‖toC v‖ * ‖toC v‖ ≤ ‖toC u‖ ^ 2 + ‖toC k‖)
    (hcomplex_eq : toC k = toC v / toC u + toC u / toC v - toC k / (toC u * toC v))
    (hkb : k.b ≠ 0) :
    normN u ≤ 20 ∧ normN v ≤ 28 := by
  set r : ℝ := ‖toC u‖
  set s : ℝ := ‖toC v‖
  set h : ℝ := ‖toC k‖
  have him_k : (4 / 5 : ℝ) ≤ |(toC k).im| := by
    rw [toC_im, abs_mul]
    have hkb1 : (1 : ℝ) ≤ |(k.b : ℝ)| := by
      have : (1 : ℤ) ≤ |k.b| := Int.one_le_abs hkb
      exact_mod_cast this
    have hsqrt : (4 / 5 : ℝ) ≤ |Real.sqrt 3 / 2| := by
      rw [abs_of_pos (by positivity)]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 3]
    nlinarith [abs_nonneg (Real.sqrt 3 / 2)]
  set w := toC v / toC u
  have hw_norm : ‖w‖ = s / r := by dsimp only [w]; rw [norm_div]
  have hw_inv : toC u / toC v = w⁻¹ := by dsimp only [w]; rw [inv_div]
  have him_w : |(w + w⁻¹).im| ≤ (s ^ 2 - r ^ 2) / (r * s) := by
    have him_inv : (w⁻¹).im = -(w.im / Complex.normSq w) := by simp [Complex.inv_im, neg_div]
    have h1 : (w + w⁻¹).im = w.im * (1 - 1 / Complex.normSq w) := by
      rw [Complex.add_im, him_inv]; ring
    rw [h1, abs_mul]
    have hnsq : Complex.normSq w = (s / r) ^ 2 := by rw [← Complex.sq_norm, hw_norm]
    have hfac_nn : 0 ≤ 1 - 1 / Complex.normSq w := by
      rw [hnsq]
      have hrpos : 0 < r := by linarith
      have hspos : 0 < s := by linarith
      have h1le : 1 ≤ (s / r) ^ 2 := by
        rw [div_pow, one_le_div (by positivity)]
        nlinarith
      have : 1 / (s / r) ^ 2 ≤ 1 := div_le_one_of_le₀ h1le (by positivity)
      linarith
    rw [abs_of_nonneg hfac_nn]
    have hwim_le : |w.im| ≤ s / r := (Complex.abs_im_le_norm w).trans_eq hw_norm
    calc |w.im| * (1 - 1 / Complex.normSq w)
        ≤ (s / r) * (1 - 1 / Complex.normSq w) := mul_le_mul_of_nonneg_right hwim_le hfac_nn
      _ = (s ^ 2 - r ^ 2) / (r * s) := by
          rw [hnsq]
          have hr0 : r ≠ 0 := by linarith
          have hs0 : s ≠ 0 := by linarith
          field_simp [hr0, hs0]
  have him_rem : |(toC k / (toC u * toC v)).im| ≤ h / (r * s) :=
    (Complex.abs_im_le_norm _).trans_eq (by rw [norm_div, norm_mul])
  have him_bound : (4 / 5 : ℝ) ≤ (s ^ 2 - r ^ 2) / (r * s) + h / (r * s) := by
    have htri : |(toC k).im| ≤ |(w + w⁻¹).im| + |(toC k / (toC u * toC v)).im| := by
      have h1 : toC k = w + w⁻¹ - toC k / (toC u * toC v) := by
        rw [← hw_inv]; exact hcomplex_eq
      calc |(toC k).im| = |(w + w⁻¹ - toC k / (toC u * toC v)).im| :=
            congrArg (fun z : ℂ => |z.im|) h1
        _ = |(w + w⁻¹).im - (toC k / (toC u * toC v)).im| := by rw [Complex.sub_im]
        _ ≤ |(w + w⁻¹).im| + |(toC k / (toC u * toC v)).im| := abs_sub _ _
    linarith
  have hmul_rs : (4 / 5 : ℝ) * (r * s) ≤ s ^ 2 - r ^ 2 + h := by
    have hrs_pos : 0 < r * s := by nlinarith
    have h1 := mul_le_mul_of_nonneg_right him_bound hrs_pos.le
    have hr0 : r ≠ 0 := by linarith
    have hs0 : s ≠ 0 := by linarith
    have h2 : ((s ^ 2 - r ^ 2) / (r * s) + h / (r * s)) * (r * s) = s ^ 2 - r ^ 2 + h := by
      field_simp [hr0, hs0]
    linarith
  have hs2_le : s ^ 2 ≤ r ^ 2 + h := by nlinarith
  have hr2_20 : r ^ 2 ≤ 20 := by nlinarith
  have hs2_28 : s ^ 2 ≤ 28 := by nlinarith
  rw [norm_toC_sq] at hr2_20 hs2_28
  exact ⟨by exact_mod_cast hr2_20, by exact_mod_cast hs2_28⟩

private theorem box_bound_real_ge3 {u v k : Eis}
    (hr1 : 1 ≤ ‖toC u‖) (hrs : ‖toC u‖ ≤ ‖toC v‖) (hh3 : 3 ≤ ‖toC k‖) (hh8 : ‖toC k‖ ≤ 8)
    (hhc : ‖toC v‖ * ‖toC v‖ ≤ ‖toC u‖ ^ 2 + ‖toC k‖)
    (hcomplex_eq : toC k = toC v / toC u + toC u / toC v - toC k / (toC u * toC v)) :
    normN u ≤ 20 ∧ normN v ≤ 28 := by
  set r : ℝ := ‖toC u‖
  set s : ℝ := ‖toC v‖
  set h : ℝ := ‖toC k‖
  have hs2_le : s ^ 2 ≤ r ^ 2 + h := by nlinarith
  have htri : h ≤ s / r + r / s + h / (r * s) := by
    have h1 : h ≤ ‖toC v / toC u + toC u / toC v‖ + ‖toC k / (toC u * toC v)‖ := by
      calc h = ‖toC v / toC u + toC u / toC v - toC k / (toC u * toC v)‖ := by rw [← hcomplex_eq]
        _ ≤ ‖toC v / toC u + toC u / toC v‖ + ‖toC k / (toC u * toC v)‖ := norm_sub_le _ _
    have h2 : ‖toC v / toC u + toC u / toC v‖ ≤ s / r + r / s := by
      calc ‖toC v / toC u + toC u / toC v‖ ≤ ‖toC v / toC u‖ + ‖toC u / toC v‖ := norm_add_le _ _
        _ = s / r + r / s := by rw [norm_div, norm_div]
    have h3 : ‖toC k / (toC u * toC v)‖ = h / (r * s) := by rw [norm_div, norm_mul]
    linarith
  have hhr2 : h * r ^ 2 ≤ 2 * r ^ 2 + 2 * h := by
    have hrs_pos : 0 < r * s := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right htri hrs_pos.le
    have hr0 : r ≠ 0 := by linarith
    have hs0 : s ≠ 0 := by linarith
    have hsimp : (s / r + r / s + h / (r * s)) * (r * s) = s ^ 2 + r ^ 2 + h := by
      field_simp [hr0, hs0]
    have h4 : h * (r * s) ≤ s ^ 2 + r ^ 2 + h := by linarith
    have hr2_le : r ^ 2 ≤ r * s := by nlinarith
    have h5 : h * r ^ 2 ≤ h * (r * s) := by nlinarith
    have h6 : s ^ 2 + r ^ 2 + h ≤ 2 * r ^ 2 + 2 * h := by linarith
    linarith
  have hr2_20 : r ^ 2 ≤ 20 := by nlinarith
  have hs2_28 : s ^ 2 ≤ 28 := by nlinarith
  rw [norm_toC_sq] at hr2_20 hs2_28
  exact ⟨by exact_mod_cast hr2_20, by exact_mod_cast hs2_28⟩

private theorem box_bound_k_zero {u v : Eis} (hv_ne : v ≠ 0) (heq : u ^ 2 + v ^ 2 = 0) : False := by
  have hsum_sq : (u * conj v) ^ 2 = -((normZ v : Eis) ^ 2) := by
    have h1 : (u ^ 2 + v ^ 2) * (conj v) ^ 2 = 0 := by rw [heq, zero_mul]
    have h2 : v * conj v = (normZ v : Eis) := mul_conj v
    linear_combination h1 - (v * conj v + (normZ v : Eis)) * h2
  have hnv_ne : normZ v ≠ 0 := fun hz => hv_ne (normZ_eq_zero.mp hz)
  set w := u * conj v
  have hwa := congrArg Eis.a hsum_sq
  have hwb := congrArg Eis.b hsum_sq
  simp only [sq, mul_a, mul_b, neg_a, neg_b, intCast_a, intCast_b, mul_zero, sub_zero] at hwa hwb
  have hfac : w.b * (2 * w.a - w.b) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hw0 | hw0
  · rw [hw0] at hwa; nlinarith [sq_pos_of_ne_zero hnv_ne]
  · have hwb2 : w.b = 2 * w.a := by linarith
    rw [hwb2] at hwa
    have h3sq : 3 * w.a ^ 2 = normZ v ^ 2 := by linarith
    have h3sqN : 3 * w.a.natAbs ^ 2 = (normZ v).natAbs ^ 2 := by zify; simp; linarith
    have hwa0 : w.a.natAbs ≠ 0 := by
      intro hz; rw [hz] at h3sqN; simp at h3sqN
      exact hnv_ne (Int.natAbs_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp h3sqN.symm))
    have hodd : Nat.factorization (3 * w.a.natAbs ^ 2) 3 = 1 + 2 * Nat.factorization w.a.natAbs 3 := by
      rw [Nat.factorization_mul (by decide) (pow_ne_zero 2 hwa0), Finsupp.add_apply,
          Nat.Prime.factorization_self (by decide), Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have heven : Nat.factorization ((normZ v).natAbs ^ 2) 3 = 2 * Nat.factorization (normZ v).natAbs 3 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    rw [h3sqN] at hodd
    omega

private theorem box_bound_k_pm1 {u v : Eis} (huv_le : normN u ≤ normN v) {s : Eis}
    (hs : s = 1 ∨ s = -1) (heq : u ^ 2 + v ^ 2 = s * (1 + u * v)) :
    normN u ≤ 20 ∧ normN v ≤ 28 := by
  set f1 : Eis := (2 * u - s * v) + ⟨1, 2⟩ * v
  set f2 : Eis := (2 * u - s * v) - ⟨1, 2⟩ * v
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> ring
  have hfac : f1 * f2 = 4 * s := by
    have hsq3 : (⟨1, 2⟩ : Eis) ^ 2 = -3 := by apply Eis.ext <;> simp [sq]
    have h1 : f1 * f2 = (2 * u - s * v) ^ 2 - (⟨1, 2⟩ : Eis) ^ 2 * v ^ 2 := by dsimp only [f1, f2]; ring
    rw [h1, hsq3]
    linear_combination 4 * heq + v ^ 2 * hs2
  have hn4s : normN (4 * s) = 16 := by
    rcases hs with rfl | rfl
    · rw [mul_one]; rfl
    · rw [mul_neg, mul_one, normN_neg]; rfl
  have hn : normN f1 * normN f2 = 16 := by rw [← normN_mul, hfac, hn4s]
  have hf1 : normN f1 ≤ 16 := by
    have h2pos : 0 < normN f2 := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hn; omega)
    nlinarith
  have hf2 : normN f2 ≤ 16 := by
    have h1pos : 0 < normN f1 := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hn; omega)
    nlinarith
  have hdiff : f1 - f2 = 2 * ⟨1, 2⟩ * v := by dsimp only [f1, f2]; ring
  have hnorm_diff : ‖toC (2 * ⟨1, 2⟩ * v)‖ ≤ 8 := by
    rw [← hdiff, map_sub]
    have h1 : ‖toC f1‖ ≤ 4 := by
      have : ‖toC f1‖ ^ 2 ≤ 16 := by rw [norm_toC_sq]; exact_mod_cast hf1
      nlinarith [norm_nonneg (toC f1)]
    have h2 : ‖toC f2‖ ≤ 4 := by
      have : ‖toC f2‖ ^ 2 ≤ 16 := by rw [norm_toC_sq]; exact_mod_cast hf2
      nlinarith [norm_nonneg (toC f2)]
    exact (norm_sub_le _ _).trans (by linarith)
  have h12v : 12 * normN v ≤ 64 := by
    have h1 : (normN (2 * ⟨1, 2⟩ * v) : ℝ) ≤ 64 := by
      rw [← norm_toC_sq]; nlinarith [norm_nonneg (toC (2 * ⟨1, 2⟩ * v))]
    have h2 : normN (2 * ⟨1, 2⟩ * v) ≤ 64 := by exact_mod_cast h1
    rw [normN_mul, normN_mul, normN_two, show normN ⟨1, 2⟩ = 3 from rfl] at h2
    omega
  omega

private theorem orbit_hits_zero {α x k : Eis}
    (h4 : (4 : Eis) ∣ α) (heq0 : x ^ 2 + α ^ 2 = k * (1 + α * x)) :
    ∃ l : Eis, Reach k (α, x) (0, l) := by
  classical
  have hsq4 := k_mod4_of_eq h4 heq0
  have heq0' : α ^ 2 + x ^ 2 = k * (1 + α * x) := by linear_combination heq0
  by_contra hno0
  push Not at hno0
  let S : ℕ → Prop := fun n => ∃ u v : Eis, Reach k (α, x) (u, v) ∧ normN u + normN v = n
  have hSne : ∃ n, S n := ⟨normN α + normN x, α, x, Reach.refl, rfl⟩
  let nmin := Nat.find hSne
  obtain ⟨u₀, v₀, hreach₀, hsum₀⟩ := Nat.find_spec hSne
  have hmin_all : ∀ u v : Eis, Reach k (α, x) (u, v) → nmin ≤ normN u + normN v :=
    fun u v hr => Nat.find_min' hSne ⟨u, v, hr, rfl⟩
  obtain ⟨u, v, hreach, huv_le, hsum⟩ :
      ∃ u v : Eis, Reach k (α, x) (u, v) ∧ normN u ≤ normN v ∧ normN u + normN v = nmin := by
    by_cases h : normN u₀ ≤ normN v₀
    · exact ⟨u₀, v₀, hreach₀, h, hsum₀⟩
    · exact ⟨v₀, u₀, Reach.swap hreach₀, by omega, by omega⟩
  have hu_ne : u ≠ 0 := fun h0 => hno0 v (h0 ▸ hreach)
  have hv_ne : v ≠ 0 := fun h0 => hno0 u (h0 ▸ Reach.swap hreach)
  have heq : u ^ 2 + v ^ 2 = k * (1 + u * v) := reach_eq hreach heq0'
  have hjump_min : normN v ≤ normN (k * u - v) := by
    have h1 := hmin_all u (k * u - v) (Reach.jump hreach)
    omega
  have h1uv_ne : 1 + u * v ≠ 0 := by
    intro h0
    have huv1 : u * v = -1 := by linear_combination h0
    rw [h0, mul_zero] at heq
    have hu2 : (u ^ 2) ^ 2 = -1 := by
      have h1 : u ^ 2 * (u ^ 2 + v ^ 2) = 0 := by rw [heq, mul_zero]
      have h2 : (u * v) ^ 2 = 1 := by rw [huv1]; ring
      linear_combination h1 - h2
    exact no_sq_neg_one (u ^ 2) hu2
  set r : ℝ := ‖toC u‖
  set s : ℝ := ‖toC v‖
  set z : ℝ := ‖toC (k * u - v)‖
  set h : ℝ := ‖toC k‖
  have hr1 : 1 ≤ r := norm_toC_ge_one hu_ne
  have hrs : r ≤ s := by
    have h1 : r ^ 2 ≤ s ^ 2 := by rw [norm_toC_sq, norm_toC_sq]; exact_mod_cast huv_le
    nlinarith [norm_nonneg (toC u), norm_nonneg (toC v)]
  have hsz : s ≤ z := by
    have h1 : s ^ 2 ≤ z ^ 2 := by rw [norm_toC_sq, norm_toC_sq]; exact_mod_cast hjump_min
    nlinarith [norm_nonneg (toC v), norm_nonneg (toC (k * u - v))]
  have h1uv_ge1 : (1 : ℝ) ≤ ‖toC (1 + u * v)‖ := norm_toC_ge_one h1uv_ne
  have h1uv_ge_rs : r * s - 1 ≤ ‖toC (1 + u * v)‖ := by
    have htri : ‖toC (u * v)‖ ≤ ‖toC (1 + u * v)‖ + ‖toC (1 : Eis)‖ := by
      have : toC (u * v) = toC (1 + u * v) - toC 1 := by simp
      rw [this]
      exact norm_sub_le _ _
    rw [map_mul, norm_mul, map_one, norm_one] at htri
    linarith
  have hu2v2 : h * ‖toC (1 + u * v)‖ ≤ r ^ 2 + s ^ 2 := by
    have h1 : ‖toC (k * (1 + u * v))‖ = ‖toC (u ^ 2 + v ^ 2)‖ := by rw [heq]
    rw [map_mul, norm_mul] at h1
    rw [h1, map_add, map_pow, map_pow]
    calc ‖toC u ^ 2 + toC v ^ 2‖ ≤ ‖toC u ^ 2‖ + ‖toC v ^ 2‖ := norm_add_le _ _
      _ = r ^ 2 + s ^ 2 := by rw [norm_pow, norm_pow]
  have hhk : h ≤ r ^ 2 + s ^ 2 := by
    calc h = h * 1 := (mul_one h).symm
      _ ≤ h * ‖toC (1 + u * v)‖ := mul_le_mul_of_nonneg_left h1uv_ge1 (norm_nonneg _)
      _ ≤ r ^ 2 + s ^ 2 := hu2v2
  have hhb : h * (r * s - 1) ≤ r ^ 2 + s ^ 2 :=
    (mul_le_mul_of_nonneg_left h1uv_ge_rs (norm_nonneg _)).trans hu2v2
  have hhc : s * z ≤ r ^ 2 + h := by
    have hprod : v * (k * u - v) = u ^ 2 - k := by linear_combination -heq
    calc s * z = ‖toC (v * (k * u - v))‖ := by rw [map_mul, norm_mul]
      _ = ‖toC (u ^ 2 - k)‖ := by rw [hprod]
      _ ≤ ‖toC u ^ 2‖ + ‖toC k‖ := by rw [map_sub, map_pow]; exact norm_sub_le _ _
      _ = r ^ 2 + h := by rw [norm_pow]
  obtain ⟨_, hh8⟩ := ratio_bound hr1 hrs hsz hhk hhb hhc
  have hss_le : s * s ≤ r ^ 2 + h := by nlinarith
  have hk64 : normN k ≤ 64 := by
    have h1 : (normN k : ℝ) ≤ 64 := by rw [← norm_toC_sq]; nlinarith [norm_nonneg (toC k)]
    exact_mod_cast h1
  have huC0 : toC u ≠ 0 := by intro h0; have := norm_toC_ge_one hu_ne; rw [h0, norm_zero] at this; linarith
  have hvC0 : toC v ≠ 0 := by intro h0; have := norm_toC_ge_one hv_ne; rw [h0, norm_zero] at this; linarith
  have hcomplex_eq : toC k = toC v / toC u + toC u / toC v - toC k / (toC u * toC v) := by
    have hC := congrArg toC heq
    simp only [map_add, map_mul, map_pow, map_one] at hC
    field_simp [huC0, hvC0]
    linear_combination -hC
  have hbox : normN u ≤ 20 ∧ normN v ≤ 28 := by
    by_cases hkb : k.b ≠ 0
    · exact box_bound_imag hr1 hrs hh8 hss_le hcomplex_eq hkb
    · push Not at hkb
      have hk_norm_eq : normN k = k.a.natAbs ^ 2 := by
        zify; rw [normN_cast]; dsimp only [normZ]; rw [hkb]; simp [sq]
      have hh_eq : h = |(k.a : ℝ)| := by
        have h1 : h ^ 2 = (k.a : ℝ) ^ 2 := by
          rw [norm_toC_sq, hk_norm_eq]; push_cast; simp
        nlinarith [norm_nonneg (toC k), abs_nonneg (k.a : ℝ), sq_abs (k.a : ℝ)]
      by_cases hka3 : 3 ≤ k.a.natAbs
      · have hh3 : 3 ≤ h := by
          rw [hh_eq]
          have h1 : (3 : ℤ) ≤ (k.a.natAbs : ℤ) := by exact_mod_cast hka3
          rw [Int.natCast_natAbs] at h1
          exact_mod_cast h1
        exact box_bound_real_ge3 hr1 hrs hh3 hh8 hss_le hcomplex_eq
      · have hka_cases : k.a = 0 ∨ k.a = 1 ∨ k.a = -1 ∨ k.a = 2 ∨ k.a = -2 := by omega
        rcases hka_cases with h0 | h1 | hm1 | h2 | hm2
        · exfalso
          have hk0 : k = 0 := by apply Eis.ext <;> simp [h0, hkb]
          rw [hk0, zero_mul] at heq
          exact box_bound_k_zero hv_ne heq
        · have hk1 : k = 1 := by apply Eis.ext <;> simp [h1, hkb]
          rw [hk1] at heq
          exact box_bound_k_pm1 huv_le (Or.inl rfl) heq
        · have hkm1 : k = -1 := by apply Eis.ext <;> simp [hm1, hkb]
          rw [hkm1] at heq
          exact box_bound_k_pm1 huv_le (Or.inr rfl) heq
        · exfalso
          have hk2 : k = 2 := by apply Eis.ext <;> simp [h2, hkb]
          rw [hk2] at heq
          have hsq2 : (u - v) ^ 2 = 2 := by linear_combination heq
          have hn2 : normN (u - v) ^ 2 = 4 := by rw [← normN_pow, hsq2]; exact normN_two
          exact normN_ne_two (u - v) (by nlinarith)
        · exfalso
          have hkm2 : k = -2 := by apply Eis.ext <;> simp [hm2, hkb]
          rw [hkm2] at heq
          have hsq2 : (u + v) ^ 2 = -2 := by linear_combination heq
          have hn2 : normN (u + v) ^ 2 = 4 := by rw [← normN_pow, hsq2, normN_neg]; exact normN_two
          exact normN_ne_two (u + v) (by nlinarith)
  have hkv0 : k * v - u = 0 :=
    finite_box (normN_pos hu_ne) hbox.1 huv_le hbox.2 hk64 heq hjump_min hsq4
  have hreach0 : Reach k (α, x) (0, v) := by
    have h1 := Reach.jump (Reach.swap hreach)
    rw [hkv0] at h1
    exact Reach.swap h1
  exact hno0 v hreach0

private def seqPair (k : Eis) : ℕ → Eis × Eis
  | 0 => (0, 1)
  | j + 1 =>
    let p := seqPair k j
    (p.2, k * p.2 - p.1)

private def seq (k : Eis) (j : ℕ) : Eis := (seqPair k j).1

private theorem seq_zero (k : Eis) : seq k 0 = 0 := rfl
private theorem seq_one (k : Eis) : seq k 1 = 1 := rfl
private theorem seq_succ_snd (k : Eis) (j : ℕ) : (seqPair k j).2 = seq k (j + 1) := rfl
private theorem seq_rec (k : Eis) (j : ℕ) :
    seq k (j + 2) = k * seq k (j + 1) - seq k j := rfl

private theorem seq_step (k : Eis) (i j : ℕ) :
    seq k (i + j + 1) = seq k (i + 1) * seq k (j + 1) - seq k i * seq k j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [seq_zero, seq_one]
  | one =>
    have h2 : seq k 2 = k := by rw [show (2 : ℕ) = 0 + 2 from rfl, seq_rec, seq_one, seq_zero]; ring
    rw [h2, seq_one, show i + 1 + 1 = i + 2 by omega, seq_rec]
    ring
  | more j ih1 ih2 =>
    have h1 : i + (j + 2) + 1 = (i + j + 1) + 2 := by omega
    rw [h1, seq_rec, show i + j + 1 + 1 = i + (j + 1) + 1 by omega, ih2, ih1]
    rw [seq_rec k (j + 1), seq_rec k j]
    ring

private theorem seq_dvd_mul (k : Eis) (d m : ℕ) : seq k d ∣ seq k (m * d) := by
  induction m with
  | zero => simp [seq_zero]
  | succ m ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [seq_zero]
    · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      have heq : (m + 1) * (d' + 1) = m * (d' + 1) + d' + 1 := by ring
      rw [heq, seq_step]
      exact dvd_sub (dvd_mul_of_dvd_right (dvd_refl _) _) (dvd_mul_of_dvd_left ih _)

private theorem seq_dvd {k : Eis} {d j : ℕ} (h : d ∣ j) : seq k d ∣ seq k j := by
  obtain ⟨m, rfl⟩ := h
  rw [mul_comm]
  exact seq_dvd_mul k d m

private theorem zero_orbit_inv (l : Eis) {p : Eis × Eis} (h : Reach (l ^ 2) (0, l) p) :
    ∃ (s : Eis) (j : ℕ), (s = 1 ∨ s = -1) ∧
      ((p.1 = s * l * seq (l ^ 2) j ∧ p.2 = s * l * seq (l ^ 2) (j + 1)) ∨
       (p.1 = s * l * seq (l ^ 2) (j + 1) ∧ p.2 = s * l * seq (l ^ 2) j)) := by
  induction h with
  | refl =>
    exact ⟨1, 0, Or.inl rfl, Or.inl ⟨by simp [seq_zero], by simp [seq_one]⟩⟩
  | swap _ ih =>
    obtain ⟨s, j, hs, h1 | h2⟩ := ih
    · exact ⟨s, j, hs, Or.inr ⟨h1.2, h1.1⟩⟩
    · exact ⟨s, j, hs, Or.inl ⟨h2.2, h2.1⟩⟩
  | @jump u v _ ih =>
    obtain ⟨s, j, hs, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ := ih
    · cases j with
      | zero =>
        refine ⟨-s, 0, ?_, Or.inl ⟨?_, ?_⟩⟩
        · rcases hs with rfl | rfl <;> simp
        · simp [seq_zero] at hu ⊢; exact hu
        · simp [seq_zero, seq_one] at hu hv ⊢; rw [hu, hv]; ring
      | succ j' =>
        refine ⟨s, j', hs, Or.inr ⟨hu, ?_⟩⟩
        dsimp only at hu hv ⊢
        rw [hu, hv, seq_rec]
        ring
    · refine ⟨s, j + 1, hs, Or.inl ⟨hu, ?_⟩⟩
      dsimp only at hu hv ⊢
      rw [hu, hv, seq_rec]
      ring

private theorem alpha_not_cube {t : ℕ} (ht : 0 < t) (z : Eis) :
    z ^ 3 ≠ (t : Eis) * lam := by
  intro hz
  have hα_ne : (t : Eis) * lam ≠ 0 :=
    mul_ne_zero (by intro h; have := congrArg Eis.a h; simp at this; omega)
      (by intro h; have := congrArg Eis.a h; simp [lam] at this)
  have hz_ne : z ≠ 0 := fun h0 => hα_ne (by rw [← hz, h0]; simp)
  have hconj : (conj z) ^ 3 = -(ω ^ 2) * z ^ 3 := by
    rw [← conj_pow, hz, conj_mul, show conj (t : Eis) = (t : Eis) by apply Eis.ext <;> simp [conj], conj_lam]
    ring
  let g := EuclideanDomain.gcd z (conj z)
  have hg_ne : g ≠ 0 := fun h0 => hz_ne ((EuclideanDomain.gcd_eq_zero_iff.mp h0).1)
  obtain ⟨u, hu⟩ := EuclideanDomain.gcd_dvd_left z (conj z)
  obtain ⟨v, hv⟩ := EuclideanDomain.gcd_dvd_right z (conj z)
  have huv_eq : v ^ 3 = -(ω ^ 2) * u ^ 3 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hg_ne)
    calc g ^ 3 * v ^ 3 = (g * v) ^ 3 := by ring
      _ = (conj z) ^ 3 := by rw [← hv]
      _ = -(ω ^ 2) * (g * u) ^ 3 := by rw [hconj, hu]
      _ = g ^ 3 * (-(ω ^ 2) * u ^ 3) := by ring
  have hu_unit : IsUnit u := by
    have hcop : IsRelPrime u v := by
      intro d hdu hdv
      have hdg : g * d ∣ g := EuclideanDomain.dvd_gcd (by rw [hu]; exact mul_dvd_mul_left g hdu)
        (by rw [hv]; exact mul_dvd_mul_left g hdv)
      obtain ⟨w, hw⟩ := hdg
      have hdw : d * w = 1 := mul_left_cancel₀ hg_ne (by linear_combination hw.symm)
      exact isUnit_iff_exists_inv.mpr ⟨w, hdw⟩
    have hu_dvd_v3 : u ∣ v ^ 3 := ⟨-(ω ^ 2) * u ^ 2, by linear_combination huv_eq⟩
    exact isUnit_of_dvd_one ((hcop.pow_right).dvd_of_dvd_mul_left (by simpa using hu_dvd_v3))
  obtain ⟨u', hu'⟩ := hu_unit
  set w := v * (u'⁻¹ : Eisˣ)
  have hw3 : w ^ 3 = -(ω ^ 2) := by
    dsimp only [w]
    rw [mul_pow, huv_eq]
    have hinv : u * (u'⁻¹ : Eisˣ) = 1 := by rw [← hu']; exact u'.mul_inv
    calc -(ω ^ 2) * u ^ 3 * (u'⁻¹ : Eisˣ) ^ 3 = -(ω ^ 2) * (u * (u'⁻¹ : Eisˣ)) ^ 3 := by ring
      _ = -(ω ^ 2) := by rw [hinv, one_pow, mul_one]
  have hwn : normN w = 1 := by
    have h1 : normN w ^ 3 = 1 := by rw [← normN_pow, hw3, normN_neg, normN_pow, normN_omega, one_pow]
    have : normN w ≤ 1 := by nlinarith [sq_nonneg (normN w)]
    have : normN w ≠ 0 := by intro h0; rw [h0] at h1; norm_num at h1
    omega
  rcases unit_cases hwn with h | h | h | h | h | h
  all_goals
    rw [h] at hw3
    have hc := congrArg Eis.b hw3
    simp [ω, pow_succ] at hc

private theorem seq_mod_two_omega (j : ℕ) :
    ((2 : Eis) ∣ seq ω j ↔ 5 ∣ j) ∧ ((2 : Eis) ∣ seq (ω ^ 2) j ↔ 5 ∣ j) := by
  have hper : ∀ k : Eis, (k = ω ∨ k = ω ^ 2) → ∀ n : ℕ,
      ((2 : Eis) ∣ seq k n ↔ 5 ∣ n) := by
    intro k hk n
    have hstep5 : ∀ m : ℕ, (2 : Eis) ∣ seq k (m + 5) - seq k m := by
      intro m
      have h5 : seq k (m + 5) = (k ^ 4 - 3 * k ^ 2 + 1) * seq k (m + 1) - (k ^ 3 - 2 * k) * seq k m := by
        rw [seq_rec k (m + 3), seq_rec k (m + 2), seq_rec k (m + 1), seq_rec k m]; ring
      rw [h5]
      rcases hk with rfl | rfl
      · have h1 : ω ^ 4 - 3 * ω ^ 2 + 1 = 2 * ⟨2, 2⟩ := by apply Eis.ext <;> simp [ω, pow_succ]
        have h2 : ω ^ 3 - 2 * ω + 1 = 2 * ⟨1, -1⟩ := by apply Eis.ext <;> simp [ω, pow_succ]
        refine ⟨⟨2, 2⟩ * seq ω (m + 1) - ⟨1, -1⟩ * seq ω m, ?_⟩
        linear_combination h1 * seq ω (m + 1) - h2 * seq ω m
      · have h1 : (ω ^ 2) ^ 4 - 3 * (ω ^ 2) ^ 2 + 1 = 2 * ⟨0, -2⟩ := by apply Eis.ext <;> simp [ω, pow_succ]
        have h2 : (ω ^ 2) ^ 3 - 2 * (ω ^ 2) + 1 = 2 * ⟨2, 1⟩ := by apply Eis.ext <;> simp [ω, pow_succ]
        refine ⟨⟨0, -2⟩ * seq (ω ^ 2) (m + 1) - ⟨2, 1⟩ * seq (ω ^ 2) m, ?_⟩
        linear_combination h1 * seq (ω ^ 2) (m + 1) - h2 * seq (ω ^ 2) m
    have hmod : ∀ m : ℕ, (2 : Eis) ∣ seq k m ↔ (2 : Eis) ∣ seq k (m % 5) := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ihm =>
        by_cases hm : m < 5
        · rw [Nat.mod_eq_of_lt hm]
        · have hsub := hstep5 (m - 5)
          rw [Nat.sub_add_cancel (by omega)] at hsub
          have hiff : (2 : Eis) ∣ seq k m ↔ (2 : Eis) ∣ seq k (m - 5) := by
            constructor
            · intro h; simpa using dvd_sub h hsub
            · intro h; simpa using dvd_add hsub h
          rw [hiff, ihm (m - 5) (by omega), show (m - 5) % 5 = m % 5 by omega]
    have hbase : ∀ r < 5, (2 : Eis) ∣ seq k r ↔ r = 0 := by
      intro r hr
      rcases hk with rfl | rfl
      · interval_cases r <;> simp [seq, seqPair, ω, two_dvd_iff]
      · interval_cases r <;> simp [seq, seqPair, ω, sq, two_dvd_iff]
    rw [hmod n, hbase (n % 5) (Nat.mod_lt n (by decide)), Nat.dvd_iff_mod_eq_zero]
  exact ⟨hper ω (Or.inl rfl) j, hper (ω ^ 2) (Or.inr rfl) j⟩

private theorem seq_mod_lam_one {k : Eis} (hk : lam ∣ k - 1) (j : ℕ) :
    lam ∣ seq k j ↔ 3 ∣ j := by
  have hstep3 : ∀ m : ℕ, lam ∣ seq k (m + 3) + seq k m := by
    intro m
    have h3 : seq k (m + 3) + seq k m = (k ^ 2 - 1) * seq k (m + 1) - (k - 1) * seq k m := by
      rw [seq_rec k (m + 1), seq_rec k m]; ring
    rw [h3]
    have hsq : lam ∣ k ^ 2 - 1 := by
      have : k ^ 2 - 1 = (k - 1) * (k + 1) := by ring
      rw [this]; exact dvd_mul_of_dvd_left hk _
    exact dvd_sub (dvd_mul_of_dvd_left hsq _) (dvd_mul_of_dvd_left hk _)
  have hmod : ∀ m : ℕ, lam ∣ seq k m ↔ lam ∣ seq k (m % 3) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ihm =>
      by_cases hm : m < 3
      · rw [Nat.mod_eq_of_lt hm]
      · have hsub := hstep3 (m - 3)
        rw [Nat.sub_add_cancel (by omega)] at hsub
        have hiff : lam ∣ seq k m ↔ lam ∣ seq k (m - 3) := by
          constructor
          · intro h; simpa using dvd_sub hsub h
          · intro h; simpa using dvd_sub hsub h
        rw [hiff, ihm (m - 3) (by omega), show (m - 3) % 3 = m % 3 by omega]
  rw [hmod j, Nat.dvd_iff_mod_eq_zero]
  have hlt : j % 3 < 3 := Nat.mod_lt j (by decide)
  interval_cases (j % 3)
  · simp [seq_zero]
  · simp [seq_one, lam_dvd_iff]
  · have h2 : seq k 2 = k := by rw [show (2 : ℕ) = 0 + 2 from rfl, seq_rec, seq_one, seq_zero]; ring
    rw [h2]
    simp only [OfNat.ofNat_ne_zero, iff_false]
    intro hdk
    have h1 : lam ∣ (1 : Eis) := by
      have := dvd_sub hdk hk
      simpa using this
    rw [lam_dvd_iff] at h1
    simp at h1

private theorem seq_mod_two_one {k : Eis} (hk : (2 : Eis) ∣ k - 1) (j : ℕ) :
    (2 : Eis) ∣ seq k j ↔ 3 ∣ j := by
  have hstep3 : ∀ m : ℕ, (2 : Eis) ∣ seq k (m + 3) + seq k m := by
    intro m
    have h3 : seq k (m + 3) + seq k m = (k ^ 2 - 1) * seq k (m + 1) - (k - 1) * seq k m := by
      rw [seq_rec k (m + 1), seq_rec k m]; ring
    rw [h3]
    have hsq : (2 : Eis) ∣ k ^ 2 - 1 := by
      have : k ^ 2 - 1 = (k - 1) * (k + 1) := by ring
      rw [this]; exact dvd_mul_of_dvd_left hk _
    exact dvd_sub (dvd_mul_of_dvd_left hsq _) (dvd_mul_of_dvd_left hk _)
  have hmod : ∀ m : ℕ, (2 : Eis) ∣ seq k m ↔ (2 : Eis) ∣ seq k (m % 3) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ihm =>
      by_cases hm : m < 3
      · rw [Nat.mod_eq_of_lt hm]
      · have hsub := hstep3 (m - 3)
        rw [Nat.sub_add_cancel (by omega)] at hsub
        have hiff : (2 : Eis) ∣ seq k m ↔ (2 : Eis) ∣ seq k (m - 3) := by
          constructor
          · intro h; simpa using dvd_sub hsub h
          · intro h; simpa using dvd_sub hsub h
        rw [hiff, ihm (m - 3) (by omega), show (m - 3) % 3 = m % 3 by omega]
  rw [hmod j, Nat.dvd_iff_mod_eq_zero]
  have hlt : j % 3 < 3 := Nat.mod_lt j (by decide)
  interval_cases (j % 3)
  · simp [seq_zero]
  · simp [seq_one, two_dvd_iff]
  · have h2 : seq k 2 = k := by rw [show (2 : ℕ) = 0 + 2 from rfl, seq_rec, seq_one, seq_zero]; ring
    rw [h2]
    simp only [OfNat.ofNat_ne_zero, iff_false]
    intro hdk
    have h1 : (2 : Eis) ∣ (1 : Eis) := by
      have := dvd_sub hdk hk
      simpa using this
    rw [two_dvd_iff] at h1
    norm_num at h1

private theorem seq_mod_two_congr {k₁ k₂ : Eis} (h : (2 : Eis) ∣ k₁ - k₂) (j : ℕ) :
    (2 : Eis) ∣ seq k₁ j - seq k₂ j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [seq_zero]
  | one => simp [seq_one]
  | more j ih1 ih2 =>
    rw [seq_rec k₁ j, seq_rec k₂ j]
    have hrew : (k₁ * seq k₁ (j + 1) - seq k₁ j) - (k₂ * seq k₂ (j + 1) - seq k₂ j) =
        (k₁ - k₂) * seq k₁ (j + 1) + k₂ * (seq k₁ (j + 1) - seq k₂ (j + 1)) - (seq k₁ j - seq k₂ j) := by ring
    rw [hrew]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right ih2 _)) ih1

private theorem seq_growth {k : Eis} (hk : 3 ≤ ‖toC k‖) :
    ∀ n : ℕ, 2 * ‖toC (seq k n)‖ ≤ ‖toC (seq k (n + 1))‖ := by
  intro n
  induction n with
  | zero => simp [seq_zero, seq_one]
  | succ n ih =>
    have h1 : ‖toC (k * seq k (n + 1))‖ - ‖toC (seq k n)‖ ≤ ‖toC (seq k (n + 2))‖ := by
      rw [seq_rec, map_sub]
      exact norm_sub_norm_le _ _
    rw [map_mul, norm_mul] at h1
    nlinarith [norm_nonneg (toC (seq k n)), norm_nonneg (toC (seq k (n + 1)))]

private theorem seq_odd_mod_k (k : Eis) : ∀ m : ℕ,
    k ∣ seq k (2 * m + 1) - (-1 : Eis) ^ m := by
  intro m
  induction m with
  | zero => simp [seq_one]
  | succ m ih =>
    have hstep : seq k (2 * (m + 1) + 1) = k * seq k (2 * m + 2) - seq k (2 * m + 1) :=
      seq_rec k (2 * m + 1)
    rw [hstep, pow_succ]
    have hrew : k * seq k (2 * m + 2) - seq k (2 * m + 1) - (-1 : Eis) ^ m * -1 =
        k * seq k (2 * m + 2) - (seq k (2 * m + 1) - (-1 : Eis) ^ m) := by ring
    rw [hrew]
    exact dvd_sub (dvd_mul_right k _) ih

private theorem only_two_three_normN {a c : ℕ} {z : Eis}
    (h : z ∣ ((2 ^ a * 3 ^ c : ℕ) : Eis) * lam) :
    ∀ p : ℕ, p.Prime → p ∣ normN z → p = 2 ∨ p = 3 := by
  intro p hp hpd
  obtain ⟨w, hw⟩ := h
  have hn : normN z ∣ 3 * (2 ^ a * 3 ^ c) ^ 2 := by
    refine ⟨normN w, ?_⟩
    rw [← normN_mul, ← hw, normN_mul, normN_natCast, normN_lam, mul_comm]
  have hp_dvd : p ∣ 3 * (2 ^ a * 3 ^ c) ^ 2 := hpd.trans hn
  rcases hp.dvd_mul.mp hp_dvd with hp3 | hp23
  · right; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp3
  · have h1 := hp.dvd_of_dvd_pow hp23
    rcases hp.dvd_mul.mp h1 with hp2 | hp3
    · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp2)
    · right; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow hp3)

private theorem eq_two_pow_mul_unit_of_only_two {z : Eis} (hz : z ≠ 0)
    (honly : ∀ p : ℕ, p.Prime → p ∣ normN z → p = 2) :
    ∃ (e : ℕ) (u : Eis), normN u = 1 ∧ z = (2 : Eis) ^ e * u := by
  induction hn : normN z using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    by_cases h1 : n = 1
    · exact ⟨0, z, h1 ▸ hn, by simp⟩
    · have hn2 : 2 ≤ n := by have := normN_pos hz; omega
      have hq : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hq2 : n.minFac = 2 := honly n.minFac hq (hn ▸ Nat.minFac_dvd n)
      have h2n : 2 ∣ normN z := by rw [hn, ← hq2]; exact Nat.minFac_dvd n
      obtain ⟨w, rfl⟩ := two_dvd_of_two_dvd_normN h2n
      have hw_ne : w ≠ 0 := fun h0 => hz (by rw [h0, mul_zero])
      have hwn : normN w < n := by rw [normN_mul, normN_two] at hn; have := normN_pos hw_ne; omega
      have honly' : ∀ p : ℕ, p.Prime → p ∣ normN w → p = 2 := by
        intro p hp hpwd
        exact honly p hp (by rw [normN_mul]; exact dvd_mul_of_dvd_right hpwd _)
      obtain ⟨e, u, hu, rfl⟩ := ih (normN w) hwn hw_ne honly' rfl
      exact ⟨e + 1, u, hu, by rw [pow_succ']; ring⟩

private theorem eq_lam_pow_mul_unit_of_only_three {z : Eis} (hz : z ≠ 0)
    (honly : ∀ p : ℕ, p.Prime → p ∣ normN z → p = 3) :
    ∃ (e : ℕ) (u : Eis), normN u = 1 ∧ z = lam ^ e * u := by
  induction hn : normN z using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    by_cases h1 : n = 1
    · exact ⟨0, z, h1 ▸ hn, by simp⟩
    · have hn2 : 2 ≤ n := by have := normN_pos hz; omega
      have hq : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hq3 : n.minFac = 3 := honly n.minFac hq (hn ▸ Nat.minFac_dvd n)
      have h3n : 3 ∣ normN z := by rw [hn, ← hq3]; exact Nat.minFac_dvd n
      obtain ⟨w, rfl⟩ := lam_dvd_of_three_dvd_normN h3n
      have hw_ne : w ≠ 0 := fun h0 => hz (by rw [h0, mul_zero])
      have hwn : normN w < n := by rw [normN_mul, normN_lam] at hn; have := normN_pos hw_ne; omega
      have honly' : ∀ p : ℕ, p.Prime → p ∣ normN w → p = 3 := by
        intro p hp hpwd
        exact honly p hp (by rw [normN_mul]; exact dvd_mul_of_dvd_right hpwd _)
      obtain ⟨e, u, hu, rfl⟩ := ih (normN w) hwn hw_ne honly' rfl
      exact ⟨e + 1, u, hu, by rw [pow_succ']; ring⟩

private theorem normN_seq_15 : normN (seq ω 15) = 90768 ∧ normN (seq (ω ^ 2) 15) = 90768 := by
  decide

private theorem kill_d5 {k : Eis} (hk_C3 : (3 : ℝ) ≤ ‖toC k‖)
    (h2notk : ¬ (2 : Eis) ∣ k)
    (hsd_only2 : ∀ p : ℕ, p.Prime → p ∣ normN (seq k 5) → p = 2) : False := by
  have hseq5 : seq k 5 = (k ^ 2 - k - 1) * (k ^ 2 + k - 1) := by
    rw [seq_rec k 3, seq_rec k 2, seq_rec k 1, seq_rec k 0, seq_one, seq_zero]; ring
  have hf1_norm : 25 ≤ normN (k ^ 2 - k - 1) := by
    have h1 : (5 : ℝ) ≤ ‖toC (k ^ 2 - k - 1)‖ := by
      have h2 : ‖toC (k ^ 2)‖ - ‖toC (k + 1)‖ ≤ ‖toC (k ^ 2 - k - 1)‖ := by
        have : toC (k ^ 2 - k - 1) = toC (k ^ 2) - toC (k + 1) := by simp; ring
        rw [this]; exact norm_sub_norm_le _ _
      have h3 : ‖toC (k + 1)‖ ≤ ‖toC k‖ + 1 := by
        rw [map_add, map_one]; exact (norm_add_le _ _).trans (by rw [norm_one])
      rw [map_pow, norm_pow] at h2
      nlinarith
    have hsq : (25 : ℝ) ≤ (normN (k ^ 2 - k - 1) : ℝ) := by rw [← norm_toC_sq]; nlinarith
    exact_mod_cast hsq
  have hf2_norm : 25 ≤ normN (k ^ 2 + k - 1) := by
    have h1 : (5 : ℝ) ≤ ‖toC (k ^ 2 + k - 1)‖ := by
      have h2 : ‖toC (k ^ 2)‖ - ‖toC (-(k - 1))‖ ≤ ‖toC (k ^ 2 + k - 1)‖ := by
        have : toC (k ^ 2 + k - 1) = toC (k ^ 2) - toC (-(k - 1)) := by simp; ring
        rw [this]; exact norm_sub_norm_le _ _
      rw [map_neg, norm_neg] at h2
      have h3 : ‖toC (k - 1)‖ ≤ ‖toC k‖ + 1 := by
        rw [map_sub, map_one]; exact (norm_sub_le _ _).trans (by rw [norm_one])
      rw [map_pow, norm_pow] at h2
      nlinarith
    have hsq : (25 : ℝ) ≤ (normN (k ^ 2 + k - 1) : ℝ) := by rw [← norm_toC_sq]; nlinarith
    exact_mod_cast hsq
  obtain ⟨e1, u1, hu1, heq1⟩ := eq_two_pow_mul_unit_of_only_two (z := k ^ 2 - k - 1)
    (fun h0 => by rw [h0] at hf1_norm; simp [normN, normZ] at hf1_norm)
    (fun p hp hpd => hsd_only2 p hp (by rw [hseq5, normN_mul]; exact dvd_mul_of_dvd_left hpd _))
  obtain ⟨e2, u2, hu2, heq2⟩ := eq_two_pow_mul_unit_of_only_two (z := k ^ 2 + k - 1)
    (fun h0 => by rw [h0] at hf2_norm; simp [normN, normZ] at hf2_norm)
    (fun p hp hpd => hsd_only2 p hp (by rw [hseq5, normN_mul]; exact dvd_mul_of_dvd_right hpd _))
  have he1_3 : 3 ≤ e1 := by
    have hn : normN (k ^ 2 - k - 1) = 4 ^ e1 := by rw [heq1, normN_mul, normN_pow, normN_two, hu1, mul_one]
    rw [hn] at hf1_norm; by_contra hlt; have : 4 ^ e1 ≤ 4 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega); omega
  have he2_3 : 3 ≤ e2 := by
    have hn : normN (k ^ 2 + k - 1) = 4 ^ e2 := by rw [heq2, normN_mul, normN_pow, normN_two, hu2, mul_one]
    rw [hn] at hf2_norm; by_contra hlt; have : 4 ^ e2 ≤ 4 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega); omega
  have h4_1 : (4 : Eis) ∣ k ^ 2 - k - 1 := ⟨(2 : Eis) ^ (e1 - 2) * u1, by
    rw [heq1, show (4 : Eis) = 2 ^ 2 by ring, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]⟩
  have h4_2 : (4 : Eis) ∣ k ^ 2 + k - 1 := ⟨(2 : Eis) ^ (e2 - 2) * u2, by
    rw [heq2, show (4 : Eis) = 2 ^ 2 by ring, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]⟩
  have h4_2k : (4 : Eis) ∣ 2 * k := by
    have := dvd_sub h4_2 h4_1
    have hrew : (k ^ 2 + k - 1) - (k ^ 2 - k - 1) = 2 * k := by ring
    rwa [hrew] at this
  obtain ⟨q, hq⟩ := h4_2k
  exact h2notk ⟨q, mul_left_cancel₀ (a := (2 : Eis))
    (by intro h; have := congrArg Eis.a h; simp at this) (by linear_combination hq)⟩

private theorem kill_unit_l {a c : ℕ} (ha : 2 ≤ a) {l s : Eis} {j : ℕ}
    (hs : s = 1 ∨ s = -1) (hl_unit : normN l = 1)
    (hαj : ((2 ^ a * 3 ^ c : ℕ) : Eis) * lam = s * l * seq (l ^ 2) j) : False := by
  set t : ℕ := 2 ^ a * 3 ^ c
  set α : Eis := (t : Eis) * lam
  have ht_pos : 0 < t := by positivity
  have h4t : 4 ∣ t := dvd_mul_of_dvd_left (by
    calc 4 = 2 ^ 2 := by norm_num
      _ ∣ 2 ^ a := Nat.pow_dvd_pow 2 ha) _
  have hα_norm : normN α = 3 * t ^ 2 := by
    dsimp only [α]; rw [normN_mul, normN_natCast, normN_lam, mul_comm]
  have h2α : (2 : Eis) ∣ α := by
    obtain ⟨m, hm⟩ := h4t
    refine ⟨(2 * m : ℕ) * lam, ?_⟩
    dsimp only [α]; rw [hm]; push_cast; ring
  have hlamα : lam ∣ α := dvd_mul_left lam _
  have hseq_dvd_α : seq (l ^ 2) j ∣ α := ⟨s * l, by rw [hαj]; ring⟩
  have hk_cases : l ^ 2 = 1 ∨ l ^ 2 = ω ∨ l ^ 2 = ω ^ 2 := by
    rcases unit_cases hl_unit with rfl | rfl | rfl | rfl | rfl | rfl
    · left; ring
    · left; ring
    · right; right; ring
    · right; right; ring
    · right; left; apply Eis.ext <;> simp [ω, pow_succ]
    · right; left; apply Eis.ext <;> simp [ω, pow_succ]
  have hu_sl : IsUnit (s * l) :=
    isUnit_iff_normN_eq_one.mpr (by
      rw [normN_mul, hl_unit, show normN s = 1 by rcases hs with rfl | rfl <;> decide])
  rcases hk_cases with hk1 | hkω | hkω2
  · have hseq1_le : ∀ n : ℕ, normN (seq 1 n) ≤ 1 := by
      intro n
      have hper6 : ∀ m : ℕ, seq 1 (m + 6) = seq 1 m := by
        intro m
        rw [seq_rec 1 (m + 4), seq_rec 1 (m + 3), seq_rec 1 (m + 2), seq_rec 1 (m + 1), seq_rec 1 m]
        ring
      have hmod6 : ∀ m : ℕ, seq 1 m = seq 1 (m % 6) := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ihm =>
          by_cases hm : m < 6
          · rw [Nat.mod_eq_of_lt hm]
          · calc seq 1 m = seq 1 ((m - 6) + 6) := by rw [Nat.sub_add_cancel (by omega)]
              _ = seq 1 (m - 6) := hper6 (m - 6)
              _ = seq 1 ((m - 6) % 6) := ihm (m - 6) (by omega)
              _ = seq 1 (m % 6) := by rw [show (m - 6) % 6 = m % 6 by omega]
      rw [hmod6 n]
      have hlt : n % 6 < 6 := Nat.mod_lt n (by decide)
      interval_cases (n % 6) <;> decide
    have hnα : normN α ≤ 1 := by
      rw [hαj, hk1, normN_mul, normN_mul, hl_unit, show normN s = 1 by rcases hs with rfl | rfl <;> decide,
          one_mul, one_mul]
      exact hseq1_le j
    rw [hα_norm] at hnα
    have : 4 ≤ t := Nat.le_of_dvd ht_pos h4t
    nlinarith
  · have h2s : (2 : Eis) ∣ seq ω j := by
      rw [← hkω]
      exact (hu_sl.dvd_mul_left).mp (hαj ▸ h2α)
    have h3s : lam ∣ seq ω j := by
      rw [← hkω]
      exact (hu_sl.dvd_mul_left).mp (hαj ▸ hlamα)
    have h5j : 5 ∣ j := (seq_mod_two_omega j).1.mp h2s
    have h3j : 3 ∣ j := (seq_mod_lam_one (by rw [lam_dvd_iff]; simp [ω]) j).mp h3s
    have h15j : 15 ∣ j := (by decide : Nat.Coprime 5 3).mul_dvd_of_dvd_of_dvd h5j h3j
    have hd15 : seq ω 15 ∣ α := by
      have h1 := seq_dvd (k := l ^ 2) h15j
      rw [hkω] at h1
      exact h1.trans (hkω ▸ hseq_dvd_α)
    have h31 : 31 = 2 ∨ 31 = 3 := only_two_three_normN hd15 31 (by decide) (by rw [normN_seq_15.1]; decide)
    omega
  · have h2s : (2 : Eis) ∣ seq (ω ^ 2) j := by
      rw [← hkω2]
      exact (hu_sl.dvd_mul_left).mp (hαj ▸ h2α)
    have h3s : lam ∣ seq (ω ^ 2) j := by
      rw [← hkω2]
      exact (hu_sl.dvd_mul_left).mp (hαj ▸ hlamα)
    have h5j : 5 ∣ j := (seq_mod_two_omega j).2.mp h2s
    have h3j : 3 ∣ j := (seq_mod_lam_one (by rw [lam_dvd_iff]; simp [ω, sq]) j).mp h3s
    have h15j : 15 ∣ j := (by decide : Nat.Coprime 5 3).mul_dvd_of_dvd_of_dvd h5j h3j
    have hd15 : seq (ω ^ 2) 15 ∣ α := by
      have h1 := seq_dvd (k := l ^ 2) h15j
      rw [hkω2] at h1
      exact h1.trans (hkω2 ▸ hseq_dvd_α)
    have h31 : 31 = 2 ∨ 31 = 3 := only_two_three_normN hd15 31 (by decide) (by rw [normN_seq_15.2]; decide)
    omega

private theorem kill_d4 {a c : ℕ} {k : Eis} (hk_C3 : (3 : ℝ) ≤ ‖toC k‖)
    (hd4 : seq k 4 ∣ ((2 ^ a * 3 ^ c : ℕ) : Eis) * lam) : False := by
  have hseq4 : seq k 4 = k * (k ^ 2 - 2) := by
    rw [seq_rec k 2, seq_rec k 1, seq_rec k 0, seq_one, seq_zero]; ring
  have hw_dvd_seq : k ^ 2 - 2 ∣ seq k 4 := ⟨k, by rw [hseq4, mul_comm]⟩
  have hw_dvd : k ^ 2 - 2 ∣ ((2 ^ a * 3 ^ c : ℕ) : Eis) * lam := hw_dvd_seq.trans hd4
  have hw_norm49 : 49 ≤ normN (k ^ 2 - 2) := by
    have htri : (7 : ℝ) ≤ ‖toC (k ^ 2 - 2)‖ := by
      have h1 : ‖toC (k ^ 2)‖ - ‖toC (2 : Eis)‖ ≤ ‖toC (k ^ 2 - 2)‖ := by
        rw [map_sub]; exact norm_sub_norm_le _ _
      have h2 : ‖toC (2 : Eis)‖ = 2 := by
        have : ‖toC (2 : Eis)‖ ^ 2 = 4 := by rw [norm_toC_sq, normN_two]; norm_num
        nlinarith [norm_nonneg (toC (2 : Eis))]
      rw [map_pow, norm_pow] at h1
      nlinarith
    have hsq : (49 : ℝ) ≤ (normN (k ^ 2 - 2) : ℝ) := by rw [← norm_toC_sq]; nlinarith
    exact_mod_cast hsq
  have hnot3 : ¬ 3 ∣ normN (k ^ 2 - 2) := by
    intro h3
    have hlam : lam ∣ k ^ 2 - 2 := lam_dvd_of_three_dvd_normN h3
    rw [lam_dvd_iff] at hlam
    have hmod3 : ((k ^ 2 - 2).a + (k ^ 2 - 2).b) % 3 = 0 := Int.emod_eq_zero_of_dvd hlam
    have hexp : (k ^ 2 - 2).a + (k ^ 2 - 2).b = (k.a + k.b) ^ 2 - 3 * k.b ^ 2 - 2 := by
      simp [sq]; ring
    rw [hexp] at hmod3
    set q := (k.a + k.b) / 3
    set r := (k.a + k.b) % 3
    have hqr : k.a + k.b = 3 * q + r := (Int.mul_ediv_add_emod (k.a + k.b) 3).symm
    have h1 : ((k.a + k.b) ^ 2 - 3 * k.b ^ 2 - 2) % 3 = (r ^ 2 - 2) % 3 := by
      have hrew : (k.a + k.b) ^ 2 - 3 * k.b ^ 2 - 2 =
          (r ^ 2 - 2) + 3 * (3 * q ^ 2 + 2 * q * r - k.b ^ 2) := by rw [hqr]; ring
      rw [hrew, Int.add_mul_emod_self_left]
    rw [h1] at hmod3
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr with hr | hr | hr <;> rw [hr] at hmod3 <;> norm_num at hmod3
  have hw_only2 : ∀ p : ℕ, p.Prime → p ∣ normN (k ^ 2 - 2) → p = 2 := by
    intro p hp hpd
    rcases only_two_three_normN hw_dvd p hp hpd with rfl | rfl
    · rfl
    · exact absurd hpd hnot3
  have hw_ne0 : k ^ 2 - 2 ≠ 0 := fun h0 => by rw [h0, normN_eq_zero.mpr rfl] at hw_norm49; omega
  obtain ⟨e, u, hu, hweq⟩ := eq_two_pow_mul_unit_of_only_two hw_ne0 hw_only2
  have he3 : 3 ≤ e := by
    have hn : normN (k ^ 2 - 2) = 4 ^ e := by
      rw [hweq, normN_mul, normN_pow, normN_two, hu, mul_one]
    rw [hn] at hw_norm49
    by_contra hlt
    have : 4 ^ e ≤ 4 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h4w : (4 : Eis) ∣ k ^ 2 - 2 := by
    refine ⟨(2 : Eis) ^ (e - 2) * u, ?_⟩
    rw [hweq, show (4 : Eis) = 2 ^ 2 by ring, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
  have h2k2 : (2 : Eis) ∣ k ^ 2 := by
    have h2_4 : (2 : Eis) ∣ 4 := ⟨2, by ring⟩
    have h2w : (2 : Eis) ∣ k ^ 2 - 2 := h2_4.trans h4w
    simpa using dvd_add h2w (dvd_refl 2)
  have h2k : (2 : Eis) ∣ k := two_prime.dvd_of_dvd_pow h2k2
  have h4k2 : (4 : Eis) ∣ k ^ 2 := by
    obtain ⟨q, hq⟩ := h2k
    exact ⟨q ^ 2, by rw [hq]; ring⟩
  have h4_2 : (4 : Eis) ∣ 2 := by
    have := dvd_sub h4k2 h4w
    simpa using this
  obtain ⟨q, hq⟩ := h4_2
  have hn : 16 * normN q = 4 := by
    rw [show (16 : ℕ) = normN 4 from rfl, ← normN_mul, ← hq, normN_two]
  omega

private theorem kill_d3 {a c : ℕ} {l s : Eis} {j : ℕ}
    (hs : s = 1 ∨ s = -1) (hl_ne : l ≠ 0) (hl_norm3 : 3 ≤ normN l)
    (hk_C3 : (3 : ℝ) ≤ ‖toC (l ^ 2)‖)
    (hαj : ((2 ^ a * 3 ^ c : ℕ) : Eis) * lam = s * l * seq (l ^ 2) j)
    (hl_dvd_α : l ∣ ((2 ^ a * 3 ^ c : ℕ) : Eis) * lam)
    (hsd_dvd : seq (l ^ 2) 3 ∣ ((2 ^ a * 3 ^ c : ℕ) : Eis) * lam)
    (hcop_l_sd : ∀ p : Eis, Prime p → p ∣ l → ¬ p ∣ seq (l ^ 2) 3) : False := by
  set t : ℕ := 2 ^ a * 3 ^ c
  set α : Eis := (t : Eis) * lam
  set k : Eis := l ^ 2
  have ht_pos : 0 < t := by positivity
  have hseq3 : seq k 3 = (k - 1) * (k + 1) := by
    rw [seq_rec k 1, seq_rec k 0, seq_one, seq_zero]; ring
  have hkm1_norm : 4 ≤ normN (k - 1) := by
    have h1 : (2 : ℝ) ≤ ‖toC (k - 1)‖ := by
      rw [map_sub, map_one]
      have := norm_sub_norm_le (toC k) (toC 1)
      rw [map_one, norm_one] at this; linarith
    have h2 : (4 : ℝ) ≤ (normN (k - 1) : ℝ) := by rw [← norm_toC_sq]; nlinarith
    exact_mod_cast h2
  have hkp1_norm : 4 ≤ normN (k + 1) := by
    have h1 : (2 : ℝ) ≤ ‖toC (k + 1)‖ := by
      rw [map_add, map_one]
      have := norm_sub_norm_le (toC k) (toC (-1))
      rw [map_neg, map_one, norm_neg, norm_one] at this
      have heq : toC k - (-1) = toC k + 1 := by ring
      rw [heq] at this; linarith
    have h2 : (4 : ℝ) ≤ (normN (k + 1) : ℝ) := by rw [← norm_toC_sq]; nlinarith
    exact_mod_cast h2
  by_cases h2sd : (2 : Eis) ∣ seq k 3
  · have h2notl : ¬ (2 : Eis) ∣ l := fun h => hcop_l_sd 2 two_prime h h2sd
    have hl_only3 : ∀ p : ℕ, p.Prime → p ∣ normN l → p = 3 := by
      intro p hp hpd
      rcases only_two_three_normN hl_dvd_α p hp hpd with rfl | rfl
      · exact absurd (two_dvd_of_two_dvd_normN hpd) h2notl
      · rfl
    obtain ⟨el, ul, hul, hleq⟩ := eq_lam_pow_mul_unit_of_only_three hl_ne hl_only3
    have hel1 : 1 ≤ el := by
      by_contra h0
      have h0' : el = 0 := by omega
      rw [h0', pow_zero, one_mul] at hleq
      rw [hleq, hul] at hl_norm3; omega
    have hlam_l : lam ∣ l := ⟨lam ^ (el - 1) * ul, by
      rw [hleq, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hel1]⟩
    have hlam_not_sd : ¬ lam ∣ seq k 3 := hcop_l_sd lam lam_prime hlam_l
    have hsd_only2 : ∀ p : ℕ, p.Prime → p ∣ normN (seq k 3) → p = 2 := by
      intro p hp hpd
      rcases only_two_three_normN hsd_dvd p hp hpd with rfl | rfl
      · rfl
      · exact absurd (lam_dvd_of_three_dvd_normN hpd) hlam_not_sd
    have hkm1_only2 : ∀ p : ℕ, p.Prime → p ∣ normN (k - 1) → p = 2 := fun p hp hpd =>
      hsd_only2 p hp (by rw [hseq3, normN_mul]; exact dvd_mul_of_dvd_left hpd _)
    have hkp1_only2 : ∀ p : ℕ, p.Prime → p ∣ normN (k + 1) → p = 2 := fun p hp hpd =>
      hsd_only2 p hp (by rw [hseq3, normN_mul]; exact dvd_mul_of_dvd_right hpd _)
    obtain ⟨e1, u1, hu1, heq1⟩ := eq_two_pow_mul_unit_of_only_two
      (fun h0 => by rw [h0, normN_eq_zero.mpr rfl] at hkm1_norm; omega) hkm1_only2
    obtain ⟨e2, u2, hu2, heq2⟩ := eq_two_pow_mul_unit_of_only_two
      (fun h0 => by rw [h0, normN_eq_zero.mpr rfl] at hkp1_norm; omega) hkp1_only2
    have he1_pos : 1 ≤ e1 := by
      by_contra h0; have h0' : e1 = 0 := by omega
      rw [heq1, h0', pow_zero, one_mul, hu1] at hkm1_norm; omega
    have he2_pos : 1 ≤ e2 := by
      by_contra h0; have h0' : e2 = 0 := by omega
      rw [heq2, h0', pow_zero, one_mul, hu2] at hkp1_norm; omega
    have hnot_both2 : e1 = 1 ∨ e2 = 1 := by
      by_contra hgt
      have h4_1 : (4 : Eis) ∣ k - 1 := ⟨(2 : Eis) ^ (e1 - 2) * u1, by
        rw [heq1, show (4 : Eis) = 2 ^ 2 by ring, ← mul_assoc, ← pow_add,
            Nat.add_sub_cancel' (by omega)]⟩
      have h4_2 : (4 : Eis) ∣ k + 1 := ⟨(2 : Eis) ^ (e2 - 2) * u2, by
        rw [heq2, show (4 : Eis) = 2 ^ 2 by ring, ← mul_assoc, ← pow_add,
            Nat.add_sub_cancel' (by omega)]⟩
      have h4_diff : (4 : Eis) ∣ 2 := by
        have hrew : (k + 1) - (k - 1) = (2 : Eis) := by ring
        rw [← hrew]
        exact dvd_sub h4_2 h4_1
      obtain ⟨q, hq⟩ := h4_diff
      have hn : 16 * normN q = 4 := by
        rw [show (16 : ℕ) = normN 4 from rfl, ← normN_mul, ← hq, normN_two]
      omega
    have hnorm_pm : normN (k - 1) = 4 ∨ normN (k + 1) = 4 := by
      rcases hnot_both2 with rfl | rfl
      · left; rw [heq1, normN_mul, pow_one, normN_two, hu1, mul_one]
      · right; rw [heq2, normN_mul, pow_one, normN_two, hu2, mul_one]
    have hnorm_k_le : normN k ≤ 9 := by
      have h1 : ‖toC k‖ ≤ 3 := by
        rcases hnorm_pm with hm | hp
        · have h2 : ‖toC (k - 1)‖ = 2 := by
            have : ‖toC (k - 1)‖ ^ 2 = 4 := by rw [norm_toC_sq, hm]; norm_num
            nlinarith [norm_nonneg (toC (k - 1))]
          rw [map_sub, map_one] at h2
          have := norm_sub_norm_le (toC k) (toC 1)
          rw [map_one, norm_one] at this; linarith
        · have h2 : ‖toC (k + 1)‖ = 2 := by
            have : ‖toC (k + 1)‖ ^ 2 = 4 := by rw [norm_toC_sq, hp]; norm_num
            nlinarith [norm_nonneg (toC (k + 1))]
          rw [map_add, map_one] at h2
          have := norm_sub_norm_le (toC k) (toC (-1))
          rw [map_neg, map_one, norm_neg, norm_one] at this
          have heq : toC k - (-1) = toC k + 1 := by ring
          rw [heq] at this; linarith
      have hsq : (normN k : ℝ) ≤ 9 := by rw [← norm_toC_sq]; nlinarith
      exact_mod_cast hsq
    have hel1_eq : el = 1 := by
      have hn : normN k = 3 ^ (2 * el) := by
        dsimp only [k]; rw [hleq, mul_pow, normN_mul, normN_pow, normN_pow, normN_lam, normN_pow, hul,
            one_pow, mul_one, ← pow_mul, mul_comm]
      rw [hn] at hnorm_k_le
      by_contra hne
      have : 4 ≤ 2 * el := by omega
      have : 3 ^ 4 ≤ 3 ^ (2 * el) := Nat.pow_le_pow_right (by omega) this
      omega
    rw [hel1_eq, pow_one] at hleq
    have hks : k = -3 ∨ k = -3 * ω ∨ k = -3 * ω ^ 2 := by
      dsimp only [k]
      rw [hleq, mul_pow, lam_sq]
      rcases unit_cases hul with rfl | rfl | rfl | rfl | rfl | rfl
      · right; left; ring
      · right; left; ring
      · left; apply Eis.ext <;> simp [ω, pow_succ]
      · left; apply Eis.ext <;> simp [ω, pow_succ]
      · right; right; apply Eis.ext <;> simp [ω, pow_succ]
      · right; right; apply Eis.ext <;> simp [ω, pow_succ]
    have hkm3 : k = -3 := by
      rcases hks with hk' | hk' | hk'
      · exact hk'
      all_goals
        exfalso
        rw [hk'] at hnorm_pm
        revert hnorm_pm
        decide
    have hl_pure : conj l = -l := by
      have h3 : (l.a ^ 2 - l.b ^ 2 = -3) ∧ (2 * l.a * l.b - l.b ^ 2 = 0) := by
        have ha := congrArg Eis.a hkm3
        have hb := congrArg Eis.b hkm3
        simp only [k, sq, mul_a, mul_b, neg_a, neg_b, three_a, three_b, neg_zero] at ha hb
        exact ⟨by linarith, by linarith⟩
      have hfac : l.b * (2 * l.a - l.b) = 0 := by linarith [h3.2]
      rcases mul_eq_zero.mp hfac with h0 | h0
      · rw [h0] at h3; nlinarith [h3.1]
      · apply Eis.ext <;> simp [conj] <;> linarith
    have hseq_real : ∀ n : ℕ, conj (seq (-3) n) = seq (-3) n := by
      intro n
      induction n using Nat.twoStepInduction with
      | zero => apply Eis.ext <;> simp [seq_zero, conj]
      | one => apply Eis.ext <;> simp [seq_one, conj]
      | more n ih1 ih2 =>
        rw [seq_rec (-3) n, conj_sub, Eis.conj_mul, ih1, ih2,
            show conj (-3 : Eis) = -3 by apply Eis.ext <;> simp [conj]]
    have hα_pure : conj α = -α := by
      rw [show α = s * l * seq k j from hαj]
      rw [hkm3, Eis.conj_mul, Eis.conj_mul, hl_pure, hseq_real,
          show conj s = s by rcases hs with rfl | rfl <;> apply Eis.ext <;> simp [conj]]
      ring
    have ha_eq := congrArg Eis.a hα_pure
    simp only [α, conj, mul_a, mul_b, natCast_a, natCast_b, lam, neg_a, mul_one,
      mul_neg, add_zero] at ha_eq
    omega
  · have hsd_only3 : ∀ p : ℕ, p.Prime → p ∣ normN (seq k 3) → p = 3 := by
      intro p hp hpd
      rcases only_two_three_normN hsd_dvd p hp hpd with rfl | rfl
      · exact absurd (two_dvd_of_two_dvd_normN hpd) h2sd
      · rfl
    have hkm1_only3 : ∀ p : ℕ, p.Prime → p ∣ normN (k - 1) → p = 3 := fun p hp hpd =>
      hsd_only3 p hp (by rw [hseq3, normN_mul]; exact dvd_mul_of_dvd_left hpd _)
    have hkp1_only3 : ∀ p : ℕ, p.Prime → p ∣ normN (k + 1) → p = 3 := fun p hp hpd =>
      hsd_only3 p hp (by rw [hseq3, normN_mul]; exact dvd_mul_of_dvd_right hpd _)
    obtain ⟨e1, u1, hu1, heq1⟩ := eq_lam_pow_mul_unit_of_only_three
      (fun h0 => by rw [h0, normN_eq_zero.mpr rfl] at hkm1_norm; omega) hkm1_only3
    obtain ⟨e2, u2, hu2, heq2⟩ := eq_lam_pow_mul_unit_of_only_three
      (fun h0 => by rw [h0, normN_eq_zero.mpr rfl] at hkp1_norm; omega) hkp1_only3
    have he1_pos : 1 ≤ e1 := by
      by_contra h0; have h0' : e1 = 0 := by omega
      rw [heq1, h0', pow_zero, one_mul, hu1] at hkm1_norm; omega
    have he2_pos : 1 ≤ e2 := by
      by_contra h0; have h0' : e2 = 0 := by omega
      rw [heq2, h0', pow_zero, one_mul, hu2] at hkp1_norm; omega
    have hlam1 : lam ∣ k - 1 := ⟨lam ^ (e1 - 1) * u1, by
      rw [heq1, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel he1_pos]⟩
    have hlam2 : lam ∣ k + 1 := ⟨lam ^ (e2 - 1) * u2, by
      rw [heq2, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel he2_pos]⟩
    have hlam_diff : lam ∣ (2 : Eis) := by
      have hrew : (k + 1) - (k - 1) = (2 : Eis) := by ring
      rw [← hrew]
      exact dvd_sub hlam2 hlam1
    rw [lam_dvd_iff] at hlam_diff
    norm_num at hlam_diff

private theorem zero_branch_impossible {a c : ℕ} (ha : 2 ≤ a) {x y l : Eis}
    (hx_nu : ¬ IsUnit (1 + (((2 ^ a * 3 ^ c : ℕ) : Eis) * lam) * x))
    (hy_nu : ¬ IsUnit (1 + (((2 ^ a * 3 ^ c : ℕ) : Eis) * lam) * y))
    (hfac : (1 + (((2 ^ a * 3 ^ c : ℕ) : Eis) * lam) * x) *
            (1 + (((2 ^ a * 3 ^ c : ℕ) : Eis) * lam) * y) =
            1 + (((2 ^ a * 3 ^ c : ℕ) : Eis) * lam) ^ 4)
    (hreach : Reach (l ^ 2) (0, l) ((((2 ^ a * 3 ^ c : ℕ) : Eis) * lam), x)) :
    False := by
  set t : ℕ := 2 ^ a * 3 ^ c
  set α : Eis := (t : Eis) * lam
  have ht_pos : 0 < t := by positivity
  have h4t : 4 ∣ t := dvd_mul_of_dvd_left (by
    calc 4 = 2 ^ 2 := by norm_num
      _ ∣ 2 ^ a := Nat.pow_dvd_pow 2 ha) _
  have hα_ne : α ≠ 0 :=
    mul_ne_zero (by intro h; have := congrArg Eis.a h; simp at this; omega)
      (by intro h; have := congrArg Eis.a h; simp [lam] at this)
  have hα_norm : normN α = 3 * t ^ 2 := by
    dsimp only [α]; rw [normN_mul, normN_natCast, normN_lam, mul_comm]
  obtain ⟨s, j₀, hs, hcases⟩ := zero_orbit_inv l hreach
  have hs_cube : s ^ 3 = s := by rcases hs with rfl | rfl <;> ring
  have hcase_j : ∀ j : ℕ, α = s * l * seq (l ^ 2) j →
      (x = s * l * seq (l ^ 2) (j + 1) ∨ (0 < j ∧ x = s * l * seq (l ^ 2) (j - 1))) →
      False := by
    intro j hαj hxj
    have hj_ne0 : j ≠ 0 := by intro h0; rw [h0, seq_zero, mul_zero] at hαj; exact hα_ne hαj
    have hj_ne1 : j ≠ 1 := by
      intro h1
      rw [h1, seq_one, mul_one] at hαj
      rcases hxj with hx2 | ⟨_, hx0⟩
      · rw [h1, show (1 : ℕ) + 1 = 2 from rfl] at hx2
        have hseq2 : seq (l ^ 2) 2 = l ^ 2 := by
          rw [show (2 : ℕ) = 0 + 2 from rfl, seq_rec, seq_one, seq_zero]; ring
        rw [hseq2] at hx2
        have hxα3 : x = α ^ 3 := by
          rw [hαj, hx2]
          calc s * l * l ^ 2 = s * l ^ 3 := by ring
            _ = s ^ 3 * l ^ 3 := by rw [hs_cube]
            _ = (s * l) ^ 3 := by ring
        rw [hxα3] at hfac
        have hne14 : 1 + α ^ 4 ≠ 0 := by
          intro h0
          have h4 : normN (α ^ 4) = 1 := by
            have : α ^ 4 = -1 := by linear_combination h0
            rw [this, normN_neg, normN_one]
          rw [normN_pow, hα_norm] at h4
          have : 4 ≤ t := Nat.le_of_dvd ht_pos h4t
          have h1 : 2 ≤ 3 * t ^ 2 := by nlinarith
          have h2 : 2 ≤ (3 * t ^ 2) ^ 4 := le_trans h1 (Nat.le_self_pow (by decide : 4 ≠ 0) _)
          omega
        have h1y : 1 + α * y = 1 :=
          mul_left_cancel₀ hne14 (by linear_combination hfac)
        exact hy_nu (by rw [h1y]; exact isUnit_one)
      · rw [h1, Nat.sub_self, seq_zero, mul_zero] at hx0
        rw [hx0, mul_zero, add_zero] at hx_nu
        exact hx_nu isUnit_one
    have hj_ne2 : j ≠ 2 := by
      intro h2
      rw [h2] at hαj
      have hseq2 : seq (l ^ 2) 2 = l ^ 2 := by
        rw [show (2 : ℕ) = 0 + 2 from rfl, seq_rec, seq_one, seq_zero]; ring
      rw [hseq2] at hαj
      have hcube : (s * l) ^ 3 = α := by
        calc (s * l) ^ 3 = s ^ 3 * l ^ 3 := by ring
          _ = s * l * l ^ 2 := by rw [hs_cube]; ring
          _ = α := hαj.symm
      exact alpha_not_cube ht_pos (s * l) hcube
    have hj3 : 3 ≤ j := by omega
    have hl_dvd_α : l ∣ α := ⟨s * seq (l ^ 2) j, by rw [hαj]; ring⟩
    have hseq_dvd_α : seq (l ^ 2) j ∣ α := ⟨s * l, by rw [hαj]; ring⟩
    have hl_ne : l ≠ 0 := fun h0 => hα_ne (by rw [hαj, h0, mul_zero, zero_mul])
    by_cases hl_unit : normN l = 1
    · exact kill_unit_l ha hs hl_unit hαj
    · have hl_norm3 : 3 ≤ normN l := by
        have h1 := normN_pos hl_ne
        have h2 := normN_ne_two l
        omega
      set k := l ^ 2
      have hk_norm9 : 9 ≤ normN k := by dsimp only [k]; rw [normN_pow]; nlinarith
      have hk_C3 : (3 : ℝ) ≤ ‖toC k‖ := by
        have : (9 : ℝ) ≤ ‖toC k‖ ^ 2 := by rw [norm_toC_sq]; exact_mod_cast hk_norm9
        nlinarith [norm_nonneg (toC k)]
      by_cases h4j : 4 ∣ j
      · exact kill_d4 hk_C3 ((seq_dvd h4j).trans hseq_dvd_α)
      · have hodd_prime : ∃ d : ℕ, d.Prime ∧ Odd d ∧ d ∣ j := by
          let m := j / 2 ^ j.factorization 2
          have h2dvd : 2 ^ j.factorization 2 ∣ j := Nat.ordProj_dvd j 2
          have hm_mul : 2 ^ j.factorization 2 * m = j := Nat.mul_div_cancel' h2dvd
          have hval_le : j.factorization 2 ≤ 1 := by
            by_contra hgt
            have : 2 ^ 2 ∣ j := (Nat.pow_dvd_pow 2 (by omega)).trans h2dvd
            exact h4j this
          have hm_ge3 : 2 ≤ m := by
            have hpow_le : 2 ^ j.factorization 2 ≤ 2 := by
              have : 2 ^ j.factorization 2 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hval_le
              simpa using this
            nlinarith
          have hm_odd : Odd m := by
            rw [Nat.odd_iff]
            by_contra hev
            have h2m : 2 ∣ m := by omega
            have hnext : 2 ^ (j.factorization 2 + 1) ∣ j := by
              calc 2 ^ (j.factorization 2 + 1) = 2 ^ j.factorization 2 * 2 := pow_succ _ _
                _ ∣ 2 ^ j.factorization 2 * m := mul_dvd_mul_left _ h2m
                _ = j := hm_mul
            have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hj_ne0).mp hnext
            omega
          let d := m.minFac
          have hd_p : d.Prime := Nat.minFac_prime (by omega)
          have hd_m : d ∣ m := Nat.minFac_dvd m
          have hd_j : d ∣ j := hd_m.trans ⟨2 ^ j.factorization 2, by rw [mul_comm, hm_mul]⟩
          have hd_odd : Odd d := by
            rw [Nat.odd_iff] at hm_odd ⊢
            by_contra h
            have h2d : 2 ∣ d := by omega
            have h2m : 2 ∣ m := h2d.trans hd_m
            omega
          exact ⟨d, hd_p, hd_odd, hd_j⟩
        obtain ⟨d, hd_p, hd_odd, hd_j⟩ := hodd_prime
        have hd3 : 3 ≤ d := by
          have := hd_p.two_le
          obtain ⟨r, hr⟩ := hd_odd
          omega
        have hsd_dvd : seq k d ∣ α := (seq_dvd hd_j).trans hseq_dvd_α
        have hsd_gt1 : 1 < normN (seq k d) := by
          have h1 : (2 : ℝ) ≤ ‖toC (seq k 2)‖ := by
            have := seq_growth hk_C3 1
            simpa [seq_one] using this
          have hgrow : ∀ n : ℕ, 2 ≤ n → (2 : ℝ) ≤ ‖toC (seq k n)‖ := by
            intro n hn
            induction n with
            | zero => omega
            | succ n ih =>
              by_cases hn2 : n + 1 = 2
              · rw [hn2]; exact h1
              · have := seq_growth hk_C3 n
                have := ih (by omega)
                linarith
          have h2d := hgrow d (by omega)
          have h4d : (4 : ℝ) ≤ (normN (seq k d) : ℝ) := by rw [← norm_toC_sq]; nlinarith
          have h4dN : 4 ≤ normN (seq k d) := by exact_mod_cast h4d
          omega
        have hsd_ne0 : seq k d ≠ 0 := fun h0 => by rw [h0, normN_eq_zero.mpr rfl] at hsd_gt1; omega
        have hcop_l_sd : ∀ p : Eis, Prime p → p ∣ l → ¬ p ∣ seq k d := by
          intro p hp hpl hpsd
          obtain ⟨r, hr⟩ := hd_odd
          have hmod := seq_odd_mod_k k r
          rw [← hr] at hmod
          have hpk : p ∣ k := hpl.trans ⟨l, by dsimp only [k]; ring⟩
          have hp1 : p ∣ (-1 : Eis) ^ r := by
            have := dvd_sub hpsd (hpk.trans hmod)
            simpa using this
          exact hp.not_isUnit (isUnit_of_dvd_unit hp1 (isUnit_one.neg.pow r))
        by_cases hlam_sd : lam ∣ seq k d
        · have hlam_not_l : ¬ lam ∣ l := fun h => hcop_l_sd lam lam_prime h hlam_sd
          have hlam_k1 : lam ∣ k - 1 := by
            rw [lam_dvd_iff] at hlam_not_l ⊢
            have hr : (l.a + l.b) % 3 = 1 ∨ (l.a + l.b) % 3 = 2 := by
              have : (l.a + l.b) % 3 ≠ 0 := fun h0 => hlam_not_l (Int.dvd_of_emod_eq_zero h0)
              omega
            have h1 : (k - 1).a + (k - 1).b = (l.a + l.b) ^ 2 - 3 * l.b ^ 2 - 1 := by
              dsimp only [k]; simp [sq]; ring
            rw [h1]
            apply Int.dvd_of_emod_eq_zero
            set q := (l.a + l.b) / 3
            set r := (l.a + l.b) % 3
            have hqr : l.a + l.b = 3 * q + r := (Int.mul_ediv_add_emod (l.a + l.b) 3).symm
            have h2 : ((l.a + l.b) ^ 2 - 3 * l.b ^ 2 - 1) % 3 = (r ^ 2 - 1) % 3 := by
              have hrew : (l.a + l.b) ^ 2 - 3 * l.b ^ 2 - 1 =
                  (r ^ 2 - 1) + 3 * (3 * q ^ 2 + 2 * q * r - l.b ^ 2) := by rw [hqr]; ring
              rw [hrew, Int.add_mul_emod_self_left]
            rw [h2]
            rcases hr with hr | hr <;> rw [hr] <;> decide
          have h3d : 3 ∣ d := (seq_mod_lam_one hlam_k1 d).mp hlam_sd
          have hd3_eq : d = 3 := ((Nat.prime_dvd_prime_iff_eq (by decide) hd_p).mp h3d).symm
          subst hd3_eq
          exact kill_d3 hs hl_ne hl_norm3 hk_C3 hαj hl_dvd_α hsd_dvd hcop_l_sd
        · have hsd_only2 : ∀ p : ℕ, p.Prime → p ∣ normN (seq k d) → p = 2 := by
            intro p hp hpd
            rcases only_two_three_normN hsd_dvd p hp hpd with rfl | rfl
            · rfl
            · exact absurd (lam_dvd_of_three_dvd_normN hpd) hlam_sd
          have h2sd : (2 : Eis) ∣ seq k d := by
            obtain ⟨e, u, hu, hseq_eq⟩ := eq_two_pow_mul_unit_of_only_two hsd_ne0 hsd_only2
            have he1 : 1 ≤ e := by
              by_contra h0; have h0' : e = 0 := by omega
              rw [hseq_eq, h0', pow_zero, one_mul, hu] at hsd_gt1; omega
            exact ⟨(2 : Eis) ^ (e - 1) * u, by rw [hseq_eq, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel he1]⟩
          have h2notl : ¬ (2 : Eis) ∣ l := fun h => hcop_l_sd 2 two_prime h h2sd
          have h2notk : ¬ (2 : Eis) ∣ k := fun hk2 => h2notl (two_prime.dvd_of_dvd_pow hk2)
          have hk_mod2 : (2 : Eis) ∣ k - 1 ∨ (2 : Eis) ∣ k - ω ∨ (2 : Eis) ∣ k - ω ^ 2 := by
            rw [two_dvd_iff] at h2notk
            have ha : k.a % 2 = 0 ∨ k.a % 2 = 1 := by omega
            have hb : k.b % 2 = 0 ∨ k.b % 2 = 1 := by omega
            rcases ha with ha | ha <;> rcases hb with hb | hb
            · exfalso; exact h2notk ⟨Int.dvd_of_emod_eq_zero ha, Int.dvd_of_emod_eq_zero hb⟩
            · right; left; rw [two_dvd_iff]; simp [ω]; omega
            · left; rw [two_dvd_iff]; simp; omega
            · right; right; rw [two_dvd_iff]; simp [ω, sq]; omega
          rcases hk_mod2 with hk1 | hkω | hkω2
          · have h3d : 3 ∣ d := (seq_mod_two_one hk1 d).mp h2sd
            have hd3_eq : d = 3 := ((Nat.prime_dvd_prime_iff_eq (by decide) hd_p).mp h3d).symm
            subst hd3_eq
            exact kill_d3 hs hl_ne hl_norm3 hk_C3 hαj hl_dvd_α hsd_dvd hcop_l_sd
          · have h2sω : (2 : Eis) ∣ seq ω d := by
              have hdiff := seq_mod_two_congr hkω d
              simpa using dvd_sub h2sd hdiff
            have h5d : 5 ∣ d := (seq_mod_two_omega d).1.mp h2sω
            have hd5 : d = 5 := ((Nat.prime_dvd_prime_iff_eq (by decide) hd_p).mp h5d).symm
            subst hd5
            exact kill_d5 hk_C3 h2notk hsd_only2
          · have h2sω : (2 : Eis) ∣ seq (ω ^ 2) d := by
              have hdiff := seq_mod_two_congr hkω2 d
              simpa using dvd_sub h2sd hdiff
            have h5d : 5 ∣ d := (seq_mod_two_omega d).2.mp h2sω
            have hd5 : d = 5 := ((Nat.prime_dvd_prime_iff_eq (by decide) hd_p).mp h5d).symm
            subst hd5
            exact kill_d5 hk_C3 h2notk hsd_only2
  rcases hcases with ⟨hα_eq, hx_eq⟩ | ⟨hα_eq, hx_eq⟩
  · exact hcase_j j₀ hα_eq (Or.inl hx_eq)
  · exact hcase_j (j₀ + 1) hα_eq (Or.inr ⟨Nat.succ_pos j₀, by simpa using hx_eq⟩)

theorem no_proper_congruent_factor {a c : ℕ} (ha : 2 ≤ a) {x y : Eis}
    (hx_nu : ¬ IsUnit (1 + (((2 ^ a * 3 ^ c : ℕ) : Eis) * lam) * x))
    (hy_nu : ¬ IsUnit (1 + (((2 ^ a * 3 ^ c : ℕ) : Eis) * lam) * y))
    (hfac : (1 + (((2 ^ a * 3 ^ c : ℕ) : Eis) * lam) * x) *
            (1 + (((2 ^ a * 3 ^ c : ℕ) : Eis) * lam) * y) =
            1 + (((2 ^ a * 3 ^ c : ℕ) : Eis) * lam) ^ 4) :
    False := by
  have h4α : (4 : Eis) ∣ ((2 ^ a * 3 ^ c : ℕ) : Eis) * lam := by
    have h4t : 4 ∣ 2 ^ a * 3 ^ c := dvd_mul_of_dvd_left (by
      calc 4 = 2 ^ 2 := by norm_num
        _ ∣ 2 ^ a := Nat.pow_dvd_pow 2 ha) _
    obtain ⟨m, hm⟩ := h4t
    refine ⟨(m : Eis) * lam, ?_⟩
    rw [hm]; push_cast; ring
  have hα_ne : ((2 ^ a * 3 ^ c : ℕ) : Eis) * lam ≠ 0 := by
    intro h0
    have hn : normN (((2 ^ a * 3 ^ c : ℕ) : Eis) * lam) = 0 := by rw [h0]; rfl
    rw [normN_mul, normN_natCast, normN_lam] at hn
    have : 0 < 2 ^ a * 3 ^ c := by positivity
    nlinarith
  have haux : ∀ (α : Eis), α = ((2 ^ a * 3 ^ c : ℕ) : Eis) * lam →
      (4 : Eis) ∣ α → α ≠ 0 →
      ¬ IsUnit (1 + α * x) → ¬ IsUnit (1 + α * y) →
      (1 + α * x) * (1 + α * y) = 1 + α ^ 4 → False := by
    intro α hαeq h4 hne hx hy hf
    have hxy_sum : x + y = α * (α ^ 2 - x * y) := by
      apply mul_left_cancel₀ hne
      linear_combination hf
    have heq : x ^ 2 + α ^ 2 = (α ^ 2 - x * y) * (1 + α * x) := by
      linear_combination x * hxy_sum
    obtain ⟨l, hreach⟩ := orbit_hits_zero h4 heq
    have h0 := reach_eq hreach (by linear_combination heq : α ^ 2 + x ^ 2 = (α ^ 2 - x * y) * (1 + α * x))
    have hl2 : l ^ 2 = α ^ 2 - x * y := by linear_combination h0
    rw [← hl2] at hreach
    subst hαeq
    exact zero_branch_impossible ha hx hy hf (reach_symm hreach)
  exact haux _ rfl h4α hα_ne hx_nu hy_nu hfac

end Vieta

open Eis

end CmSingleFieldAux
