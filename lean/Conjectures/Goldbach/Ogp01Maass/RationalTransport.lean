import Conjectures.Goldbach.Ogp01Maass.Part9Convolution
import Conjectures.Goldbach.Anon01Shift.Modular

noncomputable section
namespace MaassReduction.Harcos
open scoped ComplexConjugate

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ}

-- The inverse displacement is common to both dilations.
def inverted (q : ℕ) (d : ℤ) (z : ℂ) : ℂ :=
  -(d:ℂ)/q - 1/((q:ℂ)^2*z)

lemma inverted_im {q : ℕ} (d : ℤ) (z : ℂ) :
    (inverted q d z).im = z.im / Complex.normSq z / (q:ℝ)^2 := by
  rw [inverted, mul_comm ((q:ℂ)^2), ← div_div, one_div, ← Complex.ofReal_natCast,
    ← Complex.ofReal_pow, Complex.sub_im, Complex.div_ofReal_im, Complex.div_ofReal_im,
    Complex.inv_im]
  simp [neg_div]

lemma inverted_pos {q r : ℕ} (d : ℤ) {z : ℂ} (hq : 0 < q) (hr : 0 < r)
    (hz : 0 < z.im) : 0 < ((r:ℂ)*inverted q d z).im := by
  have hne : z ≠ 0 := fun h => by simp [h] at hz
  have hsq := Complex.normSq_pos.mpr hne
  simp only [Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero,inverted_im]
  positivity

set_option maxHeartbeats 600000 in
lemma inverted_action {q r c : ℕ} {u d v : ℤ} {z : ℂ} (hq : 0 < q) (hq' : q = r*c)
    (hv : u*d-1 = (q:ℤ)*v) (hz : 0 < z.im) :
    ((u:ℂ)*(r*inverted q d z) + ((r:ℤ)*v:ℤ)) /
      ((c:ℂ)*(r*inverted q d z) + d) = r*((u:ℂ)/q+z) := by
  have hne : z ≠ 0 := fun h => by simp [h] at hz
  have hqn : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hqrc : (c:ℂ)*r = q := by exact_mod_cast (Nat.mul_comm c r).trans hq'.symm
  have hvc : (u:ℂ)*d-1 = (q:ℂ)*v := by exact_mod_cast hv
  have hden : (c:ℂ)*(r*inverted q d z) + d = -1/((q:ℂ)*z) := by
    rw [← mul_assoc, hqrc, inverted]
    field_simp
    ring
  rw [hden, div_eq_iff (div_ne_zero (by norm_num) (mul_ne_zero hqn hne) : (-1:ℂ)/((q:ℂ)*z) ≠ 0), inverted]
  push_cast
  field_simp
  linear_combination -(r:ℂ)*q*z*hvc

theorem rational_single (H : Form χ f a) {q r : ℕ} {u d : ℤ} {z : ℂ}
    (hq : 0 < q) (hdiv : N*r ∣ q) (hud : u*d ≡ 1 [ZMOD (q:ℤ)]) (hz : 0 < z.im) :
    f (r*((u:ℂ)/q+z)) = χ (d : ZMod N)*f (r*inverted q d z) := by
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp hud.symm
  obtain ⟨k,hk⟩ := hdiv
  have he : q = r*(N*k) := by rw [hk,Nat.mul_comm N r,Nat.mul_assoc]
  have hr : 0 < r := by by_contra! h; simp [he,Nat.eq_zero_of_le_zero h] at hq
  have hd : u*d-(r*v)*(↑(N*k):ℤ) = 1 := by
    rw [he] at hv
    push_cast at hv ⊢
    linear_combination hv
  have h := (H.modular _ _ _ _ hd).1 (Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _))
    _ (inverted_pos d hq hr hz)
  rw [Int.cast_natCast, inverted_action hq he hv hz] at h
  exact h

lemma character_cancel (χ : DirichletCharacter ℂ N) {q : ℕ} {u d : ℤ}
    (hdiv : N ∣ q) (hud : u*d ≡ 1 [ZMOD (q:ℤ)]) :
    χ (d : ZMod N)*conj (χ (d : ZMod N)) = 1 := by
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (1-u*d) N).mpr
    ((Int.natCast_dvd_natCast.mpr hdiv).trans (Int.modEq_iff_dvd.mp hud))
  rw [Int.cast_sub, Int.cast_one, Int.cast_mul, sub_eq_zero, mul_comm] at hd
  have hu : IsUnit (d:ZMod N) := isUnit_of_dvd_one ⟨u,hd⟩
  have hnorm : ‖χ (d:ZMod N)‖ = 1 := χ.unit_norm_eq_one hu.unit
  rw [Complex.mul_conj, ← Complex.sq_norm, hnorm]
  simp

theorem rational_transport (H : Form χ f a) {q r p : ℕ} {u d : ℤ} {z w : ℂ}
    (hq : 0 < q) (hdiv : N*r*p ∣ q) (hud : u*d ≡ 1 [ZMOD (q:ℤ)])
    (hz : 0 < z.im) (hw : 0 < w.im) :
    f (r*((u:ℂ)/q + z)) * conj (f (p*((u:ℂ)/q + w))) =
      f (r*inverted q d z) * conj (f (p*inverted q d w)) := by
  have hr : N*r ∣ q := (dvd_mul_right _ _).trans hdiv
  have hp : N*p ∣ q := (dvd_mul_right _ r).trans (by rwa [mul_right_comm])
  have hN : N ∣ q := (dvd_mul_right _ _).trans hr
  rw [rational_single H hq hr hud hz, rational_single H hq hp hud hw, map_mul,
    mul_mul_mul_comm, character_cancel χ hN hud,one_mul]

-- At denominators coprime to the level, move the samples to the cusp zero.
def cuspZero (q r : ℕ) (c : ℤ) (z : ℂ) : ℂ :=
  (c:ℂ)/q - 1/((q:ℂ)^2*r*z)

lemma cuspZero_eq (q r : ℕ) (c : ℤ) (z : ℂ) :
    cuspZero q r c z = inverted q (-c) (r*z) := by
  simp [cuspZero,inverted,mul_assoc]

lemma cuspZero_pos {q r : ℕ} (c : ℤ) {z : ℂ} (hq : 0 < q) (hr : 0 < r)
    (hz : 0 < z.im) : 0 < (cuspZero q r c z).im := by
  rw [cuspZero_eq]
  simpa using inverted_pos (-c) hq one_pos
    (show 0 < ((r:ℂ)*z).im by simp; positivity)

lemma negative_inverse_pos {y : ℂ} (hy : 0 < y.im) : 0 < (-1/y).im := by
  have hne : y ≠ 0 := fun h => by simp [h] at hy
  rw [neg_div,one_div,Complex.neg_im,Complex.inv_im,neg_div,neg_neg]
  exact div_pos hy (Complex.normSq_pos.mpr hne)

lemma cusp_compose (A B C D : ℂ) {y : ℂ} (hy : y ≠ 0) :
    ((-A)*(-1/y)+B)/(C*(-1/y)+D) = (B*y+A)/(D*y+ -C) := by
  rw [← div_div_div_cancel_right₀ hy (B*y+A) (D*y+ -C)]
  congr 1 <;> field_simp <;> ring

set_option maxHeartbeats 600000 in
lemma cusp_action {q r : ℕ} {u c v : ℤ} {z : ℂ} (hq : 0 < q) (hr : 0 < r)
    (hv : -1-c*(r*u) = (q:ℤ)*v) (hz : 0 < z.im) :
    ((↑(-v):ℂ)*(-1/cuspZero q r c z) + ((r:ℤ)*u:ℤ)) /
      ((c:ℂ)*(-1/cuspZero q r c z) + q) = r*((u:ℂ)/q+z) := by
  have hy := cuspZero_pos c hq hr hz
  have hne : cuspZero q r c z ≠ 0 := fun h => by simp [h] at hy
  have h1 : (r*u:ℤ)*(-c)-1 = (q:ℤ)*v := by linear_combination hv
  have h2 := inverted_action hq (one_mul q).symm h1
    (show 0 < ((r:ℂ)*z).im by simp; positivity)
  simp only [Nat.cast_one, one_mul, ← cuspZero_eq, Int.cast_neg, Int.cast_mul, Int.cast_natCast] at h2
  have h3 : (r:ℂ)*((u:ℂ)/q+z) = (r:ℂ)*u/q+r*z := by ring
  rw [h3,← h2, Int.cast_neg,Int.cast_mul,Int.cast_natCast,cusp_compose _ _ _ _ hne]

theorem cusp_single (H : Form χ f a) {q r : ℕ} {u c : ℤ} {z : ℂ}
    (hq : 0 < q) (hr : 0 < r) (hc : (N:ℤ) ∣ c)
    (huc : c*(r*u) ≡ -1 [ZMOD (q:ℤ)]) (hz : 0 < z.im) :
    f (r*((u:ℂ)/q+z)) = χ (q : ZMod N)*f (-1/cuspZero q r c z) := by
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp huc
  have hd : -v*(q:ℤ)-(r*u)*c = 1 := by linear_combination hv
  have h := (H.modular _ _ _ _ hd).1 hc _ (negative_inverse_pos (cuspZero_pos c hq hr hz))
  rw [Int.cast_natCast, Int.cast_natCast, cusp_action hq hr hv hz] at h
  exact h

theorem cusp_transport (H : Form χ f a) {q r p : ℕ} {u c d : ℤ} {z w : ℂ}
    (hq : 0 < q) (hr : 0 < r) (hp : 0 < p) (hc : (N:ℤ) ∣ c) (hd : (N:ℤ) ∣ d)
    (huc : c*(r*u) ≡ -1 [ZMOD (q:ℤ)]) (hud : d*(p*u) ≡ -1 [ZMOD (q:ℤ)])
    (hz : 0 < z.im) (hw : 0 < w.im) :
    f (r*((u:ℂ)/q + z)) * conj (f (p*((u:ℂ)/q + w))) =
      f (-1/cuspZero q r c z) * conj (f (-1/cuspZero q p d w)) := by
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp huc
  have hmod : -v*(q:ℤ) ≡ 1 [ZMOD (N:ℤ)] := by
    rw [Int.modEq_iff_dvd,show 1 - -v*(q:ℤ) = c*(-(r*u)) by linear_combination -hv]
    exact hc.trans (dvd_mul_right _ _)
  have hcan := character_cancel χ (dvd_refl N) hmod
  rw [Int.cast_natCast] at hcan
  rw [cusp_single H hq hr hc huc hz, cusp_single H hq hp hd hud hw, map_mul,
    mul_mul_mul_comm,hcan,one_mul]

open DeltaShift in
lemma sample_congruence {q r m : ℕ} (hq : q.Prime) (hNr : N*r < q)
    (hm : 1 ≤ m) (hm' : m < q) (hr : 0 < r) (hN : 0 < N) :
    (N * (invLift q (-(N*r:ℤ)) * invLift q m)) * (r*(m:ℤ)) ≡ -1 [ZMOD (q:ℤ)] := by
  have hd : ¬ (q:ℤ) ∣ (N*r:ℤ) := by
    rw [← Nat.cast_mul,Int.natCast_dvd_natCast]
    exact fun h => hNr.not_ge (Nat.le_of_dvd (mul_pos hN hr) h)
  obtain ⟨b,hb⟩ := dual_det hq hd hm hm'
  rw [Int.modEq_iff_dvd]
  refine ⟨b,?_⟩
  linear_combination hb

open DeltaShift in
theorem prime_sample (H : Form χ f a) {q r m : ℕ} {z : ℂ} (hq : q.Prime)
    (hNr : N*r < q) (hm : 1 ≤ m) (hm' : m < q) (hr : 0 < r) (hz : 0 < z.im) :
    f (r*((m:ℂ)/q + z)) = χ (q : ZMod N) *
      f (-1 / cuspZero q r (N * (invLift q (-(N*r:ℤ)) * invLift q m)) z) := by
  simpa only [Int.cast_natCast] using cusp_single H hq.pos hr (dvd_mul_right _ _)
    (sample_congruence hq hNr hm hm' hr H.level) hz

open DeltaShift in
theorem prime_transport (H : Form χ f a) {q r p m : ℕ} {z w : ℂ}
    (hq : q.Prime) (hNr : N*r < q) (hNp : N*p < q) (hm : 1 ≤ m) (hm' : m < q)
    (hr : 0 < r) (hp : 0 < p) (hz : 0 < z.im) (hw : 0 < w.im) :
    f (r*((m:ℂ)/q + z)) * conj (f (p*((m:ℂ)/q + w))) =
      f (-1 / cuspZero q r (N * (invLift q (-(N*r:ℤ)) * invLift q m)) z) *
      conj (f (-1 / cuspZero q p (N * (invLift q (-(N*p:ℤ)) * invLift q m)) w)) := by
  simpa only [Int.cast_natCast] using cusp_transport H hq.pos hr hp (dvd_mul_right _ _)
    (dvd_mul_right _ _) (sample_congruence hq hNr hm hm' hr H.level)
    (sample_congruence hq hNp hm hm' hp H.level) hz hw

end MaassReduction.Harcos
end
