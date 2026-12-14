import Conjectures.Goldbach.Ogp12ErdosDistinct.MediumCover
import Conjectures.Goldbach.Ogp12ErdosDistinct.GroupedSheets

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
open scoped Classical
noncomputable section

def orderPoint (t : ℝ × ℝ) := if h : ∃ d : ℕ, 0 < d ∧ RationalPoint d t then Nat.find h else 0

lemma whole.int_mul {t : ℝ} (ht : whole t) (k : ℤ) : whole (k * t) := by
  obtain ⟨m, rfl⟩ := ht
  exact ⟨k * m, by push_cast; rfl⟩

lemma whole.nat_mul {t : ℝ} (ht : whole t) (k : ℕ) : whole (k * t) := by
  simpa using ht.int_mul k

lemma whole.gcd {t : ℝ} {d e : ℕ} (hd : whole (d * t)) (he : whole (e * t)) :
    whole (d.gcd e * t) := by
  have h := (hd.int_mul (d.gcdA e)).add (he.int_mul (d.gcdB e))
  have heq : (d.gcd e : ℝ) = d * (d.gcdA e : ℝ) + e * (d.gcdB e : ℝ) := by
    exact_mod_cast Nat.gcd_eq_gcd_ab d e
  rw [heq]; convert h using 1; ring

lemma RationalPoint.gcd {t : ℝ × ℝ} {d e : ℕ} (hd : RationalPoint d t) (he : RationalPoint e t) :
    RationalPoint (d.gcd e) t := ⟨hd.1.gcd he.1, hd.2.gcd he.2⟩

lemma RationalPoint.multiple {t : ℝ × ℝ} {d e : ℕ} (hd : RationalPoint d t) (h : d ∣ e) :
    RationalPoint e t := by
  obtain ⟨k, rfl⟩ := h
  unfold RationalPoint; rw [Nat.cast_mul, mul_comm (d : ℝ), mul_assoc, mul_assoc]
  exact ⟨hd.1.nat_mul k, hd.2.nat_mul k⟩

lemma order_spec {t : ℝ × ℝ} {d : ℕ} (hd : 0 < d) (ht : RationalPoint d t) :
    0 < orderPoint t ∧ RationalPoint (orderPoint t) t ∧ orderPoint t ∣ d := by
  have h : ∃ u : ℕ, 0 < u ∧ RationalPoint u t := ⟨d, hd, ht⟩
  rw [orderPoint, dite_eq_left h]
  obtain ⟨hp, hr⟩ := Nat.find_spec h
  refine ⟨hp, hr, ?_⟩
  have he : (Nat.find h).gcd d = Nat.find h := le_antisymm (Nat.le_of_dvd hp (Nat.gcd_dvd_left _ _))
    (Nat.find_min' h ⟨Nat.gcd_pos_of_pos_left d hp, hr.gcd ht⟩)
  exact he ▸ Nat.gcd_dvd_right (Nat.find h) d

lemma order_min {t : ℝ × ℝ} {d : ℕ} (ht : RationalPoint d t) : orderPoint t ∣ d := by
  rcases d.eq_zero_or_pos with rfl | hd
  · exact dvd_zero _
  · exact (order_spec hd ht).2.2

lemma rational_scale {t : ℝ × ℝ} {d q : ℕ} : RationalPoint d (q • t) ↔ RationalPoint (d * q) t := by
  simp only [RationalPoint, Prod.smul_fst, Prod.smul_snd]
  simp only [nsmul_eq_mul, Nat.cast_mul, mul_assoc]

lemma order_scale {t : ℝ × ℝ} {u q : ℕ} (hu : 0 < u) (_hq : 0 < q) (ht : RationalPoint u t) :
    orderPoint (q • t) * (orderPoint t).gcd q = orderPoint t := by
  let d := orderPoint (q • t)
  let v := orderPoint t
  let h := v.gcd q
  obtain ⟨hp, hv, _⟩ := order_spec hu ht
  have hd : RationalPoint d (q • t) := (order_spec hp (rational_scale.mpr (hv.multiple
    (dvd_mul_right v q)))).2.1
  have hdiv : d ∣ v / h := order_min (rational_scale.mpr (hv.multiple (by
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_right v q
    change v ∣ v / h * q
    rw [hk, ← mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]; exact dvd_mul_right _ _)))
  have hdv : v ∣ d * q := order_min (rational_scale.mp hd)
  have h₁ : d * h ∣ v := by
    simpa only [Nat.div_mul_cancel (show h ∣ v from Nat.gcd_dvd_left _ _)] using
      Nat.mul_dvd_mul_right hdiv h
  have h₂ : v ∣ d * h := by
    rw [show d * h = (d * v).gcd (d * q) by rw [Nat.gcd_mul_left]]
    exact Nat.dvd_gcd (dvd_mul_left _ _) hdv
  exact Nat.dvd_antisymm h₁ h₂

lemma order_translate {t : ℝ × ℝ} {d q : ℕ} (hq : 0 < q) (ht : RationalPoint d t) (j : ℕ × ℕ) :
    RationalPoint (d * q) ((q : ℝ)⁻¹ • t + point q j) := by
  have h₁ (x : ℝ) (hx : whole (d * x)) (a : ℕ) :
      whole (↑(d * q) * ((q : ℝ)⁻¹ * x + a / (q : ℝ))) := by
    have hm : whole ((d : ℝ) * a) := ⟨(d : ℤ) * a, by push_cast; rfl⟩
    convert hx.add hm using 1; push_cast; field_simp
  exact ⟨h₁ _ ht.1 _, h₁ _ ht.2 _⟩

def centreLift (q : ℕ) (t : ℝ × ℝ) (j : ℕ × ℕ) := (q : ℝ)⁻¹ • t + point q j

lemma lift_displacement {q : ℕ} (hq : 0 < q) (t s : ℝ × ℝ) (j : ℕ × ℕ) :
    displacement (t + point q j) (centreLift q s j) * q = displacement (q • t) s := by
  have h (a b c : ℝ) : |a + c - ((q : ℝ)⁻¹ * b + c)| * q = |q * a - b| := by
    rw [add_sub_add_right_eq_sub, show q * a - b = (a - (q : ℝ)⁻¹ * b) * q by field_simp, abs_mul,
      abs_of_pos (by positivity : 0 < (q : ℝ))]
  simp only [displacement, centreLift, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  simp only [smul_eq_mul, nsmul_eq_mul, max_mul_of_nonneg _ _ (Nat.cast_nonneg (α := ℝ) q), h]

lemma lift_order {q d : ℕ} (hq : 0 < q) (hd : 0 < d) {s : ℝ × ℝ} (hs : RationalPoint d s) (j : ℕ × ℕ) :
    0 < orderPoint (centreLift q s j) ∧
    orderPoint s * (orderPoint (centreLift q s j)).gcd q = orderPoint (centreLift q s j) := by
  have ht : RationalPoint (d * q) (centreLift q s j) := order_translate hq hs j
  have hm (n : ℕ) : RationalPoint n (q • centreLift q s j) ↔ RationalPoint n s := by
    have he (x : ℝ) (a : ℕ) : whole (n * (q * ((q : ℝ)⁻¹ * x + a / (q : ℝ)))) ↔ whole (n * x) := by
      have hh : whole (n * (a : ℝ)) := ⟨(n : ℤ) * a, by push_cast; rfl⟩
      rw [show n * (q * ((q : ℝ)⁻¹ * x + a / (q : ℝ))) = n * x + n * (a : ℝ) by field_simp]
      exact ⟨fun h => by simpa using h.sub hh, fun h => h.add hh⟩
    simp only [RationalPoint, Prod.smul_fst, Prod.smul_snd]
    simp only [nsmul_eq_mul]
    exact and_congr (he s.1 j.1) (he s.2 j.2)
  have he : orderPoint (q • centreLift q s j) = orderPoint s := by
    apply Nat.dvd_antisymm
    · exact order_min ((hm _).mpr (order_spec hd hs).2.1)
    · exact order_min ((hm _).mp (order_spec hd ((hm _).mpr hs)).2.1)
  exact ⟨(order_spec (Nat.mul_pos hd hq) ht).1, he ▸ order_scale (Nat.mul_pos hd hq) hq ht⟩

theorem lift_friends {q d : ℕ} (hq : 0 < q) (hd : 0 < d) {s : ℝ × ℝ} (hs : RationalPoint d s)
    {S : Finset (ℕ × ℕ)} {h : ℕ} (hh : ∀ j ∈ S, (orderPoint (centreLift q s j)).gcd q = h) : Friends q h S := by
  intro i hi j hj
  let u := orderPoint s * h
  have hu (k : ℕ × ℕ) (hk : k ∈ S) : u = orderPoint (centreLift q s k) := by
    unfold u; rw [← hh k hk]; exact (lift_order hq hd hs k).2
  have hg (k : ℕ × ℕ) (hk : k ∈ S) : RationalPoint u (centreLift q s k) := by
    rw [hu k hk]; exact (order_spec (Nat.mul_pos hd hq) (order_translate hq hs k)).2.1
  have hr : RationalPoint u (point q i - point q j) := by
    have h₁ := (hg i hi).1.sub (hg j hj).1
    have h₂ := (hg i hi).2.sub (hg j hj).2
    simp only [centreLift, Prod.fst_add, Prod.snd_add, ← mul_sub, add_sub_add_left_eq_sub] at h₁ h₂
    exact ⟨h₁, h₂⟩
  have hr' : RationalPoint q (point q i - point q j) := by
    have h (a b : ℕ) : whole (q * (a / (q : ℝ) - b / (q : ℝ))) := by
      exact ⟨(a : ℤ) - b, by push_cast; field_simp⟩
    exact ⟨h _ _, h _ _⟩
  have heq : u.gcd q = h := by rw [hu i hi, hh i hi]
  exact heq ▸ hr.gcd hr'

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
