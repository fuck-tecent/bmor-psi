import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIIMediumCover
import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIISheets

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset Matrix
open scoped Classical
noncomputable section

-- Section 1: Rational orders and centre lifts (ported from Ogp12FiWeighted/RationalOrders.lean)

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
    {S : Finset (ℕ × ℕ)} {h : ℕ} (hh : ∀ j ∈ S, (orderPoint (centreLift q s j)).gcd q = h) :
    Friends q h S := by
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
    have h' (a b : ℕ) : whole (q * (a / (q : ℝ) - b / (q : ℝ))) :=
      ⟨(a : ℤ) - b, by push_cast; field_simp⟩
    exact ⟨h' _ _, h' _ _⟩
  have heq : u.gcd q = h := by rw [hu i hi, hh i hi]
  exact heq ▸ hr.gcd hr'

-- Section 2: Centre counting (ported from Ogp12FiWeighted/CentreCount.lean)

def triangle (a b c : ℝ × ℝ) := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def NearCentre (t : ℝ × ℝ) (U E : ℝ) (a : ℝ × ℝ) :=
  0 < orderPoint a ∧ RationalPoint (orderPoint a) a ∧ (orderPoint a : ℝ) ≤ U ∧
  orderPoint a * displacement t a ≤ E

lemma whole.mul {x y : ℝ} (hx : whole x) (hy : whole y) : whole (x * y) := by
  obtain ⟨a, rfl⟩ := hx; exact hy.int_mul a

lemma whole.small {x : ℝ} (hx : whole x) (h : |x| < 1) : x = 0 := by
  obtain ⟨m, rfl⟩ := hx
  exact_mod_cast Int.abs_lt_one_iff.mp (show |m| < 1 by exact_mod_cast h)

lemma triangle_integral {a b c : ℝ × ℝ} {m n k : ℕ}
    (ha : RationalPoint m a) (hb : RationalPoint n b) (hc : RationalPoint k c) :
    whole (m * (n : ℝ) * k * triangle a b c) := by
  have h₁ := ((hb.1.mul hc.2).sub (hb.2.mul hc.1)).nat_mul m
  have h₂ := ((hc.1.mul ha.2).sub (hc.2.mul ha.1)).nat_mul n
  have h₃ := ((ha.1.mul hb.2).sub (ha.2.mul hb.1)).nat_mul k
  convert (h₁.add h₂).add h₃ using 1; unfold triangle; ring

section CentreCount

variable {U E : ℝ} {t a b c : ℝ × ℝ}

lemma NearCentre.bounds (ha : NearCentre t U E a) :
    |orderPoint a * (t.1 - a.1)| ≤ E ∧ |orderPoint a * (t.2 - a.2)| ≤ E := by
  have hp : 0 ≤ (orderPoint a : ℝ) := by positivity
  rw [abs_mul, abs_mul, abs_of_nonneg hp]
  exact ⟨(mul_le_mul_of_nonneg_left (le_max_left _ _) hp).trans ha.2.2.2,
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hp).trans ha.2.2.2⟩

lemma pair_area (ha : NearCentre t U E a) (hb : NearCentre t U E b) (hc : NearCentre t U E c) :
    |orderPoint a * (orderPoint b : ℝ) * orderPoint c * triangle t b c| ≤ 2 * U * E ^ 2 := by
  have he := (abs_nonneg _).trans ha.bounds.1
  have hu := (Nat.cast_nonneg _).trans ha.2.2.1
  have h : orderPoint a * (orderPoint b : ℝ) * orderPoint c * triangle t b c =
      orderPoint a * ((orderPoint b * (t.1 - b.1)) * (orderPoint c * (t.2 - c.2)) -
        (orderPoint b * (t.2 - b.2)) * (orderPoint c * (t.1 - c.1))) := by unfold triangle; ring
  rw [h, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (orderPoint a)),
    show 2 * U * E ^ 2 = U * (E * E + E * E) by ring]
  apply mul_le_mul ha.2.2.1 _ (abs_nonneg _) hu
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul (_ * _) (_ * _)]
  exact add_le_add (mul_le_mul hb.bounds.1 hc.bounds.2 (abs_nonneg _) he)
    (mul_le_mul hb.bounds.2 hc.bounds.1 (abs_nonneg _) he)

theorem collinear_centres (hs : 6 * U * E ^ 2 < 1) (ha : NearCentre t U E a)
    (hb : NearCentre t U E b) (hc : NearCentre t U E c) : triangle a b c = 0 := by
  have hp := ha.1
  have hq := hb.1
  have hr := hc.1
  have hw := triangle_integral ha.2.1 hb.2.1 hc.2.1
  apply (mul_eq_zero.mp (hw.small ?_)).resolve_left (by positivity)
  rw [show orderPoint a * (orderPoint b : ℝ) * orderPoint c * triangle a b c =
    orderPoint a * (orderPoint b : ℝ) * orderPoint c * triangle t b c +
    orderPoint b * (orderPoint c : ℝ) * orderPoint a * triangle t c a +
    orderPoint c * (orderPoint a : ℝ) * orderPoint b * triangle t a b by unfold triangle; ring]
  refine lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (pair_area ha hb hc) (pair_area hb hc ha))) (pair_area hc ha hb))) ?_
  linarith only [hs]

def crossLabel (a b : ℝ × ℝ) : ℝ × ℝ :=
  (orderPoint a * (orderPoint b : ℝ) * (b.1 - a.1), orderPoint a * (orderPoint b : ℝ) * (b.2 - a.2))

lemma crossLabel_coords (ha : NearCentre t U E a) (hb : NearCentre t U E b) :
    (whole (crossLabel a b).1 ∧ |(crossLabel a b).1| ≤ 2 * U * E) ∧
    (whole (crossLabel a b).2 ∧ |(crossLabel a b).2| ≤ 2 * U * E) := by
  have hu := (Nat.cast_nonneg _).trans ha.2.2.1
  have h {x y z : ℝ} (hx : whole (orderPoint a * x)) (hy : whole (orderPoint b * y))
      (ha' : |orderPoint a * (z - x)| ≤ E) (hb' : |orderPoint b * (z - y)| ≤ E) :
      whole (orderPoint a * (orderPoint b : ℝ) * (y - x)) ∧
        |orderPoint a * (orderPoint b : ℝ) * (y - x)| ≤ 2 * U * E := by
    constructor
    · convert (hy.nat_mul (orderPoint a)).sub (hx.nat_mul (orderPoint b)) using 1; ring
    · rw [show orderPoint a * (orderPoint b : ℝ) * (y - x) =
        orderPoint b * (orderPoint a * (z - x)) - orderPoint a * (orderPoint b * (z - y)) by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul (orderPoint a : ℝ) (orderPoint b * (z - y)),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (orderPoint a)),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (orderPoint b)), two_mul, add_mul]
      exact add_le_add (mul_le_mul hb.2.2.1 ha' (abs_nonneg _) hu)
        (mul_le_mul ha.2.2.1 hb' (abs_nonneg _) hu)
  exact ⟨h ha.2.1.1 hb.2.1.1 ha.bounds.1 hb.bounds.1, h ha.2.1.2 hb.2.1.2 ha.bounds.2 hb.bounds.2⟩

lemma smaller_label {b c : ℝ × ℝ} (ha : NearCentre t U E a) (hb : NearCentre t U E b)
    (hc : NearCentre t U E c) (hba : orderPoint b ≤ orderPoint a)
    (hbc : orderPoint c ≤ orderPoint b) (he : crossLabel a b = crossLabel a c) :
    orderPoint b = orderPoint c := by
  have hp : (orderPoint a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.1.ne'
  have h {x y z : ℝ} (hy : whole (orderPoint b * y)) (hz : whole (orderPoint c * z))
      (he' : orderPoint a * (orderPoint b : ℝ) * (y - x) =
        orderPoint a * (orderPoint c : ℝ) * (z - x)) :
      whole (↑(orderPoint b - orderPoint c) * x) := by
    rw [mul_assoc, mul_assoc] at he'
    have hh := mul_left_cancel₀ hp he'
    rw [Nat.cast_sub hbc]; convert hy.sub hz using 1; linarith only [hh]
  have hd := order_min (t := a) (d := orderPoint b - orderPoint c)
    ⟨h hb.2.1.1 hc.2.1.1 (congrArg Prod.fst he), h hb.2.1.2 hc.2.1.2 (congrArg Prod.snd he)⟩
  have hc' := hc.1
  by_contra hn
  have hle := Nat.le_of_dvd (by omega : 0 < orderPoint b - orderPoint c) hd; omega

lemma crossLabel_inj (ha : NearCentre t U E a) (hb : NearCentre t U E b) (hc : NearCentre t U E c)
    (hba : orderPoint b ≤ orderPoint a) (hca : orderPoint c ≤ orderPoint a)
    (he : crossLabel a b = crossLabel a c) : b = c := by
  have hden : orderPoint b = orderPoint c := by
    rcases le_total (orderPoint c) (orderPoint b) with h | h
    · exact smaller_label ha hb hc hba h he
    · exact (smaller_label ha hc hb hca h he.symm).symm
  have hpa := ha.1
  have hpc := hc.1
  have hp : (orderPoint a : ℝ) * orderPoint c ≠ 0 := by positivity
  simp only [crossLabel, hden, Prod.mk.injEq, mul_right_inj' hp, sub_left_inj] at he
  exact Prod.ext he.1 he.2

lemma count_whole {ι : Type*} (S : Finset ι) (f : ι → ℝ) {A : ℝ} (ha : 0 ≤ A)
    (hf : Set.InjOn f S) (hb : ∀ i ∈ S, whole (f i) ∧ |f i| ≤ A) : (S.card : ℝ) ≤ 2 * A + 1 := by
  choose! g hg using (fun i hi => show ∃ a : ℤ, f i = a from (hb i hi).1)
  have hi : Set.InjOn g S := fun i hi j hj h => hf hi hj (by rw [hg i hi, hg j hj, h])
  rw [← card_image_of_injOn hi]
  refine image_span _ _ (by positivity) fun i hi j hj => ?_
  rw [← hg i hi, ← hg j hj, two_mul]
  exact (abs_sub _ _).trans (add_le_add (hb i hi).2 (hb j hj).2)

theorem centre_count {S : Finset (ℝ × ℝ)} (hu : 0 ≤ U) (he : 0 ≤ E) (hs : 6 * U * E ^ 2 < 1)
    (hn : ∀ a ∈ S, NearCentre t U E a) : (S.card : ℝ) ≤ 4 * U * E + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp; positivity
  obtain ⟨a, ha, hmax⟩ := exists_max_image S orderPoint hne
  have hi : Set.InjOn (crossLabel a) S := fun b hb c hc h =>
    crossLabel_inj (hn a ha) (hn b hb) (hn c hc) (hmax b hb) (hmax c hc) h
  rw [show 4 * U * E = 2 * (2 * U * E) by ring]
  by_cases hx : ∀ b ∈ S, b.1 = a.1
  · refine count_whole S (fun b => (crossLabel a b).2) (by positivity) ?_
      (fun b hb => (crossLabel_coords (hn a ha) (hn b hb)).2)
    intro b hb c hc heq
    exact hi hb hc (Prod.ext (by simp [crossLabel, hx b hb, hx c hc]) heq)
  push Not at hx
  obtain ⟨r, hr, hne'⟩ := hx
  have hrel (b : ℝ × ℝ) (hb : b ∈ S) :
      (r.1 - a.1) * (crossLabel a b).2 = (r.2 - a.2) * (crossLabel a b).1 := by
    have h := collinear_centres hs (hn a ha) (hn r hr) (hn b hb)
    unfold triangle at h
    simp only [crossLabel]
    linarith only [congrArg (fun v : ℝ => orderPoint a * (orderPoint b : ℝ) * v) h]
  refine count_whole S (fun b => (crossLabel a b).1) (by positivity) ?_
    (fun b hb => (crossLabel_coords (hn a ha) (hn b hb)).1)
  intro b hb c hc heq
  exact hi hb hc (Prod.ext heq (mul_left_cancel₀ (sub_ne_zero.mpr hne')
    ((hrel b hb).trans ((congrArg _ heq).trans (hrel c hc).symm))))

end CentreCount

-- Section 3: Centre averaging and surcharge (ported from Ogp12FiWeighted/CentreAverage.lean)

section CentreAverage

variable {X R Y U E F Z V ρ : ℝ} {t : ℝ × ℝ} {Qset : Finset ℕ}

lemma divisor_average {h : ℕ → ℕ} {u : ℕ} (hr : 0 ≤ R) (hu : 0 < u)
    (hq : ∀ q ∈ Qset, 0 < q ∧ (q : ℝ) ≤ R) (hd : ∀ q ∈ Qset, h q ∣ u ∧ h q ∣ q) :
    ∑ q ∈ Qset, (h q : ℝ) ≤ R * tau u := by
  have hm (q : ℕ) (hq' : q ∈ Qset) : h q ∈ u.divisors := Nat.mem_divisors.mpr ⟨(hd q hq').1, hu.ne'⟩
  rw [← sum_fiberwise_of_maps_to hm, tau, mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d hd' => ?_
  let S := Qset.filter fun q => h q = d
  have hp : 0 < d := Nat.pos_of_mem_divisors hd'
  have he (q : ℕ) (hs : q ∈ S) : q / d * d = q := by
    obtain ⟨hq', he⟩ := mem_filter.mp hs
    exact Nat.div_mul_cancel (he ▸ (hd q hq').2)
  have hc : S.card ≤ ⌊R⌋₊ / d := by
    rw [← Nat.add_sub_cancel (⌊R⌋₊ / d) 1, ← Nat.card_Icc]
    refine card_le_card_of_injOn (fun q => q / d) ?_ (fun a ha b hb hab => ?_)
    · intro q hs
      obtain ⟨ha, hb⟩ := hq q (mem_filter.mp hs).1
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha (by rw [← he q hs]; exact dvd_mul_left _ _)) hp,
        Nat.div_le_div_right (Nat.le_floor hb)⟩
    · rw [← he a ha, ← he b hb]; exact congrArg (· * d) hab
  calc
    _ = ∑ _q ∈ S, (d : ℝ) := sum_congr rfl fun q hs => by rw [(mem_filter.mp hs).2]
    _ ≤ R := by
      rw [sum_const, nsmul_eq_mul, ← Nat.cast_mul]
      exact (Nat.cast_le.mpr ((Nat.le_div_iff_mul_le hp).mp hc)).trans (Nat.floor_le hr)

def exceptional (U E Z V ρ : ℝ) (t : ℝ × ℝ) (q : ℕ) :=
  q.divisors.filter fun h : ℕ => ∃ a : ℝ × ℝ, NearCentre t U (E * h) a ∧ h ∣ orderPoint a ∧
    (t ∈ diskCover V ρ ∨ Z * tau (orderPoint a) ≤ h)

def surcharge (Y U E Z V ρ : ℝ) (q : ℕ) (t : ℝ × ℝ) :=
  let S := exceptional U E Z V ρ t q
  if S.Nonempty then Y + (S.sup id : ℕ) else (0 : ℝ)

lemma surcharge_nonneg (hy : 0 ≤ Y) (q : ℕ) : 0 ≤ surcharge Y U E Z V ρ q t := by
  unfold surcharge; dsimp only; split <;> positivity

lemma surcharge_le {q h : ℕ} (hh : h ∈ exceptional U E Z V ρ t q) :
    Y + (h : ℝ) ≤ surcharge Y U E Z V ρ q t := by
  simp only [surcharge, ite_eq_left (show (exceptional U E Z V ρ t q).Nonempty from ⟨h, hh⟩)]
  exact add_le_add_right (Nat.cast_le.mpr (le_sup (f := id) hh)) _

structure Crowd (R U E F Z : ℝ) : Prop where
  radius : 0 < R
  order : 0 ≤ U
  error : 0 ≤ E
  divisors : 0 ≤ F
  saving : 0 < Z
  plane : 6 * U * (E * R) ^ 2 < 1
  bound : ∀ u : ℕ, 0 < u → (u : ℝ) ≤ U → tau u ≤ F

def crowdRate (U E F Z : ℝ) := 1 / Z + 8 * U * E * F

def crowdLoss (X R Y U E F Z : ℝ) :=
  Y * crowdRate U E F Z * (1 + Real.log X) + (4 * U * (E * R) + 1) * F

lemma Crowd.rate (b : Crowd R U E F Z) : 0 ≤ crowdRate U E F Z := by
  have := b.order; have := b.error; have := b.divisors; have := b.saving
  unfold crowdRate; positivity

lemma crowd_card (b : Crowd R U E F Z) (hx : 1 ≤ X) (hR : R ≤ X)
    (hq : ∀ q ∈ Qset, 0 < q ∧ (q : ℝ) ≤ R) (hc : (Qset.card : ℝ) ≤ R)
    {h : ℕ → ℕ} {a : ℕ → ℝ × ℝ} (hd : ∀ q ∈ Qset, h q ∣ q ∧ h q ∣ orderPoint (a q))
    (hn : ∀ q ∈ Qset, NearCentre t U (E * h q) (a q))
    (hs : ∀ q ∈ Qset, Z * tau (orderPoint (a q)) ≤ h q) :
    (Qset.card : ℝ) ≤ R * crowdRate U E F Z * (1 + Real.log X) := by
  have hr := b.radius
  have hu := b.order
  have he := b.error
  have hf := b.divisors
  have hz := b.saving
  have hp := b.rate
  let fiber := fun s => Qset.filter fun q => a q = s
  let dist := fun s => (orderPoint s : ℝ) * displacement t s
  have haux (S : Finset (ℝ × ℝ)) (hsub : S ⊆ Qset.image a) :
      ∑ s ∈ S, ((fiber s).card : ℝ) ≤ R * crowdRate U E F Z * ∑ n ∈ Icc 1 S.card, 1 / (n : ℝ) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with rfl | hne
      · simp
      obtain ⟨s, hmem, hmax⟩ := exists_max_image S dist hne
      have hnum := card_pos.mpr hne
      obtain ⟨q, hq', rfl⟩ := mem_image.mp (hsub hmem)
      have hn' := hn q hq'
      have hpos := hn'.1
      have hτ := b.bound _ hpos hn'.2.2.1
      have havg : ∑ r ∈ fiber (a q), (h r : ℝ) ≤ R * tau (orderPoint (a q)) := by
        apply divisor_average hr.le hpos (fun r hr' => hq r (mem_filter.mp hr').1)
        intro r hr'
        obtain ⟨hr', heq⟩ := mem_filter.mp hr'
        rw [← heq]; exact (hd r hr').symm
      have hlocal (r : ℕ) (hr' : r ∈ fiber (a q)) :
          tau (orderPoint (a q)) * S.card ≤ crowdRate U E F Z * h r := by
        obtain ⟨hr', heq⟩ := mem_filter.mp hr'
        have hτ₀ : 0 ≤ tau (orderPoint (a q)) := by unfold tau; positivity
        have hs' := hs r hr'
        rw [heq] at hs'
        unfold crowdRate; rw [add_mul]
        by_cases hsmall : S.card ≤ 1
        · rw [show S.card = 1 by omega, Nat.cast_one, mul_one]
          apply le_add_of_le_of_nonneg _ (by positivity)
          rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hz, mul_comm]; exact hs'
        have hd' : (h r : ℝ) ≤ R :=
          (Nat.cast_le.mpr (Nat.le_of_dvd (hq r hr').1 (hd r hr').1)).trans (hq r hr').2
        have hcount : (S.card : ℝ) ≤ 4 * U * (E * h r) + 1 := by
          apply centre_count hu (by positivity) (lt_of_le_of_lt (by gcongr) b.plane)
          intro z hz'
          obtain ⟨p, hpm, rfl⟩ := mem_image.mp (hsub hz')
          have hm := hn p hpm
          refine ⟨hm.1, hm.2.1, hm.2.2.1, (hmax _ hz').trans ?_⟩
          rw [← heq]; exact (hn r hr').2.2.2
        have htwo : 2 ≤ (S.card : ℝ) := by exact_mod_cast (show 2 ≤ S.card by omega)
        apply le_add_of_nonneg_of_le (by positivity)
        calc
          _ ≤ F * (8 * U * (E * h r)) := mul_le_mul hτ (by linarith) (by positivity) hf
          _ = _ := by ring
      have hbound : ((fiber (a q)).card : ℝ) ≤ R * crowdRate U E F Z * (1 / (S.card : ℝ)) := by
        have ht : 0 < tau (orderPoint (a q)) := lt_of_lt_of_le zero_lt_one (one_le_tau hpos)
        have hsum := sum_le_sum hlocal
        rw [sum_const, nsmul_eq_mul, ← mul_sum] at hsum
        replace hsum := hsum.trans (mul_le_mul_of_nonneg_left havg hp)
        rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
        apply (mul_le_mul_iff_left₀ ht).mp; linarith only [hsum]
      have hi := ih _ (erase_ssubset hmem) ((erase_subset _ _).trans hsub)
      rw [← sum_erase_add _ _ hmem]
      have hcard : (S.erase (a q)).card + 1 = S.card := by rw [card_erase_of_mem hmem]; omega
      conv_rhs => rw [← hcard, sum_Icc_succ_top (by omega), hcard, mul_add]
      exact add_le_add hi hbound
  have hm : Set.MapsTo a Qset (Qset.image a) := fun q hq' => mem_image_of_mem _ hq'
  have hs' : ((Qset.image a).card : ℝ) ≤ X := (Nat.cast_le.mpr card_image_le).trans (hc.trans hR)
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  refine (haux _ Subset.rfl).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases (Qset.image a).card.eq_zero_or_pos with hzero | hpos
  · simp [hzero]; linarith [Real.log_nonneg hx]
  refine le_trans ?_ (add_le_add_right (Real.log_le_log (by positivity) hs') 1)
  simpa using harmonic_majorant hpos 0

theorem surcharge_sum (b : Crowd R U E F Z) (hx : 1 ≤ X) (hR : R ≤ X) (hy : 0 ≤ Y)
    (hq : ∀ q ∈ Qset, 0 < q ∧ (q : ℝ) ≤ R) (hc : (Qset.card : ℝ) ≤ R) (t : ℝ × ℝ) :
    ∑ q ∈ Qset, surcharge Y U E Z V ρ q t ≤
      R * (crowdLoss X R Y U E F Z + if t ∈ diskCover V ρ then Y else 0) := by
  let S := Qset.filter fun q => (exceptional U E Z V ρ t q).Nonempty
  let h := fun q => (exceptional U E Z V ρ t q).sup id
  have hm (q : ℕ) (hs : q ∈ S) : h q ∈ exceptional U E Z V ρ t q := by
    obtain ⟨d, hd, he⟩ := exists_mem_eq_sup _ (mem_filter.mp hs).2 id
    exact (show h q = d from he).symm ▸ hd
  have hq' (q : ℕ) (hs : q ∈ S) := hq q (mem_filter.mp hs).1
  have hc' : (S.card : ℝ) ≤ R := (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans hc
  choose! a hn hd hs using fun q hq'' => (mem_filter.mp (hm q hq'')).2
  have hd' (q : ℕ) (hs : q ∈ S) : h q ∣ q := (Nat.mem_divisors.mp (mem_filter.mp (hm q hs)).1).1
  have hr := b.radius
  have hu := b.order
  have he := b.error
  have hf := b.divisors
  have hp := b.rate
  have hl := Real.log_nonneg hx
  have hcs : (S.card : ℝ) ≤ R * crowdRate U E F Z * (1 + Real.log X) +
      (if t ∈ diskCover V ρ then R else 0) := by
    split
    · exact le_add_of_nonneg_of_le (by positivity) hc'
    next ht =>
      rw [add_zero]
      exact crowd_card b hx hR hq' hc' (fun q hq => ⟨hd' q hq, hd q hq⟩) hn
        (fun q hq => (hs q hq).resolve_left ht)
  have ha : ((S.image a).card : ℝ) ≤ 4 * U * (E * R) + 1 := by
    apply centre_count hu (by positivity) b.plane
    intro s hs'
    obtain ⟨q, hq'', rfl⟩ := mem_image.mp hs'
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hn q hq''
    exact ⟨h₁, h₂, h₃, h₄.trans (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr
      (Nat.le_of_dvd (hq' q hq'').1 (hd' q hq''))).trans (hq' q hq'').2) he)⟩
  have hh : ∑ q ∈ S, (h q : ℝ) ≤ (4 * U * (E * R) + 1) * (R * F) := by
    have hmap (q : ℕ) (hq : q ∈ S) : a q ∈ S.image a := mem_image_of_mem _ hq
    rw [← sum_fiberwise_of_maps_to hmap]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (by positivity))
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun s hs' => ?_
    obtain ⟨q, hq'', rfl⟩ := mem_image.mp hs'
    have hn' := hn q hq''
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (b.bound _ hn'.1 hn'.2.2.1) hr.le)
    refine divisor_average hr.le hn'.1 (fun r hr' => hq' r (mem_filter.mp hr').1) ?_
    intro r hr'
    obtain ⟨hr', heq⟩ := mem_filter.mp hr'
    rw [← heq]; exact ⟨hd r hr', hd' r hr'⟩
  calc
    _ = ∑ q ∈ S, (Y + (h q : ℝ)) := by rw [show S = _ from rfl, sum_filter]; rfl
    _ = S.card * Y + ∑ q ∈ S, (h q : ℝ) := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      refine (add_le_add (mul_le_mul_of_nonneg_right hcs hy) hh).trans_eq ?_
      unfold crowdLoss; split <;> ring

end CentreAverage

-- Section 4: Frequency groups and sheet charges (ported from Ogp12FiWeighted/FrequencyGroups.lean)

def wingsQ (C : Matrix (Fin 2) (Fin 2) ℤ) (q : ℕ) (W : Finset (ℤ × ℤ)) (D : ℝ) (t : ℝ × ℝ) :=
  W.filter fun w => NearInteger D (lineArgQ C q w t)

def Grouping (Y U E Z V ρ : ℝ) (q : ℕ) (t : ℝ × ℝ) (B : Finset (ℤ × ℤ))
    (S : Finset (ℕ × ℕ)) := ∃ h : ℕ × ℕ → ℕ,
  (∀ j ∈ S, h j ∣ q) ∧ (∀ d ∈ q.divisors, Friends q d (S.filter fun j => h j = d)) ∧
    ∀ j ∈ S, Y / Z < B.card * (h j : ℝ) → h j ∈ exceptional U E Z V ρ (t + point q j) q

lemma grouping_small {Y U E Z V ρ : ℝ} {q : ℕ} {t : ℝ × ℝ} {S : Finset (ℕ × ℕ)}
    (hq : 0 < q) {B : Finset (ℤ × ℤ)} (hb : (B.card : ℝ) * q ≤ Y / Z) :
    Grouping Y U E Z V ρ q t B S := by
  refine ⟨fun _ => q, fun _ _ => dvd_refl _, ?_, fun _ _ h => (hb.not_gt h).elim⟩
  intro d _ i hi j _
  obtain rfl := (mem_filter.mp hi).2
  have h (a b : ℕ) : whole (q * (a / (q : ℝ) - b / (q : ℝ))) :=
    ⟨(a : ℤ) - b, by push_cast; field_simp⟩
  exact ⟨h _ _, h _ _⟩

lemma cost_split_Q {Q : FormQuad} {q c : ℕ} (hq : 0 < q) (B : Finset (ℤ × ℤ))
    (S : Finset (ℕ × ℕ)) (A : ℕ × ℕ → ℂ) {h : ℕ × ℕ → ℕ} (hd : ∀ j ∈ S, h j ∣ q) :
    groupCostQ Q q c B S A ≤
      tau q * ∑ d ∈ q.divisors, groupCostQ Q q c B (S.filter fun j => h j = d) A := by
  let G := fun d => groupDFT q (S.filter fun j => h j = d) A
  have hm (j : ℕ × ℕ) (hj : j ∈ S) : h j ∈ q.divisors := Nat.mem_divisors.mpr ⟨hd j hj, hq.ne'⟩
  unfold groupCostQ
  rw [sum_comm (s := q.divisors), mul_sum]
  refine sum_le_sum fun i _ => ?_
  have he : groupDFT q S A i = ∑ d ∈ q.divisors, G d i :=
    (sum_fiberwise_of_maps_to hm (fun j => A j * gridWave i (-point q j))).symm
  rw [he, ← mul_sum, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sq_sum_le_card_mul_sum_sq (s := q.divisors) (f := fun d => ‖G d i‖))

def charge (a b : ℕ) (Y T U E Z V ρ : ℝ) (q : ℕ) (t : ℝ × ℝ) :=
  Y / Z + repConst a b * T ^ 2 * surcharge Y U E Z V ρ q t

lemma charge_nonneg {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {Y T U E Z V ρ : ℝ}
    {q : ℕ} {t : ℝ × ℝ} (hy : 0 ≤ Y) (_ht : 0 ≤ T) (hz : 0 < Z) :
    0 ≤ charge a b Y T U E Z V ρ q t := by
  have hc := (repConst_pos ha hb).le
  exact add_nonneg (by positivity) (mul_nonneg (by positivity) (surcharge_nonneg hy q))

theorem grouped_charge_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hprimA : IsPrimitiveForm Q.1)
    (hB : IsReduced a b Q.2.1)
    {X R Y T D U E Z V ρ : ℝ} {t : ℝ × ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ}
    {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ} {q : ℕ} {S : Finset (ℕ × ℕ)}
    (p : PacketQ a b Q X R Y T D Qset c W f) (hz : 0 < Z) (hq : q ∈ Qset)
    {B : Finset (ℤ × ℤ)} (hb' : B ⊆ W) (hs : S ⊆ grid q) (hg : Grouping Y U E Z V ρ q t B S)
    (A : ℕ × ℕ → ℂ) :
    groupCostQ Q q (c q) B S A ≤
      T ^ 4 * q * ∑ j ∈ S, charge a b Y T U E Z V ρ q (t + point q j) * ‖A j‖ ^ 2 := by
  obtain ⟨h, hd, hfriends, hfit⟩ := hg
  have hq' := p.pos q hq
  have hy := p.norm
  have ht := p.cutoff
  have hrc := (repConst_pos ha hb).le
  obtain ⟨_, hc, hτ⟩ := p.moduli q hq
  have hτ' : 0 ≤ tau q := by unfold tau; positivity
  have hm (j : ℕ × ℕ) (hj : j ∈ S) : h j ∈ q.divisors := Nat.mem_divisors.mpr ⟨hd j hj, hq'.ne'⟩
  refine (cost_split_Q hq' B S A hd).trans ?_
  rw [← sum_fiberwise_of_maps_to hm, mul_sum, mul_sum]
  refine sum_le_sum fun d hd' => ?_
  have hdq := (Nat.mem_divisors.mp hd').1
  have hdp := Nat.pos_of_mem_divisors hd'
  have hd₀ : 0 < (d : ℝ) := by positivity
  let L := min (B.card : ℝ) (repConst a b * T ^ 2 * (Y / d + 1))
  have hl (i : ℕ × ℕ) (_ : i ∈ grid d) :
      ((B.filter fun w => admissibleQ Q d (c q) w i).card : ℝ) ≤ L :=
    le_min (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
      (admissible_count_Q ha hb hB hy ht (p.norms.mono hb') hdp (hc.of_dvd_right hdq) i)
  have hbound := group_weight_Q ha hb hA hprimA hq' hdq hc ((filter_subset _ _).trans hs)
    (hfriends d hd') A hl
  refine (mul_le_mul_of_nonneg_left hbound hτ').trans ?_
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨hj, hej⟩ := mem_filter.mp hj
  have hl' : L * d ≤ charge a b Y T U E Z V ρ q (t + point q j) := by
    unfold charge
    rcases le_or_gt (B.card * (d : ℝ)) (Y / Z) with hu | hu
    · exact le_add_of_le_of_nonneg ((mul_le_mul_of_nonneg_right (min_le_left _ _) hd₀.le).trans hu)
        (mul_nonneg (by positivity) (surcharge_nonneg hy q))
    have hex : d ∈ exceptional U E Z V ρ (t + point q j) q :=
      hej ▸ hfit j hj (by rw [hej]; exact hu)
    apply le_add_of_nonneg_of_le (by positivity)
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hd₀.le).trans ?_
    rw [mul_assoc, add_mul, div_mul_cancel₀ _ hd₀.ne', one_mul]
    exact mul_le_mul_of_nonneg_left (surcharge_le hex) (by positivity)
  have hl₀ : 0 ≤ L := le_min (by positivity) (by positivity)
  calc
    _ = tau q ^ 4 * q * (L * d * ‖A j‖ ^ 2) := by ring
    _ ≤ _ := by gcongr

lemma sheet_wings_Q {a b : ℕ} {Q : FormQuad} {X R Y T D : ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ}
    {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ} {q : ℕ}
    (p : PacketQ a b Q X R Y T D Qset c W f) (hq : q ∈ Qset) (t : ℝ × ℝ) (i : ℕ × ℕ) :
    sheetWeightQ Q q (c q) W (bandKernel X D) t i ≤
      ((wingsQ Q.2.2.2 q W D t).filter fun w => admissibleQ Q q (c q) w i).card +
        W.card * (1 / X ^ 16) ^ 2 := by
  refine (weight_near_Q p.size p.width q (c q) (p.normal q hq) t i).trans_eq ?_
  simp only [resonantQ, wingsQ, filter_filter, and_comm]

def freqWeight (a b : ℕ) (X R Y T U E Z V ρ : ℝ) (W : Finset (ℤ × ℤ)) (q : ℕ) (t : ℝ × ℝ) :=
  2 * T ^ 4 / R * charge a b Y T U E Z V ρ q t + W.card * (1 / X ^ 16) ^ 2

lemma freqWeight_nonneg {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {Q : FormQuad} {X R Y T D U E Z V ρ : ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ}
    {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ} {q : ℕ} {t : ℝ × ℝ}
    (p : PacketQ a b Q X R Y T D Qset c W f) (hz : 0 < Z) :
    0 ≤ freqWeight a b X R Y T U E Z V ρ W q t := by
  have := p.radius
  exact add_nonneg (mul_nonneg (by positivity) (charge_nonneg ha hb p.norm p.cutoff hz)) (by positivity)

theorem sheet_charge_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hprimA : IsPrimitiveForm Q.1)
    (hB : IsReduced a b Q.2.1)
    {X R Y T D U E Z V ρ : ℝ} {t : ℝ × ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ}
    {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ} {q : ℕ} {S : Finset (ℕ × ℕ)}
    (p : PacketQ a b Q X R Y T D Qset c W f) (hz : 0 < Z) (hq : q ∈ Qset)
    (hs : S ⊆ grid q) (hg : Grouping Y U E Z V ρ q t (wingsQ Q.2.2.2 q W D t) S)
    (A : ℕ × ℕ → ℂ) (ha' : ∀ j ∈ grid q, j ∉ S → A j = 0) :
    ∑ i ∈ grid q, sheetWeightQ Q q (c q) W (bandKernel X D) t i * ‖sheetDFT q A i‖ ^ 2 ≤
      (q : ℝ) ^ 2 * ∑ j ∈ grid q, freqWeight a b X R Y T U E Z V ρ W q (t + point q j) * ‖A j‖ ^ 2 := by
  have hr := p.radius
  have hq' := p.pos q hq
  have he (i : ℕ × ℕ) : sheetDFT q A i = groupDFT q S A i :=
    (sum_subset hs (fun j hj hj' => by rw [ha' j hj hj', zero_mul])).symm
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (sheet_wings_Q p hq t i)
    (sq_nonneg (‖sheetDFT q A i‖))).trans ?_
  simp only [freqWeight, add_mul, sum_add_distrib, ← mul_sum, sheet_parseval hq']
  rw [mul_add, mul_left_comm ((q : ℝ) ^ 2) ((W.card : ℝ) * _)]
  apply add_le_add_left
  simp_rw [he]
  refine (grouped_charge_Q ha hb hA hprimA hB p hz hq (filter_subset _ _) hs hg A).trans ?_
  conv_rhs => simp only [mul_assoc (2 * T ^ 4 / R), ← mul_sum]; rw [← mul_assoc]
  have hc (j : ℕ × ℕ) (_ : j ∈ grid q) (_ : j ∉ S) :
      charge a b Y T U E Z V ρ q (t + point q j) * ‖A j‖ ^ 2 ≥ 0 :=
    mul_nonneg (charge_nonneg ha hb p.norm p.cutoff hz) (sq_nonneg _)
  refine mul_le_mul ?_ (sum_le_sum_of_subset_of_nonneg hs hc) (sum_nonneg fun _ _ =>
    mul_nonneg (charge_nonneg ha hb p.norm p.cutoff hz) (sq_nonneg _)) (by positivity)
  rw [← mul_div_assoc, le_div_iff₀ hr]
  linarith only [mul_le_mul_of_nonneg_left (p.moduli q hq).1.1 (by positivity : 0 ≤ T ^ 4 * q)]

def freqMinor (a b : ℕ) (X R Y T U E F Z : ℝ) (W : Finset (ℤ × ℤ)) :=
  2 * T ^ 4 * (Y / Z + repConst a b * T ^ 2 * crowdLoss X R Y U E F Z) + R * (W.card * (1 / X ^ 16) ^ 2)

lemma freq_sum_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {Q : FormQuad} {X R Y T D U E F Z V ρ : ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ}
    {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ}
    (p : PacketQ a b Q X R Y T D Qset c W f) (b' : Crowd R U E F Z) (hR : R ≤ X) (t : ℝ × ℝ) :
    ∑ q ∈ Qset, freqWeight a b X R Y T U E Z V ρ W q t ≤ freqMinor a b X R Y T U E F Z W +
      (if t ∈ diskCover V ρ then 2 * repConst a b * T ^ 6 * Y else 0) := by
  have hr := p.radius
  have hy := p.norm
  have ht := p.cutoff
  have hz := b'.saving
  have hrc := (repConst_pos ha hb).le
  have hs := surcharge_sum (V := V) (ρ := ρ) b' p.size hR hy
    (fun q hq => ⟨p.pos q hq, (p.moduli q hq).1.2⟩) p.card t
  simp only [freqWeight, charge, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [mul_left_comm (W.card : ℝ) (Qset.card : ℝ)]
  have hc := mul_le_mul_of_nonneg_right p.card (by positivity : 0 ≤ Y / Z)
  have he := mul_le_mul_of_nonneg_right p.card (by positivity : 0 ≤ W.card * (1 / X ^ 16) ^ 2)
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hc
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ repConst a b * T ^ 2)))
    (by positivity : 0 ≤ 2 * T ^ 4 / R)) he).trans_eq ?_
  unfold freqMinor; split <;> field_simp <;> ring

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
