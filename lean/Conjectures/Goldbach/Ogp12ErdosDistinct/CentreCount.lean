import Conjectures.Goldbach.Ogp12ErdosDistinct.RationalOrders

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
open scoped Classical
noncomputable section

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
      rw [abs_mul, abs_mul (orderPoint a : ℝ) (orderPoint b * (z - y)), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (orderPoint a)),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (orderPoint b)), two_mul, add_mul]
      exact add_le_add (mul_le_mul hb.2.2.1 ha' (abs_nonneg _) hu) (mul_le_mul ha.2.2.1 hb' (abs_nonneg _) hu)
  exact ⟨h ha.2.1.1 hb.2.1.1 ha.bounds.1 hb.bounds.1, h ha.2.1.2 hb.2.1.2 ha.bounds.2 hb.bounds.2⟩

lemma smaller_label {b c : ℝ × ℝ} (ha : NearCentre t U E a) (hb : NearCentre t U E b)
    (hc : NearCentre t U E c) (hba : orderPoint b ≤ orderPoint a)
    (hbc : orderPoint c ≤ orderPoint b) (he : crossLabel a b = crossLabel a c) : orderPoint b = orderPoint c := by
  have hp : (orderPoint a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.1.ne'
  have h {x y z : ℝ} (hy : whole (orderPoint b * y)) (hz : whole (orderPoint c * z))
      (he' : orderPoint a * (orderPoint b : ℝ) * (y - x) = orderPoint a * (orderPoint c : ℝ) * (z - x)) :
      whole (↑(orderPoint b - orderPoint c) * x) := by
    rw [mul_assoc, mul_assoc] at he'
    have hh := mul_left_cancel₀ hp he'
    rw [Nat.cast_sub hbc]; convert hy.sub hz using 1; linarith only [hh]
  have hd := order_min (t := a) (d := orderPoint b - orderPoint c) ⟨h hb.2.1.1 hc.2.1.1 (congrArg Prod.fst he),
    h hb.2.1.2 hc.2.1.2 (congrArg Prod.snd he)⟩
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
    simp only [crossLabel]; linarith only [congrArg (fun v : ℝ => orderPoint a * (orderPoint b : ℝ) * v) h]
  refine count_whole S (fun b => (crossLabel a b).1) (by positivity) ?_
    (fun b hb => (crossLabel_coords (hn a ha) (hn b hb)).1)
  intro b hb c hc heq
  exact hi hb hc (Prod.ext heq (mul_left_cancel₀ (sub_ne_zero.mpr hne')
    ((hrel b hb).trans ((congrArg _ heq).trans (hrel c hc).symm))))

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
