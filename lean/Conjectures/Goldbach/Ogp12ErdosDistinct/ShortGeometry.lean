import Conjectures.Goldbach.Ogp12ErdosDistinct.CaptureGeometry
import Conjectures.Goldbach.Ogp12ErdosDistinct.ShortCover

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
open scoped Classical
noncomputable section

variable {X θ R Y T D U E H P Z V ρ σ : ℝ} {Q : Finset ℕ} {c : ℕ → ℕ}
  {W B : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ} {q : ℕ} {t s : ℝ × ℝ}

def covered (P σ : ℝ) (t : ℝ × ℝ) := t ∈ boxUnit ∧ ∃ u : ℕ, 0 < u ∧ (u : ℝ) ≤ P ∧
  ∃ a : ℝ × ℝ, RationalPoint u a ∧ displacement t a ≤ σ

structure ShortRange (R Y D U E Z H V ρ P σ : ℝ) : Prop where
  positive : 0 < Z
  width : 0 < σ
  order : P ≤ U
  error : P * σ ≤ E
  radius : σ ≤ ρ
  unique : 2 * P * (P * (σ * R)) < 1
  lock : P * (2 * Real.sqrt Y * (σ * R) + D) < 1
  low : LowOrders Y U Z H V

lemma covered_preimage (hq : 0 < q) (hr : (q : ℝ) ≤ R) (hσ : 0 < σ) (j : ℕ × ℕ)
    (hj : covered P σ (t + point q j)) : ∃ s : ℝ × ℝ,
    NearCentre (q • t) P (P * (σ * R)) s ∧ (orderPoint (centreLift q s j) : ℝ) ≤ P ∧
      displacement (t + point q j) (centreLift q s j) ≤ σ ∧ displacement (q • t) s ≤ σ * R := by
  obtain ⟨_, u, hu, hu', a, ha, hd⟩ := hj
  let s := q • (a - point q j)
  have he : centreLift q s j = a := by
    have h (x y : ℝ) : (q : ℝ)⁻¹ * (q * (x - y)) + y = x := by field_simp; ring
    rw [Prod.ext_iff]
    simp only [centreLift, s, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub]
    simp only [smul_eq_mul, nsmul_eq_mul, h, and_self]
  have hs : RationalPoint u s := by
    have h (x : ℝ) (k : ℕ) (hx : whole (u * x)) : whole (u * (q * (x - k / (q : ℝ)))) := by
      have hk : whole (u * (k : ℝ)) := ⟨(u : ℤ) * k, by push_cast; rfl⟩
      convert (hx.nat_mul q).sub hk using 1; field_simp
    simp only [RationalPoint, s, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, point]
    simp only [nsmul_eq_mul]
    exact ⟨h _ _ ha.1, h _ _ ha.2⟩
  obtain ⟨hp, hrat, hdiv⟩ := order_spec hu hs
  have hle : (orderPoint s : ℝ) ≤ P := (Nat.cast_le.mpr (Nat.le_of_dvd hu hdiv)).trans hu'
  have hr' := (Nat.cast_pos.mpr hq).trans_le hr
  have hd' : displacement (q • t) s ≤ σ * R := by
    rw [← lift_displacement hq t s j, he]; gcongr
  refine ⟨s, ⟨hp, hrat, hle, mul_le_mul hle hd' (displacement_pos _ _)
    ((Nat.cast_nonneg _).trans hle)⟩, ?_, ?_, hd'⟩
  · rw [he]; exact (Nat.cast_le.mpr (Nat.le_of_dvd hu (order_min ha))).trans hu'
  · rwa [he]

lemma unique_centre {a : ℝ × ℝ} (hs : NearCentre t P E s) (ha : NearCentre t P E a)
    (hu : 2 * P * E < 1) : s = a := by
  obtain ⟨hx, hy⟩ := crossLabel_coords hs ha
  have hp := hs.1
  have hp' := ha.1
  have hn : (orderPoint s : ℝ) * orderPoint a ≠ 0 := by positivity
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp (hx.1.small (hx.2.trans_lt hu))).resolve_left hn)).symm
    (sub_eq_zero.mp ((mul_eq_zero.mp (hy.1.small (hy.2.trans_lt hu))).resolve_left hn)).symm

lemma lock_dot {d : ℕ} (hd : 0 < d) (hd' : (d : ℝ) ≤ P) (hs : RationalPoint d s)
    (ht : displacement t s ≤ σ) {w : ℤ × ℤ} (hw : |(w.1 : ℝ)| ≤ Real.sqrt Y ∧ |(w.2 : ℝ)| ≤ Real.sqrt Y)
    (hn : NearInteger D (phaseDot w t)) (hlock : P * (2 * Real.sqrt Y * σ + D) < 1) : whole (phaseDot w s) := by
  obtain ⟨a, ha⟩ := hn
  have hσ := (displacement_pos _ _).trans ht
  have hD := (abs_nonneg _).trans ha
  have hi : whole (d * (phaseDot w s - a)) := by
    have h : whole (d * (a : ℝ)) := ⟨(d : ℤ) * a, by push_cast; rfl⟩
    convert ((hs.1.int_mul w.1).add (hs.2.int_mul w.2)).sub h using 1; unfold phaseDot; ring
  refine ⟨a, sub_eq_zero.mp ((mul_eq_zero.mp (hi.small ?_)).resolve_left (by positivity))⟩
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  apply lt_of_le_of_lt _ hlock
  refine mul_le_mul hd' ?_ (abs_nonneg _) ((Nat.cast_nonneg _).trans hd')
  rw [show phaseDot w s - a = phaseDot w t - a -
    (w.1 * (t.1 - s.1) + w.2 * (t.2 - s.2)) by unfold phaseDot; ring, add_comm _ D]
  refine (abs_sub _ _).trans (add_le_add ha ((abs_add_le _ _).trans ?_))
  rw [abs_mul, abs_mul, two_mul, add_mul]
  exact add_le_add (mul_le_mul hw.1 (max_le_iff.mp ht).1 (abs_nonneg _) (by positivity))
    (mul_le_mul hw.2 (max_le_iff.mp ht).2 (abs_nonneg _) (by positivity))

lemma whole_order (p : Block X θ R Y T D Q c W f) (hb : B ⊆ W) (hc : 2 < B.card)
    (hs : ∀ w ∈ B, whole (phaseDot (turn w) s)) : (B.card : ℝ) * orderPoint s ≤ 18 * Y := by
  obtain ⟨hp, he⟩ := turned_frame p hb
  have hn (z : ℤ × ℤ) (hz : z ∈ B.image turn) : NearInteger 0 (phaseDot z s) := by
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    obtain ⟨a, ha⟩ := hs w hw
    exact ⟨a, by rw [ha, sub_self, abs_zero]⟩
  have hc' : 2 < (B.image turn).card := by rwa [card_image_of_injective _ turn_injective]
  have hpos : 0 < ((B.image turn).card : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨d, hd, a, ha, hm, hx, _⟩ := medium_covering hp he hc' (by simpa using hpos) hn
  rw [mul_zero] at hx
  have heq : s = a := displacement_zero (nonpos_of_mul_nonpos_right hx (by positivity))
  rw [heq]
  rw [card_image_of_injective _ turn_injective, Real.sq_sqrt p.norm] at hm
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_of_dvd hd (order_min ha))) (by positivity)).trans hm

lemma short_order {m u d h : ℝ} (hz : 0 < Z) (hm : Y / Z < m * h) (hh : 0 ≤ h) (hu : d * h = u)
    (hb : 2 < m → m * d ≤ 18 * Y) : u ≤ 18 * Z * h ^ 2 ∨ Y ≤ 2 * Z * h := by
  have hm' := (div_lt_iff₀ hz).mp hm
  rcases le_or_gt m 2 with hc | hc
  · right; linarith only [hm', mul_le_mul_of_nonneg_right hc (mul_nonneg hz.le hh)]
  · left; rw [← hu, sq, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hh
    exact (mul_le_mul_iff_right₀ (by linarith : 0 < m)).mp (by linarith only [hm', hb hc])

theorem short_capture (p : Block X θ R Y T D Q c W f) (b : ShortRange R Y D U E Z H V ρ P σ) :
    Captured Y D U E Z V ρ Q W (covered P σ) := by
  intro q hq t
  let S := selections q (covered P σ) t
  let A := wings q W D t
  have hq' := p.pos q hq
  rcases S.eq_empty_or_nonempty with he | ⟨k, hk⟩
  · change Grouping _ _ _ _ _ _ _ _ _ S
    rw [he]
    exact ⟨fun _ => q, by simp, fun d _ i hi => by simp at hi, by simp⟩
  have hpre (j : ℕ × ℕ) (hj : j ∈ S) := covered_preimage hq' (p.moduli q hq).1.2 b.width j
    (show covered P σ (t + point q j) from (mem_filter.mp hj).2)
  obtain ⟨s, hs, _, _, hd⟩ := hpre k hk
  have he (w : ℤ × ℤ) (hw : w ∈ A) : whole (phaseDot (turn w) s) :=
    lock_dot hs.1 hs.2.2.1 hs.2.1 hd (turn_coords (p.norms w (mem_filter.mp hw).1).2.1) (wings_near hw) b.lock
  apply lift_grouping hq' hs.1 hs.2.1
  intro j hj h heq hm
  obtain ⟨a, ha, hu, hx, _⟩ := hpre j hj
  obtain rfl := unique_centre hs ha b.unique
  obtain ⟨hp, horder⟩ := lift_order hq' hs.1 hs.2.1 j
  rw [heq] at horder
  have hh : 1 ≤ h := heq ▸ Nat.gcd_pos_of_pos_right _ hq'
  have hsize := short_order (m := A.card) b.positive hm (Nat.cast_nonneg h)
    (show (orderPoint s : ℝ) * h = orderPoint (centreLift q s j) by exact_mod_cast horder)
    (fun hc => whole_order p (filter_subset _ _) (by exact_mod_cast hc) he)
  have hbound := mul_le_mul hu hx (displacement_pos _ _) ((Nat.cast_nonneg _).trans hu)
  have he' := (hbound.trans b.error).trans (le_mul_of_one_le_right
    ((mul_nonneg (Nat.cast_nonneg _) (displacement_pos _ _)).trans (hbound.trans b.error))
    (Nat.one_le_cast.mpr hh))
  exact exceptional_of_lift b.low hq' (mem_filter.mp hj).2.1 ⟨hp,
    (order_spec (Nat.mul_pos hs.1 hq') (order_translate hq' hs.2.1 j)).2.1, hu.trans b.order, he'⟩
    heq hsize (fun _ => hx.trans b.radius)

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
