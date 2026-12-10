import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.Defs

/-!
# Relative coordinates in a fibre, and the count of interacting positions (Lemma 5.1)

For a position `v = (x₁, y₁)` of the fibre `g` (`N ∣ y₁ - g x₁`, `z₁ = (y₁ - g x₁) / N` prime to
`x₁`) we fix `x̂, ẑ` with `x₁ ẑ - z₁ x̂ = 1` and `0 ≤ x̂ < x₁`.  A position `u = (x, y)` of the fibre,
`z = (y - g x) / N`, gets the relative vector `w(u) = (ẑ x - x̂ z, x₁ z - z₁ x)`.  Then
`det(u, u') = N det(w(u), w(u'))`, `w₁ + r w₂ = x / x₁` with `r = x̂ / x₁ ∈ [0, 1)`, `w(v) = (1, 0)`,
and `w` is injective on the fibre.  With Lemma 5.1 this bounds the number of endpoints of chains
of length `2R` from `v` by `2^23 R H`.
-/

namespace KcShiftTII
namespace C2Red

/-- The completion of a primitive vector of the fibre. -/
lemma exists_completion (x₁ z₁ : ℤ) (hx : 0 < x₁) (hg : Int.gcd x₁ z₁ = 1) :
    ∃ xh zh : ℤ, x₁ * zh - z₁ * xh = 1 ∧ 0 ≤ xh ∧ xh < x₁ := by
  have hb := Int.gcd_eq_gcd_ab x₁ z₁
  rw [hg] at hb
  set s := Int.gcdA x₁ z₁
  set t := Int.gcdB x₁ z₁
  -- 1 = x₁ s + z₁ t ; take xh0 = -t, zh0 = s
  set q := (-t) / x₁
  refine ⟨(-t) % x₁, s - q * z₁, ?_, Int.emod_nonneg _ hx.ne', Int.emod_lt_of_pos _ hx⟩
  have : (-t) % x₁ = -t - x₁ * q := Int.emod_def (-t) x₁
  rw [this]
  push_cast at hb
  linear_combination -hb

/-- The relative vector. -/
def relVec (x₁ z₁ xh zh : ℤ) (x z : ℤ) : ℤ × ℤ := (zh * x - xh * z, x₁ * z - z₁ * x)

lemma relVec_det (x₁ z₁ xh zh : ℤ) (h1 : x₁ * zh - z₁ * xh = 1) (x z x' z' : ℤ) :
    (relVec x₁ z₁ xh zh x z).1 * (relVec x₁ z₁ xh zh x' z').2 -
      (relVec x₁ z₁ xh zh x z).2 * (relVec x₁ z₁ xh zh x' z').1 = x * z' - z * x' := by
  simp only [relVec]
  linear_combination (x * z' - z * x') * h1

lemma relVec_tau (x₁ z₁ xh zh : ℤ) (hx : x₁ ≠ 0) (h1 : x₁ * zh - z₁ * xh = 1) (x z : ℤ) :
    ((relVec x₁ z₁ xh zh x z).1 : ℝ) + ((xh : ℝ) / (x₁ : ℝ)) * ((relVec x₁ z₁ xh zh x z).2 : ℝ) =
      (x : ℝ) / (x₁ : ℝ) := by
  have hx' : (x₁ : ℝ) ≠ 0 := by exact_mod_cast hx
  have h1' : (x₁ : ℝ) * (zh : ℝ) - (z₁ : ℝ) * (xh : ℝ) = 1 := by exact_mod_cast h1
  simp only [relVec]; push_cast
  field_simp
  linear_combination (x : ℝ) * h1'

lemma relVec_base (x₁ z₁ xh zh : ℤ) (h1 : x₁ * zh - z₁ * xh = 1) :
    relVec x₁ z₁ xh zh x₁ z₁ = (1, 0) := by
  simp only [relVec, Prod.mk.injEq]
  constructor
  · linear_combination h1
  · ring

lemma relVec_inj (x₁ z₁ xh zh : ℤ) (h1 : x₁ * zh - z₁ * xh = 1) {x z x' z' : ℤ}
    (h : relVec x₁ z₁ xh zh x z = relVec x₁ z₁ xh zh x' z') : x = x' ∧ z = z' := by
  simp only [relVec, Prod.mk.injEq] at h
  obtain ⟨ha, hb⟩ := h
  constructor
  · linear_combination x₁ * ha + xh * hb - (x - x') * h1
  · linear_combination z₁ * ha + zh * hb - (z - z') * h1

/-- The fibre coordinate `z = (y - g x) / N`. -/
def zco (N : ℤ) (g : ℕ) (u : ℕ × ℕ) : ℤ := ((u.2 : ℤ) - (g : ℤ) * (u.1 : ℤ)) / N

lemma det_eq_N_mul (N : ℤ) (g : ℕ) (u u' : ℕ × ℕ)
    (hu : N ∣ (u.2 : ℤ) - (g : ℤ) * (u.1 : ℤ)) (hu' : N ∣ (u'.2 : ℤ) - (g : ℤ) * (u'.1 : ℤ)) :
    (u.1 : ℤ) * (u'.2 : ℤ) - (u.2 : ℤ) * (u'.1 : ℤ) =
      N * ((u.1 : ℤ) * zco N g u' - zco N g u * (u'.1 : ℤ)) := by
  have e1 : (u.2 : ℤ) = (g : ℤ) * (u.1 : ℤ) + N * zco N g u := by
    simp only [zco]; rw [Int.mul_ediv_cancel' hu]; ring
  have e2 : (u'.2 : ℤ) = (g : ℤ) * (u'.1 : ℤ) + N * zco N g u' := by
    simp only [zco]; rw [Int.mul_ediv_cancel' hu']; ring
  rw [e1, e2]; ring

/-- The count of interacting positions: endpoints of chains of length `2R` from `v` whose
consecutive determinants are less than `10 H |N|` in modulus, all first coordinates in `[U, 16U]`. -/
theorem chain_endpoints_card_le (h51 : Lem51Stmt) (N : ℤ) (hN : N ≠ 0) (g : ℕ) (H R U : ℕ)
    (hH : 1 ≤ H) (hR : 1 ≤ R) (hU : 1 ≤ U) (v : ℕ × ℕ) (hv : inFiber N g v)
    (T : Finset (ℕ × ℕ))
    (hT : ∀ v' ∈ T, ∃ ch : ℕ → ℕ × ℕ, ch 0 = v ∧ ch (2 * R) = v' ∧
      (∀ i, i ≤ 2 * R → U ≤ (ch i).1 ∧ (ch i).1 ≤ 16 * U ∧
        N ∣ ((ch i).2 : ℤ) - (g : ℤ) * ((ch i).1 : ℤ)) ∧
      (∀ i, i < 2 * R → |((ch i).1 : ℤ) * ((ch (i + 1)).2 : ℤ) - ((ch i).2 : ℤ) * ((ch (i + 1)).1 : ℤ)|
        < 10 * (H : ℤ) * |N|)) :
    (T.card : ℝ) ≤ 2 ^ 23 * (R : ℝ) * (H : ℝ) := by
  classical
  by_cases hTe : T = ∅
  · rw [hTe]; simp; positivity
  obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hTe
  obtain ⟨ch₀, hc0, _, hpos₀, _⟩ := hT v₀ hv₀
  have hvU : U ≤ v.1 ∧ v.1 ≤ 16 * U := by
    have := hpos₀ 0 (Nat.zero_le _); rw [hc0] at this; exact ⟨this.1, this.2.1⟩
  have hx₁ : (0 : ℤ) < (v.1 : ℤ) := by exact_mod_cast (by omega : 0 < v.1)
  obtain ⟨xh, zh, h1, hxh0, hxh1⟩ := exists_completion (v.1 : ℤ) (zco N g v) hx₁ hv.2
  set r : ℝ := (xh : ℝ) / ((v.1 : ℤ) : ℝ) with hr
  have hx₁r : (0 : ℝ) < ((v.1 : ℤ) : ℝ) := by exact_mod_cast hx₁
  have hr0 : 0 ≤ r := div_nonneg (by exact_mod_cast hxh0) hx₁r.le
  have hr1 : r < 1 := by
    rw [hr, div_lt_one hx₁r]; exact_mod_cast hxh1
  let W : ℕ × ℕ → ℤ × ℤ := fun u => relVec (v.1 : ℤ) (zco N g v) xh zh (u.1 : ℤ) (zco N g u)
  set B : ℤ := 2 ^ 18 * (R : ℤ) * (H : ℤ)
  set B' : ℤ := 2 ^ 17 * (R : ℤ) * (H : ℤ)
  set F := ((Finset.Icc (-B) B ×ˢ Finset.Icc (-B') B').filter
          (fun w : ℤ × ℤ => (1 : ℝ) / 16 ≤ ((w.1 : ℤ) : ℝ) + r * ((w.2 : ℤ) : ℝ) ∧
            ((w.1 : ℤ) : ℝ) + r * ((w.2 : ℤ) : ℝ) ≤ 16)) with hF
  have hmaps : ∀ v' ∈ T, W v' ∈ F := by
    intro v' hv'
    obtain ⟨ch, hc0, hcR, hpos, hdet⟩ := hT v' hv'
    let w : ℕ → ℤ × ℤ := fun i => W (ch i)
    have hw0 : w 0 = (1, 0) := by
      show W (ch 0) = (1, 0)
      rw [hc0]; exact relVec_base _ _ _ _ h1
    have htau : ∀ i, i ≤ 2 * R → ((w i).1 : ℝ) + r * ((w i).2 : ℝ) = ((ch i).1 : ℝ) / (v.1 : ℝ) := by
      intro i _
      have := relVec_tau (v.1 : ℤ) (zco N g v) xh zh hx₁.ne' h1 ((ch i).1 : ℤ) (zco N g (ch i))
      simpa [w, W, hr] using this
    have hτ : ∀ i, i ≤ 2 * R → 1 / 16 ≤ ((w i).1 : ℝ) + r * ((w i).2 : ℝ) ∧
        ((w i).1 : ℝ) + r * ((w i).2 : ℝ) ≤ (16 : ℝ) := by
      intro i hi
      rw [htau i hi]
      obtain ⟨a1, a2, _⟩ := hpos i hi
      have hv1 : (0 : ℝ) < (v.1 : ℝ) := by exact_mod_cast (by omega : 0 < v.1)
      have ha1 : (U : ℝ) ≤ ((ch i).1 : ℝ) := by exact_mod_cast a1
      have ha2 : ((ch i).1 : ℝ) ≤ 16 * (U : ℝ) := by exact_mod_cast a2
      have hb1 : (U : ℝ) ≤ (v.1 : ℝ) := by exact_mod_cast hvU.1
      have hb2 : (v.1 : ℝ) ≤ 16 * (U : ℝ) := by exact_mod_cast hvU.2
      have hU0 : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
      constructor
      · rw [le_div_iff₀ hv1]; nlinarith
      · rw [div_le_iff₀ hv1]; nlinarith
    have hdetw : ∀ i, i < 2 * R →
        |(w i).1 * (w (i + 1)).2 - (w i).2 * (w (i + 1)).1| < 10 * (H : ℤ) := by
      intro i hi
      have hd := hdet i hi
      have hNi := (hpos i hi.le).2.2
      have hNi' := (hpos (i + 1) hi).2.2
      rw [det_eq_N_mul N g _ _ hNi hNi', abs_mul] at hd
      have hrel := relVec_det (v.1 : ℤ) (zco N g v) xh zh h1 ((ch i).1 : ℤ) (zco N g (ch i))
        ((ch (i + 1)).1 : ℤ) (zco N g (ch (i + 1)))
      show |(W (ch i)).1 * (W (ch (i + 1))).2 - (W (ch i)).2 * (W (ch (i + 1))).1| < _
      simp only [W]; rw [hrel]
      have hNpos : 0 < |N| := abs_pos.mpr hN
      have : |N| * |((ch i).1 : ℤ) * zco N g (ch (i + 1)) - zco N g (ch i) * ((ch (i + 1)).1 : ℤ)|
          < |N| * (10 * (H : ℤ)) := by linarith
      exact lt_of_mul_lt_mul_left this hNpos.le
    have hb := h51.1 H r hH hr0 hr1 (2 * R) w hw0 hτ hdetw (2 * R) le_rfl
    have hwR : w (2 * R) = W v' := by show W (ch (2 * R)) = W v'; rw [hcR]
    rw [hwR] at hb
    obtain ⟨hb2, hb1⟩ := hb
    have hR' : (1 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR
    have hH' : (1 : ℤ) ≤ (H : ℤ) := by exact_mod_cast hH
    have e2 : |(W v').2| ≤ B' := by
      have : (2 : ℤ) ^ 16 * ((2 * R : ℕ) : ℤ) * (H : ℤ) = B' := by
        simp only [B']; push_cast; ring
      rw [← this]; exact hb2
    have hRH : (1 : ℤ) ≤ (R : ℤ) * (H : ℤ) := by nlinarith
    have e1 : |(W v').1| ≤ B := by
      have : (16 : ℤ) + B' ≤ B := by simp only [B, B']; nlinarith
      linarith
    rw [hF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨abs_le.mp e1, abs_le.mp e2⟩, ?_⟩
    have := hτ (2 * R) le_rfl
    rw [hwR] at this
    exact this
  have hinj : Set.InjOn W T := by
    intro u hu u' hu' huu
    obtain ⟨ch, _, hcR, hpos, _⟩ := hT u hu
    obtain ⟨ch', _, hcR', hpos', _⟩ := hT u' hu'
    have hNu : N ∣ (u.2 : ℤ) - (g : ℤ) * (u.1 : ℤ) := by
      have := (hpos (2 * R) le_rfl).2.2; rwa [hcR] at this
    have hNu' : N ∣ (u'.2 : ℤ) - (g : ℤ) * (u'.1 : ℤ) := by
      have := (hpos' (2 * R) le_rfl).2.2; rwa [hcR'] at this
    obtain ⟨ex, ez⟩ := relVec_inj _ _ _ _ h1 huu
    have hx : u.1 = u'.1 := by exact_mod_cast ex
    have e1 : (u.2 : ℤ) = (g : ℤ) * (u.1 : ℤ) + N * zco N g u := by
      simp only [zco]; rw [Int.mul_ediv_cancel' hNu]; ring
    have e2 : (u'.2 : ℤ) = (g : ℤ) * (u'.1 : ℤ) + N * zco N g u' := by
      simp only [zco]; rw [Int.mul_ediv_cancel' hNu']; ring
    have hy : (u.2 : ℤ) = (u'.2 : ℤ) := by rw [e1, e2, ez, ex]
    exact Prod.ext hx (by exact_mod_cast hy)
  have hcard : T.card ≤ F.card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (fun w hw => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw; exact hmaps u hu)
  have hF' := h51.2 H R r hH hR hr0 hr1
  calc (T.card : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hcard
    _ ≤ _ := hF'

end C2Red
end KcShiftTII
