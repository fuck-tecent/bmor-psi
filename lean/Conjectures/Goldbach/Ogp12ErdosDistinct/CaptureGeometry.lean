import Conjectures.Goldbach.Ogp12ErdosDistinct.ResidualCost

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
open scoped Classical
noncomputable section

variable {X θ R Y T D U E H F Z V ρ : ℝ} {Q : Finset ℕ} {c : ℕ → ℕ}
  {W B : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ} {q : ℕ} {S : Finset (ℕ × ℕ)} {t s : ℝ × ℝ}

def LowOrders (Y U Z H V : ℝ) := ∀ u h : ℕ, 0 < u → (u : ℝ) ≤ U → 0 < h →
  ((u : ℝ) ≤ 18 * Z * h ^ 2 ∨ Y ≤ 2 * Z * h) → Z * tau u ≤ h ∨ ((u : ℝ) ≤ V ∧ (h : ℝ) ≤ H)

lemma displacement_pos (t s : ℝ × ℝ) : 0 ≤ displacement t s := le_max_of_le_left (abs_nonneg _)

lemma displacement_zero (he : displacement t s ≤ 0) : t = s := by
  obtain ⟨hx, hy⟩ := max_le_iff.mp he
  exact Prod.ext (sub_eq_zero.mp (abs_nonpos_iff.mp hx)) (sub_eq_zero.mp (abs_nonpos_iff.mp hy))

lemma in_disk (ht : t ∈ boxUnit) {u : ℕ} (hu : 0 < u) (hs : RationalPoint u s)
    (hv : (u : ℝ) ≤ V) (hd : displacement t s ≤ ρ) : t ∈ diskCover V ρ := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hs
  have hp : (u : ℝ) ≠ 0 := by positivity
  rw [mul_comm, ← eq_div_iff hp] at ha hb
  obtain ⟨hx, hy⟩ := max_le_iff.mp hd
  rw [ha] at hx; rw [hb] at hy
  exact mem_diskCover ht hu hv hx hy

lemma turned_frame (p : Block X θ R Y T D Q c W f) (hb : B ⊆ W) :
    PrimitiveSet (B.image turn) ∧ Enclosed (B.image turn) (Real.sqrt Y) := by
  constructor
  · intro w hw
    obtain ⟨w, hw', rfl⟩ := mem_image.mp hw
    have h : w.1.gcd w.2 = 1 := (mem_filter.mp (p.dirs (hb hw'))).2.2.1
    simpa [turn, Int.gcd_comm w.2] using h
  · intro w hw
    obtain ⟨w, hw', rfl⟩ := mem_image.mp hw
    exact turn_coords (p.norms w (hb hw')).2.1

lemma wings_near {w : ℤ × ℤ} (hw : w ∈ wings q W D t) : NearInteger D (phaseDot (turn w) (q • t)) := by
  have h := near_neg.mp (show NearInteger D (-(q * phaseDot (turn w) t)) from (mem_filter.mp hw).2)
  rw [show phaseDot (turn w) (q • t) = q * phaseDot (turn w) t by
    simp only [phaseDot, Prod.smul_fst, Prod.smul_snd]; simp only [nsmul_eq_mul]; ring]
  exact h

lemma lift_grouping (hq : 0 < q) {d : ℕ} (hd : 0 < d) (hs : RationalPoint d s)
    (he : ∀ j ∈ S, ∀ h : ℕ, (orderPoint (centreLift q s j)).gcd q = h →
      Y / Z < B.card * (h : ℝ) → h ∈ exceptional U E Z V ρ (t + point q j) q) :
    Grouping Y U E Z V ρ q t B S :=
  ⟨fun j => (orderPoint (centreLift q s j)).gcd q, fun _ _ => Nat.gcd_dvd_right _ _,
    fun _ _ => lift_friends hq hd hs (fun _ hj => (mem_filter.mp hj).2), fun j hj => he j hj _ rfl⟩

lemma exceptional_of_lift (low : LowOrders Y U Z H V) {a : ℝ × ℝ} {h : ℕ} (hq : 0 < q)
    (ht : t ∈ boxUnit) (ha : NearCentre t U (E * h) a) (he : (orderPoint a).gcd q = h)
    (hu : (orderPoint a : ℝ) ≤ 18 * Z * h ^ 2 ∨ Y ≤ 2 * Z * h)
    (hd : (h : ℝ) ≤ H → displacement t a ≤ ρ) : h ∈ exceptional U E Z V ρ t q := by
  have hp : 0 < h := he ▸ Nat.gcd_pos_of_pos_right _ hq
  refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨he ▸ Nat.gcd_dvd_right _ _, hq.ne'⟩,
    a, ha, he ▸ Nat.gcd_dvd_left _ _, ?_⟩
  rcases low _ h ha.1 ha.2.2.1 hp hu with hτ | ⟨hv, hh⟩
  · exact Or.inr hτ
  · exact Or.inl (in_disk ht ha.1 ha.2.1 hv (hd hh))

structure MediumRange (R Y D U E Z H V ρ : ℝ) : Prop where
  positive : 0 < Z
  wide : 2 * R * Z < Y
  thin : 162 * R * Z * D < 1
  order : 18 * Z * R ^ 2 ≤ U
  error : 36 * Z * D ≤ E * Real.sqrt Y
  radius : 36 * Z * D * H ≤ ρ * R * Real.sqrt Y
  low : LowOrders Y U Z H V

lemma medium_charge_bound (b : MediumRange R Y D U E Z H V ρ) (hr : 0 < R) (hd : 0 < D)
    {m d u h r x : ℝ} (hm : 0 < m) (hu : h ≤ u) (hh : 0 < h) (hhr : h ≤ r) (hr' : r ≤ R)
    (hr₀ : R / 2 ≤ r) (hx : 0 ≤ x) (he : u ≤ d * h) (hk : m * d ≤ 18 * Y)
    (hx' : m * d * (x * r) ≤ 18 * Real.sqrt Y * D) (hm' : Y / Z < m * h) :
    u ≤ U ∧ u * x ≤ E * h ∧ u ≤ 18 * Z * h ^ 2 ∧ (h ≤ H → x ≤ ρ) := by
  have hz := b.positive
  have hy := lt_trans (by positivity : 0 < 2 * R * Z) b.wide
  have hy' := Real.sqrt_pos.mpr hy
  have hyq := Real.sq_sqrt hy.le
  have hrp : 0 < r := by linarith
  have hmz := (div_lt_iff₀ hz).mp hm'
  have hd' : d ≤ 18 * Z * h := (mul_le_mul_iff_right₀ hm).mp (by linarith only [hk, hmz])
  have hdh : u ≤ 18 * Z * h ^ 2 := he.trans (by rw [sq, ← mul_assoc]; gcongr)
  have hh' := hhr.trans hr'
  have hx₁ : u * x * (R * Real.sqrt Y) ≤ 36 * Z * D * h ^ 2 := by
    apply (mul_le_mul_iff_right₀ hy').mp
    calc
      _ = Y * u * x * R := by linear_combination u * x * R * hyq
      _ ≤ m * h * Z * (d * h) * x * (2 * r) := by
        have hu' : 0 ≤ u := by linarith
        have hd₀ : 0 < d := pos_of_mul_pos_left ((hh.trans_le hu).trans_le he) hh.le
        gcongr; linarith
      _ = (m * d * (x * r)) * (2 * Z * h ^ 2) := by ring
      _ ≤ 18 * Real.sqrt Y * D * (2 * Z * h ^ 2) := by gcongr
      _ = _ := by ring
  refine ⟨hdh.trans ((show 18 * Z * h ^ 2 ≤ 18 * Z * R ^ 2 by gcongr).trans b.order), ?_, hdh, ?_⟩
  · apply (mul_le_mul_iff_left₀ (by positivity : 0 < R * Real.sqrt Y)).mp
    linarith only [hx₁, mul_le_mul_of_nonneg_right b.error (mul_nonneg hh.le hr.le),
      mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ 36 * Z * D * h)]
  · intro hh₀
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < R * Real.sqrt Y)).mp
    apply (mul_le_mul_iff_left₀ hh).mp
    linarith only [hx₁, mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ x * (R * Real.sqrt Y)),
      mul_le_mul_of_nonneg_left hh₀ (by positivity : 0 ≤ 36 * Z * D * h), mul_le_mul_of_nonneg_right b.radius hh.le]

theorem medium_capture (p : Block X θ R Y T D Q c W f) (b : MediumRange R Y D U E Z H V ρ) :
    Captured Y D U E Z V ρ Q W (fun t => t ∈ boxUnit) := by
  intro q hq t
  let A := wings q W D t
  have hq' := p.pos q hq
  have hz := b.positive
  have hr := p.radius
  have hy := lt_trans (by positivity : 0 < 2 * R * Z) b.wide
  obtain ⟨hr₀, hr'⟩ := (p.moduli q hq).1
  rcases le_or_gt (A.card * (q : ℝ)) (Y / Z) with hsm | hsm
  · exact grouping_small hq' hsm
  have hn := (div_lt_iff₀ hz).mp hsm
  have hn' : Y < A.card * R * Z := hn.trans_le (by gcongr)
  have hm : 2 < A.card := by
    have h₁ : 2 * (R * Z) < A.card * (R * Z) := by linarith [b.wide]
    exact_mod_cast (lt_of_mul_lt_mul_right h₁ (by positivity))
  have hbig : 162 * Real.sqrt Y ^ 2 * D < (A.card : ℝ) := by
    rw [Real.sq_sqrt hy.le]
    apply (mul_lt_mul_iff_left₀ (by positivity : 0 < R * Z)).mp
    linarith only [hn', mul_lt_mul_of_pos_left b.thin hy]
  obtain ⟨hp, hb⟩ := turned_frame p (show A ⊆ W from filter_subset _ _)
  have hcard := card_image_of_injective A turn_injective
  have he (w : ℤ × ℤ) (hw : w ∈ A.image turn) : NearInteger D (phaseDot w (q • t)) := by
    obtain ⟨w, hw', rfl⟩ := mem_image.mp hw
    exact wings_near hw'
  obtain ⟨d, hd, s, hs, hc, hx, _⟩ := medium_covering hp hb (by rwa [hcard]) (by rwa [hcard]) he
  rw [hcard, Real.sq_sqrt hy.le] at hc
  rw [hcard] at hx
  apply lift_grouping hq' hd hs
  intro j hj h heq hm'
  let a := centreLift q s j
  obtain ⟨hu, he'⟩ := lift_order hq' hd hs j
  rw [heq] at he'
  have hle : orderPoint a ≤ d * h := he' ▸ Nat.mul_le_mul_right h (Nat.le_of_dvd hd (order_min hs))
  have hhr : h ≤ q := Nat.le_of_dvd hq' (heq ▸ Nat.gcd_dvd_right _ _)
  have hhu : h ≤ orderPoint a := Nat.le_of_dvd hu (heq ▸ Nat.gcd_dvd_left _ _)
  have hh : 0 < h := heq ▸ Nat.gcd_pos_of_pos_right _ hq'
  rw [← lift_displacement hq' t s j] at hx
  obtain ⟨hu', hd', hsmall, hnear⟩ := medium_charge_bound b hr p.width
    (by exact_mod_cast (show 0 < A.card by omega) : 0 < (A.card : ℝ)) (Nat.cast_le.mpr hhu)
    (Nat.cast_pos.mpr hh) (Nat.cast_le.mpr hhr) hr' hr₀ (displacement_pos _ _) (by exact_mod_cast hle)
    hc hx hm'
  exact exceptional_of_lift b.low hq' (mem_filter.mp hj).2
    ⟨hu, (order_spec (Nat.mul_pos hd hq') (order_translate hq' hs j)).2.1, hu', hd'⟩ heq (Or.inl hsmall) hnear

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
