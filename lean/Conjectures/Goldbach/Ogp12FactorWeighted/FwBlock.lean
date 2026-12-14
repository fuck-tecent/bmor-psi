import Conjectures.Goldbach.Ogp12FactorWeighted.FwPhysical
import Conjectures.Goldbach.Ogp12FiWeighted.ShortGeometry

/- Separate primitivity, support and the frequency argument from the
   Vaughan cutoffs of Ogp12FiWeighted. -/

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
noncomputable section

open scoped Classical
variable {X θ R Y T D U E H F Z V ρ P σ K L : ℝ} {Q : Finset ℕ} {c : ℕ → ℕ}
  {W B : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ} {q : ℕ} {S : Finset (ℕ × ℕ)} {t s : ℝ × ℝ}
  {keep : ℝ × ℝ → Prop}

structure FwBlock (X θ R Y T D : ℝ) (Q : Finset ℕ) (c : ℕ → ℕ) (W : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℂ)
    : Prop extends Packet X R Y T D Q c W f where
  exponent : θ < 3 / 22
  upper : R ≤ X
  units : Q ⊆ unitModuli X θ c
  prim : PrimitiveSet W
  dirs : ∀ w ∈ W, 0 < rad w ∧ rad w ≤ ⌊X⌋₊
  coeff : ∀ z, ‖f z‖ ≤ 1
  range : ∀ w ∈ W, ∀ z, f z ≠ 0 → (rad w : ℝ) * rad z ≤ X

lemma fw_aggregate_grid (p : FwBlock X θ R Y T D Q c W f) {m : ℕ} (hm : 2 * ⌊10 * X⌋₊ < m) :
    ∑ j ∈ grid m, ∑ w ∈ W, ‖sample (packetAggregate X D Q c f w) (point m j)‖ ^ 2 ≤
      (m : ℝ) ^ 2 * physLoss X := by
  have hb (w : ℤ × ℤ) (hw : w ∈ W) : Function.support (packetAggregate X D Q c f w) ⊆ disc (10 * X) := by
    intro z hz
    obtain ⟨q, hq, hn⟩ := exists_ne_zero_of_sum_ne_zero hz
    exact bounded_support (p.norms w hw).1 (bounded_gram (p.pos q hq) (c q) (p.normal q hq w hw)
      p.coeff (p.range w hw)) hn
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fw_physical_space p.size p.exponent p.units p.dirs
    (p := fun _ _ => bandKernel X D) (f := fun _ => f) p.normal (fun _ _ => p.coeff) p.range) (sq_nonneg _))
  rw [mul_sum]
  exact sum_le_sum fun w hw => (sample_parseval hm (hb w hw)).le

theorem fw_residual_cost (p : FwBlock X θ R Y T D Q c W f) (hl : 0 < L) (hk : 0 ≤ K)
    (hs : scarce K D Q W keep) {m : ℕ} (hm : 2 * ⌊10 * X⌋₊ < m) :
    2 * ∑ j ∈ grid m, sheetResidual X D Q c W f keep (point m j) ≤
      (m : ℝ) ^ 2 * ((K * L + 2 * R * W.card * (1 / X ^ 16) ^ 2) * (∑' z, ‖f z‖ ^ 2) + physLoss X / L) := by
  have hm' := grid_mono hm (by linarith [p.size] : X ≤ 10 * X)
  rw [mul_sum]
  refine (sum_le_sum fun j hj => residual_one_site p.toPacket hl hk hs (grid_point hj)).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← mul_sum, ← mul_sum,
    sample_parseval hm' p.support, sum_comm (s := grid m) (t := W) (f := fun j w => offCost Q c w f (point m j))]
  have ho := sum_le_sum (s := W) (fun w _ => off_grid p.toPacket hm' w)
  rw [sum_const, nsmul_eq_mul] at ho
  refine (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right (fw_aggregate_grid p hm) hl.le))
    (mul_le_mul_of_nonneg_left ho (sq_nonneg _))).trans_eq ?_
  ring

lemma fw_turned_frame (p : FwBlock X θ R Y T D Q c W f) (hb : B ⊆ W) :
    PrimitiveSet (B.image turn) ∧ Enclosed (B.image turn) (Real.sqrt Y) := by
  constructor
  · intro w hw
    obtain ⟨w, hw', rfl⟩ := mem_image.mp hw
    have h : w.1.gcd w.2 = 1 := p.prim w (hb hw')
    simpa [turn, Int.gcd_comm w.2] using h
  · intro w hw
    obtain ⟨w, hw', rfl⟩ := mem_image.mp hw
    exact turn_coords (p.norms w (hb hw')).2.1

theorem fw_medium_capture (p : FwBlock X θ R Y T D Q c W f) (b : MediumRange R Y D U E Z H V ρ) :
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
  obtain ⟨hp, hb⟩ := fw_turned_frame p (show A ⊆ W from filter_subset _ _)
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
lemma fw_whole_order (p : FwBlock X θ R Y T D Q c W f) (hb : B ⊆ W) (hc : 2 < B.card)
    (hs : ∀ w ∈ B, whole (phaseDot (turn w) s)) : (B.card : ℝ) * orderPoint s ≤ 18 * Y := by
  obtain ⟨hp, he⟩ := fw_turned_frame p hb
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

theorem fw_short_capture (p : FwBlock X θ R Y T D Q c W f) (b : ShortRange R Y D U E Z H V ρ P σ) :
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
    (fun hc => fw_whole_order p (filter_subset _ _) (by exact_mod_cast hc) he)
  have hbound := mul_le_mul hu hx (displacement_pos _ _) ((Nat.cast_nonneg _).trans hu)
  have he' := (hbound.trans b.error).trans (le_mul_of_one_le_right
    ((mul_nonneg (Nat.cast_nonneg _) (displacement_pos _ _)).trans (hbound.trans b.error))
    (Nat.one_le_cast.mpr hh))
  exact exceptional_of_lift b.low hq' (mem_filter.mp hj).2.1 ⟨hp,
    (order_spec (Nat.mul_pos hs.1 hq') (order_translate hq' hs.2.1 j)).2.1, hu.trans b.order, he'⟩
    heq hsize (fun _ => hx.trans b.radius)

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
