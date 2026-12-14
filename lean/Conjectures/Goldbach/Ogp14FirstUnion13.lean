import Mathlib
import Conjectures.Goldbach.Ogp14FirstUnion13.Part3Saturation
import Conjectures.Goldbach.Ogp14FirstUnion13.Part4Sieve
import Conjectures.Goldbach.Ogp14FirstUnion13.Part5Geometry
import Conjectures.Goldbach.Ogp14FirstUnion13.Part8Positive
import Conjectures.Goldbach.Ogp14FirstUnion13.Part10Negative

open Finset Filter Real
open scoped Classical
namespace FirstUnion

-- The energy lower certificate allows a coarse five-step regulator enclosure.
lemma numeric_B {r m : ℝ} (hr : 0 ≤ r) (hr' : r < 2.74) (hm : 15 < m) :
    π^3 * r^((1:ℝ)/6)/(8*m) + 0.01 ≤ 0.33 := by
  have hs : r ^ ((1:ℝ)/6) ≤ 1.2 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num : (0:ℝ) ≤ 1.2)
      (by decide : (6:ℕ) ≠ 0)).mp ?_
    rw [← rpow_mul_natCast hr]
    norm_num
    linarith
  have hp := mul_le_mul (pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 3) hs
    (by positivity) (by positivity)
  rw [← le_sub_iff_add_le, div_le_iff₀ (by linarith : 0 < 8*m)]
  linarith only [hp,hm]

set_option maxRecDepth 4000 in
lemma positive_constant (P : Fin 6 → E.Point) (hP : coords P) (hi : Independent P) :
    SixEnergy.boundB (W := W) P + 0.01 ≤ 0.33 := by
  let : (Artin.Rational W).IsElliptic := elliptic
  obtain ⟨L,hd,hz,e,he,_⟩ := SixEnergy.Positive.realize (W := W) P hi
  have hnn : 0 ≤ SixEnergy.reg (W := W) P := he ▸ sq_nonneg _
  have hr := regulator_bound P hP
  have eq : regulator P = SixEnergy.reg (W := W) P := by
    rw [regulator_eq]
    rfl
  unfold SixEnergy.boundB
  rw [← eq] at hnn ⊢
  refine numeric_B (r := regulator P) (m := SixEnergy.Radial.m) hnn hr ?_
  obtain ⟨c,hc,hc'⟩ := Conjectures.Goldbach.Anon14Lower
  refine lt_of_lt_of_le (show 15 < c by linarith) (le_csInf ?_ ?_)
  · exact ⟨SixEnergy.Radial.total 1,1,by simp,rfl⟩
  · rintro t ⟨B,hB,rfl⟩
    exact hc' B hB

lemma negative_constant : SixShift.sharp + 0.005 ≤ 0.15 := by
  have h : (1.73:ℝ) ≤ √3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [SixShift.sharp, ← le_sub_iff_add_le, div_le_iff₀ (by positivity : 0 < 4*√3)]
  linarith

-- Tangent majorant adapted from local first-union13 scratch 5271, Moments.
lemma tangent (u : ℝ) (hu : 0 < u) :
    1 ≤ 0.6912 * (1/u^3) + (5/12) * u^2 := by
  have h : 0 ≤ (u - 6/5)^2 * (3*u^3 + 6*(6/5)*u^2 + 4*(6/5)^2*u + 2*(6/5)^3) := by
    positivity
  field_simp
  linarith only [h]

lemma combine (H : ℝ) (hH : 0 < H) (B : Finset ℕ) (s : ℕ → ℝ)
    (hp : ∀ p ∈ B, p.Prime) (hs : ∀ p ∈ B, 0 < s p)
    (hn : (∑ p ∈ B, w p * s p ^ (-2:ℝ)) ≤ 0.15 * H)
    (hu : (∑ p ∈ B, w p * s p ^ ((4:ℝ)/3)) ≤ 0.33 * H) :
    (∑ p ∈ B, w p) ≤ 0.25 * H := by
  have h : (∑ p ∈ B, w p) ≤ 0.6912 * (∑ p ∈ B, w p * s p ^ (-2:ℝ)) +
      (5/12) * ∑ p ∈ B, w p * s p ^ ((4:ℝ)/3) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p h => ?_
    have ht := hs p h
    have hv := mul_le_mul_of_nonneg_left (tangent (s p ^ ((2:ℝ)/3)) (by positivity))
      (SixEnergy.w_nonneg (hp p h))
    rw [← rpow_mul_natCast ht.le, ← rpow_mul_natCast ht.le,
      show (2:ℝ)/3 * (3:ℕ) = 2 by norm_num, show (2:ℝ)/3 * (2:ℕ) = 4/3 by norm_num,
      one_div, ← rpow_neg ht.le] at hv
    change w p * _ ≤ w p * _ at hv
    linarith only [hv]
  linarith only [h,hn,hu,hH]

lemma cutoff_grows : Tendsto cutoff atTop atTop := by
  apply tendsto_nat_floor_atTop.comp
  refine ((tendsto_exp_mul_div_rpow_atTop 2 (1/4) (by norm_num)).comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply]
  rw [rpow_def_of_pos (by positivity : 0 < (n:ℝ)), mul_comm (log _)]
  norm_num

lemma window_logs {p X : ℕ} {H : ℝ} (hp : p ∈ window H X) :
    p.Prime ∧ log X - H < log p ∧ log p ≤ log X := by
  obtain ⟨hp,hl⟩ := mem_filter.mp hp
  obtain ⟨hm,hpr⟩ := mem_filter.mp hp
  have hu := (mem_Icc.mp hm).2
  have hpos : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
  have hX : 0 < (X:ℝ) := hpos.trans_le (Nat.cast_le.mpr hu)
  have h := log_lt_log (div_pos hX (exp_pos H)) hl
  rw [log_div hX.ne' (exp_pos H).ne', log_exp] at h
  exact ⟨hpr,h,log_le_log hpos (Nat.cast_le.mpr hu)⟩

lemma orbit_input (P : Fin 6 → E.Point) :
    ∃ M : ℕ, ∀ l : Nat.Primes, M ≤ l.val → SixFields.torsionOrbit W l := by
  let : (Artin.Rational W).IsElliptic := elliptic
  obtain ⟨D,_,_⟩ := Artin.compatible_family (W := W) P
  refine ⟨0,fun l _ => ?_⟩
  let : Fact l.val.Prime := ⟨l.property⟩
  let d := D l
  intro X Y hX hY hx hy
  obtain ⟨x,rfl⟩ := (d.torsion _).mpr hX
  obtain ⟨y,rfl⟩ := (d.torsion _).mpr hY
  have hsurj : Function.Surjective (SixFields.Kummer.linearPart d.toLayer) := by
    intro g
    obtain ⟨σ,hσ⟩ := Small.single d g.toAddEquiv
    exact ⟨σ,LinearEquiv.ext (fun z => DFunLike.congr_fun hσ z)⟩
  obtain ⟨σ,hσ⟩ := SixFields.Kummer.vectors_of_dual _ (SixFields.Kummer.dual_of_full _ hsurj)
    x y (fun e => hx (by rw [e,map_zero])) (fun e => hy (by rw [e,map_zero]))
  exact ⟨σ,(d.onTorsion _ _).trans (congrArg d.t hσ)⟩

-- Pick a single failed layer per prime, then clip the scale on the right.
set_option maxHeartbeats 1200000 in
theorem whole_bound (P : Fin 6 → E.Point) (hP : coords P) (hi : Independent P) :
    ∀ᶠ H : ℝ in atTop, ∀ᶠ X : ℕ in atTop, mass H X (whole P X) ≤ 0.26 * H := by
  let : (Artin.Rational W).IsElliptic := elliptic
  obtain ⟨m,A₀,hs⟩ := SixEnergy.small (W := W) P (orbit_input P) hi (by norm_num : (0:ℝ) < 0.01)
  have hn := SixEnergy.negative (W := W) P (orbit_input P) hi (by norm_num : (0:ℝ) < 0.005)
  obtain ⟨A,hnA,hA,hA₀⟩ := (hn.and ((eventually_ge_atTop 0).and (eventually_ge_atTop A₀))).exists
  have hu := SixEnergy.positive (W := W) P hi hA (by norm_num : (0:ℝ) < 0.01)
  have hlog : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hs m le_rfl A hA₀,hnA,hu,eventually_gt_atTop 0] with H hsH hnH huH hH
  filter_upwards [hlog.eventually hsH,hlog.eventually hnH,hlog.eventually huH,
    cutoff_grows.eventually (eventually_ge_atTop m)] with X hsX hnX huX hX
  let S := (window H X).filter (whole P X)
  have h : ∀ p ∈ S, ∃ l : ℕ, l.Prime ∧ cutoff X < l ∧ fails P p l :=
    fun _ hp => (mem_filter.mp hp).2
  choose! f hf using h
  have hw (p) (hp : p ∈ S) := window_logs (mem_filter.mp hp).1
  let B := S.filter fun p => exp (-A) ≤ SixEnergy.scale f p
  have hb : B ⊆ S := filter_subset _ _
  let s (p : ℕ) := min (SixEnergy.scale f p) (exp A)
  have hB (p) (hp : p ∈ B) : exp (-A) ≤ s p :=
    le_min (mem_filter.mp hp).2 (exp_le_exp.mpr (by linarith))
  have hrest : (∑ p ∈ S \ B, w p) ≤ 0.01 * H := by
    apply hsX _ f
    intro p hp
    obtain ⟨hs',hnb⟩ := mem_sdiff.mp hp
    obtain ⟨hpr,h1,h2⟩ := hw p hs'
    obtain ⟨hl,hm,hf'⟩ := hf p hs'
    exact ⟨hpr,h1,h2,hl,hX.trans_lt hm,not_ok hf',
      lt_of_not_ge (fun he => hnb (mem_filter.mpr ⟨hs',he⟩))⟩
  have hmain : (∑ p ∈ B, w p) ≤ 0.25 * H := by
    apply combine H hH B s (fun p hp => (hw p (hb hp)).1)
      (fun p hp => (exp_pos _).trans_le (hB p hp))
    · refine le_trans (hnX B f ?_) (mul_le_mul_of_nonneg_right negative_constant hH.le)
      intro p hp
      obtain ⟨hpr,h1,h2⟩ := hw p (hb hp)
      obtain ⟨hl,_,hf'⟩ := hf p (hb hp)
      exact ⟨hpr,h1,h2,hl,not_ok hf',(mem_filter.mp hp).2⟩
    · refine le_trans (huX B f s ?_)
        (mul_le_mul_of_nonneg_right (positive_constant P hP hi) hH.le)
      intro p hp
      obtain ⟨hpr,h1,h2⟩ := hw p (hb hp)
      obtain ⟨hl,_,hf'⟩ := hf p (hb hp)
      exact ⟨hpr,h1,h2,hl,not_ok hf',hB p hp,min_le_right _ _,min_le_left _ _⟩
  change (∑ p ∈ S, w p) ≤ _
  rw [← sum_sdiff hb]
  linarith only [hrest,hmain]

end FirstUnion

open FirstUnion

-- Window transfer adapted from the local first-union13 calculation 2486.
set_option maxHeartbeats 1000000 in
theorem Conjectures.Goldbach.Ogp14FirstUnion13 : (by
  classical
  exact
    let W : WeierstrassCurve ℤ := ⟨0,0,1,-277,4566⟩
    let E := W.map (Int.castRingHom ℚ)
    let generates := fun {k : ℕ} (P : Fin k → E.toAffine.Point) (p : ℕ) =>
      ∃ hp : Nat.Prime p,
        letI : Fact (Nat.Prime p) := ⟨hp⟩
        let R := W.map (Int.castRingHom (ZMod p))
        R.Δ ≠ 0 ∧ ∃ Q : Fin k → R.toAffine.Point,
        (∀ i, (P i = 0 ∧ Q i = 0) ∨ ∃ (x y : ℚ) (h : E.toAffine.Nonsingular x y),
          P i = WeierstrassCurve.Affine.Point.some x y h ∧
          ((p ∣ x.den ∧ Q i = 0) ∨ (¬ p ∣ x.den ∧ ¬ p ∣ y.den ∧
            ∃ h' : R.toAffine.Nonsingular (x : ZMod p) (y : ZMod p), Q i = WeierstrassCurve.Affine.Point.some _ _ h'))) ∧
        ∀ z : R.toAffine.Point, ∃ a : Fin k → ℤ, ∑ i, a i • Q i = z
    let xy : Fin 6 → ℚ × ℚ := ![(-21, 33),(1, 65),(5, 57),(19, 78),(21, 89),(22, 95)]
    ∀ P : Fin 6 → E.toAffine.Point, (∀ i, ∃ h : E.toAffine.Nonsingular (xy i).1 (xy i).2,
     P i = WeierstrassCurve.Affine.Point.some _ _ h) →
    ∀ T : Finset ℤ, T.card = 13 → (∀ a ∈ T, ∀ b ∈ T, a ≡ b [ZMOD 6]) → 
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    let S := (Finset.Icc 2 X).filter Nat.Prime
    c * S.card ≤ ((S.filter (fun p => ∃ t ∈ T, generates (fun _ : Fin 1 => ∑ i : Fin 6, t^i.val • P i) p)).card : ℝ)) := by
  classical
  intro W₁ E₁ generates xy₁ P hP T hT h6
  have hind : Independent P := independent P hP
  have hsat := saturated P hP hind
  obtain ⟨H,hH,hw₀⟩ := ((eventually_gt_atTop 0).and (whole_bound P hP hind)).exists
  have hb := (sieve_bound P hP hind hsat T hT H hH).and
    ((geometric_bound P hP hind T hT H hH).and hw₀)
  have hmodel : (2661848 : ℝ) / 10^7 < (model T : ℝ) := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr (model_gt T hT h6)
  let g := fun p => ∃ t ∈ T, generates (fun _ : Fin 1 => ∑ i : Fin 6, t^i.val • P i) p
  suffices hw : ∀ᶠ X : ℕ in atTop, H / 1000 ≤ mass H X g by
    obtain ⟨c,hc,N,hN⟩ := positive_density g H hH hw
    refine ⟨c,hc,N,fun X hX => ?_⟩
    simpa [primes,g] using hN X hX
  filter_upwards [hb] with X hx
  have hi (p : ℕ) (hs : sift P T X p) (he : ¬ exceptional P T X p) : g p := by
    obtain ⟨hp,Q,hv,hs⟩ := hs
    have : Fact p.Prime := ⟨hp⟩
    have hf : Finite (Pt p) := ptFinite p
    have ha : safe T Q (cutoff X) := Classical.byContradiction fun h => he ⟨hp,Q,hv,h⟩
    obtain ⟨t,ht,hgen⟩ := survivor T hT Q (cutoff X) hs ha
    refine ⟨t, ht, hp, hv.1, fun _ => Q t, fun _ => hv.2 t ht, ?_⟩
    intro x
    obtain ⟨a,ha⟩ := hgen x
    exact ⟨fun _ => a, by rw [Fin.sum_univ_one]; exact ha⟩
  have hs := subtract_mass H X _ _ _ hi
  linarith only [hx.1, hx.2.1, hx.2.2, hs, mul_lt_mul_of_pos_right hmodel hH, hH]
