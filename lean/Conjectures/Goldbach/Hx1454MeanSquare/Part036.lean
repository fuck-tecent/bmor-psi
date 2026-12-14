import Conjectures.Goldbach.Hx1454MeanSquare.Part032
import Conjectures.Goldbach.Hx1454MeanSquare.Part033
import Conjectures.Goldbach.Hx1454MeanSquare.Part034
import Conjectures.Goldbach.Hx1454MeanSquare.Part035

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.RichLiftHeight -/
section
namespace HXMS19.RichLift

open AddCircle ArcChoice ExtendedModel Finset GoldbachDensityCircle

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem rational_height {θ Q Y : ℝ} {a d : ℕ}
    (hQ : 0 < Q) (hY : Q ^ 2 = Y) (hd : (d : ℝ) ≤ Q) (ha : a.Coprime d)
    (hθ : d * err (θ - (a : ℝ) / d) ≤ 1 / Q) (k : ℤ) (hk : 0 < k) :
    (d : ℝ) ≤ k + Y * err (k * θ) := by
  rcases le_or_gt (d : ℤ) k with h | h
  · have hd' : (d : ℝ) ≤ k := by exact_mod_cast h
    exact hd'.trans (le_add_of_nonneg_right (mul_nonneg (hY ▸ sq_nonneg Q) (err_nonneg _)))
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hk.trans h
  let n := round (θ - (a : ℝ) / d)
  let m := round (k * θ)
  let D := (d : ℤ) * (m - k * n) - k * a
  have hD : D ≠ 0 := by
    intro he
    have hdv : (d : ℤ) ∣ k * a := ⟨m - k * n, (sub_eq_zero.mp he).symm⟩
    have hk0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (ha.symm.isCoprime.dvd_of_dvd_mul_right hdv) (by omega)
    exact hk.ne' hk0
  have hlo : 1 ≤ |(D : ℝ)| := by exact_mod_cast (show (1 : ℤ) ≤ |D| from abs_pos.mpr hD)
  have hu : 1 ≤ (k : ℝ) * (1 / Q) + (d : ℝ) * err (k * θ) := by
    apply hlo.trans
    have he : (D : ℝ) = (k : ℝ) * (d * (θ - (a : ℝ) / d - n)) - d * (k * θ - m) := by
      unfold D
      push_cast
      field_simp
      ring
    rw [he]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul (d : ℝ), abs_mul (d : ℝ), abs_of_pos hk', abs_of_pos hd']
    exact add_le_add (mul_le_mul_of_nonneg_left hθ hk'.le) le_rfl
  refine hd.trans ?_
  calc
    Q = 1 * Q := by ring
    _ ≤ ((k : ℝ) * (1 / Q) + d * err (k * θ)) * Q := mul_le_mul_of_nonneg_right hu hQ.le
    _ = k + ((d : ℝ) * Q) * err (k * θ) := by field_simp
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hd hQ.le).trans_eq (by rw [← sq, hY])) (err_nonneg _))

variable {X K N i : ℕ} {B δ V P G : ℝ} {ψ : ℝ → ℝ} {t : AddCircle (1 : ℝ)}
  {T : Finset ℕ} {I : Finset (ℕ × ℕ)}

theorem sample_height (hx : 0 < X) (hb : Block ψ X δ t T V P) (hi : i ∈ T)
    (k : ℤ) (hk : 0 < k) : P ≤ k + 4 * (X : ℝ) * err (k * point X t i) := by
  let x := t + sample X i
  let a := pick (order X) x
  have hQ := order_ge_two hx
  obtain ⟨_, hd, _, ha⟩ := mem_majorArcIndices.mp ((pick_spec (show 0 < order X by omega)).2 x).1
  have hd' : (a.1 : ℝ) ≤ Real.sqrt (4 * (X : ℝ)) :=
    (Nat.cast_le.mpr hd).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have he : x - (arcCenter a : AddCircle (1 : ℝ)) = (arcCoordinate a x : AddCircle (1 : ℝ)) := by
    have h := lift_arcCoordinate a x
    rw [AddCircle.coe_add] at h
    exact sub_eq_of_eq_add h.symm
  refine ((hb.2.2.2 i hi).2.2.2.1).trans (rational_height (by positivity)
    (Real.sq_sqrt (by positivity)) hd' ha ?_ k hk)
  rw [err_eq_norm, AddCircle.coe_sub, point_coe]
  change (a.1 : ℝ) * ‖x - (arcCenter a : AddCircle (1 : ℝ))‖ ≤ _
  rw [he, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
    (by rw [abs_one]; exact coordinate_half _ _)]
  exact (widths hx x).1

theorem sample_lifted_height {p q : ℕ} {z : ℕ × ℕ} {A : ℝ}
    (hb : Block ψ X δ t T V P) (hI : I ⊆ Sample.table T N)
    (H : Scales (N : ℝ) B (4 * (X : ℝ))) (hK : 1024 * B ≤ K)
    (hA : A = B * p * q) (h : p.Coprime q)
    (hz : z ∈ LiftGraph.vertices T I (Sample.bin X K t) (p, q)) :
    ∀ k u : ℤ, 0 < k → P / 3 ≤ RichDen.W A ((sampleGrid hb hI H hK).angle h z) k u := by
  obtain ⟨⟨hi, _⟩, _, h₁, _, _⟩ := LiftGraph.mem_vertices.mp hz
  have hp := (band_label (mem_product.mp (hI h₁)).2).lower
  have hY : 4 * (X : ℝ) * q ≤ A := by
    rw [hA, H.grid, mul_comm (N : ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp H.bpos.le) (Nat.cast_nonneg _)
  have hx : 0 < X := Nat.cast_pos.mp (pos_of_mul_pos_right H.ypos (by norm_num))
  refine RichDen.lifted_height H.ypos hY ((sampleGrid hb hI H hK).projects h hz).left ?_
  intro k hk
  exact (half_le_self (zero_le_one.trans hb.2.2.1)).trans (sample_height hx hb hi k hk)

theorem sample_folded (hV : 0 < V) (hc : Critical X δ t T V P)
    (hG : 4 * (X : ℝ) ^ (δ / 4) * (4 * X) ≤ G * V ^ 2) :
    RichDen.Folded T (point X t) (4 * (X : ℝ)) G := by
  classical
  intro k hk hk' b hb
  lift k to ℕ using hk.le
  have hn : 0 < k := by exact_mod_cast hk
  have hu : k ≤ 4 * X := by exact_mod_cast hk'
  have h := hc.2.2.2.2 k b hn hu hb
  have he (i : ℕ) : |((k : ℤ) : ℝ) * point X t i - round (((k : ℤ) : ℝ) * point X t i)| =
      ‖k • (t + sample X i)‖ := by
    rw [Int.cast_natCast, ← point_coe X t i, ← AddCircle.coe_nsmul, nsmul_eq_mul, UnitAddCircle.norm_eq]
  simp_rw [he, Int.cast_natCast]
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hV)).mp
  apply h.trans
  have hmul := mul_le_mul_of_nonneg_right hG (show 0 ≤ (k : ℝ) + 4 * X * b by positivity)
  linarith only [hmul]

end HXMS19.RichLift
end

/- Goldbach19.RichPlane -/
section
namespace HXMS19.RichPlane

open Finset

variable {ι : Type*} {P : Finset ι} {U V J : ι → ℤ} {S B A α β : ℝ}

def Primitive (q x y : ℤ) : Prop := ∃ a b c : ℤ, a * q + b * x + c * y = 1

private lemma reduce_pos {Q X Y : ℤ} (hQ : 0 < Q) :
    ∃ q x y d : ℤ, 0 < q ∧ d ≠ 0 ∧ Primitive q x y ∧
      Q = d * q ∧ X = d * x ∧ Y = d * y := by
  let g : ℤ := Int.gcd Q X
  let d : ℤ := Int.gcd g Y
  have hg : 0 < g := by unfold g; exact_mod_cast Int.gcd_pos_of_ne_zero_left X hQ.ne'
  have hd : 0 < d := by unfold d; exact_mod_cast Int.gcd_pos_of_ne_zero_left Y hg.ne'
  have hdg : d ∣ g := Int.gcd_dvd_left g Y
  obtain ⟨q, hq⟩ := hdg.trans (Int.gcd_dvd_left Q X)
  obtain ⟨x, hx⟩ := hdg.trans (Int.gcd_dvd_right Q X)
  obtain ⟨y, hy⟩ := Int.gcd_dvd_right g Y
  have hy' : Y = d * y := hy
  refine ⟨q, x, y, d, pos_of_mul_pos_right (hq ▸ hQ : 0 < d * q) hd.le,
    hd.ne', ?_, hq, hx, hy'⟩
  have h₁ : g = Q * Int.gcdA Q X + X * Int.gcdB Q X := Int.gcd_eq_gcd_ab Q X
  have h₂ : d = g * Int.gcdA g Y + Y * Int.gcdB g Y := Int.gcd_eq_gcd_ab g Y
  refine ⟨Int.gcdA Q X * Int.gcdA g Y, Int.gcdB Q X * Int.gcdA g Y, Int.gcdB g Y, ?_⟩
  apply mul_left_cancel₀ hd.ne'
  linear_combination -h₂ - Int.gcdA g Y * h₁ - Int.gcdA Q X * Int.gcdA g Y * hq -
    Int.gcdB Q X * Int.gcdA g Y * hx - Int.gcdB g Y * hy'

lemma primitive_plane_of_eq {Q X Y : ℤ} (hQ : Q ≠ 0)
    (he : ∀ i ∈ P, U i * X - V i * Y = Q * J i) :
    ∃ q x y : ℤ, 0 < q ∧ Primitive q x y ∧ ∀ i ∈ P, U i * x - V i * y = q * J i := by
  have aux : ∀ D H K : ℤ, 0 < D → (∀ i ∈ P, U i * H - V i * K = D * J i) →
      ∃ q x y : ℤ, 0 < q ∧ Primitive q x y ∧ ∀ i ∈ P, U i * x - V i * y = q * J i := by
    intro D H K hD h
    obtain ⟨q, x, y, d, hq, hd, hp, rfl, rfl, rfl⟩ := reduce_pos (X := H) (Y := K) hD
    refine ⟨q, x, y, hq, hp, fun i hi => ?_⟩
    apply mul_left_cancel₀ hd
    linear_combination h i hi
  rcases lt_or_gt_of_ne hQ with h | h
  · refine aux (-Q) (-X) (-Y) (neg_pos.mpr h) (fun i hi => ?_)
    linear_combination -(he i hi)
  · exact aux Q X Y h he

lemma Primitive.dvd_det {q x y u v j u' v' j' : ℤ} (hp : Primitive q x y)
    (h : u * x - v * y = q * j) (h' : u' * x - v' * y = q * j') :
    q ∣ u * v' - v * u' := by
  obtain ⟨a, b, c, hc⟩ := hp
  refine ⟨a * (u * v' - v * u') + b * (v' * j - v * j') + c * (u' * j - u * j'), ?_⟩
  linear_combination (b * v' + c * u') * h - (b * v + c * u) * h' - (u * v' - v * u') * hc

structure Box (S : ℝ) (u v : ℤ) : Prop where
  upos : 0 < u
  vpos : 0 < v
  ule : (u : ℝ) ≤ 4 * S ^ 2
  vle : (v : ℝ) ≤ 4 * S ^ 2

lemma Box.det_le {u v u' v' : ℤ} (h : Box S u v) (h' : Box S u' v') :
    |(u : ℝ) * v' - v * u'| ≤ 16 * S ^ 4 := by
  have hu : (0 : ℝ) < u := by exact_mod_cast h.upos
  have hv : (0 : ℝ) < v := by exact_mod_cast h.vpos
  have hu' : (0 : ℝ) < u' := by exact_mod_cast h'.upos
  have hv' : (0 : ℝ) < v' := by exact_mod_cast h'.vpos
  have hm : 4 * S ^ 2 * (4 * S ^ 2) = 16 * S ^ 4 := by ring
  have l := (mul_le_mul h.vle h'.ule hu'.le (by positivity)).trans_eq hm
  have r := (mul_le_mul h.ule h'.vle hv'.le (by positivity)).trans_eq hm
  exact abs_le.mpr ⟨by linarith [mul_pos hu hv'], by linarith [mul_pos hv hu']⟩

lemma fine_plane_eq (hB : 0 < B) (hS : S ^ 4 ≤ B)
    (hb : ∀ i ∈ P, Box S (U i) (V i))
    (he : ∀ i ∈ P, |(U i : ℝ) * α - V i * β - J i| ≤ 12 / (1024 * B))
    {a b c : ι} (ha : a ∈ P) (hb' : b ∈ P) (hc : c ∈ P) :
    U c * (J a * V b - V a * J b) - V c * (J a * U b - U a * J b) =
      (U a * V b - V a * U b) * J c := by
  let d := fun i k => (U i : ℝ) * V k - V i * U k
  let e := fun i => (U i : ℝ) * α - V i * β - J i
  have term : ∀ i ∈ P, ∀ j ∈ P, ∀ k ∈ P, |d i j * e k| ≤ 3 / 16 := by
    intro i hi j hj k hk
    have hd : |d i j| ≤ 16 * B := ((hb i hi).det_le (hb j hj)).trans
      (mul_le_mul_of_nonneg_left hS (by norm_num))
    rw [abs_mul]
    refine (mul_le_mul hd (he k hk) (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
    ring
  let D := U c * (J a * V b - V a * J b) - V c * (J a * U b - U a * J b) -
    (U a * V b - V a * U b) * J c
  have expand : (D : ℝ) = d b c * e a + d c a * e b + d a b * e c := by
    dsimp [D, d, e]
    push_cast
    ring
  have hD : |(D : ℝ)| < 1 := by
    rw [expand]
    refine (abs_add_le _ _).trans_lt ?_
    linarith [abs_add_le (d b c * e a) (d c a * e b), term b hb' c hc a ha,
      term c hc a ha b hb', term a ha b hb' c hc]
  have hZ : |D| < 1 := by exact_mod_cast hD
  have : D = 0 := by have := abs_lt.mp hZ; omega
  exact sub_eq_zero.mp this

theorem fine_plane (hB : 0 < B) (hS : S ^ 4 ≤ B)
    (hb : ∀ i ∈ P, Box S (U i) (V i)) (hp : ∀ i ∈ P, IsCoprime (U i) (V i))
    (he : ∀ i ∈ P, |(U i : ℝ) * α - V i * β - J i| ≤ 12 / (1024 * B))
    (hk : 1 < (P.image fun i => (U i, V i)).card) :
    ∃ q x y : ℤ, 0 < q ∧ Primitive q x y ∧ ∀ i ∈ P, U i * x - V i * y = q * J i := by
  obtain ⟨w, hw, w', hw', hne⟩ := Finset.one_lt_card.mp hk
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
  obtain ⟨b, hc, rfl⟩ := mem_image.mp hw'
  have hd : U a * V b - V a * U b ≠ 0 := by
    intro h
    obtain ⟨h₁, h₂⟩ := PathArithmetic.positive_primitive_unique (hp a ha) (hp b hc)
      (hb a ha).upos (hb b hc).upos (by linear_combination h)
    exact hne (Prod.ext h₁ h₂)
  exact primitive_plane_of_eq hd (fun _ hi => fine_plane_eq hB hS hb he ha hc hi)

theorem card_products {q x y : ℤ} {R : ℝ} (hq : 0 < q) (hp : Primitive q x y)
    (hR : 0 ≤ R) (T : Finset (ℤ × ℤ))
    (ht : ∀ w ∈ T, 0 < w.1 ∧ IsCoprime w.1 w.2 ∧ ∃ j : ℤ, w.1 * x - w.2 * y = q * j)
    (hs : ∀ a ∈ T, ∀ w ∈ T, ((|a.1 * w.2 - a.2 * w.1| : ℤ) : ℝ) ≤ R * q) :
    (T.card : ℝ) ≤ 1 + 2 * R := by
  rcases T.eq_empty_or_nonempty with rfl | hn
  · rw [card_empty, Nat.cast_zero]; positivity
  obtain ⟨a, ha, hmax⟩ := T.exists_max_image Prod.fst hn
  obtain ⟨ha₀, hpa, j, hj⟩ := ht a ha
  let f (w : ℤ × ℤ) := (a.1 * w.2 - a.2 * w.1) / q
  have hf : ∀ w ∈ T, f w * q = a.1 * w.2 - a.2 * w.1 := by
    intro w hw
    obtain ⟨k, hk⟩ := (ht w hw).2.2
    exact Int.ediv_mul_cancel (hp.dvd_det hj hk)
  have hm : Set.MapsTo f (T : Set (ℤ × ℤ)) (Icc (-⌊R⌋) ⌊R⌋ : Finset ℤ) := by
    intro w hw
    apply mem_Icc.mpr
    apply abs_le.mp
    apply Int.le_floor.mpr
    have h := hs a ha w hw
    rw [← hf w hw, abs_mul, abs_of_pos hq, Int.cast_mul] at h
    exact le_of_mul_le_mul_right h (by exact_mod_cast hq)
  have hi : Set.InjOn f (T : Set (ℤ × ℤ)) := by
    intro u hu v hv he
    have hdet := (hf u hu).symm.trans ((congrArg (· * q) he).trans (hf v hv))
    obtain ⟨m, ⟨hm, _⟩, _⟩ := PathArithmetic.determinant_fiber hpa hdet
    have h₁ := (ht u hu).1
    have h₂ := (ht v hv).1
    have h₃ := hmax u hu
    have h₄ := hmax v hv
    have hu' : u.1 - v.1 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (show a.1 ∣ u.1 - v.1 from ⟨m, hm⟩) (by omega)
    have hv' := sub_eq_zero.mp hu'
    rw [hv'] at hdet
    exact Prod.ext hv' (mul_left_cancel₀ ha₀.ne' (sub_left_inj.mp hdet))
  have hfloor := Int.floor_nonneg.mpr hR
  have hcard : (T.card : ℤ) ≤ 1 + 2 * ⌊R⌋ := by
    calc
      _ ≤ ((Icc (-⌊R⌋) ⌊R⌋).card : ℤ) := Nat.cast_le.mpr (card_le_card_of_injOn f hm hi)
      _ = _ := by rw [Int.card_Icc_of_le _ _ (by omega)]; ring
  calc
    (T.card : ℝ) ≤ 1 + 2 * (⌊R⌋ : ℝ) := by exact_mod_cast hcard
    _ ≤ _ := by gcongr; exact Int.floor_le R

open RichPair

variable {q x y : ℤ}

lemma fine_error {e : ℝ} (hA : 0 ≤ A) (hA' : A ≤ 4 * B * S ^ 2)
    (hB : 0 < B) (he : |e| ≤ 12 / (1024 * B)) :
    |A * e| ≤ 48 / 1024 * S ^ 2 := by
  rw [abs_mul, abs_of_nonneg hA]
  refine (mul_le_mul hA' he (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  ring

theorem compare {u v : ℤ} (hS : 0 < S) (hq : 0 < q)
    (h : Datum S A α β (48 / 1024) q x y u v) : W A α q x ≤ 4 * W A β q y := by
  have hu := (sq_nonneg S).trans h.loU
  have hv := (sq_nonneg S).trans h.loV
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  let X := offset A α q x
  let Y := offset A β q y
  have hX : S ^ 2 * |X| ≤ 48 / 1024 * S ^ 2 * q + 4 * S ^ 2 * |Y| := by
    calc
      _ ≤ (u : ℝ) * |X| := mul_le_mul_of_nonneg_right h.loU (abs_nonneg _)
      _ = |(u : ℝ) * X - v * Y + v * Y| := by rw [sub_add_cancel, abs_mul, abs_of_nonneg hu]
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul (v : ℝ), abs_of_nonneg hv]
        exact add_le_add (h.residual hq) (mul_le_mul_of_nonneg_right h.hiV.le (abs_nonneg _))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hS)
  change S ^ 2 * (q + |X|) ≤ S ^ 2 * (4 * (q + |Y|))
  linarith only [hX, mul_pos (sq_pos_of_pos hS) hq']

private lemma of_det_bound {w : ℝ} {T : Finset (ℤ × ℤ)}
    (hq : 0 < q) (hp : Primitive q x y) (hw : 0 < w)
    (ht : ∀ a ∈ T, 0 < a.1 ∧ IsCoprime a.1 a.2 ∧ ∃ j : ℤ, a.1 * x - a.2 * y = q * j)
    (hs : ∀ a ∈ T, ∀ b ∈ T, ((|a.1 * b.2 - a.2 * b.1| : ℤ) : ℝ) * w ≤
      (16 + 8 * (48 / 1024)) * S ^ 4 * q)
    (hm : 8 ≤ P.card) (hmul : P.card ≤ 4 * T.card) : (P.card : ℝ) * w ≤ 512 * S ^ 4 := by
  have hb : (T.card : ℝ) ≤ 1 + 2 * ((16 + 8 * (48 / 1024)) * S ^ 4 / w) := by
    refine card_products hq hp (by positivity) T ht ?_
    intro a ha b hb
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hw).mpr (hs a ha b hb)
  have h₁ : (8 : ℝ) ≤ P.card := by exact_mod_cast hm
  have h₂ : (P.card : ℝ) ≤ 4 * T.card := by exact_mod_cast hmul
  have h₃ := mul_le_mul_of_nonneg_right hb hw.le
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ hw.ne'] at h₃
  linarith only [h₃, mul_le_mul_of_nonneg_right h₁ hw.le,
    mul_le_mul_of_nonneg_right h₂ hw.le, show 0 ≤ S ^ 4 by positivity]

theorem rich_plane (hS : 0 < S) (hB : 0 < B) (hSB : S ^ 4 ≤ B)
    (hA : 0 ≤ A) (hA' : A ≤ 4 * B * S ^ 2)
    (hu : ∀ i ∈ P, S ^ 2 ≤ (U i : ℝ) ∧ (U i : ℝ) < 4 * S ^ 2)
    (hv : ∀ i ∈ P, S ^ 2 ≤ (V i : ℝ) ∧ (V i : ℝ) < 4 * S ^ 2)
    (hp : ∀ i ∈ P, IsCoprime (U i) (V i))
    (he : ∀ i ∈ P, |(U i : ℝ) * α - V i * β - J i| ≤ 12 / (1024 * B))
    (hm : 8 ≤ P.card) (hmul : P.card ≤ 4 * (P.image fun i => (U i, V i)).card) :
    ∃ q x y : ℤ, 0 < q ∧ Primitive q x y ∧ (∀ i ∈ P, U i * x - V i * y = q * J i) ∧
      (P.card : ℝ) * W A α q x ≤ 512 * S ^ 4 ∧ (P.card : ℝ) * W A β q y ≤ 512 * S ^ 4 ∧
      W A α q x ≤ 4 * W A β q y ∧ W A β q y ≤ 4 * W A α q x := by
  let T := P.image fun i => (U i, V i)
  have hbox : ∀ i ∈ P, Box S (U i) (V i) := by
    intro i hi
    refine ⟨?_, ?_, (hu i hi).2.le, (hv i hi).2.le⟩
    · exact_mod_cast (sq_pos_of_pos hS).trans_le (hu i hi).1
    · exact_mod_cast (sq_pos_of_pos hS).trans_le (hv i hi).1
  obtain ⟨q, x, y, hq, hprim, hplane⟩ := fine_plane hB hSB hbox hp he (by omega)
  have ht : ∀ w ∈ T, Datum S A α β (48 / 1024) q x y w.1 w.2 := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    exact ⟨(hu i hi).1, (hu i hi).2, (hv i hi).1, (hv i hi).2, hp i hi,
      J i, hplane i hi, fine_error hA hA' hB (he i hi)⟩
  have ht' : ∀ w ∈ T, 0 < w.1 ∧ IsCoprime w.1 w.2 ∧ ∃ j : ℤ, w.1 * x - w.2 * y = q * j := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    exact ⟨(hbox i hi).upos, hp i hi, J i, hplane i hi⟩
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < T.card by unfold T; omega)
  refine ⟨q, x, y, hq, hprim, hplane, ?_, ?_, compare hS hq (ht a ha),
    compare hS hq (ht a ha).symm⟩
  · exact of_det_bound hq hprim (W_pos hq) ht' (fun a ha b hb =>
      determinant_height (ht a ha) (ht b hb) hq) hm hmul
  · refine of_det_bound hq hprim (W_pos hq) ht' ?_ hm hmul
    intro a ha b hb
    rw [← abs_sub_comm]
    exact determinant_height (ht a ha).symm (ht b hb).symm hq

end HXMS19.RichPlane
end

/- Goldbach19.RichModel -/
section
namespace HXMS19.Rich

open Finset GraphBounds
open scoped Classical

noncomputable section

abbrev Route (V : Type*) := GraphBounds.Path V ℕ

structure RichGraph (V : Type*) where
  X : Finset V
  out : Row V ℕ
  α : V → ℝ
  j : V → V → ℕ → ℕ → ℤ
  S : ℝ
  B : ℝ
  Y : ℝ
  A : ℝ
  G : ℝ
  F : ℝ
  K : ℝ
  H : ℝ
  scales : RichLift.Scales S B Y
  fine : S ^ 5 ≤ Y
  shift : Y * S < A
  upper : A ≤ 4 * B * S ^ 2
  gpos : 0 ≤ G
  hpos : 0 < H
  rich : 76896 ≤ K
  budget : F = 2 ^ 22 * (S ^ 4 / K)
  small : 256 * F < S ^ 4
  narrow : 256 * F < B
  four : RichPair.Four out
  edge : ∀ ⦃u v s t⦄, (v, s, t) ∈ out u →
    RichLift.Label S s ∧ RichLift.Label S t ∧ s ≠ t ∧ j v u t s = -j u v s t ∧
    |(s : ℝ) * α u - t * α v - j u v s t| ≤ 3 / (1024 * Y)
  height : ∀ x ∈ X, ∀ q h : ℤ, 0 < q → H / 3 ≤ RichDen.W A (α x) q h
  count : ∀ q : ℤ, 0 < q → ∀ L : ℝ, 0 < L → L ≤ 49 * F →
    ((X.filter fun x => ∃ h : ℤ, RichDen.W A (α x) q h ≤ L).card : ℝ) ≤ G * L

variable {V : Type*}

def ends (p : Route V) := (p.x, p.y)
def pairs (P : Finset (Route V)) := P.image ends
def fiber (P : Finset (Route V)) (e : V × V) := P.filter fun p => ends p = e
def mass (P : Finset (Route V)) (e : V × V) : ℝ := (fiber P e).card

structure Plane where
  q : ℤ
  x : ℤ
  y : ℤ
  deriving Inhabited

namespace RichGraph

variable (g : RichGraph V)

def E := ∑ z ∈ g.X, ((g.out z).card : ℝ)
def D := g.E / g.X.card
def Z := g.S ^ 4 / g.K
def charge := 3 * g.F / g.H + 2 * g.F ^ 2 / g.A
def w (z : V) (q h : ℤ) := RichDen.W g.A (g.α z) q h
def wx (n : V × V → Plane) (e : V × V) := g.w e.1 (n e).q (n e).x
def wy (n : V × V → Plane) (e : V × V) := g.w e.2 (n e).q (n e).y
def J (p : Route V) := (p.l : ℤ) * g.j p.x p.z p.s p.t + (p.t : ℤ) * g.j p.z p.y p.l p.f

lemma spos : 0 < g.S := g.scales.spos
lemma apos : 0 < g.A := (mul_pos g.scales.ypos g.spos).trans g.shift
lemma kpos : 0 < g.K := lt_of_lt_of_le (by norm_num) g.rich
lemma fpos : 0 < g.F := by
  rw [g.budget]
  have := g.spos
  have := g.kpos
  positivity
lemma width : 2 * (49 * g.F) < g.A := by
  have hBY := le_mul_of_one_le_left g.scales.bpos.le g.scales.one_le
  rw [← g.scales.grid] at hBY
  have h := hBY.trans (le_mul_of_one_le_right g.scales.ypos.le g.scales.one_le)
  linarith only [g.fpos, g.narrow, h, g.shift]

structure Selected (P : Finset (Route V)) : Prop where
  mem : ∀ p ∈ P, p.x ∈ g.X ∧ p.z ∈ g.X ∧ p.y ∈ g.X
  row : ∀ p ∈ P, InRow g.out p
  sep : ∀ p ∈ P, Separated p
  many : ∀ p ∈ P, g.K ≤ ((sameEnds P p).card : ℝ)
  total : g.E * g.D / 4 ≤ (P.card : ℝ)

def badPrime (q h : ℤ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ g.S ≤ (p : ℝ) ∧ (p : ℤ) ∣ q ∧ (p : ℤ) ∣ h

structure Ledger (R : Finset (V × V)) (m : V × V → ℝ) (n : V × V → Plane) : Prop where
  mem : ∀ e ∈ R, e.1 ∈ g.X ∧ e.2 ∈ g.X
  qpos : ∀ e ∈ R, 0 < (n e).q
  mpos : ∀ e ∈ R, 0 ≤ m e
  xbudget : ∀ e ∈ R, g.wx n e ≤ g.F ∧ m e * g.wx n e ≤ 2 ^ 22 * g.S ^ 4
  ybudget : ∀ e ∈ R, g.wy n e ≤ g.F ∧ m e * g.wy n e ≤ 2 ^ 22 * g.S ^ 4
  compare : ∀ e ∈ R, g.wx n e ≤ 49 * g.wy n e ∧ g.wy n e ≤ 49 * g.wx n e
  xbad : ∀ e ∈ R, ¬ IsCoprime (n e).x (n e).q → g.badPrime (n e).q (n e).x
  ybad : ∀ e ∈ R, ¬ IsCoprime (n e).y (n e).q → g.badPrime (n e).q (n e).y

def good (n : V × V → Plane) (e : V × V) : Prop :=
  IsCoprime (n e).x (n e).q ∧ IsCoprime (n e).y (n e).q ∧
    g.S ^ 3 < g.wx n e ∧ g.S ^ 3 < g.wy n e

def kept (P : Finset (Route V)) (n : V × V → Plane) := P.filter fun p => g.good n (ends p)
def part (P : Finset (Route V)) (n : V × V → Plane) (q : ℤ) :=
  (g.kept P n).filter fun p => (n (ends p)).q = q

def realizes (P : Finset (Route V)) (n : V × V → Plane) : Prop :=
  ∀ p ∈ P, (RichPair.products p).1 * (n (ends p)).x - (RichPair.products p).2 * (n (ends p)).y =
    (n (ends p)).q * g.J p

def num (q : ℤ) (z : V) : ℤ := round ((q : ℝ) * g.α z)
def W (q : ℤ) (z : V) := g.w z q (g.num q z)
def vertices (q : ℤ) := g.X.filter fun z => IsCoprime (g.num q z) q ∧ g.W q z ≤ 13 * g.F
def row (q : ℤ) : Row V ℕ := fun z => (g.out z).filter fun e =>
  z ∈ g.vertices q ∧ e.1 ∈ g.vertices q ∧
    (e.2.1 : ℤ) * g.num q z - (e.2.2 : ℤ) * g.num q e.1 = q * g.j z e.1 e.2.1 e.2.2

end RichGraph
end
end HXMS19.Rich
end

/- Goldbach19.ActualSystem -/
section
namespace HXMS19.Actual

open Finset RichLift LiftGraph
open scoped Classical

variable {X S M : ℕ} {ψ : ℝ → ℝ} {δ V P B K F G : ℝ} {t : AddCircle (1 : ℝ)}
  {J : Finset ℕ} {I : Finset (ℕ × ℕ)} {st : ℕ × ℕ} {R : Finset ContactPath}

theorem realize (hx : 0 < X) (hb : ArcChoice.Block ψ X δ t J V P)
    (hc : ArcChoice.Critical X δ t J V P) (hI : I ⊆ Sample.table J S)
    (hs : Scales (S : ℝ) B (4 * (X : ℝ))) (hf : (S : ℝ) ^ 5 ≤ 4 * (X : ℝ))
    (hm : 1024 * B ≤ (M : ℝ)) (hst : st ∈ Sample.band S ×ˢ Sample.band S)
    (hne : st.1 ≠ st.2)
    (hr : LiftGraph.Rich J (Sample.band S) (range M) I (Sample.bin X M t) st R)
    (hK : K = degree J (Sample.band S) (range M) I (Sample.bin X M t) st ^ 2 /
      (4 * order J I (Sample.bin X M t) st))
    (hF : F = 2 ^ 22 * ((S : ℝ) ^ 4 / K)) (hrich : 76896 ≤ K)
    (hsmall : 256 * F < min B ((S : ℝ) ^ 4))
    (hG : G = 4 * (X : ℝ) ^ (δ / 4) * (4 * X) / V ^ 2) :
    ∃ g : HXMS19.Rich.RichGraph (ℕ × ℕ), g.Selected R ∧
      g.X = vertices J I (Sample.bin X M t) st ∧
      g.out = fixedRow J (Sample.band S) (range M) I (Sample.bin X M t) st ∧
      g.S = S ∧ g.B = B ∧ g.Y = 4 * (X : ℝ) ∧ g.A = B * st.1 * st.2 ∧
      g.G = G ∧ g.F = F ∧ g.K = K ∧ g.H = P ∧
      g.D = degree J (Sample.band S) (range M) I (Sample.bin X M t) st := by
  obtain ⟨hp, hr'⟩ := mem_product.mp hst
  let D := sampleGrid hb hI hs hm
  have lp := D.labels _ hp
  have lr := D.labels _ hr'
  have h := (Nat.coprime_primes lp.prime lr.prime).mpr hne
  obtain ⟨hshift, hupper⟩ := scale_bounds hs lp lr hne rfl
  obtain ⟨hnarrow, h₄⟩ := lt_min_iff.mp hsmall
  have hG₀ : 0 ≤ G := by rw [hG]; positivity
  have hfold : RichDen.Folded J D.θ (4 * (X : ℝ)) G :=
    sample_folded hb.2.1 hc ((div_le_iff₀ (sq_pos_of_pos hb.2.1)).mp hG.symm.le)
  let g : HXMS19.Rich.RichGraph (ℕ × ℕ) := {
    X := vertices J I (Sample.bin X M t) st
    out := fixedRow J (Sample.band S) (range M) I (Sample.bin X M t) st
    α := D.angle h
    j := fun x y s u => edgeJ s u (D.angle h x) (D.angle h y)
    S := S
    B := B
    Y := 4 * (X : ℝ)
    A := B * st.1 * st.2
    G := G
    F := F
    K := K
    H := P
    scales := hs
    fine := hf
    shift := hshift
    upper := hupper
    gpos := hG₀
    hpos := zero_lt_one.trans_le hb.2.2.1
    rich := hrich
    budget := hF
    small := h₄
    narrow := hnarrow
    four := four D (range M) st
    edge := edge D (range M) h
    height := by
      intro x hx' q b hq
      have hθ := original_height hx hb (mem_vertices.mp hx').1.1 hq
      have hw := project_weight hs lp lr (D.projects h hx').left hq zero_lt_one
        (mul_one q).symm (mul_one (st.2 : ℤ)).symm b
      rw [Int.cast_one, div_one] at hw
      change P / 2 ≤ (q : ℝ) + 4 * (X : ℝ) * err (q * D.θ x.1) at hθ
      linarith only [hw, hθ]
    count := by
      intro q hq L hL hLF
      have hl : 2 * L < B := by linarith only [hL, hLF, hnarrow]
      exact (Actual.count D hp hr' h hG₀ hfold hq hL.le hl).trans
        (by linarith only [mul_nonneg hG₀ hL.le]) }
  refine ⟨g, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, hr.count⟩
  · intro p hpath
    obtain ⟨hx', hz, hy, _⟩ := hr.family p hpath
    exact ⟨hx', hz, hy⟩
  · exact fun p hp => (hr.family p hp).2.2.2.1
  · exact fun p hp => (hr.family p hp).2.2.2.2.1
  · exact fun p hp => hK.le.trans (hr.family p hp).2.2.2.2.2.2.2

end HXMS19.Actual
end
