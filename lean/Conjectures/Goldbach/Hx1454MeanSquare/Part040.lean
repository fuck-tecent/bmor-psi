import Conjectures.Goldbach.Hx1454MeanSquare.Part003
import Conjectures.Goldbach.Hx1454MeanSquare.Part032
import Conjectures.Goldbach.Hx1454MeanSquare.Part036

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.RichRotate -/
section
namespace HXMS19.RichRotate

open GraphBounds
open scoped Classical

variable {V : Type*} {R : Finset V} {out : Row V ℕ}
  {P : Finset (GraphBounds.Path V ℕ)} {W : V → ℝ} {z : V}
  {S A F T K Z G : ℝ}

structure RowHyp (R : Finset V) (out : Row V ℕ) (P : Finset (GraphBounds.Path V ℕ))
    (W : V → ℝ) (S F T K G : ℝ) : Prop where
  middle : ∀ p ∈ P, p.z ∈ R
  row : ∀ p ∈ P, InRow out p
  sep : ∀ p ∈ P, Separated p
  start : ∀ p ∈ P, T < W p.x ∧ W p.x ≤ F
  compare : ∀ p ∈ P, W p.z ≤ 13 * W p.x ∧ W p.x ≤ 13 * W p.z
  partners : ∀ p ∈ P, K / 2 ≤ (((sameEnds P p).filter (Compatible p)).card : ℝ)
  capacity : ∀ x ∈ R, ∀ y ∈ R, ((between out x y).card : ℝ) ≤ 2 ^ 24 * S ^ 4 / W x
  vertices : ∀ L : ℝ, 0 < L → L ≤ 13 * F →
    ((R.filter fun x => W x ≤ L).card : ℝ) ≤ G * L

private lemma compare_one {s t x y r : ℝ} (hS : 0 < S)
    (hs : S ≤ s) (ht : 0 ≤ t) (ht' : t < 2 * S) (he : |s * x - t * y| ≤ 12 * S * r) :
    r + |x| ≤ 13 * (r + |y|) := by
  have h : S * |x| ≤ 12 * S * r + 2 * S * |y| := by
    calc
      _ ≤ s * |x| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      _ = |s * x - t * y + t * y| := by rw [sub_add_cancel, abs_mul, abs_of_nonneg (hS.le.trans hs)]
      _ ≤ |s * x - t * y| + |t * y| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul t, abs_of_nonneg ht]
        exact add_le_add he (mul_le_mul_of_nonneg_right ht'.le (abs_nonneg _))
  apply le_of_mul_le_mul_left _ hS
  linarith only [h, mul_nonneg hS.le (abs_nonneg y)]

theorem edge_compare {α β Y : ℝ} {q x u j : ℤ} {s t : ℕ}
    (hS : 0 < S) (hY : 0 < Y) (hA : 0 ≤ A) (hAY : A ≤ 4 * Y * S) (hq : 0 < q)
    (hs : S ≤ (s : ℝ)) (hs' : (s : ℝ) < 2 * S)
    (ht : S ≤ (t : ℝ)) (ht' : (t : ℝ) < 2 * S)
    (he : (s : ℤ) * x - (t : ℤ) * u = q * j)
    (herr : |(s : ℝ) * α - t * β - j| ≤ 3 / (1024 * Y)) :
    let X := (q : ℝ) + |A * ((q : ℝ) * α - x)|
    let U := (q : ℝ) + |A * ((q : ℝ) * β - u)|
    U ≤ 13 * X ∧ X ≤ 13 * U := by
  have he' : (s : ℝ) * x - (t : ℝ) * u = (q : ℝ) * j := by exact_mod_cast he
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hscaled : |A * ((s : ℝ) * α - t * β - j)| ≤ 12 * S := by
    rw [abs_mul, abs_of_nonneg hA]
    refine (mul_le_mul hAY herr (abs_nonneg _) (by positivity)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_pos hY hS]
  let a := A * ((q : ℝ) * α - x)
  let b := A * ((q : ℝ) * β - u)
  have hid : (s : ℝ) * a - t * b = A * ((s : ℝ) * α - t * β - j) * q := by
    unfold a b
    linear_combination -A * he'
  have hres : |(s : ℝ) * a - t * b| ≤ 12 * S * q := by
    rw [hid, abs_mul, abs_of_pos hq']
    exact mul_le_mul_of_nonneg_right hscaled hq'.le
  exact ⟨compare_one hS ht (Nat.cast_nonneg s) hs' (by rwa [abs_sub_comm]),
    compare_one hS hs (Nat.cast_nonneg t) ht' hres⟩

theorem through_rotation_real {D L : ℝ}
    (hm : ∀ p ∈ P, p.z ∈ R) (hr : ∀ p ∈ P, InRow out p)
    (hs : ∀ p ∈ P, Separated p)
    (hp : ∀ p ∈ P, D ≤ (((sameEnds P p).filter (Compatible p)).card : ℝ))
    (hc : ∀ x ∈ R, ∀ y ∈ R, ((between out x y).card : ℝ) ≤ L) (hz : z ∈ R) :
    D * (through P z).card ≤ (R.card : ℝ) * L ^ 2 := by
  have h := through_rotation (D := ⌈D⌉₊) (L := ⌊L⌋₊) hm hr hs
    (fun p h => Nat.ceil_le.mpr (hp p h)) (fun x hx y hy => Nat.le_floor (hc x hx y hy)) z hz
  have hL : 0 ≤ L := (Nat.cast_nonneg _).trans (hc z hz z hz)
  calc
    D * (through P z).card ≤ (⌈D⌉₊ : ℝ) * (through P z).card :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
    _ ≤ (R.card : ℝ) * (⌊L⌋₊ : ℝ) ^ 2 := by exact_mod_cast h
    _ ≤ (R.card : ℝ) * L ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hL) 2) (Nat.cast_nonneg _)

noncomputable def localPaths (P : Finset (GraphBounds.Path V ℕ)) (W : V → ℝ) (z : V) :=
  P.filter fun p => W z / 13 ≤ W p.x ∧ W p.x ≤ 13 * W z

lemma sameEnds_local {p : GraphBounds.Path V ℕ} (hp : p ∈ localPaths P W z) :
    sameEnds (localPaths P W z) p = sameEnds P p := by
  ext r
  constructor
  · intro hr
    obtain ⟨hr', he⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr').1, he⟩
  · intro hr
    obtain ⟨hr', hx, hy⟩ := Finset.mem_filter.mp hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hr', ?_⟩, hx, hy⟩
    rw [← hx]
    exact (Finset.mem_filter.mp hp).2

lemma through_local (h : RowHyp R out P W S F T K G) (z : V) :
    through (localPaths P W z) z = through P z := by
  ext p
  constructor
  · intro hp
    obtain ⟨hp', he⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp').1, he⟩
  · intro hp
    obtain ⟨hp', he⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp', ?_⟩, he⟩
    rw [← he]
    obtain ⟨h₁, h₂⟩ := h.compare p hp'
    exact ⟨by linarith only [h₁], h₂⟩

lemma middle_weight (h : RowHyp R out P W S F T K G) (hz : (through P z).Nonempty) :
    z ∈ R ∧ T / 13 < W z ∧ W z ≤ 13 * F := by
  obtain ⟨p, hp⟩ := hz
  obtain ⟨hp', he⟩ := Finset.mem_filter.mp hp
  rw [← he]
  obtain ⟨hx, hx'⟩ := h.start p hp'
  obtain ⟨h₁, h₂⟩ := h.compare p hp'
  exact ⟨h.middle p hp', by linarith only [hx, h₂], by linarith only [hx', h₁]⟩

noncomputable def band (R : Finset V) (W : V → ℝ) (F : ℝ) (z : V) :=
  R.filter fun u => W z / 169 ≤ W u ∧ W u ≤ min (169 * W z) (13 * F)

lemma middle_mem_band (h : RowHyp R out P W S F T K G) {p : GraphBounds.Path V ℕ}
    (hp : p ∈ localPaths P W z) : p.z ∈ band R W F z := by
  obtain ⟨hp', hl, hu⟩ := Finset.mem_filter.mp hp
  obtain ⟨h₁, h₂⟩ := h.compare p hp'
  refine Finset.mem_filter.mpr ⟨h.middle p hp', ?_, le_min ?_ ?_⟩
  · linarith only [hl, h₂]
  · linarith only [hu, h₁]
  · linarith only [(h.start p hp').2, h₁]

lemma band_card (h : RowHyp R out P W S F T K G) (hG : 0 ≤ G)
    (hw : 0 < W z) (hf : W z ≤ 13 * F) :
    ((band R W F z).card : ℝ) ≤ 169 * G * W z := by
  let L := min (169 * W z) (13 * F)
  have hl : 0 < L := lt_min (by positivity) (hw.trans_le hf)
  have hsub : band R W F z ⊆ R.filter fun u => W u ≤ L := by
    intro u hu
    obtain ⟨hu', _, huL⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hu', huL⟩
  calc
    ((band R W F z).card : ℝ) ≤ G * L :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (h.vertices L hl (min_le_right _ _))
    _ ≤ G * (169 * W z) := mul_le_mul_of_nonneg_left (min_le_left _ _) hG
    _ = 169 * G * W z := by ring

lemma band_capacity (h : RowHyp R out P W S F T K G) (hw : 0 < W z)
    (x : V) (hx : x ∈ band R W F z) (y : V) (hy : y ∈ band R W F z) :
    ((between out x y).card : ℝ) ≤ 2 ^ 32 * S ^ 4 / W z := by
  obtain ⟨hx', hxw, _⟩ := Finset.mem_filter.mp hx
  calc
    ((between out x y).card : ℝ) ≤ 2 ^ 24 * S ^ 4 / W x :=
      h.capacity x hx' y (Finset.mem_filter.mp hy).1
    _ ≤ 2 ^ 24 * S ^ 4 / (W z / 169) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hxw
    _ = (2 ^ 24 * 169) * S ^ 4 / W z := by rw [div_div_eq_mul_div]; ring
    _ ≤ 2 ^ 32 * S ^ 4 / W z := by
      gcongr
      norm_num

theorem weighted_rotation (h : RowHyp R out P W S F T K G) (hG : 0 ≤ G)
    (hw : 0 < W z) :
    K * (through P z).card ≤ 2 ^ 74 * G * S ^ 8 / W z := by
  rcases (through P z).eq_empty_or_nonempty with he | hn
  · rw [he, Finset.card_empty, Nat.cast_zero, mul_zero]
    positivity
  obtain ⟨hz, _, hf⟩ := middle_weight h hn
  have hzb : z ∈ band R W F z := Finset.mem_filter.mpr
    ⟨hz, by linarith only [hw], le_min (by linarith only [hw]) hf⟩
  have partners : ∀ p ∈ localPaths P W z,
      K / 2 ≤ (((sameEnds (localPaths P W z) p).filter (Compatible p)).card : ℝ) := by
    intro p hp
    rw [sameEnds_local hp]
    exact h.partners p (Finset.mem_filter.mp hp).1
  have hrot := through_rotation_real (fun _ hp => middle_mem_band h hp)
    (fun p hp => h.row p (Finset.mem_filter.mp hp).1)
    (fun p hp => h.sep p (Finset.mem_filter.mp hp).1) partners (band_capacity h hw) hzb
  rw [through_local h z] at hrot
  calc
    K * (through P z).card = 2 * (K / 2 * (through P z).card) := by ring
    _ ≤ 2 * (169 * G * W z * (2 ^ 32 * S ^ 4 / W z) ^ 2) :=
      mul_le_mul_of_nonneg_left (hrot.trans
        (mul_le_mul_of_nonneg_right (band_card h hG hw hf) (sq_nonneg _))) (by norm_num)
    _ = (2 * 169 * (2 ^ 32) ^ 2) * G * S ^ 8 / W z := by field_simp
    _ ≤ 2 ^ 74 * G * S ^ 8 / W z := by
      gcongr
      norm_num

lemma degree_sqrt {a d w : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hw : 0 < w)
    (hG : 0 ≤ G) (hK : 0 < K) (hZ : Z = S ^ 4 / K)
    (hdeg : a ≤ d ^ 2) (hrot : K * a ≤ 2 ^ 74 * G * S ^ 8 / w) :
    a ≤ 2 ^ 38 * d * S ^ 2 * Real.sqrt (G * Z / w) := by
  have hZ₀ : 0 ≤ Z := hZ.symm ▸ (by positivity : 0 ≤ S ^ 4 / K)
  have ha' : a ≤ 2 ^ 76 * S ^ 4 * (G * Z / w) := by
    apply le_of_mul_le_mul_left _ hK
    refine hrot.trans ?_
    calc
      2 ^ 74 * G * S ^ 8 / w ≤ 2 ^ 76 * G * S ^ 8 / w := by
        gcongr ?_ * G * S ^ 8 / w
        norm_num
      _ = K * (2 ^ 76 * S ^ 4 * (G * Z / w)) := by rw [hZ]; field_simp
  apply le_of_sq_le_sq _ (by positivity)
  calc
    a ^ 2 = a * a := pow_two _
    _ ≤ d ^ 2 * (2 ^ 76 * S ^ 4 * (G * Z / w)) := mul_le_mul hdeg ha' ha (sq_nonneg _)
    _ = (2 ^ 38 * d * S ^ 2 * Real.sqrt (G * Z / w)) ^ 2 := by
      rw [mul_pow _ (Real.sqrt _), Real.sq_sqrt (by positivity)]
      ring

theorem bounds (h : RowHyp R out P W S F T K G) (hG : 0 ≤ G) (hK : 0 < K)
    (hZ : Z = S ^ 4 / K) (hw : 0 < W z) :
    ((through P z).card : ℝ) ≤ ((out z).card : ℝ) ^ 2 ∧
    K * (through P z).card ≤ 2 ^ 74 * G * S ^ 8 / W z ∧
    ((through P z).card : ℝ) ≤ 2 ^ 38 * (out z).card * S ^ 2 * Real.sqrt (G * Z / W z) := by
  have hd : ((through P z).card : ℝ) ≤ ((out z).card : ℝ) ^ 2 := by
    exact_mod_cast through_le_degree_sq h.row z
  have hr := weighted_rotation h hG hw
  exact ⟨hd, hr, degree_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _) hw hG hK hZ hd hr⟩

theorem fixed_q {q : ℤ} {α : V → ℝ} {num : V → ℤ}
    (h : RowHyp R out P W S F T K G) (hq : 0 < q)
    (hW : ∀ x ∈ R, W x = (q : ℝ) + |A * ((q : ℝ) * α x - num x)|)
    (hT : T = S ^ 3) (hG : 0 ≤ G) (hK : 0 < K) (hZ : Z = S ^ 4 / K)
    (hz : 0 < (through P z).card) :
    z ∈ R ∧ S ^ 3 / 13 < W z ∧ W z ≤ 13 * F ∧
    ((through P z).card : ℝ) ≤ ((out z).card : ℝ) ^ 2 ∧
    K * (through P z).card ≤ 2 ^ 74 * G * S ^ 8 / W z ∧
    ((through P z).card : ℝ) ≤ 2 ^ 38 * (out z).card * S ^ 2 * Real.sqrt (G * Z / W z) := by
  obtain ⟨hm, hl, hu⟩ := middle_weight h (Finset.card_pos.mp hz)
  rw [hT] at hl
  refine ⟨hm, hl, hu, bounds h hG hK hZ ?_⟩
  rw [hW z hm]
  positivity

theorem row_sum (h : RowHyp R out P W S F T K G) (hG : 0 ≤ G) (hK : 0 < K)
    (hZ : Z = S ^ 4 / K) (hT : 0 ≤ T) :
    (P.card : ℝ) ≤ 2 ^ 38 * S ^ 2 * Real.sqrt (G * Z) *
      ∑ z ∈ R.filter (fun z => 0 < (through P z).card), ∑ _e ∈ out z, 1 / Real.sqrt (W z) := by
  let U := R.filter (fun z => 0 < (through P z).card)
  have hm : ∀ p ∈ P, p.z ∈ U := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨h.middle p hp, Finset.card_pos.mpr
      ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩⟩
  have hc : P.card = ∑ z ∈ U, (through P z).card :=
    Finset.card_eq_sum_card_fiberwise (s := P) (t := U) (f := GraphBounds.Path.z) hm
  rw [hc, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  have hl := (middle_weight h (z := z) (Finset.card_pos.mp (Finset.mem_filter.mp hz).2)).2.1
  have hw : 0 < W z := lt_of_le_of_lt (by positivity) hl
  refine (bounds h hG hK hZ hw).2.2.trans_eq ?_
  rw [Real.sqrt_div' _ hw.le, Finset.sum_const, nsmul_eq_mul]
  ring

end HXMS19.RichRotate
end

/- Goldbach19.RichPairRow -/
section
namespace HXMS19.RichPair

open Finset GraphBounds Rich
open scoped Classical

theorem four_of_contacts {I : Finset (ℕ × ℕ)} {g : ℕ × ℕ → ℕ} {L : Finset ℕ}
    {out : Row (ℕ × ℕ) ℕ} (hs : LiftGraph.Supports I g L out) (ht : LiftGraph.TwoCells I g)
    (hl : ∀ p ∈ L, Nat.Prime p) : Four out := by
  intro T hr hsep hx hy
  exact hs.card_products ht hl hr hsep hx hy

variable {V : Type*} (g : Rich.RichGraph V) {q : ℤ} {P : Finset (Route V)}
  {n : V × V → Plane} {p : Route V}

theorem row_data (hq : 0 < q) :
    RowData (g.row q) g.S g.A (48 / 1024) g.α q (g.num q) := by
  refine ⟨g.spos, hq, by norm_num, g.four.subrow (fun _ => filter_subset _ _), ?_, ?_, ?_⟩
  · intro u v s t he
    obtain ⟨hs, ht, _⟩ := g.edge (mem_filter.mp he).1
    exact ⟨hs.lower, ht.lower⟩
  · intro u v s t he
    exact (mem_filter.mp (mem_filter.mp he).2.1).2.1
  · intro r hr sep
    obtain ⟨e₁, _, _, j⟩ := mem_filter.mp hr.1
    obtain ⟨e₂, _, _, k⟩ := mem_filter.mp hr.2.2.1
    obtain ⟨hs, ht, _, _, a⟩ := g.edge e₁
    obtain ⟨hl, hf, _, _, b⟩ := g.edge e₂
    have hu : g.S ^ 2 ≤ ((products r).1 : ℝ) ∧ ((products r).1 : ℝ) < 4 * g.S ^ 2 := by
      simpa only [products, Int.cast_mul, Int.cast_natCast] using RichLift.label_product g.spos hs hl
    have hv : g.S ^ 2 ≤ ((products r).2 : ℝ) ∧ ((products r).2 : ℝ) < 4 * g.S ^ 2 := by
      simpa only [products, Int.cast_mul, Int.cast_natCast] using RichLift.label_product g.spos ht hf
    exact ⟨hu.1, hu.2, hv.1, hv.2, PathArithmetic.primitive_of_primes hs.prime hl.prime ht.prime
      hf.prime sep.1 sep.2.2.1 sep.2.2.2 sep.2.1, g.J r, PathArithmetic.compose j k,
      RichPlane.fine_error g.apos.le g.upper g.scales.bpos (RichLift.path_error g.scales ht hl a b)⟩

theorem row_capacity (hq : 0 < q) (u : V) (hu : u ∈ g.vertices q) (v : V) :
    ((between (g.row q) u v).card : ℝ) ≤ 2 ^ 24 * g.S ^ 4 / g.W q u := by
  have hw : g.W q u ≤ 13 * g.F := (mem_filter.mp hu).2.2
  exact (row_data g hq).capacity u v (show g.W q u ≤ g.S ^ 4 by
    linarith only [hw, g.small, g.fpos])

theorem part_sameEnds (hp : p ∈ g.part P n q) :
    sameEnds (g.part P n q) p = sameEnds P p := by
  obtain ⟨hkeep, hq⟩ := mem_filter.mp hp
  have hgood := (mem_filter.mp hkeep).2
  ext r
  constructor
  · intro hr
    obtain ⟨hr', he⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hr').1).1, he⟩
  · intro hr
    obtain ⟨hr', hx, hy⟩ := mem_filter.mp hr
    have he : ends p = ends r := Prod.ext hx hy
    rw [he] at hgood hq
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hr', hgood⟩, hq⟩, hx, hy⟩

theorem vertex_of_weight {z : V} {u : ℤ} (hq : 0 < q) (hz : z ∈ g.X)
    (hu : IsCoprime u q) (hw : g.w z q u ≤ 13 * g.F) :
    z ∈ g.vertices q ∧ g.num q z = u := by
  have hmin : g.W q z ≤ g.w z q u := by
    unfold Rich.RichGraph.W Rich.RichGraph.w RichDen.W Rich.RichGraph.num
    rw [abs_mul, abs_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (round_le _ _) (abs_nonneg _))
  have hwidth : 2 * (13 * g.F) < g.A := by linarith only [g.width, g.fpos]
  have he : g.num q z = u := RichDen.numerator_unique g.apos hwidth hq (hmin.trans hw) hw
  exact ⟨mem_filter.mpr ⟨hz, he.symm ▸ hu, hmin.trans hw⟩, he⟩

private theorem edge_in_row {x z : V} {s t : ℕ} {a b : ℤ}
    (hx : x ∈ g.vertices q ∧ g.num q x = a) (hz : z ∈ g.vertices q ∧ g.num q z = b)
    (he : (z, s, t) ∈ g.out x) (he' : (x, t, s) ∈ g.out z)
    (hj : (s : ℤ) * a - t * b = q * g.j x z s t) :
    (z, s, t) ∈ g.row q x ∧ (x, t, s) ∈ g.row q z := by
  refine ⟨mem_filter.mpr ⟨he, hx.1, hz.1, ?_⟩, mem_filter.mpr ⟨he', hz.1, hx.1, ?_⟩⟩
  · change (s : ℤ) * g.num q x - t * g.num q z = q * g.j x z s t
    rwa [hx.2, hz.2]
  · change (t : ℤ) * g.num q z - s * g.num q x = q * g.j z x t s
    rw [hx.2, hz.2, (g.edge he).2.2.2.1]
    linear_combination -hj

theorem part_mem (sel : g.Selected P) (ledger : g.Ledger (pairs P) (mass P) n)
    (rel : g.realizes P n) (hp : p ∈ g.part P n q) :
    p.z ∈ g.vertices q ∧ InRow (g.row q) p ∧ Separated p ∧
    (g.S ^ 3 < g.W q p.x ∧ g.W q p.x ≤ g.F) ∧
    (g.W q p.z ≤ 13 * g.W q p.x ∧ g.W q p.x ≤ 13 * g.W q p.z) := by
  obtain ⟨hkeep, rfl⟩ := mem_filter.mp hp
  obtain ⟨hp', hgood⟩ := mem_filter.mp hkeep
  obtain ⟨hx, hy, hstart, _⟩ := hgood
  have hm : ends p ∈ pairs P := mem_image_of_mem ends hp'
  have hq := ledger.qpos _ hm
  have hxb := (ledger.xbudget _ hm).1
  have hyb := (ledger.ybudget _ hm).1
  obtain ⟨hux, huz, huy⟩ := sel.mem p hp'
  obtain ⟨a, b, c, d⟩ := sel.row p hp'
  obtain ⟨hs, ht, _, _, herr⟩ := g.edge a
  obtain ⟨hl, hf, _⟩ := g.edge c
  have sep := sel.sep p hp'
  have prim := PathArithmetic.primitive_of_primes hs.prime hl.prime ht.prime hf.prime
    sep.1 sep.2.2.1 sep.2.2.2 sep.2.1
  obtain ⟨u, ⟨hu, hv, huq⟩, _⟩ := PathArithmetic.exact_middle (j := g.j p.x p.z p.s p.t)
    (k := g.j p.z p.y p.l p.f) prim hx hy (rel p hp')
  have hAY : g.A ≤ 4 * g.Y * g.S := g.upper.trans_eq (by rw [g.scales.grid]; ring)
  have hc : g.w p.z (n (ends p)).q u ≤ 13 * g.wx n (ends p) ∧
      g.wx n (ends p) ≤ 13 * g.w p.z (n (ends p)).q u :=
    RichRotate.edge_compare g.spos g.scales.ypos g.apos.le hAY hq hs.lower hs.upper ht.lower
      ht.upper hu herr
  have hF : g.F ≤ 13 * g.F := by linarith only [g.fpos]
  have X := vertex_of_weight g hq hux hx (hxb.trans hF)
  have Y := vertex_of_weight g hq huy hy (hyb.trans hF)
  have Z := vertex_of_weight g hq huz huq (hc.1.trans (mul_le_mul_of_nonneg_left hxb (by norm_num)))
  obtain ⟨a', b'⟩ := edge_in_row g X Z a b hu
  obtain ⟨c', d'⟩ := edge_in_row g Z Y c d hv
  refine ⟨Z.1, ⟨a', b', c', d'⟩, sep, ?_⟩
  unfold Rich.RichGraph.W
  rw [X.2, Z.2]
  exact ⟨⟨hstart, hxb⟩, hc⟩

theorem row_vertices (hq : 0 < q) (L : ℝ) (hL : 0 < L) (hb : L ≤ 13 * g.F) :
    (((g.vertices q).filter fun z => g.W q z ≤ L).card : ℝ) ≤ g.G * L := by
  refine le_trans ?_ (g.count q hq L hL (by linarith only [hb, g.fpos]))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  obtain ⟨hz', hw⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨(mem_filter.mp hz').1, g.num q z, hw⟩

theorem part_row {g : Rich.RichGraph V} (h : g.Selected P) (l : g.Ledger (pairs P) (mass P) n)
    (he : g.realizes P n) {q : ℤ} (hq : 0 < q) :
    RichRotate.RowHyp (g.vertices q) (g.row q) (g.part P n q) (g.W q)
      g.S g.F (g.S ^ 3) g.K g.G := by
  have hm := fun p (hp : p ∈ g.part P n q) => part_mem g h l he hp
  have hr := fun p (hp : p ∈ g.part P n q) => (hm p hp).2.1
  have hs := fun p (hp : p ∈ g.part P n q) => (hm p hp).2.2.1
  have hx := fun p (hp : p ∈ g.part P n q) => (hm p hp).2.2.2.1
  refine ⟨fun p hp => (hm p hp).1, hr, hs, hx, fun p hp => (hm p hp).2.2.2.2,
    ?_, fun u hu v _ => row_capacity g hq u hu v, row_vertices g hq⟩
  intro p hp
  refine (row_data g hq).partners hr hs g.rich hp (hx p hp).1.le ?_
  rw [part_sameEnds g hp]
  exact h.many p (mem_filter.mp (mem_filter.mp hp).1).1

end HXMS19.RichPair
end
