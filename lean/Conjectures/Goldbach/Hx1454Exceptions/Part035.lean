import Conjectures.Goldbach.Hx1454Exceptions.Part002
import Conjectures.Goldbach.Hx1454Exceptions.Part003
import Conjectures.Goldbach.Hx1454Exceptions.Part027
import Conjectures.Goldbach.Hx1454Exceptions.Part033
import Conjectures.Goldbach.Hx1454Exceptions.Part034

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.RichPairHeight -/
section
namespace HXEX19.RichPair

noncomputable def offset (A α : ℝ) (q h : ℤ) : ℝ := A * ((q : ℝ) * α - h)

noncomputable def W (A α : ℝ) (q h : ℤ) : ℝ := (q : ℝ) + |offset A α q h|

variable {S A α β E : ℝ} {q x y U V U' V' : ℤ}

theorem W_pos (hq : 0 < q) : 0 < W A α q x := add_pos_of_pos_of_nonneg (by exact_mod_cast hq) (abs_nonneg _)

structure Datum (S A α β E : ℝ) (q x y U V : ℤ) : Prop where
  loU : S ^ 2 ≤ (U : ℝ)
  hiU : (U : ℝ) < 4 * S ^ 2
  loV : S ^ 2 ≤ (V : ℝ)
  hiV : (V : ℝ) < 4 * S ^ 2
  prim : IsCoprime U V
  realizes : ∃ J : ℤ, U * x - V * y = q * J ∧
    |A * ((U : ℝ) * α - (V : ℝ) * β - J)| ≤ E * S ^ 2

theorem Datum.symm (h : Datum S A α β E q x y U V) : Datum S A β α E q y x V U := by
  obtain ⟨J, hj, he⟩ := h.realizes
  refine ⟨h.loV, h.hiV, h.loU, h.hiU, h.prim.symm, -J, by linear_combination -hj, ?_⟩
  rw [Int.cast_neg, show A * ((V : ℝ) * β - U * α - -↑J) =
    -(A * ((U : ℝ) * α - V * β - J)) by ring, abs_neg]
  exact he

theorem Datum.residual (h : Datum S A α β E q x y U V) (hq : 0 < q) :
    |(U : ℝ) * offset A α q x - V * offset A β q y| ≤ E * S ^ 2 * q := by
  obtain ⟨J, hj, he⟩ := h.realizes
  have hj' : (U : ℝ) * x - V * y = q * (J : ℝ) := by exact_mod_cast hj
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hid : (U : ℝ) * offset A α q x - V * offset A β q y =
      A * ((U : ℝ) * α - V * β - J) * q := by
    unfold offset
    linear_combination -A * hj'
  rw [hid, abs_mul, abs_of_pos hq']
  exact mul_le_mul_of_nonneg_right he hq'.le

theorem det_size (h : Datum S A α β E q x y U V)
    (h' : Datum S A α β E q x y U' V') :
    ((|U * V' - V * U'| : ℤ) : ℝ) ≤ 16 * S ^ 4 := by
  have hU := (sq_nonneg S).trans h.loU
  have hV := (sq_nonneg S).trans h.loV
  have hU' := (sq_nonneg S).trans h'.loU
  have hV' := (sq_nonneg S).trans h'.loV
  have h₁ := mul_le_mul h.hiU.le h'.hiV.le hV' (by positivity)
  have h₂ := mul_le_mul h.hiV.le h'.hiU.le hU' (by positivity)
  push_cast
  exact abs_le.mpr ⟨by linarith only [h₂, mul_nonneg hU hV'],
    by linarith only [h₁, mul_nonneg hV hU']⟩

theorem determinant_height (h : Datum S A α β E q x y U V)
    (h' : Datum S A α β E q x y U' V') (hq : 0 < q) :
    ((|U * V' - V * U'| : ℤ) : ℝ) * W A α q x ≤ (16 + 8 * E) * S ^ 4 * q := by
  let X := offset A α q x
  let Y := offset A β q y
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hV := (sq_nonneg S).trans h.loV
  have hV' := (sq_nonneg S).trans h'.loV
  have hres : ((|U * V' - V * U'| : ℤ) : ℝ) * |X| ≤ 8 * E * S ^ 4 * q := by
    push_cast
    rw [← abs_mul, show ((U : ℝ) * V' - V * U') * X =
        (V' : ℝ) * (U * X - V * Y) - V * (U' * X - V' * Y) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul (V : ℝ), abs_of_nonneg hV, abs_of_nonneg hV']
    refine (add_le_add (mul_le_mul h'.hiV.le (h.residual hq) (abs_nonneg _) (by positivity))
      (mul_le_mul h.hiV.le (h'.residual hq) (abs_nonneg _) (by positivity))).trans ?_
    exact le_of_eq (by ring)
  unfold W
  rw [mul_add]
  refine (add_le_add (mul_le_mul_of_nonneg_right (det_size h h') hq'.le) hres).trans ?_
  exact le_of_eq (by ring)

theorem coarse_height (h : Datum S A α β E q x y U V)
    (h' : Datum S A α β E q x y U' V') (hq : 0 < q) (hE : E ≤ 48) :
    ((|U * V' - V * U'| : ℤ) : ℝ) * W A α q x ≤ 400 * S ^ 4 * q := by
  refine (determinant_height h h' hq).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [hE] : 16 + 8 * E ≤ 400) (by positivity)) (by positivity)

private theorem floor_multiple {d D : ℤ} {R : ℝ} (hd : 0 < d) (hdiv : d ∣ D)
    (hb : ((|D| : ℤ) : ℝ) ≤ R * d) : |D| ≤ (⌊R⌋₊ : ℤ) * d := by
  obtain ⟨m, rfl⟩ := hdiv
  rw [abs_mul, abs_of_pos hd, mul_comm d, Int.cast_mul] at hb
  have hm : ((m.natAbs : ℕ) : ℝ) ≤ R := by
    have hh := le_of_mul_le_mul_right hb (show 0 < (d : ℝ) by exact_mod_cast hd)
    rw [← Int.cast_natCast, Int.natCast_natAbs]
    exact hh
  rw [abs_mul, abs_of_pos hd, mul_comm d]
  apply mul_le_mul_of_nonneg_right _ hd.le
  have hh : (m.natAbs : ℤ) ≤ (⌊R⌋₊ : ℤ) := by exact_mod_cast Nat.le_floor hm
  simpa only [Int.natCast_natAbs] using hh

theorem card_products_real {d : ℤ} {R : ℝ} (hS : 0 < S) (hU : S ^ 2 ≤ (U : ℝ))
    (hp : IsCoprime U V) (hd : 0 < d) (P : Finset (ℤ × ℤ))
    (hbox : ∀ w ∈ P, S ^ 2 ≤ (w.1 : ℝ) ∧ (w.1 : ℝ) < 4 * S ^ 2)
    (hdet : ∀ w ∈ P, d ∣ U * w.2 - V * w.1)
    (hsize : ∀ w ∈ P, ((|U * w.2 - V * w.1| : ℤ) : ℝ) ≤ R * d) :
    P.card ≤ 3 * (2 * ⌊R⌋₊ + 1) := by
  have hB : 0 < ⌈S ^ 2⌉ := Int.lt_ceil.mpr (by push_cast; positivity)
  refine PathArithmetic.card_products hB (Int.ceil_le.mpr hU) hp hd P ?_ hdet
    (fun w hw => floor_multiple hd (hdet w hw) (hsize w hw))
  intro w hw
  refine ⟨Int.ceil_le.mpr (hbox w hw).1, ?_⟩
  have hh := (hbox w hw).2.trans_le
    (mul_le_mul_of_nonneg_left (Int.le_ceil (S ^ 2)) (by norm_num : (0 : ℝ) ≤ 4))
  exact_mod_cast hh

theorem card_row_products (hS : 0 < S) (hq : 0 < q) (hx : IsCoprime x q) (hE : E ≤ 48)
    (P : Finset (ℤ × ℤ)) (hp : ∀ w ∈ P, Datum S A α β E q x y w.1 w.2) :
    P.card ≤ 3 * (2 * ⌊400 * S ^ 4 / W A α q x⌋₊ + 1) := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  have h := hp a ha
  obtain ⟨J, hj, _⟩ := h.realizes
  refine card_products_real hS h.loU h.prim hq P (fun w hw => ⟨(hp w hw).loU, (hp w hw).hiU⟩)
    ?_ ?_
  · intro w hw
    obtain ⟨K, hk, _⟩ := (hp w hw).realizes
    exact PathArithmetic.row_determinant hx hj hk
  · intro w hw
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (W_pos hq)).mpr (coarse_height h (hp w hw) hq hE)

theorem card_shared_products {p : ℤ} (hS : 0 < S) (hq : 0 < q)
    (hx : IsCoprime x q) (hy : IsCoprime y q) (hE : E ≤ 48)
    (hW : S ^ 3 ≤ W A α q x) (hl : S ≤ (p : ℝ))
    (h : Datum S A α β E q x y U V) (P : Finset (ℤ × ℤ))
    (hp : ∀ w ∈ P, Datum S A α β E q x y w.1 w.2)
    (hs : ∀ w ∈ P, (p ∣ U ∧ p ∣ w.1) ∨ (p ∣ V ∧ p ∣ w.2)) :
    P.card ≤ 3 * 801 := by
  have hp' : 0 < p := by exact_mod_cast hS.trans_le hl
  obtain ⟨J, hj, _⟩ := h.realizes
  have hr : ⌊(400 : ℝ)⌋₊ = 400 := by norm_num
  suffices P.card ≤ 3 * (2 * ⌊(400 : ℝ)⌋₊ + 1) by rw [hr] at this; exact this
  refine card_products_real hS h.loU h.prim (mul_pos hq hp') P
    (fun w hw => ⟨(hp w hw).loU, (hp w hw).hiU⟩) ?_ ?_
  · intro w hw
    obtain ⟨K, hk, _⟩ := (hp w hw).realizes
    exact PathArithmetic.shared_determinant h.prim hx hy hj hk (hs w hw)
  · intro w hw
    refine le_of_mul_le_mul_right ?_ (W_pos (A := A) (α := α) (x := x) hq)
    refine (coarse_height h (hp w hw) hq hE).trans ?_
    push_cast
    calc
      400 * S ^ 4 * (q : ℝ) = 400 * (q * S) * S ^ 3 := by ring
      _ ≤ 400 * (q * (p : ℝ)) * W A α q x := by gcongr

end HXEX19.RichPair
end

/- Goldbach19.RichPair -/
section
namespace HXEX19.RichPair

open GraphBounds Finset
open scoped Classical

variable {V : Type*} {out : Row V ℕ} {P : Finset (GraphBounds.Path V ℕ)}
  {S A E K : ℝ} {α : V → ℝ} {q : ℤ} {h : V → ℤ} {p : GraphBounds.Path V ℕ}

def products (p : GraphBounds.Path V ℕ) : ℤ × ℤ :=
  ((p.s : ℤ) * p.l, (p.t : ℤ) * p.f)

def Four (out : Row V ℕ) : Prop :=
  ∀ ⦃T : Finset (GraphBounds.Path V ℕ)⦄, (∀ p ∈ T, InRow out p) →
    (∀ p ∈ T, Separated p) → (∀ p ∈ T, ∀ r ∈ T, p.x = r.x) →
    (∀ p ∈ T, ∀ r ∈ T, p.y = r.y) → T.card ≤ 4 * (T.image products).card

theorem Four.subrow {out' : Row V ℕ} (hf : Four out) (hs : ∀ v, out' v ⊆ out v) :
    Four out' := by
  intro T ht
  exact hf fun p hp => ⟨hs _ (ht p hp).1, hs _ (ht p hp).2.1,
    hs _ (ht p hp).2.2.1, hs _ (ht p hp).2.2.2⟩

structure RowData (out : Row V ℕ) (S A E : ℝ) (α : V → ℝ) (q : ℤ) (h : V → ℤ) : Prop where
  spos : 0 < S
  qpos : 0 < q
  error : E ≤ 48
  four : Four out
  lower : ∀ ⦃u v s t⦄, (v, s, t) ∈ out u → S ≤ (s : ℝ) ∧ S ≤ (t : ℝ)
  reduced : ∀ ⦃u v s t⦄, (v, s, t) ∈ out u → IsCoprime (h u) q
  datum : ∀ p : GraphBounds.Path V ℕ, InRow out p → Separated p →
    Datum S A (α p.x) (α p.y) E q (h p.x) (h p.y) (products p).1 (products p).2

theorem between_spec {u v : V} (hp : p ∈ between out u v) :
    InRow out p ∧ Separated p ∧ p.x = u ∧ p.y = v := by
  obtain ⟨hp', hr, hs⟩ := mem_filter.mp hp
  obtain ⟨e, _, rfl⟩ := mem_image.mp hp'
  exact ⟨hr, hs, rfl, rfl⟩

namespace RowData

variable (d : RowData out S A E α q h)
include d

private theorem image_data {u v : V} (ht : ∀ r ∈ P, InRow out r ∧ Separated r ∧
    r.x = u ∧ r.y = v) (w : ℤ × ℤ) (hw : w ∈ P.image products) :
    Datum S A (α u) (α v) E q (h u) (h v) w.1 w.2 := by
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hw
  obtain ⟨hr', hs, rfl, rfl⟩ := ht r hr
  exact d.datum r hr' hs

private theorem four_paths {u v : V} (ht : ∀ r ∈ P, InRow out r ∧ Separated r ∧
    r.x = u ∧ r.y = v) : P.card ≤ 4 * (P.image products).card :=
  d.four (fun r hr => (ht r hr).1) (fun r hr => (ht r hr).2.1)
    (fun r hr t ht' => (ht r hr).2.2.1.trans (ht t ht').2.2.1.symm)
    (fun r hr t ht' => (ht r hr).2.2.2.trans (ht t ht').2.2.2.symm)

theorem between_card (u v : V) : (between out u v).card ≤
    12 * (2 * ⌊400 * S ^ 4 / W A (α u) q (h u)⌋₊ + 1) := by
  rcases (between out u v).eq_empty_or_nonempty with he | ⟨r, hr⟩
  · rw [he, card_empty]; exact Nat.zero_le _
  obtain ⟨hr', _, hu, _⟩ := between_spec hr
  have hx := d.reduced hr'.1
  rw [hu] at hx
  have ht := fun r (hr : r ∈ between out u v) => between_spec hr
  have hcount := card_row_products d.spos d.qpos hx d.error _ (d.image_data ht)
  refine (d.four_paths ht).trans ((Nat.mul_le_mul_left 4 hcount).trans ?_)
  rw [← mul_assoc]
  exact le_rfl

theorem capacity (u v : V) (hw : W A (α u) q (h u) ≤ S ^ 4) :
    ((between out u v).card : ℝ) ≤ 2 ^ 24 * S ^ 4 / W A (α u) q (h u) := by
  have hpos : 0 < W A (α u) q (h u) := W_pos d.qpos
  have hone : 1 ≤ S ^ 4 / W A (α u) q (h u) := (one_le_div hpos).mpr hw
  have hfloor := Nat.floor_le (by positivity : 0 ≤ 400 * S ^ 4 / W A (α u) q (h u))
  calc
    _ ≤ 12 * (2 * (⌊400 * S ^ 4 / W A (α u) q (h u)⌋₊ : ℝ) + 1) := by
      exact_mod_cast d.between_card u v
    _ ≤ 2 ^ 24 * S ^ 4 / W A (α u) q (h u) := by
      simp only [mul_div_assoc] at hfloor ⊢
      linarith only [hone, hfloor]

private theorem shared_card {a : ℕ} (ha : S ≤ (a : ℝ)) (hr : InRow out p)
    (hs : Separated p) (hw : S ^ 3 ≤ W A (α p.x) q (h p.x))
    (ht : ∀ r ∈ P, InRow out r ∧ Separated r ∧ r.x = p.x ∧ r.y = p.y)
    (hshared : ∀ r ∈ P, ((a : ℤ) ∣ (products p).1 ∧ (a : ℤ) ∣ (products r).1) ∨
      ((a : ℤ) ∣ (products p).2 ∧ (a : ℤ) ∣ (products r).2)) : P.card ≤ 9612 := by
  have hlabel : S ≤ ((a : ℤ) : ℝ) := by simpa using ha
  have hcount := card_shared_products d.spos d.qpos (d.reduced hr.1) (d.reduced hr.2.2.2)
    d.error hw hlabel (d.datum p hr hs) _ (d.image_data ht) (by
      intro w hw'
      obtain ⟨r, hr', rfl⟩ := mem_image.mp hw'
      exact hshared r hr')
  exact (d.four_paths ht).trans (Nat.mul_le_mul_left 4 hcount)

theorem incompatible_card (hr : ∀ r ∈ P, InRow out r) (hs : ∀ r ∈ P, Separated r)
    (hp : p ∈ P) (hw : S ^ 3 ≤ W A (α p.x) q (h p.x)) :
    ((sameEnds P p).filter fun r => ¬ Compatible p r).card ≤ 38448 := by
  let B := fun a : ℕ => (sameEnds P p).filter fun r =>
    ((a : ℤ) ∣ (products p).1 ∧ (a : ℤ) ∣ (products r).1) ∨
    ((a : ℤ) ∣ (products p).2 ∧ (a : ℤ) ∣ (products r).2)
  have hb (a : ℕ) (ha : S ≤ (a : ℝ)) : (B a).card ≤ 9612 := by
    refine d.shared_card ha (hr p hp) (hs p hp) hw ?_ (fun r h => (mem_filter.mp h).2)
    intro r hh
    obtain ⟨hr', hx, hy⟩ := mem_filter.mp (mem_filter.mp hh).1
    exact ⟨hr r hr', hs r hr', hx.symm, hy.symm⟩
  have hsub : ((sameEnds P p).filter fun r => ¬ Compatible p r) ⊆
      (B p.s ∪ B p.t) ∪ (B p.l ∪ B p.f) := by
    intro r hh
    obtain ⟨hr', hbad⟩ := mem_filter.mp hh
    simp only [mem_union]
    by_cases h₁ : p.s = r.s
    · refine Or.inl (Or.inl (mem_filter.mpr ⟨hr', Or.inl ⟨dvd_mul_right _ _, ?_⟩⟩))
      rw [h₁]; exact dvd_mul_right _ _
    by_cases h₂ : p.t = r.t
    · refine Or.inl (Or.inr (mem_filter.mpr ⟨hr', Or.inr ⟨dvd_mul_right _ _, ?_⟩⟩))
      rw [h₂]; exact dvd_mul_right _ _
    by_cases h₃ : p.l = r.l
    · refine Or.inr (Or.inl (mem_filter.mpr ⟨hr', Or.inl ⟨dvd_mul_left _ _, ?_⟩⟩))
      rw [h₃]; exact dvd_mul_left _ _
    have h₄ : p.f = r.f := by_contra fun hne => hbad ⟨h₁, h₂, h₃, hne⟩
    refine Or.inr (Or.inr (mem_filter.mpr ⟨hr', Or.inr ⟨dvd_mul_left _ _, ?_⟩⟩))
    rw [h₄]; exact dvd_mul_left _ _
  obtain ⟨a, b⟩ := d.lower (hr p hp).1
  obtain ⟨c, e⟩ := d.lower (hr p hp).2.2.1
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (hb _ a) (hb _ b)))
      ((card_union_le _ _).trans (Nat.add_le_add (hb _ c) (hb _ e)))))

theorem partners (hr : ∀ r ∈ P, InRow out r) (hs : ∀ r ∈ P, Separated r)
    (hK : 76896 ≤ K) (hp : p ∈ P) (hw : S ^ 3 ≤ W A (α p.x) q (h p.x))
    (hrich : K ≤ ((sameEnds P p).card : ℝ)) :
    K / 2 ≤ (((sameEnds P p).filter (Compatible p)).card : ℝ) := by
  have hb : (((sameEnds P p).filter fun r => ¬ Compatible p r).card : ℝ) ≤ 38448 := by
    exact_mod_cast d.incompatible_card hr hs hp hw
  have he := card_filter_add_card_filter_not (s := sameEnds P p) (Compatible p)
  rw [← he, Nat.cast_add] at hrich
  linarith only [hK, hb, hrich]

end RowData

end HXEX19.RichPair
end

/- Goldbach19.ActualEdge -/
section
namespace HXEX19.Actual

open RichLift LiftGraph Finset

variable {S B Y : ℝ} {J A : Finset ℕ} {I : Finset (ℕ × ℕ)} {g : ℕ × ℕ → ℕ}
  {p r : ℕ} (D : Grid S B Y J A I g) (U : Finset ℕ)

include D in
theorem four (st : ℕ × ℕ) : RichPair.Four (fixedRow J A U I g st) := by
  intro T hr hs hx hy
  exact (fixedRow_supports J A U I g st).card_products D.twoCells
    (fun a ha => (D.labels a ha).prime) hr hs hx hy

theorem edge (h : p.Coprime r) :
    ∀ ⦃x y s t⦄, (y, s, t) ∈ fixedRow J A U I g (p, r) x →
      Label S s ∧ Label S t ∧ s ≠ t ∧
      edgeJ t s (D.angle h y) (D.angle h x) = -edgeJ s t (D.angle h x) (D.angle h y) ∧
      |(s : ℝ) * D.angle h x - t * D.angle h y - edgeJ s t (D.angle h x) (D.angle h y)| ≤
        3 / (1024 * Y) := by
  intro x y s t he
  have support := fixedRow_supports J A U I g (p, r)
  obtain ⟨hs, ht, hne, _⟩ := support he
  obtain ⟨hx, hy, _⟩ := fixedRow_closed J A U I g (p, r) he
  have herr := D.edge h support hx hy he
  exact ⟨D.labels s hs, D.labels t ht, hne, edgeJ_reverse D.scales herr, herr⟩

end HXEX19.Actual
end

/- Goldbach19.RichLiftSample -/
section
namespace HXEX19.RichLift

open AddCircle ArcChoice Collision Finset Sample

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable section

def point (X : ℕ) (t : AddCircle (1 : ℝ)) (i : ℕ) : ℝ :=
  (equivIco 1 0 (t + sample X i)).val

def midpoint (K j : ℕ) : ℝ := ((j : ℝ) + 1 / 2) / K

variable {X K N : ℕ} {B δ V P : ℝ} {ψ : ℝ → ℝ} {t : AddCircle (1 : ℝ)}
  {T : Finset ℕ} {I : Finset (ℕ × ℕ)}

lemma point_coe (X : ℕ) (t : AddCircle (1 : ℝ)) (i : ℕ) :
    (point X t i : AddCircle (1 : ℝ)) = t + sample X i := by
  rw [point, coe_equivIco]

theorem err_eq_norm (u : ℝ) : err u = ‖(u : AddCircle (1 : ℝ))‖ := UnitAddCircle.norm_eq.symm

theorem sample_radius (hK : 1024 * B ≤ K) (hB : 0 < B) (w : ℕ × ℕ) :
    err (w.2 * point X t w.1 - midpoint K (bin X K t w)) ≤ 1 / (2 * 1024 * B) := by
  have hk : 0 < K := Nat.cast_pos.mp ((by positivity : 0 < 1024 * B).trans_le hK)
  rw [err_eq_norm, AddCircle.coe_sub, ← nsmul_eq_mul, AddCircle.coe_nsmul, point_coe]
  refine (center_close hk (orbitLabel X t w)).trans (one_div_le_one_div_of_le (by positivity) ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hK (by norm_num)

lemma band_label {p : ℕ} (hp : p ∈ band N) : Label (N : ℝ) p := by
  obtain ⟨h, hprime⟩ := mem_filter.mp hp
  obtain ⟨hl, hu⟩ := mem_Ico.mp h
  exact ⟨hprime, by exact_mod_cast hl, by exact_mod_cast hu⟩

def sampleGrid (hb : Block ψ X δ t T V P) (hI : I ⊆ table T N)
    (H : Scales (N : ℝ) B (4 * (X : ℝ))) (hK : 1024 * B ≤ K) :
    Grid (N : ℝ) B (4 * (X : ℝ)) T (band N) I (bin X K t) where
  θ := point X t
  c := midpoint K
  scales := H
  labels := fun _ hp => band_label hp
  kept := hI
  spacing := by
    intro i hi j hj hne
    rw [err_eq_norm, AddCircle.coe_sub, point_coe, point_coe, ← dist_eq_norm]
    exact hb.separated hi hj hne
  centers := by
    intro w _
    have hB := H.bpos
    have hk : 0 < K := Nat.cast_pos.mp ((by positivity : 0 < 1024 * B).trans_le hK)
    have h : (bin X K t w : ℝ) + 1 ≤ K := by
      exact_mod_cast Nat.succ_le_of_lt (cell_lt hk (orbitLabel X t w))
    unfold midpoint
    refine ⟨by positivity, (div_lt_iff₀ (by positivity : 0 < (K : ℝ))).mpr ?_⟩
    linarith only [h]
  radius := fun w _ => sample_radius hK H.bpos w

theorem sample_twoCells (hb : Block ψ X δ t T V P) (hI : I ⊆ table T N)
    (H : Scales (N : ℝ) B (4 * (X : ℝ))) :
    LiftGraph.TwoCells I (bin X ⌈1024 * B⌉₊ t) :=
  (sampleGrid hb hI H (Nat.le_ceil _)).twoCells

end

end HXEX19.RichLift
end

/- Goldbach19.ActualHeight -/
section
namespace HXEX19.Actual

open RichLift LiftGraph Finset
open ArcChoice GoldbachDensityCircle

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private lemma center_gap {c : AddCircle (1 : ℝ)} {q k : ℕ}
    (ho : addOrderOf c = q) (hk : 0 < k) (hlt : k < q) :
    1 ≤ (q : ℝ) * ‖k • c‖ := by
  have hq := hk.trans hlt
  have hne := ((addOrderOf_eq_iff hq).mp ho).2 k hlt hk
  have hd : addOrderOf (k • c) ∣ q := ho ▸ addOrderOf_smul_dvd k
  have hf := addOrderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos hd hq)
  have h := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder hf hne
  rw [nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_dvd hq hd))
    (norm_nonneg _))

theorem original_height {X : ℕ} {ψ : ℝ → ℝ} {δ V P : ℝ} {t : AddCircle (1 : ℝ)}
    {J : Finset ℕ} {i : ℕ} {k : ℤ} (hx : 0 < X) (hb : ArcChoice.Block ψ X δ t J V P)
    (hi : i ∈ J) (hk : 0 < k) :
    P / 2 ≤ (k : ℝ) + 4 * (X : ℝ) * err ((k : ℝ) * point X t i) := by
  lift k to ℕ using hk.le
  have hk' : 0 < k := by exact_mod_cast hk
  rw [Int.cast_natCast, err_eq_norm, ← nsmul_eq_mul, AddCircle.coe_nsmul, point_coe]
  let x := t + sample X i
  let a := pick (ExtendedModel.order X) x
  have hp : P / 2 ≤ (a.1 : ℝ) :=
    (half_le_self (zero_le_one.trans hb.2.2.1)).trans (hb.2.2.2 i hi).2.2.2.1
  rcases le_or_gt a.1 k with h | h
  · exact (hp.trans (Nat.cast_le.mpr h)).trans (le_add_of_nonneg_right (by positivity))
  let Q := Real.sqrt (4 * (X : ℝ))
  let c : AddCircle (1 : ℝ) := arcCenter a
  have hQ : 0 < Q := Real.sqrt_pos.mpr (by positivity)
  have hsq : Q * Q = 4 * (X : ℝ) := Real.mul_self_sqrt (by positivity)
  have hm : a ∈ majorArcIndices (ExtendedModel.order X) :=
    ((pick_spec (lt_of_lt_of_le (by decide : 0 < 2) (order_ge_two hx))).2 x).1
  obtain ⟨hq, hle, _, hc⟩ := mem_majorArcIndices.mp hm
  have hqQ : (a.1 : ℝ) ≤ Q := (Nat.cast_le.mpr hle).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have ho : addOrderOf c = a.1 := by
    simpa only [c, arcCenter, mul_one] using
      (AddCircle.addOrderOf_div_of_gcd_eq_one (p := (1 : ℝ)) hq hc.gcd_eq_one)
  have hw : (a.1 : ℝ) * ‖c - x‖ ≤ 1 / Q := by
    have he := lift_arcCoordinate a x
    rw [AddCircle.coe_add] at he
    rw [norm_sub_rev, sub_eq_of_eq_add he.symm, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
      (by rw [abs_one]; exact coordinate_half _ _)]
    exact (widths hx x).1
  have hg : 1 ≤ (k : ℝ) * (1 / Q) + Q * ‖k • x‖ := by
    have ht := norm_le_norm_sub_add (k • c) (k • x)
    rw [← smul_sub] at ht
    refine (center_gap ho hk' h).trans ((mul_le_mul_of_nonneg_left
      (ht.trans (add_le_add norm_nsmul_le le_rfl)) (Nat.cast_nonneg a.1)).trans ?_)
    rw [mul_add, mul_left_comm (a.1 : ℝ) (k : ℝ)]
    exact add_le_add (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right hqQ (norm_nonneg _))
  have hu := mul_le_mul_of_nonneg_right hg hQ.le
  rw [one_mul, add_mul, mul_assoc (k : ℝ), one_div, inv_mul_cancel₀ hQ.ne', mul_one,
    mul_right_comm Q _ Q, hsq] at hu
  exact hp.trans (hqQ.trans hu)

end HXEX19.Actual
end
