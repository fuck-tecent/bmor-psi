import Conjectures.Goldbach.Hx1454MeanSquare.Part008
import Conjectures.Goldbach.Hx1454MeanSquare.Part024
import Conjectures.Goldbach.Hx1454MeanSquare.Part027
import Conjectures.Goldbach.Hx1454MeanSquare.Part028

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.SampleRatGrid -/
section
namespace HXMS19.Sample

open AddCircle Finset Collision ArcChoice ExtendedModel GoldbachDensityCircle

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

noncomputable def ratDen (X : ℕ) (t : AddCircle (1:ℝ)) (i : ℕ) : ℕ :=
  (pick (order X) (t + sample X i)).1

noncomputable def ratNum (X : ℕ) (t : AddCircle (1:ℝ)) (i : ℕ) : ℕ :=
  (pick (order X) (t + sample X i)).2

variable {X K S i : ℕ} {t : AddCircle (1:ℝ)} {J : Finset ℕ}
  {ψ : ℝ → ℝ} {δ V P : ℝ} {w z : ℕ × ℕ}

theorem rat_pick_spec (hx : 0 < X) (t : AddCircle (1:ℝ)) (i : ℕ) :
    0 < ratDen X t i ∧ ratDen X t i ≤ order X ∧ ratNum X t i < ratDen X t i ∧
      (ratNum X t i).Coprime (ratDen X t i) := by
  have hQ : 0 < order X := lt_of_lt_of_le (by decide : 0 < 2) (order_ge_two hx)
  exact mem_majorArcIndices.mp ((pick_spec hQ).2 (t + sample X i)).1

theorem ratDen_bounds (hb : Block ψ X δ t J V P) (hi : i ∈ J) :
    P ≤ (ratDen X t i : ℝ) ∧ (ratDen X t i : ℝ) < 2*P :=
  (hb.2.2.2 i hi).2.2.2

theorem ratDen_large (hb : Block ψ X δ t J V P) (hP : 4*(S:ℝ)^2 < P) (hi : i ∈ J) :
    4*S^2 < ratDen X t i := by
  exact_mod_cast hP.trans_le (ratDen_bounds hb hi).1

theorem ratPoint_pick_dist (hx : 0 < X) (hb : Block ψ X δ t J V P) (hi : i ∈ J) :
    ‖t + sample X i - ratPoint (ratDen X t) (ratNum X t) i‖ ≤
      1 / (P * Real.sqrt (4*(X:ℝ))) := by
  let x := t + sample X i
  let a := pick (order X) x
  have hp : 0 < P := zero_lt_one.trans_le hb.2.2.1
  have he : x - (arcCenter a : AddCircle (1:ℝ)) = (arcCoordinate a x : AddCircle (1:ℝ)) := by
    have h := lift_arcCoordinate a x
    rw [AddCircle.coe_add] at h
    exact sub_eq_of_eq_add h.symm
  change ‖x - (arcCenter a : AddCircle (1:ℝ))‖ ≤ _
  rw [he, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
    (by rw [abs_one]; exact coordinate_half _ _), div_mul_eq_div_div_swap,
    le_div_iff₀ hp, mul_comm]
  exact (mul_le_mul_of_nonneg_right (ratDen_bounds hb hi).1 (abs_nonneg _)).trans
    (widths hx x).1

private theorem rat_norm_nsmul {x : AddCircle (1:ℝ)} {p : ℕ}
    (h : (p:ℝ) * ‖x‖ ≤ 1/2) : ‖p • x‖ = (p:ℝ) * ‖x‖ := by
  have he : |(p:ℝ) * Additive.offset x| = (p:ℝ) * ‖x‖ := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Additive.offset_norm]
  have hm : ‖(((p:ℝ)*Additive.offset x : ℝ) : AddCircle (1:ℝ))‖ =
      |(p:ℝ) * Additive.offset x| := (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
    (by rw [abs_one, he]; exact h)
  rw [he, ← nsmul_eq_mul, AddCircle.coe_nsmul, Additive.offset_coe] at hm
  exact hm

theorem rat_bin_inj (hx : 0 < X) (hb : Block ψ X δ t J V P)
    (hP : 4*(S:ℝ)^2 < P) (hK : 4*(X:ℝ)/S ≤ K)
    (hw : w ∈ table J S) (hz : z ∈ table J S) (ht : w.2 = z.2)
    (hg : bin X K t w = bin X K t z)
    (he : ratPoint (ratDen X t) (ratNum X t) w.1 = ratPoint (ratDen X t) (ratNum X t) z.1) :
    w.1 = z.1 := by
  obtain ⟨hi, hp⟩ := mem_product.mp hw
  have hj := (mem_product.mp hz).1
  obtain ⟨hs, hu⟩ := mem_Ico.mp (mem_filter.mp hp).1
  have hS : 0 < S := by omega
  have hB : 0 < 4*(X:ℝ)/S := by positivity
  have hk : 0 < K := Nat.cast_pos.mp (hB.trans_le hK)
  have hpos : 0 < P := zero_lt_one.trans_le hb.2.2.1
  have hQ : 2 ≤ Real.sqrt (4*(X:ℝ)) := by
    have h : (2:ℝ) ≤ (order X:ℝ) := by exact_mod_cast order_ge_two hx
    exact h.trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hnear := one_div_le_one_div_of_le (by positivity : 0 < P * 2)
    (mul_le_mul_of_nonneg_left hQ hpos.le)
  have hi' := (ratPoint_pick_dist hx hb hi).trans hnear
  have hj' := (ratPoint_pick_dist hx hb hj).trans hnear
  rw [he] at hi'
  have hdist : ‖t + sample X w.1 - (t + sample X z.1)‖ ≤ 1/P := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (ratPoint (ratDen X t) (ratNum X t) z.1) _).trans
    rw [norm_sub_rev _ (t + sample X z.1)]
    exact (add_le_add hi' hj').trans_eq (by ring)
  have hsmall : (w.2:ℝ) * ‖t + sample X w.1 - (t + sample X z.1)‖ ≤ 1/2 := by
    apply (mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg _)).trans
    rw [mul_one_div, div_le_iff₀ hpos]
    have hs1 : 1 ≤ (S:ℝ) := by exact_mod_cast hS
    have hu' : (w.2:ℝ) < 2*S := by exact_mod_cast hu
    nlinarith
  have hclose : ‖orbitLabel X t w - orbitLabel X t z‖ < 1/(K:ℝ) := cell_close hk hg
  rw [orbitLabel, orbitLabel, ← ht, ← smul_sub, rat_norm_nsmul hsmall] at hclose
  by_contra hne
  have hsep := hb.separated hi hj hne
  rw [dist_eq_norm] at hsep
  apply hclose.not_ge
  calc
    1/(K:ℝ) ≤ 1/(4*(X:ℝ)/S) := one_div_le_one_div_of_le hB hK
    _ = (S:ℝ)*(1/(4*(X:ℝ))) := by rw [one_div_div, mul_one_div]
    _ ≤ _ := mul_le_mul (Nat.cast_le.mpr hs) hsep (by positivity) (Nat.cast_nonneg _)

theorem rat_pick_collision (hx : 0 < X) (hb : Block ψ X δ t J V P)
    (hP : 4*(S:ℝ)^2 < P) (hK : 4*(X:ℝ)/S ≤ K)
    (hw : w ∈ table J S) (hz : z ∈ table J S) (hd : ¬ w.2 ∣ ratDen X t w.1)
    (he : ¬ z.2 ∣ ratDen X t z.1) (hne : w ≠ z) (hg : bin X K t w = bin X K t z)
    (h : ratImage (ratDen X t) (ratNum X t) w = ratImage (ratDen X t) (ratNum X t) z) :
    ratDen X t w.1 = ratDen X t z.1 ∧ w.2 ≠ z.2 ∧
      ∀ a ∈ band S, ∀ b ∈ band S, ratImage (ratDen X t) (ratNum X t) (w.1,a) =
        ratImage (ratDen X t) (ratNum X t) (z.1,b) → w.2 = a ∧ z.2 = b := by
  obtain ⟨hi,hp⟩ := mem_product.mp hw
  have hr := (mem_product.mp hz).2
  obtain ⟨hwi,_,_,hwc⟩ := rat_pick_spec hx t w.1
  obtain ⟨hzj,_,_,hzc⟩ := rat_pick_spec hx t z.1
  apply rat_nondiv_collision (ratDen_large hb hP hi) hwc hzj hzc hp hr hd he hne h
  intro ht
  exact rat_bin_inj hx hb hP hK hw hz ht hg (rat_nondiv_cancel hwi hwc hzj hzc
    (mem_filter.mp hp).2 (mem_filter.mp hr).2 hd he h ht)

end HXMS19.Sample
end

/- Goldbach19.SampleArc -/
section
namespace HXMS19.Sample

open AddCircle Finset

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

private theorem arc_lift_gap {x y : AddCircle (1:ℝ)} {D d : ℝ} (hd : 0 < D)
    (hx : 0 < addOrderOf x) (hxD : (addOrderOf x:ℝ) ≤ D)
    (hy : 0 < addOrderOf y) (hyD : (addOrderOf y:ℝ) ≤ D)
    (hp : 0 < d) (he : (d : AddCircle (1:ℝ)) = x - y) : 1 ≤ D^2 * d := by
  let q := addOrderOf x * addOrderOf y
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hx hy)
  have hu : (q:ℝ) ≤ D^2 := by
    unfold q
    rw [Nat.cast_mul, sq]
    exact mul_le_mul hxD hyD (Nat.cast_nonneg _) hd.le
  have hxq : q • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_mul_right _ _)
  have hyq : q • y = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_mul_left _ _)
  have hz : (((q:ℝ) * d : ℝ) : AddCircle (1:ℝ)) = 0 := by
    rw [← nsmul_eq_mul, AddCircle.coe_nsmul, he, smul_sub, hxq, hyq, sub_self]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu hp.le)
  by_contra! hlt
  have hm : (q:ℝ) * d ∈ Set.Ico (0:ℝ) 1 := ⟨(mul_pos hq hp).le, hlt⟩
  exact (mul_pos hq hp).ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico hm).mp hz)

theorem arc_count (U : Finset (AddCircle (1:ℝ))) (z : AddCircle (1:ℝ)) {D R : ℝ}
    (hd : 0 < D) (hr : 0 ≤ R)
    (h : ∀ x ∈ U, 0 < addOrderOf x ∧ (addOrderOf x:ℝ) ≤ D ∧ ‖x-z‖ ≤ R) :
    (U.card:ℝ) ≤ 1 + 2*R*D^2 := by
  let a (x : AddCircle (1:ℝ)) := Additive.offset (x - z)
  let t (x : AddCircle (1:ℝ)) := (a x + R) * D^2
  have ha (x) : (a x : AddCircle (1:ℝ)) = x - z := Additive.offset_coe _
  have bounds (x) (hx : x ∈ U) : 0 ≤ t x ∧ t x ≤ 2*R*D^2 := by
    have hb := abs_le.mp (show |a x| ≤ R from (Additive.offset_norm _).le.trans (h x hx).2.2)
    exact ⟨mul_nonneg (by linarith) (sq_nonneg D),
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg D)⟩
  have step (x) (hx : x ∈ U) (y) (hy : y ∈ U) (hlt : a x < a y) : ⌊t x⌋₊ < ⌊t y⌋₊ := by
    have hgap := arc_lift_gap hd (h y hy).1 (h y hy).2.1 (h x hx).1 (h x hx).2.1
      (sub_pos.mpr hlt) (by rw [AddCircle.coe_sub, ha, ha, sub_sub_sub_cancel_right])
    change ⌊t x⌋₊ + 1 ≤ ⌊t y⌋₊
    apply Nat.le_floor
    rw [Nat.cast_add, Nat.cast_one]
    have hf := Nat.floor_le (bounds x hx).1
    unfold t at hf ⊢
    linarith only [hf, hgap]
  calc
    _ ≤ ((range (⌊2*R*D^2⌋₊ + 1)).card:ℝ) := by
      apply Nat.cast_le.mpr
      apply card_le_card_of_injOn (fun x => ⌊t x⌋₊)
      · exact fun x hx => mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (bounds x hx).2))
      · intro x hx y hy he
        rcases lt_trichotomy (a x) (a y) with hlt | heq | hgt
        · exact ((step x hx y hy hlt).ne he).elim
        · exact sub_left_inj.mp (show x - z = y - z by rw [← ha, ← ha, heq])
        · exact ((step y hy x hx hgt).ne he.symm).elim
    _ ≤ _ := by
      rw [card_range, Nat.cast_add, Nat.cast_one]
      linarith only [Nat.floor_le (show 0 ≤ 2*R*D^2 by positivity)]

end HXMS19.Sample
end

/- Goldbach19.SamplePack -/
section
namespace HXMS19.Sample

open Collision Finset AddCircle
open scoped Classical

private theorem card_by_fibres {α β : Type} [DecidableEq β] {A : Finset α}
    {B : Finset β} {M : ℝ} (f : α → β) (hf : ∀ a ∈ A, f a ∈ B)
    (hm : ∀ b ∈ B, ((A.filter fun a => f a = b).card : ℝ) ≤ M) :
    (A.card : ℝ) ≤ B.card * M := by
  rw [card_eq_sum_card_fiberwise (s := A) (t := B) (f := f) (fun a ha => hf a ha),
    Nat.cast_sum]
  apply (sum_le_sum hm).trans_eq
  rw [sum_const, nsmul_eq_mul]

private def eqPairs {α β : Type} [DecidableEq β] (A : Finset α) (f : α → β) :=
  (A ×ˢ A).filter fun z => f z.1 = f z.2

private theorem mem_eqPairs {α β : Type} [DecidableEq β] {A : Finset α}
    {f : α → β} {z : α × α} :
    z ∈ eqPairs A f ↔ z.1 ∈ A ∧ z.2 ∈ A ∧ f z.1 = f z.2 := by
  rw [eqPairs, mem_filter, mem_product, and_assoc]

private theorem card_sq_le_pairs {α β : Type} [DecidableEq β] (A : Finset α) (f : α → β) :
    (A.card : ℝ)^2 ≤ (A.image f).card * ((eqPairs A f).card : ℝ) := by
  have hp : ((eqPairs A f).card : ℝ) =
      ∑ x ∈ A.image f, ((A.filter fun a => f a = x).card : ℝ)^2 := by
    rw [card_eq_sum_card_fiberwise (s := eqPairs A f) (t := A.image f)
      (f := fun z => f z.1) (fun z hz => mem_image_of_mem f (mem_eqPairs.mp hz).1),
      Nat.cast_sum]
    refine sum_congr rfl fun x _ => ?_
    have he : ((eqPairs A f).filter fun z => f z.1 = x) =
        (A.filter fun a => f a = x) ×ˢ (A.filter fun a => f a = x) := by
      ext z
      simp only [mem_filter, mem_eqPairs, mem_product]
      grind
    rw [he, card_product, Nat.cast_mul, sq]
  rw [hp, card_eq_sum_card_fiberwise (s := A) (t := A.image f) (f := f)
    (fun a ha => mem_image_of_mem f ha), Nat.cast_sum]
  exact sq_sum_le_card_mul_sum_sq

variable {J : Finset ℕ} {K S : ℕ} {I : Finset (ℕ × ℕ)} {g : ℕ × ℕ → ℕ}
  {q : ℕ → ℕ} {r : ℕ × ℕ → AddCircle (1:ℝ)} {T L : ℝ}

private theorem energy_le_pairs {M : ℝ} (hg : ∀ w ∈ I, g w < K)
    (hm : ∀ y ∈ range K, (((I.filter fun w => g w = y).image r).card : ℝ) ≤ M) :
    energy I g K ≤ M * ((eqPairs I (fun w => (g w, r w))).card : ℝ) := by
  rw [energy, card_eq_sum_card_fiberwise (s := eqPairs I (fun w => (g w, r w)))
    (t := range K) (f := fun z => g z.1)
    (fun z hz => mem_range.mpr (hg _ (mem_eqPairs.mp hz).1)), Nat.cast_sum, mul_sum]
  refine sum_le_sum fun y hy => ?_
  have he : ((eqPairs I (fun w => (g w, r w))).filter fun z => g z.1 = y) =
      eqPairs (I.filter fun w => g w = y) r := by
    ext z
    simp only [mem_filter, mem_eqPairs, Prod.mk.injEq]
    grind
  rw [he]
  exact (card_sq_le_pairs _ r).trans (mul_le_mul_of_nonneg_right (hm y hy) (Nat.cast_nonneg _))

def nondivRows (I : Finset (ℕ × ℕ)) (q : ℕ → ℕ) := I.filter fun w => ¬ w.2 ∣ q w.1

def divRows (I : Finset (ℕ × ℕ)) (q : ℕ → ℕ) := I.filter fun w => w.2 ∣ q w.1

def PackCollision (I : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℕ) (q : ℕ → ℕ)
    (r : ℕ × ℕ → AddCircle (1:ℝ)) (a b : ℕ × ℕ) : Prop :=
  a ∈ nondivRows I q ∧ b ∈ nondivRows I q ∧ a ≠ b ∧ g a = g b ∧ r a = r b

private theorem nondiv_pairs_le (hI : I ⊆ table J S)
    (hL : ∀ i ∈ J, ((J.filter fun j => q j = q i).card : ℝ) ≤ L)
    (heq : ∀ a b, PackCollision I g q r a b → q a.1 = q b.1)
    (hu : ∀ a b c d, PackCollision I g q r a b → PackCollision I g q r c d →
      a.1 = c.1 → b.1 = d.1 → a.2 = c.2 ∧ b.2 = d.2) :
    ((eqPairs (nondivRows I q) (fun w => (g w, r w))).card : ℝ) ≤
      I.card + J.card * L := by
  let P := eqPairs (nondivRows I q) (fun w => (g w, r w))
  let D := P.filter fun z => z.1 = z.2
  let O := P.filter fun z => z.1 ≠ z.2
  have hsplit : D.card + O.card = P.card :=
    card_filter_add_card_filter_not (s := P) (fun z => z.1 = z.2)
  have hd : D.card ≤ I.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro z hz
      exact (mem_filter.mp (mem_eqPairs.mp (mem_filter.mp hz).1).1).1
    · intro z hz u hu h
      exact Prod.ext h (((mem_filter.mp hz).2.symm.trans h).trans (mem_filter.mp hu).2)
  have hit (z : (ℕ × ℕ) × (ℕ × ℕ)) (hz : z ∈ O) : PackCollision I g q r z.1 z.2 := by
    obtain ⟨hp, hne⟩ := mem_filter.mp hz
    obtain ⟨ha, hb, h⟩ := mem_eqPairs.mp hp
    exact ⟨ha, hb, hne, congrArg Prod.fst h, congrArg Prod.snd h⟩
  have index (a : ℕ × ℕ) (ha : a ∈ nondivRows I q) : a.1 ∈ J :=
    (mem_product.mp (hI (mem_filter.mp ha).1)).1
  
  have ho : (O.card : ℝ) ≤ J.card * L := by
    apply card_by_fibres (fun z => z.1.1) (fun z hz => index _ (hit z hz).1)
    intro i hi
    refine le_trans (Nat.cast_le.mpr ?_) (hL i hi)
    apply card_le_card_of_injOn (fun z => z.2.1)
    · intro z hz
      obtain ⟨hz, hi'⟩ := mem_filter.mp hz
      have hc := hit z hz
      exact mem_filter.mpr ⟨index _ hc.2.1, (heq _ _ hc).symm.trans (congrArg q hi')⟩
    · intro z hz u hu' h
      obtain ⟨hz, hi'⟩ := mem_filter.mp hz
      obtain ⟨hu', hi''⟩ := mem_filter.mp hu'
      have hfst := hi'.trans hi''.symm
      obtain ⟨ha, hb⟩ := hu _ _ _ _ (hit z hz) (hit u hu') hfst h
      exact Prod.ext (Prod.ext hfst ha) (Prod.ext h hb)
  change (P.card : ℝ) ≤ _
  rw [← hsplit, Nat.cast_add]
  exact add_le_add (Nat.cast_le.mpr hd) ho

private theorem div_cell_le (hI : I ⊆ table J S) (hl : 0 ≤ L)
    (hL : ∀ i ∈ J, ((J.filter fun j => q j = q i).card : ℝ) ≤ L)
    (hd : ∀ a ∈ divRows I q, ∀ b ∈ divRows I q, r a = r b → a.2 = b.2 → q a.1 = q b.1)
    (y : ℕ) (hone : (((divRows I q).filter fun w => g w = y).image r).card ≤ 1) :
    n (divRows I q) g y ≤ (S:ℝ) * L := by
  let A := (divRows I q).filter fun w => g w = y
  have hA : A ⊆ table J S := (filter_subset _ _).trans ((filter_subset _ _).trans hI)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_band_le S)) hl)
  apply card_by_fibres (A := A) Prod.snd (fun w hw => (mem_product.mp (hA hw)).2)
  intro p _
  rcases (A.filter fun w => w.2 = p).eq_empty_or_nonempty with h | ⟨b, hb⟩
  · rw [h, card_empty, Nat.cast_zero]
    exact hl
  obtain ⟨hb, hbp⟩ := mem_filter.mp hb
  refine le_trans (Nat.cast_le.mpr ?_) (hL b.1 (mem_product.mp (hA hb)).1)
  apply card_le_card_of_injOn Prod.fst
  · intro a ha
    obtain ⟨ha, hap⟩ := mem_filter.mp ha
    have hr := card_le_one.mp hone _ (mem_image_of_mem r ha) _ (mem_image_of_mem r hb)
    exact mem_filter.mpr ⟨(mem_product.mp (hA ha)).1,
      hd a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hr (hap.trans hbp.symm)⟩
  · intro a ha c hc he
    exact Prod.ext he ((mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm)

private theorem div_total_le (hI : I ⊆ table J S)
    (htwo : ∀ i ∈ J, ((band S).filter fun p => p ∣ q i).card ≤ 2) :
    ((divRows I q).card : ℝ) ≤ (J.card:ℝ) * 2 := by
  apply card_by_fibres Prod.fst (fun w hw => (mem_product.mp (hI (mem_filter.mp hw).1)).1)
  intro i hi
  refine le_trans (Nat.cast_le.mpr ?_) (show (((band S).filter fun p => p ∣ q i).card : ℝ) ≤ 2
    by exact_mod_cast htwo i hi)
  apply card_le_card_of_injOn Prod.snd
  · intro a ha
    obtain ⟨ha, he⟩ := mem_filter.mp ha
    obtain ⟨ha, hd⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨(mem_product.mp (hI ha)).2, he ▸ hd⟩
  · intro a ha b hb he
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he

private theorem energy_le_cap {M : ℝ} (hg : ∀ w ∈ I, g w < K)
    (hm : ∀ y ∈ range K, n I g y ≤ M) : energy I g K ≤ M * I.card := by
  have hc : (I.card : ℝ) = ∑ y ∈ range K, n I g y := by
    rw [card_eq_sum_card_fiberwise (s := I) (t := range K) (f := g)
      (fun w hw => mem_range.mpr (hg _ hw)), Nat.cast_sum]
    rfl
  rw [hc, mul_sum]
  refine sum_le_sum fun y hy => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hm y hy) (Nat.cast_nonneg _)

private theorem energy_split (I : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℕ) (K : ℕ) (q : ℕ → ℕ) :
    energy I g K ≤ 2 * (energy (nondivRows I q) g K + energy (divRows I q) g K) := by
  unfold energy
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun y _ => ?_
  have hs : n (divRows I q) g y + n (nondivRows I q) g y = n I g y := by
    unfold n divRows nondivRows
    rw [filter_comm (fun w : ℕ × ℕ => w.2 ∣ q w.1),
      filter_comm (fun w : ℕ × ℕ => ¬ w.2 ∣ q w.1), ← Nat.cast_add,
      card_filter_add_card_filter_not]
  rw [← hs]
  nlinarith only [sq_nonneg (n (nondivRows I q) g y - n (divRows I q) g y)]

theorem energy_pack (q : ℕ → ℕ) (r : ℕ × ℕ → AddCircle (1:ℝ))
    (hI : I ⊆ table J S) (hg : ∀ w ∈ I, g w < K)
    (hT : 0 ≤ T) (hTS : T ≤ S) (hl : 0 ≤ L)
    (hL : ∀ i ∈ J, ((J.filter fun j => q j = q i).card : ℝ) ≤ L)
    (himages : ∀ y ∈ range K,
      ((((nondivRows I q).filter fun w => g w = y).image r).card : ℝ) ≤ 21*T)
    (hone : ∀ y ∈ range K, (((divRows I q).filter fun w => g w = y).image r).card ≤ 1)
    (hd : ∀ a ∈ divRows I q, ∀ b ∈ divRows I q, r a = r b → a.2 = b.2 → q a.1 = q b.1)
    (htwo : ∀ i ∈ J, ((band S).filter fun p => p ∣ q i).card ≤ 2)
    (heq : ∀ a b, PackCollision I g q r a b → q a.1 = q b.1)
    (hu : ∀ a b c d, PackCollision I g q r a b → PackCollision I g q r c d →
      a.1 = c.1 → b.1 = d.1 → a.2 = c.2 ∧ b.2 = d.2) :
    ∀ D ⊆ I, energy D g K ≤ 42*T*D.card + 46*(S:ℝ)*J.card*L := by
  intro D hD
  have hsub := hD.trans hI
  have hN : nondivRows D q ⊆ nondivRows I q := filter_subset_filter _ hD
  have hV : divRows D q ⊆ divRows I q := filter_subset_filter _ hD
  have liftHit (a b) (h : PackCollision D g q r a b) : PackCollision I g q r a b :=
    ⟨hN h.1, hN h.2.1, h.2.2⟩
  have hn : energy (nondivRows D q) g K ≤ 21*T*(D.card + J.card*L) := by
    refine (energy_le_pairs (r := r) (fun w hw => hg w (hD (mem_filter.mp hw).1))
      (fun y hy => le_trans ?_ (himages y hy))).trans ?_
    · exact Nat.cast_le.mpr (card_le_card (image_mono r (filter_subset_filter _ hN)))
    · exact mul_le_mul_of_nonneg_left (nondiv_pairs_le hsub hL
        (fun a b h => heq a b (liftHit a b h))
        (fun a b c d h k => hu a b c d (liftHit a b h) (liftHit c d k))) (by positivity)
  have hv : energy (divRows D q) g K ≤ (S:ℝ)*L*(J.card*2) := by
    refine le_trans (energy_le_cap (fun w hw => hg w (hD (mem_filter.mp hw).1)) ?_)
      (mul_le_mul_of_nonneg_left (div_total_le hsub htwo) (by positivity))
    intro y hy
    exact div_cell_le hsub hl hL (r := r) (fun a ha b hb => hd a (hV ha) b (hV hb)) y
      ((card_le_card (image_mono r (filter_subset_filter _ hV))).trans (hone y hy))
  apply (energy_split D g K q).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add hn hv) (by norm_num : (0:ℝ) ≤ 2)).trans
  linarith only [mul_le_mul_of_nonneg_right hTS (show 0 ≤ (J.card:ℝ)*L by positivity)]

end HXMS19.Sample
end

/- Goldbach19.SampleRatArc -/
section
namespace HXMS19.Sample

open AddCircle Finset Collision ArcChoice ExtendedModel
open scoped Classical

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {X K S : ℕ} {t : AddCircle (1:ℝ)} {J : Finset ℕ}
  {ψ : ℝ → ℝ} {δ V P D : ℝ} {w : ℕ × ℕ}

theorem ratImage_radius (hx : 0 < X) (hb : Block ψ X δ t J V P)
    (hK : 4*(X:ℝ)/S ≤ K) (hw : w ∈ table J S) :
    ‖ratImage (ratDen X t) (ratNum X t) w - center K (bin X K t w)‖ ≤
      5*(S:ℝ)/(2*P*Real.sqrt (4*(X:ℝ))) := by
  obtain ⟨hi,hp⟩ := mem_product.mp hw
  have hu := (mem_Ico.mp (mem_filter.mp hp).1).2
  have hs : 0 < S := by omega
  have hs' : 0 < (S:ℝ) := by positivity
  have hk : 0 < K := Nat.cast_pos.mp ((by positivity : 0 < 4*(X:ℝ)/S).trans_le hK)
  have hp' : 0 < P := zero_lt_one.trans_le hb.2.2.1
  have hQ : P ≤ Real.sqrt (4*(X:ℝ)) :=
    (ratDen_bounds hb hi).1.trans ((Nat.cast_le.mpr (rat_pick_spec hx t w.1).2.1).trans
      (Nat.floor_le (Real.sqrt_nonneg _)))
  have hscale : P * Real.sqrt (4*(X:ℝ)) ≤ (K:ℝ) * S := by
    apply (mul_le_mul_of_nonneg_right hQ (Real.sqrt_nonneg _)).trans
    rw [Real.mul_self_sqrt (by positivity)]
    exact (div_le_iff₀ hs').mp hK
  have hcell : 1/(2*(K:ℝ)) ≤ (S:ℝ)/(2*P*Real.sqrt (4*(X:ℝ))) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hscale]
  have hpt : ‖ratImage (ratDen X t) (ratNum X t) w - orbitLabel X t w‖ ≤
      2*(S:ℝ) * (1/(P*Real.sqrt (4*(X:ℝ)))) := by
    rw [norm_sub_rev, orbitLabel, ratImage, ← smul_sub]
    apply norm_nsmul_le.trans
    exact mul_le_mul (by exact_mod_cast hu.le) (ratPoint_pick_dist hx hb hi)
      (norm_nonneg _) (by positivity)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (orbitLabel X t w) _).trans
  exact (add_le_add hpt ((center_close hk _).trans hcell)).trans_eq (by ring)

theorem ratImage_card {I : Finset (ℕ × ℕ)} (hx : 0 < X) (hb : Block ψ X δ t J V P)
    (hK : 4*(X:ℝ)/S ≤ K) (hI : I ⊆ table J S) (hD : 0 < D)
    (hd : ∀ w ∈ I, 0 < addOrderOf (ratImage (ratDen X t) (ratNum X t) w) ∧
      (addOrderOf (ratImage (ratDen X t) (ratNum X t) w) : ℝ) ≤ D) (a : ℕ) :
    (((I.filter fun w => bin X K t w = a).image (ratImage (ratDen X t) (ratNum X t))).card : ℝ) ≤
      1 + 2 * (5*(S:ℝ)/(2*P*Real.sqrt (4*(X:ℝ)))) * D^2 := by
  have hp : 0 < P := zero_lt_one.trans_le hb.2.2.1
  apply arc_count _ (center K a) hD (by positivity)
  intro x h
  obtain ⟨w,hw,rfl⟩ := mem_image.mp h
  obtain ⟨hi,ha⟩ := mem_filter.mp hw
  rw [← ha]
  exact ⟨(hd w hi).1, (hd w hi).2, ratImage_radius hx hb hK (hI hi)⟩

theorem rat_nondiv_images (hx : 0 < X) (hb : Block ψ X δ t J V P)
    (hP : 4*(S:ℝ)^2 < P) (hK : 4*(X:ℝ)/S ≤ K) (hY : 4*X < S^6) (a : ℕ) :
    ((((nondivRows (table J S) (ratDen X t)).filter fun w => bin X K t w = a).image
      (ratImage (ratDen X t) (ratNum X t))).card : ℝ) ≤ 21*(P*S/Real.sqrt (4*(X:ℝ))) := by
  have hp : 0 < P := zero_lt_one.trans_le hb.2.2.1
  have hs : 0 < S := Nat.pos_of_ne_zero fun h => by simp [h] at hY
  have hQ : Real.sqrt (4*(X:ℝ)) < (S:ℝ)^3 := by
    rw [Real.sqrt_lt' (by positivity), ← pow_mul]
    exact_mod_cast hY
  have hT : 1 ≤ P*S/Real.sqrt (4*(X:ℝ)) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    apply hQ.le.trans
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (S:ℝ)]) (Nat.cast_nonneg _)
  refine (ratImage_card (D := 2*P) hx hb hK (filter_subset _ _) (by positivity) ?_ a).trans ?_
  · intro w hw
    obtain ⟨hw,hd⟩ := mem_filter.mp hw
    obtain ⟨hi,hw⟩ := mem_product.mp hw
    obtain ⟨hq,_,_,hc⟩ := rat_pick_spec hx t w.1
    rw [ratImage_order_of_not_dvd hq hc (mem_filter.mp hw).2 hd]
    exact ⟨hq, (ratDen_bounds hb hi).2.le⟩
  calc
    _ = 1 + 20*(P*S/Real.sqrt (4*(X:ℝ))) := by field_simp; ring
    _ ≤ _ := by linarith only [hT]

theorem rat_div_image (hx : 0 < X) (hb : Block ψ X δ t J V P)
    (hS : 20 < S) (hK : 4*(X:ℝ)/S ≤ K) (hPQ : P ≤ Real.sqrt (4*(X:ℝ))) (a : ℕ) :
    (((divRows (table J S) (ratDen X t)).filter fun w => bin X K t w = a).image
      (ratImage (ratDen X t) (ratNum X t))).card ≤ 1 := by
  have hp : 0 < P := zero_lt_one.trans_le hb.2.2.1
  have hs : 0 < S := by omega
  apply Nat.le_of_lt_succ
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_succ, Nat.cast_one]
  refine (ratImage_card (D := 2*P/S) hx hb hK (filter_subset _ _) (by positivity) ?_ a).trans_lt ?_
  · intro w hw
    obtain ⟨hw,hd⟩ := mem_filter.mp hw
    obtain ⟨hi,hw⟩ := mem_product.mp hw
    obtain ⟨hu,hw⟩ := mem_filter.mp hw
    obtain ⟨hq,_,_,hc⟩ := rat_pick_spec hx t w.1
    rw [ratImage_order_of_dvd hq hc hw.pos hd]
    refine ⟨Nat.div_pos (Nat.le_of_dvd hq hd) hw.pos, ?_⟩
    rw [Nat.cast_div hd (by exact_mod_cast hw.ne_zero : (w.2:ℝ) ≠ 0)]
    exact div_le_div₀ (by positivity) (ratDen_bounds hb hi).2.le (by positivity)
      (Nat.cast_le.mpr (mem_Ico.mp hu).1)
  calc
    _ = 1 + 20*P/(S*Real.sqrt (4*(X:ℝ))) := by field_simp; ring
    _ < 1 + 1 := by
      have ht : 20*P < S*Real.sqrt (4*(X:ℝ)) :=
        (mul_lt_mul_of_pos_right (by exact_mod_cast hS : (20:ℝ) < S) hp).trans_le
          (mul_le_mul_of_nonneg_left hPQ (Nat.cast_nonneg _))
      exact add_lt_add_right ((div_lt_one (by positivity)).mpr ht) _

end HXMS19.Sample
end

/- Goldbach19.SamplePackGrid -/
section
namespace HXMS19.Sample

open ArcChoice ExtendedModel Collision Finset AddCircle
open scoped Classical

variable {X K S : ℕ} {t : AddCircle (1:ℝ)} {J : Finset ℕ}
  {ψ : ℝ → ℝ} {δ V P : ℝ}

theorem energy_pack_grid (hx : 0 < X) (hb : Block ψ X δ t J V P)
    (hc : Critical X δ t J V P) (hP : 4*(S:ℝ)^2 < P) (hK : 4*(X:ℝ)/S ≤ K)
    (hY : 4*X < S^6)
    (himages : ∀ y ∈ range K,
      ((((nondivRows (table J S) (ratDen X t)).filter fun w => bin X K t w = y).image
        (ratImage (ratDen X t) (ratNum X t))).card : ℝ) ≤ 21*(P*S/Real.sqrt (4*(X:ℝ))))
    (hone : ∀ y ∈ range K,
      (((divRows (table J S) (ratDen X t)).filter fun w => bin X K t w = y).image
        (ratImage (ratDen X t) (ratNum X t))).card ≤ 1) :
    ∀ I ⊆ table J S, energy I (bin X K t) K ≤
      42*(P*S/Real.sqrt (4*(X:ℝ)))*I.card +
        46*(S:ℝ)*J.card*(2*(X:ℝ)^(δ/4)*Real.sqrt (4*(X:ℝ))^3/V^2) := by
  have hs : 0 < S := Nat.pos_of_ne_zero fun h => by simp [h] at hY
  have hk : 0 < K := Nat.cast_pos.mp ((by positivity : 0 < 4*(X:ℝ)/S).trans_le hK)
  have hp : 0 < P := zero_lt_one.trans_le hb.2.2.1
  have hv : 0 < V := hb.2.1
  have hQ : order X < S^3 := by
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_pow]
    apply (Nat.floor_le (Real.sqrt_nonneg (4*(X:ℝ)))).trans_lt
    rw [Real.sqrt_lt' (by positivity), ← pow_mul]
    exact_mod_cast hY
  let q := ratDen X t
  let r := ratImage q (ratNum X t)
  have hit (a b) (h : PackCollision (table J S) (bin X K t) q r a b) :=
    rat_pick_collision hx hb hP hK (w := a) (z := b)
      (mem_filter.mp h.1).1 (mem_filter.mp h.2.1).1
      (mem_filter.mp h.1).2 (mem_filter.mp h.2.1).2 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  refine energy_pack (g := bin X K t) q r (Subset.refl _)
    (fun w _ => cell_lt hk (orbitLabel X t w)) (by positivity) ?_ (by positivity) ?_
    himages hone ?_ ?_ (fun a b h => (hit a b h).1) ?_
  · rw [div_le_iff₀ (by positivity), mul_comm P]
    exact mul_le_mul_of_nonneg_left (hc.height_count hx hb).1 (Nat.cast_nonneg _)
  · intro i _
    exact (le_div_iff₀ (pow_pos hv 2)).mpr (hc.at_denom hx (q i))
  · intro a ha b hb' he ht
    obtain ⟨ha, hda⟩ := mem_filter.mp ha
    obtain ⟨_, hdb⟩ := mem_filter.mp hb'
    have hprime : a.2.Prime := (mem_filter.mp (mem_product.mp ha).2).2
    obtain ⟨ha0, _, _, hac⟩ := rat_pick_spec hx t a.1
    obtain ⟨hb0, _, _, hbc⟩ := rat_pick_spec hx t b.1
    exact rat_div_den_eq ha0 hac hb0 hbc hprime.pos hda hdb he ht
  · intro i _
    obtain ⟨hi, hi', _⟩ := rat_pick_spec hx t i
    exact rat_band_dvd_card_two hi hi' hQ
  · intro a b c d hab hcd hac hbd
    have hc' := (mem_product.mp (mem_filter.mp hcd.1).1).2
    have hd' := (mem_product.mp (mem_filter.mp hcd.2.1).1).2
    apply (hit a b hab).2.2 c.2 hc' d.2 hd'
    rw [hac, hbd]
    exact hcd.2.2.2.2

end HXMS19.Sample
end
