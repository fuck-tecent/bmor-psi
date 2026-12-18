import Conjectures.Erdos.P100.Part001

namespace Diameter100
namespace Overlap
variable {α β : Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def column (X : Finset α) (F : α → Finset β) (b : β) : Finset α := by
  classical exact X.filter fun a => b ∈ F a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_column {X : Finset α} {F : α → Finset β} {b : β} {a : α} :
    a ∈ column X F b ↔ a ∈ X ∧ b ∈ F a := by classical exact Finset.mem_filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_column (X : Finset α) (Y : Finset β) (F : α → Finset β)
    (h : ∀ a ∈ X, F a ⊆ Y) :
    (∑ b ∈ Y, ((column X F b).card : ℝ)) = ∑ a ∈ X, ((F a).card : ℝ) := by
  classical
  calc
    _ = ∑ b ∈ Y, ∑ a ∈ X, if b ∈ F a then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      exact (Finset.sum_boole _ _).symm
    _ = ∑ a ∈ X, ∑ b ∈ Y, if b ∈ F a then (1 : ℝ) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      have he : Y.filter (fun b => b ∈ F a) = F a := by
        ext b
        exact Finset.mem_filter.trans ⟨And.right, fun hb => ⟨h a ha hb, hb⟩⟩
      rw [Finset.sum_boole, he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def weak [DecidableEq β] (X : Finset α) (F : α → Finset β) (h : ℝ) :
    Finset (α × α) := (X ×ˢ X).filter (fun q => ((F q.1 ∩ F q.2).card : ℝ) < h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weak_total [DecidableEq β] (X : Finset α) (Y : Finset β) (F : α → Finset β)
    (h : ℝ) (hh : 0 ≤ h) (hF : ∀ a ∈ X, F a ⊆ Y) :
    (∑ b ∈ Y, ((weak (column X F b) F h).card : ℝ)) ≤ (X.card : ℝ) ^ 2 * h := by
  classical
  let W := weak X F h
  let D := fun q : α × α => F q.1 ∩ F q.2
  have he (b : β) : weak (column X F b) F h = column W D b := by
    ext q
    simp only [weak, W, D, mem_column, Finset.mem_filter, Finset.mem_product, Finset.mem_inter]
    tauto
  have hW : W ⊆ X ×ˢ X := Finset.filter_subset _ _
  have hc : (W.card : ℝ) ≤ (X.card : ℝ) ^ 2 := by
    have := Finset.card_le_card hW
    rw [Finset.card_product, ← pow_two] at this
    exact_mod_cast this
  have hD : ∀ q ∈ W, D q ⊆ Y := fun q hq => Finset.inter_subset_left.trans
    (hF _ (Finset.mem_product.mp (hW hq)).1)
  simp_rw [he]
  rw [sum_column W Y D hD]
  calc
    _ ≤ ∑ _q ∈ W, h := Finset.sum_le_sum (fun _ hq => (Finset.mem_filter.mp hq).2.le)
    _ = (W.card : ℝ) * h := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem select_column [DecidableEq β] (X : Finset α) (Y : Finset β) (F : α → Finset β)
    (hF : ∀ a ∈ X, F a ⊆ Y) (w h : ℝ) (hw : 0 < w) (hh : 0 ≤ h)
    (hbudget : (Y.card : ℝ) * w + (16 / w) * ((X.card : ℝ) ^ 2 * h) <
      ∑ a ∈ X, ((F a).card : ℝ)) :
    ∃ b ∈ Y, w ≤ ((column X F b).card : ℝ) ∧
      16 * ((weak (column X F b) F h).card : ℝ) ≤ ((column X F b).card : ℝ) ^ 2 := by
  have hsum := weak_total X Y F h hh hF
  have h₁ : (∑ b ∈ Y, (w + (16 / w) * ((weak (column X F b) F h).card : ℝ))) <
      ∑ b ∈ Y, ((column X F b).card : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, sum_column X Y F hF]
    refine lt_of_le_of_lt ?_ hbudget
    gcongr
  obtain ⟨b, hb, he⟩ := Finset.exists_lt_of_sum_lt h₁
  have hbnd : 0 ≤ 16 / w * ((weak (column X F b) F h).card : ℝ) := by positivity
  have hl : w ≤ ((column X F b).card : ℝ) := by linarith
  refine ⟨b, hb, hl, ?_⟩
  calc
    _ ≤ ((column X F b).card : ℝ) * w := (div_le_iff₀ hw).mp (by rw [← div_mul_eq_mul_div]; linarith)
    _ ≤ _ := by rw [pow_two]; gcongr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def neighborhood [DecidableEq β] (X : Finset α) (F : α → Finset β)
    (h : ℝ) (a : α) : Finset α := X.filter fun i => h ≤ ((F a ∩ F i).card : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prune_column [DecidableEq α] [DecidableEq β] (P : Finset α) (F : α → Finset β) (h : ℝ)
    (hP : P.Nonempty) (hb : 16 * ((weak P F h).card : ℝ) ≤ (P.card : ℝ) ^ 2) :
    ∃ S ⊆ P, P.card ≤ 2 * S.card ∧ ∀ a ∈ S, ∀ b ∈ S,
      P.card ≤ 2 * (neighborhood P F h a ∩ neighborhood P F h b).card := by
  classical
  let d (a : α) := ((P.filter fun i => ((F a ∩ F i).card : ℝ) < h).card : ℝ)
  let bad (a : α) := P.filter fun i => ((F a ∩ F i).card : ℝ) < h
  have hd : ∑ a ∈ P, d a = (weak P F h).card := by
    let W := weak P F h
    have hm : ∀ q ∈ W, q.1 ∈ P := fun _ hq => (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
    have he (a : α) (ha : a ∈ P) : ((W.filter fun q => q.1 = a).image Prod.snd) = bad a := by
      ext x
      simp only [W, weak, bad, Finset.mem_product, Finset.mem_image, Finset.mem_filter, Prod.exists]
      grind
    change _ = (W.card : ℝ)
    rw [Finset.card_eq_sum_card_fiberwise hm, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have hi : Set.InjOn Prod.snd (↑(W.filter fun q => q.1 = a) : Set (α × α)) :=
      fun p hp q hq hh => Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) hh
    rw [← Finset.card_image_of_injOn hi, he a ha]
  let S := P.filter fun a => d a ≤ (P.card : ℝ) / 4
  have hpos : 0 < (P.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hP
  have hs : P.card ≤ 2 * S.card := by
    apply Nearest.good_population _ _ _ (by positivity) (fun _ _ => Nat.cast_nonneg _)
    rw [hd]
    nlinarith only [hb, Nat.cast_nonneg (α := ℝ) (weak P F h).card]
  refine ⟨S, Finset.filter_subset _ _, hs, ?_⟩
  intro a ha b hbp
  let N := neighborhood P F h a ∩ neighborhood P F h b
  have he : P ⊆ N ∪ (bad a ∪ bad b) := by
    intro i hi
    by_cases hx : ((F a ∩ F i).card : ℝ) < h
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hx⟩))
    by_cases hy : ((F b ∩ F i).card : ℝ) < h
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hy⟩))
    exact Finset.mem_union_left _ (Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨hi, le_of_not_gt hx⟩, Finset.mem_filter.mpr ⟨hi, le_of_not_gt hy⟩⟩)
  have hc := (Finset.card_le_card he).trans (Finset.card_union_le _ _)
  have hn := Finset.card_union_le (bad a) (bad b)
  have hnat : P.card ≤ N.card + (bad a).card + (bad b).card := by omega
  have hreal : (P.card : ℝ) ≤ N.card + d a + d b := by
    change (P.card : ℝ) ≤ N.card + ((bad a).card : ℝ) + (bad b).card
    exact_mod_cast hnat
  change P.card ≤ 2 * N.card
  have h' : (P.card : ℝ) ≤ 2 * N.card := by
    linarith only [hreal, (show d a ≤ (P.card : ℝ) / 4 from (Finset.mem_filter.mp ha).2),
      (show d b ≤ (P.card : ℝ) / 4 from (Finset.mem_filter.mp hbp).2)]
  exact_mod_cast h'
open scoped Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem quotient_count {G : Type*} [Group G] [DecidableEq G] [DecidableEq β]
    (P S T : Finset G) (F : G → Finset β) (h q : ℝ) (hs : S ⊆ P)
    (hc : ∀ a ∈ S, ∀ b ∈ S, q ≤ ((neighborhood P F h a ∩ neighborhood P F h b).card : ℝ))
    (ht : ∀ a ∈ P, ∀ b ∈ neighborhood P F h a, a / b ∈ T) :
    ((S / S).card : ℝ) * q ≤ (T.card : ℝ) ^ 2 := by
  classical
  let U := T ×ˢ T
  let D := S / S
  let B := fun g => U.filter fun p => p.1 / p.2 = g
  have hb : ∀ g ∈ D, q ≤ ((B g).card : ℝ) := by
    intro g hg
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_div.mp hg
    let N := neighborhood P F h a ∩ neighborhood P F h b
    let f (c : G) := (a / c, b / c)
    have hi : Function.Injective f := fun _ _ hh =>
      div_right_inj.mp (congrArg Prod.fst hh)
    have hsub : N.image f ⊆ B (a / b) := by
      intro p hp
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨ha', hb'⟩ := Finset.mem_inter.mp hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht a (hs ha) c ha', ht b (hs hb) c hb'⟩, ?_⟩
      change (a / c) / (b / c) = a / b
      simp [div_eq_mul_inv, mul_assoc]
    have hl := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hi] at hl
    exact (hc a ha b hb).trans (Nat.cast_le.mpr hl)
  have he := Finset.sum_card_fiberwise_eq_card_filter U D (fun p => p.1 / p.2)
  have hle : ∑ g ∈ D, (B g).card ≤ U.card := he.le.trans (Finset.card_le_card (Finset.filter_subset _ _))
  calc
    _ = ∑ _g ∈ D, q := by simp [D]
    _ ≤ ∑ g ∈ D, ((B g).card : ℝ) := Finset.sum_le_sum hb
    _ ≤ (U.card : ℝ) := by exact_mod_cast hle
    _ = _ := by simp only [U, Finset.card_product, Nat.cast_mul, pow_two]
end Overlap
end Diameter100
namespace Diameter100.Overlap
open scoped Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_quotients_of_total {G β : Type*} [Group G] [DecidableEq G] [DecidableEq β]
    (X T : Finset G) (Y : Finset β) (F : G → Finset β) {s K : ℝ}
    (hs : 0 < s) (hK : 1 ≤ K) (hX : (X.card : ℝ) ≤ K * s) (hY : (Y.card : ℝ) ≤ K * s)
    (hl : (s / K) ^ 2 ≤ ∑ a ∈ X, ((F a).card : ℝ)) (hF : ∀ a ∈ X, F a ⊆ Y)
    (hT : ∀ a ∈ X, ∀ b ∈ X, s / (256 * K ^ 7) ≤ ((F a ∩ F b).card : ℝ) → a / b ∈ T) :
    ∃ S ⊆ X, s / (8 * K ^ 3) ≤ (S.card : ℝ) ∧
      ((S / S).card : ℝ) * (s / (8 * K ^ 3)) ≤ (T.card : ℝ) ^ 2 := by
  let w := s / (4 * K ^ 3)
  let h := s / (256 * K ^ 7)
  have hw : 0 < w := by unfold w; positivity
  have hh : 0 < h := by unfold h; positivity
  have hbudget : (Y.card : ℝ) * w + (16 / w) * ((X.card : ℝ) ^ 2 * h) <
      ∑ a ∈ X, ((F a).card : ℝ) := by
    calc
      _ ≤ (K * s) * w + (16 / w) * ((K * s) ^ 2 * h) := by gcongr
      _ = (s / K) ^ 2 / 2 := by unfold w h; field_simp; ring
      _ < (s / K) ^ 2 := by
        have hp : 0 < (s / K) ^ 2 := by positivity
        linarith
      _ ≤ _ := hl
  obtain ⟨b, _, hP, hbad⟩ := select_column X Y F hF w h hw hh.le hbudget
  let P := column X F b
  have hPX : P ⊆ X := fun _ ha => (mem_column.mp ha).1
  have hn : P.Nonempty := Finset.card_pos.mp (by exact_mod_cast hw.trans_le hP)
  obtain ⟨S, hS, hcard, hint⟩ := prune_column P F h hn hbad
  have he : s / (8 * K ^ 3) = w / 2 := by unfold w; ring
  rw [he]
  have hcard' : (P.card : ℝ) ≤ 2 * S.card := by exact_mod_cast hcard
  refine ⟨S, hS.trans hPX, by linarith only [hP, hcard'], ?_⟩
  apply quotient_count P S T F h _ hS
  · intro a ha b hb
    have hn : (P.card : ℝ) ≤ 2 * ((neighborhood P F h a ∩ neighborhood P F h b).card : ℝ) := by
      exact_mod_cast hint a ha b hb
    linarith only [hn, hP]
  · intro a ha b hb
    obtain ⟨hb, hbig⟩ := Finset.mem_filter.mp hb
    exact hT a (hPX ha) b (hPX hb) hbig
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_quotients {G β : Type*} [Group G] [DecidableEq G] [DecidableEq β]
    (X T : Finset G) (Y : Finset β) (F : G → Finset β) {s K : ℝ}
    (hs : 0 < s) (hK : 1 ≤ K) (hX : (X.card : ℝ) ≤ K * s) (hY : (Y.card : ℝ) ≤ K * s)
    (hl : s / K ≤ X.card) (hF : ∀ a ∈ X, F a ⊆ Y ∧ s / K ≤ (F a).card)
    (hT : ∀ a ∈ X, ∀ b ∈ X, s / (256 * K ^ 7) ≤ ((F a ∩ F b).card : ℝ) → a / b ∈ T) :
    ∃ S ⊆ X, s / (8 * K ^ 3) ≤ (S.card : ℝ) ∧
      ((S / S).card : ℝ) * (s / (8 * K ^ 3)) ≤ (T.card : ℝ) ^ 2 := by
  apply small_quotients_of_total X T Y F hs hK hX hY _ (fun a ha => (hF a ha).1) hT
  calc
    _ ≤ (X.card : ℝ) * (s / K) := by rw [pow_two]; gcongr
    _ = ∑ _a ∈ X, s / K := by simp
    _ ≤ _ := Finset.sum_le_sum (fun _ ha => (hF _ ha).2)
end Diameter100.Overlap
namespace Diameter100
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Direct where
  angle : Circle
  offset : ℂ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
protected theorem Direct.ext {a b : Direct} (hangle : a.angle = b.angle) (hoffset : a.offset = b.offset) : a = b := by
  cases a
  cases b
  cases hangle
  cases hoffset
  rfl
namespace Direct
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev instDecidableEq : DecidableEq Direct := Classical.decEq _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev instOne : One Direct := ⟨⟨1, 0⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev instMul : Mul Direct := ⟨fun g h => ⟨g.angle * h.angle,
    (g.angle : ℂ) * h.offset + g.offset⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev instInv : Inv Direct := ⟨fun g => ⟨g.angle⁻¹, -(g.angle⁻¹ : Circle) * g.offset⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mul_angle (g h : Direct) : letI := instOne; letI := instMul; letI := instInv; (g * h).angle = g.angle * h.angle := letI := instOne; letI := instMul; letI := instInv; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mul_offset (g h : Direct) : letI := instOne; letI := instMul; letI := instInv;
    (g * h).offset = (g.angle : ℂ) * h.offset + g.offset := letI := instOne; letI := instMul; letI := instInv; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inv_angle (g : Direct) : letI := instOne; letI := instMul; letI := instInv; g⁻¹.angle = g.angle⁻¹ := letI := instOne; letI := instMul; letI := instInv; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inv_offset (g : Direct) : letI := instOne; letI := instMul; letI := instInv; g⁻¹.offset = -(g.angle⁻¹ : Circle) * g.offset := letI := instOne; letI := instMul; letI := instInv; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_angle : letI := instOne; letI := instMul; letI := instInv; (1 : Direct).angle = 1 := letI := instOne; letI := instMul; letI := instInv; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_offset : letI := instOne; letI := instMul; letI := instInv; (1 : Direct).offset = 0 := letI := instOne; letI := instMul; letI := instInv; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev instGroup : letI := instOne; letI := instMul; letI := instInv; Group Direct := letI := instOne; letI := instMul; letI := instInv; Group.ofLeftAxioms (by
  intro a b c
  apply Direct.ext
  · simp [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset, mul_assoc]
  · simp [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset, mul_add, mul_assoc, add_assoc]) (by
  intro a
  apply Direct.ext <;> simp [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset]) (by
  intro a
  apply Direct.ext <;> simp [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def act (g : Direct) (x : ℂ) : ℂ := (g.angle : ℂ) * x + g.offset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem act_mul (g h : Direct) (x : ℂ) : letI := instGroup; letI := instDecidableEq; (g * h).act x = g.act (h.act x) := letI := instGroup; letI := instDecidableEq; by
  unfold act
  simp [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset, mul_add, mul_assoc, add_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem act_div (g h : Direct) (x : ℂ) : letI := instGroup; letI := instDecidableEq; (g / h).act (h.act x) = g.act x := letI := instGroup; letI := instDecidableEq; by
  rw [← act_mul, div_mul_cancel]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem act_inj (g : Direct) : Function.Injective g.act := by
  intro x y he
  exact mul_left_cancel₀ (Circle.coe_ne_zero _) (add_right_cancel he)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pair (g : Direct) : Motion := (g.angle, g.offset)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def dom (X Y : Finset Plane) (g : Direct) : Finset Plane :=
  X.filter (fun x => planeIso (g.act (planeIso.symm x)) ∈ Y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_dom {X Y : Finset Plane} {g : Direct} {x : Plane} :
    x ∈ dom X Y g ↔ x ∈ X ∧ planeIso (g.act (planeIso.symm x)) ∈ Y := Finset.mem_filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dom_card (X Y : Finset Plane) (g : Direct) :
    (dom X Y g).card = (carried (X ×ˢ Y) false g.pair).card := by
  classical
  let f (x : Plane) : Label := (x, planeIso (g.act (planeIso.symm x)))
  have hi : Function.Injective f := fun _ _ he => congrArg Prod.fst he
  have he : (dom X Y g).image f = carried (X ×ˢ Y) false g.pair := by
    ext a
    constructor
    · intro ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨h₁, h₂⟩ := mem_dom.mp hx
      exact mem_carried.mpr ⟨Finset.mem_product.mpr ⟨h₁, h₂⟩,
        by simp [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset, Carries, pair, flip, f, src, tgt, act]⟩
    · intro ha
      obtain ⟨ha, hg⟩ := mem_carried.mp ha
      have h : planeIso (g.act (planeIso.symm a.1)) = a.2 := by
        apply planeIso.symm.injective
        simpa only [LinearIsometryEquiv.symm_apply_apply] using (show g.act (planeIso.symm a.1) =
          planeIso.symm a.2 from hg)
      refine Finset.mem_image.mpr ⟨a.1, mem_dom.mpr ⟨(Finset.mem_product.mp ha).1, ?_⟩, Prod.ext rfl h⟩
      rw [h]
      exact (Finset.mem_product.mp ha).2
  rw [← he, Finset.card_image_of_injective _ hi]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem common_domains (X Y : Finset Plane) (g h : Direct) : letI := instGroup; letI := instDecidableEq;
    (dom X Y g ∩ dom X Y h).card ≤ (dom Y Y (g / h)).card := letI := instGroup; letI := instDecidableEq; by
  classical
  let f := fun x : Plane => planeIso (h.act (planeIso.symm x))
  have hi : Function.Injective f := planeIso.injective.comp (h.act_inj.comp planeIso.symm.injective)
  apply Finset.card_le_card_of_injOn f _ hi.injOn
  intro x hx
  obtain ⟨hg, hh⟩ := Finset.mem_inter.mp hx
  refine mem_dom.mpr ⟨(mem_dom.mp hh).2, ?_⟩
  simp only [f, LinearIsometryEquiv.symm_apply_apply, act_div]
  exact (mem_dom.mp hg).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def list (Y : Finset Plane) (h : ℝ) : letI := instGroup; letI := instDecidableEq; Finset Direct := letI := instGroup; letI := instDecidableEq;
  (motionList (Y ×ˢ Y) false h).image fun g => ⟨g.1, g.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_list {g : Direct} {Y : Finset Plane} {h : ℝ} (hh : 2 ≤ h) : letI := instGroup; letI := instDecidableEq;
    g ∈ list Y h ↔ h ≤ ((dom Y Y g).card : ℝ) := letI := instGroup; letI := instDecidableEq; by
  rw [dom_card, ← mem_motionList hh]
  constructor
  · intro hg
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hg
    rwa [← he, show (⟨p.1, p.2⟩ : Direct).pair = p from rfl]
  · exact fun h => Finset.mem_image.mpr ⟨_, h, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem list_card (Y : Finset Plane) (h : ℝ) : letI := instGroup; letI := instDecidableEq;
    (list Y h).card = (motionList (Y ×ˢ Y) false h).card := letI := instGroup; letI := instDecidableEq;
  Finset.card_image_of_injective _ (fun _ _ he => congrArg pair he)
open scoped Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem select_motions (X Y : Finset Plane) (I : Finset Direct) {s K : ℝ}
    (hK : 1 ≤ K) (hs : letI := instGroup; letI := instDecidableEq; 512 * K ^ 7 ≤ s) (hi : letI := instGroup; letI := instDecidableEq; s / K ≤ I.card)
    (hu : letI := instGroup; letI := instDecidableEq; (I.card : ℝ) ≤ K * s) (hx : letI := instGroup; letI := instDecidableEq; (X.card : ℝ) ≤ K * s) (hy : letI := instGroup; letI := instDecidableEq; (Y.card : ℝ) ≤ K * s)
    (hm : letI := instGroup; letI := instDecidableEq; ∀ g ∈ I, s / K ≤ (dom X Y g).card) : letI := instGroup; letI := instDecidableEq;
    ∃ J ⊆ I, s / (8 * K ^ 3) ≤ (J.card : ℝ) ∧ ((J / J).card : ℝ) ≤
      8 * (21632 * 256 ^ 3) ^ 2 * K ^ 53 * s := letI := instGroup; letI := instDecidableEq; by
  let h := s / (256 * K ^ 7)
  have h₂ : 2 ≤ h := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hs
  obtain ⟨J, hJ, hl, hb⟩ := Overlap.small_quotients I (list Y h) X (dom X Y)
    (s := s) (K := K) hs' hK hu hx hi (fun g hg => ⟨Finset.filter_subset _ _, hm g hg⟩)
    (fun g _ h' _ hc => (mem_list h₂).mpr (hc.trans (Nat.cast_le.mpr (common_domains X Y g h'))))
  have ht : ((list Y h).card : ℝ) ≤ 21632 * 256 ^ 3 * K ^ 25 * s := by
    have h := motionList_bound (A := Y) (S := Y ×ˢ Y) (by rfl) false h₂
    rw [← list_card] at h
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (s / (256 * K ^ 7)) ^ 3)
    calc
      _ ≤ 21632 * (Y.card : ℝ) ^ 4 := h
      _ ≤ 21632 * (K * s) ^ 4 := by gcongr
      _ = _ := by field_simp
  refine ⟨J, hJ, hl, ?_⟩
  apply le_of_mul_le_mul_right _ (by positivity : 0 < s / (8 * K ^ 3))
  calc
    _ ≤ ((list Y h).card : ℝ) ^ 2 := hb
    _ ≤ (21632 * 256 ^ 3 * K ^ 25 * s) ^ 2 := by gcongr
    _ = _ := by field_simp
end Direct
end Diameter100
namespace Diameter100.Popular
open scoped Pointwise
variable {G : Type*} [Group G] [DecidableEq G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def hits (J : Finset G) (t : G) : Finset G :=
  J.filter fun z => z * t ∈ J
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def factors (J : Finset G) (h : ℝ) : Finset G :=
  (J⁻¹ * J).filter fun t => h ≤ ((hits J t).card : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_factors {J : Finset G} {t : G} {h : ℝ} (hh : 0 < h) :
    t ∈ factors J h ↔ h ≤ ((hits J t).card : ℝ) := by
  constructor
  · exact fun ht => (Finset.mem_filter.mp ht).2
  · intro ht
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (hits J t).card by exact_mod_cast hh.trans_le ht)
    obtain ⟨hz, hzt⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_mul.mpr ⟨z⁻¹, Finset.inv_mem_inv hz, z * t, hzt, by simp⟩, ht⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hits_inv (J : Finset G) (t : G) : (hits J t⁻¹).card = (hits J t).card := by
  have aux (u : G) : (hits J u).card ≤ (hits J u⁻¹).card := by
    apply Finset.card_le_card_of_injOn (fun z => z * u) _ (fun _ _ _ _ h => mul_right_cancel h)
    intro z hz
    obtain ⟨hz, hzu⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hzu, by simpa⟩
  exact le_antisymm (by simpa [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset] using aux t⁻¹) (aux t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inv_factors (J : Finset G) {h : ℝ} (hh : 0 < h) :
    (factors J h)⁻¹ = factors J h := by
  ext t
  simp only [Finset.mem_inv', mem_factors hh, hits_inv]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem expand (J T B : Finset G) {h : ℝ} (ht : ∀ t ∈ T, h ≤ ((hits J t).card : ℝ)) :
    ((J * (T * B)).card : ℝ) * h ≤ ((J / J).card : ℝ) * (J * B).card := by
  let D := J * (T * B)
  let U := (J / J) ×ˢ (J * B)
  let F := fun g => U.filter fun p => p.1 * p.2 = g
  have hf : ∀ x ∈ D, h ≤ ((F x).card : ℝ) := by
    intro x hx
    obtain ⟨a, ha, y, hy, rfl⟩ := Finset.mem_mul.mp hx
    obtain ⟨t, ht', b, hb, rfl⟩ := Finset.mem_mul.mp hy
    let f (z : G) := (a / z, z * t * b)
    have hi : Function.Injective f := fun _ _ hh => div_right_inj.mp (congrArg Prod.fst hh)
    apply (ht _ ht').trans
    apply Nat.cast_le.mpr
    apply Finset.card_le_card_of_injOn f _ hi.injOn
    intro z hz
    obtain ⟨hz, hzt⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.div_mem_div ha hz,
      Finset.mul_mem_mul hzt hb⟩, by simp [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset, f, div_eq_mul_inv, mul_assoc]⟩
  have he := Finset.sum_card_fiberwise_eq_card_filter U D (fun p => p.1 * p.2)
  have hle : ∑ g ∈ D, (F g).card ≤ U.card := he.le.trans (Finset.card_le_card (Finset.filter_subset _ _))
  calc
    _ = ∑ _g ∈ D, h := by simp [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset, D]
    _ ≤ ∑ g ∈ D, ((F g).card : ℝ) := Finset.sum_le_sum hf
    _ ≤ (U.card : ℝ) := by exact_mod_cast hle
    _ = _ := by simp [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset, U]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem powers (J : Finset G) {h : ℝ} (hh : 0 < h) (j : ℕ) :
    ((J * factors J h ^ j).card : ℝ) ≤ J.card * (((J / J).card : ℝ) / h) ^ j := by
  induction j with
  | zero => simp [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset]
  | succ j ih =>
    rw [pow_succ' (factors J h), pow_succ']
    apply le_of_mul_le_mul_right _ hh
    calc
      _ ≤ ((J / J).card : ℝ) * (J * factors J h ^ j).card :=
        expand J (factors J h) _ (fun _ ht => (mem_factors hh).mp ht)
      _ ≤ ((J / J).card : ℝ) * (J.card * (((J / J).card : ℝ) / h) ^ j) := by gcongr
      _ = _ := by field_simp
end Diameter100.Popular
namespace Diameter100.Popular
open scoped Pointwise
variable {G : Type*} [Group G] [DecidableEq G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def row (J : Finset G) (a : G) := J.image (fun z => z / a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem row_card (J : Finset G) (a : G) : (row J a).card = J.card :=
  Finset.card_image_of_injective _ (fun _ _ he => div_left_inj.mp he)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_row {J : Finset G} {a x : G} : x ∈ row J a ↔ x * a ∈ J := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simpa [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset] using hy
  · exact fun hx => Finset.mem_image.mpr ⟨x * a, hx, by simp⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem common_row (J : Finset G) (a b : G) :
    (row J a ∩ row J b).card ≤ (hits J (a⁻¹ * b)).card := by
  apply Finset.card_le_card_of_injOn (fun z => z * a) _ (fun _ _ _ _ he => mul_right_cancel he)
  intro z hz
  obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hz
  exact Finset.mem_filter.mpr ⟨mem_row.mp ha, by simpa [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset, mul_assoc] using mem_row.mp hb⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem capture (J : Finset G) {K : ℝ} (hn : J.Nonempty) (hK : 1 ≤ K)
    (hd : ((J / J).card : ℝ) ≤ K * J.card) :
    ∃ a ∈ J, ∃ B ⊆ J, (J.card : ℝ) / (8 * K) ≤ B.card ∧
      ∀ b ∈ B, a⁻¹ * b ∈ factors J ((J.card : ℝ) / (256 * K)) := by
  let n : ℝ := J.card
  have hn' : 0 < n := Nat.cast_pos.mpr hn.card_pos
  let w := n / (4 * K)
  let h := n / (256 * K)
  have hw : 0 < w := by unfold w; positivity
  have hh : 0 < h := by unfold h; positivity
  have hsub : ∀ a ∈ J, row J a ⊆ J / J := by
    intro a ha x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.div_mem_div hz ha
  have hbudget : ((J / J).card : ℝ) * w + (16 / w) * ((J.card : ℝ) ^ 2 * h) <
      ∑ a ∈ J, ((row J a).card : ℝ) := by
    simp only [row_card, Finset.sum_const, nsmul_eq_mul]
    change _ < n * n
    calc
      _ ≤ (K * n) * w + (16 / w) * (n ^ 2 * h) := by gcongr
      _ = n ^ 2 / 2 := by unfold w h; field_simp; ring
      _ < n * n := by nlinarith only [sq_pos_of_pos hn']
  obtain ⟨_, hy, hP, hweak⟩ := Overlap.select_column J (J / J) (row J) hsub w h hw hh.le hbudget
  rename_i y
  let P := Overlap.column J (row J) y
  have hne : P.Nonempty := Finset.card_pos.mp (by exact_mod_cast hw.trans_le hP)
  obtain ⟨S, hS, hcard, hB⟩ := Overlap.prune_column P (row J) h hne hweak
  have hSne : S.Nonempty := Finset.card_pos.mp (by have := hne.card_pos; omega)
  obtain ⟨a, ha⟩ := hSne
  let B := Overlap.neighborhood P (row J) h a
  have hbound := hB a ha a ha
  rw [Finset.inter_self] at hbound
  have hr : (P.card : ℝ) ≤ 2 * B.card := by exact_mod_cast hbound
  have hPJ : P ⊆ J := fun _ hp => (Overlap.mem_column.mp hp).1
  refine ⟨a, hPJ (hS ha), B, fun _ hb => hPJ (Finset.mem_filter.mp hb).1, ?_, ?_⟩
  · change n / (8 * K) ≤ _
    have he : n / (8 * K) = w / 2 := by unfold w; ring
    rw [he]
    linarith only [hP, hr]
  · intro b hb
    exact (mem_factors hh).mpr (((Finset.mem_filter.mp hb).2 : h ≤ _).trans
      (Nat.cast_le.mpr (common_row J a b)))
end Diameter100.Popular
namespace Diameter100.Popular
open scoped Pointwise
variable {G : Type*} [Group G] [DecidableEq G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem structure_of_quotients (J : Finset G) {K : ℝ} (hn : J.Nonempty) (hK : 1 ≤ K)
    (hd : ((J / J).card : ℝ) ≤ K * J.card) :
    ∃ T : Finset G, 1 ∈ T ∧ T⁻¹ = T ∧
      (∀ j : ℕ, ((T ^ j).card : ℝ) ≤ J.card * (256 * K ^ 2) ^ j) ∧
      ∃ a ∈ J, ∃ B ⊆ J, (J.card : ℝ) / (8 * K) ≤ B.card ∧
        ∀ b ∈ B, a⁻¹ * b ∈ T := by
  let h := (J.card : ℝ) / (256 * K)
  have hJ : (0 : ℝ) < J.card := Nat.cast_pos.mpr hn.card_pos
  have hh : 0 < h := by unfold h; positivity
  refine ⟨factors J h, (mem_factors hh).mpr ?_, inv_factors _ hh, ?_, capture J hn hK hd⟩
  · have he : hits J 1 = J := by ext a; simp [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset, hits]
    rw [he]
    exact div_le_self hJ.le (by linarith : 1 ≤ 256 * K)
  · intro j
    have hrat : ((J / J).card : ℝ) / h ≤ 256 * K ^ 2 := by
      apply (div_le_iff₀ hh).mpr
      calc
        _ ≤ K * J.card := hd
        _ = _ := by unfold h; field_simp
    calc
      _ ≤ ((J * factors J h ^ j).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card_mul_left hn)
      _ ≤ _ := (powers J hh j).trans (by gcongr)
end Diameter100.Popular
namespace Diameter100.Direct
open scoped Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem act_one (x : ℂ) : letI := instGroup; letI := instDecidableEq; (1 : Direct).act x = x := letI := instGroup; letI := instDecidableEq; by simp [act, one_angle, one_offset]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixed_iff (g : Direct) (x : ℂ) : g.act x = x ↔ (1 - (g.angle : ℂ)) * x = g.offset := by
  unfold act
  constructor <;> intro he <;> linear_combination (norm := ring) -he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unique_fixed (g : Direct) (ha : g.angle ≠ 1) : ∃! x : ℂ, g.act x = x := by
  have hn : 1 - (g.angle : ℂ) ≠ 0 := sub_ne_zero.mpr
    (fun he => ha (Subtype.ext he.symm))
  refine ⟨g.offset / (1 - (g.angle : ℂ)), (fixed_iff _ _).mpr ?_, ?_⟩
  · field_simp
  · intro y hy
    apply (eq_div_iff hn).mpr
    rw [mul_comm]
    exact (fixed_iff _ _).mp hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem center_or_translation (T : Finset Direct) (h1 : letI := instGroup; letI := instDecidableEq; 1 ∈ T) (hi : letI := instGroup; letI := instDecidableEq; T⁻¹ = T) : letI := instGroup; letI := instDecidableEq;
    (∃ x : letI := instGroup; letI := instDecidableEq; ℂ, ∀ g ∈ T, g.act x = x) ∨
      ∃ v ∈ T ^ 4, v.angle = 1 ∧ v ≠ 1 := letI := instGroup; letI := instDecidableEq; by
  classical
  by_contra! h
  obtain ⟨hn, hv⟩ := h
  have hinv : ∀ g ∈ T, g⁻¹ ∈ T := fun g hg => hi ▸ Finset.inv_mem_inv hg
  have hfour (a b c d : Direct) (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T) :
      a * b * c * d ∈ T ^ 4 := by
    simpa only [pow_succ, pow_zero, one_mul] using
      (Finset.mul_mem_mul (Finset.mul_mem_mul (Finset.mul_mem_mul ha hb) hc) hd)
  have hcom (a b : Direct) (ha : a ∈ T) (hb : b ∈ T) : a * b = b * a := by
    have hv' := hv (a * b * a⁻¹ * b⁻¹) (hfour _ _ _ _ ha hb (hinv _ ha) (hinv _ hb))
      (by simp [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset, mul_assoc])
    have he := congrArg (fun g : Direct => g * (b * a)) hv'
    simpa [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset, mul_assoc] using he
  by_cases hy : ∃ a ∈ T, a.angle ≠ 1
  · obtain ⟨a, ha, hd⟩ := hy
    obtain ⟨x, hx, huniq⟩ := unique_fixed a hd
    obtain ⟨b, hb, hb'⟩ := hn x
    apply hb'
    apply huniq
    rw [← act_mul, hcom _ _ ha hb, act_mul, hx]
  · push Not at hy
    obtain ⟨a, ha, hbad⟩ := hn 0
    have ha' : a ∈ T ^ 4 := by simpa [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset] using hfour a 1 1 1 ha h1 h1 h1
    exact hbad (by rw [hv a ha' (hy a ha), act_one])
end Diameter100.Direct
namespace Diameter100.Direct
open scoped Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def translation (v : ℂ) : Direct := ⟨1, v⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def dirs (T : Finset Direct) : Finset Circle := by
  classical exact T.image Direct.angle
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def vectors (T : Finset Direct) : Finset ℂ := by
  classical exact (T.filter fun g => g.angle = 1).image Direct.offset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_vectors {T : Finset Direct} {v : ℂ} : v ∈ vectors T ↔ translation v ∈ T := by
  classical
  constructor
  · intro hv
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hg, ha⟩ := Finset.mem_filter.mp hg
    simpa only [show translation g.offset = g from Direct.ext ha.symm rfl] using hg
  · intro hv
    exact Finset.mem_image.mpr ⟨translation v, Finset.mem_filter.mpr ⟨hv, rfl⟩, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mul_translation (v w : ℂ) : letI := instGroup; letI := instDecidableEq; translation v * translation w = translation (v + w) := letI := instGroup; letI := instDecidableEq; by
  apply Direct.ext <;> simp [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset, translation, add_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem transport (g : Direct) (v : ℂ) : letI := instGroup; letI := instDecidableEq;
    g * translation v * g⁻¹ = translation ((g.angle : ℂ) * v) := letI := instGroup; letI := instDecidableEq; by
  apply Direct.ext
  · simp [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset, translation]
  · simp [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset, translation]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def rep (T : Finset Direct) (u : Circle) : letI := instGroup; letI := instDecidableEq; Direct := letI := instGroup; letI := instDecidableEq; by
  classical exact if h : ∃ g ∈ T, g.angle = u then h.choose else 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rep_spec (T : Finset Direct) {u : Circle} (hu : letI := instGroup; letI := instDecidableEq; u ∈ dirs T) : letI := instGroup; letI := instDecidableEq;
    rep T u ∈ T ∧ (rep T u).angle = u := letI := instGroup; letI := instDecidableEq; by
  classical
  have h := Finset.mem_image.mp hu
  rw [rep, dite_eq_left h]
  exact h.choose_spec
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem vectors_times_dirs (S T : Finset Direct) : letI := instGroup; letI := instDecidableEq;
    (vectors S).card * (dirs T).card ≤ (S * T).card := letI := instGroup; letI := instDecidableEq; by
  let f := fun p : ℂ × Circle => translation p.1 * rep T p.2
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn f
  · intro p hp
    obtain ⟨hv, hu⟩ := Finset.mem_product.mp hp
    exact Finset.mul_mem_mul (mem_vectors.mp hv) (rep_spec T hu).1
  · intro p hp q hq he
    obtain ⟨_, hu⟩ := Finset.mem_product.mp hp
    obtain ⟨_, hw⟩ := Finset.mem_product.mp hq
    have hang := congrArg Direct.angle he
    simp only [f, mul_angle, translation, one_mul, (rep_spec T hu).2, (rep_spec T hw).2] at hang
    change translation p.1 * rep T p.2 = translation q.1 * rep T q.2 at he
    rw [hang] at he
    exact Prod.ext (congrArg Direct.offset (mul_right_cancel he)) hang
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_le_vectors_dirs (T : Finset Direct) (hi : letI := instGroup; letI := instDecidableEq; T⁻¹ = T) : letI := instGroup; letI := instDecidableEq;
    T.card ≤ (vectors (T ^ 2)).card * (dirs T).card := letI := instGroup; letI := instDecidableEq; by
  classical
  let r := fun g : Direct => rep T g.angle
  let f := fun g : Direct => ((g / r g).offset, g.angle)
  have hdir (g : Direct) (hg : g ∈ T) : g.angle ∈ dirs T := Finset.mem_image_of_mem _ hg
  have hrot (g : Direct) (hg : g ∈ T) : (g / r g).angle = 1 := by
    simp [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset, div_eq_mul_inv, r, (rep_spec T (hdir g hg)).2]
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn f
  · intro g hg
    refine Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨g / r g,
      Finset.mem_filter.mpr ⟨?_, hrot g hg⟩, rfl⟩, hdir g hg⟩
    rw [pow_two, div_eq_mul_inv]
    exact Finset.mul_mem_mul hg (hi ▸ Finset.inv_mem_inv (rep_spec T (hdir g hg)).1)
  · intro a ha b hb he
    have hu : a.angle = b.angle := congrArg Prod.snd he
    have hd : a / r a = b / r b := Direct.ext ((hrot a ha).trans (hrot b hb).symm) (congrArg Prod.fst he)
    have heq : r a = r b := congrArg (rep T) hu
    rw [heq] at hd
    exact div_left_inj.mp hd
end Diameter100.Direct
namespace Diameter100.Direct
open scoped Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem count_dirs (L : Finset Circle) (U V : Finset ℂ) (hU : 2 ≤ U.card) (hs : U ⊆ V)
    (hm : ∀ u ∈ L, ∀ v ∈ U, ∀ w ∈ U, (u : ℂ) * w + v ∈ V) :
    (L.card : ℝ) * (U.card : ℝ) ^ 4 ≤ 21632 * (V.card : ℝ) ^ 4 := by
  classical
  let A := V.image planeIso
  let h : ℝ := U.card
  have hh : 2 ≤ h := by unfold h; exact_mod_cast hU
  have hc : (L ×ˢ U).card ≤ (list A h).card := by
    apply Finset.card_le_card_of_injOn (fun p : Circle × ℂ => (⟨p.1, p.2⟩ : Direct))
    · intro p hp
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp hp
      apply (mem_list hh).mpr
      apply Nat.cast_le.mpr
      apply Finset.card_le_card_of_injOn planeIso _ planeIso.injective.injOn
      intro w hw
      apply mem_dom.mpr
      refine ⟨Finset.mem_image_of_mem _ (hs hw), ?_⟩
      simp only [LinearIsometryEquiv.symm_apply_apply]
      exact Finset.mem_image_of_mem _ (hm _ hu _ hv _ hw)
    · exact fun _ _ _ _ he => congrArg pair he
  rw [Finset.card_product] at hc
  have hr : (L.card : ℝ) * U.card ≤ (list A h).card := by exact_mod_cast hc
  have hb := motionList_bound (A := A) (S := A ×ˢ A) (by rfl) false hh
  rw [← list_card, show A.card = V.card from Finset.card_image_of_injective _ planeIso.injective] at hb
  calc
    _ = ((L.card : ℝ) * U.card) * h ^ 3 := by unfold h; ring
    _ ≤ ((list A h).card : ℝ) * h ^ 3 := by gcongr
    _ ≤ _ := hb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem vectors_mono {S T : Finset Direct} (h : S ⊆ T) : vectors S ⊆ vectors T :=
  fun _ hv => mem_vectors.mpr (h (mem_vectors.mp hv))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem power_mul_mem (T : Finset Direct) {i j : ℕ} {a b : Direct} (ha : letI := instGroup; letI := instDecidableEq; a ∈ T ^ i)
    (hb : letI := instGroup; letI := instDecidableEq; b ∈ T ^ j) : letI := instGroup; letI := instDecidableEq; a * b ∈ T ^ (i + j) := letI := instGroup; letI := instDecidableEq; by
  rw [pow_add]
  exact Finset.mul_mem_mul ha hb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem vectors_action (T : Finset Direct) (hi : letI := instGroup; letI := instDecidableEq; T⁻¹ = T) (u : Circle) (hu : letI := instGroup; letI := instDecidableEq; u ∈ dirs T)
    {v w : ℂ} (hv : letI := instGroup; letI := instDecidableEq; v ∈ vectors (T ^ 4)) (hw : letI := instGroup; letI := instDecidableEq; w ∈ vectors (T ^ 4)) : letI := instGroup; letI := instDecidableEq;
    (u : ℂ) * w + v ∈ vectors (T ^ 10) := letI := instGroup; letI := instDecidableEq; by
  classical
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hu
  have hg' : g ∈ T ^ 1 := by simpa [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset] using hg
  have hin : g⁻¹ ∈ T ^ 1 := by simpa only [pow_one] using
    (show g⁻¹ ∈ T from hi ▸ Finset.inv_mem_inv hg)
  have h := power_mul_mem T (power_mul_mem T (power_mul_mem T hg' (mem_vectors.mp hw)) hin) (mem_vectors.mp hv)
  rw [transport, mul_translation] at h
  exact mem_vectors.mpr h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dirs_bound (T : Finset Direct) (h1 : letI := instGroup; letI := instDecidableEq; 1 ∈ T) (hi : letI := instGroup; letI := instDecidableEq; T⁻¹ = T) {P : ℝ}
    (hP : 0 ≤ P) (hp : letI := instGroup; letI := instDecidableEq; ((T ^ 11).card : ℝ) ≤ P * T.card)
    (ht : letI := instGroup; letI := instDecidableEq; 2 ≤ (vectors (T ^ 4)).card) : letI := instGroup; letI := instDecidableEq;
    ((dirs T).card : ℝ) ≤ 21632 * P ^ 4 := letI := instGroup; letI := instDecidableEq; by
  classical
  let U := vectors (T ^ 4)
  let V := vectors (T ^ 10)
  let d : ℝ := (dirs T).card
  have hne : 0 < d := Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨(1 : Direct).angle, Finset.mem_image_of_mem _ h1⟩)
  have hUV : U ⊆ V := vectors_mono (Finset.pow_subset_pow_right h1 (by decide : 4 ≤ 10))
  have hU : 0 < (U.card : ℝ) := by exact_mod_cast (show 0 < U.card from by change 0 < (vectors (T^4)).card; omega)
  have hsmall : T.card ≤ U.card * (dirs T).card :=
    (card_le_vectors_dirs T hi).trans (Nat.mul_le_mul_right _
      (Finset.card_le_card (vectors_mono (Finset.pow_subset_pow_right h1 (by decide : 2 ≤ 4)))))
  have hlarge := vectors_times_dirs (T ^ 10) T
  rw [← pow_succ] at hlarge
  have hv : (V.card : ℝ) ≤ P * U.card := by
    apply le_of_mul_le_mul_right _ hne
    calc
      (V.card : ℝ) * d ≤ ((T ^ 11).card : ℝ) := by unfold V d; exact_mod_cast hlarge
      _ ≤ P * T.card := hp
      _ ≤ P * ((U.card : ℝ) * d) := by gcongr; unfold d; exact_mod_cast hsmall
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ (pow_pos hU 4)
  calc
    _ ≤ 21632 * (V.card : ℝ) ^ 4 := count_dirs _ U V ht hUV (fun u hu _ hv _ hw => vectors_action T hi u hu hv hw)
    _ ≤ 21632 * (P * U.card) ^ 4 := by gcongr
    _ = _ := by ring
end Diameter100.Direct
namespace Diameter100.Direct
open scoped Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem center_or_few_dirs (T : Finset Direct) (h1 : letI := instGroup; letI := instDecidableEq; 1 ∈ T) (hi : letI := instGroup; letI := instDecidableEq; T⁻¹ = T) {P : ℝ}
    (hP : 0 ≤ P) (hp : letI := instGroup; letI := instDecidableEq; ((T ^ 11).card : ℝ) ≤ P * T.card) : letI := instGroup; letI := instDecidableEq;
    (∃ x : letI := instGroup; letI := instDecidableEq; ℂ, ∀ g ∈ T, g.act x = x) ∨ ((dirs T).card : ℝ) ≤ 21632 * P ^ 4 := letI := instGroup; letI := instDecidableEq; by
  classical
  obtain h | ⟨v, hv, ha, hne⟩ := center_or_translation T h1 hi
  · exact Or.inl h
  · apply Or.inr (dirs_bound T h1 hi hP hp _)
    apply Finset.one_lt_card.mpr
    have he : translation v.offset = v := Direct.ext ha.symm rfl
    refine ⟨0, mem_vectors.mpr (show (1 : Direct) ∈ T ^ 4 from Finset.one_mem_pow h1),
      v.offset, mem_vectors.mpr (he ▸ hv), ?_⟩
    exact fun h => hne (Direct.ext ha h.symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dir_structure (J : Finset Direct) {K : ℝ} (hn : J.Nonempty) (hK : 1 ≤ K)
    (hd : letI := instGroup; letI := instDecidableEq; ((J / J).card : ℝ) ≤ K * J.card) : letI := instGroup; letI := instDecidableEq;
    ∃ B ⊆ J, (J.card : ℝ) / (8 * K) ≤ B.card ∧
      ((∃ c d : ℂ, ∀ g ∈ B, g.act c = d) ∨
       ((dirs B).card : ℝ) ≤ 21632 * (8 * K * (256 * K ^ 2) ^ 11) ^ 4) := letI := instGroup; letI := instDecidableEq; by
  classical
  obtain ⟨T, h1, hi, hpow, a, _, B, hb, hl, hm⟩ := Popular.structure_of_quotients J hn hK hd
  have hBT : B.card ≤ T.card := Finset.card_le_card_of_injOn (fun g => a⁻¹ * g) hm
    (fun _ _ _ _ he => mul_left_cancel he)
  have hratio : (J.card : ℝ) ≤ 8 * K * T.card := by
    have h := (div_le_iff₀ (by positivity)).mp (hl.trans (Nat.cast_le.mpr hBT))
    linarith
  have h11 : ((T ^ 11).card : ℝ) ≤ (8 * K * (256 * K ^ 2) ^ 11) * T.card := by
    calc
      _ ≤ _ := hpow 11
      _ ≤ (8 * K * T.card) * (256 * K ^ 2) ^ 11 := by gcongr
      _ = _ := by ring
  refine ⟨B, hb, hl, ?_⟩
  obtain ⟨c, hc⟩ | hdir := center_or_few_dirs T h1 hi (by positivity) h11
  · left
    refine ⟨c, a.act c, fun g hg => ?_⟩
    have h := congrArg a.act (hc _ (hm g hg))
    simpa [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset, ← act_mul] using h
  · right
    apply le_trans _ hdir
    apply Nat.cast_le.mpr
    apply Finset.card_le_card_of_injOn (fun u : Circle => a.angle⁻¹ * u) _ (fun _ _ _ _ h => mul_left_cancel h)
    intro u hu
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_image.mpr ⟨a⁻¹ * g, hm g hg, rfl⟩
end Diameter100.Direct
namespace Diameter100.Direct
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem act_dist (g : Direct) (x c : ℂ) : dist (g.act x) (g.act c) = dist x c := by
  simp [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset, act, dist_eq_norm, ← mul_sub]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem agree_two {a b : Direct} {x c : ℂ} (hn : x ≠ c)
    (hx : a.act x = b.act x) (hc : a.act c = b.act c) : a = b := by
  have h : (a.angle : ℂ) * (x - c) = (b.angle : ℂ) * (x - c) := by
    unfold act at hx hc
    linear_combination hx - hc
  have ha : a.angle = b.angle := Subtype.ext (mul_right_cancel₀ (sub_ne_zero.mpr hn) h)
  apply Direct.ext ha
  unfold act at hx
  rw [ha] at hx
  exact add_left_cancel hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circle_of_common (X Y : Finset Plane) (B : Finset Direct) (c d : ℂ)
    (hc : ∀ g ∈ B, g.act c = d) {k w : ℝ} (hw : 0 ≤ w)
    (hb : ∀ g ∈ B, k ≤ ((dom X Y g).card : ℝ))
    (hbudget : (X.card : ℝ) * w < B.card * (k - 1)) :
    ∃ r : ℝ, 0 < r ∧ w < ((Y.filter fun y => dist y (planeIso d) = r).card : ℝ) := by
  classical
  let X' := X.erase (planeIso c)
  let F := fun g => (dom X Y g).erase (planeIso c)
  have hsub : ∀ g ∈ B, F g ⊆ X' := by
    intro g _ x hx
    obtain ⟨hne, hdom⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_erase.mpr ⟨hne, (mem_dom.mp hdom).1⟩
  have hcols : (∑ _x ∈ X', w) < ∑ x ∈ X', ((Overlap.column B F x).card : ℝ) := by
    rw [Overlap.sum_column B X' F hsub, Finset.sum_const, nsmul_eq_mul]
    calc
      _ ≤ (X.card : ℝ) * w := by
        apply mul_le_mul_of_nonneg_right _ hw
        exact Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset (planeIso c) X))
      _ < _ := hbudget
      _ = ∑ _g ∈ B, (k - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro g hg
        have hn := Finset.pred_card_le_card_erase (s := dom X Y g) (a := planeIso c)
        have hn' : (dom X Y g).card ≤ (F g).card + 1 := by dsimp [F]; omega
        have hr : ((dom X Y g).card : ℝ) ≤ (F g).card + 1 := by exact_mod_cast hn'
        linarith only [hr, hb g hg]
  obtain ⟨x, hx, hh⟩ := Finset.exists_lt_of_sum_lt hcols
  let z := planeIso.symm x
  have hne : z ≠ c := fun h => (Finset.mem_erase.mp hx).1 (by rw [← h]; simp [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset, z])
  refine ⟨dist z c, dist_pos.mpr hne, hh.trans_le (Nat.cast_le.mpr ?_)⟩
  apply Finset.card_le_card_of_injOn (fun g : Direct => planeIso (g.act z))
  · intro g hg
    obtain ⟨hg, hdom⟩ := Overlap.mem_column.mp hg
    refine Finset.mem_filter.mpr ⟨(mem_dom.mp (Finset.mem_erase.mp hdom).2).2, ?_⟩
    rw [planeIso.dist_map, ← hc g hg, act_dist]
  · intro g hg g' hg' he
    apply agree_two hne (planeIso.injective he)
    exact (hc _ (Overlap.mem_column.mp hg).1).trans (hc _ (Overlap.mem_column.mp hg').1).symm
end Diameter100.Direct
namespace Diameter100.Overlap
open scoped Pointwise
variable {G : Type*} [Group G] [DecidableEq G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def product_row (Y Z : Finset G) (a : G) : Finset G := Y.filter fun b => a * b ∈ Z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restricted_product (X Y Z : Finset G) {s K : ℝ}
    (hs : 0 < s) (hK : 1 ≤ K) (hx : (X.card : ℝ) ≤ K * s) (hy : (Y.card : ℝ) ≤ K * s)
    (hz : (Z.card : ℝ) ≤ K * s)
    (hedges : (s / K) ^ 2 ≤ ∑ a ∈ X, ((product_row Y Z a).card : ℝ)) :
    ∃ F ⊆ X, s / (8 * K ^ 3) ≤ (F.card : ℝ) ∧
      ((F / F).card : ℝ) ≤ 8 * 256 ^ 2 * K ^ 21 * s := by
  classical
  let h := s / (256 * K ^ 7)
  let U := Z ×ˢ Z
  let R := fun g => U.filter fun p => p.1 / p.2 = g
  let T := (Z / Z).filter fun g => h ≤ ((R g).card : ℝ)
  have hh : 0 < h := by unfold h; positivity
  have hmem {g : G} (hg : h ≤ ((R g).card : ℝ)) : g ∈ T := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < (R g).card by exact_mod_cast hh.trans_le hg)
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    exact Finset.mem_filter.mpr ⟨he ▸ Finset.div_mem_div ha hb, hg⟩
  have hquot (a b : G) :
      (product_row Y Z a ∩ product_row Y Z b).card ≤ (R (a / b)).card := by
    let f := fun v : G => (a * v, b * v)
    apply Finset.card_le_card_of_injOn f
    · intro v hv
      obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩, by simp [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset, f, div_eq_mul_inv, mul_assoc]⟩
    · exact fun _ _ _ _ he => mul_left_cancel (congrArg Prod.fst he)
  obtain ⟨F, hF, hl, hdiff⟩ := small_quotients_of_total X T Y (product_row Y Z) hs hK hx hy
    hedges (fun _ _ => Finset.filter_subset _ _) (fun a _ b _ hc => hmem (hc.trans (Nat.cast_le.mpr (hquot a b))))
  have he := Finset.sum_card_fiberwise_eq_card_filter U T (fun p => p.1 / p.2)
  have hsum : ∑ g ∈ T, (R g).card ≤ U.card := he.le.trans (Finset.card_le_card (Finset.filter_subset _ _))
  have hbound : (T.card : ℝ) ≤ 256 * K ^ 9 * s := by
    apply le_of_mul_le_mul_right _ hh
    calc
      _ = ∑ _g ∈ T, h := by simp [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset]
      _ ≤ ∑ g ∈ T, ((R g).card : ℝ) := Finset.sum_le_sum fun _ hg => (Finset.mem_filter.mp hg).2
      _ ≤ (U.card : ℝ) := by exact_mod_cast hsum
      _ = (Z.card : ℝ) ^ 2 := by simp [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset, U, pow_two]
      _ ≤ (K * s) ^ 2 := by gcongr
      _ = _ := by unfold h; field_simp
  refine ⟨F, hF, hl, ?_⟩
  apply le_of_mul_le_mul_right _ (by positivity : 0 < s / (8 * K ^ 3))
  calc
    _ ≤ (T.card : ℝ) ^ 2 := hdiff
    _ ≤ (256 * K ^ 9 * s) ^ 2 := by gcongr
    _ = _ := by field_simp
end Diameter100.Overlap
namespace Diameter100.Overlap
open scoped Pointwise
variable {G : Type*} [AddGroup G] [DecidableEq G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def sum_row (Y Z : Finset G) (a : G) : Finset G := Y.filter fun b => a + b ∈ Z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restricted_sum (X Y Z : Finset G) {s K : ℝ}
    (hs : 0 < s) (hK : 1 ≤ K) (hx : (X.card : ℝ) ≤ K * s) (hy : (Y.card : ℝ) ≤ K * s)
    (hz : (Z.card : ℝ) ≤ K * s) (hedges : (s / K) ^ 2 ≤ ∑ a ∈ X, ((sum_row Y Z a).card : ℝ)) :
    ∃ F ⊆ X, s / (8 * K ^ 3) ≤ (F.card : ℝ) ∧
      ((F - F).card : ℝ) ≤ 8 * 256 ^ 2 * K ^ 21 * s :=
  @restricted_product (Multiplicative G) _ _ X Y Z s K hs hK hx hy hz hedges
end Diameter100.Overlap
namespace Diameter100.Direct
open scoped Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrotate (u : Circle) (z : ℂ) : Plane := planeIso ((u : ℂ)⁻¹ * z)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrotate_inj (u : Circle) : Function.Injective (unrotate u) :=
  planeIso.injective.comp (mul_right_injective₀ (inv_ne_zero (Circle.coe_ne_zero u)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrotate_act {u : Circle} {g : Direct} (ha : g.angle = u) (x : Plane) :
    unrotate u (g.act (planeIso.symm x)) = x + unrotate u g.offset := by
  simp [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset, unrotate, act, ha, mul_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem differences_of_angle (X Y : Finset Plane) (B : Finset Direct) (u : Circle) {s K : ℝ}
    (hs : 0 < s) (hK : 1 ≤ K) (hx : (X.card : ℝ) ≤ K * s) (hy : (Y.card : ℝ) ≤ K * s)
    (hl : s / K ≤ B.card) (hu : (B.card : ℝ) ≤ K * s)
    (ha : ∀ g ∈ B, g.angle = u) (hm : ∀ g ∈ B, s / K ≤ (dom X Y g).card) :
    ∃ F ⊆ X, s / (8 * K ^ 3) ≤ (F.card : ℝ) ∧
      ((F - F).card : ℝ) ≤ 8 * 256 ^ 2 * K ^ 21 * s := by
  classical
  let W := B.image fun g => unrotate u g.offset
  let Z := Y.image fun y => unrotate u (planeIso.symm y)
  have hw : (W.card : ℝ) ≤ K * s := (Nat.cast_le.mpr Finset.card_image_le).trans hu
  have hz : (Z.card : ℝ) ≤ K * s := (Nat.cast_le.mpr Finset.card_image_le).trans hy
  apply Overlap.restricted_sum X W Z hs hK hx hw hz
  have hrow (x : Plane) : (Overlap.column B (dom X Y) x).card ≤ (Overlap.sum_row W Z x).card := by
    apply Finset.card_le_card_of_injOn (fun g : Direct => unrotate u g.offset)
    · intro g hg
      obtain ⟨hg, hm⟩ := Overlap.mem_column.mp hg
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hg, ?_⟩
      rw [← unrotate_act (ha g hg)]
      obtain ⟨_, hy⟩ := mem_dom.mp hm
      exact Finset.mem_image.mpr ⟨_, hy, by simp⟩
    · intro g hg g' hg' he
      exact Direct.ext ((ha _ (Overlap.mem_column.mp hg).1).trans (ha _ (Overlap.mem_column.mp hg').1).symm)
        (unrotate_inj u he)
  calc
    _ ≤ (B.card : ℝ) * (s / K) := by rw [pow_two]; gcongr
    _ = ∑ _g ∈ B, s / K := by simp [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset]
    _ ≤ ∑ g ∈ B, ((dom X Y g).card : ℝ) := Finset.sum_le_sum hm
    _ = _ := (Overlap.sum_column B X (dom X Y) (fun _ _ => Finset.filter_subset _ _)).symm
    _ ≤ _ := Finset.sum_le_sum fun x _ => Nat.cast_le.mpr (hrow x)
end Diameter100.Direct
namespace Diameter100.Direct
open scoped Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem angle_fiber (B : Finset Direct) {w : ℝ} (h : ((dirs B).card : ℝ) * w < B.card) :
    ∃ u : Circle, ∃ S ⊆ B, w < S.card ∧ ∀ g ∈ S, g.angle = u := by
  classical
  let F := fun u : Circle => B.filter fun g => g.angle = u
  have he : ∑ u ∈ dirs B, (F u).card = B.card := (Finset.card_eq_sum_card_fiberwise
    (f := Direct.angle) (fun _ hg => Finset.mem_image_of_mem _ hg)).symm
  have hl : (∑ _u ∈ dirs B, w) < ∑ u ∈ dirs B, ((F u).card : ℝ) := by
    rwa [Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum, he]
  obtain ⟨u, _, hu⟩ := Finset.exists_lt_of_sum_lt hl
  exact ⟨u, F u, Finset.filter_subset _ _, hu, fun _ hg => (Finset.mem_filter.mp hg).2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def quotientLoss (K : ℝ) := 64 * (21632 * 256 ^ 3) ^ 2 * K ^ 56
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def captureLoss (K : ℝ) := 64 * K ^ 3 * quotientLoss K
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def dirLoss (K : ℝ) := 21632 * (8 * quotientLoss K * (256 * quotientLoss K ^ 2) ^ 11) ^ 4
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def angleLoss (K : ℝ) := K + captureLoss K * (1 + dirLoss K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rich_direct_structure (X Y : Finset Plane) (I : Finset Direct) {s K : ℝ}
    (hK : 1 ≤ K) (hs : letI := instGroup; letI := instDecidableEq; 512 * K ^ 7 ≤ s) (hi : letI := instGroup; letI := instDecidableEq; s / K ≤ I.card)
    (hu : letI := instGroup; letI := instDecidableEq; (I.card : ℝ) ≤ K * s) (hx : letI := instGroup; letI := instDecidableEq; (X.card : ℝ) ≤ K * s) (hy : letI := instGroup; letI := instDecidableEq; (Y.card : ℝ) ≤ K * s)
    (hm : letI := instGroup; letI := instDecidableEq; ∀ g ∈ I, s / K ≤ (dom X Y g).card) : letI := instGroup; letI := instDecidableEq;
    (∃ c : letI := instGroup; letI := instDecidableEq; Plane, ∃ r : letI := instGroup; letI := instDecidableEq; ℝ, 0 < r ∧ s / (4 * captureLoss K * K ^ 2) <
      ((Y.filter fun y => dist y c = r).card : ℝ)) ∨
    ∃ F ⊆ X, s / (8 * angleLoss K ^ 3) ≤ (F.card : ℝ) ∧
      ((F - F).card : ℝ) ≤ 8 * 256 ^ 2 * angleLoss K ^ 21 * s := letI := instGroup; letI := instDecidableEq; by
  classical
  have hK' : 0 < K := by positivity
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hs
  have h₂ : 2 ≤ s / K := (le_div_iff₀ hK').mpr (by
    have hh := le_self_pow₀ hK (by decide : 7 ≠ 0)
    linarith)
  obtain ⟨J, hJ, hJl, hJu⟩ := select_motions X Y I hK hs hi hu hx hy hm
  have hjpos : 0 < (J.card : ℝ) := lt_of_lt_of_le (by positivity) hJl
  have hR : 1 ≤ quotientLoss K := by
    unfold quotientLoss
    have h := one_le_pow₀ hK (n := 56)
    linarith
  have hP : 0 < captureLoss K := by unfold captureLoss; positivity
  have hD : 0 ≤ dirLoss K := by unfold dirLoss; positivity
  have hQ : K ≤ angleLoss K := by unfold angleLoss; exact le_add_of_nonneg_right (by positivity)
  have hQ' : 0 < angleLoss K := hK'.trans_le hQ
  have hd : ((J / J).card : ℝ) ≤ quotientLoss K * J.card := by
    calc
      _ ≤ _ := hJu
      _ = quotientLoss K * (s / (8 * K ^ 3)) := by unfold quotientLoss; field_simp; norm_num [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset]
      _ ≤ _ := by gcongr
  obtain ⟨B, hB, hl, hc | ha⟩ := dir_structure J (Finset.card_pos.mp (Nat.cast_pos.mp hjpos)) hR hd <;>
    have hBI := hB.trans hJ <;>
    have hpop : s / captureLoss K ≤ B.card := by
      calc
        _ = (s / (8 * K ^ 3)) / (8 * quotientLoss K) := by unfold captureLoss; ring
        _ ≤ _ := (div_le_div_of_nonneg_right hJl (by positivity)).trans hl
  · obtain ⟨c, d, hcd⟩ := hc
    left
    refine ⟨planeIso d, circle_of_common X Y B c d hcd (by positivity) (fun g hg => hm g (hBI hg)) ?_⟩
    calc
      _ ≤ (K * s) * (s / (4 * captureLoss K * K ^ 2)) := by gcongr
      _ = (s / captureLoss K) * (s / K) / 4 := by field_simp
      _ < (s / captureLoss K) * ((s / K) / 2) := by
        have hpos : 0 < (s / captureLoss K) * (s / K) := by positivity
        linarith
      _ ≤ B.card * (s / K - 1) := by gcongr; linarith
  · right
    have hbgt : ((dirs B).card : ℝ) * (s / angleLoss K) < B.card := by
      calc
        _ ≤ dirLoss K * (s / angleLoss K) := mul_le_mul_of_nonneg_right ha (by positivity)
        _ < s / captureLoss K := by
          rw [mul_div_assoc', div_lt_div_iff₀ hQ' hP]
          unfold angleLoss
          nlinarith only [mul_pos hs' hK', mul_pos hs' hP]
        _ ≤ _ := hpop
    obtain ⟨u, S, hS, hcard, hangle⟩ := angle_fiber B hbgt
    have hSI := hS.trans hBI
    have hbound : K * s ≤ angleLoss K * s := by gcongr
    apply differences_of_angle X Y S u hs' (hK.trans hQ) (hx.trans hbound) (hy.trans hbound)
      hcard.le ((Nat.cast_le.mpr (Finset.card_le_card hSI)).trans (hu.trans hbound)) hangle
    intro g hg
    exact (div_le_div_of_nonneg_left hs'.le hK' hQ).trans (hm _ (hSI hg))
end Diameter100.Direct
namespace Diameter100.Direct
open scoped Pointwise ComplexConjugate
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def reflectPoint (q : Bool) (x : Plane) : Plane := planeIso (flip q (planeIso.symm x))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reflect_twice (q : Bool) (x : Plane) : reflectPoint q (reflectPoint q x) = x := by
  cases q <;> simp [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset, reflectPoint, flip]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reflect_inj (q : Bool) : Function.Injective (reflectPoint q) :=
  Function.LeftInverse.injective (show Function.LeftInverse (reflectPoint q) (reflectPoint q) from reflect_twice q)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reflect_sub (q : Bool) (x y : Plane) :
    reflectPoint q (x - y) = reflectPoint q x - reflectPoint q y := by
  simp [Diameter100.Direct.inv_angle, Diameter100.Direct.inv_offset, Diameter100.Direct.mul_angle, Diameter100.Direct.mul_offset, Diameter100.Direct.one_angle, Diameter100.Direct.one_offset, reflectPoint, flip_sub]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reflect_difference (q : Bool) (F : Finset Plane) :
    ((F.image (reflectPoint q)) - (F.image (reflectPoint q))).card = (F - F).card := by
  have he : (F.image (reflectPoint q)) - (F.image (reflectPoint q)) = (F - F).image (reflectPoint q) := by
    ext z
    constructor
    · intro hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_image.mpr ⟨_, Finset.sub_mem_sub hx hy, reflect_sub q x y⟩
    · intro hz
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_sub.mp hv
      rw [reflect_sub]
      exact Finset.sub_mem_sub (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy)
  rw [he, Finset.card_image_of_injective _ (reflect_inj q)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reflect_domain (q : Bool) (X Y : Finset Plane) (g : Motion) :
    (carried (X ×ˢ Y) q g).card ≤ (dom (X.image (reflectPoint q)) Y ⟨g.1, g.2⟩).card := by
  apply Finset.card_le_card_of_injOn (fun a : Label => reflectPoint q a.1)
  · intro a ha
    obtain ⟨hm, hg⟩ := mem_carried.mp ha
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hm
    refine mem_dom.mpr ⟨Finset.mem_image_of_mem _ hx, ?_⟩
    have he : (g.1 : ℂ) * flip q (planeIso.symm a.1) + g.2 = planeIso.symm a.2 := hg
    simpa only [act, reflectPoint, LinearIsometryEquiv.symm_apply_apply, he,
      LinearIsometryEquiv.apply_symm_apply] using hy
  · intro a ha b hb he
    by_contra hn
    exact (carried_congruent _ q g a ha b hb hn).1 (reflect_inj q he)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rich_parity_structure (q : Bool) (X Y : Finset Plane) (I : Finset Motion) {s K : ℝ}
    (hK : 1 ≤ K) (hs : letI := instGroup; letI := instDecidableEq; 512 * K ^ 7 ≤ s) (hi : letI := instGroup; letI := instDecidableEq; s / K ≤ I.card)
    (hu : letI := instGroup; letI := instDecidableEq; (I.card : ℝ) ≤ K * s) (hx : letI := instGroup; letI := instDecidableEq; (X.card : ℝ) ≤ K * s) (hy : letI := instGroup; letI := instDecidableEq; (Y.card : ℝ) ≤ K * s)
    (hm : letI := instGroup; letI := instDecidableEq; ∀ g ∈ I, s / K ≤ (carried (X ×ˢ Y) q g).card) : letI := instGroup; letI := instDecidableEq;
    (∃ c : letI := instGroup; letI := instDecidableEq; Plane, ∃ r : letI := instGroup; letI := instDecidableEq; ℝ, 0 < r ∧ s / (4 * captureLoss K * K ^ 2) <
      ((Y.filter fun y => dist y c = r).card : ℝ)) ∨
    ∃ F ⊆ X, s / (8 * angleLoss K ^ 3) ≤ (F.card : ℝ) ∧
      ((F - F).card : ℝ) ≤ 8 * 256 ^ 2 * angleLoss K ^ 21 * s := letI := instGroup; letI := instDecidableEq; by
  let I' := I.image fun g => (⟨g.1, g.2⟩ : Direct)
  let X' := X.image (reflectPoint q)
  have hI : I'.card = I.card := Finset.card_image_of_injective _ fun _ _ he => congrArg pair he
  have hX : X'.card = X.card := Finset.card_image_of_injective _ (reflect_inj q)
  obtain hc | ⟨F, hF, hl, hd⟩ := rich_direct_structure X' Y I' hK hs (hI ▸ hi) (hI ▸ hu) (hX ▸ hx) hy (by
    intro g hg
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hg
    exact (hm _ ha).trans (Nat.cast_le.mpr (reflect_domain q X Y a)))
  · exact Or.inl hc
  · right
    refine ⟨F.image (reflectPoint q), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hF hy)
      rwa [reflect_twice]
    · rwa [Finset.card_image_of_injective _ (reflect_inj q)]
    · rwa [reflect_difference]
end Diameter100.Direct
namespace Diameter100.AdditivePacking
open scoped Pointwise
open Metric
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem transfer (F U V : Finset Plane) (c : Plane) (r J K : ℝ) (hf : F.Nonempty)
    (hV : V ⊆ U) (hdisk : ∀ v ∈ V, dist v c ≤ r)
    (hF : ∀ d : Plane, ∀ B ⊆ F, (∀ b ∈ B, dist b d ≤ r) → (B.card : ℝ) ≤ J)
    (hJ : 0 ≤ J) (hs : ((F + U).card : ℝ) ≤ K * F.card) : (V.card : ℝ) ≤ K * J := by
  classical
  let S := F ×ˢ V
  let W := F + U
  let R := fun y : Plane => S.filter fun p => p.1 + p.2 = y
  have hm : ∀ p ∈ S, p.1 + p.2 ∈ W := fun _ hp =>
    Finset.add_mem_add (Finset.mem_product.mp hp).1 (hV (Finset.mem_product.mp hp).2)
  have hrep (y : Plane) : ((R y).card : ℝ) ≤ J := by
    let B := (R y).image Prod.fst
    have hi : Set.InjOn Prod.fst (↑(R y) : Set (Plane × Plane)) := by
      intro p hp q hq he
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      rw [he] at hp'
      exact Prod.ext he (add_left_cancel (hp'.trans hq'.symm))
    rw [← Finset.card_image_of_injOn hi]
    apply hF (y - c) B
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
      have hb := hdisk _ (Finset.mem_product.mp hp).2
      change p.1 + p.2 = y at he
      rw [← he]
      simpa only [dist_eq_norm, show p.1 - (p.1 + p.2 - c) = -(p.2 - c) by abel, norm_neg] using hb
  have he : S.card = ∑ y ∈ W, (R y).card := Finset.card_eq_sum_card_fiberwise hm
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hf.card_pos : 0 < (F.card : ℝ))
  calc
    _ = (S.card : ℝ) := by simp [S]
    _ = ∑ y ∈ W, ((R y).card : ℝ) := by exact_mod_cast he
    _ ≤ ∑ _y ∈ W, J := Finset.sum_le_sum (fun y _ => hrep y)
    _ = (W.card : ℝ) * J := by simp
    _ ≤ (K * F.card) * J := mul_le_mul_of_nonneg_right hs hJ
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem transfer_maximal {A F U V : Finset Plane} (hm : Maximal A) (hFA : F ⊆ A) (hf : F.Nonempty)
    (hV : V ⊆ U) {c : Plane} {r K : ℝ} (hr : 1 ≤ r) (hd : ∀ v ∈ V, dist v c ≤ r)
    (hs : ((F + U).card : ℝ) ≤ K * F.card) :
    (V.card : ℝ) ≤ K * (2 * density A * r) := by
  apply transfer F U V c r _ K hf hV hd _ (by have := density_nonneg A; positivity) hs
  exact fun _ _ hB hb => disk_bound hm (hB.trans hFA) hr hb
end Diameter100.AdditivePacking
namespace Diameter100.AdditivePacking
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def shift (t : G) (A : Finset G) := A.image (· + t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shift_card (t : G) (A : Finset G) : (shift t A).card = A.card :=
  Finset.card_image_of_injective _ (add_left_injective t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shift_difference (A B : Finset G) (a b : G) :
    (shift a A - shift b B).card = (A - B).card := by
  have h : shift a A - shift b B = shift (a - b) (A - B) := by
    ext x
    constructor
    · intro hx
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_sub.mp hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_image.mpr ⟨_, Finset.sub_mem_sub hy hz, by abel⟩
    · intro hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_sub.mp hu
      exact Finset.mem_sub.mpr ⟨_, Finset.mem_image_of_mem _ hy, _, Finset.mem_image_of_mem _ hz, by abel⟩
  rw [h, shift_card]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mixed_difference (A B : Finset G) (a b : G) :
    (A - B).card * (shift a A ∩ shift b B).card ≤ (A - A).card * (B - B).card := by
  let S := shift a A
  let T := shift b B
  have h := Finset.ruzsa_triangle_inequality_sub_sub_sub S (S ∩ T) T
  rw [← shift_difference A B a b, ← shift_difference A A a a, ← shift_difference B B b b]
  apply h.trans
  apply Nat.mul_le_mul <;> apply Finset.card_le_card
  · exact Finset.sub_subset_sub_left Finset.inter_subset_left
  · exact Finset.sub_subset_sub_left Finset.inter_subset_right
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bridge_difference (A B C : Finset G) (a c : G) :
    (A - C).card * B.card * (shift a A ∩ shift 0 B).card * (shift c C ∩ shift 0 B).card ≤
      (A - A).card * (C - C).card * (B - B).card ^ 2 := by
  have h := Finset.ruzsa_triangle_inequality_sub_sub_sub A B C
  have hl := mixed_difference A B a 0
  have hr := mixed_difference C B c 0
  calc
    _ ≤ ((A - B).card * (C - B).card) * (shift a A ∩ shift 0 B).card * (shift c C ∩ shift 0 B).card := by gcongr
    _ = ((A - B).card * (shift a A ∩ shift 0 B).card) *
      ((C - B).card * (shift c C ∩ shift 0 B).card) := by ring
    _ ≤ _ := (Nat.mul_le_mul hl hr).trans_eq (by ring)
end Diameter100.AdditivePacking
namespace Diameter100.AdditivePacking
open scoped Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def scale (k : ℂ) (x : Plane) : Plane := planeIso (k * planeIso.symm x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scale_inj {k : ℂ} (hk : k ≠ 0) : Function.Injective (scale k) :=
  planeIso.injective.comp ((mul_right_injective₀ hk).comp planeIso.symm.injective)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scale_dist (k : ℂ) (x y : Plane) : dist (scale k x) (scale k y) = ‖k‖ * dist x y := by
  unfold scale
  rw [planeIso.dist_map, ← planeIso.symm.dist_map x y]
  simp [dist_eq_norm, ← mul_sub]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_add_scale (k : ℂ) (x : Plane) : scale (1 + k) x = x + scale k x := by
  simp [scale, add_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_sub_scale (k : ℂ) (x : Plane) : scale (1 - k) x = x - scale k x := by
  simp [scale, sub_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scale_bound {A F U : Finset Plane} (hm : Maximal A) (hfA : F ⊆ A) (hf : F.Nonempty)
    {k : ℂ} (hk : k ≠ 0) {c : Plane} {s K : ℝ} (hd : ∀ x ∈ F, dist x c ≤ s)
    (hsub : ∀ x ∈ F, scale k x ∈ U) (hs : ((F + U).card : ℝ) ≤ K * F.card) :
    (F.card : ℝ) ≤ K * (2 * density A * max 1 (‖k‖ * s)) := by
  let V := F.image (scale k)
  have hV : V ⊆ U := Finset.image_subset_iff.mpr hsub
  have hball : ∀ v ∈ V, dist v (scale k c) ≤ max 1 (‖k‖ * s) := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    rw [scale_dist]
    exact (mul_le_mul_of_nonneg_left (hd _ hx) (norm_nonneg _)).trans (le_max_right _ _)
  have h := transfer_maximal hm hfA hf hV (le_max_left _ _) hball hs
  rwa [show V.card = F.card from Finset.card_image_of_injective _ (scale_inj hk)] at h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scale_lower {A F U : Finset Plane} (hm : Maximal A) (hfA : F ⊆ A) (hf : F.Nonempty)
    {k : ℂ} (hk : k ≠ 0) {c : Plane} {s K M L : ℝ} (hK : 0 < K) (hM : 0 < M) (hL : 0 < L)
    (hA : density A ≤ M) (hsize : 2 * K * M * L < s) (hF : s / L ≤ F.card)
    (hd : ∀ x ∈ F, dist x c ≤ s) (hsub : ∀ x ∈ F, scale k x ∈ U)
    (hs : ((F + U).card : ℝ) ≤ K * F.card) : 1 / (2 * K * M * L) ≤ ‖k‖ := by
  have hs' : 0 < s := lt_trans (by positivity) hsize
  have h : s / L ≤ (2 * K * M) * max 1 (‖k‖ * s) := by
    calc
      _ ≤ (F.card : ℝ) := hF
      _ ≤ _ := scale_bound hm hfA hf hk hd hsub hs
      _ ≤ K * (2 * M * max 1 (‖k‖ * s)) := by gcongr
      _ = _ := by ring
  have hnot : ¬ ‖k‖ * s ≤ 1 := by
    intro hn
    rw [max_eq_left hn, mul_one] at h
    exact (not_le_of_gt hsize) ((div_le_iff₀ hL).mp h)
  rw [max_eq_right (le_of_not_ge hnot)] at h
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ hs'
  have h' := (div_le_iff₀ hL).mp h
  linarith only [h']
end Diameter100.AdditivePacking
namespace Diameter100.AdditivePacking
open scoped Pointwise ComplexConjugate
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem chord_product (u : Circle) : ‖1 - (u : ℂ)‖ * ‖1 + (u : ℂ)‖ = 2 * |(u : ℂ).im| := by
  have hnorm : (u : ℂ) * conj (u : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, mul_inv_cancel₀ (Circle.coe_ne_zero u)]
  have he : ((u : ℂ) - 1) * (1 + (u : ℂ)) = (u : ℂ) * ((u : ℂ) - conj (u : ℂ)) := by
    linear_combination hnorm
  have him : (u : ℂ) - conj (u : ℂ) = ((2 * (u : ℂ).im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
    ring
  rw [norm_sub_rev, ← norm_mul, he, norm_mul, Circle.norm_coe, one_mul, him, norm_mul]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem transverse {A F : Finset Plane} (hm : Maximal A) (hfA : F ⊆ A) (hf : F.Nonempty)
    (u : Circle) (hp : 1 + (u : ℂ) ≠ 0) (hn : 1 - (u : ℂ) ≠ 0)
    {c : Plane} {s K M L : ℝ} (hK : 0 < K) (hM : 0 < M) (hL : 0 < L)
    (hA : density A ≤ M) (hsize : 2 * K * M * L < s) (hF : s / L ≤ F.card)
    (hd : ∀ x ∈ F, dist x c ≤ s)
    (hs : ((F + (F + F.image (scale (u : ℂ)))).card : ℝ) ≤ K * F.card)
    (ht : ((F + (F - F.image (scale (u : ℂ)))).card : ℝ) ≤ K * F.card) :
    (1 / (2 * K * M * L)) ^ 2 / 2 ≤ |(u : ℂ).im| := by
  have hp' := scale_lower hm hfA hf hp hK hM hL hA hsize hF hd (fun x hx => by
    rw [one_add_scale]
    exact Finset.add_mem_add hx (Finset.mem_image_of_mem _ hx)) hs
  have hn' := scale_lower hm hfA hf hn hK hM hL hA hsize hF hd (fun x hx => by
    rw [one_sub_scale]
    exact Finset.sub_mem_sub hx (Finset.mem_image_of_mem _ hx)) ht
  have hprod := mul_le_mul hn' hp' (by positivity) (norm_nonneg _)
  rw [chord_product] at hprod
  linarith only [hprod]
end Diameter100.AdditivePacking
namespace Diameter100.Scales
open scoped Pointwise
open Metric
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem patch (S : Finset Plane) (c : Plane) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d)
    (hs : ∀ x ∈ S, dist x c ≤ r) :
    ∃ B ⊆ S, (S.card : ℝ) ≤ (4 * (r / d) + 1) ^ 2 * B.card ∧
      ∀ x ∈ B, ∀ y ∈ B, dist x y < d := by
  classical
  let v := fun x : Plane => d⁻¹ • x
  let f := fun x => gridCell (v c) (r / d) (v x)
  let Q := Finset.range (⌊4 * (r / d)⌋₊ + 1)
  let cells := Q ×ˢ Q
  have hdist (x y : Plane) : dist (v x) (v y) = dist x y / d := by
    simp [v, dist_eq_norm, ← smul_sub, norm_smul, abs_of_pos hd, div_eq_inv_mul]
  have hv (x : Plane) (hx : x ∈ S) : dist (v x) (v c) ≤ r / d := by
    rw [hdist]
    exact div_le_div_of_nonneg_right (hs x hx) hd.le
  have hmaps : ∀ x ∈ S, f x ∈ cells := fun x hx => gridCell_mem (hv x hx)
  let pop := fun i => (S.filter fun x => f x = i).card
  have hQ : 0 ∈ Q := Finset.mem_range.mpr (Nat.zero_lt_succ _)
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image cells pop ⟨(0,0), Finset.mem_product.mpr ⟨hQ, hQ⟩⟩
  let B := S.filter fun x => f x = b
  refine ⟨B, Finset.filter_subset _ _, ?_, ?_⟩
  · have hcount := card_le_of_fibers S cells f B.card hmaps (fun i hi => Nat.cast_le.mpr (hb i hi))
    have hsize : (Q.card : ℝ) ≤ 4 * (r / d) + 1 := by
      simp only [Q, Finset.card_range, Nat.cast_add, Nat.cast_one]
      gcongr
      exact Nat.floor_le (by positivity)
    calc
      _ ≤ (cells.card : ℝ) * B.card := hcount
      _ = (Q.card : ℝ) ^ 2 * B.card := by simp [cells, pow_two]
      _ ≤ _ := by gcongr
  · intro x hx y hy
    obtain ⟨hx, he⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, he'⟩ := Finset.mem_filter.mp hy
    have h := gridCell_close (hv x hx) (hv y hy) (he.trans he'.symm)
    rw [hdist] at h
    simpa using (div_lt_iff₀ hd).mp h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem separated_patch (F S B : Finset Plane) {d R r cap : ℝ} {a b : Plane}
    (hSF : S ⊆ F) (hBF : B ⊆ F) (hS : ∀ x ∈ S, dist x a ≤ R)
    (hB : ∀ x ∈ B, dist x b ≤ r)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ dist x y)
    (hdiam : ∀ u ∈ B, ∀ v ∈ B, dist u v < d)
    (hcap : DiskCap (F + F) (R + r) cap) :
    (S.card : ℝ) * B.card ≤ cap := by
  let f := fun p : Plane × Plane => p.1 + p.2
  let U := (S ×ˢ B).image f
  have hinj : Set.InjOn f (↑(S ×ˢ B) : Set (Plane × Plane)) := by
    intro p hp q hq he
    obtain ⟨hs₁, hb₁⟩ := Finset.mem_product.mp hp
    obtain ⟨hs₂, hb₂⟩ := Finset.mem_product.mp hq
    change p.1 + p.2 = q.1 + q.2 at he
    have h₁ : p.1 = q.1 := by
      by_contra hn
      have he' : p.1 - q.1 = q.2 - p.2 := by linear_combination (norm := abel) he
      have hh := hsep _ hs₁ _ hs₂ hn
      rw [dist_eq_norm, he', ← dist_eq_norm] at hh
      exact (not_lt_of_ge hh) (hdiam _ hb₂ _ hb₁)
    rw [h₁] at he
    exact Prod.ext h₁ (add_left_cancel he)
  have hU : U ⊆ F + F := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.add_mem_add (hSF (Finset.mem_product.mp hp).1) (hBF (Finset.mem_product.mp hp).2)
  have hloc : (U : Set Plane) ⊆ closedBall (a + b) (R + r) := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hs, hb⟩ := Finset.mem_product.mp hp
    exact (dist_add_add_le _ _ _ _).trans (add_le_add (hS _ hs) (hB _ hb))
  have h := hcap _ _ hU hloc
  simpa only [U, Finset.card_image_of_injOn hinj, Finset.card_product, Nat.cast_mul] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem separated_count (F S D : Finset Plane) {d R r cap : ℝ} {a b : Plane}
    (hr : 0 ≤ r) (hd : 0 < d) (hSF : S ⊆ F) (hDF : D ⊆ F)
    (hS : ∀ x ∈ S, dist x a ≤ R) (hD : ∀ x ∈ D, dist x b ≤ r)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ dist x y)
    (hcap : DiskCap (F + F) (R + r) cap) :
    (S.card : ℝ) * D.card ≤ (4 * (r / d) + 1) ^ 2 * cap := by
  obtain ⟨B, hBD, hpop, hdiam⟩ := patch D b hr hd hD
  have h := separated_patch F S B hSF (hBD.trans hDF) hS (fun x hx => hD x (hBD hx)) hsep hdiam hcap
  calc
    _ ≤ (S.card : ℝ) * ((4 * (r / d) + 1) ^ 2 * B.card) := by gcongr
    _ = (4 * (r / d) + 1) ^ 2 * (S.card * B.card : ℝ) := by ring
    _ ≤ _ := by gcongr
end Diameter100.Scales
namespace Diameter100.Scales
open scoped Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def root (F U : Finset Plane) (p : Plane) : Plane := by
  classical exact if h : ∃ x ∈ F, p - x ∈ U then h.choose else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem root_spec {F U : Finset Plane} {p : Plane} (hp : p ∈ F + U) :
    root F U p ∈ F ∧ p - root F U p ∈ U := by
  classical
  have he : ∃ x ∈ F, p - x ∈ U := by
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hp
    exact ⟨x, hx, by simpa⟩
  rw [root, dite_eq_left he]
  exact he.choose_spec
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem layer (F U G : Finset Plane) {e R d cap : ℝ} (hd : 0 < d)
    (hU : ∀ u ∈ U, ‖u‖ ≤ e) (hG : ∀ g ∈ G, ‖g‖ ≤ R)
    (hsep : ∀ g ∈ G, ∀ g' ∈ G, g ≠ g' → d + 2 * e ≤ dist g g')
    (hpack : ∀ c : Plane, ∀ S ⊆ F, (∀ x ∈ S, dist x c ≤ R + e) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ dist x y) → (S.card : ℝ) ≤ cap) :
    ((F + U).card : ℝ) * G.card ≤ ((F + U + G).card : ℝ) * cap := by
  classical
  let P := F + U
  let f := fun p : Plane × Plane => p.1 + p.2
  let x := fun p : Plane × Plane => root F U p.1
  have hf : ∀ p ∈ P ×ˢ G, f p ∈ P + G := fun _ hp =>
    Finset.add_mem_add (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2
  have hcount (y : Plane) : (((P ×ˢ G).filter fun p => f p = y).card : ℝ) ≤ cap := by
    let V := (P ×ˢ G).filter fun p => f p = y
    have data (p : Plane × Plane) (hp : p ∈ V) :
        x p ∈ F ∧ dist p.1 (x p) ≤ e ∧ p.2 ∈ G ∧ p.1 + p.2 = y := by
      obtain ⟨hs, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hv, hg⟩ := Finset.mem_product.mp hs
      obtain ⟨hF, hrem⟩ := root_spec hv
      exact ⟨hF, by simpa only [dist_eq_norm] using hU _ hrem, hg, he⟩
    have hgaps (p : Plane × Plane) (hp : p ∈ V) (q : Plane × Plane) (hq : q ∈ V) (hne : p ≠ q) :
        d ≤ dist (x p) (x q) := by
      obtain ⟨_, h₁, hpG, he⟩ := data p hp
      obtain ⟨_, h₂, hqG, he'⟩ := data q hq
      have hn : p.2 ≠ q.2 := by
        intro h
        rw [h] at he
        exact hne (Prod.ext (add_right_cancel (he.trans he'.symm)) h)
      have hh := hsep _ hpG _ hqG hn
      have hsub : p.2 - q.2 = q.1 - p.1 := by linear_combination (norm := abel) he - he'
      rw [dist_eq_norm, hsub, ← dist_eq_norm, dist_comm] at hh
      linarith only [hh, h₁, h₂, dist_triangle p.1 (x p) q.1,
        dist_triangle (x p) (x q) q.1, dist_comm (x q) q.1]
    have hinj : Set.InjOn x (V : Set (Plane × Plane)) := by
      intro p hp q hq he
      by_contra hn
      have h := hgaps p hp q hq hn
      rw [he, dist_self] at h
      exact (not_le_of_gt hd) h
    rw [← Finset.card_image_of_injOn hinj]
    apply hpack y (V.image x)
    · exact Finset.image_subset_iff.mpr fun p hp => (data p hp).1
    · intro a ha
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨_, hx, hg, he⟩ := data p hp
      have hpy : dist p.1 y = ‖p.2‖ := by rw [← he]; simp [dist_eq_norm]
      calc
        _ ≤ dist (x p) p.1 + dist p.1 y := dist_triangle _ _ _
        _ ≤ e + R := by rw [dist_comm (x p), hpy]; exact add_le_add hx (hG _ hg)
        _ = _ := add_comm _ _
    · intro a ha b hb hn
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
      exact hgaps p hp q hq (fun h => hn (congrArg x h))
  have hc := card_le_of_fibers _ _ f cap hf (fun y _ => hcount y)
  simpa only [P, Finset.card_product, Nat.cast_mul] using hc
end Diameter100.Scales
namespace Diameter100.Scales
open scoped Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_gap {a b : ℕ} (hne : a ≠ b) : 1 ≤ |(a : ℝ) - b| := by
  rcases lt_or_gt_of_ne hne with h | h
  · have ht : (a : ℝ) + 1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt h
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have ht : (b : ℝ) + 1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt h
    rw [abs_of_nonneg (by linarith)]
    linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def coefficient (u : Circle) (p : ℕ × ℕ) : ℂ := p.1 + (p.2 : ℂ) * u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coefficient_gap (u : Circle) {p q : ℕ × ℕ} (hpq : p ≠ q) :
    |(u : ℂ).im| ≤ ‖coefficient u p - coefficient u q‖ := by
  by_cases h : p.2 = q.2
  · have hn : p.1 ≠ q.1 := fun he => hpq (Prod.ext he h)
    have he : coefficient u p - coefficient u q = (((p.1 : ℝ) - q.1 : ℝ) : ℂ) := by
      simp [coefficient, h]
    rw [he, Complex.norm_real, Real.norm_eq_abs]
    exact (show |(u : ℂ).im| ≤ 1 by simpa using Complex.abs_im_le_norm (u : ℂ)).trans (nat_gap hn)
  · have he : (coefficient u p - coefficient u q).im = ((p.2 : ℝ) - q.2) * (u : ℂ).im := by
      simp [coefficient, Complex.mul_im, sub_mul]
    calc
      _ = 1 * |(u : ℂ).im| := (one_mul _).symm
      _ ≤ |(p.2 : ℝ) - q.2| * |(u : ℂ).im| := by gcongr; exact nat_gap h
      _ = |(coefficient u p - coefficient u q).im| := by rw [he, abs_mul]
      _ ≤ _ := Complex.abs_im_le_norm _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def gridPoint (u : Circle) (v : Plane) (p : ℕ × ℕ) : Plane :=
  AdditivePacking.scale (coefficient u p) v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridPoint_dist (u : Circle) (v : Plane) (p q : ℕ × ℕ) :
    dist (gridPoint u v p) (gridPoint u v q) = ‖coefficient u p - coefficient u q‖ * ‖v‖ := by
  unfold gridPoint AdditivePacking.scale
  rw [planeIso.dist_map, dist_eq_norm, ← sub_mul, norm_mul, planeIso.symm.norm_map]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridPoint_norm (u : Circle) (v : Plane) (p : ℕ × ℕ) :
    ‖gridPoint u v p‖ ≤ ((p.1 : ℝ) + p.2) * ‖v‖ := by
  unfold gridPoint AdditivePacking.scale coefficient
  rw [planeIso.norm_map, norm_mul, planeIso.symm.norm_map]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa [norm_mul] using norm_add_le (p.1 : ℂ) ((p.2 : ℂ) * (u : ℂ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def grid (H : ℕ) (u : Circle) (v : Plane) : Finset Plane :=
  ((Finset.range H) ×ˢ (Finset.range H)).image (gridPoint u v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grid_card (H : ℕ) {u : Circle} {v : Plane} (hu : (u : ℂ).im ≠ 0) (hv : v ≠ 0) :
    (grid H u v).card = H ^ 2 := by
  have hi : Function.Injective (gridPoint u v) := by
    intro p q he
    by_contra hn
    have h := mul_le_mul_of_nonneg_right (coefficient_gap u hn) (norm_nonneg v)
    rw [← gridPoint_dist, he, dist_self] at h
    exact (not_le_of_gt (mul_pos (abs_pos.mpr hu) (norm_pos_iff.mpr hv))) h
  simp [grid, Finset.card_image_of_injective _ hi, pow_two]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grid_sep (H : ℕ) (u : Circle) (v : Plane) {x y : Plane} (hx : x ∈ grid H u v)
    (hy : y ∈ grid H u v) (hne : x ≠ y) : |(u : ℂ).im| * ‖v‖ ≤ dist x y := by
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy
  rw [gridPoint_dist]
  exact mul_le_mul_of_nonneg_right (coefficient_gap u (fun h => hne (h ▸ rfl))) (norm_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grid_norm (H : ℕ) (u : Circle) (v : Plane) {x : Plane} (hx : x ∈ grid H u v) :
    ‖x‖ ≤ (2 * H : ℝ) * ‖v‖ := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
  have h₁ : (p.1 : ℝ) ≤ H := Nat.cast_le.mpr (Finset.mem_range.mp ha).le
  have h₂ : (p.2 : ℝ) ≤ H := Nat.cast_le.mpr (Finset.mem_range.mp hb).le
  exact (gridPoint_norm u v p).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
end Diameter100.Scales
namespace Diameter100.Scales
open scoped Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grid_gain (F U D : Finset Plane) (H : ℕ) (u : Circle) (v b : Plane)
    {r e R d cap gain : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (hDpos : D.Nonempty)
    (hDF : D ⊆ F) (hD : ∀ x ∈ D, dist x b ≤ r)
    (hu : (u : ℂ).im ≠ 0) (hv : v ≠ 0)
    (hU : ∀ a ∈ U, ‖a‖ ≤ e) (hR : (2 * H : ℝ) * ‖v‖ ≤ R)
    (hgap : d + 2 * e ≤ |(u : ℂ).im| * ‖v‖)
    (hc : DiskCap (F + F) (R + e + r) cap)
    (hbalance : gain * ((4 * (r / d) + 1) ^ 2 * cap) ≤ (H : ℝ) ^ 2 * D.card)
    (hpos : 0 < (4 * (r / d) + 1) ^ 2 * cap) :
    gain * (F + U).card ≤ ((F + U + grid H u v).card : ℝ) := by
  let f := (4 * (r / d) + 1) ^ 2 * cap
  have hpop : 0 < (D.card : ℝ) := Nat.cast_pos.mpr hDpos.card_pos
  have hpack (c : Plane) (S : Finset Plane) (hSF : S ⊆ F)
      (hs : ∀ x ∈ S, dist x c ≤ R + e)
      (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ dist x y) :
      (S.card : ℝ) ≤ f / D.card :=
    (le_div_iff₀ hpop).mpr (separated_count F S D hr hd hSF hDF hs hD hsep hc)
  have h := layer F U (grid H u v) hd hU (fun g hg => (grid_norm H u v hg).trans hR)
    (fun _ hx _ hy hn => hgap.trans (grid_sep H u v hx hy hn)) hpack
  rw [grid_card H hu hv, Nat.cast_pow] at h
  have he := (le_div_iff₀ hpop).mp (show ((F + U).card : ℝ) * (H : ℝ) ^ 2 ≤
    (F + U + grid H u v).card * f / D.card by simpa only [mul_div_assoc] using h)
  apply le_of_mul_le_mul_right _ hpos
  change gain * (F + U).card * f ≤ _
  calc
    _ = ((F + U).card : ℝ) * (gain * f) := by ring
    _ ≤ ((F + U).card : ℝ) * ((H : ℝ) ^ 2 * D.card) := by gcongr
    _ = ((F + U).card : ℝ) * (H : ℝ) ^ 2 * D.card := by ring
    _ ≤ _ := he
end Diameter100.Scales
namespace Diameter100.Scales
open scoped Pointwise
open Metric
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem long_chord {F D : Finset Plane} (hD : D ⊆ F) {c : Plane} {r t cap : ℝ}
    (hball : ∀ x ∈ D, dist x c ≤ r) (ht : DiskCap F t cap)
    (hc : cap < (D.card : ℝ)) (hn : 0 ≤ cap) :
    ∃ x ∈ D, ∃ y ∈ D, t < ‖x - y‖ ∧ ‖x - y‖ ≤ 2 * r := by
  have hpos : 0 < D.card := Nat.cast_pos.mp (hn.trans_lt hc)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  by_contra! h
  apply (not_le_of_gt hc) (ht x D hD ?_)
  intro y hy
  apply mem_closedBall.mpr
  rw [dist_comm, dist_eq_norm]
  by_contra! hh
  have he := h x hx y hy hh
  rw [← dist_eq_norm] at he
  linarith only [he, dist_triangle x c y, hball x hx, hball y hy, dist_comm c y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem radius_sum (r : ℕ → ℝ) {q : ℝ} (hq : 0 ≤ q) (hr : ∀ j, 0 ≤ r j)
    (t : ℕ) (hstep : ∀ j < t, r j ≤ q * r (j+1)) :
    (1 - q) * ∑ j ∈ Finset.range t, r j ≤ q * r t := by
  induction t with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
    exact mul_nonneg hq (hr 0)
  | succ t ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h := hstep t (Nat.lt_succ_self t)
    have ih' := ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
    linarith only [ih', h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def gridSum (G : ℕ → Finset Plane) : ℕ → Finset Plane
  | 0 => {0}
  | t+1 => gridSum G t + G t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridSum_norm (G : ℕ → Finset Plane) (rad : ℕ → ℝ)
    (t : ℕ) (h : ∀ i < t, ∀ g ∈ G i, ‖g‖ ≤ rad i) :
    ∀ x ∈ gridSum G t, ‖x‖ ≤ ∑ j ∈ Finset.range t, rad j := by
  induction t with
  | zero =>
    intro x hx
    have he : x = 0 := Finset.mem_singleton.mp hx
    simp [he]
  | succ t ih =>
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
    rw [Finset.sum_range_succ]
    exact (norm_add_le a b).trans (add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)) _ ha) (h _ (Nat.lt_succ_self t) _ hb))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem successive_gain (G : ℕ → Finset Plane) (F : Finset Plane) {g : ℝ} (hg : 0 ≤ g)
    (t : ℕ) (hl : ∀ j < t, g * (F + gridSum G j).card ≤ ((F + gridSum G j + G j).card : ℝ)) :
    (F.card : ℝ) * g ^ t ≤ ((F + gridSum G t).card : ℝ) := by
  induction t with
  | zero => simp [gridSum]
  | succ t ih =>
    rw [pow_succ']
    calc
      _ = g * ((F.card : ℝ) * g ^ t) := by ring
      _ ≤ g * (F + gridSum G t).card := by
        apply mul_le_mul_of_nonneg_left _ hg
        exact ih (fun j hj => hl j (Nat.lt_succ_of_lt hj))
      _ ≤ _ := by simpa only [gridSum, add_assoc] using hl t (Nat.lt_succ_self t)
end Diameter100.Scales
namespace Diameter100.Scales
open scoped Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_vector (F D : Finset Plane) (b : Plane) {W r : ℝ}
    (hW : 2 ≤ W) (hr : W ^ 6 ≤ r) (hDF : D ⊆ F)
    (hpop : r / W ^ 4 ≤ D.card) (hball : ∀ x ∈ D, dist x b ≤ r)
    (hcap : ∀ t, 1 ≤ t → DiskCap F t (W * t)) :
    ∃ v ∈ F - F, r / W ^ 6 < ‖v‖ ∧ ‖v‖ ≤ 2 * r := by
  have hw : 0 < W := by positivity
  have hr' : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hn : 1 ≤ r / W ^ 6 := (one_le_div (by positivity)).mpr hr
  have hm : W * (r / W ^ 6) < r / W ^ 4 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
    have h : W ^ 5 < W ^ 6 := by
      rw [pow_succ W 5]
      nlinarith only [mul_pos (pow_pos hw 5) (show 0 < W - 1 by linarith)]
    nlinarith only [mul_pos hr' (sub_pos.mpr h)]
  obtain ⟨x, hx, y, hy, hl, hu⟩ := long_chord hDF hball (hcap _ hn) (hm.trans_le hpop) (by positivity)
  exact ⟨x - y, Finset.sub_mem_sub (hDF hx) (hDF hy), hl, hu⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dense_gain (F U D : Finset Plane) (H : ℕ) (u : Circle) (v b : Plane) {W r : ℝ}
    (hW : 2 ≤ W) (hH : 1 ≤ H) (hr : 0 < r) (hF : F.Nonempty)
    (hDF : D ⊆ F) (hD : ∀ x ∈ D, dist x b ≤ r) (hpop : r / W ^ 4 ≤ D.card)
    (hu : 1 / W ≤ |(u : ℂ).im|) (hv : r / W ^ 6 < ‖v‖) (hlen : ‖v‖ ≤ 2 * r)
    (hU : ∀ a ∈ U, ‖a‖ ≤ r / (8 * W ^ 7))
    (hscale : 1 ≤ r) (hcap : ∀ t, 1 ≤ t → DiskCap F t (W * t))
    (hsum : ((F + (F + F)).card : ℝ) ≤ W * F.card) :
    ((H : ℝ) / (1000 * W ^ 20)) * (F + U).card ≤ ((F + U + grid H u v).card : ℝ) := by
  have hw : 0 < W := by positivity
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  let e := r / (8 * W ^ 7)
  let d := r / (2 * W ^ 7)
  let R := 4 * (H : ℝ) * r
  let cap := W * (W * (R + e + r))
  have he : 0 < e := by unfold e; positivity
  have hd : 0 < d := by unfold d; positivity
  have hR : 0 < R := by unfold R; positivity
  have hcap' : DiskCap (F + F) (R + e + r) cap :=
    sumset_diskCap hF (by positivity) (hcap _ (by linarith)) hsum
  have he' : e ≤ r := div_le_self hr.le (by
    have := one_le_pow₀ (show 1 ≤ W by linarith) (n := 7)
    linarith)
  have hbound : cap ≤ W * (W * (6 * H * r)) := by
    have hHr : r ≤ (H : ℝ) * r := le_mul_of_one_le_left hr.le hH'
    unfold cap R
    gcongr
    linarith
  have hgap : d + 2 * e ≤ |(u : ℂ).im| * ‖v‖ := by
    calc
      _ ≤ (1 / W) * (r / W ^ 6) := by unfold d e; field_simp; linarith
      _ ≤ _ := mul_le_mul hu hv.le (by positivity) (abs_nonneg _)
  have hfactor : 4 * (r / d) + 1 ≤ 9 * W ^ 7 := by
    have heq : r / d = 2 * W ^ 7 := by unfold d; field_simp
    rw [heq]
    linarith only [one_le_pow₀ (show 1 ≤ W by linarith) (n := 7)]
  have hRad : (2 * H : ℝ) * ‖v‖ ≤ R := by
    unfold R
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) H) (sub_nonneg.mpr hlen)]
  apply grid_gain F U D H u v b hr.le hd (Finset.card_pos.mp (Nat.cast_pos.mp
    (lt_of_lt_of_le (by positivity) hpop))) hDF hD
    (abs_pos.mp (lt_of_lt_of_le (by positivity) hu)) (norm_pos_iff.mp (lt_trans (by positivity : 0 < r / W ^ 6) hv))
    hU hRad hgap hcap' _ (by unfold cap; positivity)
  calc
    _ ≤ ((H : ℝ) / (1000 * W ^ 20)) * ((9 * W ^ 7) ^ 2 * (W * (W * (6 * H * r)))) := by gcongr
    _ ≤ (H : ℝ) ^ 2 * (r / W ^ 4) := by
      field_simp
      nlinarith only [mul_nonneg (sq_nonneg (H : ℝ)) hr.le]
    _ ≤ _ := by gcongr
end Diameter100.Scales
namespace Diameter100.Scales
open scoped Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridPoint_eq (u : Circle) (v : Plane) (p : ℕ × ℕ) :
    gridPoint u v p = p.1 • v + p.2 • AdditivePacking.scale (u : ℂ) v := by
  apply planeIso.symm.injective
  simp [gridPoint, coefficient, AdditivePacking.scale, nsmul_eq_mul, add_mul, mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grid_in_sum (Z : Finset Plane) (H : ℕ) (u : Circle) (v : Plane)
    (hv : v ∈ Z) (hrot : AdditivePacking.scale (u : ℂ) v ∈ Z) (h0 : 0 ∈ Z) :
    grid H u v ⊆ (2 * H) • Z := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
  rw [gridPoint_eq, two_mul, add_nsmul]
  exact Finset.add_mem_add
    (Finset.nsmul_subset_nsmul_right h0 (Finset.mem_range.mp ha).le (Finset.nsmul_mem_nsmul hv))
    (Finset.nsmul_subset_nsmul_right h0 (Finset.mem_range.mp hb).le (Finset.nsmul_mem_nsmul hrot))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridSum_subset (Z : Finset Plane) (G : ℕ → Finset Plane) (m t : ℕ)
    (h : ∀ i < t, G i ⊆ m • Z) : gridSum G t ⊆ (t * m) • Z := by
  induction t with
  | zero => simp [gridSum]
  | succ t ih =>
    rw [Nat.succ_mul, add_nsmul]
    exact Finset.add_subset_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h t (Nat.lt_succ_self t))
end Diameter100.Scales
namespace Diameter100.Scales
open scoped Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem previous_grids (G : ℕ → Finset Plane) (r : ℕ → ℝ) (j H : ℕ) {W : ℝ}
    (hW : 2 ≤ W) (hH : 1 ≤ H) (hr : ∀ i, 0 ≤ r i)
    (hstep : ∀ i < j, 64 * (H : ℝ) * W ^ 7 * r i ≤ r (i + 1))
    (hG : ∀ i < j, ∀ g ∈ G i, ‖g‖ ≤ (4 * H : ℝ) * r i) :
    ∀ x ∈ gridSum G j, ‖x‖ ≤ r j / (8 * W ^ 7) := by
  let q := 1 / (64 * (H : ℝ) * W ^ 7)
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hq : 0 < q := by unfold q; positivity
  have hden : 2 ≤ 64 * (H : ℝ) * W ^ 7 := by
    have he : (1 : ℝ) * 1 ≤ H * W ^ 7 :=
      mul_le_mul hH' (one_le_pow₀ (show 1 ≤ W by linarith)) zero_le_one (Nat.cast_nonneg _)
    linarith
  have hsmall : q ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hden
  have hs : ∀ i < j, r i ≤ q * r (i+1) := by
    intro i hi
    unfold q
    rw [one_div_mul_eq_div]
    exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm (r i)] using hstep i hi)
  have hsum := radius_sum r hq.le hr j hs
  have h' : (∑ i ∈ Finset.range j, r i) ≤ 2 * (q * r j) := by
    have h0 : 0 ≤ ∑ i ∈ Finset.range j, r i := Finset.sum_nonneg (fun i _ => hr i)
    nlinarith only [hsum, mul_nonneg (sub_nonneg.mpr hsmall) h0]
  intro x hx
  have h := gridSum_norm G (fun i => (4 * H : ℝ) * r i) j hG x hx
  rw [← Finset.mul_sum] at h
  calc
    _ ≤ _ := h
    _ ≤ (4 * H : ℝ) * (2 * (q * r j)) := by gcongr
    _ = _ := by unfold q; field_simp; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Dense (F : Finset Plane) (W r : ℝ) : Prop :=
  ∃ b : Plane, ∃ D ⊆ F, r / W ^ 2 ≤ (D.card : ℝ) ∧ ∀ x ∈ D, dist x b ≤ r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scale_growth (F S : Finset Plane) (u : Circle) (H t : ℕ) (W : ℝ) (r : ℕ → ℝ)
    (hW : 2 ≤ W) (hH : 1 ≤ H) (hne : F.Nonempty) (h0 : 0 ∈ S)
    (hu : 1 / W ≤ |(u : ℂ).im|) (hr : ∀ j, 0 ≤ r j)
    (hwide : ∀ j < t, 1 ≤ r j)
    (hstep : ∀ j, j+1 < t → 64 * (H : ℝ) * W ^ 7 * r j ≤ r (j+1))
    (hD : ∀ j < t, ∃ (D : Finset Plane) (b v : Plane), D ⊆ F ∧ r j / W ^ 4 ≤ (D.card : ℝ) ∧
      (∀ x ∈ D, dist x b ≤ r j) ∧ v ∈ S ∧ AdditivePacking.scale (u : ℂ) v ∈ S ∧
      r j / W ^ 6 < ‖v‖ ∧ ‖v‖ ≤ 2 * r j)
    (hcap : ∀ s, 1 ≤ s → DiskCap F s (W * s))
    (hsum : ((F + (F + F)).card : ℝ) ≤ W * F.card) :
    (F.card : ℝ) * ((H : ℝ) / (1000 * W ^ 20)) ^ t ≤
      ((F + (t * (2 * H)) • S).card : ℝ) := by
  classical
  have hall : ∀ j : ℕ, ∃ (D : Finset Plane) (b v : Plane), j < t → D ⊆ F ∧
      r j / W ^ 4 ≤ (D.card : ℝ) ∧ (∀ x ∈ D, dist x b ≤ r j) ∧
      v ∈ S ∧ AdditivePacking.scale (u : ℂ) v ∈ S ∧ r j / W ^ 6 < ‖v‖ ∧ ‖v‖ ≤ 2 * r j := by
    intro j
    by_cases hj : j < t
    · obtain ⟨D, b, v, hd⟩ := hD j hj
      exact ⟨D, b, v, fun _ => hd⟩
    · exact ⟨∅, 0, 0, fun h => (hj h).elim⟩
  choose D b v hdata using hall
  let G := fun j => grid H u (v j)
  have hnorm : ∀ i < t, ∀ g ∈ G i, ‖g‖ ≤ (4 * H : ℝ) * r i := by
    intro i hi g hg
    obtain ⟨_, _, _, _, _, _, hl⟩ := hdata i hi
    calc
      _ ≤ _ := grid_norm H u (v i) hg
      _ ≤ (2 * H : ℝ) * (2 * r i) := by gcongr
      _ = _ := by ring
  have hgain := successive_gain G F (g := (H : ℝ) / (1000 * W ^ 20)) (by positivity) t (by
    intro j hj
    obtain ⟨hDF, hp, hb, _, _, hv, hl⟩ := hdata j hj
    have he := previous_grids G r j H hW hH hr
      (fun i hi => hstep i (lt_of_le_of_lt (Nat.succ_le_of_lt hi) hj))
      (fun i hi => hnorm i (lt_trans hi hj))
    have h1 := hwide j hj
    exact dense_gain F (gridSum G j) (D j) H u (v j) (b j) hW hH (by linarith) hne hDF hb hp
      hu hv hl he h1 hcap hsum)
  have hdiff : ∀ j < t, G j ⊆ (2 * H) • S := by
    intro j hj
    obtain ⟨_, _, _, hv, hrot, _, _⟩ := hdata j hj
    exact grid_in_sum S H u (v j) hv hrot h0
  exact hgain.trans (Nat.cast_le.mpr (Finset.card_le_card
    (Finset.add_subset_add_left (gridSum_subset _ G _ t hdiff))))
end Diameter100.Scales
namespace Diameter100.Scales
open scoped Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem covered_directions (F V P D : Finset Plane) (u : Circle) (b : Plane) {r W : ℝ}
    (hW : 2 ≤ W) (hr : W ^ 6 ≤ r) (hDF : D ⊆ F) (hpop : r / W ^ 2 ≤ D.card)
    (hball : ∀ x ∈ D, dist x b ≤ r) (hcover : F ⊆ V + P)
    (hrot : ∀ x ∈ F, AdditivePacking.scale (u : ℂ) x ∈ V + P)
    (hV : (V.card : ℝ) ≤ W) (hcap : ∀ s, 1 ≤ s → DiskCap F s (W * s)) :
    ∃ (B : Finset Plane) (v : Plane), B ⊆ F ∧ r / W ^ 4 ≤ (B.card : ℝ) ∧
      (∀ x ∈ B, dist x b ≤ r) ∧ v ∈ P - P ∧ AdditivePacking.scale (u : ℂ) v ∈ P - P ∧
      r / W ^ 6 < ‖v‖ ∧ ‖v‖ ≤ 2 * r := by
  classical
  have hw : 0 < W := by positivity
  have hr' : 0 < r := lt_of_lt_of_le (by positivity) hr
  let R := AdditivePacking.scale (u : ℂ)
  let f := fun x : Plane => (root V P x, root V P (R x))
  have hf : ∀ x ∈ D, f x ∈ V ×ˢ V := fun x hx => Finset.mem_product.mpr
    ⟨(root_spec (hcover (hDF hx))).1, (root_spec (hrot x (hDF hx))).1⟩
  let pop := fun i => (D.filter fun x => f x = i).card
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hpop))
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image (V ×ˢ V) pop ⟨f z, hf z hz⟩
  let B := D.filter fun x => f x = a
  have hBD : B ⊆ D := Finset.filter_subset _ _
  have hbnd : (D.card : ℝ) ≤ W ^ 2 * B.card := by
    have h := card_le_of_fibers D (V ×ˢ V) f B.card hf (fun i hi => Nat.cast_le.mpr (ha i hi))
    rw [Finset.card_product, Nat.cast_mul, ← pow_two] at h
    exact h.trans (by gcongr)
  have hBpop : r / W ^ 4 ≤ B.card := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h := (div_le_iff₀ (by positivity)).mp (hpop.trans hbnd)
    linarith only [h]
  have hcapB (s : ℝ) (hs : 1 ≤ s) : DiskCap B s (W * s) :=
    fun c E hE he => hcap s hs c E ((hE.trans hBD).trans hDF) he
  obtain ⟨v, hv, hl, hh⟩ := choose_vector B B b hW hr (by rfl) hBpop (fun x hx => hball x (hBD hx)) hcapB
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_sub.mp hv
  have he := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  have h₁ : root V P x = root V P y := congrArg Prod.fst he
  have h₂ : root V P (R x) = root V P (R y) := congrArg Prod.snd he
  have diff {a b : Plane} (ha : a ∈ V + P) (hb : b ∈ V + P) (h : root V P a = root V P b) :
      a - b ∈ P - P := by
    have he : a - b = (a - root V P a) - (b - root V P b) := by rw [h]; abel
    rw [he]
    exact Finset.sub_mem_sub (root_spec ha).2 (root_spec hb).2
  refine ⟨B, x-y, hBD.trans hDF, hBpop, fun x hx => hball x (hBD hx),
    diff (hcover (hDF (hBD hx))) (hcover (hDF (hBD hy))) h₁, ?_, hl, hh⟩
  have hlin : R (x-y) = R x - R y := by simp [R, AdditivePacking.scale, mul_sub]
  rw [show AdditivePacking.scale (u : ℂ) (x-y) = R x - R y from hlin]
  exact diff (hrot _ (hDF (hBD hx))) (hrot _ (hDF (hBD hy))) h₂
end Diameter100.Scales

