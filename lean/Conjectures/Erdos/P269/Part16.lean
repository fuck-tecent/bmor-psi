import Conjectures.Erdos.P269.Part15
noncomputable section
/- Inlined local module SourceStagePacket. -/
section



/-! An aligned packet identity for an arbitrary list of inherited pure tests. -/

namespace Erdos269Proof

open scoped BigOperators

abbrev SourceStageMasks (X : Type*) := List (X → ℤ → ℤ → Prop)

noncomputable def sourceStageMaskValue {X : Type*} (masks : SourceStageMasks X)
    (x : X) (h m : ℤ) : ℤ :=
  predicateBit (∀ f ∈ masks, f x h m)

def sourceStageShiftMasks {X : Type*} (masks : SourceStageMasks X) (e : ℤ) :
    SourceStageMasks X := masks.map (fun f x h m => f x (h + m * e) m)

theorem sourceStageShiftMasks_value {X : Type*} (masks : SourceStageMasks X) (e : ℤ)
    (x : X) (h m : ℤ) :
    sourceStageMaskValue (sourceStageShiftMasks masks e) x h m =
      sourceStageMaskValue masks x (h + m * e) m := by
  simp [sourceStageShiftMasks, sourceStageMaskValue]

theorem sourceStageMaskValue_periodic {X : Type*} (masks : SourceStageMasks X) (e : ℤ)
    (x : X) (h m : ℤ)
    (hperiod : ∀ f ∈ masks, f x (h + m * e) m ↔ f x h m) :
    sourceStageMaskValue masks x (h + m * e) m = sourceStageMaskValue masks x h m := by
  unfold sourceStageMaskValue
  congr 1
  apply propext
  constructor
  · exact fun hall f hf => (hperiod f hf).mp (hall f hf)
  · exact fun hall f hf => (hperiod f hf).mpr (hall f hf)

noncomputable def sourceStageAlignedCount {X : Type*} {k n : ℕ}
    (R : SourceStageRows X k n) (masks : SourceStageMasks X) (B : SourceStageBands n)
    (x : X) (h m e : ℤ) (d : Fin k → ℤ) : ℤ :=
  sourceStageMaskValue masks x (h + m * e) m *
    ∑ z ∈ R.clip x m, sourceStageBandProduct B
      (fun j => R.raw j x (z + m • d) (h + m * e)) m

theorem sourceStageAlignedCount_freeze {X : Type*} {k n : ℕ}
    (R : SourceStageRows X k n) (masks : SourceStageMasks X) (B : SourceStageBands n)
    (x : X) (h m e : ℤ) (d : Fin k → ℤ) :
    sourceStageAlignedCount R masks B x h m e d =
      sourceStageAlignedCount R (sourceStageShiftMasks masks e)
        (sourceStageShiftBands B (R.increment e d)) x h m 0 0 := by
  unfold sourceStageAlignedCount
  simp only [mul_zero, add_zero, smul_zero, sourceStageShiftMasks_value]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  unfold sourceStageBandProduct
  apply Finset.prod_congr rfl
  intro j _
  unfold sourceStageBandValue sourceStageShiftBands
  simp only [sourceStageBandHolds_shift, R.raw_translate]

theorem sourceStageAlignedCount_pair {X : Type*} {k n : ℕ}
    (R : SourceStageRows X k n) (masks : SourceStageMasks X) (B : SourceStageBands n)
    (x : X) (h m e E : ℤ) (d D : Fin k → ℤ)
    (hperiod : ∀ f ∈ masks, ∀ H : ℤ, f x (H + m * e) m ↔ f x H m) :
    sourceStageAlignedCount R masks B x h m (E + e) (D + d) -
        sourceStageAlignedCount R masks B x h m E D =
      ((sourceStageBandChildren B (R.increment e d)).map (fun child =>
        -child.1 * sourceStageAlignedCount R masks child.2 x h m E D)).sum := by
  unfold sourceStageAlignedCount
  simp only [mul_add, ← add_assoc, smul_add]
  rw [sourceStageMaskValue_periodic masks e x (h + m * E) m (fun f hf => hperiod f hf _),
    ← mul_sub, ← Finset.sum_sub_distrib]
  have hswap (children : List (ℤ × SourceStageBands n)) :
      (children.map (fun child => sourceStageMaskValue masks x (h + m * E) m *
        (-child.1 * ∑ z ∈ R.clip x m, sourceStageBandProduct child.2
          (fun j => R.raw j x (z + m • D) (h + m * E)) m))).sum =
      sourceStageMaskValue masks x (h + m * E) m *
        ∑ z ∈ R.clip x m, (children.map (fun child => -child.1 *
          sourceStageBandProduct child.2 (fun j => R.raw j x (z + m • D) (h + m * E)) m)).sum := by
    rw [List.sum_map_mul_left]
    congr 1
    induction children with
    | nil => simp
    | cons child rest ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      rw [ih, Finset.mul_sum]
  have hmove :
      ((sourceStageBandChildren B (R.increment e d)).map (fun child =>
        -child.1 * (sourceStageMaskValue masks x (h + m * E) m *
          ∑ z ∈ R.clip x m, sourceStageBandProduct child.2
            (fun j => R.raw j x (z + m • D) (h + m * E)) m))).sum =
      sourceStageMaskValue masks x (h + m * E) m *
        ∑ z ∈ R.clip x m, ((sourceStageBandChildren B (R.increment e d)).map (fun child =>
          -child.1 * sourceStageBandProduct child.2
            (fun j => R.raw j x (z + m • D) (h + m * E)) m)).sum := by
    rw [← hswap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro child _
    ring
  rw [hmove]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  have hneg :
      ((sourceStageBandChildren B (R.increment e d)).map (fun child =>
          -child.1 * sourceStageBandProduct child.2
            (fun j => R.raw j x (z + m • D) (h + m * E)) m)).sum =
      -((sourceStageBandChildren B (R.increment e d)).map (fun child =>
          child.1 * sourceStageBandProduct child.2
            (fun j => R.raw j x (z + m • D) (h + m * E)) m)).sum := by
    rw [← neg_one_mul (_ : ℤ), ← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro child _
    ring
  rw [hneg, sourceStageBandChildren_eval, neg_sub]
  congr 1
  unfold sourceStageBandProduct
  apply Finset.prod_congr rfl
  intro j _
  unfold sourceStageBandValue sourceStageShiftBands
  simp only [sourceStageBandHolds_shift, R.raw_translate]

noncomputable def sourceStagePacketSum {ι : Type*} (U : Finset ι) (f : Finset ι → ℤ) : ℤ :=
  ∑ S ∈ U.powerset, (-1 : ℤ) ^ (U.card - S.card) * f S

theorem sourceStagePacketSum_insert {ι : Type*} [DecidableEq ι]
    (U : Finset ι) {a : ι} (ha : a ∉ U) (f : Finset ι → ℤ) :
    sourceStagePacketSum (insert a U) f =
      sourceStagePacketSum U (fun S => f (insert a S) - f S) := by
  unfold sourceStagePacketSum
  rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  have hs := Finset.mem_powerset.mp hS
  have hcard : S.card ≤ U.card := Finset.card_le_card hs
  have hna : a ∉ S := fun h => ha (hs h)
  rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hna]
  have hsucc : U.card + 1 - S.card = U.card - S.card + 1 := by omega
  rw [hsucc, pow_succ]
  simp only [Nat.add_sub_add_right]
  ring

theorem sourceStagePacketSum_list {ι T : Type*} (U : Finset ι) (L : List T)
    (f : T → Finset ι → ℤ) :
    sourceStagePacketSum U (fun S => (L.map (fun t => f t S)).sum) =
      (L.map (fun t => sourceStagePacketSum U (f t))).sum := by
  unfold sourceStagePacketSum
  induction L with
  | nil => simp
  | cons t rest ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]

theorem sourceStagePacketSum_mul {ι : Type*} (U : Finset ι) (c : ℤ) (f : Finset ι → ℤ) :
    sourceStagePacketSum U (fun S => c * f S) = c * sourceStagePacketSum U f := by
  unfold sourceStagePacketSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  ring

theorem sourceStagePacketSum_congr {ι : Type*} (U : Finset ι) (f g : Finset ι → ℤ)
    (h : ∀ S ⊆ U, f S = g S) :
    sourceStagePacketSum U f = sourceStagePacketSum U g := by
  unfold sourceStagePacketSum
  apply Finset.sum_congr rfl
  intro S hs
  rw [h S (Finset.mem_powerset.mp hs)]

def sourceStageOffset {ι G : Type*} [AddCommMonoid G] (e : ι → G) (S : Finset ι) : G :=
  ∑ a ∈ S, e a

theorem sourceStagePacket_pair {ι X : Type*} [DecidableEq ι] {k n : ℕ}
    (R : SourceStageRows X k n) (masks : SourceStageMasks X) (B : SourceStageBands n)
    (U : Finset ι) {a : ι} (ha : a ∉ U) (e : ι → ℤ) (d : ι → Fin k → ℤ)
    (x : X) (h m : ℤ)
    (hperiod : ∀ f ∈ masks, ∀ H : ℤ, f x (H + m * e a) m ↔ f x H m) :
    sourceStagePacketSum (insert a U) (fun S =>
      sourceStageAlignedCount R masks B x h m (sourceStageOffset e S) (sourceStageOffset d S)) =
      ((sourceStageBandChildren B (R.increment (e a) (d a))).map (fun child =>
        -child.1 * sourceStagePacketSum U (fun S => sourceStageAlignedCount R masks child.2
          x h m (sourceStageOffset e S) (sourceStageOffset d S)))).sum := by
  rw [sourceStagePacketSum_insert U ha]
  calc
    _ = sourceStagePacketSum U (fun S =>
        ((sourceStageBandChildren B (R.increment (e a) (d a))).map (fun child =>
          -child.1 * sourceStageAlignedCount R masks child.2
            x h m (sourceStageOffset e S) (sourceStageOffset d S))).sum) := by
      apply sourceStagePacketSum_congr
      intro S hs
      have hna : a ∉ S := fun h => ha (hs h)
      simp only [sourceStageOffset, Finset.sum_insert hna]
      rw [add_comm (e a), add_comm (d a)]
      exact sourceStageAlignedCount_pair R masks B x h m (e a) (∑ j ∈ S, e j)
        (d a) (∑ j ∈ S, d j) hperiod
    _ = _ := by
      rw [sourceStagePacketSum_list]
      apply congrArg List.sum
      apply List.map_congr_left
      intro child _
      exact sourceStagePacketSum_mul U (-child.1) _

end Erdos269Proof

end

/- Inlined local module SourceStageDescent. -/
section


/-! Width descent over a single finite packet, with exact expansion of every unused bit. -/

namespace Erdos269Proof

open scoped BigOperators

structure SourceStageLeaf (X : Type*) (n : ℕ) where
  weight : ℤ
  masks : SourceStageMasks X
  bands : SourceStageBands n
  tuple : Fin n → ℕ

noncomputable def SourceStageLeaf.value {X : Type*} {k n : ℕ} (leaf : SourceStageLeaf X n)
    (R : SourceStageRows X k n) (x : X) (h m : ℤ) : ℤ :=
  leaf.weight * sourceStageAlignedCount R leaf.masks leaf.bands x h m 0 0

theorem sourceStageBandChild_decrease {X : Type*} {k n : ℕ} (R : SourceStageRows X k n)
    (allowed : ℤ → Prop) (bandWidth : Fin n → ℕ → ℝ) (tuple : Fin n → ℕ)
    (B : SourceStageBands n) (δ : Fin n → ℝ)
    (hwidth : ∀ i, R.hasWidth allowed i (B i) (bandWidth i (tuple i)))
    (hpos : ∀ i, 0 < tuple i)
    (herror : ∀ i (m : ℤ), allowed m →
      |(m : ℝ) * δ i| ≤ bandWidth i (tuple i - 1))
    {child : ℤ × SourceStageBands n} (hc : child ∈ sourceStageBandChildren B δ) :
    ∃ next : Fin n → ℕ, (∀ i, next i ≤ tuple i) ∧ (∑ i, next i) < ∑ i, tuple i ∧
      ∀ i, R.hasWidth allowed i (child.2 i) (bandWidth i (next i)) := by
  classical
  simp only [sourceStageBandChildren, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨j, _, piece, hp, rfl⟩ := hc
  let next : Fin n → ℕ := Function.update tuple j (tuple j - 1)
  have hle : ∀ i, next i ≤ tuple i := by
    intro i
    by_cases hij : i = j
    · simp [next, hij]
    · simp [next, hij]
  have hlt : next j < tuple j := by
    simp only [next, Function.update_self]
    have := hpos j
    omega
  refine ⟨next, hle, width_potential_strictly_decreases tuple next j hle hlt, ?_⟩
  intro i
  by_cases hij : i = j
  · subst i
    simp only [sourceStageMixedBands, next, Function.update_self]
    exact R.hasWidth_strip hp (herror j)
  · simp only [sourceStageMixedBands, ite_eq_right hij, next, Function.update_of_ne hij]
    split
    · exact hwidth i
    · exact R.hasWidth_shift (hwidth i) (δ i)

theorem sourceStage_width_descent {ι X : Type*} [DecidableEq ι] {k n : ℕ}
    (R : SourceStageRows X k n) (allowed : ℤ → Prop) (good : X → ℤ → ℤ → Prop)
    (masks : SourceStageMasks X) (e : ι → ℤ) (d : ι → Fin k → ℤ)
    (bandWidth : Fin n → ℕ → ℝ) (top : Fin n → ℕ)
    (short : (Fin n → ℕ) → Prop) (slot : (Fin n → ℕ) → ι)
    (hinjective : Set.InjOn slot {t | ∀ i, t i ≤ top i})
    (hshort : ∀ t, (∀ i, t i ≤ top i) → short t → ∀ i, 0 < t i)
    (hperiod : ∀ t, (∀ i, t i ≤ top i) → short t →
      ∀ x h m, good x h m → allowed m →
      ∀ f ∈ masks, ∀ H : ℤ, f x (H + m * e (slot t)) m ↔ f x H m)
    (herror : ∀ t, (∀ i, t i ≤ top i) → short t →
      ∀ i (m : ℤ), allowed m →
        |(m : ℝ) * R.increment (e (slot t)) (d (slot t)) i| ≤ bandWidth i (t i - 1))
    (tuple : Fin n → ℕ) (B : SourceStageBands n) (U : Finset ι)
    (hvalid : ∀ i, tuple i ≤ top i)
    (hwidth : ∀ i, R.hasWidth allowed i (B i) (bandWidth i (tuple i)))
    (havailable : ∀ t, (∀ i, t i ≤ top i) → (∑ i, t i) ≤ ∑ i, tuple i →
      short t → slot t ∈ U) :
    ∃ leaves : List (SourceStageLeaf X n),
      (∀ l ∈ leaves, (∀ i, l.tuple i ≤ tuple i) ∧ ¬ short l.tuple ∧
        (∀ i, R.hasWidth allowed i (l.bands i) (bandWidth i (l.tuple i))) ∧
        ∃ S ⊆ U, l.masks = sourceStageShiftMasks masks (sourceStageOffset e S)) ∧
      ∀ x h m, good x h m → allowed m →
        sourceStagePacketSum U (fun S => sourceStageAlignedCount R masks B x h m
          (sourceStageOffset e S) (sourceStageOffset d S)) =
        (leaves.map (fun l => l.value R x h m)).sum := by
  classical
  induction ht : (∑ i, tuple i) using Nat.strong_induction_on generalizing tuple B U with
  | _ t ih =>
    by_cases hs : short tuple
    · let a := slot tuple
      have ha : a ∈ U := havailable tuple hvalid le_rfl hs
      let V := U.erase a
      let δ := R.increment (e a) (d a)
      let children := sourceStageBandChildren B δ
      have hchild (child : ℤ × SourceStageBands n) (hc : child ∈ children) :
          ∃ leaves : List (SourceStageLeaf X n),
            (∀ l ∈ leaves, (∀ i, l.tuple i ≤ tuple i) ∧ ¬ short l.tuple ∧
              (∀ i, R.hasWidth allowed i (l.bands i) (bandWidth i (l.tuple i))) ∧
              ∃ S ⊆ V, l.masks = sourceStageShiftMasks masks (sourceStageOffset e S)) ∧
            ∀ x h m, good x h m → allowed m →
              sourceStagePacketSum V (fun S => sourceStageAlignedCount R masks child.2 x h m
                (sourceStageOffset e S) (sourceStageOffset d S)) =
              (leaves.map (fun l => l.value R x h m)).sum := by
        obtain ⟨next, hle, hlt, hw⟩ :=
          sourceStageBandChild_decrease R allowed bandWidth tuple B δ hwidth
            (hshort tuple hvalid hs) (herror tuple hvalid hs) hc
        have hvalid' : ∀ i, next i ≤ top i := fun i => (hle i).trans (hvalid i)
        have havail' : ∀ u, (∀ i, u i ≤ top i) → (∑ i, u i) ≤ ∑ i, next i →
            short u → slot u ∈ V := by
          intro u hu hsize hsu
          apply Finset.mem_erase.mpr
          have husize := lt_of_le_of_lt hsize hlt
          refine ⟨?_, havailable u hu husize.le hsu⟩
          intro hsame
          have htu := hinjective hu hvalid hsame
          exact (ne_of_lt husize) (congrArg (fun f : Fin n → ℕ => ∑ i, f i) htu)
        obtain ⟨ls, hls, heq⟩ := ih (∑ i, next i) (ht ▸ hlt) next child.2 V
          hvalid' hw havail' rfl
        refine ⟨ls, ?_, heq⟩
        intro l hl
        obtain ⟨hle', hrest⟩ := hls l hl
        exact ⟨fun i => (hle' i).trans (hle i), hrest⟩
      choose output hout heq using hchild
      let signed := fun (c : ℤ × SourceStageBands n) (l : SourceStageLeaf X n) =>
        { l with weight := -c.1 * l.weight }
      let leaves := children.attach.flatMap (fun c => (output c.val c.property).map (signed c.val))
      refine ⟨leaves, ?_, ?_⟩
      · intro l hl
        simp only [leaves, List.mem_flatMap, List.mem_map] at hl
        obtain ⟨c, _, l', hu, rfl⟩ := hl
        obtain ⟨hle, hshort', hwidth', S, hSV, hm⟩ := hout c.val c.property l' hu
        exact ⟨hle, hshort', hwidth', S, hSV.trans (Finset.erase_subset _ _), hm⟩
      · intro x h m hg hm
        have hins : insert a V = U := Finset.insert_erase ha
        have hna : a ∉ V := Finset.notMem_erase _ _
        rw [← hins, sourceStagePacket_pair R masks B V hna e d x h m
          (hperiod tuple hvalid hs x h m hg hm)]
        change (children.map (fun c => -c.1 * sourceStagePacketSum V (fun S =>
          sourceStageAlignedCount R masks c.2 x h m (sourceStageOffset e S)
            (sourceStageOffset d S)))).sum = _
        calc
          _ = (children.attach.map (fun c => -c.val.1 * sourceStagePacketSum V (fun S =>
            sourceStageAlignedCount R masks c.val.2 x h m (sourceStageOffset e S)
              (sourceStageOffset d S)))).sum := by
            have hattach := congrArg (fun L => (L.map (fun c => -c.1 * sourceStagePacketSum V (fun S =>
              sourceStageAlignedCount R masks c.2 x h m (sourceStageOffset e S)
                (sourceStageOffset d S)))).sum) (List.attach_map_subtype_val children).symm
            simpa only [List.map_map, Function.comp_def] using hattach
          _ = _ := by
            simp only [leaves, List.flatMap, List.map_flatten, List.sum_flatten,
              List.map_map, Function.comp_def]
            congr 1
            apply List.map_congr_left
            intro c _
            rw [heq c.val c.property x h m hg hm, ← List.sum_map_mul_left]
            apply congrArg List.sum
            apply List.map_congr_left
            intro l _
            simp only [signed, SourceStageLeaf.value]
            ring
    · let expand (S : Finset ι) : SourceStageLeaf X n :=
        ⟨(-1 : ℤ) ^ (U.card - S.card), sourceStageShiftMasks masks (sourceStageOffset e S),
          sourceStageShiftBands B (R.increment (sourceStageOffset e S) (sourceStageOffset d S)),
          tuple⟩
      refine ⟨U.powerset.toList.map expand, ?_, ?_⟩
      · intro l hl
        obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hl
        exact ⟨fun _ => le_rfl, hs, fun i => R.hasWidth_shift (hwidth i) _,
          S, Finset.mem_powerset.mp (Finset.mem_toList.mp hS), rfl⟩
      · intro x h m _ _
        unfold sourceStagePacketSum
        simp only [List.map_map, Function.comp_def]
        rw [Finset.sum_map_toList]
        apply Finset.sum_congr rfl
        intro S _
        unfold SourceStageLeaf.value expand
        rw [← sourceStageAlignedCount_freeze]

end Erdos269Proof

end

/- Inlined local module SourceMask. -/
section




/-! The inherited affine lattice mask is preserved by a period-divisible clock. -/

namespace Erdos269Proof

theorem source_mask_periodic {X F : Type*} [AddCommGroup F]
    (L : Submodule ℤ F) (base : X → F) (slope scale : F)
    (x : X) (h m e Q : ℤ) (hdiv : Q ∣ e) (hperiod : Q • slope ∈ L) :
    base x + (h + m * e) • slope + m • scale ∈ L ↔
      base x + h • slope + m • scale ∈ L := by
  have hshift : (m * e) • slope ∈ L := by
    obtain ⟨k, rfl⟩ := hdiv
    have h := L.smul_mem (m * k) hperiod
    simpa only [← mul_zsmul, mul_assoc, mul_comm, mul_left_comm] using h
  have heq : base x + (h + m * e) • slope + m • scale =
      (base x + h • slope + m • scale) + (m * e) • slope := by
    rw [add_zsmul]
    abel
  rw [heq]
  constructor
  · intro hnew
    simpa only [add_sub_cancel_right] using L.sub_mem hnew hshift
  · intro hold
    exact L.add_mem hold hshift

end Erdos269Proof

end

/- Inlined local module RationalSourceMasks. -/
section




/-! The pure integrality mask attached to a rational source graph. -/

namespace Erdos269Proof

noncomputable def integerVectorRatCast (κ : Type*) : (κ → ℤ) →ₗ[ℤ] (κ → ℚ) where
  toFun z j := (z j : ℚ)
  map_add' z w := by ext j; simp
  map_smul' c z := by ext j; simp

def integralRationalVector {κ : Type*} (v : κ → ℚ) : Prop := ∀ j, (v j).den = 1

def rationalVectorNumerators {κ : Type*} (v : κ → ℚ) : κ → ℤ := fun j => (v j).num

theorem integerVectorRatCast_injective (κ : Type*) :
    Function.Injective (integerVectorRatCast κ) := by
  intro z w h
  funext j
  have hj := congrFun h j
  change (z j : ℚ) = (w j : ℚ) at hj
  exact_mod_cast hj

theorem integralRationalVector_cast {κ : Type*} (z : κ → ℤ) :
    integralRationalVector (integerVectorRatCast κ z) := by
  intro j
  exact Rat.den_intCast (z j)

theorem integerVectorRatCast_numerators {κ : Type*} {v : κ → ℚ}
    (hv : integralRationalVector v) :
    integerVectorRatCast κ (rationalVectorNumerators v) = v := by
  funext j
  exact Rat.coe_int_num_of_den_eq_one (hv j)

theorem integralRationalVector_iff_mem {κ : Type*} (v : κ → ℚ) :
    integralRationalVector v ↔ v ∈ LinearMap.range (integerVectorRatCast κ) := by
  constructor
  · intro hv
    exact ⟨rationalVectorNumerators v, integerVectorRatCast_numerators hv⟩
  · rintro ⟨z, rfl⟩
    exact integralRationalVector_cast z

theorem rational_denominator_clears {v : ℚ} {Q : ℤ} (hQ : (v.den : ℤ) ∣ Q) :
    ∃ z : ℤ, (Q : ℚ) * v = z := by
  obtain ⟨k, rfl⟩ := hQ
  have hden : (v.den : ℚ) ≠ 0 := by exact_mod_cast v.den_nz
  have hbase : (v.den : ℚ) * v = v.num := by
    have h := (div_eq_iff hden).mp v.num_div_den
    simpa only [mul_comm] using h.symm
  refine ⟨v.num * k, ?_⟩
  push_cast
  calc
    _ = (k : ℚ) * ((v.den : ℚ) * v) := by ring
    _ = (k : ℚ) * v.num := by rw [hbase]
    _ = _ := by ring

theorem rational_vector_period {κ : Type*} (v : κ → ℚ) {Q : ℤ}
    (hQ : ∀ j, ((v j).den : ℤ) ∣ Q) :
    Q • v ∈ LinearMap.range (integerVectorRatCast κ) := by
  classical
  choose z hz using fun j => rational_denominator_clears (hQ j)
  refine ⟨z, ?_⟩
  funext j
  exact (hz j).symm

theorem rational_source_mask_periodic {κ X : Type*} (base : X → κ → ℚ)
    (slope scale : κ → ℚ) (x : X) (h m e Q : ℤ)
    (hdiv : Q ∣ e) (hQ : ∀ j, ((slope j).den : ℤ) ∣ Q) :
    integralRationalVector (base x + (h + m * e) • slope + m • scale) ↔
      integralRationalVector (base x + h • slope + m • scale) := by
  simp_rw [integralRationalVector_iff_mem]
  exact source_mask_periodic (LinearMap.range (integerVectorRatCast κ)) base slope scale
    x h m e Q hdiv (rational_vector_period slope hQ)

theorem rational_graph_integer_fiber {G κ : Type*} [AddCommGroup G]
    (q : G →ₗ[ℤ] (κ → ℤ)) {v : κ → ℚ} (hv : integralRationalVector v) (z : G) :
    integerVectorRatCast κ (q z) = v ↔ q z = rationalVectorNumerators v := by
  rw [← integerVectorRatCast_numerators hv]
  exact (integerVectorRatCast_injective κ).eq_iff

theorem rational_graph_count_mask {G κ : Type*} [AddCommGroup G] [Fintype κ]
    (q : G →ₗ[ℤ] (κ → ℤ)) (v : κ → ℚ) (points : Finset G) (weight : G → ℤ) :
    (∑ z ∈ points with integerVectorRatCast κ (q z) = v, weight z) =
      predicateBit (integralRationalVector v) *
        (∑ z ∈ points with q z = rationalVectorNumerators v, weight z) := by
  classical
  by_cases hv : integralRationalVector v
  · simp only [predicateBit, ite_eq_left hv, one_mul]
    congr 1
    apply Finset.filter_congr
    intro z hz
    exact rational_graph_integer_fiber q hv z
  · have hnone : ∀ z, integerVectorRatCast κ (q z) ≠ v := by
      intro z hz
      exact hv (hz ▸ integralRationalVector_cast (q z))
    simp [predicateBit, hv, hnone]

theorem rational_graph_count_coordinates {G κ τ : Type*}
    [AddCommGroup G] [Fintype κ] [Fintype τ]
    (q : G →ₗ[ℤ] (τ → ℤ)) (sectionMap : (τ → ℤ) →ₗ[ℤ] G)
    (hsection : q.comp sectionMap = LinearMap.id) (basis : Module.Basis κ ℤ q.ker)
    (v : τ → ℚ) (points : Finset G) (weight : G → ℤ) :
    (∑ z ∈ points with integerVectorRatCast τ (q z) = v, weight z) =
      predicateBit (integralRationalVector v) *
        (∑ c ∈ (points.subtype (fun z => q z = rationalVectorNumerators v)).map
          (integerFiberCoordinates q sectionMap hsection (rationalVectorNumerators v) basis).toEmbedding,
          weight (sectionMap (rationalVectorNumerators v) + ∑ j, c j • (basis j : G))) := by
  rw [rational_graph_count_mask]
  rw [finite_integer_fiber_sum q sectionMap hsection (rationalVectorNumerators v) basis points weight]

end Erdos269Proof

end

/- Inlined local module RationalSourceCharts. -/
section



/-! Homogeneous raw rows after imposing a rational graph and its integral mask. -/

namespace Erdos269Proof

noncomputable def realExtensionIntegerMap {ι τ : Type*} [Fintype τ]
    (f : (τ → ℤ) →ₗ[ℤ] (ι → ℤ)) : (τ → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  ∑ j, (LinearMap.proj j).smulRight (integerVectorCast ι (f ((Pi.basisFun ℤ τ) j)))

theorem realExtensionIntegerMap_cast {ι τ : Type*} [Fintype τ]
    (f : (τ → ℤ) →ₗ[ℤ] (ι → ℤ)) (z : τ → ℤ) :
    realExtensionIntegerMap f (integerVectorCast τ z) = integerVectorCast ι (f z) := by
  classical
  have hz : (∑ j, z j • ((Pi.basisFun ℤ τ) j)) = z := by
    simpa only [Pi.basisFun_repr] using (Pi.basisFun ℤ τ).sum_repr z
  rw [← hz]
  simp only [map_sum, map_zsmul]
  funext i
  simp [realExtensionIntegerMap, integerVectorCast_apply, Pi.basisFun_apply, Pi.single_apply]

theorem integral_vector_real_cast {τ : Type*} {v : τ → ℚ}
    (hv : integralRationalVector v) :
    integerVectorCast τ (rationalVectorNumerators v) = fun j => (v j : ℝ) := by
  funext j
  have h := congrArg (fun x : ℚ => (x : ℝ)) (Rat.coe_int_num_of_den_eq_one (hv j))
  change ((v j).num : ℝ) = (v j : ℝ)
  simpa only [Rat.cast_intCast] using h

theorem rational_source_chart_row_value {ι κ τ X : Type*} [Fintype κ] [Fintype τ]
    (q : (ι → ℤ) →ₗ[ℤ] (τ → ℤ)) (sectionMap : (τ → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hsection : q.comp sectionMap = LinearMap.id) (basis : Module.Basis κ ℤ q.ker)
    (row : (ι → ℝ) →ₗ[ℝ] ℝ) (base : X → ℝ) (own scale : ℝ)
    (parameterBase : X → τ → ℚ) (parameterOwn parameterScale : τ → ℚ)
    (x : X) (c : κ → ℤ) (h m : ℤ)
    (hintegral : integralRationalVector (parameterBase x + h • parameterOwn + m • parameterScale)) :
    sourceRowValue row base own scale x
      (sectionMap (rationalVectorNumerators (parameterBase x + h • parameterOwn + m • parameterScale)) +
        ∑ j, c j • (basis j : ι → ℤ)) h m =
      sourceRowValue (sourceKernelRow basis row)
        (fun y => base y - row (realExtensionIntegerMap sectionMap (fun j => (parameterBase y j : ℝ))))
        (own - row (realExtensionIntegerMap sectionMap (fun j => (parameterOwn j : ℝ))))
        (scale - row (realExtensionIntegerMap sectionMap (fun j => (parameterScale j : ℝ)))) x c h m := by
  let v : τ → ℚ := parameterBase x + h • parameterOwn + m • parameterScale
  have hcast : (fun j => (v j : ℝ)) =
      (fun j => (parameterBase x j : ℝ)) + (h : ℝ) • (fun j => (parameterOwn j : ℝ)) +
        (m : ℝ) • (fun j => (parameterScale j : ℝ)) := by
    funext j
    simp [v, zsmul_eq_mul]
  have hrow := integer_fiber_row_substitution q sectionMap hsection
    (rationalVectorNumerators v) basis row c
  rw [integerFiberCoordinates_inverse] at hrow
  have hsectionValue : row (integerVectorCast ι (sectionMap (rationalVectorNumerators v))) =
      row (realExtensionIntegerMap sectionMap (fun j => (parameterBase x j : ℝ))) +
        (h : ℝ) * row (realExtensionIntegerMap sectionMap (fun j => (parameterOwn j : ℝ))) +
        (m : ℝ) * row (realExtensionIntegerMap sectionMap (fun j => (parameterScale j : ℝ))) := by
    rw [← realExtensionIntegerMap_cast, integral_vector_real_cast hintegral, hcast]
    simp only [map_add, map_smul, smul_eq_mul]
  simp only [integerVectorCast_apply] at hsectionValue
  simp only [sourceRowValue, sourceKernelRow_apply, integerVectorCast_apply]
  dsimp [v] at hrow hsectionValue
  simp only [Pi.add_apply] at *
  nlinarith [hrow, hsectionValue]

theorem rational_source_chart_gate_count {ι κ τ X ρ : Type*} [Fintype κ] [Fintype τ]
    (q : (ι → ℤ) →ₗ[ℤ] (τ → ℤ)) (sectionMap : (τ → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hsection : q.comp sectionMap = LinearMap.id) (basis : Module.Basis κ ℤ q.ker)
    (points : Finset (ι → ℤ)) (labels : List ρ) (boundary : ρ → GateBoundary)
    (rows : ρ → (ι → ℝ) →ₗ[ℝ] ℝ) (base : ρ → X → ℝ) (own scale : ρ → ℝ)
    (parameterBase : X → τ → ℚ) (parameterOwn parameterScale : τ → ℚ)
    (x : X) (h m : ℤ) :
    (∑ z ∈ points with integerVectorRatCast τ (q z) = parameterBase x + h • parameterOwn + m • parameterScale,
      (labels.map (fun a => upperGate (boundary a) 0
        (sourceRowValue (rows a) (base a) (own a) (scale a) x z h m))).prod) =
    predicateBit (integralRationalVector (parameterBase x + h • parameterOwn + m • parameterScale)) *
      (∑ c ∈ (points.subtype (fun z => q z =
          rationalVectorNumerators (parameterBase x + h • parameterOwn + m • parameterScale))).map
          (integerFiberCoordinates q sectionMap hsection
            (rationalVectorNumerators (parameterBase x + h • parameterOwn + m • parameterScale)) basis).toEmbedding,
        (labels.map (fun a => upperGate (boundary a) 0
          (sourceRowValue (sourceKernelRow basis (rows a))
            (fun y => base a y - rows a (realExtensionIntegerMap sectionMap (fun j => (parameterBase y j : ℝ))))
            (own a - rows a (realExtensionIntegerMap sectionMap (fun j => (parameterOwn j : ℝ))))
            (scale a - rows a (realExtensionIntegerMap sectionMap (fun j => (parameterScale j : ℝ)))) x c h m))).prod) := by
  classical
  rw [rational_graph_count_coordinates q sectionMap hsection basis
    (parameterBase x + h • parameterOwn + m • parameterScale) points]
  by_cases hintegral : integralRationalVector (parameterBase x + h • parameterOwn + m • parameterScale)
  · simp only [predicateBit, ite_eq_left hintegral, one_mul]
    apply Finset.sum_congr rfl
    intro c hc
    congr 1
    apply List.map_congr_left
    intro a ha
    rw [rational_source_chart_row_value q sectionMap hsection basis (rows a) (base a)
      (own a) (scale a) parameterBase parameterOwn parameterScale x c h m hintegral]
  · simp only [predicateBit, ite_eq_right hintegral, zero_mul]

end Erdos269Proof

end

/- Inlined local module SourceStageRestriction. -/
section



/-! Raw gate bridge and an exact quotient child retaining the full old row and mask lists. -/

namespace Erdos269Proof

open scoped BigOperators

structure SourceStageGate (X : Type*) (k : ℕ) where
  row : (Fin k → ℝ) →ₗ[ℝ] ℝ
  base : X → ℝ
  own : ℝ
  scale : ℝ
  boundary : GateBoundary

def SourceStageGate.holds {X : Type*} {k : ℕ} (g : SourceStageGate X k)
    (x : X) (z : Fin k → ℤ) (h m : ℤ) : Prop :=
  upperCondition g.boundary 0 (sourceRowValue g.row g.base g.own g.scale x z h m)

theorem sourceStageGate_product_eq {X : Type*} {k : ℕ} (gates : List (SourceStageGate X k))
    (x : X) (z : Fin k → ℤ) (h m : ℤ) :
    (gates.map (fun g => predicateBit (g.holds x z h m))).prod =
      predicateBit (∀ g ∈ gates, g.holds x z h m) := by
  induction gates with
  | nil => simp [predicateBit]
  | cons head rest ih =>
    rw [List.map_cons, List.prod_cons, ih, predicateBit_and]
    simp

def SourceStageRows.endpointGate {X : Type*} {k n : ℕ} (R : SourceStageRows X k n)
    (i : Fin n) (a : SourceStageEndpoint) : SourceStageGate X k :=
  if a.lower then ⟨-R.row i, fun x => -R.base i x, -R.own i, -a.scale, a.boundary⟩
  else ⟨R.row i, R.base i, R.own i, a.scale, a.boundary⟩

theorem SourceStageRows.endpointGate_holds {X : Type*} {k n : ℕ}
    (R : SourceStageRows X k n) (i : Fin n) (a : SourceStageEndpoint)
    (x : X) (z : Fin k → ℤ) (h m : ℤ) :
    (R.endpointGate i a).holds x z h m ↔ a.holds (R.raw i x z h) m := by
  rcases a with ⟨(_ | _), (_ | _), c⟩ <;>
    simp [endpointGate, SourceStageGate.holds, sourceRowValue, SourceStageEndpoint.holds,
      SourceStageRows.raw, upperCondition] <;>
    constructor <;> intro hh <;> linarith

def SourceStageRows.endpointGates {X : Type*} {k n : ℕ} (R : SourceStageRows X k n)
    (B : SourceStageBands n) : List (SourceStageGate X k) :=
  (List.finRange n).flatMap (fun i => (B i).map (R.endpointGate i))

theorem SourceStageRows.endpointGates_holds {X : Type*} {k n : ℕ}
    (R : SourceStageRows X k n) (B : SourceStageBands n)
    (x : X) (z : Fin k → ℤ) (h m : ℤ) :
    (∀ g ∈ R.endpointGates B, g.holds x z h m) ↔
      ∀ i, sourceStageBandHolds (B i) (R.raw i x z h) m := by
  constructor
  · intro hall i a ha
    apply (R.endpointGate_holds i a x z h m).mp
    apply hall
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_map_of_mem ha⟩
  · intro hall g hg
    obtain ⟨i, _, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    exact (R.endpointGate_holds i a x z h m).mpr (hall i a ha)

structure SourceStageRawChart (X : Type*) (k : ℕ) where
  gates : List (SourceStageGate X k)
  masks : SourceStageMasks X
  points : X → ℤ → ℤ → Finset (Fin k → ℤ)

noncomputable def SourceStageRawChart.count {X : Type*} {k : ℕ}
    (chart : SourceStageRawChart X k) (x : X) (h m : ℤ) : ℤ :=
  sourceStageMaskValue chart.masks x h m *
    ∑ z ∈ chart.points x h m, (chart.gates.map (fun g => predicateBit (g.holds x z h m))).prod

theorem sourceStageAlignedCount_eq_raw {X : Type*} {k n : ℕ}
    (R : SourceStageRows X k n) (masks : SourceStageMasks X) (B : SourceStageBands n)
    (x : X) (h m : ℤ) :
    sourceStageAlignedCount R masks B x h m 0 0 =
      SourceStageRawChart.count ⟨R.endpointGates B, masks, fun x _ m => R.clip x m⟩ x h m := by
  classical
  unfold sourceStageAlignedCount SourceStageRawChart.count
  simp only [mul_zero, add_zero, smul_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  rw [sourceStageGate_product_eq]
  unfold sourceStageBandProduct sourceStageBandValue
  rw [propext (R.endpointGates_holds B x z h m)]
  by_cases H : ∀ i, sourceStageBandHolds (B i) (R.raw i x z h) m
  · simp [predicateBit, H]
  · push_neg at H
    obtain ⟨i, hi⟩ := H
    have hfalse : ¬ ∀ i, sourceStageBandHolds (B i) (R.raw i x z h) m :=
      fun h => hi (h i)
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp [predicateBit, hfalse, hi]

noncomputable def SourceStageRawChart.quotient {X : Type*} {k l q : ℕ}
    (chart : SourceStageRawChart X k) (Q : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ))
    (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ))
    (hsection : Q.comp sectionMap = LinearMap.id) (basis : Module.Basis (Fin l) ℤ Q.ker)
    (L : X → Fin q → ℚ) (β θ : Fin q → ℚ) : SourceStageRawChart X l := by
  classical
  exact {
    gates := chart.gates.map fun g =>
      ⟨sourceKernelRow basis g.row,
       (fun x => g.base x - g.row (realExtensionIntegerMap sectionMap (fun i => (L x i : ℝ)))),
       g.own - g.row (realExtensionIntegerMap sectionMap (fun i => (β i : ℝ))),
       g.scale - g.row (realExtensionIntegerMap sectionMap (fun i => (θ i : ℝ))),
       g.boundary⟩
    masks := (fun x h m => integralRationalVector (L x + h • β + m • θ)) :: chart.masks
    points := fun x h m =>
      let v := rationalVectorNumerators (L x + h • β + m • θ)
      ((chart.points x h m).subtype (fun z => Q z = v)).map
        (integerFiberCoordinates Q sectionMap hsection v basis).toEmbedding }

theorem SourceStageRawChart.quotient_count_exact {X : Type*} {k l q : ℕ}
    (chart : SourceStageRawChart X k) (Q : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ))
    (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ))
    (hsection : Q.comp sectionMap = LinearMap.id) (basis : Module.Basis (Fin l) ℤ Q.ker)
    (L : X → Fin q → ℚ) (β θ : Fin q → ℚ) (x : X) (h m : ℤ)
    (hfit : ∀ z ∈ chart.points x h m, (∀ g ∈ chart.gates, g.holds x z h m) →
      integerVectorRatCast (Fin q) (Q z) = L x + h • β + m • θ) :
    chart.count x h m = (chart.quotient Q sectionMap hsection basis L β θ).count x h m := by
  classical
  let v := L x + h • β + m • θ
  have hselect :
      (∑ z ∈ chart.points x h m, (chart.gates.map (fun g => predicateBit (g.holds x z h m))).prod) =
      ∑ z ∈ chart.points x h m with integerVectorRatCast (Fin q) (Q z) = v,
        (chart.gates.map (fun g => predicateBit (g.holds x z h m))).prod := by
    symm
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z hz
    by_cases hg : ∀ g ∈ chart.gates, g.holds x z h m
    · simp [hfit z hz hg, v]
    · have hz0 : (chart.gates.map (fun g => predicateBit (g.holds x z h m))).prod = 0 := by
        rw [sourceStageGate_product_eq]
        simp [predicateBit, hg]
      simp [hz0]
  unfold count
  rw [hselect]
  have hrow := rational_source_chart_gate_count Q sectionMap hsection basis
    (chart.points x h m) chart.gates SourceStageGate.boundary SourceStageGate.row
    SourceStageGate.base SourceStageGate.own SourceStageGate.scale L β θ x h m
  simp only [upperGate] at hrow
  simp only [SourceStageGate.holds, v]
  rw [hrow]
  simp only [quotient, sourceStageMaskValue, List.forall_mem_cons, ← predicateBit_and,
    List.map_map, Function.comp_def]
  ring

end Erdos269Proof

end

/- Inlined local module RecursiveSource. -/
section



/-! Exact thin-leaf resolutions and finite signed roster propagation. -/

namespace Erdos269Proof

open scoped BigOperators

abbrev SourceStageDomain (X : Type*) := X → ℤ → ℤ → Prop

structure SourceStageAffineFit {X : Type*} {k : ℕ}
    (chart : SourceStageRawChart X k) (domain : SourceStageDomain X) where
  rank : ℕ
  fewer : rank < k
  q : ℕ
  quotientMap : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ)
  sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ)
  sectionRight : quotientMap.comp sectionMap = LinearMap.id
  basis : Module.Basis (Fin rank) ℤ quotientMap.ker
  base : X → Fin q → ℚ
  own : Fin q → ℚ
  scale : Fin q → ℚ
  exactGraph : ∀ x h m, domain x h m → ∀ z ∈ chart.points x h m,
    (∀ g ∈ chart.gates, g.holds x z h m) →
    integerVectorRatCast (Fin q) (quotientMap z) = base x + h • own + m • scale

structure SourceStageTerminalFit {X : Type*} {k : ℕ}
    (chart : SourceStageRawChart X k) (domain : SourceStageDomain X) where
  rank : ℕ
  small : rank ≤ 1
  q : ℕ
  quotientMap : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ)
  sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ)
  sectionRight : quotientMap.comp sectionMap = LinearMap.id
  basis : Module.Basis (Fin rank) ℤ quotientMap.ker
  base : X → Fin q → ℚ
  intercept : ℤ → ℤ → Fin q → ℚ
  exactGraph : ∀ x h m, domain x h m → ∀ z ∈ chart.points x h m,
    (∀ g ∈ chart.gates, g.holds x z h m) →
    integerVectorRatCast (Fin q) (quotientMap z) = base x + intercept h m

inductive RecursiveSourceChart (X : Type*) where
  | continued (rank : ℕ) (chart : SourceStageRawChart X rank)
  | terminal (rank : ℕ) (small : rank ≤ 1) (chart : ℤ → ℤ → SourceStageRawChart X rank)
  | deferred (rank : ℕ) (chart : SourceStageRawChart X rank)

noncomputable def RecursiveSourceChart.count {X : Type*}
    (t : RecursiveSourceChart X) (x : X) (h m : ℤ) : ℤ :=
  match t with
  | .continued _ chart => chart.count x h m
  | .terminal _ _ chart => (chart h m).count x h m
  | .deferred _ chart => chart.count x h m

def RecursiveSourceChart.continuedRanksBelow {X : Type*} (t : RecursiveSourceChart X) (k : ℕ) : Prop :=
  match t with
  | .continued rank _ => rank < k
  | .terminal .. | .deferred .. => True

theorem sourceStage_resolve_thin_chart {X : Type*} {k : ℕ}
    (chart : SourceStageRawChart X k) (domain : SourceStageDomain X)
    (defer : SourceStageRawChart X k → Prop)
    (choiceCase : defer chart ∨ Nonempty (SourceStageTerminalFit chart domain) ∨
      Nonempty (SourceStageAffineFit chart domain)) :
    ∃ output : RecursiveSourceChart X, output.continuedRanksBelow k ∧
      (∀ rank (raw : SourceStageRawChart X rank), output = .deferred rank raw → defer chart) ∧
      ∀ x h m, domain x h m → chart.count x h m = output.count x h m := by
  classical
  rcases choiceCase with hd | hterminal | haffine
  · exact ⟨.deferred k chart, trivial, fun _ _ _ => hd, fun _ _ _ _ => rfl⟩
  · obtain ⟨fit⟩ := hterminal
    let next := fun h m => chart.quotient fit.quotientMap fit.sectionMap fit.sectionRight fit.basis
      (fun x => fit.base x + fit.intercept h m) 0 0
    refine ⟨.terminal fit.rank fit.small next, trivial, ?_, ?_⟩
    · intro rank raw heq
      cases heq
    · intro x h m hd
      exact chart.quotient_count_exact fit.quotientMap fit.sectionMap fit.sectionRight fit.basis
        (fun x => fit.base x + fit.intercept h m) 0 0 x h m
        (fun z hz hg => by simpa using fit.exactGraph x h m hd z hz hg)
  · obtain ⟨fit⟩ := haffine
    let next := chart.quotient fit.quotientMap fit.sectionMap fit.sectionRight fit.basis
      fit.base fit.own fit.scale
    have heq x h m hd : chart.count x h m = next.count x h m :=
      chart.quotient_count_exact fit.quotientMap fit.sectionMap fit.sectionRight fit.basis
        fit.base fit.own fit.scale x h m (fit.exactGraph x h m hd)
    by_cases hsmall : fit.rank ≤ 1
    · exact ⟨.terminal fit.rank hsmall (fun _ _ => next), trivial,
        (fun _ _ h => by cases h), heq⟩
    · exact ⟨.continued fit.rank next, fit.fewer, (fun _ _ h => by cases h), heq⟩

theorem sourceStage_resolve_thin_leaves {X : Type*} {k n : ℕ}
    (R : SourceStageRows X k n) (domain : SourceStageDomain X) (leaves : List (SourceStageLeaf X n))
    (defer : SourceStageRawChart X k → Prop)
    (resolve : ∀ l ∈ leaves,
      let chart : SourceStageRawChart X k := ⟨R.endpointGates l.bands, l.masks, fun x _ m => R.clip x m⟩
      defer chart ∨ Nonempty (SourceStageTerminalFit chart domain) ∨
        Nonempty (SourceStageAffineFit chart domain)) :
    ∃ roster : List (ℤ × RecursiveSourceChart X),
      roster.length = leaves.length ∧
      (∀ t ∈ roster, t.2.continuedRanksBelow k) ∧
      ∀ x h m, domain x h m →
        (leaves.map (fun l => l.value R x h m)).sum =
          (roster.map (fun t => t.1 * t.2.count x h m)).sum := by
  classical
  induction leaves with
  | nil => exact ⟨[], rfl, by simp, fun _ _ _ _ => rfl⟩
  | cons first rest ih =>
    obtain ⟨tail, htail, hrank, hsum⟩ := ih (fun l hl => resolve l (List.mem_cons_of_mem _ hl))
    let chart : SourceStageRawChart X k :=
      ⟨R.endpointGates first.bands, first.masks, fun x _ m => R.clip x m⟩
    obtain ⟨child, hchild, _, heq⟩ := sourceStage_resolve_thin_chart chart domain defer
      (resolve first List.mem_cons_self)
    refine ⟨(first.weight, child) :: tail, by simp [htail], ?_, ?_⟩
    · simpa only [List.forall_mem_cons] using And.intro hchild hrank
    · intro x h m hd
      simp only [List.map_cons, List.sum_cons]
      rw [hsum x h m hd]
      unfold SourceStageLeaf.value
      rw [sourceStageAlignedCount_eq_raw]
      change first.weight * chart.count x h m + _ = _
      rw [heq x h m hd]

def sourceStageOccupancy {X : Type*} (bases : Finset X) (f : X → ℤ) : Finset X := by
  classical
  exact bases.filter (fun x => f x ≠ 0)

theorem sourceStage_sparse_labels_bound {X ι : Type*} [DecidableEq X] (bases : Finset X)
    (labels : Finset ι) (f : ι → X → ℤ) (cap : ℕ)
    (hsparse : ∀ i ∈ labels, (sourceStageOccupancy bases (f i)).card ≤ cap) :
    (labels.biUnion (fun i => sourceStageOccupancy bases (f i))).card ≤ labels.card * cap := by
  classical
  calc
    _ ≤ ∑ i ∈ labels, (sourceStageOccupancy bases (f i)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ labels, cap := Finset.sum_le_sum hsparse
    _ = _ := by simp

abbrev RecursiveSourceRoster (X : Type*) := List (ℤ × RecursiveSourceChart X)

noncomputable def recursiveSourceRosterCount {X : Type*} (terms : RecursiveSourceRoster X)
    (x : X) (h m : ℤ) : ℤ :=
  (terms.map (fun t => t.1 * t.2.count x h m)).sum

noncomputable def recursiveSourceWord {X ι : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (root : X → ℤ → ℤ → ℤ) : ℕ → X → ℤ → ℤ → ℤ
  | 0 => root
  | n + 1 => fun x h m => sourceStagePacketSum (slots n) (fun S =>
      recursiveSourceWord slots clock amp root n x
        (h + m * sourceStageOffset (clock n) S) (amp n * m))

theorem recursiveSource_roster_run {X ι : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (domain : ℕ → SourceStageDomain X) (roster : ℕ → RecursiveSourceRoster X)
    (bound : ℕ)
    (hroot : ∀ (c : ℤ) (k : ℕ) (p : SourceStageRawChart X k),
      (c, .continued k p) ∈ roster 0 → k ≤ bound)
    (hdrop : ∀ (i : ℕ) (c : ℤ) (k : ℕ) (p : SourceStageRawChart X k),
      (c, .continued k p) ∈ roster (i + 1) →
      ∃ (c' : ℤ) (k' : ℕ) (p' : SourceStageRawChart X k'), (c', .continued k' p') ∈ roster i ∧ k < k')
    (hcompat : ∀ i S, S ⊆ slots i → ∀ x h m, domain (i + 1) x h m →
      domain i x (h + m * sourceStageOffset (clock i) S) (amp i * m))
    (hstage : ∀ i x h m, domain (i + 1) x h m →
      recursiveSourceRosterCount (roster (i + 1)) x h m =
        sourceStagePacketSum (slots i) (fun S => recursiveSourceRosterCount (roster i) x
          (h + m * sourceStageOffset (clock i) S) (amp i * m))) :
    (∀ (c : ℤ) (k : ℕ) (p : SourceStageRawChart X k), (c, .continued k p) ∉ roster (bound + 1)) ∧
    ∀ i x h m, domain i x h m → recursiveSourceRosterCount (roster i) x h m =
      recursiveSourceWord slots clock amp (recursiveSourceRosterCount (roster 0)) i x h m := by
  have hrank (i : ℕ) :
      ∀ (c : ℤ) (k : ℕ) (p : SourceStageRawChart X k), (c, .continued k p) ∈ roster i → i + k ≤ bound := by
    induction i with
    | zero => simpa using hroot
    | succ i ih =>
      intro c k p hp
      obtain ⟨c', k', p', hp', hk⟩ := hdrop i c k p hp
      have hprior := ih c' k' p' hp'
      omega
  refine ⟨fun c k p h => by have := hrank (bound + 1) c k p h; omega, ?_⟩
  intro i
  induction i with
  | zero => exact fun x h m _ => rfl
  | succ i ih =>
    intro x h m hd
    rw [hstage i x h m hd]
    apply sourceStagePacketSum_congr
    intro S hS
    exact ih x (h + m * sourceStageOffset (clock i) S) (amp i * m)
      (hcompat i S hS x h m hd)

end Erdos269Proof

end

/- Inlined local module ForcingSourceClockWord. -/
section




/-! The recursive source word acts by the own coordinates of the physical clocks. -/

namespace Erdos269Proof

theorem sourceStagePacketSum_eq_ownClockPacket {ι : Type*} [DecidableEq ι]
    (slots : List ι) (hn : slots.Nodup) (step : ι → ℤ) (count : ℤ → ℤ) (n : ℤ) :
    sourceStagePacketSum slots.toFinset (fun S => count (n + sourceStageOffset step S)) =
      ownClockPacket (slots.map step) count n := by
  induction slots generalizing count with
  | nil => simp [sourceStagePacketSum, sourceStageOffset, ownClockPacket]
  | cons a slots ih =>
    have hN := List.nodup_cons.mp hn
    have ha : a ∉ slots.toFinset := fun h => hN.1 (List.mem_toFinset.mp h)
    rw [List.toFinset_cons, sourceStagePacketSum_insert _ ha]
    calc
      _ = sourceStagePacketSum slots.toFinset
          (fun S => ownClockDifference (step a) count (n + sourceStageOffset step S)) := by
        apply sourceStagePacketSum_congr
        intro S hS
        have hnot : a ∉ S := fun h => ha (hS h)
        simp only [sourceStageOffset, Finset.sum_insert hnot, ownClockDifference]
        rw [add_comm (step a), ← add_assoc]
      _ = ownClockPacket (slots.map step) (ownClockDifference (step a) count) n :=
        ih hN.2 _
      _ = _ := by
        have hp : (slots.map step ++ [step a]).Perm ([step a] ++ slots.map step) :=
          List.perm_append_comm
        have he := congrFun (ownClockPacket_perm hp count) n
        rw [ownClockPacket_append] at he
        simpa only [ownClockPacket, List.singleton_append, List.map_cons] using he

noncomputable def sourceStageScaledClocks {ι G : Type*} [AddCommGroup G]
    (slots : ℕ → Finset ι) (clock : ℕ → ι → G) (amp : ℕ → ℤ) : ℕ → ℤ → List G
  | 0, _ => []
  | n + 1, m => ((slots n).toList.map fun j => m • clock n j) ++
    sourceStageScaledClocks slots clock amp n (amp n * m)

def sourceStageInitialScale (amp : ℕ → ℤ) : ℕ → ℤ → ℤ
  | 0, m => m
  | n + 1, m => sourceStageInitialScale amp n (amp n * m)

theorem sourceStageScaledClocks_map {ι G : Type*} [AddCommGroup G]
    (slots : ℕ → Finset ι) (clock : ℕ → ι → G) (amp : ℕ → ℤ) (own : G →+ ℤ) (n : ℕ) (m : ℤ) :
    (sourceStageScaledClocks slots clock amp n m).map own =
      sourceStageScaledClocks slots (fun i j => own (clock i j)) amp n m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => simp [sourceStageScaledClocks, List.map_map, Function.comp_def, ih]

theorem recursiveSourceWord_eq_ownClockPacket {X ι : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (root : X → ℤ → ℤ → ℤ) (n : ℕ) (x : X) (h m : ℤ) :
    recursiveSourceWord slots clock amp root n x h m =
      ownClockPacket (sourceStageScaledClocks slots clock amp n m)
        (fun j => root x j (sourceStageInitialScale amp n m)) h := by
  classical
  induction n generalizing h m with
  | zero => rfl
  | succ n ih =>
    simp only [recursiveSourceWord, sourceStageScaledClocks, sourceStageInitialScale, ownClockPacket_append]
    simp_rw [ih]
    have hOffset (S : Finset ι) :
        m * sourceStageOffset (clock n) S = sourceStageOffset (fun j => m • clock n j) S := by
      simp [sourceStageOffset, Finset.mul_sum, zsmul_eq_mul]
    simp_rw [hOffset]
    simpa only [Finset.toList_toFinset] using sourceStagePacketSum_eq_ownClockPacket
      (slots n).toList (Finset.nodup_toList _) (fun j => m • clock n j)
      (ownClockPacket (sourceStageScaledClocks slots clock amp n (amp n * m))
        (fun j => root x j (sourceStageInitialScale amp n (amp n * m)))) h

end Erdos269Proof


end

/- Inlined local module ForcingRecursiveDigits. -/
section


/-! The actual short backward factor feeds the recursively reduced complementary counts. -/

namespace Erdos269Proof

private theorem ownClockPacket_shift {word : List ℤ} (f : ℤ → ℤ) (d n : ℤ) :
    ownClockPacket word (fun x => f (x + d)) n = ownClockPacket word f (n + d) := by
  induction word generalizing n with
  | nil => rfl
  | cons e word ih =>
    simp only [ownClockPacket, ownClockDifference, ih]
    rw [show n + e + d = n + d + e by ring]

private theorem ownClockPacket_neg_sum {ι : Type*} (word : List ℤ) (I : Finset ι)
    (f : ι → ℤ → ℤ) (n : ℤ) :
    ownClockPacket word (fun x => -(∑ i ∈ I, f i x)) n =
      -(∑ i ∈ I, ownClockPacket word (f i) n) := by
  induction word generalizing n with
  | nil => rfl
  | cons e word ih =>
    simp only [ownClockPacket, ownClockDifference, ih, Finset.sum_sub_distrib]
    ring

theorem forcing_own_clock_digit_eq_recursive_source {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (p : P) {ι : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (steps short : ℕ) (base event μ : ℤ) (main : List ℤ) :
    let longWord := sourceStageScaledClocks slots clock amp steps μ
    let m₀ := sourceStageInitialScale amp steps μ
    let root := fun (_ : Unit) h m => ownClockPacket (main.map fun e => m * e)
      (forcingSmoothOwnCount (P.erase (p : ℕ)) (p : ℕ)) (base + h)
    ownClockPacket (longWord ++ -(short : ℤ) :: (main.map fun e => m₀ * e))
      (forcingSmoothOwnCount P (p : ℕ)) (base + event) =
      -(∑ j ∈ Finset.range short, recursiveSourceWord slots clock amp root steps () (event - (j : ℤ)) μ) := by
  dsimp only
  let longWord := sourceStageScaledClocks slots clock amp steps μ
  let m₀ := sourceStageInitialScale amp steps μ
  let comp := ownClockPacket (main.map fun e => m₀ * e)
    (forcingSmoothOwnCount (P.erase (p : ℕ)) (p : ℕ))
  have hshort (u : ℤ) : ownClockPacket (-(short : ℤ) :: (main.map fun e => m₀ * e))
      (forcingSmoothOwnCount P (p : ℕ)) u = -(∑ j ∈ Finset.range short, comp (u - (j : ℤ))) := by
    simpa [forcingPacketTerms, comp] using
      (forcing_actual_short_telescope hP p [] (main.map fun e => m₀ * e) u short)
  rw [ownClockPacket_append, funext hshort]
  rw [ownClockPacket_neg_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [recursiveSourceWord_eq_ownClockPacket]
  change ownClockPacket longWord (fun u => comp (u - (j : ℤ))) (base + event) =
    ownClockPacket longWord (fun u => comp (base + u)) (event - (j : ℤ))
  simp_rw [sub_eq_add_neg]
  rw [ownClockPacket_shift]
  have he : (fun u => comp (base + u)) = fun u => comp (u + base) := by
    funext u
    rw [add_comm]
  rw [he, ownClockPacket_shift]
  congr 1
  ring

end Erdos269Proof


end

/- Inlined local module ForcingClockCopies. -/
section


/-! Label the exact signed clock-copy list by its selected factor occurrences. -/

namespace Erdos269Proof

structure ForcingClockCopy (ι G : Type*) where
  selected : Finset ι
  sign : ℤ
  shift : G

def forcingClockCopies {ι G : Type*} [DecidableEq ι] [AddCommGroup G]
    (value : ι → G) : List ι → List (ForcingClockCopy ι G)
  | [] => [⟨∅, 1, 0⟩]
  | a :: rest =>
    (forcingClockCopies value rest).map (fun t => ⟨insert a t.selected, t.sign, value a + t.shift⟩) ++
      (forcingClockCopies value rest).map (fun t => ⟨t.selected, -t.sign, t.shift⟩)

theorem forcingClockCopies_forget {ι G : Type*} [DecidableEq ι] [AddCommGroup G]
    (value : ι → G) (word : List ι) :
    (forcingClockCopies value word).map (fun t => (t.sign, t.shift)) =
      forcingPacketTerms (word.map value) := by
  induction word with
  | nil => rfl
  | cons a tail ih =>
    simp only [forcingClockCopies, List.map_append, List.map_map, Function.comp_def, List.map_cons,
      forcingPacketTerms]
    rw [← ih]
    simp only [List.map_map, Function.comp_def]

theorem forcingClockCopies_spec {ι G : Type*} [DecidableEq ι] [AddCommGroup G]
    (value : ι → G) {word : List ι} (hn : word.Nodup)
    {term : ForcingClockCopy ι G} (ht : term ∈ forcingClockCopies value word) :
    term.selected ⊆ word.toFinset ∧ |term.sign| = 1 ∧
      term.shift = ∑ a ∈ term.selected, value a := by
  induction word generalizing term with
  | nil =>
    simp only [forcingClockCopies, List.mem_singleton] at ht
    subst term
    simp
  | cons a tail ih =>
    obtain ⟨ha, hnTail⟩ := List.nodup_cons.mp hn
    simp only [forcingClockCopies, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨inner, hinner, rfl⟩ | ⟨inner, hinner, rfl⟩
    · obtain ⟨hsub, hsign, hshift⟩ := ih hnTail hinner
      have hin : a ∉ inner.selected := fun hm => ha (List.mem_toFinset.mp (hsub hm))
      refine ⟨?_, hsign, ?_⟩
      · rw [List.toFinset_cons]
        exact Finset.insert_subset_insert a hsub
      · rw [Finset.sum_insert hin, hshift]
    · obtain ⟨hsub, hsign, hshift⟩ := ih hnTail hinner
      exact ⟨hsub.trans (by simp), by simpa only [abs_neg] using hsign, hshift⟩

theorem forcingClockCopies_exists_empty {ι G : Type*} [DecidableEq ι] [AddCommGroup G]
    (value : ι → G) (word : List ι) :
    ∃ t ∈ forcingClockCopies value word, t.selected = ∅ := by
  induction word with
  | nil => exact ⟨⟨∅, 1, 0⟩, by simp [forcingClockCopies], rfl⟩
  | cons a tail ih =>
    obtain ⟨t, ht, hsel⟩ := ih
    exact ⟨⟨t.selected, -t.sign, t.shift⟩,
      List.mem_append_right _ (List.mem_map_of_mem ht), hsel⟩

theorem forcingClockCopies_selected_nodup {ι G : Type*} [DecidableEq ι] [AddCommGroup G]
    (value : ι → G) {word : List ι} (hn : word.Nodup) :
    ((forcingClockCopies value word).map ForcingClockCopy.selected).Nodup := by
  induction word with
  | nil => simp [forcingClockCopies]
  | cons a tail ih =>
    obtain ⟨ha, hnTail⟩ := List.nodup_cons.mp hn
    let subsets := (forcingClockCopies value tail).map ForcingClockCopy.selected
    have hmissing {S : Finset ι} (hS : S ∈ subsets) : a ∉ S := by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hS
      exact fun hm => ha (List.mem_toFinset.mp ((forcingClockCopies_spec value hnTail ht).1 hm))
    have heq : (forcingClockCopies value (a :: tail)).map ForcingClockCopy.selected =
        subsets.map (insert a) ++ subsets := by
      simp [forcingClockCopies, subsets, List.map_map, Function.comp_def]
    rw [heq]
    refine List.nodup_append'.mpr ⟨?_, ih hnTail, ?_⟩
    · apply List.Nodup.map_on _ (ih hnTail)
      intro S hS T hT h
      simpa only [Finset.erase_insert (hmissing hS), Finset.erase_insert (hmissing hT)]
        using congrArg (fun A : Finset ι => A.erase a) h
    · intro S hS hrest
      obtain ⟨T, _, rfl⟩ := List.mem_map.mp hS
      exact hmissing hrest (Finset.mem_insert_self _ _)

def forcingClockCopyAt {ι G : Type*} [DecidableEq ι] [AddCommGroup G]
    (value : ι → G) (word : List ι) (i : Fin (forcingPacketTerms (word.map value)).length) :
    ForcingClockCopy ι G :=
  (forcingClockCopies value word).get
    (Fin.cast (by rw [← forcingClockCopies_forget value word, List.length_map]) i)

theorem forcingClockCopyAt_forget {ι G : Type*} [DecidableEq ι] [AddCommGroup G]
    (value : ι → G) (word : List ι) (i : Fin (forcingPacketTerms (word.map value)).length) :
    ((forcingClockCopyAt value word i).sign, (forcingClockCopyAt value word i).shift) =
      (forcingPacketSign (word.map value) i, forcingPacketShift (word.map value) i) := by
  have hlen : (forcingClockCopies value word).length = (forcingPacketTerms (word.map value)).length := by
    rw [← forcingClockCopies_forget value word, List.length_map]
  have hi : i.val < (forcingClockCopies value word).length := by
    rw [hlen]
    exact i.isLt
  have h := congrArg (fun xs : List (ℤ × G) => xs[i.val]?) (forcingClockCopies_forget value word)
  simpa [forcingClockCopyAt, forcingPacketSign, forcingPacketShift, List.get_eq_getElem,
    getElem?_pos, i.isLt, hi] using h

theorem forcingClockCopyAt_spec {ι G : Type*} [DecidableEq ι] [AddCommGroup G]
    (value : ι → G) {word : List ι} (hn : word.Nodup)
    (i : Fin (forcingPacketTerms (word.map value)).length) :
    let t := forcingClockCopyAt value word i
    t.selected ⊆ word.toFinset ∧ |t.sign| = 1 ∧ t.shift = ∑ a ∈ t.selected, value a := by
  apply forcingClockCopies_spec value hn
  exact List.get_mem _ _

theorem forcingClockCopyAt_empty {ι G : Type*} [DecidableEq ι] [AddCommGroup G]
    (value : ι → G) {word : List ι} (hn : word.Nodup) :
    ∃ empty : Fin (forcingPacketTerms (word.map value)).length,
      ∀ i, (forcingClockCopyAt value word i).selected = ∅ ↔ i = empty := by
  obtain ⟨t, ht, he⟩ := forcingClockCopies_exists_empty value word
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp ht
  let n := (forcingClockCopies value word).length
  let k := (forcingPacketTerms (word.map value)).length
  have hlen : n = k := by dsimp [n, k]; rw [← forcingClockCopies_forget value word, List.length_map]
  refine ⟨Fin.cast hlen j, ?_⟩
  intro i
  have he₀ : (forcingClockCopyAt value word (Fin.cast hlen j)).selected = ∅ := by
    change ((forcingClockCopies value word).get (Fin.cast hlen.symm (Fin.cast hlen j))).selected = ∅
    rw [show Fin.cast hlen.symm (Fin.cast hlen j) = j from Fin.ext rfl, hj]
    exact he
  refine ⟨?_, fun h => h ▸ he₀⟩
  intro hi
  let masks := (forcingClockCopies value word).map ForcingClockCopy.selected
  have hm : masks.Nodup := forcingClockCopies_selected_nodup value hn
  have hlen' : k = masks.length := by dsimp [masks]; rw [List.length_map]; exact hlen.symm
  have hg (i : Fin k) : masks.get (Fin.cast hlen' i) = (forcingClockCopyAt value word i).selected := by
    simp [masks, forcingClockCopyAt, List.get_eq_getElem]
  have e := hm.get_inj_iff.mp ((hg i).trans (hi.trans (he₀.symm.trans (hg (Fin.cast hlen j)).symm)))
  exact (Fin.cast_injective _ e)

end Erdos269Proof

end

/- Inlined local module ClockSelection. -/
section


/-! Finite simultaneous approximation for the genuine clock searches. -/

namespace Erdos269Proof

theorem simultaneous_dirichlet {r N : ℕ} (hN : 0 < N) (α : Fin r → ℝ) :
    ∃ n : ℕ, 0 < n ∧ n ≤ N ^ r ∧ ∃ z : Fin r → ℤ,
      ∀ i, |(n : ℝ) * α i - z i| < 1 / N := by
  classical
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  let color : Fin (N ^ r + 1) → (Fin r → Fin N) := fun n i =>
    ⟨⌊Int.fract ((n : ℕ) * α i) * N⌋₊, by
      apply (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hNR.le)).mpr
      exact_mod_cast mul_lt_of_lt_one_left hNR (Int.fract_lt_one _)⟩
  have hsize : Fintype.card (Fin r → Fin N) < Fintype.card (Fin (N ^ r + 1)) := by
    simp
  obtain ⟨x, y, hxy, hc⟩ := Fintype.exists_ne_map_eq_of_card_lt color hsize
  wlog hlt : x < y generalizing x y
  · apply this y x hxy.symm hc.symm
    exact lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hxy)
  refine ⟨(y : ℕ) - x, by omega, by omega,
    (fun i => ⌊(y : ℕ) * α i⌋ - ⌊(x : ℕ) * α i⌋), ?_⟩
  intro i
  have hci := congrArg Fin.val (congrFun hc i)
  change ⌊Int.fract ((x : ℕ) * α i) * N⌋₊ =
    ⌊Int.fract ((y : ℕ) * α i) * N⌋₊ at hci
  have hsmall : |Int.fract ((y : ℕ) * α i) * N -
      Int.fract ((x : ℕ) * α i) * N| < 1 := by
    apply Int.abs_sub_lt_one_of_floor_eq_floor
    have hx0 := mul_nonneg (Int.fract_nonneg ((x : ℕ) * α i)) hNR.le
    have hy0 := mul_nonneg (Int.fract_nonneg ((y : ℕ) * α i)) hNR.le
    rw [← Int.floor_toNat, ← Int.floor_toNat] at hci
    have hxf := Int.floor_nonneg.mpr hx0
    have hyf := Int.floor_nonneg.mpr hy0
    omega
  have hcast : (((y : ℕ) - (x : ℕ) : ℕ) : ℝ) = (y : ℕ) - (x : ℕ) := by
    rw [Nat.cast_sub (by omega)]
  rw [hcast, Int.cast_sub]
  have heq : ((y : ℕ) - (x : ℕ) : ℝ) * α i -
      (⌊(y : ℕ) * α i⌋ - ⌊(x : ℕ) * α i⌋ : ℝ) =
      Int.fract ((y : ℕ) * α i) - Int.fract ((x : ℕ) * α i) := by
    simp only [Int.fract]
    ring
  rw [heq]
  apply (lt_div_iff₀ hNR).mpr
  simpa only [← sub_mul, abs_mul, abs_of_pos hNR] using hsmall

end Erdos269Proof

end

/- Inlined local module ClockBoxes. -/
section


/-! Rectangular simultaneous approximation with a product bound for clock searches. -/

namespace Erdos269Proof

theorem simultaneous_dirichlet_rectangular {ι : Type*} [Fintype ι]
    (N : ι → ℕ) (hN : ∀ i, 0 < N i) (α : ι → ℝ) :
    ∃ n : ℕ, 0 < n ∧ n ≤ ∏ i, N i ∧ ∃ z : ι → ℤ,
      ∀ i, |(n : ℝ) * α i - z i| < 1 / N i := by
  classical
  let color : Fin ((∏ i, N i) + 1) → (∀ i, Fin (N i)) := fun n i =>
    ⟨⌊Int.fract ((n : ℕ) * α i) * N i⌋₊, by
      have hNR : (0 : ℝ) < N i := by exact_mod_cast hN i
      apply (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hNR.le)).mpr
      exact_mod_cast mul_lt_of_lt_one_left hNR (Int.fract_lt_one _)⟩
  have hsize : Fintype.card (∀ i, Fin (N i)) <
      Fintype.card (Fin ((∏ i, N i) + 1)) := by simp
  obtain ⟨x, y, hxy, hc⟩ := Fintype.exists_ne_map_eq_of_card_lt color hsize
  wlog hlt : x < y generalizing x y
  · apply this y x hxy.symm hc.symm
    exact lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hxy)
  refine ⟨(y : ℕ) - x, by omega, by omega,
    (fun i => ⌊(y : ℕ) * α i⌋ - ⌊(x : ℕ) * α i⌋), ?_⟩
  intro i
  have hNR : (0 : ℝ) < N i := by exact_mod_cast hN i
  have hci := congrArg Fin.val (congrFun hc i)
  change ⌊Int.fract ((x : ℕ) * α i) * N i⌋₊ =
    ⌊Int.fract ((y : ℕ) * α i) * N i⌋₊ at hci
  have hsmall : |Int.fract ((y : ℕ) * α i) * N i -
      Int.fract ((x : ℕ) * α i) * N i| < 1 := by
    apply Int.abs_sub_lt_one_of_floor_eq_floor
    have hx0 := mul_nonneg (Int.fract_nonneg ((x : ℕ) * α i)) hNR.le
    have hy0 := mul_nonneg (Int.fract_nonneg ((y : ℕ) * α i)) hNR.le
    rw [← Int.floor_toNat, ← Int.floor_toNat] at hci
    have hxf := Int.floor_nonneg.mpr hx0
    have hyf := Int.floor_nonneg.mpr hy0
    omega
  have hcast : (((y : ℕ) - (x : ℕ) : ℕ) : ℝ) = (y : ℕ) - (x : ℕ) := by
    rw [Nat.cast_sub (by omega)]
  rw [hcast, Int.cast_sub]
  have heq : ((y : ℕ) - (x : ℕ) : ℝ) * α i -
      (⌊(y : ℕ) * α i⌋ - ⌊(x : ℕ) * α i⌋ : ℝ) =
      Int.fract ((y : ℕ) * α i) - Int.fract ((x : ℕ) * α i) := by
    simp only [Int.fract]
    ring
  rw [heq]
  apply (lt_div_iff₀ hNR).mpr
  simpa only [← sub_mul, abs_mul, abs_of_pos hNR] using hsmall

end Erdos269Proof

end

/- Inlined local module SourceClockSelection. -/
section


/-! Joint physical-clock and source-coordinate approximation from one collision. -/

namespace Erdos269Proof

theorem joint_clock_source_approximation {ι κ : Type*} [Fintype ι] [Fintype κ]
    (clockPrecision : ι → ℕ) (sourcePrecision : κ → ℕ)
    (hc : ∀ i, 0 < clockPrecision i) (hs : ∀ j, 0 < sourcePrecision j)
    (clockRatio : ι → ℝ) (sourceCoefficient : κ → ℝ) (Q : ℕ) :
    ∃ n : ℕ, 0 < n ∧ n ≤ (∏ i, clockPrecision i) * (∏ j, sourcePrecision j) ∧
      ∃ clockIndex : ι → ℤ, ∃ sourceIndex : κ → ℤ,
        (∀ i, |(n : ℝ) * clockRatio i - clockIndex i| < 1 / clockPrecision i) ∧
        (∀ j, |((Q * n : ℕ) : ℝ) * sourceCoefficient j - sourceIndex j| <
          1 / sourcePrecision j) := by
  let N : ι ⊕ κ → ℕ := Sum.elim clockPrecision sourcePrecision
  let α : ι ⊕ κ → ℝ := Sum.elim clockRatio (fun j => (Q : ℝ) * sourceCoefficient j)
  obtain ⟨n, hn, hcap, z, hz⟩ := simultaneous_dirichlet_rectangular N
    (by intro i; cases i with | inl i => exact hc i | inr j => exact hs j) α
  refine ⟨n, hn, ?_, (fun i => z (.inl i)), (fun j => z (.inr j)), ?_, ?_⟩
  · simpa [N, Fintype.prod_sum_type] using hcap
  · intro i
    exact hz (.inl i)
  · intro j
    have h := hz (.inr j)
    change |(n : ℝ) * ((Q : ℝ) * sourceCoefficient j) - z (.inr j)| <
      1 / sourcePrecision j at h
    convert h using 1 <;> push_cast <;> ring

theorem rounded_basis_row_bound {ι κ : Type*} [Fintype κ]
    (rows : ι → κ → ℝ) (coefficient : κ → ℝ) (integerCoefficient : κ → ℤ)
    {t L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (width : ι → ℝ)
    (hwidth : ∀ i, 0 ≤ width i)
    (hrows : ∀ i j, |rows i j| ≤ width i * L)
    (herror : ∀ j, |t * coefficient j - integerCoefficient j| ≤ ε) :
    ∀ i, |t * (∑ j, coefficient j * rows i j) -
      ∑ j, (integerCoefficient j : ℝ) * rows i j| ≤
        Fintype.card κ * width i * L * ε := by
  intro i
  have heq : t * (∑ j, coefficient j * rows i j) -
      ∑ j, (integerCoefficient j : ℝ) * rows i j =
      ∑ j, (t * coefficient j - integerCoefficient j) * rows i j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [heq]
  calc
    |∑ j, (t * coefficient j - integerCoefficient j) * rows i j| ≤
        ∑ j, |(t * coefficient j - integerCoefficient j) * rows i j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : κ, ε * (width i * L) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul (herror j) (hrows i j) (abs_nonneg _) hε
    _ = Fintype.card κ * width i * L * ε := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end Erdos269Proof

end

/- Inlined local module SourceWidth. -/
section



/-! Multiplier-uniform source row errors from a joint coefficient approximation. -/

namespace Erdos269Proof

theorem uniform_source_width_contraction {ι κ : Type*} [Fintype κ]
    {Y η s : ℝ} (hY : 1 < Y) (hη : 0 < η) (hs : s < η / 20)
    (hcard : (Fintype.card κ : ℝ) ≤ Y ^ (η / 2))
    (rows : ι → κ → ℝ) (coefficient : κ → ℝ) (integerCoefficient : κ → ℤ)
    (width : ι → ℝ) (hwidth : ∀ i, 0 < width i) {t : ℝ}
    (hrows : ∀ i j, |rows i j| ≤ width i * Y ^ η)
    (herror : ∀ j, |t * coefficient j - integerCoefficient j| ≤ Y ^ (-4 * η)) :
    ∀ m : ℝ, 0 ≤ m → m ≤ Y ^ s → ∀ i,
      |m * (t * (∑ j, coefficient j * rows i j) -
        ∑ j, (integerCoefficient j : ℝ) * rows i j)| < width i * Y ^ (-2 * η) := by
  intro m hm0 hm i
  have hY0 : 0 < Y := lt_trans zero_lt_one hY
  have hraw := rounded_basis_row_bound rows coefficient integerCoefficient
    (Real.rpow_nonneg hY0.le _) (Real.rpow_nonneg hY0.le _) width
    (fun i => (hwidth i).le) hrows herror i
  have hcombine : (Fintype.card κ : ℝ) * width i * Y ^ η * Y ^ (-4 * η) =
      (Fintype.card κ : ℝ) * width i * Y ^ (-3 * η) := by
    rw [mul_assoc, ← Real.rpow_add hY0]
    congr 2
    ring
  rw [hcombine] at hraw
  exact uniform_width_contraction hY hη hs hcard hm0 hm (hwidth i) hraw

end Erdos269Proof

end

/- Inlined local module UniformSourceClock. -/
section


/-! One genuine backward clock with an integer source reindex and uniform row errors. -/

namespace Erdos269Proof

theorem exists_uniform_source_clock_with_coordinate_error {r : ℕ} {κ ι : Type*} [Fintype κ]
    (reference : Fin r) (period : Fin r → ℝ) (hperiod : ∀ i, 0 < period i)
    (clockPrecision : Fin r → ℕ) (hc : ∀ i, 0 < clockPrecision i)
    (hphysical : ∀ i, (1 : ℝ) / clockPrecision i ≤ period reference / period i)
    {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N)
    {Y η s : ℝ} (hY : 1 < Y) (hη : 0 < η) (hs : s < η / 20)
    (hsourcePrecision : (1 : ℝ) / N ≤ Y ^ (-4 * η))
    (hcard : (Fintype.card κ : ℝ) ≤ Y ^ (η / 2))
    (rows : ι → κ → ℝ) (coefficient : κ → ℝ)
    (width : ι → ℝ) (hwidth : ∀ i, 0 < width i)
    (hrows : ∀ i j, |rows i j| ≤ width i * Y ^ η) :
    ∃ clock : Fin r → ℤ, ∃ reindex : κ → ℤ,
      (∀ i, clock i < 0) ∧ (∀ i, (Q : ℤ) ∣ clock i) ∧
      0 < -clock reference ∧
      -clock reference ≤ (Q : ℤ) * (∏ i, (clockPrecision i : ℤ)) *
        (N : ℤ) ^ Fintype.card κ ∧
      (∀ i, |period i * clock i - period reference * clock reference| <
        (Q : ℝ) * period i / clockPrecision i) ∧
      (∀ j, |(clock reference : ℝ) * coefficient j - (reindex j : ℝ)| < 1 / N) ∧
      ∀ m : ℝ, 0 ≤ m → m ≤ Y ^ s → ∀ i,
        |m * ((clock reference : ℝ) * (∑ j, coefficient j * rows i j) -
          ∑ j, (reindex j : ℝ) * rows i j)| < width i * Y ^ (-2 * η) := by
  obtain ⟨n, hn, hncap, z, d, hz, hd⟩ := joint_clock_source_approximation
    clockPrecision (fun _ : κ => N) hc (fun _ => hN)
    (fun i => period reference / period i) coefficient Q
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQZ : (0 : ℤ) < Q := by exact_mod_cast hQ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hzpos : ∀ i, 0 < z i := by
    intro i
    have hu := (abs_lt.mp (hz i)).2
    have ha : 0 < period reference / period i := div_pos (hperiod reference) (hperiod i)
    have hmul : period reference / period i ≤
        (n : ℝ) * (period reference / period i) := by nlinarith
    have hzR : (0 : ℝ) < z i := by linarith [hphysical i]
    exact_mod_cast hzR
  have hzref : z reference = n := by
    have h := hz reference
    rw [div_self (ne_of_gt (hperiod reference)), mul_one] at h
    have hN1 : (1 : ℝ) ≤ clockPrecision reference := by exact_mod_cast hc reference
    have hN0 : (0 : ℝ) < clockPrecision reference := by exact_mod_cast hc reference
    have hsmall : |(((n : ℤ) - z reference : ℤ) : ℝ)| < 1 := by
      push_cast
      exact h.trans_le ((div_le_one hN0).mpr hN1)
    have hsmallZ : |(n : ℤ) - z reference| < 1 := by exact_mod_cast hsmall
    have ha := abs_lt.mp hsmallZ
    omega
  refine ⟨fun i => -(Q : ℤ) * z i, fun j => -d j, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hQZ) (hzpos i)
  · intro i
    exact ⟨-z i, by ring⟩
  · dsimp
    rw [neg_mul, neg_neg]
    exact mul_pos hQZ (hzpos reference)
  · dsimp
    rw [neg_mul, neg_neg, hzref]
    have hcap : (n : ℤ) ≤ (∏ i, (clockPrecision i : ℤ)) *
        (N : ℤ) ^ Fintype.card κ := by
      simp only [Finset.prod_const, Finset.card_univ] at hncap
      exact_mod_cast hncap
    nlinarith
  · intro i
    have hbound := mul_lt_mul_of_pos_left (hz i) (mul_pos hQR (hperiod i))
    have heq : period i * (-(Q : ℤ) * z i : ℤ) -
        period reference * (-(Q : ℤ) * z reference : ℤ) =
        ((Q : ℝ) * period i) * ((n : ℝ) * (period reference / period i) - z i) := by
      push_cast
      rw [hzref]
      push_cast
      field_simp [ne_of_gt (hperiod i)]
      <;> ring
    rw [heq, abs_mul, abs_of_pos (mul_pos hQR (hperiod i))]
    convert hbound using 1 <;> ring
  · intro j
    dsimp
    rw [hzref]
    have heq : ((-(Q : ℤ) * (n : ℤ) : ℤ) : ℝ) * coefficient j - ((-d j : ℤ) : ℝ) =
        -(((Q * n : ℕ) : ℝ) * coefficient j - (d j : ℝ)) := by
      push_cast
      ring
    rw [heq, abs_neg]
    exact hd j
  · intro m hm0 hm i
    have herror : ∀ j, |(((Q * n : ℕ) : ℝ) * coefficient j) - d j| ≤
        Y ^ (-4 * η) := fun j => (hd j).le.trans hsourcePrecision
    have h := uniform_source_width_contraction hY hη hs hcard rows coefficient d
      width hwidth hrows herror m hm0 hm i
    dsimp
    rw [hzref]
    have heq : m * ((-(Q : ℤ) * (n : ℤ) : ℤ) *
        (∑ j, coefficient j * rows i j) - ∑ j, ((-d j : ℤ) : ℝ) * rows i j) =
        -(m * (((Q * n : ℕ) : ℝ) * (∑ j, coefficient j * rows i j) -
          ∑ j, (d j : ℝ) * rows i j)) := by
      push_cast
      simp only [neg_mul]
      rw [Finset.sum_neg_distrib]
      ring
    rw [heq, abs_neg]
    exact h

theorem exists_uniform_source_clock {r : ℕ} {κ ι : Type*} [Fintype κ]
    (reference : Fin r) (period : Fin r → ℝ) (hperiod : ∀ i, 0 < period i)
    (clockPrecision : Fin r → ℕ) (hc : ∀ i, 0 < clockPrecision i)
    (hphysical : ∀ i, (1 : ℝ) / clockPrecision i ≤ period reference / period i)
    {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N)
    {Y η s : ℝ} (hY : 1 < Y) (hη : 0 < η) (hs : s < η / 20)
    (hsourcePrecision : (1 : ℝ) / N ≤ Y ^ (-4 * η))
    (hcard : (Fintype.card κ : ℝ) ≤ Y ^ (η / 2))
    (rows : ι → κ → ℝ) (coefficient : κ → ℝ)
    (width : ι → ℝ) (hwidth : ∀ i, 0 < width i)
    (hrows : ∀ i j, |rows i j| ≤ width i * Y ^ η) :
    ∃ clock : Fin r → ℤ, ∃ reindex : κ → ℤ,
      (∀ i, clock i < 0) ∧ (∀ i, (Q : ℤ) ∣ clock i) ∧
      0 < -clock reference ∧
      -clock reference ≤ (Q : ℤ) * (∏ i, (clockPrecision i : ℤ)) *
        (N : ℤ) ^ Fintype.card κ ∧
      (∀ i, |period i * clock i - period reference * clock reference| <
        (Q : ℝ) * period i / clockPrecision i) ∧
      ∀ m : ℝ, 0 ≤ m → m ≤ Y ^ s → ∀ i,
        |m * ((clock reference : ℝ) * (∑ j, coefficient j * rows i j) -
          ∑ j, (reindex j : ℝ) * rows i j)| < width i * Y ^ (-2 * η) := by
  obtain ⟨clock, reindex, hnegative, hdiv, hpositive, hheight, hclock, hcoordinate, herror⟩ :=
    exists_uniform_source_clock_with_coordinate_error reference period hperiod
      clockPrecision hc hphysical hQ hN hY hη hs hsourcePrecision hcard
      rows coefficient width hwidth hrows
  exact ⟨clock, reindex, hnegative, hdiv, hpositive, hheight, hclock, herror⟩

end Erdos269Proof

end

/- Inlined local module IntegralSourceClock. -/
section


/-! The uniform clock construction with reindexing in an actual integer source lattice. -/

namespace Erdos269Proof

theorem integer_source_reindex_row {κ ι : Type*} [Fintype κ]
    (basis : κ → ι → ℤ) (integerCoefficient : κ → ℤ) (row : (ι → ℝ) →ₗ[ℝ] ℝ) :
    row (fun i => ((∑ j, integerCoefficient j * basis j i : ℤ) : ℝ)) =
      ∑ j, (integerCoefficient j : ℝ) * row (fun i => (basis j i : ℝ)) := by
  have heq : (fun i => ((∑ j, integerCoefficient j * basis j i : ℤ) : ℝ)) =
      ∑ j, (integerCoefficient j : ℝ) • (fun i => (basis j i : ℝ)) := by
    funext i
    simp
  rw [heq, map_sum]
  simp only [map_smul, smul_eq_mul]

theorem exists_integral_source_clock {r : ℕ} {κ ι ρ : Type*} [Fintype κ]
    (reference : Fin r) (period : Fin r → ℝ) (hperiod : ∀ i, 0 < period i)
    (clockPrecision : Fin r → ℕ) (hc : ∀ i, 0 < clockPrecision i)
    (hphysical : ∀ i, (1 : ℝ) / clockPrecision i ≤ period reference / period i)
    {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N)
    {Y η s : ℝ} (hY : 1 < Y) (hη : 0 < η) (hs : s < η / 20)
    (hsourcePrecision : (1 : ℝ) / N ≤ Y ^ (-4 * η))
    (hcard : (Fintype.card κ : ℝ) ≤ Y ^ (η / 2))
    (basis : κ → ι → ℤ) (coefficient : κ → ℝ)
    (rows : ρ → (ι → ℝ) →ₗ[ℝ] ℝ) (β width : ρ → ℝ)
    (hwidth : ∀ a, 0 < width a)
    (hrows : ∀ a j, |rows a (fun i => (basis j i : ℝ))| ≤ width a * Y ^ η)
    (hβ : ∀ a, β a = ∑ j, coefficient j * rows a (fun i => (basis j i : ℝ))) :
    ∃ clock : Fin r → ℤ, ∃ reindex : ι → ℤ,
      reindex ∈ Submodule.span ℤ (Set.range basis) ∧
      (∀ i, clock i < 0) ∧ (∀ i, (Q : ℤ) ∣ clock i) ∧
      0 < -clock reference ∧
      -clock reference ≤ (Q : ℤ) * (∏ i, (clockPrecision i : ℤ)) *
        (N : ℤ) ^ Fintype.card κ ∧
      (∀ i, |period i * clock i - period reference * clock reference| <
        (Q : ℝ) * period i / clockPrecision i) ∧
      ∀ m : ℝ, 0 ≤ m → m ≤ Y ^ s → ∀ a,
        |m * ((clock reference : ℝ) * β a - rows a (fun i => (reindex i : ℝ)))| <
          width a * Y ^ (-2 * η) := by
  obtain ⟨clock, z, hnegative, hdiv, hpositive, hheight, hclock, herror⟩ :=
    exists_uniform_source_clock reference period hperiod clockPrecision hc hphysical hQ hN
      hY hη hs hsourcePrecision hcard
      (fun a j => rows a (fun i => (basis j i : ℝ))) coefficient width hwidth hrows
  let reindex : ι → ℤ := ∑ j, z j • basis j
  refine ⟨clock, reindex, ?_, hnegative, hdiv, hpositive, hheight, hclock, ?_⟩
  · exact Submodule.sum_mem _ (fun j _ =>
      Submodule.smul_mem _ (z j) (Submodule.subset_span (Set.mem_range_self j)))
  · intro m hm0 hm a
    have hreindex : reindex = fun i => ∑ j, z j * basis j i := by
      funext i
      simp [reindex]
    rw [hreindex, integer_source_reindex_row, hβ]
    exact herror m hm0 hm a

end Erdos269Proof

end

/- Inlined local module SourceClockBasis. -/
section


/-! Basis expansion discharges the source-representation hypothesis of the joint clock. -/

namespace Erdos269Proof

theorem source_row_basis_expansion {κ ι : Type*} [Fintype κ]
    (basis : κ → ι → ℤ) (realBasis : Module.Basis κ ℝ (ι → ℝ))
    (hbasis : ∀ j, realBasis j = fun i => (basis j i : ℝ))
    (source : ι → ℝ) (row : (ι → ℝ) →ₗ[ℝ] ℝ) :
    row source = ∑ j, realBasis.repr source j * row (fun i => (basis j i : ℝ)) := by
  have h := congrArg row (realBasis.sum_repr source)
  simpa only [map_sum, map_smul, smul_eq_mul, hbasis] using h.symm

theorem exists_integral_source_clock_of_basis {r : ℕ} {κ ι ρ : Type*} [Fintype κ]
    (reference : Fin r) (period : Fin r → ℝ) (hperiod : ∀ i, 0 < period i)
    (clockPrecision : Fin r → ℕ) (hc : ∀ i, 0 < clockPrecision i)
    (hphysical : ∀ i, (1 : ℝ) / clockPrecision i ≤ period reference / period i)
    {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N)
    {Y η s : ℝ} (hY : 1 < Y) (hη : 0 < η) (hs : s < η / 20)
    (hsourcePrecision : (1 : ℝ) / N ≤ Y ^ (-4 * η))
    (hcard : (Fintype.card κ : ℝ) ≤ Y ^ (η / 2))
    (basis : κ → ι → ℤ) (realBasis : Module.Basis κ ℝ (ι → ℝ))
    (hbasis : ∀ j, realBasis j = fun i => (basis j i : ℝ))
    (source : ι → ℝ) (rows : ρ → (ι → ℝ) →ₗ[ℝ] ℝ)
    (width : ρ → ℝ) (hwidth : ∀ a, 0 < width a)
    (hrows : ∀ a j, |rows a (realBasis j)| ≤ width a * Y ^ η) :
    ∃ clock : Fin r → ℤ, ∃ reindex : ι → ℤ,
      reindex ∈ Submodule.span ℤ (Set.range basis) ∧
      (∀ i, clock i < 0) ∧ (∀ i, (Q : ℤ) ∣ clock i) ∧
      0 < -clock reference ∧
      -clock reference ≤ (Q : ℤ) * (∏ i, (clockPrecision i : ℤ)) *
        (N : ℤ) ^ Fintype.card κ ∧
      (∀ i, |period i * clock i - period reference * clock reference| <
        (Q : ℝ) * period i / clockPrecision i) ∧
      ∀ m : ℝ, 0 ≤ m → m ≤ Y ^ s → ∀ a,
        |m * ((clock reference : ℝ) * rows a source -
          rows a (fun i => (reindex i : ℝ)))| < width a * Y ^ (-2 * η) := by
  apply exists_integral_source_clock reference period hperiod clockPrecision hc hphysical
    hQ hN hY hη hs hsourcePrecision hcard basis (fun j => realBasis.repr source j)
    rows (fun a => rows a source) width hwidth
  · intro a j
    simpa only [hbasis] using hrows a j
  · intro a
    exact source_row_basis_expansion basis realBasis hbasis source (rows a)

theorem clock_height_from_reference {ι : Type*}
    (period : ι → ℝ) (hperiod : ∀ i, 0 < period i)
    (clock : ι → ℤ) (reference : ι) {H : ℝ} (hheight : |(clock reference : ℝ)| ≤ H)
    (error : ι → ℝ)
    (herror : ∀ i, |period i * clock i - period reference * clock reference| ≤ error i) :
    ∀ i, |(clock i : ℝ)| ≤ (period reference * H + error i) / period i := by
  intro i
  apply (le_div_iff₀ (hperiod i)).mpr
  have htriangle := abs_sub_le (period i * (clock i : ℝ))
    (period reference * (clock reference : ℝ)) 0
  have habs : |period i * (clock i : ℝ)| ≤
      error i + period reference * H := by
    calc
      |period i * (clock i : ℝ)| ≤
          |period i * clock i - period reference * clock reference| +
            |period reference * (clock reference : ℝ)| := by
        simpa only [sub_zero] using htriangle
      _ ≤ error i + period reference * H := by
        rw [abs_mul, abs_of_pos (hperiod reference)]
        exact add_le_add (herror i) (mul_le_mul_of_nonneg_left hheight (hperiod reference).le)
  rw [abs_mul, abs_of_pos (hperiod i)] at habs
  nlinarith

end Erdos269Proof

end

/- Inlined local module ClockPrecision. -/
section


/-! Explicit precision choices for prescribed physical-clock error. -/

namespace Erdos269Proof

theorem exists_clock_precision {ι : Type*} (period : ι → ℝ)
    (hperiod : ∀ i, 0 < period i) (reference : ι)
    {Q : ℕ} (hQ : 0 < Q) (tolerance : ι → ℝ) (htolerance : ∀ i, 0 < tolerance i) :
    ∃ precision : ι → ℕ,
      (∀ i, 0 < precision i) ∧
      (∀ i, (1 : ℝ) / precision i ≤ period reference / period i) ∧
      (∀ i, (Q : ℝ) * period i / precision i ≤ tolerance i) ∧
      ∀ i, (precision i : ℝ) ≤
        max (period i / period reference) ((Q : ℝ) * period i / tolerance i) + 1 := by
  classical
  let bound : ι → ℝ := fun i =>
    max (period i / period reference) ((Q : ℝ) * period i / tolerance i)
  let precision : ι → ℕ := fun i => ⌈bound i⌉₊
  have hbound (i : ι) : 0 < bound i :=
    lt_of_lt_of_le (div_pos (hperiod i) (hperiod reference)) (le_max_left _ _)
  have hprecision (i : ι) : 0 < precision i := by
    exact Nat.one_le_ceil_iff.mpr (hbound i)
  have hprecisionR (i : ι) : (0 : ℝ) < precision i := by exact_mod_cast hprecision i
  refine ⟨precision, hprecision, ?_, ?_, ?_⟩
  · intro i
    have hlarge : period i / period reference ≤ (precision i : ℝ) :=
      (le_max_left _ _).trans (Nat.le_ceil (bound i))
    have hcross := (div_le_iff₀ (hperiod reference)).mp hlarge
    apply (div_le_div_iff₀ (hprecisionR i) (hperiod i)).mpr
    nlinarith
  · intro i
    have hlarge : (Q : ℝ) * period i / tolerance i ≤ (precision i : ℝ) :=
      (le_max_right _ _).trans (Nat.le_ceil (bound i))
    have hcross := (div_le_iff₀ (htolerance i)).mp hlarge
    exact (div_le_iff₀ (hprecisionR i)).mpr (by nlinarith)
  · intro i
    exact (Nat.ceil_lt_add_one (hbound i).le).le

theorem exists_source_precision {Y η : ℝ} (hY : 1 ≤ Y) (hη : 0 ≤ η) :
    ∃ N : ℕ, 0 < N ∧ (1 : ℝ) / N ≤ Y ^ (-4 * η) ∧ (N : ℝ) ≤ 2 * Y ^ (4 * η) := by
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hpow : 0 < Y ^ (4 * η) := Real.rpow_pos_of_pos hY0 _
  have hpow1 : 1 ≤ Y ^ (4 * η) := Real.one_le_rpow hY (by positivity)
  let N := ⌈Y ^ (4 * η)⌉₊
  have hN : 0 < N := Nat.one_le_ceil_iff.mpr hpow
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨N, hN, ?_, ?_⟩
  · rw [show -4 * η = -(4 * η) by ring, Real.rpow_neg hY0.le]
    simpa only [N, one_div] using one_div_le_one_div_of_le hpow (Nat.le_ceil _)
  · have h := Nat.ceil_lt_add_one hpow.le
    change (N : ℝ) ≤ _
    linarith

theorem exists_uniform_source_clock_with_tolerance {r : ℕ} {κ ι : Type*} [Fintype κ]
    (reference : Fin r) (period : Fin r → ℝ) (hperiod : ∀ i, 0 < period i)
    {Q : ℕ} (hQ : 0 < Q) (tolerance : Fin r → ℝ)
    (htolerance : ∀ i, 0 < tolerance i)
    {Y η s : ℝ} (hY : 1 < Y) (hη : 0 < η) (hs : s < η / 20)
    (hcard : (Fintype.card κ : ℝ) ≤ Y ^ (η / 2))
    (rows : ι → κ → ℝ) (coefficient : κ → ℝ)
    (width : ι → ℝ) (hwidth : ∀ i, 0 < width i)
    (hrows : ∀ i j, |rows i j| ≤ width i * Y ^ η) :
    ∃ clock : Fin r → ℤ, ∃ reindex : κ → ℤ,
      (∀ i, clock i < 0) ∧ (∀ i, (Q : ℤ) ∣ clock i) ∧
      (∀ i, |period i * clock i - period reference * clock reference| < tolerance i) ∧
      ((-clock reference : ℤ) : ℝ) ≤ (Q : ℝ) *
        (∏ i ∈ Finset.univ.erase reference, (max (period i / period reference)
          ((Q : ℝ) * period i / tolerance i) + 1)) *
        (2 * Y ^ (4 * η)) ^ Fintype.card κ ∧
      ∀ m : ℝ, 0 ≤ m → m ≤ Y ^ s → ∀ i,
        |m * ((clock reference : ℝ) * (∑ j, coefficient j * rows i j) -
          ∑ j, (reindex j : ℝ) * rows i j)| < width i * Y ^ (-2 * η) := by
  obtain ⟨precision, hprecision, hphysical, htol, hbound⟩ :=
    exists_clock_precision period hperiod reference hQ tolerance htolerance
  let adjusted : Fin r → ℕ := fun i => if i = reference then 1 else precision i
  have hadjusted (i : Fin r) : 0 < adjusted i := by
    by_cases hi : i = reference
    · simp [adjusted, hi]
    · simpa [adjusted, hi] using hprecision i
  have hadjustedPhysical (i : Fin r) :
      (1 : ℝ) / adjusted i ≤ period reference / period i := by
    by_cases hi : i = reference
    · subst i
      simp [adjusted, ne_of_gt (hperiod reference)]
    · simpa [adjusted, hi] using hphysical i
  obtain ⟨N, hN, hsource, hNbound⟩ := exists_source_precision hY.le hη.le
  obtain ⟨clock, reindex, hnegative, hdiv, hpositive, hheight, hclock, herror⟩ :=
    exists_uniform_source_clock reference period hperiod adjusted hadjusted hadjustedPhysical hQ hN
      hY hη hs hsource hcard rows coefficient width hwidth hrows
  refine ⟨clock, reindex, hnegative, hdiv, ?_, ?_, herror⟩
  · intro i
    by_cases hi : i = reference
    · subst i
      simpa only [sub_self, abs_zero] using htolerance reference
    · apply (hclock i).trans_le
      simpa [adjusted, hi] using htol i
  · have hheightR : ((-clock reference : ℤ) : ℝ) ≤
        (Q : ℝ) * (∏ i, (adjusted i : ℝ)) * (N : ℝ) ^ Fintype.card κ := by
      exact_mod_cast hheight
    apply hheightR.trans
    have herase : (∏ i, (adjusted i : ℝ)) =
        ∏ i ∈ Finset.univ.erase reference, (precision i : ℝ) := by
      rw [← Finset.prod_erase Finset.univ (f := fun i : Fin r => (adjusted i : ℝ))
        (show (adjusted reference : ℝ) = 1 by simp [adjusted])]
      apply Finset.prod_congr rfl
      intro i hi
      simp [adjusted, (Finset.mem_erase.mp hi).1]
    have hproduct : (∏ i, (adjusted i : ℝ)) ≤
        ∏ i ∈ Finset.univ.erase reference,
          (max (period i / period reference) ((Q : ℝ) * period i / tolerance i) + 1) := by
      rw [herase]
      exact Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hbound i)
    have hpower := pow_le_pow_left₀ (show (0 : ℝ) ≤ N from Nat.cast_nonneg _)
      hNbound (Fintype.card κ)
    have hleft : 0 ≤ (Q : ℝ) * ∏ i, (adjusted i : ℝ) := by positivity
    have hright := hleft.trans (mul_le_mul_of_nonneg_left hproduct (Nat.cast_nonneg _))
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hproduct (Nat.cast_nonneg _)) hpower
      (by positivity) hright

end Erdos269Proof

end

/- Inlined local module ForcingAuxiliaryReturns. -/
section




/-! Genuine backward returns with one modulus and a coordinate height bound. -/

namespace Erdos269Proof

theorem exists_forcing_backward_clock {ι : Type*} [Fintype ι]
    (period : ι → ℝ) (ref : ι) {ℓ M : ℝ} (hℓ : 0 < ℓ)
    (hperiod : ∀ i, ℓ ≤ period i ∧ period i ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q : ℕ} {δ : ℝ}, 0 < Q → 0 < δ → δ ≤ 1 →
      ∃ e : ι → ℤ, ∀ i, e i < 0 ∧ (Q : ℤ) ∣ e i ∧
        |(e i : ℝ)| ≤ C * ((Q : ℝ) / δ) ^ Fintype.card ι ∧
        |period i * (e i : ℝ) - period ref * (e ref : ℝ)| < δ := by
  classical
  let _ : Nonempty ι := ⟨ref⟩
  let r := Fintype.card ι
  let K := M / ℓ + M + 1
  let C := (M * K ^ (r - 1) + 1) / ℓ
  have hp (i : ι) : 0 < period i := hℓ.trans_le (hperiod i).1
  have hM : 0 < M := (hp ref).trans_le (hperiod ref).2
  have hK : 0 < K := by dsimp [K]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro Q δ hQ hδ hδ₁
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQZ : (0 : ℤ) < Q := by exact_mod_cast hQ
  have hQ₁ : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  let V := (Q : ℝ) / δ
  have hV₁ : 1 ≤ V := (one_le_div hδ).mpr (hδ₁.trans hQ₁)
  have hVQ : (Q : ℝ) ≤ V := (le_div_iff₀ hδ).mpr (by nlinarith only [hδ₁, hQR])
  obtain ⟨N, hN, hphys, htol, hprec⟩ :=
    exists_clock_precision period hp ref hQ (fun _ => δ) (fun _ => hδ)
  let prec (i : ι) := if i = ref then 1 else N i
  have hprecPos (i : ι) : 0 < prec i := by by_cases h : i = ref <;> simp [prec, h, hN]
  have hratio (i : ι) : (1 : ℝ) / prec i ≤ period ref / period i := by
    by_cases hi : i = ref
    · subst i
      simp [prec, (hp ref).ne']
    · simpa [prec, hi] using hphys i
  obtain ⟨n, hn, hcap, z, hz⟩ :=
    simultaneous_dirichlet_rectangular prec hprecPos (fun i => period ref / period i)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hzPos (i : ι) : 0 < z i := by
    have hm := le_mul_of_one_le_left (div_pos (hp ref) (hp i)).le hnR
    exact_mod_cast (show (0 : ℝ) < (z i : ℝ) by
      linarith only [(abs_lt.mp (hz i)).2, hratio i, hm])
  have href : z ref = n := by
    have h := hz ref
    simp only [prec, ite_eq_left rfl, Nat.cast_one, div_one, div_self (hp ref).ne', mul_one] at h
    have hZ : |(n : ℤ) - z ref| < 1 := by exact_mod_cast h
    have := abs_lt.mp hZ
    omega
  let e (i : ι) := -(Q : ℤ) * z i
  have heNeg (i : ι) : e i < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hQZ) (hzPos i)
  have hgap (i : ι) : |period i * (e i : ℝ) - period ref * (e ref : ℝ)| < δ := by
    by_cases hi : i = ref
    · simpa [hi] using hδ
    have heq : period i * (e i : ℝ) - period ref * (e ref : ℝ) =
        ((Q : ℝ) * period i) * ((n : ℝ) * (period ref / period i) - z i) := by
      simp only [e, Int.cast_mul, Int.cast_neg, Int.cast_natCast, href]
      field_simp [(hp i).ne']
      <;> ring
    rw [heq, abs_mul, abs_of_pos (mul_pos hQR (hp i))]
    have hlt := mul_lt_mul_of_pos_left (hz i) (mul_pos hQR (hp i))
    have hlt' : ((Q : ℝ) * period i) *
        |(n : ℝ) * (period ref / period i) - z i| < (Q : ℝ) * period i / N i := by
      simpa only [prec, ite_eq_right hi, mul_one_div] using hlt
    exact hlt'.trans_le (htol i)
  have hcapPrec (i : ι) : (N i : ℝ) ≤ K * V := by
    apply (hprec i).trans
    have h₁ : period i / period ref ≤ M / ℓ :=
      div_le_div₀ hM.le (hperiod i).2 hℓ (hperiod ref).1
    have h₂ : (Q : ℝ) * period i / δ ≤ M * V := by
      dsimp [V]
      rw [mul_comm (Q : ℝ) (period i), mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (hperiod i).2 (by positivity)
    have h₃ : M / ℓ ≤ (M / ℓ) * V := le_mul_of_one_le_right (by positivity) hV₁
    calc
      _ ≤ (M / ℓ) * V + M * V + V := by
        apply add_le_add _ hV₁
        exact max_le ((h₁.trans h₃).trans (le_add_of_nonneg_right (by positivity)))
          (h₂.trans (le_add_of_nonneg_left (by positivity)))
      _ = K * V := by dsimp [K]; ring
  have hprod : (∏ i, (prec i : ℝ)) ≤ (K * V) ^ (r - 1) := by
    rw [← Finset.prod_erase Finset.univ (f := fun i : ι => (prec i : ℝ))
      (show (prec ref : ℝ) = 1 by simp [prec])]
    calc
      _ ≤ ∏ _i ∈ Finset.univ.erase ref, K * V := by
        apply Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        intro i hi
        simpa only [prec, ite_eq_right (Finset.mem_erase.mp hi).1] using hcapPrec i
      _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hr : 0 < r := Fintype.card_pos
  have heRef : |(e ref : ℝ)| ≤ K ^ (r - 1) * V ^ r := by
    have hnc : (n : ℝ) ≤ ∏ i, (prec i : ℝ) := by exact_mod_cast hcap
    rw [abs_of_neg (by exact_mod_cast heNeg ref)]
    calc
      -(e ref : ℝ) = (Q : ℝ) * n := by simp [e, href]
      _ ≤ V * (K * V) ^ (r - 1) := mul_le_mul hVQ (hnc.trans hprod) (Nat.cast_nonneg _) (by positivity)
      _ = K ^ (r - 1) * (V ^ (r - 1) * V) := by rw [mul_pow]; ring
      _ = _ := by rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_le_iff.mpr hr)]
  refine ⟨e, fun i => ⟨heNeg i, ⟨-z i, by dsimp [e]; ring⟩, ?_, hgap i⟩⟩
  have hei : period i * |(e i : ℝ)| ≤ period ref * |(e ref : ℝ)| + δ := by
    rw [abs_of_neg (by exact_mod_cast heNeg i), abs_of_neg (by exact_mod_cast heNeg ref)]
    linarith only [(abs_lt.mp (hgap i)).1]
  have hVpow : 1 ≤ V ^ r := one_le_pow₀ hV₁
  have h := calc
    ℓ * |(e i : ℝ)| ≤ period i * |(e i : ℝ)| :=
      mul_le_mul_of_nonneg_right (hperiod i).1 (abs_nonneg _)
    _ ≤ period ref * |(e ref : ℝ)| + δ := hei
    _ ≤ M * (K ^ (r - 1) * V ^ r) + V ^ r :=
      (add_le_add) (mul_le_mul (hperiod ref).2 heRef (abs_nonneg _) hM.le) (hδ₁.trans hVpow)
    _ = (M * K ^ (r - 1) + 1) * V ^ r := by ring
  apply (mul_le_mul_iff_right₀ hℓ).mp
  convert h using 1
  dsimp [C]
  field_simp
  <;> ring

/-- The scale can be the analysis height or its logarithm. -/
theorem exists_forcing_backward_clock_at_scale {ι : Type*} [Fintype ι]
    (period : ι → ℝ) (ref : ι) {ℓ M : ℝ} (hℓ : 0 < ℓ)
    (hperiod : ∀ i, ℓ ≤ period i ∧ period i ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q : ℕ} {Z β γ K : ℝ},
      0 < Q → 1 ≤ Z → 0 ≤ β → 0 < K → (Q : ℝ) ≤ K * Z ^ γ →
      ∃ e : ι → ℤ, ∀ i, e i < 0 ∧ (Q : ℤ) ∣ e i ∧
        |(e i : ℝ)| ≤ (C * K ^ Fintype.card ι) *
          Z ^ ((Fintype.card ι : ℝ) * (β + γ)) ∧
        |period i * (e i : ℝ) - period ref * (e ref : ℝ)| < Z ^ (-β) := by
  obtain ⟨C, hC, hex⟩ := exists_forcing_backward_clock period ref hℓ hperiod
  refine ⟨C, hC, ?_⟩
  intro Q Z β γ K hQ hZ hβ hK hQcap
  have hZ₀ : 0 < Z := zero_lt_one.trans_le hZ
  have hδ := Real.rpow_pos_of_pos hZ₀ (-β)
  obtain ⟨e, he⟩ := hex hQ hδ (Real.rpow_le_one_of_one_le_of_nonpos hZ (neg_nonpos.mpr hβ))
  refine ⟨e, fun i => ⟨(he i).1, (he i).2.1, (he i).2.2.1.trans ?_, (he i).2.2.2⟩⟩
  have hratio : (Q : ℝ) / Z ^ (-β) ≤ K * Z ^ (β + γ) := calc
    _ = (Q : ℝ) * Z ^ β := by rw [Real.rpow_neg hZ₀.le, div_inv_eq_mul]
    _ ≤ (K * Z ^ γ) * Z ^ β := mul_le_mul_of_nonneg_right hQcap (Real.rpow_nonneg hZ₀.le β)
    _ = _ := by rw [Real.rpow_add hZ₀]; ring
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio _) hC.le).trans
  have hpow : (Z ^ (β + γ)) ^ Fintype.card ι = Z ^ ((Fintype.card ι : ℝ) * (β + γ)) := by
    rw [mul_comm, Real.rpow_mul hZ₀.le, Real.rpow_natCast]
  rw [mul_pow, hpow, mul_assoc]

theorem forcing_clock_pair_gap {P : Finset ℕ} {c κ B : ℝ}
    (hsep : PrimeLogSeparation (fun p : P => (p : ℕ)) c κ)
    (hB : 1 ≤ B) (e : P → ℤ) (hcap : ∀ i, |(e i : ℝ)| ≤ B)
    {p q : P} (hpq : p ≠ q) (hnz : e p ≠ 0 ∨ e q ≠ 0) :
    c * B ^ (-κ) ≤ |(e p : ℝ) * Real.log (p : ℕ) - (e q : ℝ) * Real.log (q : ℕ)| := by
  classical
  let u (i : P) := if i = p then e p else if i = q then -e q else 0
  have hu (i : P) : |(u i : ℝ)| ≤ B := by
    by_cases hi : i = p
    · subst i
      simpa [u] using hcap p
    · by_cases hj : i = q
      · subst i
        simpa [u, hpq.symm] using hcap q
      · simp [u, hi, hj, (zero_le_one.trans hB)]
  have he : primeLogForm (fun i : P => (i : ℕ)) u =
      (e p : ℝ) * Real.log (p : ℕ) - (e q : ℝ) * Real.log (q : ℕ) := by
    have hsplit (i : P) : (u i : ℝ) * Real.log (i : ℕ) =
        (if i = p then (e p : ℝ) * Real.log (p : ℕ) else 0) -
          (if i = q then (e q : ℝ) * Real.log (q : ℕ) else 0) := by
      by_cases hi : i = p
      · subst i
        simp [u, hpq]
      · by_cases hj : i = q
        · subst i
          simp [u, hpq.symm]
        · simp [u, hi, hj]
    simp only [primeLogForm, hsplit, Finset.sum_sub_distrib]
    simp
  rw [← he]
  apply hsep B hB u hu
  rcases hnz with h | h
  · exact ⟨p, by simpa [u] using h⟩
  · exact ⟨q, by simpa [u, hpq.symm] using h⟩

end Erdos269Proof

end

/- Inlined local module NoncentralClockBuffers. -/
section


/-! Actual buffer words and the central cluster selected by common cutoffs. -/

namespace Erdos269Proof

open scoped BigOperators Classical

noncomputable def clockWordAtCutoffs (P : Finset ℕ) (reference left right : ℝ) : List (ℝ × ℝ) :=
  actualClockWord P (smoothLogCount P (reference + left))
    (smoothLogCount P (reference + right) - smoothLogCount P (reference + left))

noncomputable def bareClockWord (P : Finset ℕ) (H : ℕ) (left right : ℝ) : List (P × ℤ) :=
  clockSort bareClockOffset
    ((clockOffsetRoster P H).filter (fun a => bareClockOffset a ∈ Set.Ico left right))

theorem mem_bareClockWord {P : Finset ℕ} {H : ℕ} {left right : ℝ} {a : P × ℤ} :
    a ∈ bareClockWord P H left right ↔ a ∈ clockOffsetRoster P H ∧
      bareClockOffset a ∈ Set.Ico left right := by
  rw [bareClockWord, mem_clockSort, Finset.mem_filter]

theorem clockWordAtCutoffs_eq_bare {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {p : ℕ} (hpP : p ∈ P)
    {c κ ε left right reference : ℝ} {H : ℕ}
    (hsep : PrimeLogSeparation (fun q : P => (q : ℕ)) c κ) (hH : 0 < H)
    (hε₀ : 0 ≤ ε) (hε : 2 * ε < bareClockGap c κ H)
    (horder : left ≤ right) (hzero : (0 : ℝ) ∉ Set.Ico left right)
    (hleft : ∀ a ∈ clockOffsetRoster P H, ε < |bareClockOffset a - left|)
    (hright : ∀ a ∈ clockOffsetRoster P H, ε < |bareClockOffset a - right|)
    (center : P → ℤ) (hc : ∀ p : P, (H : ℤ) < center p)
    (hphase : ∀ p : P, |(center p : ℝ) * Real.log (p : ℕ) - reference| ≤ ε)
    (hcover : ∀ a, clockCopyOffset center reference a ∈ Set.Ico left right →
      a ∈ clockOffsetRoster P H) :
    clockWordAtCutoffs P reference left right =
      (bareClockWord P H left right).map (fun a => primeClockDigit P (clockCopyEvent center a)) := by
  have hnonzero (a : P × ℤ) (ha : bareClockOffset a ∈ Set.Ico left right) : a.2 ≠ 0 := by
    intro hz
    exact hzero (by simpa [bareClockOffset, hz] using ha)
  have hperturb (a : P × ℤ) : |clockCopyOffset center reference a - bareClockOffset a| ≤ ε := by
    rw [clockCopyOffset_sub_bare]
    exact hphase a.1
  have hmem (a : P × ℤ) : a ∈ bareClockWord P H left right ↔
      clockCopyOffset center reference a ∈ Set.Ico left right := by
    rw [mem_bareClockWord]
    constructor
    · rintro ⟨ha, hab⟩
      exact (perturbed_clock_in_interval_iff (hperturb a) (hleft a ha) (hright a ha)).mpr hab
    · intro ha
      have h := hcover a ha
      exact ⟨h, (perturbed_clock_in_interval_iff (hperturb a) (hleft a h) (hright a h)).mp ha⟩
  have hsorted : (bareClockWord P H left right).Pairwise
      (fun a b => bareClockOffset a < bareClockOffset b) := by
    unfold bareClockWord
    apply clockSort_pairwise_lt
    intro a ha b hb he
    obtain ⟨ha, ha'⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, _⟩ := Finset.mem_filter.mp hb
    by_contra hne
    have hgap := bareClockOffset_abs_sub_ge hsep hH ha hb hne (Or.inl (hnonzero a ha'))
    rw [he, sub_self, abs_zero] at hgap
    linarith only [hgap, hε, hε₀]
  apply actualClockWord_eq_of_offset_roster hP hpP center reference horder hmem
  · intro a ha
    exact clockCopyExponent_pos_of_mem hc (mem_bareClockWord.mp ha).1
  · exact bareClockOffset_order_stable hsep hH hε hsorted
      (fun a ha => (mem_bareClockWord.mp ha).1)
      (fun a ha => hnonzero a (mem_bareClockWord.mp ha).2)
      (clockCopyOffset center reference) (fun a _ => hperturb a)

private def centralClockLabelEmbedding (P : Finset ℕ) : P ↪ P × ℤ :=
  ⟨fun p => (p, 0), fun _ _ he => congrArg Prod.fst he⟩

noncomputable def centralClockOffsets (P : Finset ℕ) (center : P → ℤ) (reference : ℝ) :
    List (P × ℤ) :=
  clockSort (clockCopyOffset center reference) (Finset.univ.map (centralClockLabelEmbedding P))

theorem mem_centralClockOffsets {P : Finset ℕ} {center : P → ℤ} {reference : ℝ}
    {a : P × ℤ} : a ∈ centralClockOffsets P center reference ↔ a.2 = 0 := by
  rw [centralClockOffsets, mem_clockSort, Finset.mem_map]
  constructor
  · rintro ⟨p, _, rfl⟩
    rfl
  · intro h
    exact ⟨a.1, Finset.mem_univ _, Prod.ext rfl h.symm⟩

theorem centralClockOffsets_labels_prod {P : Finset ℕ} (center : P → ℤ) (reference : ℝ) :
    ((centralClockOffsets P center reference).map (fun a => ((a.1 : ℕ) : ℝ))).prod =
      ∏ p : P, ((p : ℕ) : ℝ) := by
  unfold centralClockOffsets
  rw [((clockSort_perm _ _).map _).prod_eq, Finset.prod_map_toList, Finset.prod_map]
  rfl

theorem clockWordAtCutoffs_eq_center {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {p : ℕ} (hpP : p ∈ P) {c κ ε middle reference : ℝ} {H : ℕ}
    (hsep : PrimeLogSeparation (fun q : P => (q : ℕ)) c κ) (hH : 0 < H)
    (hε₀ : 0 ≤ ε) (hmiddle : ε < middle) (hmargin : middle + ε < bareClockGap c κ H)
    (center : P → ℤ) (hc : ∀ p : P, (H : ℤ) < center p)
    (hphase : ∀ p : P, |(center p : ℝ) * Real.log (p : ℕ) - reference| ≤ ε)
    (hcover : ∀ a, clockCopyOffset center reference a ∈ Set.Ico (-middle) middle →
      a ∈ clockOffsetRoster P H) :
    clockWordAtCutoffs P reference (-middle) middle =
      (centralClockOffsets P center reference).map (fun a => primeClockDigit P (clockCopyEvent center a)) := by
  have hm : 0 < middle := hε₀.trans_lt hmiddle
  have hpos (a : P × ℤ) (ha : a.2 = 0) : 0 < center a.1 + a.2 := by
    apply clockCopyExponent_pos_of_mem hc
    simp [ha, mem_clockOffsetRoster]
  have hmem (a : P × ℤ) : a ∈ centralClockOffsets P center reference ↔
      clockCopyOffset center reference a ∈ Set.Ico (-middle) middle := by
    rw [mem_centralClockOffsets]
    have hperturb : |clockCopyOffset center reference a - bareClockOffset a| ≤ ε := by
      rw [clockCopyOffset_sub_bare]
      exact hphase a.1
    constructor
    · intro hzero
      simp only [bareClockOffset, hzero, Int.cast_zero, zero_mul, sub_zero] at hperturb
      obtain ⟨h₀, h₁⟩ := abs_le.mp hperturb
      exact ⟨by linarith only [h₀, hmiddle], h₁.trans_lt hmiddle⟩
    · intro h
      by_contra hzero
      have ha := hcover a h
      obtain ⟨hl, hr⟩ := center_cutoffs_avoid_bare_clock hsep hH hε₀ hmiddle hmargin ha
      obtain ⟨h₀, h₁⟩ := (perturbed_clock_in_interval_iff hperturb hl hr).mp h
      have hab : |bareClockOffset a| ≤ middle := abs_le.mpr ⟨h₀, h₁.le⟩
      have hgap := bareClockOffset_noncentral_abs_ge hsep hH ha hzero
      linarith only [hab, hgap, hmargin, hε₀]
  apply actualClockWord_eq_of_offset_roster hP hpP center reference (by linarith only [hm]) hmem
  · exact fun a ha => hpos a (mem_centralClockOffsets.mp ha)
  · unfold centralClockOffsets
    apply clockSort_pairwise_lt
    intro a ha b hb he
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hb
    have ha₀ : 0 < center p + (0 : ℤ) := hpos (p, 0) rfl
    have hb₀ : 0 < center q + (0 : ℤ) := hpos (q, 0) rfl
    have ht : primeClockTime (clockCopyEvent center (p, 0)) =
        primeClockTime (clockCopyEvent center (q, 0)) := by
      rw [primeClockTime_clockCopyEvent ha₀.le, primeClockTime_clockCopyEvent hb₀.le]
      exact congrArg (reference + ·) he
    have hlabel := congrArg Prod.fst
      (primeClockTime_inj_of_positive hP (clockCopyEvent_pos ha₀) ht)
    exact congrArg (centralClockLabelEmbedding P) hlabel

end Erdos269Proof

end

/- Inlined local module NoncentralClockPacket. -/
section


/-! Construct the common left and right clock words for a family of copies. -/

namespace Erdos269Proof

open scoped BigOperators Classical

structure NoncentralClockPacket (P : Finset ℕ) {I : Type*} (reference : I → ℝ)
    (center : I → P → ℤ) (H : ℕ) (A middle ε : ℝ) where
  leftCut : ℝ
  rightCut : ℝ
  leftCut_range : -A - 1 ≤ leftCut ∧ leftCut < -A
  rightCut_range : A ≤ rightCut ∧ rightCut < A + 1
  leftCut_away : ∀ a ∈ clockOffsetRoster P H, ε < |bareClockOffset a - leftCut|
  rightCut_away : ∀ a ∈ clockOffsetRoster P H, ε < |bareClockOffset a - rightCut|
  left_before_center : leftCut ≤ -middle
  center_order : -middle ≤ middle
  center_before_right : middle ≤ rightCut
  leftActual : ∀ i, clockWordAtCutoffs P (reference i) leftCut (-middle) =
    (bareClockWord P H leftCut (-middle)).map (fun a => primeClockDigit P (clockCopyEvent (center i) a))
  centerActual : ∀ i, clockWordAtCutoffs P (reference i) (-middle) middle =
    (centralClockOffsets P (center i) (reference i)).map
      (fun a => primeClockDigit P (clockCopyEvent (center i) a))
  rightActual : ∀ i, clockWordAtCutoffs P (reference i) middle rightCut =
    (bareClockWord P H middle rightCut).map (fun a => primeClockDigit P (clockCopyEvent (center i) a))

theorem exists_noncentralClockPacket {P : Finset ℕ} {I : Type*}
    (hP : ∀ p ∈ P, p.Prime) {p : ℕ} (hpP : p ∈ P)
    {c κ ε A middle ℓ : ℝ} {H : ℕ}
    (hsep : PrimeLogSeparation (fun q : P => (q : ℕ)) c κ) (hH : 0 < H)
    (hε : 0 ≤ ε) (hmiddle : ε < middle) (hmarg : middle + ε < bareClockGap c κ H)
    (hA : middle ≤ A)
    (hℓ : 0 < ℓ) (hperiod : ∀ p : P, ℓ ≤ Real.log (p : ℕ))
    (hspan : A + 1 + ε ≤ (H : ℝ) * ℓ)
    (hsmall : 2 * ε < 1 / (((clockOffsetRoster P H).card : ℝ) + 1))
    (reference : I → ℝ) (center : I → P → ℤ)
    (hc : ∀ i p, (H : ℤ) < center i p)
    (hphase : ∀ i p, |(center i p : ℝ) * Real.log (p : ℕ) - reference i| ≤ ε) :
    Nonempty (NoncentralClockPacket P reference center H A middle ε) := by
  obtain ⟨left, hleft₀, hleft₁, hleftAway⟩ :=
    exists_clock_endpoint (clockOffsetRoster P H) bareClockOffset (-A - 1) hsmall
  obtain ⟨right, hright₀, hright₁, hrightAway⟩ :=
    exists_clock_endpoint (clockOffsetRoster P H) bareClockOffset A hsmall
  have hleft₁' : left < -A := by linarith only [hleft₁]
  have hleftM : left ≤ -middle := by linarith only [hleft₁', hA]
  have hrightM : middle ≤ right := hA.trans hright₀
  have hm : 0 < middle := hε.trans_lt hmiddle
  have horderM : -middle ≤ middle := by linarith only [hm]
  have hgap : 2 * ε < bareClockGap c κ H := by linarith only [hmarg, hmiddle]
  have hcut (a : P × ℤ) (ha : a ∈ clockOffsetRoster P H) :=
    center_cutoffs_avoid_bare_clock hsep hH hε hmiddle hmarg ha
  have hcover (i : I) (a : P × ℤ) (ha : clockCopyOffset (center i) (reference i) a ∈ Set.Ico left right) :
      a ∈ clockOffsetRoster P H := by
    apply clockCopyOffset_in_roster hℓ hperiod hspan (hphase i)
    have ha₀ := ha.1
    have ha₁ := ha.2
    exact abs_le.mpr ⟨by linarith only [hleft₀, ha₀], by linarith only [hright₁, ha₁]⟩
  refine ⟨⟨left, right, ⟨hleft₀, hleft₁'⟩, ⟨hright₀, hright₁⟩, hleftAway, hrightAway,
    hleftM, horderM, hrightM, ?_, ?_, ?_⟩⟩
  · intro i
    have hz : (0 : ℝ) ∉ Set.Ico left (-middle) := fun ha => (not_lt_of_ge (by linarith only [hm])) ha.2
    refine clockWordAtCutoffs_eq_bare hP hpP hsep hH hε hgap hleftM hz hleftAway
      (fun a ha => (hcut a ha).1) (center i) (hc i) (hphase i) ?_
    intro a ha
    exact hcover i a ⟨ha.1, ha.2.trans_le (horderM.trans hrightM)⟩
  · intro i
    apply clockWordAtCutoffs_eq_center hP hpP hsep hH hε hmiddle hmarg (center i) (hc i) (hphase i)
    intro a ha
    exact hcover i a ⟨hleftM.trans ha.1, ha.2.trans_le hrightM⟩
  · intro i
    have hz : (0 : ℝ) ∉ Set.Ico middle right := fun ha => hm.not_ge ha.1
    refine clockWordAtCutoffs_eq_bare hP hpP hsep hH hε hgap hrightM hz
      (fun a ha => (hcut a ha).2) hrightAway (center i) (hc i) (hphase i) ?_
    intro a ha
    exact hcover i a ⟨(hleftM.trans horderM).trans ha.1, ha.2⟩

namespace NoncentralClockPacket

variable {P : Finset ℕ} {I : Type*} {reference : I → ℝ} {center : I → P → ℤ}
  {H : ℕ} {A middle ε : ℝ} (packet : NoncentralClockPacket P reference center H A middle ε)

noncomputable def start (i : I) : ℕ := smoothLogCount P (reference i + packet.leftCut)

noncomputable def precentral (_ : NoncentralClockPacket P reference center H A middle ε)
    (i : I) : ℕ := smoothLogCount P (reference i - middle)

noncomputable def postcentral (_ : NoncentralClockPacket P reference center H A middle ε)
    (i : I) : ℕ := smoothLogCount P (reference i + middle)

noncomputable def finish (i : I) : ℕ := smoothLogCount P (reference i + packet.rightCut)

theorem matchedLeft (hP : ∀ p ∈ P, p.Prime) {p : ℕ} (hpP : p ∈ P) :
    ∃ word : List (ℝ × (I → ℝ)),
      word.map Prod.fst =
        (bareClockWord P H packet.leftCut (-middle)).map (fun a => ((a.1 : ℕ) : ℝ)) ∧
      ∀ i, PrefixClockSteps (P : Set ℕ) (packet.start i)
        (word.map (fun e => (e.1, e.2 i))) (packet.precentral i) := by
  apply matched_actualClockWord_steps hP hpP packet.start packet.precentral
  · intro i
    apply smoothLogCount_mono
    simpa only [sub_eq_add_neg] using add_le_add_right packet.left_before_center (reference i)
  · intro i
    change (actualClockWord P (smoothLogCount P (reference i + packet.leftCut))
      (smoothLogCount P (reference i - middle) - smoothLogCount P (reference i + packet.leftCut))).map
        Prod.fst = _
    rw [sub_eq_add_neg, ← clockWordAtCutoffs, packet.leftActual i, List.map_map]
    rfl

theorem matchedRight (hP : ∀ p ∈ P, p.Prime) {p : ℕ} (hpP : p ∈ P) :
    ∃ word : List (ℝ × (I → ℝ)),
      word.map Prod.fst =
        (bareClockWord P H middle packet.rightCut).map (fun a => ((a.1 : ℕ) : ℝ)) ∧
      ∀ i, PrefixClockSteps (P : Set ℕ) (packet.postcentral i)
        (word.map (fun e => (e.1, e.2 i))) (packet.finish i) := by
  apply matched_actualClockWord_steps hP hpP packet.postcentral packet.finish
  · intro i
    exact smoothLogCount_mono P (add_le_add_right packet.center_before_right (reference i))
  · intro i
    change (clockWordAtCutoffs P (reference i) middle packet.rightCut).map Prod.fst = _
    rw [packet.rightActual i, List.map_map]
    rfl

theorem centerSteps (hP : ∀ p ∈ P, p.Prime) {p : ℕ} (hpP : p ∈ P) (i : I) :
    PrefixClockSteps (P : Set ℕ) (packet.precentral i)
      (clockWordAtCutoffs P (reference i) (-middle) middle) (packet.postcentral i) := by
  unfold precentral postcentral clockWordAtCutoffs
  rw [sub_eq_add_neg]
  exact actualClockWord_between_steps hP hpP
    (smoothLogCount_mono P (add_le_add_right packet.center_order (reference i)))

include packet in
theorem centerMultiplier (i : I) :
    ((clockWordAtCutoffs P (reference i) (-middle) middle).map Prod.fst).prod =
      ∏ p : P, ((p : ℕ) : ℝ) := by
  rw [packet.centerActual i, List.map_map]
  exact centralClockOffsets_labels_prod (center i) (reference i)

end NoncentralClockPacket

theorem bareClockOffset_logarithmic_gap {P : Finset ℕ} {c κ C Y : ℝ}
    (hsep : PrimeLogSeparation (fun p : P => (p : ℕ)) c κ)
    (hH : 1 ≤ C * Real.log Y)
    {a b : P × ℤ} (ha : |(a.2 : ℝ)| ≤ C * Real.log Y)
    (hb : |(b.2 : ℝ)| ≤ C * Real.log Y) (hne : a ≠ b)
    (hcentral : a.2 ≠ 0 ∨ b.2 ≠ 0) :
    bareClockGap c κ ⌊C * Real.log Y⌋₊ ≤ |bareClockOffset a - bareClockOffset b| := by
  let H := ⌊C * Real.log Y⌋₊
  have hH₀ : 0 < H := by
    exact Nat.le_floor (by simpa only [Nat.cast_one] using hH)
  have hmem (e : P × ℤ) (he : |(e.2 : ℝ)| ≤ C * Real.log Y) : e ∈ clockOffsetRoster P H := by
    rw [mem_clockOffsetRoster, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast (Nat.le_floor (by simpa only [Nat.cast_natAbs, Int.cast_abs] using he) :
      e.2.natAbs ≤ H)
  exact bareClockOffset_abs_sub_ge hsep hH₀ (hmem a ha) (hmem b hb) hne hcentral

end Erdos269Proof

end

/- Inlined local module ForcingSampleDrift. -/
section




/-! Constant terminal drifts cancel in the horizontal packet. -/

namespace Erdos269Proof

def forcingHorizontalWeight {D : Type*} (sign : D → ℤ) (i : Fin 4 × D) : ℤ :=
  forcingCornerSign i.1 * sign i.2

theorem forcingHorizontalWeight_sum {D : Type*} [Fintype D]
    (sign : D → ℤ) (value : Fin 4 × D → ℝ) :
    (∑ i, (forcingHorizontalWeight sign i : ℝ) * value i) =
      forcingCopySum sign (fun d => value (3, d)) - forcingCopySum sign (fun d => value (1, d)) -
      forcingCopySum sign (fun d => value (2, d)) + forcingCopySum sign (fun d => value (0, d)) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_four]
  simp [forcingHorizontalWeight, forcingCornerSign, forcingCopySum, Finset.sum_neg_distrib]
  ring

theorem forcingHorizontalWeight_bound_from_drift {D : Type*} [Fintype D]
    (sign : D → ℤ) (value : Fin 4 × D → ℝ) {drift B : ℝ}
    (h : ∀ i, |forcingCopySum sign (fun d => value (i, d)) - drift| ≤ B) :
    |∑ i, (forcingHorizontalWeight sign i : ℝ) * value i| ≤ 4 * B := by
  rw [forcingHorizontalWeight_sum]
  let err i := forcingCopySum sign (fun d => value (i, d)) - drift
  have he : forcingCopySum sign (fun d => value (3, d)) -
      forcingCopySum sign (fun d => value (1, d)) - forcingCopySum sign (fun d => value (2, d)) +
        forcingCopySum sign (fun d => value (0, d)) = err 3 - err 1 - err 2 + err 0 := by
    dsimp [err]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  have hdiff := (abs_sub (err 3 - err 1) (err 2)).trans
    (add_le_add ((abs_sub (err 3) (err 1)).trans (add_le_add (h 3) (h 1))) (h 2))
  linarith [h 0]

theorem forcing_reference_digit_sum_weighted {J D : Type*} [Fintype D]
    (labels : List J) (prime : J → ℝ) (digit : J → D → ℝ) (sign : D → ℤ) :
    forcingCopySum sign (fun d => clockDigitSum (labels.map (fun j => (prime j, digit j d)))) =
      clockDigitSum (labels.map (fun j => (prime j, forcingCopySum sign (digit j)))) := by
  induction labels with
  | nil => simp [forcingCopySum, clockDigitSum]
  | cons j tail ih =>
    simp only [List.map_cons, clockDigitSum, List.map_map, Function.comp_def]
    rw [← ih]
    unfold forcingCopySum
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    ring

theorem forcing_reference_digit_bound_from_drift {J D : Type*} [Fintype D]
    (labels : List J) (prime : J → ℝ) (digit : J → Fin 4 × D → ℝ)
    (sign : D → ℤ) (drift : J → ℝ) {B : ℝ}
    (hp : ∀ j ∈ labels, 1 ≤ prime j)
    (h : ∀ j ∈ labels, ∀ i, |forcingCopySum sign (fun d => digit j (i, d)) - drift j| ≤ B) :
    |∑ i, (forcingHorizontalWeight sign i : ℝ) *
      clockDigitSum (labels.map (fun j => (prime j, digit j i)))| ≤
        4 * (((labels.map prime).prod - 1) * B) := by
  apply forcingHorizontalWeight_bound_from_drift sign _
    (drift := clockDigitSum (labels.map (fun j => (prime j, drift j))))
  intro i
  rw [forcing_reference_digit_sum_weighted]
  exact clockDigitSum_map_error labels prime (fun j => forcingCopySum sign (fun d => digit j (i, d)))
    drift hp (fun j hj => h j hj i)

noncomputable def forcingActualRightWord {P : Finset ℕ} {I : Type*}
    {reference : I → ℝ} {center : I → P → ℤ} {H : ℕ} {A middle ε : ℝ}
    (packet : NoncentralClockPacket P reference center H A middle ε) :
    List (ℝ × (I → ℝ)) :=
  (bareClockWord P H middle packet.rightCut).map (fun a =>
    ((a.1 : ℕ), fun i => (primeClockDigit P (clockCopyEvent (center i) a)).2))

theorem forcingActualRightWord_steps {P : Finset ℕ} {I : Type*}
    (hP : ∀ p ∈ P, p.Prime) {p : ℕ} (hpP : p ∈ P)
    {reference : I → ℝ} {center : I → P → ℤ} {H : ℕ} {A middle ε : ℝ}
    (packet : NoncentralClockPacket P reference center H A middle ε) (i : I) :
    PrefixClockSteps (P : Set ℕ) (packet.postcentral i)
      ((forcingActualRightWord packet).map fun e => (e.1, e.2 i)) (packet.finish i) := by
  have hcut : packet.postcentral i ≤ packet.finish i :=
    smoothLogCount_mono P (by linarith [packet.center_before_right])
  have hsteps := actualClockWord_between_steps hP hpP hcut
  change PrefixClockSteps (P : Set ℕ) (packet.postcentral i)
    (clockWordAtCutoffs P (reference i) middle packet.rightCut) (packet.finish i) at hsteps
  rw [packet.rightActual i] at hsteps
  simpa only [forcingActualRightWord, List.map_map, Function.comp_def, primeClockDigit, clockCopyEvent]
    using hsteps

theorem forcingActualRightWord_digit_bound {P : Finset ℕ} {D : Type*} [Fintype D]
    {reference : Fin 4 × D → ℝ} {center : Fin 4 × D → P → ℤ} {H : ℕ} {A middle ε : ℝ}
    (packet : NoncentralClockPacket P reference center H A middle ε) (sign : D → ℤ)
    (drift : P × ℤ → ℝ) {B : ℝ}
    (h : ∀ a ∈ bareClockWord P H middle packet.rightCut, ∀ i,
      |forcingCopySum sign (fun d => (primeClockDigit P (clockCopyEvent (center (i, d)) a)).2) -
        drift a| ≤ B) :
    ∀ e ∈ forcingActualRightWord packet,
      |∑ i, (forcingHorizontalWeight sign i : ℝ) * e.2 i| ≤ 4 * B := by
  intro e he
  unfold forcingActualRightWord at he
  obtain ⟨a, ha, rfl⟩ := (List.mem_map (f := fun a : P × ℤ =>
    (((a.1 : ℕ) : ℝ), fun i => (primeClockDigit P (clockCopyEvent (center i) a)).2))).mp he
  exact forcingHorizontalWeight_bound_from_drift sign _ (h a ha)

end Erdos269Proof

end

/- Inlined local module ForcingSampleActualBridge. -/
section


/-! A genuine sampled packet with centered digit estimates gives the rational-state contradiction. -/

namespace Erdos269Proof

noncomputable def forcingActualLeftWord {P : Finset ℕ} {I : Type*}
    {reference : I → ℝ} {center : I → P → ℤ} {H : ℕ} {A middle ε : ℝ}
    (packet : NoncentralClockPacket P reference center H A middle ε) :
    List (ℝ × (I → ℝ)) :=
  (bareClockWord P H packet.leftCut (-middle)).map (fun a =>
    ((a.1 : ℕ), fun i => (primeClockDigit P (clockCopyEvent (center i) a)).2))

theorem forcingActualLeftWord_steps {P : Finset ℕ} {I : Type*}
    (hP : ∀ p ∈ P, p.Prime) {p : ℕ} (hpP : p ∈ P)
    {reference : I → ℝ} {center : I → P → ℤ} {H : ℕ} {A middle ε : ℝ}
    (packet : NoncentralClockPacket P reference center H A middle ε) (i : I) :
    PrefixClockSteps (P : Set ℕ) (packet.start i)
      ((forcingActualLeftWord packet).map fun e => (e.1, e.2 i)) (packet.precentral i) := by
  have hcut : packet.start i ≤ packet.precentral i :=
    smoothLogCount_mono P (by linarith [packet.left_before_center])
  have hsteps := actualClockWord_between_steps hP hpP hcut
  have hclock :
      actualClockWord P (packet.start i) (packet.precentral i - packet.start i) =
        clockWordAtCutoffs P (reference i) packet.leftCut (-middle) := by
    simp [NoncentralClockPacket.start, NoncentralClockPacket.precentral, clockWordAtCutoffs, sub_eq_add_neg]
  rw [hclock, packet.leftActual i] at hsteps
  simpa only [forcingActualLeftWord, List.map_map, Function.comp_def, primeClockDigit, clockCopyEvent]
    using hsteps

noncomputable def forcingActualReferenceDigits {P : Finset ℕ} {I : Type*}
    (center : I → P → ℤ) (order : List P) (i : I) : ℝ :=
  clockDigitSum (order.map fun q => primeClockDigit P (clockCopyEvent (center i) (q, 0)))

theorem forcingActualPrefixSample_with_drift {P : Finset ℕ} {D : Type*} [Fintype D]
    (hP : ∀ p ∈ P, p.Prime) {p : ℕ} (hpP : p ∈ P)
    {time : Fin 4 × D → ℝ} {center : Fin 4 × D → P → ℤ} {H : ℕ} {A middle ε : ℝ}
    (packet : NoncentralClockPacket P time center H A middle ε)
    (sign : D → ℤ) (order : List P) {b : ℤ} {rightBudget centerBudget rightError : ℝ}
    (rightDrift : P × ℤ → ℝ) (centerDrift : P → ℝ)
    (hR : 0 ≤ rightBudget) (hE : 0 ≤ rightError)
    (hLeftZero : ∀ a ∈ bareClockWord P H packet.leftCut (-middle),
      (∑ i, (forcingHorizontalWeight sign i : ℝ) *
        (primeClockDigit P (clockCopyEvent (center i) a)).2) = 0)
    (hLeftContract : |(b : ℝ) * (∑ i, (forcingHorizontalWeight sign i : ℝ) *
        prefixState (P : Set ℕ) (packet.precentral i))| <
      |((forcingActualLeftWord packet).map Prod.fst).prod|)
    (hRight : ∀ a ∈ bareClockWord P H middle packet.rightCut, ∀ i,
      |forcingCopySum sign (fun d => (primeClockDigit P (clockCopyEvent (center (i, d)) a)).2) -
        rightDrift a| ≤ rightBudget)
    (hFinish : |∑ i, (forcingHorizontalWeight sign i : ℝ) * prefixState (P : Set ℕ) (packet.finish i)| ≤
      4 * rightBudget + ((forcingActualRightWord packet).map Prod.fst).prod * rightError)
    (hCenter : ∀ q ∈ order, ∀ i,
      |forcingCopySum sign (fun d => (primeClockDigit P (clockCopyEvent (center (i, d)) (q, 0))).2) -
        centerDrift q| ≤ centerBudget)
    (hLarge : 4 * rightBudget + rightError +
      4 * (((order.map (fun q : P => ((q : ℕ) : ℝ))).prod - 1) * centerBudget) <
      |∑ i, (forcingHorizontalWeight sign i : ℝ) *
        (clockDigitSum (clockWordAtCutoffs P (time i) (-middle) middle) -
          forcingActualReferenceDigits center order i)|) :
    Nonempty (PrefixForcingSample (P : Set ℕ) (Fin 4 × D) b) := by
  refine ⟨{
    weight := forcingHorizontalWeight sign
    start := packet.start
    precentral := packet.precentral
    postcentral := packet.postcentral
    finish := packet.finish
    left := forcingActualLeftWord packet
    center := fun i => clockWordAtCutoffs P (time i) (-middle) middle
    right := forcingActualRightWord packet
    reference := forcingActualReferenceDigits center order
    centralProduct := ∏ p : P, ((p : ℕ) : ℝ)
    rightDigits := 4 * rightBudget
    rightError := rightError
    referenceBound := 4 * (((order.map (fun q : P => ((q : ℕ) : ℝ))).prod - 1) * centerBudget)
    leftSteps := forcingActualLeftWord_steps hP hpP packet
    centerSteps := packet.centerSteps hP hpP
    rightSteps := forcingActualRightWord_steps hP hpP packet
    leftZero := ?_
    leftContraction := hLeftContract
    centerMultiplier := packet.centerMultiplier
    rightMultiplier := ?_
    rightDigitsNonneg := mul_nonneg (by norm_num) hR
    rightErrorNonneg := hE
    rightDigitBound := forcingActualRightWord_digit_bound packet sign rightDrift hRight
    finishBound := hFinish
    referenceSmall := ?_
    orderLarge := hLarge
  }⟩
  · intro e he
    unfold forcingActualLeftWord at he
    obtain ⟨a, ha, rfl⟩ := (List.mem_map (f := fun a : P × ℤ =>
      (((a.1 : ℕ) : ℝ), fun i => (primeClockDigit P (clockCopyEvent (center i) a)).2))).mp he
    exact hLeftZero a ha
  · intro e he
    unfold forcingActualRightWord at he
    obtain ⟨a, ha, rfl⟩ := (List.mem_map (f := fun a : P × ℤ =>
      (((a.1 : ℕ) : ℝ), fun i => (primeClockDigit P (clockCopyEvent (center i) a)).2))).mp he
    change (1 : ℝ) ≤ ((a.1 : ℕ) : ℝ)
    exact_mod_cast (hP a.1 a.1.property).one_lt.le
  · have hprime (q : P) (_ : q ∈ order) : (1 : ℝ) ≤ (q : ℕ) := by
      exact_mod_cast (hP q q.property).one_lt.le
    exact forcing_reference_digit_bound_from_drift order (fun q => ((q : ℕ) : ℝ))
      (fun q i => (primeClockDigit P (clockCopyEvent (center i) (q, 0))).2) sign centerDrift hprime hCenter

end Erdos269Proof

end
