import Mathlib

namespace Conjectures.Erdos.P774

def Dissociated (A : Set ℕ) : Prop :=
  ∀ X Y : Finset ℕ, (X : Set ℕ) ⊆ A → (Y : Set ℕ) ⊆ A → X.sum id = Y.sum id → X = Y

theorem dissociated_mono {A B : Set ℕ} (hAB : A ⊆ B) (hB : Dissociated B) : Dissociated A :=
  fun X Y hX hY => hB X Y (hX.trans hAB) (hY.trans hAB)

private theorem signed_cancel {D : Set ℕ}
    (hD : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ D → ∀ f : ℕ → ℤ,
      (∀ x ∈ S, f x = -1 ∨ f x = 1) → (∑ x ∈ S, f x * (x : ℤ)) = 0 → S = ∅)
    {X Y : Finset ℕ} (hX : (X : Set ℕ) ⊆ D) (hY : (Y : Set ℕ) ⊆ D)
    (f : ℕ → ℤ) (hf : ∀ x ∈ D, f x = -1 ∨ f x = 1)
    (he : (∑ x ∈ X, f x * (x : ℤ)) = ∑ x ∈ Y, f x * (x : ℤ)) : X = Y := by
  let g : ℕ → ℤ := fun x => if x ∈ X then f x else -f x
  have hsub : (↑((X \ Y) ∪ (Y \ X)) : Set ℕ) ⊆ D := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hX (Finset.mem_sdiff.mp hx).1
    · exact hY (Finset.mem_sdiff.mp hx).1
  have hempty : (X \ Y) ∪ (Y \ X) = ∅ := by
    apply hD _ hsub g
    · intro x hx
      rcases hf x (hsub hx) with hxv | hxv <;> by_cases hh : x ∈ X <;> simp [g, hxv, hh]

    · have hleft := Finset.sum_sdiff (s₁ := X ∩ Y) (s₂ := X) (f := fun x => f x * (x : ℤ))
        Finset.inter_subset_left
      have hright := Finset.sum_sdiff (s₁ := X ∩ Y) (s₂ := Y) (f := fun x => f x * (x : ℤ))
        Finset.inter_subset_right
      have hdiff : X \ (X ∩ Y) = X \ Y := by ext; simp
      have hdiff₂ : Y \ (X ∩ Y) = Y \ X := by ext; simp
      rw [hdiff] at hleft
      rw [hdiff₂] at hright
      have hd : Disjoint (X \ Y) (Y \ X) := by
        exact Finset.disjoint_left.mpr fun _ hx hy =>
          (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
      rw [Finset.sum_union hd]
      have hp : (∑ x ∈ X \ Y, g x * (x : ℤ)) = ∑ x ∈ X \ Y, f x * (x : ℤ) := by
        exact Finset.sum_congr rfl fun x hx => by simp [g, (Finset.mem_sdiff.mp hx).1]
      have hn : (∑ x ∈ Y \ X, g x * (x : ℤ)) = -(∑ x ∈ Y \ X, f x * (x : ℤ)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun x hx => by simp [g, (Finset.mem_sdiff.mp hx).2]
      rw [hp, hn]
      rw [← sub_eq_add_neg]
      exact sub_eq_zero.mpr (add_right_cancel (hleft.trans (he.trans hright.symm)))
  ext x
  have hn : x ∉ (X \ Y) ∪ (Y \ X) := by simp [hempty]
  simp only [Finset.mem_union, Finset.mem_sdiff] at hn
  tauto

theorem dissociated_iff_no_ternary (D : Set ℕ) : Dissociated D ↔
    ∀ S : Finset ℕ, (S : Set ℕ) ⊆ D → ∀ f : ℕ → ℤ,
      (∀ x ∈ S, f x = -1 ∨ f x = 1) → (∑ x ∈ S, f x * (x : ℤ)) = 0 → S = ∅ := by
  constructor
  · intro hD S hS f hf hzero
    let P := S.filter fun x => f x = 1
    let N := S.filter fun x => f x ≠ 1
    have hsplit : (∑ x ∈ P, (x : ℤ)) - (∑ x ∈ N, (x : ℤ)) = 0 := by
      unfold P N
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Eq.trans ?_ hzero
      apply Finset.sum_congr rfl
      intro x hx
      rcases hf x hx with he | he <;> simp [he]
    have he : P.sum id = N.sum id := by
      have hz := sub_eq_zero.mp hsplit
      apply Nat.cast_injective (R := ℤ)
      simpa only [Nat.cast_sum, id_eq] using hz
    have hpn := hD P N (fun _ hx => hS (Finset.mem_filter.mp hx).1)
      (fun _ hx => hS (Finset.mem_filter.mp hx).1) he
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hm : x ∈ P ↔ x ∈ N := by rw [hpn]
    simp [P, N, hx] at hm
  · intro hD X Y hX hY he
    apply signed_cancel hD hX hY (fun _ => 1) (by simp)
    simp only [one_mul]
    simp only [id_eq] at he
    simpa only [Nat.cast_sum] using congrArg (fun z : ℕ => (z : ℤ)) he

theorem dissociated_finset_subset_sum_inj {D : Finset ℕ} (hD : Dissociated (D : Set ℕ))
    (f : ℕ → ℤ) (hf : ∀ x ∈ D, f x = -1 ∨ f x = 1) {S₁ S₂ : Finset ℕ}
    (h1 : S₁ ⊆ D) (h2 : S₂ ⊆ D)
    (hsum : (∑ x ∈ S₁, f x * (x : ℤ)) = ∑ x ∈ S₂, f x * (x : ℤ)) : S₁ = S₂ :=
  signed_cancel ((dissociated_iff_no_ternary _).mp hD) (fun _ hx => h1 hx)
    (fun _ hx => h2 hx) f hf hsum

theorem compactness_dissociated_cover
    (A : Set ℕ) (Q : ℕ) (hQ : 0 < Q)
    (hfin : ∀ B : Finset ℕ, (B : Set ℕ) ⊆ A →
      ∃ χ : { x : ℕ // x ∈ B } → Fin Q,
        ∀ c : Fin Q, Dissociated { x : ℕ | ∃ hx : x ∈ B, χ ⟨x, hx⟩ = c }) :
    ∃ T : Finset (Set ℕ), (∀ B ∈ T, Dissociated B) ∧ A = ⋃₀ (T : Set (Set ℕ)) := by
  classical
  let I := {B : Finset ℕ // (B : Set ℕ) ⊆ A}
  have : Nonempty I := ⟨⟨∅, by simp⟩⟩
  let K : I → Set (ℕ → Fin Q) := fun B =>
    {χ | ∀ c, Dissociated {x | x ∈ B.val ∧ χ x = c}}
  have hclosed (B : I) : IsClosed (K B) := by
    let good : Set (↥B.val → Fin Q) :=
      {χ | ∀ c, Dissociated {x | ∃ hx : x ∈ B.val, χ ⟨x, hx⟩ = c}}
    have hc : Continuous (fun χ : ℕ → Fin Q => fun x : ↥B.val => χ x.val) :=
      continuous_pi fun x => continuous_apply x.val
    have he : K B = (fun χ : ℕ → Fin Q => fun x : ↥B.val => χ x.val) ⁻¹' good := by
      ext χ
      simp [K, good]
    rw [he]
    exact (isClosed_discrete good).preimage hc
  have hne (B : I) : (K B).Nonempty := by
    obtain ⟨χ, hχ⟩ := hfin B.val B.property
    refine ⟨fun x => if hx : x ∈ B.val then χ ⟨x, hx⟩ else ⟨0, hQ⟩, fun c => ?_⟩
    apply dissociated_mono _ (hχ c)
    rintro x ⟨hx, he⟩
    exact ⟨hx, by simpa [hx] using he⟩

  have hd : Directed (· ⊇ ·) K := by
    intro B C
    let E : I := ⟨B.val ∪ C.val, by
      intro x hx
      exact (Finset.mem_union.mp hx).elim (fun h => B.property h) (fun h => C.property h)⟩
    refine ⟨E, ?_, ?_⟩
    · intro χ hχ c
      apply dissociated_mono _ (hχ c)
      exact fun _ hx => ⟨Finset.mem_union_left _ hx.1, hx.2⟩
    · intro χ hχ c
      apply dissociated_mono _ (hχ c)
      exact fun _ hx => ⟨Finset.mem_union_right _ hx.1, hx.2⟩
  obtain ⟨χ, hχ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hd hne (fun B => (hclosed B).isCompact) hclosed
  let color := fun c : Fin Q => {x | x ∈ A ∧ χ x = c}
  refine ⟨Finset.univ.image color, ?_, ?_⟩
  · intro B hB
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hB
    intro X Y hX hY he
    let E : I := ⟨X ∪ Y, by
      intro x hx
      exact (Finset.mem_union.mp hx).elim (fun h => (hX h).1) (fun h => (hY h).1)⟩
    exact Set.mem_iInter.mp hχ E c X Y
      (fun _ hx => ⟨Finset.mem_union_left _ hx, (hX hx).2⟩)
      (fun _ hx => ⟨Finset.mem_union_right _ hx, (hY hx).2⟩) he
  · ext x
    simp [color]

def HasHiddenWitness (A : Finset ℕ) (r b v : ℕ) (U : Finset { x : ℕ // x ∈ A }) (Y : Finset ℤ)
    (Ltab : Fin (2 * r) → { x : ℕ // x ∈ A } → Fin b) : Prop :=
  ∃ F : Fin (2 * r) → Fin b → { x : ℕ // x ∈ A } → ℤ,
    (∀ t c x, F t c x = -1 ∨ F t c x = 0 ∨ F t c x = 1) ∧
    (∀ t c x, F t c x ≠ 0 → x ∈ U ∧ Ltab t x = c) ∧
    ((r * v : ℝ) / 2 ≤ ∑ t : Fin (2 * r), ∑ c : Fin b,
        ((Finset.univ.filter (fun x => F t c x ≠ 0)).card : ℝ)) ∧
    (∀ t c, (∑ x ∈ U, F t c x * (x.val : ℤ)) ∈ Y)

private theorem signed_on_points {A : Finset ℕ} {P X Y : Finset ↥A}
    (hd : Dissociated (↑(P.image Subtype.val) : Set ℕ))
    (f : ↥A → ℤ) (hf : ∀ x ∈ P, f x = -1 ∨ f x = 1)
    (hX : X ⊆ P) (hY : Y ⊆ P)
    (he : (∑ x ∈ X, f x * (x.val : ℤ)) = ∑ x ∈ Y, f x * (x.val : ℤ)) : X = Y := by
  let g : ℕ → ℤ := fun x => if h : x ∈ A then f ⟨x, h⟩ else 0
  have hg (x : ↥A) : g x.val = f x := by simp [g, x.property]
  have hs (S : Finset ↥A) :
      (∑ x ∈ S.image Subtype.val, g x * (x : ℤ)) = ∑ x ∈ S, f x * (x.val : ℤ) := by
    rw [Finset.sum_image Subtype.val_injective.injOn]
    exact Finset.sum_congr rfl fun x _ => by rw [hg]
  have hsign : ∀ x ∈ P.image Subtype.val, g x = -1 ∨ g x = 1 := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    rw [hg]
    exact hf z hz
  have him := dissociated_finset_subset_sum_inj hd g hsign
    (Finset.image_mono Subtype.val hX) (Finset.image_mono Subtype.val hY) ((hs X).trans (he.trans (hs Y).symm))
  exact Finset.image_injective Subtype.val_injective him

private def fixedRows {A : Finset ℕ} {b : ℕ} (W : Finset ↥A) (f : ↥A → ℤ)
    (y : Fin b → ℤ) : Finset (↥A → Fin b) :=
  Finset.univ.filter fun g => ∀ c,
    (∑ x ∈ W.filter (fun x => g x = c), f x * (x.val : ℤ)) = y c

private theorem fixed_rows_card {A : Finset ℕ} {b : ℕ} {W P : Finset ↥A}
    (f : ↥A → ℤ) (y : Fin b → ℤ) (hPW : P ⊆ W)
    (hd : Dissociated (↑(P.image Subtype.val) : Set ℕ))
    (hf : ∀ x ∈ P, f x = -1 ∨ f x = 1) :
    (fixedRows W f y).card ≤ b ^ (Fintype.card ↥A - P.card) := by
  let outside := (Finset.univ : Finset ↥A) \ P
  have hc : Fintype.card (↥outside → Fin b) = b ^ (Fintype.card ↥A - P.card) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    unfold outside
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  rw [← hc, ← Finset.card_univ]
  apply Finset.card_le_card_of_injOn (fun g (x : ↥outside) => g x.val)
    (fun _ _ => Finset.mem_univ _)
  intro g hg k hk he
  have hout (x : ↥A) (hx : x ∉ P) : g x = k x :=
    congrFun he ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩

  have same (c : Fin b) : P.filter (fun x => g x = c) = P.filter (fun x => k x = c) := by
    apply signed_on_points hd f hf (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hw := ((Finset.mem_filter.mp hg).2 c).trans ((Finset.mem_filter.mp hk).2 c).symm
    rw [Finset.sum_filter, Finset.sum_filter] at hw ⊢
    let weight := fun (j : ↥A → Fin b) (x : ↥A) =>
      if j x = c then f x * (x.val : ℤ) else 0
    have hoff : (∑ x ∈ W \ P, weight g x) = ∑ x ∈ W \ P, weight k x := by
      apply Finset.sum_congr rfl
      intro x hx
      unfold weight
      rw [hout x (Finset.mem_sdiff.mp hx).2]
    have hsum := (Finset.sum_sdiff (f := weight g) hPW).trans
      (hw.trans (Finset.sum_sdiff (f := weight k) hPW).symm)
    rw [hoff] at hsum
    exact add_left_cancel hsum
  funext x
  by_cases hx : x ∈ P
  · have hxg : x ∈ P.filter (fun z => g z = g x) := Finset.mem_filter.mpr ⟨hx, rfl⟩
    rw [same] at hxg
    exact (Finset.mem_filter.mp hxg).2.symm
  · exact hout x hx

private theorem fixed_row_estimate {A : Finset ℕ} {δ : ℝ} {b : ℕ} (hb : 1 ≤ b)
    (hprop : ∀ B ⊆ A, ∃ S ⊆ B, δ * (B.card : ℝ) ≤ (S.card : ℝ) ∧ Dissociated (S : Set ℕ))
    (W : Finset ↥A) (f : ↥A → ℤ) (y : Fin b → ℤ) (hf : ∀ x ∈ W, f x = -1 ∨ f x = 1) :
    ((fixedRows W f y).card : ℝ) ≤
      (b : ℝ) ^ (-(δ * (W.card : ℝ))) * (Fintype.card (↥A → Fin b) : ℝ) := by
  have hw : W.image Subtype.val ⊆ A := by
    intro x hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
    exact z.property
  obtain ⟨D, hD, hsize, hd⟩ := hprop _ hw
  let P := W.filter fun x => x.val ∈ D
  have hp : P ⊆ W := Finset.filter_subset _ _
  have him : P.image Subtype.val = D := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hz).2
    · intro hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hD hx)
      exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hx⟩, rfl⟩
  rw [← him] at hd hsize
  rw [Finset.card_image_of_injective _ Subtype.val_injective,
    Finset.card_image_of_injective _ Subtype.val_injective] at hsize

  have hc := fixed_rows_card f y hp hd (fun x hx => hf x (hp hx))
  have hle : P.card ≤ Fintype.card ↥A := Finset.card_le_univ _
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb₀ : (0 : ℝ) < b := lt_of_lt_of_le zero_lt_one hb₁
  calc
    _ ≤ (b : ℝ) ^ (Fintype.card ↥A - P.card) := by exact_mod_cast hc
    _ = (b : ℝ) ^ (-(P.card : ℝ)) * (Fintype.card (↥A → Fin b) : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← Real.rpow_natCast,
        Nat.cast_sub hle, sub_eq_neg_add, Real.rpow_add hb₀, Real.rpow_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hb₁ (neg_le_neg hsize)) (Nat.cast_nonneg _)

private def readSign {A : Finset ℕ} (U : Finset ↥A) (z : ↥U → Fin 3) (x : ↥A) : ℤ :=
  if hx : x ∈ U then
    if z ⟨x, hx⟩ = 0 then 0 else if z ⟨x, hx⟩ = 1 then 1 else -1
  else 0

private def markedSet {A : Finset ℕ} (U : Finset ↥A) (z : ↥U → Fin 3) : Finset ↥A :=
  Finset.univ.filter fun x => readSign U z x ≠ 0

private theorem marked_sign {A : Finset ℕ} (U : Finset ↥A) (z : ↥U → Fin 3) :
    ∀ x ∈ markedSet U z, readSign U z x = -1 ∨ readSign U z x = 1 := by
  intro x hx
  have hn := (Finset.mem_filter.mp hx).2
  unfold readSign at hn ⊢
  split_ifs at hn ⊢ <;> simp_all

private theorem record_row {A : Finset ℕ} {b : ℕ} (U : Finset ↥A) (Y : Finset ℤ)
    (g : ↥A → Fin b) (F : Fin b → ↥A → ℤ)
    (hf : ∀ c x, F c x = -1 ∨ F c x = 0 ∨ F c x = 1)
    (hs : ∀ c x, F c x ≠ 0 → x ∈ U ∧ g x = c)
    (hy : ∀ c, (∑ x ∈ U, F c x * (x.val : ℤ)) ∈ Y) :
    ∃ z : ↥U → Fin 3, ∃ y : Fin b → ↥Y,
      (∑ c : Fin b, ((Finset.univ.filter (fun x => F c x ≠ 0)).card : ℝ)) =
        ((markedSet U z).card : ℝ) ∧
      g ∈ fixedRows (markedSet U z) (readSign U z) (fun c => (y c).val) := by
  let z : ↥U → Fin 3 := fun x =>
    if F (g x.val) x.val = 0 then 0 else if F (g x.val) x.val = 1 then 1 else 2
  have hz (x : ↥A) : readSign U z x = F (g x) x := by
    by_cases hx : x ∈ U
    · rcases hf (g x) x with he | he | he <;> simp [readSign, z, hx, he]
    · have he : F (g x) x = 0 := by
        by_contra hn
        exact hx (hs _ _ hn).1
      simp [readSign, hx, he]
  have heq (c : Fin b) : (markedSet U z).filter (fun x => g x = c) =
      Finset.univ.filter (fun x => F c x ≠ 0) := by
    ext x
    simp only [markedSet, Finset.mem_filter, Finset.mem_univ, true_and, hz]
    constructor
    · rintro ⟨hn, rfl⟩
      exact hn
    · intro hn
      have hgc := (hs c x hn).2
      exact ⟨by rw [hgc]; exact hn, hgc⟩
  refine ⟨z, fun c => ⟨_, hy c⟩, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  · have hcount := Finset.sum_fiberwise (markedSet U z) g (fun _ => (1 : ℝ))
    simpa only [heq, Finset.sum_const, nsmul_eq_mul, mul_one] using hcount
  · intro c
    rw [heq]
    let V := Finset.univ.filter fun x => F c x ≠ 0
    have hv : V ⊆ U := fun x hx => (hs c x (Finset.mem_filter.mp hx).2).1
    calc
      _ = ∑ x ∈ V, F c x * (x.val : ℤ) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hz, (hs c x (Finset.mem_filter.mp hx).2).2]
      _ = ∑ x ∈ U, F c x * (x.val : ℤ) := by
        apply Finset.sum_subset hv
        intro x _ hx
        have hzero : F c x = 0 := by simpa [V] using hx
        rw [hzero, zero_mul]

private def recordTables {A : Finset ℕ} {r b : ℕ} (U : Finset ↥A) (Y : Finset ℤ)
    (z : Fin (2 * r) → ↥U → Fin 3) (y : Fin (2 * r) → Fin b → ↥Y) :
    Finset (Fin (2 * r) → ↥A → Fin b) :=
  Fintype.piFinset fun t =>
    fixedRows (markedSet U (z t)) (readSign U (z t)) (fun c => (y t c).val)

private theorem record_card {A : Finset ℕ} {δ : ℝ} {r b v : ℕ} (hb : 1 ≤ b) (hδ : 0 < δ)
    (hprop : ∀ B ⊆ A, ∃ S ⊆ B, δ * (B.card : ℝ) ≤ (S.card : ℝ) ∧ Dissociated (S : Set ℕ))
    (U : Finset ↥A) (Y : Finset ℤ) (z : Fin (2 * r) → ↥U → Fin 3)
    (y : Fin (2 * r) → Fin b → ↥Y)
    (hsize : (r * v : ℝ) / 2 ≤ ∑ t, ((markedSet U (z t)).card : ℝ)) :
    ((recordTables U Y z y).card : ℝ) ≤
      (b : ℝ) ^ (-(δ * r * v / 2)) * (Fintype.card (Fin (2 * r) → ↥A → Fin b) : ℝ) := by
  let w := fun t => ((markedSet U (z t)).card : ℝ)
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb₀ : (0 : ℝ) < b := lt_of_lt_of_le zero_lt_one hb₁
  have htotal : (∑ t, -(δ * w t)) ≤ -(δ * r * v / 2) := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    apply neg_le_neg
    calc
      _ = δ * ((r * v : ℝ) / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsize hδ.le
  unfold recordTables
  rw [Fintype.card_piFinset, Nat.cast_prod]
  calc
    _ ≤ ∏ t, ((b : ℝ) ^ (-(δ * w t)) * (Fintype.card (↥A → Fin b) : ℝ)) := by
      gcongr with t
      exact fixed_row_estimate hb hprop _ _ _ (marked_sign U (z t))
    _ = (b : ℝ) ^ (∑ t, -(δ * w t)) * (Fintype.card (Fin (2 * r) → ↥A → Fin b) : ℝ) := by
      rw [Finset.prod_mul_distrib, Real.rpow_sum_of_pos hb₀, Finset.prod_const,
        Finset.card_univ, Fintype.card_fun (α := Fin (2 * r)), Nat.cast_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hb₁ htotal) (Nat.cast_nonneg _)

set_option maxHeartbeats 800000 in
theorem fixed_set_card_bound
    (A : Finset ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hprop : ∀ B ⊆ A, ∃ S ⊆ B, δ * (B.card : ℝ) ≤ (S.card : ℝ) ∧ Dissociated (S : Set ℕ))
    (r b v : ℕ) (hb : 1 ≤ b)
    (U : Finset { x : ℕ // x ∈ A }) (Y : Finset ℤ) :
    letI := Classical.decPred (HasHiddenWitness A r b v U Y)
    ((Finset.univ.filter (HasHiddenWitness A r b v U Y)).card : ℝ) ≤
      ((3 : ℝ) ^ (2 * r * U.card) * (Y.card : ℝ) ^ (2 * r * b) * (b : ℝ) ^ (-(δ * (r : ℝ) * (v : ℝ) / 2))) *
      (Fintype.card (Fin (2 * r) → { x : ℕ // x ∈ A } → Fin b) : ℝ) := by
  classical
  let Records := (Fin (2 * r) → ↥U → Fin 3) × (Fin (2 * r) → Fin b → ↥Y)
  let valid := (Finset.univ : Finset Records).filter fun p =>
    (r * v : ℝ) / 2 ≤ ∑ t, ((markedSet U (p.1 t)).card : ℝ)
  let tables := fun p : Records => recordTables U Y p.1 p.2
  have hcover : (Finset.univ.filter (HasHiddenWitness A r b v U Y)) ⊆
      valid.biUnion tables := by
    intro L hL
    obtain ⟨F, hf, hs, hsize, hy⟩ := (Finset.mem_filter.mp hL).2
    choose z y hrow using fun t => record_row U Y (L t) (F t) (hf t) (hs t) (hy t)
    refine Finset.mem_biUnion.mpr ⟨(z, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact hsize.trans_eq (Finset.sum_congr rfl fun t _ => (hrow t).1)
    · exact Fintype.mem_piFinset.mpr fun t => (hrow t).2
  have hrecords : (valid.card : ℝ) ≤
      (3 : ℝ) ^ (2 * r * U.card) * (Y.card : ℝ) ^ (2 * r * b) := by
    have hc : Fintype.card Records = 3 ^ (2 * r * U.card) * Y.card ^ (2 * r * b) := by
      unfold Records
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      rw [← pow_mul, ← pow_mul, Nat.mul_comm U.card, Nat.mul_comm b]
    have hle := (Finset.card_le_univ valid).trans_eq hc
    exact_mod_cast hle
  let loss := (b : ℝ) ^ (-(δ * (r : ℝ) * (v : ℝ) / 2))
  let total := (Fintype.card (Fin (2 * r) → ↥A → Fin b) : ℝ)
  calc
    _ ≤ ((∑ p ∈ valid, (tables p).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((Finset.card_le_card hcover).trans Finset.card_biUnion_le)
    _ ≤ ∑ _p ∈ valid, loss * total := by
      rw [Nat.cast_sum]
      apply Finset.sum_le_sum
      intro p hp
      exact record_card hb hδ hprop U Y p.1 p.2 (Finset.mem_filter.mp hp).2
    _ = (valid.card : ℝ) * (loss * total) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hrecords (by unfold loss total; positivity)

end Conjectures.Erdos.P774
