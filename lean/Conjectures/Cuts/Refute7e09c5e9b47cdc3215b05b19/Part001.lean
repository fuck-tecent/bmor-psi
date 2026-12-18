import Conjectures.Cuts.Refute7e09c5e9b47cdc3215b05b19.Part000

section PrivateIncidence








open scoped BigOperators Pointwise

namespace Green39

variable {p : ℕ}


def NonprivateAt (A T : Finset (ZMod p)) (a t : ZMod p) : Prop :=
  ∃ b ∈ A, ∃ u ∈ T, u ≠ t ∧ b + u = a + t


noncomputable def nonprivateLabels (A T L : Finset (ZMod p)) (t : ZMod p) :
    Finset (ZMod p) := by
  classical
  exact L.filter (fun a => NonprivateAt A T a t)

@[simp] theorem mem_nonprivateLabels {A T L : Finset (ZMod p)} {a t : ZMod p} :
    a ∈ nonprivateLabels A T L t ↔ a ∈ L ∧ NonprivateAt A T a t := by
  classical
  simp [nonprivateLabels]

theorem zz2h {α β : Type*} (L : Finset α) (C : Finset β)
    (P : α → β → Prop) [DecidableRel P] :
    ((L ×ˢ C).filter fun i => P i.1 i.2).card =
      ∑ a ∈ L, (C.filter fun t => P a t).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]

theorem zz0i [NeZero p] {A T : Finset (ZMod p)}
    (hcover : A + T = Finset.univ) : p ≤ A.card * T.card := by
  calc
    p = (A + T).card := by simp [hcover, ZMod.card]
    _ ≤ A.card * T.card := Finset.card_add_le



theorem zz20 [NeZero p] {A T : Finset (ZMod p)}
    (hcover : A + T = Finset.univ) :
    (∑ t ∈ T, (nonprivateLabels A T A t).card) ≤ 2 * (A.card * T.card - p) := by
  classical
  let point : ZMod p × ZMod p → ZMod p := fun i => i.2 + i.1
  let I := T ×ˢ A
  let J := I.filter (fun i => NonprivateAt A T i.2 i.1)
  let m := fun x => (I.filter (fun i => point i = x)).card
  let n := fun x => (J.filter (fun i => point i = x)).card
  have hJ : J.card = ∑ t ∈ T, (nonprivateLabels A T A t).card :=
    zz2h T A (fun t a => NonprivateAt A T a t)
  have hm : I.card = ∑ x, m x :=
    Finset.card_eq_sum_card_fiberwise (f := point) (fun _ _ => Finset.mem_univ _)
  have hn : J.card = ∑ x, n x :=
    Finset.card_eq_sum_card_fiberwise (f := point) (fun _ _ => Finset.mem_univ _)
  have hpoint : ∀ x, n x + 2 ≤ 2 * m x := by
    intro x
    have hpos : 0 < m x := by
      have hx : x ∈ A + T := by
        rw [hcover]
        exact Finset.mem_univ x
      obtain ⟨a, ha, t, ht, hat⟩ := Finset.mem_add.mp hx
      exact Finset.card_pos.mpr
        ⟨(t, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht, ha⟩, hat⟩⟩
    have hle : n x ≤ m x := by
      apply Finset.card_le_card
      intro i hi
      obtain ⟨hj, hix⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, hix⟩
    by_cases hmultiple : 1 < m x
    · omega
    · have hzero : n x = 0 := by
        by_contra hne
        obtain ⟨⟨t, a⟩, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
        obtain ⟨hj, hax⟩ := Finset.mem_filter.mp hi
        obtain ⟨hat, hb⟩ := Finset.mem_filter.mp hj
        obtain ⟨b, hbA, u, huT, hut, hbu⟩ := hb
        have htwo : 1 < m x :=
          Finset.one_lt_card.mpr ⟨(u, b),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huT, hbA⟩, hbu.trans hax⟩,
            (t, a), Finset.mem_filter.mpr ⟨hat, hax⟩,
            fun h => hut (congrArg Prod.fst h)⟩
        exact hmultiple htwo
      omega
  have hsum : (∑ x, (n x + 2)) ≤ ∑ x, 2 * m x :=
    Finset.sum_le_sum (fun x _ => hpoint x)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hn, ← hm] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ZMod.card,
    I, Finset.card_product] at hsum
  change J.card + p * 2 ≤ 2 * (T.card * A.card) at hsum
  rw [← hJ]
  rw [Nat.mul_comm T.card A.card] at hsum
  have hcovered := zz0i hcover
  omega

theorem zz17 [NeZero p] {A T : Finset (ZMod p)}
    (hcover : A + T = Finset.univ) :
    ((∑ t ∈ T, (nonprivateLabels A T A t).card : ℕ) : ℝ) ≤
      2 * ((A.card : ℝ) * T.card - p) := by
  have htotal : ((∑ t ∈ T, (nonprivateLabels A T A t).card : ℕ) : ℝ) ≤
      ((2 * (A.card * T.card - p) : ℕ) : ℝ) := by
    exact_mod_cast zz20 hcover
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (zz0i hcover)]
    using htotal


noncomputable def nearPrivateCenters (A T : Finset (ZMod p)) (threshold : ℝ) :
    Finset (ZMod p) := by
  classical
  exact T.filter (fun t => ((nonprivateLabels A T A t).card : ℝ) ≤ threshold)

@[simp] theorem mem_nearPrivateCenters {A T : Finset (ZMod p)} {t : ZMod p} {threshold : ℝ} :
    t ∈ nearPrivateCenters A T threshold ↔
      t ∈ T ∧ ((nonprivateLabels A T A t).card : ℝ) ≤ threshold := by
  classical
  simp [nearPrivateCenters]


theorem zz2t [NeZero p] {A T : Finset (ZMod p)}
    (hcover : A + T = Finset.univ) {threshold : ℝ} (hthreshold : 0 < threshold) :
    (T.card : ℝ) - 2 * ((A.card : ℝ) * T.card - p) / threshold ≤
      (nearPrivateCenters A T threshold).card := by
  classical
  let good := nearPrivateCenters A T threshold
  let bad := T \ good
  have hgood : good ⊆ T := Finset.filter_subset _ _
  have hcount : (bad.card : ℝ) + good.card = T.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hgood
  have hsum : (bad.card : ℝ) * threshold ≤
      ((∑ t ∈ T, (nonprivateLabels A T A t).card : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    calc
      (bad.card : ℝ) * threshold = ∑ _t ∈ bad, threshold := by simp
      _ ≤ ∑ t ∈ bad, ((nonprivateLabels A T A t).card : ℝ) := by
        apply Finset.sum_le_sum
        intro t ht
        obtain ⟨htT, hn⟩ := Finset.mem_sdiff.mp ht
        apply le_of_lt
        apply lt_of_not_ge
        intro h
        exact hn (mem_nearPrivateCenters.mpr ⟨htT, h⟩)
      _ ≤ ∑ t ∈ T, ((nonprivateLabels A T A t).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
  have hbad := (le_div_iff₀ hthreshold).mpr (hsum.trans (zz17 hcover))
  linarith

theorem zz19 [NeZero p] {A T : Finset (ZMod p)}
    (hcover : A + T = Finset.univ) (hk : 0 < A.card) (hsquare : A.card ^ 2 ≤ p)
    (hsmall : (T.card : ℝ) ≤ 1.01 * p / A.card) :
    let good := nearPrivateCenters A T (0.0225 * A.card)
    (T.card : ℝ) - 0.02 * p / (0.0225 * A.card) ≤ good.card ∧
      (p : ℝ) / (9 * A.card) ≤ (T.card : ℝ) - 0.02 * p / (0.0225 * A.card) ∧
      (A.card : ℝ) / 9 ≤ (p : ℝ) / (9 * A.card) := by
  have hk' : (0 : ℝ) < A.card := by exact_mod_cast hk
  have hthreshold : (0 : ℝ) < 0.0225 * A.card := by positivity
  have hsmall' := (le_div_iff₀ hk').mp hsmall
  have hcover' : (p : ℝ) ≤ (T.card : ℝ) * A.card := by
    rw [mul_comm]
    exact_mod_cast zz0i hcover
  have hsquare' : (A.card : ℝ) ^ 2 ≤ p := by exact_mod_cast hsquare
  refine ⟨?_, ?_, ?_⟩
  · calc
      (T.card : ℝ) - 0.02 * p / (0.0225 * A.card) ≤
          (T.card : ℝ) - 2 * ((A.card : ℝ) * T.card - p) / (0.0225 * A.card) := by
        apply sub_le_sub_left
        apply (div_le_div_iff_of_pos_right hthreshold).mpr
        nlinarith only [hsmall']
      _ ≤ _ := zz2t hcover hthreshold
  · have hlow : (p : ℝ) / A.card ≤ T.card := (div_le_iff₀ hk').mpr hcover'
    have heq : (p : ℝ) / (9 * A.card) + 0.02 * p / (0.0225 * A.card) = p / A.card := by
      field_simp
      ring
    linarith only [hlow, heq]
  · rw [le_div_iff₀ (by positivity : (0 : ℝ) < 9 * A.card)]
    nlinarith only [hsquare']


theorem zz1o {A T A₁ R : Finset (ZMod p)}
    (hA₁ : A₁ ⊆ A) (hR : R ⊆ T) {bound : ℝ}
    (hbound : ∀ t ∈ R, ((nonprivateLabels A T A₁ t).card : ℝ) ≤ bound) :
    ((A₁.card : ℝ) - bound) * R.card ≤ (A₁ + R).card := by
  classical
  let I := (R ×ˢ A₁).filter (fun i => i.2 ∉ nonprivateLabels A T A₁ i.1)
  have hinj : I.card ≤ (A₁ + R).card := by
    apply Finset.card_le_card_of_injOn (fun i => i.2 + i.1)
    · intro i hi
      obtain ⟨hr, ha⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hi).1
      exact Finset.add_mem_add ha hr
    · rintro ⟨t, a⟩ ht ⟨u, b⟩ hu heq
      obtain ⟨ht', hpriv⟩ := Finset.mem_filter.mp ht
      obtain ⟨_, ha⟩ := Finset.mem_product.mp ht'
      obtain ⟨hu', hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hu).1
      have hut : u = t := by
        by_contra hne
        exact hpriv (mem_nonprivateLabels.mpr ⟨ha, b, hA₁ hb, u, hR hu', hne, heq.symm⟩)
      subst u
      have hab : a = b := add_right_cancel heq
      subst b
      rfl
  have hcard : I.card = ∑ t ∈ R, (A₁ \ nonprivateLabels A T A₁ t).card := by
    calc
      I.card = ∑ t ∈ R, (A₁.filter (fun a => a ∉ nonprivateLabels A T A₁ t)).card :=
        zz2h R A₁ (fun t a => a ∉ nonprivateLabels A T A₁ t)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro t _
        congr 1
        ext a
        simp only [Finset.mem_filter, Finset.mem_sdiff]
  have hinj' : (I.card : ℝ) ≤ (A₁ + R).card := by exact_mod_cast hinj
  rw [hcard, Nat.cast_sum] at hinj'
  refine le_trans ?_ hinj'
  rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro t ht
  rw [Finset.cast_card_sdiff (s := nonprivateLabels A T A₁ t) (t := A₁)
    (fun _ ha => (mem_nonprivateLabels.mp ha).1)]
  exact sub_le_sub_left (hbound t ht) _



theorem zz0a {A T A₁ A₂ R S : Finset (ZMod p)}
    (hA₁ : A₁ ⊆ A) (hdisjoint : Disjoint A₁ A₂) (hR : R ⊆ T) {bound : ℝ}
    (hbound : ∀ t ∈ S, ((nonprivateLabels A T A₂ t).card : ℝ) ≤ bound) :
    ((∑ z ∈ A₂, ((({z} : Finset (ZMod p)) + S) ∩ (A₁ + R)).card : ℕ) : ℝ) ≤
      bound * S.card := by
  classical
  let U := A₁ + R
  have hslice (z : ZMod p) : ((({z} : Finset (ZMod p)) + S) ∩ U).card =
      (S.filter (fun t => z + t ∈ U)).card := by
    have himage : (S.filter (fun t => z + t ∈ U)).image (fun t => z + t) =
        (({z} : Finset (ZMod p)) + S) ∩ U := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter, Finset.mem_add,
        Finset.mem_singleton]
      constructor
      · rintro ⟨t, ⟨ht, hU⟩, rfl⟩
        exact ⟨⟨z, rfl, t, ht, rfl⟩, hU⟩
      · rintro ⟨⟨a, rfl, t, ht, rfl⟩, hU⟩
        exact ⟨t, ⟨ht, hU⟩, rfl⟩
    rw [← himage, Finset.card_image_of_injective _ (add_right_injective z)]
  have hswap : (∑ z ∈ A₂, (S.filter (fun t => z + t ∈ U)).card) =
      ∑ t ∈ S, (A₂.filter (fun z => z + t ∈ U)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  change ((∑ z ∈ A₂, ((({z} : Finset (ZMod p)) + S) ∩ U).card : ℕ) : ℝ) ≤
    bound * S.card
  simp_rw [hslice]
  rw [hswap, Nat.cast_sum, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro t ht
  refine le_trans ?_ (hbound t ht)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hzA₂, hzU⟩ := Finset.mem_filter.mp hz
  obtain ⟨a, ha, u, hu, hau⟩ := Finset.mem_add.mp hzU
  have hut : u ≠ t := by
    intro heq
    subst u
    have haz : a = z := add_right_cancel hau
    exact Finset.disjoint_left.mp hdisjoint (haz ▸ ha) hzA₂
  exact mem_nonprivateLabels.mpr ⟨hzA₂, a, hA₁ ha, u, hR hu, hut, hau⟩



theorem zz42 {A T A₁ A₂ R S : Finset (ZMod p)}
    (hsplit : A₁ ∪ A₂ = A) (hdisjoint : Disjoint A₁ A₂)
    (hbalance : A₁.card = A.card / 2) (hR : R ⊆ T) (_hS : S ⊆ T)
    (hR₁ : ∀ t ∈ R, ((nonprivateLabels A T A₁ t).card : ℝ) ≤ 0.0114 * A.card)
    (hS₂ : ∀ t ∈ S, ((nonprivateLabels A T A₂ t).card : ℝ) ≤ 0.0114 * A.card) :
    let U := A₁ + R
    (((A.card / 2 : ℕ) : ℝ) - 0.0114 * A.card) * R.card ≤ U.card ∧
      ((∑ z ∈ A₂, ((({z} : Finset (ZMod p)) + S) ∩ U).card : ℕ) : ℝ) ≤
        0.0114 * A.card * S.card := by
  have hA₁ : A₁ ⊆ A := by
    rw [← hsplit]
    exact Finset.subset_union_left
  refine ⟨?_, zz0a hA₁ hdisjoint hR hS₂⟩
  rw [← hbalance]
  exact zz1o hA₁ hR hR₁

end Green39

end PrivateIncidence



section PrivateBalance








open Finset
open scoped BigOperators Classical Pointwise


namespace Green39.Split

open Concentration

noncomputable section

variable {α : Type*} [DecidableEq α]


theorem zz4l (s D : Finset α) {j : ℕ} (hj : j ≤ s.card) (hD : D ⊆ s) :
    sliceMean s j (fun B ↦ ((B ∩ D).card : ℝ)) = (j : ℝ) / s.card * D.card := by
  classical
  by_cases hj0 : j = 0
  · simp [hj0, sliceMean, mean, powersetCard_zero]
  let S := s.powersetCard j
  have hpoint (x : α) (hx : x ∈ D) :
      sliceProbability s j (fun B ↦ x ∈ B) = (j : ℝ) / s.card := by
    have hE : (fun B : Finset α ↦ x ∈ B) = (fun B ↦ {x} ⊆ B) :=
      funext fun B ↦ propext (by rw [singleton_subset_iff])
    rw [hE, zz0w s {x} j (singleton_subset_iff.mpr (hD hx))
      (by simpa only [card_singleton] using (show 1 ≤ j by omega)), card_singleton]
    have hs : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr ⟨x, hD hx⟩
    have hc : (0 : ℝ) < s.card.choose j := by exact_mod_cast Nat.choose_pos hj
    have h := Nat.choose_mul (n := s.card) (k := j) (s := 1) (Nat.pos_of_ne_zero hj0)
    simp only [Nat.choose_one_right] at h
    have h' : (s.card.choose j : ℝ) * j = (s.card : ℝ) * (s.card - 1).choose (j - 1) := by
      exact_mod_cast h
    apply (div_eq_div_iff hc.ne' hs.ne').mpr
    linarith only [h']
  have hcount (B : Finset α) : ((B ∩ D).card : ℝ) = ∑ x ∈ D, if x ∈ B then 1 else 0 := by
    rw [← sum_filter]
    have h : (D.filter fun x ↦ x ∈ B) = B ∩ D := by
      ext x
      simp [and_comm]
    rw [h]
    simp
  have hin (x : α) :
      (∑ B ∈ S, if x ∈ B then (1 : ℝ) else 0) / S.card =
        sliceProbability s j (fun B ↦ x ∈ B) := by
    rw [← sum_filter]
    unfold sliceProbability
    simp only [sum_const, nsmul_eq_mul, mul_one]
    congr 2
    apply congrArg Finset.card
    ext B
    simp only [mem_filter, S]
  change (∑ B ∈ S, ((B ∩ D).card : ℝ)) / S.card = _
  rw [sum_congr rfl (fun B _ ↦ hcount B), sum_comm, sum_div]
  calc
    _ = ∑ x ∈ D, sliceProbability s j (fun B ↦ x ∈ B) :=
      sum_congr rfl (fun x _ ↦ hin x)
    _ = ∑ _x ∈ D, (j : ℝ) / s.card := sum_congr rfl hpoint
    _ = _ := by simp [mul_comm]


theorem zz2a (s D : Finset α) (j : ℕ) :
    ExchangeLipschitz s j (fun B ↦ ((B ∩ D).card : ℝ)) 1 := by
  intro B hB C hC hd
  have hswap : (C \ B).card ≤ 1 :=
    (card_sdiff_comm ((mem_powersetCard.mp hC).2.trans (mem_powersetCard.mp hB).2.symm)).le.trans hd
  have hstep (U V : Finset α) (hUV : (U \ V).card ≤ 1) :
      ((U ∩ D).card : ℝ) ≤ (V ∩ D).card + 1 := by
    have hsub : (U ∩ D) \ (V ∩ D) ⊆ U \ V := by
      intro x hx
      simp only [mem_sdiff, mem_inter] at hx ⊢
      tauto
    have hdiff := (card_le_card hsub).trans hUV
    have hinter : ((U ∩ D) ∩ (V ∩ D)).card ≤ (V ∩ D).card := card_le_card inter_subset_right
    have hadd := card_sdiff_add_card_inter (U ∩ D) (V ∩ D)
    exact_mod_cast (show (U ∩ D).card ≤ (V ∩ D).card + 1 by omega)
  exact abs_le.mpr ⟨by linarith only [hstep C B hswap], by linarith only [hstep B C hd]⟩

variable {p : ℕ}


def smallCovers [NeZero p] (A : Finset (ZMod p)) : Finset (Finset (ZMod p)) :=
  (univ : Finset (ZMod p)).powerset.filter fun T ↦
    A + T = univ ∧ (T.card : ℝ) ≤ 1.01 * p / A.card


def coverKey (T : Finset (ZMod p)) : List ℕ :=
  (T.image ZMod.val).sort

def canonicalCover [NeZero p] (A : Finset (ZMod p)) : Finset (ZMod p) :=
  if h : (smallCovers A).Nonempty then (exists_min_image (smallCovers A) coverKey h).choose
  else ∅

theorem canonicalCover_spec [NeZero p] {A : Finset (ZMod p)} (h : (smallCovers A).Nonempty) :
    canonicalCover A ∈ smallCovers A ∧
      ∀ T ∈ smallCovers A, coverKey (canonicalCover A) ≤ coverKey T := by
  unfold canonicalCover
  rw [dif_pos h]
  exact (exists_min_image (smallCovers A) coverKey h).choose_spec

def BalanceFailure (A T A₁ A₂ : Finset (ZMod p)) : Prop :=
  ∃ t ∈ nearPrivateCenters A T (0.0225 * A.card),
    (0.0114 : ℝ) * A.card < (nonprivateLabels A T A₁ t).card ∨
    (0.0114 : ℝ) * A.card < (nonprivateLabels A T A₂ t).card


theorem zz2x {A T B : Finset (ZMod p)} (hB : B ⊆ A) (t : ZMod p) :
    nonprivateLabels A T B t = B ∩ nonprivateLabels A T A t := by
  ext a
  simp only [mem_nonprivateLabels, mem_inter]
  exact ⟨fun ⟨ha, h⟩ ↦ ⟨ha, hB ha, h⟩, fun ⟨ha, _, h⟩ ↦ ⟨ha, h⟩⟩

theorem zz0e (A T : Finset (ZMod p)) (t : ZMod p)
    {j : ℕ} (hj0 : 0 < j) (hj : j ≤ A.card) (hjhalf : 2 * j ≤ A.card + 1) (hk : 225 ≤ A.card)
    (ht : t ∈ nearPrivateCenters A T (0.0225 * A.card)) :
    sliceProbability A j
        (fun B ↦ (0.0114 : ℝ) * A.card < (nonprivateLabels A T B t).card) ≤
      Real.exp (-(A.card : ℝ) / 200000000) := by
  let D := nonprivateLabels A T A t
  have hD : D ⊆ A := fun _ hx ↦ (mem_nonprivateLabels.mp hx).1
  have hsmall : (D.card : ℝ) ≤ 0.0225 * A.card := (mem_nearPrivateCenters.mp ht).2
  have hpos : (0 : ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
  let f : Finset (ZMod p) → ℝ := fun B ↦ (B ∩ D).card
  have hjhalf' : 2 * (j : ℝ) ≤ (A.card : ℝ) + 1 := by exact_mod_cast hjhalf
  have hμ : sliceMean A j f ≤ 0.01125 * ((A.card : ℝ) + 1) := by
    rw [zz4l A D hj hD]
    calc
      _ ≤ ((j : ℝ) / A.card) * (0.0225 * A.card) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = 0.0225 * j := by field_simp
      _ ≤ _ := by linarith only [hjhalf']
  have hk' : (225 : ℝ) ≤ A.card := by exact_mod_cast hk
  let u : ℝ := (A.card : ℝ) / 10000
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hevent : sliceProbability A j
        (fun B ↦ (0.0114 : ℝ) * A.card < (nonprivateLabels A T B t).card) ≤
      sliceProbability A j (fun B ↦ u ≤ f B - sliceMean A j f) := by
    simp only [zz00]
    apply zz0b
    intro B hB h
    rw [zz2x (mem_powersetCard.mp hB).1] at h
    change (0.0114 : ℝ) * A.card < f B at h
    dsimp [u]
    linarith only [h, hμ, hk']
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj0
  have hj' : (j : ℝ) ≤ A.card := by exact_mod_cast hj
  refine hevent.trans ((zz05 hj (zz2a A D j)
    zero_le_one hu).trans (Real.exp_le_exp.mpr ?_))
  rw [one_pow, mul_one]
  apply (div_le_iff₀ (by positivity : 0 < 2 * (j : ℝ))).mpr
  dsimp [u]
  have hm := mul_le_mul_of_nonneg_left hj' hpos.le
  nlinarith only [hm]


theorem zz1e [NeZero p] (A T : Finset (ZMod p)) {k₁ k₂ : ℕ}
    (hA : A.card = k₁ + k₂) (hhalf : k₁ = A.card / 2) (hk : 225 ≤ A.card) :
    sliceProbability A k₁ (fun B ↦ BalanceFailure A T B (A \ B)) ≤
      2 * p * Real.exp (-(A.card : ℝ) / 200000000) := by
  let good := nearPrivateCenters A T (0.0225 * A.card)
  let index := good ×ˢ (univ : Finset Bool)
  let E (w : ZMod p × Bool) (B : Finset (ZMod p)) : Prop :=
    (0.0114 : ℝ) * A.card <
      (nonprivateLabels A T (if w.2 then A \ B else B) w.1).card
  have hE : (fun B ↦ BalanceFailure A T B (A \ B)) = (fun B ↦ ∃ w ∈ index, E w B) := by
    funext B
    apply propext
    constructor
    · rintro ⟨t, ht, h₁ | h₂⟩
      · exact ⟨(t, false), mem_product.mpr ⟨ht, mem_univ _⟩, h₁⟩
      · exact ⟨(t, true), mem_product.mpr ⟨ht, mem_univ _⟩, h₂⟩
    · rintro ⟨⟨t, b⟩, hw, h⟩
      refine ⟨t, (mem_product.mp hw).1, ?_⟩
      cases b
      · exact Or.inl h
      · exact Or.inr h
  have htail (w : ZMod p × Bool) (hw : w ∈ index) :
      sliceProbability A k₁ (E w) ≤ Real.exp (-(A.card : ℝ) / 200000000) := by
    have ht := (mem_product.mp hw).1
    obtain ⟨t, b⟩ := w
    cases b
    · exact zz0e A T t (by omega) (by omega) (by omega) hk ht
    · change sliceProbability A k₁
          (fun B ↦ (0.0114 : ℝ) * A.card < (nonprivateLabels A T (A \ B) t).card) ≤ _
      rw [zz2d A k₁ k₂ hA
        (fun B ↦ (0.0114 : ℝ) * A.card < (nonprivateLabels A T B t).card)]
      exact zz0e A T t (by omega) (by omega) (by omega) hk ht
  rw [hE]
  calc
    _ ≤ ∑ w ∈ index, sliceProbability A k₁ (E w) := by
      simp only [zz00]
      exact zz02 _ _ _
    _ ≤ ∑ _w ∈ index, Real.exp (-(A.card : ℝ) / 200000000) := sum_le_sum htail
    _ = ((good.card : ℝ) * 2) * Real.exp (-(A.card : ℝ) / 200000000) := by
      simp [index, card_product]
    _ ≤ _ := by
      have hcard : (good.card : ℝ) ≤ p := by
        exact_mod_cast (show good.card ≤ p from by simpa [ZMod.card] using card_le_univ good)
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      linarith only [hcard]


def CanonicalBalanceFailure [NeZero p] (q : Finset (ZMod p) × Finset (ZMod p)) : Prop :=
  let A := q.1 ∪ q.2
  (smallCovers A).Nonempty ∧ BalanceFailure A (canonicalCover A) q.1 q.2


theorem zz1p [NeZero p] {k : ℕ} (hk : 225 ≤ k) :
    probability (orderedPairs (univ : Finset (ZMod p)) (k / 2) (k - k / 2))
        CanonicalBalanceFailure ≤ 2 * p * Real.exp (-(k : ℝ) / 200000000) := by
  rw [zz0x]
  apply zz27 (by positivity)
  intro A hA
  have hsize : A.card = k / 2 + (k - k / 2) := (mem_powersetCard.mp hA).2
  have hcard : A.card = k := by omega
  have htail := zz1e A (canonicalCover A) hsize (by omega) (by omega)
  rw [hcard] at htail
  refine le_trans ?_ htail
  simp only [zz00]
  apply zz0b
  intro B hB
  unfold CanonicalBalanceFailure
  rw [show B ∪ (A \ B) = A from sup_sdiff_cancel_right (mem_powersetCard.mp hB).1]
  exact And.right

open Filter
open scoped Topology



end

end Green39.Split

end PrivateBalance



section FourierSparsification









open Finset Green39.Concentration
open scoped BigOperators


namespace OnePercent.Fourier

noncomputable section

theorem sliceMean_sum {α : Type*} [DecidableEq α]
    (F : Finset α) {s : ℕ} (hs : 0 < s) (hsF : s ≤ F.card) (w : α → ℝ) :
    sliceMean F s (fun S ↦ ∑ x ∈ S, w x) = (s : ℝ) / F.card * ∑ x ∈ F, w x := by
  classical
  have hcount (x : α) (hx : x ∈ F) :
      ((F.powersetCard s).filter (fun S ↦ x ∈ S)).card =
        (F.card - 1).choose (s - 1) := by
    simpa only [singleton_subset_iff, card_singleton] using
      card_filter_powersetCard_subset ({x} : Finset α) F s (by simpa using hx) hs
  have hsum :
      (∑ S ∈ F.powersetCard s, ∑ x ∈ S, w x) =
        ((F.card - 1).choose (s - 1) : ℝ) * ∑ x ∈ F, w x := by
    calc
      _ = ∑ S ∈ F.powersetCard s, ∑ x ∈ F, if x ∈ S then w x else 0 := by
        apply sum_congr rfl
        intro S hS
        rw [← sum_filter, filter_mem_eq_inter,
          inter_eq_right.mpr (mem_powersetCard.mp hS).1]
      _ = ∑ x ∈ F, ∑ S ∈ F.powersetCard s, if x ∈ S then w x else 0 := sum_comm
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro x hx
        rw [← sum_filter, sum_const, nsmul_eq_mul, hcount x hx]
  have hchoose : (F.card : ℝ) * ((F.card - 1).choose (s - 1) : ℝ) =
      (s : ℝ) * (F.card.choose s : ℝ) := by
    exact_mod_cast (by simpa [Nat.mul_comm s] using
      (Nat.choose_mul (n := F.card) (k := s) (s := 1) hs).symm)
  have hF : (F.card : ℝ) ≠ 0 := by exact_mod_cast (hs.trans_le hsF).ne'
  have hslice : (F.card.choose s : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hsF).ne'
  rw [sliceMean, mean, hsum, card_powersetCard]
  field_simp
  linear_combination (∑ x ∈ F, w x) * hchoose

theorem zz47 {α : Type*} [DecidableEq α]
    (F : Finset α) (s : ℕ) {w : α → ℝ} (hw : ∀ x, |w x| ≤ 1) :
    ExchangeLipschitz F s (fun S ↦ ∑ x ∈ S, w x) 2 := by
  intro A hA B hB hAB
  have hBA : (B \ A).card ≤ 1 := by
    have h₁ := card_sdiff_add_card_inter A B
    have h₂ := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at h₂
    have hcard := (mem_powersetCard.mp hA).2.trans (mem_powersetCard.mp hB).2.symm
    omega
  have habs (T : Finset α) (hT : T.card ≤ 1) : |∑ x ∈ T, w x| ≤ 1 :=
    (abs_sum_le_sum_abs _ _).trans <| calc
      _ ≤ ∑ _x ∈ T, (1 : ℝ) := sum_le_sum (fun x _ ↦ hw x)
      _ ≤ 1 := by simpa using (show (T.card : ℝ) ≤ 1 by exact_mod_cast hT)
  have hsum (U V : Finset α) :
      (∑ x ∈ U \ V, w x) + (∑ x ∈ U ∩ V, w x) = ∑ x ∈ U, w x := by
    rw [← sum_union (disjoint_sdiff_inter U V), sdiff_union_inter]
  calc
    |(∑ x ∈ A, w x) - ∑ x ∈ B, w x| =
        |(∑ x ∈ A \ B, w x) - ∑ x ∈ B \ A, w x| := by
      rw [← hsum A B, ← hsum B A, inter_comm B A]
      congr 1
      ring
    _ ≤ |∑ x ∈ A \ B, w x| + |∑ x ∈ B \ A, w x| := abs_sub _ _
    _ ≤ 2 := by linarith [habs _ hAB, habs _ hBA]


theorem zz0o
    {α ι : Type*} [Fintype ι] (F : Finset α) {s : ℕ} (hs : s ≤ F.card)
    (bad : ι → Finset α → Prop) :
    1 - ∑ i, sliceProbability F s (bad i) ≤
      sliceProbability F s (fun S ↦ ∀ i, ¬ bad i S) := by
  classical
  let T := F.powersetCard s
  have ht : 0 < (T.card : ℝ) := by
    exact_mod_cast (by simpa [T, card_powersetCard] using Nat.choose_pos hs : 0 < T.card)
  have hcount : (T.filter (fun S ↦ ¬ ∀ i, ¬ bad i S)).card ≤
      ∑ i, (T.filter (bad i)).card := by
    apply (card_le_card (t := univ.biUnion (fun i : ι ↦ T.filter (bad i))) ?_).trans
      card_biUnion_le
    intro S hS
    obtain ⟨hST, hSbad⟩ := mem_filter.mp hS
    obtain ⟨i, hi⟩ : ∃ i, bad i S := by simpa only [not_forall, not_not] using hSbad
    exact mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨hST, hi⟩⟩
  have hpartition := T.card_filter_add_card_filter_not (fun S ↦ ∀ i, ¬ bad i S)
  simp only [sliceProbability]
  rw [← sum_div, sub_le_iff_le_add, ← add_div, le_div_iff₀ ht, one_mul, ← Nat.cast_sum,
    ← Nat.cast_add]
  have hgoodFilter :
      @filter _ (fun S ↦ ∀ i, ¬ bad i S) (fun _ ↦ Classical.propDecidable _) T =
        T.filter (fun S ↦ ∀ i, ¬ bad i S) :=
    filter_congr_decidable _ _ _
  rw [hgoodFilter]
  exact Nat.cast_le.mpr (hpartition.ge.trans (Nat.add_le_add_left hcount _))

variable {p : ℕ} [NeZero p]

def character (a z : ZMod p) : ℂ := ZMod.stdAddChar (-(z * a))

def coordinate (b : Bool) (z : ℂ) : ℝ := if b then z.re else z.im

theorem zz1q (a z : ZMod p) (b : Bool) :
    |coordinate b (character a z)| ≤ 1 := by
  have hn : ‖character a z‖ = 1 := by
    simp [character, AddChar.norm_apply]
  cases b
  · exact (Complex.abs_im_le_norm _).trans_eq hn
  · exact (Complex.abs_re_le_norm _).trans_eq hn

theorem zz28 (F : Finset (ZMod p)) (a : ZMod p) :
    ZMod.dft (indicator F) a = ∑ z ∈ F, character a z := by
  simp [ZMod.dft_apply, smul_eq_mul, indicator, character, mul_ite]

theorem zz3c (F : Finset (ZMod p)) (a : ZMod p) (b : Bool) :
    coordinate b (ZMod.dft (indicator F) a) = ∑ z ∈ F, coordinate b (character a z) := by
  rw [zz28]
  cases b <;> simp [coordinate, Complex.re_sum, Complex.im_sum]

theorem zz3q (b : Bool) (z w : ℂ) (r : ℝ) :
    coordinate b (z - (r : ℂ) * w) = coordinate b z - r * coordinate b w := by
  cases b <;> simp [coordinate, Complex.mul_re, Complex.mul_im]

def observable (i : ZMod p × Bool) (S : Finset (ZMod p)) : ℝ :=
  ∑ z ∈ S, coordinate i.2 (character i.1 z)

def frequencyBad (F : Finset (ZMod p)) (s : ℕ) (η : ℝ)
    (i : ZMod p × Bool) (S : Finset (ZMod p)) : Prop :=
  η * s ≤ |observable i S - sliceMean F s (observable i)|



theorem zz1w (F : Finset (ZMod p)) (μ : ZMod p → ℝ)
    {s : ℕ} {η : ℝ} (hs : 0 < s) (hsF : s ≤ F.card) (hη : 0 ≤ η)
    (hfit : FourierFit F μ (5 * η * F.card)) :
    1 - 4 * (p : ℝ) * Real.exp (-(s : ℝ) * η ^ 2 / 8) ≤
      sliceProbability F s (fun S ↦ FourierFit S μ (7 * η * s)) := by
  classical
  let bad := frequencyBad F s η
  have htail (i : ZMod p × Bool) : sliceProbability F s (bad i) ≤
      2 * Real.exp (-(s : ℝ) * η ^ 2 / 8) := by
    have h := zz2o hsF
      (zz47 F s (zz1q i.1 · i.2))
      (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hη (Nat.cast_nonneg s))
    change sliceProbability F s (bad i) ≤ _ at h
    have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    convert h using 3
    field_simp
    ring
  have hsum : (∑ i, sliceProbability F s (bad i)) ≤
      4 * (p : ℝ) * Real.exp (-(s : ℝ) * η ^ 2 / 8) := by
    calc
      _ ≤ ∑ _i : ZMod p × Bool, 2 * Real.exp (-(s : ℝ) * η ^ 2 / 8) :=
        sum_le_sum (fun i _ ↦ htail i)
      _ = _ := by simp [Fintype.card_prod, ZMod.card, nsmul_eq_mul]; ring
  refine (sub_le_sub_left hsum 1).trans
    ((zz0o F hsF bad).trans ?_)
  unfold sliceProbability
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro S hS
  simp only [mem_filter] at hS ⊢
  obtain ⟨hS, hgood⟩ := hS
  obtain ⟨_, hcard⟩ := mem_powersetCard.mp hS
  refine ⟨hS, fun a ↦ ?_⟩
  let r := (s : ℝ) / F.card
  let d := ZMod.dft (indicator S) a - (r : ℂ) * ZMod.dft (indicator F) a
  have hd (b : Bool) : |coordinate b d| ≤ η * s := by
    have h := lt_of_not_ge (hgood (a, b))
    change |observable (a, b) S - sliceMean F s (observable (a, b))| < η * s at h
    rw [show sliceMean F s (observable (a, b)) =
        r * observable (a, b) F from sliceMean_sum F hs hsF _] at h
    simpa only [d, zz3q, zz3c, observable] using h.le
  have hdNorm : ‖d‖ ≤ 2 * η * s := by
    have hre : |d.re| ≤ η * s := hd true
    have him : |d.im| ≤ η * s := hd false
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  have hFpos : (0 : ℝ) < F.card := by exact_mod_cast hs.trans_le hsF
  have hr : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) hFpos.le
  have hrCard : r * F.card = s := div_mul_cancel₀ _ hFpos.ne'
  have hrCardC : (r : ℂ) * (F.card : ℂ) = s := by exact_mod_cast hrCard
  let m := ZMod.dft (fun z ↦ (μ z : ℂ)) a
  have heq : ZMod.dft (indicator S) a - (S.card : ℂ) * m =
      d + (r : ℂ) * (ZMod.dft (indicator F) a - (F.card : ℂ) * m) := by
    rw [hcard, mul_sub, ← mul_assoc, hrCardC]
    dsimp [d]
    ring
  change ‖ZMod.dft (indicator S) a - (S.card : ℂ) * m‖ ≤ 7 * η * s
  rw [heq]
  calc
    _ ≤ ‖d‖ + ‖(r : ℂ) * (ZMod.dft (indicator F) a - (F.card : ℂ) * m)‖ :=
      norm_add_le _ _
    _ ≤ 2 * η * s + r * (5 * η * F.card) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
      exact add_le_add hdNorm (mul_le_mul_of_nonneg_left (hfit a) hr)
    _ = _ := by rw [show r * (5 * η * F.card) = 5 * η * (r * F.card) by ring, hrCard]; ring


theorem zz1t (p s : ℕ) [NeZero p] (η : ℝ) :
    4 * (p : ℝ) * Real.exp (-(s : ℝ) * η ^ 2 / 8) < 1 ↔
      8 * Real.log (4 * (p : ℝ)) < (s : ℝ) * η ^ 2 := by
  have hp := mul_pos (by norm_num : (0 : ℝ) < 4)
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p)) : (0 : ℝ) < p)
  have heq : 4 * (p : ℝ) * Real.exp (-(s : ℝ) * η ^ 2 / 8) =
      Real.exp (Real.log (4 * (p : ℝ)) + -(s : ℝ) * η ^ 2 / 8) := by
    rw [Real.exp_add, Real.exp_log hp]
  rw [heq, ← Real.exp_zero, Real.exp_lt_exp]
  constructor <;> intro h <;> linarith



theorem zz2p (F : Finset (ZMod p)) (μ : ZMod p → ℝ)
    (sStar : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (hfit : FourierFit F μ (5 * η * F.card))
    (hsize : sStar < F.card → 0 < sStar →
      8 * Real.log (4 * (p : ℝ)) < (sStar : ℝ) * η ^ 2) :
    ∃ S ⊆ F, S.card = min F.card sStar ∧ FourierFit S μ (7 * η * S.card) := by
  classical
  by_cases hF : F.card ≤ sStar
  · refine ⟨F, Subset.rfl, (min_eq_left hF).symm, fun a ↦ (hfit a).trans ?_⟩
    gcongr
    norm_num
  have hlt := lt_of_not_ge hF
  rw [min_eq_right hlt.le]
  by_cases hs : sStar = 0
  · subst sStar
    exact ⟨∅, empty_subset _, card_empty, by simp [FourierFit, zz28]⟩
  have hspos := Nat.pos_of_ne_zero hs
  have ht := (zz1t p sStar η).mpr (hsize hlt hspos)
  have hpos := (sub_pos.mpr ht).trans_le
    (zz1w F μ hspos hlt.le hη hfit)
  rw [sliceProbability] at hpos
  have hcard := (div_pos_iff_of_pos_right (show (0 : ℝ) < (F.powersetCard sStar).card by
    exact_mod_cast (by simpa [card_powersetCard] using Nat.choose_pos hlt.le :
      0 < (F.powersetCard sStar).card))).mp hpos
  obtain ⟨S, hS⟩ := card_pos.mp (show 0 < ((F.powersetCard sStar).filter
    (fun S ↦ FourierFit S μ (7 * η * sStar))).card by exact_mod_cast hcard)
  obtain ⟨⟨hsub, hsize⟩, hfitS⟩ := (mem_filter.mp hS).imp_left mem_powersetCard.mp
  exact ⟨S, hsub, hsize, hsize.symm ▸ hfitS⟩


end

end OnePercent.Fourier

end FourierSparsification



section OutsideRestriction











open scoped Pointwise
open Finset

namespace Green39

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]


def uncovered (A P : Finset G) : Finset G := univ \ (A + P)


def outsideHits (A P : Finset G) (t : G) : Finset G := (A + {t}) ∩ uncovered A P

def allowed (P : Finset G) (x : G) : Finset G :=
  univ \ P.image (fun v ↦ x - v)

theorem zz0c {A P : Finset G} {x : G} :
    x ∈ uncovered A P ↔ A ⊆ allowed P x := by
  simp only [uncovered, mem_sdiff, mem_univ, true_and, allowed]
  constructor
  · intro hx a ha
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    rintro himage
    obtain ⟨v, hv, rfl⟩ := mem_image.mp himage
    exact hx (mem_add.mpr ⟨x - v, ha, v, hv, sub_add_cancel _ _⟩)
  · intro h hx
    obtain ⟨a, ha, v, hv, rfl⟩ := mem_add.mp hx
    exact (mem_sdiff.mp (h ha)).2 (mem_image.mpr ⟨v, hv, add_sub_cancel_right _ _⟩)

theorem card_allowed (P : Finset G) (x : G) :
    (allowed P x).card = Fintype.card G - P.card := by
  rw [allowed, card_sdiff_of_subset (subset_univ _), card_univ]
  congr 1
  exact card_image_of_injOn fun _ _ _ _ h ↦ sub_right_inj.mp h

omit [Fintype G] in
theorem zz0g {A : Finset G} {t x : G} :
    x ∈ A + {t} ↔ x - t ∈ A := by
  constructor
  · intro hx
    obtain ⟨a, ha, v, hv, rfl⟩ := mem_add.mp hx
    simpa only [mem_singleton.mp hv, add_sub_cancel_right] using ha
  · intro hx
    exact mem_add.mpr ⟨x - t, hx, t, mem_singleton_self _, sub_add_cancel _ _⟩

omit [AddCommGroup G] in
theorem zz0l {ι : Type*} (S : Finset ι)
    (F : ι → Finset G) :
    ∑ a ∈ S, (F a).card = ∑ x ∈ (univ : Finset G), (S.filter (fun a ↦ x ∈ F a)).card := by
  classical
  calc
    _ = ∑ a ∈ S, ∑ x ∈ (univ : Finset G), (if x ∈ F a then (1 : ℕ) else 0) := by
      refine sum_congr rfl fun a _ ↦ ?_
      rw [← sum_filter]
      simp
    _ = ∑ x ∈ (univ : Finset G), ∑ a ∈ S, (if x ∈ F a then (1 : ℕ) else 0) := sum_comm
    _ = _ := by
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← sum_filter]
      simp

theorem zz3o {α : Type*} [DecidableEq α]
    (S : Finset α) {x : α} (hx : x ∈ S) (n : ℕ) :
    ((S.powersetCard (n + 1)).filter (fun A ↦ x ∈ A)).card =
      (S.card - 1).choose n := by
  have hfilter : (S.powersetCard (n + 1)).filter (fun A ↦ x ∈ A) =
      ((S.erase x).powersetCard n).image (insert x) := by
    ext A
    simp only [mem_filter, mem_powersetCard, mem_image]
    constructor
    · rintro ⟨⟨hAS, hcard⟩, hAx⟩
      refine ⟨A.erase x, ⟨?_, ?_⟩, insert_erase hAx⟩
      · intro a ha
        exact mem_erase.mpr ⟨(mem_erase.mp ha).1, hAS (mem_erase.mp ha).2⟩
      · rw [card_erase_of_mem hAx, hcard, Nat.add_sub_cancel]
    · rintro ⟨B, ⟨hBS, hcard⟩, rfl⟩
      refine ⟨⟨insert_subset hx (hBS.trans (erase_subset _ _)), ?_⟩, mem_insert_self _ _⟩
      rw [card_insert_of_notMem (fun h ↦ notMem_erase x S (hBS h)), hcard]
  rw [hfilter, card_image_of_injOn, card_powersetCard, card_erase_of_mem hx]
  intro A hA B hB h
  have hAx : x ∉ A := fun ha ↦ notMem_erase x S ((mem_powersetCard.mp hA).1 ha)
  have hBx : x ∉ B := fun hb ↦ notMem_erase x S ((mem_powersetCard.mp hB).1 hb)
  simpa only [erase_insert hAx, erase_insert hBx] using congrArg (fun U ↦ U.erase x) h


theorem sum_card_uncovered {p : ℕ} [NeZero p] (k : ℕ) (P : Finset (ZMod p)) :
    ∑ A ∈ (univ : Finset (ZMod p)).powersetCard k, (uncovered A P).card =
      p * (p - P.card).choose k := by
  rw [zz0l]
  have hf (x : ZMod p) :
      (((univ : Finset (ZMod p)).powersetCard k).filter
        (fun A ↦ x ∈ uncovered A P)) = (allowed P x).powersetCard k := by
    ext A
    simp [zz0c, and_comm]
  simp only [hf, card_powersetCard, card_allowed, ZMod.card, sum_const, card_univ, nsmul_eq_mul,
    Nat.cast_id]



theorem zz4i {p k : ℕ} [NeZero p] (P : Finset (ZMod p)) {t : ZMod p}
    (ht : t ∉ P) (hk : 1 ≤ k) :
    ∑ A ∈ (univ : Finset (ZMod p)).powersetCard k, (outsideHits A P t).card =
      p * (p - 1 - P.card).choose (k - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [zz0l]
  have hf (x : ZMod p) :
      (((univ : Finset (ZMod p)).powersetCard (n + 1)).filter
        (fun A ↦ x ∈ outsideHits A P t)) =
        ((allowed P x).powersetCard (n + 1)).filter (fun A ↦ x - t ∈ A) := by
    ext A
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, outsideHits, mem_inter,
      zz0g, zz0c]
    exact ⟨fun ⟨hc, ha, hs⟩ ↦ ⟨⟨hs, hc⟩, ha⟩, fun ⟨⟨hs, hc⟩, ha⟩ ↦ ⟨hc, ha, hs⟩⟩
  have hx (x : ZMod p) : x - t ∈ allowed P x := by
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    rintro hm
    obtain ⟨v, hv, he⟩ := mem_image.mp hm
    exact ht (sub_right_inj.mp he ▸ hv)
  simp only [hf, zz3o _ (hx _), card_allowed, ZMod.card,
    Nat.sub_right_comm p P.card 1, Nat.succ_sub_one, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]


def OutsideRegular (B P : Finset G) (L : ℕ) : Prop :=
  ∀ v : G, (B ∩ ({v} + P)).card ≤ L

omit [Fintype G] in
theorem zz4s (B P : Finset G) (t v : G) :
    ((B + {t}) ∩ ({v} + P)).card = (B ∩ ({v - t} + P)).card := by
  have hshift : ({v - t} : Finset G) + P + {t} = {v} + P := by
    calc
      _ = ({v - t} : Finset G) + {t} + P := add_right_comm _ _ _
      _ = _ := by rw [singleton_add_singleton, sub_add_cancel]
  rw [← hshift, ← inter_add_singleton, card_add_singleton]

theorem zz16 {B B' P : Finset G} {L : ℕ}
    (hB : OutsideRegular B P L) (t : G) :
    (outsideHits B P t \ outsideHits B' P t).card ≤
      (B \ B').card + L * (B' \ B).card := by
  let hits (v : G) := (B + {t}) ∩ ({v} + P)
  have hsub : outsideHits B P t \ outsideHits B' P t ⊆
      ((B \ B') + {t}) ∪ (B' \ B).biUnion hits := by
    intro x hx
    obtain ⟨hx, hx'⟩ := mem_sdiff.mp hx
    obtain ⟨hxB, hxH⟩ := mem_inter.mp hx
    by_cases hxB' : x ∈ B' + {t}
    · have hxP : x ∈ B' + P := by
        by_contra hxP
        exact hx' (mem_inter.mpr ⟨hxB', mem_sdiff.mpr ⟨mem_univ _, hxP⟩⟩)
      obtain ⟨v, hvB', a, ha, he⟩ := mem_add.mp hxP
      have hvB : v ∉ B := fun hvB ↦ (mem_sdiff.mp hxH).2 (mem_add.mpr ⟨v, hvB, a, ha, he⟩)
      apply mem_union_right
      exact mem_biUnion.mpr ⟨v, mem_sdiff.mpr ⟨hvB', hvB⟩,
        mem_inter.mpr ⟨hxB, mem_add.mpr ⟨v, mem_singleton_self _, a, ha, he⟩⟩⟩
    · apply mem_union_left
      rw [zz0g] at hxB hxB' ⊢
      exact mem_sdiff.mpr ⟨hxB, hxB'⟩
  calc
    _ ≤ (((B \ B') + {t}) ∪ (B' \ B).biUnion hits).card := card_le_card hsub
    _ ≤ ((B \ B') + {t}).card + ((B' \ B).biUnion hits).card := card_union_le _ _
    _ ≤ (B \ B').card + ∑ v ∈ B' \ B, (hits v).card := by
      rw [card_add_singleton]
      exact Nat.add_le_add_left card_biUnion_le _
    _ ≤ (B \ B').card + ∑ _v ∈ B' \ B, L :=
      Nat.add_le_add_left (sum_le_sum fun v _ ↦ (zz4s B P t v).le.trans
        (hB (v - t))) _
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]



theorem zz3b {B B' P : Finset G} {L : ℕ}
    (hsize : B.card = B'.card) (hB : OutsideRegular B P L) (hB' : OutsideRegular B' P L)
    (t : G) :
    Nat.dist (outsideHits B P t).card (outsideHits B' P t).card ≤
      (1 + L) * (B \ B').card := by
  have hd : (B \ B').card = (B' \ B).card := card_sdiff_comm hsize
  have h : (outsideHits B P t \ outsideHits B' P t).card ≤ (1 + L) * (B \ B').card := by
    simpa only [Nat.add_mul, Nat.one_mul, ← hd] using
      (zz16 (B' := B') hB t)
  have h' : (outsideHits B' P t \ outsideHits B P t).card ≤ (1 + L) * (B \ B').card := by
    simpa only [Nat.add_mul, Nat.one_mul, ← hd] using
      (zz16 (B' := B) hB' t)
  rcases le_total (outsideHits B P t).card (outsideHits B' P t).card with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab]
    exact (le_card_sdiff _ _).trans h'
  · rw [Nat.dist_eq_sub_of_le_right hba]
    exact (le_card_sdiff _ _).trans h


theorem zz0p (A P T : Finset G)
    (hcover : A + T = univ) :
    (uncovered A P).card ≤ ∑ t ∈ T \ P, (outsideHits A P t).card := by
  have hsub : uncovered A P ⊆ (T \ P).biUnion (outsideHits A P) := by
    intro x hx
    have hxT : x ∈ A + T := hcover ▸ mem_univ x
    obtain ⟨a, ha, t, ht, he⟩ := mem_add.mp hxT
    have htP : t ∉ P := fun htP ↦ (mem_sdiff.mp hx).2 (mem_add.mpr ⟨a, ha, t, htP, he⟩)
    exact mem_biUnion.mpr ⟨t, mem_sdiff.mpr ⟨ht, htP⟩,
      mem_inter.mpr ⟨mem_add.mpr ⟨a, ha, t, mem_singleton_self _, he⟩, hx⟩⟩
  exact (card_le_card hsub).trans card_biUnion_le

theorem zz2y (A P T : Finset G) (hcover : A + T = univ)
    {k : ℕ} {δ ρ : ℝ} (hk : 0 < k) (hδ : 0 ≤ δ) (hρ : 0 < ρ)
    (hholes : (1 - δ) * (Fintype.card G : ℝ) * ρ ≤ (uncovered A P).card)
    (hhits : ∀ t ∈ T \ P, ((outsideHits A P t).card : ℝ) ≤ (1 + δ) * k * ρ) :
    (1 - δ) / (1 + δ) * (Fintype.card G : ℝ) / k ≤ ((T \ P).card : ℝ) := by
  have hsum : ((uncovered A P).card : ℝ) ≤ ∑ t ∈ T \ P, ((outsideHits A P t).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr (zz0p A P T hcover)
  have hcap : (1 - δ) * (Fintype.card G : ℝ) * ρ ≤
      ((T \ P).card : ℝ) * ((1 + δ) * k * ρ) := by
    calc
      _ ≤ ((uncovered A P).card : ℝ) := hholes
      _ ≤ ∑ t ∈ T \ P, ((outsideHits A P t).card : ℝ) := hsum
      _ ≤ ∑ _t ∈ T \ P, (1 + δ) * k * ρ := sum_le_sum hhits
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hden : 0 < (1 + δ) * (k : ℝ) * ρ :=
    mul_pos (mul_pos (add_pos_of_pos_of_nonneg zero_lt_one hδ) (Nat.cast_pos.mpr hk)) hρ
  calc
    _ = ((1 - δ) * (Fintype.card G : ℝ)) / ((1 + δ) * k) := by
      rw [div_mul_eq_mul_div, div_div]
    _ = ((1 - δ) * (Fintype.card G : ℝ) * ρ) / ((1 + δ) * k * ρ) :=
      (mul_div_mul_right _ _ hρ.ne').symm
    _ ≤ _ := (div_le_iff₀ hden).mpr hcap

end Green39

end OutsideRestriction



section SliceRegularity









open Finset
open scoped BigOperators Classical Pointwise

namespace Green39.Terminal

open Concentration

noncomputable section

variable {α ι : Type*}

theorem zz1c (s : Finset α) (k : ℕ) (E : Finset α → Prop) :
    0 ≤ sliceProbability s k E := by
  unfold sliceProbability
  positivity

theorem zz07 {s : Finset α} {k : ℕ} {E F : Finset α → Prop}
    (h : ∀ A ∈ s.powersetCard k, E A → F A) :
    sliceProbability s k E ≤ sliceProbability s k F := by
  unfold sliceProbability
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (card_le_card (fun A hA ↦
    mem_filter.mpr ⟨(mem_filter.mp hA).1, h A (mem_filter.mp hA).1 (mem_filter.mp hA).2⟩) :
    ((s.powersetCard k).filter E).card ≤ ((s.powersetCard k).filter F).card)

theorem zz03 (s : Finset α) (k : ℕ)
    (J : Finset ι) (E : ι → Finset α → Prop) :
    sliceProbability s k (fun A ↦ ∃ j ∈ J, E j A) ≤
      ∑ j ∈ J, sliceProbability s k (E j) := by
  let S := s.powersetCard k
  have heq : (S.filter fun A ↦ ∃ j ∈ J, E j A) = J.biUnion (fun j ↦ S.filter (E j)) := by
    ext A
    simp only [mem_filter, mem_biUnion]
    exact ⟨fun ⟨hA, j, hj, he⟩ ↦ ⟨j, hj, hA, he⟩,
      fun ⟨j, hj, hA, he⟩ ↦ ⟨hA, j, hj, he⟩⟩
  simp only [sliceProbability, ← sum_div, ← Nat.cast_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h := (card_le_card heq.le).trans card_biUnion_le
  dsimp only [S] at h
  exact Nat.cast_le.mpr (by convert h using 2 <;> first | rfl | ext A; simp only [mem_filter])

theorem sliceProbability_or_le (s : Finset α) (k : ℕ) (E F : Finset α → Prop) :
    sliceProbability s k (fun A ↦ E A ∨ F A) ≤
      sliceProbability s k E + sliceProbability s k F := by
  let S := s.powersetCard k
  have heq : (S.filter fun A ↦ E A ∨ F A) = S.filter E ∪ S.filter F := by
    ext A
    simp only [mem_filter, mem_union, and_or_left]
  simp only [sliceProbability, ← add_div, ← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h := (card_le_card heq.le).trans (card_union_le _ _)
  dsimp only [S] at h
  exact Nat.cast_le.mpr (by convert h using 2 <;> first | rfl | ext A; simp only [mem_filter])

theorem zz04 (s : Finset α) {k : ℕ} (hk : k ≤ s.card)
    (E : Finset α → Prop) :
    sliceProbability s k E + sliceProbability s k (fun A ↦ ¬ E A) = 1 := by
  have hpos : 0 < ((s.powersetCard k).card : ℝ) := by
    exact_mod_cast (powersetCard_nonempty.mpr hk).card_pos
  rw [sliceProbability, sliceProbability, ← add_div, ← Nat.cast_add,
    card_filter_add_card_filter_not, div_self hpos.ne']

section Extension

variable [DecidableEq α]

theorem card_sdiff_triangle (A B C : Finset α) :
    (A \ C).card ≤ (A \ B).card + (B \ C).card := by
  refine (card_le_card (t := (A \ B) ∪ (B \ C)) ?_).trans (card_union_le _ _)
  intro a ha
  obtain ⟨haA, haC⟩ := mem_sdiff.mp ha
  by_cases haB : a ∈ B
  · exact mem_union_right _ (mem_sdiff.mpr ⟨haB, haC⟩)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨haA, haB⟩)


def regularExtension (D : Finset (Finset α)) (hD : D.Nonempty)
    (f : Finset α → ℝ) (L K : ℝ) (A : Finset α) : ℝ :=
  min K (D.inf' hD fun B ↦ f B + L * ((A \ B).card : ℝ))

theorem zz3k {D : Finset (Finset α)} (hD : D.Nonempty)
    {f : Finset α → ℝ} {L K : ℝ}
    (hf : ∀ B ∈ D, 0 ≤ f B) (hL : 0 ≤ L) (hK : 0 ≤ K) (A : Finset α) :
    0 ≤ regularExtension D hD f L K A := by
  refine le_min hK (le_inf' _ _ fun B hB ↦ ?_)
  exact add_nonneg (hf B hB) (by positivity)

theorem zz4z {D : Finset (Finset α)} (hD : D.Nonempty)
    (f : Finset α → ℝ) (L K : ℝ) (A : Finset α) :
    regularExtension D hD f L K A ≤ K := min_le_left _ _

theorem regularExtension_eq {D : Finset (Finset α)} (hD : D.Nonempty)
    {f : Finset α → ℝ} {L K : ℝ}
    (hf : ∀ A ∈ D, ∀ B ∈ D, |f A - f B| ≤ L * ((A \ B).card : ℝ))
    {A : Finset α} (hA : A ∈ D) (hK : f A ≤ K) :
    regularExtension D hD f L K A = f A := by
  apply le_antisymm
  · refine (min_le_right _ _).trans ?_
    have h := inf'_le (s := D) (fun B ↦ f B + L * ((A \ B).card : ℝ)) hA
    simpa only [Finset.sdiff_self, card_empty, Nat.cast_zero, mul_zero, add_zero] using h
  · refine le_min hK (le_inf' _ _ fun B hB ↦ ?_)
    linarith [(le_abs_self (f A - f B)).trans (hf A hA B hB)]

theorem zz3j {D : Finset (Finset α)} (hD : D.Nonempty)
    (f : Finset α → ℝ) {L : ℝ} (hL : 0 ≤ L) (K : ℝ) (A B : Finset α) :
    regularExtension D hD f L K A - regularExtension D hD f L K B ≤
      L * ((A \ B).card : ℝ) := by
  let g (U : Finset α) := D.inf' hD fun C ↦ f C + L * ((U \ C).card : ℝ)
  have hg : g A ≤ g B + L * ((A \ B).card : ℝ) := by
    obtain ⟨C, hC, heq⟩ := exists_mem_eq_inf' hD (fun C ↦ f C + L * ((B \ C).card : ℝ))
    change g B = f C + L * ((B \ C).card : ℝ) at heq
    rw [heq]
    refine (inf'_le (s := D) (fun C ↦ f C + L * ((A \ C).card : ℝ)) hC).trans ?_
    have h : ((A \ C).card : ℝ) ≤ (A \ B).card + (B \ C).card := by
      exact_mod_cast card_sdiff_triangle A B C
    linarith [mul_le_mul_of_nonneg_left h hL]
  change min K (g A) - min K (g B) ≤ _
  by_cases hB : g B ≤ K
  · rw [min_eq_right hB]
    linarith [min_le_right K (g A)]
  · rw [min_eq_left (le_of_not_ge hB)]
    have h : 0 ≤ L * ((A \ B).card : ℝ) := by positivity
    linarith [min_le_left K (g A)]

theorem zz18 {D : Finset (Finset α)} (hD : D.Nonempty)
    (f : Finset α → ℝ) {L : ℝ} (hL : 0 ≤ L) (K : ℝ) (s : Finset α) (k : ℕ) :
    ExchangeLipschitz s k (regularExtension D hD f L K) L := by
  intro A hA B hB hAB
  have hsize : A.card = B.card := (mem_powersetCard.mp hA).2.trans (mem_powersetCard.mp hB).2.symm
  have hBA : (B \ A).card ≤ 1 := card_sdiff_comm hsize ▸ hAB
  have bound {U V : Finset α} (h : (U \ V).card ≤ 1) :
      regularExtension D hD f L K U - regularExtension D hD f L K V ≤ L :=
    (zz3j hD f hL K U V).trans
      (mul_le_of_le_one_right hL (by exact_mod_cast h))
  exact abs_sub_le_iff.mpr ⟨bound hAB, bound hBA⟩

end Extension


theorem zz4k {s : Finset α} {k : ℕ} {f g : Finset α → ℝ}
    {E : Finset α → Prop} {K : ℝ}
    (hK : ∀ A ∈ s.powersetCard k, |f A - g A| ≤ K)
    (heq : ∀ A ∈ s.powersetCard k, E A → f A = g A) :
    |sliceMean s k f - sliceMean s k g| ≤
      K * sliceProbability s k (fun A ↦ ¬ E A) := by
  rw [sliceMean, sliceMean, mean, mean, ← sub_div, ← sum_sub_distrib, abs_div,
    abs_of_nonneg (show 0 ≤ ((s.powersetCard k).card : ℝ) from Nat.cast_nonneg _), sliceProbability, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ A ∈ s.powersetCard k, if ¬ E A then K else 0 := by
      refine sum_le_sum fun A hA ↦ ?_
      by_cases h : E A
      · simp [h, heq A hA h]
      · simpa [h] using hK A hA
    _ = _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      congr 3
      ext A
      simp only [mem_filter]

variable {p k : ℕ} [NeZero p]


abbrev probability (p k : ℕ) [NeZero p] (E : Finset (ZMod p) → Prop) : ℝ :=
  sliceProbability univ k E



def irregularBound (p k m L : ℕ) : ℝ :=
  (p : ℝ) * (m.choose (L + 1) : ℝ) * ((p - (L + 1)).choose (k - (L + 1)) : ℝ) /
    (p.choose k : ℝ)


theorem zz35 (P : Finset (ZMod p)) (L : ℕ) :
    probability p k (fun A ↦ ¬ OutsideRegular A P L) ≤ irregularBound p k P.card L := by
  by_cases hk : L + 1 ≤ k
  · let witnesses (v : ZMod p) := (({v} : Finset (ZMod p)) + P).powersetCard (L + 1)
    have hsub : probability p k (fun A ↦ ¬ OutsideRegular A P L) ≤
        probability p k (fun A ↦ ∃ v ∈ (univ : Finset (ZMod p)),
          ∃ B ∈ witnesses v, B ⊆ A) := by
      apply zz07
      intro A _ hA
      obtain ⟨v, hv⟩ : ∃ v : ZMod p, L < (A ∩ ({v} + P)).card := by
        simpa only [OutsideRegular, not_forall, not_le] using hA
      obtain ⟨B, hB, hc⟩ := exists_subset_card_eq (show L + 1 ≤ _ from hv)
      refine ⟨v, mem_univ _, B, mem_powersetCard.mpr ⟨?_, hc⟩, hB.trans inter_subset_left⟩
      exact hB.trans inter_subset_right
    have hcard (v : ZMod p) : (witnesses v).card = P.card.choose (L + 1) := by
      simp [witnesses, card_powersetCard, card_singleton_add]
    have hprob (v : ZMod p) (B : Finset (ZMod p)) (hB : B ∈ witnesses v) :
        probability p k (fun A ↦ B ⊆ A) =
          ((p - (L + 1)).choose (k - (L + 1)) : ℝ) / (p.choose k : ℝ) := by
      have hc := (mem_powersetCard.mp hB).2
      unfold probability sliceProbability
      have hc' := card_filter_powersetCard_subset B univ k (subset_univ B) (by omega)
      have hnum : (((univ : Finset (ZMod p)).powersetCard k).filter
          (fun A ↦ B ⊆ A)).card = (p - (L + 1)).choose (k - (L + 1)) := by
        simpa only [hc, card_univ, ZMod.card] using hc'
      rw [card_powersetCard, card_univ, ZMod.card]
      congr 2
      convert hnum using 2
      ext A
      simp only [mem_filter]
    refine hsub.trans ((zz03 _ _ _ _).trans ?_)
    calc
      _ ≤ ∑ v ∈ (univ : Finset (ZMod p)), ∑ B ∈ witnesses v,
          probability p k (fun A ↦ B ⊆ A) :=
        sum_le_sum fun v _ ↦ zz03 _ _ _ _
      _ = _ := by
        simp only [sum_congr rfl (hprob _), sum_const, hcard, card_univ, ZMod.card,
          nsmul_eq_mul, irregularBound]
        ring
  · have hzero : probability p k (fun A ↦ ¬ OutsideRegular A P L) =
        probability p k (fun _ ↦ False) := by
      apply le_antisymm
      · apply zz07
        intro A hA hv
        exact hv (fun v ↦ (card_le_card inter_subset_left).trans
          (by rw [(mem_powersetCard.mp hA).2]; omega))
      · exact zz07 (fun _ _ h ↦ h.elim)
    rw [hzero]
    simp only [probability, sliceProbability, filter_false, card_empty, Nat.cast_zero, zero_div]
    unfold irregularBound
    positivity

end

end Green39.Terminal

end SliceRegularity



