import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PressureMask2

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Exchange/Paired.lean -/
section

/- # Cancellation of paired rows

To do comparisons in T, we may adjoin paired rows u and v following
Paired rows in the exchange estimate. Start with a dummy mask, one side row u, and
exchange its head tap for row v. This introduces the pairing phase.

Here we prove the specialization `PairedLaw`, which has a tap of u
at just one additional pair, and none for v (besides its own row). -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

open Bose

variable {R K L X : Type} [CommRing R] [Field K] {p : ℕ}

-- The exchange happens on top of row u, with signal -u.
private def base (T : Bose R L X) (A J : Pair) : Bose R L (X ⊕ Unit) :=
  (T.addRows (fun _ => A)).addTap J (Signal.var (.inr ()))

private def negU : Signal R L (X ⊕ Unit) := -Signal.var (.inr ())

private lemma read_negU (T : Bose R L X) (A J : Pair) :
    (base T A J).Read negU A.pl :=
  Read.neg (Read.tap (.row _))

private abbrev noRows : Empty → Pair := Empty.elim

-- The dummy mask. Its head tap is at dual B.
private abbrev dummy {A J B : Pair} (hJ : J.b < A.b) (hB : -B.b < A.b) : Mask where
  Y := Unit
  I := Unit
  J := fun _ => Unit
  row := fun _ => A
  head := fun _ => B.dual
  side := fun _ _ => J
  head_lt := fun _ _ => hB
  side_lt := fun _ _ => hJ

section

variable [Finite L] [Finite X] (T : Bose R L X) (P : Pricing R K)
    {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)

include ht

private lemma mask_eq [Bose.Law] {A J B : Pair} (hJ : J.b < A.b) (hB : -B.b < A.b) :
    ((base T A J).maskSide B.dual noRows negU).press P t
      (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) =
    (T.mask (dummy hJ hB) 0).press P t (BoseWeight.rename Sum.inl w) := by
  let e := Equiv.sumEmpty (X ⊕ Unit) Empty
  refine (Law.at_scale P ht).press_yoneda e ?_ ?_
  · rw [BoseWeight.rename_rename]
    exact BoseWeight.rename_id _
  · intro Z _ V f hf
    rw [maskSide, addTap_embeds_iff, addRows_embeds_iff (hf.comp e.injective)]
    change ((base T A J).Embeds V f ∧ _) ∧ _ ↔ _
    rw [base, addTap_embeds_iff, mask, addTaps_embeds_iff]
    -- The new dummy taps are the head tap (dual B) and the side tap (J).
    simp only [dummy, Mask.Tap, Mask.tapSig, Mask.tapLoc, Mask.share, Option.elim_none,
      Sum.forall, Sigma.forall, Unique.forall_iff, Sum.elim_inl, Sum.elim_inr, map_zero,
      Finset.univ_unique, Finset.sum_singleton, zero_sub, IsEmpty.forall_iff,
      Finset.univ_eq_empty, Finset.sum_empty, sub_zero, negU, map_neg, Signal.rename_var,
      and_true, and_assoc]
    exact and_congr_right' and_comm

variable [CharZero K] (D : LocalData R K p)

private lemma phase_eq [Bose.Law] (A J B : Pair) (s : Empty → Pair) :
    ((base T A J).phaseSide B s).press P t
      (D.phaseWeight 0 negU (BoseWeight.rename Sum.inl w)) =
    (T.paired A J B).press P t (D.pairedWeight w) := by
  let e : ((X ⊕ Unit) ⊕ Unit) ≃ (X ⊕ Bool) :=
    (Equiv.sumAssoc ..).trans (.sumCongr (.refl _) Equiv.boolEquivPUnitSumPUnit.symm)
  refine (Law.at_scale P ht).press_yoneda e ?_ ?_
  · rw [phaseWeight, pairedWeight, map_mul, BoseWeight.rename_rename, BoseWeight.rename_rename,
      D.rename_phase 0 ((Signal.Vanishes.var _).mul_left _)]
    simp only [negU, map_mul, map_neg, Signal.rename_var]
    rfl
  · intro Z _ V f hf
    have h := hf.comp e.injective
    rw [phaseSide, base, addTaps_embeds_iff, addRows_embeds_iff h, addTap_embeds_iff,
      addRows_embeds_iff (h.comp Sum.inl_injective), paired, addTap_embeds_iff,
      addRows_embeds_iff hf]
    simp only [Signal.rename_var, IsEmpty.forall_iff, and_true, Unique.forall_iff,
      Bool.forall_bool, and_assoc]
    exact and_congr_right' (and_congr_right' and_comm)

omit ht in
private lemma balanced_dummy [Mask.Law] [Fact p.Prime]
    {A J B : Pair} (hJ : J.b < A.b) (hB : -B.b < A.b)
    (hb : D.Balanced (T.paired A J B) (D.pairedWeight w)) :
    D.Balanced (T.mask (dummy hJ hB) 0) (BoseWeight.rename Sum.inl w) := by
  -- Cold exchange preserves pressure exactly.
  have hc (t P H) (ha : D.Admissible t P H) :
      (T.paired A J B).press H t (D.pairedWeight w) ≤
      (T.mask (dummy hJ hB) 0).press H t (BoseWeight.rename Sum.inl w) := by
    rw [← mask_eq _ _ ha.pos, exchange_cold ha _ _ _ 0, Pair.dual_dual,
      phase_eq _ _ ha.pos]
  -- Thermal pressure does not drop by more than o(1).
  refine Rel.trans_left (Rel.mono hb (fun _ _ _ _ => le_rfl) hc) ?_
  intro ε hε
  have hx := D.exchange_hot B.dual noRows 0 (read_negU T A J) (by simpa using hB)
    (fun y => y.elim) (BoseWeight.rename Sum.inl w) ε hε
  filter_upwards [hx] with t h P H ha
  specialize h P H ha
  rw [mask_eq _ _ ha.pos _ hJ hB, loweredDual_zero, Pair.dual_dual, phase_eq _ _ ha.pos] at h
  exact h

end

/- Paired-row cancellation, from the mask laws. -/
theorem pairedLaw [Mask.Law] : PairedLaw where
  cancel hJ hB hb := mask_zero_cancel _ (balanced_dummy _ _ _ hJ hB hb)

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Tag/Proof.lean -/
section

/- # Proof of phase reduction along certificates

We finish the proof of `LocalData.PhaseLaw` from the mask and
paired-row cancellation laws, by proving the two-sided product case
and assembling by induction on certificates. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

variable {R K L X : Type} [CommRing R] [Field K] [CharZero K] [Finite L]
  {p : ℕ} [Fact p.Prime] {D : LocalData R K p} {T : Bose R L X}
  {x y : Signal R L X} {n : ℕ} {f : PL}

namespace Valid

section Paired

variable [Bose.Law] [PairedLaw] {c : ℝ} {C : Pair} {a b : ℕ}
  (hx : D.Valid T a x (.const c)) (hy : D.Valid T b y (.const c))
  (xt : T.Taps x 0) (yt : T.Taps y 0) (hc : 0 < c) (hx0 : x.Vanishes)
  (hC : T.Taps x C) (hCc : c ≤ C.b)

include hx hy xt yt hc hx0 hC hCc

private lemma paired [Finite X] {η : Signal R L X}
    (hη : D.Test T (a + b) (.const c) η) {w} (hw : D.Good T w) :
    D.Balanced T (w * D.phase (a + b) (x * (y * η))) := by
  obtain ⟨d, hd, ht⟩ := hη.of_const
  rw [Nat.cast_add, add_mul] at hd
  -- Choose auxiliary pairs. At A and J we can translate u by the
  -- scaled x, and at B we can translate v by the scaled yη.
  let A : Pair := ⟨C.site, C.b - a * D.beta⟩
  let J : Pair := ⟨0, 0 - a * D.beta⟩
  let B : Pair := ⟨0, d - b * D.beta⟩
  have hJ : J.b < A.b := sub_lt_sub_right (lt_of_lt_of_le hc hCc) _
  have hB : -B.b < A.b := by dsimp [A, B]; linarith
  change T.Taps x ⟨0, 0⟩ at xt
  change T.Taps y ⟨0, 0⟩ at yt
  refine PairedLaw.cancel hJ hB (balanced_of_separated hx0 (hη.1.mul_left y) ?_ ?_ ?_ ?_)
  · simpa only [A, sub_add_cancel] using hC
  · simpa only [J, sub_add_cancel] using xt
  · simpa only [B, sub_add_cancel, zero_add] using yt.mul ht
  -- For the separated weight we test a against v and b against ηu.
  have he := PairedTranslation.embeds T A J B
  have hv : D.Test (T.paired A J B) a (.const c) (Signal.var (Sum.inr true)) :=
    Test.mk_const (.var _) (Bose.Taps.row (T := T.paired A J B) _) (by linarith)
  have hu : (T.paired A J B).Taps (Signal.var (Sum.inr false)) J :=
    Bose.Taps.tap (T := T.paired A J B) (Sum.inr ())
  have hηu : D.Test (T.paired A J B) b (.const c) ((Signal.rename Sum.inl) η * (Signal.var (Sum.inr false))) :=
    Test.mk_const (.mul_left (.var _) _) ((he.taps ht).mul hu) (by linarith)
  unfold separated
  rw [map_mul, mul_assoc ((Signal.rename Sum.inl) y)]
  refine hy he hηu ((hx.rename he).good hv ?_)
  exact (hw.rename he).mul (D.integral_phase_unscaled (.mul_left (.var _) _))

private lemma mul_add : D.Valid T (a + b) (x * y) (.const c) := by
  intro _ _ _ _ he _ hη _ hw
  rw [map_mul, mul_assoc]
  exact paired (hx.rename he) (hy.rename he) (he.taps xt) (he.taps yt)
    hc (hx0.rename _) (he.taps hC) hCc hη hw

end Paired

variable [Mask.Law]

private lemma read (hx : T.Read x f) : D.Valid T n x f := by
  induction hx with
  | tap h => exact tap h
  | add _ _ ix iy => exact add ix iy
  | sup _ _ if₁ if₂ => exact sup if₁ if₂
  | mono _ h i => exact mono i h

private lemma of_tag [PairedLaw] (hx : T.Tag p n x f) (hn : n ≤ p) : D.Valid T n x f := by
  induction hx with
  | bottom => exact bottom
  | read h => exact read h
  | dvd h => exact dvd h hn
  | frob hz hd h => exact frob (read hz) hd h
  | add _ _ ix iy => exact add (ix hn) (iy hn)
  | sup _ _ if₁ if₂ => exact sup (if₁ hn) (if₂ hn)
  | mono _ h i => exact mono (i hn) h
  | smul _ r i => exact smul (i hn) r
  | mul _ hy ix => exact mul (ix hn) hy
  | mul_add _ _ xt yt hc hx0 hC hCc ix iy =>
    exact mul_add (ix (by omega)) (iy (by omega)) xt yt hc hx0 hC hCc

end Valid

/- Phase insertion for certificates, from masking and
paired cancellation. -/
theorem phaseLaw_of_paired [Mask.Law] [PairedLaw] : PhaseLaw where
  phase hw _ _ _ _ _ hx hn hy hy0 gap := (Valid.of_tag hx hn).good ⟨hy0, _, hy, gap⟩ hw

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Exchange/TagPressure.lean -/
section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Bose Pressure.Exchange

variable {R K L X Y ι : Type} [CommRing R] [Field K] {p : ℕ}

private lemma Bose.Embeds.eligible
    {T : Bose R L X} {U : Bose R L Y} {f : X → Y}
    (h : T.Embeds U f) {z : Signal R L X} {F : SimpleMask}
    {n : ℕ} (he : T.Eligible p z F n) :
    U.Eligible p (Signal.rename f z) F n := by
  obtain ⟨l, δ, ht, hδ, hg⟩ := he.gap
  exact ⟨h.read he.read, he.neg, he.small, l, δ, h.tag ht, hδ, hg⟩

namespace LocalData

/- ## Why the new phase gives a good weight -/

section

variable (D : LocalData R K p) (T : Bose R L X) (F : SimpleMask) (n : ℕ)

-- Swapped system, with fresh row U. Use with D.phaseWeight n.
private def swapped : Bose R L (X ⊕ Unit) :=
  T.phaseSide (D.loweredDual n F.head) (fun y => D.loweredDual n (F.row y))

private lemma embeds_swapped : T.Embeds (D.swapped T F n) Sum.inl :=
  (T.embeds_addRows _).trans (embeds_addTaps ..)

-- U is read by taps on the dual of the lowered profile.
private lemma tapped_swapped :
    ∃ g, (D.swapped T F n).Tapped (Signal.var (.inr ())) g ∧
      ∀ x, n * D.beta - g (-x) ≤ F.profile x := by
  let a (y : Option F.Y) := D.loweredDual n (y.elim F.head F.row)
  refine ⟨finSup (fun y => (a y).pl), Tapped.finSup ?_, fun x => ?_⟩
  · intro y
    apply Taps.tapped
    cases y with
    | none => exact Taps.row (T := D.swapped T F n) (.inr ())
    | some y => exact taps_addTaps _ _ _ y
  · have h (y : Option F.Y) :
        n * D.beta - y.elim F.head F.row x ≤ finSup (fun y => (a y).pl) (-x) :=
      (D.loweredDual_neg n (y.elim F.head F.row) x).symm.le.trans
        (le_finSup (fun y => (a y).pl) y (-x))
    rw [F.le_profile]
    exact ⟨sub_le_comm.mp (h none), fun y => sub_le_comm.mp (h (some y))⟩

private lemma good_swapped [PhaseLaw] [Fact p.Prime] [CharZero K] [Finite X] [Finite L]
    {z : Signal R L X} (he : T.Eligible p z F n)
    {w : BoseWeight K L X} (hw : D.Good T w) :
    D.Good (D.swapped T F n) (D.phaseWeight n z w) := by
  obtain ⟨l, δ, ht, hδ, hgap⟩ := he.gap
  obtain ⟨g, hu, hg⟩ := D.tapped_swapped T F n
  have emb := D.embeds_swapped T F n
  refine PhaseLaw.phase (hw.rename emb) (emb.tag ht) he.small hu
    (Signal.Vanishes.var _) ⟨δ, hδ, fun x => ?_⟩
  linear_combination hg x + hgap x

end

/- ## Exchanging one member of a family of masks -/

variable [Finite X] [Finite L] [Finite ι]

section reorder

variable (T : Bose R L X) (w : BoseWeight K L X) (M : ι → Mask) (z : ι → Signal R L X)
    (P : Pricing R K) (t : ℝ)

private def familyPress : EReal :=
  (T.masks M z).press P t (BoseWeight.rename Sum.inl w)

variable [Bose.Law] {t} (ht : 0 < t)

include ht

-- Isolate one mask on top of the remaining family.
private lemma peel (i : ι) (a : Pair) (ha : ∀ j, (M i).head j = a)
    (he : ∀ y, IsEmpty ((M i).J y)) :
    familyPress T w M z P t =
      ((T.masks (fun k : {k // k ≠ i} => M k) (fun k => z k)).maskSide a
        (M i).row (Signal.rename Sum.inl (z i))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) := by
  rw [familyPress, T.press_masks_split P ht w M z i]
  apply (Law.at_scale P ht).press_yoneda_id
  intro Y _ V f _
  rw [mask, maskSide, addTaps_embeds_iff, addTap_embeds_iff]
  simp [Mask.Tap, Sum.forall, Mask.tapSig, Mask.tapLoc, ha]

-- Move that exchange system through the remaining family.
-- Same Yoneda argument and row swap as press_masks_masks_comm.
private lemma press_swap_comm [CharZero K] (D : LocalData R K p)
    (F : SimpleMask) (n : ℕ) (x : Signal R L X) :
    (D.swapped (T.masks M z) F n).press P t
      (D.phaseWeight n (Signal.rename Sum.inl x) (BoseWeight.rename Sum.inl w)) =
    familyPress (D.swapped T F n) (D.phaseWeight n x w) M
      (fun i => Signal.rename Sum.inl (z i)) P t := by
  let e := swapRight X (Σ i, (M i).Y) Unit
  unfold familyPress
  refine (Law.at_scale P ht).press_yoneda e ?_ ?_
  · simp only [phaseWeight, map_mul, BoseWeight.rename_rename,
      D.rename_phase n ((Signal.Vanishes.var _).mul_left _),
      Signal.rename_var, Signal.rename_rename]
    rfl
  · intro Z _ V f hf
    have h := hf.comp e.injective
    unfold swapped phaseSide
    rw [addTaps_embeds_iff, addRows_embeds_iff h,
      masks_embeds_iff (h.comp Sum.inl_injective), masks_embeds_iff hf,
      addTaps_embeds_iff, addRows_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Signal.rename_rename, Signal.rename_var, and_assoc]
    exact and_congr_right' (and_comm.trans and_assoc)

end reorder

variable [Fact p.Prime] [CharZero K] [Mask.Law]

section step

variable (D : LocalData R K p)
    (T : Bose R L X) (w : BoseWeight K L X)
    (z : ι → Signal R L X) (F : ι → SimpleMask) (n : ι → ℕ) (i : ι)

private lemma step_hot (he : T.Eligible p (z i) (F i) (n i)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in Filter.atTop, ∀ P H, D.Admissible t P H →
      familyPress T w (fun k => (F k).mask) z P t ≤
      familyPress (D.swapped T (F i) (n i)) (D.phaseWeight (n i) (z i) w)
        (fun k : {k // k ≠ i} => (F k).mask)
        (fun k => Signal.rename Sum.inl (z k)) P t + ε := by
  intro ε hε
  have emb := T.embeds_masks (fun k : {k // k ≠ i} => (F k).mask) (fun k => z k)
  have hx := D.exchange_hot (F i).head _ (n i) (emb.read he.read) he.neg (F i).head_lt
    (BoseWeight.rename Sum.inl w) ε hε
  filter_upwards [hx] with t ht P H ha
  rw [peel _ _ _ _ _ ha.pos i (F i).head (fun _ => rfl) (fun _ => inferInstanceAs (IsEmpty Empty)),
    ← press_swap_comm _ _ _ _ _ ha.pos]
  exact ht P H ha

private lemma step_cold {t : ℝ} {P H : Pricing R K} (ha : D.Admissible t P H) :
    familyPress T w (fun k => D.lower (F k) (n k)) z H t =
      familyPress (D.swapped T (F i) (n i)) (D.phaseWeight (n i) (z i) w)
        (fun k : {k // k ≠ i} => D.lower (F k) (n k))
        (fun k => Signal.rename Sum.inl (z k)) H t := by
  let a := (D.lower (F i) (n i)).head ()
  rw [peel _ _ _ _ _ ha.pos i a (fun _ => rfl) (fun _ => inferInstanceAs (IsEmpty Empty)),
    ← press_swap_comm _ _ _ _ _ ha.pos]
  exact exchange_cold ha _ a _ (n i) _ _

end step

/- ## Induction -/

variable [PhaseLaw] {D : LocalData R K p} {T : Bose R L X} {w : BoseWeight K L X}

private lemma raw (hw : D.Good T w)
    (z : ι → Signal R L X) (F : ι → SimpleMask) (n : ι → ℕ)
    (he : ∀ i, T.Eligible p (z i) (F i) (n i)) :
    D.Rel (familyPress T w (fun i => (F i).mask) z)
      (familyPress T w (fun i => D.lower (F i) (n i)) z) := by
  induction hc : Nat.card ι using Nat.strong_induction_on generalizing ι X with
  | ind c ih =>
    cases isEmpty_or_nonempty ι with
    | inl _ =>
      exact Rel.mono hw.balanced
        (fun _ _ _ ha => (T.press_masks_empty _ ha.pos w _ _).le)
        (fun _ _ _ ha => (T.press_masks_empty _ ha.pos w _ _).ge)
    | inr h =>
      obtain ⟨i⟩ := h
      have hw' := D.good_swapped T (F i) (n i) (he i) hw
      have emb := D.embeds_swapped T (F i) (n i)
      have hlt : Nat.card {k // k ≠ i} < c := by
        rw [← hc]
        exact Finite.card_subtype_lt fun h => h rfl
      have hnext := ih _ hlt hw' (fun k : {k // k ≠ i} => Signal.rename Sum.inl (z k))
        (fun k => F k) (fun k => n k) (fun k => emb.eligible (he k)) rfl
      exact (hnext.trans_left (D.step_hot T w z F n i (he i))).mono
        (fun _ _ _ _ => le_rfl)
        (fun _ _ _ ha => (D.step_cold T w z F n i ha).ge)

/- Thermal-to-cold comparison, with lowering authorized by tags. -/
theorem tagPressure (hw : D.Good T w)
    (z : ι → Signal R L X) (F : ι → SimpleMask) (n : ι → ℕ)
    (he : ∀ i, T.Eligible p (z i) (F i) (n i)) :
    D.Rel (fun P t => T.normPress P t (fun i => (F i).mask) z w)
      (fun H t => T.normPress H t (fun i => D.lower (F i) (n i)) z w) := by
  have hd (i : ι) (t : ℝ) : (D.lower (F i) (n i)).dummy t = (F i).mask.dummy t := by
    simp [lower, Mask.dummy]
  simp only [normPress, hd]
  exact (raw hw z F n he).sub (fun t => ∑ᶠ i, (F i).mask.dummy t)

end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Exchange/Envelope.lean -/
section

/- # Comparing arbitrary mask families

Proof of the `EnvelopeLaw`. The reference system in the proof
is obtained by adding the minus masks and normalizing. We
request simple masks eligible for lowering (exactly covering
the excess; see `exists_eligible`). After lowering they are
cost-free in that system, and before lowering they cover
the plus masks. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

open Bose Pressure.Exchange

section

variable {R K L X Y ι : Type} [CommRing R] [Field K] {p : ℕ}
    {D : LocalData R K p} {T : Bose R L X}

private lemma TagCover.rename {U : Bose R L Y} {e : X → Y}
    {z : Signal R L X} {f g : PL} (h : D.TagCover T z f g)
    (he : T.Embeds U e) :
    D.TagCover U (Signal.rename e z) f g := by
  obtain ⟨α, hf, n, l, δ, ht, hc⟩ := h
  exact ⟨α, hf, n, l, δ, fun a => ⟨(ht a).1, he.tag (ht a).2.1, (ht a).2.2⟩, hc⟩

variable [Fact p.Prime] [CharZero K] [Finite X] [Finite L] [Finite ι]
    [Mask.Law] [PhaseLaw]

private lemma relative_to_base
    (plus : ι → Mask) (z : ι → Signal R L X) (g : ι → PL)
    (hr : ∀ i, T.Read (z i) (0 ⊔ g i))
    (h0 : ∀ i, (plus i).profile 0 < 0)
    (hc : ∀ i, D.TagCover T (z i) (plus i).profile (g i)) :
    D.Rel (fun P t => T.normPress P t plus z) (fun H t => T.press H t) := by
  choose α hα F n he hl hu using fun i =>
    (hc i).exists_eligible ((hr i).mono le_sup_left) (h0 i)
  let M (j : Σ i, α i) := (F j.1 j.2).mask
  let y (j : Σ i, α i) := z j.1
  have hex := tagPressure (D := D) (T := T) Good.one y
    (fun j => F j.1 j.2) (fun j => n j.1 j.2) (fun j => he _ _)
  refine hex.mono (fun t P H ha => ?_) (fun t P H ha => ?_)
  · -- After adding auxiliary masks, we cover the plus masks.
    refine T.normPress_le_of_read P ha.pos _ plus z M y (fun i => ?_)
    let f (o : Option (α i)) :=
      o.elim (0 ⊔ g i) (fun j => (F i j).profile)
    refine ⟨finSup f, Read.finSup ?_, ?_, fun x => ?_⟩
    · rintro (_ | j)
      · exact (T.embeds_masks M y).read (hr i)
      · exact T.read_masks M y ⟨i, j⟩
    · exact (h0 i).trans_le ((le_max_left _ _).trans (le_finSup f none 0))
    · rcases le_or_gt ((plus i).profile x) (max 0 (g i x)) with h | h
      · exact h.trans (le_finSup f none x)
      · obtain ⟨j, hj⟩ := hu i x h
        exact hj.trans (le_finSup f (some j) x)
  · -- After lowering, every auxiliary mask is covered in the base.
    apply T.normPress_le_base_of_read H ha.pos
    rintro ⟨i, j⟩
    exact ⟨_, hr i, ((he i j).lower_neg D).trans_le (le_max_left ..), hl i j⟩

end

/- Comparison of envelopes, from mask and phase laws. -/
theorem envelopeLaw [Mask.Law] [PhaseLaw] : EnvelopeLaw where
  compare D T plus minus z hz h0 hc := by
    have emb := T.embeds_masks minus z
    have hr (i) : (T.masks minus z).Read (Signal.rename Sum.inl (z i))
        (0 ⊔ (minus i).profile) :=
      .sup (emb.read (by simpa using Read.tap (hz i))) (T.read_masks minus z i)
    have h := relative_to_base plus _ _ hr h0 (fun i => (hc i).rename emb)
    refine (h.sub (fun t => ∑ᶠ i, (minus i).dummy t)).mono ?_ ?_
    · intro t P H ha
      rw [EReal.le_sub_iff_add_le (by simp) (by simp)]
      simpa only [map_one] using T.normPress_add_le P ha.pos 1 plus z minus z
    · intro t P H ha
      rw [normPress, map_one]

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Theorem.lean -/
section

/- # The phase and envelope laws

Unconditional proofs. The laws are classes so that applications can take
them as parameters instead of importing all the proofs at once. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

/- Phase reduction along tag certificates. -/
theorem phaseLaw : PhaseLaw :=
  @phaseLaw_of_paired Mask.law (@pairedLaw Mask.law)

/- Asymptotic thermal-cold comparison via tag covers. -/
theorem envelope : EnvelopeLaw :=
  @envelopeLaw Mask.law phaseLaw

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

end
