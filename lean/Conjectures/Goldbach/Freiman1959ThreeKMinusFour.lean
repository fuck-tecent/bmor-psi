import Mathlib
import Conjectures.Erdos.P345

open scoped Pointwise

/- The natural-number diameter bound and its affine normalization below are
   from nnzbw's R32LevShkredov2Part6.lean in goldbach-proofs, commit
   0b53ec24c005e533066d9a2311a2f38522eff1a9. The final theorem transfers
   this result to integer sets and to the frozen definition of the sumset. -/

private def levResidues (D : ℕ) (A : Finset ℕ) : Finset (ZMod D) :=
  A.image (fun x : ℕ => (x : ZMod D))

private theorem levResidues_sum (D : ℕ) (A : Finset ℕ) :
    levResidues D (A + A) = levResidues D A + levResidues D A := by
  ext z
  constructor
  · intro hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hs
    exact Finset.mem_add.mpr ⟨a, Finset.mem_image.mpr ⟨a, ha, rfl⟩, b,
      Finset.mem_image.mpr ⟨b, hb, rfl⟩, (Nat.cast_add _ _).symm⟩
  · intro hz
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨a + b, Finset.mem_add.mpr ⟨a, ha, b, hb, rfl⟩, Nat.cast_add _ _⟩

private theorem levResidues_card (D : ℕ) (A : Finset ℕ) (hD : 0 < D) (h₀ : 0 ∈ A)
    (ht : D ∈ A) (hA : ∀ a ∈ A, a ≤ D) : (levResidues D A).card = A.card - 1 := by
  have heq : levResidues D A = levResidues D (A.erase D) := by
    ext z
    constructor
    · intro hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      by_cases hat : a = D
      · subst a
        exact Finset.mem_image.mpr ⟨0, Finset.mem_erase.mpr ⟨Nat.ne_of_lt hD, h₀⟩, by simp⟩
      · exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hat, ha⟩, rfl⟩
    · intro hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨a, (Finset.mem_erase.mp ha).2, rfl⟩
  rw [heq, levResidues, Finset.card_image_iff.mpr _, Finset.card_erase_of_mem ht]
  intro a ha b hb hab
  obtain ⟨ha', ha⟩ := Finset.mem_erase.mp ha
  obtain ⟨hb', hb⟩ := Finset.mem_erase.mp hb
  have h := (ZMod.natCast_eq_natCast_iff' a b D).mp hab
  simpa only [Nat.mod_eq_of_lt (lt_of_le_of_ne (hA a ha) ha'), Nat.mod_eq_of_lt (lt_of_le_of_ne (hA b hb) hb')] using h

private theorem levEraseLayer (D : ℕ) (A : Finset ℕ) (hD : 0 < D) (h₀ : 0 ∈ A)
    (ht : D ∈ A) (hA : ∀ a ∈ A, a ≤ D) :
    let S := A + A
    let T := A.image (fun a => D + a)
    T ⊆ S ∧ T.card = A.card ∧ levResidues D S ⊆ levResidues D (S \ T) := by
  intro S T
  have hT : T ⊆ S := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_add.mpr ⟨D, ht, a, ha, rfl⟩
  have hTc : T.card = A.card := Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
  have hkeep (a : ℕ) (ha : a ∈ A) (hlt : a < D) : a ∈ S \ T := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_add.mpr ⟨0, h₀, a, ha, zero_add a⟩, ?_⟩
    intro hx
    obtain ⟨t, _, h⟩ := Finset.mem_image.mp hx
    omega
  have hmod : levResidues D S ⊆ levResidues D (S \ T) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    by_cases hxT : x ∈ T
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxT
      by_cases htop : a = D
      · subst a
        exact Finset.mem_image.mpr ⟨0, hkeep 0 h₀ hD, by simp⟩
      · exact Finset.mem_image.mpr ⟨a, hkeep a ha (lt_of_le_of_ne (hA a ha) htop), by simp⟩
    · exact Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxT⟩, rfl⟩
  exact ⟨hT, hTc, hmod⟩

private theorem levResidues_sum_lower (D : ℕ) (A : Finset ℕ) (hD : 0 < D) (h₀ : 0 ∈ A)
    (ht : D ∈ A) (hA : ∀ a ∈ A, a ≤ D) :
    (levResidues D A + levResidues D A).card + A.card ≤ (A + A).card := by
  let S := A + A
  let T := A.image (fun a => D + a)
  obtain ⟨hT, hTc, hmod⟩ := levEraseLayer D A hD h₀ ht hA
  rw [← levResidues_sum]
  calc
    _ ≤ (levResidues D (S \ T)).card + T.card := Nat.add_le_add (Finset.card_le_card hmod) hTc.ge
    _ ≤ (S \ T).card + T.card := Nat.add_le_add_right Finset.card_image_le _
    _ = _ := Finset.card_sdiff_add_card_eq_card hT

private theorem levFiberExcess {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β)
    (S T X : Finset α) (W : Finset β) (hT : T ⊆ S) (hX : X ⊆ S \ T)
    (hmod : S.image f ⊆ (S \ T).image f) (hW : X.image f ⊆ W) :
    T.card + (S.image f).card + X.card ≤ S.card + W.card := by
  have hu : S.image f ⊆ W ∪ (((S \ T) \ X).image f) := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (hmod hr)
    by_cases hsX : s ∈ X
    · exact Finset.mem_union_left _ (hW (Finset.mem_image.mpr ⟨s, hsX, rfl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, Finset.mem_sdiff.mpr ⟨hs, hsX⟩, rfl⟩)
  have h := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
  have hi : (((S \ T) \ X).image f).card ≤ ((S \ T) \ X).card := Finset.card_image_le
  have hXc := Finset.card_sdiff_add_card_eq_card hX
  have hTc := Finset.card_sdiff_add_card_eq_card hT
  omega

private theorem levSliceCount {α β : Type*} [DecidableEq β] (f : α → β)
    (A : Finset α) (E U : Finset β) (hu : U ⊆ E) (hr : A.image f ⊆ E) :
    U.card + (A.image f).card ≤ (A.filter (fun a => f a ∈ U)).card + E.card := by
  let R := A.image f
  have hsl : U ∩ R ⊆ (A.filter (fun a => f a ∈ U)).image f := by
    intro z hz
    obtain ⟨hzU, hzR⟩ := Finset.mem_inter.mp hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hzR
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hzU⟩, rfl⟩
  have hls := (Finset.card_le_card hsl).trans Finset.card_image_le
  have low : U \ R ⊆ E \ R := fun z hz =>
    Finset.mem_sdiff.mpr ⟨hu (Finset.mem_sdiff.mp hz).1, (Finset.mem_sdiff.mp hz).2⟩
  have hl := Finset.card_le_card low
  have hc := Finset.card_inter_add_card_sdiff U R
  have he : (E \ R).card + R.card = E.card := Finset.card_sdiff_add_card_eq_card hr
  change U.card + R.card ≤ _
  omega

private theorem levSparseCompensation (D : ℕ) (A : Finset ℕ) (hD : 0 < D) (h₀ : 0 ∈ A)
    (ht : D ∈ A) (hA : ∀ a ∈ A, a ≤ D) (H : Finset (ZMod D)) (hH₀ : 0 ∈ H)
    (hadd : ∀ a ∈ H, ∀ b ∈ H, a + b ∈ H) (hneg : ∀ a ∈ H, -a ∈ H) :
    let R := levResidues D A
    let E := R + H
    ∀ u ∈ R, ∀ v ∈ R, u + v ∉ E →
      E.card + E.card ≤ (R + R).card + H.card → 3 * A.card - 3 ≤ (A + A).card := by
  intro R E u hu v hv hmiss hkn
  let S := A + A
  let T := A.image (fun a => D + a)
  let cos (b : ZMod D) := H.image (fun t => b + t)
  let slice (b : ZMod D) := A.filter (fun x : ℕ => (x : ZMod D) ∈ cos b)
  let X := slice u + slice v
  let W := cos (u + v)
  have hcos (b : ZMod D) : (cos b).card = H.card :=
    Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)
  have hmain : R ⊆ E := fun r hr => Finset.mem_add.mpr ⟨r, hr, 0, hH₀, add_zero r⟩
  have hcl (e : ZMod D) (he : e ∈ E) (z : ZMod D) (hz : z ∈ H) : e + z ∈ E := by
    obtain ⟨r, hr, t, ht, rfl⟩ := Finset.mem_add.mp he
    exact Finset.mem_add.mpr ⟨r, hr, t + z, hadd _ ht _ hz, (add_assoc ..).symm⟩
  have hwdis : Disjoint W E := by
    apply Finset.disjoint_left.mpr
    intro w hw he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
    exact hmiss (by simpa only [add_assoc, add_neg_cancel, add_zero] using hcl _ he _ (hneg _ ht))
  have hs (b : ZMod D) (hb : b ∈ R) : H.card + R.card ≤ (slice b).card + E.card := by
    have hsub : cos b ⊆ E := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_add.mpr ⟨b, hb, t, ht, rfl⟩
    simpa only [R, levResidues, slice, hcos] using
      levSliceCount (fun x : ℕ => (x : ZMod D)) A E (cos b) hsub hmain
  have hnon (b : ZMod D) (hb : b ∈ R) : (slice b).Nonempty := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, Finset.mem_image.mpr ⟨0, hH₀, by simp⟩⟩⟩
  have hproj : levResidues D X ⊆ W := by
    intro z hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hs
    obtain ⟨t, ht, hta⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).2
    obtain ⟨w, hw, hwb⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).2
    exact Finset.mem_image.mpr ⟨t+w, hadd _ ht _ hw, by rw [Nat.cast_add, ← hta, ← hwb]; abel⟩
  have hremain : X ⊆ S \ T := by
    intro s hs
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hs
      exact Finset.mem_add.mpr ⟨a, (Finset.mem_filter.mp ha).1, b, (Finset.mem_filter.mp hb).1, rfl⟩
    · intro ht'
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht'
      apply Finset.disjoint_left.mp hwdis (hproj (Finset.mem_image.mpr ⟨_, hs, rfl⟩))
      simpa only [Nat.cast_add, ZMod.natCast_self, zero_add] using hmain (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
  obtain ⟨hT, hTc, hmod⟩ := levEraseLayer D A hD h₀ ht hA
  have hcount := levFiberExcess (fun a : ℕ => (a : ZMod D)) S T X W hT hremain hmod hproj
  change T.card + (levResidues D (A + A)).card + X.card ≤ S.card + W.card at hcount
  rw [levResidues_sum] at hcount
  change T.card = A.card at hTc
  change T.card + (R + R).card + X.card ≤ S.card + (cos (u + v)).card at hcount
  rw [hTc, hcos] at hcount
  have hsu := hs u hu
  have hsv := hs v hv
  have hx := cauchy_davenport_add_of_linearOrder_isCancelAdd (s := slice u) (t := slice v) (hnon u hu) (hnon v hv)
  change (slice u).card + (slice v).card - 1 ≤ X.card at hx
  have hr : R.card = A.card - 1 := levResidues_card D A hD h₀ ht hA
  change 3 * A.card - 3 ≤ S.card
  omega

private theorem levGcdMem (D : ℕ) (M : AddSubgroup (ZMod D)) (A : Finset ℕ)
    (hA : ∀ a ∈ A, (a : ZMod D) ∈ M) : ((A.gcd id : ℕ) : ZMod D) ∈ M := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    let b := A.gcd id
    have haM : (a : ZMod D) ∈ M := hA a (Finset.mem_insert_self _ _)
    have hbM : (b : ZMod D) ∈ M := ih (fun z hz => hA z (Finset.mem_insert_of_mem hz))
    rw [Finset.gcd_insert]
    change ((a.gcd b : ℕ) : ZMod D) ∈ M
    have hz := congrArg (fun w : ℤ => (w : ZMod D)) (Nat.gcd_eq_gcd_ab a b)
    push_cast at hz
    rw [hz]
    have h := M.add_mem (M.zsmul_mem haM (Nat.gcdA a b)) (M.zsmul_mem hbM (Nat.gcdB a b))
    simpa only [zsmul_eq_mul, mul_comm (Nat.gcdA a b : ZMod D), mul_comm (Nat.gcdB a b : ZMod D)] using h

private theorem levClosedResidues (D : ℕ) [NeZero D] (A : Finset ℕ) (E : Finset (ZMod D))
    (hgen : A.gcd id = 1) (hr : levResidues D A ⊆ E) (he0 : 0 ∈ E)
    (hadd : ∀ a ∈ E, ∀ b ∈ E, a + b ∈ E) : E = Finset.univ := by
  have hsm (x : ZMod D) (hx : x ∈ E) (n : ℕ) : n • x ∈ E := by
    induction n with
    | zero => simpa using he0
    | succ n ih => simpa only [succ_nsmul] using hadd _ ih _ hx
  let M : AddSubgroup (ZMod D) :=
    { carrier := (E : Set (ZMod D)), zero_mem' := he0, add_mem' := fun hx hy => hadd _ hx _ hy,
      neg_mem' := fun {x} hx => by
        have he : (D - 1) • x = -x := by
          apply eq_neg_iff_add_eq_zero.mpr
          rw [← succ_nsmul, show D - 1 + 1 = D by have := NeZero.pos D; omega,
            nsmul_eq_mul, ZMod.natCast_self, zero_mul]
        exact he ▸ hsm x hx (D - 1) }
  have h1 : (1 : ZMod D) ∈ M := by
    have h := levGcdMem D M A (fun a ha => hr (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
    simpa only [hgen, Nat.cast_one] using h
  apply Finset.eq_univ_of_forall
  intro z
  change z ∈ M
  simpa only [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] using M.nsmul_mem h1 z.val

private theorem levNormalizedOfKneser (D : ℕ) (A : Finset ℕ) (hD : 0 < D) (h₀ : 0 ∈ A)
    (ht : D ∈ A) (hA : ∀ a ∈ A, a ≤ D) (hgen : A.gcd id = 1)
    (hk : 3 ≤ A.card) (hsmall : (A + A).card ≤ 3 * A.card - 4)
    (H : Finset (ZMod D)) (hH₀ : 0 ∈ H) (hadd : ∀ a ∈ H, ∀ b ∈ H, a + b ∈ H)
    (hneg : ∀ a ∈ H, -a ∈ H) :
    let R := levResidues D A
    let C := R + R
    let E := R + H
    C + H = C → E.card + E.card ≤ C.card + H.card → D + A.card ≤ (A + A).card := by
  let _ : NeZero D := ⟨hD.ne'⟩
  intro R C E hstab hkn
  have hr0 : 0 ∈ R := Finset.mem_image.mpr ⟨0, h₀, Nat.cast_zero⟩
  have hRE : R ⊆ E := fun x hx => Finset.mem_add.mpr ⟨x, hx, 0, hH₀, add_zero x⟩
  have hRC : R ⊆ C := fun x hx => Finset.mem_add.mpr ⟨x, hx, 0, hr0, add_zero x⟩
  have hEC : E ⊆ C := by
    intro x hx
    obtain ⟨r, hR, t, ht, rfl⟩ := Finset.mem_add.mp hx
    exact hstab ▸ Finset.mem_add.mpr ⟨r, hRC hR, t, ht, rfl⟩
  have hCE : C ⊆ E := by
    intro x hx
    by_contra hxE
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
    have h := levSparseCompensation D A hD h₀ ht hA H hH₀ hadd hneg u hu v hv hxE hkn
    omega
  have hclosed : ∀ x ∈ E, ∀ y ∈ E, x + y ∈ E := by
    intro x hx y hy
    obtain ⟨r, hr, t, ht', rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨s, hs, w, hw, rfl⟩ := Finset.mem_add.mp hy
    have he := hCE (Finset.mem_add.mpr ⟨r, hr, s, hs, rfl⟩)
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.mem_add.mp he
    refine Finset.mem_add.mpr ⟨u, hu, v + (t + w), hadd _ hv _ (hadd _ ht' _ hw), ?_⟩
    calc
      _ = (u + v) + (t + w) := (add_assoc ..).symm
      _ = _ := by rw [huv]; abel
  have hfull : E = Finset.univ := levClosedResidues D A E hgen hRE (hRE hr0) hclosed
  have hC : C = Finset.univ := Finset.eq_univ_of_forall (fun x => hEC (hfull ▸ Finset.mem_univ x))
  have h := levResidues_sum_lower D A hD h₀ ht hA
  change C.card + A.card ≤ _ at h
  simpa only [hC, Finset.card_univ, ZMod.card] using h

private theorem levNormalizedDiameter (D : ℕ) (A : Finset ℕ) (hD : 0 < D) (h₀ : 0 ∈ A)
    (ht : D ∈ A) (hA : ∀ a ∈ A, a ≤ D) (hgen : A.gcd id = 1)
    (hk : 3 ≤ A.card) (hsmall : (A + A).card ≤ 3 * A.card - 4) :
    D + A.card ≤ (A + A).card := by
  classical
  let R := levResidues D A
  let C := R + R
  have hr : 0 ∈ R := Finset.mem_image.mpr ⟨0, h₀, Nat.cast_zero⟩
  have hc : C.Nonempty := (show R.Nonempty from ⟨0, hr⟩).add ⟨0, hr⟩
  let H := C.addStab
  let M := AddAction.stabilizer (ZMod D) (C : Set (ZMod D))
  have mem_iff (x : ZMod D) : x ∈ H ↔ x ∈ M := by
    change x ∈ (C.addStab : Set (ZMod D)) ↔ x ∈ (M : Set (ZMod D))
    rw [Finset.coe_addStab hc]
  exact levNormalizedOfKneser D A hD h₀ ht hA hgen hk hsmall H
    ((mem_iff 0).2 M.zero_mem)
    (fun a ha b hb => (mem_iff _).2 (M.add_mem ((mem_iff a).1 ha) ((mem_iff b).1 hb)))
    (fun a ha => (mem_iff _).2 (M.neg_mem ((mem_iff a).1 ha)))
    (Finset.add_addStab C) (Finset.add_kneser R R)

private def lsAP {K : Type*} [CommSemiring K] [DecidableEq K] (a d : K) (length : ℕ) :=
  (Finset.range length).image (fun i : ℕ => a + (i : K)*d)

private def lsIntegerInverse : Prop :=
  ∀ (T : Finset ℕ) (D : ℕ), (∀ x ∈ T, x ≤ D) → 2 ≤ T.card →
    (T+T).card + 4 ≤ 3*T.card →
      ∃ a d : ℕ, 0 < d ∧ d ≤ D ∧ T ⊆ lsAP a d ((T+T).card - T.card + 1)

private theorem lsNatAffineSum (U : Finset ℕ) (m g : ℕ) :
    U.image (fun i => m+i*g) + U.image (fun i => m+i*g) =
      (U+U).image (fun i => m+m+i*g) := by
  ext x
  constructor
  · intro hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨i+j, Finset.mem_add.mpr ⟨i, hi, j, hj, rfl⟩, by ring⟩
  · intro hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_add.mp hw
    exact Finset.mem_add.mpr ⟨m+i*g, Finset.mem_image.mpr ⟨i, hi, rfl⟩,
      m+j*g, Finset.mem_image.mpr ⟨j, hj, rfl⟩, by ring⟩

private theorem lsIntegerInverseOfNormalized
    (hnorm : ∀ (B : ℕ) (U : Finset ℕ), 0 < B → 0 ∈ U → B ∈ U →
      (∀ u ∈ U, u ≤ B) → U.gcd id = 1 → 3 ≤ U.card → (U+U).card ≤ 3*U.card - 4 →
      B + U.card ≤ (U+U).card) : lsIntegerInverse := by
  intro T D hTD hsize hsmall
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hsize' : 3 ≤ T.card := by
    have := cauchy_davenport_add_of_linearOrder_isCancelAdd hne hne
    omega
  let m := T.min' hne
  let M := T.max' hne
  have hm : m ∈ T := T.min'_mem _
  have hM : M ∈ T := T.max'_mem _
  have hmM : m < M := T.min'_lt_max'_of_card (by omega)
  let g := T.gcd (fun t => t-m)
  have hdiv (t : ℕ) (ht : t ∈ T) : g ∣ t-m := Finset.gcd_dvd ht
  have hdiff : 0 < M-m := by omega
  have hg : 0 < g := Nat.pos_of_ne_zero (Finset.gcd_ne_zero_iff.mpr ⟨M, hM, hdiff.ne'⟩)
  have hgdiff : g ≤ M-m := Nat.le_of_dvd hdiff (hdiv M hM)
  let f := fun t : ℕ => (t-m)/g
  let U := T.image f
  let B := f M
  have repr (t : ℕ) (ht : t ∈ T) : m + f t * g = t := by
    have hmin : m ≤ t := T.min'_le t ht
    have hmul : f t*g = t-m := Nat.div_mul_cancel (hdiv t ht)
    omega
  have hback : U.image (fun i => m+i*g) = T := by
    ext t
    constructor
    · intro ht
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨t, ht', rfl⟩ := Finset.mem_image.mp hu
      rwa [repr t ht']
    · intro ht
      exact Finset.mem_image.mpr ⟨f t, Finset.mem_image.mpr ⟨t,ht,rfl⟩, repr t ht⟩
  have hinj (c : ℕ) : Function.Injective (fun i : ℕ => c+i*g) :=
    fun _ _ h => Nat.mul_right_cancel hg (Nat.add_left_cancel h)
  have hcard : U.card = T.card := by
    rw [← hback, Finset.card_image_of_injective _ (hinj m)]
  have hsum : (U+U).card = (T+T).card := by
    rw [← hback, lsNatAffineSum, Finset.card_image_of_injective _ (hinj (m+m))]
  have hB : 0 < B := Nat.div_pos hgdiff hg
  have h₀ : 0 ∈ U := Finset.mem_image.mpr ⟨m, hm, by simp [f]⟩
  have htop : B ∈ U := Finset.mem_image.mpr ⟨M, hM, rfl⟩
  have hub (u : ℕ) (hu : u ∈ U) : u ≤ B := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (T.le_max' t ht) m)
  have hgcd : U.gcd id = 1 := by
    calc
      _ = T.gcd f := (Finset.gcd_eq_gcd_image (s := T) (f := f)).symm
      _ = 1 := Finset.gcd_div_eq_one (f := fun t => t-m) hM hdiff.ne'
  have hbound := hnorm B U hB h₀ htop hub hgcd (hcard ▸ hsize') (by omega)
  refine ⟨m, g, hg, by have := hTD M hM; omega, ?_⟩
  intro t ht
  have hf : f t ∈ U := Finset.mem_image.mpr ⟨t, ht, rfl⟩
  have hft := hub (f t) hf
  exact Finset.mem_image.mpr ⟨f t, Finset.mem_range.mpr (by omega), repr t ht⟩

theorem Conjectures.Goldbach.Freiman1959ThreeKMinusFour : (letI := Classical.propDecidable;
∀ A : Finset ℤ, A.card ≥ 2 →
  let s := (Finset.image (fun p : ℤ × ℤ => p.1 + p.2) (A ×ˢ A)).card
  s ≤ 3 * A.card - 4 →
  ∃ (a : ℤ) (d L : ℕ), d ≥ 1 ∧ L ≤ s - A.card + 1 ∧
    ∀ x ∈ A, ∃ i : ℕ, i < L ∧ x = a + (i : ℤ) * (d : ℤ)) := by
  classical
  intro A hk s hs
  have hsame : s = (A + A).card := by
    dsimp only [s]
    congr 1
    ext z
    constructor
    · intro hz
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := (@Finset.mem_image _ _ (fun a b : ℤ => Classical.propDecidable (a = b)) _ _ _).mp hz
      exact Finset.mem_add.mpr ⟨x, (Finset.mem_product.mp hxy).1,
        y, (Finset.mem_product.mp hxy).2, rfl⟩
    · intro hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
      exact (@Finset.mem_image _ _ (fun a b : ℤ => Classical.propDecidable (a = b)) _ _ _).mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
  rw [hsame] at hs ⊢
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  let m := A.min' hne
  let f := fun x : ℤ => (x - m).toNat
  let T := A.image f
  have hcast (x : ℤ) (hx : x ∈ A) : (f x : ℤ) = x - m :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (A.min'_le x hx))
  have hcard : T.card = A.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy h
    have hxy := congrArg (fun n : ℕ => (n : ℤ)) h
    change (f x : ℤ) = (f y : ℤ) at hxy
    rw [hcast x hx, hcast y hy] at hxy
    omega
  let g := fun n : ℕ => (n : ℤ) + (m + m)
  have hsum : (T + T).image g = A + A := by
    ext z
    constructor
    · intro hz
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hn
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      refine Finset.mem_add.mpr ⟨x, hx, y, hy, ?_⟩
      dsimp only [g]
      rw [Nat.cast_add, hcast x hx, hcast y hy]
      ring
    · intro hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
      refine Finset.mem_image.mpr ⟨f x + f y, Finset.add_mem_add
        (Finset.mem_image_of_mem f hx) (Finset.mem_image_of_mem f hy), ?_⟩
      dsimp only [g]
      rw [Nat.cast_add, hcast x hx, hcast y hy]
      ring
  have hg : Function.Injective g := by
    intro i j hij
    dsimp only [g] at hij
    exact_mod_cast (add_right_cancel hij)
  have hscard : (T + T).card = (A + A).card := by
    rw [← hsum, Finset.card_image_of_injective _ hg]
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b, d, hd, _, hcover⟩ := (lsIntegerInverseOfNormalized levNormalizedDiameter)
    T (T.max' hTne) (fun x hx => T.le_max' x hx) (by omega) (by omega)
  refine ⟨m + (b : ℤ), d, (T + T).card - T.card + 1, hd, ?_, ?_⟩
  · rw [hcard, hscard]
  · intro x hx
    have hmem := hcover (Finset.mem_image_of_mem f hx)
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
    refine ⟨i, Finset.mem_range.mp hi, ?_⟩
    change b + i * d = f x at heq
    have hz := congrArg (fun n : ℕ => (n : ℤ)) heq
    simp only [Nat.cast_add, Nat.cast_mul, hcast x hx] at hz
    omega
