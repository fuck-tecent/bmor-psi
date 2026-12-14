import Conjectures.Goldbach.Ogp14SecondUnion13.Part4Local

-- Adapted for the second curve from Ogp14FirstUnion13 at 25b08373e.

open Filter Finset Real Artin Artin.Actions ArtinLines
open OAI.NumberTheory.Transcendence Arith
open scoped Classical Topology
noncomputable section

namespace SecondUnion.Small

def combine {l : ℕ} (t : ℤ) (a : Aff 6 l) : Aff 1 l :=
  (a.1, fun _ => ∑ i : Fin 6, t ^ i.val • a.2 i)

variable {P : Fin 6 → E.Point}

-- Choose the same torsion basis at a level for all of the tested points.
def derived (D : Family (W := W) P) (t : ℤ) : Family (W := W) (point P t) := fun l =>
  { g := (D l).g
    v := fun σ => (combine t (datum (D l).toLayer σ)).2
    lin := (D l).lin
    cocycle := by
      intro σ τ i
      simp only [combine, datum, (D l).cocycle, smul_add, sum_add_distrib,
        map_sum, map_zsmul]
    lc := (D l).lc.comp (combine t)
    t := (D l).t
    inj := (D l).inj
    torsion := (D l).torsion
    Q := fun _ => ∑ i : Fin 6, t ^ i.val • (D l).Q i
    divides := by
      intro j
      simp only [point, smul_sum, map_sum, map_zsmul]
      exact sum_congr rfl fun i _ => (smul_comm _ _ _).trans
        (congrArg (fun x => t ^ i.val • x) ((D l).divides i))
    onTorsion := (D l).onTorsion
    onLifts := by
      intro σ j
      simp only [combine,datum,map_sum,map_zsmul,← sum_sub_distrib,← smul_sub,
        (D l).onLifts] }

def goodAt (T : Finset ℤ) {l : ℕ} [Fact l.Prime] (a : Aff 6 l) : Prop :=
  ∀ t ∈ T, ¬ deficient 1 l (combine t a).1 (combine t a).2

variable (D : Family (W := W) P) {S : Finset ℕ} (hp : Cutoff.primes S)

abbrev Frames (S : Finset ℕ) := ∀ i : S, Aff 6 i.val

def frames (σ : GQ) : Frames S :=
  fun i => datum (D (pr hp i)).toLayer σ

def success (T : Finset ℤ) (a : Frames S) : Prop :=
  ∀ i : S, @goodAt T i.val ⟨hp _ i.property⟩ (a i)

lemma fixed_iff {l : Nat.Primes} [Fact l.val.Prime] (L : Layer 1 l) (σ : GQ) :
    L.fails σ ↔ ∃ z, (lineTerm L).space.ρ σ z = z := by
  let a := datum L σ
  let : Finite (Mark 1 l.val) := Finite.of_injective _ (frameEquiv 1 l.val).symm.injective
  have he : (∃ z, turn a z = z) ↔ 0 < Nat.card {z // turn a z = z} := by
    rw [Nat.card_pos_iff]
    exact ⟨fun ⟨z,h⟩ => ⟨⟨⟨z,h⟩⟩,inferInstance⟩,fun ⟨⟨z⟩,_⟩ => ⟨z.val,z.property⟩⟩
  change deficient 1 l.val a.1 a.2 ↔ ∃ z, turn a z = z
  rw [he,turn_card,line_count]
  have hm : 0 < mult 1 l.val := Nat.card_pos (α := (ZMod l.val)ˣ × (Fin 1 → ZMod l.val))
  split_ifs with h k k
  · exact iff_of_true h (by positivity)
  · exact iff_of_true h (by positivity)
  · exfalso
    apply h
    have hz := (cols_zero 1 l.val a.1 a.2).mpr k
    intro x hx y hy
    rw [hz x hx,hz y hy]
    rfl
  · simp [h]

lemma fails_conj {l : Nat.Primes} (L : Layer 1 l) (σ τ : GQ) :
    L.fails (τ * σ * τ⁻¹) ↔ L.fails σ := by
  let : Fact l.val.Prime := ⟨l.property⟩
  rw [fixed_iff, fixed_iff, map_mul, map_mul, map_inv]
  let f := (lineTerm L).space.ρ τ
  let g := (lineTerm L).space.ρ σ
  change (∃ z, (f * g * f⁻¹) z = z) ↔ ∃ z, g z = z
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨f⁻¹ z, f.injective (by simpa using hz)⟩
  · rintro ⟨z,hz⟩
    exact ⟨f z, by simp [hz]⟩

lemma fails_pow {l : Nat.Primes} (L : Layer 1 l) (σ : GQ) (n : ℕ)
    (h : L.fails σ) : L.fails (σ^n) := by
  let : Fact l.val.Prime := ⟨l.property⟩
  obtain ⟨z,hz⟩ := (fixed_iff L σ).mp h
  refine (fixed_iff L _).mpr ⟨z,?_⟩
  rw [map_pow]
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ,Equiv.Perm.mul_apply,hz,ih]

lemma success_iff (T : Finset ℤ) (σ : GQ) :
    success hp T (frames D hp σ) ↔ ∀ t ∈ T, ∀ i : S,
      ¬ (derived D t (pr hp i)).toLayer.fails σ :=
  ⟨fun h t ht i => h i t ht, fun h i t ht => h t ht i⟩

lemma success_conj (T : Finset ℤ) (σ τ : GQ) :
    success hp T (frames D hp (τ * σ * τ⁻¹)) ↔ success hp T (frames D hp σ) := by
  simp only [success_iff, fails_conj]

lemma success_power (T : Finset ℤ) (σ : GQ) (n : ℕ)
    (h : success hp T (frames D hp (σ^n))) : success hp T (frames D hp σ) := by
  rw [success_iff] at h ⊢
  exact fun t ht i hf => h t ht i (fails_pow _ _ n hf)

lemma away (B : Finset ℕ) : ∀ᶠ p : Nat.Primes in cofinite, p.val ∉ B :=
  (B.finite_toSet.preimage
      (show Set.InjOn (fun p : Nat.Primes => p.val) ((fun p : Nat.Primes => p.val) ⁻¹' (↑B : Set ℕ)) from
        fun _ _ _ _ hh => Subtype.ext hh)).compl_mem_cofinite

lemma frob (T : Finset ℤ) (ht : T.Nonempty) :
    ∀ᶠ p : Nat.Primes in cofinite,
      passes P T S p.val ↔ success hp T (frames D hp (Prime.PIT.Cyclic.F p)) := by
  let : (Rational W).IsElliptic := curve_elliptic
  choose B hB using fun t => good_reduction (W := W) (point P t)
    (derived D t) Conjectures.Erdos.Ea14FrobeniusQuotient
  have hav : ∀ᶠ p : Nat.Primes in cofinite, ∀ t ∈ T, p.val ∉ B t :=
    (eventually_all_finset T).mpr fun t _ => away (B t)
  filter_upwards [away S, hav] with p hS hb
  rw [passes_iff P T ht, success_iff]
  have he (t : ℤ) (h : t ∈ T) (i : S) :
      Cutoff.ok (W := W) (point P t) i.val p.val ↔
      ¬ (derived D t (pr hp i)).toLayer.fails (Prime.PIT.Cyclic.F p) := by
    have hn : p ≠ pr hp i := fun e => hS (e.symm ▸ i.property)
    exact (not_not.symm.trans (not_congr (((hB t p (hb t h)).2 (pr hp i) hn).2)))
  exact ⟨fun h t ht' i => (he t ht' i).mp ((h t ht').2 _ i.property),
    fun h t ht' => ⟨(hB t p (hb t ht')).1,fun l hl => (he t ht' ⟨l,hl⟩).mpr (h t ht' _)⟩⟩


lemma cheb {G : Type} [Group G] [Finite G] (q : GQ →* G) (lc : IsLocallyConstant q)
    (Q : GQ → Prop) (hc : ∀ σ τ, Q (τ * σ * τ⁻¹) ↔ Q σ)
    (hw : ∀ σ τ (m n : ℕ), q σ = q τ ^ m → q τ = q σ ^ n → (Q σ ↔ Q τ))
    (g : ℕ → Prop) (hf : ∀ᶠ p : Nat.Primes in cofinite, g p.val ↔ Q (Prime.PIT.Cyclic.F p)) :
    Tendsto (FiniteLevel.ratio g) atTop
      (𝓝 (((q '' {σ | Q σ}).ncard : ℝ) / (Set.range q).ncard)) := by
  let : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  let := Fintype.ofFinite q.range
  have den : (Set.range q).ncard = Fintype.card q.range := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    rfl
  have num : (q '' {σ | Q σ}).ncard = (q.rangeRestrict '' {σ | Q σ}).ncard := by
    rw [← Set.ncard_image_of_injective _ (Subtype.val_injective (p := fun x => x ∈ q.range)),
      Set.image_image]
    rfl
  have hl : IsLocallyConstant q.rangeRestrict := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    exact fun σ => ((IsLocallyConstant.iff_eventually_eq _).mp lc σ).mono
      fun τ h => Subtype.ext h
  rw [num,den]
  have ht := Prime.PIT.Cyclic.equidistribution q.rangeRestrict q.rangeRestrict_surjective
    hl Q hc (fun σ τ m n hm hn => hw σ τ m n (congrArg Subtype.val hm)
      (congrArg Subtype.val hn)) (fun p => g p.val) hf
  apply ht.congr'
  filter_upwards with n
  have hd : {p : Nat.Primes | p.val ≤ n}.ncard = (FiniteLevel.primesTo n).card := by
    simpa using FiniteLevel.count_agree (fun _ => True) n
  rw [FiniteLevel.count_agree g,hd]
  rfl

-- Inject the affine tuples into permutations by left multiplication.
def regular {l : ℕ} [Fact l.Prime] (a : Aff 6 l) : Equiv.Perm (Aff 6 l) :=
  Equiv.ofBijective (compose a) (Finite.injective_iff_bijective.mp (compose_inj a))

lemma regular_inj {l : ℕ} [Fact l.Prime] : Function.Injective (regular (l := l)) := by
  intro a b h
  let z : Aff 6 l := (AddEquiv.refl _,0)
  have he : compose a z = compose b z := DFunLike.congr_fun h z
  exact Prod.ext (AddEquiv.ext fun x => congrArg (fun c => c.1 x) he)
    (funext fun i => by simpa [compose,z] using congrArg (fun c => c.2 i) he)

def proportion (T : Finset ℤ) : ℝ :=
  ((frames D hp '' {σ | success hp T (frames D hp σ)}).ncard : ℝ) /
    (Set.range (frames D hp)).ncard

theorem actual_density (T : Finset ℤ) (ht : T.Nonempty) :
    Tendsto (FiniteLevel.ratio (passes P T S)) atTop (𝓝 (proportion D hp T)) := by
  let : ∀ i : S, Fact (Nat.Prime i.val) := fun i => ⟨hp _ i.property⟩
  let G := ∀ i : S, Equiv.Perm (Aff 6 i.val)
  let e : Frames S → G := fun a i => regular (a i)
  have hi : Function.Injective e := fun _ _ h => funext fun i => regular_inj (congrFun h i)
  let q : GQ →* G := MonoidHom.mk' (fun σ => e (frames D hp σ)) (by
    intro σ τ
    funext i
    apply Equiv.ext
    intro z
    change compose (datum (D (pr hp i)).toLayer (σ * τ)) z = compose (datum (D (pr hp i)).toLayer σ) (compose (datum (D (pr hp i)).toLayer τ) z)
    rw [datum_mul]
    exact compose_mul _ _ _)
  have lc : IsLocallyConstant q := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    have h : ∀ᶠ τ in 𝓝 σ, ∀ i : S, frames D hp τ i = frames D hp σ i :=
      eventually_all.mpr fun i => (IsLocallyConstant.iff_eventually_eq _).mp
        (D (pr hp i)).lc σ
    exact h.mono fun _ he => congrArg e (funext he)
  have pow (σ τ : GQ) (m : ℕ) (h : q σ = q τ ^ m) :
      success hp T (frames D hp σ) → success hp T (frames D hp τ) := by
    rw [← map_pow] at h
    rw [show frames D hp σ = frames D hp (τ^m) from hi h]
    exact success_power D hp T τ m
  have h := cheb q lc (fun σ => success hp T (frames D hp σ)) (success_conj D hp T)
    (fun σ τ m n hm hn => ⟨pow σ τ m hm,pow τ σ n hn⟩) _ (frob D hp T ht)
  have eq (s : Set GQ) : (q '' s).ncard = (frames D hp '' s).ncard := by
    rw [← Set.ncard_image_of_injective _ hi, Set.image_image]
    rfl
  unfold proportion
  rw [← Set.image_univ, ← eq, ← eq]
  rwa [Set.image_univ]

end SecondUnion.Small
