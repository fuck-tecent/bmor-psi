import Mathlib
import Conjectures.Goldbach.PolynomialTripleCollisions.MixedLevel

-- BLRowField
section
noncomputable section
namespace BLRowField
open MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin

variable {F K E σ : Type} [Field F] [Field K] [Field E]
  [Algebra F K] [Algebra F E]

abbrev H (F : Type) [Field F] [Algebra F K] (x : σ → K) :=
  IntermediateField.adjoin F (Set.range x)

def coord (F : Type) [Field F] [Algebra F K] (x : σ → K) (i : σ) : H F x :=
  ⟨x i, IntermediateField.subset_adjoin F _ (Set.mem_range_self i)⟩

@[simp] theorem coe_coord (x : σ → K) (i : σ) : (coord F x i : K) = x i := rfl

theorem eval_coe (x : σ → K) (g : MvPolynomial σ F) :
    (aeval (coord F x) g : H F x).val = aeval x g :=
  MvPolynomial.comp_aeval_apply _ (H F x).val g

theorem represent (x : σ → K) (f : H F x) (hf : f ≠ 0) :
    ∃ P Q : MvPolynomial σ F, aeval x P ≠ 0 ∧ aeval x Q ≠ 0 ∧
      f = aeval (coord F x) P / aeval (coord F x) Q := by
  obtain ⟨P,Q,eq⟩ := (IntermediateField.mem_adjoin_range_iff F x _).mp f.property
  have h : (f:K) ≠ 0 := fun hz => hf (Subtype.ext hz)
  refine ⟨P,Q, fun hp => h (eq.trans (by rw [hp, zero_div])),
    fun hq => h (eq.trans (by rw [hq, div_zero])), Subtype.ext ?_⟩
  rw [IntermediateField.coe_div, eval_coe, eval_coe]
  exact eq

theorem embedding {x : σ → K} {y : σ → E}
    (h : ∀ p : MvPolynomial σ F, aeval x p = 0 ↔ aeval y p = 0) :
    ∃ φ : H F x →ₐ[F] E, ∀ i, φ (coord F x i) = y i := by
  let A := Algebra.adjoin F (Set.range x)
  let g : MvPolynomial σ F →ₐ[F] A := (aeval x).codRestrict A (fun p => by
    change aeval x p ∈ Algebra.adjoin F (Set.range x)
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p,rfl⟩)
  have ge (p : MvPolynomial σ F) : (g p : K) = aeval x p := rfl
  have onto : Function.Surjective g := by
    intro z
    have hz := z.property
    change (z:K) ∈ Algebra.adjoin F (Set.range x) at hz
    rw [Algebra.adjoin_range_eq_range_aeval] at hz
    obtain ⟨p,hp⟩ := hz
    exact ⟨p, Subtype.ext hp⟩
  have ker : RingHom.ker g.toRingHom ≤ RingHom.ker (aeval y : MvPolynomial σ F →ₐ[F] E).toRingHom := by
    intro p hp
    exact (h p).mp (congrArg (fun z : A => (z:K)) (show g p = 0 from hp))
  let ψ := AlgHom.liftOfSurjective g onto (aeval y) ker
  have hv (p) : ψ (g p) = aeval y p :=
    AlgHom.liftOfSurjective_apply _ _ _ _ _
  have hi : Function.Injective ψ := by
    intro u w e
    obtain ⟨p,rfl⟩ := onto u
    obtain ⟨q,rfl⟩ := onto w
    rw [hv,hv] at e
    apply Subtype.ext
    rw [ge,ge,← sub_eq_zero,← map_sub]
    exact (h _).mpr (by rw [map_sub,e,sub_self])
  refine ⟨IsFractionRing.liftAlgHom hi, fun i => ?_⟩
  have he : coord F x i = algebraMap A (H F x) (g (X i)) := by
    apply Subtype.ext
    change x i = (g (X i) : K)
    rw [ge,aeval_X]
  rw [he,IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
  exact (hv (X i)).trans (aeval_X _ i)

theorem substitute {x : σ → K} {y : σ → E}
    (φ : H F x →ₐ[F] E) (he : ∀ i, φ (coord F x i) = y i)
    {f : H F x} {P Q : MvPolynomial σ F}
    (h : f = aeval (coord F x) P / aeval (coord F x) Q) :
    φ f = aeval y P / aeval y Q := by
  rw [h,map_div₀,comp_aeval_apply,comp_aeval_apply,funext he]

end BLRowField
end
end

-- BLLarge
section
open Filter MvPolynomial

namespace BLLarge

noncomputable section
open scoped Classical

variable {ι σ : Type*}

abbrev K (l : Ultrafilter ι) := Germ (l : Filter ι) ℚ

def point (l : Ultrafilter ι) (x : ι → σ → ℚ) : σ → K l :=
  fun j => Germ.ofFun fun i => x i j

def points (l : Ultrafilter ι) (S : ι → Finset (σ → ℚ)) : Set (σ → K l) :=
  {z | ∃ x : ι → σ → ℚ, (∀ᶠ i in (l : Filter ι), x i ∈ S i) ∧ point l x = z}

def ideal (l : Ultrafilter ι) (S : ι → Finset (σ → ℚ)) : Ideal (MvPolynomial σ (K l)) :=
  vanishingIdeal (K l) (points l S)

def Large (l : Ultrafilter ι) (M : ι → ℕ) (S : ι → Finset (σ → ℚ)) : Prop :=
  ∃ d : ℕ, ∀ᶠ i in (l : Filter ι), M i ≤ (S i).card ^ d

def Small (l : Ultrafilter ι) (M : ι → ℕ) (S : ι → Finset (σ → ℚ)) : Prop :=
  ∀ d : ℕ, ∀ᶠ i in (l : Filter ι), (S i).card ^ d < M i

variable {l : Ultrafilter ι} {M : ι → ℕ} {S T U : ι → Finset (σ → ℚ)}

theorem small_iff : Small l M S ↔ ¬ Large l M S := by
  simp only [Small, Large, not_exists, ← not_le, Ultrafilter.eventually_not]

theorem Large.mono (h : Large l M S)
    (hst : ∀ᶠ i in (l : Filter ι), S i ⊆ T i) : Large l M T := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d, ?_⟩
  filter_upwards [hd, hst] with i hi hi'
  exact hi.trans (Nat.pow_le_pow_left (Finset.card_le_card hi') d)

def Represents (l : Ultrafilter ι) (p : MvPolynomial σ (K l))
    (q : ι → MvPolynomial σ ℚ) : Prop :=
  ∀ x : ι → σ → ℚ, eval (point l x) p = Germ.ofFun (fun i => eval (x i) (q i))

theorem exists_rep (l : Ultrafilter ι) (p : MvPolynomial σ (K l)) :
    ∃ q, Represents l p q := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨f, rfl⟩ : ∃ f : ι → ℚ, Germ.ofFun f = a :=
      Germ.inductionOn a (fun f => ⟨f, rfl⟩)
    exact ⟨fun i => C (f i), fun x => by simp only [eval_C]⟩
  | add p r hp hr =>
    obtain ⟨q, hq⟩ := hp
    obtain ⟨u, hu⟩ := hr
    refine ⟨fun i => q i + u i, fun x => ?_⟩
    simp only [map_add, hq x, hu x]
    rfl
  | mul_X p j hp =>
    obtain ⟨q, hq⟩ := hp
    refine ⟨fun i => q i * X j, fun x => ?_⟩
    simp only [map_mul, eval_X, hq x]
    rfl

def rep (l : Ultrafilter ι) (p : MvPolynomial σ (K l)) : ι → MvPolynomial σ ℚ :=
  (exists_rep l p).choose

theorem rep_spec (l : Ultrafilter ι) (p : MvPolynomial σ (K l)) :
    Represents l p (rep l p) := (exists_rep l p).choose_spec

theorem Represents.eval_eq_zero {p : MvPolynomial σ (K l)} {q : ι → MvPolynomial σ ℚ}
    (h : Represents l p q) (x : ι → σ → ℚ) :
    eval (point l x) p = 0 ↔ ∀ᶠ i in (l : Filter ι), eval (x i) (q i) = 0 := by
  rw [h x]
  exact Germ.coe_eq (l := (l : Filter ι)) (f := fun i => eval (x i) (q i)) (g := fun _ => 0)

theorem Represents.mem_ideal_iff {p : MvPolynomial σ (K l)} {q : ι → MvPolynomial σ ℚ}
    (h : Represents l p q) :
    p ∈ ideal l S ↔ ∀ᶠ i in (l : Filter ι), ∀ x ∈ S i, eval x (q i) = 0 := by
  constructor
  · intro hp
    by_contra hn
    have he : ∀ᶠ i in (l : Filter ι), ∃ x ∈ S i, eval x (q i) ≠ 0 := by
      simpa only [not_forall, exists_prop, Ne] using (Ultrafilter.eventually_not.mpr hn)
    let x := fun i => if hi : ∃ x ∈ S i, eval x (q i) ≠ 0 then hi.choose else 0
    have hx : ∀ᶠ i in (l : Filter ι), x i ∈ S i ∧ eval (x i) (q i) ≠ 0 := by
      filter_upwards [he] with i hi
      simpa only [x, dite_eq_left hi] using hi.choose_spec
    have hmem : point l x ∈ points l S := ⟨x, hx.mono fun _ hi => hi.1, rfl⟩
    have hz := (h.eval_eq_zero x).mp (mem_vanishingIdeal_iff.mp hp _ hmem)
    obtain ⟨i, hi, hi'⟩ := (hx.and hz).exists
    exact hi.2 hi'
  · intro he
    apply mem_vanishingIdeal_iff.mpr
    rintro _ ⟨x, hx, rfl⟩
    apply (h.eval_eq_zero x).mpr
    filter_upwards [hx, he] with i hi hi'
    exact hi' _ hi

def cut (l : Ultrafilter ι) (S : ι → Finset (σ → ℚ))
    (E : Finset (MvPolynomial σ (K l))) (i : ι) : Finset (σ → ℚ) :=
  (S i).filter fun x => ∀ p ∈ E, eval x (rep l p i) = 0

def hits (S : ι → Finset (σ → ℚ)) (q : ι → MvPolynomial σ ℚ)
    (i : ι) : Finset (σ → ℚ) :=
  (S i).filter fun x => eval x (q i) = 0

theorem ideal_anti (hst : ∀ᶠ i in (l : Filter ι), S i ⊆ T i) :
    ideal l T ≤ ideal l S := by
  apply vanishingIdeal_anti_mono
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, (hx.and hst).mono fun _ hi => hi.2 hi.1, rfl⟩

def Stable (l : Ultrafilter ι) (M : ι → ℕ) (T : ι → Finset (σ → ℚ)) : Prop :=
  ∀ U, (∀ᶠ i in (l : Filter ι), U i ⊆ T i) → Large l M U → ideal l U = ideal l T

theorem Stable.dichotomy (ht : Stable l M T) {p : MvPolynomial σ (K l)}
    {q : ι → MvPolynomial σ ℚ} (hq : Represents l p q) :
    (∀ᶠ i in (l : Filter ι), ∀ x ∈ T i, eval x (q i) = 0) ∨ Small l M (hits T q) := by
  rw [← hq.mem_ideal_iff, small_iff]
  by_cases h : Large l M (hits T q)
  · left
    rw [← ht (hits T q) (Eventually.of_forall fun _ => Finset.filter_subset _ _) h]
    exact hq.mem_ideal_iff.mpr (Eventually.of_forall fun _ _ hx => (Finset.mem_filter.mp hx).2)
  · exact Or.inr h

theorem extract [Finite σ] (hs : Large l M S) :
    ∃ E : Finset (MvPolynomial σ (K l)), Large l M (cut l S E) ∧ Stable l M (cut l S E) := by
  let C : Set (Ideal (MvPolynomial σ (K l))) :=
    {I | ∃ E : Finset (MvPolynomial σ (K l)), Large l M (cut l S E) ∧ I = ideal l (cut l S E)}
  have hC : C.Nonempty := by
    refine ⟨_, ∅, ?_, rfl⟩
    have hempty : cut l S ∅ = S := by funext i; simp [cut]
    rwa [hempty]
  obtain ⟨I, hI, hmax⟩ := (set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian (MvPolynomial σ (K l)) (MvPolynomial σ (K l)))) C hC
  obtain ⟨E, he, rfl⟩ := hI
  refine ⟨E, he, ?_⟩
  intro U hu hlarge
  apply le_antisymm _ (ideal_anti hu)
  intro p hp
  have hq := rep_spec l p
  have hmore : Large l M (cut l S (insert p E)) := by
    apply hlarge.mono
    filter_upwards [hu, hq.mem_ideal_iff.mp hp] with i hi hz
    intro x hx
    obtain ⟨hsx, hex⟩ := Finset.mem_filter.mp (hi hx)
    exact Finset.mem_filter.mpr ⟨hsx, by simp only [Finset.forall_mem_insert]; exact ⟨hz x hx, hex⟩⟩
  have hle : ideal l (cut l S E) ≤ ideal l (cut l S (insert p E)) := by
    apply ideal_anti
    refine Eventually.of_forall fun i x hx => ?_
    obtain ⟨hsx, hex⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hsx, fun q h => hex q (Finset.mem_insert_of_mem h)⟩
  have hn := hmax _ ⟨insert p E, hmore, rfl⟩
  rw [eq_of_le_of_not_lt hle hn]
  exact hq.mem_ideal_iff.mpr (Eventually.of_forall fun _ _ hx =>
    (Finset.mem_filter.mp hx).2 p (Finset.mem_insert_self ..))

theorem Large.of_le_double (hs : Large l M S) (hm : Tendsto M (l : Filter ι) atTop)
    (hle : ∀ᶠ i in (l : Filter ι), (S i).card ≤ 2 * (T i).card) : Large l M T := by
  obtain ⟨d, hd⟩ := hs
  refine ⟨2 * d, ?_⟩
  filter_upwards [hm.eventually (eventually_gt_atTop (2 ^ d)), hd, hle] with i hi hd' he
  have h₂ : 2 ≤ (T i).card := by
    by_contra h
    exact hi.not_ge (hd'.trans (Nat.pow_le_pow_left (by omega) d))
  rw [pow_mul]
  exact hd'.trans (Nat.pow_le_pow_left (he.trans (by rw [sq]; gcongr)) d)

theorem Large.or_sdiff (hs : Large l M S) (hm : Tendsto M (l : Filter ι) atTop)
    (ht : ∀ i, T i ⊆ S i) : Large l M T ∨ Large l M (fun i => S i \ T i) := by
  have h : ∀ᶠ i in (l : Filter ι),
      (S i).card ≤ 2 * (T i).card ∨ (S i).card ≤ 2 * (S i \ T i).card := by
    refine Eventually.of_forall fun i => ?_
    have := Finset.card_sdiff_add_card_eq_card (ht i)
    omega
  exact (Ultrafilter.eventually_or.mp h).imp (hs.of_le_double hm) (hs.of_le_double hm)

theorem Stable.prime (ht : Stable l M T) (hm : Tendsto M (l : Filter ι) atTop)
    (hl : Large l M T) : (ideal l T).IsPrime := by
  constructor
  · intro top
    have h1 : (1 : MvPolynomial σ (K l)) ∈ ideal l T := by rw [top]; exact Submodule.mem_top
    have ho : Represents l (1 : MvPolynomial σ (K l)) (fun _ => 1) := by
      intro x
      simp only [map_one]
      rfl
    obtain ⟨d, hd⟩ := hl
    obtain ⟨i, hi, hdi, he⟩ :=
      ((hm.eventually (eventually_gt_atTop 1)).and (hd.and (ho.mem_ideal_iff.mp h1))).exists
    have hne : (T i).Nonempty := Finset.card_pos.mp (by
      by_contra hn
      have hc : (T i).card ≤ 1 := by omega
      exact hi.not_ge (hdi.trans (by simpa using Nat.pow_le_pow_left hc d)))
    obtain ⟨x, hx⟩ := hne
    simpa using he x hx
  · intro p q hpq
    let U := hits T (rep l p)
    have hu : ∀ i, U i ⊆ T i := fun _ => Finset.filter_subset _ _
    rcases hl.or_sdiff hm hu with h | h
    · left
      rw [← ht U (Eventually.of_forall hu) h]
      exact (rep_spec l p).mem_ideal_iff.mpr
        (Eventually.of_forall fun _ _ hx => (Finset.mem_filter.mp hx).2)
    · right
      rw [← ht _ (Eventually.of_forall fun _ => Finset.sdiff_subset) h]
      apply mem_vanishingIdeal_iff.mpr
      rintro _ ⟨x, hx, rfl⟩
      have hxT : point l x ∈ points l T :=
        ⟨x, hx.mono fun _ hi => (Finset.mem_sdiff.mp hi).1, rfl⟩
      have he : eval (point l x) (p * q) = 0 := mem_vanishingIdeal_iff.mp hpq _ hxT
      rw [map_mul] at he
      apply (mul_eq_zero.mp he).resolve_left
      intro hz
      obtain ⟨i, hi, hi'⟩ := (hx.and ((rep_spec l p).eval_eq_zero x |>.mp hz)).exists
      obtain ⟨ht', hn⟩ := Finset.mem_sdiff.mp hi
      exact hn (Finset.mem_filter.mpr ⟨ht', hi'⟩)

theorem Stable.restrict (ht : Stable l M T)
    (hu : ∀ᶠ i in (l : Filter ι), U i ⊆ T i) (hlu : Large l M U) :
    Stable l M U := by
  intro V hv hlv
  rw [ht _ hu hlu]
  exact ht V ((hv.and hu).mono fun _ hi => hi.1.trans hi.2) hlv

theorem avoid_nat (hm : Tendsto M (l : Filter ι) atTop) (hp : (ideal l T).IsPrime)
    (P : ℕ → MvPolynomial σ (K l)) (hn : ∀ n, P n ∉ ideal l T) :
    ∃ z ∈ points l T, ∀ n, eval z (P n) ≠ 0 := by
  have hfin (n : ℕ) : ∃ x : ι → σ → ℚ, ∀ᶠ i in (l : Filter ι),
      x i ∈ T i ∧ ∀ m ∈ Finset.range n, eval (x i) (rep l (P m) i) ≠ 0 := by
    have hprod : (∏ m ∈ Finset.range n, P m) ∉ ideal l T := by
      rw [Ideal.IsPrime.prod_mem_iff]
      rintro ⟨m, _, h⟩
      exact hn m h
    have hex : ∃ z ∈ points l T, eval z (∏ m ∈ Finset.range n, P m) ≠ 0 := by
      by_contra! h
      exact hprod (mem_vanishingIdeal_iff.mpr h)
    obtain ⟨_, ⟨x, hx, rfl⟩, hne⟩ := hex
    rw [map_prod, Finset.prod_ne_zero_iff] at hne
    refine ⟨x, hx.and ((eventually_all_finset _).mpr fun m hm' => ?_)⟩
    exact Ultrafilter.eventually_not.mpr (mt ((rep_spec l _).eval_eq_zero x).mpr (hne m hm'))
  choose x hx using hfin
  let ok := fun i n => x n i ∈ T i ∧
    ∀ m ∈ Finset.range n, eval (x n i) (rep l (P m) i) ≠ 0
  let k := fun i => Nat.findGreatest (ok i) (M i)
  let y := fun i => x (k i) i
  have hk (n : ℕ) : ∀ᶠ i in (l : Filter ι), n ≤ k i ∧ ok i (k i) := by
    filter_upwards [hm.eventually (eventually_ge_atTop n), hx n] with i hi hi'
    exact ⟨Nat.le_findGreatest (P := ok i) hi hi', Nat.findGreatest_spec (P := ok i) hi hi'⟩
  refine ⟨point l y, ⟨y, (hk 0).mono fun _ hi => hi.2.1, rfl⟩, ?_⟩
  intro n
  rw [Ne, (rep_spec l (P n)).eval_eq_zero y, ← Ultrafilter.eventually_not]
  exact (hk (n + 1)).mono fun i hi => hi.2.2 n (Finset.mem_range.mpr hi.1)

theorem avoid_countable {α : Type*} [Countable α] (hm : Tendsto M (l : Filter ι) atTop)
    (hp : (ideal l T).IsPrime)
    (P : α → MvPolynomial σ (K l)) (hn : ∀ a, P a ∉ ideal l T) :
    ∃ z ∈ points l T, ∀ a, eval z (P a) ≠ 0 := by
  obtain ⟨e, he⟩ := exists_surjective_nat (Option α)
  let Q := fun n => (e n).elim 1 P
  have hQ (n : ℕ) : Q n ∉ ideal l T := by
    unfold Q
    cases e n with
    | none => exact fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr h)
    | some a => exact hn a
  obtain ⟨z, hz, hz'⟩ := avoid_nat hm hp Q hQ
  refine ⟨z, hz, fun a => ?_⟩
  obtain ⟨n, he'⟩ := he (some a)
  simpa only [Q, he', Option.elim_some] using hz' n

theorem points_mono (hu : ∀ᶠ i in (l : Filter ι), U i ⊆ T i) :
    points l U ⊆ points l T := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, (hx.and hu).mono fun _ hi => hi.2 hi.1, rfl⟩

variable {ρ α : Type*}

private def rowPoly {F : Type*} [Field F] (j : ρ) (w : ρ → σ → F)
    (p : MvPolynomial (ρ × σ) F) : MvPolynomial σ F :=
  bind₁ (fun a => if a.1 = j then X a.2 else C (w a.1 a.2)) p

private theorem eval_rowPoly {F : Type*} [Field F] (j : ρ) (w : ρ → σ → F)
    (p : MvPolynomial (ρ × σ) F) (z : σ → F) :
    eval z (rowPoly j w p) =
      eval (Function.uncurry (fun i => if i = j then z else w i)) p := by
  change aeval z (rowPoly j w p) =
    aeval (Function.uncurry (fun i => if i = j then z else w i)) p
  rw [rowPoly, aeval_bind₁]
  congr 2
  funext a
  by_cases h : a.1 = j <;> simp [h, Function.uncurry]

theorem joint_avoid [Countable α] [Finite ρ]
    (hm : Tendsto M (l : Filter ι) atTop) (ht : Stable l M T)
    (hu : ∀ᶠ i in (l : Filter ι), U i ⊆ T i) (hl : Large l M U)
    (P : α → MvPolynomial (ρ × σ) (K l))
    (hw : ∀ a, ∃ w : ρ → σ → K l, (∀ i, w i ∈ points l T) ∧
      eval (Function.uncurry w) (P a) ≠ 0) :
    ∃ x : ρ → σ → K l, (∀ i, x i ∈ points l U) ∧
      ∀ a, eval (Function.uncurry x) (P a) ≠ 0 := by
  let := Fintype.ofFinite ρ
  have step (s : Finset ρ) : ∃ x : ρ → σ → K l,
      (∀ i ∈ s, x i ∈ points l U) ∧
      ∀ a, ∃ w : ρ → σ → K l, (∀ i, w i ∈ points l T) ∧
        (∀ i ∈ s, w i = x i) ∧ eval (Function.uncurry w) (P a) ≠ 0 := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, by simp, fun a => ?_⟩
      obtain ⟨w, h, hn⟩ := hw a
      exact ⟨w, h, by simp, hn⟩
    | @insert j s hj ih =>
      obtain ⟨x, hx, hw'⟩ := ih
      choose w hw₁ hw₂ hw₃ using hw'
      let Q := fun a => rowPoly j (w a) (P a)
      have hQ (a : α) : Q a ∉ ideal l U := by
        rw [ht U hu hl]
        intro h
        have e : eval (w a j) (Q a) = 0 := mem_vanishingIdeal_iff.mp h _ (hw₁ a j)
        have ew : (fun i => if i = j then w a j else w a i) = w a := by
          funext i
          split_ifs with h' <;> simp [h']
        unfold Q at e
        rw [eval_rowPoly, ew] at e
        exact hw₃ a e
      obtain ⟨z, hz, hn⟩ := avoid_countable hm ((ht.restrict hu hl).prime hm hl) Q hQ
      refine ⟨fun i => if i = j then z else x i, ?_, fun a => ?_⟩
      · intro i hi
        change (if i = j then z else x i) ∈ points l U
        split_ifs with e
        · exact hz
        · exact hx i ((Finset.mem_insert.mp hi).resolve_left e)
      · refine ⟨fun i => if i = j then z else w a i, ?_, ?_, ?_⟩
        · intro i
          change (if i = j then z else w a i) ∈ points l T
          split_ifs
          · exact points_mono hu hz
          · exact hw₁ a i
        · intro i hi
          change (if i = j then z else w a i) = (if i = j then z else x i)
          split_ifs with e
          · rfl
          · exact hw₂ a i ((Finset.mem_insert.mp hi).resolve_left e)
        · rw [← eval_rowPoly]
          exact hn a
  obtain ⟨x, hx, h⟩ := step Finset.univ
  refine ⟨x, fun i => hx i (Finset.mem_univ _), fun a => ?_⟩
  obtain ⟨w, _, hw', hn⟩ := h a
  have e : w = x := funext fun i => hw' i (Finset.mem_univ _)
  exact e ▸ hn

theorem joint_generic (F ρ : Type*) [Field F] [Algebra F (K l)] [Countable F]
    [Finite ρ] [Countable σ]
    (hm : Tendsto M (l : Filter ι) atTop) (ht : Stable l M T)
    (hu : ∀ᶠ i in (l : Filter ι), U i ⊆ T i) (hl : Large l M U) :
    ∃ x : ρ → σ → K l, (∀ i, x i ∈ points l U) ∧
      ∀ p : MvPolynomial (ρ × σ) F, aeval (Function.uncurry x) p = 0 ↔
        ∀ w : ρ → σ → K l, (∀ i, w i ∈ points l T) → aeval (Function.uncurry w) p = 0 := by
  let A := {p : MvPolynomial (ρ × σ) F //
    ∃ w : ρ → σ → K l, (∀ i, w i ∈ points l T) ∧ aeval (Function.uncurry w) p ≠ 0}
  let P := fun p : A => MvPolynomial.map (algebraMap F (K l)) p.val
  have he (p : A) (x : ρ → σ → K l) :
      eval (Function.uncurry x) (P p) = aeval (Function.uncurry x) p.val :=
    eval_map _ _ _
  have hw (p : A) : ∃ w : ρ → σ → K l, (∀ i, w i ∈ points l T) ∧
      eval (Function.uncurry w) (P p) ≠ 0 := by
    obtain ⟨w, h, hn⟩ := p.property
    exact ⟨w, h, (he p w).trans_ne hn⟩
  obtain ⟨x, hx, hn⟩ := joint_avoid hm ht hu hl P hw
  refine ⟨x, hx, fun p => ⟨?_, fun h => h x (fun i => points_mono hu (hx i))⟩⟩
  intro h w hwt
  by_contra hw'
  let a : A := ⟨p, w, hwt, hw'⟩
  exact hn a ((he a x).trans h)

end

end BLLarge
end

-- BLClosure
section
open MvPolynomial

namespace BLClosure

variable {σ k K : Type*} [Field k] [Field K] [Algebra k K]

theorem finite_zeros {T : Set (σ → K)}
    (h : ∀ U ⊆ T, U.Infinite → vanishingIdeal k U = vanishingIdeal k T)
    {p : MvPolynomial σ k} (hp : p ∉ vanishingIdeal k T) :
    {x ∈ T | aeval x p = 0}.Finite := by
  by_contra hi
  apply hp
  rw [← h {x ∈ T | aeval x p = 0} (fun _ hx => hx.1) hi]
  exact mem_vanishingIdeal_iff.mpr fun _ hx => hx.2

theorem prime_of_stable {T : Set (σ → K)} (hT : T.Infinite)
    (h : ∀ U ⊆ T, U.Infinite → vanishingIdeal k U = vanishingIdeal k T) :
    (vanishingIdeal k T).IsPrime := by
  constructor
  · intro ht
    obtain ⟨x, hx⟩ := hT.nonempty
    have h1 : (1 : MvPolynomial σ k) ∈ vanishingIdeal k T := by
      rw [ht]
      exact Submodule.mem_top
    have he := mem_vanishingIdeal_iff.mp h1 x hx
    rw [map_one] at he
    exact one_ne_zero he
  · intro p q hpq
    by_cases hp : p ∈ vanishingIdeal k T
    · exact Or.inl hp
    right
    have hinf := hT.sdiff (finite_zeros h hp)
    rw [← h _ Set.sdiff_subset hinf]
    apply mem_vanishingIdeal_iff.mpr
    intro x hx
    have he := mem_vanishingIdeal_iff.mp hpq x hx.1
    rw [map_mul] at he
    exact (mul_eq_zero.mp he).resolve_left fun hz => hx.2 ⟨hx.1, hz⟩

section ScalarExtension

variable {L : Type*} [Field L] [Algebra K L]

private theorem basis_expansion {ι : Type*} (b : Module.Basis ι K L)
    (p : MvPolynomial σ L) :
    ∃ (s : Finset ι) (q : ι → MvPolynomial σ K),
      (∀ i ∉ s, q i = 0) ∧
      p = ∑ i ∈ s, MvPolynomial.map (algebraMap K L) (q i) * C (b i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨(b.repr a).support, fun i => C (b.repr a i), ?_, ?_⟩
    · intro i hi
      simp only [Finsupp.notMem_support_iff.mp hi, map_zero]
    · have e := b.linearCombination_repr a
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at e
      simpa only [Algebra.smul_def, map_sum, map_mul, map_C] using
        congrArg (C : L →+* MvPolynomial σ L) e.symm
  | add p r hp hr =>
    obtain ⟨s, q, hq, ep⟩ := hp
    obtain ⟨t, u, hu, er⟩ := hr
    refine ⟨s ∪ t, fun i => q i + u i, ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_union, not_or] at hi
      simp only [hq i hi.1, hu i hi.2, add_zero]
    · rw [ep, er]
      simp only [map_add, add_mul, Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_subset Finset.subset_union_left fun i _ hi => by
          rw [hq i hi, map_zero, zero_mul]
      · exact Finset.sum_subset Finset.subset_union_right fun i _ hi => by
          rw [hu i hi, map_zero, zero_mul]
  | mul_X p j hp =>
    obtain ⟨s, q, hq, ep⟩ := hp
    refine ⟨s, fun i => q i * X j, fun i hi => by simp only [hq i hi, zero_mul], ?_⟩
    rw [ep, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_X, mul_right_comm]

variable (L) in

theorem map_vanishingIdeal (T : Set (σ → K)) :
    Ideal.map (MvPolynomial.map (σ := σ) (algebraMap K L)) (vanishingIdeal K T) =
      vanishingIdeal L ((fun x : σ → K => algebraMap K L ∘ x) '' T) := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    apply mem_vanishingIdeal_iff.mpr
    rintro _ ⟨x, hx, rfl⟩
    have h : eval x p = 0 := mem_vanishingIdeal_iff.mp hp x hx
    change eval (algebraMap K L ∘ x) (MvPolynomial.map (algebraMap K L) p) = 0
    rw [eval_map, ← eval₂_comp, h, map_zero]
  · intro p hp
    let b := Module.Free.chooseBasis K L
    obtain ⟨s, q, _, rfl⟩ := basis_expansion b p
    apply Ideal.sum_mem
    intro i hi
    apply Ideal.mul_mem_right
    apply Ideal.mem_map_of_mem
    apply mem_vanishingIdeal_iff.mpr
    intro x hx
    have he : eval (algebraMap K L ∘ x)
        (∑ j ∈ s, MvPolynomial.map (algebraMap K L) (q j) * C (b j)) = 0 :=
      mem_vanishingIdeal_iff.mp hp _ ⟨x, hx, rfl⟩
    apply (linearIndependent_iff'.mp b.linearIndependent s (fun j => eval x (q j)) _ i hi)
    simpa only [map_sum, map_mul, eval_C, eval_map, ← eval₂_comp, Algebra.smul_def] using he

variable (L) in

theorem stable_image {T : Set (σ → K)}
    (h : ∀ U ⊆ T, U.Infinite → vanishingIdeal K U = vanishingIdeal K T) :
    ∀ U ⊆ ((fun x : σ → K => algebraMap K L ∘ x) '' T), U.Infinite →
      vanishingIdeal L U =
        vanishingIdeal L ((fun x : σ → K => algebraMap K L ∘ x) '' T) := by
  intro U hU hi
  let f := fun x : σ → K => algebraMap K L ∘ x
  have he : f '' (T ∩ f ⁻¹' U) = U := by
    rw [Set.image_inter_preimage]
    exact Set.inter_eq_self_of_subset_right hU
  have hinf : (T ∩ f ⁻¹' U).Infinite := by
    apply Set.Infinite.of_image f
    rwa [he]
  rw [← he, ← map_vanishingIdeal, ← map_vanishingIdeal, h _ Set.inter_subset_left hinf]

variable (L) in

theorem prime_map_of_prime {T : Set (σ → K)} (h : (vanishingIdeal K T).IsPrime) :
    (Ideal.map (MvPolynomial.map (σ := σ) (algebraMap K L)) (vanishingIdeal K T)).IsPrime := by
  rw [map_vanishingIdeal]
  let f := fun x : σ → K => algebraMap K L ∘ x
  have hne : T.Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro he
    exact h.ne_top (by rw [he, vanishingIdeal_empty])
  constructor
  · intro ht
    obtain ⟨x, hx⟩ := hne
    have h1 : (1 : MvPolynomial σ L) ∈ vanishingIdeal L (f '' T) := by
      unfold f
      rw [ht]
      exact Submodule.mem_top
    have he := mem_vanishingIdeal_iff.mp h1 _ ⟨x, hx, rfl⟩
    rw [map_one] at he
    exact one_ne_zero he
  · intro p q hpq
    let Z := fun r : MvPolynomial σ L => {x ∈ T | aeval (f x) r = 0}
    have hle : vanishingIdeal K (Z p) ⊓ vanishingIdeal K (Z q) ≤ vanishingIdeal K T := by
      intro r hr
      apply mem_vanishingIdeal_iff.mpr
      intro x hx
      have he := mem_vanishingIdeal_iff.mp hpq _ ⟨x, hx, rfl⟩
      rw [map_mul] at he
      rcases mul_eq_zero.mp he with ha | ha
      · exact mem_vanishingIdeal_iff.mp hr.1 x ⟨hx, ha⟩
      · exact mem_vanishingIdeal_iff.mp hr.2 x ⟨hx, ha⟩
    have aux (r : MvPolynomial σ L) (hr : vanishingIdeal K (Z r) ≤ vanishingIdeal K T) :
        r ∈ vanishingIdeal L ((fun x : σ → K => algebraMap K L ∘ x) '' T) := by
      rw [← map_vanishingIdeal]
      apply Ideal.map_mono hr
      rw [map_vanishingIdeal]
      apply mem_vanishingIdeal_iff.mpr
      rintro _ ⟨x, hx, rfl⟩
      exact hx.2
    exact (h.inf_le.mp hle).imp (aux p) (aux q)

variable (L) in

theorem prime_map {T : Set (σ → K)} (hT : T.Infinite)
    (h : ∀ U ⊆ T, U.Infinite → vanishingIdeal K U = vanishingIdeal K T) :
    (Ideal.map (MvPolynomial.map (σ := σ) (algebraMap K L)) (vanishingIdeal K T)).IsPrime := by
  exact prime_map_of_prime L (prime_of_stable hT h)

open scoped TensorProduct

variable (L) in

noncomputable def tensorQuotientEquiv (I : Ideal (MvPolynomial σ K)) :
    L ⊗[K] (MvPolynomial σ K ⧸ I) ≃ₐ[L]
      MvPolynomial σ L ⧸ I.map (MvPolynomial.map (algebraMap K L)) := by
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := σ) K L
  let r : MvPolynomial σ K →+* L ⊗[K] MvPolynomial σ K :=
    Algebra.TensorProduct.includeRight.toRingHom
  have er : (e : _ →+* _).comp r = MvPolynomial.map (algebraMap K L) := by
    apply RingHom.ext
    intro p
    change MvPolynomial.algebraTensorAlgEquiv K L ((1 : L) ⊗ₜ[K] p) = _
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
  refine (Algebra.TensorProduct.tensorQuotientEquiv (R := K) L (MvPolynomial σ K) L I).trans
    (Ideal.quotientEquivAlg (I.map r) _ e ?_)
  rw [Ideal.map_map, er]

variable (L) in

theorem isDomain_tensor_of_prime {T : Set (σ → K)} (h : (vanishingIdeal K T).IsPrime) :
    IsDomain (L ⊗[K] (MvPolynomial σ K ⧸ vanishingIdeal K T)) := by
  let := prime_map_of_prime L h
  exact (tensorQuotientEquiv L (vanishingIdeal K T)).toRingEquiv.toMulEquiv.isDomain

variable (L) in

theorem isDomain_tensor {T : Set (σ → K)} (hT : T.Infinite)
    (h : ∀ U ⊆ T, U.Infinite → vanishingIdeal K U = vanishingIdeal K T) :
    IsDomain (L ⊗[K] (MvPolynomial σ K ⧸ vanishingIdeal K T)) := by
  exact isDomain_tensor_of_prime L (prime_of_stable hT h)

end ScalarExtension

section Scheme

open AlgebraicGeometry CategoryTheory

universe u

theorem geometricallyIntegral_of_tensor {F A : Type u} [Field F] [CommRing A]
    [Algebra F A] (h : ∀ (E : Type u) [Field E] [Algebra F E],
      IsDomain (TensorProduct F E A)) :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap F A))) := by
  refine ⟨geometrically_iff_of_commRing.mpr ?_⟩
  intro E _ _ Y fst snd sq
  let := h E
  exact IsIntegral.of_isIso ((pullbackSpecIso F E A).inv ≫ sq.flip.isoPullback.inv)

theorem geometricallyIntegral_of_prime {F ι : Type u} [Field F] {T : Set (ι → F)}
    (h : (vanishingIdeal F T).IsPrime) :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom
      (algebraMap F (MvPolynomial ι F ⧸ vanishingIdeal F T)))) :=
  geometricallyIntegral_of_tensor fun E _ _ => isDomain_tensor_of_prime E h

theorem geometricallyIntegral {F ι : Type u} [Field F] {T : Set (ι → F)}
    (hT : T.Infinite)
    (h : ∀ U ⊆ T, U.Infinite → vanishingIdeal F U = vanishingIdeal F T) :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom
      (algebraMap F (MvPolynomial ι F ⧸ vanishingIdeal F T)))) :=
  geometricallyIntegral_of_tensor fun E _ _ => isDomain_tensor E hT h

end Scheme

variable [Finite σ]

variable (k) in

theorem extract_over {S : Set (σ → K)} (hS : S.Infinite) :
    ∃ T ⊆ S, T.Infinite ∧ (vanishingIdeal k T).IsPrime ∧
      ∀ U ⊆ T, U.Infinite → vanishingIdeal k U = vanishingIdeal k T := by
  let C : Set (Ideal (MvPolynomial σ k)) :=
    {I | ∃ T ⊆ S, T.Infinite ∧ I = vanishingIdeal k T}
  have hC : C.Nonempty := ⟨_, S, Set.Subset.rfl, hS, rfl⟩
  obtain ⟨I, hI, hmax⟩ := (set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian (MvPolynomial σ k) (MvPolynomial σ k))) C hC
  obtain ⟨T, hTS, hT, rfl⟩ := hI
  have hs : ∀ U ⊆ T, U.Infinite → vanishingIdeal k U = vanishingIdeal k T := by
    intro U hUT hU
    have hm := hmax (vanishingIdeal k U) ⟨U, hUT.trans hTS, hU, rfl⟩
    exact (eq_of_le_of_not_lt (vanishingIdeal_anti_mono hUT) hm).symm
  exact ⟨T, hTS, hT, prime_of_stable hT hs, hs⟩

theorem extract {S : Set (σ → K)} (hS : S.Infinite) :
    ∃ T ⊆ S, T.Infinite ∧ (vanishingIdeal K T).IsPrime ∧
      ∀ U ⊆ T, U.Infinite → vanishingIdeal K U = vanishingIdeal K T :=
  extract_over K hS

end BLClosure
end

-- BLBasisPick
section
open Filter MvPolynomial BLLarge

namespace BLBasisPick

noncomputable section
open scoped Classical

variable {ι σ : Type*} {l : Ultrafilter ι} {M : ι → ℕ} {T U : ι → Finset (σ → ℚ)}

theorem points_infinite [Finite σ] (hm : Tendsto M (l : Filter ι) atTop)
    (hl : Large l M T) : (points l T).Infinite := by
  intro hf
  let := hf.fintype
  have hrep (z : ↥(points l T)) : ∃ x : ι → σ → ℚ, point l x = z.val := by
    obtain ⟨x, _, he⟩ := z.property
    exact ⟨x, he⟩
  choose f he using hrep
  let A := fun i => Finset.univ.image fun z : ↥(points l T) => f z i
  have hs : ∀ᶠ i in (l : Filter ι), T i ⊆ A i := by
    by_contra hn
    have ha : ∀ᶠ i in (l : Filter ι), ∃ x ∈ T i, x ∉ A i :=
      (Ultrafilter.eventually_not.mpr hn).mono fun _ hi => Finset.not_subset.mp hi
    let y := fun i => if h : ∃ x ∈ T i, x ∉ A i then h.choose else 0
    have hy : ∀ᶠ i in (l : Filter ι), y i ∈ T i ∧ y i ∉ A i := by
      filter_upwards [ha] with i hi
      simpa only [y, dite_eq_left hi] using hi.choose_spec
    let z : ↥(points l T) := ⟨point l y, y, hy.mono fun _ hi => hi.1, rfl⟩
    have hz : ∀ᶠ i in (l : Filter ι), ∀ j, f z i j = y i j :=
      eventually_all.mpr fun j => Germ.coe_eq.mp (congrFun (he z) j)
    obtain ⟨i, hi, hi'⟩ := (hy.and hz).exists
    exact hi.2 (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, funext hi'⟩)
  obtain ⟨d, hd⟩ := hl
  obtain ⟨i, hi, hi', hi''⟩ :=
    ((hm.eventually (eventually_gt_atTop (Fintype.card ↥(points l T) ^ d))).and (hd.and hs)).exists
  have hc : (A i).card ≤ Fintype.card ↥(points l T) :=
    Finset.card_image_le.trans (Finset.card_univ.le)
  exact hi.not_ge (hi'.trans (Nat.pow_le_pow_left ((Finset.card_le_card hi'').trans hc) d))

variable {k : Type*} [Field k] {V : Set (σ → k)}

def Dense (V : Set (σ → k)) (s : Finset σ) : Prop :=
  ∀ p : MvPolynomial (↥s) k,
    (∀ x ∈ V, eval (fun j : ↥s => x j.val) p = 0) → p = 0

def extra (s : Finset σ) (j : σ) (i : Option ↥s) : σ := i.elim j Subtype.val

theorem exists_dense_singleton [Finite σ] (hv : V.Infinite) :
    ∃ j : σ, Dense V {j} := by
  have hx : ∃ j, ((fun x : σ → k => x j) '' V).Infinite := by
    by_contra! h
    exact hv (Set.forall_finite_image_eval_iff.mp h)
  obtain ⟨j, hj⟩ := hx
  refine ⟨j, fun p hp => ?_⟩
  let a : ↥({j} : Finset σ) := ⟨j, Finset.mem_singleton_self j⟩
  apply MvPolynomial.funext_set (fun _ => (fun x : σ → k => x j) '' V) (fun _ => hj)
  intro z hz
  obtain ⟨x, hx, he⟩ := hz a (Set.mem_univ _)
  have e : (fun i : ↥({j} : Finset σ) => x i.val) = z := by
    funext i
    have hi : i = a := Subtype.ext (Finset.mem_singleton.mp i.property)
    rw [hi]
    exact he
  rw [map_zero, ← e]
  exact hp x hx

theorem exists_maximal [Finite σ] (hv : V.Infinite) :
    ∃ s : Finset σ, 0 < s.card ∧ Dense V s ∧
      ∀ j ∉ s, ¬ Dense V (insert j s) := by
  let := Fintype.ofFinite σ
  let C := Finset.univ.filter (Dense V)
  obtain ⟨j, hj⟩ := exists_dense_singleton hv
  have hc : {j} ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  obtain ⟨s, hs, hmax⟩ := C.exists_max_image Finset.card ⟨_, hc⟩
  refine ⟨s, lt_of_lt_of_le (by simp) (hmax _ hc), (Finset.mem_filter.mp hs).2, ?_⟩
  intro i hi hd
  have h := hmax (insert i s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
  rw [Finset.card_insert_of_notMem hi] at h
  omega

theorem extra_relation {s : Finset σ} {j : σ} (h : ¬ Dense V (insert j s)) :
    ∃ p : MvPolynomial (Option ↥s) k, p ≠ 0 ∧
      ∀ x ∈ V, eval (x ∘ extra s j) p = 0 := by
  unfold Dense at h
  push Not at h
  obtain ⟨p, hp, hn⟩ := h
  have he (a : ↥(insert j s : Finset σ)) : ∃ b : Option ↥s, extra s j b = a.val := by
    rcases Finset.mem_insert.mp a.property with h' | h'
    · exact ⟨none, h'.symm⟩
    · exact ⟨some ⟨a.val, h'⟩, rfl⟩
  choose f hf using he
  have hi : Function.Injective f := fun a b e => Subtype.ext <| by rw [← hf, ← hf, e]
  refine ⟨rename f p, fun hz => hn (rename_injective f hi (hz.trans (map_zero _).symm)), ?_⟩
  intro x hx
  rw [eval_rename]
  simpa only [Function.comp_def, hf] using hp x hx

theorem card_one_two {V : Set (Fin 3 → k)} {s : Finset (Fin 3)}
    (hs : 0 < s.card) (hd : Dense V s)
    (h : ∃ p : MvPolynomial (Fin 3) k, p ≠ 0 ∧ ∀ x ∈ V, eval x p = 0) :
    s.card = 1 ∨ s.card = 2 := by
  have hlt : s.card < 3 := by
    by_contra hn
    have he : s = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by simpa using le_of_not_gt hn)
    subst s
    obtain ⟨p, hp, hvan⟩ := h
    let f := fun j : Fin 3 => (⟨j, Finset.mem_univ j⟩ : ↥(Finset.univ : Finset (Fin 3)))
    have hi : Function.Injective f := fun _ _ e => congrArg Subtype.val e
    have hz : rename f p = 0 := hd _ fun x hx => by rw [eval_rename]; exact hvan x hx
    exact hp (rename_injective f hi (hz.trans (map_zero _).symm))
  omega

section Definition
variable [CharZero k] {τ : Type*}

theorem relation_over (D : IntermediateField ℚ k)
    (hd : ∀ x ∈ V, ∀ i, x i ∈ D) (a : τ → σ)
    (hr : ∃ p : MvPolynomial τ k, p ≠ 0 ∧ ∀ x ∈ V, eval (x ∘ a) p = 0) :
    ∃ p : MvPolynomial τ D, p ≠ 0 ∧ ∀ x ∈ V, aeval (x ∘ a) p = 0 := by
  let f := fun x : ↥V => fun i => (⟨x.val (a i), hd _ x.property (a i)⟩ : D)
  let W := Set.range f
  obtain ⟨p, hp, h⟩ := hr
  have hn : vanishingIdeal D W ≠ ⊥ := by
    intro e
    have hmem : p ∈ (vanishingIdeal D W).map (MvPolynomial.map (algebraMap D k)) := by
      rw [BLClosure.map_vanishingIdeal]
      apply mem_vanishingIdeal_iff.mpr
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact h x.val x.property
    rw [e, Ideal.map_bot] at hmem
    exact hp (Ideal.mem_bot.mp hmem)
  obtain ⟨q, hq, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine ⟨q, hne, fun x hx => ?_⟩
  let y := f ⟨x, hx⟩
  have hy : eval y q = 0 := mem_vanishingIdeal_iff.mp hq _ ⟨⟨x, hx⟩, rfl⟩
  change eval₂ (algebraMap D k) (algebraMap D k ∘ y) q = 0
  rw [← eval₂_comp, hy, map_zero]

def Relations (V : Set (σ → k)) (s : Finset σ) (F : IntermediateField ℚ k) : Prop :=
  ∀ j ∉ s, ∃ p : MvPolynomial (Option ↥s) F, p ≠ 0 ∧
    ∀ x ∈ V, aeval (x ∘ extra s j) p = 0

theorem countable_fg (F : IntermediateField ℚ k) (hf : F.FG) : Countable ↥F := by
  obtain ⟨t, rfl⟩ := hf
  apply Cardinal.mk_le_aleph0_iff.mp
  apply Cardinal.lift_le_aleph0.{_, 0}.mp
  refine (IntermediateField.lift_cardinalMk_adjoin_le ℚ (↑t : Set k)).trans ?_
  exact sup_le (sup_le (Cardinal.lift_le_aleph0.mpr Cardinal.mk_le_aleph0)
    (Cardinal.lift_le_aleph0.mpr Cardinal.mk_le_aleph0)) le_rfl

theorem field_of_relations [Finite σ] (D : IntermediateField ℚ k)
    (hd : ∀ x ∈ V, ∀ i, x i ∈ D) (B : Finset k) (hb : ∀ b ∈ B, b ∈ D)
    {s : Finset σ} (hs : ∀ j ∉ s, ¬ Dense V (insert j s)) :
    ∃ F : IntermediateField ℚ k, F ≤ D ∧ F.FG ∧ Countable ↥F ∧
      (∀ b ∈ B, b ∈ F) ∧ Relations V s F := by
  have hrel (j : {i // i ∉ s}) :=
    relation_over D hd (extra s j.val) (extra_relation (hs _ j.property))
  choose q hq he using hrel
  let P := fun j => MvPolynomial.map (algebraMap D k) (q j)
  let A : Set k := ↑B ∪ ⋃ j, ((P j).coeffs : Set k)
  have hf : A.Finite := B.finite_toSet.union (Set.finite_iUnion fun j => (P j).coeffs.finite_toSet)
  let F := IntermediateField.adjoin ℚ A
  have hfg : F.FG := IntermediateField.fg_adjoin_of_finite hf
  have hAF : A ⊆ (F : Set k) := IntermediateField.subset_adjoin ℚ A
  refine ⟨F, ?_, hfg, countable_fg F hfg, fun b h => hAF (Or.inl h), ?_⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro x (hx | hx)
    · exact hb x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    obtain ⟨a, _, rfl⟩ := coe_coeffs_map (algebraMap D k) (q j) hj
    exact a.property
  · intro j hj
    let u : {i // i ∉ s} := ⟨j, hj⟩
    have hr : P u ∈ Set.range (MvPolynomial.map (algebraMap F k)) := by
      apply mem_range_map_iff_coeffs_subset.mpr
      exact fun c hc => ⟨⟨c, hAF (Or.inr (Set.mem_iUnion.mpr ⟨u, hc⟩))⟩, rfl⟩
    obtain ⟨p, hp⟩ := hr
    refine ⟨p, ?_, fun x hx => ?_⟩
    · intro ep
      rw [ep, map_zero] at hp
      exact hq u (MvPolynomial.map_injective _ (algebraMap D k).injective
        (hp.symm.trans (map_zero _).symm))
    · rw [aeval_def, eval₂_eq_eval_map, hp]
      unfold P
      rw [eval_map]
      exact he u x hx

theorem Relations.algebraic {F : IntermediateField ℚ k} {s : Finset σ}
    (hr : Relations V s F) {x : σ → k} (hx : x ∈ V)
    (hz : AlgebraicIndependent F (fun a : ↥s => x a.val)) (j : σ) :
    IsAlgebraic (IntermediateField.adjoin F (Set.range fun a : ↥s => x a.val)) (x j) := by
  let z := fun a : ↥s => x a.val
  let B := IntermediateField.adjoin F (Set.range z)
  by_cases hj : j ∈ s
  · have hmem : x j ∈ B := IntermediateField.subset_adjoin _ _ ⟨⟨j, hj⟩, rfl⟩
    exact isAlgebraic_algebraMap (A := k) (⟨x j, hmem⟩ : B)
  · obtain ⟨p, hp, he⟩ := hr j hj
    have ha : IsAlgebraic (Algebra.adjoin F (Set.range z)) (x j) := by
      by_contra hn
      have h' := (hz.option_iff_transcendental (x j)).mpr hn
      apply hp
      apply h'.eq_zero_of_aeval_eq_zero
      have e : (fun o : Option ↥s => o.elim (x j) z) = x ∘ extra s j := by
        funext o
        cases o <;> rfl
      change aeval (fun o : Option ↥s => o.elim (x j) z) p = 0
      rw [e]
      exact he x hx
    exact ha.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin _ _)

end Definition

variable {ρ : Type*}

theorem Dense.product [Finite ρ] [Infinite k] {s : Finset σ} (hd : Dense V s)
    (p : MvPolynomial (↥s × ρ) k)
    (hp : ∀ x : ρ → σ → k, (∀ i, x i ∈ V) →
      eval (fun a : ↥s × ρ => x a.2 a.1.val) p = 0) : p = 0 := by
  let := Fintype.ofFinite ρ
  let Z := (fun x : σ → k => fun a : ↥s => x a.val) '' V
  have step (u : Finset ρ) : ∀ y : ρ → ↥s → k, (∀ i ∉ u, y i ∈ Z) →
      eval (fun a : ↥s × ρ => y a.2 a.1) p = 0 := by
    induction u using Finset.induction_on with
    | empty =>
      intro y hy
      have he (i : ρ) : ∃ x ∈ V, (fun a : ↥s => x a.val) = y i :=
        hy i (Finset.notMem_empty i)
      choose x hx hx' using he
      have e : (fun a : ↥s × ρ => x a.2 a.1.val) = (fun a => y a.2 a.1) :=
        funext fun a => congrFun (hx' a.2) a.1
      rw [← e]
      exact hp x hx
    | @insert j u _ ih =>
      intro y hy
      let g := fun a : ↥s × ρ => if a.2 = j then X a.1 else C (y a.2 a.1)
      have he (z : ↥s → k) : eval z (bind₁ g p) =
          eval (fun a : ↥s × ρ => (if a.2 = j then z else y a.2) a.1) p := by
        change aeval z (bind₁ g p) =
          aeval (fun a : ↥s × ρ => (if a.2 = j then z else y a.2) a.1) p
        rw [aeval_bind₁]
        congr 2
        funext a
        by_cases h : a.2 = j <;> simp [g, h]
      have hz : bind₁ g p = 0 := by
        apply hd
        intro x hx
        rw [he]
        apply ih (fun i => if i = j then (fun a : ↥s => x a.val) else y i)
        intro i hi
        change (if i = j then (fun a : ↥s => x a.val) else y i) ∈ Z
        split_ifs with h
        · exact ⟨x, hx, rfl⟩
        · exact hy i (by simp [h, hi])
      have e := he (y j)
      have e' : (fun a : ↥s × ρ => (if a.2 = j then y j else y a.2) a.1) =
          (fun a => y a.2 a.1) := by
        funext a
        split_ifs with h <;> simp [h]
      rw [hz, map_zero, e'] at e
      exact e.symm
  apply MvPolynomial.funext
  intro a
  rw [map_zero]
  exact step Finset.univ (fun i j => a (j, i)) (by simp)

def Law (F : Type*) [Field F] [Algebra F k] (V : Set (σ → k)) (x : σ → k) : Prop :=
  ∀ p : MvPolynomial σ F, aeval x p = 0 ↔ ∀ y ∈ V, aeval y p = 0

theorem Law.restrict [CharZero k] {F₀ F : IntermediateField ℚ k}
    (h : F₀ ≤ F) {x : σ → k} (hx : Law F V x) : Law F₀ V x := by
  intro p
  let q := MvPolynomial.map (IntermediateField.inclusion h).toRingHom p
  have e (y : σ → k) : aeval y q = aeval y p := by
    unfold q
    rw [aeval_def, eval₂_map]
    rfl
  simp_rw [← e]
  exact hx q

theorem Law.independent {F : Type*} [Field F] [Algebra F k]
    {s : Finset σ} (hd : Dense V s) {x : σ → k} (hx : Law F V x) :
    AlgebraicIndependent F (fun j : ↥s => x j.val) := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  have h : aeval x (rename Subtype.val p) = 0 := by rw [aeval_rename]; exact hp
  apply MvPolynomial.map_injective (algebraMap F k) (algebraMap F k).injective
  rw [map_zero]
  apply hd
  intro y hy
  have h' := (hx _).mp h y hy
  rw [aeval_rename] at h'
  rw [eval_map]
  exact h'

theorem sample (F ρ : Type*) [Field F] [Algebra F (K l)] [Countable F]
    [Finite ρ] [Countable σ] (hm : Tendsto M (l : Filter ι) atTop)
    (ht : Stable l M T) (hu : ∀ᶠ i in (l : Filter ι), U i ⊆ T i) (hl : Large l M U)
    {s : Finset σ} (hd : Dense (points l T) s) :
    ∃ x : ρ → σ → K l, (∀ i, x i ∈ points l U) ∧
      AlgebraicIndependent F (fun a : ↥s × ρ => x a.2 a.1.val) ∧
      ∀ i, Law F (points l T) (x i) := by
  obtain ⟨x, hx, hg⟩ := joint_generic F ρ hm ht hu hl
  refine ⟨x, hx, ?_, ?_⟩
  · apply algebraicIndependent_iff.mpr
    intro p hp
    let f := fun a : ↥s × ρ => (a.2, a.1.val)
    have hz : aeval (Function.uncurry x) (rename f p) = 0 := by
      rw [aeval_rename]
      exact hp
    apply MvPolynomial.map_injective (algebraMap F (K l)) (algebraMap F (K l)).injective
    rw [map_zero]
    apply hd.product
    intro w hw
    have h := (hg _).mp hz w hw
    rw [aeval_rename] at h
    rw [eval_map]
    exact h
  · intro i p
    constructor
    · intro h y hy
      have hz : aeval (Function.uncurry x) (rename (Prod.mk i) p) = 0 := by
        rw [aeval_rename]
        exact h
      have h' := (hg _).mp hz (fun _ => y) (fun _ => hy)
      rw [aeval_rename] at h'
      exact h'
    · exact fun h => h _ (points_mono hu (hx i))

theorem sample_over (ρ : Type*) [Finite ρ] [Countable σ]
    {F₀ F : IntermediateField ℚ (K l)} [Countable ↥F] (hf : F₀ ≤ F)
    (hm : Tendsto M (l : Filter ι) atTop)
    (ht : Stable l M T) (hu : ∀ᶠ i in (l : Filter ι), U i ⊆ T i) (hl : Large l M U)
    {s : Finset σ} (hd : Dense (points l T) s) (hr : Relations (points l T) s F₀) :
    ∃ x : ρ → σ → K l, (∀ i, x i ∈ points l U) ∧
      AlgebraicIndependent F (fun a : ↥s × ρ => x a.2 a.1.val) ∧
      ∀ i, Law F (points l T) (x i) ∧ Law F₀ (points l T) (x i) ∧
        ∀ j, IsAlgebraic (IntermediateField.adjoin F₀
          (Set.range fun a : ↥s => x i a.val)) (x i j) := by
  obtain ⟨x, hx, hi, hw⟩ := sample F ρ hm ht hu hl hd
  refine ⟨x, hx, hi, fun i => ?_⟩
  have hrow := Law.restrict hf (hw i)
  exact ⟨hw i, hrow, hr.algebraic (points_mono hu (hx i)) (Law.independent hd hrow)⟩

theorem mixed_relation [Infinite k] (P : Polynomial k) (hp : 0 < P.natDegree)
    (n : k) {V : Set (Fin 3 → k)}
    (h : ∀ x ∈ V, P.eval (x 0) + P.eval (x 1) - P.eval (x 2) = n) :
    ∃ p : MvPolynomial (Fin 3) k, p ≠ 0 ∧ ∀ x ∈ V, eval x p = 0 := by
  let f := fun i : Fin 3 => P.eval₂ C (X i : MvPolynomial (Fin 3) k)
  have he (x : Fin 3 → k) (i : Fin 3) : eval x (f i) = P.eval (x i) := by
    have e : (eval x).comp C = RingHom.id k := RingHom.ext (fun _ => eval_C _)
    unfold f
    rw [Polynomial.hom_eval₂, eval_X, e, Polynomial.eval₂_id]
  refine ⟨f 0 + f 1 - f 2 - C n, ?_, ?_⟩
  · intro e
    have hn : P = Polynomial.C n := by
      apply Polynomial.funext
      intro a
      have ha := congrArg (eval (fun _ => a)) e
      simpa only [map_sub, map_add, he, eval_C, map_zero, add_sub_cancel_right,
        sub_eq_zero, Polynomial.eval_C] using ha
    rw [hn, Polynomial.natDegree_C] at hp
    exact (lt_irrefl _) hp
  · intro x hx
    rw [map_sub, map_sub, map_add, he, he, he, eval_C, h x hx, sub_self]

theorem basis_three {T : ι → Finset (Fin 3 → ℚ)}
    (hm : Tendsto M (l : Filter ι) atTop) (hl : Large l M T)
    (D : IntermediateField ℚ (K l)) (hd : ∀ x ∈ points l T, ∀ i, x i ∈ D)
    (B : Finset (K l)) (hb : ∀ b ∈ B, b ∈ D)
    (h : ∃ p : MvPolynomial (Fin 3) (K l), p ≠ 0 ∧ ∀ x ∈ points l T, eval x p = 0) :
    ∃ (s : Finset (Fin 3)) (F₀ : IntermediateField ℚ (K l)),
      (s.card = 1 ∨ s.card = 2) ∧ Dense (points l T) s ∧
      F₀ ≤ D ∧ F₀.FG ∧ Countable ↥F₀ ∧ (∀ b ∈ B, b ∈ F₀) ∧
      Relations (points l T) s F₀ := by
  obtain ⟨s, hs, hx, hm'⟩ := exists_maximal (points_infinite hm hl)
  obtain ⟨F₀, hF, hfg, hc, hB, hr⟩ := field_of_relations D hd B hb hm'
  exact ⟨s, F₀, card_one_two hs hx h, hx, hF, hfg, hc, hB, hr⟩

end

end BLBasisPick
end

-- BLRowsFrame
section
namespace BLRowsFrame

noncomputable section
open scoped Classical

variable {K I J ρ σ : Type*} [Field K] [CharZero K]

theorem finite_basis {F : IntermediateField ℚ K} (h : F.FG) :
    ∃ s : Finset F, IsTranscendenceBasis ℚ ((↑) : ↥s → F) := by
  let : Algebra.EssFiniteType ℚ F := IntermediateField.essFiniteType_iff.mpr h
  exact exists_finset_isTranscendenceBasis ℚ F

theorem enlarge {F₀ F : IntermediateField ℚ K} (hf : F₀ ≤ F)
    {A B : Set K} (hab : A ⊆ B) {z : K}
    (hz : IsAlgebraic (IntermediateField.adjoin F₀ A) z) :
    IsAlgebraic (IntermediateField.adjoin F B) z := by
  let L := (IntermediateField.adjoin F₀ A).restrictScalars ℚ
  let L' := (IntermediateField.adjoin F B).restrictScalars ℚ
  have hle : L ≤ L' := by
    unfold L L'
    rw [IntermediateField.restrictScalars_adjoin_eq_sup,
      IntermediateField.restrictScalars_adjoin_eq_sup]
    exact sup_le_sup hf (IntermediateField.adjoin.mono _ _ _ hab)
  exact IsAlgebraic.tower_top_of_subalgebra_le
    (A := L.toSubalgebra) (B := L'.toSubalgebra) hle hz

omit [CharZero K] in

theorem relative_basis {F : Type*} [Field F] [Algebra F K] (L : IntermediateField F K)
    (z : J → L) (hi : AlgebraicIndependent F (L.val ∘ z))
    (ha : ∀ a : L, IsAlgebraic (IntermediateField.adjoin F (Set.range (L.val ∘ z))) (L.val a)) :
    IsTranscendenceBasis F z := by
  have hz : AlgebraicIndependent F z := AlgebraicIndependent.of_comp L.val hi
  apply hz.isTranscendenceBasis_iff_isAlgebraic.mpr
  constructor
  intro a
  by_contra h
  have hopt := (hz.option_iff_transcendental a).mpr h
  have he : L.val ∘ (fun o : Option J => o.elim a z) =
      (fun o : Option J => o.elim (L.val a) (L.val ∘ z)) := by
    funext o
    cases o <;> rfl
  have h' := hopt.map' (f := L.val) L.val.injective
  rw [he] at h'
  exact (hi.option_iff_transcendental _).mp h' (IntermediateField.isAlgebraic_adjoin_iff.mp (ha a))

structure Frame (F : IntermediateField ℚ K) (t₀ : I → F) (x : ρ → σ → K) (j : J → σ) where
  E : IntermediateField ℚ K
  hf : F ≤ E
  y : ρ → σ → E
  coe_y : ∀ r i, (y r i : K) = x r i
  t : I ⊕ (J × ρ) → E
  inl : ∀ i, t (.inl i) = IntermediateField.inclusion hf (t₀ i)
  inr : ∀ a, t (.inr a) = y a.2 (j a.1)
  basis : IsTranscendenceBasis ℚ t
  fg : E.FG
  countable : Countable ↥E
  gen : E = F ⊔ IntermediateField.adjoin ℚ (Set.range (Function.uncurry x))

variable {F₀ F D : IntermediateField ℚ K} {x : ρ → σ → K} {j : J → σ} {t₀ : I → F}

theorem Frame.le (A : Frame F t₀ x j) (hF : F ≤ D) (hx : ∀ r i, x r i ∈ D) :
    A.E ≤ D := by
  rw [A.gen]
  apply sup_le hF
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨a, rfl⟩
  exact hx a.1 a.2

theorem build [Finite σ] [Finite ρ] (hF : F.FG) (hf : F₀ ≤ F)
    (hb : IsTranscendenceBasis ℚ t₀)
    (hi : AlgebraicIndependent F (fun a : J × ρ => x a.2 (j a.1)))
    (ha : ∀ r i, IsAlgebraic
      (IntermediateField.adjoin F₀ (Set.range fun b : J => x r (j b))) (x r i)) :
    Nonempty (Frame F t₀ x j) := by
  let R := Set.range (Function.uncurry x)
  let L := IntermediateField.adjoin F R
  let E := L.restrictScalars ℚ
  have he : E = F ⊔ IntermediateField.adjoin ℚ R :=
    IntermediateField.restrictScalars_adjoin_eq_sup _ _ _
  have heF : F ≤ E := he.symm ▸ le_sup_left
  have hfg : E.FG := he.symm ▸ IntermediateField.fg_sup hF
    (IntermediateField.fg_adjoin_of_finite (Set.finite_range _))
  let y := fun r i => (⟨x r i, IntermediateField.subset_adjoin F R
    ⟨(r, i), rfl⟩⟩ : L)
  let z := fun a : J × ρ => y a.2 (j a.1)
  let Z := Set.range (L.val ∘ z)
  let B := IntermediateField.adjoin F Z
  have hle : L ≤ (algebraicClosure B K).restrictScalars F := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨r, i⟩, rfl⟩
    apply mem_algebraicClosure_iff.mpr
    refine enlarge hf ?_ (ha r i)
    rintro _ ⟨b, rfl⟩
    exact ⟨(b, r), rfl⟩
  have hz : IsTranscendenceBasis F z :=
    relative_basis L z hi fun a => mem_algebraicClosure_iff.mp (hle a.property)
  let t := Sum.elim (algebraMap F L ∘ t₀) z
  have ht : IsTranscendenceBasis ℚ t := by
    have ht' := (hb.sumElim_comp hz).comp_equiv (Equiv.sumComm I (J × ρ))
    have e : Sum.elim z (algebraMap F L ∘ t₀) ∘ (Equiv.sumComm I (J × ρ)) = t := by
      funext a
      cases a <;> rfl
    rw [e] at ht'
    exact ht'
  exact ⟨⟨E, heF, y, fun _ _ => rfl, t, fun _ => rfl, fun _ => rfl,
    ht, hfg, BLBasisPick.countable_fg E hfg, he⟩⟩

end

end BLRowsFrame
end

-- BLRowPlace
section
noncomputable section
namespace BLRowPlace
open MvPolynomial BLRowField BLBasisPick BLRowsFrame
variable {K σ J I ρ : Type} [Field K] [CharZero K]
  {F₀ F : IntermediateField ℚ K} {x : σ → K} {j : J → σ}
  {V : Set (σ → K)} {y : ρ → σ → K} {t₀ : I → F}

theorem basis (hi : AlgebraicIndependent F₀ (x ∘ j))
    (ha : ∀ i, IsAlgebraic (IntermediateField.adjoin F₀
      (Set.range (x ∘ j))) (x i)) :
    IsTranscendenceBasis F₀ (coord F₀ x ∘ j) := by
  let B := IntermediateField.adjoin F₀ (Set.range (x ∘ j))
  have hle : H F₀ x ≤ (algebraicClosure B K).restrictScalars F₀ := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact mem_algebraicClosure_iff.mpr (ha i)
  exact relative_basis (H F₀ x) _ hi fun a =>
    mem_algebraicClosure_iff.mp (hle a.property)

theorem place (A : Frame F t₀ y j) (hle : F₀ ≤ F) (r : ρ)
    (hx : Law F₀ V x) (hy : Law F₀ V (y r)) :
    ∃ φ : H F₀ x →+* A.E,
      (∀ i, φ (coord F₀ x i) = A.y r i) ∧
      (∀ a : F₀, φ (algebraMap F₀ (H F₀ x) a) =
        IntermediateField.inclusion A.hf (IntermediateField.inclusion hle a)) ∧
      (∀ (f : H F₀ x) (P Q : MvPolynomial σ F₀),
        f = aeval (coord F₀ x) P / aeval (coord F₀ x) Q →
        (φ f : K) = aeval (y r) P / aeval (y r) Q) := by
  obtain ⟨ψ,he⟩ := embedding (x:=x) (y:=y r) (F:=↥F₀)
    (fun p => (hx p).trans (hy p).symm)
  have inA : ∀ u : H F₀ x, ψ u ∈ A.E := by
    intro u
    by_cases hn : u = 0
    · rw [hn,map_zero]; exact A.E.zero_mem
    obtain ⟨P,Q,_,_,h⟩ := represent x u hn
    rw [substitute ψ he h]
    have hh (p : MvPolynomial σ F₀) : aeval (y r) p ∈ A.E := by
      induction p using MvPolynomial.induction_on with
      | C c =>
        rw [aeval_C]
        exact A.hf (hle c.property)
      | add p q hp hq => rw [map_add]; exact A.E.add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul,aeval_X]
        exact A.E.mul_mem hp ((A.coe_y r i) ▸ (A.y r i).property)
    exact A.E.div_mem (hh P) (hh Q)
  let φ : H F₀ x →+* A.E := ψ.toRingHom.codRestrict A.E inA
  refine ⟨φ,fun i => Subtype.ext ?_,fun a => Subtype.ext ?_,fun f P Q h => substitute ψ he h⟩
  · exact (he i).trans (A.coe_y r i).symm
  · exact ψ.commutes a

end BLRowPlace
end
end

-- BLHeightField
section
namespace BLHeight

open Filter

def Within (B : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ B ∧ q.den ≤ B

namespace Within
variable {B C : ℕ} {q r : ℚ}

theorem mono (hq : Within B q) (h : B ≤ C) : Within C q :=
  ⟨hq.1.trans h, hq.2.trans h⟩

theorem mul (hq : Within B q) (hr : Within C r) : Within (B * C) (q * r) := by
  constructor
  · rw [Rat.num_mul]
    apply (Int.natAbs_ediv_le_natAbs _ _).trans
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hq.1 hr.1
  · rw [Rat.den_mul]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul hq.2 hr.2)

theorem add (hq : Within B q) (hr : Within C r) :
    Within (B * C * 2) (q + r) := by
  constructor
  · rw [Rat.num_add, mul_two]
    apply (Int.natAbs_ediv_le_natAbs _ _).trans
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
      Nat.mul_comm r.num.natAbs]
    exact Nat.add_le_add (Nat.mul_le_mul hq.1 hr.2) (Nat.mul_le_mul hq.2 hr.1)
  · rw [Rat.den_add]
    exact (Nat.div_le_self _ _).trans ((Nat.mul_le_mul hq.2 hr.2).trans
      (Nat.le_mul_of_pos_right _ (by decide)))

theorem inv (hq : Within B q) : Within B q⁻¹ := by
  constructor
  · rw [Rat.num_inv, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_sign]
    split
    · simp
    · simpa using hq.2
  · rw [Rat.den_inv]
    split
    · exact (Nat.pos_of_ne_zero (Rat.den_nz _)).trans_le hq.2
    · exact hq.1

theorem neg (hq : Within B q) : Within B (-q) := by
  simpa [Within] using hq

end Within

variable {ι : Type*} {l : Filter ι} {M : ι → ℕ}

def Bounded (l : Filter ι) (M : ι → ℕ) (x : ι → ℚ) : Prop :=
  ∃ d : ℕ, ∀ᶠ i in l, Within (M i ^ d) (x i)

namespace Bounded
variable {x y : ι → ℚ}

theorem const (hM : Tendsto M l atTop) (a : ℚ) : Bounded l M (fun _ => a) := by
  refine ⟨1, ?_⟩
  filter_upwards [hM.eventually_ge_atTop a.num.natAbs, hM.eventually_ge_atTop a.den]
    with i hn hd
  rw [pow_one]
  exact ⟨hn, hd⟩

theorem congr (hx : Bounded l M x) (he : x =ᶠ[l] y) : Bounded l M y := by
  obtain ⟨d, hd⟩ := hx
  exact ⟨d, (hd.and he).mono fun _ h => h.2 ▸ h.1⟩

theorem add (hM : Tendsto M l atTop) (hx : Bounded l M x) (hy : Bounded l M y) :
    Bounded l M (fun i => x i + y i) := by
  obtain ⟨d, hd⟩ := hx
  obtain ⟨e, he⟩ := hy
  refine ⟨d + e + 1, ?_⟩
  filter_upwards [hd, he, hM.eventually_ge_atTop 2] with i hi hj h
  rw [pow_succ, pow_add]
  exact (hi.add hj).mono (Nat.mul_le_mul_left _ h)

theorem mul (hx : Bounded l M x) (hy : Bounded l M y) :
    Bounded l M (fun i => x i * y i) := by
  obtain ⟨d, hd⟩ := hx
  obtain ⟨e, he⟩ := hy
  refine ⟨d + e, ?_⟩
  filter_upwards [hd, he] with i hi hj
  rw [pow_add]
  exact hi.mul hj

theorem inv (hx : Bounded l M x) : Bounded l M (fun i => (x i)⁻¹) := by
  obtain ⟨d, hd⟩ := hx
  exact ⟨d, hd.mono fun _ h => h.inv⟩

theorem div (hx : Bounded l M x) (hy : Bounded l M y) :
    Bounded l M (fun i => x i / y i) := by
  simp only [div_eq_mul_inv]
  exact hx.mul hy.inv

theorem neg (hx : Bounded l M x) : Bounded l M (fun i => -x i) := by
  obtain ⟨d, hd⟩ := hx
  exact ⟨d, hd.mono fun _ h => h.neg⟩

theorem int {a : ι → ℤ} (hM : Tendsto M l atTop) {d : ℕ}
    (ha : ∀ᶠ i in l, (a i).natAbs ≤ M i ^ d) : Bounded l M (fun i => a i) := by
  refine ⟨d, ?_⟩
  filter_upwards [ha, hM.eventually_ge_atTop 1] with i h hi
  simpa [Within] using And.intro h (Nat.one_le_pow d _ hi)

end Bounded

abbrev K (u : Ultrafilter ι) := Germ (u : Filter ι) ℚ

variable {u : Ultrafilter ι}

noncomputable def growthField (hM : Tendsto M (u : Filter ι) atTop) :
    IntermediateField ℚ (K u) := {
  carrier := {x | ∃ a : ι → ℚ, Germ.ofFun a = x ∧ Bounded (u : Filter ι) M a}
  zero_mem' := ⟨fun _ => 0, rfl, Bounded.const hM 0⟩
  one_mem' := ⟨fun _ => 1, rfl, Bounded.const hM 1⟩, add_mem' := by
    rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    exact ⟨fun i => a i + b i, rfl, ha.add hM hb⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    exact ⟨fun i => a i * b i, rfl, ha.mul hb⟩
  inv_mem' := by
    rintro _ ⟨a, rfl, ha⟩
    exact ⟨fun i => (a i)⁻¹, rfl, ha.inv⟩
  algebraMap_mem' := by
    intro q
    refine ⟨fun _ => q, ?_, Bounded.const hM q⟩
    let φ := (Germ.coeRingHom (u : Filter ι)).comp (algebraMap ℚ (ι → ℚ))
    exact DFunLike.congr_fun (RingHom.ext_rat φ (algebraMap ℚ (K u))) q
}

theorem mem_growthField_iff (hM : Tendsto M (u : Filter ι) atTop) (a : ι → ℚ) :
    Germ.ofFun a ∈ growthField hM ↔ Bounded (u : Filter ι) M a := by
  constructor
  · rintro ⟨b, he, hb⟩
    exact hb.congr (Germ.coe_eq.mp he)
  · exact fun h => ⟨a, rfl, h⟩

theorem adjoin_le (hM : Tendsto M (u : Filter ι) atTop)
    {τ : Type*} (a : τ → ι → ℚ) (ha : ∀ j, Bounded (u : Filter ι) M (a j)) :
    IntermediateField.adjoin ℚ (Set.range fun j => (Germ.ofFun (a j) : K u)) ≤
      growthField hM := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨j, rfl⟩
  exact (mem_growthField_iff hM _).mpr (ha j)

theorem bounded_adjoin (hM : Tendsto M (u : Filter ι) atTop)
    {τ : Type*} (a : τ → ι → ℚ) (ha : ∀ j, Bounded (u : Filter ι) M (a j))
    {b : ι → ℚ} (hb : Germ.ofFun b ∈ IntermediateField.adjoin ℚ
      (Set.range fun j => (Germ.ofFun (a j) : K u))) :
    Bounded (u : Filter ι) M b :=
  (mem_growthField_iff hM _).mp (adjoin_le hM a ha hb)

end BLHeight
end

-- BLHeightLocal
section
namespace BLHeight

open Filter MvPolynomial

variable {ι α σ : Type*} {u : Ultrafilter ι} {M : ι → ℕ}
    {S : ι → Finset α} {f g : ι → α → ℚ}

def Uniform (u : Ultrafilter ι) (M : ι → ℕ) (S : ι → Finset α)
    (f : ι → α → ℚ) : Prop :=
  ∃ d : ℕ, ∀ᶠ i in (u : Filter ι), ∀ x ∈ S i, Within (M i ^ d) (f i x)

theorem Uniform.along (hf : Uniform u M S f) {x : ι → α}
    (hx : ∀ᶠ i in (u : Filter ι), x i ∈ S i) :
    Bounded (u : Filter ι) M (fun i => f i (x i)) := by
  obtain ⟨d, hd⟩ := hf
  exact ⟨d, (hd.and hx).mono fun _ h => h.1 _ h.2⟩

theorem uniform_iff : Uniform u M S f ↔
    ∀ x : ι → α, (∀ᶠ i in (u : Filter ι), x i ∈ S i) →
      Bounded (u : Filter ι) M (fun i => f i (x i)) := by
  refine ⟨fun h _ hx => h.along hx, ?_⟩
  intro h
  rcases u.em (fun i => (S i).Nonempty) with hs | hs
  · obtain ⟨i₀, x₀, _⟩ := hs.exists
    let w (i : ι) (x : α) := max (f i x).num.natAbs (f i x).den
    have he (i : ι) : ∃ x, (S i).Nonempty → x ∈ S i ∧ ∀ y ∈ S i, w i y ≤ w i x := by
      by_cases hi : (S i).Nonempty
      · obtain ⟨x, h₁, h₂⟩ := (S i).exists_max_image (w i) hi
        exact ⟨x, fun _ => ⟨h₁, h₂⟩⟩
      · exact ⟨x₀, fun h' => (hi h').elim⟩
    choose x hx using he
    obtain ⟨d, hd⟩ := h x (hs.mono fun i hi => (hx i hi).1)
    refine ⟨d, ?_⟩
    filter_upwards [hs, hd] with i hi hdi
    intro y hy
    exact max_le_iff.mp (((hx i hi).2 y hy).trans (max_le hdi.1 hdi.2))
  · refine ⟨0, ?_⟩
    filter_upwards [hs] with i hi
    exact fun x hx => (hi ⟨x, hx⟩).elim

theorem uniform_iff_germ (hM : Tendsto M (u : Filter ι) atTop) :
    Uniform u M S f ↔ ∀ x : ι → α, (∀ᶠ i in (u : Filter ι), x i ∈ S i) →
      Germ.ofFun (fun i => f i (x i)) ∈ growthField hM := by
  simp only [uniform_iff, mem_growthField_iff]

theorem Uniform.div (hf : Uniform u M S f) (hg : Uniform u M S g) :
    Uniform u M S (fun i x => f i x / g i x) :=
  uniform_iff.mpr fun _ hx => (hf.along hx).div (hg.along hx)

def arrayRing (hM : Tendsto M (u : Filter ι) atTop) (S : ι → Finset α) :
    Subring (ι → α → ℚ) := {
  carrier := {f | Uniform u M S f}
  zero_mem' := uniform_iff.mpr fun _ _ => Bounded.const hM 0
  one_mem' := uniform_iff.mpr fun _ _ => Bounded.const hM 1, add_mem' := by
    intro a b ha hb
    exact uniform_iff.mpr fun _ hx => Bounded.add hM
      ((uniform_iff.mp ha) _ hx) ((uniform_iff.mp hb) _ hx)
  mul_mem' := by
    intro a b ha hb
    exact uniform_iff.mpr fun _ hx => ((uniform_iff.mp ha) _ hx).mul
      ((uniform_iff.mp hb) _ hx)
  neg_mem' := by
    intro a ha
    exact uniform_iff.mpr fun _ hx => ((uniform_iff.mp ha) _ hx).neg
}

theorem arrayRing_inv {hM : Tendsto M (u : Filter ι) atTop}
    (hf : f ∈ arrayRing hM S) : f⁻¹ ∈ arrayRing hM S :=
  uniform_iff.mpr fun _ hx => ((uniform_iff.mp hf) _ hx).inv

theorem eval_mem (hM : Tendsto M (u : Filter ι) atTop) (p : MvPolynomial σ (K u))
    (hc : ∀ d ∈ p.support, p.coeff d ∈ growthField hM)
    (v : σ → K u) (hv : ∀ j, v j ∈ growthField hM) :
    eval v p ∈ growthField hM := by
  rw [eval_eq]
  apply (growthField hM).sum_mem
  intro d hd
  exact (growthField hM).mul_mem (hc d hd)
    ((growthField hM).prod_mem fun i _ => pow_mem (hv i) _)

noncomputable def row (u : Ultrafilter ι) (v : ι → α → σ → ℚ) (x : ι → α) :
    σ → K u := fun j => Germ.ofFun fun i => v i (x i) j

theorem uniform_rational (hM : Tendsto M (u : Filter ι) atTop)
    (v : ι → α → σ → ℚ) (hv : ∀ j, Uniform u M S (fun i x => v i x j))
    (p q : MvPolynomial σ (K u))
    (hp : ∀ d ∈ p.support, p.coeff d ∈ growthField hM)
    (hq : ∀ d ∈ q.support, q.coeff d ∈ growthField hM)
    (he : ∀ x : ι → α, (∀ᶠ i in (u : Filter ι), x i ∈ S i) →
      Germ.ofFun (fun i => f i (x i)) = eval (row u v x) p / eval (row u v x) q) :
    Uniform u M S f := by
  apply (uniform_iff_germ hM).mpr
  intro x hx
  have hrow (j) : row u v x j ∈ growthField hM :=
    (uniform_iff_germ hM).mp (hv j) x hx
  rw [he x hx]
  exact (growthField hM).div_mem (eval_mem hM p hp _ hrow) (eval_mem hM q hq _ hrow)

theorem uniform_aeval_div (hM : Tendsto M (u : Filter ι) atTop)
    (v : ι → α → σ → ℚ) (hv : ∀ j, Uniform u M S (fun i x => v i x j))
    {E : IntermediateField ℚ (K u)} (hE : E ≤ growthField hM)
    (p q : MvPolynomial σ E)
    (he : ∀ x : ι → α, (∀ᶠ i in (u : Filter ι), x i ∈ S i) →
      Germ.ofFun (fun i => f i (x i)) = aeval (row u v x) p / aeval (row u v x) q) :
    Uniform u M S f := by
  apply (uniform_iff_germ hM).mpr
  intro x hx
  have hrow (j) : row u v x j ∈ growthField hM :=
    (uniform_iff_germ hM).mp (hv j) x hx
  have hm (r : MvPolynomial σ E) : aeval (row u v x) r ∈ growthField hM := by
    induction r using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C]
      exact hE a.property
    | add a b ha hb => rw [map_add]; exact (growthField hM).add_mem ha hb
    | mul_X a j ha => rw [map_mul, aeval_X]; exact (growthField hM).mul_mem ha (hrow j)
  rw [he x hx]
  exact (growthField hM).div_mem (hm p) (hm q)

end BLHeight
end

-- BLGerm
section
open Filter MvPolynomial

namespace BLGerm

variable {ι σ : Type*}

theorem eval_germ (l : Ultrafilter ι) (a : ι → σ → ℚ) (p : MvPolynomial σ ℚ) :
    aeval (fun j => Germ.ofFun (l := (l : Filter ι)) (fun i => a i j)) p =
      Germ.ofFun (fun i => eval (a i) p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [aeval_C, eval_C]
    let f : ℚ →+* Germ (l : Filter ι) ℚ :=
      (Germ.coeRingHom (l : Filter ι)).comp (algebraMap ℚ (ι → ℚ))
    exact DFunLike.congr_fun (RingHom.ext_rat (algebraMap ℚ _) f) r
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    rfl
  | mul_X p j hp =>
    simp only [map_mul, hp, aeval_X, eval_X]
    rfl

theorem eval_germ_eq_zero (l : Ultrafilter ι) (a : ι → σ → ℚ) (p : MvPolynomial σ ℚ) :
    aeval (fun j => Germ.ofFun (l := (l : Filter ι)) (fun i => a i j)) p = 0 ↔
      ∀ᶠ i in (l : Filter ι), eval (a i) p = 0 := by
  rw [eval_germ]
  exact Germ.coe_eq (l := (l : Filter ι)) (f := fun i => eval (a i) p) (g := fun _ => 0)

theorem eval_germ_ne_zero (l : Ultrafilter ι) (a : ι → σ → ℚ) (p : MvPolynomial σ ℚ) :
    aeval (fun j => Germ.ofFun (l := (l : Filter ι)) (fun i => a i j)) p ≠ 0 ↔
      ∀ᶠ i in (l : Filter ι), eval (a i) p ≠ 0 := by
  simp only [Ne, eval_germ_eq_zero, Ultrafilter.eventually_not]

theorem representatives (l : Ultrafilter ι) (a : σ → Germ (l : Filter ι) ℚ) :
    ∃ b : ι → σ → ℚ, (fun j => Germ.ofFun (l := (l : Filter ι)) (fun i => b i j)) = a := by
  have h (j : σ) : ∃ f : ι → ℚ, Germ.ofFun f = a j :=
    Germ.inductionOn (a j) (fun f => ⟨f, rfl⟩)
  choose f hf using h
  exact ⟨fun i j => f j i, funext hf⟩

theorem descend_many (l : Ultrafilter ι) (a : σ → Germ (l : Filter ι) ℚ)
    (S T : Finset (MvPolynomial σ ℚ))
    (heq : ∀ p ∈ S, aeval a p = 0) (hne : ∀ p ∈ T, aeval a p ≠ 0) :
    ∃ x : σ → ℚ, (∀ p ∈ S, eval x p = 0) ∧ (∀ p ∈ T, eval x p ≠ 0) := by
  obtain ⟨b, rfl⟩ := representatives l a
  have hS : ∀ᶠ i in (l : Filter ι), ∀ p ∈ S, eval (b i) p = 0 :=
    (eventually_all_finset S).mpr fun p hp => (eval_germ_eq_zero l b p).mp (heq p hp)
  have hT : ∀ᶠ i in (l : Filter ι), ∀ p ∈ T, eval (b i) p ≠ 0 :=
    (eventually_all_finset T).mpr fun p hp => (eval_germ_ne_zero l b p).mp (hne p hp)
  obtain ⟨i, hi⟩ := (hS.and hT).exists
  exact ⟨b i, hi⟩

theorem descend (l : Ultrafilter ι) (a : σ → Germ (l : Filter ι) ℚ)
    (S : Finset (MvPolynomial σ ℚ)) (g : MvPolynomial σ ℚ)
    (heq : ∀ p ∈ S, aeval a p = 0) (hne : aeval a g ≠ 0) :
    ∃ x : σ → ℚ, (∀ p ∈ S, eval x p = 0) ∧ eval x g ≠ 0 := by
  classical
  simpa only [Finset.mem_singleton, forall_eq] using
    descend_many l a S {g} heq (by simpa only [Finset.mem_singleton, forall_eq] using hne)

end BLGerm
end

-- BLRowsStable
section
namespace BLRowsStable

open Filter MvPolynomial BLLarge BLBasisPick
open BLPower (Stage Coord Rows)

noncomputable section
open scoped Classical

variable {P : Polynomial ℤ} {d : ℕ} {l : Ultrafilter Stage}
    {M : Stage → ℕ} {n : Stage → ℤ} {S T U : Stage → Finset Coord}

def level (l : Ultrafilter Stage) (n : Stage → ℤ) : K l :=
  Germ.ofFun fun i => (n i : ℚ)

theorem independent (h : Rows P d l M n S) {x : Fin 3 → K l} (hx : x ∈ points l S) :
    AlgebraicIndependent ℚ x := by
  obtain ⟨y, hy, rfl⟩ := hx
  apply algebraicIndependent_iff.mpr
  intro p hp
  by_contra hn
  have hz := (BLGerm.eval_germ_eq_zero l y p).mp hp
  obtain ⟨i, hi, hz', hv⟩ := (hy.and (hz.and (h.2.2.2 ⟨p, hn⟩))).exists
  exact hv _ hi hz'

theorem uniform (h : Rows P d l M n S) (j : Fin 3) :
    BLHeight.Uniform l M S (fun _ x => x j) := by
  refine ⟨1, Eventually.of_forall fun i x hx => ?_⟩
  obtain ⟨a, _, ha, e⟩ := (h.2.2.1 i x hx).2 j
  have h₁ : 1 ≤ M i := le_trans (by decide) (h.2.1 i).1
  simpa [BLHeight.Within, e] using And.intro ha h₁

theorem coord_mem (h : Rows P d l M n S) {x : Fin 3 → K l} (hx : x ∈ points l S)
    (j : Fin 3) : x j ∈ BLHeight.growthField h.1 := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact (BLHeight.mem_growthField_iff h.1 _).mpr ((uniform h j).along hy)

theorem eval_level (l : Ultrafilter Stage) (P : Polynomial ℤ) (y : Stage → ℚ) :
    Polynomial.aeval (Germ.ofFun (l := (l : Filter Stage)) y) P =
      Germ.ofFun (fun i => Polynomial.aeval (y i) P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    rfl
  | monomial m a =>
    have hc : algebraMap ℤ (K l) a =
        Germ.ofFun (l := (l : Filter Stage)) (fun _ => algebraMap ℤ ℚ a) := by
      let ψ := (Germ.coeRingHom (l : Filter Stage)).comp (algebraMap ℤ (Stage → ℚ))
      exact DFunLike.congr_fun (RingHom.ext_int (algebraMap ℤ (K l)) ψ) a
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X, hc]
    rfl

theorem equation (h : Rows P d l M n S) {x : Fin 3 → K l} (hx : x ∈ points l S) :
    BLBadLevel.mix P x = level l n := by
  obtain ⟨y, hy, rfl⟩ := hx
  simp only [BLBadLevel.mix, point, eval_level, level]
  have he : ∀ᶠ i in (l : Filter Stage), BLBadLevel.mix P (y i) = (n i : ℚ) :=
    hy.mono fun i hi => (h.2.2.1 i _ hi).1
  exact Germ.coe_eq.mpr he

theorem eval_mem (D : IntermediateField ℚ (K l)) (P : Polynomial ℤ)
    {x : K l} (hx : x ∈ D) : Polynomial.aeval x P ∈ D := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact D.add_mem hp hq
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X]
    exact D.mul_mem (D.intCast_mem a) (D.toSubfield.pow_mem hx m)

theorem level_mem (h : Rows P d l M n S) {x : Fin 3 → K l} (hx : x ∈ points l S) :
    level l n ∈ BLHeight.growthField h.1 := by
  rw [← equation h hx]
  let D := BLHeight.growthField h.1
  have he (i) := eval_mem D P (coord_mem h hx i)
  exact D.sub_mem (D.add_mem (he 0) (he 1)) (he 2)

theorem level_transcendental (h : Rows P d l M n S) (hd : 0 < P.natDegree)
    {x : Fin 3 → K l} (hx : x ∈ points l S) : Transcendental ℚ (level l n) := by
  rw [← equation h hx]
  let J : Set (Fin 3) := {1, 2}
  let R := Algebra.adjoin ℚ (x '' J)
  have ha (i : Fin 3) (hi : i ∈ J) : IsAlgebraic R (x i) :=
    isAlgebraic_algebraMap (A := K l) (⟨x i, Algebra.subset_adjoin ⟨i, hi, rfl⟩⟩ : R)
  have h0 : Transcendental R (x 0) :=
    (independent h hx).transcendental_adjoin (by decide : (0 : Fin 3) ∉ J)
  intro hbad
  have h1 := BLBadLevel.algebraic_apply P (ha 1 (by simp [J]))
  have h2 := BLBadLevel.algebraic_apply P (ha 2 (by simp [J]))
  have e := ((hbad.extendScalars (algebraMap ℚ R).injective).add h2).sub h1
  rw [BLBadLevel.mix, sub_add_cancel, add_sub_cancel_right] at e
  exact BLBadLevel.transcendental_apply P hd h0 e

theorem proper (h : Rows P d l M n S) (hd : 0 < P.natDegree)
    (hs : ∀ i, T i ⊆ S i) :
    ∃ p : MvPolynomial (Fin 3) (K l), p ≠ 0 ∧ ∀ x ∈ points l T, eval x p = 0 := by
  apply mixed_relation (P.map (algebraMap ℤ (K l))) _ (level l n)
  · intro x hx
    have he := equation h (points_mono (Eventually.of_forall hs) hx)
    unfold BLBadLevel.mix at he
    simpa only [Polynomial.eval_map_algebraMap] using he
  · rw [Polynomial.natDegree_map_eq_of_injective (f := algebraMap ℤ (K l)) Int.cast_injective]
    exact hd

structure Data (P : Polynomial ℤ) (d : ℕ) (l : Ultrafilter Stage)
    (M : Stage → ℕ) (n : Stage → ℤ) (S : Stage → Finset Coord) where
  rows : Rows P d l M n S
  T : Stage → Finset Coord
  sub : ∀ i, T i ⊆ S i
  large : Large l M T
  stable : Stable l M T
  hv : ∀ j : Fin 3, BLHeight.Uniform l M T (fun _ x => x j)
  hInt : ∀ᶠ i in (l : Filter Stage), ∀ x ∈ T i, ∀ j, ∃ a : ℤ, x j = (a : ℚ)
  indep : ∀ x ∈ points l T, AlgebraicIndependent ℚ x
  eqn : ∀ x ∈ points l T, BLBadLevel.mix P x = level l n
  coord_mem : ∀ x ∈ points l T, ∀ j, x j ∈ BLHeight.growthField rows.1
  n_mem : level l n ∈ BLHeight.growthField rows.1
  n_trans : Transcendental ℚ (level l n)
  s : Finset (Fin 3)
  F₀ : IntermediateField ℚ (K l)
  card : s.card = 1 ∨ s.card = 2
  dense : Dense (points l T) s
  le : F₀ ≤ BLHeight.growthField rows.1
  fg : F₀.FG
  countable : Countable ↥F₀
  n_mem_F₀ : level l n ∈ F₀
  rel : Relations (points l T) s F₀

theorem prepare (h : Rows P d l M n S) (hd : 0 < P.natDegree) :
    Nonempty (Data P d l M n S) := by
  have hl : Large l M S := ⟨d, Eventually.of_forall fun i => (h.2.1 i).2⟩
  obtain ⟨E, hlarge, hstable⟩ := BLLarge.extract hl
  let T := cut l S E
  have hs : ∀ i, T i ⊆ S i := fun _ => Finset.filter_subset _ _
  have hi : points l T ⊆ points l S := points_mono (Eventually.of_forall hs)
  obtain ⟨x, hx⟩ := (points_infinite h.1 hl).nonempty
  have hmem := level_mem h hx
  have hc : ∀ z ∈ points l T, ∀ j, z j ∈ BLHeight.growthField h.1 :=
    fun _ hz => coord_mem h (hi hz)
  obtain ⟨s, F₀, hcard, hdense, hle, hfg, hcount, hn, hr⟩ :=
    basis_three h.1 hlarge (BLHeight.growthField h.1) hc {level l n}
      (by simpa using hmem) (proper h hd hs)
  refine ⟨⟨h, T, hs, hlarge, hstable, ?_, ?_, fun _ hz => independent h (hi hz),
    fun _ hz => equation h (hi hz), hc, hmem, level_transcendental h hd hx,
    s, F₀, hcard, hdense, hle, hfg, hcount, hn _ (Finset.mem_singleton_self _), hr⟩⟩
  · intro j
    obtain ⟨b, h'⟩ := uniform h j
    exact ⟨b, h'.mono fun i hi' y hy => hi' y (hs i hy)⟩
  · refine Eventually.of_forall fun i y hy j => ?_
    obtain ⟨a, _, _, e⟩ := (h.2.2.1 i _ (hs i hy)).2 j
    exact ⟨a, by simpa using e⟩

theorem Data.sample (A : Data P d l M n S) (ρ : Type) [Finite ρ]
    {F : IntermediateField ℚ (K l)} [Countable ↥F] (hf : A.F₀ ≤ F)
    (hu : ∀ᶠ i in (l : Filter Stage), U i ⊆ A.T i) (hl : Large l M U) :
    ∃ x : ρ → Fin 3 → K l, (∀ i, x i ∈ points l U) ∧
      AlgebraicIndependent F (fun a : ↥A.s × ρ => x a.2 a.1.val) ∧
      ∀ i, Law F (points l A.T) (x i) ∧ Law A.F₀ (points l A.T) (x i) ∧
        ∀ j, IsAlgebraic (IntermediateField.adjoin A.F₀
          (Set.range fun a : ↥A.s => x i a.val)) (x i j) :=
  sample_over ρ hf A.rows.1 A.stable hu hl A.dense A.rel

end

end BLRowsStable
end
