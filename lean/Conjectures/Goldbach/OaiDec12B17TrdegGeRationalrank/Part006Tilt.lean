import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.Perfection

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Deep.Fontaine.Principal
section

/-!
# Principal adic arithmetic for period rings

`Whole r` and `AdicOf r f` describe completeness for a principal
ideal, and maps exhibiting completion. They let us work with divisibility
while hiding implementation and controlling instance paths through the
many coefficient ring constructions of P1. See `adicOf_mathlib` for the
Mathlib model; `AdicOf.lift` for universality.

`PadicFinish p R` wraps the completion wrt a natural number.

`PA.Strict` lemmas about length-two regular sequences will be used for
generators of kernels.
-/

section

namespace OAI.NumberTheory.Transcendence.Deep

noncomputable section

namespace PA

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
variable {r s x y z : R}

/-- Congruence transitivity. -/
lemma tri (h : r ∣ x - y) (k : r ∣ y - z) : r ∣ x - z := by
  simpa only [sub_add_sub_cancel] using dvd_add h k

lemma rev (h : r ∣ x - y) : r ∣ y - x := by
  rwa [← neg_sub, dvd_neg]

lemma left (h : r ∣ x - y) (z : R) : r ∣ z * x - z * y := by
  rw [← mul_sub]; exact dvd_mul_of_dvd_right h _

lemma mapSub (f : R →+* S) (h : r ∣ x - y) : f r ∣ f x - f y := by
  rw [← map_sub]; exact map_dvd f h

lemma mapPow (f : R →+* S) {n : ℕ} (h : r ^ n ∣ x - y) : (f r) ^ n ∣ f x - f y := by
  rw [← map_pow]; exact mapSub f h

lemma cancel (hr : IsRegular r) (h : r * s ∣ r * x) : s ∣ x := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, hr.left (hw.trans (mul_assoc ..))⟩

lemma chain (a : ℕ → R) (h : ∀ n, r ^ n ∣ a (n+1) - a n) :
    ∀ {m n : ℕ}, m ≤ n → r ^ m ∣ a n - a m := by
  intro m n hmn
  induction hmn with
  | refl => simp
  | step hmk ih => exact tri ((pow_dvd_pow _ hmk).trans (h _)) ih

end PA

variable {R S T U : Type*} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {r : R}

structure Whole (r : R) : Prop where
  sep : ∀ {x : R}, (∀ n : ℕ, r ^ n ∣ x) → x = 0
  complete : ∀ a : ℕ → R, (∀ n, r ^ n ∣ a (n+1) - a n) →
    ∃ x, ∀ n, r ^ n ∣ x - a n

namespace Whole

lemma mod_iff (r x y : R) (n : ℕ) :
    x ≡ y [SMOD (Ideal.span {r}) ^ n • (⊤ : Ideal R)] ↔ r ^ n ∣ x - y := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]

lemma iff (r : R) : Whole r ↔ IsAdicComplete (Ideal.span {r}) R := by
  refine ⟨fun h => { toIsHausdorff := ⟨?_⟩, toIsPrecomplete := ⟨?_⟩ }, fun h => ⟨?_, ?_⟩⟩
  · simp only [mod_iff, sub_zero]
    exact fun _ => h.sep
  · simp only [mod_iff]
    intro a ha
    obtain ⟨x, hx⟩ := h.complete a (fun n => PA.rev (ha (Nat.le_succ n)))
    exact ⟨x, fun n => PA.rev (hx n)⟩
  · intro x; simpa only [mod_iff, sub_zero] using h.haus x
  · intro a ha
    have hh := h.prec (f := a)
    simp only [mod_iff] at hh
    obtain ⟨x, hx⟩ := hh (fun hmn => PA.rev (PA.chain a ha hmn))
    exact ⟨x, fun n => PA.rev (hx n)⟩

lemma eq (h : Whole r) {x y : R} (ha : ∀ n : ℕ, r ^ n ∣ x - y) : x = y :=
  sub_eq_zero.mp (h.sep ha)

lemma of_nilpotent (hr : IsNilpotent r) : Whole r := by
  obtain ⟨n, hn⟩ := hr
  constructor
  · intro x hx; simpa only [hn, zero_dvd_iff] using hx n
  · intro a ha
    refine ⟨a n, fun m => ?_⟩
    rcases le_total m n with h | h
    · exact PA.chain a ha h
    · have e := PA.rev (PA.chain a ha h)
      rw [hn, zero_dvd_iff] at e
      rw [e]; exact dvd_zero _

lemma associate (h : Whole r) {s : R} (h₁ : r ∣ s) (h₂ : s ∣ r) : Whole s where
  sep H := h.sep fun n => (pow_dvd_pow_of_dvd h₁ n).trans (H n)
  complete a ha := by
    obtain ⟨x,hx⟩ := h.complete a fun n => (pow_dvd_pow_of_dvd h₁ n).trans (ha n)
    exact ⟨x, fun n => (pow_dvd_pow_of_dvd h₂ n).trans (hx n)⟩

lemma unit (h : Whole r) {x : R} (hx : r ∣ x-1) : IsUnit x := by
  let := (iff r).mp h
  have hj := IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton.mpr hx)
  simpa using Ideal.mem_jacobson_bot.mp hj 1

end Whole

/-- Universal characterization of completion of a principal ideal. -/
structure AdicOf (r : R) (f : R →+* S) : Prop where
  whole : Whole (f r)
  reflect : ∀ {n : ℕ} {x : R}, f r ^ n ∣ f x → r ^ n ∣ x
  dense (n : ℕ) (y : S) : ∃ x, f r ^ n ∣ y - f x

namespace AdicOf

variable {f : R →+* S}

lemma self (h : Whole r) : AdicOf r (RingHom.id R) where
  whole := h
  reflect h := h
  dense := fun _ x => ⟨x, by simp⟩

lemma ext (h : AdicOf r f) {i j : S →+* T} (ht : Whole (i (f r)))
    (he : ∀ x, i (f x) = j (f x)) (y : S) : i y = j y := by
  apply ht.eq
  intro n
  obtain ⟨x,hx⟩ := h.dense n y
  apply PA.tri (PA.mapPow i hx)
  rw [he x, he r]
  exact PA.rev (PA.mapPow j hx)

lemma regular (h : AdicOf r f) (hr : IsRegular r) : IsRegular (f r) := by
  have hl : IsLeftRegular (f r) := by
    intro a b hab
    have hz : f r * (a-b) = 0 := by rw [mul_sub]; exact sub_eq_zero.mpr hab
    apply h.whole.eq
    intro n
    obtain ⟨x,hx⟩ := h.dense n (a-b)
    have hx' : f r ^ (n+1) ∣ f (r*x) := by
      obtain ⟨y,hy⟩ := PA.rev hx
      refine ⟨y, ?_⟩
      rw [pow_succ', mul_assoc, ← hy, mul_sub, hz, sub_zero, map_mul]
    replace hx' := h.reflect hx'
    rw [pow_succ'] at hx'
    have := map_dvd f (PA.cancel hr hx')
    rw [map_pow] at this
    exact (sub_add_cancel (a-b) (f x)) ▸ dvd_add hx this
  exact ⟨hl, fun a b e => hl <| (mul_comm _ a).trans (e.trans (mul_comm _ _))⟩

lemma add_dvd {s a b c d : T} (h₁ : s ∣ a-c) (h₂ : s ∣ b-d) :
    s ∣ (a+b) - (c+d) := by
  simpa only [sub_add_sub_comm] using dvd_add h₁ h₂

lemma mul_dvd {s a b c d : T} (h₁ : s ∣ a-c) (h₂ : s ∣ b-d) :
    s ∣ (a*b) - (c*d) := by
  apply PA.tri (PA.left h₂ a)
  rw [← sub_mul]
  exact dvd_mul_of_dvd_left h₁ _

lemma exists_lift (h : AdicOf r f) (g : R →+* T) (ht : Whole (g r)) :
    ∃ i : S →+* T, ∀ x, i (f x) = g x := by
  have transfer {n : ℕ} {a b} (hh : f r ^ n ∣ f a - f b) : g r ^ n ∣ g a - g b :=
    PA.mapPow g (h.reflect (by rwa [map_sub]))
  have build (y : S) :
      ∃ z, ∀ (n : ℕ) x, f r ^ n ∣ y-f x → g r ^ n ∣ z-g x := by
    choose a ha using fun n => h.dense n y
    obtain ⟨z,hz⟩ := ht.complete (fun n => g (a n)) fun n =>
      transfer <| PA.tri
        (PA.rev <| (pow_dvd_pow _ (Nat.le_succ n)).trans (ha (n+1))) (ha n)
    exact ⟨z, fun n x hh => PA.tri (hz n) (transfer <| PA.tri (PA.rev (ha n)) hh)⟩
  choose i hi using build
  have he (x) : i (f x) = g x := ht.eq fun n => hi _ _ _ (by simp)
  refine ⟨⟨⟨⟨i, ?_⟩, ?_⟩, ?_, ?_⟩, he⟩
  · simpa using he 1
  · intro x y
    change i (x*y) = i x * i y
    apply ht.eq
    intro n
    obtain ⟨a,ha⟩ := h.dense n x
    obtain ⟨b,hb⟩ := h.dense n y
    apply PA.tri (hi _ n (a*b) (by rw [map_mul]; exact mul_dvd ha hb))
    rw [map_mul]
    exact PA.rev (mul_dvd (hi _ _ _ ha) (hi _ _ _ hb))
  · change i 0 = _
    simpa using he 0
  · intro x y
    change i (x+y) = i x + i y
    apply ht.eq
    intro n
    obtain ⟨a,ha⟩ := h.dense n x
    obtain ⟨b,hb⟩ := h.dense n y
    apply PA.tri (hi _ n (a+b) (by rw [map_add]; exact add_dvd ha hb))
    rw [map_add]
    exact PA.rev (add_dvd (hi _ _ _ ha) (hi _ _ _ hb))

def lift (h : AdicOf r f) (g : R →+* T) (ht : Whole (g r)) : S →+* T :=
  (h.exists_lift g ht).choose

lemma lift_of (h : AdicOf r f) (g : R →+* T) (ht : Whole (g r)) (x : R) :
    h.lift g ht (f x) = g x :=
  (h.exists_lift g ht).choose_spec x

end AdicOf

lemma adicOf_mathlib (I : Ideal R) (h : I = Ideal.span {r}) :
    AdicOf r (algebraMap R (AdicCompletion I R)) := by
  have fg : I.FG := by rw [h]; exact Submodule.fg_span_singleton _
  have hp (n : ℕ) : I ^ n = Ideal.span {r^n} := by rw [h, Ideal.span_singleton_pow]
  constructor
  · rw [Whole.iff]
    have := (IsAdicComplete.map_algebraMap_iff (S := AdicCompletion I R) I _).mpr
      (AdicCompletion.isAdicComplete (M := R) fg)
    have he : I.map (algebraMap R (AdicCompletion I R)) =
        Ideal.span {algebraMap R (AdicCompletion I R) r} := by
      subst I; rw [Ideal.map_span, Set.image_singleton]
    rwa [he] at this
  · intro n x hx
    rw [← map_pow] at hx
    have := map_dvd (AdicCompletion.evalₐ I n) hx
    simp only [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply,
      AdicCompletion.evalₐ_of] at this
    rw [hp] at this
    rwa [show Ideal.Quotient.mk (Ideal.span {r^n}) (r^n) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton.mpr dvd_rfl),
      zero_dvd_iff, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at this
  · intro n y
    obtain ⟨x,hx⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval I R n y)
    refine ⟨x, ?_⟩
    have hm : y - algebraMap R (AdicCompletion I R) x ∈
        I ^ n • (⊤ : Submodule R (AdicCompletion I R)) := by
      rw [AdicCompletion.pow_smul_top_eq_ker_eval fg, LinearMap.mem_ker, map_sub,
        AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply, AdicCompletion.eval_of,
        hx, sub_self]
    rw [hp n] at hm
    rw [← map_pow]
    refine Submodule.smul_induction_on hm (p := fun z => _ ∣ z) ?_ (fun _ _ => dvd_add)
    intro a ha b _
    rw [Algebra.smul_def]
    exact dvd_mul_of_dvd_left (map_dvd _ (Ideal.mem_span_singleton.mp ha)) _

/-- Wrapped to keep instance paths short. -/
def PadicFinish (p : ℕ) (R : Type*) [CommRing R] :=
  AdicCompletion (Ideal.span {(p : R)}) R
deriving CommRing

namespace PadicFinish

variable {p : ℕ}

def of (p : ℕ) (R : Type*) [CommRing R] : R →+* PadicFinish p R :=
  algebraMap R (AdicCompletion (Ideal.span {(p : R)}) R)

lemma adicOf (p : ℕ) (R : Type*) [CommRing R] : AdicOf (p : R) (of p R) :=
  adicOf_mathlib _ rfl

lemma whole (p : ℕ) (R : Type*) [CommRing R] : Whole (p : PadicFinish p R) := by
  simpa only [map_natCast] using (adicOf p R).whole

lemma dense (y : PadicFinish p R) (n : ℕ) : ∃ x : R,
    (p : PadicFinish p R) ^ n ∣ y - of p R x := by
  simpa only [map_natCast] using (adicOf p R).dense n y

lemma reflect {x : R} {n : ℕ}
    (h : (p : PadicFinish p R) ^ n ∣ of p R x) : (p : R)^n ∣ x :=
  (adicOf p R).reflect (by rwa [map_natCast])

lemma regular (h : IsRegular (p : R)) : IsRegular (p : PadicFinish p R) := by
  simpa only [map_natCast] using (adicOf p R).regular h

lemma ext {f g : PadicFinish p R →+* S} (hs : Whole (p : S))
    (h : ∀ x, f (of p R x) = g (of p R x)) (y) : f y = g y :=
  (adicOf p R).ext (by rwa [map_natCast, map_natCast]) h y

def lift (f : R →+* S) (hs : Whole (p : S)) : PadicFinish p R →+* S :=
  (adicOf p R).lift f (by rwa [map_natCast])

lemma lift_of (f : R →+* S) (hs : Whole (p : S)) (x : R) :
    lift f hs (of p R x) = f x :=
  (adicOf p R).lift_of _ _ _

def un (h : Whole (p : R)) : PadicFinish p R →+* R :=
  lift (RingHom.id R) h

lemma un_of (h : Whole (p : R)) (x : R) : un h (of p R x) = x :=
  lift_of _ h _

lemma of_un (h : Whole (p : R)) (y : PadicFinish p R) : of p R (un h y) = y :=
  ext (f := (of p R).comp (un h)) (g := RingHom.id _) (whole _ _) (by intro; rw [RingHom.comp_apply,
    un_of, RingHom.id_apply]) _

def map (p : ℕ) (f : R →+* S) : PadicFinish p R →+* PadicFinish p S :=
  lift ((of p _).comp f) (whole _ _)

lemma map_of (p : ℕ) (f : R →+* S) (x : R) :
    map p f (of p _ x) = of p _ (f x) :=
  lift_of _ _ _

lemma lift_map (g : S →+* T) (ht : Whole (p : T)) (f : R →+* S) (y) :
    lift g ht (map p f y) = lift (g.comp f) ht y := by
  exact ext (f := (lift g ht).comp (map p f)) ht
    (by intro; rw [RingHom.comp_apply, map_of, lift_of, lift_of, RingHom.comp_apply]) y

lemma map_comp (p : ℕ) (g : S →+* T) (f : R →+* S) (y) :
    map p (g.comp f) y = map p g (map p f y) := by
  exact ext (g := (map p g).comp (map p f)) (whole _ _)
    (by intro; rw [RingHom.comp_apply (map p g), map_of, map_of, map_of, RingHom.comp_apply]) y

lemma map_id (p : ℕ) (y) : map p (RingHom.id R) y = y :=
  ext (g := RingHom.id _) (whole _ _)
    (by intro; rw [map_of, RingHom.id_apply, RingHom.id_apply]) y

end PadicFinish

namespace Whole

lemma surj (h : Whole r) (f : R →+* S) (hs : Whole (f r))
    (h₀ : ∀ y, ∃ x, f r ∣ y-f x) : Function.Surjective f := by
  let := (iff _).mp h
  have em : (Ideal.span {r}).map f = Ideal.span {f r} := by rw [Ideal.map_span, Set.image_singleton]
  let : IsAdicComplete ((Ideal.span {r}).map f) S :=
    em.symm ▸ (iff _).mp hs
  apply surjective_of_mk_map_comp_surjective (I := Ideal.span {r})
  rw [em]
  intro z
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨x,hx⟩ := h₀ y
  exact ⟨x, (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hx)).symm⟩

lemma injective (h : Whole r) (f : R →+* S) (hs : IsRegular (f r))
    (h₀ : ∀ x, f r ∣ f x → r ∣ x) : Function.Injective f := by
  have hk {x} (hx : f x = 0) (n : ℕ) : r^n ∣ x := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      obtain ⟨y, rfl⟩ := h₀ x (by simp [hx])
      rw [map_mul, ← mul_zero (f r)] at hx
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih (hs.left hx))
  intro x y hxy
  exact h.eq (hk (by rw [map_sub,hxy,sub_self]))

end Whole

structure PA.Strict (r d : R) : Prop where
  regular : IsRegular r
  strict : ∀ x, r ∣ d*x → r ∣ x

namespace PA.Strict

variable {d : R}

lemma pow (h : PA.Strict r d) (n : ℕ) : PA.Strict (r^n) d where
  regular := h.regular.pow n
  strict := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro x hx
      rw [pow_succ'] at *
      obtain ⟨x,rfl⟩ := h.strict _ ((dvd_mul_right _ _).trans hx)
      rw [mul_left_comm] at hx
      exact mul_dvd_mul_left _ (ih x (PA.cancel h.regular hx))

lemma left (h : PA.Strict r d) (hr : Whole r) : IsLeftRegular d := by
  intro x y hxy
  exact hr.eq fun n => (h.pow n).strict _ (by rw [mul_sub]; simp [show d*x = d*y from hxy])

lemma symm (h : PA.Strict r d) (hr : Whole r) : PA.Strict d r where
  regular := ⟨h.left hr, fun a b hab =>
    h.left hr <| (mul_comm _ a).trans (hab.trans (mul_comm _ _))⟩
  strict := by
    intro x hx
    obtain ⟨y,hy⟩ := hx
    obtain ⟨z, rfl⟩ := h.strict y ⟨x, hy.symm⟩
    rw [mul_left_comm d] at hy
    exact ⟨z,h.regular.left hy⟩

lemma closed (h : PA.Strict r d) (hr : Whole r)
    {x : R} (hx : ∀ n : ℕ, ∃ y, r^n ∣ x-d*y) : d ∣ x := by
  choose y hy using hx
  have hstep (n : ℕ) : r^n ∣ y (n+1) - y n := by
    apply (h.pow n).strict
    rw [mul_sub]
    exact PA.tri ((pow_dvd_pow _ (Nat.le_succ n)).trans (PA.rev (hy (n+1)))) (hy n)
  obtain ⟨z,hz⟩ := hr.complete y hstep
  exact ⟨z, hr.eq fun n => PA.tri (hy n) (PA.rev (PA.left (hz n) d))⟩

lemma dvd_of_kernel (h : PA.Strict r d) (hr : Whole r)
    (f : R →+* S) (hd : f d = 0) (hs : IsRegular (f r))
    (hstep : ∀ x, f x = 0 → ∃ y, r ∣ x-d*y) {x} (hx : f x = 0) :
    d ∣ x := by
  apply h.closed hr
  intro n
  induction n generalizing x with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨y,z,hz⟩ := hstep x hx
    have hf := congrArg f hz
    rw [map_sub, hx, map_mul, hd, zero_mul, sub_zero, map_mul] at hf
    obtain ⟨a,ha⟩ := ih (hs.left (hf.symm.trans (mul_zero _).symm))
    refine ⟨y+r*a, ?_⟩
    rw [pow_succ', mul_add, ← sub_sub, hz, mul_left_comm d, ← mul_sub]
    exact mul_dvd_mul_left _ ha

end PA.Strict

end

end OAI.NumberTheory.Transcendence.Deep

end
end

-- OAI.NumberTheory.Transcendence.Deep.Fontaine.Tilt
section

/-!
# The tilt, including degenerate rings

Foundations for P1 finite and relative period coefficients.
`Tilt` parallels Mathlib's pre-tilt but functorially includes
the zero ring (and doesn't require a Fact instance tied to a ring).
`FontaineBase` describes rings our period coefficient constructions
will take as inputs; we allow non-complete rings. `Cyclo` is a
transportable choice of compatible roots. `FontaineBase.tiltKernel`
prepares the calculation of the kernel generator after making theta.
-/

section

namespace OAI.NumberTheory.Transcendence.Deep

noncomputable section

variable {p : ℕ} {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Reduction mod a natural number (not necessarily prime). -/
def Red (p : ℕ) (R : Type*) [CommRing R] := ModP R p
deriving CommRing

namespace Red

def of (p : ℕ) (R : Type*) [CommRing R] : R →+* Red p R :=
  Ideal.Quotient.mk _

lemma eql {x y : R} : of p R x = of p R y ↔ (p : R) ∣ x-y :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

lemma zero {x : R} : of p R x = 0 ↔ (p : R) ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

lemma surj (p : ℕ) (R : Type*) [CommRing R] : Function.Surjective (of p R) :=
  Ideal.Quotient.mk_surjective

lemma kill (p : ℕ) (R : Type*) [CommRing R] : (p : Red p R) = 0 := by
  rw [← map_natCast (of p R) p]
  exact zero.mpr dvd_rfl

def lift (f : R →+* S) (h : (p : S) = 0) : Red p R →+* S :=
  Ideal.Quotient.lift _ f (by
    intro x hx
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul,map_natCast,h,zero_mul])

lemma lift_of (f : R →+* S) (h : (p : S) = 0) (x : R) :
    lift f h (of p R x) = f x := by rfl

def map (p : ℕ) (f : R →+* S) : Red p R →+* Red p S :=
  lift ((of p S).comp f) (kill p S)

lemma map_of (p : ℕ) (f : R →+* S) (x : R) :
    map p f (of p R x) = of p S (f x) := by rfl

lemma map_id (p : ℕ) (x : Red p R) : map p (RingHom.id R) x = x := by
  obtain ⟨_,rfl⟩ := surj p R x; rfl

lemma map_comp (p : ℕ) (g : S →+* T) (f : R →+* S) (x : Red p R) :
    map p (g.comp f) x = map p g (map p f x) := by
  obtain ⟨_,rfl⟩ := surj p R x; rfl

instance [Fact p.Prime] [Fact ¬ IsUnit (p : R)] : CharP (Red p R) p :=
  inferInstanceAs (CharP (ModP R p) p)

lemma sub (h : IsUnit (p : R)) : Subsingleton (Red p R) := by
  constructor
  intro x y
  obtain ⟨_,rfl⟩ := surj p R x
  obtain ⟨_,rfl⟩ := surj p R y
  exact eql.mpr (h.dvd)

lemma map_complete (p : ℕ) (R : Type*) [CommRing R] :
    Function.Bijective (map p (PadicFinish.of p R)) := by
  constructor
  · intro x y h
    obtain ⟨a,rfl⟩ := surj p R x
    obtain ⟨b,rfl⟩ := surj p R y
    rw [map_of,map_of,eql,← map_sub] at h
    rw [eql]
    simpa only [pow_one] using PadicFinish.reflect (n := 1) (by simpa using h)
  · intro y
    obtain ⟨z,rfl⟩ := surj _ _ y
    obtain ⟨x,hx⟩ := PadicFinish.dense z 1
    rw [pow_one] at hx
    exact ⟨of p R x, by rw [map_of]; exact (eql.mpr hx).symm⟩

end Red

variable [Fact p.Prime]

private def seqRing (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] :
    Subring (ℕ → Red p R) := {
  carrier := {x | ∀ n, x (n+1) ^ p = x n}
  , add_mem' := by
    intro x y hx hy n
    change (x (n+1) + y (n+1))^p = x n + y n
    by_cases h : IsUnit (p : R)
    · exact (Red.sub h).allEq _ _
    let : Fact ¬ IsUnit (p : R) := ⟨h⟩
    rw [add_pow_char,hx n,hy n]
  mul_mem' := by
    intro x y hx hy n
    change (x (n+1) * y (n+1))^p = x n * y n
    rw [mul_pow,hx n,hy n]
  one_mem' := fun _ => one_pow p
  zero_mem' := fun _ => zero_pow (Fact.out (p := p.Prime)).ne_zero
  neg_mem' := by
    intro x hx n
    by_cases h : IsUnit (p : R)
    · exact (Red.sub h).allEq _ _
    let : Fact ¬ IsUnit (p : R) := ⟨h⟩
    change frobenius _ p (-(x (n+1))) = -(x n)
    rw [map_neg,frobenius_def,hx n] }

def Tilt (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] := ↥(seqRing p R)
deriving CommRing

namespace Tilt

def atN (n : ℕ) : Tilt p R →+* Red p R where
  toFun x := x.1 n
  map_one' := rfl
  map_mul' := by intros; rfl
  map_zero' := rfl
  map_add' := by intros; rfl

lemma ext {x y : Tilt p R} (h : ∀ n, atN n x = atN n y) : x = y :=
  Subtype.ext (funext h)

lemma rule (n : ℕ) (x : Tilt p R) : atN (n+1) x ^ p = atN n x :=
  x.2 n

def seq (x : ℕ → Red p R) (hx : ∀ n, x (n+1)^p = x n) : Tilt p R := ⟨x,hx⟩

lemma at_seq (n : ℕ) (x : ℕ → Red p R) (hx) : atN n (seq x hx) = x n := by rfl

instance [Fact ¬ IsUnit (p : R)] : CharP (Tilt p R) p where
  cast_eq_zero_iff n := by
    constructor
    · intro hn
      have := congrArg (atN 0) hn
      rw [map_natCast,map_zero,CharP.cast_eq_zero_iff _ p] at this
      exact this
    · intro hn
      apply ext
      intro i
      rwa [map_natCast,map_zero,CharP.cast_eq_zero_iff _ p]

lemma sub (h : IsUnit (p : R)) : Subsingleton (Tilt p R) :=
  ⟨fun _ _ => ext fun _ => (Red.sub h).allEq _ _⟩

def shift (k : ℕ) : Tilt p R →+* Tilt p R where
  toFun x := seq (fun n => atN (k+n) x) (fun _ => rule _ _)
  map_one' := by apply ext; intro; rfl
  map_zero' := by apply ext; intro; rfl
  map_mul' := by intros; apply ext; intro; rfl
  map_add' := by intros; apply ext; intro; rfl

lemma at_shift (n k : ℕ) (x : Tilt p R) : atN n (shift k x) = atN (k+n) x := by rfl

lemma shift_zero (x : Tilt p R) : shift 0 x = x :=
  ext fun _ => by rw [at_shift,zero_add]

lemma shift_succ_pow (k) (x : Tilt p R) : shift (k+1) x ^ p = shift k x :=
  ext fun n => by
    rw [map_pow,at_shift,show k+1+n=k+n+1 by omega,rule,at_shift]

lemma shift_one_pow (x : Tilt p R) : shift 1 x ^ p = x :=
  (shift_succ_pow 0 x).trans (shift_zero x)

instance : PerfectRing (Tilt p R) p :=
  ⟨Function.bijective_iff_has_inverse.mpr
    ⟨shift 1, fun x => (map_pow ..).trans (shift_one_pow x), shift_one_pow⟩⟩

def fr : Tilt p R ≃+* Tilt p R where
  toFun x := x ^ p
  invFun := shift 1
  left_inv x := (map_pow ..).trans (shift_one_pow x)
  right_inv := shift_one_pow
  map_mul' := fun _ _ => mul_pow ..
  map_add' := by
    intro
    by_cases h : IsUnit (p : R)
    · intro; exact (sub h).allEq _ _
    let : Fact ¬ IsUnit (p : R) := ⟨h⟩
    exact fun _ => add_pow_char ..

lemma fr_eq (x : Tilt p R) : fr x = x ^ p := by rfl

def map (p : ℕ) [Fact p.Prime] (f : R →+* S) : Tilt p R →+* Tilt p S where
  toFun x := seq (fun n => Red.map p f (atN n x)) (fun n => by rw [← map_pow,rule])
  map_one' := ext fun n => by change Red.map p f (atN n 1) = _; simp
  map_zero' := ext fun n => by change Red.map p f (atN n 0) = _; simp
  map_mul' x y := ext fun n => by
    change Red.map p f (atN n (x*y)) = Red.map p f (atN n x) * Red.map p f (atN n y)
    rw [map_mul,map_mul]
  map_add' x y := ext fun n => by
    change Red.map p f (atN n (x+y)) = Red.map p f (atN n x) + Red.map p f (atN n y)
    rw [map_add,map_add]

lemma at_map (n) (f : R →+* S) (x : Tilt p R) :
    atN n (map p f x) = Red.map p f (atN n x) := by rfl

lemma shift_map (n) (f : R →+* S) (x : Tilt p R) : shift n (map p f x) = map p f (shift n x) :=
  ext fun _ => by rw [at_shift,at_map,at_map,at_shift]

lemma map_id (x : Tilt p R) : map p (RingHom.id R) x = x :=
  ext fun _ => by rw [at_map, Red.map_id]

lemma map_comp (g : S →+* T) (f : R →+* S) (x : Tilt p R) :
    map p (g.comp f) x = map p g (map p f x) :=
  ext fun _ => by rw [at_map,at_map,at_map,Red.map_comp]

def tilt (x : ℕ → R) (hx : ∀ n, x (n+1)^p = x n) : Tilt p R :=
  seq (fun n => Red.of p _ (x n)) (fun n => by rw [← map_pow,hx])

lemma at_tilt (n) (x : ℕ → R) (hx : ∀ n, x (n+1)^p = x n) :
    atN n (tilt x hx) = Red.of p R (x n) := by rfl

/-- Identification with mathlib's pre-tilt (when it is available). -/
def pre [Fact ¬ IsUnit (p : R)] : Tilt p R ≃+* PreTilt R p where
  toFun x := ⟨x.1,x.2⟩
  invFun x := ⟨x.1,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' := by intros; rfl
  map_add' := by intros; rfl

end Tilt

def Red.mathlib : Red p R ≃+* ModP R p :=
  RingEquiv.refl _

namespace Tilt

lemma pre_at [Fact ¬ IsUnit (p : R)] (x : Tilt p R) (n) :
    PreTilt.coeff n (pre x) = Red.mathlib (atN n x) := by rfl

end Tilt

omit [Fact p.Prime] in
lemma Red.mathlib_of (x : R) : Red.mathlib (of p R x) = Ideal.Quotient.mk _ x := by rfl

/-- Choice of a compatible system of roots of unity. Use the polynomial,
not a nonvanishing condition; this pushes forward along any ring map. -/
structure Cyclo (p : ℕ) (R : Type*) [CommRing R] where
  z : ℕ → R
  start : z 0 = 1
  compat (n : ℕ) : z (n+1) ^ p = z n
  primitive : ∑ i ∈ Finset.range p, z 1 ^ i = 0

namespace Cyclo

omit [Fact p.Prime] in
lemma ext {e d : Cyclo p R} (h : ∀ n, e.z n = d.z n) : e = d := by
  obtain ⟨z,_⟩ := e
  obtain ⟨w,_⟩ := d
  have : z = w := funext h; cases this; rfl

omit [Fact p.Prime] in
lemma pow_root (e : Cyclo p R) (n : ℕ) : e.z n ^ (p^n) = 1 := by
  induction n with
  | zero => simpa using e.start
  | succ n ih => rw [pow_succ',pow_mul,e.compat,ih]

def map (e : Cyclo p R) (f : R →+* S) : Cyclo p S where
  z n := f (e.z n)
  start := by rw [e.start,map_one]
  compat n := by rw [← map_pow,e.compat]
  primitive := by rw [← map_zero f, ← e.primitive, map_sum]; simp only [map_pow]

def tilt (e : Cyclo p R) : Tilt p R :=
  Tilt.tilt e.z e.compat

lemma tilt_map (e : Cyclo p R) (f : R →+* S) : (e.map f).tilt = Tilt.map p f e.tilt :=
  Tilt.ext fun _ => by unfold tilt; rw [Tilt.at_map,Tilt.at_tilt,Tilt.at_tilt,Red.map_of]; rfl

end Cyclo

/-- Rings for integral period coefficients. They need not be complete or
nontrivial. Typical examples are absolutely integrally closed valuation
rings in mixed characteristic. -/
class FontaineBase (p : ℕ) (R : Type*) [CommRing R] : Prop where
  regular : IsRegular (p : R)
  surj : ∀ x : R, ∃ y : R, (p : R) ∣ x - y ^ p
  closed : ∀ (x : R) (n : ℕ), (p : R)^(p^n) ∣ x^(p^n) → (p : R) ∣ x
  cyclo : Nonempty (Cyclo p R)

variable [hb : FontaineBase p R]

namespace FontaineBase

instance : FontaineBase p (PadicFinish p R) where
  regular := PadicFinish.regular hb.regular
  surj x := by
    obtain ⟨z,hz⟩ := PadicFinish.dense x 1
    rw [pow_one] at hz
    obtain ⟨y,hy⟩ := hb.surj z
    exact ⟨PadicFinish.of p R y, PA.tri hz
      (by simpa only [map_natCast,map_sub,map_pow] using map_dvd (PadicFinish.of p R) hy)⟩
  closed x n hx := by
    obtain ⟨z,hz⟩ := PadicFinish.dense x (p^n)
    have hpow : (p : R)^(p^n) ∣ z^(p^n) :=
      PadicFinish.reflect (by
        rw [map_pow]
        simpa only [sub_add_cancel] using dvd_add ((PA.rev hz).trans
          (sub_dvd_pow_sub_pow _ _ (p^n))) hx)
    have hz' : (p : PadicFinish p R) ∣ PadicFinish.of p R z := by
      simpa only [map_natCast] using map_dvd (PadicFinish.of p R) (hb.closed z n hpow)
    have hp := pow_ne_zero n (Fact.out (p := p.Prime)).ne_zero
    simpa only [sub_add_cancel] using dvd_add ((dvd_pow_self _ hp).trans hz) hz'
  cyclo := ⟨hb.cyclo.some.map (PadicFinish.of p R)⟩

lemma tilt_surj : Function.Surjective (Tilt.atN (p:=p) (R:=R) 0) := by
  have H : ∀ x : Red p R, ∃ y : Red p R, y ^ p = x := by
    intro x
    obtain ⟨a,rfl⟩ := Red.surj p R x
    obtain ⟨b,hb⟩ := hb.surj a
    exact ⟨Red.of p R b, (by rw [← map_pow]; exact (Red.eql.mpr hb).symm)⟩
  intro x
  choose f hf using H
  exact ⟨Tilt.seq (fun n => f^[n] x) (fun n => by rw [Function.iterate_succ_apply', hf]),
    by rw [Tilt.at_seq]; rfl⟩

end FontaineBase

namespace FontaineBase

omit [Fact p.Prime] hb in
private lemma regular_left {a b : PadicFinish p R} (ha : IsLeftRegular a) (h : b ∣ a) :
    IsLeftRegular b := by
  obtain ⟨u,h⟩ := h
  rw [mul_comm] at h
  intro x y e
  change b*x = b*y at e
  apply ha
  change a*x = a*y
  rw [h,mul_assoc,mul_assoc,e]

private lemma dvd_root {a b : PadicFinish p R} {n : ℕ}
    (h₁ : (p : PadicFinish p R) ∣ b ^ (p^n))
    (h₂ : b ^ (p^n) ∣ (p : PadicFinish p R))
    (ha : (p : PadicFinish p R) ∣ a ^ (p^n)) : b ∣ a := by
  obtain ⟨q,hq⟩ : ∃ q, p^n = q+1 :=
    Nat.exists_eq_succ_of_ne_zero (pow_ne_zero n (Fact.out (p := p.Prime)).ne_zero)
  have hd : (p : PadicFinish p R) ∣ b^q * a :=
    FontaineBase.closed _ n (by
      rw [mul_pow,pow_right_comm b q]
      simpa only [← pow_succ,hq] using mul_dvd_mul (pow_dvd_pow_of_dvd h₁ q) ha)
  replace hd := h₂.trans hd
  rw [hq,pow_succ] at hd
  have br : IsLeftRegular b :=
    regular_left (PadicFinish.regular hb.regular).left
      ((dvd_pow_self _ (by omega : p^n ≠ 0)).trans h₂)
  obtain ⟨x,hx⟩ := hd
  exact ⟨x, (br.pow q) (hx.trans (mul_assoc ..))⟩

/-- Kernel criterion on the tilt. -/
lemma tiltKernel (sharp : Tilt p R →* PadicFinish p R)
    (hc : ∀ x, Red.of p _ (sharp x) = Red.map p (PadicFinish.of p R) (Tilt.atN 0 x))
    {b : Tilt p R} (h₁ : (p : PadicFinish p R) ∣ sharp b)
    (h₂ : sharp b ∣ (p : PadicFinish p R)) :
    IsLeftRegular b ∧ ∀ x, Tilt.atN 0 x = 0 → b ∣ x := by
  let L (x : Tilt p R) (n : ℕ) := sharp (Tilt.shift n x)
  have ln x n : Red.of p _ (L x n) = Red.map p (PadicFinish.of p R) (Tilt.atN n x) := by
    unfold L; rw [hc,Tilt.at_shift,add_zero]
  have lm x y n : L (x*y) n = L x n * L y n := by simp only [L,map_mul]
  have lp x n : L x (n+1) ^ p = L x n := by
    simp only [L,← map_pow sharp,Tilt.shift_succ_pow]
  have lp' x n : L x n ^ (p^n) = sharp x := by
    induction n with
    | zero => simp [L, Tilt.shift_zero]
    | succ n ih => rw [pow_succ',pow_mul,lp,ih]
  have br n : IsLeftRegular (L b n) := by
    apply regular_left (PadicFinish.regular hb.regular).left
    apply dvd_trans _ h₂
    rw [← lp' _ n]
    exact dvd_pow_self _ (pow_ne_zero n (Fact.out (p := p.Prime)).ne_zero)
  obtain ⟨inj,sj⟩ := Red.map_complete p R
  constructor
  · intro x y e
    change b*x = b*y at e
    apply Tilt.ext
    intro n
    have he : L x n = L y n := by
      apply br n
      change L b n * _ = _
      rw [← lm,e,lm]
    exact inj (by rw [← ln,← ln,he])
  · intro x hx
    have hx' : (p : PadicFinish p R) ∣ sharp x :=
      Red.zero.mp (by rw [hc,hx,map_zero])
    have hd (n) : L b n ∣ L x n :=
      dvd_root (n:=n) (by rwa [lp']) (by rwa [lp']) (by rwa [lp'])
    choose y hy using hd
    have yp n : y (n+1)^p = y n := by
      apply br n
      change L b n * _ = L b n * _
      rw [← hy n,← lp b n,← mul_pow,← hy,lp]
    choose z hz using fun n => sj (Red.of p _ (y n))
    have zp n : z (n+1) ^ p = z n :=
      inj (by rw [map_pow,hz,← map_pow,yp,hz])
    refine ⟨Tilt.seq z zp, Tilt.ext fun n => inj ?_⟩
    rw [map_mul, Tilt.at_seq,map_mul,hz,← ln,← ln,hy,map_mul]

end FontaineBase

end

end OAI.NumberTheory.Transcendence.Deep

end
end
