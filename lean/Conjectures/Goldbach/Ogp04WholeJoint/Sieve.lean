import Mathlib
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.IdealMertens

/-!
Joint and difference concentration for neighbouring principal ideals.
We use the ideal Mertens estimate from Maynard2020IncompleteNormFormsAsymptotic4k.
The sieve adapts our Anon04 argument to ideals. Ordering factors by norm
gives a scale decomposition. The off-diagonal terms of a centered square
are controlled by the residue class discrepancy in a coordinate box.
A Fourier estimate for the tilted ideal weights saves one square root
of the iterated logarithm per constrained variable. For passage to the
given region, the boundary has zero volume by a finite covering argument.
-/

namespace OgpIjoint
noncomputable section
open Finset Real UniqueFactorizationMonoid
open scoped Classical
variable {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R]
  [Module.Free ℤ R] [Module.Finite ℤ R]

scoped instance hfq (S : Type) [CommRing S] [IsDomain S] [Module.Finite ℤ S] :
    Ring.HasFiniteQuotients S := Ring.HasFiniteQuotients.of_module_finite ℤ S

def pr (z : R) : Ideal R := Ideal.span {z}
def pf (d : Ideal R) := (normalizedFactors d).toFinset
def om (a : Bool) (d : Ideal R) : ℤ :=
  if a then (normalizedFactors d).card else (pf d).card
def scale (X : ℕ) (A : ℝ) (k : ℕ) := exp (log (X : ℝ) / (A * k))
def limX (X : ℕ) := exp (log (X : ℝ) / 32)
def sm (Y : ℝ) (d : Ideal R) : Prop :=
  d ≠ 0 ∧ ∀ p ∈ pf d, (Ideal.absNorm p : ℝ) ≤ Y
def good (X : ℕ) (Y : ℝ) (k : ℕ) (d e : Ideal R) : Prop :=
  sm Y d ∧ sm Y e ∧ (Ideal.absNorm d : ℝ) * (Ideal.absNorm e : ℝ) ≤ limX X ∧
  (k = 1 ∨ log (X : ℝ) ≤ 64 * (log (Ideal.absNorm d : ℝ) + log (Ideal.absNorm e : ℝ)))
def plate (T : Finset R) (Y : ℝ) (d e : Ideal R) :=
  T.filter fun z => z ∈ d ∧ z+1 ∈ e ∧ ∀ p : Ideal R,
    Prime p → (Ideal.absNorm p : ℝ) ≤ Real.sqrt Y → ¬p ∣ d*e → z ∉ p ∧ z+1 ∉ p
def full (T : Finset R) := T.filter fun z => z ≠ 0 ∧ z+1 ≠ 0

def BoxSpec (T : Finset R) (n X : ℕ) (c : ℝ) (H : ℕ) (b : Module.Basis (Fin n) ℤ R) : Prop :=
  (∀ z ∈ full T, Ideal.absNorm (pr z) ≤ X^H ∧ Ideal.absNorm (pr (z+1)) ≤ X^H) ∧
  (∀ z : R, (∀ i, |b.repr z i| ≤ (X : ℤ)) → z ∈ T) ∧
  ∀ d : Ideal R, d ≠ 0 → Ideal.absNorm d ≤ X → ∀ a : R,
    |((T.filter (fun z => z - a ∈ d)).card : ℝ) -
      (2*(X:ℝ)+1)^n / (Ideal.absNorm d : ℝ)| ≤ c * (Ideal.absNorm d : ℝ) * (X:ℝ)^(n-1)

def atomW (Y : ℝ) (d : Ideal R) : ℝ :=
  1 / (Ideal.absNorm d : ℝ) * exp (log (Ideal.absNorm d : ℝ) / (16 * log Y)) *
    ∏ p ∈ pf d, (1+2/(Ideal.absNorm p : ℝ))

def cut (X : ℕ) (P : Finset (Ideal R)) :=
  P.powerset.filter fun s => (∏ p ∈ s, (Ideal.absNorm p : ℝ)) ≤ limX X

def W (X : ℕ) (P : Finset (Ideal R)) :=
  ∑ s ∈ cut X P, ∏ p ∈ s, 2 / (Ideal.absNorm p : ℝ)

variable (R)
def primes (Y : ℝ) : Finset (Ideal R) :=
  ((Ring.HasFiniteQuotients.finite_absNorm_le (S := R) ⌊Y⌋₊).toFinset).filter Prime
def Z (Y : ℝ) := exp (∑ p ∈ primes R Y, 1 / (Ideal.absNorm p : ℝ))
def Atom (C : ℝ) : Prop :=
  ∀ Y : ℝ, 2 ≤ Y → ∀ S : Finset (Ideal R), (∀ d ∈ S, sm Y d) →
    (∑ d ∈ S, atomW Y d) ≤ C * Z R Y ∧
    ∀ a : Bool, ∀ k : ℤ, (∀ d ∈ S, om a d = k) →
      (∑ d ∈ S, atomW Y d) ≤ C * Z R Y / sqrt (1 + log (log Y))
variable {R}

def Pre (T : Finset R) (X : ℕ) (A : ℝ) (B : ℕ) : Prop :=
  ∀ z ∈ full T, ∃ k : ℕ, 1 ≤ k ∧ 2 ≤ scale X A k ∧
     ∃ d e : Ideal R, good X (scale X A k) k d e ∧ z ∈ plate T (scale X A k) d e ∧
       ∀ a : Bool, |om a (pr z) - om a d| ≤ (B : ℤ) * k ∧
          |om a (pr (z+1)) - om a e| ≤ (B : ℤ) * k

def Bound (T : Finset R) (n X : ℕ) (A K : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → 2 ≤ scale X A k → ∀ d e : Ideal R, good X (scale X A k) k d e →
    ((plate T (scale X A k) d e).card : ℝ) ≤
      K * (X:ℝ)^n * exp (-(k:ℝ)/1024) / (Z R (scale X A k))^2 *
      atomW (scale X A k) d * atomW (scale X A k) e

def finalBound (T : Finset R) (n X : ℕ) (C : ℝ) : Prop :=
  ∀ i j : Bool,
  (∀ a b : ℤ, (((full T).filter (fun z => om i (pr z) = a ∧ om j (pr (z+1)) = b)).card : ℝ) ≤
      C * (X:ℝ)^n / log (log X)) ∧
  ∀ m : ℤ, (((full T).filter (fun z => om j (pr (z+1)) - om i (pr z) = m)).card : ℝ) ≤
      C * (X:ℝ)^n / sqrt (log (log X))
end
end OgpIjoint

namespace OgpIjoint
noncomputable section
open NumberField
open scoped nonZeroDivisors

theorem field_iso (R : Type) [CommRing R] [IsDedekindDomain R] [CharZero R] [Module.Finite ℤ R] :
    ∃ K : Type, ∃ _ : Field K, ∃ _ : NumberField K, Nonempty (R ≃+* 𝓞 K) := by
  let K := FractionRing R
  let : Algebra ℤ K := Ring.toIntAlgebra K
  have : NumberField K := { to_finiteDimensional := Module.Finite.of_isLocalization ℤ R ℤ⁰ }
  have : IsIntegralClosure R ℤ K := IsIntegralClosure.of_isIntegrallyClosed R ℤ K
  exact ⟨K,inferInstance,inferInstance,⟨(RingOfIntegers.equiv (K := K) R).symm⟩⟩

variable {R S : Type} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]

theorem norm_map [Infinite R] [Infinite S] (e : R ≃+* S) (d : Ideal R) :
    Ideal.absNorm (d.map e) = Ideal.absNorm d := by
  rw [Ideal.absNorm_apply,Ideal.absNorm_apply]
  exact Nat.card_congr (Ideal.quotientEquiv d _ e rfl).toEquiv.symm

theorem prime_map (e : R ≃+* S) {d : Ideal R} (h : Prime d) : Prime (d.map e) := by
  have := Ideal.isPrime_of_prime h
  have hd : d.map e ≠ ⊥ := mt (Ideal.map_eq_bot_iff_of_injective e.injective).mp h.ne_zero
  exact Ideal.prime_of_isPrime hd inferInstance


omit [IsDedekindDomain R] [IsDedekindDomain S] in
theorem map_inj (e : R ≃+* S) : Function.Injective (Ideal.map e) := by
  intro d f h
  have he := congrArg (Ideal.map (e.symm : S →+* R)) h
  change Ideal.map (e.symm : S →+* R) (Ideal.map (e : R →+* S) d) =
    Ideal.map (e.symm : S →+* R) (Ideal.map (e : R →+* S) f) at he
  rwa [Ideal.map_of_equiv,Ideal.map_of_equiv] at he

end
end OgpIjoint

namespace OgpIjoint
noncomputable section
open Finset Real
open scoped Classical
variable {R : Type} [CommRing R] [IsDedekindDomain R]

open Filter NumberField

def cardCtl (R : Type) [CommRing R] [IsDedekindDomain R] (C : ℝ) : Prop :=
  ∀ H : ℝ, 1 ≤ H → ∀ s : Finset (Ideal R),
    (∀ d ∈ s, (Ideal.absNorm d : ℝ) ≤ H) → (s.card : ℝ) ≤ C * H

lemma count_int (K : Type) [Field K] [NumberField K] : ∃ C : ℝ, 0 < C ∧ cardCtl (𝓞 K) C := by
  let F (h : ℝ) := (Nat.card {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ h} : ℝ)
  obtain ⟨L,hL⟩ : ∃ L : ℝ, Tendsto (fun h : ℝ => F h / h) atTop (nhds L) :=
    ⟨_,NumberField.Ideal.tendsto_norm_le_div_atTop K⟩
  obtain ⟨x,hx⟩ := eventually_atTop.mp (hL.eventually (gt_mem_nhds (show L < |L|+1 from
    lt_of_le_of_lt (le_abs_self L) (lt_add_one _))))
  let A := max 1 x
  refine ⟨(|L|+1)*A, by have ha : 1 ≤ A := le_max_left _ _; exact mul_pos (by positivity) (by linarith),?_⟩
  intro H hH s hs
  let D := A*H
  have ha : 1 ≤ A := le_max_left _ _
  have hd : H ≤ D := le_mul_of_one_le_left (by linarith) ha
  have hd0 : 0 < D := by linarith
  have hD : x ≤ D := (le_max_right 1 x).trans (le_mul_of_one_le_right (by linarith) hH)
  have hFin : {I : Ideal (𝓞 K) | (Ideal.absNorm I : ℝ) ≤ D}.Finite :=
    (Ring.HasFiniteQuotients.finite_absNorm_le ⌊D⌋₊).subset (fun _ h => Nat.le_floor h)
  have hc : (s.card : ℝ) ≤ F D := by
    have cc : s ⊆ hFin.toFinset := by
      intro d hm;exact hFin.mem_toFinset.mpr ((hs d hm).trans hd)
    have hcard := Finset.card_le_card cc
    rw [← Set.ncard_eq_toFinset_card _ hFin] at hcard
    unfold F
    rw [← Nat.card_coe_set_eq] at hcard
    exact_mod_cast hcard
  have hb : F D / D < |L|+1 := hx D hD
  refine hc.trans ((le_of_lt ((div_lt_iff₀ hd0).mp hb)).trans ?_)
  exact le_of_eq (mul_assoc _ _ _).symm

variable (R) [CharZero R] [Module.Finite ℤ R] in
lemma count_ring : ∃ C : ℝ, 0 < C ∧ cardCtl R C := by
  obtain ⟨K,_,_,⟨e⟩⟩ := field_iso R
  obtain ⟨C,hC,h⟩ := count_int K
  refine ⟨C,hC,?_⟩
  intro H hH s hs
  have hh := h H hH (s.image (Ideal.map e)) (by
    intro J hJ
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hJ
    rw [norm_map]
    exact hs d hd)
  rwa [card_image_of_injective _ (map_inj e)] at hh
end
end OgpIjoint

namespace OgpIjoint
noncomputable section
open Finset UniqueFactorizationMonoid
open scoped Classical
variable {R : Type} [CommRing R] [IsDedekindDomain R] [Module.Finite ℤ R]

omit [Module.Finite ℤ R] in
lemma pf_mul {d e : Ideal R} (hd : d ≠ 0) (he : e ≠ 0) :
    pf (d * e) = pf d ∪ pf e := by
  rw [pf, pf, pf, normalizedFactors_mul hd he, Multiset.toFinset_add]

omit [Module.Finite ℤ R] in
lemma pf_prime {p : Ideal R} (hp : Prime p) : pf p = {p} := by
  simp [pf, normalizedFactors_irreducible hp.irreducible, normalize_eq]

omit [Module.Finite ℤ R] in
lemma mem_pf {d p : Ideal R} (hd : d ≠ 0) : p ∈ pf d ↔ Prime p ∧ p ∣ d := by
  rw [pf, Multiset.mem_toFinset, UniqueFactorizationMonoid.mem_normalizedFactors_iff hd]

lemma gnorm_pos_iff (p : Ideal R) : 0 < Ideal.absNorm p ↔ p ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.zero_eq_bot]

lemma gnorm_prime_ge_two {p : Ideal R} (hp : Prime p) : 2 ≤ Ideal.absNorm p := by
  have hn := (gnorm_pos_iff p).mpr hp.ne_zero
  have hu : Ideal.absNorm p ≠ 1 := by
    intro h
    have h1 : p = 1 := (Ideal.absNorm_eq_one_iff.mp h).trans Ideal.one_eq_top.symm
    exact hp.not_isUnit (h1 ▸ isUnit_one)
  omega

omit [Module.Finite ℤ R] in
lemma om_mul_coprime (a : Bool) {d e : Ideal R} (hd : d ≠ 0) (he : e ≠ 0)
    (h : IsRelPrime d e) : om a (d * e) = om a d + om a e := by
  have hu := Multiset.disjoint_toFinset.mpr (disjoint_normalizedFactors h)
  cases a
  · simp only [om, pf, Bool.false_eq_true, ite_false, normalizedFactors_mul hd he,
      Multiset.toFinset_add, card_union_of_disjoint hu, Nat.cast_add]
  · simp [om, normalizedFactors_mul hd he]

omit [Module.Finite ℤ R] in
lemma om_prime_pow (a : Bool) {p : Ideal R} (hp : Prime p) (i : ℕ) :
    om a (p ^ i) = ((if a then i else if i = 0 then 0 else 1 : ℕ) : ℤ) := by
  have hf : normalizedFactors (p ^ i) = Multiset.replicate i p := by
    rw [hp.irreducible.normalizedFactors_pow, normalize_eq]
  have ht : (normalizedFactors (p ^ i)).toFinset = if i = 0 then ∅ else {p} := by
    ext q
    rw [hf, Multiset.mem_toFinset, Multiset.mem_replicate]
    split <;> simp_all
  cases a
  · simp only [om, pf, Bool.false_eq_true, ite_false, ht]
    split <;> simp
  · simp [om, hf]

lemma mem_primes {p : Ideal R} {Y : ℝ} : p ∈ primes R Y ↔ Prime p ∧ (Ideal.absNorm p : ℝ) ≤ Y := by
  rw [primes, mem_filter, Set.Finite.mem_toFinset]
  change Ideal.absNorm p ≤ ⌊Y⌋₊ ∧ Prime p ↔ _
  constructor
  · rintro ⟨h,hp⟩
    have hY : 0 ≤ Y := by
      by_contra! hl
      rw [Nat.floor_of_nonpos hl.le] at h
      exact (gnorm_pos_iff p).mpr hp.ne_zero |>.not_ge h
    exact ⟨hp, (Nat.le_floor_iff hY).mp h⟩
  · exact fun h => ⟨Nat.le_floor h.2, h.1⟩

end
end OgpIjoint

namespace OgpIjoint
noncomputable section
open Finset Real
open scoped Classical
variable {R : Type} [CommRing R] [IsDedekindDomain R]

def cls (B : Finset R) (d : Ideal R) (a : R) : Finset R :=
    B.filter fun z => z - a ∈ d

omit [IsDedekindDomain R] in
lemma crt {d p : Ideal R} (h : d ⊔ p = ⊤) (a b : R) :
    ∃ c : R, ∀ z : R, (z-a ∈ d ∧ z-b ∈ p) ↔ z-c ∈ d*p := by
  have hm : b-a ∈ d ⊔ p := by rw [h]; trivial
  obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp hm
  refine ⟨a+x,fun z => ?_⟩
  rw [Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr h), Ideal.mem_inf]
  have hd : a+x-a ∈ d := by simpa using hx
  have hp : a+x-b ∈ p := by rw [show a+x-b = -y by linear_combination hxy];exact p.neg_mem hy
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨by simpa [sub_add_eq_sub_sub] using d.sub_mem ha hd, by simpa using p.sub_mem hb hp⟩
  · rintro ⟨ha,hb⟩
    exact ⟨by simpa [sub_add_eq_sub_sub] using d.add_mem ha hd,by simpa using p.add_mem hb hp⟩

lemma sup_prime {p d : Ideal R} (hp : Prime p) (hd : ¬p ∣ d) : d ⊔ p = ⊤ := by
  have h := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  by_contra h'
  exact hd (Ideal.dvd_iff_le.mpr (le_sup_left.trans (h.eq_of_le h' le_sup_right).ge))

def rho (p : Ideal R) := 2 / (Ideal.absNorm p : ℝ)
def hit (p : Ideal R) (z : R) : ℝ :=
  (if z ∈ p then 1 else 0) + (if z+1 ∈ p then 1 else 0)
def cent (p : Ideal R) (z : R) : ℝ := rho p - hit p z

variable [Module.Finite ℤ R]
lemma rho_range {p : (Ideal R)} (hp : Prime p) :
    0 ≤ rho p ∧ rho p ≤ 1 := by
  have h : 2 ≤ (Ideal.absNorm p : ℝ) := by exact_mod_cast gnorm_prime_ge_two hp
  exact ⟨by unfold rho; positivity, (div_le_iff₀ (by linarith : (0:ℝ) < Ideal.absNorm p)).mpr (by linarith)⟩

omit [Module.Finite ℤ R] in
lemma hit_sq {p : (Ideal R)} (hp : Prime p) (z : R) :
    hit p z ^ 2 = hit p z := by
  by_cases h : z ∈ p
  · have h' : ¬z+1 ∈ p := fun hd =>
      (Ideal.isPrime_of_prime hp).one_notMem (by simpa using p.sub_mem hd h)
    simp [hit,h,h']
  · by_cases h' : z+1 ∈ p <;> simp [hit,h,h']

def alpha (T : Finset (Ideal R)) (p : (Ideal R)) :=
  if p ∈ T then rho p ^ 2 else rho p
def beta (T : Finset (Ideal R)) (p : (Ideal R)) :=
  if p ∈ T then 1 - 2*rho p else -1
def loc (T : Finset (Ideal R)) (p : Ideal R) (z : R) : ℝ :=
  if p ∈ T then (cent p z)^2 else cent p z
def av (T : Finset (Ideal R)) (p : (Ideal R)) :=
  alpha T p + beta T p * rho p

omit [Module.Finite ℤ R] in
lemma loc_eq (T : Finset (Ideal R)) {p : (Ideal R)} (hp : Prime p)
    (z : R) : loc T p z = alpha T p + beta T p * hit p z := by
  by_cases h : p ∈ T
  · simp only [loc,cent,alpha,beta,h,ite_true]
    linear_combination hit_sq hp z
  · simp only [loc,cent,alpha,beta,h,ite_false]; ring

lemma ab_le (T : Finset (Ideal R)) {p : (Ideal R)} (hp : Prime p) :
    |alpha T p| ≤ 1 ∧ |beta T p| ≤ 1 := by
  obtain ⟨h,h'⟩ := rho_range hp
  by_cases hb : p ∈ T <;> simp only [alpha,beta,hb,ite_true,ite_false,abs_le] <;>
    constructor <;> constructor <;> nlinarith

omit [Module.Finite ℤ R] [IsDedekindDomain R] in
lemma hit_sum {d p : (Ideal R)} (h : d ⊔ p = ⊤) (X : Finset R) (a : R)
    (f : R → ℝ) : ∃ b c : R,
    ∑ z ∈ cls X d a, hit p z * f z =
    ∑ z ∈ cls X (d*p) b, f z + ∑ z ∈ cls X (d*p) c, f z := by
  obtain ⟨b,hb⟩ := crt h a 0
  obtain ⟨c,hc⟩ := crt h a (-1)
  have h1 : (cls X d a).filter (fun z => z ∈ p) = cls X (d*p) b := by
    ext z; simp [cls, ← hb, and_assoc]
  have h2 : (cls X d a).filter (fun z => z+1 ∈ p) = cls X (d*p) c := by
    ext z; simp [cls, ← hc, and_assoc]
  refine ⟨b,c,?_⟩
  rw [← h1,← h2, sum_filter,sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun z _ => by simp [hit,add_mul,ite_mul]



def Dist (B : Finset R) (L M E : ℝ) : Prop :=
  ∀ d : Ideal R, d ≠ 0 → (Ideal.absNorm d : ℝ) ≤ L → ∀ a : R,
    |((cls B d a).card : ℝ) - M / (Ideal.absNorm d : ℝ)| ≤ E

lemma ortho {B : Finset R} {L V E : ℝ} (hb : Dist B L V E) (T s : Finset (Ideal R))
    (d : Ideal R) (a : R) (hd : d ≠ 0)
    (hs : ∀ p ∈ s, Prime p ∧ ¬p ∣ d)
    (hl : (Ideal.absNorm d : ℝ) * (∏ p ∈ s, (Ideal.absNorm p : ℝ)) ≤ L) :
    |(∑ z ∈ cls B d a, ∏ p ∈ s, loc T p z) -
      V / (Ideal.absNorm d : ℝ) * ∏ p ∈ s, av T p| ≤ E * 3^s.card := by
  induction s using Finset.induction_on generalizing d a with
  | empty =>
    simp only [prod_empty, sum_const, nsmul_eq_mul,mul_one,card_empty,pow_zero] at hl ⊢
    exact hb d hd hl a
  | @insert p s hp ih =>
    obtain ⟨hpp,hpd⟩ := hs p (mem_insert_self _ _)
    have hs' : ∀ q ∈ s, Prime q ∧ ¬q ∣ d := fun q hq => hs q (mem_insert_of_mem hq)
    have hs'' : ∀ q ∈ s, Prime q ∧ ¬q ∣ (d*p) := by
      intro q hq
      obtain ⟨hqp,hqd⟩ := hs' q hq
      refine ⟨hqp,fun h => (hqp.dvd_or_dvd h).elim hqd ?_⟩
      intro hqp'
      have e := associated_iff_eq.mp ((hqp.dvd_prime_iff_associated hpp).mp hqp')
      exact hp (e ▸ hq)
    let f := fun z => ∏ q ∈ s, loc T q z
    obtain ⟨b,c,hbc⟩ := hit_sum (sup_prime hpp hpd) B a f
    have hd' := mul_ne_zero hd hpp.ne_zero
    rw [prod_insert hp,← mul_assoc] at hl
    have hl' : (Ideal.absNorm (d*p) : ℝ) * (∏ p ∈ s, (Ideal.absNorm p : ℝ)) ≤ L := by
      rw [map_mul,Nat.cast_mul];exact hl
    have hl0 : (Ideal.absNorm d : ℝ) * (∏ p ∈ s, (Ideal.absNorm p : ℝ)) ≤ L := by
      apply le_trans _ hl
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
        (by exact_mod_cast (gnorm_pos_iff p).mpr hpp.ne_zero)) (by positivity)
    have h1 := ih d a hd hs' hl0
    have h2 := ih (d*p) b hd' hs'' hl'
    have h3 := ih (d*p) c hd' hs'' hl'
    let A := ∏ q ∈ s, av T q
    let M := V / (Ideal.absNorm d : ℝ) * A
    let N := V / (Ideal.absNorm (d*p) : ℝ) * A
    have hav : V / (Ideal.absNorm d : ℝ) * (av T p * A) =
        alpha T p * M + beta T p * (N+N) := by
      unfold M N av rho
      rw [map_mul, Nat.cast_mul, ← div_div]
      ring
    rw [prod_insert hp, card_insert_of_notMem hp, pow_succ]
    simp only [prod_insert hp,loc_eq T hpp,add_mul,mul_assoc (beta T p),sum_add_distrib,← mul_sum]
    change |alpha T p * (∑ z ∈ cls B d a, f z) + beta T p *
      (∑ z ∈ cls B d a, hit p z * f z) - _| ≤ _
    rw [hbc, hav, add_sub_add_comm, ← mul_sub, ← mul_sub, show ∀ u v : ℝ, u + v - (N + N) = u - N + (v - N) from fun u v => by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    obtain ⟨ha,hb⟩ := ab_le T hpp
    refine (add_le_add (mul_le_mul ha h1 (abs_nonneg _) zero_le_one)
      (mul_le_mul hb ((abs_add_le _ _).trans (add_le_add h2 h3)) (abs_nonneg _) zero_le_one)).trans ?_
    exact le_of_eq (by ring)

end
end OgpIjoint

namespace OgpIjoint
noncomputable section
open Finset Real
open scoped Classical
variable {R : Type} [CommRing R] [IsDedekindDomain R]

lemma cut_sub {X : ℕ} {P s : Finset (Ideal R)} (h : s ∈ cut X P) : s ⊆ P :=
  mem_powerset.mp (mem_filter.mp h).1

lemma lim_one {X : ℕ} (hx : 1 ≤ X) : 1 ≤ limX X :=
  one_le_exp (div_nonneg (log_nonneg (by exact_mod_cast hx)) (by norm_num))


lemma prod_det {s : Finset (Ideal R)} (hs : ∀ p ∈ s, Prime p)
    {p : Ideal R} (hp : Prime p) : p ∣ (∏ x ∈ s, x) ↔ p ∈ s := by
  rw [hp.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q,hq,h⟩
    rw [associated_iff_eq.mp ((hp.dvd_prime_iff_associated (hs q hq)).mp h)]
    exact hq
  · exact fun h => ⟨p,h,dvd_refl p⟩

lemma cut_card {X : ℕ} (hx : 1 ≤ X) {P : Finset (Ideal R)}
    (hP : ∀ p ∈ P, Prime p) {C : ℝ} (hc : cardCtl R C) :
    ((cut X P).card : ℝ) ≤ C * limX X := by
  let f := fun s : Finset (Ideal R) => ∏ p ∈ s, p
  have hs {s : Finset (Ideal R)} (h : s ∈ cut X P) : ∀ p ∈ s, Prime p :=
    fun p hp => hP p (cut_sub h hp)
  have hsub {s t : Finset (Ideal R)} (h : s ∈ cut X P) (g : t ∈ cut X P)
      (e : f s = f t) : s ⊆ t := by
    intro p hp
    have hh := hs h p hp
    exact (prod_det (hs g) hh).mp (show p ∣ f t by rw [← e]; exact (prod_det (hs h) hh).mpr hp)
  have hi : Set.InjOn f ↑(cut X P) := fun _ h _ g e => Subset.antisymm
    (hsub h g e) (hsub g h e.symm)
  rw [← card_image_of_injOn hi]
  refine hc _ (lim_one hx) _ ?_
  intro J hJ
  obtain ⟨s,h,rfl⟩ := mem_image.mp hJ
  unfold f
  rw [map_prod,Nat.cast_prod]
  exact (mem_filter.mp h).2

lemma W_one {X : ℕ} (hx : 1 ≤ X) (P : Finset (Ideal R)) : 1 ≤ W X P := by
  have hh : ∅ ∈ cut X P := mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _),by rw [prod_empty];exact lim_one hx⟩
  have h := single_le_sum (f := fun s : Finset (Ideal R) => ∏ p ∈ s, 2 / (Ideal.absNorm p : ℝ))
    (fun s _ => by positivity) hh
  rw [prod_empty] at h
  exact h

variable [Module.Finite ℤ R]

lemma err_cut {X : ℕ} {P s : Finset (Ideal R)} (hP : ∀ p ∈ P, Prime p)
    (h : s ∈ cut X P) : (3:ℝ)^s.card ≤ (limX X)^2 := by
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (mem_filter.mp h).2 2)
  rw [← prod_pow]
  calc
    _ = ∏ _ ∈ s, (3:ℝ) := by rw [prod_const]
    _ ≤ _ := by
      refine prod_le_prod₀ (fun _ _ => by norm_num) fun p hp => ?_
      have : (2:ℝ) ≤ Ideal.absNorm p := by exact_mod_cast gnorm_prime_ge_two (hP p (cut_sub h hp))
      nlinarith

omit [Module.Finite ℤ R] in
lemma cent_prod (s t : Finset (Ideal R)) (z : R) :
    (∏ p ∈ s, cent p z) * (∏ p ∈ t, cent p z) =
    ∏ p ∈ s ∪ t, loc (s ∩ t) p z := by
  rw [← prod_union_inter]
  have h : (s ∪ t).filter (fun p => p ∈ s ∩ t) = s ∩ t := by ext; simp; tauto
  conv_lhs =>
    rhs
    rw [← h, prod_filter]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  by_cases hp : p ∈ s ∩ t <;> simp [hp,loc,sq]

lemma av_prod (s t : Finset (Ideal R)) (hs : ∀ p ∈ s, Prime p) :
    (∏ p ∈ s ∪ t, av (s ∩ t) p) ≤ if s = t then ∏ p ∈ s, rho p else 0 := by
  split
  next h =>
    subst t
    rw [union_idempotent,inter_self]
    have eq (p : Ideal R) (hp : p ∈ s) : av s p = rho p * (1-rho p) := by
      simp only [av,alpha,beta,hp,ite_true];ring
    refine prod_le_prod₀ ?_ ?_
    · intro p hp
      rw [eq p hp]
      exact mul_nonneg (rho_range (hs p hp)).1 (sub_nonneg.mpr (rho_range (hs p hp)).2)
    · intro p hp
      rw [eq p hp]
      nlinarith [sq_nonneg (rho p)]
  next hn =>
    have h : ∃ p ∈ s ∪ t, p ∉ s ∩ t := by
      by_contra! h
      apply hn
      ext p
      exact ⟨fun hp => (mem_inter.mp (h p (mem_union_left _ hp))).2,
        fun hp => (mem_inter.mp (h p (mem_union_right _ hp))).1⟩
    obtain ⟨p,hp,hn⟩ := h
    exact le_of_eq (prod_eq_zero hp (by simp [av,alpha,beta,hn]))

end
end OgpIjoint

namespace OgpIjoint
noncomputable section
open Finset Real
open scoped Classical
variable {R : Type} [CommRing R] [IsDedekindDomain R]

def kern (X : ℕ) (P : Finset (Ideal R)) (z : R) :=
  ∑ s ∈ cut X P, ∏ p ∈ s, cent p z

lemma kern_eq {X : ℕ} {P : Finset (Ideal R)} {z : R}
    (hz : ∀ p ∈ P, z ∉ p ∧ z+1 ∉ p) : kern X P z = W X P := by
  refine sum_congr rfl fun s hs => prod_congr rfl fun p hp => ?_
  obtain ⟨h1,h2⟩ := hz p (cut_sub hs hp)
  simp [cent,rho,hit,h1,h2]

variable [Module.Finite ℤ R]

lemma union_prod {s t : Finset (Ideal R)}
    (ht : ∀ p ∈ t, Prime p) :
    (∏ p ∈ s ∪ t, (Ideal.absNorm p : ℝ)) ≤
    (∏ p ∈ s, (Ideal.absNorm p : ℝ)) * (∏ p ∈ t, (Ideal.absNorm p : ℝ)) := by
  rw [← prod_union_inter]
  refine le_mul_of_one_le_right (by positivity) ?_
  rw [← Nat.cast_prod]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr (by
    intro p hp
    exact Nat.ne_of_gt ((gnorm_pos_iff p).mpr (ht p (mem_inter.mp hp).2).ne_zero)))

lemma pair_le {X : ℕ} {P : Finset (Ideal R)} {d : Ideal R} {a : R}
    {B : Finset R} {V E : ℝ} (hV : 0 ≤ V) (hE : 0 ≤ E)
    (hb : Dist B ((limX X)^3) V E) (hl : (Ideal.absNorm d : ℝ) ≤ limX X)
    (hd : d ≠ 0) (hP : ∀ p ∈ P, Prime p ∧ ¬p ∣ d)
    (s : Finset (Ideal R)) (hs : s ∈ cut X P) (t : Finset (Ideal R))
    (ht : t ∈ cut X P) :
    (∑ z ∈ cls B d a, (∏ p ∈ s, cent p z) * (∏ p ∈ t, cent p z)) ≤
    V / (Ideal.absNorm d : ℝ) * (if s = t then ∏ p ∈ s, rho p else 0) +
      E * (limX X)^4 := by
  have hh (p : Ideal R) (hp : p ∈ P) := (hP p hp).1
  have hv : 0 < limX X := exp_pos _
  have hj : (Ideal.absNorm d : ℝ) * (∏ p ∈ s ∪ t, (Ideal.absNorm p : ℝ)) ≤ (limX X)^3 := by
    have hst := union_prod (s := s) (t := t) (fun p hp => hh p (cut_sub ht hp))
    refine (mul_le_mul hl (hst.trans (mul_le_mul (mem_filter.mp hs).2 (mem_filter.mp ht).2
      (by positivity) hv.le)) (by positivity) hv.le).trans ?_
    exact le_of_eq (by ring)
  have h := ortho hb (s ∩ t) (s ∪ t) d a hd
    (fun p hp => hP p (union_subset (cut_sub hs) (cut_sub ht) hp)) hj
  simp_rw [cent_prod]
  refine le_trans (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) h))
    (add_le_add (mul_le_mul_of_nonneg_left (av_prod s t
      (fun p hp => (hP p (cut_sub hs hp)).1)) (by positivity))
      (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  calc
    _ ≤ (3:ℝ)^(s.card+t.card) := pow_le_pow_right₀ (by norm_num) (card_union_le _ _)
    _ = 3^s.card * 3^t.card := pow_add _ _ _
    _ ≤ (limX X)^2 * (limX X)^2 := mul_le_mul (err_cut hh hs) (err_cut hh ht)
      (by positivity) (by positivity)
    _ = _ := by ring

lemma kern_upper {C : ℝ} (hc0 : 0 < C) (hct : cardCtl R C) {X : ℕ} (hx : 1 ≤ X) {P : Finset (Ideal R)} {d : Ideal R} {a : R}
    {B : Finset R} {V E : ℝ} (hV : 0 ≤ V) (hE : 0 ≤ E)
    (hb : Dist B ((limX X)^3) V E) (hl : (Ideal.absNorm d : ℝ) ≤ limX X)
    (hd : d ≠ 0) (hP : ∀ p ∈ P, Prime p ∧ ¬p ∣ d) :
    (∑ z ∈ cls B d a, (kern X P z)^2) ≤
    V / (Ideal.absNorm d : ℝ) * W X P +
      C^2 * E * (limX X)^6 := by
  let S := cut X P
  let F (s : Finset (Ideal R)) (z : R) := ∏ p ∈ s, cent p z
  have he : (∑ z ∈ cls B d a, (kern X P z)^2) =
      ∑ s ∈ S, ∑ t ∈ S, ∑ z ∈ cls B d a, F s z * F t z := by
    simp only [kern,sq,sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he]
  refine le_trans (sum_le_sum fun s hs => sum_le_sum fun t ht =>
    pair_le (a := a) hV hE hb hl hd hP s hs t ht) ?_
  let M := V / (Ideal.absNorm d : ℝ)
  let EE := E * (limX X)^4
  have eq (s : Finset (Ideal R)) (hs : s ∈ S) :
      (∑ t ∈ S, (M * (if s = t then ∏ p ∈ s, rho p else 0) + EE)) =
      M * (∏ p ∈ s, rho p) + S.card * EE := by
    rw [sum_add_distrib, ← mul_sum, sum_ite_eq, ite_eq_left hs, sum_const, nsmul_eq_mul]
  change (∑ s ∈ S, ∑ t ∈ S, (M * (if s = t then ∏ p ∈ s, rho p else 0) + EE)) ≤ _
  rw [sum_congr rfl eq, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  refine add_le_add (le_refl _) ?_
  have hc : (S.card : ℝ) ≤ C * limX X := cut_card hx (fun p hp => (hP p hp).1) hct
  have hh : 0 < limX X := exp_pos _
  calc
    (S.card : ℝ) * (S.card * EE) ≤ (C * limX X) * (C * limX X * EE) := by
      have : 0 ≤ EE := by unfold EE; positivity
      gcongr
    _ = _ := by unfold EE;ring

end
end OgpIjoint

namespace OgpIjoint
noncomputable section
open Finset Real
open scoped Classical
variable {R : Type} [CommRing R] [IsDedekindDomain R]

variable [Module.Finite ℤ R]

lemma lim_pow {X j : ℕ} (hx : 1 ≤ X) (hj : j ≤ 32) : (limX X)^j ≤ (X:ℝ) := by
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : (0:ℝ) < X := by linarith
  rw [limX,← Real.exp_nat_mul]
  refine (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log hx0)
  have hj' : (j:ℝ) ≤ 32 := by exact_mod_cast hj
  nlinarith [log_nonneg hx']

lemma err_bound {X n : ℕ} (hx : 1 ≤ X) (hn : 0 < n) {D C c : ℝ} (hc : 0 < c)
    (hd : 0 < D) (hb : D ≤ limX X) :
    C^2 * (c * (limX X)^3 * (X:ℝ)^(n-1)) * (limX X)^6 ≤ C^2 * c * (X:ℝ)^n / D := by
  have hh : 0 < limX X := exp_pos _
  apply (le_div_iff₀ hd).mpr
  calc
    _ ≤ C^2 * (c * (limX X)^3 * (X:ℝ)^(n-1)) * (limX X)^6 * limX X := by gcongr
    _ = C^2 * c * ((limX X)^10 * (X:ℝ)^(n-1)) := by ring
    _ ≤ C^2 * c * ((X:ℝ) * (X:ℝ)^(n-1)) := by gcongr; exact lim_pow hx (by decide)
    _ = _ := by rw [← pow_succ', Nat.sub_add_cancel hn]

theorem raw_main [CharZero R] (n : ℕ) (b : Module.Basis (Fin n) ℤ R) (hn : 0 < n)
    (c : ℝ) (hc : 0 < c) (H : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 4 ≤ X → ∀ T : Finset R,
      BoxSpec T n X c H b → ∀ Y : ℝ, 2 ≤ Y →
      ∀ (k : ℕ) (d e : Ideal R), good X Y k d e →
        ((plate T Y d e).card : ℝ) *
          W X ((primes R (Real.sqrt Y)).filter (fun p => ¬p ∣ d*e)) ≤
            C * (X:ℝ)^n / ((Ideal.absNorm d : ℝ) * (Ideal.absNorm e : ℝ)) := by
  obtain ⟨C,hC,hct⟩ := count_ring R
  refine ⟨3^n + C^2*c,by positivity,?_⟩
  intro X hx T ht Y _ k d e h
  have hx1 : 1 ≤ X := by omega
  have hh : 0 < limX X := exp_pos _
  let P := (primes R (Real.sqrt Y)).filter (fun p => ¬p ∣ d*e)
  have hde := mul_ne_zero h.1.1 h.2.1.1
  have hb : (Ideal.absNorm (d*e) : ℝ) ≤ limX X := by
    rw [map_mul,Nat.cast_mul];exact h.2.2.1
  rcases (plate T Y d e).eq_empty_or_nonempty with hem|⟨z,hz⟩
  · rw [hem,card_empty,Nat.cast_zero,zero_mul]
    positivity
  obtain ⟨_,h1,h2,_⟩ := mem_filter.mp hz
  have hco : d ⊔ e = ⊤ := by
    have hz1 : z ∈ d ⊔ e := (show d ≤ d ⊔ e from le_sup_left) h1
    have hz2 : z + 1 ∈ d ⊔ e := (show e ≤ d ⊔ e from le_sup_right) h2
    have hu : (1:R) ∈ d ⊔ e := by simpa using (d ⊔ e).sub_mem hz2 hz1
    apply top_unique
    intro r _
    simpa using (d ⊔ e).mul_mem_left r hu
  obtain ⟨a,ha⟩ := crt hco 0 (-1)
  have hP : ∀ p ∈ P, Prime p ∧ ¬p ∣ d*e := by
    intro p hp
    exact ⟨(mem_primes.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
  have hs : plate T Y d e ⊆ cls T (d*e) a := by
    intro w hw
    obtain ⟨hg,hw1,hw2,_⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hg,(ha w).mp (by simpa using And.intro hw1 hw2)⟩
  have hz' : ∀ w ∈ plate T Y d e, ∀ p ∈ P, w ∉ p ∧ w+1 ∉ p := by
    intro w hw p hp
    exact (mem_filter.mp hw).2.2.2 p (hP p hp).1
      (mem_primes.mp (mem_filter.mp hp).1).2 (hP p hp).2
  have hl : ((plate T Y d e).card : ℝ) * (W X P)^2 ≤ ∑ w ∈ cls T (d*e) a, (kern X P w)^2 := by
    refine le_trans (b := ∑ w ∈ plate T Y d e, (kern X P w)^2) ?_
      (sum_le_sum_of_subset_of_nonneg hs (fun w _ _ => sq_nonneg _))
    rw [sum_congr rfl (fun w hm => congrArg (fun x : ℝ => x^2) (kern_eq (hz' w hm)))]
    simp
  have hdist : Dist T ((limX X)^3) ((2*(X:ℝ)+1)^n) (c*(limX X)^3*(X:ℝ)^(n-1)) := by
    intro f hf hfl w
    have hfx : Ideal.absNorm f ≤ X := by exact_mod_cast hfl.trans (lim_pow hx1 (by decide))
    exact (ht.2.2 f hf hfx w).trans (by gcongr)
  have hu := kern_upper (a := a) hC hct hx1 (by positivity) (by positivity) hdist hb hde hP
  have hw := W_one hx1 P
  have hp : (0:ℝ) < Ideal.absNorm (d*e) := by exact_mod_cast (gnorm_pos_iff _).mpr hde
  have he := (err_bound (C := C) hx1 hn hc hp hb).trans
    (le_mul_of_one_le_right (by positivity) hw)
  have hvol : (2*(X:ℝ)+1)^n ≤ 3^n*(X:ℝ)^n := by
    rw [← mul_pow]
    have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx1
    gcongr
    linarith
  rw [← Nat.cast_mul,← map_mul]
  apply le_of_mul_le_mul_right _ (show 0 < W X P by linarith)
  rw [mul_assoc,← sq]
  refine hl.trans (hu.trans ((add_le_add (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hvol hp.le) (by linarith : 0 ≤ W X P)) he).trans ?_))
  exact le_of_eq (by ring)

end
end OgpIjoint

namespace OgpIjoint
noncomputable section
open Finset Real UniqueFactorizationMonoid
open scoped Classical

variable {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R] [Module.Free ℤ R]
  [Module.Finite ℤ R]

def aq (p : Ideal R) : ℝ := 1 / (Ideal.absNorm p : ℝ)
def ar (Y : ℝ) (p : Ideal R) : ℝ := log (Ideal.absNorm p : ℝ) / (16 * log Y)

omit [CharZero R] [Module.Free ℤ R] in
lemma atomP_mem {Y : ℝ} {p : Ideal R} (hp : p ∈ primes R Y) :
    Prime p ∧ (Ideal.absNorm p : ℝ) ≤ Y := mem_primes.mp hp

omit [CharZero R] in
private lemma prime_log {s : Finset (Ideal R)} (hs : ∀ p ∈ s, Prime p)
    {m : ℕ} (hm : 0 < m) (hd : ∀ p ∈ s, Ideal.absNorm p ∣ m) :
    ∑ p ∈ s, log (Ideal.absNorm p : ℝ) ≤ (Module.finrank ℤ R : ℝ) * log m := by
  have hp : (∏ p ∈ s, p) ∣ Ideal.span {(m : R)} := by
    refine prod_primes_dvd _ hs ?_
    intro p h
    obtain ⟨k,hk⟩ := hd p h
    rw [Ideal.dvd_span_singleton,hk,Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem p)
  have hn : Ideal.absNorm (∏ p ∈ s, p) ∣ Ideal.absNorm (Ideal.span {(m:R)}) := map_dvd Ideal.absNorm hp
  rw [map_prod,Ideal.absNorm_span_natCast] at hn
  have hle := Nat.le_of_dvd (pow_pos hm _) hn
  have hpos (p) (hp : p ∈ s) : 0 < (Ideal.absNorm p : ℝ) :=
    by exact_mod_cast (gnorm_pos_iff p).mpr (hs p hp).ne_zero
  have hc : ∏ p ∈ s, (Ideal.absNorm p : ℝ) ≤ (m:ℝ)^(Module.finrank ℤ R) := by
    exact_mod_cast hle
  rw [← log_prod (fun p hp => (hpos p hp).ne'), ← log_pow]
  exact log_le_log (prod_pos hpos) hc

private lemma atom_mul (n d : ℕ) (hd : 0 < d) (hdn : d ≤ n) :
    (n:ℝ) / (d:ℝ) ≤ 2 * ((n/d : ℕ) : ℝ) := by
  have hq : 1 ≤ n/d := Nat.div_pos hdn hd
  have hh : n < (n/d+1)*d := by
    have h := Nat.mod_lt n hd
    nlinarith [Nat.mod_add_div n d]
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (by nlinarith : n ≤ 2*(n/d)*d)

variable (R) in
omit [CharZero R] in
lemma atom_log : ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y →
    ∑ p ∈ primes R Y, log (Ideal.absNorm p : ℝ) / (Ideal.absNorm p : ℝ) ≤ C * log Y := by
  let D : ℝ := Module.finrank ℤ R
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨2*D+1, by positivity, ?_⟩
  intro Y hY
  let P := primes R Y
  let n := ⌊Y⌋₊
  let f := fun p : Ideal R => log (Ideal.absNorm p : ℝ)
  have h2 : 2 ≤ n := Nat.le_floor (by simpa using hY)
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hY0 : 0 ≤ log Y := log_nonneg (by linarith)
  have hrow (i : ℕ) (hi : i ∈ range n) :
      ∑ p ∈ P, (if Ideal.absNorm p ∣ i+1 then f p else 0) ≤ D * log Y := by
    rw [← sum_filter]
    refine le_trans (prime_log ?_ (Nat.succ_pos i) ?_) ?_
    · intro p hp
      exact (atomP_mem (mem_filter.mp hp).1).1
    · exact fun p hp => (mem_filter.mp hp).2
    · have hle : ((i+1 : ℕ) : ℝ) ≤ Y :=
        (Nat.le_floor_iff (by linarith : 0 ≤ Y)).mp (mem_range.mp hi)
      exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) hle) hD
  apply le_of_mul_le_mul_left _ hn
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ P, 2 * (∑ i ∈ range n, (if Ideal.absNorm p ∣ i+1 then f p else 0)) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp',hm⟩ := atomP_mem hp
      have hnorm := gnorm_prime_ge_two hp'
      have hfl : 0 ≤ f p := log_nonneg (by exact_mod_cast (show 1 ≤ Ideal.absNorm p by omega))
      rw [← sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul]
      have h := mul_le_mul_of_nonneg_right
        (atom_mul n (Ideal.absNorm p) (by omega) (Nat.le_floor hm)) hfl
      rw [div_mul_eq_mul_div,mul_assoc] at h
      unfold f at *
      rwa [← mul_div_assoc]
    _ = 2 * (∑ i ∈ range n, ∑ p ∈ P, if Ideal.absNorm p ∣ i+1 then f p else 0) := by
      rw [← mul_sum,sum_comm]
    _ ≤ 2 * (∑ _i ∈ range n, D * log Y) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hrow) (by norm_num)
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      linarith only [mul_nonneg hn.le hY0]

variable (R) in
omit [CharZero R] in
lemma atom_sq : ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y →
    ∑ p ∈ primes R Y, aq p ^ 2 ≤ C := by
  let D : ℝ := Module.finrank ℤ R
  have hD : 0 ≤ D := by unfold D; positivity
  have hs : Summable fun j : ℕ => (1 : ℝ) / (j : ℝ)^2 :=
    summable_one_div_nat_pow.mpr (by decide)
  refine ⟨D * (∑' j : ℕ, (1:ℝ) / (j:ℝ)^2) + 1, by positivity, ?_⟩
  intro Y _
  let P := primes R Y
  let B := Icc 2 ⌊Y⌋₊
  have hmaps (p : Ideal R) (hp : p ∈ P) : Ideal.absNorm p ∈ B :=
    mem_Icc.mpr ⟨gnorm_prime_ge_two (atomP_mem hp).1, Nat.le_floor (atomP_mem hp).2⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc
    _ ≤ ∑ j ∈ B, D * ((1:ℝ)/(j:ℝ)^2) := by
      refine sum_le_sum fun j hj => ?_
      have hj2 := (mem_Icc.mp hj).1
      have hj' : 1 < (j:ℝ) := by exact_mod_cast (show 1 < j by omega)
      let T := P.filter (fun p => Ideal.absNorm p = j)
      have hm : (T.card:ℝ) ≤ D := by
        have h := prime_log (s:=T) (fun p hp => (atomP_mem (mem_filter.mp hp).1).1)
          (show 0 < j by omega) (fun p hp => dvd_of_eq (mem_filter.mp hp).2)
        have he : (∑ p ∈ T, log (Ideal.absNorm p : ℝ)) = ∑ _p ∈ T, log (j:ℝ) :=
          sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
        rw [he,sum_const,nsmul_eq_mul] at h
        exact le_of_mul_le_mul_right h (log_pos hj')
      have he : (∑ p ∈ T, aq p ^ 2) = ∑ _p ∈ T, 1 / (j:ℝ)^2 :=
        sum_congr rfl fun p hp => by rw [aq,(mem_filter.mp hp).2,div_pow,one_pow]
      rw [he,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (hs.sum_le_tsum B (by intros; positivity)) hD).trans
        (le_add_of_nonneg_right zero_le_one)
end
end OgpIjoint

namespace OgpIjoint
noncomputable section
open Finset Real UniqueFactorizationMonoid
open scoped Classical

variable {R : Type} [CommRing R] [IsDedekindDomain R] [Module.Finite ℤ R]

def atomE (Y : ℝ) (p : Ideal R) (t : ℝ) := aq p * cos t + 4 * (ar Y p * aq p) + 100 * aq p ^ 2

def aPhase (j : ℤ) (t : ℝ) : ℂ := Complex.exp (j * Complex.I * t)

lemma aPhase_norm (j : ℤ) (t : ℝ) : ‖aPhase j t‖ = 1 := by
  simp [aPhase,Complex.norm_exp]

lemma aPhase_add (j k : ℤ) (t : ℝ) :
    aPhase (j+k) t = aPhase j t * aPhase k t := by
  simp [aPhase, add_mul, Complex.exp_add]

def aBase (Y : ℝ) (p : (Ideal R)) : ℝ := aq p * exp (ar Y p)
def aCoef (Y : ℝ) (p : (Ideal R)) (i : ℕ) : ℝ :=
  (aBase Y p)^i * (if i = 0 then 1 else 1+2*aq p)

omit [Module.Finite ℤ R] in
lemma aCoef_nonneg (Y : ℝ) (p : (Ideal R)) (i : ℕ) : 0 ≤ aCoef Y p i := by
  unfold aCoef aBase aq
  split <;> positivity

def aPower (a : Bool) (i : ℕ) : ℕ := if a then i else if i = 0 then 0 else 1
def aTerm (a : Bool) (Y : ℝ) (p : (Ideal R)) (i : ℕ) (t : ℝ) : ℂ :=
  (aCoef Y p i : ℂ) * aPhase (aPower a i : ℤ) t

omit [Module.Finite ℤ R] in
lemma aTerm_norm (a : Bool) (Y : ℝ) (p : (Ideal R)) (i : ℕ) (t : ℝ) :
    ‖aTerm a Y p i t‖ = aCoef Y p i := by
  rw [aTerm, norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (aCoef_nonneg _ _ _),
      aPhase_norm,mul_one]

private lemma aRange {Y : ℝ} (hY : 2 ≤ Y) {p : (Ideal R)} (hp : p ∈ primes R Y) :
    0 ≤ aq p ∧ aq p ≤ 1/2 ∧ 0 ≤ ar Y p ∧ ar Y p ≤ 1/16 := by
  have hn : (2:ℝ) ≤ Ideal.absNorm p := by exact_mod_cast gnorm_prime_ge_two (atomP_mem hp).1
  have hl : 0 < log Y := log_pos (by linarith)
  refine ⟨by unfold aq; positivity, one_div_le_one_div_of_le (by norm_num) hn,
    div_nonneg (log_nonneg (by linarith)) (by positivity),?_⟩
  rw [ar,div_le_iff₀ (by positivity)]
  linarith [log_le_log (by linarith : 0 < (Ideal.absNorm p:ℝ)) (atomP_mem hp).2]

private lemma aBase_bounds {Y : ℝ} (hY : 2 ≤ Y) {p : (Ideal R)} (hp : p ∈ primes R Y) :
    aq p ≤ aBase Y p ∧ aBase Y p ≤ 5/4 * aq p ∧
    aBase Y p ≤ aq p * (1 + 2*ar Y p) := by
  obtain ⟨hq,_,hr,hr'⟩ := aRange hY hp
  have h : exp (ar Y p) ≤ 1 + 2*ar Y p := by
    refine (exp_bound_div_one_sub_of_interval hr (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  exact ⟨le_mul_of_one_le_right hq (one_le_exp_iff.mpr hr),
    mul_comm (5/4 : ℝ) (aq p) ▸
      mul_le_mul_of_nonneg_left (by linarith : exp (ar Y p) ≤ 5/4) hq,
    mul_le_mul_of_nonneg_left h hq⟩

private lemma aGeom (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 5/8) (n : ℕ) :
    ∑ i ∈ range n, w^i ≤ 3 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_zero, pow_succ, ← sum_mul]
    nlinarith

private lemma aTail (a : Bool) {Y : ℝ} (hY : 2 ≤ Y) {p : (Ideal R)} (hp : p ∈ primes R Y)
    (t : ℝ) (n : ℕ) : ‖∑ i ∈ range n, aTerm a Y p (2+i) t‖ ≤ 10 * aq p ^ 2 := by
  obtain ⟨hq,hq',_,_⟩ := aRange hY hp
  obtain ⟨hl,hu,_⟩ := aBase_bounds hY hp
  have hw := hq.trans hl
  calc
    _ ≤ ∑ i ∈ range n, ‖aTerm a Y p (2+i) t‖ := norm_sum_le _ _
    _ = (aBase Y p)^2 * (∑ i ∈ range n, (aBase Y p)^i) * (1 + 2*aq p) := by
      simp only [aTerm_norm,aCoef,show ∀ i : ℕ, 2+i ≠ 0 by omega, ↓reduceIte,
        pow_add, ← sum_mul, ← mul_sum]
    _ ≤ (5/4 * aq p)^2 * 3 * 2 :=
      mul_le_mul (mul_le_mul (pow_le_pow_left₀ hw hu 2) (aGeom _ hw (by linarith) _)
        (sum_nonneg (fun _ _ => by positivity)) (by positivity)) (by linarith)
        (by positivity) (by positivity)
    _ ≤ _ := by nlinarith [sq_nonneg (aq p)]

private lemma aFirst (a : Bool) {Y : ℝ} (hY : 2 ≤ Y) {p : (Ideal R)} (hp : p ∈ primes R Y)
    (t : ℝ) : ‖1 + aTerm a Y p 1 t‖ ≤
      1 + aq p * cos t + 4 * (ar Y p * aq p) + 20 * aq p ^ 2 := by
  obtain ⟨hq,hq',hr,_⟩ := aRange hY hp
  obtain ⟨hl,hu,hb⟩ := aBase_bounds hY hp
  have hc : aCoef Y p 1 = aBase Y p * (1 + 2 * aq p) := by simp [aCoef]
  have hc0 : aq p ≤ aCoef Y p 1 := by
    rw [hc]
    exact hl.trans (le_mul_of_one_le_right (hq.trans hl) (by linarith))
  have hc1 : aCoef Y p 1 ≤ 5/2 * aq p := by
    rw [hc]
    nlinarith
  have hc2 : aCoef Y p 1 - aq p ≤ 2 * (ar Y p * aq p) + 5/2 * aq p ^ 2 := by
    rw [hc]
    nlinarith
  let z := aPhase (aPower a 1 : ℤ) t
  have hz : ‖z‖ = 1 := aPhase_norm _ _
  have hzr : z.re ≤ 1 := (Complex.re_le_norm z).trans hz.le
  have hzr' : aq p * z.re ≤ aq p * cos t := by
    have he : z.re = cos t := by cases a <;> simp [z,aPhase,aPower,mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_re]
    rw [he]
  let w := aTerm a Y p 1 t
  have hw : w.re = aCoef Y p 1 * z.re := by simp [w,aTerm,z]
  have hs : ‖1+w‖^2 = 1 + (aCoef Y p 1)^2 + 2*w.re := by
    rw [Complex.sq_norm,Complex.normSq_add,← Complex.sq_norm w,show ‖w‖ = _ from aTerm_norm a Y p 1 t]
    simp
  change ‖1+w‖ ≤ _
  have hd := pow_le_pow_left₀ (hq.trans hc0) hc1 2
  have ha : 2 * ‖1+w‖ ≤ 2 + (aCoef Y p 1)^2 + 2*w.re := by
    nlinarith only [hs, sq_nonneg (‖1+w‖-1)]
  rw [hw] at ha
  nlinarith only [ha,hd,hzr',hc2,mul_nonneg (sub_nonneg.mpr hc0)
    (sub_nonneg.mpr hzr),mul_nonneg hr hq,sq_nonneg (aq p)]

lemma aLocal (a : Bool) {Y : ℝ} (hY : 2 ≤ Y) {p : (Ideal R)} (hp : p ∈ primes R Y)
    (t : ℝ) (n : ℕ) : ‖∑ i ∈ range (2+n), aTerm a Y p i t‖ ≤ exp (atomE Y p t) := by
  rw [sum_range_add, sum_range_succ, sum_range_one]
  have h0 : aTerm a Y p 0 t = 1 := by cases a <;> simp [aTerm,aCoef,aPhase,aPower]
  rw [h0]
  refine (norm_add_le _ _).trans ?_
  have he := add_one_le_exp (atomE Y p t)
  unfold atomE at *
  linarith only [he,aFirst a hY hp t,aTail a hY hp t n,sq_nonneg (aq p)]

end
end OgpIjoint

namespace OgpIjoint
noncomputable section
open Finset Real UniqueFactorizationMonoid
open scoped Classical

variable {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R] [Module.Free ℤ R]
  [Module.Finite ℤ R]

open MeasureTheory

private lemma aPhase_integral (j : ℤ) :
    (∫ t in -π..π, aPhase j t) = if j = 0 then (↑(2*π:ℝ) : ℂ) else 0 := by
  by_cases h : j = 0
  · simp [h,aPhase, two_mul, sub_neg_eq_add]
  rw [ite_eq_right h]
  unfold aPhase
  rw [integral_exp_mul_complex (by exact mul_ne_zero (Int.cast_ne_zero.mpr h) Complex.I_ne_zero)]
  have he : Complex.exp (↑j * Complex.I * ↑π) =
      Complex.exp (↑j * Complex.I * ↑(-π)) := by
    rw [show (↑j : ℂ) * Complex.I * ↑π =
        (↑j : ℂ) * Complex.I * ↑(-π) + (↑j : ℂ)*(2*↑π*Complex.I) by push_cast; ring,
        Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  rw [he,sub_self,zero_div]

private lemma aExtract {α : Type} (T : Finset α) (A : α → ℝ) (M : α → ℤ) (k : ℤ) :
    (∫ t in -π..π, (∑ x ∈ T, (A x : ℂ) * aPhase (M x) t) * aPhase (-(k:ℤ)) t) =
      (((∑ x ∈ T.filter (fun x => M x = k), A x) * (2 * π) : ℝ) : ℂ) := by
  simp_rw [sum_mul, mul_assoc, ← aPhase_add]
  rw [intervalIntegral.integral_finsetSum]
  · rw [sum_filter]
    push_cast
    refine sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_const_mul, aPhase_integral]
    by_cases hx : M x = k
    · simp [hx]
    · simp [hx, show (M x : ℤ) + -(k:ℤ) ≠ 0 by omega]
  · intro i _
    apply Continuous.intervalIntegrable
    unfold aPhase
    fun_prop

private lemma aCos {t : ℝ} (ht : t ∈ Set.Icc (-π) π) :
    cos t ≤ 1 - 2 / π^2 * t^2 := by
  have h1 : 0 ≤ |t| / 2 := by positivity
  have h2 : |t| / 2 ≤ π / 2 := by
    have h := abs_le.mpr (show -π ≤ t ∧ t ≤ π from ht)
    linarith
  have hs := pow_le_pow_left₀ (by positivity) (mul_le_sin h1 h2) 2
  have hc := cos_two_mul_eq_one_sub (|t|/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), cos_abs] at hc
  rw [show (2 / π * (|t| / 2))^2 = t^2 / π^2 by
    rw [show 2 / π * (|t| / 2) = |t| / π by ring,div_pow,sq_abs]] at hs
  rw [div_mul_eq_mul_div,mul_div_assoc]
  linarith only [hc,hs]

private lemma aGauss {U : ℝ} (hU : 0 < U) (C : ℝ) :
    (∫ t in -π..π, exp (U * cos t + C)) ≤
    exp (U+C) * (sqrt (π^3 / 2) / sqrt U) := by
  let b := U * 2 / π^2
  have hb : 0 < b := by unfold b; positivity
  have hp : -π ≤ π := by linarith [pi_pos]
  calc
    _ ≤ ∫ t in -π..π, exp (U+C) * exp (-b * t^2) := by
      apply intervalIntegral.integral_mono_on hp
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
      · intro t ht
        rw [← exp_add,exp_le_exp]
        unfold b
        rw [mul_div_assoc]
        linarith only [mul_le_mul_of_nonneg_left (aCos ht) hU.le]
    _ = exp (U+C) * ∫ t in Set.Ioc (-π) π, exp (-b * t^2) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hp]
    _ ≤ exp (U+C) * ∫ t : ℝ, exp (-b * t^2) :=
      mul_le_mul_of_nonneg_left (setIntegral_le_integral (integrable_exp_neg_mul_sq hb)
        (Filter.Eventually.of_forall (fun _ => (exp_pos _).le))) (exp_pos _).le
    _ = _ := by
      rw [integral_gaussian, show π / b = (π^3/2) / U by
        unfold b
        field_simp]
      rw [sqrt_div (by positivity)]

lemma atom_fourier {α : Type} (T : Finset α) (A : α → ℝ) (M : α → ℤ)
    (U C : ℝ) (hU : 0 < U)
    (h : ∀ t : ℝ, ‖∑ x ∈ T, (A x : ℂ) * aPhase (M x) t‖ ≤ exp (U * cos t + C)) :
    (∑ x ∈ T, A x) ≤ exp (U+C) ∧
    ∀ k : ℤ, (∑ x ∈ T.filter (fun x => M x = k), A x) ≤
      exp (U+C) * (sqrt (π^3/2) / (2*π)) / sqrt (U) := by
  constructor
  · have hh := h 0
    simp only [aPhase,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,← Complex.ofReal_sum,
      Complex.norm_real,Real.norm_eq_abs,cos_zero] at hh
    exact le_trans (le_abs_self _) hh
  intro k
  let F := fun t : ℝ => (∑ x ∈ T, (A x : ℂ) * aPhase (M x) t) * aPhase (-(k:ℤ)) t
  have hc : Continuous F := by unfold F aPhase; fun_prop
  have hp : -π ≤ π := by linarith [pi_pos]
  have hi : ‖∫ t in -π..π, F t‖ ≤ exp (U + C) * (sqrt (π^3 / 2) / sqrt (U)) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hp).trans
      (le_trans ?_ (aGauss hU C))
    refine intervalIntegral.integral_mono_on hp (hc.norm.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    intro t _
    unfold F
    rw [norm_mul,aPhase_norm,mul_one]
    exact h t
  unfold F at hi
  rw [aExtract,Complex.norm_real,Real.norm_eq_abs] at hi
  apply (le_div_iff₀ (show 0 < sqrt (U) from sqrt_pos_of_pos hU)).mpr
  have hh := (le_abs_self _).trans hi
  rw [← mul_div_assoc,le_div_iff₀ (sqrt_pos_of_pos hU)] at hh
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [hh]

end
end OgpIjoint

namespace OgpIjoint
noncomputable section
open Finset Real UniqueFactorizationMonoid
open scoped Classical

variable {R : Type} [CommRing R] [IsDedekindDomain R] [Module.Finite ℤ R]

def aVal (Y : ℝ) (d : (Ideal R)) : primes R Y → ℕ := fun p => (normalizedFactors d).count p.1
variable (R) in
def aBox (Y : ℝ) (n : ℕ) : Finset (primes R Y → ℕ) :=
  Fintype.piFinset fun _ => range (2+n)
def aWeight (Y : ℝ) (v : primes R Y → ℕ) : ℝ :=
  ∏ p : primes R Y, aCoef Y p.1 (v p)
def aCount (a : Bool) (Y : ℝ) (v : primes R Y → ℕ) : ℕ :=
  ∑ p : primes R Y, aPower a (v p)

variable (R) in
lemma aBox_char (a : Bool) {Y : ℝ} (hY : 2 ≤ Y) (n : ℕ) (t : ℝ) :
    ‖∑ v ∈ aBox R Y n, (aWeight Y v : ℂ) * aPhase (aCount a Y v) t‖ ≤
      exp (∑ p ∈ primes R Y, atomE Y p t) := by
  have he : (∑ v ∈ aBox R Y n, (aWeight Y v : ℂ) * aPhase (aCount a Y v) t) =
      ∏ p : primes R Y, ∑ i ∈ range (2+n), aTerm a Y p.1 i t := by
    rw [prod_univ_sum (fun _ : primes R Y => range (2+n)) (fun p i => aTerm a Y p.1 i t)]
    refine sum_congr rfl fun v _ => ?_
    unfold aWeight aCount aTerm aPhase
    rw [prod_mul_distrib,Complex.ofReal_prod,Nat.cast_sum,Int.cast_sum,sum_mul,sum_mul,
      Complex.exp_sum]
  rw [he, norm_prod, exp_sum, ← prod_coe_sort (primes R Y) (fun p => exp (atomE Y p t))]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p _ => aLocal a hY p.2 t n)

lemma aP_subset {Y : ℝ} {d : (Ideal R)} (hd : d ≠ 0)
    (hs : ∀ p ∈ pf d, (Ideal.absNorm p : ℝ) ≤ Y) :
    pf d ⊆ primes R Y := by
  intro p hp
  exact mem_primes.mpr ⟨((mem_pf hd).mp hp).1,hs p hp⟩

lemma aVal_prod {Y : ℝ} {d : (Ideal R)} (hd : d ≠ 0)
    (hs : ∀ p ∈ pf d, (Ideal.absNorm p : ℝ) ≤ Y) :
    (∏ p : primes R Y, p.1 ^ aVal Y d p) = d := by
  rw [show
    (∏ p : primes R Y, p.1 ^ aVal Y d p) = ∏ p ∈ primes R Y, p ^ (normalizedFactors d).count p from
    prod_coe_sort _ (fun p => p ^ (normalizedFactors d).count p)]
  rw [← prod_multiset_count_of_subset _ _ (aP_subset hd hs)]
  exact associated_iff_eq.mp (prod_normalizedFactors hd)

lemma aVal_weight {Y : ℝ} {d : (Ideal R)} (hd : d ≠ 0)
    (hs : ∀ p ∈ pf d, (Ideal.absNorm p : ℝ) ≤ Y) :
    aWeight Y (aVal Y d) = atomW Y d := by
  have h1 : aWeight Y (aVal Y d) = ∏ p ∈ pf d, aCoef Y p ((normalizedFactors d).count p) := by
    rw [aWeight,show
      (∏ p : primes R Y, aCoef Y p.1 (aVal Y d p)) = ∏ p ∈ primes R Y, aCoef Y p ((normalizedFactors d).count p) from
      prod_coe_sort _ (fun p => aCoef Y p ((normalizedFactors d).count p))]
    symm
    refine prod_subset (aP_subset hd hs) fun p hp hnp => ?_
    rw [Multiset.count_eq_zero_of_notMem (fun hm => hnp (Multiset.mem_toFinset.mpr hm))]
    simp [aCoef]
  have h2 : ∀ p ∈ pf d, (Ideal.absNorm p : ℝ) ^ (normalizedFactors d).count p ≠ 0 := by
    intro p hp
    have h2 := gnorm_prime_ge_two ((mem_pf hd).mp hp).1
    have hpos : 0 < (Ideal.absNorm p : ℝ) := by exact_mod_cast (show 0 < Ideal.absNorm p by omega)
    positivity
  have h3 : (Ideal.absNorm d : ℝ) = ∏ p ∈ pf d, (Ideal.absNorm p : ℝ) ^ (normalizedFactors d).count p := by
    have he := (associated_iff_eq.mp (prod_normalizedFactors hd)).symm.trans
      (prod_multiset_count_of_subset (normalizedFactors d) (pf d) (by exact Subset.rfl))
    have hc := congrArg Ideal.absNorm he
    rw [map_prod] at hc
    simp only [map_pow] at hc
    exact_mod_cast hc
  rw [h1,atomW,h3,log_prod h2,sum_div,exp_sum,one_div,← prod_inv_distrib,
    ← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have hv := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp)
  rw [aCoef,ite_eq_right hv.ne',aBase,mul_pow,log_pow,mul_div_assoc,exp_nat_mul]
  unfold ar aq
  rw [one_div,inv_pow,div_eq_mul_inv (2:ℝ)]

lemma aVal_count (a : Bool) {Y : ℝ} {d : (Ideal R)} (hd : d ≠ 0)
    (hs : ∀ p ∈ pf d, (Ideal.absNorm p : ℝ) ≤ Y) :
    (aCount a Y (aVal Y d) : ℤ) = om a d := by
  have h1 : aCount a Y (aVal Y d) = ∑ p ∈ pf d, aPower a ((normalizedFactors d).count p) := by
    rw [aCount,show
      (∑ p : primes R Y, aPower a (aVal Y d p)) = ∑ p ∈ primes R Y, aPower a ((normalizedFactors d).count p) from
      sum_coe_sort _ (fun p => aPower a ((normalizedFactors d).count p))]
    symm
    refine sum_subset (aP_subset hd hs) fun p hp hnp => ?_
    rw [Multiset.count_eq_zero_of_notMem (fun hm => hnp (Multiset.mem_toFinset.mpr hm))]
    cases a <;> simp [aPower]
  rw [h1]
  cases a
  · have he : (∑ p ∈ pf d, aPower false ((normalizedFactors d).count p)) =
        ∑ _p ∈ pf d, (1:ℕ) := by
      refine sum_congr rfl fun p hp => ?_
      have hh := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp)
      simp [aPower,hh.ne']
    simp [he,om]
  · simp only [aPower, ite_true, pf, om, Multiset.toFinset_sum_count_eq]

end
end OgpIjoint

namespace OgpIjoint
noncomputable section
open Finset Real UniqueFactorizationMonoid
open scoped Classical

variable {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R] [Module.Free ℤ R]
  [Module.Finite ℤ R]

open NumberField MaynardIdealMertens

variable (R) in
omit [Module.Free ℤ R] in
private lemma aEuler : ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 2 ≤ x₀ ∧ ∀ x ≥ x₀,
    (∏ p ∈ primes R x, (1 - aq p)) ≤ C / log x := by
  obtain ⟨K,hf,hn,⟨e⟩⟩ := field_iso R
  obtain ⟨C,hC,x₀,hx₀,h⟩ := norm_prime_euler_bound_real K
  refine ⟨C,hC,x₀,hx₀,?_⟩
  intro x hx
  have h0 : 0 ≤ x := by linarith
  refine le_trans (le_of_eq ?_) (h x hx)
  refine prod_nbij' (Ideal.map e) (Ideal.map e.symm) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp',hm⟩ := mem_primes.mp hp
    have hh := prime_map e hp'
    refine (mem_boundedNormPrimes K).mpr ⟨hh.ne_zero,Ideal.isPrime_of_prime hh,?_⟩
    rw [norm_map e]
    exact Nat.le_floor hm
  · intro p hp
    obtain ⟨h1,h2,h3⟩ := (mem_boundedNormPrimes K).mp hp
    refine mem_primes.mpr ⟨prime_map e.symm (Ideal.prime_of_isPrime h1 h2),?_⟩
    rw [norm_map e.symm]
    exact (Nat.le_floor_iff h0).mp h3
  · intro p _
    exact Ideal.map_of_equiv e
  · intro p _
    exact Ideal.map_of_equiv e.symm
  · intro p _
    rw [aq, one_div, norm_map e]

private lemma aLogBound {x : ℝ} (hx : x ≤ 1/2) :
    -log (1 - x) ≤ x + 2 * x^2 := by
  have hh := log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1 - x by linarith))
  rw [log_inv] at hh
  refine hh.trans ?_
  rw [sub_le_iff_le_add, ← one_div, div_le_iff₀ (by linarith)]
  nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx)]

variable (R) in
def aU (Y : ℝ) := 1 + ∑ p ∈ primes R Y, aq p

variable (R) in
omit [CharZero R] [Module.Free ℤ R] in
lemma aU_one (Y : ℝ) : 1 ≤ aU R Y :=
  le_add_of_nonneg_right (sum_nonneg (fun _ _ => by unfold aq; positivity))

variable (R) in
lemma atom_low : ∃ E : ℝ, 0 < E ∧ ∀ Y : ℝ, 2 ≤ Y →
    1 + log (log Y) ≤ E * aU R Y := by
  obtain ⟨C,hC,x₀,_,h⟩ := aEuler R
  obtain ⟨D,hD,hd⟩ := atom_sq R
  let E := 1 + |log (log x₀)| + |log C| + 2*D
  have hE : 0 < E := by unfold E; positivity
  refine ⟨E,hE,?_⟩
  intro Y hY
  have hl := log_pos (show 1 < Y by linarith)
  have hue : 1 ≤ aU R Y := aU_one _ _
  by_cases h₀ : x₀ ≤ Y
  · have hs (p) (hp : p ∈ primes R Y) : aq p ≤ 1/2 := by
      have hn : 2 ≤ (Ideal.absNorm p : ℝ) := by
        exact_mod_cast gnorm_prime_ge_two (atomP_mem hp).1
      exact one_div_le_one_div_of_le (by norm_num) hn
    have hpos (p) (hp : p ∈ primes R Y) : 0 < 1 - aq p := by linarith [hs p hp]
    have hh := log_le_log (prod_pos hpos) (h Y h₀)
    rw [log_prod (fun p hp => (hpos p hp).ne'),log_div hC.ne' hl.ne'] at hh
    have hb := sum_le_sum (s := primes R Y) (fun p hp => aLogBound (hs p hp))
    rw [sum_neg_distrib,sum_add_distrib,← mul_sum] at hb
    have h1 : 0 ≤ E - 1 := by unfold E; linarith [abs_nonneg (log (log x₀)),abs_nonneg (log C)]
    have h2 := le_mul_of_one_le_right h1 hue
    unfold aU at *
    unfold E at *
    linarith only [hb,hh,h2,hd _ hY,le_abs_self (log C),abs_nonneg (log (log x₀))]
  · have hh := log_le_log hl (log_le_log (by linarith) (le_of_not_ge h₀))
    refine le_trans ?_ (le_mul_of_one_le_right hE.le hue)
    unfold E
    linarith only [hh,le_abs_self (log (log x₀)),abs_nonneg (log C),hD]

lemma atom_ll_pos {Y : ℝ} (hY : 2 ≤ Y) : 0 < 1 + log (log Y) := by
  have hy : 1/2 ≤ log Y := by
    linarith [log_two_gt_d9, log_le_log (show 0 < (2:ℝ) by norm_num) hY]
  have h := log_le_log (by norm_num : (0:ℝ) < 1/2) hy
  rw [log_div (by norm_num) (by norm_num),log_one] at h
  linarith [log_two_lt_d9]

end
end OgpIjoint

namespace OgpIjoint
noncomputable section
open Finset Real UniqueFactorizationMonoid
open scoped Classical

variable {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R] [Module.Free ℤ R]
  [Module.Finite ℤ R]


variable (R) in
omit [CharZero R] in
lemma atom_sumE : ∃ C : ℝ, ∀ Y : ℝ, 2 ≤ Y → ∀ t : ℝ,
    ∑ p ∈ primes R Y, atomE Y p t ≤ aU R Y * cos t + C := by
  obtain ⟨C,_,hC⟩ := atom_sq R
  obtain ⟨D,hD,hd⟩ := atom_log R
  refine ⟨1 + 4 * D + 100 * C, ?_⟩
  intro Y hY t
  have h3 : ∑ p ∈ primes R Y, ar Y p * aq p ≤ D := by
    have hl : 0 < log Y := log_pos (by linarith)
    have heq (p : Ideal R) : ar Y p * aq p =
        (log (Ideal.absNorm p:ℝ) / (Ideal.absNorm p:ℝ)) / (16 * log Y) := by
      rw [ar, aq]
      ring
    simp_rw [heq, ← sum_div]
    exact (div_le_iff₀ (by positivity)).mpr
      ((hd Y hY).trans (by nlinarith [mul_pos hD hl]))
  simp only [atomE, aU, sum_add_distrib, ← sum_mul, ← mul_sum]
  linarith only [neg_one_le_cos t, hC Y hY, h3]

variable (R) in
theorem atom_main : ∃ C : ℝ, 0 < C ∧ Atom R C := by
  obtain ⟨B,hB⟩ := atom_sumE R
  obtain ⟨E,hE,he⟩ := atom_low R
  let K := sqrt (π^3/2) / (2*π)
  let C := max (exp (1+B)) (exp (1+B) * K * sqrt E)
  refine ⟨C, lt_of_lt_of_le (exp_pos _) (le_max_left _ _), ?_⟩
  intro Y hY S hS
  let n := S.sup (fun d => (primes R Y).sup (fun p => (normalizedFactors d).count p))
  let T := S.image (aVal Y)
  have ht : T ⊆ aBox R Y n := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    refine Fintype.mem_piFinset.mpr ?_
    intro p
    have h1 := le_sup (s := primes R Y) (f := fun q => (normalizedFactors d).count q) p.2
    have h2 : (primes R Y).sup (fun q => (normalizedFactors d).count q) ≤ n :=
      le_sup (f := fun d => (primes R Y).sup (fun q => (normalizedFactors d).count q)) hd
    rw [mem_range,aVal]
    omega
  have hs : (∑ d ∈ S, atomW Y d) = ∑ v ∈ T, aWeight Y v := by
    unfold T
    rw [sum_image]
    · exact sum_congr rfl fun d hd => (aVal_weight (hS d hd).1 (hS d hd).2).symm
    · intro d hd d' hd' he'
      rw [← aVal_prod (hS d hd).1 (hS d hd).2,he',
          aVal_prod (hS d' hd').1 (hS d' hd').2]
  have hu := lt_of_lt_of_le zero_lt_one (aU_one R Y)
  have hf (a : Bool) := atom_fourier (aBox R Y n) (aWeight Y) (fun v => (aCount a Y v : ℤ))
    (aU R Y) B hu (fun t => (aBox_char R a hY n t).trans (exp_le_exp.mpr (hB Y hY t)))
  have h0 : exp (aU R Y + B) = exp (1+B) * Z R Y := by
    rw [aU,add_right_comm,exp_add]
    rfl
  have hz : 0 < Z R Y := exp_pos _
  have hw (v : primes R Y → ℕ) : 0 ≤ aWeight Y v :=
    prod_nonneg (fun _ _ => aCoef_nonneg _ _ _)
  rw [hs]
  constructor
  · refine (sum_le_sum_of_subset_of_nonneg ht (fun v _ _ => hw v)).trans ((hf true).1.trans ?_)
    rw [h0]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hz.le
  intro a k hk
  have ht' : T ⊆ (aBox R Y n).filter (fun v => (aCount a Y v : ℤ) = k) := by
    intro x hx
    refine mem_filter.mpr ⟨ht hx, ?_⟩
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    exact (aVal_count a (hS d hd).1 (hS d hd).2).trans (hk d hd)
  refine (sum_le_sum_of_subset_of_nonneg ht' (fun v _ _ => hw v)).trans (((hf a).2 k).trans ?_)
  rw [h0, div_le_div_iff₀ (sqrt_pos_of_pos hu) (sqrt_pos_of_pos (atom_ll_pos hY))]
  have he' := sqrt_le_sqrt (he Y hY)
  rw [sqrt_mul hE.le] at he'
  calc
    _ ≤ exp (1+B) * Z R Y * K * (sqrt E * sqrt (aU R Y)) :=
      mul_le_mul_of_nonneg_left he' (by positivity)
    _ = exp (1+B) * K * sqrt E * Z R Y * sqrt (aU R Y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hz.le) (sqrt_nonneg _)
end
end OgpIjoint

namespace OgpIjoint
noncomputable section
open Finset Real UniqueFactorizationMonoid
open scoped Classical

variable {R : Type} [CommRing R] [IsDedekindDomain R] [Module.Free ℤ R]
  [Module.Finite ℤ R]

private lemma rank_moment {α : Type} [DecidableEq α] (P : Finset α) (r w : α → ℝ)
    (hr : ∀ p ∈ P, 0 ≤ r p) (hw : ∀ p ∈ P, 0 ≤ w p) :
    (∑ s ∈ P.powerset, (∏ p ∈ s, r p) * ∑ p ∈ s, w p) ≤
      (∏ p ∈ P, (1 + r p)) * ∑ p ∈ P, r p * w p := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have hp1 := hr p (mem_insert_self _ _)
    have wp1 := hw p (mem_insert_self _ _)
    have hr' : ∀ q ∈ P, 0 ≤ r q := fun q hq => hr q (mem_insert_of_mem hq)
    have hw' : ∀ q ∈ P, 0 ≤ w q := fun q hq => hw q (mem_insert_of_mem hq)
    specialize ih hr' hw'
    rw [sum_powerset_insert hp,prod_insert hp,sum_insert hp]
    have he :
        (∑ s ∈ P.powerset, (∏ q ∈ insert p s, r q) * ∑ q ∈ insert p s, w q) =
        r p * w p * (∏ q ∈ P, (1+r q)) +
          r p * ∑ s ∈ P.powerset, (∏ q ∈ s, r q) * ∑ q ∈ s, w q := by
      rw [prod_one_add, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun s hs => ?_
      have hps : p ∉ s := fun h => hp (mem_powerset.mp hs h)
      rw [prod_insert hps, sum_insert hps]
      ring
    rw [he]
    have h0 : 0 ≤ ∏ q ∈ P, (1+r q) :=
      prod_nonneg fun q hq => add_nonneg zero_le_one (hr' q hq)
    linarith only [ih, mul_le_mul_of_nonneg_left ih hp1,
      mul_nonneg (mul_nonneg (sq_nonneg (r p)) wp1) h0]

omit [Module.Free ℤ R] [Module.Finite ℤ R] in
private lemma rank_markov (X : ℕ) (hX : 4 ≤ X) (P : Finset (Ideal R))
    (hP : ∀ p ∈ P, 2 ≤ (Ideal.absNorm p : ℝ))
    (hsmall : ∑ p ∈ P, (2 / (Ideal.absNorm p : ℝ)) * log (Ideal.absNorm p : ℝ) ≤ log X / 64) :
    (∏ p ∈ P, (1 + 2 / (Ideal.absNorm p : ℝ))) ≤ 2 * W X P := by
  let r := fun p : (Ideal R) => 2 / (Ideal.absNorm p : ℝ)
  let w := fun p : (Ideal R) => log (Ideal.absNorm p : ℝ)
  have hr (p : (Ideal R)) : 0 ≤ r p := by unfold r; positivity
  have hw (p : (Ideal R)) (hp : p ∈ P) : 0 ≤ w p :=
    log_nonneg (le_trans (by norm_num) (hP _ hp))
  have hl : 0 < log X := log_pos (by exact_mod_cast (show 1 < X by omega))
  have hp : 0 ≤ ∏ p ∈ P, (1 + r p) := prod_nonneg fun p _ => add_nonneg zero_le_one (hr p)
  have hm := (rank_moment P r w (fun p _ => hr p) hw).trans
    (mul_le_mul_of_nonneg_left hsmall hp)
  have hd :
      (∏ p ∈ P, (1 + r p)) * (log X / 32) ≤
        W X P * (log X / 32) + (∑ s ∈ P.powerset, (∏ p ∈ s, r p) * ∑ p ∈ s, w p) := by
    unfold W cut
    rw [prod_one_add,sum_filter,sum_mul,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun s hs => ?_
    have hsP := mem_powerset.mp hs
    have hp0 := prod_nonneg (s:=s) (fun p _ => hr p)
    split
    · exact le_add_of_nonneg_right (mul_nonneg hp0 (sum_nonneg (fun p hp => hw p (hsP hp))))
    · rename_i hbig
      rw [zero_mul,zero_add]
      apply mul_le_mul_of_nonneg_left _ hp0
      unfold limX at hbig
      have hh := log_le_log (exp_pos _) (le_of_not_ge hbig)
      rw [log_exp,log_prod (fun p hp => ne_of_gt (lt_of_lt_of_le (by norm_num)
        (hP p (hsP hp))))] at hh
      exact hh
  change (∏ p ∈ P, (1 + r p)) ≤ _
  apply le_of_mul_le_mul_right _ hl
  change (∑ s ∈ P.powerset, (∏ p ∈ s, r p) * ∑ p ∈ s, w p) ≤
    (∏ p ∈ P, (1+r p)) * (log X / 64) at hm
  linarith only [hd,hm]

variable (R) in
theorem rank_main : ∃ A : ℝ, 64 ≤ A ∧ ∀ X : ℕ, 4 ≤ X → ∀ k : ℕ, 1 ≤ k →
    2 ≤ scale X A k → ∀ P : Finset (Ideal R), P ⊆ primes R (scale X A k) →
    (∏ p ∈ P, (1 + 2 / (Ideal.absNorm p : ℝ))) ≤ 2 * W X P := by
  obtain ⟨C,hC,h⟩ := atom_log R
  let A := 64 + 128*C
  have hA : 64 ≤ A := by unfold A; linarith
  refine ⟨A,hA,?_⟩
  intro X hX k hk hY P hP
  have hm {q : (Ideal R)} (hq : q ∈ primes R (scale X A k)) :
      2 ≤ (Ideal.absNorm q : ℝ) := by exact_mod_cast gnorm_prime_ge_two (atomP_mem hq).1
  refine rank_markov X hX P (fun p hp => hm (hP hp)) ?_
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl : 0 < log X := log_pos (by exact_mod_cast (show 1 < X by omega))
  have ha : 0 < A := by linarith
  have hak : 128*C ≤ A*k := by
    have hh := le_mul_of_one_le_right ha.le hk'
    exact le_trans (by unfold A; linarith) hh
  calc
    _ = 2 * ∑ p ∈ P, log (Ideal.absNorm p : ℝ) / (Ideal.absNorm p : ℝ) := by
      rw [mul_sum]
      refine sum_congr rfl (fun p _ => ?_)
      ring
    _ ≤ 2 * ∑ p ∈ primes R (scale X A k), log (Ideal.absNorm p : ℝ) / (Ideal.absNorm p : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine sum_le_sum_of_subset_of_nonneg hP fun p hp _ => ?_
      exact div_nonneg (log_nonneg (le_trans (by norm_num) (hm hp))) (by positivity)
    _ ≤ 2 * (C * log (scale X A k)) := mul_le_mul_of_nonneg_left (h _ hY) (by norm_num)
    _ ≤ _ := by
      rw [scale,log_exp,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hak hl.le]

end
end OgpIjoint

namespace OgpIjoint
noncomputable section
open Finset Real UniqueFactorizationMonoid
open scoped Classical

variable {R : Type} [CommRing R] [IsDedekindDomain R] [Module.Free ℤ R]
  [Module.Finite ℤ R]

private lemma sp_quadratic (x : ℝ) (hx : 0 ≤ x) :
    2*x ≤ log (1+2*x) + 4*x^2 := by
  have hp : 0 < 1+2*x := by positivity
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  have h1 : 2*x - 4*x^2 ≤ 1 - (1+2*x)⁻¹ := by
    rw [le_sub_comm,← one_div,div_le_iff₀ hp]
    nlinarith only [pow_nonneg hx 3]
  linarith

variable (R) in
theorem product_low : ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y →
    (Z R Y)^2 ≤ C * ∏ p ∈ primes R (sqrt Y), (1 + 2 / (Ideal.absNorm p : ℝ)) := by
  obtain ⟨C,_,hC⟩ := atom_sq R
  obtain ⟨D,_,hD⟩ := atom_log R
  refine ⟨exp (4*C + 4*D), exp_pos _, ?_⟩
  intro Y hY
  have hy : 1 < Y := by linarith
  have hl := log_pos hy
  let f := fun p : Ideal R => 1 + 2 / (Ideal.absNorm p : ℝ)
  let g := fun p : Ideal R => log (Ideal.absNorm p : ℝ) / (Ideal.absNorm p : ℝ)
  have hfp (p : Ideal R) : 0 < f p := by unfold f; positivity
  have hf (p : Ideal R) (hp : p ∈ primes R Y) :
      2 * aq p ≤ (if (Ideal.absNorm p : ℝ) ≤ sqrt Y then log (f p) else 0) +
        4 * (aq p)^2 + 4 * g p / log Y := by
    have hm : 2 ≤ (Ideal.absNorm p : ℝ) := by
      exact_mod_cast gnorm_prime_ge_two (atomP_mem hp).1
    have hn := log_nonneg (show 1 ≤ (Ideal.absNorm p : ℝ) by linarith)
    split
    · apply le_add_of_le_of_nonneg _ (by unfold g; positivity)
      simpa only [f, aq, div_eq_mul_inv, one_mul] using sp_quadratic (aq p) (by unfold aq; positivity)
    · rename_i h
      apply le_add_of_nonneg_of_le (by positivity)
      have hh := log_le_log (sqrt_pos.mpr (by linarith)) (le_of_not_ge h)
      rw [log_sqrt (by linarith)] at hh
      unfold g aq
      rw [le_div_iff₀ hl, mul_assoc, div_mul_eq_mul_div, one_mul,
          ← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have he : (primes R Y).filter (fun p => (Ideal.absNorm p : ℝ) ≤ sqrt Y) =
      primes R (sqrt Y) := by
    ext p
    simp only [mem_filter,mem_primes]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans (sqrt_le_self_iff.mpr (.inr hy.le))⟩,h.2⟩⟩
  have hb := sum_le_sum hf
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_filter, he, ← mul_sum,
    ← sum_div, ← mul_sum] at hb
  have hd : 4*(∑ p ∈ primes R Y, g p) / log Y ≤ 4*D := by
    rw [div_le_iff₀ hl, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hD _ hY) (by norm_num)
  change (exp (∑ p ∈ primes R Y, aq p))^2 ≤ exp _ * ∏ p ∈ primes R (sqrt Y), f p
  have hpos := prod_pos (s := primes R (sqrt Y)) (fun p _ => hfp p)
  rw [← log_le_log_iff (by positivity) (mul_pos (exp_pos _) hpos), log_pow,
      log_exp, log_mul (exp_pos _).ne' hpos.ne', log_exp, log_prod (fun p _ => (hfp p).ne')]
  push_cast
  linarith only [hb,hC _ hY,hd]
end
end OgpIjoint

namespace OgpIjoint
noncomputable section
open Finset Real
open scoped Classical

variable {R : Type} [CommRing R] [IsDedekindDomain R]

private def eFactor (p : Ideal R) : ℝ := 1 + 2 / (Ideal.absNorm p : ℝ)

private lemma eFactor_ge (p : Ideal R) : 1 ≤ eFactor p :=
  le_add_of_nonneg_right (by positivity)

private lemma eprod_ge (S : Finset (Ideal R)) : 0 ≤ ∏ p ∈ S, eFactor p :=
  zero_le_one.trans (one_le_prod₀ fun p _ => eFactor_ge p)

variable [Module.Finite ℤ R]
private lemma recover_factors (Y : ℝ) {d e : Ideal R} (hd : d ≠ 0) (he : e ≠ 0) :
    ∏ p ∈ primes R (sqrt Y), eFactor p ≤
      (∏ p ∈ (primes R (sqrt Y)).filter (fun p => ¬p ∣ d*e), eFactor p) *
      ((∏ p ∈ pf d, eFactor p) * ∏ p ∈ pf e, eFactor p) := by
  let S := primes R (sqrt Y)
  let T := S.filter (fun p => ¬ ¬ p ∣ d*e)
  have ht : T ⊆ pf d ∪ pf e := by
    rw [← pf_mul hd he]
    intro p hp
    obtain ⟨hm, hn⟩ := mem_filter.mp hp
    exact (mem_pf (mul_ne_zero hd he)).mpr ⟨(mem_primes.mp hm).1, not_not.mp hn⟩
  rw [← prod_filter_mul_prod_filter_not S (fun p => ¬p ∣ d*e) eFactor]
  refine mul_le_mul_of_nonneg_left ?_ (eprod_ge _)
  refine (prod_le_prod_of_subset_of_one_le₀ (f:=eFactor) ht
    (fun p _ => zero_le_one.trans (eFactor_ge p)) (fun p _ _ => eFactor_ge p)).trans ?_
  rw [← prod_union_inter]
  exact le_mul_of_one_le_right (eprod_ge _) (one_le_prod₀ fun p _ => eFactor_ge p)

private lemma tilt {X k : ℕ} {A Y : ℝ} {d e : Ideal R} (ha : 64 ≤ A)
    (hk : 1 ≤ k) (hY : 2 ≤ Y) (hscale : Y = scale X A k)
    (hg : good X Y k d e) :
    1 ≤ exp 1 * exp (-(k:ℝ)/1024) *
      exp (log (Ideal.absNorm d : ℝ) / (16 * log Y)) * exp (log (Ideal.absNorm e : ℝ) / (16 * log Y)) := by
  have hlog := log_pos (show 1 < Y by linarith)
  rw [← exp_add, ← exp_add, ← exp_add, one_le_exp_iff, add_assoc, ← add_div]
  rcases hg.2.2.2 with hk1 | hL
  · have hd : (1:ℝ) ≤ Ideal.absNorm d := by
      exact_mod_cast (gnorm_pos_iff d).mpr hg.1.1
    have he : (1:ℝ) ≤ Ideal.absNorm e := by
      exact_mod_cast (gnorm_pos_iff e).mpr hg.2.1.1
    rw [hk1, Nat.cast_one]
    exact add_nonneg (by norm_num) (div_nonneg (add_nonneg (log_nonneg hd) (log_nonneg he))
      (by positivity))
  · have ha0 : 0 < A := by linarith
    have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
    have hident : log (X:ℝ) = A*k*log Y := by
      rw [hscale, scale, log_exp, mul_div_cancel₀ _ (by positivity)]
    have hle : (k:ℝ) / 1024 ≤
        (log (Ideal.absNorm d:ℝ) + log (Ideal.absNorm e:ℝ)) / (16 * log Y) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hL,hident,mul_le_mul_of_nonneg_right
        (show 1 ≤ A by linarith) (mul_pos hk0 hlog).le]
    linarith

theorem bound_from (n : ℕ) (b : Module.Basis (Fin n) ℤ R) (c : ℝ) (H : ℕ)
    (rank : ∃ A : ℝ, 64 ≤ A ∧ ∀ X : ℕ, 4 ≤ X → ∀ k : ℕ, 1 ≤ k → 2 ≤ scale X A k →
      ∀ P : Finset (Ideal R), P ⊆ primes R (scale X A k) →
        (∏ p ∈ P, (1 + 2 / (Ideal.absNorm p : ℝ))) ≤ 2 * W X P)
    (prodBound : ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y →
      (Z R Y)^2 ≤ C * ∏ p ∈ primes R (sqrt Y), (1 + 2 / (Ideal.absNorm p : ℝ)))
    (raw : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 4 ≤ X → ∀ T : Finset R,
      BoxSpec T n X c H b → ∀ Y : ℝ, 2 ≤ Y →
      ∀ (k : ℕ) (d e : Ideal R), good X Y k d e →
        ((plate T Y d e).card : ℝ) *
          W X ((primes R (Real.sqrt Y)).filter (fun p => ¬p ∣ d*e)) ≤
            C * (X:ℝ)^n / ((Ideal.absNorm d : ℝ) * (Ideal.absNorm e : ℝ))) :
    ∃ A K : ℝ, 64 ≤ A ∧ 0 < K ∧ ∀ X : ℕ, 4 ≤ X → ∀ T : Finset R,
      BoxSpec T n X c H b → Bound T n X A K := by
  obtain ⟨A,hA,hW⟩ := rank
  obtain ⟨C,hC,hraw⟩ := raw
  obtain ⟨D,hD,hprod⟩ := prodBound
  refine ⟨A, 2*C*D*exp 1, hA, by positivity, ?_⟩
  intro X hX U hU k hk hY d e hg
  let Y := scale X A k
  let P := (primes R (sqrt Y)).filter (fun p => ¬p ∣ d*e)
  let E := (∏ p ∈ pf d, eFactor p) * ∏ p ∈ pf e, eFactor p
  have hE : 0 ≤ E := mul_nonneg (eprod_ge _) (eprod_ge _)
  have hd := hg.1.1
  have he := hg.2.1.1
  have hd' : 0 < (Ideal.absNorm d:ℝ) := by exact_mod_cast (gnorm_pos_iff d).mpr hd
  have he' : 0 < (Ideal.absNorm e:ℝ) := by exact_mod_cast (gnorm_pos_iff e).mpr he
  have hl : 0 < Z R Y := exp_pos _
  have hP : P ⊆ primes R Y := by
    intro p hp
    obtain ⟨hp',_⟩ := mem_filter.mp hp
    obtain ⟨hpr,hpn⟩ := mem_primes.mp hp'
    exact mem_primes.mpr ⟨hpr,
      (hpn.trans (sqrt_le_self_iff.mpr (Or.inr (by change 2 ≤ Y at hY; linarith))))⟩
  have hs : (Z R Y)^2 ≤ D * (2 * W X P * E) :=
    (hprod Y hY).trans (mul_le_mul_of_nonneg_left ((recover_factors Y hd he).trans
      (mul_le_mul_of_nonneg_right (hW X hX k hk hY P hP) hE)) hD.le)
  have ht := tilt hA hk hY rfl hg
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl)
  calc
    _ ≤ ((plate U Y d e).card : ℝ) * (D * (2 * W X P * E)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (((plate U Y d e).card:ℝ) * W X P) * (2 * D * E) := by ring
    _ ≤ C * (X:ℝ)^n / ((Ideal.absNorm d:ℝ) * Ideal.absNorm e) * (2 * D * E) :=
      mul_le_mul_of_nonneg_right (hraw X hX U hU Y hY k d e hg) (by positivity)
    _ ≤ C * (X:ℝ)^n / ((Ideal.absNorm d:ℝ) * Ideal.absNorm e) * (2 * D * E) *
        (exp 1 * exp (-(k:ℝ)/1024) * exp (log (Ideal.absNorm d : ℝ) / (16 * log Y)) *
          exp (log (Ideal.absNorm e : ℝ) / (16 * log Y))) :=
      le_mul_of_one_le_right (by positivity) ht
    _ = _ := by
      dsimp only [E,eFactor,atomW,Y] at *
      field_simp

theorem bound_main [Module.Free ℤ R]
    (n : ℕ) (b : Module.Basis (Fin n) ℤ R) (c : ℝ) (H : ℕ)
    (raw : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 4 ≤ X → ∀ T : Finset R,
      BoxSpec T n X c H b → ∀ Y : ℝ, 2 ≤ Y →
      ∀ (k : ℕ) (d e : Ideal R), good X Y k d e →
        ((plate T Y d e).card : ℝ) *
          W X ((primes R (Real.sqrt Y)).filter (fun p => ¬p ∣ d*e)) ≤
            C * (X:ℝ)^n / ((Ideal.absNorm d : ℝ) * (Ideal.absNorm e : ℝ))) :
    ∃ A K : ℝ, 64 ≤ A ∧ 0 < K ∧ ∀ X : ℕ, 4 ≤ X → ∀ T : Finset R,
      BoxSpec T n X c H b → Bound T n X A K := by
  exact bound_from n b c H (rank_main R) (product_low R) raw

end
end OgpIjoint

namespace OgpIjoint
noncomputable section
open UniqueFactorizationMonoid Finset Real
open scoped Classical

private lemma scale_bracket {X : ℕ} {A q : ℝ} (hA : 64 ≤ A) (hq : 2 ≤ q)
    (h : q ≤ scale X A 1) :
    ∃ k : ℕ, 1 ≤ k ∧ q ≤ scale X A k ∧ sqrt (scale X A k) < q := by
  have ha : 0 < A := by linarith
  have hq0 : 0 < q := by linarith
  have hl := log_pos (show 1 < q by linarith)
  have hlog := log_le_log hq0 h
  rw [scale, log_exp, Nat.cast_one, mul_one] at hlog
  let t := log X / (A * log q)
  have ht : 1 ≤ t := by
    rw [show t = log X / (A * log q) from rfl, le_div_iff₀ (by positivity)]
    linarith [(le_div_iff₀ ha).mp hlog]
  let k := ⌊t⌋₊
  have hk : 1 ≤ k := Nat.le_floor (by simpa using ht)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := by linarith
  refine ⟨k, hk, ?_, ?_⟩
  · have hf : (k : ℝ) ≤ log X / (A * log q) := Nat.floor_le (by linarith : 0 ≤ t)
    rw [← exp_log hq0, scale, exp_le_exp, le_div_iff₀ (by positivity)]
    linarith [(le_div_iff₀ (show 0 < A * log q by positivity)).mp hf]
  · have hf : log X / (A * log q) < 2 * (k : ℝ) :=
      (Nat.lt_floor_add_one t).trans_le (by change (k:ℝ) + 1 ≤ _; linarith)
    rw [sqrt_lt' hq0, scale, ← exp_log hq0, ← exp_nat_mul, exp_lt_exp]
    push_cast
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ (show 0 < A * log q by positivity)).mp hf]

private lemma scale_margin {X : ℕ} {A m q : ℝ} (hA : 64 ≤ A) (hm : 0 < m)
    (hq : 2 ≤ q) (hs : q ≤ scale X A 1) (hL : limX X < m*q) :
    log X ≤ 64 * log m := by
  have ha : 0 < A := by linarith
  have hq0 : 0 < q := by linarith
  have hl := log_pos (show 1 < q by linarith)
  have hlog := log_le_log hq0 hs
  rw [scale, log_exp, Nat.cast_one, mul_one, le_div_iff₀ ha] at hlog
  have hgt := log_lt_log (show 0 < limX X by unfold limX; positivity) hL
  rw [limX, log_exp, log_mul hm.ne' hq0.ne'] at hgt
  nlinarith [mul_nonneg (sub_nonneg.mpr hA) hl.le]

variable {R : Type} [CommRing R] [IsDedekindDomain R] [Module.Finite ℤ R]

private lemma take_small {X : ℕ} {A : ℝ} (hA : 64 ≤ A) (hY : 2 ≤ scale X A 1)
    (m r : Ideal R) (hm : m ≠ 0) (hr : r ≠ 0)
    (hL : (Ideal.absNorm m : ℝ) ≤ limX X)
    (hS : ∀ p ∈ pf m, (Ideal.absNorm p : ℝ) ≤ scale X A 1 ∧
      ∀ q ∈ pf r, Ideal.absNorm p ≤ Ideal.absNorm q) :
    ∃ (m' r' : Ideal R) (k : ℕ), m*r = m'*r' ∧ 1 ≤ k ∧ 2 ≤ scale X A k ∧
      (Ideal.absNorm m' : ℝ) ≤ limX X ∧ (k = 1 ∨ log X ≤ 64 * log (Ideal.absNorm m' : ℝ)) ∧
      (∀ p ∈ pf m', (Ideal.absNorm p : ℝ) ≤ scale X A k) ∧
      (∀ p ∈ pf r', sqrt (scale X A k) < (Ideal.absNorm p : ℝ)) := by
  induction hn : Ideal.absNorm r using Nat.strong_induction_on generalizing m r with
  | ind n ih =>
    by_cases hstop : ∀ p ∈ pf r, scale X A 1 < (Ideal.absNorm p : ℝ)
    · refine ⟨m, r, 1, rfl, le_rfl, hY, hL, Or.inl rfl, fun p hp => (hS p hp).1, ?_⟩
      exact fun p hp => (sqrt_le_self_iff.mpr (Or.inr (by linarith : 1 ≤ scale X A 1))).trans_lt (hstop p hp)
    push Not at hstop
    obtain ⟨q, hq, hqY⟩ := hstop
    obtain ⟨p, hp, hmin⟩ := (pf r).exists_min_image Ideal.absNorm ⟨q,hq⟩
    obtain ⟨hpp,t,ht⟩ := (mem_pf hr).mp hp
    have ht0 : t ≠ 0 := right_ne_zero_of_mul (ht ▸ hr : p*t ≠ 0)
    have hp2 := gnorm_prime_ge_two hpp
    have hp2' : (2:ℝ) ≤ Ideal.absNorm p := by exact_mod_cast hp2
    have hpY : (Ideal.absNorm p : ℝ) ≤ scale X A 1 := (Nat.cast_le.mpr (hmin q hq)).trans hqY
    by_cases hmL : (Ideal.absNorm m : ℝ) * (Ideal.absNorm p : ℝ) ≤ limX X
    · have htn : Ideal.absNorm t < n := by
        rw [← hn, ht, map_mul]
        exact lt_mul_of_one_lt_left ((gnorm_pos_iff t).mpr ht0) hp2
      have hSt : ∀ x ∈ pf (m*p), (Ideal.absNorm x : ℝ) ≤ scale X A 1 ∧
          ∀ y ∈ pf t, Ideal.absNorm x ≤ Ideal.absNorm y := by
        intro x hx
        have hxt : ∀ y ∈ pf t, Ideal.absNorm p ≤ Ideal.absNorm y := by
          intro y hy
          apply hmin
          rw [ht, pf_mul hpp.ne_zero ht0]
          exact mem_union_right _ hy
        rw [pf_mul hm hpp.ne_zero, pf_prime hpp, mem_union,
          mem_singleton] at hx
        rcases hx with hx | rfl
        · exact ⟨(hS x hx).1, fun y hy => ((hS x hx).2 p hp).trans (hxt y hy)⟩
        · exact ⟨hpY, hxt⟩
      rw [ht, ← mul_assoc]
      exact ih _ htn (m*p) t (mul_ne_zero hm hpp.ne_zero) ht0
        (by rw [map_mul, Nat.cast_mul]; exact hmL) hSt rfl
    · obtain ⟨k, hk, hpk, hkp⟩ := scale_bracket hA hp2' hpY
      refine ⟨m,r,k,rfl,hk,hp2'.trans hpk,hL,Or.inr ?_,?_,?_⟩
      · exact scale_margin hA (by exact_mod_cast (gnorm_pos_iff m).mpr hm) hp2' hpY
          (lt_of_not_ge hmL)
      · exact fun x hx => (Nat.cast_le.mpr ((hS x hx).2 p hp)).trans hpk
      · exact fun x hx => hkp.trans_le (Nat.cast_le.mpr (hmin x hx))


private lemma rough_weight {Y : ℝ} (hY : 2 ≤ Y) {z : Ideal R} (hz : z ≠ 0)
    (hs : ∀ p ∈ pf z, sqrt Y < (Ideal.absNorm p : ℝ)) :
    ((normalizedFactors z).card : ℝ) * log Y ≤ 2 * log (Ideal.absNorm z : ℝ) := by
  induction hn : Ideal.absNorm z using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    rw [← hn]
    by_cases hu : IsUnit z
    · have hone : z = 1 := by
        obtain ⟨u, rfl⟩ := hu
        rw [Subsingleton.elim u 1, Units.val_one]
      rw [hone, normalizedFactors_one, map_one]
      simp
    obtain ⟨p,hpi,hd⟩ := WfDvdMonoid.exists_irreducible_factor hu hz
    have hp := hpi.prime
    have hf := hs _ ((mem_pf hz).mpr ⟨hp,hd⟩)
    have hp0 : 0 < Ideal.absNorm p := (gnorm_pos_iff p).mpr hp.ne_zero
    have hp0' : 0 < (Ideal.absNorm p : ℝ) := by exact_mod_cast hp0
    have hy0 : 0 < Y := by linarith
    have hlog := log_lt_log hy0 ((sqrt_lt' hp0').mp hf)
    rw [log_pow] at hlog
    push_cast at hlog
    obtain ⟨t,ht⟩ := hd
    have ht0 : t ≠ 0 := right_ne_zero_of_mul (ht ▸ hz : p*t ≠ 0)
    have ht1 := (gnorm_pos_iff t).mpr ht0
    have ht1' : 0 < (Ideal.absNorm t : ℝ) := by exact_mod_cast ht1
    have htn : Ideal.absNorm t < n := by
      rw [← hn,ht,map_mul]
      exact lt_mul_of_one_lt_left ht1 (gnorm_prime_ge_two hp)
    have ht2 := ih _ htn ht0 (fun q hq => hs q (by
      rw [ht,pf_mul hp.ne_zero ht0]; exact mem_union_right _ hq)) rfl
    rw [ht,map_mul,normalizedFactors_mul hp.ne_zero ht0,
      normalizedFactors_irreducible hp.irreducible, Multiset.card_add,
      Multiset.card_singleton, Nat.cast_add,Nat.cast_one,Nat.cast_mul,
      log_mul hp0'.ne' ht1'.ne']
    linarith only [ht2,hlog]

omit [Module.Finite ℤ R] in
private lemma om_dvd_le (a : Bool) {d r : Ideal R} (hd : d ≠ 0) (hr : r ≠ 0) :
    |om a (d*r) - om a d| ≤ (normalizedFactors r).card := by
  cases a
  · have hu := card_union_le (pf d) (pf r)
    have h1 : (pf d).card ≤ (pf d ∪ pf r).card := card_le_card subset_union_left
    have h2 : (pf r).card ≤ (normalizedFactors r).card := Multiset.toFinset_card_le _
    change |(((pf (d*r)).card : ℕ) : ℤ) - (pf d).card| ≤ _
    rw [pf_mul hd hr, abs_le]
    omega
  · simp [om, normalizedFactors_mul hd hr]

private lemma om_rough {X k B H : ℕ} {A : ℝ} (hX : 4 ≤ X) (hA : 64 ≤ A) (hk : 1 ≤ k)
    (hY : 2 ≤ scale X A k) (hB : 2 * H * A ≤ B)
    {z d r : Ideal R} (hz : z ≠ 0) (hzd : z = d*r) (hzX : Ideal.absNorm z ≤ X^H)
    (hs : ∀ p ∈ pf r, sqrt (scale X A k) < (Ideal.absNorm p : ℝ)) (a : Bool) :
    |om a z - om a d| ≤ (B:ℤ) * k := by
  have hd := left_ne_zero_of_mul (hzd ▸ hz : d*r ≠ 0)
  have hr := right_ne_zero_of_mul (hzd ▸ hz : d*r ≠ 0)
  have hgd := (gnorm_pos_iff d).mpr hd
  have hgr := (gnorm_pos_iff r).mpr hr
  rw [hzd]
  refine (om_dvd_le a hd hr).trans ?_
  have ha : 0 < A := by linarith
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hX' : (4:ℝ) ≤ X := by exact_mod_cast hX
  have hx := log_pos (by linarith : 1 < (X:ℝ))
  have hle : (Ideal.absNorm r : ℝ) ≤ (X:ℝ)^H := by
    have hle' : Ideal.absNorm r ≤ X^H := by
      apply le_trans _ hzX
      rw [hzd, map_mul]
      exact le_mul_of_one_le_left hgr.le hgd
    exact_mod_cast hle'
  have hl := log_le_log (by exact_mod_cast hgr : 0 < (Ideal.absNorm r:ℝ)) hle
  rw [log_pow] at hl
  have hw := rough_weight hY hr hs
  rw [scale, log_exp, ← mul_div_assoc] at hw
  have hw' : ((normalizedFactors r).card:ℝ) * log X / (A * k) ≤ 2 * H * log X :=
    hw.trans (by linarith)
  rw [div_le_iff₀ (by positivity)] at hw'
  have hfinal : ((normalizedFactors r).card : ℝ) ≤ (B : ℝ) * k := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hB hk'.le)
    apply le_of_mul_le_mul_right _ hx
    linarith only [hw']
  exact_mod_cast hfinal

theorem prefix_main (n : ℕ) (b : Module.Basis (Fin n) ℤ R) (c : ℝ) (H : ℕ) :
    ∀ A : ℝ, 64 ≤ A → ∃ B N : ℕ, ∀ X : ℕ, N ≤ X → ∀ T : Finset R,
      BoxSpec T n X c H b → Pre T X A B := by
  intro A hA
  have ha : 0 < A := by linarith
  refine ⟨⌈2 * H * A⌉₊, max 4 ⌈exp (A * log 2)⌉₊, ?_⟩
  intro X hX T hT z hz
  have hx : 4 ≤ X := (le_max_left _ _).trans hX
  have hx' : (4:ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : 0 < (X:ℝ) := by linarith
  have hY : 2 ≤ scale X A 1 := by
    have hl : exp (A * log 2) ≤ X := (Nat.le_ceil _).trans
      (Nat.cast_le.mpr ((le_max_right _ _).trans hX))
    have hh := log_le_log (exp_pos _) hl
    rw [log_exp] at hh
    rw [scale, Nat.cast_one, mul_one, ← exp_log (show (0:ℝ) < 2 by norm_num),
      exp_le_exp, le_div_iff₀ ha, mul_comm]
    exact hh
  have hlim : (Ideal.absNorm (1 : Ideal R) : ℝ) ≤ limX X := by
    rw [map_one,Nat.cast_one,limX,one_le_exp_iff]
    exact div_nonneg (log_nonneg (by linarith)) (by norm_num)
  obtain ⟨hball,hz0',hz1⟩ := mem_filter.mp hz
  have hz0 : pr z ≠ 0 := mt Ideal.span_singleton_eq_bot.mp hz0'
  have hz' : pr (z+1) ≠ 0 := mt Ideal.span_singleton_eq_bot.mp hz1
  have hzz := mul_ne_zero hz0 hz'
  obtain ⟨m,r,k,hmr,hk,hy,hl,hk1,hs,ht⟩ :=
    take_small hA hY 1 (pr z * pr (z+1)) one_ne_zero hzz hlim (by rw [pf, normalizedFactors_one]; simp)
  rw [one_mul] at hmr
  obtain ⟨d,e,hd,he,hde⟩ := exists_dvd_and_dvd_of_dvd_mul
    (show m ∣ pr z * pr (z+1) from ⟨r,hmr⟩)
  obtain ⟨u,hu⟩ := hd
  obtain ⟨v,hv⟩ := he
  have hd0 := left_ne_zero_of_mul (hu ▸ hz0 : d*u ≠ 0)
  have hu0 := right_ne_zero_of_mul (hu ▸ hz0 : d*u ≠ 0)
  have he0 := left_ne_zero_of_mul (hv ▸ hz' : e*v ≠ 0)
  have hv0 := right_ne_zero_of_mul (hv ▸ hz' : e*v ≠ 0)
  have hr : r = u*v := by
    apply mul_left_cancel₀ (mul_ne_zero hd0 he0)
    rw [← hde,← hmr,hde,mul_mul_mul_comm d e u v,← hu,← hv]
  rw [hde, pf_mul hd0 he0] at hs
  rw [hr, pf_mul hu0 hv0] at ht
  have htu : ∀ p ∈ pf u, sqrt (scale X A k) < (Ideal.absNorm p:ℝ) :=
    fun p hp => ht p (mem_union_left _ hp)
  have htv : ∀ p ∈ pf v, sqrt (scale X A k) < (Ideal.absNorm p:ℝ) :=
    fun p hp => ht p (mem_union_right _ hp)
  refine ⟨k,hk,hy,d,e,?_,?_, fun a => ⟨
    om_rough hx hA hk hy (Nat.le_ceil _) hz0 hu (hT.1 z hz).1 htu a,
    om_rough hx hA hk hy (Nat.le_ceil _) hz' hv (hT.1 z hz).2 htv a⟩⟩
  · refine ⟨⟨hd0,?_⟩,⟨he0,?_⟩,?_,?_⟩
    · exact fun p hp => hs p (mem_union_left _ hp)
    · exact fun p hp => hs p (mem_union_right _ hp)
    · rw [← Nat.cast_mul,← map_mul,← hde]
      exact hl
    · have hd' : 0 < (Ideal.absNorm d:ℝ) := by exact_mod_cast (gnorm_pos_iff d).mpr hd0
      have he' : 0 < (Ideal.absNorm e:ℝ) := by exact_mod_cast (gnorm_pos_iff e).mpr he0
      rw [← log_mul hd'.ne' he'.ne',← Nat.cast_mul,← map_mul,← hde]
      exact hk1
  · refine mem_filter.mpr ⟨hball, Ideal.dvd_span_singleton.mp ⟨u,hu⟩,
      Ideal.dvd_span_singleton.mp ⟨v,hv⟩, ?_⟩
    intro p hp hpy hpd
    constructor
    · intro h
      have h' : p ∣ pr z := Ideal.dvd_span_singleton.mpr h
      rw [hu] at h'
      rcases hp.dvd_or_dvd h' with hd | hu'
      · exact hpd (dvd_mul_of_dvd_left hd _)
      · exact (htu p ((mem_pf hu0).mpr ⟨hp,hu'⟩)).not_ge hpy
    · intro h
      have h' : p ∣ pr (z+1) := Ideal.dvd_span_singleton.mpr h
      rw [hv] at h'
      rcases hp.dvd_or_dvd h' with he | hv'
      · exact hpd (dvd_mul_of_dvd_right he _)
      · exact (htv p ((mem_pf hv0).mpr ⟨hp,hv'⟩)).not_ge hpy

end
end OgpIjoint

namespace OgpIjoint
noncomputable section
open Real Finset

lemma ll_four {X : ℕ} (h : 4 ≤ X) : 0 < log (log (X : ℝ)) := by
  apply log_pos
  have hh := log_le_log (by norm_num : (0:ℝ) < 2^2) (show (2:ℝ)^2 ≤ X by norm_num; exact_mod_cast h)
  rw [log_pow] at hh
  norm_num at hh
  linarith [log_two_gt_d9]

lemma ll_y {y : ℝ} (h : 2 ≤ y) : 1/4 ≤ 1 + log (log y) := by
  have h1 : (1/2:ℝ) ≤ log y := by linarith [log_le_log (by norm_num : (0:ℝ) < 2) h,log_two_gt_d9]
  have h2 := log_le_log (by norm_num : (0:ℝ) < 1/2) h1
  rw [one_div, log_inv] at h2
  linarith [log_two_lt_d9]

lemma union_scale (A : ℝ) (ha : 64 ≤ A) :
    ∃ H : ℝ, 0 < H ∧ ∀ X : ℕ, 4 ≤ X → 0 < Real.log (Real.log X) ∧
    ∀ S : Finset ℕ, (∀ k ∈ S, 1 ≤ k ∧ 2 ≤ scale X A k) →
    (∑ k ∈ S, ((k:ℝ)^2 * Real.exp (-(k:ℝ)/1024)) / (1 + Real.log (Real.log (scale X A k)))) ≤
        H / Real.log (Real.log X) ∧
    (∑ k ∈ S, ((k:ℝ)^2 * Real.exp (-(k:ℝ)/1024)) / Real.sqrt (1 + Real.log (Real.log (scale X A k)))) ≤
        H / Real.sqrt (Real.log (Real.log X)) := by
  have ha' : 0 < A := by linarith
  let R (k : ℕ) := (k:ℝ)^3 * exp (-(1/1024) * k)
  have rs : Summable R := Real.summable_pow_mul_exp_neg_nat_mul 3 (by norm_num)
  have rp (k : ℕ) : 0 ≤ R k := by unfold R; positivity
  have rp' : 0 ≤ ∑' k, R k := tsum_nonneg rp
  refine ⟨5*A*((∑' k, R k)+1),by positivity,?_⟩
  intro X hx
  have hu := ll_four hx
  have hl : 0 < log (X:ℝ) := log_pos (by exact_mod_cast (show 1 < X by omega))
  refine ⟨hu,?_⟩
  intro S hs
  have upper : ∑ k ∈ S, 5*A*R k ≤ 5*A*((∑' k, R k)+1) := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left ((rs.sum_le_tsum S (fun k _ => rp k)).trans
      (le_add_of_nonneg_right zero_le_one)) (by positivity)
  have rr (k : ℕ) (hk : k ∈ S) :
      let U := log (log X)
      let V := 1 + log (log (scale X A k))
      0 < V ∧ U ≤ 5*A*k*V ∧ sqrt U ≤ 5*A*k*sqrt V := by
    dsimp only
    obtain ⟨hk1,hY⟩ := hs k hk
    have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk1
    have hAK : 1 ≤ A*k := one_le_mul_of_one_le_of_one_le (by linarith) hkr
    have ht := ll_y hY
    have ht' : 0 < 1 + log (log (scale X A k)) := by linarith
    have hu' : log (log X) = log (log (scale X A k)) + log (A*k) := by
      rw [scale, log_exp, log_div hl.ne' (by positivity)]
      ring
    have hle : log (log X) ≤ 5*A*k*(1 + log (log (scale X A k))) := by
      have hh := log_le_sub_one_of_pos (show 0 < A*k by linarith)
      nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ A*k by linarith),
        mul_nonneg (sub_nonneg.mpr hAK) ht'.le]
    refine ⟨ht',hle,(sqrt_le_sqrt hle).trans ?_⟩
    rw [sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ (by nlinarith) (by decide)⟩) (sqrt_nonneg _)
  constructor
  · rw [le_div_iff₀ hu, sum_mul]
    refine le_trans (sum_le_sum fun k hk => ?_) upper
    obtain ⟨hV,huv,_⟩ := rr k hk
    refine (mul_le_mul_of_nonneg_left huv (by positivity)).trans ?_
    unfold R
    rw [show -(1/1024:ℝ) * k = -(k:ℝ)/1024 by ring]
    field_simp
    exact le_of_eq (by ring)
  · rw [le_div_iff₀ (Real.sqrt_pos.2 hu), sum_mul]
    refine le_trans (sum_le_sum fun k hk => ?_) upper
    obtain ⟨hV,_,huv⟩ := rr k hk
    have hv := Real.sqrt_pos.mpr hV
    refine (mul_le_mul_of_nonneg_left huv (by positivity)).trans ?_
    unfold R
    rw [show -(1/1024:ℝ) * k = -(k:ℝ)/1024 by ring]
    field_simp
    exact le_of_eq (by ring)

end
end OgpIjoint

namespace OgpIjoint
noncomputable section
open Finset Real
open scoped Classical

private def rad (B k : ℕ) : ℝ := (4*(B:ℝ)+1)*k

private def width (Y : ℝ) := 1 + log (log Y)

private lemma width_pos {Y : ℝ} (hy : 2 ≤ Y) : 0 < width Y := by
  exact lt_of_lt_of_le (by norm_num) (ll_y hy)

variable {R : Type} [CommRing R] [IsDedekindDomain R]
private lemma weight_nonneg (Y : ℝ) (d : Ideal R) : 0 ≤ atomW Y d := by
  unfold atomW
  apply mul_nonneg (by positivity)
  exact prod_nonneg fun _ _ => by positivity

/-- Select only finitely many witnesses, retaining the full fibers over
the selected values for subsequent estimates. -/
private lemma cover {α β : Type} (S : Finset α) (R : α → β → Prop)
    (h : ∀ z ∈ S, ∃ i, R z i) :
    ∃ T : Finset β, (∀ i ∈ T, ∃ z ∈ S, R z i) ∧
      (S.card:ℝ) ≤ ∑ i ∈ T, ((S.filter (fun z => R z i)).card:ℝ) := by
  let f (z : S) := Classical.choose (h z z.property)
  let T := S.attach.image f
  refine ⟨T, ?_, ?_⟩
  · intro i hi
    obtain ⟨z,_,rfl⟩ := mem_image.mp hi
    exact ⟨z,z.property,Classical.choose_spec (h z z.property)⟩
  · have hsub : S ⊆ T.biUnion (fun i => S.filter (fun z => R z i)) := by
      intro z hz
      exact mem_biUnion.mpr ⟨f ⟨z,hz⟩,mem_image_of_mem f (mem_attach _ _),
        mem_filter.mpr ⟨hz,Classical.choose_spec (h z hz)⟩⟩
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le

variable [Module.Finite ℤ R]

private lemma band (u : Bool) {C Y : ℝ} (hc : 0 < C) (hat : Atom R C) (hy : 2 ≤ Y)
    (S : Finset (Ideal R)) (hs : ∀ d ∈ S, sm Y d) (B k : ℕ) (hk : 1 ≤ k) (a : ℤ)
    (hb : ∀ d ∈ S, |om u d - a| ≤ 2*(B:ℤ)*k) :
    ∑ d ∈ S, atomW Y d ≤ rad B k * (C * Z R Y / sqrt (width Y)) := by
  let t := 2*(B:ℤ)*k
  let J := Icc (a-t) (a+t)
  have hj : ∀ d ∈ S, om u d ∈ J := by
    intro d hd
    have h := abs_le.mp (hb d hd)
    unfold J t
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hcard : (J.card:ℝ) ≤ rad B k := by
    have h : (J.card:ℤ) ≤ (4*(B:ℤ)+1)*k := by
      rw [show J = Icc (a-t) (a+t) from rfl, Int.card_Icc]
      unfold t
      have h0 : (0:ℤ) ≤ B*k := by positivity
      rw [Int.toNat_of_nonneg (by nlinarith)]
      have hk' : (1:ℤ) ≤ k := by exact_mod_cast hk
      nlinarith
    unfold rad
    exact_mod_cast h
  rw [← sum_fiberwise_of_maps_to hj (atomW Y)]
  have hlog : 0 < Z R Y := exp_pos _
  refine le_trans (b := ∑ _i ∈ J, C * Z R Y / sqrt (width Y)) ?_ ?_
  · refine sum_le_sum fun i _ => ?_
    exact (hat Y hy _ (fun d hd => hs d (mem_filter.mp hd).1)).2 u i
      (fun _ hd => (mem_filter.mp hd).2)
  · rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)

private def valid (U : Finset R) (X : ℕ) (A : ℝ) (B k : ℕ) (z : R) (d e : Ideal R) : Prop :=
  good X (scale X A k) k d e ∧ z ∈ plate U (scale X A k) d e ∧
  ∀ a : Bool, |om a (pr z) - om a d| ≤ (B:ℤ)*k ∧ |om a (pr (z+1)) - om a e| ≤ (B:ℤ)*k

private def coeff (R : Type) [CommRing R] [IsDedekindDomain R] [Module.Finite ℤ R] (n X : ℕ) (Y K : ℝ) (k : ℕ) :=
  K * (X:ℝ)^n * exp (-(k:ℝ)/1024) / (Z R Y)^2

variable {U : Finset R} {n : ℕ}
private lemma sum_d (v : Bool) {A K C : ℝ} {B k X : ℕ}
    (hc : 0 < C) (hk : 0 < K) (hat : Atom R C) (hbound : Bound U n X A K)
    (h1 : 1 ≤ k) (hy : 2 ≤ scale X A k)
    (S : Finset R) (d : Ideal R) (a : ℤ)
    (hw : ∀ z ∈ S, ∃ e, valid U X A B k z d e)
    (hband : ∀ z ∈ S, ∀ e, valid U X A B k z d e → |om v e - a| ≤ 2*(B:ℤ)*k) :
    let Y := scale X A k
    (S.card:ℝ) ≤ coeff R n X Y K k * atomW Y d *
      (rad B k * (C * Z R Y / sqrt (width Y))) := by
  let Y := scale X A k
  obtain ⟨E,hE,he⟩ := cover S (fun z e => valid U X A B k z d e) hw
  have hsm (e : Ideal R) (h : e ∈ E) : sm Y e := by
    obtain ⟨z,_,hz⟩ := hE e h
    exact hz.1.2.1
  have hbe : ∑ e ∈ E, atomW Y e ≤ rad B k * (C * Z R Y / sqrt (width Y)) := by
    refine band v hc hat hy E hsm B k h1 a ?_
    intro e h
    obtain ⟨z,hz,hv⟩ := hE e h
    exact hband z hz e hv
  refine he.trans (le_trans (b := coeff R n X Y K k * atomW Y d * ∑ e ∈ E, atomW Y e) ?_
    (mul_le_mul_of_nonneg_left hbe (mul_nonneg (by unfold coeff; positivity) (weight_nonneg _ _))))
  rw [mul_sum]
  refine sum_le_sum fun e h => ?_
  obtain ⟨z,_,hz⟩ := hE e h
  refine le_trans ?_ (hbound k h1 hy d e hz.1)
  exact Nat.cast_le.mpr (card_le_card (fun _ ht => (mem_filter.mp ht).2.2.1))

private lemma sum_k (v : Bool) {A K C : ℝ} {B k X : ℕ}
    (hc : 0 < C) (hk : 0 < K) (hat : Atom R C) (hbound : Bound U n X A K)
    (h1 : 1 ≤ k) (hy : 2 ≤ scale X A k)
    (S : Finset R) (center : Ideal R → ℤ)
    (hw : ∀ z ∈ S, ∃ d e, valid U X A B k z d e)
    (hband : ∀ z ∈ S, ∀ d e, valid U X A B k z d e → |om v e - center d| ≤ 2*(B:ℤ)*k)
    (M : ℝ) (hd : ∀ D : Finset (Ideal R),
      (∀ d ∈ D, ∃ z ∈ S, ∃ e, valid U X A B k z d e) →
      ∑ d ∈ D, atomW (scale X A k) d ≤ M) :
    let Y := scale X A k
    (S.card:ℝ) ≤ coeff R n X Y K k * M * (rad B k * (C * Z R Y / sqrt (width Y))) := by
  let Y := scale X A k
  obtain ⟨D,hD,he⟩ := cover S (fun z d => ∃ e, valid U X A B k z d e) hw
  have hlog : 0 < Z R Y := exp_pos _
  have hrad : 0 ≤ rad B k := by unfold rad; positivity
  refine he.trans (le_trans (b := coeff R n X Y K k * (∑ d ∈ D, atomW Y d) *
    (rad B k * (C * Z R Y / sqrt (width Y)))) ?_ ?_)
  · rw [mul_sum, sum_mul]
    refine sum_le_sum fun d _ => ?_
    apply sum_d v hc hk hat hbound h1 hy _ d (center d)
    · exact fun z hz => (mem_filter.mp hz).2
    · exact fun z hz e hv => hband z (mem_filter.mp hz).1 d e hv
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hd D hD) (by unfold coeff; positivity)) (by positivity)

private def Uconst (K C : ℝ) (B : ℕ) := K * ((4*(B:ℝ)+1)*C)^2

private lemma level_joint (u v : Bool) {A K C : ℝ} {B k X : ℕ}
    (hc : 0 < C) (hk : 0 < K) (hat : Atom R C) (hbound : Bound U n X A K)
    (h1 : 1 ≤ k) (hy : 2 ≤ scale X A k)
    (S : Finset R) (hw : ∀ z ∈ S, ∃ d e, valid U X A B k z d e)
    (a b : ℤ) (hs : ∀ z ∈ S, om u (pr z) = a ∧ om v (pr (z+1)) = b) :
    (S.card:ℝ) ≤ Uconst K C B * (X:ℝ)^n *
      (((k:ℝ)^2 * exp (-(k:ℝ)/1024)) / width (scale X A k)) := by
  let Y := scale X A k
  let M := rad B k * (C * Z R Y / sqrt (width Y))
  have h0 : (0:ℤ) ≤ B*k := by positivity
  have he (z : R) (hz : z ∈ S) (d e : Ideal R) (hv : valid U X A B k z d e) :
      |om v e - b| ≤ 2*(B:ℤ)*k := by
    rw [abs_sub_comm, ← (hs z hz).2]
    exact (hv.2.2 v).2.trans (by nlinarith)
  have hsm (D : Finset (Ideal R)) (hd : ∀ d ∈ D, ∃ z ∈ S, ∃ e, valid U X A B k z d e) :
      ∑ d ∈ D, atomW Y d ≤ M := by
    refine band u hc hat hy D ?_ B k h1 a ?_
    · intro d h
      obtain ⟨z,_,e,hv⟩ := hd d h
      exact hv.1.1
    · intro d h
      obtain ⟨z,hz,e,hv⟩ := hd d h
      rw [abs_sub_comm, ← (hs z hz).1]
      exact (hv.2.2 u).1.trans (by nlinarith)
  refine (sum_k v hc hk hat hbound h1 hy S (fun _ => b) hw he M hsm).trans_eq ?_
  have hlog : 0 < Z R Y := exp_pos _
  have hsq := Real.sq_sqrt (width_pos hy).le
  have hsqrt := Real.sqrt_pos.mpr (width_pos hy)
  dsimp only [M, Y, coeff, rad, Uconst] at *
  conv_rhs => rw [← hsq]
  field_simp

private lemma level_diff (u v : Bool) {A K C : ℝ} {B k X : ℕ}
    (hc : 0 < C) (hk : 0 < K) (hat : Atom R C) (hbound : Bound U n X A K)
    (h1 : 1 ≤ k) (hy : 2 ≤ scale X A k)
    (S : Finset R) (hw : ∀ z ∈ S, ∃ d e, valid U X A B k z d e)
    (m : ℤ) (hs : ∀ z ∈ S, om v (pr (z+1)) - om u (pr z) = m) :
    (S.card:ℝ) ≤ Uconst K C B * (X:ℝ)^n *
      (((k:ℝ)^2 * exp (-(k:ℝ)/1024)) / sqrt (width (scale X A k))) := by
  let Y := scale X A k
  let M := rad B k * (C * Z R Y)
  have hlog : 0 < Z R Y := exp_pos _
  have he (z : R) (hz : z ∈ S) (d e : Ideal R) (hv : valid U X A B k z d e) :
      |om v e - (m + om u d)| ≤ 2*(B:ℤ)*k := by
    have hde := abs_le.mp (hv.2.2 u).1
    have hef := abs_le.mp (hv.2.2 v).2
    rw [← hs z hz, abs_le]
    constructor <;> linarith
  have hsm (D : Finset (Ideal R)) (hd : ∀ d ∈ D, ∃ z ∈ S, ∃ e, valid U X A B k z d e) :
      ∑ d ∈ D, atomW Y d ≤ M := by
    have ht (d : Ideal R) (h : d ∈ D) : sm Y d := by
      obtain ⟨z,_,e,hv⟩ := hd d h
      exact hv.1.1
    refine (hat Y hy D ht).1.trans (le_mul_of_one_le_left (by positivity) ?_)
    exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) B])
      (by exact_mod_cast h1)
  refine (sum_k v hc hk hat hbound h1 hy S (fun d => m + om u d) hw he M hsm).trans_eq ?_
  have hsqrt := Real.sqrt_pos.mpr (width_pos hy)
  dsimp only [M, Y, coeff, rad, Uconst] at *
  field_simp

private def level (U : Finset R) (X : ℕ) (A : ℝ) (B : ℕ) (z : R) (k : ℕ) : Prop :=
  1 ≤ k ∧ 2 ≤ scale X A k ∧ ∃ d e, valid U X A B k z d e

omit [Module.Finite ℤ R] in
private lemma collect {A K C H : ℝ} {X B : ℕ} (hk : 0 < K)
    (hpre : Pre U X A B) (S : Finset R) (hs : S ⊆ full U)
    (g : ℝ → ℝ)
    (hscale : ∀ T : Finset ℕ, (∀ k ∈ T, 1 ≤ k ∧ 2 ≤ scale X A k) →
      (∑ k ∈ T, ((k:ℝ)^2 * exp (-(k:ℝ)/1024)) / g (width (scale X A k))) ≤ H / g (log (log X)))
    (hlev : ∀ k : ℕ, 1 ≤ k → 2 ≤ scale X A k → ∀ V : Finset R, V ⊆ S →
      (∀ z ∈ V, ∃ d e, valid U X A B k z d e) →
      (V.card:ℝ) ≤ Uconst K C B * (X:ℝ)^n *
        (((k:ℝ)^2 * exp (-(k:ℝ)/1024)) / g (width (scale X A k)))) :
    (S.card:ℝ) ≤ Uconst K C B * H * (X:ℝ)^n / g (log (log X)) := by
  obtain ⟨T,hT,hc⟩ := cover S (level U X A B) (fun z hz => hpre z (hs hz))
  have ht (k : ℕ) (h : k ∈ T) : 1 ≤ k ∧ 2 ≤ scale X A k := by
    obtain ⟨z,_,hk'⟩ := hT k h
    exact ⟨hk'.1,hk'.2.1⟩
  refine hc.trans (le_trans ?_ ((mul_le_mul_of_nonneg_left (hscale T ht)
    (show 0 ≤ Uconst K C B * (X:ℝ)^n by unfold Uconst; positivity)).trans_eq (by ring)))
  rw [mul_sum]
  refine sum_le_sum fun k h => ?_
  exact hlev k (ht k h).1 (ht k h).2 _ (filter_subset _ _)
    (fun _ hz => (mem_filter.mp hz).2.2.2)

theorem union_main (n : ℕ) (A K C : ℝ) (B : ℕ) (ha : 64 ≤ A) (hk : 0 < K) (hc : 0 < C)
    (hat : Atom R C) :
    ∃ L : ℝ, 0 < L ∧ ∀ X : ℕ, 4 ≤ X → ∀ U : Finset R, Pre U X A B → Bound U n X A K → finalBound U n X L := by
  obtain ⟨H,hH,hscale⟩ := union_scale A ha
  refine ⟨Uconst K C B * H, by unfold Uconst; positivity, ?_⟩
  intro X hx U hpre hbound u v
  have hs := (hscale X hx).2
  constructor
  · intro a b
    refine collect (n:=n) hk hpre _ (filter_subset _ _) id (fun T h => (hs T h).1) ?_
    intro k h1 hy V hv hw
    exact level_joint u v hc hk hat hbound h1 hy V hw a b (fun _ hz => (mem_filter.mp (hv hz)).2)
  · intro m
    refine collect (n:=n) hk hpre _ (filter_subset _ _) Real.sqrt (fun T h => (hs T h).2) ?_
    intro k h1 hy V hv hw
    exact level_diff u v hc hk hat hbound h1 hy V hw m (fun _ hz => (mem_filter.mp (hv hz)).2)

end
end OgpIjoint

