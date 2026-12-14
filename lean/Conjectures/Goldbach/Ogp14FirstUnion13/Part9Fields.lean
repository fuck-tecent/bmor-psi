import Conjectures.Goldbach.Ogp14FirstUnion13.Part9Model
import Conjectures.Goldbach.Ogp14FirstUnion13.Part9Kummer
import Conjectures.Goldbach.Ogp14FirstUnion13.Part7Shifts

-- Adapted from the local six-energy team, Part5Fields.
section

open OAI.NumberTheory.Transcendence Arith
open Artin Artin.Actions ArtinLines IdealCount FiniteLevel Filter
open scoped Classical
noncomputable section
namespace SixFields

/-- In a transitive action the list of orbit fields consists of one field.
We retain the kernel containment in order to descend the discriminant bound. -/
theorem one_field (S : Space) (hs : 0 < S.size)
    (ht : ∀ x y : S.X, ∃ σ : GQ, S.ρ σ x = y) :
    ∃ K : IntermediateField ℚ ℂ, ∃ _ : NumberField K, S.ρ.ker ≤ GK K ∧
      deg (nf K) = S.size ∧ ∀ p : Nat.Primes, UnramifiedAt p (fun σ => S.ρ σ = 1) →
      S.fixed (Prime.PIT.Cyclic.F p) = ones (nf K) p.val := by
  obtain ⟨o⟩ := orbit_fields S
  have hd (j : Fin o.n) : deg (nf (o.K j)) = S.size := by
    obtain ⟨x,hx⟩ := o.degree j
    rw [hx,Space.orbitSize]
    exact congrArg (Nat.cast : ℕ → ℝ) (Nat.card_congr
      (Equiv.subtypeUnivEquiv (fun y => ht x y)))
  have hn : o.n = 1 := by
    have eq := o.size
    simp only [hd,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at eq
    exact_mod_cast (mul_right_cancel₀ hs.ne' (eq.trans (one_mul S.size).symm))
  let j : Fin o.n := ⟨0,by omega⟩
  have hu : Finset.univ = ({j} : Finset (Fin o.n)) := by
    ext i
    simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
    exact Fin.ext (by omega)
  refine ⟨o.K j, o.number j, o.contains j, hd j, fun p hp => ?_⟩
  rw [o.fixed p hp,hu,Finset.sum_singleton]

lemma multiplicity (l : Nat.Primes) [Fact l.val.Prime] :
    (mult 6 l.val : ℝ) = ((l.val:ℝ)-1)*(l.val:ℝ)^6 := by
  rw [mult,Nat.card_eq_fintype_card,Fintype.card_prod,ZMod.card_units,
    Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_mul,Nat.cast_sub l.property.one_le,
    Nat.cast_one,Nat.cast_pow]

lemma line_size {l : Nat.Primes} [Fact l.val.Prime] (L : Layer 6 l) :
    (lineTerm L).space.size = ((l.val:ℝ)+1) * (((l.val:ℝ)-1)*(l.val:ℝ)^6) := by
  have hp : (0 : ℝ) < mult 6 l.val := by
    exact_mod_cast (Nat.card_pos (α := (ZMod l.val)ˣ × (Fin 6 → ZMod l.val)))
  have h := line_mass L
  change |(mult 6 l.val : ℝ)⁻¹| * (lineTerm L).space.size = _ at h
  rw [abs_of_pos (inv_pos.mpr hp),inv_mul_eq_div] at h
  rw [← multiplicity l]
  exact (div_eq_iff hp.ne').mp h

lemma line_lower {l : Nat.Primes} [Fact l.val.Prime] (L : Layer 6 l)
    {σ : GQ} (h : L.fails σ) :
    ((l.val:ℝ)-1)*(l.val:ℝ)^6 ≤ (lineTerm L).space.fixed σ := by
  have hp : (0 : ℝ) < mult 6 l.val := by
    exact_mod_cast (Nat.card_pos (α := (ZMod l.val)ˣ × (Fin 6 → ZMod l.val)))
  have hv := line_value L σ
  change (mult 6 l.val : ℝ)⁻¹ * (lineTerm L).space.fixed σ = _ at hv
  change deficient 6 l.val (L.g σ) (L.v σ) at h
  rw [line_count,ite_eq_left h,inv_mul_eq_div] at hv
  rw [← multiplicity l, (div_eq_iff hp.ne').mp hv]
  apply le_mul_of_one_le_left hp.le
  exact_mod_cast Nat.le_add_right 1 _

end SixFields

namespace SixFields

variable {W : WeierstrassCurve ℤ} [(Rational W).IsElliptic]
    (P : Fin 6 → (Curve W).Point) (D : Family P)

namespace DivisionFiber
open Artin.DivisionAux

variable {W : WeierstrassCurve ℤ} {r : ℕ} {A : Fin r → (Curve W).Point}
  {l : Nat.Primes} (d : Division A l)

abbrev Code (r n : ℕ) := Coeff r n × V n

def point (u : Code r l.val) : Geo W :=
  (∑ i, (u.1 i).val • d.Q i) + d.t u.2

lemma point_spec (u : Code r l.val) :
    l.val • point d u = ∑ i, (u.1 i).val • liftQ W (A i) := by
  rw [point, smul_add, (d.torsion _).mp ⟨_,rfl⟩, add_zero, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_comm, d.divides]

lemma point_ext {u v : Code r l.val} (h : u.1 = v.1) (he : point d u = point d v) :
    u = v := by
  rw [point,point,h] at he
  exact Prod.ext h (d.inj (add_left_cancel he))

/-- The geometric points of the division group are the disjoint union of
the fibers over the reduced linear combinations of the rational tuple. -/
def Fiber (A : Fin r → (Curve W).Point) (l : Nat.Primes) :=
  {u : Coeff r l.val × Geo W // l.val • u.2 = ∑ i, (u.1 i).val • liftQ W (A i)}

def decode : Code r l.val ≃ Fiber A l := by
  refine Equiv.ofBijective (fun u => ⟨(u.1,point d u),point_spec d u⟩) ⟨?_,?_⟩
  · intro u v h
    exact point_ext d (congrArg (fun t : Fiber A l => t.val.1) h)
      (congrArg (fun t : Fiber A l => t.val.2) h)
  · rintro ⟨⟨a,X⟩,h⟩
    let Y := ∑ i, (a i).val • d.Q i
    have he : l.val • (X - Y) = 0 := by
      rw [smul_sub, sub_eq_zero]
      refine h.trans ?_
      rw [show Y = _ from rfl, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_comm,d.divides]
    obtain ⟨x,hx⟩ := (d.torsion _).mpr he
    refine ⟨(a,x),Subtype.ext (Prod.ext rfl ?_)⟩
    change Y + d.t x = X
    rw [hx,add_sub_cancel]

lemma size [(Rational W).IsElliptic] : Nat.card (Fiber A l) = l.val ^ (r+2) := by
  obtain ⟨d⟩ := division_exists A l
  rw [Nat.card_congr (decode d).symm, Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_fin, Nat.card_fin, Nat.card_zmod, pow_add]

variable [Fact l.val.Prime]

/-- In the chosen trivialization addition is componentwise. Geometrically
one subtracts one copy of each rational point whose coefficient wraps. -/
lemma carry_formula (u v : Code r l.val) :
    point d (u + v) + ∑ i, (((u.1 i).val + (v.1 i).val) / l.val) • liftQ W (A i) =
      point d u + point d v := by
  have he (i : Fin r) :
      ((u + v).1 i).val • d.Q i +
        (((u.1 i).val + (v.1 i).val) / l.val) • liftQ W (A i) =
      (u.1 i).val • d.Q i + (v.1 i).val • d.Q i := by
    rw [← d.divides, smul_comm _ l.val, ← mul_smul, ← add_smul, ← add_smul,
      Prod.fst_add, Pi.add_apply, ZMod.val_add, Nat.mod_add_div]
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
  rw [point,point,point,Prod.snd_add,map_add,add_right_comm,hs]
  abel

lemma killed (u : Code r l.val) : l.val • u = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (R := ZMod l.val), ZMod.natCast_self, zero_smul]

/-- Linear Galois action on the group of geometric points. -/
def move (σ : GQ) : Code r l.val →+ Code r l.val where
  toFun u := (u.1, (∑ i, u.1 i • d.v σ i) + d.g σ u.2)
  map_zero' := by simp
  map_add' u v := by
    refine Prod.ext rfl ?_
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, add_smul, Finset.sum_add_distrib,
      map_add]
    abel

lemma equivariant (σ : GQ) (u : Code r l.val) :
    point d (move d σ u) = act W σ (point d u) := by
  have hv (i : Fin r) : u.1 i • d.v σ i = (u.1 i).val • d.v σ i := by
    rw [← Nat.cast_smul_eq_nsmul (R := ZMod l.val), ZMod.natCast_zmod_val]
  change (∑ i, (u.1 i).val • d.Q i) +
    d.t ((∑ i, u.1 i • d.v σ i) + d.g σ u.2) = _
  simp only [point, hv, map_add, map_sum, map_nsmul, ← d.onLifts, d.onTorsion, smul_sub,
    Finset.sum_sub_distrib]
  abel

lemma move_injective (σ : GQ) : Function.Injective (move d σ) := by
  intro u v h
  have he : u.1 = v.1 := (congrArg Prod.fst h : (move d σ u).1 = (move d σ v).1)
  have hs := congrArg Prod.snd h
  simp only [move, AddMonoidHom.coe_mk, ZeroHom.coe_mk, he, add_right_inj] at hs
  exact Prod.ext he ((d.g σ).injective hs)

def representation : GQ →* Equiv.Perm (Code r l.val) :=
  MonoidHom.mk' (fun σ => Equiv.ofBijective (move d σ)
    (Finite.injective_iff_bijective.mp (move_injective d σ))) (by
    intro σ τ
    apply Equiv.ext
    intro u
    change move d (σ * τ) u = move d σ (move d τ u)
    refine point_ext d rfl ?_
    rw [equivariant, equivariant, equivariant, act_mul])

lemma trivial_iff (σ : GQ) :
    (lineTerm d.toLayer).space.ρ σ = 1 ↔ d.toLayer.trivialAt σ := by
  refine ⟨fun h => ?_,(lineTerm d.toLayer).factors σ⟩
  have he (f : Cov l.val) := (turn_fix (datum d.toLayer σ) f 0).mp
    (DFunLike.congr_fun h (f,0))
  constructor
  · apply AddEquiv.ext
    intro x
    apply Kummer.cov_separate (l := l)
    intro f
    exact sub_eq_zero.mp ((map_sub f.val _ _).symm.trans ((he f).1 x))
  · funext i
    apply Kummer.cov_separate (l := l)
    intro f
    exact ((he f).2 i).trans (map_zero f.val).symm

lemma kernel :
    (lineTerm d.toLayer).space.ρ.ker = (representation d).ker := by
  ext σ
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, trivial_iff]
  constructor
  · rintro ⟨hg,hv⟩
    apply Equiv.ext
    intro u
    change move d σ u = u
    simp [move,hg,hv]
  · intro h
    have he (u : Code r l.val) : move d σ u = u := DFunLike.congr_fun h u
    constructor
    · apply AddEquiv.ext
      intro x
      simpa [move] using congrArg Prod.snd (he (0,x))
    · funext i
      simpa [move,Pi.single_apply,ite_smul] using
        congrArg Prod.snd (he (Pi.single i 1,0))

end DivisionFiber

-- Local-to-global argument adapted from Ogp14SixEnergy, Part6Local,
-- Part6Inertia and Part6Different.
section
open NumberField Module UniqueFactorizationMonoid
open scoped Pointwise

namespace LocalDifferent

variable {K : Type} [Field K] [NumberField K]

lemma int_limit (v : FinPlace K) {n : ℕ} (hn : 0 < n) (he : v.e = 1) :
    (n : 𝓞 K) ∉ v.asIdeal ^ (n.factorization v.resPrime.val + 1) := by
  let p := v.resPrime.val
  let k := n.factorization p
  have hu : v.abv ((n / p ^ k : ℕ) : K) = 1 := by
    simpa using (v.abv_eq_one_iff ((n / p ^ k : ℕ) : 𝓞 K)).mpr
      (fun h => Nat.not_dvd_ordCompl v.resPrime.property hn.ne' ((v.natCast_mem _).mp h))
  have hs := v.step_pow_e
  rw [he, pow_one] at hs
  have hx : v.abv (n : K) = (v.step ^ k)⁻¹ := by
    calc
      _ = v.abv ((p : K) ^ k * ((n / p ^ k : ℕ) : K)) := by
        rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.ordProj_mul_ordCompl_eq_self]
      _ = _ := by rw [map_mul, hu, mul_one, map_pow, v.abv_resPrime, inv_pow, hs]
  rw [v.mem_pow_iff, zpow_neg, zpow_natCast, RingOfIntegers.coe_eq_algebraMap,
    map_natCast, hx]
  apply not_le.mpr
  simpa only [one_div] using one_div_lt_one_div_of_lt (pow_pos v.step_pos k)
    (pow_lt_pow_right₀ v.one_lt_step (Nat.lt_succ_self k))

variable [IsGalois ℚ K]

abbrev inertiaSub (v : FinPlace K) := v.asIdeal.inertia Gal(K/ℚ)

abbrev inertiaBase (v : FinPlace K) : IntermediateField ℚ K :=
  FixedPoints.intermediateField (inertiaSub v)

lemma card_inertia (v : FinPlace K) : Nat.card (inertiaSub v) = v.e := by
  rw [inertiaSub, Ideal.card_inertia_eq_ramificationIdxIn (v.asIdeal.under ℤ) v.asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx _ v.asIdeal Gal(K/ℚ)]
  rfl

lemma inertia_data (v : FinPlace K) :
    ∃ w : FinPlace (inertiaBase v), w.resPrime = v.resPrime ∧ w.e = 1 ∧
      w.asIdeal = v.asIdeal.under (𝓞 (inertiaBase v)) ∧
      w.asIdeal.map (algebraMap (𝓞 (inertiaBase v)) (𝓞 K)) = v.asIdeal ^ v.e := by
  let T := inertiaBase v
  let G := inertiaSub v
  let : IsGaloisGroup G T K := IsGaloisGroup.subgroup Gal(K/ℚ) ℚ K G
  let : IsGaloisGroup G (𝓞 T) (𝓞 K) := IsGaloisGroup.of_isFractionRing G _ _ T K
  let w : FinPlace T := v.comap (algebraMap T K)
  have hw : w.asIdeal = v.asIdeal.under (𝓞 T) := rfl
  have : v.asIdeal.LiesOver w.asIdeal := (Ideal.liesOver_iff ..).mpr hw
  have htop : v.asIdeal.inertia G = ⊤ :=
    top_unique fun s _ => Ideal.coe_mem_inertia.mp s.property
  have ht := Ideal.card_inertia_eq_ramificationIdxIn (G := G) w.asIdeal v.asIdeal
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ v.asIdeal G, htop, Subgroup.card_top, card_inertia] at ht
  have he : w.e = 1 := by
    have h := Ideal.ramificationIdx_tower (R := ℤ) w.asIdeal v.asIdeal
    rw [← ht] at h
    exact Nat.eq_of_mul_eq_mul_right v.e_pos (h.symm.trans (one_mul _).symm)
  refine ⟨w, FinPlace.resPrime_comap _ _, he, hw, ?_⟩
  have hn : w.asIdeal.map (algebraMap (𝓞 T) (𝓞 K)) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot w.ne_bot
  obtain ⟨Q, hQ, hmap⟩ := Ideal.eq_prime_pow_mul_coprime hn v.asIdeal
  rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count w.asIdeal
    v.asIdeal hn, ← ht] at hmap
  suffices Q = ⊤ by rw [this, Ideal.mul_top] at hmap; exact hmap
  by_contra h
  obtain ⟨M,hm,hM⟩ := Ideal.exists_le_maximal Q h
  have hm' : M.LiesOver w.asIdeal := by
    rw [Ideal.liesOver_iff]
    apply w.isMaximal.eq_of_le (Ideal.comap_isPrime (algebraMap (𝓞 T) (𝓞 K)) M).ne_top
    apply Ideal.map_le_iff_le_comap.mp
    rw [hmap]
    exact Ideal.mul_le_right.trans hM
  obtain ⟨s,hs⟩ := Ideal.exists_smul_eq_of_isGaloisGroup w.asIdeal v.asIdeal M G
  have hs' : (s.val : Gal(K/ℚ)) • v.asIdeal = v.asIdeal :=
    Ideal.inertia_le_stabilizer _ s.property
  have hm'' : v.asIdeal = M := hs'.symm.trans hs
  rw [sup_eq_left.mpr (hM.trans_eq hm''.symm)] at hQ
  exact v.isPrime.ne_top hQ

lemma remove_base (v : FinPlace K) (n : ℕ)
    (h : v.asIdeal ^ n ∣ differentIdeal ℤ (𝓞 K)) :
    v.asIdeal ^ n ∣ differentIdeal (𝓞 (inertiaBase v)) (𝓞 K) := by
  obtain ⟨w, _, he, hw, _⟩ := inertia_data v
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 (inertiaBase v))] at h
  apply (Ideal.prime_of_isPrime v.ne_bot v.isPrime).pow_dvd_of_dvd_mul_right n _ h
  rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap, ← Ideal.under_def, ← hw,
    ← Ideal.dvd_iff_le, not_dvd_differentIdeal_iff, ← Ideal.ramificationIdx_eq_one_iff]
  exact he

lemma different_limit (v : FinPlace K) :
    ¬ v.asIdeal ^ (v.e * (v.e.factorization v.resPrime.val + 1)) ∣
        differentIdeal ℤ (𝓞 K) := by
  let T := inertiaBase v
  have : IsGaloisGroup (inertiaSub v) T K :=
    IsGaloisGroup.subgroup Gal(K/ℚ) ℚ K (inertiaSub v)
  obtain ⟨w, hp, he, _, hmap⟩ := inertia_data v
  have ht : Algebra.intTrace (𝓞 T) (𝓞 K) 1 = (v.e : 𝓞 T) := by
    apply IsFractionRing.injective (𝓞 T) T
    rw [Algebra.algebraMap_intTrace (L := K), map_one, map_natCast,
      ← map_one (algebraMap T K), Algebra.trace_algebraMap, nsmul_one,
      ← IsGaloisGroup.card_eq_finrank (inertiaSub v), card_inertia]
  let k := v.e.factorization v.resPrime.val + 1
  have hm : v.asIdeal ^ (v.e * k) * 1 =
      (w.asIdeal ^ k).map (algebraMap (𝓞 T) (𝓞 K)) := by
    rw [mul_one, pow_mul, Ideal.map_pow, hmap]
  intro hd
  refine not_dvd_differentIdeal_of_intTrace_notMem (𝓞 T) _ _ hm 1
    (by simp) ?_ (remove_base v _ hd)
  rw [ht]
  simpa only [hp] using int_limit w v.e_pos he

def exponent (v : FinPlace K) :=
  Multiset.count v.asIdeal (normalizedFactors (differentIdeal ℤ (𝓞 K)))

lemma exponent_lt (v : FinPlace K) :
    exponent v < v.e * (v.e.factorization v.resPrime.val + 1) := by
  apply lt_of_not_ge
  intro h
  obtain ⟨Q, _, hQ⟩ := Ideal.eq_prime_pow_mul_coprime
    (show differentIdeal ℤ (𝓞 K) ≠ ⊥ from differentIdeal_ne_bot) v.asIdeal
  exact different_limit v ((pow_dvd_pow _ h).trans ⟨Q, hQ⟩)

omit [IsGalois ℚ K] in
lemma cast_count (v : FinPlace K) {m n : ℕ} (hn : 0 < n) (hd : v.resPrime.val ^ m ∣ n) :
    v.e * m ≤ Multiset.count v.asIdeal (normalizedFactors (Ideal.span {(n : 𝓞 K)})) := by
  let p := v.asIdeal.under ℤ
  have hp : p ≠ ⊥ := by
    rw [show p = _ from v.under_int]
    simpa using v.resPrime.property.ne_zero
  have hm : p.map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hp
  have hN : Ideal.span {(n : 𝓞 K)} ≠ ⊥ := by simpa using hn.ne'
  have hd' : (p.map (algebraMap ℤ (𝓞 K))) ^ m ∣ Ideal.span {(n : 𝓞 K)} := by
    rw [show p = _ from v.under_int, Ideal.map_span, Set.image_singleton, map_natCast,
      Ideal.span_singleton_pow, Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton,
      ← Nat.cast_pow]
    exact Nat.cast_dvd_cast hd
  have h := Multiset.le_iff_count.mp
    ((dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero m hm) hN).mp hd') v.asIdeal
  rw [normalizedFactors_pow, Multiset.count_nsmul,
    ← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p v.asIdeal hm,
    Nat.mul_comm] at h
  exact h

lemma assemble (l c a : ℕ) (hl : l.Prime) (hc : 0 < c)
    (hgood : ∀ v : FinPlace K, v.resPrime.val = l → (l - 1) * exponent v ≤ v.e * l)
    (hbad : ∀ v : FinPlace K, v.resPrime.val ≠ l → v.resPrime.val ∣ c →
      v.e.factorization v.resPrime.val ≤ a)
    (hsupp : ∀ v : FinPlace K, v.resPrime.val ≠ l → ¬ v.resPrime.val ∣ c → v.e = 1) :
    (discr K).natAbs ≤ (l * (2 * c ^ (a + 1))) ^ finrank ℚ K := by
  let m := l - 1
  let n := l ^ l * (c ^ (a + 1)) ^ m
  have hm : m + 1 = l := Nat.sub_add_cancel hl.one_le
  have hn : 0 < n := Nat.mul_pos (pow_pos hl.pos _) (pow_pos (pow_pos hc _) _)
  have hD : differentIdeal ℤ (𝓞 K) ≠ ⊥ := differentIdeal_ne_bot
  have hN : Ideal.span {(n : 𝓞 K)} ≠ ⊥ := by simpa using hn.ne'
  have hdiv : differentIdeal ℤ (𝓞 K) ^ m ∣ Ideal.span {(n : 𝓞 K)} := by
    apply (dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero m hD) hN).mpr
    rw [normalizedFactors_pow]
    apply Multiset.le_iff_count.mpr
    intro R
    rw [Multiset.count_nsmul]
    by_cases hmem : R ∈ normalizedFactors (differentIdeal ℤ (𝓞 K))
    · have hp := prime_of_normalized_factor R hmem
      let v : FinPlace K := ⟨R, Ideal.isPrime_of_prime hp, hp.ne_zero⟩
      by_cases he : v.resPrime.val = l
      · exact (hgood v he).trans (cast_count v hn (by rw [he]; exact dvd_mul_right _ _))
      by_cases hvc : v.resPrime.val ∣ c
      · have h' : exponent v ≤ v.e * (a+1) := (exponent_lt v).le.trans
          (Nat.mul_le_mul_left _ (Nat.succ_le_succ (hbad v he hvc)))
        refine (Nat.mul_le_mul_left m h').trans ?_
        rw [Nat.mul_comm m, Nat.mul_assoc]
        apply cast_count v hn
        rw [pow_mul]
        exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (pow_dvd_pow_of_dvd hvc _) _) _
      have h := hsupp v he hvc
      have : R.IsPrime := v.isPrime
      have : v.asIdeal.IsPrime := v.isPrime
      have hu : Algebra.IsUnramifiedAt ℤ v.asIdeal :=
        Ideal.ramificationIdx_eq_one_iff.mp h
      exact (not_dvd_differentIdeal_iff.mpr hu (dvd_of_mem_normalizedFactors hmem)).elim
    · rw [Multiset.count_eq_zero.mpr hmem, mul_zero]
      exact Nat.zero_le _
  have hd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hdiv)
  rw [map_pow, NumberField.absNorm_differentIdeal K (𝓞 K), Ideal.absNorm_span_natCast,
    RingOfIntegers.rank] at hd
  have hl2 : l ≤ 2 ^ m := hm ▸ (show m+1 ≤ 2 ^ m from Nat.lt_two_pow_self)
  have hn' : n ≤ (l * (2 * c ^ (a+1))) ^ m := by
    unfold n
    rw [show l^l = l^m * l from (congrArg (l ^ ·) hm.symm).trans (pow_succ l m),
      mul_pow, mul_pow, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl2)
  apply (Nat.pow_le_pow_iff_left (show m ≠ 0 by have := hl.two_le; omega)).mp
  rw [← pow_mul, Nat.mul_comm (finrank ℚ K) m, pow_mul]
  exact (Nat.le_of_dvd (pow_pos hn _) hd).trans (Nat.pow_le_pow_left hn' _)

end LocalDifferent

end

section
open NumberField Module Local
namespace LocalDifferent

lemma tame_index {G A : Type} [Group G] [Group A] [Finite A]
    (f : G →* A) (I H : Subgroup G) (p l : ℕ) [Fact p.Prime]
    (hl : ¬ p ∣ l) (hh : H.relIndex I ≠ 0)
    (ht : ∀ s ∈ H, s ∈ I → f s ^ (l*l) = 1) :
    (f.ker.relIndex I).factorization p ≤ H.relIndex I := by
  have hn : ¬ p ∣ Nat.card ((H ⊓ I).map f) := by
    intro h
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p h
    have he : x ^ (l*l) = 1 := by
      apply Subtype.ext
      obtain ⟨s,hs,hsx⟩ := x.prop
      exact (congrArg (· ^ (l*l)) hsx.symm).trans (ht s hs.1 hs.2)
    exact hl ((Fact.out : p.Prime).dvd_mul.mp
      (hx ▸ orderOf_dvd_of_pow_eq_one he) |>.elim id id)
  have hd : f.ker.relIndex I ∣ Nat.card ((H ⊓ I).map f) * H.relIndex I := by
    rw [← Subgroup.relIndex_ker, Subgroup.relIndex_inf_mul_relIndex]
    exact Subgroup.relIndex_dvd_of_le_left _ inf_le_left
  have ht' := Nat.card_pos (α := ((H ⊓ I).map f))
  have hr : 0 < f.ker.relIndex I := by rw [Subgroup.relIndex_ker]; exact Nat.card_pos
  have h := (Nat.factorization_le_iff_dvd hr.ne' (mul_ne_zero ht'.ne' hh)).mpr hd p
  rw [Nat.factorization_mul ht'.ne' hh, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hn, zero_add] at h
  exact h.trans ((Nat.le_mul_of_pos_left _ (Fact.out : p.Prime).pos).trans
    Nat.mul_factorization_le)

variable {l : Nat.Primes} [Fact l.val.Prime]

lemma unipotent_order (L : Layer 6 l) (s : GQ)
    (hu : ∀ x, L.g s (L.g s x - x) = L.g s x - x) :
    (lineTerm L).space.ρ s ^ (l.val*l.val) = 1 := by
  have hg (n : ℕ) (x : V l.val) : L.g (s ^ n) x = x + n • (L.g s x - x) := by
    induction n with
    | zero =>
      rw [pow_zero, zero_smul, add_zero]
      exact (L.g 1).injective ((L.lin 1 1 x).symm.trans (by rw [one_mul]))
    | succ n ih =>
      rw [pow_succ', L.lin, ih, map_add, map_nsmul, hu, succ_nsmul]
      abel
  have hz (x : V l.val) : l.val • x = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (R := ZMod l.val), ZMod.natCast_self, zero_smul]
  have hgt : L.g (s ^ l.val) = AddEquiv.refl _ :=
    AddEquiv.ext fun x => (hg _ x).trans (by rw [hz, add_zero]; rfl)
  have hv (n : ℕ) (i : Fin 6) : L.v ((s ^ l.val)^n) i = n • L.v (s ^ l.val) i := by
    induction n with
    | zero =>
      rw [pow_zero, zero_smul]
      have h := L.cocycle 1 1 i
      rw [one_mul] at h
      exact (L.g 1).injective (by rw [map_zero]; exact (left_eq_add.mp h))
    | succ n ih =>
      rw [pow_succ', L.cocycle, hgt, AddEquiv.refl_apply, ih, succ_nsmul', add_comm]
  rw [← map_pow]
  apply (lineTerm L).factors
  constructor
  · exact AddEquiv.ext fun x => (hg _ x).trans (by rw [mul_smul, hz, add_zero]; rfl)
  · rw [pow_mul]
    exact funext fun i => (hv _ i).trans (hz _)

variable {W : WeierstrassCurve ℤ} [(Rational W).IsElliptic]
    (P : Fin 6 → (Curve W).Point) (D : Family P)

lemma away (L : IntermediateField ℚ ℂ) [NumberField L]
    (hker : GK L = (lineTerm (D l).toLayer).space.ρ.ker) (v : FinPlace L)
    (hne : v.resPrime.val ≠ l.val) (hgood : ¬ v.resPrime.val ∣ W.Δ.natAbs) : v.e = 1 := by
  let p := v.resPrime
  have hd : (red W p.val).Δ ≠ 0 := by
    change (W.map (Int.castRingHom (ZMod p.val))).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    change (W.Δ : ZMod p.val) ≠ 0
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun h => hgood (by simpa using Int.natAbs_dvd_natAbs.mpr h)
  obtain ⟨R⟩ := DivisionAux.red_exists hd
  have hpl : ¬ p.val ∣ l.val := fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq p.property l.property).mp h)
  obtain ⟨ι, hι⟩ := exists_finPlace L v
  refine (congrArg FinPlace.e hι.symm).trans ((inertia_le_localGal_iff L ι).mp ?_)
  intro s hs
  rw [mem_localGal, hker, MonoidHom.mem_ker]
  exact (lineTerm (D l).toLayer).factors _ (DivisionAux.unram P (D l) R hpl ι s hs)

omit [(Rational W).IsElliptic] in
lemma bad (L : IntermediateField ℚ ℂ) [NumberField L]
    (hker : GK L = (lineTerm (D l).toLayer).space.ρ.ker) (v : FinPlace L)
    (hne : v.resPrime.val ≠ l.val) (A : ℕ)
    (hu : ∀ ι : EmbP v.resPrime, PotentiallyUnipotent A v.resPrime ι (D l).toLayer) :
    v.e.factorization v.resPrime.val ≤ A := by
  obtain ⟨ι, hι⟩ := exists_finPlace L v
  obtain ⟨H, hp, ha, hH⟩ := hu ι
  let f := (lineTerm (D l).toLayer).space.ρ.comp (resQ ι)
  have hk : localGal L ι = f.ker := by
    ext s
    rw [mem_localGal, hker]
    rfl
  have hpl : ¬ v.resPrime.val ∣ l.val := fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq v.resPrime.property l.property).mp h)
  have he := relIndex_localGal_inertia L ι
  rw [hk, hι] at he
  rw [← he]
  exact (tame_index f _ H _ _ hpl hp.ne' fun s hs hi =>
    unipotent_order (D l).toLayer (resQ ι s) (hH s hs hi)).trans ha

end LocalDifferent
end

-- Adapted from Ogp14SixEnergy.Part6Uniformizer.
section
open NumberField Module Polynomial
open scoped Pointwise
namespace LocalDifferent

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable (v : FinPlace K) (t : 𝓞 K)

omit [IsGalois ℚ K] in
lemma uniformizer : ∃ t : 𝓞 K, v.abv (t:K) = v.step⁻¹ := by
  obtain ⟨a,ha⟩ := v.intValuation_exists_uniformizer
  refine ⟨a, ?_⟩
  rw [← zpow_neg_one, v.abv_eq_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, ha]

lemma scale (x : inertiaBase v) (hx : x ≠ 0) :
    ∃ m : ℤ, v.abv (x : K) = v.step ^ ((v.e : ℤ)*m) := by
  let w := v.comap (algebraMap (inertiaBase v) K)
  have he : w.e = 1 := by
    obtain ⟨u,_,hu,h,_⟩ := inertia_data v
    have h' : u = w := IsDedekindDomain.HeightOneSpectrum.ext h
    exact h' ▸ hu
  have hs := w.step_pow_e
  rw [he, pow_one, FinPlace.resPrime_comap, ← v.step_pow_e] at hs
  refine ⟨(w.valuation (inertiaBase v) x).log, ?_⟩
  change v.abv (algebraMap (inertiaBase v) K x) = _
  rw [← FinPlace.abv_comap, w.abv_eq_step hx, hs, zpow_mul, zpow_natCast]

variable (ht : v.abv (t:K) = v.step⁻¹)
include ht

lemma term_size {x : inertiaBase v} (hx : x ≠ 0) (i : Fin v.e) :
    ∃ m : ℤ, v.abv (x:K) = v.step ^ ((v.e : ℤ)*m) ∧
      v.abv (x • (t:K) ^ i.val) = v.step ^ ((v.e : ℤ)*m - i.val) := by
  obtain ⟨m,hm⟩ := scale v x hx
  refine ⟨m,hm,?_⟩
  change v.abv ((x:K) * (t:K) ^ i.val) = _
  rw [map_mul, map_pow, hm, ht, sub_eq_add_neg, zpow_add₀ v.step_pos.ne',
    zpow_neg, zpow_natCast, inv_pow]

lemma term_le (a : Fin v.e → inertiaBase v) (i : Fin v.e) :
    v.abv (a i • (t:K) ^ i.val) ≤ v.abv (∑ j, a j • (t:K) ^ j.val) := by
  let g := fun j : Fin v.e => a j • (t:K) ^ j.val
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image Finset.univ (fun j => v.abv (g j))
    ⟨i, Finset.mem_univ i⟩
  by_cases h0 : a k = 0
  · exact (hmax i (Finset.mem_univ _)).trans (by simp [g,h0, v.abv.nonneg])
  rw [v.isNonarchimedean.apply_sum_eq_of_lt (g := g) (fun x => by simp) hk]
  · exact hmax i (Finset.mem_univ _)
  intro j hj hjk
  refine lt_of_le_of_ne (hmax j hj) fun he => ?_
  obtain ⟨m,_,hm⟩ := term_size v t ht h0 k
  have hj' : a j ≠ 0 := by
    intro h
    simp only [g,h,zero_smul,map_zero,hm] at he
    exact (zpow_pos v.step_pos _).ne he
  obtain ⟨n,_,hn⟩ := term_size v t ht hj' j
  simp only [g,hm,hn] at he
  have he' := (zpow_right_strictMono₀ v.one_lt_step).injective he
  rcases lt_trichotomy n m with h|h|h
  · have := mul_le_mul_of_nonneg_left (show n+1 ≤ m by omega) (Int.natCast_nonneg v.e)
    rw [mul_add, mul_one] at this
    omega
  · subst n; omega
  · have := mul_le_mul_of_nonneg_left (show m+1 ≤ n by omega) (Int.natCast_nonneg v.e)
    rw [mul_add, mul_one] at this
    omega

lemma expand (x : K) : ∃ a : Fin v.e → inertiaBase v, ∑ i, a i • (t:K)^i.val = x := by
  let b := fun i : Fin v.e => (t:K)^i.val
  have hi : LinearIndependent (inertiaBase v) b := by
    refine Fintype.linearIndependent_iff.mpr fun a ha i => ?_
    by_contra h
    obtain ⟨m,_,hm⟩ := term_size v t ht h i
    have hle := term_le v t ht a i
    unfold b at ha
    rw [ha,map_zero,hm] at hle
    exact (zpow_pos v.step_pos _).not_ge hle
  have : IsGaloisGroup (inertiaSub v) (inertiaBase v) K :=
    IsGaloisGroup.subgroup Gal(K/ℚ) ℚ K (inertiaSub v)
  have he : Fintype.card (Fin v.e) = finrank (inertiaBase v) K := by
    rw [Fintype.card_fin, ← IsGaloisGroup.card_eq_finrank (inertiaSub v), card_inertia]
  apply (Submodule.mem_span_range_iff_exists_fun (inertiaBase v) (v := b)).mp
  have : Nonempty (Fin v.e) := ⟨⟨0,v.e_pos⟩⟩
  rw [hi.span_eq_top_of_card_eq_finrank he]
  exact Submodule.mem_top

lemma full : Algebra.adjoin (inertiaBase v) ({(t:K)} : Set K) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨a, rfl⟩ := expand v t ht x
  exact Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (pow_mem
    (Algebra.subset_adjoin (Set.mem_singleton _)) _) _

lemma integral_coeff (a : Fin v.e → inertiaBase v) (ha : v.abv (∑ i, a i • (t:K)^i.val) ≤ 1)
    (i : Fin v.e) : v.abv (a i : K) ≤ 1 := by
  by_cases h : a i = 0
  · simp [h]
  obtain ⟨m,hm,hi⟩ := term_size v t ht h i
  have hu := (term_le v t ht a i).trans ha
  rw [hi, ← zpow_zero v.step, zpow_le_zpow_iff_right₀ v.one_lt_step] at hu
  rw [hm, ← zpow_zero v.step, zpow_le_zpow_iff_right₀ v.one_lt_step]
  by_cases hn : m ≤ 0
  · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
  have := mul_le_mul_of_nonneg_left (show 1 ≤ m by omega) (Int.natCast_nonneg v.e)
  omega

lemma inertia_inj : Function.Injective (fun g : inertiaSub v => g.val (t:K)) := by
  intro g h he
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  obtain ⟨a,rfl⟩ := expand v t ht x
  have hfix (s : inertiaSub v) (i : Fin v.e) : s.val (a i : K) = (a i : K) :=
    (a i).property s
  simp only [Algebra.smul_def, map_sum, map_mul, map_pow]
  simp only [show ∀ y : inertiaBase v, algebraMap (inertiaBase v) K y = (y:K) from
    fun _ => rfl, hfix, show g.val (t:K) = h.val (t:K) from he]

set_option maxHeartbeats 800000 in
lemma derivative_bound [Fintype (inertiaSub v)] :
    (∏ g ∈ Finset.univ.erase (1 : inertiaSub v), v.abv ((t:K) - g.val (t:K))) ≤
      (v.step ^ exponent v)⁻¹ := by
  let T := inertiaBase v
  let G := inertiaSub v
  have : IsGaloisGroup G T K := IsGaloisGroup.subgroup Gal(K/ℚ) ℚ K G
  have : IsGaloisGroup G (𝓞 T) (𝓞 K) := IsGaloisGroup.of_isFractionRing G _ _ T K
  obtain ⟨f,hf⟩ := Algebra.IsInvariant.charpoly_mem_lifts (𝓞 T) (𝓞 K) G t
  change f.map (algebraMap (𝓞 T) (𝓞 K)) = MulSemiringAction.charpoly G t at hf
  have hf0 : aeval t f = 0 := by
    rw [aeval_def, ← eval_map, hf, MulSemiringAction.eval_charpoly]
  have hd : aeval t (derivative f) ∈ differentIdeal (𝓞 T) (𝓞 K) := by
    obtain ⟨q,hq⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral t) hf0
    rw [hq, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
    exact Ideal.mul_mem_right _ _ (aeval_derivative_mem_differentIdeal (𝓞 T) T K t
      (full v t ht))
  obtain ⟨Q,_,hQ⟩ := Ideal.eq_prime_pow_mul_coprime
    (show differentIdeal ℤ (𝓞 K) ≠ ⊥ from differentIdeal_ne_bot) v.asIdeal
  have hm := Ideal.dvd_iff_le.mp (remove_base v (exponent v) ⟨Q,hQ⟩) hd
  rw [v.mem_pow_iff, zpow_neg, zpow_natCast, aeval_def, ← eval_map, ← derivative_map, hf,
    MulSemiringAction.charpoly_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (1 : G)),
    one_smul, derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub,
    eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod] at hm
  simp only [eval_sub, eval_X, eval_C, map_prod, map_sub] at hm
  exact hm

omit [IsGalois ℚ K] ht in
lemma roots_bound {J : Type} (S : Finset J) (z : J → (v.valuation K).valuationSubring)
    (hz : Function.Injective z) (f : (v.valuation K).valuationSubring[X])
    (hf : ∀ j ∈ S, f.eval (z j) = 0) (u : (v.valuation K).valuationSubring) :
    v.abv ((f.eval u).val : K) ≤ ∏ j ∈ S, v.abv ((u:K) - z j) := by
  let R := (v.valuation K).valuationSubring
  by_cases h0 : f = 0
  · simp only [h0, eval_zero, ZeroMemClass.coe_zero, map_zero]
    exact Finset.prod_nonneg fun _ _ => v.abv.nonneg _
  have hdiv : (∏ j ∈ S, (X - C (z j))) ∣ f := by
    rw [← Finset.prod_image (f := fun y : R => X - C y) hz.injOn]
    apply (Multiset.prod_X_sub_C_dvd_iff_le_roots h0 (S.image z).val).mpr
    refine Multiset.le_iff_subset (S.image z).nodup |>.mpr ?_
    intro a ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
    exact (mem_roots h0).mpr (hf j hj)
  obtain ⟨q,rfl⟩ := hdiv
  have hq : v.abv ((q.eval u).val : K) ≤ 1 := (v.abv_le_one_iff _).mpr (q.eval u).property
  rw [eval_mul, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  change v.abv (R.subtype ((∏ j ∈ S, (u - z j)) * q.eval u)) ≤ _
  rw [map_mul,map_mul]
  refine (mul_le_of_le_one_right (v.abv.nonneg _) hq).trans_eq ?_
  change v.abv (R.subtype (∏ j ∈ S, (u - z j))) = _
  rw [map_prod,map_prod]
  exact Finset.prod_congr rfl fun i _ => rfl

set_option maxHeartbeats 800000 in
lemma fiber_bound (S : Finset (inertiaSub v)) (x y : K)
    (hx : v.abv x ≤ 1) (hy : v.abv y ≤ 1) (hs : ∀ g ∈ S, g.val x = y) :
    v.abv (x-y) ≤ ∏ g ∈ S, v.abv ((t:K) - g.val (t:K)) := by
  obtain ⟨a,ha⟩ := expand v t ht x
  let R := (v.valuation K).valuationSubring
  let z : inertiaSub v → R := fun g => ⟨g.val (t:K), (v.abv_le_one_iff _).mp
    (v.abv_le_one (g.val • t))⟩
  have hz : Function.Injective z := fun _ _ h =>
    inertia_inj v t ht (congrArg Subtype.val h)
  let b (i : Fin v.e) : R := ⟨a i, (v.abv_le_one_iff _).mp
    (integral_coeff v t ht a (ha.symm ▸ hx) i)⟩
  let c : R := ⟨y, (v.abv_le_one_iff _).mp hy⟩
  let f : R[X] := (∑ i, C (b i) * X ^ i.val) - C c
  have he (g : inertiaSub v) : R.subtype (f.eval (z g)) = g.val x - y := by
    have hfix (i : Fin v.e) : g.val (a i : K) = (a i:K) := (a i).property g
    rw [← ha]
    simp only [f, eval_sub, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X,
      map_sub, map_sum, map_mul, map_pow, Algebra.smul_def,
      show ∀ u : inertiaBase v, algebraMap (inertiaBase v) K u = (u:K) from fun _ => rfl,
      hfix]
    rfl
  have hf : ∀ g ∈ S, f.eval (z g) = 0 := by
    intro g hg
    apply Subtype.ext
    exact (he g).trans (sub_eq_zero.mpr (hs g hg))
  have h := roots_bound v S z hz f hf (z 1)
  have h1 : R.subtype (f.eval (z 1)) = x-y := he 1
  rw [← h1]
  exact h

end LocalDifferent
end

-- The Gauss norm and averaging lemmas are adapted from
-- Ogp14SixEnergy.Part6Polynomial and Ogp14SixEnergy.Part6Average.
section
open NumberField Finset
namespace LocalDifferent

variable {p : ℕ} [Fact p.Prime]
    {A : Type} [AddCommGroup A] [Module (ZMod p) A] [Fintype A]

lemma move_count (f : A →ₗ[ZMod p] V p) (hf : f ≠ 0) :
    (p-1) * Fintype.card A ≤ (univ.filter fun a => f a ≠ 0).card * p := by
  obtain ⟨a,ha⟩ : ∃ a, f a ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  let g := f.toAddMonoidHom
  have h : p ≤ Nat.card g.range := by
    let i : ZMod p → g.range := fun x => ⟨x • f a, x • a, map_smul f x a⟩
    have hi : Function.Injective i := fun x y hxy =>
      smul_left_injective (ZMod p) ha (congrArg Subtype.val hxy)
    simpa only [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] using
      Nat.card_le_card_of_injective i hi
  have hk : (univ.filter fun x => f x = 0).card = Nat.card g.ker := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    rfl
  have he := card_filter_add_card_filter_not (s := univ) (fun x => f x = 0)
  rw [hk,card_univ] at he
  have hle := Nat.mul_le_mul_left (Nat.card g.ker) h
  rw [AddSubgroup.card_ker_mul_card_range, Nat.card_eq_fintype_card (α := A)] at hle
  simp only [ne_eq]
  rw [Nat.sub_mul,one_mul, Nat.mul_comm p, ← he, Nat.add_mul]
  omega

lemma average {G : Type} (S : Finset G) (f : G → A →ₗ[ZMod p] V p) (hf : ∀ g ∈ S, f g ≠ 0)
    (u : G → ℝ) (hu : ∀ g ∈ S, 0 ≤ u g ∧ u g ≤ 1)
    (h : ∀ a : A, 1 ≤ (p : ℝ)^2 * ∏ g ∈ S with f g a ≠ 0, u g ^ 2) :
    1 ≤ ((p : ℝ)^2)^p * ((∏ g ∈ S, u g)^2)^(p-1) := by
  have hc : 0 < Fintype.card A := Fintype.card_pos
  apply le_of_pow_le_pow_left₀ hc.ne' (by
    have := prod_nonneg (s := S) (f := u) fun g hg => (hu g hg).1
    positivity)
  rw [one_pow, mul_pow, ← pow_mul ((p:ℝ)^2), ← pow_mul ((∏ g ∈ S, u g)^2)]
  have hl : 1 ≤ ∏ a : A, (p:ℝ)^2 * ∏ g ∈ S with f g a ≠ 0, u g ^ 2 :=
    one_le_prod₀ (fun a _ => h a)
  simp only [prod_mul_distrib, prod_const, card_univ, prod_filter] at hl
  rw [Finset.prod_comm] at hl
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hl p
  rw [one_pow, mul_pow, ← pow_mul ((p:ℝ)^2), ← prod_pow] at ht
  refine ht.trans ?_
  rw [Nat.mul_comm p (Fintype.card A), ← prod_pow, ← prod_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine prod_le_prod₀ (fun _ _ => by positivity) ?_
  intro g hg
  rw [← prod_filter, prod_const, ← pow_mul]
  apply pow_le_pow_of_le_one (sq_nonneg _) (pow_le_one₀ (hu g hg).1 (hu g hg).2)
  exact move_count _ (hf g hg)

end LocalDifferent

namespace LocalDifferent
open NumberField Finset DivisionFiber
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinPlace K)
    {l : Nat.Primes} [Fact l.val.Prime]

set_option maxHeartbeats 1000000 in
lemma sharp {A : Type} [AddCommGroup A] [Module (ZMod l.val) A] [Fintype A]
    (hv : v.resPrime.val = l.val)
    (f : inertiaSub v → A →ₗ[ZMod l.val] V l.val) (hf : ∀ g, g ≠ 1 → f g ≠ 0)
    (B : V l.val → ℝ) (hb : ∀ i, 1 ≤ B i)
    (hprod : ∏ i ∈ univ.erase (0 : V l.val), B i ≤ (l.val : ℝ)^2)
    (hsep : ∀ a i, i ≠ 0 → ∃ x y : K, v.abv x ≤ 1 ∧ v.abv y ≤ 1 ∧
      (∀ s, f s a = i → s.val x = y) ∧ 1 ≤ B i * v.abv (x - y)^2) :
    (l.val - 1) * exponent v ≤ v.e * l.val := by
  let : Fintype (inertiaSub v) := Fintype.ofFinite _
  obtain ⟨t,ht⟩ := uniformizer v
  let d (s : inertiaSub v) := v.abv ((t:K) - s.val (t:K))
  let U := univ.erase (1 : inertiaSub v)
  have hd (s) (_ : s ∈ U) : 0 ≤ d s ∧ d s ≤ 1 :=
    ⟨v.abv.nonneg _, v.abv_le_one (t - s.val • t)⟩
  have hc (a : A) : 1 ≤ (l.val : ℝ)^2 * ∏ s ∈ U with f s a ≠ 0, d s ^ 2 := by
    let T := U.filter fun s => f s a ≠ 0
    let I := univ.erase (0 : V l.val)
    have he : 1 ≤ ∏ i ∈ I, B i * ∏ s ∈ T with f s a = i, d s ^ 2 := by
      apply one_le_prod₀
      intro i hi
      obtain ⟨x,y,hx,hy,he,h⟩ := hsep a i (mem_erase.mp hi).1
      rw [prod_pow]
      exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (v.abv.nonneg _)
        (fiber_bound v t ht _ x y hx hy fun s hs => he s (mem_filter.mp hs).2) 2)
        (zero_le_one.trans (hb _)))
    have hmap : ∀ s ∈ T, f s a ∈ I := fun s hs =>
      mem_erase.mpr ⟨(mem_filter.mp hs).2,mem_univ _⟩
    rw [prod_mul_distrib,prod_fiberwise_of_maps_to (g := fun s => f s a) hmap] at he
    exact he.trans (mul_le_mul_of_nonneg_right hprod (prod_nonneg fun _ _ => sq_nonneg _))
  have h := average U f (fun g hg => hf _ (mem_erase.mp hg).1) d hd hc
  have he : (∏ s ∈ U, d s) ≤ (v.step ^ exponent v)⁻¹ := derivative_bound v t ht
  have h' := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _)
    (pow_le_pow_left₀ (prod_nonneg fun s hs => (hd s hs).1) he 2) _) (by positivity))
  have hp := v.step_pos
  rw [← hv, ← v.step_pow_e] at h'
  rw [← hv]
  rw [inv_pow, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity),
    ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, pow_le_pow_iff_right₀ v.one_lt_step] at h'
  nlinarith

end LocalDifferent
end

section
open NumberField Polynomial WeierstrassCurve Finset
namespace LocalDifferent

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

lemma gauss_linear (x : K) :
    max 1 (v.abv x) ≤ gaussNorm v.abv 1 (X - C x) := by
  apply max_le
  · have h := le_gaussNorm v.abv (X - C x) (show (0:ℝ) ≤ 1 from zero_le_one) (X - C x).natDegree
    rw [coeff_natDegree, (monic_X_sub_C x).leadingCoeff, map_one, one_pow, one_mul] at h
    exact h
  · have h := le_gaussNorm v.abv (X - C x) (show (0:ℝ) ≤ 1 from zero_le_one) 0
    rw [Polynomial.coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, pow_zero, mul_one] at h
    simpa only [map_neg_eq_map] using h

lemma gauss_prod {I : Type} (s : Finset I) (x : I → K) :
    (∏ i ∈ s, max 1 (v.abv (x i))) ≤ gaussNorm v.abv 1 (∏ i ∈ s, (X - C (x i))) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    simpa using le_gaussNorm v.abv (1 : K[X]) (show (0:ℝ) ≤ 1 by norm_num) 0
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, gaussNorm_mul v.isNonarchimedean zero_lt_one]
    exact mul_le_mul (gauss_linear v _) ih (prod_nonneg fun _ _ => le_max_of_le_left zero_le_one)
      (le_trans (le_max_of_le_left zero_le_one) (gauss_linear v _))

lemma gauss_bound {I : Type} (s : Finset I) (x : I → K) (f : K[X])
    (h : (∏ i ∈ s, (X - C (x i))) ∣ f) :
    (∏ i ∈ s, max 1 (v.abv (x i))) * v.abv f.leadingCoeff ≤ gaussNorm v.abv 1 f := by
  obtain ⟨q,rfl⟩ := h
  rw [leadingCoeff_mul, (monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)).leadingCoeff,
    one_mul, gaussNorm_mul v.isNonarchimedean zero_lt_one]
  apply mul_le_mul (gauss_prod v s x) _ (v.abv.nonneg _)
    ((prod_nonneg fun _ _ => le_max_of_le_left zero_le_one).trans (gauss_prod v s x))
  simpa only [one_pow, mul_one, coeff_natDegree] using le_gaussNorm v.abv q (show (0:ℝ) ≤ 1 by norm_num) q.natDegree

omit [NumberField K] in
lemma double_roots [DecidableEq K] {I : Type} (s : Finset I) (x : I → K) (f : K[X])
    (h : ∀ i ∈ s, f.eval (x i) = 0)
    (hc : ∀ i ∈ s, (s.filter fun j => x i = x j).card ≤ 2) :
    (∏ i ∈ s, (X - C (x i))) ∣ f ^ 2 := by
  by_cases hn : f = 0
  · simp [hn]
  have hle : s.val.map x ≤ (f ^ 2).roots := by
    rw [roots_pow]
    apply Multiset.le_iff_count.mpr
    intro a
    rw [Multiset.count_nsmul]
    by_cases ha : a ∈ s.val.map x
    · obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp ha
      rw [Multiset.count_map]
      exact (hc i hi).trans (Nat.le_mul_of_pos_right _ (Multiset.count_pos.mpr
        ((mem_roots hn).mpr (h i hi))))
    · rw [Multiset.count_eq_zero.mpr ha]; exact Nat.zero_le _
  have hd := (Multiset.prod_X_sub_C_dvd_iff_le_roots (pow_ne_zero 2 hn) _).mpr hle
  rw [Multiset.map_map] at hd
  exact hd

variable {W : WeierstrassCurve ℤ} {l : Nat.Primes} [Fact l.val.Prime]
    {P : Fin 6 → (Curve W).Point} (D : Division P l)
    {L : IntermediateField ℚ ℂ} [NumberField L]

set_option maxHeartbeats 1000000 in
lemma torsion_prod (w : FinPlace L) (hp : w.resPrime.val = l.val) (hl : l.val ≠ 2)
    (x : V l.val → L) (hx : ∀ i, inclQbar L (x i) = (D.t i).xCoord) :
    (∏ i ∈ Finset.univ.erase (0 : V l.val), max 1 (w.abv (x i))) ≤ (l.val:ℝ)^2 := by
  let E := W.baseChange L
  let F := E.ΨSq (l.val : ℤ)
  let s := Finset.univ.erase (0 : V l.val)
  have hne (i) (hi : i ∈ s) : D.t i ≠ 0 := by
    exact fun h => (mem_erase.mp hi).1 (D.inj (h.trans (map_zero D.t).symm))
  have hroot (i) (hi : i ∈ s) : F.eval (x i) = 0 := by
    apply inclQbar_injective L
    rw [map_zero]
    change (inclQbar L).toRingHom (F.eval (x i)) = 0
    rw [← eval_map_apply]
    change (F.map (inclQbar L).toRingHom).eval (inclQbar L (x i)) = 0
    rw [hx]
    have hE : E.map (inclQbar L).toRingHom = W.baseChange qbar :=
      DivisionAux.base_twice _
    change (Polynomial.map (inclQbar L).toRingHom (E.ΨSq _)).eval _ = _
    rw [← WeierstrassCurve.map_ΨSq, hE]
    have ht := (D.torsion (D.t i)).mp ⟨i,rfl⟩
    have hnonzero := hne i hi
    generalize he : D.t i = u at ht hnonzero ⊢
    cases u with
    | zero => exact (hnonzero rfl).elim
    | some a b h =>
      exact (eval_ΨSq_eq_zero_iff_zsmul_eq_zero _ h _).mpr (zsmul_fromAffine_eq_zero_iff.mpr ht)
  have hc (i) (hi : i ∈ s) : (s.filter fun j => x i = x j).card ≤ 2 := by
    apply le_trans (b := ({i,-i} : Finset (V l.val)).card) (card_le_card ?_)
      (by simpa using card_insert_le i ({-i} : Finset (V l.val)))
    intro j hj
    obtain ⟨hj,hij⟩ := mem_filter.mp hj
    have h : (D.t j).xCoord = (D.t i).xCoord := by rw [← hx, ← hx, hij]
    rw [mem_insert, mem_singleton]
    exact (Affine.Point.eq_or_eq_neg_of_xCoord_eq (hne j hj) (hne i hi) h).imp
      (fun he => D.inj he) (fun he => D.inj (he.trans (map_neg D.t i).symm))
  have hs : F = E.preΨ (l.val : ℤ) ^ 2 := by
    have hodd : Odd (l.val : ℤ) := by exact_mod_cast l.property.odd_of_ne_two hl
    simp only [F, ΨSq, ite_eq_right (Int.not_even_iff_odd.mpr hodd), mul_one]
  have hd : (∏ i ∈ s, (X - C (x i))) ∣ F := by
    rw [hs]
    apply double_roots _ _ _ _ hc
    intro i hi
    have h := hroot i hi
    rw [hs,eval_pow] at h
    exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp h
  have hgauss : gaussNorm w.abv 1 F ≤ 1 := by
    obtain ⟨j,hj⟩ := exists_eq_gaussNorm w.abv 1 F
    rw [hj,one_pow,mul_one]
    unfold F E
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_ΨSq, coeff_map, algebraMap_int_eq]
    exact w.isNonarchimedean.apply_intCast_le_one (by simp) (by simp) (fun _ => by simp)
  have h := (gauss_bound w s x F hd).trans hgauss
  have h0 : ((l.val : ℤ) : L) ≠ 0 := by exact_mod_cast l.property.ne_zero
  have hw : w.abv (l.val : L) = (l.val : ℝ)⁻¹ := by rw [← hp, w.abv_resPrime]
  rw [show F.leadingCoeff = _ from E.leadingCoeff_ΨSq h0, Int.cast_natCast, map_pow,
    hw, inv_pow, ← div_eq_mul_inv, div_le_one (by have := l.property.pos; positivity)] at h
  exact h

end LocalDifferent

end

namespace LocalDifferent
open DivisionFiber WeierstrassCurve NumberField

variable {W : WeierstrassCurve ℤ} {l : Nat.Primes} [Fact l.val.Prime]
    {P : Fin 6 → (Curve W).Point} (d : Division P l)
    {L : IntermediateField ℚ ℂ} [NumberField L] [IsGalois ℚ L]

def displacement (σ : GQ) : Code 6 l.val →ₗ[ZMod l.val] V l.val :=
  ((AddMonoidHom.snd _ _).comp (move d σ - AddMonoidHom.id _)).toZModLinearMap l.val

lemma displace_point (σ : GQ) (a : Code 6 l.val) :
    act W σ (point d a) = point d a + d.t (displacement d σ a) := by
  rw [← equivariant]
  change (∑ i, (a.1 i).val • d.Q i) + d.t (move d σ a).2 =
    (∑ i, (a.1 i).val • d.Q i) + d.t a.2 + d.t ((move d σ a).2 - a.2)
  rw [map_sub]
  abel

lemma displacement_zero (σ : GQ) :
    displacement d σ = 0 ↔ σ ∈ (representation d).ker := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    apply Equiv.ext
    intro a
    change move d σ a = a
    exact Prod.ext rfl (sub_eq_zero.mp (DFunLike.congr_fun h a))
  · intro h
    apply LinearMap.ext
    intro a
    exact sub_eq_zero.mpr (congrArg Prod.snd
      (show move d σ a = a from DFunLike.congr_fun h a))

omit [NumberField L] [IsGalois ℚ L] in
lemma points_fixed (hker : GK L = (representation d).ker) (a : Code 6 l.val) :
    ∀ σ ∈ GK L, act W σ (point d a) = point d a := by
  intro σ hσ
  rw [displace_point, (displacement_zero d _).mpr (hker ▸ hσ)]
  simp

omit [IsGalois ℚ L] in
lemma torsion_coords (hker : GK L = (representation d).ker) :
    ∃ x : V l.val → L, ∀ i, inclQbar L (x i) = (d.t i).xCoord := by
  suffices ∀ i : V l.val, ((d.t i).xCoord : ℂ) ∈ L from
    ⟨fun i => ⟨_, this i⟩, fun _ => rfl⟩
  intro i
  apply (forall_GK_apply_eq_iff L).mp
  intro σ hσ
  have ht : act W σ (d.t i) = d.t i := by
    simpa [point] using points_fixed d hker (0,i) σ hσ
  simpa only [act, Affine.Point.xCoord_map, AlgEquiv.coe_toAlgHom] using
    congrArg Affine.Point.xCoord ht

end LocalDifferent

-- The pair of projective addition laws and congruence on a ball are
-- adapted from Ogp14SixEnergy.Part6Projective.
section
open NumberField WeierstrassCurve Projective IsLocalRing
namespace LocalDifferent

variable {F : Type} [Field F] [DecidableEq F]

def law {R : Type} [CommRing R] (E : Projective R) (b : Bool)
    (P Q : Fin 3 → R) : Fin 3 → R :=
  if b then E.addXYZ P (E.neg Q) else E.dblAddXYZ P (E.neg Q)

lemma law_map {R S : Type} [CommRing R] [CommRing S] (E : Projective R)
    (b : Bool) (P Q : Fin 3 → R) (f : R →+* S) :
    f ∘ law E b P Q = law (E.map f) b (f ∘ P) (f ∘ Q) := by
  cases b <;> simp only [law, Bool.false_eq_true, ite_false, ite_true,
    Projective.map_neg, map_addXYZ, map_dblAddXYZ]

lemma law_correct {E : Projective F} {P Q : Fin 3 → F} (b : Bool)
    (hp : E.Nonsingular P) (hq : E.Nonsingular Q) (h : law E b P Q ≠ 0) :
    E.Nonsingular (law E b P Q) ∧ Point.toAffine E (law E b P Q) =
      Point.toAffine E P - Point.toAffine E Q := by
  have hs : law E b P Q ≈ E.add P (E.neg Q) := by
    cases b
    · exact dblAddXYZ_equiv_add hp (nonsingular_neg hq) h
    · rw [add_of_addXYZ_ne_zero (show E.addXYZ P (E.neg Q) ≠ 0 from h)]
      exact Setoid.refl _
  refine ⟨(nonsingular_of_equiv hs).mpr (nonsingular_add hp (nonsingular_neg hq)), ?_⟩
  rw [Point.toAffine_of_equiv hs, Point.toAffine_add hp (nonsingular_neg hq),
    Point.toAffine_neg hq, sub_eq_add_neg]

lemma law_diagonal {E : Projective F} {P : Fin 3 → F} (b : Bool) (hp : E.Nonsingular P) :
    law E b P P 0 = 0 ∧ law E b P P 2 = 0 := by
  by_cases h : law E b P P = 0
  · simp [h]
  obtain ⟨hs,ht⟩ := law_correct b hp hp h
  rw [sub_self] at ht
  have hz : law E b P P 2 = 0 := by
    by_contra hn
    rw [Point.toAffine_of_Z_ne_zero hs hn] at ht
    exact Affine.Point.some_ne_zero _ ht
  exact ⟨X_eq_zero_of_Z_eq_zero hs.left hz,hz⟩

lemma choose_law {R : Type} [CommRing R] [IsLocalRing R] (E : Projective R)
    (P Q : Fin 3 → R)
    (hp : (E.map (residue R)).Nonsingular (residue R ∘ P))
    (hq : (E.map (residue R)).Nonsingular (residue R ∘ Q)) :
    ∃ b, ∃ i, IsUnit (law E b P Q i) := by
  obtain ⟨b,hb⟩ : ∃ b, law (E.map (residue R)) b (residue R ∘ P) (residue R ∘ Q) ≠ 0 := by
    rcases addXYZ_ne_zero_or_dblAddXYZ_ne_zero hp (nonsingular_neg hq) with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  rw [← law_map] at hb
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
  exact ⟨b,i,(residue_ne_zero_iff_isUnit _).mp hi⟩

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

abbrev Rv := (v.valuation K).valuationSubring

lemma abv_unit (a : Rv v) : IsUnit a ↔ v.abv (a : K) = 1 := by
  rw [(Valuation.valuationSubring.integers (v.valuation K)).isUnit_iff_valuation_eq_one,
    ← map_one v.abv, le_antisymm_iff (a := v.abv (a:K)), v.abv_le_iff, v.abv_le_iff,
    le_antisymm_iff.symm, map_one]
  rfl

def ballIdeal (r : ℝ) (hr : 0 < r) : Ideal (Rv v) where
  carrier := {x | v.abv (x:K) < r}
  zero_mem' := (by change v.abv 0 < r; simpa using hr); add_mem' := fun {x y} hx hy => (v.isNonarchimedean (x:K) (y:K)).trans_lt (max_lt hx hy)
  smul_mem' := by
    intro a x hx
    change v.abv ((a:K) * x) < r
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.abv.nonneg _) ((v.abv_le_one_iff _).mpr a.prop)).trans_lt hx

set_option maxHeartbeats 800000 in
lemma close_law (E : Projective (Rv v)) (b : Bool) (P Q : Fin 3 → Rv v)
    {r : ℝ} (hr : 0 < r) (h : ∀ i, v.abv ((P i:K) - Q i) < r) (i : Fin 3)
    (hz : law E b P P i = 0) : v.abv ((law E b P Q i).val : K) < r := by
  let I := ballIdeal v r hr
  let f := Ideal.Quotient.mk I
  have he : f ∘ P = f ∘ Q := funext fun i => Ideal.Quotient.eq.mpr (h i)
  have hf : f ∘ law E b P Q = f ∘ law E b P P := by rw [law_map,law_map,he]
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  exact (congrFun hf i).trans (by simp [hz, f])

end LocalDifferent

namespace LocalDifferent
open NumberField WeierstrassCurve Projective IsLocalRing
variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

lemma small_residue {x : Rv v} (hx : v.abv (x : K) < 1) : residue (Rv v) x = 0 := by
  by_contra h
  exact hx.ne ((abv_unit v x).mp ((residue_ne_zero_iff_isUnit x).mp h))

set_option maxHeartbeats 800000 in
lemma near_origin (E : Projective (Rv v)) (U : Fin 3 → Rv v) (he : E.Equation U)
    (hu : ∃ i, IsUnit (U i)) (hx : v.abv (U 0).val < 1) (hz : v.abv (U 2).val < 1) :
    v.abv (U 2).val = v.abv (U 0).val ^ 3 := by
  let H := U 1 ^ 2 + E.a₁ * U 0 * U 1 + E.a₃ * U 1 * U 2 -
    (E.a₂ * U 0 ^ 2 + E.a₄ * U 0 * U 2 + E.a₆ * U 2 ^ 2)
  have h : H * U 2 = U 0 ^ 3 := by
    unfold H
    linear_combination (E.equation_iff _).mp he
  have h1 : IsUnit (U 1) := by
    obtain ⟨i,hi⟩ := hu
    fin_cases i
    · exact (hx.ne ((abv_unit v _).mp hi)).elim
    · exact hi
    · exact (hz.ne ((abv_unit v _).mp hi)).elim
  have hH : IsUnit H := by
    rw [← residue_ne_zero_iff_isUnit]
    simp [H,small_residue v hx,small_residue v hz, (residue_ne_zero_iff_isUnit _).mpr h1]
  have ht := congrArg (fun a : Rv v => v.abv (a : K)) h
  change v.abv (H.val * (U 2).val) = v.abv ((U 0).val ^ 3) at ht
  rwa [map_mul, map_pow,(abv_unit v _).mp hH, one_mul] at ht

end LocalDifferent

namespace LocalDifferent
open NumberField WeierstrassCurve Projective IsLocalRing
variable {L : IntermediateField ℚ ℂ} [NumberField L] [IsGalois ℚ L]
    (v : FinPlace L) {W : WeierstrassCurve ℤ}

set_option maxHeartbeats 800000 in
lemma normalize (Q : Geo W) (hne : Q ≠ 0) (hfix : ∀ σ ∈ GK L, act W σ Q = Q) :
    ∃ (X : Fin 3 → L) (j : Fin 3), X j = 1 ∧ (∀ i, v.abv (X i) ≤ 1) ∧
      (∀ σ : GQ, (W.baseChange qbar).toProjective.Nonsingular
        (inclQbar L ∘ restrictK L σ ∘ X) ∧
        Point.toAffine (W.baseChange qbar) (inclQbar L ∘ restrictK L σ ∘ X) = act W σ Q) ∧
      ∀ σ τ : GQ, act W σ Q = act W τ Q → ∀ i, restrictK L σ (X i) = restrictK L τ (X i) := by
  cases Q with
  | zero => exact (hne rfl).elim
  | some x y h =>
    have he (σ : GQ) (hs : σ ∈ GK L) : σ x = x ∧ σ y = y := by
      have t := hfix σ hs
      simp only [act, Affine.Point.map_some, Affine.Point.some.injEq] at t
      exact t
    let a : L := ⟨x,(forall_GK_apply_eq_iff L).mp fun σ hs => (he σ hs).1⟩
    let b : L := ⟨y,(forall_GK_apply_eq_iff L).mp fun σ hs => (he σ hs).2⟩
    let P : Fin 3 → L := ![a,b,1]
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => v.abv (P i))
      Finset.univ_nonempty
    have hp : 1 ≤ v.abv (P j) := (map_one v.abv).symm.le.trans (hj 2 (Finset.mem_univ _))
    have h0 : P j ≠ 0 := fun h0 => by rw [h0,map_zero] at hp; exact zero_lt_one.not_ge hp
    refine ⟨fun i => P i / P j, j, div_self h0,fun i => ?_,fun σ => ?_,?_⟩
    · rw [map_div₀, div_le_one (v.abv.pos h0)]
      exact hj i (Finset.mem_univ _)
    · have hmap : inclQbar L ∘ restrictK L σ ∘ (fun i => P i / P j) =
          (σ (inclQbar L (P j)))⁻¹ • ![σ x, σ y, 1] := by
        funext i
        simp only [Function.comp_apply, inclQbar_restrictK,map_mul,map_inv₀,div_eq_inv_mul,
          Pi.smul_apply,smul_eq_mul]
        fin_cases i
        · rfl
        · rfl
        · simp [P]
      have hu : IsUnit ((σ (inclQbar L (P j)))⁻¹) := isUnit_iff_ne_zero.mpr
        (inv_ne_zero ((map_ne_zero_iff σ σ.injective).mpr
          ((map_ne_zero_iff _ (inclQbar_injective L)).mpr h0)))
      have hn : (W.baseChange qbar).toProjective.Nonsingular ![σ x,σ y,1] :=
        (nonsingular_some _ _).mpr ((W.toAffine.baseChange_nonsingular
          σ.toAlgHom.toRingHom.toIntAlgHom.injective x y).mpr h)
      rw [hmap,nonsingular_smul _ hu,Point.toAffine_smul _ hu,Point.toAffine_some hn]
      exact ⟨hn,rfl⟩
    · intro σ τ hστ i
      simp only [act,Affine.Point.map_some,Affine.Point.some.injEq] at hστ
      have e (k) : restrictK L σ (P k) = restrictK L τ (P k) := by
        apply inclQbar_injective L
        rw [inclQbar_restrictK,inclQbar_restrictK]
        fin_cases k
        · exact hστ.1
        · exact hστ.2
        · simp [P]
      rw [map_div₀,map_div₀,e,e]

end LocalDifferent

namespace LocalDifferent
open NumberField WeierstrassCurve Projective IsLocalRing
variable {L : IntermediateField ℚ ℂ} [NumberField L] (v : FinPlace L)
    {W : WeierstrassCurve ℤ}

def toBar : Rv v →+* qbar := (inclQbar L).toRingHom.comp (Rv v).subtype

lemma toBar_injective : Function.Injective (toBar v) :=
  (inclQbar_injective L).comp Subtype.val_injective

lemma smooth_reduction (hd : (red W v.resPrime.val).Δ ≠ 0)
    (P : Fin 3 → Rv v) (j : Fin 3) (hj : P j = 1)
    (hp : (W.baseChange qbar).toProjective.Nonsingular (toBar v ∘ P)) :
    ((W.baseChange (Rv v)).map (residue (Rv v))).toProjective.Nonsingular
      (residue (Rv v) ∘ P) := by
  have hΔ : ((W.baseChange (Rv v)).map (residue (Rv v))).Δ ≠ 0 := by
    rw [map_Δ,residue_ne_zero_iff_isUnit,abv_unit,WeierstrassCurve.baseChange,map_Δ]
    have h : ¬ (v.resPrime.val : ℤ) ∣ W.Δ := by
      change (W.map (Int.castRingHom (ZMod v.resPrime.val))).Δ ≠ 0 at hd
      rw [map_Δ] at hd
      exact fun e => hd ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr e)
    have ht := (v.abv_eq_one_iff (W.Δ : 𝓞 L)).mpr (mt (v.intCast_mem _).mp h)
    rw [RingOfIntegers.coe_eq_algebraMap, map_intCast] at ht
    rw [algebraMap_int_eq]
    change v.abv ((Rv v).subtype (W.Δ : Rv v)) = 1
    rwa [map_intCast]
  have h0 : residue (Rv v) ∘ P ≠ 0 := Function.ne_iff.mpr ⟨j,by simp [hj]⟩
  apply (equation_iff_nonsingular_of_Δ_ne_zero_of_ne_zero hΔ h0).mp
  have he : (W.baseChange (Rv v)).toProjective.Equation P := by
    apply (Projective.map_equation _ (toBar_injective v) P).mp
    rw [show (W.baseChange (Rv v)).toProjective.map (toBar v) = W.baseChange qbar from
      DivisionAux.base_twice _]
    exact hp.1
  exact he.map _

set_option maxHeartbeats 1200000 in
lemma separation (hd : (red W v.resPrime.val).Δ ≠ 0)
    (P Q : Fin 3 → Rv v) (j : Fin 3) (hj : P j = 1) (hk : Q j = 1)
    (hp : (W.baseChange qbar).toProjective.Nonsingular (toBar v ∘ P))
    (hq : (W.baseChange qbar).toProjective.Nonsingular (toBar v ∘ Q))
    (T : Geo W) (ht : T ≠ 0)
    (he : Point.toAffine (W.baseChange qbar) (toBar v ∘ P) -
        Point.toAffine (W.baseChange qbar) (toBar v ∘ Q) = T)
    (z : L) (hz : inclQbar L z = T.xCoord) :
    ∃ i, 1 ≤ max 1 (v.abv z) * v.abv ((P i).val - (Q i).val)^2 := by
  let E := (W.baseChange (Rv v)).toProjective
  obtain ⟨b,i,hi⟩ := choose_law E P Q (smooth_reduction v hd P j hj hp)
    (smooth_reduction v hd Q j hk hq)
  let U := law E b P Q
  have hm (A B : Fin 3 → Rv v) :
      toBar v ∘ law E b A B = law (W.baseChange qbar) b (toBar v ∘ A) (toBar v ∘ B) := by
    rw [law_map, show E.map (toBar v) = W.baseChange qbar from DivisionAux.base_twice _]
  have hu : toBar v ∘ U ≠ 0 := Function.ne_iff.mpr ⟨i,(hi.map (toBar v)).ne_zero⟩
  have hs := hm P Q
  change toBar v ∘ U = _ at hs
  obtain ⟨hn,ha⟩ := law_correct b hp hq (hs ▸ hu)
  rw [← hs] at hn ha
  rw [he] at ha
  have hnz : (toBar v ∘ U) 2 ≠ 0 := fun h =>
    ht (ha.symm.trans (Point.toAffine_of_Z_eq_zero h))
  have hux : (U 0).val / (U 2).val = z := by
    apply inclQbar_injective L
    rw [map_div₀, hz, ← ha, Point.toAffine_of_Z_ne_zero hn hnz]
    rfl
  have hu2 : (U 2).val ≠ 0 := fun h => hnz (show inclQbar L (U 2).val = 0 by rw [h,map_zero])
  have heq : E.Equation U := by
    apply (Projective.map_equation E (toBar_injective v) _).mp
    rw [show E.map (toBar v) = W.baseChange qbar from DivisionAux.base_twice _]
    exact hn.1
  let B := max 1 (v.abv z)
  have hb : 1 ≤ B := le_max_left _ _
  have hb' : 0 < B := zero_lt_one.trans_le hb
  let r := Real.sqrt B⁻¹
  have hr : 0 < r := Real.sqrt_pos.2 (inv_pos.mpr hb')
  have hr1 : r ≤ 1 := Real.sqrt_le_one.mpr (inv_le_one_of_one_le₀ hb)
  by_contra! h
  have hcl (k) : v.abv ((P k).val - (Q k).val) < r :=
    Real.lt_sqrt_of_sq_lt (by rw [← one_div,lt_div_iff₀ hb',mul_comm]; exact h k)
  have hsmall (k) (hk : law (W.baseChange qbar) b (toBar v ∘ P) (toBar v ∘ P) k = 0) :
      v.abv (U k).val < r := by
    apply close_law v E b P Q hr hcl
    apply toBar_injective v
    rw [map_zero]
    exact (congrFun (hm P P) k).trans hk
  obtain ⟨h0,h2⟩ := law_diagonal b hp
  have hx := hsmall 0 h0
  have hcu := near_origin v E U heq ⟨i,hi⟩ (hx.trans_le hr1) ((hsmall 2 h2).trans_le hr1)
  have hpos := v.abv.pos hu2
  have he1 : v.abv z * v.abv (U 0).val^2 = 1 := by
    rw [← hux,map_div₀,div_mul_eq_mul_div,div_eq_one_iff_eq hpos.ne',hcu]
    ring
  have hs2 := (Real.lt_sqrt (v.abv.nonneg _)).mp hx
  rw [← one_div,lt_div_iff₀ hb',mul_comm] at hs2
  exact hs2.not_ge (he1.ge.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))

end LocalDifferent

namespace LocalDifferent
open NumberField WeierstrassCurve

open scoped Pointwise
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinPlace K)

omit [IsGalois ℚ K] in
lemma inertia_iso (g : inertiaSub v) (x : K) :
    v.abv (g.val x) = v.abv x := by
  have he : g.val • v = v := by
    apply IsDedekindDomain.HeightOneSpectrum.ext
    rw [FinPlace.asIdeal_smul]
    exact v.asIdeal.inertia_le_stabilizer g.property
  simpa only [he, AlgEquiv.symm_apply_apply] using FinPlace.abv_smul g.val v (g.val x)


variable {L : IntermediateField ℚ ℂ} [NumberField L] [IsGalois ℚ L]
    {W : WeierstrassCurve ℤ}

/-- A local coordinate at one point must distinguish it from a translate
by nonzero torsion at the scale of the reciprocal square root of the
torsion abscissa. The coordinate only needs to be integral at this place. -/
def InertiaCoordinateBound (v : FinPlace L) (W : WeierstrassCurve ℤ) : Prop :=
  ∀ (Q T : Geo W), (∀ σ ∈ GK L, act W σ Q = Q) → T ≠ 0 →
    ∀ z : L, inclQbar L z = T.xCoord →
    ∃ x y : L, v.abv x ≤ 1 ∧ v.abv y ≤ 1 ∧
      (∀ σ : GQ, restrictK L σ ∈ inertiaSub v → act W σ Q = Q + T → restrictK L σ x = y) ∧
      1 ≤ max 1 (v.abv z) * v.abv (x-y)^2


set_option maxHeartbeats 1000000 in
lemma coordinate_bound (w : FinPlace L) (hd : (red W w.resPrime.val).Δ ≠ 0) :
    InertiaCoordinateBound w W := by
  intro Q T hfix ht z hz
  by_cases h : ∃ σ : GQ, restrictK L σ ∈ inertiaSub w ∧ act W σ Q = Q + T
  · obtain ⟨σ,hi,hσ⟩ := h
    have hn : Q ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_add] at hσ
      exact ht hσ.symm
    obtain ⟨X,j,hj,hX,ha,he⟩ := normalize w Q hn hfix
    have hu (i) : w.abv (restrictK L σ (X i)) ≤ 1 :=
      (inertia_iso w ⟨_,hi⟩ (X i)).le.trans (hX i)
    let P : Fin 3 → Rv w := fun i => ⟨_,(w.abv_le_one_iff _).mp (hX i)⟩
    let R : Fin 3 → Rv w := fun i => ⟨_,(w.abv_le_one_iff _).mp (hu i)⟩
    have hjP : P j = 1 := Subtype.ext hj
    have hjR : R j = 1 := Subtype.ext (show restrictK L σ (X j) = 1 by rw [hj,map_one])
    have ha1 := ha 1
    rw [map_one, DivisionAux.act_one] at ha1
    have hm : Projective.Point.toAffine (W.baseChange qbar) (toBar w ∘ R) -
        Projective.Point.toAffine (W.baseChange qbar) (toBar w ∘ P) = T :=
      (congrArg₂ (· - ·) (ha σ).2 ha1.2).trans (by rw [hσ,add_sub_cancel_left])
    obtain ⟨i,hi'⟩ := separation w hd R P j hjR hjP (ha σ).1 ha1.1 T ht hm z hz
    refine ⟨X i,restrictK L σ (X i),hX i,hu i,fun τ _ hτ => he τ σ (hτ.trans hσ.symm) i,?_⟩
    rw [w.abv.map_sub]
    exact hi'
  · refine ⟨0,1,by simp,by simp,fun σ hi he => (h ⟨σ,hi,he⟩).elim,?_⟩
    simpa only [zero_sub,map_neg_eq_map,map_one,one_pow,mul_one] using le_max_left 1 (w.abv z)

end LocalDifferent

end

namespace LocalDifferent
open DivisionFiber NumberField
variable {W : WeierstrassCurve ℤ} {l : Nat.Primes} [Fact l.val.Prime]
    {P : Fin 6 → (Curve W).Point} (d : Division P l)
    {L : IntermediateField ℚ ℂ} [NumberField L] [IsGalois ℚ L]

lemma good (hker : GK L = (representation d).ker) (v : FinPlace L)
    (hl : l.val ≠ 2) (hp : v.resPrime.val = l.val)
    (hd : (red W l.val).Δ ≠ 0) :
    (l.val - 1) * exponent v ≤ v.e * l.val := by
  obtain ⟨z,hz⟩ := torsion_coords d hker
  choose σ hσ using fun s : inertiaSub v => restrictK_surjective L s.val
  let f := fun s => displacement d (σ s)
  have hf (s : inertiaSub v) (hne : s ≠ 1) : f s ≠ 0 := by
    intro he
    have hm := (displacement_zero d _).mp he
    rw [← hker, ← ker_restrictK, MonoidHom.mem_ker, hσ] at hm
    exact hne (Subtype.ext hm)
  refine sharp v hp f hf (fun i => max 1 (v.abv (z i))) (fun _ => le_max_left _ _)
    (torsion_prod d v hp hl z hz) ?_
  intro a i hi
  obtain ⟨x,y,hx,hy,he,h⟩ := coordinate_bound v (W := W)
    (by have h : v.resPrime = l := Subtype.ext hp; subst l; exact hd) (point d a) (d.t i) (points_fixed d hker a)
    ((map_ne_zero_iff _ d.inj).mpr hi) (z i) (hz i)
  refine ⟨x,y,hx,hy,fun s hsi => ?_,h⟩
  rw [← hσ]
  exact he _ (by rw [hσ]; exact s.property) ((displace_point d _ a).trans (by rw [show displacement d (σ s) a = i from hsi]))

end LocalDifferent

open LocalDifferent

theorem from_local_estimates (A N : ℕ)
    (hbad : ∀ l : Nat.Primes, N ≤ l.val → ∀ p : Nat.Primes,
      p.val ≠ l.val → p.val ∣ W.Δ.natAbs →
      ∀ ι : EmbP p, PotentiallyUnipotent A p ι (D l).toLayer)
    (hgood : ∀ l : Nat.Primes, N ≤ l.val → (red W l.val).Δ ≠ 0 →
      letI : Fact l.val.Prime := ⟨l.property⟩
      let S := (lineTerm (D l).toLayer).space
      ∀ (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L],
        GK L = S.ρ.ker → ∀ v : FinPlace L, v.resPrime.val = l.val →
        (l.val - 1) * exponent v ≤ v.e * l.val) :
    ∃ b N : ℕ, 0 < b ∧ ∀ l : Nat.Primes, N ≤ l.val →
      letI : Fact l.val.Prime := ⟨l.property⟩
      let S := (lineTerm (D l).toLayer).space
      ∀ (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L],
        GK L = S.ρ.ker →
        (NumberField.discr L).natAbs ≤ (l.val * b) ^ Module.finrank ℚ L := by
  have hd : W.Δ ≠ 0 := by
    have he := (Rational W).isUnit_Δ.ne_zero
    rw [Rational, WeierstrassCurve.map_Δ] at he
    exact fun h => he (by rw [h, map_zero])
  have hc := Int.natAbs_pos.mpr hd
  refine ⟨2 * W.Δ.natAbs ^ (A+1), max N (W.Δ.natAbs+1), by positivity, ?_⟩
  intro l hl
  have hlN := (max_le_iff.mp hl).1
  have hg : (red W l.val).Δ ≠ 0 := by
    change (W.map (Int.castRingHom (ZMod l.val))).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    change (W.Δ : ZMod l.val) ≠ 0
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    have hle := Nat.le_of_dvd hc (show l.val ∣ W.Δ.natAbs by
      simpa using Int.natAbs_dvd_natAbs.mpr h)
    exact (Nat.not_succ_le_self _) (le_trans (max_le_iff.mp hl).2 hle)
  intro _ L _ _ hker
  exact assemble _ _ _ l.property hc (hgood l hlN hg L hker)
    (fun v hv h => bad P D L hker v hv A (hbad l hlN v.resPrime hv h))
    (away P D L hker)

/-- Uniformity is only needed at the finitely many primes of bad
reduction. The exponent of the multiplier can be chosen after the curve. -/
theorem normal_of_geometry
    (hbad : ∃ A N : ℕ, ∀ l : Nat.Primes, N ≤ l.val → ∀ p : Nat.Primes,
      p.val ≠ l.val → p.val ∣ W.Δ.natAbs →
      ∀ ι : EmbP p, PotentiallyUnipotent A p ι (D l).toLayer) :
    ∃ b N : ℕ, 0 < b ∧ ∀ l : Nat.Primes, N ≤ l.val →
      letI : Fact l.val.Prime := ⟨l.property⟩
      let S := (lineTerm (D l).toLayer).space
      ∀ (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L],
        GK L = S.ρ.ker →
        (NumberField.discr L).natAbs ≤ (l.val * b) ^ Module.finrank ℚ L := by
  obtain ⟨A,N,hN⟩ := hbad
  apply from_local_estimates P D A (max N 3) (fun l hl => hN l (max_le_iff.mp hl).1)
  intro l hl hd
  let : Fact l.val.Prime := ⟨l.property⟩
  intro _ L _ _ hker v hv
  have h3 := (max_le_iff.mp hl).2
  exact good (D l) (hker.trans (DivisionFiber.kernel _)) v (by omega) hv hd

/-- Root discriminant upstairs, with an integral multiplier to absorb the
bounded bad-place factors and the factor l raised to 1/(l-1). -/
theorem normal_different :
    ∃ b N : ℕ, 0 < b ∧ ∀ l : Nat.Primes, N ≤ l.val →
      letI : Fact l.val.Prime := ⟨l.property⟩
      let S := (lineTerm (D l).toLayer).space
      ∀ (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L],
        GK L = S.ρ.ker →
        (NumberField.discr L).natAbs ≤ (l.val * b) ^ Module.finrank ℚ L := by
  apply normal_of_geometry P D
  exact uniform_of_fixed P D fun p _ => Bad.fixed_at W p

theorem descend_height (S : Space) (l b : ℕ) (hl : 0 < l) (hb : 0 < b)
    (hn : ∀ (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L],
        GK L = S.ρ.ker →
        (NumberField.discr L).natAbs ≤ (l * b) ^ Module.finrank ℚ L)
    (K : IntermediateField ℚ ℂ) [NumberField K] (hK : S.ρ.ker ≤ GK K) :
    height (nf K) ≤ deg (nf K) * (Real.log l + Real.log b) := by
  obtain ⟨L,hL,hker⟩ := exists_GK_eq S.ρ.ker (S.lc {1})
  have : IsGalois ℚ L := (normal_GK_iff L).mp (by rw [hker]; infer_instance)
  have hKL : K ≤ L := (GK_le_iff L K).mp (hker.le.trans hK)
  let := incAlg hKL
  have hd := DiscProof.descend K L (l*b) (hn L hker)
  have h := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr
      (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))) (Nat.cast_le.mpr hd)
  rw [Nat.cast_natAbs, Int.cast_abs, Nat.cast_pow, Nat.cast_mul, Real.log_pow,
    Real.log_mul (by positivity) (by positivity)] at h
  exact h

end SixFields

namespace SixEnergy

open SixFields

set_option maxHeartbeats 800000 in
theorem fields {W : WeierstrassCurve ℤ} [(Rational W).IsElliptic]
    (P : Fin 6 → (Curve W).Point) (hj : ∃ M : ℕ, ∀ l : Nat.Primes, M ≤ l.val → torsionOrbit W l) (hi : Free P) :
    ∃ C : ℝ, ∃ L : ℕ, ∀ l : ℕ, l.Prime → L ≤ l → ∃ F : NF,
      deg F = ((l:ℝ)+1)*mult l ∧ height F ≤ deg F*(Real.log l+C) ∧
      ∀ p : ℕ, p.Prime → L ≤ p → p ≠ l → ¬ Cutoff.ok P l p → mult l ≤ ones F p := by
  obtain ⟨D,B,hB⟩ := compatible_family P
  obtain ⟨N,hN⟩ := marked_of_torsion P D hi hj
  obtain ⟨b,M,hb,hM⟩ := normal_different P D
  refine ⟨Real.log b, max (max N M) (B.sup id + 1), fun l hl hL => ?_⟩
  let a : Nat.Primes := ⟨l,hl⟩
  let : Fact a.val.Prime := ⟨hl⟩
  let t := lineTerm (D a).toLayer
  have hs : t.space.size = ((l:ℝ)+1)*mult l := line_size _
  have hp : 0 < t.space.size := by
    rw [hs, mult]
    have hx : 1 < (l:ℝ) := by exact_mod_cast hl.one_lt
    have hy : 0 < (l:ℝ) - 1 := sub_pos.mpr hx
    positivity
  obtain ⟨hNM,_⟩ := max_le_iff.mp hL
  obtain ⟨hn,hm⟩ := max_le_iff.mp hNM
  obtain ⟨K,hK,hsub,hdeg,hfix⟩ := one_field t.space hp (hN a hn)
  refine ⟨nf K,hdeg.trans hs,descend_height t.space l b hl.pos hb (hM a hm) K hsub,?_⟩
  intro p hpr hlarge hpl hbad
  let q : Nat.Primes := ⟨p,hpr⟩
  have hq : q.val ∉ B := by
    intro h
    have hle : p ≤ B.sup id := Finset.le_sup (f := id) h
    omega
  obtain ⟨hu,hf⟩ := (hB q hq).2 a (fun eq => hpl (congrArg Subtype.val eq))
  have hram : UnramifiedAt q (fun σ => t.space.ρ σ = 1) :=
    fun ι s h => t.factors _ (hu ι s h)
  exact (line_lower (D a).toLayer (hf.mp hbad)).trans_eq (hfix q hram)

end SixEnergy
end
end
