import Conjectures.Goldbach.Ogp14SieveAsymptotic.Part5Interfaces

open OAI.NumberTheory.Transcendence Arith
open FiniteLevel Cutoff IdealCount
open scoped Classical
noncomputable section
namespace Artin

-- One number field per orbit. Its embeddings form the given transitive set.
def nf (K : IntermediateField ℚ ℂ) [NumberField K] : NF := ⟨K⟩

structure OrbitFields (S : Space) where
  n : ℕ
  K : Fin n → IntermediateField ℚ ℂ
  [number : ∀ j, NumberField (K j)]
  contains : ∀ j, S.ρ.ker ≤ GK (K j)
  size : (∑ j, deg (nf (K j))) = S.size
  degree : ∀ j, ∃ x : S.X, deg (nf (K j)) = S.orbitSize x
  fixed : ∀ p : Nat.Primes, UnramifiedAt p (fun σ => S.ρ σ = 1) →
    S.fixed (Prime.PIT.Cyclic.F p) = ∑ j, ones (nf (K j)) p.val

instance {S : Space} (o : OrbitFields S) (j : Fin o.n) : NumberField (o.K j) :=
  o.number j

namespace OrbitProof

open Local Prime.PIT.Cyclic MulAction

def stab (S : Space) (x : S.X) := stabilizer (Equiv.Perm S.X) x

lemma contains (S : Space) (x : S.X) : S.ρ.ker ≤ (stab S x).comap S.ρ := by
  intro σ hσ
  rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp hσ]
  exact Subgroup.one_mem _

def points (S : Space) (x : S.X) := Set.range fun σ => S.ρ σ x

set_option maxHeartbeats 800000 in
lemma fixed_card (S : Space) (x : S.X) (K : IntermediateField ℚ ℂ) [NumberField K]
    (hK : GK K = (stab S x).comap S.ρ) (p : Nat.Primes)
    (hu : UnramifiedAt p (fun σ => S.ρ σ = 1)) :
    (Nat.card {y : points S x // S.ρ (F p) y.val = y.val} : ℝ) =
      ones (nf K) p.val := by
  have hi : ∀ ι : qbar →+* Qpbar p, inertia p.val ≤ localGal K ι := by
    intro ι s hs
    rw [mem_localGal, hK]
    exact contains S x (hu ι s hs)
  have crit (σ : GQ) : v K p σ ∈ Prime.PIT.ones K p ↔
      S.ρ (F p) (S.ρ σ x) = S.ρ σ x := by
    rw [criterion hK hi, twist, stab, mem_stabilizer_iff, mul_smul, mul_smul,
      inv_smul_eq_iff]
    rfl
  have fib (σ τ : GQ) (hs : v K p σ ∈ Prime.PIT.ones K p) :
      v K p σ = v K p τ ↔ S.ρ τ x = S.ρ σ x := by
    rw [fiber hK hi σ τ hs, stab, mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
    rfl
  let := Fintype.ofFinite (points S x)
  rw [ones, ite_eq_left p.property, Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply congrArg (Nat.cast : ℕ → ℝ)
  change _ = (Prime.PIT.ones K p).card
  choose rep hrep using (fun y : points S x => (show ∃ σ, S.ρ σ x = y.val from y.property))
  have mem (y : points S x) : v K p (rep y) ∈ Prime.PIT.ones K p ↔
      S.ρ (F p) y.val = y.val := by rw [crit,hrep]
  refine Finset.card_bij (fun y _ => v K p (rep y))
    (fun y h => (mem y).mpr (Finset.mem_filter.mp h).2) ?_ ?_
  · intro y hy z _ he
    have hh := (fib _ _ ((mem y).mpr (Finset.mem_filter.mp hy).2)).mp he
    rw [hrep,hrep] at hh
    exact Subtype.ext hh.symm
  · intro w hw
    obtain ⟨σ,rfl⟩ := onto K p w hw
    let y : points S x := ⟨S.ρ σ x,σ,rfl⟩
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (crit σ).mp hw⟩,
      ((fib σ (rep y) hw).mpr (hrep y)).symm⟩

lemma count_split {X I : Type} [Finite X] [Fintype I] (Y : I → Set X)
    (e : X ≃ Σ i, Y i) (he : ∀ y, e.symm y = y.2.val) (P : X → Prop) :
    (Nat.card {x // P x} : ℝ) = ∑ i, (Nat.card {y : Y i // P y.val} : ℝ) := by
  have ext (a b : Σ i, Y i) (hab : a = b) (ha : P a.2.val) (hb : P b.2.val) :
      (⟨a.1,a.2,ha⟩ : Σ i, {y : Y i // P y.val}) = ⟨b.1,b.2,hb⟩ := by
    subst b
    rfl
  let f : {x // P x} ≃ Σ i, {y : Y i // P y.val} :=
    { toFun := fun x => ⟨(e x.val).1, (e x.val).2, by
        rw [← he, e.symm_apply_apply]
        exact x.property⟩
      invFun := fun y => ⟨e.symm ⟨y.1,y.2.val⟩, by rw [he]; exact y.2.property⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply _)
      right_inv := by
        rintro ⟨i,y,h⟩
        exact ext _ _ (e.apply_symm_apply ⟨i,y⟩) _ h }
  rw [Nat.card_congr f, Nat.card_sigma, Nat.cast_sum]

end OrbitProof

open OrbitProof in
-- Apply exists_GK_eq to stabilizers, then Cyclic.criterion, onto and fiber.
theorem orbit_fields (S : Space) : Nonempty (OrbitFields S) := by
  let : MulAction GQ S.X := MulAction.compHom S.X S.ρ
  let I := MulAction.orbitRel.Quotient GQ S.X
  let := Fintype.ofFinite I
  let x : I → S.X := Quotient.out
  let e := (Fintype.equivFin I).symm
  let d : S.X ≃ Σ i : I, points S (x i) := MulAction.selfEquivSigmaOrbits GQ S.X
  choose K hN hK using fun i : I =>
    exists_GK_eq ((stab S (x i)).comap S.ρ) (S.lc (stab S (x i)))
  have hd (i : I) : deg (nf (K i)) = S.orbitSize (x i) := by
    change (Module.finrank ℚ (K i) : ℝ) = _
    rw [← index_GK, hK]
    exact congrArg (Nat.cast : ℕ → ℝ)
      (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer GQ (x i)).symm)
  refine ⟨⟨Fintype.card I, fun j => K (e j), ?_, ?_, ?_, ?_⟩⟩
  · intro j
    rw [hK]
    exact contains S _
  · rw [Equiv.sum_comp e (fun i => deg (nf (K i))), Space.size, Nat.card_congr d,
      Nat.card_sigma, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => hd i
  · exact fun j => ⟨x (e j), hd _⟩
  · intro p hp
    rw [Equiv.sum_comp e (fun i => ones (nf (K i)) p.val)]
    refine (count_split (fun i => points S (x i)) d (fun _ => rfl)
      (fun y => S.ρ (Prime.PIT.Cyclic.F p) y = y)).trans ?_
    exact Finset.sum_congr rfl fun i _ => fixed_card S _ _ (hK i) p hp

namespace DiscProof

-- Trace kernel argument from Conjectures.Goldbach.Anon12Artin.Different
-- by a-cold-bird. Use a prime-dependent exponent to retain the degree factor
-- only once in the bound for the root discriminant.
open NumberField Module UniqueFactorizationMonoid
open scoped Pointwise

variable (K : Type) [Field K] [NumberField K]

def traceKernel (I : Ideal ℤ) : Ideal (𝓞 K) where
  toAddSubmonoid := {
    carrier := {x | ∀ y, Algebra.trace ℤ (𝓞 K) (x*y) ∈ I}
    zero_mem' := by simp, add_mem' := by
      intro x y hx hy z
      rw [add_mul,map_add]
      exact I.add_mem (hx z) (hy z) }
  smul_mem' := by
    intro r x hx y
    rw [smul_eq_mul,mul_comm r,mul_assoc]
    exact hx (r*y)

lemma stable (I : Ideal ℤ) (σ : Gal(K/ℚ)) {x : 𝓞 K} (hx : x ∈ traceKernel K I) :
    σ • x ∈ traceKernel K I := by
  let emb := MulSemiringAction.toAlgEquiv ℤ (𝓞 K) σ
  intro y
  change Algebra.trace ℤ (𝓞 K) (emb x * y) ∈ I
  have he : emb x * y = emb (x * emb.symm y) := by rw [map_mul,emb.apply_symm_apply]
  rw [he,Algebra.trace_eq_of_algEquiv]
  exact hx _

lemma proper (I : Ideal ℤ) (hn : (finrank ℚ K : ℤ) ∉ I) : traceKernel K I ≠ ⊤ := by
  intro he
  have hone : 1 ∈ traceKernel K I := he.symm ▸ Submodule.mem_top
  have h := (show ∀ y, Algebra.trace ℤ (𝓞 K) (1*y) ∈ I from hone) 1
  have ht := Algebra.trace_algebraMap (R := ℤ) (S := 𝓞 K) (1 : ℤ)
  rw [map_one,nsmul_one,RingOfIntegers.rank] at ht
  rw [one_mul,ht] at h
  exact hn h

variable [IsGalois ℚ K]

set_option maxHeartbeats 800000 in
lemma different_limit (q a : ℕ) (hq : q.Prime) (ha : ¬ q^a ∣ finrank ℚ K)
    (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver (Ideal.span {(q : ℤ)})] :
    ¬ (P ^ P.ramificationIdx ℤ)^a ∣ differentIdeal ℤ (𝓞 K) := by
  classical
  let p : Ideal ℤ := Ideal.span {(q : ℤ)}
  have : Fact q.Prime := ⟨hq⟩
  have hp : p ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (Int.natCast_ne_zero.mpr hq.ne_zero)
  have hm : p.map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hp
  obtain ⟨Q,hcop,hfact⟩ := Ideal.eq_prime_pow_mul_coprime hm P
  rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p P hm] at hfact
  have hmul : (P ^ P.ramificationIdx ℤ)^a * Q^a = (p^a).map (algebraMap ℤ (𝓞 K)) := by
    rw [Ideal.map_pow,hfact,mul_pow]
  have hn : (finrank ℚ K : ℤ) ∉ p^a := by
    unfold p
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact_mod_cast ha
  intro hdiv
  have hle : Q^a ≤ traceKernel K (p^a) := by
    intro x hx y
    by_contra hnot
    have ht : Algebra.intTrace ℤ (𝓞 K) (x*y) ∉ p^a := by
      rw [Algebra.intTrace_eq_trace]
      exact hnot
    exact not_dvd_differentIdeal_of_intTrace_notMem ℤ _ _ hmul (x*y)
      ((Q^a).mul_mem_right y hx) ht hdiv
  obtain ⟨M,hmax,hsub⟩ := Ideal.exists_le_maximal _ (proper K _ hn)
  have hqm : Q ≤ M := Ideal.IsPrime.le_of_pow_le (hle.trans hsub)
  have hqmem : (algebraMap ℤ (𝓞 K)) (q : ℤ) ∈ M := by
    have hle' : p.map (algebraMap ℤ (𝓞 K)) ≤ M := hfact.trans_le (Ideal.mul_le_right.trans hqm)
    exact hle' (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton _)))
  have : M.LiesOver p := (Ideal.liesOver_span_iff hmax.isPrime.ne_top
    (Nat.prime_iff_prime_int.mp hq)).mpr hqmem
  obtain ⟨σ,hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p P M Gal(K/ℚ)
  have hP : traceKernel K (p^a) ≤ P := by
    intro x hx
    apply (Ideal.smul_mem_pointwise_smul_iff (a := σ)).mp
    rw [hσ]
    exact hsub (stable K _ σ hx)
  have hQP : Q ≤ P := Ideal.IsPrime.le_of_pow_le (hle.trans hP)
  rw [sup_eq_left.mpr hQP] at hcop
  exact (inferInstance : P.IsPrime).ne_top hcop

set_option maxHeartbeats 1200000 in
lemma different_support (c : ℕ) (hc : 0 < c)
    (hs : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr K → q ∣ c) :
    differentIdeal ℤ (𝓞 K) ∣ Ideal.span {((finrank ℚ K * c : ℕ) : 𝓞 K)} := by
  classical
  let D := differentIdeal ℤ (𝓞 K)
  let n := finrank ℚ K
  let J := Ideal.span {((n * c : ℕ) : 𝓞 K)}
  have hn : 0 < n := finrank_pos
  have hD : D ≠ 0 := differentIdeal_ne_bot
  have hJ : J ≠ 0 := mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr (Nat.mul_pos hn hc).ne')
  apply (dvd_iff_normalizedFactors_le_normalizedFactors hD hJ).mpr
  apply Multiset.le_iff_count.mpr
  intro P
  by_cases hmem : P ∈ normalizedFactors D
  · have hprime : Prime P := prime_of_normalized_factor P hmem
    have : P.IsPrime := Ideal.isPrime_of_prime hprime
    have : P.IsMaximal := (Ideal.isPrime_of_prime hprime).isMaximal hprime.ne_zero
    obtain ⟨q,f,hf,hqP,hq,hN⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
    have hnorm := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hmem))
    unfold D at hnorm
    rw [hN,NumberField.absNorm_differentIdeal K (𝓞 K)] at hnorm
    have hqc := hs q hq (Int.natAbs_dvd_natAbs.mp ((dvd_pow_self q hf.ne').trans hnorm))
    let p := Ideal.span {(q : ℤ)}
    have : Fact q.Prime := ⟨hq⟩
    have : P.LiesOver p := (Ideal.liesOver_span_iff (inferInstance : P.IsPrime).ne_top
      (Nat.prime_iff_prime_int.mp hq)).mpr (by simpa only [map_natCast] using hqP)
    have hp : p ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (Int.natCast_ne_zero.mpr hq.ne_zero)
    have hm : p.map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hp
    let a := n.factorization q + 1
    have hle : (p.map (algebraMap ℤ (𝓞 K))) ^ a ∣ J := by
      have hd : q ^ a ∣ n * c := by
        rw [show a = n.factorization q + 1 from rfl, pow_succ]
        exact mul_dvd_mul (Nat.ordProj_dvd n q) hqc
      unfold p J
      rw [Ideal.dvd_iff_le,Ideal.map_span,Set.image_singleton,map_natCast,
        Ideal.span_singleton_pow]
      exact Ideal.span_singleton_le_span_singleton.mpr (by
        rw [← Nat.cast_pow]
        exact Nat.cast_dvd_cast hd)
    have hcount := Multiset.le_iff_count.mp
      ((dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero a hm) hJ).mp hle) P
    refine le_trans ?_ hcount
    rw [normalizedFactors_pow, Multiset.count_nsmul,
      ← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p P hm, Nat.mul_comm]
    apply le_of_not_ge
    intro hbad
    apply different_limit K q a hq (Nat.pow_succ_factorization_not_dvd hn.ne' hq) P
    rw [← pow_mul]
    obtain ⟨Q,_,hQ⟩ := Ideal.eq_prime_pow_mul_coprime hD P
    exact (pow_dvd_pow P hbad).trans ⟨Q,hQ⟩
  · rw [Multiset.count_eq_zero.mpr hmem]
    exact Nat.zero_le _

lemma upper (c : ℕ) (hc : 0 < c)
    (hs : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr K → q ∣ c) :
    (discr K).natAbs ≤ (finrank ℚ K * c) ^ finrank ℚ K := by
  have hnorm := Ideal.absNorm_dvd_absNorm_of_le
    (Ideal.dvd_iff_le.mp (different_support K c hc hs))
  rw [NumberField.absNorm_differentIdeal K (𝓞 K), Ideal.absNorm_span_natCast,
    RingOfIntegers.rank] at hnorm
  exact Nat.le_of_dvd (pow_pos (Nat.mul_pos finrank_pos hc) _) hnorm

set_option maxHeartbeats 800000 in
lemma descend (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (b : ℕ) (h : (discr L).natAbs ≤ b ^ finrank ℚ L) :
    (discr F).natAbs ≤ b ^ finrank ℚ F := by
  have hd : (discr F).natAbs ^ finrank F L ∣ (discr L).natAbs := by
    rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)]
    exact dvd_mul_left _ _
  apply (Nat.pow_le_pow_iff_left (show finrank F L ≠ 0 from finrank_pos.ne')).mp
  rw [← pow_mul, finrank_mul_finrank]
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero L)) hd).trans h

lemma weight (F : NF) (b m k : ℕ) (hb : 0 < b) (hm : 0 < m)
    (h : (discr F.K).natAbs ≤ (m ^ k * (b * m)) ^ finrank ℚ F.K) :
    wt F ≤ (3 + Real.log b + k) * (1 + Real.log m) * deg F := by
  have hd : 1 ≤ deg F := by
    unfold deg
    exact_mod_cast (show 1 ≤ finrank ℚ F.K from finrank_pos)
  have hbp : 1 ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b from hb)
  have hmp : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
  have ht : height F ≤ deg F * (k * Real.log m + (Real.log b + Real.log m)) := by
    have hl := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr
      (Int.natAbs_pos.mpr (discr_ne_zero F.K))) (Nat.cast_le.mpr h)
    rw [Nat.cast_natAbs, Int.cast_abs, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_mul, Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_mul (by positivity) (by positivity)] at hl
    exact hl
  have hx : 2 + (k * Real.log m + (Real.log b + Real.log m)) ≤
      (3 + Real.log b + k) * (1 + Real.log m) := by
    nlinarith [Real.log_nonneg hbp, Real.log_nonneg hmp, Nat.cast_nonneg (α := ℝ) k]
  unfold wt
  linarith [mul_le_mul_of_nonneg_right hx (dnn F)]

end DiscProof

-- Bound the different upstairs in the normal field of the kernel,
-- then descend the root discriminant by the tower formula.
set_option maxHeartbeats 1000000 in
theorem discriminant (r : ℕ) (B : Finset ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : Finset ℕ), primes A → ∀ (S : Space),
      Nat.card S.ρ.range ≤ modN A ^ (2*r+4) →
      (∀ p : Nat.Primes, p.val ∉ B ∪ A → UnramifiedAt p (fun σ => S.ρ σ = 1)) →
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K], S.ρ.ker ≤ GK K →
        wt (nf K) ≤ C * (1 + Real.log (modN A)) * deg (nf K) := by
  let b := modN (B.filter Nat.Prime)
  have hb : 0 < b := Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.pos
  let k := 2*r+4
  refine ⟨3 + Real.log b + k, ?_, ?_⟩
  · have hb' : 1 ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b from hb)
    linarith [Real.log_nonneg hb', Nat.cast_nonneg (α := ℝ) k]
  intro A hA S hsize hu K hK hsub
  have hm : 0 < modN A := Finset.prod_pos fun q hq => (hA q hq).pos
  obtain ⟨L,hL,hker⟩ := exists_GK_eq S.ρ.ker (S.lc {1})
  have : IsGalois ℚ L := (normal_GK_iff L).mp (by rw [hker]; infer_instance)
  have hn : Module.finrank ℚ L ≤ modN A ^ k := by
    rw [← index_GK, hker, Subgroup.index_ker]
    exact hsize
  have hs (q : ℕ) (hq : q.Prime) (hd : (q : ℤ) ∣ NumberField.discr L) :
      q ∣ b * modN A := by
    have : Fact q.Prime := ⟨hq⟩
    have hmem : q ∈ B ∪ A := by
      by_contra hbad
      apply (Local.not_dvd_discr_iff q L).mpr _ hd
      intro ι s hin
      rw [Local.mem_localGal, hker, MonoidHom.mem_ker]
      exact hu ⟨q,hq⟩ hbad ι s hin
    rcases Finset.mem_union.mp hmem with h|h
    · exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun i => i)
        (Finset.mem_filter.mpr ⟨h,hq⟩)) _
    · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun i => i) h) _
  have hKL : K ≤ L := (GK_le_iff L K).mp (hker.le.trans hsub)
  let := incAlg hKL
  apply DiscProof.weight (nf K) b (modN A) k hb hm
  apply DiscProof.descend K L
  exact (DiscProof.upper L _ (Nat.mul_pos hb hm) hs).trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hn) _)

set_option maxHeartbeats 1200000 in
theorem materialize {T : ℕ → Prop} {r : ℕ} {B A : Finset ℕ}
    (E : Expansion T r B A) (C : ℝ)
    (hd : ∀ i (K : IntermediateField ℚ ℂ) [NumberField K], (E.s i).ρ.ker ≤ GK K →
      wt (nf K) ≤ C * (1 + Real.log (modN A)) * deg (nf K)) :
    ∃ v : Data, v.represents T ∧ v.bad = B ∪ A ∧
      (∑ i, |v.coeff i| * deg (v.fields i)) ≤ budget A ∧
      (∀ i, wt (v.fields i) ≤ C * (1 + Real.log (modN A)) * deg (v.fields i)) := by
  let o := fun i => Classical.choice (orbit_fields (E.s i))
  let J := Σ i, Fin (o i).n
  let e := (Fintype.equivFin J).symm
  let f := fun j : J => nf ((o j.1).K j.2)
  let v : Data := ⟨Fintype.card J, fun i => f (e i), fun i => E.c (e i).1, B ∪ A⟩
  refine ⟨v, ?_, rfl, ?_, ?_⟩
  · intro p hp
    by_cases prime : p.Prime
    · let q : Nat.Primes := ⟨p,prime⟩
      refine (E.trace q hp).trans ?_
      have he := Equiv.sum_comp e (fun j : J => E.c j.1 * ones (f j) p)
      refine Eq.trans ?_ he.symm
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      rw [(o i).fixed q (E.unram i q hp), Finset.mul_sum]
    · simp [bit,Data.traceAt,ones,prime]
  · have he := Equiv.sum_comp e (fun j : J => |E.c j.1| * deg (f j))
    refine he.le.trans (le_trans ?_ E.mass)
    rw [Fintype.sum_sigma]
    apply Finset.sum_le_sum
    intro i _
    rw [← (o i).size, Finset.mul_sum]
  · intro i
    exact hd _ _ ((o (e i).1).contains (e i).2)

end Artin
