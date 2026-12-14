import Mathlib

open Ideal Polynomial Finset
open scoped NNReal Topology

namespace MPTLocalChart

set_option maxHeartbeats 1500000 in
private lemma lying {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.IsIntegral R A] (hi : Function.Injective (algebraMap R A))
    (p : Ideal R) [p.IsPrime] : ∃ q : Ideal A, q.IsPrime ∧ q.under R = p := by
  obtain ⟨q, _, hq, hqp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal A)
    (by
      change Ideal.comap (algebraMap R A) ⊥ ≤ p
      rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp hi]
      exact bot_le)
  exact ⟨q, hq, hqp⟩

set_option maxHeartbeats 1500000 in
private lemma dim_eq {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.IsIntegral R A] (hi : Function.Injective (algebraMap R A)) :
    ringKrullDim A = ringKrullDim R := by
  let F := PrimeSpectrum.comap (algebraMap R A)
  have hmono : StrictMono F := by
    intro x y h
    exact Ideal.IsIntegral.under_lt_under (R := R)
      (show x.asIdeal < y.asIdeal from h)
  have hc (x : PrimeSpectrum A) : Order.coheight x = Order.coheight (F x) := by
    refine Order.coheight_eq_of_strictMono F hmono ?_ x
    intro a b h
    obtain ⟨q, hqa, hq, hb⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
      b.asIdeal a.asIdeal h.le
    have e : F ⟨q, hq⟩ = b := PrimeSpectrum.ext hb
    refine ⟨⟨q, hq⟩, lt_of_le_of_ne hqa ?_, e⟩
    intro h'
    exact h.ne ((congrArg F h').trans e)
  unfold ringKrullDim
  refine le_antisymm (Order.krullDim_le_of_strictMono F hmono) ?_
  rw [Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun b => ?_
  obtain ⟨q, hq, hb⟩ := lying hi b.asIdeal
  have e : F ⟨q, hq⟩ = b := PrimeSpectrum.ext hb
  rw [← e, ← hc]
  exact Order.coheight_le_krullDim _

set_option maxHeartbeats 1500000 in
private lemma free_of_inj {R A : Type} [CommRing R] [IsDomain R] [CommRing A]
    [IsDomain A] [Algebra R A] (hi : Function.Injective (algebraMap R A)) :
    Module.IsTorsionFree R A := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro r a ha
  rw [Algebra.smul_def, mul_eq_zero] at ha
  exact ha.imp_left fun h => hi (h.trans (map_zero _).symm)

set_option maxHeartbeats 1500000 in
private lemma point_lift {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.IsIntegral R A] (hi : Function.Injective (algebraMap R A))
    (φ : R →+* ℂ) : ∃ b : A →+* ℂ, ∀ r, b (algebraMap R A r) = φ r := by
  let p := RingHom.ker φ
  have hp : p.IsPrime := RingHom.ker_isPrime φ
  obtain ⟨q, hq, hqp⟩ := lying hi p
  have hl : q.LiesOver p := (Ideal.liesOver_iff _ _).mpr hqp.symm
  let _ : Algebra (R ⧸ p) ℂ := (RingHom.kerLift φ).toAlgebra
  have ht : Module.IsTorsionFree (R ⧸ p) ℂ :=
    free_of_inj (show Function.Injective (algebraMap (R ⧸ p) ℂ) from
      RingHom.kerLift_injective φ)
  have ht' : Module.IsTorsionFree (R ⧸ p) (A ⧸ q) :=
    free_of_inj (FaithfulSMul.algebraMap_injective (R ⧸ p) (A ⧸ q))
  let g : (A ⧸ q) →ₐ[R ⧸ p] ℂ := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk q), fun r => g.commutes (Ideal.Quotient.mk p r)⟩

set_option maxHeartbeats 1500000 in
lemma project {K A : Type} [Field K] [Algebra K ℂ] [CommRing A]
    [Nontrivial A] [Algebra K A] [Algebra.FiniteType K A] {g : ℕ}
    (hg : ringKrullDim A = g) :
    ∃ f : MvPolynomial (Fin g) K →ₐ[K] A, f.IsIntegral ∧
      Function.Surjective (fun b : A →ₐ[K] ℂ => fun i => b (f (MvPolynomial.X i))) := by
  obtain ⟨n, f, hf, hint⟩ := exists_integral_inj_algHom_of_fg K A
  have he : n = g := by
    let _ := f.toRingHom.toAlgebra
    have hi : Algebra.IsIntegral (MvPolynomial (Fin n) K) A := ⟨hint⟩
    have hh := dim_eq (show Function.Injective (algebraMap (MvPolynomial (Fin n) K) A)
      from hf)
    rw [hg, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at hh
    exact_mod_cast hh.symm
  subst n
  refine ⟨f, hint, ?_⟩
  intro p
  let _ := f.toRingHom.toAlgebra
  have hi : Algebra.IsIntegral (MvPolynomial (Fin g) K) A := ⟨hint⟩
  obtain ⟨b, hb⟩ := point_lift
    (show Function.Injective (algebraMap (MvPolynomial (Fin g) K) A) from hf)
    (MvPolynomial.aeval p).toRingHom
  have hb' (u : MvPolynomial (Fin g) K) : b (f u) = MvPolynomial.aeval p u := hb u
  have hbk (z : K) : b (algebraMap K A z) = algebraMap K ℂ z := by
    rw [← f.commutes, hb', AlgHom.commutes]
  refine ⟨⟨b, hbk⟩, ?_⟩
  funext i
  change b (f (MvPolynomial.X i)) = p i
  rw [hb', MvPolynomial.aeval_X]



variable {K A : Type} [Field K] [Algebra K ℂ] [CommRing A] [Algebra K A] {g : ℕ}

noncomputable def coord (f : MvPolynomial (Fin g) K →ₐ[K] A) (b : A →ₐ[K] ℂ) :
    Fin g → ℂ := fun i => b (f (MvPolynomial.X i))

set_option maxHeartbeats 1500000 in
lemma bounded (f : MvPolynomial (Fin g) K →ₐ[K] A) (B : ℝ) (hB : 0 ≤ B)
    (u : MvPolynomial (Fin g) K) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ b : A →ₐ[K] ℂ, ‖coord f b‖ ≤ B → ‖b (f u)‖ ≤ C) ∧
      ∀ b c : A →ₐ[K] ℂ, ‖coord f b‖ ≤ B → ‖coord f c‖ ≤ B →
        ‖b (f u) - c (f u)‖ ≤ C * ‖coord f b - coord f c‖ := by
  induction u using MvPolynomial.induction_on with
  | C a =>
    have eq (b : A →ₐ[K] ℂ) : b (f (MvPolynomial.C a)) = algebraMap K ℂ a := by
      change b (f (algebraMap K _ a)) = _
      rw [AlgHom.commutes, AlgHom.commutes]
    refine ⟨‖algebraMap K ℂ a‖, norm_nonneg _, fun b _ => (congrArg norm (eq b)).le, ?_⟩
    intro b c _ _
    rw [eq b, eq c, sub_self, norm_zero]
    positivity
  | add u v hu hv =>
    obtain ⟨C, hC, h₁, h₂⟩ := hu
    obtain ⟨D, hD, h₃, h₄⟩ := hv
    refine ⟨C+D, add_nonneg hC hD, ?_, ?_⟩
    · intro b hb
      rw [map_add, map_add]
      exact (norm_add_le ..).trans (add_le_add (h₁ b hb) (h₃ b hb))
    · intro b c hb hc
      rw [map_add, map_add, map_add, add_sub_add_comm, add_mul]
      exact (norm_add_le ..).trans (add_le_add (h₂ b c hb hc) (h₄ b c hb hc))
  | mul_X u i hu =>
    obtain ⟨C, hC, h₁, h₂⟩ := hu
    refine ⟨C + C * B, by positivity, ?_, ?_⟩
    · intro b hb
      rw [map_mul, map_mul, norm_mul]
      exact (mul_le_mul (h₁ b hb) ((norm_le_pi_norm (coord f b) i).trans hb)
        (norm_nonneg _) hC).trans (le_add_of_nonneg_left hC)
    · intro b c hb hc
      rw [map_mul, map_mul, map_mul]
      change ‖b (f u) * coord f b i - c (f u) * coord f c i‖ ≤ _
      rw [show b (f u) * coord f b i - c (f u) * coord f c i =
          b (f u) * (coord f b i - coord f c i) +
          (b (f u) - c (f u)) * coord f c i by ring]
      refine (norm_add_le ..).trans ?_
      rw [norm_mul, norm_mul, add_mul, mul_assoc C B, mul_comm B, ← mul_assoc C]
      exact add_le_add (mul_le_mul (h₁ b hb) (norm_le_pi_norm (coord f b - coord f c) i)
        (norm_nonneg _) hC)
        (mul_le_mul (h₂ b c hb hc) ((norm_le_pi_norm (coord f c) i).trans hc)
          (norm_nonneg _) (by positivity))

set_option maxHeartbeats 1500000 in
lemma bounded_lifts (f : MvPolynomial (Fin g) K →ₐ[K] A) (hf : f.IsIntegral) (z : A) :
    ∃ C : ℝ, ∀ b : A →ₐ[K] ℂ, ‖coord f b‖ ≤ 1 → ‖b z‖ ≤ C := by
  obtain ⟨p, hp, hz⟩ := hf z
  let q := p.map f.toRingHom
  have hq : q.Monic := hp.map _
  have hqz : q.eval z = 0 := by
    dsimp only [q]
    rw [eval_map]
    exact hz
  choose D hD hd _hLip using fun i : ℕ => bounded f 1 zero_le_one (p.coeff i)
  let A' : ℕ → ℝ≥0 := fun i => ⟨D i, hD i⟩
  refine ⟨↑((range q.natDegree).sup A' + 1), ?_⟩
  intro b hb
  have hr : (q.map b.toRingHom).IsRoot (b z) := by
    change (q.map b.toRingHom).eval (b.toRingHom z) = 0
    rw [eval_map_apply, hqz, map_zero]
  have hm : (q.map b.toRingHom).Monic := hq.map _
  change (↑‖b z‖₊ : ℝ) ≤ _
  apply NNReal.coe_le_coe.mpr
  refine (hr.norm_lt_cauchyBound hm.ne_zero).le.trans ?_
  rw [cauchyBound, hm.leadingCoeff, nnNorm_one, div_one, hq.natDegree_map]
  refine add_le_add ?_ le_rfl
  refine Finset.sup_le fun i hi => le_trans ?_ (Finset.le_sup (f := A') hi)
  apply NNReal.coe_le_coe.mp
  dsimp only [q]
  rw [coeff_map, coeff_map]
  exact hd i b hb

set_option maxHeartbeats 1500000 in
private lemma simple [CharZero K] (f : MvPolynomial (Fin g) K →ₐ[K] A)
    (hf : f.IsIntegral) (z : A) (U : Set (A →ₐ[K] ℂ)) (hu : U.Nonempty) :
    ∃ p : (MvPolynomial (Fin g) K)[X],
      (∀ b ∈ U, b ((p.map f.toRingHom).eval z) = 0) ∧
      ∃ a ∈ U, a ((p.map f.toRingHom).derivative.eval z) ≠ 0 := by
  classical
  let P (n : ℕ) := ∃ p : (MvPolynomial (Fin g) K)[X], p.natDegree = n ∧
    (∀ b ∈ U, b ((p.map f.toRingHom).eval z) = 0) ∧
    ∀ b ∈ U, b (f p.leadingCoeff) ≠ 0
  have hex : ∃ n, P n := by
    obtain ⟨p, hp, hz⟩ := hf z
    refine ⟨_, p, rfl, fun b _ => ?_, fun b _ => ?_⟩
    · rw [eval_map, hz, map_zero]
    · rw [hp.leadingCoeff, map_one, map_one]
      exact one_ne_zero
  obtain ⟨p, hdeg, hp, hl⟩ := Nat.find_spec hex
  have hd : p.natDegree ≠ 0 := by
    intro hzero
    obtain ⟨b, hb⟩ := hu
    have hz := hp b hb
    rw [eq_C_of_natDegree_eq_zero hzero, Polynomial.map_C, eval_C] at hz
    exact hl b hb (by simpa only [Polynomial.leadingCoeff, hzero] using! hz)
  refine ⟨p, hp, ?_⟩
  by_contra! h
  apply Nat.find_min hex ((natDegree_derivative_lt hd).trans_eq hdeg)
  refine ⟨p.derivative, rfl, ?_, ?_⟩
  · intro b hb
    rw [← derivative_map]
    exact h b hb
  · intro b hb
    rw [leadingCoeff_derivative, map_mul, map_mul, map_natCast, map_natCast]
    exact mul_ne_zero (hl b hb) (Nat.cast_ne_zero.mpr hd)

set_option maxHeartbeats 1500000 in
private lemma secant {q : A[X]} {z : A} :
    ∃ r : A[X], (∀ (b : A →ₐ[K] ℂ) (y : ℂ),
        q.eval₂ b.toRingHom y - b (q.eval z) = (y - b z) * r.eval₂ b.toRingHom y) ∧
      r.eval z = q.derivative.eval z := by
  obtain ⟨r, hr⟩ := (X_sub_C_dvd_sub_C_eval : X - C z ∣ q - C (q.eval z))
  refine ⟨r, ?_, ?_⟩
  · intro b y
    have h := congrArg (fun p : A[X] => p.eval₂ b.toRingHom y) hr
    simpa only [eval₂_sub, eval₂_mul, eval₂_X, eval₂_C] using! h
  · have h := congrArg (fun p : A[X] => p.derivative.eval z) hr
    simpa only [map_sub, derivative_C, sub_zero, derivative_mul, derivative_X,
      one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
      using h.symm

set_option maxHeartbeats 1500000 in
private lemma polyLip (f : MvPolynomial (Fin g) K →ₐ[K] A)
    (p : (MvPolynomial (Fin g) K)[X]) (B : ℝ) (hB : 0 ≤ B) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b c : A →ₐ[K] ℂ, ‖coord f b‖ ≤ B → ‖coord f c‖ ≤ B →
      ∀ y : ℂ, ‖y‖ ≤ B → ‖(p.map f.toRingHom).eval₂ b.toRingHom y -
        (p.map f.toRingHom).eval₂ c.toRingHom y‖ ≤ L * ‖coord f b - coord f c‖ := by
  let q := p.map f.toRingHom
  choose D hD _hB hd using fun i : ℕ => bounded f B hB (p.coeff i)
  refine ⟨∑ i ∈ q.support, D i * B ^ i,
    sum_nonneg fun i _ => mul_nonneg (hD i) (pow_nonneg hB i), ?_⟩
  intro b c hb hc y hy
  change ‖q.eval₂ b.toRingHom y - q.eval₂ c.toRingHom y‖ ≤ _
  simp only [eval₂_eq_sum, Polynomial.sum]
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)
  rw [← sub_mul, norm_mul, mul_right_comm (D i)]
  have h : ‖b.toRingHom (q.coeff i) - c.toRingHom (q.coeff i)‖ ≤
      D i * ‖coord f b - coord f c‖ := by
    dsimp only [q]
    rw [coeff_map]
    exact hd i b c hb hc
  rw [norm_pow]
  exact mul_le_mul h (pow_le_pow_left₀ (norm_nonneg _) hy i)
    (pow_nonneg (norm_nonneg _) _) (mul_nonneg (hD i) (norm_nonneg _))

set_option maxHeartbeats 1500000 in
private lemma shrink [CharZero K] [TopologicalSpace (A →ₐ[K] ℂ)]
    (hc : ∀ z : A, Continuous fun b : A →ₐ[K] ℂ => b z)
    (f : MvPolynomial (Fin g) K →ₐ[K] A) (hf : f.IsIntegral)
    (z : A) {U : Set (A →ₐ[K] ℂ)} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ V : Set (A →ₐ[K] ℂ), V ⊆ U ∧ IsOpen V ∧ V.Nonempty ∧ ∃ C : ℝ, 0 < C ∧
      ∀ b ∈ V, ∀ c ∈ V, ‖b z - c z‖ ≤ C * ‖coord f b - coord f c‖ := by
  obtain ⟨p, hp, a, ha, hn⟩ := simple f hf z U hu
  let q := p.map f.toRingHom
  obtain ⟨r, hr, he⟩ := secant (K := K) (q := q) (z := z)
  have hne : a (r.eval z) ≠ 0 := by rw [he]; exact hn
  let ρ := ‖a (r.eval z)‖ / 2
  have hρ : 0 < ρ := half_pos (norm_pos_iff.mpr hne)
  let W := {x : (A →ₐ[K] ℂ) × (A →ₐ[K] ℂ) |
    ρ < ‖r.eval₂ x.1.toRingHom (x.2 z)‖}
  have hw : IsOpen W := by
    refine isOpen_lt continuous_const (Continuous.norm ?_)
    simp only [eval₂_eq_sum, Polynomial.sum]
    exact continuous_finsetSum _ fun i _ =>
      ((hc (r.coeff i)).comp continuous_fst).mul (((hc z).comp continuous_snd).pow i)
  have haa : (a, a) ∈ W := by
    change ρ < ‖r.eval₂ a.toRingHom (a.toRingHom z)‖
    rw [eval₂_at_apply]
    exact half_lt_self (norm_pos_iff.mpr hne)
  obtain ⟨V₁,V₂,h₁,h₂,ha₁,ha₂,hV⟩ := isOpen_prod_iff.mp hw a a haa
  let B := ‖coord f a‖ + ‖a z‖ + 1
  have hB : 0 ≤ B := by unfold B; positivity
  let V := (U ∩ (V₁ ∩ V₂)) ∩ {b | ‖coord f b‖ < B ∧ ‖b z‖ < B}
  have hco : Continuous (coord f) := continuous_pi fun i => hc (f (MvPolynomial.X i))
  have hv : IsOpen V := (ho.inter (h₁.inter h₂)).inter
    ((isOpen_lt hco.norm continuous_const).inter (isOpen_lt (hc z).norm continuous_const))
  have hav : a ∈ V := by
    refine ⟨⟨ha, ha₁, ha₂⟩, ?_, ?_⟩
    · unfold B
      linarith [norm_nonneg (a z)]
    · unfold B
      linarith [norm_nonneg (coord f a)]
  obtain ⟨L, hL, hl⟩ := polyLip f p B hB
  refine ⟨V, fun b hb => hb.1.1, hv, ⟨a, hav⟩, (L + 1) / ρ, by positivity, ?_⟩
  intro b hb c hcc
  have hrho : ρ ≤ ‖r.eval₂ b.toRingHom (c z)‖ :=
    le_of_lt (show (b,c) ∈ W from hV ⟨hb.1.2.1,hcc.1.2.2⟩)
  have h := hl b c hb.2.1.le hcc.2.1.le (c z) hcc.2.2.le
  change ‖q.eval₂ b.toRingHom (c z) - q.eval₂ c.toRingHom (c.toRingHom z)‖ ≤ _ at h
  have hcz : c.toRingHom (q.eval z) = 0 := hp c hcc.1.1
  rw [eval₂_at_apply, hcz, ← hp b hb.1.1, hr b, norm_mul, norm_sub_rev] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
  exact (mul_le_mul_of_nonneg_left hrho (norm_nonneg _)).trans
    (h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _)))

set_option maxHeartbeats 1500000 in
private lemma open_control [CharZero K] [TopologicalSpace (A →ₐ[K] ℂ)]
    (hc : ∀ z : A, Continuous fun b : A →ₐ[K] ℂ => b z)
    (f : MvPolynomial (Fin g) K →ₐ[K] A) (hf : f.IsIntegral)
    (a : A →ₐ[K] ℂ) (S : Finset A) :
    ∃ V : Set (A →ₐ[K] ℂ), IsOpen V ∧ V.Nonempty ∧ ∃ C : ℝ, 0 < C ∧
      ∀ b ∈ V, ∀ c ∈ V, ∀ z ∈ S, ‖b z - c z‖ ≤ C * ‖coord f b - coord f c‖ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨Set.univ, isOpen_univ, ⟨a, trivial⟩, 1, one_pos, by simp⟩
  | @insert z S _ ih =>
    obtain ⟨U,hu,hn,C,hC,h⟩ := ih
    obtain ⟨V,hv,hvo,hvn,L,hL,hl⟩ := shrink hc f hf z hu hn
    refine ⟨V,hvo,hvn,max C L,lt_max_of_lt_left hC,?_⟩
    intro b hb c hcc w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact (hl b hb c hcc).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    · exact (h b (hv hb) c (hv hcc) w hw).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

set_option maxHeartbeats 1500000 in
private lemma radius {D : Type} {V : Set (D → ℂ)} (hv : IsOpen V) {a : D → ℂ} (ha : a ∈ V) :
    ∃ R : Finset D, ∃ δ : ℝ, 0 < δ ∧ ∀ b : D → ℂ, (∀ z ∈ R, ‖b z - a z‖ < δ) → b ∈ V := by
  classical
  obtain ⟨R, u, hu, hsub⟩ := isOpen_pi_iff.mp hv _ ha
  suffices ∀ S : Finset D, S ⊆ R → ∃ δ : ℝ, 0 < δ ∧
      ∀ b : D → ℂ, (∀ z ∈ S, ‖b z - a z‖ < δ) → ∀ z ∈ S, b z ∈ u z by
    obtain ⟨δ,hδ,h⟩ := this R (Finset.Subset.refl _)
    exact ⟨R,δ,hδ,fun b hb => hsub (h b hb)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨1,one_pos,by simp⟩
  | @insert z S _ ih =>
    intro h
    obtain ⟨δ,hδ,hc⟩ := ih (fun i hi => h (Finset.mem_insert_of_mem hi))
    obtain ⟨ho,ha'⟩ := hu z (h (Finset.mem_insert_self ..))
    obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp ho _ ha'
    refine ⟨min δ ε, lt_min hδ hε, ?_⟩
    intro b hb w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · apply he
      rw [Metric.mem_ball, dist_eq_norm]
      exact (lt_min_iff.mp (hb _ (Finset.mem_insert_self ..))).2
    · exact hc b (fun i hi =>
        (lt_min_iff.mp (hb i (Finset.mem_insert_of_mem hi))).1) w hw

set_option maxHeartbeats 1500000 in
theorem normalization [NumberField K] [Nontrivial A] [Algebra.FiniteType K A]
    (hg : ringKrullDim A = g) :
    ∃ t : Fin g → A,
      Function.Surjective (fun b : A →ₐ[K] ℂ => fun i => b (t i)) ∧
      (∀ z : A, ∃ C : ℝ, ∀ b : A →ₐ[K] ℂ, ‖fun i => b (t i)‖ ≤ 1 → ‖b z‖ ≤ C) ∧
      ∀ S : Finset A, ∃ a : A →ₐ[K] ℂ, ∃ R : Finset A, ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
        ∀ b c : A →ₐ[K] ℂ, (∀ z ∈ R, ‖b z - a z‖ < δ) →
          (∀ z ∈ R, ‖c z - a z‖ < δ) →
            ∀ z ∈ S, ‖b z - c z‖ ≤ C * ‖fun i => b (t i) - c (t i)‖ := by
  obtain ⟨f,hf,hs⟩ := project (K := K) hg
  refine ⟨fun i => f (MvPolynomial.X i), hs, bounded_lifts f hf, ?_⟩
  intro S
  obtain ⟨a,_⟩ := hs 0
  let ι : (A →ₐ[K] ℂ) → A → ℂ := fun b => b
  let _ : TopologicalSpace (A →ₐ[K] ℂ) := TopologicalSpace.induced ι inferInstance
  have hc (z : A) : Continuous fun b : A →ₐ[K] ℂ => b z :=
    (continuous_apply z).comp (show Continuous ι from continuous_induced_dom)
  obtain ⟨U,hu,⟨a',ha'⟩,C,hC,h⟩ := open_control hc f hf a S
  obtain ⟨V,hv,rfl⟩ := isOpen_induced_iff.mp hu
  obtain ⟨R,δ,hδ,hh⟩ := radius hv (show ι a' ∈ V from ha')
  exact ⟨a',R,δ,C,hδ,hC,fun b c hb hcc => h b (hh (ι b) hb) c (hh (ι c) hcc)⟩

end MPTLocalChart
