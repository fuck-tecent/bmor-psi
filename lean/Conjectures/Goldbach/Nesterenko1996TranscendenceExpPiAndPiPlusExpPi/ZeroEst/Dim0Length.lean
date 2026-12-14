import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.ZeroEst.HypersurfaceAndDLength
import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.ZeroEst.PrimeFiltration
import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.ZeroEst.Unmixed
import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.ChowForm.Bezout

/-!
# Dimension-0 Triple-Intersection Length Bound

This module completes the local intersection-multiplicity machinery for Nesterenko's D-lemma:
1. `chowForm_dvd_resultant_of_mem`: for admissible primes `𝔭 ≤ 𝔮` with `dim(𝔭) = m + 1`,
   `dim(𝔮) = m`, and homogeneous `Q ∈ 𝔮 \ 𝔭`, `chowForm 𝔮 ∣ resultant 𝔭 Q`.
2. `homogLift`: lifts any prime `P_R ≤ affPrime 𝔯` in `R₀[x₁, x₂, x₃]` back to an admissible
   homogeneous prime `homogLift P_R ≤ 𝔯` with `affPrime (homogLift P_R) = P_R`.
3. `exists_linear_comb_not_mem_primes`: finite prime avoidance by `ℂ`-linear combinations.
4. `length_dim0_triple_le`: Macaulay unmixedness + prime filtration + resultant multiplicity bound
   giving `ℓ₀(𝔯) * chowDeg(𝔯) ≤ (∑_{j ∈ J_𝔯} e_j * chowDeg(𝔮_j)) * D_max`.
-/

namespace Nesterenko1996.ZeroEst

universe u

open MvPolynomial Nesterenko1996.ChowForm

section ResultantDivisibilityAndHomogLift

/-- If `𝔭 ≤ 𝔮` are admissible primes of dimensions `m + 1` and `m`, and `Q ∈ 𝔮 \ 𝔭` is
homogeneous, then `chowForm h𝔮 hdim_q` divides `resultant h𝔭 hdim_p hQ_hom`. -/
lemma chowForm_dvd_resultant_of_mem
    {R₀ : Type u} [CommRing R₀] [IsDomain R₀] [IsPrincipalIdealRing R₀] [CharZero R₀]
    {𝔭 𝔮 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) (h𝔮 : AdmissiblePrime 𝔮) (hpq : 𝔭 ≤ 𝔮)
    {m : ℕ} (hdim_p : HasDim h𝔭 (m + 1)) (hdim_q : HasDim h𝔮 m)
    {D : ℕ} {Q : MvPolynomial (Fin 4) R₀} (hQ_hom : Q.IsHomogeneous D)
    (hQ_not_p : Q ∉ 𝔭) (hQ_mem_q : Q ∈ 𝔮) :
    chowForm h𝔮 hdim_q ∣ resultant h𝔭 hdim_p hQ_hom := by
  by_contra hndvd
  have : (affPrime 𝔮).IsPrime := affPrime_isPrime h𝔮
  let A𝔮 := Localization.AtPrime (affPrime 𝔮)
  let J : Ideal A𝔮 := Ideal.map (algebraMap (MvPolynomial (Fin 3) R₀) A𝔮)
    (affPrime 𝔭 ⊔ Ideal.span {dehomogR R₀ Q})
  have hlen0 : Module.length A𝔮 (A𝔮 ⧸ J) ≤ (0 : ENat) :=
    length_quot_le_resultant_exp h𝔭 h𝔮 hpq hdim_p hdim_q hQ_hom hQ_not_p (e := 0)
      (by simpa [pow_one] using hndvd)
  have hsub : Subsingleton (A𝔮 ⧸ J) :=
    Module.length_eq_zero_iff.mp (le_antisymm hlen0 zero_le)
  have hJ_top : J = ⊤ := (Submodule.Quotient.subsingleton_iff).mp hsub
  have hsup_le : affPrime 𝔭 ⊔ Ideal.span {dehomogR R₀ Q} ≤ affPrime 𝔮 := by
    refine sup_le (Ideal.map_mono hpq) ?_
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_map_of_mem _ hQ_mem_q
  have hJ_le_max : J ≤ IsLocalRing.maximalIdeal A𝔮 := by
    have h1 := Ideal.map_mono (f := algebraMap (MvPolynomial (Fin 3) R₀) A𝔮) hsup_le
    exact h1.trans_eq Localization.AtPrime.map_eq_maximalIdeal
  rw [hJ_top] at hJ_le_max
  exact (IsLocalRing.maximalIdeal.isMaximal A𝔮).ne_top (top_unique hJ_le_max)

/-- Homogeneous component of a product is the convolution of homogeneous components. -/
private lemma homogeneousComponent_mul_eq {R₀ : Type*} [CommRing R₀]
    (A B : MvPolynomial (Fin 4) R₀) (d : ℕ) :
    MvPolynomial.homogeneousComponent d (A * B) =
      ∑ i ∈ Finset.range (d + 1),
        MvPolynomial.homogeneousComponent i A * MvPolynomial.homogeneousComponent (d - i) B := by
  classical
  apply MvPolynomial.ext
  intro e
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
  by_cases he : Finsupp.degree e = d
  · rw [ite_eq_left he, MvPolynomial.coeff_mul]
    have hterm : ∀ i ∈ Finset.range (d + 1),
        (MvPolynomial.homogeneousComponent i A * MvPolynomial.homogeneousComponent (d - i) B).coeff e =
          ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal e,
            if Finsupp.degree ab.1 = i ∧ Finsupp.degree ab.2 = d - i then
              A.coeff ab.1 * B.coeff ab.2 else 0 := by
      intro i _
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      by_cases h1 : Finsupp.degree ab.1 = i <;> by_cases h2 : Finsupp.degree ab.2 = d - i <;>
        simp [h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hadd : Finsupp.degree ab.1 + Finsupp.degree ab.2 = d := by
      rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hab, he]
    have hmem : Finsupp.degree ab.1 ∈ Finset.range (d + 1) :=
      Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (Finsupp.degree ab.1)]
    · rw [ite_eq_left ⟨rfl, by omega⟩]
    · intro i _ hne
      rw [ite_eq_right]
      rintro ⟨h1, _⟩
      exact hne h1.symm
    · intro hnot; exact (hnot hmem).elim
  · rw [ite_eq_right he]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    split_ifs with h1 h2
    · exfalso
      apply he
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hab, map_add, h1, h2]
      exact Nat.add_sub_cancel' hi_le
    · simp
    · simp
    · simp

/-- Homogenization of `g ∈ R₀[x₁, x₂, x₃]` back to `R₀[X₀, X₁, X₂, X₃]`. -/
noncomputable def homogOf {R₀ : Type*} [CommRing R₀] (g : MvPolynomial (Fin 3) R₀) :
    MvPolynomial (Fin 4) R₀ :=
  let F : MvPolynomial (Fin 4) R₀ :=
    MvPolynomial.aeval (fun i : Fin 3 => (MvPolynomial.X i.succ : MvPolynomial (Fin 4) R₀)) g
  ∑ j ∈ Finset.range (F.totalDegree + 1),
    MvPolynomial.X 0 ^ (F.totalDegree - j) * MvPolynomial.homogeneousComponent j F

lemma homogOf_isHomogeneous {R₀ : Type*} [CommRing R₀] (g : MvPolynomial (Fin 3) R₀) :
    (homogOf g).IsHomogeneous
      (MvPolynomial.aeval (fun i : Fin 3 => (MvPolynomial.X i.succ : MvPolynomial (Fin 4) R₀)) g).totalDegree := by
  dsimp only [homogOf]
  set F : MvPolynomial (Fin 4) R₀ :=
    MvPolynomial.aeval (fun i : Fin 3 => (MvPolynomial.X i.succ : MvPolynomial (Fin 4) R₀)) g
  refine (MvPolynomial.homogeneousSubmodule (Fin 4) R₀ F.totalDegree).sum_mem fun j hj => ?_
  rw [Finset.mem_range] at hj
  have h1 : (MvPolynomial.X (R := R₀) (0 : Fin 4) ^ (F.totalDegree - j)).IsHomogeneous
      (F.totalDegree - j) := by
    simpa using (MvPolynomial.isHomogeneous_X R₀ (0 : Fin 4)).pow (F.totalDegree - j)
  have hmul := h1.mul (MvPolynomial.homogeneousComponent_isHomogeneous j F)
  have hsum : F.totalDegree - j + j = F.totalDegree := Nat.sub_add_cancel (by omega)
  rwa [hsum] at hmul

lemma dehomogR_homogOf {R₀ : Type*} [CommRing R₀] (g : MvPolynomial (Fin 3) R₀) :
    dehomogR R₀ (homogOf g) = g := by
  set F : MvPolynomial (Fin 4) R₀ :=
    MvPolynomial.aeval (fun i : Fin 3 => (MvPolynomial.X i.succ : MvPolynomial (Fin 4) R₀)) g
  have h1 : dehomogR R₀ (homogOf g) = dehomogR R₀ F := by
    dsimp only [homogOf]
    rw [map_sum]
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent F, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, dehomogR_X0, one_pow, one_mul]
  rw [h1]
  have hcomp : (dehomogR R₀).comp
      (MvPolynomial.aeval (fun i : Fin 3 => MvPolynomial.X i.succ)) = AlgHom.id R₀ _ := by
    ext i; simp [dehomogR]
  exact AlgHom.congr_fun hcomp g

/-- Lift an ideal `P_R ⊂ R₀[x₁, x₂, x₃]` to a homogeneous ideal in `R₀[X₀, X₁, X₂, X₃]` consisting
of polynomials all of whose homogeneous components dehomogenize into `P_R`. -/
noncomputable def homogLift {R₀ : Type*} [CommRing R₀]
    (P_R : Ideal (MvPolynomial (Fin 3) R₀)) : Ideal (MvPolynomial (Fin 4) R₀) :=
  { carrier := { H | ∀ d : ℕ, dehomogR R₀ (MvPolynomial.homogeneousComponent d H) ∈ P_R }
    zero_mem' := fun d => (by simp), add_mem' := fun hA hB d => by
      rw [map_add, map_add]
      exact P_R.add_mem (hA d) (hB d)
    smul_mem' := fun C H hH d => by
      change dehomogR R₀ (MvPolynomial.homogeneousComponent d (C * H)) ∈ P_R
      rw [homogeneousComponent_mul_eq, map_sum]
      refine P_R.sum_mem fun i _ => ?_
      rw [map_mul]
      exact P_R.mul_mem_left _ (hH (d - i)) }

lemma homogLift_admissible {R₀ : Type*} [CommRing R₀]
    {𝔯 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔯 : AdmissiblePrime 𝔯)
    {P_R : Ideal (MvPolynomial (Fin 3) R₀)} (hP_prime : P_R.IsPrime)
    (hP_le : P_R ≤ affPrime 𝔯) :
    AdmissiblePrime (homogLift P_R) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : MvPolynomial (Fin 4) R₀) ∈ homogLift P_R := by rw [htop]; trivial
      have h0 := h1 0
      rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_one (Fin 4) R₀),
        ite_eq_left rfl, map_one] at h0
      exact hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P_R h0 isUnit_one)
    · intro A B hAB
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hA, hB⟩
      have hexA : ∃ d : ℕ, dehomogR R₀ (MvPolynomial.homogeneousComponent d A) ∉ P_R := by
        by_contra hall; push Not at hall; exact hA hall
      have hexB : ∃ d : ℕ, dehomogR R₀ (MvPolynomial.homogeneousComponent d B) ∉ P_R := by
        by_contra hall; push Not at hall; exact hB hall
      set dA := Nat.find hexA
      set dB := Nat.find hexB
      have hdA : dehomogR R₀ (MvPolynomial.homogeneousComponent dA A) ∉ P_R := Nat.find_spec hexA
      have hdB : dehomogR R₀ (MvPolynomial.homogeneousComponent dB B) ∉ P_R := Nat.find_spec hexB
      have hltA : ∀ i < dA, dehomogR R₀ (MvPolynomial.homogeneousComponent i A) ∈ P_R :=
        fun i hi => by_contra fun h => Nat.find_min hexA hi h
      have hltB : ∀ j < dB, dehomogR R₀ (MvPolynomial.homogeneousComponent j B) ∈ P_R :=
        fun j hj => by_contra fun h => Nat.find_min hexB hj h
      have hsum_mem : dehomogR R₀ (MvPolynomial.homogeneousComponent (dA + dB) (A * B)) ∈ P_R :=
        hAB (dA + dB)
      rw [homogeneousComponent_mul_eq, map_sum] at hsum_mem
      have hmem_diag : dA ∈ Finset.range (dA + dB + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hmem_diag] at hsum_mem
      have hrest : ∑ i ∈ (Finset.range (dA + dB + 1)).erase dA,
          dehomogR R₀ (MvPolynomial.homogeneousComponent i A *
            MvPolynomial.homogeneousComponent (dA + dB - i) B) ∈ P_R := by
        refine P_R.sum_mem fun i hi => ?_
        have hne : i ≠ dA := (Finset.mem_erase.mp hi).1
        have hi_le : i ≤ dA + dB := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hi).2)
        rw [map_mul]
        by_cases hlt : i < dA
        · exact P_R.mul_mem_right _ (hltA i hlt)
        · have hj : dA + dB - i < dB := by omega
          exact P_R.mul_mem_left _ (hltB (dA + dB - i) hj)
      have hprod_mem : dehomogR R₀ (MvPolynomial.homogeneousComponent dA A *
          MvPolynomial.homogeneousComponent dB B) ∈ P_R := by
        have hsub := P_R.sub_mem hsum_mem hrest
        rw [add_sub_cancel_right, Nat.add_sub_cancel_left] at hsub
        exact hsub
      rw [map_mul] at hprod_mem
      rcases hP_prime.mem_or_mem hprod_mem with h1 | h2
      · exact hdA h1
      · exact hdB h2
  · intro H hH d d'
    by_cases heq : d' = d
    · subst heq
      rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.homogeneousComponent_isHomogeneous d' H),
        ite_eq_left rfl]
      exact hH d'
    · have h0 : MvPolynomial.homogeneousComponent d' (MvPolynomial.homogeneousComponent d H) = 0 := by
        apply MvPolynomial.ext
        intro e
        rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent,
          AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        split_ifs with h1 h2
        · exfalso; exact heq (h1.symm.trans h2)
        · rfl
        · rfl
      rw [h0, map_zero]
      exact P_R.zero_mem
  · intro c hc
    have h0 := hc 0
    rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C (Fin 4) c),
      ite_eq_left rfl] at h0
    have h1 : dehomogR R₀ (MvPolynomial.C c) ∈ affPrime 𝔯 := hP_le h0
    have h2 : MvPolynomial.C c ∈ 𝔯 :=
      (mem_affPrime_iff_of_isHomogeneous h𝔯 (MvPolynomial.isHomogeneous_C (Fin 4) c)).mp h1
    exact h𝔯.comap_C c h2
  · intro hX0
    have h1 := hX0 1
    rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_X R₀ (0 : Fin 4)),
      ite_eq_left rfl, dehomogR_X0] at h1
    exact hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P_R h1 isUnit_one)

lemma affPrime_homogLift {R₀ : Type*} [CommRing R₀]
    (P_R : Ideal (MvPolynomial (Fin 3) R₀)) :
    affPrime (homogLift P_R) = P_R := by
  apply le_antisymm
  · intro g hg
    obtain ⟨H, hH, rfl⟩ := (mem_affPrime_iff_exists_preimage _ g).mp hg
    rw [← MvPolynomial.sum_homogeneousComponent H, map_sum]
    exact P_R.sum_mem fun d _ => hH d
  · intro g hg
    refine (mem_affPrime_iff_exists_preimage _ g).mpr ⟨homogOf g, ?_, dehomogR_homogOf g⟩
    intro d
    set dg := (MvPolynomial.aeval (fun i : Fin 3 =>
      (MvPolynomial.X i.succ : MvPolynomial (Fin 4) R₀)) g).totalDegree
    by_cases hd : d = dg
    · subst hd
      rw [MvPolynomial.homogeneousComponent_of_mem (homogOf_isHomogeneous g),
        ite_eq_left rfl, dehomogR_homogOf g]
      exact hg
    · have h0 : MvPolynomial.homogeneousComponent d (homogOf g) = 0 := by
        apply MvPolynomial.ext
        intro e
        rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        split_ifs with h1
        · by_contra hne
          have hdeg : Finsupp.degree e = dg := by
            have hw : Finsupp.weight (fun _ : Fin 4 => (1 : ℕ)) e = dg :=
              homogOf_isHomogeneous g hne
            rw [Finsupp.weight_apply, Finsupp.sum] at hw
            rw [Finsupp.degree_apply]
            simpa only [Pi.one_apply, smul_eq_mul, mul_one] using hw
          exact hd (h1.symm.trans hdeg)
        · rfl
      rw [h0, map_zero]
      exact P_R.zero_mem

lemma homogLift_le {R₀ : Type*} [CommRing R₀]
    {𝔯 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔯 : AdmissiblePrime 𝔯)
    {P_R : Ideal (MvPolynomial (Fin 3) R₀)} (hP_le : P_R ≤ affPrime 𝔯) :
    homogLift P_R ≤ 𝔯 := by
  intro H hH
  rw [← MvPolynomial.sum_homogeneousComponent H]
  refine 𝔯.sum_mem fun d _ => ?_
  exact (mem_affPrime_iff_of_isHomogeneous h𝔯
    (MvPolynomial.homogeneousComponent_isHomogeneous d H)).mp (hP_le (hH d))

lemma homogLift_affPrime {R₀ : Type*} [CommRing R₀]
    {𝔮 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔮 : AdmissiblePrime 𝔮) :
    homogLift (affPrime 𝔮) = 𝔮 := by
  apply le_antisymm (homogLift_le h𝔮 le_rfl)
  intro H hH d
  exact Ideal.mem_map_of_mem _ (h𝔮.isHomog H hH d)

end ResultantDivisibilityAndHomogLift

section PrimeAvoidanceLinearComb

/-- Over an infinite field `K`, a finite union of proper `K`-subspaces cannot cover the whole space. -/
private lemma exists_not_mem_finset_submodules {K E : Type*} [Field K] [Infinite K]
    [AddCommGroup E] [Module K E] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (V : ι → Submodule K E) (hV : ∀ i ∈ s, V i ≠ ⊤) :
    ∃ x : E, ∀ i ∈ s, x ∉ V i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert a s ha ih =>
    obtain ⟨x, hx⟩ := ih fun i hi => hV i (Finset.mem_insert_of_mem hi)
    have hVa : V a ≠ ⊤ := hV a (Finset.mem_insert_self a s)
    obtain ⟨y, hy⟩ : ∃ y : E, y ∉ V a := by
      by_contra hall; push Not at hall
      exact hVa (eq_top_iff.mpr fun z _ => hall z)
    -- For each `i ∈ insert a s`, at most one `t : K` satisfies `x + t • y ∈ V i`!
    have huniq : ∀ i ∈ insert a s, ∀ t₁ t₂ : K,
        x + t₁ • y ∈ V i → x + t₂ • y ∈ V i → t₁ = t₂ := by
      intro i hi t₁ t₂ h1 h2
      by_contra hne
      have hdiff : (t₁ - t₂) • y ∈ V i := by
        have hsub := (V i).sub_mem h1 h2
        have heq : (x + t₁ • y) - (x + t₂ • y) = (t₁ - t₂) • y := by
          rw [sub_smul]; abel
        rwa [heq] at hsub
      have hy_in : y ∈ V i := by
        have hsm := (V i).smul_mem (t₁ - t₂)⁻¹ hdiff
        rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hsm
      have hx_in : x ∈ V i := by
        have hsub := (V i).sub_mem h1 ((V i).smul_mem t₁ hy_in)
        rwa [add_sub_cancel_right] at hsub
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hy hy_in
      · exact hx i his hx_in
    -- Collect the unique bad `t` (if any) for each `i ∈ insert a s` into a `Finset K`
    classical
    let badSet : Finset K := (insert a s).biUnion fun i =>
      if h : ∃ t : K, x + t • y ∈ V i then {Classical.choose h} else ∅
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset badSet
    refine ⟨x + t • y, fun i hi hmem => ht ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨i, hi, ?_⟩
    have hex : ∃ t' : K, x + t' • y ∈ V i := ⟨t, hmem⟩
    rw [dite_eq_left hex, Finset.mem_singleton]
    exact huniq i hi t (Classical.choose hex) hmem (Classical.choose_spec hex)

/-- Finite prime avoidance by `ℂ`-linear combinations: given finitely many admissible primes
`𝔮_j` and homogeneous `Q_j ∈ 𝔯 \ 𝔮_j` of degree `D_j ≤ D_max` and `z`-degree `≤ T_max`,
there exists a homogeneous `Q ∈ 𝔯` of degree `D_max` and `z`-degree `≤ T_max` avoiding all `𝔮_j`. -/
lemma exists_linear_comb_not_mem_primes {ι : Type*} [Fintype ι] [DecidableEq ι]
    (𝔯 : Ideal (MvPolynomial (Fin 4) (Polynomial ℂ)))
    (𝔮 : ι → Ideal (MvPolynomial (Fin 4) (Polynomial ℂ)))
    (h𝔮 : ∀ j, AdmissiblePrime (𝔮 j))
    (D : ι → ℕ) (Q : ι → MvPolynomial (Fin 4) (Polynomial ℂ))
    (D_max T_max : ℕ)
    (hD : ∀ j, D j ≤ D_max)
    (hQ_hom : ∀ j, (Q j).IsHomogeneous (D j))
    (hQ_z : ∀ j, polyZDeg (Q j) ≤ T_max)
    (hQ_r : ∀ j, Q j ∈ 𝔯)
    (hQ_not : ∀ j, Q j ∉ 𝔮 j) :
    ∃ Qcomb : MvPolynomial (Fin 4) (Polynomial ℂ),
      Qcomb.IsHomogeneous D_max ∧ polyZDeg Qcomb ≤ T_max ∧ Qcomb ∈ 𝔯 ∧
      ∀ j : ι, Qcomb ∉ 𝔮 j := by
  let Q' : ι → MvPolynomial (Fin 4) (Polynomial ℂ) :=
    fun j => MvPolynomial.X 0 ^ (D_max - D j) * Q j
  have hQ'_hom : ∀ j, (Q' j).IsHomogeneous D_max := fun j => by
    have h1 : (MvPolynomial.X (R := Polynomial ℂ) (0 : Fin 4) ^ (D_max - D j)).IsHomogeneous
        (D_max - D j) := by
      simpa using (MvPolynomial.isHomogeneous_X (Polynomial ℂ) (0 : Fin 4)).pow (D_max - D j)
    have hmul := h1.mul (hQ_hom j)
    have hsum : D_max - D j + D j = D_max := Nat.sub_add_cancel (hD j)
    rwa [hsum] at hmul
  have hQ'_z : ∀ j, polyZDeg (Q' j) ≤ T_max := fun j => by
    have hx : polyZDeg (MvPolynomial.X (R := Polynomial ℂ) (0 : Fin 4) ^ (D_max - D j)) ≤ 0 := by
      rw [polyZDeg_le_iff]
      intro e
      rw [show (MvPolynomial.X (R := Polynomial ℂ) (0 : Fin 4) ^ (D_max - D j)) =
          MvPolynomial.monomial (Finsupp.single (0 : Fin 4) (D_max - D j)) 1 by
        rw [MvPolynomial.monomial_eq, map_one, one_mul,
          Finsupp.prod_single_index (h := fun n k => (MvPolynomial.X n : MvPolynomial (Fin 4) (Polynomial ℂ)) ^ k)
            (pow_zero _)]]
      rw [MvPolynomial.coeff_monomial]
      split_ifs <;> simp
    have hmul : polyZDeg (Q' j) ≤
        polyZDeg (MvPolynomial.X (R := Polynomial ℂ) (0 : Fin 4) ^ (D_max - D j)) + polyZDeg (Q j) := by
      rw [polyZDeg_le_iff]
      intro e
      rw [MvPolynomial.coeff_mul]
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun ab _ => ?_)
      exact Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add (coeff_natDegree_le_polyZDeg _ ab.1) (coeff_natDegree_le_polyZDeg _ ab.2))
    have hQj := hQ_z j
    omega
  have hQ'_r : ∀ j, Q' j ∈ 𝔯 := fun j => 𝔯.mul_mem_left _ (hQ_r j)
  have hQ'_not : ∀ j, Q' j ∉ 𝔮 j := fun j hmem => by
    rcases (h𝔮 j).isPrime.mem_or_mem hmem with hpow | hq
    · exact (h𝔮 j).X0_not_mem ((h𝔮 j).isPrime.mem_of_pow_mem _ hpow)
    · exact hQ_not j hq
  let Φ : (ι → ℂ) → MvPolynomial (Fin 4) (Polynomial ℂ) :=
    fun c => ∑ j : ι, MvPolynomial.C (Polynomial.C (c j)) * Q' j
  have hΦ_add : ∀ c₁ c₂, Φ (c₁ + c₂) = Φ c₁ + Φ c₂ := fun c₁ c₂ => by
    dsimp only [Φ]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, map_add, add_mul]
  have hΦ_smul : ∀ (a : ℂ) (c : ι → ℂ), Φ (a • c) = MvPolynomial.C (Polynomial.C a) * Φ c := by
    intro a c
    dsimp only [Φ]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
  let V : ι → Submodule ℂ (ι → ℂ) := fun j =>
    { carrier := { c | Φ c ∈ 𝔮 j }
      zero_mem' := (by
        change Φ 0 ∈ 𝔮 j
        have h0 : Φ 0 = 0 := by simp [Φ]
        rw [h0]; exact (𝔮 j).zero_mem), add_mem' := fun h₁ h₂ => by
        change Φ (_ + _) ∈ 𝔮 j
        rw [hΦ_add]; exact (𝔮 j).add_mem h₁ h₂
      smul_mem' := fun a _ hc => by
        change Φ (a • _) ∈ 𝔮 j
        rw [hΦ_smul]; exact (𝔮 j).mul_mem_left _ hc }
  have hV_ne : ∀ j ∈ (Finset.univ : Finset ι), V j ≠ ⊤ := fun j _ htop => by
    have hmem : Pi.single j (1 : ℂ) ∈ V j := by rw [htop]; trivial
    have hval : Φ (Pi.single j 1) = Q' j := by
      dsimp only [Φ]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact (h (Finset.mem_univ j)).elim
    rw [show (Pi.single j (1 : ℂ) ∈ V j) = (Φ (Pi.single j 1) ∈ 𝔮 j) from rfl, hval] at hmem
    exact hQ'_not j hmem
  obtain ⟨c, hc⟩ := exists_not_mem_finset_submodules Finset.univ V hV_ne
  refine ⟨Φ c, ?_, ?_, ?_, fun j => hc j (Finset.mem_univ j)⟩
  · refine (MvPolynomial.homogeneousSubmodule (Fin 4) (Polynomial ℂ) D_max).sum_mem fun j _ => ?_
    have hC : (MvPolynomial.C (Polynomial.C (c j)) :
        MvPolynomial (Fin 4) (Polynomial ℂ)).IsHomogeneous 0 :=
      MvPolynomial.isHomogeneous_C (Fin 4) _
    simpa using hC.mul (hQ'_hom j)
  · rw [polyZDeg_le_iff]
    intro e
    dsimp only [Φ]
    rw [MvPolynomial.coeff_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
    dsimp only [Function.comp_apply]
    rw [MvPolynomial.coeff_C_mul]
    exact Polynomial.natDegree_mul_le.trans (by
      simpa using coeff_natDegree_le_polyZDeg (Q' j) e |>.trans (hQ'_z j))
  · exact 𝔯.sum_mem fun j _ => 𝔯.mul_mem_left _ (hQ'_r j)

end PrimeAvoidanceLinearComb

section FactorizationMultiplicity

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
/-- If `H ∈ R1 R₀ (m + 1)` does not depend on `X (Fin.last m, 0)`, then `chowForm h𝔮 hdim_q`
does not divide `H`. -/
lemma chowForm_not_dvd_of_indep_last_u0
    {R₀ : Type u} [CommRing R₀] [IsDomain R₀] [IsPrincipalIdealRing R₀] [CharZero R₀]
    {𝔮 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔮 : AdmissiblePrime 𝔮)
    {m : ℕ} (hdim_q : HasDim h𝔮 m)
    {H : R1 R₀ (m + 1)} (hH0 : H ≠ 0)
    (hHindep : ∀ u ∈ H.support, u (Fin.last m, 0) = 0) :
    ¬ (chowForm h𝔮 hdim_q ∣ H) := by
  classical
  rintro ⟨K, hHK⟩
  have hK0 : K ≠ 0 := fun h0 => hH0 (by rw [hHK, h0, mul_zero])
  have : IsDomain (CoordRing 𝔮) := coordRing_isDomain h𝔮
  let _ : Algebra (E1 R₀ m) (L1 𝔮 m) := (embE1 h𝔮 hdim_q).toAlgebra
  have : FiniteDimensional (E1 R₀ m) (L1 𝔮 m) := L1_finiteDimensional h𝔮 hdim_q
  have : Algebra.IsSeparable (E1 R₀ m) (L1 𝔮 m) := L1_isSeparable h𝔮 hdim_q
  -- Note `chowForm ∣ H` implies `chowForm` is independent of `(Fin.last m, 0)`!
  have hFq_indep : ∀ u ∈ (chowForm h𝔮 hdim_q).support, u (Fin.last m, 0) = 0 :=
    indep_var_of_dvd hH0 ⟨K, hHK⟩ hHindep
  -- Specialize row `m` to `(T, 0, 0, 0)` over `Ω`: LHS has degree `0`, RHS has degree `d ≥ 1`!
  let evT : MvPolynomial (Fin 4) (Omega R₀ m) →+* Polynomial (Omega R₀ m) :=
    MvPolynomial.eval₂Hom Polynomial.C (Fin.cases Polynomial.X (fun _ => 0))
  set d := Module.finrank (E1 R₀ m) (L1 𝔮 m)
  have hd_pos : 1 ≤ d := Module.finrank_pos
  have hevT_split : evT (evalRowsLtOmega R₀ m (chowForm h𝔮 hdim_q)) =
      Polynomial.C (algebraMap (R1 R₀ m) (Omega R₀ m) (chowLead h𝔮 hdim_q)) *
        Polynomial.X ^ d := by
    rw [chowForm_splits h𝔮 hdim_q, map_mul]
    dsimp only [evT]
    rw [MvPolynomial.eval₂Hom_C, splitProd, map_prod]
    congr 1
    have hfac : ∀ σ : (L1 𝔮 m →ₐ[E1 R₀ m] Omega R₀ m),
        MvPolynomial.eval₂Hom Polynomial.C (Fin.cases Polynomial.X (fun _ => 0))
          (∑ k : Fin 4, MvPolynomial.X k * MvPolynomial.C (betaPoint h𝔮 hdim_q σ k)) =
        Polynomial.X := by
      intro σ
      rw [map_sum, Fin.sum_univ_succ]
      simp [betaPoint]
    rw [Finset.prod_congr rfl fun σ _ => hfac σ, Finset.prod_const, Finset.card_univ,
      AlgHom.card (E1 R₀ m) (L1 𝔮 m) (Omega R₀ m)]
  have hconst : ∀ (P : R1 R₀ (m + 1)), (∀ u ∈ P.support, u (Fin.last m, 0) = 0) →
      ∃ c : Omega R₀ m, evT (evalRowsLtOmega R₀ m P) = Polynomial.C c := by
    intro P hP
    rw [P.as_sum, map_sum, map_sum]
    suffices hmon : ∀ u ∈ P.support, ∃ c : Omega R₀ m,
        evT (evalRowsLtOmega R₀ m (MvPolynomial.monomial u (P.coeff u))) = Polynomial.C c by
      choose cf hcf using fun u (hu : u ∈ P.support) => hmon u hu
      refine ⟨∑ u ∈ P.support.attach, cf u.1 u.2, ?_⟩
      rw [map_sum, ← Finset.sum_attach P.support]
      exact Finset.sum_congr rfl fun u _ => hcf u.1 u.2
    intro u hu
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, evalRowsLtOmega_C]
    have hC : evT (MvPolynomial.C (algebraMap R₀ (Omega R₀ m) (P.coeff u))) =
        Polynomial.C (algebraMap R₀ (Omega R₀ m) (P.coeff u)) := MvPolynomial.eval₂Hom_C _ _ _
    rw [hC, Finsupp.prod, map_prod, map_prod]
    have hfac_const : ∀ p ∈ u.support, ∃ c : Omega R₀ m,
        evT (evalRowsLtOmega R₀ m (MvPolynomial.X p ^ u p)) = Polynomial.C c := by
      intro p hp
      have hp_ne : p ≠ (Fin.last m, 0) := fun heq => by
        rw [heq] at hp
        exact Finsupp.mem_support_iff.mp hp (hP u hu)
      rw [map_pow, map_pow]
      rcases p with ⟨j, r⟩
      revert hp_ne
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · refine Fin.cases ?_ (fun i => ?_) r
        · intro hp_ne; exact (hp_ne rfl).elim
        · intro _
          refine ⟨0 ^ u (Fin.last m, i.succ), ?_⟩
          rw [evalRowsLtOmega_X_last]
          dsimp only [evT]
          rw [MvPolynomial.eval₂Hom_X', Fin.cases_succ, map_pow, map_zero]
      · intro _
        refine ⟨(algebraMap (R1 R₀ m) (Omega R₀ m) (MvPolynomial.X (j', r))) ^ u (j'.castSucc, r), ?_⟩
        rw [evalRowsLtOmega_X_castSucc]
        dsimp only [evT]
        rw [MvPolynomial.eval₂Hom_C, map_pow]
    choose cf hcf using fun p (hp : p ∈ u.support) => hfac_const p hp
    refine ⟨algebraMap R₀ (Omega R₀ m) (P.coeff u) * ∏ p ∈ u.support.attach, cf p.1 p.2, ?_⟩
    rw [map_mul, map_prod, ← Finset.prod_attach u.support]
    congr 1
    exact Finset.prod_congr rfl fun p _ => hcf p.1 p.2
  obtain ⟨c0, hc0⟩ := hconst (chowForm h𝔮 hdim_q) hFq_indep
  rw [hevT_split] at hc0
  have hcΩ : algebraMap (R1 R₀ m) (Omega R₀ m) (chowLead h𝔮 hdim_q) ≠ 0 := by
    intro h0
    rw [IsScalarTower.algebraMap_apply (R1 R₀ m) (E1 R₀ m) (Omega R₀ m)] at h0
    have h1 := (algebraMap (E1 R₀ m) (Omega R₀ m)).injective (h0.trans (map_zero _).symm)
    exact chowLead_ne_zero h𝔮 hdim_q
      (IsFractionRing.injective (R1 R₀ m) (E1 R₀ m) (h1.trans (map_zero _).symm))
  have hdeg := congr_arg Polynomial.natDegree hc0
  rw [Polynomial.natDegree_C_mul_X_pow d _ hcΩ, Polynomial.natDegree_C] at hdeg
  omega

/-- Exact prime-divisor extraction and exact multiplicity from a Chow resultant factorization. -/
lemma chowForm_dvd_and_exp_of_factorization
    {R₀ : Type u} [CommRing R₀] [IsDomain R₀] [IsPrincipalIdealRing R₀] [CharZero R₀]
    {m n : ℕ} {a : R₀} {H_lead : R1 R₀ (m + 1)}
    (ha0 : a ≠ 0) (hH0 : H_lead ≠ 0)
    (hHindep : ∀ j : Fin (m + 1), ∀ u ∈ H_lead.support, u (j, 0) = 0)
    {𝔮 : Fin n → Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔮 : ∀ k, AdmissiblePrime (𝔮 k))
    (hdim_q : ∀ k, HasDim (h𝔮 k) m)
    (hq_inj : Function.Injective 𝔮)
    (e : Fin n → ℕ) :
    let R := MvPolynomial.C a * H_lead * ∏ k : Fin n, (chowForm (h𝔮 k) (hdim_q k)) ^ (e k)
    (∀ {𝔓 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔓 : AdmissiblePrime 𝔓) (hdim_P : HasDim h𝔓 m),
      chowForm h𝔓 hdim_P ∣ R → ∃ j : Fin n, 𝔓 = 𝔮 j) ∧
    (∀ j : Fin n, ¬ (chowForm (h𝔮 j) (hdim_q j) ^ (e j + 1) ∣ R)) := by
  classical
  intro R
  have hCaH_ne : MvPolynomial.C a * H_lead ≠ 0 :=
    mul_ne_zero (fun h0 => ha0 (MvPolynomial.C_eq_zero.mp h0)) hH0
  have hCaH_indep : ∀ u ∈ (MvPolynomial.C a * H_lead).support, u (Fin.last m, 0) = 0 := by
    intro u hu
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hu
    exact hHindep (Fin.last m) u (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hu))
  have hprime_prod : ∀ {p : R1 R₀ (m + 1)} (hp : Prime p) (s : Finset (Fin n))
      (f : Fin n → R1 R₀ (m + 1)), p ∣ ∏ k ∈ s, f k → ∃ k ∈ s, p ∣ f k := by
    intro p hp s f
    induction s using Finset.induction_on with
    | empty =>
      intro h; rw [Finset.prod_empty] at h
      exact (hp.not_isUnit (isUnit_of_dvd_one h)).elim
    | @insert k s hks ih =>
      intro h; rw [Finset.prod_insert hks] at h
      rcases hp.dvd_or_dvd h with hk | hs
      · exact ⟨k, Finset.mem_insert_self k s, hk⟩
      · obtain ⟨j, hj, hd⟩ := ih hs
        exact ⟨j, Finset.mem_insert_of_mem hj, hd⟩
  constructor
  · intro 𝔓 h𝔓 hdim_P hdvd
    have hP_irr : Irreducible (chowForm h𝔓 hdim_P) := chowForm_irreducible h𝔓 hdim_P
    have hP_prime : Prime (chowForm h𝔓 hdim_P) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_irr
    rcases hP_prime.dvd_or_dvd hdvd with hleft | hright
    · exact (chowForm_not_dvd_of_indep_last_u0 h𝔓 hdim_P hCaH_ne hCaH_indep hleft).elim
    · obtain ⟨j, _, hj_pow⟩ := hprime_prod hP_prime Finset.univ _ hright
      have hj_dvd : chowForm h𝔓 hdim_P ∣ chowForm (h𝔮 j) (hdim_q j) :=
        hP_prime.dvd_of_dvd_pow hj_pow
      have hassoc : Associated (chowForm h𝔓 hdim_P) (chowForm (h𝔮 j) (hdim_q j)) := by
        rcases hj_dvd with ⟨w, hw⟩
        rcases (chowForm_irreducible (h𝔮 j) (hdim_q j)).isUnit_or_isUnit hw with hu | hu
        · exact (hP_irr.not_isUnit hu).elim
        · exact ⟨hu.unit, hw.symm⟩
      exact ⟨j, (chowForm_associated_iff_eq h𝔓 (h𝔮 j) hdim_P (hdim_q j)).mp hassoc⟩
  · intro j hdvd
    set F_j := chowForm (h𝔮 j) (hdim_q j)
    have hFj_irr : Irreducible F_j := chowForm_irreducible (h𝔮 j) (hdim_q j)
    have hFj_prime : Prime F_j := UniqueFactorizationMonoid.irreducible_iff_prime.mp hFj_irr
    have hR_split : R = F_j ^ (e j) * (MvPolynomial.C a * H_lead *
        ∏ k ∈ Finset.univ.erase j, (chowForm (h𝔮 k) (hdim_q k)) ^ (e k)) := by
      dsimp only [R, F_j]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      ring
    rw [hR_split, pow_succ] at hdvd
    have hF_dvd : F_j ∣ MvPolynomial.C a * H_lead *
        ∏ k ∈ Finset.univ.erase j, (chowForm (h𝔮 k) (hdim_q k)) ^ (e k) := by
      rcases hdvd with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      apply mul_left_cancel₀ (pow_ne_zero (e j) hFj_irr.ne_zero)
      rw [hw]; ring
    rcases hFj_prime.dvd_or_dvd hF_dvd with hleft | hright
    · exact chowForm_not_dvd_of_indep_last_u0 (h𝔮 j) (hdim_q j) hCaH_ne hCaH_indep hleft
    · obtain ⟨k, hk_mem, hk_pow⟩ := hprime_prod hFj_prime (Finset.univ.erase j) _ hright
      have hne : k ≠ j := (Finset.mem_erase.mp hk_mem).1
      have hk_dvd : F_j ∣ chowForm (h𝔮 k) (hdim_q k) := hFj_prime.dvd_of_dvd_pow hk_pow
      have hassoc : Associated F_j (chowForm (h𝔮 k) (hdim_q k)) := by
        rcases hk_dvd with ⟨w, hw⟩
        rcases (chowForm_irreducible (h𝔮 k) (hdim_q k)).isUnit_or_isUnit hw with hu | hu
        · exact (hFj_irr.not_isUnit hu).elim
        · exact ⟨hu.unit, hw.symm⟩
      have hqeq : 𝔮 j = 𝔮 k :=
        (chowForm_associated_iff_eq (h𝔮 j) (h𝔮 k) (hdim_q j) (hdim_q k)).mp hassoc
      exact hne (hq_inj hqeq.symm)

end FactorizationMultiplicity

section RegularElementDim0

/-- `MvPolynomial (Fin 3) (FractionRing R₀)` is the localization of `MvPolynomial (Fin 3) R₀`
at `Submonoid.map MvPolynomial.C (nonZeroDivisors R₀)`. -/
private lemma isLocalization_mvPoly_fractionRing
    {R₀ : Type u} [CommRing R₀] [IsDomain R₀] :
    letI : Algebra (MvPolynomial (Fin 3) R₀) (MvPolynomial (Fin 3) (FractionRing R₀)) :=
      (MvPolynomial.map (algebraMap R₀ (FractionRing R₀))).toAlgebra
    IsLocalization (Submonoid.map (MvPolynomial.C : R₀ →+* MvPolynomial (Fin 3) R₀)
      (nonZeroDivisors R₀)) (MvPolynomial (Fin 3) (FractionRing R₀)) := by
  classical
  let K := FractionRing R₀
  let ιK : MvPolynomial (Fin 3) R₀ →+* MvPolynomial (Fin 3) K := MvPolynomial.map (algebraMap R₀ K)
  let _ : Algebra (MvPolynomial (Fin 3) R₀) (MvPolynomial (Fin 3) K) := ιK.toAlgebra
  have hι_inj : Function.Injective ιK :=
    MvPolynomial.map_injective _ (IsFractionRing.injective R₀ K)
  refine
    { map_units := ?_
      surj := ?_
      exists_of_eq := fun h => ⟨1, by simp [hι_inj h]⟩ }
  · rintro ⟨_, c, hc, rfl⟩
    change IsUnit (ιK (MvPolynomial.C c))
    rw [MvPolynomial.map_C]
    have hcK : algebraMap R₀ K c ≠ 0 := fun h0 =>
      nonZeroDivisors.ne_zero hc (IsFractionRing.injective R₀ K (h0.trans (map_zero _).symm))
    exact (isUnit_iff_ne_zero.mpr hcK).map MvPolynomial.C
  · intro g
    induction g using MvPolynomial.induction_on with
    | C r =>
      obtain ⟨⟨a, d⟩, hr⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R₀) r
      dsimp only at hr
      refine ⟨(MvPolynomial.C a, ⟨MvPolynomial.C d.1, ⟨d.1, d.2, rfl⟩⟩), ?_⟩
      change MvPolynomial.C r * ιK (MvPolynomial.C d.1) = ιK (MvPolynomial.C a)
      rw [MvPolynomial.map_C, MvPolynomial.map_C, ← map_mul, ← hr, mul_comm,
        IsLocalization.mk'_spec' K a d]
    | add g₁ g₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨⟨a₁, d₁⟩, h₁⟩
      rcases ih₂ with ⟨⟨a₂, d₂⟩, h₂⟩
      refine ⟨(a₁ * d₂.1 + a₂ * d₁.1, d₁ * d₂), ?_⟩
      change (g₁ + g₂) * ιK (d₁.1 * d₂.1) = ιK (a₁ * d₂.1 + a₂ * d₁.1)
      rw [map_mul, map_add, map_mul, map_mul]
      change g₁ * ιK d₁.1 = ιK a₁ at h₁
      change g₂ * ιK d₂.1 = ιK a₂ at h₂
      calc (g₁ + g₂) * (ιK d₁.1 * ιK d₂.1)
          = (g₁ * ιK d₁.1) * ιK d₂.1 + (g₂ * ιK d₂.1) * ιK d₁.1 := by ring
        _ = ιK a₁ * ιK d₂.1 + ιK a₂ * ιK d₁.1 := by rw [h₁, h₂]
    | mul_X g i ih =>
      rcases ih with ⟨⟨a, d⟩, h⟩
      refine ⟨(a * MvPolynomial.X i, d), ?_⟩
      change (g * MvPolynomial.X i) * ιK d.1 = ιK (a * MvPolynomial.X i)
      change g * ιK d.1 = ιK a at h
      rw [map_mul, MvPolynomial.map_X]
      calc g * MvPolynomial.X i * ιK d.1 = (g * ιK d.1) * MvPolynomial.X i := by ring
        _ = ιK a * MvPolynomial.X i := by rw [h]

/-- For an admissible prime `𝔯`, localizing `R₀[x₁, x₂, x₃]` at `affPrime 𝔯` is canonically
isomorphic to localizing `K[x₁, x₂, x₃]` (`K = FractionRing R₀`) at `Ideal.map ιK (affPrime 𝔯)`. -/
private noncomputable def locAtPrimeEquivFrac
    {R₀ : Type u} [CommRing R₀] [IsDomain R₀]
    {𝔯 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔯 : AdmissiblePrime 𝔯) :
    haveI : (affPrime 𝔯).IsPrime := affPrime_isPrime h𝔯
    let K := FractionRing R₀
    let ιK : MvPolynomial (Fin 3) R₀ →+* MvPolynomial (Fin 3) K := MvPolynomial.map (algebraMap R₀ K)
    let P_K : Ideal (MvPolynomial (Fin 3) K) := Ideal.map ιK (affPrime 𝔯)
    Σ' (_ : P_K.IsPrime) (e : Localization.AtPrime (affPrime 𝔯) ≃+* Localization.AtPrime P_K),
      ∀ r : MvPolynomial (Fin 3) R₀,
        e (algebraMap (MvPolynomial (Fin 3) R₀) (Localization.AtPrime (affPrime 𝔯)) r) =
          algebraMap (MvPolynomial (Fin 3) K) (Localization.AtPrime P_K) (ιK r) := by
  classical
  have hP_prime : (affPrime 𝔯).IsPrime := affPrime_isPrime h𝔯
  let R := MvPolynomial (Fin 3) R₀
  let K := FractionRing R₀
  let RK := MvPolynomial (Fin 3) K
  let ιK : R →+* RK := MvPolynomial.map (algebraMap R₀ K)
  let _ : Algebra R RK := ιK.toAlgebra
  let T₀ : Submonoid R := Submonoid.map (MvPolynomial.C : R₀ →+* R) (nonZeroDivisors R₀)
  have hLocT₀ : IsLocalization T₀ RK := isLocalization_mvPoly_fractionRing
  have hdisj : Disjoint (T₀ : Set R) (affPrime 𝔯 : Set R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨c, hc, rfl⟩ hmem
    have hmem' : dehomogR R₀ (MvPolynomial.C c) ∈ affPrime 𝔯 := by simpa [dehomogR] using hmem
    have hmem4 : MvPolynomial.C c ∈ 𝔯 :=
      (mem_affPrime_iff_of_isHomogeneous h𝔯 (MvPolynomial.isHomogeneous_C (Fin 4) c)).mp hmem'
    exact nonZeroDivisors.ne_zero hc (h𝔯.comap_C c hmem4)
  let P_K : Ideal RK := Ideal.map ιK (affPrime 𝔯)
  have hPK_prime : P_K.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint T₀ RK (affPrime 𝔯) hP_prime hdisj
  have hcomap : Ideal.comap ιK P_K = affPrime 𝔯 := by
    apply le_antisymm _ Ideal.le_comap_map
    intro r hr
    have hr' : algebraMap R RK r ∈ Ideal.map (algebraMap R RK) (affPrime 𝔯) := hr
    rw [IsLocalization.mem_map_algebraMap_iff T₀ RK] at hr'
    rcases hr' with ⟨⟨a, t⟩, hat⟩
    have ha_eq : r * t.1 = a.1 :=
      MvPolynomial.map_injective (algebraMap R₀ K) (IsFractionRing.injective R₀ K)
        (by rw [map_mul]; exact hat)
    have htr : r * t.1 ∈ affPrime 𝔯 := by rw [ha_eq]; exact a.2
    exact (hP_prime.mem_or_mem htr).resolve_right fun ht => Set.disjoint_left.mp hdisj t.2 ht
  let A := Localization.AtPrime (affPrime 𝔯)
  let AK := Localization.AtPrime P_K
  have hfwd_unit : ∀ s : (affPrime 𝔯).primeCompl, IsUnit (((algebraMap RK AK).comp ιK) s.1) := by
    intro s
    have hsK : ιK s.1 ∈ P_K.primeCompl := fun hmem => by
      have h1 : s.1 ∈ Ideal.comap ιK P_K := hmem
      rw [hcomap] at h1
      exact s.2 h1
    exact IsLocalization.map_units (M := P_K.primeCompl) AK ⟨ιK s.1, hsK⟩
  let fwd : A →+* AK := IsLocalization.lift (M := (affPrime 𝔯).primeCompl) hfwd_unit
  have hT₀_unit : ∀ t : T₀, IsUnit (algebraMap R A t.1) := fun t =>
    IsLocalization.map_units (M := (affPrime 𝔯).primeCompl) A
      ⟨t.1, fun hmem => Set.disjoint_left.mp hdisj t.2 hmem⟩
  let gRK : RK →+* A := IsLocalization.lift (M := T₀) hT₀_unit
  have hgRK_ι : ∀ r : R, gRK (ιK r) = algebraMap R A r := fun r =>
    IsLocalization.lift_eq (M := T₀) hT₀_unit r
  have hbwd_unit : ∀ s : P_K.primeCompl, IsUnit (gRK s.1) := by
    intro s
    obtain ⟨⟨a, d⟩, had⟩ := IsLocalization.surj T₀ s.1
    change s.1 * ιK d.1 = ιK a at had
    have ha_not : a ∉ affPrime 𝔯 := by
      intro ha
      have hmul : s.1 * ιK d.1 ∈ P_K := by rw [had]; exact Ideal.mem_map_of_mem ιK ha
      rcases hPK_prime.mem_or_mem hmul with hs | hd
      · exact s.2 hs
      · have hd' : d.1 ∈ Ideal.comap ιK P_K := hd
        rw [hcomap] at hd'
        exact Set.disjoint_left.mp hdisj d.2 hd'
    have ha_unit : IsUnit (algebraMap R A a) :=
      IsLocalization.map_units (M := (affPrime 𝔯).primeCompl) A ⟨a, ha_not⟩
    have hmul_A : gRK s.1 * algebraMap R A d.1 = algebraMap R A a := by
      rw [← hgRK_ι d.1, ← map_mul, had, hgRK_ι a]
    exact isUnit_of_mul_isUnit_left (hmul_A.symm ▸ ha_unit)
  let bwd : AK →+* A := IsLocalization.lift (M := P_K.primeCompl) hbwd_unit
  have hbf : bwd.comp fwd = RingHom.id A := by
    apply IsLocalization.ringHom_ext (affPrime 𝔯).primeCompl
    refine RingHom.ext fun r => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply, fwd, bwd]
    rw [IsLocalization.lift_eq, RingHom.comp_apply, IsLocalization.lift_eq, hgRK_ι]
  have hfb : fwd.comp bwd = RingHom.id AK := by
    apply IsLocalization.ringHom_ext P_K.primeCompl
    apply IsLocalization.ringHom_ext T₀
    refine RingHom.ext fun r => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply, fwd, bwd]
    change fwd (IsLocalization.lift hbwd_unit (algebraMap RK AK (ιK r))) = algebraMap RK AK (ιK r)
    rw [IsLocalization.lift_eq, hgRK_ι, IsLocalization.lift_eq, RingHom.comp_apply]
  refine ⟨hPK_prime, RingEquiv.ofRingHom fwd bwd hfb hbf, fun r => ?_⟩
  change fwd (algebraMap R A r) = algebraMap RK AK (ιK r)
  exact IsLocalization.lift_eq hfwd_unit r

/-- Opaque quotient-regularity transfer from `Localization.AtPrime 𝔪 ⧸ ⟨π GK⟩` back to `A ⧸ I`. -/
private lemma regular_of_loc_quot_transfer
    {RK B A : Type*} [CommRing RK] [CommRing B] [IsDomain B] [CommRing A]
    (P_K : Ideal RK) [P_K.IsPrime] (π : RK →+* B) (hπ_surj : Function.Surjective π)
    (FK GK QK : RK) (hker_π : RingHom.ker π = Ideal.span {FK})
    (𝔪 : Ideal B) [𝔪.IsPrime] (h𝔪_eq : 𝔪 = Ideal.map π P_K)
    (eLoc : A ≃+* Localization.AtPrime P_K)
    (ψ : Localization.AtPrime P_K →+* Localization.AtPrime 𝔪)
    (hψ_alg : ∀ x : RK, ψ (algebraMap RK (Localization.AtPrime P_K) x) =
      algebraMap B (Localization.AtPrime 𝔪) (π x))
    (I : Ideal A) (q₁ : A)
    (hI_map : Ideal.map eLoc.toRingHom I = Ideal.map (algebraMap RK (Localization.AtPrime P_K)) (Ideal.span {FK, GK}))
    (hq₁_map : eLoc q₁ = algebraMap RK (Localization.AtPrime P_K) QK)
    (hreg_B : Function.Injective (fun z : Localization.AtPrime 𝔪 ⧸
        Ideal.span {algebraMap B (Localization.AtPrime 𝔪) (π GK)} =>
      algebraMap B (Localization.AtPrime 𝔪) (π QK) • z)) :
    Function.Injective (fun z : A ⧸ I => q₁ • z) := by
  let AK := Localization.AtPrime P_K
  let B𝔪 := Localization.AtPrime 𝔪
  let J_B : Ideal B𝔪 := Ideal.span {algebraMap B B𝔪 (π GK)}
  have hI_le : Ideal.map (ψ.comp eLoc.toRingHom) I ≤ J_B := by
    rw [← Ideal.map_map, hI_map, Ideal.map_map, Ideal.map_span]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨r, hr, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with hrF | hrG
    · rw [hrF]
      change ψ (algebraMap RK AK FK) ∈ J_B
      rw [hψ_alg]
      have hπF : π FK = 0 := by rw [← RingHom.mem_ker, hker_π]; exact Ideal.subset_span rfl
      rw [hπF, map_zero]; exact Ideal.zero_mem _
    · rw [hrG]
      change ψ (algebraMap RK AK GK) ∈ J_B
      rw [hψ_alg]
      exact Ideal.subset_span rfl
  let Θ : (A ⧸ I) →+* (B𝔪 ⧸ J_B) :=
    Ideal.Quotient.lift I ((Ideal.Quotient.mk J_B).comp (ψ.comp eLoc.toRingHom)) (fun a ha => by
      change Ideal.Quotient.mk J_B ((ψ.comp eLoc.toRingHom) a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact hI_le (Ideal.mem_map_of_mem _ ha))
  have hΘ_inj : Function.Injective Θ := by
    intro z₁ z₂ hΘeq
    suffices h0 : z₁ - z₂ = 0 from sub_eq_zero.mp h0
    have hz : Θ (z₁ - z₂) = 0 := by rw [map_sub, hΘeq, sub_self]
    generalize z₁ - z₂ = z at hz ⊢
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk J_B (ψ (eLoc a)) = 0 at hz
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hz
    rcases hz with ⟨y, hy⟩
    obtain ⟨⟨x, t⟩, hxt⟩ := IsLocalization.mk'_surjective P_K.primeCompl (eLoc a)
    obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.mk'_surjective 𝔪.primeCompl y
    dsimp only at hxt hbs
    obtain ⟨u, hu⟩ := hπ_surj b
    obtain ⟨v, hv⟩ := hπ_surj s.1
    have hv_not : v ∉ P_K := fun hv_in => by
      have hs_in : (s : B) ∈ Ideal.map π P_K := by rw [← hv]; exact Ideal.mem_map_of_mem π hv_in
      exact s.2 (h𝔪_eq.symm ▸ hs_in)
    have hψ_x : ψ (IsLocalization.mk' AK x t) * algebraMap B B𝔪 (π t.1) = algebraMap B B𝔪 (π x) := by
      rw [← hψ_alg t.1, ← map_mul, mul_comm, IsLocalization.mk'_spec' AK x t, hψ_alg x]
    have hB_inj : Function.Injective (algebraMap B B𝔪) :=
      IsLocalization.injective B𝔪 (Ideal.primeCompl_le_nonZeroDivisors 𝔪)
    have hclear : π (v * x) = π (t.1 * GK * u) := by
      apply hB_inj
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, hv, hu]
      calc algebraMap B B𝔪 s.1 * algebraMap B B𝔪 (π x)
          = algebraMap B B𝔪 s.1 * (ψ (IsLocalization.mk' AK x t) * algebraMap B B𝔪 (π t.1)) := by
              rw [hψ_x]
        _ = algebraMap B B𝔪 (π t.1) * (algebraMap B B𝔪 s.1 * ψ (eLoc a)) := by rw [hxt]; ring
        _ = algebraMap B B𝔪 (π t.1) * (algebraMap B B𝔪 s.1 * (algebraMap B B𝔪 (π GK) * IsLocalization.mk' B𝔪 b s)) := by
              rw [hy, hbs]
        _ = algebraMap B B𝔪 (π t.1) * algebraMap B B𝔪 (π GK) * (algebraMap B B𝔪 s.1 * IsLocalization.mk' B𝔪 b s) := by ring
        _ = algebraMap B B𝔪 (π t.1) * algebraMap B B𝔪 (π GK) * algebraMap B B𝔪 b := by
              rw [IsLocalization.mk'_spec' B𝔪 b s]
    have hdiff_ker : v * x - t.1 * GK * u ∈ RingHom.ker π := by
      rw [RingHom.mem_ker, map_sub, hclear, sub_self]
    rw [hker_π, Ideal.mem_span_singleton] at hdiff_ker
    rcases hdiff_ker with ⟨w, hw⟩
    have hvx : v * x = FK * w + GK * (t.1 * u) := by linear_combination hw
    have ha_IK : eLoc a ∈ Ideal.map (algebraMap RK AK) (Ideal.span {FK, GK}) := by
      have hv_unit : IsUnit (algebraMap RK AK v) :=
        IsLocalization.map_units (M := P_K.primeCompl) AK ⟨v, hv_not⟩
      have ht_unit : IsUnit (algebraMap RK AK t.1) :=
        IsLocalization.map_units (M := P_K.primeCompl) AK t
      have hmul_in : algebraMap RK AK v * (algebraMap RK AK t.1 * eLoc a) ∈
          Ideal.map (algebraMap RK AK) (Ideal.span {FK, GK}) := by
        rw [← hxt, IsLocalization.mk'_spec' AK x t, ← map_mul, hvx, map_add, map_mul, map_mul]
        exact Ideal.add_mem _
          (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert _ _))))
          (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
      obtain ⟨uv, huv⟩ := hv_unit
      obtain ⟨ut, hut⟩ := ht_unit
      have heq : eLoc a = (ut⁻¹ : AKˣ).1 * ((uv⁻¹ : AKˣ).1 * (algebraMap RK AK v * (algebraMap RK AK t.1 * eLoc a))) := by
        rw [← huv, ← hut, ← mul_assoc (uv⁻¹ : AKˣ).1 (uv : AK), Units.inv_mul, one_mul,
          ← mul_assoc (ut⁻¹ : AKˣ).1 (ut : AK), Units.inv_mul, one_mul]
      rw [heq]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hmul_in)
    rw [← hI_map] at ha_IK
    have ha_in_I : a ∈ I := by
      rw [← Ideal.comap_map_of_bijective eLoc.toRingHom eLoc.bijective (I := I)]
      exact ha_IK
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha_in_I
  intro z₁ z₂ hq
  apply hΘ_inj
  apply hreg_B
  have hΘ_smul : ∀ z : A ⧸ I, Θ (q₁ • z) = algebraMap B B𝔪 (π QK) • Θ z := fun z => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    change Θ (Ideal.Quotient.mk I (q₁ * a)) = algebraMap B B𝔪 (π QK) * Θ (Ideal.Quotient.mk I a)
    change Ideal.Quotient.mk J_B (ψ (eLoc (q₁ * a))) =
      algebraMap B B𝔪 (π QK) * Ideal.Quotient.mk J_B (ψ (eLoc a))
    rw [map_mul, map_mul, hq₁_map, hψ_alg, map_mul]
  dsimp only at hq ⊢
  rw [← hΘ_smul z₁, ← hΘ_smul z₂, hq]

/-- Macaulay unmixedness for a dim-0 triple: if `𝔭 = Ideal.span {F}` (`F` homogeneous, nonzero),
`𝔭 ≤ 𝔯` (`HasDim h𝔯 0`), `Q₂ ∈ 𝔯 \ 𝔭`, `Q₁ ∈ 𝔯`, and `(I ⊔ Ideal.span {q₁}).radical = maxIdeal A`,
then `q₁` is a non-zero-divisor on `A ⧸ I`. -/
lemma isSMulRegular_dim0_triple
    {R₀ : Type u} [CommRing R₀] [IsDomain R₀] [IsPrincipalIdealRing R₀] [CharZero R₀]
    {𝔭 𝔯 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) (h𝔯 : AdmissiblePrime 𝔯) (hpr : 𝔭 ≤ 𝔯) (hdim_r : HasDim h𝔯 0)
    {dF D₂ : ℕ} {F Q₂ Q₁ : MvPolynomial (Fin 4) R₀}
    (hF_ne : F ≠ 0) (hF_hom : F.IsHomogeneous dF) (h𝔭_eq : 𝔭 = Ideal.span {F})
    (hQ₂_hom : Q₂.IsHomogeneous D₂) (hQ₂_not_p : Q₂ ∉ 𝔭) (_hQ₂_r : Q₂ ∈ 𝔯) (_hQ₁_r : Q₁ ∈ 𝔯)
    (hrad :
      haveI : (affPrime 𝔯).IsPrime := affPrime_isPrime h𝔯
      let A := Localization.AtPrime (affPrime 𝔯)
      let I := Ideal.map (algebraMap (MvPolynomial (Fin 3) R₀) A)
        (Ideal.span {dehomogR R₀ F, dehomogR R₀ Q₂})
      let q₁ := algebraMap (MvPolynomial (Fin 3) R₀) A (dehomogR R₀ Q₁)
      (I ⊔ Ideal.span {q₁}).radical = IsLocalRing.maximalIdeal A) :
    haveI : (affPrime 𝔯).IsPrime := affPrime_isPrime h𝔯
    let A := Localization.AtPrime (affPrime 𝔯)
    let I := Ideal.map (algebraMap (MvPolynomial (Fin 3) R₀) A)
      (Ideal.span {dehomogR R₀ F, dehomogR R₀ Q₂})
    let q₁ := algebraMap (MvPolynomial (Fin 3) R₀) A (dehomogR R₀ Q₁)
    Function.Injective (fun z : A ⧸ I => q₁ • z) := by
  classical
  have hP_prime : (affPrime 𝔯).IsPrime := affPrime_isPrime h𝔯
  have hPp_prime : (affPrime 𝔭).IsPrime := affPrime_isPrime h𝔭
  let R := MvPolynomial (Fin 3) R₀
  let K := FractionRing R₀
  let RK := MvPolynomial (Fin 3) K
  let ιK : R →+* RK := MvPolynomial.map (algebraMap R₀ K)
  let _ : Algebra R RK := ιK.toAlgebra
  let T₀ : Submonoid R := Submonoid.map (MvPolynomial.C : R₀ →+* R) (nonZeroDivisors R₀)
  have hLocT₀ : IsLocalization T₀ RK := isLocalization_mvPoly_fractionRing
  have hK_char0 : CharZero K :=
    charZero_of_injective_algebraMap (IsFractionRing.injective R₀ K)
  have hK_inf : Infinite K := CharZero.infinite K
  let A := Localization.AtPrime (affPrime 𝔯)
  let I : Ideal A := Ideal.map (algebraMap R A) (Ideal.span {dehomogR R₀ F, dehomogR R₀ Q₂})
  let q₁ : A := algebraMap R A (dehomogR R₀ Q₁)
  obtain ⟨hPK_prime, eLoc, heLoc⟩ := locAtPrimeEquivFrac h𝔯
  let P_K : Ideal RK := Ideal.map ιK (affPrime 𝔯)
  let AK := Localization.AtPrime P_K
  let FK : RK := ιK (dehomogR R₀ F)
  let GK : RK := ιK (dehomogR R₀ Q₂)
  let QK : RK := ιK (dehomogR R₀ Q₁)
  have hιK_inj : Function.Injective ιK :=
    MvPolynomial.map_injective _ (IsFractionRing.injective R₀ K)
  -- `affPrime 𝔭 = Ideal.span {dehomogR F}`, hence `Ideal.span {FK}` is prime and `FK` is irreducible!
  have haff_p_eq : affPrime 𝔭 = Ideal.span {dehomogR R₀ F} := by
    rw [affPrime, h𝔭_eq, Ideal.map_span, Set.image_singleton]; rfl
  have hdisj_p : Disjoint (T₀ : Set R) (affPrime 𝔭 : Set R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨c, hc, rfl⟩ hmem
    have hmem' : dehomogR R₀ (MvPolynomial.C c) ∈ affPrime 𝔭 := by simpa [dehomogR] using hmem
    exact nonZeroDivisors.ne_zero hc (h𝔭.comap_C c
      ((mem_affPrime_iff_of_isHomogeneous h𝔭 (MvPolynomial.isHomogeneous_C (Fin 4) c)).mp hmem'))
  have hspan_FK_eq : Ideal.map ιK (affPrime 𝔭) = Ideal.span {FK} := by
    rw [haff_p_eq, Ideal.map_span, Set.image_singleton]
  have hspan_FK_prime : (Ideal.span ({FK} : Set RK)).IsPrime := by
    rw [← hspan_FK_eq]
    exact IsLocalization.isPrime_of_isPrime_disjoint T₀ RK (affPrime 𝔭) hPp_prime hdisj_p
  have hFK_ne : FK ≠ 0 := fun h0 =>
    hF_ne (eq_zero_of_isHomogeneous_of_dehomogR_eq_zero hF_hom
      (hιK_inj (h0.trans (map_zero ιK).symm)))
  have hFK_irr : Irreducible FK :=
    ((Ideal.span_singleton_prime hFK_ne).mp hspan_FK_prime).irreducible
  have hFK_deg : 1 ≤ FK.totalDegree := by
    by_contra hlt
    have hd0 : FK.totalDegree = 0 := by omega
    have hC : FK = MvPolynomial.C (FK.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
    have hc0 : FK.coeff 0 ≠ 0 := fun h => hFK_ne (by rw [hC, h, map_zero])
    exact hFK_irr.not_isUnit (hC ▸ (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
  -- Shear `FK` to a monic irreducible polynomial `Fpoly ∈ Polynomial (MvPolynomial (Fin 2) K)`
  obtain ⟨a, b, c, hc_ne, hFpoly_mon, hFpoly_deg⟩ := exists_linear_shear_monic hFK_deg
  let Φ : RK ≃ₐ[K] Polynomial (MvPolynomial (Fin 2) K) :=
    (shearFin3 a b).trans (mvFin3ToPoly2 K)
  let Fpoly : Polynomial (MvPolynomial (Fin 2) K) :=
    mvFin3ToPoly2 K (MvPolynomial.C c * shearFin3 a b FK)
  have hFpoly_eq : Fpoly = Polynomial.C (MvPolynomial.C c) * Φ FK := by
    dsimp only [Fpoly, Φ]
    rw [AlgEquiv.trans_apply, map_mul]
    simp [mvFin3ToPoly2, MvPolynomial.algebraMap_eq]
  have hFpoly_irr : Irreducible Fpoly := by
    have hunit : IsUnit (Polynomial.C (MvPolynomial.C c) : Polynomial (MvPolynomial (Fin 2) K)) :=
      Polynomial.isUnit_C.mpr ((isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C)
    have hΦ_irr : Irreducible (Φ FK) := (MulEquiv.irreducible_iff Φ.toMulEquiv).mpr hFK_irr
    rw [hFpoly_eq]
    exact (associated_unit_mul_left (Φ FK) (Polynomial.C (MvPolynomial.C c)) hunit).symm.irreducible hΦ_irr
  have hFpoly_deg1 : 1 ≤ Fpoly.natDegree := hFpoly_deg.symm ▸ hFK_deg
  let B := AdjoinRoot Fpoly
  let π : RK →+* B := (AdjoinRoot.mk Fpoly).comp Φ.toRingHom
  have hπ_surj : Function.Surjective π :=
    (AdjoinRoot.mk_surjective).comp Φ.surjective
  have hker_π : RingHom.ker π = Ideal.span {FK} := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    change Ideal.Quotient.mk (Ideal.span {Fpoly}) (Φ x) = 0 ↔ FK ∣ x
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hFpoly_eq]
    have hunit : IsUnit (Polynomial.C (MvPolynomial.C c) : Polynomial (MvPolynomial (Fin 2) K)) :=
      Polynomial.isUnit_C.mpr ((isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C)
    rw [hunit.mul_left_dvd]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨Φ.symm w, Φ.injective ?_⟩
      rw [map_mul, Φ.apply_symm_apply]; exact hw
    · rintro ⟨w, rfl⟩; exact ⟨Φ w, map_mul Φ FK w⟩
  have hker_le_PK : RingHom.ker π ≤ P_K := by
    rw [hker_π, ← hspan_FK_eq]
    exact Ideal.map_mono (Ideal.map_mono hpr)
  let 𝔪 : Ideal B := Ideal.map π P_K
  have hcomap_𝔪 : Ideal.comap π 𝔪 = P_K :=
    Ideal.comap_map_of_surjective π hπ_surj P_K |>.trans (sup_eq_left.mpr hker_le_PK)
  have h𝔪_prime : 𝔪.IsPrime :=
    Ideal.map_isPrime_of_surjective hπ_surj (by rw [hker_π]; exact hker_π ▸ hker_le_PK)
  let B𝔪 := Localization.AtPrime 𝔪
  -- Lift `RK → B → B𝔪` to `ψ : AK →+* B𝔪`
  have hψ_unit : ∀ s : P_K.primeCompl, IsUnit (((algebraMap B B𝔪).comp π) s.1) := fun s =>
    IsLocalization.map_units (M := 𝔪.primeCompl) B𝔪
      ⟨π s.1, fun hmem => by
        have h1 : s.1 ∈ Ideal.comap π 𝔪 := hmem
        rw [hcomap_𝔪] at h1
        exact s.2 h1⟩
  let ψ : AK →+* B𝔪 := IsLocalization.lift (M := P_K.primeCompl) hψ_unit
  have hψ_alg : ∀ x : RK, ψ (algebraMap RK AK x) = algebraMap B B𝔪 (π x) := fun x =>
    IsLocalization.lift_eq hψ_unit x
  have hdisj : Disjoint (T₀ : Set R) (affPrime 𝔯 : Set R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨c₀, hc₀, rfl⟩ hmem
    have hmem' : dehomogR R₀ (MvPolynomial.C c₀) ∈ affPrime 𝔯 := by simpa [dehomogR] using hmem
    exact nonZeroDivisors.ne_zero hc₀ (h𝔯.comap_C c₀
      ((mem_affPrime_iff_of_isHomogeneous h𝔯 (MvPolynomial.isHomogeneous_C (Fin 4) c₀)).mp hmem'))
  -- `π GK ≠ 0`
  have hG_ne : π GK ≠ 0 := by
    intro h0
    have hmem : GK ∈ Ideal.span {FK} := by rw [← hker_π, RingHom.mem_ker]; exact h0
    rw [← hspan_FK_eq] at hmem
    have hcomap_p : Ideal.comap ιK (Ideal.map ιK (affPrime 𝔭)) = affPrime 𝔭 := by
      apply le_antisymm _ Ideal.le_comap_map
      intro r hr
      have hr' : algebraMap R RK r ∈ Ideal.map (algebraMap R RK) (affPrime 𝔭) := hr
      rw [IsLocalization.mem_map_algebraMap_iff T₀ RK] at hr'
      rcases hr' with ⟨⟨u, t⟩, hut⟩
      have hu_eq : r * t.1 = u.1 := hιK_inj (by rw [map_mul]; exact hut)
      exact (hPp_prime.mem_or_mem (by rw [hu_eq]; exact u.2)).resolve_right fun ht =>
        Set.disjoint_left.mp hdisj_p t.2 ht
    have hQ2_aff : dehomogR R₀ Q₂ ∈ affPrime 𝔭 := by rw [← hcomap_p]; exact hmem
    exact hQ₂_not_p ((mem_affPrime_iff_of_isHomogeneous h𝔭 hQ₂_hom).mp hQ2_aff)
  -- `p₁, p₂ : Polynomial K` via `HasDim h𝔯 0` (`FuncField 𝔯` is algebraic over `K`)
  have halg_r : ∀ x : RK, ∃ p : Polynomial K, p ≠ 0 ∧ Polynomial.aeval x p ∈ P_K := by
    intro x
    have : IsDomain (CoordRing 𝔯) := coordRing_isDomain h𝔯
    let _ : Algebra K (FuncField 𝔯) := (baseFieldMap h𝔯).toAlgebra
    obtain ⟨f0, hf0⟩ := hdim_r
    have hf0_empty : Set.range (xiAff 𝔯 ∘ f0) = ∅ := Set.eq_empty_of_forall_notMem (by rintro _ ⟨i, _⟩; exact Fin.elim0 i)
    -- Map `RK →+* FuncField 𝔯` with kernel `P_K`
    let toF_R : R →+* FuncField 𝔯 :=
      (algebraMap (CoordRing 𝔯) (FuncField 𝔯)).comp (Ideal.Quotient.mk (affPrime 𝔯))
    have hT₀_F : ∀ t : T₀, IsUnit (toF_R t.1) := fun t => by
      refine isUnit_iff_ne_zero.mpr fun h0 => ?_
      have hq0 : Ideal.Quotient.mk (affPrime 𝔯) t.1 = 0 :=
        IsFractionRing.injective (CoordRing 𝔯) (FuncField 𝔯) (h0.trans (map_zero _).symm)
      exact Set.disjoint_left.mp hdisj t.2 (Ideal.Quotient.eq_zero_iff_mem.mp hq0)
    let toF : RK →+* FuncField 𝔯 := IsLocalization.lift (M := T₀) hT₀_F
    have htoF_K : ∀ r : K, toF (MvPolynomial.C r) = baseFieldMap h𝔯 r := by
      intro r
      obtain ⟨⟨a, d⟩, hr⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R₀) r
      dsimp only at hr; rw [← hr]
      have hC_map : ∀ c : R₀, toF (MvPolynomial.C (algebraMap R₀ K c)) =
          baseFieldMap h𝔯 (algebraMap R₀ K c) := fun c => by
        have h1 : (MvPolynomial.C (algebraMap R₀ K c) : RK) = algebraMap R RK (MvPolynomial.C c) :=
          (MvPolynomial.map_C _ c).symm
        rw [h1, IsLocalization.lift_eq (M := T₀) hT₀_F, baseFieldMap, IsLocalization.lift_eq]
        rfl
      have hmul : toF (MvPolynomial.C (IsLocalization.mk' K a d)) *
          toF (MvPolynomial.C (algebraMap R₀ K d.1)) =
          toF (MvPolynomial.C (algebraMap R₀ K a)) := by
        rw [← map_mul, ← map_mul, mul_comm, IsLocalization.mk'_spec' K a d]
      have hmul2 : baseFieldMap h𝔯 (IsLocalization.mk' K a d) *
          baseFieldMap h𝔯 (algebraMap R₀ K d.1) =
          baseFieldMap h𝔯 (algebraMap R₀ K a) := by
        rw [← map_mul, mul_comm, IsLocalization.mk'_spec' K a d]
      rw [hC_map d.1, hC_map a] at hmul
      have hd_ne : baseFieldMap h𝔯 (algebraMap R₀ K d.1) ≠ 0 := fun h0 =>
        nonZeroDivisors.ne_zero d.2 (IsFractionRing.injective R₀ K
          ((baseFieldMap h𝔯).injective (h0.trans (map_zero _).symm) |>.trans (map_zero _).symm))
      exact mul_right_cancel₀ hd_ne (hmul.trans hmul2.symm)
    have hker_toF : RingHom.ker toF = P_K := by
      ext y
      obtain ⟨⟨a, d⟩, had⟩ := IsLocalization.surj T₀ y
      change y * algebraMap R RK d.1 = algebraMap R RK a at had
      rw [RingHom.mem_ker]
      have hd_unit : IsUnit (toF (algebraMap R RK d.1)) := by
        rw [IsLocalization.lift_eq (M := T₀) hT₀_F]; exact hT₀_F d
      constructor
      · intro hy0
        have ha0 : toF (algebraMap R RK a) = 0 := by
          rw [← had, map_mul, hy0, zero_mul]
        rw [IsLocalization.lift_eq (M := T₀) hT₀_F] at ha0
        have ha_mem : a ∈ affPrime 𝔯 :=
          Ideal.Quotient.eq_zero_iff_mem.mp (IsFractionRing.injective (CoordRing 𝔯) (FuncField 𝔯)
            (ha0.trans (map_zero _).symm))
        have hmul_PK : y * ιK d.1 ∈ P_K := by
          change y * algebraMap R RK d.1 ∈ P_K
          rw [had]; exact Ideal.mem_map_of_mem ιK ha_mem
        refine (hPK_prime.mem_or_mem hmul_PK).resolve_right fun hd_PK => ?_
        have hd' : d.1 ∈ Ideal.comap ιK P_K := hd_PK
        have hcomap_r : Ideal.comap ιK P_K = affPrime 𝔯 := by
          apply le_antisymm _ Ideal.le_comap_map
          intro r hr
          have hr' : algebraMap R RK r ∈ Ideal.map (algebraMap R RK) (affPrime 𝔯) := hr
          rw [IsLocalization.mem_map_algebraMap_iff T₀ RK] at hr'
          rcases hr' with ⟨⟨u, t⟩, hut⟩
          have hu_eq : r * t.1 = u.1 := hιK_inj (by rw [map_mul]; exact hut)
          exact (hP_prime.mem_or_mem (by rw [hu_eq]; exact u.2)).resolve_right fun ht =>
            Set.disjoint_left.mp hdisj t.2 ht
        rw [hcomap_r] at hd'
        exact Set.disjoint_left.mp hdisj d.2 hd'
      · intro hy_PK
        have ha_PK : ιK a ∈ P_K := by
          change algebraMap R RK a ∈ P_K; rw [← had]; exact P_K.mul_mem_right _ hy_PK
        have ha_mem : a ∈ affPrime 𝔯 := by
          have hr' : algebraMap R RK a ∈ Ideal.map (algebraMap R RK) (affPrime 𝔯) := ha_PK
          rw [IsLocalization.mem_map_algebraMap_iff T₀ RK] at hr'
          rcases hr' with ⟨⟨u, t⟩, hut⟩
          have hu_eq : a * t.1 = u.1 := hιK_inj (by rw [map_mul]; exact hut)
          exact (hP_prime.mem_or_mem (by rw [hu_eq]; exact u.2)).resolve_right fun ht =>
            Set.disjoint_left.mp hdisj t.2 ht
        have ha0 : toF (algebraMap R RK a) = 0 := by
          rw [IsLocalization.lift_eq (M := T₀) hT₀_F]
          dsimp only [toF_R]
          rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr ha_mem, map_zero]
        have hmul0 : toF y * toF (algebraMap R RK d.1) = 0 := by
          rw [← map_mul, had, ha0]
        exact (mul_eq_zero.mp hmul0).resolve_right hd_unit.ne_zero
    -- Extract a nonzero polynomial `p : Polynomial K` killing `toF x`
    obtain ⟨pA, hpA_ne, hpA_eval⟩ := hf0.isAlgebraic.isAlgebraic (toF x)
    have hbot : Algebra.adjoin K (Set.range (xiAff 𝔯 ∘ f0)) = ⊥ := by
      rw [hf0_empty, Algebra.adjoin_empty]
    let eK_alg : Algebra.adjoin K (Set.range (xiAff 𝔯 ∘ f0)) ≃ₐ[K] K :=
      (Subalgebra.equivOfEq _ _ hbot).trans (Algebra.botEquiv K (FuncField 𝔯))
    let eK : Algebra.adjoin K (Set.range (xiAff 𝔯 ∘ f0)) →+* K := eK_alg.toRingHom
    have heK_inj : Function.Injective eK := eK_alg.injective
    let p : Polynomial K := pA.map eK
    have hp_ne : p ≠ 0 := fun h0 =>
      hpA_ne (Polynomial.map_injective eK heK_inj (by simpa [p] using h0))
    refine ⟨p, hp_ne, ?_⟩
    rw [← hker_toF, RingHom.mem_ker, Polynomial.aeval_def, Polynomial.hom_eval₂]
    have hcomp : toF.comp (algebraMap K RK) = baseFieldMap h𝔯 := RingHom.ext htoF_K
    rw [hcomp]
    have heq_eval : Polynomial.eval₂ (baseFieldMap h𝔯) (toF x) p = Polynomial.aeval (toF x) pA := by
      dsimp only [p]
      rw [Polynomial.eval₂_map, Polynomial.aeval_def]
      congr 1
      ext y
      change baseFieldMap h𝔯 (eK_alg y) = y.1
      have h1 : (eK_alg.symm (eK_alg y)).1 = y.1 := congr_arg Subtype.val (eK_alg.symm_apply_apply y)
      rw [← h1]
      rfl
    rw [heq_eval, hpA_eval]
  obtain ⟨p₁, hp₁_ne, hp₁_mem⟩ := halg_r (Φ.symm (Polynomial.C (MvPolynomial.X (1 : Fin 2))))
  obtain ⟨p₂, hp₂_ne, hp₂_mem⟩ := halg_r (Φ.symm (Polynomial.C (MvPolynomial.X (0 : Fin 2))))
  -- Power-membership helper from `hrad`!
  have hprim : ∀ u : B, u ∈ 𝔪 →
      ∃ (N : ℕ) (s : 𝔪.primeCompl) (a' d' : B), s.1 * u ^ N = a' * π GK + d' * π QK := by
    intro u hu
    obtain ⟨x, rfl⟩ := hπ_surj u
    have hx_PK : x ∈ P_K := by rw [← hcomap_𝔪]; exact hu
    let xA : A := eLoc.symm (algebraMap RK AK x)
    have hxA_max : xA ∈ IsLocalRing.maximalIdeal A := by
      have h1 : algebraMap RK AK x ∈ IsLocalRing.maximalIdeal AK := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        exact Ideal.mem_map_of_mem _ hx_PK
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h1 ⊢
      intro huA
      exact h1 (by simpa [xA] using huA.map eLoc.toRingHom)
    rw [← hrad, Ideal.mem_radical_iff] at hxA_max
    obtain ⟨N, hN⟩ := hxA_max
    -- Map `xA ^ N ∈ I ⊔ Ideal.span {q₁}` into `B𝔪` via `ψ ∘ eLoc`!
    have hmap_I : Ideal.map (ψ.comp eLoc.toRingHom) (I ⊔ Ideal.span {q₁}) ≤
        Ideal.span {algebraMap B B𝔪 (π GK), algebraMap B B𝔪 (π QK)} := by
      rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, Ideal.map_map]
      refine sup_le ?_ ?_
      · rw [Ideal.map_span]
        refine Ideal.span_le.mpr ?_
        rintro _ ⟨r, hr, rfl⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
        rcases hr with rfl | rfl
        · have h0 : (ψ.comp eLoc.toRingHom) (algebraMap R A (dehomogR R₀ F)) = 0 := by
            change ψ (eLoc (algebraMap R A (dehomogR R₀ F))) = 0
            rw [heLoc, hψ_alg]
            have hπF : π FK = 0 := by rw [← RingHom.mem_ker, hker_π]; exact Ideal.subset_span rfl
            change algebraMap B B𝔪 (π FK) = 0
            rw [hπF, map_zero]
          change (ψ.comp eLoc.toRingHom) (algebraMap R A (dehomogR R₀ F)) ∈ _
          rw [h0]; exact Ideal.zero_mem _
        · change ψ (eLoc (algebraMap R A (dehomogR R₀ Q₂))) ∈ _
          rw [heLoc, hψ_alg]
          exact Ideal.subset_span (Set.mem_insert _ _)
      · rw [Ideal.span_singleton_le_iff_mem]
        change ψ (eLoc (algebraMap R A (dehomogR R₀ Q₁))) ∈ _
        rw [heLoc, hψ_alg]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hmem_B𝔪 : algebraMap B B𝔪 (π x ^ N) ∈
        Ideal.span {algebraMap B B𝔪 (π GK), algebraMap B B𝔪 (π QK)} := by
      have h1 : (ψ.comp eLoc.toRingHom) (xA ^ N) ∈
          Ideal.span {algebraMap B B𝔪 (π GK), algebraMap B B𝔪 (π QK)} :=
        hmap_I (Ideal.mem_map_of_mem _ hN)
      have h2 : (ψ.comp eLoc.toRingHom) (xA ^ N) = algebraMap B B𝔪 (π x ^ N) := by
        rw [map_pow, map_pow, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          eLoc.apply_symm_apply, hψ_alg]
      rwa [h2] at h1
    rw [Ideal.mem_span_pair] at hmem_B𝔪
    rcases hmem_B𝔪 with ⟨y₁, y₂, hy⟩
    obtain ⟨⟨a₁, s₁⟩, hy₁⟩ := IsLocalization.mk'_surjective 𝔪.primeCompl y₁
    obtain ⟨⟨a₂, s₂⟩, hy₂⟩ := IsLocalization.mk'_surjective 𝔪.primeCompl y₂
    dsimp only at hy₁ hy₂; subst hy₁; subst hy₂
    have hB_dom : IsDomain B := by
      have hFp : Prime Fpoly := UniqueFactorizationMonoid.irreducible_iff_prime.mp hFpoly_irr
      have : (Ideal.span ({Fpoly} : Set (Polynomial (MvPolynomial (Fin 2) K)))).IsPrime :=
        (Ideal.span_singleton_prime hFpoly_irr.ne_zero).mpr hFp
      exact Ideal.Quotient.isDomain (Ideal.span {Fpoly})
    have hB_inj : Function.Injective (algebraMap B B𝔪) :=
      IsLocalization.injective B𝔪 (Ideal.primeCompl_le_nonZeroDivisors 𝔪)
    refine ⟨N, s₁ * s₂, s₂.1 * a₁, s₁.1 * a₂, hB_inj ?_⟩
    rw [map_mul, map_add, map_mul, map_mul, map_mul, map_mul, ← hy]
    change algebraMap B B𝔪 (s₁.1 * s₂.1) * _ = _
    rw [map_mul]
    calc algebraMap B B𝔪 s₁.1 * algebraMap B B𝔪 s₂.1 *
          (IsLocalization.mk' B𝔪 a₁ s₁ * algebraMap B B𝔪 (π GK) +
           IsLocalization.mk' B𝔪 a₂ s₂ * algebraMap B B𝔪 (π QK))
        = algebraMap B B𝔪 s₂.1 * (algebraMap B B𝔪 s₁.1 * IsLocalization.mk' B𝔪 a₁ s₁) * algebraMap B B𝔪 (π GK) +
          algebraMap B B𝔪 s₁.1 * (algebraMap B B𝔪 s₂.1 * IsLocalization.mk' B𝔪 a₂ s₂) * algebraMap B B𝔪 (π QK) := by ring
      _ = algebraMap B B𝔪 s₂.1 * algebraMap B B𝔪 a₁ * algebraMap B B𝔪 (π GK) +
          algebraMap B B𝔪 s₁.1 * algebraMap B B𝔪 a₂ * algebraMap B B𝔪 (π QK) := by
            rw [IsLocalization.mk'_spec' B𝔪 a₁ s₁, IsLocalization.mk'_spec' B𝔪 a₂ s₂]
  have hπ_p : ∀ (i : Fin 2) (p : Polynomial K),
      π (Polynomial.aeval (Φ.symm (Polynomial.C (MvPolynomial.X i))) p) =
        AdjoinRoot.of Fpoly (Polynomial.aeval (MvPolynomial.X i) p) := by
    intro i p
    change AdjoinRoot.mk Fpoly (Φ (Polynomial.aeval (Φ.symm (Polynomial.C (MvPolynomial.X i))) p)) = _
    rw [Polynomial.aeval_algHom_apply, Φ.apply_symm_apply]
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
    | monomial n k =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, map_mul, map_pow, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, map_mul, map_pow]
      rfl
  have hreg_B : Function.Injective (fun z : B𝔪 ⧸ Ideal.span {algebraMap B B𝔪 (π GK)} =>
      algebraMap B B𝔪 (π QK) • z) :=
    isSMulRegular_of_monic_domain_quot hFpoly_mon hFpoly_irr hFpoly_deg1 𝔪 hG_ne hp₁_ne hp₂_ne
      (hprim _ (by rw [← hπ_p 1 p₁]; exact Ideal.mem_map_of_mem π hp₁_mem))
      (hprim _ (by rw [← hπ_p 0 p₂]; exact Ideal.mem_map_of_mem π hp₂_mem))
  have hB_dom : IsDomain B := by
    have hFp : Prime Fpoly := UniqueFactorizationMonoid.irreducible_iff_prime.mp hFpoly_irr
    have : (Ideal.span ({Fpoly} : Set (Polynomial (MvPolynomial (Fin 2) K)))).IsPrime :=
      (Ideal.span_singleton_prime hFpoly_irr.ne_zero).mpr hFp
    exact Ideal.Quotient.isDomain (Ideal.span {Fpoly})
  have hI_eq_map : Ideal.map eLoc.toRingHom I = Ideal.map (algebraMap RK AK) (Ideal.span {FK, GK}) := by
    dsimp only [I]
    rw [Ideal.map_map, Ideal.map_span, Ideal.map_span, Set.image_pair, Set.image_pair]
    congr 1; ext y
    change y = eLoc (algebraMap R A (dehomogR R₀ F)) ∨ y = eLoc (algebraMap R A (dehomogR R₀ Q₂)) ↔ _
    rw [heLoc (dehomogR R₀ F), heLoc (dehomogR R₀ Q₂)]
    rfl
  exact regular_of_loc_quot_transfer P_K π hπ_surj FK GK QK hker_π 𝔪 rfl eLoc ψ hψ_alg I q₁
    hI_eq_map (heLoc (dehomogR R₀ Q₁)) hreg_B

end RegularElementDim0

section Dim0TripleLength

/-- Transporting `Module.length R₁ (R₁ ⧸ J₁)` along a ring isomorphism `e : R₁ ≃+* R₂`. -/
private lemma length_quot_eq_of_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂) (J₁ : Ideal R₁) :
    Module.length R₁ (R₁ ⧸ J₁) = Module.length R₂ (R₂ ⧸ Ideal.map e.toRingHom J₁) := by
  rw [Module.length_quotient, Module.length_quotient, ← WithBot.coe_inj,
    Order.coheight_eq_krullDim_Ici, Order.coheight_eq_krullDim_Ici]
  have hcomap_map : Ideal.comap e.toRingHom (Ideal.map e.toRingHom J₁) = J₁ :=
    Ideal.comap_map_of_bijective e.toRingHom e.bijective
  let eOrd : Set.Ici J₁ ≃o Set.Ici (Ideal.map e.toRingHom J₁) :=
    { toFun := fun I => ⟨Ideal.map e.toRingHom I.1, Ideal.map_mono I.2⟩
      invFun := fun J => ⟨Ideal.comap e.toRingHom J.1,
        Ideal.le_comap_map.trans (Ideal.comap_mono J.2)⟩
      left_inv := fun I => Subtype.ext (Ideal.comap_map_of_bijective _ e.bijective)
      right_inv := fun J => Subtype.ext (Ideal.map_comap_of_surjective _ e.surjective J.1)
      map_rel_iff' := by
        intro I₁ I₂
        change Ideal.map e.toRingHom I₁.1 ≤ Ideal.map e.toRingHom I₂.1 ↔ I₁.1 ≤ I₂.1
        constructor
        · intro h x hx
          have hx' : e x ∈ Ideal.map e.toRingHom I₂.1 := h (Ideal.mem_map_of_mem _ hx)
          rw [← Ideal.comap_map_of_bijective (I := I₂.1) e.toRingHom e.bijective]
          exact hx'
        · exact Ideal.map_mono }
  exact Order.krullDim_eq_of_orderIso eOrd

/-- Two-step localization at nested primes `P ≤ Q`: `(R_Q)_{P R_Q} ≃+* R_P`. -/
private noncomputable def locAtPrimeNestedEquiv {R : Type*} [CommRing R]
    (P Q : Ideal R) [P.IsPrime] [Q.IsPrime] (hPQ : P ≤ Q)
    (P_Q : Ideal (Localization.AtPrime Q)) [P_Q.IsPrime]
    (hPQ_eq : P_Q = Ideal.map (algebraMap R (Localization.AtPrime Q)) P) :
    Σ' (e : Localization.AtPrime P ≃+* Localization.AtPrime P_Q),
      ∀ r : R, e (algebraMap R (Localization.AtPrime P) r) =
        algebraMap (Localization.AtPrime Q) (Localization.AtPrime P_Q)
          (algebraMap R (Localization.AtPrime Q) r) := by
  let A_Q := Localization.AtPrime Q
  let A_P := Localization.AtPrime P
  let A_PQ := Localization.AtPrime P_Q
  have hdisj : Disjoint (Q.primeCompl : Set R) (P : Set R) :=
    Set.disjoint_left.mpr fun _ hx hmem => hx (hPQ hmem)
  have hcomap : Ideal.comap (algebraMap R A_Q) P_Q = P := by
    rw [hPQ_eq]
    apply le_antisymm _ Ideal.le_comap_map
    intro r hr
    change algebraMap R A_Q r ∈ Ideal.map (algebraMap R A_Q) P at hr
    rw [IsLocalization.mem_map_algebraMap_iff Q.primeCompl A_Q] at hr
    rcases hr with ⟨⟨a, s⟩, has⟩
    rw [← map_mul] at has
    obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists Q.primeCompl A_Q).mp has
    have hmem : t.1 * (r * s.1) ∈ P := by
      rw [ht]
      exact P.mul_mem_left t.1 a.2
    have hts : t.1 * s.1 ∉ P := fun h => by
      rcases (inferInstance : P.IsPrime).mem_or_mem h with ht' | hs'
      · exact t.2 (hPQ ht')
      · exact s.2 (hPQ hs')
    have hmem' : (t.1 * s.1) * r ∈ P := by
      have : (t.1 * s.1) * r = t.1 * (r * s.1) := by ring
      rwa [this]
    exact ((inferInstance : P.IsPrime).mem_or_mem hmem').resolve_left hts
  have hfwd_unit : ∀ s : P.primeCompl,
      IsUnit (((algebraMap A_Q A_PQ).comp (algebraMap R A_Q)) s.1) := fun s =>
    IsLocalization.map_units (M := P_Q.primeCompl) A_PQ
      ⟨algebraMap R A_Q s.1, fun hmem => by
        have h1 : s.1 ∈ Ideal.comap (algebraMap R A_Q) P_Q := hmem
        rw [hcomap] at h1; exact s.2 h1⟩
  let fwd : A_P →+* A_PQ := IsLocalization.lift (M := P.primeCompl) hfwd_unit
  have hQ_unit : ∀ s : Q.primeCompl, IsUnit (algebraMap R A_P s.1) := fun s =>
    IsLocalization.map_units (M := P.primeCompl) A_P ⟨s.1, fun h => s.2 (hPQ h)⟩
  let gQ : A_Q →+* A_P := IsLocalization.lift (M := Q.primeCompl) hQ_unit
  have hgQ_alg : ∀ r : R, gQ (algebraMap R A_Q r) = algebraMap R A_P r :=
    fun r => IsLocalization.lift_eq hQ_unit r
  have hbwd_unit : ∀ s : P_Q.primeCompl, IsUnit (gQ s.1) := fun s => by
    obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.surj Q.primeCompl s.1
    have ha_not : a ∉ P := fun ha => by
      have hmul : s.1 * algebraMap R A_Q t.1 ∈ P_Q := by
        rw [hat, hPQ_eq]; exact Ideal.mem_map_of_mem _ ha
      rcases (inferInstance : P_Q.IsPrime).mem_or_mem hmul with hs | ht
      · exact s.2 hs
      · have ht' : t.1 ∈ Ideal.comap (algebraMap R A_Q) P_Q := ht
        rw [hcomap] at ht'; exact t.2 (hPQ ht')
    have hmul : gQ s.1 * algebraMap R A_P t.1 = algebraMap R A_P a := by
      rw [← hgQ_alg t.1, ← map_mul, hat, hgQ_alg a]
    exact isUnit_of_mul_isUnit_left (hmul.symm ▸ IsLocalization.map_units (M := P.primeCompl) A_P ⟨a, ha_not⟩)
  let bwd : A_PQ →+* A_P := IsLocalization.lift (M := P_Q.primeCompl) hbwd_unit
  have hbf : bwd.comp fwd = RingHom.id A_P := by
    apply IsLocalization.ringHom_ext P.primeCompl
    refine RingHom.ext fun r => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply, fwd, bwd]
    rw [IsLocalization.lift_eq, RingHom.comp_apply, IsLocalization.lift_eq, hgQ_alg]
  have hfb : fwd.comp bwd = RingHom.id A_PQ := by
    apply IsLocalization.ringHom_ext P_Q.primeCompl
    apply IsLocalization.ringHom_ext Q.primeCompl
    refine RingHom.ext fun r => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply, fwd, bwd]
    rw [IsLocalization.lift_eq, hgQ_alg, IsLocalization.lift_eq, RingHom.comp_apply]
  refine ⟨RingEquiv.ofRingHom fwd bwd hfb hbf, fun r => ?_⟩
  change fwd (algebraMap R A_P r) = _
  exact IsLocalization.lift_eq hfwd_unit r

/-- Helper avoiding nested `Localization` typeclass depth in `HasQuotient`. -/
private noncomputable def locQuotLength {A : Type*} [CommRing A]
    (P : Ideal A) [P.IsPrime] (I : Ideal A) : ENat :=
  Module.length (Localization.AtPrime P)
    (Localization.AtPrime P ⧸ Ideal.map (algebraMap A (Localization.AtPrime P)) I)

/-- Dimension-0 triple-intersection length bound: for `𝔭 = ⟨F⟩` of dim `2`, `Q₂ ∉ 𝔭`,
resultant factorization `resultant 𝔭 Q₂ = C a * H_lead * ∏_j (chowForm 𝔮_j)^{e_j}`,
dim-0 prime `𝔯 ≥ 𝔭` containing `Q₂, Q₁` with `Q₁ ∉ 𝔮_j` whenever `𝔮_j ≤ 𝔯`, the local
length `ℓ₀(𝔯) = length(A_𝔯 / ⟨F, Q₂, Q₁⟩)` is finite and satisfies
`ℓ₀(𝔯) * chowDeg(𝔯) ≤ (∑_{𝔮_j ≤ 𝔯} e_j * chowDeg(𝔮_j)) * deg(Q₁)`. -/
theorem length_dim0_triple_le
    {R₀ : Type u} [CommRing R₀] [IsDomain R₀] [IsPrincipalIdealRing R₀] [CharZero R₀]
    {𝔭 𝔯 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) (hdim_p : HasDim h𝔭 2)
    (h𝔯 : AdmissiblePrime 𝔯) (hdim_r : HasDim h𝔯 0) (hpr : 𝔭 ≤ 𝔯)
    {dF D₂ D₁ : ℕ} {F Q₂ Q₁ : MvPolynomial (Fin 4) R₀}
    (hF_ne : F ≠ 0) (hF_hom : F.IsHomogeneous dF) (h𝔭_eq : 𝔭 = Ideal.span {F})
    (hQ₂_hom : Q₂.IsHomogeneous D₂) (hQ₂_not_p : Q₂ ∉ 𝔭) (hQ₂_r : Q₂ ∈ 𝔯)
    {a : R₀} {H_lead : R1 R₀ 2} {n₁ : ℕ}
    {𝔮 : Fin n₁ → Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔮 : ∀ j, AdmissiblePrime (𝔮 j))
    (hdim_q : ∀ j, HasDim (h𝔮 j) 1)
    {e : Fin n₁ → ℕ}
    (ha0 : a ≠ 0) (hH0 : H_lead ≠ 0)
    (hHindep : ∀ k : Fin 2, ∀ u ∈ H_lead.support, u (k, 0) = 0)
    (hq_inj : Function.Injective 𝔮)
    (hq_prop : ∀ j, 𝔭 ≤ 𝔮 j ∧ Q₂ ∈ 𝔮 j ∧ 1 ≤ e j)
    (hR_eq : resultant h𝔭 hdim_p hQ₂_hom =
      MvPolynomial.C a * H_lead * ∏ j : Fin n₁, (chowForm (h𝔮 j) (hdim_q j)) ^ (e j))
    (hQ₁_hom : Q₁.IsHomogeneous D₁) (hQ₁_r : Q₁ ∈ 𝔯)
    (hQ₁_not_q : ∀ j : Fin n₁, 𝔮 j ≤ 𝔯 → Q₁ ∉ 𝔮 j) :
    haveI : (affPrime 𝔯).IsPrime := affPrime_isPrime h𝔯
    let A := Localization.AtPrime (affPrime 𝔯)
    let I := Ideal.map (algebraMap (MvPolynomial (Fin 3) R₀) A)
      (Ideal.span {dehomogR R₀ F, dehomogR R₀ Q₂})
    let q₁ := algebraMap (MvPolynomial (Fin 3) R₀) A (dehomogR R₀ Q₁)
    ∃ ℓ₀ : ℕ,
      Module.length A (A ⧸ (I ⊔ Ideal.span {q₁})) = (ℓ₀ : ENat) ∧
      ℓ₀ * chowDeg h𝔯 hdim_r ≤
        (∑ j : Fin n₁, e j * chowDeg (h𝔮 j) (hdim_q j)) * D₁ := by
  classical
  have hP_prime : (affPrime 𝔯).IsPrime := affPrime_isPrime h𝔯
  let R := MvPolynomial (Fin 3) R₀
  let A := Localization.AtPrime (affPrime 𝔯)
  have : IsNoetherianRing R := inferInstance
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing (affPrime 𝔯).primeCompl A inferInstance
  let I : Ideal A := Ideal.map (algebraMap R A) (Ideal.span {dehomogR R₀ F, dehomogR R₀ Q₂})
  let q₁ : A := algebraMap R A (dehomogR R₀ Q₁)
  let J_r : Finset (Fin n₁) := Finset.univ.filter (fun j : Fin n₁ => 𝔮 j ≤ 𝔯)
  let P_map : Fin n₁ → Ideal A := fun j => Ideal.map (algebraMap R A) (affPrime (𝔮 j))
  let S : Finset (Ideal A) := J_r.image P_map
  have hP_map_prime : ∀ j ∈ J_r, (P_map j).IsPrime := fun j hj => by
    have hj_le : 𝔮 j ≤ 𝔯 := (Finset.mem_filter.mp hj).2
    have hdisj : Disjoint ((affPrime 𝔯).primeCompl : Set R) (affPrime (𝔮 j) : Set R) :=
      Set.disjoint_left.mpr fun _ hx hmem => hx (Ideal.map_mono hj_le hmem)
    exact IsLocalization.isPrime_of_isPrime_disjoint (affPrime 𝔯).primeCompl A
      (affPrime (𝔮 j)) (affPrime_isPrime (h𝔮 j)) hdisj
  have hS_prime : ∀ P ∈ S, P.IsPrime := by
    intro P hP
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hP
    exact hP_map_prime j hj
  have hP_map_comap : ∀ j ∈ J_r, Ideal.comap (algebraMap R A) (P_map j) = affPrime (𝔮 j) := by
    intro j hj
    have hj_le : 𝔮 j ≤ 𝔯 := (Finset.mem_filter.mp hj).2
    have haff_le : affPrime (𝔮 j) ≤ affPrime 𝔯 := Ideal.map_mono hj_le
    apply le_antisymm _ Ideal.le_comap_map
    intro r hr
    change algebraMap R A r ∈ Ideal.map (algebraMap R A) (affPrime (𝔮 j)) at hr
    rw [IsLocalization.mem_map_algebraMap_iff (affPrime 𝔯).primeCompl A] at hr
    rcases hr with ⟨⟨u, s⟩, hus⟩
    rw [← map_mul] at hus
    obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists (affPrime 𝔯).primeCompl A).mp hus
    have hmem : (t.1 * s.1) * r ∈ affPrime (𝔮 j) := by
      have heq : (t.1 * s.1) * r = t.1 * (s.1 * r) := by ring
      rw [heq, mul_comm s.1 r, ht]
      exact (affPrime (𝔮 j)).mul_mem_left t.1 u.2
    exact ((affPrime_isPrime (h𝔮 j)).mem_or_mem hmem).resolve_left fun hts => by
      rcases (affPrime_isPrime (h𝔮 j)).mem_or_mem hts with ht' | hs'
      · exact t.2 (haff_le ht')
      · exact s.2 (haff_le hs')
  have hP_map_inj : Set.InjOn P_map (J_r : Set (Fin n₁)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have haff : affPrime (𝔮 j₁) = affPrime (𝔮 j₂) := by
      rw [← hP_map_comap j₁ hj₁, ← hP_map_comap j₂ hj₂, heq]
    have hqeq : 𝔮 j₁ = 𝔮 j₂ := by
      rw [← homogLift_affPrime (h𝔮 j₁), ← homogLift_affPrime (h𝔮 j₂), haff]
    exact hq_inj hqeq
  have hfact := chowForm_dvd_and_exp_of_factorization ha0 hH0 hHindep h𝔮 hdim_q hq_inj e
  -- Prime classification for every prime `P ≥ I` in `A`!
  have hcover : ∀ P : Ideal A, P.IsPrime → I ≤ P →
      (q₁ ∈ P → P.IsMaximal) ∧ (q₁ ∉ P → P ∈ S) := by
    intro P hPp hIP
    let P_R : Ideal R := Ideal.comap (algebraMap R A) P
    have hPR_prime : P_R.IsPrime := Ideal.IsPrime.comap (algebraMap R A)
    have hP_le_max : P ≤ IsLocalRing.maximalIdeal A := IsLocalRing.le_maximalIdeal hPp.ne_top
    have hPR_le : P_R ≤ affPrime 𝔯 := by
      intro r hr
      by_contra hnot
      have hu : IsUnit (algebraMap R A r) :=
        IsLocalization.map_units (M := (affPrime 𝔯).primeCompl) A ⟨r, hnot⟩
      exact hPp.ne_top (Ideal.eq_top_of_isUnit_mem P hr hu)
    have hP_eq_map : Ideal.map (algebraMap R A) P_R = P := by
      apply le_antisymm Ideal.map_comap_le
      intro x hx
      obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective (affPrime 𝔯).primeCompl x
      dsimp only at hrs
      have hr_in : r ∈ P_R := by
        change algebraMap R A r ∈ P
        rw [← IsLocalization.mk'_spec' A r s, hrs]
        exact P.mul_mem_left _ hx
      obtain ⟨u, hu⟩ := IsLocalization.map_units (M := (affPrime 𝔯).primeCompl) A s
      have hx_eq : x = (u⁻¹ : Aˣ).1 * algebraMap R A r := by
        rw [← hrs, ← IsLocalization.mk'_spec' A r s, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
      rw [hx_eq]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hr_in)
    let 𝔓 : Ideal (MvPolynomial (Fin 4) R₀) := homogLift P_R
    have h𝔓 : AdmissiblePrime 𝔓 := homogLift_admissible h𝔯 hPR_prime hPR_le
    have h𝔓_aff : affPrime 𝔓 = P_R := affPrime_homogLift P_R
    have h𝔓_le_r : 𝔓 ≤ 𝔯 := homogLift_le h𝔯 hPR_le
    have hF_in_PR : dehomogR R₀ F ∈ P_R :=
      hIP (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert _ _)))
    have hQ2_in_PR : dehomogR R₀ Q₂ ∈ P_R :=
      hIP (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    have hF_in_P : F ∈ 𝔓 := (mem_affPrime_iff_of_isHomogeneous h𝔓 hF_hom).mp (h𝔓_aff.symm ▸ hF_in_PR)
    have hQ2_in_P : Q₂ ∈ 𝔓 := (mem_affPrime_iff_of_isHomogeneous h𝔓 hQ₂_hom).mp (h𝔓_aff.symm ▸ hQ2_in_PR)
    have hp_le_P : 𝔭 ≤ 𝔓 := by rw [h𝔭_eq, Ideal.span_singleton_le_iff_mem]; exact hF_in_P
    obtain ⟨k, _, hdim_P⟩ := exists_hasDim h𝔓
    have hk_lt : k < 2 := hasDim_lt_of_lt h𝔭 h𝔓 hp_le_P hQ₂_hom hQ2_in_P hQ₂_not_p hdim_p hdim_P
    have hcases : P = IsLocalRing.maximalIdeal A ∨ (P ∈ S ∧ q₁ ∉ P) := by
      interval_cases k
      · left
        have hP_eq_r : 𝔓 = 𝔯 := by
          apply le_antisymm h𝔓_le_r
          intro H hH
          rw [← MvPolynomial.sum_homogeneousComponent H]
          refine 𝔓.sum_mem fun d _ => ?_
          by_contra hnot
          have hlt0 : 0 < 0 := hasDim_lt_of_lt h𝔓 h𝔯 h𝔓_le_r
            (MvPolynomial.homogeneousComponent_isHomogeneous d H) (h𝔯.isHomog H hH d) hnot hdim_P hdim_r
          omega
        rw [← hP_eq_map, ← h𝔓_aff, hP_eq_r, Localization.AtPrime.map_eq_maximalIdeal]
      · right
        have hdvd : chowForm h𝔓 hdim_P ∣ resultant h𝔭 hdim_p hQ₂_hom :=
          chowForm_dvd_resultant_of_mem h𝔭 h𝔓 hp_le_P hdim_p hdim_P hQ₂_hom hQ₂_not_p hQ2_in_P
        rw [hR_eq] at hdvd
        obtain ⟨j, hj_eq⟩ := hfact.1 h𝔓 hdim_P hdvd
        have hj_le : 𝔮 j ≤ 𝔯 := hj_eq ▸ h𝔓_le_r
        have hj_mem : j ∈ J_r := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_le⟩
        have hP_eq_j : P = P_map j := by
          rw [← hP_eq_map, ← h𝔓_aff, hj_eq]
        refine ⟨hP_eq_j ▸ Finset.mem_image_of_mem P_map hj_mem, fun hq1 => ?_⟩
        have hq1_PR : dehomogR R₀ Q₁ ∈ affPrime (𝔮 j) := by
          rw [← hP_map_comap j hj_mem, ← hP_eq_j]; exact hq1
        exact hQ₁_not_q j hj_le ((mem_affPrime_iff_of_isHomogeneous (h𝔮 j) hQ₁_hom).mp hq1_PR)
    rcases hcases with rfl | ⟨hPS, hq1_not⟩
    · exact ⟨fun _ => IsLocalRing.maximalIdeal.isMaximal A, fun hnot => by
        exfalso; apply hnot
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hQ₁_r)⟩
    · exact ⟨fun hq1 => (hq1_not hq1).elim, fun _ => hPS⟩
  -- Deduce `(I ⊔ Ideal.span {q₁}).radical = maximalIdeal A` and `q₁`-regularity on `A ⧸ I`!
  have hrad : (I ⊔ Ideal.span {q₁}).radical = IsLocalRing.maximalIdeal A := by
    rw [Ideal.radical_eq_sInf]
    apply le_antisymm
    · refine sInf_le ⟨sup_le ?_ ?_, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩
      · rw [← Localization.AtPrime.map_eq_maximalIdeal]
        refine Ideal.map_mono (Ideal.span_le.mpr ?_)
        rintro _ (rfl | rfl)
        · exact Ideal.mem_map_of_mem _ (hpr (by rw [h𝔭_eq]; exact Ideal.subset_span rfl))
        · exact Ideal.mem_map_of_mem _ hQ₂_r
      · rw [Ideal.span_singleton_le_iff_mem, ← Localization.AtPrime.map_eq_maximalIdeal]
        exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hQ₁_r)
    · refine le_sInf fun P ⟨hsup, hPp⟩ => ?_
      have hmax : P.IsMaximal :=
        (hcover P hPp (le_sup_left.trans hsup)).1
          ((Ideal.span_singleton_le_iff_mem P).mp (le_sup_right.trans hsup))
      exact le_of_eq (IsLocalRing.eq_maximalIdeal hmax).symm
  have hreg : Function.Injective (fun z : A ⧸ I => q₁ • z) :=
    isSMulRegular_dim0_triple h𝔭 h𝔯 hpr hdim_r hF_ne hF_hom h𝔭_eq hQ₂_hom hQ₂_not_p hQ₂_r hQ₁_r hrad
  -- Apply `PrimeFiltration.length_quot_smul_le_sum_primes`!
  have hfilt := length_quot_smul_le_sum_primes I q₁ hreg S hS_prime hcover
  -- Bound each summand `(e j : ENat) * (c_j : ENat)` using `ResultantLength.length_quot_le_resultant_exp`!
  have hterm_bound : ∀ j (hj : j ∈ J_r),
      ∃ c_j : ℕ,
        (have : (P_map j).IsPrime := hP_map_prime j hj;
          locQuotLength (P_map j) I) *
          Module.length A (A ⧸ (P_map j ⊔ Ideal.span {q₁})) ≤ ((e j * c_j : ℕ) : ENat) ∧
        c_j * chowDeg h𝔯 hdim_r ≤ chowDeg (h𝔮 j) (hdim_q j) * D₁ := by
    intro j hj
    have hj_le : 𝔮 j ≤ 𝔯 := (Finset.mem_filter.mp hj).2
    have : (P_map j).IsPrime := hP_map_prime j hj
    have : (affPrime (𝔮 j)).IsPrime := affPrime_isPrime (h𝔮 j)
    -- Factor 1: `length(A_{P_map j} / I A_{P_map j}) ≤ e j`
    have hlen1 : locQuotLength (P_map j) I ≤ (e j : ENat) := by
      obtain ⟨eNested, heNested⟩ :=
        locAtPrimeNestedEquiv (affPrime (𝔮 j)) (affPrime 𝔯) (Ideal.map_mono hj_le) (P_map j) rfl
      have hI_eq : Ideal.map eNested.toRingHom
            (Ideal.map (algebraMap R (Localization.AtPrime (affPrime (𝔮 j))))
              (affPrime 𝔭 ⊔ Ideal.span {dehomogR R₀ Q₂})) =
          Ideal.map (algebraMap A (Localization.AtPrime (P_map j))) I := by
        have haff_p : affPrime 𝔭 = Ideal.span {dehomogR R₀ F} := by
          rw [affPrime, h𝔭_eq, Ideal.map_span, Set.image_singleton]; rfl
        have hpair : affPrime 𝔭 ⊔ Ideal.span {dehomogR R₀ Q₂} =
            Ideal.span {dehomogR R₀ F, dehomogR R₀ Q₂} := by
          rw [haff_p, ← Ideal.span_union, Set.singleton_union]
        rw [hpair, Ideal.map_map, Ideal.map_map, Ideal.map_span, Ideal.map_span,
          Set.image_pair, Set.image_pair]
        congr 1; ext y
        change y = eNested (algebraMap R (Localization.AtPrime (affPrime (𝔮 j))) (dehomogR R₀ F)) ∨
          y = eNested (algebraMap R (Localization.AtPrime (affPrime (𝔮 j))) (dehomogR R₀ Q₂)) ↔ _
        rw [heNested (dehomogR R₀ F), heNested (dehomogR R₀ Q₂)]; rfl
      have hlen_eq : Module.length (Localization.AtPrime (affPrime (𝔮 j)))
            (Localization.AtPrime (affPrime (𝔮 j)) ⧸
              Ideal.map (algebraMap R (Localization.AtPrime (affPrime (𝔮 j))))
                (affPrime 𝔭 ⊔ Ideal.span {dehomogR R₀ Q₂})) =
          locQuotLength (P_map j) I := by
        dsimp only [locQuotLength]
        rw [← hI_eq]
        exact length_quot_eq_of_ringEquiv eNested _
      rw [← hlen_eq]
      exact length_quot_le_resultant_exp h𝔭 (h𝔮 j) (hq_prop j).1 hdim_p (hdim_q j) hQ₂_hom hQ₂_not_p
        (hR_eq.symm ▸ hfact.2 j)
    -- Factor 2: `length(A / (P_map j ⊔ ⟨q₁⟩)) ≤ c_j` with `c_j * chowDeg(𝔯) ≤ chowDeg(𝔮 j) * D₁`
    obtain ⟨a', H', n', 𝔯', h𝔯', hdim_r', c', ha'0, hH'0, hH'indep, hr'_inj, _, hR'_eq, hbez'⟩ :=
      resultant_factorization (h𝔮 j) (hdim_q j) hQ₁_hom (hQ₁_not_q j hj_le)
    have hfact' := chowForm_dvd_and_exp_of_factorization ha'0 hH'0 hH'indep h𝔯' hdim_r' hr'_inj c'
    have hdvd_r : chowForm h𝔯 hdim_r ∣ resultant (h𝔮 j) (hdim_q j) hQ₁_hom :=
      chowForm_dvd_resultant_of_mem (h𝔮 j) h𝔯 hj_le (hdim_q j) hdim_r hQ₁_hom (hQ₁_not_q j hj_le) hQ₁_r
    obtain ⟨l₀, hl₀_eq⟩ := hfact'.1 h𝔯 hdim_r (hR'_eq ▸ hdvd_r)
    have hndvd_r : ¬ (chowForm h𝔯 hdim_r ^ (c' l₀ + 1) ∣ resultant (h𝔮 j) (hdim_q j) hQ₁_hom) := by
      have h1 := hfact'.2 l₀
      rw [← hR'_eq] at h1
      intro hpow
      apply h1
      have hassoc : Associated (chowForm (h𝔯' l₀) (hdim_r' l₀)) (chowForm h𝔯 hdim_r) :=
        (chowForm_associated_iff_eq (h𝔯' l₀) h𝔯 (hdim_r' l₀) hdim_r).mpr hl₀_eq.symm
      rcases hassoc with ⟨u, hu⟩
      rcases hpow with ⟨w, hw⟩
      refine ⟨(u : R1 R₀ 1) ^ (c' l₀ + 1) * w, ?_⟩
      rw [hw, ← hu, mul_pow]; ring
    have hlen2 : Module.length A (A ⧸ (P_map j ⊔ Ideal.span {q₁})) ≤ (c' l₀ : ENat) := by
      have hsup_eq : P_map j ⊔ Ideal.span {q₁} =
          Ideal.map (algebraMap R A) (affPrime (𝔮 j) ⊔ Ideal.span {dehomogR R₀ Q₁}) := by
        rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
      rw [hsup_eq]
      exact length_quot_le_resultant_exp (h𝔮 j) h𝔯 hj_le (hdim_q j) hdim_r hQ₁_hom
        (hQ₁_not_q j hj_le) hndvd_r
    have hc_bez : c' l₀ * chowDeg h𝔯 hdim_r ≤ chowDeg (h𝔮 j) (hdim_q j) * D₁ := by
      have hdeg_eq : chowDeg h𝔯 hdim_r = chowDeg (h𝔯' l₀) (hdim_r' l₀) := by
        have hassoc : Associated (chowForm h𝔯 hdim_r) (chowForm (h𝔯' l₀) (hdim_r' l₀)) :=
          (chowForm_associated_iff_eq h𝔯 (h𝔯' l₀) hdim_r (hdim_r' l₀)).mpr hl₀_eq
        rcases hassoc with ⟨u, hu⟩
        obtain ⟨u₀, hu₀, hu_eq⟩ := mvPoly_eq_C_of_isUnit u.isUnit
        have hhom1 := chowForm_isWeightedHomogeneous h𝔯 hdim_r (0 : Fin 1)
        have hhom2 := chowForm_isWeightedHomogeneous (h𝔯' l₀) (hdim_r' l₀) (0 : Fin 1)
        have hhom_u : (chowForm h𝔯 hdim_r * (u : R1 R₀ 1)).IsWeightedHomogeneous (rowWeight (0 : Fin 1))
            (chowDeg h𝔯 hdim_r) := by
          rw [hu_eq]
          simpa using hhom1.mul (MvPolynomial.isWeightedHomogeneous_C (rowWeight (0 : Fin 1)) u₀)
        rw [hu] at hhom_u
        exact isWeightedHomogeneous_unique (chowForm_ne_zero (h𝔯' l₀) (hdim_r' l₀)) hhom_u hhom2
      rw [hdeg_eq]
      exact (Finset.single_le_sum (f := fun l : Fin n' => c' l * chowDeg (h𝔯' l) (hdim_r' l))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ l₀)).trans hbez'
    refine ⟨c' l₀, ?_, hc_bez⟩
    rw [Nat.cast_mul]
    exact mul_le_mul' hlen1 hlen2
  choose cf hcf using fun j (hj : j ∈ J_r) => hterm_bound j hj
  have hsum_le : Module.length A (A ⧸ (I ⊔ Ideal.span {q₁})) ≤
      ((∑ j ∈ J_r.attach, e j.1 * cf j.1 j.2 : ℕ) : ENat) := by
    refine hfilt.trans ?_
    rw [Nat.cast_sum]
    have hrewrite : ∑ P ∈ S.attach,
        (have : P.1.IsPrime := hS_prime P.1 P.2; locQuotLength P.1 I) *
        Module.length A (A ⧸ (P.1 ⊔ Ideal.span {q₁})) ≤
        ∑ j ∈ J_r.attach, ((e j.1 * cf j.1 j.2 : ℕ) : ENat) := by
      let fA : Ideal A → ENat := fun P =>
        if h : P.IsPrime then
          have : P.IsPrime := h
          locQuotLength P I * Module.length A (A ⧸ (P ⊔ Ideal.span {q₁}))
        else 0
      have hL : ∑ P ∈ S.attach,
          (have : P.1.IsPrime := hS_prime P.1 P.2; locQuotLength P.1 I) *
          Module.length A (A ⧸ (P.1 ⊔ Ideal.span {q₁})) = ∑ P ∈ S, fA P := by
        rw [← Finset.sum_attach S fA]
        refine Finset.sum_congr rfl fun P _ => ?_
        dsimp only [fA]
        rw [dite_eq_left (hS_prime P.1 P.2)]
      rw [hL, show S = J_r.image P_map from rfl, Finset.sum_image hP_map_inj,
        ← Finset.sum_attach J_r (fun j => fA (P_map j))]
      refine Finset.sum_le_sum fun j _ => ?_
      dsimp only [fA]
      rw [dite_eq_left (hP_map_prime j.1 j.2)]
      exact (hcf j.1 j.2).1
    exact hrewrite
  have hne_top : Module.length A (A ⧸ (I ⊔ Ideal.span {q₁})) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hsum_le
  set ℓ₀ := (Module.length A (A ⧸ (I ⊔ Ideal.span {q₁}))).toNat
  have hℓ₀_eq : Module.length A (A ⧸ (I ⊔ Ideal.span {q₁})) = (ℓ₀ : ENat) :=
    (ENat.natCast_toNat hne_top).symm
  have hℓ₀_le : ℓ₀ ≤ ∑ j ∈ J_r.attach, e j.1 * cf j.1 j.2 := by
    rw [hℓ₀_eq, Nat.cast_le] at hsum_le
    exact hsum_le
  refine ⟨ℓ₀, hℓ₀_eq, ?_⟩
  calc ℓ₀ * chowDeg h𝔯 hdim_r
      ≤ (∑ j ∈ J_r.attach, e j.1 * cf j.1 j.2) * chowDeg h𝔯 hdim_r :=
          Nat.mul_le_mul_right _ hℓ₀_le
    _ = ∑ j ∈ J_r.attach, e j.1 * (cf j.1 j.2 * chowDeg h𝔯 hdim_r) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j ∈ J_r.attach, e j.1 * (chowDeg (h𝔮 j.1) (hdim_q j.1) * D₁) :=
          Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hcf j.1 j.2).2
    _ = (∑ j ∈ J_r, e j * chowDeg (h𝔮 j) (hdim_q j)) * D₁ := by
          rw [Finset.sum_mul, ← Finset.sum_attach J_r]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ (∑ j : Fin n₁, e j * chowDeg (h𝔮 j) (hdim_q j)) * D₁ :=
          Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset (Finset.subset_univ J_r))

end Dim0TripleLength

end Nesterenko1996.ZeroEst
