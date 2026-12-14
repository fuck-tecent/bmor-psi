import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.SieveReduction
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.EdgePrimeMass
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.IdealSiftingRemainder
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.TruncatedSupport
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.TruncatedWindowEstimate
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.WindowSifting
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.BoxPreSieve

namespace MaynardHighDegree

open NumberField Finset Filter MaynardPrimeSupport MaynardEdgeMass MaynardRoughNorm
open MaynardEdgeDivisibility MaynardTypeILevel MaynardCoefficientMinima MaynardPrimeLattice
open MaynardFullLocalIdeals IncompleteNormTypeI MaynardMaximal MaynardCell MaynardStatement
open scoped Classical Topology

variable {K : Type*} [Field K] [NumberField K] {n m θ k M z X : ℕ} {τ : ℝ}

def miss (z : ℕ) (I : Ideal (𝓞 K)) : Prop :=
  rough z I ∧ ¬ (primorial z).Coprime I.absNorm

noncomputable def highPrimes (K : Type*) [Field K] [NumberField K] (z : ℕ) :
    Finset (Ideal (𝓞 K)) :=
  (primeUnion K z).filter (fun P => z < P.absNorm)

theorem miss_has_factor {I : Ideal (𝓞 K)} (h : miss z I) :
    ∃ P ∈ highPrimes K z, P ∣ I := by
  obtain ⟨p,hp,hpz,hpI⟩ := Nat.Prime.not_coprime_iff_dvd.mp h.2
  obtain ⟨P,hP,hdiv⟩ := (MaynardSquarefreeNormSupport.dvd_norm_iff hp I).mp hpI
  have hmem : p ∈ rationalPrimes z := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hp.two_le,hp.dvd_primorial_iff.mp hpz⟩,hp⟩
  exact ⟨P,mem_filter.mpr ⟨mem_biUnion.mpr ⟨p,hmem,hP⟩,
    h.1 P ((mem_above K).mp hP).1 hdiv⟩,hdiv⟩

theorem high_properties {P : Ideal (𝓞 K)} (hP : P ∈ highPrimes K z) :
    P ≠ ⊥ ∧ P.IsPrime ∧ (below P).Prime ∧ below P ≤ z ∧ z < P.absNorm ∧
    P.absNorm ≠ below P ∧ (below P)^2 ≤ P.absNorm ∧
    P.absNorm ≤ (below P)^Module.finrank ℚ K ∧ P.absNorm ≤ z^Module.finrank ℚ K := by
  obtain ⟨hmem,hz⟩ := mem_filter.mp hP
  obtain ⟨h0,hpr⟩ := mem_primeUnion_properties K hmem
  have hp := below_prime h0 hpr
  have hle : below P ≤ z := by
    obtain ⟨p,hp,hP'⟩ := mem_biUnion.mp hmem
    rw [show below P = p from below_of_mem_above K hP']
    exact (mem_Icc.mp (mem_filter.mp hp).1).2
  have hne : P.absNorm ≠ below P := (hle.trans_lt hz).ne'
  have hbound := norm_le_below_pow h0 hpr
  refine ⟨h0,hpr,hp,hle,hz,hne,?_,hbound,hbound.trans (Nat.pow_le_pow_left hle _)⟩
  let _ : NeZero P := ⟨h0⟩
  have hpow : below P ^ P.inertiaDeg ℤ = P.absNorm := Ideal.pow_inertiaDeg (P.under ℤ).absNorm P
  have hpos := P.inertiaDeg_pos ℤ
  have hnf : P.inertiaDeg ℤ ≠ 1 := by
    intro he
    rw [he,pow_one] at hpow
    exact hne hpow.symm
  exact (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ P.inertiaDeg ℤ)).trans_eq hpow

theorem above_cutoff {P : Ideal (𝓞 K)} (hP : P ∈ highPrimes K ⌊(X:ℝ)^τ⌋₊) :
    (X:ℝ)^(τ/(Module.finrank ℚ K:ℝ)) < below P := by
  obtain ⟨_,_,_,_,hz,_,_,hpow,_⟩ := high_properties hP
  have hr : (0:ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  apply lt_of_pow_lt_pow_left₀ (Module.finrank ℚ K) (Nat.cast_nonneg _)
  rw [←Real.rpow_mul_natCast (Nat.cast_nonneg X),div_mul_cancel₀ _ hr.ne']
  exact ((Nat.floor_lt (by positivity)).mp hz).trans_le (by exact_mod_cast hpow)

theorem coprime_rough {I : Ideal (𝓞 K)} (h0 : I ≠ ⊥) (hc : (primorial z).Coprime I.absNorm) :
    rough z I := by
  intro P hP hdiv
  have hn : P ≠ ⊥ := ne_zero_of_dvd_ne_zero h0 hdiv
  have hp := below_prime hn hP
  have hlow : below P ∣ P.absNorm := Int.absNorm_under_dvd_absNorm P
  have hpn : 0 < P.absNorm := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hn)
  by_contra! hz
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨below P,hp,
    hp.dvd_primorial_iff.mpr ((Nat.le_of_dvd hpn hlow).trans hz),
    hlow.trans (map_dvd Ideal.absNorm hdiv)⟩) hc

theorem sieve_difference {α : Type*} (S : Finset α) (I : α → Ideal (𝓞 K))
    (hS : ∀ u ∈ S, I u ≠ ⊥) (z : ℕ) :
    (S.filter (fun u => rough z (I u))).card =
      (S.filter (fun u => (primorial z).Coprime (I u).absNorm)).card +
      (S.filter (fun u => miss z (I u))).card := by
  classical
  let R := S.filter (fun u => rough z (I u))
  let A := fun u => (primorial z).Coprime (I u).absNorm
  have he : R.filter A = S.filter A := by
    ext u
    simp only [R,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,coprime_rough (hS u h.1) h.2⟩,h.2⟩⟩
  have hs : R.filter (fun u => ¬ A u) = S.filter (fun u => miss z (I u)) := by
    ext u
    simp only [R,mem_filter,and_assoc]
    rfl
  exact (card_filter_add_card_filter_not (s:=R) A).symm.trans (by rw [he,hs])

noncomputable def lossExponent (K : Type*) [Field K] [NumberField K] (τ : ℝ) : ℝ :=
  τ / (2*(Module.finrank ℚ K:ℝ))

theorem lossExponent_pos (K : Type*) [Field K] [NumberField K] (hτ : 0 < τ) :
    0 < lossExponent K τ := by
  have hr : (0:ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  unfold lossExponent
  positivity

private theorem high_square_saving {P : Ideal (𝓞 K)} (hP : P ∈ highPrimes K ⌊(X:ℝ)^τ⌋₊) :
    (X:ℝ)^(lossExponent K τ) * (1/(below P:ℝ)^2) ≤ 1/(below P:ℝ)^(3/2:ℝ) := by
  have hp : (0:ℝ) < below P := Nat.cast_pos.mpr (high_properties hP).2.2.1.pos
  have hc := Real.rpow_le_rpow (by positivity) (above_cutoff hP).le (by norm_num : (0:ℝ) ≤ 1/2)
  rw [← Real.rpow_mul (Nat.cast_nonneg X),
    show τ/(Module.finrank ℚ K:ℝ)*(1/2) = lossExponent K τ by unfold lossExponent; ring] at hc
  apply (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1/(below P:ℝ)^2)).trans
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),←Real.rpow_add hp,
    show (1:ℝ)/2+3/2=2 by norm_num,Real.rpow_two,one_mul]

private theorem fiber_bound (S : Finset (Ideal (𝓞 K))) (hS : ∀ P ∈ S, P.IsPrime)
    {p : ℕ} (hp : p.Prime) : (S.filter fun P => below P = p).card ≤ Module.finrank ℚ K := by
  let I : Ideal ℤ := Ideal.span {(p:ℤ)}
  let _ : I.IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)
  have hs : (↑(S.filter fun P => below P = p) : Set (Ideal (𝓞 K))) ⊆ I.primesOver (𝓞 K) := by
    intro P hP
    obtain ⟨hmem,he⟩ := mem_filter.mp hP
    exact ⟨hS P hmem,by unfold I; rw [←he]; exact Int.liesOver_span_absNorm P⟩
  exact (Set.ncard_coe_finset _).symm.trans_le
    ((Set.ncard_le_ncard hs (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 K) I)).trans
      (MaynardPureNorm.primes_above_card_le K I))

theorem high_mass (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0<C ∧ ∀ (X : ℕ), 1≤X → ∀ (τ : ℝ) (w : Ideal (𝓞 K) → ℝ),
      (∀ P ∈ highPrimes K ⌊(X:ℝ)^τ⌋₊, w P ≤ 1/(below P:ℝ)^2) →
      ∑ P ∈ highPrimes K ⌊(X:ℝ)^τ⌋₊, w P ≤ C / (X:ℝ)^lossExponent K τ := by
  classical
  let f := fun p : ℕ => 1 / (p:ℝ)^(3/2:ℝ)
  have hsum : Summable f := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hf (p : ℕ) : 0 ≤ f p := by unfold f; positivity
  have hC : 0 ≤ ∑' p, f p := tsum_nonneg hf
  let r := (Module.finrank ℚ K:ℝ)
  have hr : 0 < r := Nat.cast_pos.mpr Module.finrank_pos
  refine ⟨r*(1+∑' p, f p),by positivity,fun X hX τ w hw => ?_⟩
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  let S := highPrimes K ⌊(X:ℝ)^τ⌋₊
  have hmap : ∀ P ∈ S, below P ∈ S.image below := fun P hP => mem_image_of_mem _ hP
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm, mul_sum, ←sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ p ∈ S.image below, r * f p := by
      apply sum_le_sum
      intro p hp
      have hpr : p.Prime := by
        obtain ⟨P,hP,rfl⟩ := mem_image.mp hp
        exact (high_properties hP).2.2.1
      have hn := fiber_bound S (fun P hP => (high_properties hP).2.1) hpr
      calc
        _ ≤ ∑ _P ∈ S.filter (fun P => below P = p), f p := by
          apply sum_le_sum
          intro P hP
          obtain ⟨hP',he⟩ := mem_filter.mp hP
          rw [←he]
          exact (mul_le_mul_of_nonneg_left (hw P hP') (by positivity)).trans (high_square_saving hP')
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (hf p)
    _ ≤ _ := by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ hr.le
      exact (hsum.sum_le_tsum _ (fun p _ => hf p)).trans (le_add_of_nonneg_left zero_le_one)

theorem saving_limit (m : ℕ) (A : ℕ → ℕ) {δ C : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ X : ℕ in atTop, (A X:ℝ) ≤ C * (X:ℝ)^((m:ℝ)-δ)) :
    Tendsto (fun X => (A X:ℝ)/scale m X) atTop (𝓝 0) := by
  have ht := ((isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with X hX
    have hl := Real.log_pos (show (1:ℝ)<X by exact_mod_cast hX)
    unfold scale
    positivity
  filter_upwards [eventually_gt_atTop (1:ℕ),h] with X hX hu
  have hx : (1:ℝ)<X := by exact_mod_cast hX
  have hx₀ := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  calc
    _ ≤ C * (X:ℝ)^((m:ℝ)-δ) / scale m X := div_le_div_of_nonneg_right hu (by unfold scale; positivity)
    _ = C*(Real.log X / (X:ℝ)^δ) := by
      rw [Real.rpow_sub hx₀,Real.rpow_natCast,scale]
      field_simp

noncomputable def boxLoss (γ : 𝓞 K) (b : Fin m → ℤ) (X z : ℕ) : Finset (Fin m → ℤ) :=
  (coeffBox b X).filter fun x => miss z (Ideal.span {evalCoeffs m γ x})

theorem boxLoss_le_pairs (γ : 𝓞 K) (b : Fin m → ℤ) (X z : ℕ) :
    (boxLoss γ b X z).card ≤ (pairs γ b X (highPrimes K z)).card := by
  classical
  let T := pairs γ b X (highPrimes K z)
  apply le_trans _ (card_image_le (s:=T) (f:=Prod.fst))
  apply card_le_card
  intro x hx
  obtain ⟨hb,hmiss⟩ := mem_filter.mp hx
  obtain ⟨P,hP,hdiv⟩ := miss_has_factor hmiss
  exact mem_image.mpr ⟨(x,P),(mem_pairs_dvd ..).mpr ⟨hb,hP,hdiv⟩,rfl⟩

theorem coefficient_high_mass (hn : 0<n) (hm : m≤n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm2 : 2 ≤ m) (hθ : 0<θ) (hτ : 0<τ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop,
      mass hn hm E (highPrimes K ⌊(X:ℝ)^τ⌋₊) ≤ C/(X:ℝ)^lossExponent K τ := by
  obtain ⟨C,hC,hh⟩ := high_mass K
  refine ⟨C,hC,?_⟩
  filter_upwards [avoids_finite K hτ (n*θ).primeFactors,eventually_ge_atTop (1:ℕ)] with X hav hX
  apply hh X hX τ (fun P => 1/((coefficientLattice hn hm E P).toAddSubgroup.index:ℝ))
  intro P hP
  obtain ⟨h0,hpr,hp,_,hz,hne,_⟩ := high_properties hP
  have hgood : ¬below P ∣ n*θ := fun h => hav P h0 hpr ((Nat.floor_lt (by positivity)).mp hz)
    (Nat.mem_primeFactors.mpr ⟨hp,h,(Nat.mul_pos hn hθ).ne'⟩)
  let _ : Fact (below P).Prime := ⟨hp⟩
  let Q : (Ideal.span {(below P:ℤ)}).primesOver (𝓞 K) := ⟨P,hpr,Int.liesOver_span_absNorm P⟩
  have hsq := coefficient_index_sq_away hn hm E hm2 hgood Q hne
  have hpp : 0 < (below P:ℝ) := Nat.cast_pos.mpr hp.pos
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hsq)

theorem high_level_subset (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K) {σ : ℝ}
    (hcut : τ*n ≤ (m:ℝ)-σ) (hX : 1 ≤ X) :
    highPrimes K ⌊(X:ℝ)^τ⌋₊ ⊆ levelIdeals K m σ X 1 := by
  intro P hP
  obtain ⟨h0,_,_,_,_,_,_,_,hpow⟩ := high_properties hP
  have hdim : Module.finrank ℚ K = n :=
    E.toLinearEquiv.finrank_eq.symm.trans (MaynardPureNorm.radical_finrank hn θ)
  rw [hdim] at hpow
  apply (mem_levelIdeals K).mpr
  refine ⟨h0,by simp,?_⟩
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  calc
    _ ≤ (⌊(X:ℝ)^τ⌋₊:ℝ)^n := by exact_mod_cast hpow
    _ ≤ ((X:ℝ)^τ)^n := pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _
    _ = (X:ℝ)^(τ*n) := (Real.rpow_mul_natCast (Nat.cast_nonneg _) _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx hcut

theorem box_power_bound (hn : 0<n) (hm : m≤n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm2 : 2 ≤ m) (hθ : 0<θ) (hτ : 0<τ) (hcut : τ*n < m) :
    ∃ δ C : ℝ, 0<δ ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ b : Fin m → ℤ,
      ((boxLoss (rootInteger hn E) b X ⌊(X:ℝ)^τ⌋₊).card:ℝ) ≤ C * (X:ℝ)^((m:ℝ)-δ) := by
  let σ : ℝ := ((m:ℝ)-τ*n)/2
  have hσ : 0<σ := half_pos (sub_pos.mpr hcut)
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hσm : σ < m := by unfold σ; linarith [mul_pos hτ (Nat.cast_pos.mpr hn : (0:ℝ)<n)]
  obtain ⟨A,hA,hM⟩ := coefficient_high_mass hn hm E hm2 hθ hτ
  obtain ⟨C,hC,hT⟩ := level_error hn hm E hm2 σ hσ hσm
  let δ := min (lossExponent K τ) (σ/(8*m))
  have hδ : 0<δ := lt_min (lossExponent_pos K hτ) (by positivity)
  refine ⟨δ,A+C,hδ,add_pos hA hC,?_⟩
  filter_upwards [hM,eventually_ge_atTop (1:ℕ)] with X hmass hX
  intro b
  let S := highPrimes K ⌊(X:ℝ)^τ⌋₊
  let γ := rootInteger hn E
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hx₀ := zero_lt_one.trans_le hx
  have hS : S ⊆ levelIdeals K m σ X 1 := high_level_subset hn E (by unfold σ; linarith) hX
  have h := hT X 1 hX one_pos b S hS
  have hρ : MaynardSquarefree.density n m θ 1 = 1 := by
    rw [MaynardSquarefree.density_squarefree n m θ squarefree_one]
    simp
  simp only [one_dvd,filter_true,hρ,Nat.cast_one,one_pow,one_mul] at h
  have hmain : (X:ℝ)^m * mass hn hm E S ≤ A * (X:ℝ)^((m:ℝ)-δ) := by
    apply (mul_le_mul_of_nonneg_left hmass (pow_nonneg hx₀.le m)).trans
    calc
      _ = A * (X:ℝ)^((m:ℝ)-lossExponent K τ) := by rw [Real.rpow_sub hx₀,Real.rpow_natCast]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_left (min_le_left ..) _)) hA.le
  have herr : C*(X:ℝ)^((m:ℝ)-σ/(8*m)) ≤ C*(X:ℝ)^((m:ℝ)-δ) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_left (min_le_right ..) _)) hC.le
  calc
    _ ≤ ((pairs γ b X S).card:ℝ) := Nat.cast_le.mpr (boxLoss_le_pairs γ b X _)
    _ ≤ (X:ℝ)^m * mass hn hm E S + C*(X:ℝ)^((m:ℝ)-σ/(8*m)) :=
      by exact (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) h))
    _ ≤ _ := by rw [add_mul]; exact add_le_add hmain herr

noncomputable def cellLoss (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (X z : ℕ) : Finset (Fin (n-k) → Fin X) :=
  univ.filter fun u => miss z (cellIdeal hn E b u)

theorem cell_power_bound (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm2 : 2≤n-k) (hθ : 0<θ) (hτ : 0<τ) (hcut : τ*n < ((n-k:ℕ):ℝ)) :
    ∃ δ C : ℝ, 0<δ ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ M : ℕ, ∀ b : Fin (n-k) → Fin M,
      ((cellLoss hn E b X ⌊(X:ℝ)^τ⌋₊).card:ℝ) ≤ C * (X:ℝ)^(((n-k:ℕ):ℝ)-δ) := by
  obtain ⟨δ,C,hδ,hC,h⟩ := box_power_bound hn (Nat.sub_le n k) E hm2 hθ hτ hcut
  refine ⟨δ,C,hδ,hC,?_⟩
  filter_upwards [h] with X hX
  intro M b
  apply le_trans _ (hX (fun i => MaynardMacroPartition.blockOffset X b i+1))
  apply Nat.cast_le.mpr
  rw [←card_image_of_injective _ (cellCoordinates_injective b (H:=X))]
  apply card_le_card
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  have hmiss := (mem_filter.mp hu).2
  rw [cellIdeal_eq_span] at hmiss
  exact mem_filter.mpr ⟨cellCoordinates_mem b u,hmiss⟩

theorem cell_loss_limit (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm2 : 2≤n-k) (hθ : 0<θ) (hτ : 0<τ) (hcut : τ*n < ((n-k:ℕ):ℝ))
    (b : Fin (n-k) → Fin M) :
    Tendsto (fun X : ℕ => ((cellLoss hn E b X ⌊(X:ℝ)^τ⌋₊).card:ℝ) / scale (n-k) X) atTop (𝓝 0) := by
  obtain ⟨δ,C,hδ,_,h⟩ := cell_power_bound hn E hm2 hθ hτ hcut
  exact saving_limit (n-k) (fun X => (cellLoss hn E b X ⌊(X:ℝ)^τ⌋₊).card) hδ
    (C:=C) (h.mono fun _ hX => hX M b)

theorem box_loss_limit (hn : 0<n) (hm : m≤n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm2 : 2 ≤ m) (hθ : 0<θ) (hτ : 0<τ) (hcut : τ*n < m) (b : ℕ → Fin m → ℤ) :
    Tendsto (fun X : ℕ => ((boxLoss (rootInteger hn E) (b X) X ⌊(X:ℝ)^τ⌋₊).card:ℝ) / scale m X)
      atTop (𝓝 0) := by
  obtain ⟨δ,C,hδ,_,h⟩ := box_power_bound hn hm E hm2 hθ hτ hcut
  exact saving_limit m (fun X => (boxLoss (rootInteger hn E) (b X) X ⌊(X:ℝ)^τ⌋₊).card) hδ
    (C:=C) (h.mono fun X hX => hX (b X))

section Comparison

open CMGold hiding scale
open MaynardComparison MaynardIdealSifting

variable (L : Type) [Field L] [NumberField L]

noncomputable def windowLoss (n : ℕ) (a c : ℝ) (X z : ℕ) : Finset (Ideal (𝓞 L)) :=
  (window L n a c X).filter (miss z)

private theorem ball_linear :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 0 ≤ Y → ((idealBall L ⌊Y⌋₊).card:ℝ) ≤ C*Y := by
  obtain ⟨C,hC,h⟩ := ball_count_real L
  have hr := dedekindZeta_residue_pos L
  refine ⟨dedekindZeta_residue L+C,add_pos hr hC,fun Y hY => ?_⟩
  by_cases h1 : 1 ≤ Y
  · have hpow : Y^(1-saving L) ≤ Y :=
      (Real.rpow_le_rpow_of_exponent_le h1 (sub_le_self 1 (saving_pos L).le)).trans_eq (Real.rpow_one Y)
    rw [add_mul]
    apply sub_le_iff_le_add'.mp
    exact (le_abs_self _).trans ((h Y hY).trans (mul_le_mul_of_nonneg_left hpow hC.le))
  · have hz : idealBall L ⌊Y⌋₊ = ∅ := by
      rw [Nat.floor_eq_zero.mpr (not_le.mp h1)]
      apply eq_empty_iff_forall_notMem.mpr
      intro I hi
      obtain ⟨hne,hbound⟩ := mem_idealBall.mp hi
      exact hne (Ideal.absNorm_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hbound))
    rw [hz,card_empty,Nat.cast_zero]
    positivity

private theorem window_union (n : ℕ) (a c : ℝ) (X z : ℕ) :
    ((windowLoss L n a c X z).card:ℝ) ≤ ∑ P ∈ highPrimes L z,
      (((idealBall L ⌊c*(X:ℝ)^n⌋₊).filter (fun I => P ∣ I)).card:ℝ) := by
  let A (P : Ideal (𝓞 L)) := (idealBall L ⌊c*(X:ℝ)^n⌋₊).filter (fun I => P ∣ I)
  have hsub : windowLoss L n a c X z ⊆ (highPrimes L z).biUnion A := by
    intro I hI
    obtain ⟨hwin,hmiss⟩ := mem_filter.mp hI
    obtain ⟨P,hP,hdiv⟩ := miss_has_factor hmiss
    exact mem_biUnion.mpr ⟨P,hP,mem_filter.mpr ⟨(Finset.mem_sdiff.mp hwin).1,hdiv⟩⟩
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)

theorem window_power_bound (n : ℕ) (a : ℝ) {c : ℝ} (hc : 0<c) (τ : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ X : ℕ, 1 ≤ X →
      ((windowLoss L n a c X ⌊(X:ℝ)^τ⌋₊).card:ℝ) ≤
        C * (X:ℝ)^((n:ℝ)-lossExponent L τ) := by
  obtain ⟨A,hA,hball⟩ := ball_linear L
  obtain ⟨B,hB,hmass⟩ := high_mass L
  refine ⟨A*c*B,by positivity,fun X hX => ?_⟩
  let Z := ⌊(X:ℝ)^τ⌋₊
  let Y := c*(X:ℝ)^n
  have hx : 0<(X:ℝ) := by exact_mod_cast hX
  have hY : 0<Y := by unfold Y; positivity
  have hw (P : Ideal (𝓞 L)) (hP : P ∈ highPrimes L Z) :
      1/(P.absNorm:ℝ) ≤ 1/(below P:ℝ)^2 := by
    obtain ⟨_,_,hp,_,_,_,hsq,_⟩ := high_properties hP
    have hp' : 0 < (below P:ℝ) := Nat.cast_pos.mpr hp.pos
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hsq)
  apply (window_union L n a c X Z).trans
  calc
    _ ≤ ∑ P ∈ highPrimes L Z, A*Y*(1/(P.absNorm:ℝ)) := by
      apply sum_le_sum
      intro P hP
      rw [ball_multiples_eq L hY.le (high_properties hP).1]
      exact (hball _ (div_nonneg hY.le (Nat.cast_nonneg _))).trans_eq (by ring)
    _ = A*Y * ∑ P ∈ highPrimes L Z, 1/(P.absNorm:ℝ) := (mul_sum ..).symm
    _ ≤ A*Y*(B/(X:ℝ)^lossExponent L τ) :=
      mul_le_mul_of_nonneg_left (hmass X hX τ (fun P => 1/(P.absNorm:ℝ)) hw) (mul_pos hA hY).le
    _ = _ := by rw [Real.rpow_sub hx,Real.rpow_natCast]; unfold Y; ring

theorem window_loss_limit (n : ℕ) (a : ℝ) {c : ℝ} (hc : 0<c) (hτ : 0<τ) :
    Tendsto (fun X : ℕ => ((windowLoss L n a c X ⌊(X:ℝ)^τ⌋₊).card:ℝ) / scale n X) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := window_power_bound L n a hc τ
  exact saving_limit n (fun X => (windowLoss L n a c X ⌊(X:ℝ)^τ⌋₊).card) (lossExponent_pos L hτ)
    (C:=C) ((eventually_ge_atTop (1:ℕ)).mono h)

end Comparison

end MaynardHighDegree

namespace MaynardCell

open NumberField Finset Filter MaynardHarman MaynardStatement MaynardFrozenSeries
open MaynardComparison MaynardMaximal MaynardHighDegree MaynardRoughNorm
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {n k θ M H : ℕ} {a c τ l : ℝ}

private theorem loss_triangle (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    {b : Fin (n-k) → Fin M} (ha : 0<a) (hac : a<c)
    (hband : inBand (n:=n) (k:=k) θ b a c) (hH : 1 < H) (z : ℕ) :
    (∑ I ∈ windowLoss K n a c H z, |discrepancy hn E b a c H I|) / scale (n-k) H ≤
      ((cellLoss hn E b H z).card:ℝ) / scale (n-k) H +
      |singularRatio K n θ (n-k)| *
        ((((windowLoss K n a c H z).card:ℝ) / scale n H) /
          (((window K n a c H).card:ℝ) / (H:ℝ)^n)) := by
  classical
  have hx : (1:ℝ)<H := by exact_mod_cast hH
  have hx₀ := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hs : 0 < scale (n-k) H := by unfold scale; positivity
  let α := singularRatio K n θ (n-k)
  let W := window K n a c H
  let U := windowLoss K n a c H z
  let d := α * (H:ℝ)^(n-k) / W.card
  have hu (I : Ideal (𝓞 K)) : |discrepancy hn E b a c H I| ≤ multiplicity hn E b H I + |d| := by
    have hp : 0 ≤ multiplicity hn E b H I := Nat.cast_nonneg _
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hp])
  have hmult : (∑ I ∈ U, multiplicity hn E b H I) = ((cellLoss hn E b H z).card:ℝ) :=
    multiplicity_sum hn E ha hac hband (by omega) (miss z)
  apply (div_le_div_of_nonneg_right (sum_le_sum (fun I _ => hu I)) hs.le).trans
  rw [sum_add_distrib,hmult,sum_const,nsmul_eq_mul,add_div]
  apply le_of_eq
  congr 1
  change (U.card:ℝ) * |d| / scale (n-k) H =
    |α| * (((U.card:ℝ)/scale n H) / ((W.card:ℝ)/(H:ℝ)^n))
  unfold d scale
  rw [abs_div,abs_mul,abs_of_pos (pow_pos hx₀ _),abs_of_nonneg (Nat.cast_nonneg W.card : (0:ℝ)≤W.card)]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  field_simp

theorem presieve_abs_limit (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm2 : 2 ≤ n-k) (hθ : 0<θ) {b : Fin (n-k) → Fin M} (ha : 0<a) (hac : a<c)
    (hband : inBand (n:=n) (k:=k) θ b a c) (hτ : 0<τ) (hcut : τ*n < ((n-k:ℕ):ℝ)) :
    Tendsto (fun H : ℕ =>
      (∑ I ∈ windowLoss K n a c H ⌊(H:ℝ)^τ⌋₊, |discrepancy hn E b a c H I|) / scale (n-k) H)
      atTop (𝓝 0) := by
  have hcell := cell_loss_limit hn E hm2 hθ hτ hcut b
  have hden := (mul_pos (dedekindZeta_residue_pos K) (sub_pos.mpr hac)).ne'
  have hratio := (window_loss_limit K n a (ha.trans hac) hτ).div (window_limit K hn ha hac) hden
  have hup := hcell.add (hratio.const_mul |singularRatio K n θ (n-k)|)
  rw [zero_div,mul_zero,add_zero] at hup
  apply squeeze_zero' _ _ hup
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with H hH
    have hp : 0 < Real.log (H:ℝ) := Real.log_pos (by exact_mod_cast hH)
    exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by unfold scale; positivity)
  filter_upwards [eventually_gt_atTop (1:ℕ)] with H hH
  exact loss_triangle hn E ha hac hband hH _

theorem presieve_subset_limit (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm2 : 2 ≤ n-k) (hθ : 0<θ) {b : Fin (n-k) → Fin M} (ha : 0<a) (hac : a<c)
    (hband : inBand (n:=n) (k:=k) θ b a c) (hτ : 0<τ) (hcut : τ*n < ((n-k:ℕ):ℝ))
    (T : ℕ → Finset (Ideal (𝓞 K)))
    (hT : ∀ᶠ H : ℕ in atTop, T H ⊆ windowLoss K n a c H ⌊(H:ℝ)^τ⌋₊) :
    Tendsto (fun H : ℕ => (∑ I ∈ T H, discrepancy hn E b a c H I) / scale (n-k) H)
      atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _
    (presieve_abs_limit hn E hm2 hθ ha hac hband hτ hcut)
  filter_upwards [eventually_gt_atTop (1:ℕ),hT] with H hH ht
  have hp : 0 < Real.log (H:ℝ) := Real.log_pos (by exact_mod_cast hH)
  have hs : 0 < scale (n-k) H := by unfold scale; positivity
  rw [abs_div,abs_of_pos hs]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => abs_nonneg _))) hs.le

theorem sift_not_coprime_subset (K : Type) [Field K] [NumberField K]
    (n : ℕ) (a c : ℝ) (hH : 1 < H) (hτl : τ≤l) :
    (siftIdeals (window K n a c H) H l).filter
      (fun I => ¬(primorial ⌊(H:ℝ)^τ⌋₊).Coprime I.absNorm) ⊆
      windowLoss K n a c H ⌊(H:ℝ)^τ⌋₊ := by
  classical
  intro I hi
  obtain ⟨hs,hc⟩ := mem_filter.mp hi
  obtain ⟨hw,hf⟩ := (@Finset.mem_filter _ _ _ _ _).mp hs
  have hI : I ≠ ⊥ := (CMGold.mem_idealBall.mp (Finset.mem_sdiff.mp hw).1).1
  refine mem_filter.mpr ⟨hw,?_,hc⟩
  intro P hP hdiv
  have hP0 : P ≠ ⊥ := ne_zero_of_dvd_ne_zero hI hdiv
  have hnorm : 0 < (P.absNorm:ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hP0))
  have hx : (1:ℝ)<H := by exact_mod_cast hH
  apply (Nat.floor_lt (by positivity)).mpr
  apply (Real.rpow_lt_iff_lt_log (zero_lt_one.trans hx) hnorm).mpr
  exact (lt_div_iff₀ (Real.log_pos hx)).mp (hτl.trans_lt (hf P hP0 hP hdiv))

theorem presieve_loss_limit (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm2 : 2 ≤ n-k) (hθ : 0<θ) {b : Fin (n-k) → Fin M} (ha : 0<a) (hac : a<c)
    (hband : inBand (n:=n) (k:=k) θ b a c) (hτ : 0<τ) (hτl : τ≤l)
    (hcut : τ*n < ((n-k:ℕ):ℝ)) :
    Tendsto (fun H : ℕ =>
      (siftMass (window K n a c H) idealNormFactors (exponent H) l (discrepancy hn E b a c H) -
        ∑ I ∈ (siftIdeals (window K n a c H) H l).filter
          (fun I => (primorial ⌊(H:ℝ)^τ⌋₊).Coprime I.absNorm), discrepancy hn E b a c H I) /
      scale (n-k) H) atTop (𝓝 0) := by
  classical
  let q := fun (H : ℕ) (I : Ideal (𝓞 K)) => (primorial ⌊(H:ℝ)^τ⌋₊).Coprime I.absNorm
  let T := fun H : ℕ => (siftIdeals (window K n a c H) H l).filter fun I => ¬q H I
  have hT : ∀ᶠ H : ℕ in atTop, T H ⊆ windowLoss K n a c H ⌊(H:ℝ)^τ⌋₊ :=
    (eventually_gt_atTop (1:ℕ)).mono fun _ hH => sift_not_coprime_subset K n a c hH hτl
  apply (presieve_subset_limit hn E hm2 hθ ha hac hband hτ hcut T hT).congr
  intro H
  have hW : ∀ I ∈ window K n a c H, I ≠ ⊥ :=
    fun _ hi => (CMGold.mem_idealBall.mp (Finset.mem_sdiff.mp hi).1).1
  rw [siftMass,←siftIdeals_eq _ hW]
  have h := sum_filter_add_sum_filter_not (siftIdeals (window K n a c H) H l)
    (q H) (discrepancy hn E b a c H)
  exact congrArg (fun u : ℝ => u / scale (n-k) H) (eq_sub_iff_add_eq'.mpr h)

end MaynardCell

namespace MaynardTruncated

open NumberField Filter Finset MaynardComparison MaynardPrimeSupport MaynardIdealMertens
open MaynardFrozenSeries MaynardFrozenLocal MaynardMaximal MaynardPreSieve MaynardPrimeUpper
open MaynardSquarefree MaynardBrunSandwich MaynardStatement MaynardCell
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {n m θ k : ℕ} {τ B a c : ℝ}

noncomputable def idealProduct (K : Type) [Field K] [NumberField K] (z : ℕ) :=
  ∏ p ∈ Nat.primesLE z, primeIdealEulerFactor K p

theorem idealProduct_pos (K : Type) [Field K] [NumberField K] (z : ℕ) :
    0 < idealProduct K z := prod_pos fun _ hp =>
  (ideal_factor_bounds K (Nat.mem_primesLE.mp hp).2).1

private theorem primes_eq (z : ℕ) : Nat.primesLE z = rationalPrimes z := by
  ext p
  simp only [Nat.mem_primesLE,rationalPrimes,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨⟨h.2.two_le,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩

theorem euler_quotient (hn : 2 ≤ n) (hm2 : 2 ≤ m) (hm : m≤n)
    (hθpos : 0<θ) (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (e : RationalOrder n θ ≃ₐ[ℚ] K) :
    Tendsto (fun z : ℕ => euler (density n m θ) z / idealProduct K z) atTop
      (𝓝 (singularRatio K n θ m)) := by
  have hs := (singular_ratio_convergence K hn hm2 hm hθpos hθ e).2.2.2
  apply hs.congr
  intro z
  rw [euler,idealProduct,primes_eq,← prod_div_distrib]
  rfl

theorem euler_weighted_error (hn : 2 ≤ n) (hm2 : 2 ≤ m) (hm : m≤n)
    (hθpos : 0<θ) (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (e : RationalOrder n θ ≃ₐ[ℚ] K) (hτ : 0<τ) :
    Tendsto (fun X : ℕ => let z := ⌊(X:ℝ)^τ⌋₊
      |euler (density n m θ) z - singularRatio K n θ m * idealProduct K z| * Real.log X)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,z₀,_,hbound⟩ := rational_prime_euler_bound_real K
  have hz := (tendsto_rpow_atTop hτ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hs := (euler_quotient hn hm2 hm hθpos hθ e).comp (tendsto_nat_floor_atTop.comp hz)
  have hu := ((hs.sub_const (singularRatio K n θ m)).abs).mul_const (C/τ)
  rw [sub_self,abs_zero,zero_mul] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with X hX
    exact mul_nonneg (abs_nonneg _) (Real.log_nonneg (by exact_mod_cast hX.le))
  filter_upwards [hz.eventually_ge_atTop z₀, eventually_gt_atTop (1:ℕ)] with X hx hX
  let z := ⌊(X:ℝ)^τ⌋₊
  let P := idealProduct K z
  have hp : 0 < P := idealProduct_pos K z
  have hx' : 1 < (X:ℝ) := by exact_mod_cast hX
  have hl := Real.log_pos hx'
  have hb : P * Real.log X ≤ C/τ := by
    have h : P ≤ C / Real.log ((X:ℝ)^τ) := by
      unfold P idealProduct
      rw [primes_eq]
      exact hbound _ hx
    rw [Real.log_rpow (zero_lt_one.trans hx'),← div_div] at h
    exact (le_div_iff₀ hl).mp h
  let A := euler (density n m θ) z
  let r := singularRatio K n θ m
  change |A-r*P| * Real.log X ≤ |A/P-r| * (C/τ)
  have he : A - r*P = (A/P-r)*P := by rw [sub_mul,div_mul_cancel₀ _ hp.ne']
  rw [he,abs_mul,abs_of_pos hp,mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

theorem matched_main_terms (hn : 2 ≤ n) (hm2 : 2 ≤ m) (hm : m≤n)
    (hθpos : 0<θ) (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (e : RationalOrder n θ ≃ₐ[ℚ] K) (hτ : 0<τ) (hB : τ≤B) (u : ℝ) :
    Tendsto (fun X : ℕ =>
      let z := ⌊(X:ℝ)^τ⌋₊
      let S := smallModuli K X z u ((X:ℝ)^B)
      (∑ D ∈ S, |euler (density n m θ) z - singularRatio K n θ m * idealProduct K z| *
        Real.log X / (D.absNorm:ℝ))) atTop (𝓝 0) := by
  have h := euler_weighted_error hn hm2 hm hθpos hθ e hτ
  obtain ⟨C,_,hmass⟩ := reciprocal_mass K
  have hz := (tendsto_rpow_atTop hτ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlim := h.mul_const (C*(1+B/τ))
  rw [zero_mul] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with X hX
    exact sum_nonneg fun D _ => div_nonneg (mul_nonneg (abs_nonneg _)
      (Real.log_nonneg (by exact_mod_cast hX.le))) (Nat.cast_nonneg _)
  filter_upwards [hz.eventually_ge_atTop 2,eventually_gt_atTop (1:ℕ)] with X h2 hX
  let z := ⌊(X:ℝ)^τ⌋₊
  let S := smallModuli K X z u ((X:ℝ)^B)
  have hm' := hmass (X:ℝ) τ B (by exact_mod_cast hX) hτ hB h2 S (fun D hd => by
    obtain ⟨h0,hcop,hsize⟩ := smallModuli_spec hd
    exact ⟨h0,hsize,hcop⟩)
  let R := |euler (density n m θ) z - singularRatio K n θ m * idealProduct K z| * Real.log X
  have hpos : 0 ≤ R := mul_nonneg (abs_nonneg _) (Real.log_nonneg (by exact_mod_cast hX.le))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hm' hpos)
  rw [Finset.mul_sum]
  exact sum_congr rfl (fun D _ => by rw [← mul_div_assoc,mul_one])

end MaynardTruncated

namespace MaynardTruncated

open Finset NumberField Filter MaynardMaximal MaynardCoefficientMinima MaynardFullLocalIdeals
open MaynardStatement MaynardCell MaynardMacroPartition MaynardSquarefree MaynardComparison
open MaynardEdgeDivisibility MaynardBrunSandwich MaynardBoxPreSieve
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K] {n m k θ M X z : ℕ} {a c B τ : ℝ}

theorem presift_multiplicity (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    {b : Fin (n-k) → Fin M} (ha : 0 < a) (hac : a < c)
    (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c)
    (hX : 0 < X) (z : ℕ) (D : Ideal (𝓞 K)) :
    (∑ I ∈ preSift (window K n a c X) z D, multiplicity hn e b X I) =
      ((W (rootInteger hn e) (fun i => blockOffset X b i + 1) X z D).card : ℝ) := by
  classical
  rw [preSift,multiplicity_sum hn e ha hac hband hX,W,←cellCoordinates_image b X,
    filter_image,card_image_of_injective _ (cellCoordinates_injective b)]
  congr 2
  ext u
  simp only [mem_filter,mem_univ,true_and,cellIdeal_eq_span,Ideal.dvd_span_singleton,
    Ideal.absNorm_span_singleton, and_comm]

theorem box_euler_bound (hn : 0 < n) (hm : m ≤ n) (hm2 : 2 ≤ m)
    (hθpos : 0<θ) (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) :
    ∃ L : ℝ, 0 < L ∧ ∀ τ : ℝ, 0 < τ → ∀ᶠ X : ℕ in atTop,
      0 ≤ euler (density n m θ) ⌊(X:ℝ)^τ⌋₊ ∧
      Real.log X * euler (density n m θ) ⌊(X:ℝ)^τ⌋₊ ≤ L/τ := by
  obtain ⟨C,hC,hE⟩ := MaynardPrimeUpper.local_product_bound (hm2.trans hm) hm2 hm hθpos hθ
  have hset (z : ℕ) : Nat.primesLE z = (Icc 2 z).filter Nat.Prime := by
    ext p
    rw [Nat.mem_primesLE, mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨h.2.two_le,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  have hprod : ∀ᶠ z : ℕ in atTop, euler (density n m θ) z ≤ C/Real.log z := by
    filter_upwards [hE] with z hz
    rw [euler,hset]
    exact hz
  refine ⟨2*C,by positivity,fun τ hτ => ?_⟩
  have ht := (tendsto_rpow_atTop hτ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [(tendsto_nat_floor_atTop.comp ht).eventually hprod,MaynardEdgeSieve.cutoff_log_lower hτ,
    eventually_gt_atTop (1:ℕ)] with X hx hlog hX
  let z := ⌊(X:ℝ)^τ⌋₊
  change τ/2 * Real.log X ≤ Real.log z at hlog
  have hL : 0 < Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast hX)
  have hD : 0 < Real.log (z:ℝ) := (mul_pos (half_pos hτ) hL).trans_le hlog
  have hV : 0 ≤ euler (density n m θ) z := by
    apply prod_nonneg
    intro p hp
    exact sub_nonneg.mpr (MaynardSelbergUpper.primeDensity_bounds
      (θ:=θ) hn (by omega : 0 < m) hm (Nat.prime_of_mem_primesLE hp)).2.le
  refine ⟨hV,(mul_le_mul_of_nonneg_left hx hL.le).trans ?_⟩
  change Real.log X * (C/Real.log z) ≤ _
  rw [←mul_div_assoc,div_le_div_iff₀ hD hτ]
  linarith only [mul_le_mul_of_nonneg_left hlog hC.le]

private theorem index_replacement (hn : 0<n) (hm : m ≤ n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    (X z : ℕ) (hV : 0 ≤ euler (density n m θ) z) (S : Finset (Ideal (𝓞 K)))
    (f : Ideal (𝓞 K) → ℝ) :
    (∑ D ∈ S, |f D - (X:ℝ)^m / (D.absNorm:ℝ) * euler (density n m θ) z|) ≤
      (∑ D ∈ S, |f D - mainTerm hn hm e X z D|) +
        (X:ℝ)^m * euler (density n m θ) z *
          ∑ D ∈ S, |1 / ((coefficientLattice hn hm e D).toAddSubgroup.index:ℝ) -
            1 / (D.absNorm:ℝ)| := by
  rw [Finset.mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro D _
  apply (abs_sub_le _ (mainTerm hn hm e X z D) _).trans
  apply add_le_add le_rfl
  have hp := mul_nonneg (pow_nonneg (Nat.cast_nonneg X : 0 ≤ (X:ℝ)) m) hV
  rw [←abs_of_nonneg hp,←abs_mul]
  apply le_of_eq
  apply congrArg abs
  unfold mainTerm base
  ring

private theorem normalize_error {x V W D L A B τ δ C u : ℝ} (m : ℕ)
    (hx : 1 < x) (hV : 0 ≤ V) (hVL : Real.log x * V ≤ L/τ) (hW : 0 ≤ W)
    (hWA : W ≤ A*(1+B/τ)) (hD : 0 ≤ D) (hu : 0 ≤ u) :
    (20*u*V*x^m*W + C*x^((m:ℝ)-δ) + x^m*V*(D*x^(-τ))) / (x^m / Real.log x) ≤
      (20*L*A)*u/τ*(1+B/τ) +
        (C*(Real.log x / x^δ) + (L/τ*D)*x^(-τ)) := by
  have hx0 := zero_lt_one.trans hx
  have hL := Real.log_pos hx
  have hlogV := mul_nonneg hL.le hV
  have hnon := hlogV.trans hVL
  have hw := mul_le_mul hVL hWA hW hnon
  have hD' := mul_le_mul_of_nonneg_right hVL (mul_nonneg hD (Real.rpow_nonneg hx0.le (-τ)))
  calc
    _ = 20*u*(Real.log x * V * W) + C*(Real.log x / x^δ) +
        Real.log x * V * (D*x^(-τ)) := by
      rw [Real.rpow_sub hx0,Real.rpow_natCast,div_div_eq_mul_div]
      field_simp
    _ ≤ 20*u*(L/τ * (A*(1+B/τ))) + C*(Real.log x / x^δ) +
        L/τ * (D*x^(-τ)) := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hw (by positivity)) le_rfl) hD'
    _ = _ := by ring

private theorem normalized_errors_zero (C D L : ℝ) {δ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) :
    Tendsto (fun X : ℕ => C*(Real.log X / (X:ℝ)^δ) + (L/τ*D)*(X:ℝ)^(-τ)) atTop (𝓝 0) := by
  have hlog := (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hpow := (tendsto_rpow_neg_atTop hτ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa only [Function.comp_def,mul_zero,add_zero] using (hlog.const_mul C).add (hpow.const_mul (L/τ*D))

theorem truncated_box_estimate (hn : 0 < n) (hm2 : 2 ≤ n-k)
    (e : RationalOrder n θ ≃ₐ[ℚ] K) (hθpos : 0 < θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    {b : Fin (n-k) → Fin M} (ha : 0 < a) (hac : a < c)
    (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c) (hB : 0 < B) (hBm : B < ((n-k:ℕ):ℝ)) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ u : ℕ, 3 ≤ u → ∀ τ : ℝ, 0 < τ → τ ≤ B → τ*u ≤ κ →
      ∀ l : ℝ, ∀ η : ℝ, 0 < η → ∀ᶠ X : ℕ in atTop,
        let z := ⌊(X:ℝ)^τ⌋₊
        (∑ D ∈ smallModuli K X z l ((X:ℝ)^B),
          |(∑ I ∈ preSift (window K n a c X) z D, multiplicity hn e b X I) -
            (X:ℝ)^(n-k)/(D.absNorm:ℝ) * euler (density n (n-k) θ) z|) / scale (n-k) X ≤
          C*(1/2:ℝ)^u/τ*(1+B/τ)+η := by
  let m := n-k
  have hm : m ≤ n := Nat.sub_le n k
  have hm0 : 0 < (m:ℝ) := hB.trans hBm
  let σ := (m:ℝ) - B
  have hσ : 0 < σ := sub_pos.mpr hBm
  have hσm : σ < m := sub_lt_self _ hB
  let δ := σ/(16*(m:ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨A,C,hA,hC,hpre⟩ := box_presieve_power hn hm e hm2 σ hσ hσm
  obtain ⟨L,hL,hV⟩ := box_euler_bound hn hm hm2 hθpos hθ
  obtain ⟨J,hJ,hmass⟩ := smallModuli_mass hn hm e hm2 hθpos
  let κ := (σ/(16*(m:ℝ)*(m+1)))/(A:ℝ)
  have hκ : 0 < κ := by unfold κ; positivity
  refine ⟨κ,20*L*J,hκ,by positivity,fun u hu τ hτ hτB hτu l η hη => ?_⟩
  have hbudget : τ*((A*u:ℕ):ℝ) ≤ σ/(16*(m:ℝ)*(m+1)) := by
    rw [Nat.cast_mul,mul_comm (A:ℝ),←mul_assoc]
    exact (le_div_iff₀ (by positivity : 0 < (A:ℝ))).mp hτu
  obtain ⟨D,hD,hdiff⟩ := smallModuli_mass_error hn hm e hm2 hθpos hτ l
  have htail := normalized_errors_zero C D L hδ hτ
  filter_upwards [hpre u hu τ hτ hbudget,hV τ hτ,hmass τ B l hτ hτB,hdiff,
    htail.eventually_lt_const hη,eventually_gt_atTop (1:ℕ)] with X hP hE hM hDiff hsmall hX
  intro z
  let S := smallModuli K X z l ((X:ℝ)^B)
  let V := euler (density n m θ) z
  let Y := mass hn hm e S
  let b' := fun i => blockOffset X b i + 1
  let f (D : Ideal (𝓞 K)) := ((W (rootInteger hn e) b' X z D).card:ℝ)
  have hEq (D : Ideal (𝓞 K)) :
      (∑ I ∈ preSift (window K n a c X) z D, multiplicity hn e b X I) = f D :=
    presift_multiplicity hn e ha hac hband (by omega) z D
  have hx : 1 < (X:ℝ) := by exact_mod_cast hX
  have hscale : 0 ≤ scale m X := div_nonneg (by positivity) (Real.log_pos hx).le
  have hlevel : S ⊆ MaynardTypeILevel.levelIdeals K m σ X (primorial z) :=
    smallModuli_level hX.le (by unfold σ; linarith)
  have hPV : 0 ≤ (X:ℝ)^m * V := mul_nonneg (by positivity) hE.1
  have hN := (index_replacement hn hm e X z hE.1 S f).trans
    (add_le_add (hP b' S hlevel) (mul_le_mul_of_nonneg_left (hDiff ((X:ℝ)^B)) hPV))
  have hnorm := normalize_error (x:=(X:ℝ)) (V:=V) (W:=Y) (C:=C) (δ:=δ) m hx hE.1 hE.2
    (mass_nonneg hn hm e S) hM hD.le (by positivity : 0 ≤ (1/2:ℝ)^u)
  simp_rw [hEq]
  exact (div_le_div_of_nonneg_right hN hscale).trans (hnorm.trans (add_le_add le_rfl hsmall.le))

end MaynardTruncated

namespace MaynardTruncated

open Finset Filter NumberField MaynardComparison MaynardStatement MaynardCell MaynardFrozenSeries
open MaynardMaximal MaynardSquarefree MaynardBrunSandwich MaynardPreSieve
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K] {n k θ M : ℕ} {a c B : ℝ}

private theorem triangle {x y L d : ℝ} (hx : 0<x) (hy : 0<y) (hl : 0<L) (hd : 0<d)
    (A R V W α : ℝ) :
    |A - R*(α*x/y)| / (x/L) ≤ |A-x/d*V| / (x/L) +
      |α| * (|R-y/d*W| * (L/y)) + |V-α*W| * L/d := by
  have hsplit : (A - R*(α*x/y)) / (x/L) =
      (A-x/d*V)/(x/L) + (-α)*((R-y/d*W)*(L/y)) + (V-α*W)*L/d := by
    field_simp
    ring
  rw [← abs_of_pos (div_pos hx hl), ← abs_div, hsplit]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_eq ?_
  simp only [abs_div,abs_mul,abs_neg,abs_of_pos hl,abs_of_pos hd,abs_of_pos hy,abs_of_pos hx]

noncomputable def smallPart (W : Finset (Ideal (𝓞 K))) (X z : ℕ) (l B : ℝ)
    (w : Ideal (𝓞 K) → ℝ) : ℝ :=
  ∑ S ∈ smallSets K X z l ((X:ℝ)^B), siftTerm W z w S

private theorem smallPart_bound (W : Finset (Ideal (𝓞 K))) (X z : ℕ) (l B : ℝ)
    (w : Ideal (𝓞 K) → ℝ) :
    |smallPart W X z l B w| ≤
      ∑ D ∈ smallModuli K X z l ((X:ℝ)^B), |∑ I ∈ preSift W z D, w I| := by
  have hi : Set.InjOn modulus (↑(smallSets K X z l ((X:ℝ)^B)) : Set (Finset (Ideal (𝓞 K)))) :=
    (modulus_injective K X z l).mono (fun _ h => (mem_filter.mp h).1)
  rw [smallModuli,sum_image hi]
  apply (abs_sum_le_sum_abs ..).trans_eq
  exact sum_congr rfl fun S _ => by simp [siftTerm]

private theorem smallPart_estimate (hn : 0<n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (a c B l : ℝ) (X z : ℕ) (hX : 1 < X)
    (hw : 0 < (window K n a c X).card) :
    let S := smallModuli K X z l ((X:ℝ)^B)
    let Win := window K n a c X
    let α := singularRatio K n θ (n-k)
    let U := euler (density n (n-k) θ) z
    let V := idealProduct K z
    |smallPart Win X z l B (discrepancy hn e b a c X)| / scale (n-k) X ≤
      (∑ D ∈ S, |(∑ I ∈ preSift Win z D, multiplicity hn e b X I) - (X:ℝ)^(n-k)/D.absNorm*U|) / scale (n-k) X +
      |α| * ((∑ D ∈ S, |((preSift Win z D).card:ℝ) -
        MaynardIdealPreSieve.mainTerm K n a c X z D|) * (Real.log X/Win.card)) +
      ∑ D ∈ S, |U-α*V| * Real.log X / (D.absNorm:ℝ) := by
  intro S Win α U V
  have hx : (0:ℝ)<X := Nat.cast_pos.mpr (by omega)
  have hy : 0 < (Win.card:ℝ) := Nat.cast_pos.mpr hw
  have hl := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hX)
  have hs : 0 < scale (n-k) X := div_pos (pow_pos hx _) hl
  refine (div_le_div_of_nonneg_right (smallPart_bound ..) hs.le).trans ?_
  rw [sum_div, sum_div, sum_mul, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro D hD
  have hd := (smallModuli_spec hD).1
  have hd' : 0 < (D.absNorm:ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hd))
  unfold discrepancy
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  exact triangle (pow_pos hx (n-k)) hy hl hd' _ _ U V α

theorem smallPart_arbitrarily_small (hn : 0<n) (hm2 : 2≤n-k)
    (e : RationalOrder n θ ≃ₐ[ℚ] K) (hθpos : 0<θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    {b : Fin (n-k) → Fin M} (ha : 0<a) (hac : a<c)
    (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c)
    (hB : 0<B) (hBm : B < ((n-k:ℕ):ℝ)) (l : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ᶠ X : ℕ in atTop,
      |smallPart (window K n a c X) X ⌊(X:ℝ)^τ⌋₊ l B (discrepancy hn e b a c X)| / scale (n-k) X < ε := by
  have hBn : B < (n:ℝ) := hBm.trans_le (by exact_mod_cast Nat.sub_le n k)
  obtain ⟨κ₁,C₁,hκ₁,hC₁,hbox⟩ := truncated_box_estimate hn hm2 e hθpos hθ ha hac hband hB hBm
  obtain ⟨κ₂,C₂,hκ₂,hC₂,hwin⟩ := MaynardIdealPreSieve.truncated_window_estimate K hn ha hac hB hBn
  let α := singularRatio K n θ (n-k)
  let κ := min κ₁ κ₂
  have hκ : 0 < κ := lt_min hκ₁ hκ₂
  intro ε hε
  let η := ε/(4*(1+|α|))
  have hη : 0 < η := by unfold η; positivity
  let C := C₁+|α| * C₂
  have hC : 0 < C := by unfold C; positivity
  have ht : Tendsto (fun u : ℕ => C * ((1/2:ℝ)^u / (κ/u) * (1+B/(κ/u)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (truncation_limit κ B).const_mul C
  obtain ⟨u,hu'⟩ := eventually_atTop.mp ((eventually_ge_atTop (3:ℕ)).and
    (ht.eventually_lt_const (show (0:ℝ)<ε/8 by positivity)))
  have hu := (hu' u le_rfl).1
  have hu0 : (0:ℝ)<u := by exact_mod_cast (show 0<u by omega)
  have hsub : 0 < κ/(u:ℝ) := div_pos hκ hu0
  have hscale : η + |α| * η = ε/4 := by
    rw [← one_add_mul]
    unfold η
    field_simp
  have hnear : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ≤B := by
    exact (eventually_le_nhds hB).filter_mono nhdsWithin_le_nhds
  have hnarrow : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ < κ/(u:ℝ) :=
    (gt_mem_nhds hsub).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hnear,hnarrow] with τ hτ hτB hτu
  have hτ' : 0 < τ := hτ
  let j := ⌊κ/τ⌋₊
  have huj : u ≤ j := Nat.le_floor ((le_div_iff₀ hτ').mpr
    (by rw [mul_comm]; exact ((lt_div_iff₀ hu0).mp hτu).le))
  have hj : τ*(j:ℝ) ≤ κ := by
    rw [mul_comm]
    exact (le_div_iff₀ hτ').mp (Nat.floor_le (div_pos hκ hτ').le)
  have hj' : κ/((j:ℝ)+1) ≤ τ := (div_le_iff₀ (by positivity)).mpr (by
    rw [mul_comm]
    exact ((div_lt_iff₀ hτ').mp (Nat.lt_floor_add_one (κ/τ))).le)
  have hj0 : 0 < (j:ℝ) := hu0.trans_le (Nat.cast_le.mpr huj)
  have hlow : κ/(j:ℝ) / 2 ≤ τ := by
    rw [div_div]
    have hh : κ/((j:ℝ)*2) ≤ κ/((j:ℝ)+1) :=
      div_le_div_of_nonneg_left hκ.le (by positivity) (by
        have h1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1≤j by omega)
        linarith)
    exact hh.trans hj'
  have hleft := hbox j (hu.trans huj) τ hτ' hτB (hj.trans (min_le_left ..)) l η hη
  have hright := hwin j (hu.trans huj) τ hτ' hτB (hj.trans (min_le_right ..)) η hη
  have herr := matched_main_terms (by omega) hm2 (Nat.sub_le n k) hθpos hθ e hτ' hτB l
  filter_upwards [hleft,hright,herr.eventually_lt_const (show (0:ℝ)<ε/4 by positivity),
    eventually_gt_atTop (1:ℕ)] with X h₁ h₂ h₃ hX
  have hne : 0 < (window K n a c X).card := by
    have hz : 0 < X := by omega
    exact card_pos.mpr ⟨_, cellIdeal_mem hn e ha hac hband hz (fun _ => ⟨0,hz⟩)⟩
  refine lt_of_le_of_lt (smallPart_estimate hn e b a c B l X _ hX hne) ?_
  have h₀ : C*((1/2:ℝ)^j/τ*(1+B/τ)) < ε/2 := by
    have hbound : C*((1/2:ℝ)^j/τ*(1+B/τ)) ≤
        4*(C*((1/2:ℝ)^j/(κ/j)*(1+B/(κ/j)))) := by
      have hk' := div_pos hκ hj0
      have hx := div_le_div_of_nonneg_left (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) j)
        (half_pos hk') hlow
      have hy := div_le_div_of_nonneg_left hB.le (half_pos hk') hlow
      rw [div_div_eq_mul_div] at hx hy
      rw [mul_comm B 2,mul_div_assoc] at hy
      have hyy : 1+B/τ ≤ 2*(1+B/(κ/j)) := by linarith only [hy]
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul hx hyy (by positivity) (by positivity)) hC.le).trans_eq ?_
      ring
    exact hbound.trans_lt (by linarith only [(hu' j huj).2])
  have hα : 0 ≤ |α| := abs_nonneg _
  have h₂' := mul_le_mul_of_nonneg_left (h₂ l) hα
  refine lt_of_le_of_lt (add_le_add (add_le_add h₁ h₂') h₃.le) ?_
  unfold C at h₀
  rw [show C₁*(1/2:ℝ)^j/τ*(1+B/τ)+η + |α| * (C₂*(1/2:ℝ)^j/τ*(1+B/τ)+η) =
      (C₁+|α| * C₂) * ((1/2:ℝ)^j/τ*(1+B/τ)) + (η+|α| * η) by ring, hscale]
  linarith only [h₀]

end MaynardTruncated

namespace MaynardCell

open Finset Filter NumberField MaynardStatement MaynardComparison MaynardHarman
open MaynardTruncated MaynardLocalization MaynardMaximal
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K] {n k θ M : ℕ} {a c : ℝ}

def typeIITruncation (K : Type) [Field K] [NumberField K] (n k : ℕ)
    (a c : ℝ) (w : ℕ → Ideal (𝓞 K) → ℝ) : Prop :=
  ∀ ε : ℝ, buffer n ε → ∀ᶠ τ : ℝ in 𝓝[>] 0,
    Tendsto (fun H : ℕ =>
      (∑ I ∈ window K n a c H, largeCoefficient H ⌊(H:ℝ)^τ⌋₊
        (lowerCut n k ε) ((H:ℝ)^((k:ℝ)+2*ε)) I * w H I) / scale (n-k) H)
      atTop (𝓝 0)

private theorem eventually_buffer_bounds (hk : 1 ≤ k) (hn : 4*k ≤ n) {ε : ℝ} (hε : buffer n ε) :
    0 < (k:ℝ)+2*ε ∧ (k:ℝ)+2*ε < ((n-k:ℕ):ℝ) ∧
      ∀ᶠ τ : ℝ in 𝓝[>] 0, 0<τ ∧ τ ≤ lowerCut n k ε ∧ τ*n < ((n-k:ℕ):ℝ) := by
  have hn' : (4:ℝ)*k ≤ n := by exact_mod_cast hn
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have he : ε ≤ 1/100 := by nlinarith [hε.2,hε.1]
  have hm : ((n-k:ℕ):ℝ) = (n:ℝ)-k := Nat.cast_sub (by omega)
  have hcut : 0 < lowerCut n k ε := by unfold lowerCut; linarith
  have hs : 0 < ((n-k:ℕ):ℝ)/(n:ℝ) := div_pos (by rw [hm];linarith) (by linarith)
  refine ⟨by linarith [hε.1],by rw [hm];linarith,?_⟩
  filter_upwards [self_mem_nhdsWithin,(eventually_le_nhds hcut).filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds hs).filter_mono nhdsWithin_le_nhds] with τ hτ hl hu
  exact ⟨hτ,hl,(lt_div_iff₀ (show (0:ℝ)<n by linarith)).mp hu⟩

private theorem add_small {x y z r : ℝ} (h : x = y+z)
    (h₁ : |y| < r/2) (h₂ : |z| < r/2) : |x| < r := by
  rw [h]
  exact (abs_add_le ..).trans_lt (by linarith)

theorem initial_sift_of_typeII (hk : 1 ≤ k) (hn : 4*k ≤ n)
    (e : RationalOrder n θ ≃ₐ[ℚ] K) (hθpos : 0<θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    {b : Fin (n-k) → Fin M} (ha : 0<a) (hac : a<c)
    (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c)
    (htype : typeIITruncation K n k a c (discrepancy (by omega) e b a c)) :
    initialSiftEstimate K n k a c (discrepancy (by omega) e b a c) := by
  intro ε hε
  let hn' : 0<n := by omega
  let B := (k:ℝ)+2*ε
  let l := lowerCut n k ε
  let w := discrepancy hn' e b a c
  obtain ⟨hB,hBm,ht⟩ := eventually_buffer_bounds hk hn hε
  apply Metric.tendsto_nhds.mpr
  intro η hη
  have hsmall := smallPart_arbitrarily_small hn' (by omega) e hθpos hθ ha hac hband
    hB hBm l (η/2) (half_pos hη)
  obtain ⟨τ,⟨hτ,hl,hcut⟩,h₁,h₂⟩ := (ht.and (hsmall.and (htype ε hε))).exists
  have hp := presieve_loss_limit hn' e (by omega) hθpos ha hac hband hτ hl hcut
  have herr := hp.add h₂
  rw [zero_add] at herr
  filter_upwards [h₁, Metric.tendsto_nhds.mp herr _ (half_pos hη),
    eventually_gt_atTop (1:ℕ)] with H hsmallH herrH hH
  rw [Real.dist_eq,sub_zero] at herrH ⊢
  let z := ⌊(H:ℝ)^τ⌋₊
  let A := window K n a c H
  let L := lowSum A n k ε H (w H)
  let S := smallPart A H z l B (w H)
  let T := ∑ I ∈ A, largeCoefficient H z l ((H:ℝ)^B) I * w H I
  let R := ∑ I ∈ (siftIdeals A H l).filter (fun I => (primorial z).Coprime I.absNorm), w H I
  have hR : R = S+T := by
    rw [show T = _ from (weighted_large_sum A H z l ((H:ℝ)^B) (w H)).symm]
    exact separated_sift A (by exact_mod_cast hH) z l _ _
  have hscale : 0 < scale (n-k) H :=
    div_pos (by positivity) (Real.log_pos (by exact_mod_cast hH))
  have hs : |S / scale (n-k) H| < η/2 := by
    rw [abs_div,abs_of_pos hscale]
    exact hsmallH
  have heq : L / scale (n-k) H = S / scale (n-k) H +
      ((L-R)/scale (n-k) H + T / scale (n-k) H) := by rw [hR];ring
  exact add_small heq hs herrH

theorem positive_limit_of_typeII (hk : 1 ≤ k) (hn : 4*k ≤ n)
    (hθ2 : 2 ≤ θ) (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (e : RationalOrder n θ ≃ₐ[ℚ] K)
    (hinput : ∀ M, 0<M → ∀ b ∈ positiveBoxes n k θ M, ∀ a c, 0<a → a<c →
      MaynardCell.inBand (n:=n) (k:=k) θ b a c →
      let w := discrepancy (by omega) e b a c
      typeIITruncation K n k a c w ∧ typeIIBandEstimate K n k a c w) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (normalized n k θ) atTop (𝓝 L) := by
  apply positive_limit_of_sieve_estimates hk hn hθ2 hθ e
  intro M hM b hb a c ha hac hi
  obtain ⟨ht,hb'⟩ := hinput M hM b hb a c ha hac hi
  exact ⟨initial_sift_of_typeII hk hn e (by omega) hθ ha hac hi ht,hb'⟩

end MaynardCell
