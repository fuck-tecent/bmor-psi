import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.TruncatedWindowEstimate
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.MixedOrbitWindow
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.QuantitativeEuler
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.ModulusMainTerm

namespace MaynardComplexSift

open NumberField Finset MaynardPrimeSupport MaynardSquarefreeNormSupport
open MaynardBrunSandwich MaynardWeightedResidues MaynardIdealPreSieve
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {E : ℝ}

private theorem prime_above {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 K)} (hP : P ∈ above K p) :
    Prime P := by
  have h := (mem_above K).mp hP
  exact Ideal.prime_of_isPrime
    (Ideal.ne_bot_of_mem_primesOver (Ideal.span_singleton_eq_bot.not.mpr
      (Int.natCast_ne_zero.mpr hp.ne_zero)) h) h.1

private theorem above_card (K : Type) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) :
    (above K p).card ≤ Module.finrank ℚ K := by
  let J : Ideal ℤ := Ideal.span {(p:ℤ)}
  let _ : J.IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)
  have hs : (↑(above K p) : Set (Ideal (𝓞 K))) = J.primesOver (𝓞 K) := by
    ext P
    exact mem_above K
  rw [← Set.ncard_coe_finset,hs]
  exact MaynardPureNorm.primes_above_card_le K J

omit [NumberField K] in
private theorem combine_dvd {P D I : Ideal (𝓞 K)} (hp : Prime P) (hd : ¬P ∣ D) :
    D*P ∣ I ↔ D ∣ I ∧ P ∣ I := by
  constructor
  · exact fun h => ⟨(dvd_mul_right ..).trans h, (dvd_mul_left ..).trans h⟩
  · rintro ⟨⟨J,rfl⟩,h⟩
    exact mul_dvd_mul_left _ ((hp.dvd_or_dvd h).resolve_left hd)

private def selected (S T : Finset (Ideal (𝓞 K))) (D : Ideal (𝓞 K)) :
    Finset (Ideal (𝓞 K)) :=
  S.filter (fun I => D ∣ I ∧ ∃ P ∈ T, P ∣ I)

omit [NumberField K] in
private theorem selected_insert (S T : Finset (Ideal (𝓞 K))) (w : Ideal (𝓞 K) → ℂ)
    {P D : Ideal (𝓞 K)} (hp : Prime P) (hd : ¬P ∣ D) :
    (∑ I ∈ selected S (insert P T) D, w I) + (∑ I ∈ selected S T (D*P), w I) =
      (∑ I ∈ S with D*P ∣ I, w I) + ∑ I ∈ selected S T D, w I := by
  let A := S.filter (fun I => D*P ∣ I)
  let B := selected S T D
  have hu : A ∪ B = selected S (insert P T) D := by
    ext I
    simp only [A,B,selected,mem_union,mem_filter,combine_dvd hp hd,exists_mem_insert]
    tauto
  have hi : A ∩ B = selected S T (D*P) := by
    ext I
    simp only [A,B,selected,mem_inter,mem_filter,combine_dvd hp hd]
    tauto
  rw [←hu,←hi]
  exact sum_union_inter

private theorem selected_bound (S : Finset (Ideal (𝓞 K))) (w : Ideal (𝓞 K) → ℂ)
    (R : Ideal (𝓞 K) → Prop) (hrow : ∀ D, R D → ‖∑ I ∈ S with D ∣ I, w I‖ ≤ E)
    (T : Finset (Ideal (𝓞 K))) (hT : ∀ P ∈ T, Prime P)
    (hstable : ∀ D, R D → ∀ P ∈ T, R (D*P)) (D : Ideal (𝓞 K)) (hD : R D)
    (havoid : ∀ P ∈ T, ¬P ∣ D) :
    ‖∑ I ∈ selected S T D, w I‖ + E ≤ (2:ℝ)^T.card * E := by
  induction T using Finset.induction_on generalizing D with
  | empty => simp [selected]
  | @insert P T hp ih =>
    have hpr := hT P (mem_insert_self ..)
    have hnd := havoid P (mem_insert_self ..)
    have hT' : ∀ Q ∈ T, Prime Q := fun Q hQ => hT Q (mem_insert_of_mem hQ)
    have hs : ∀ J, R J → ∀ Q ∈ T, R (J*Q) :=
      fun J hJ Q hQ => hstable J hJ Q (mem_insert_of_mem hQ)
    have hD' := hstable D hD P (mem_insert_self ..)
    have hn : ∀ Q ∈ T, ¬Q ∣ D := fun Q hq => havoid Q (mem_insert_of_mem hq)
    have hn' (Q : Ideal (𝓞 K)) (hq : Q ∈ T) : ¬Q ∣ D*P := by
      intro hd
      have hqp := ((hT' Q hq).dvd_or_dvd hd).resolve_left (hn Q hq)
      have he := associated_iff_eq.mp ((hT' Q hq).associated_of_dvd hpr hqp)
      exact hp (he ▸ hq)
    have hc := ih hT' hs D hD hn
    have he := ih hT' hs (D*P) hD' hn'
    have hb := hrow (D*P) hD'
    rw [eq_sub_of_add_eq (selected_insert S T w hpr hnd),card_insert_of_notMem hp,pow_succ]
    have hu := (norm_sub_le ((∑ I ∈ S with D*P ∣ I, w I) + ∑ I ∈ selected S T D, w I)
      (∑ I ∈ selected S T (D*P), w I)).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith only [hu,hb,hc,he]


private def rows (S : Finset (Ideal (𝓞 K))) (P : Finset ℕ) :
    Finset (Ideal (𝓞 K)) :=
  S.filter fun I => ∀ p ∈ P, p ∣ I.absNorm

private def avoids (P : Finset ℕ) (D : Ideal (𝓞 K)) : Prop :=
  D ≠ ⊥ ∧ ∀ p ∈ P, ∀ J ∈ above K p, ¬J ∣ D

private theorem avoids_mul {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {p : ℕ} (hp : p.Prime) (hpP : p ∉ P) (D : Ideal (𝓞 K)) (hD : avoids P D)
    (J : Ideal (𝓞 K)) (hJ : J ∈ above K p) : avoids P (D*J) := by
  have hpr := prime_above hp hJ
  refine ⟨mul_ne_zero hD.1 hpr.ne_zero, ?_⟩
  intro q hq Q hQ hdiv
  have hprime := prime_above (hP q hq) hQ
  have he := associated_iff_eq.mp
    (hprime.associated_of_dvd hpr ((hprime.dvd_or_dvd hdiv).resolve_left (hD.2 q hq Q hQ)))
  have hpq : p=q := (below_of_mem_above K (he ▸ hJ : Q ∈ above K p)).symm.trans (below_of_mem_above K hQ)
  exact hpP (hpq ▸ hq)

private theorem row_insert (S : Finset (Ideal (𝓞 K))) (D : Ideal (𝓞 K))
    (P : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    (rows S (insert p P)).filter (fun I => D ∣ I) = selected (rows S P) (above K p) D := by
  ext I
  simp only [rows,selected,mem_filter,forall_mem_insert,dvd_norm_iff hp]
  tauto

private theorem all_rows (S : Finset (Ideal (𝓞 K))) (w : Ideal (𝓞 K) → ℂ) (hE : 0 ≤ E)
    (hD : ∀ D : Ideal (𝓞 K), D ≠ ⊥ → ‖∑ I ∈ S with D ∣ I, w I‖ ≤ E)
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (D : Ideal (𝓞 K)) (ha : avoids P D) :
    ‖∑ I ∈ rows S P with D ∣ I, w I‖ ≤ (∏ p ∈ P, (p:ℝ))^(Module.finrank ℚ K)*E := by
  induction P using Finset.induction_on generalizing D with
  | empty => simpa [rows] using hD D ha.1
  | @insert p P hpP ih =>
    have hp := hP p (mem_insert_self ..)
    have hP' : ∀ q ∈ P, Nat.Prime q := fun q hq => hP q (mem_insert_of_mem hq)
    let B := (∏ q ∈ P, (q:ℝ))^(Module.finrank ℚ K)*E
    have hb : 0 ≤ B := mul_nonneg (pow_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _) _) hE
    have hh : avoids P D := ⟨ha.1,fun q hq => ha.2 q (mem_insert_of_mem hq)⟩
    have h := selected_bound (rows S P) w (avoids P) (ih hP') (above K p)
      (fun _ h => prime_above hp h) (avoids_mul hP' hp hpP) D hh (ha.2 p (mem_insert_self ..))
    have hpow : (2:ℝ)^(above K p).card ≤ (p:ℝ)^(Module.finrank ℚ K) := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (above_card K hp)).trans
        (Nat.pow_le_pow_left hp.two_le _)
    rw [row_insert S D P hp,prod_insert hpP,mul_pow,mul_assoc]
    exact (le_add_of_nonneg_right hb).trans (h.trans (mul_le_mul_of_nonneg_right hpow hb))

theorem norm_rows (S : Finset (Ideal (𝓞 K))) (w : Ideal (𝓞 K) → ℂ)
    (hD : ∀ D : Ideal (𝓞 K), D ≠ ⊥ → ‖∑ I ∈ S with D ∣ I, w I‖ ≤ E)
    {d : ℕ} (hd : Squarefree d) :
    ‖∑ I ∈ S with d ∣ I.absNorm, w I‖ ≤ (d:ℝ)^(Module.finrank ℚ K)*E := by
  have hone : (1 : Ideal (𝓞 K)) ≠ ⊥ := one_ne_zero
  have hE : 0 ≤ E := (norm_nonneg _).trans (hD 1 hone)
  have ha : avoids d.primeFactors (1 : Ideal (𝓞 K)) :=
    ⟨hone,fun _ hp _ hJ => (prime_above (Nat.prime_of_mem_primeFactors hp) hJ).not_dvd_one⟩
  have h := all_rows S w hE hD d.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp) 1 ha
  have he : rows S d.primeFactors = S.filter (fun I => d ∣ I.absNorm) := by
    apply filter_congr
    intro I _
    constructor
    · intro hf
      have ht := Finset.prod_primes_dvd I.absNorm
        (s:=d.primeFactors) (fun _ h => (Nat.prime_of_mem_primeFactors h).prime) hf
      rwa [Nat.prod_primeFactors_of_squarefree hd] at ht
    · exact fun h _ hp => (Nat.mem_primeFactors.mp hp).2.1.trans h
  have hn : (∏ p ∈ d.primeFactors, (p:ℝ)) = d := by
    rw [←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hd]
  simpa only [one_dvd,filter_true,he,hn] using h


variable {z Z u T : ℕ} {V : ℝ} {wl wh : ℕ → ℝ}

def roughWeight (z : ℕ) (I : Ideal (𝓞 K)) : ℝ :=
  if (primorial z).Coprime I.absNorm then 1 else 0

theorem roughWeight_nonneg (z : ℕ) (I : Ideal (𝓞 K)) : 0 ≤ roughWeight z I := by
  unfold roughWeight
  split <;> norm_num

theorem roughWeight_le (z : ℕ) (I : Ideal (𝓞 K)) : roughWeight z I ≤ 1 := by
  unfold roughWeight
  split <;> norm_num

private theorem sieve_sum (S : Finset (Ideal (𝓞 K))) (w : Ideal (𝓞 K) → ℂ)
    (f : ℕ → ℝ) (T : ℕ) :
    (∑ I ∈ S, (sieveWeight f T I.absNorm:ℂ) * w I) =
      ∑ d ∈ Icc 1 T, (f d:ℂ) * ∑ I ∈ S with d ∣ I.absNorm, w I := by
  simp only [sieveWeight,Complex.ofReal_sum,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_filter,mul_sum]
  exact sum_congr rfl (fun I _ => by split <;> simp)

open R32JT in
theorem sieve_sum_bound (S : Finset (Ideal (𝓞 K))) (w : Ideal (𝓞 K) → ℂ)
    (hD : ∀ D : Ideal (𝓞 K), D ≠ ⊥ → ‖∑ I ∈ S with D ∣ I, w I‖ ≤ E)
    (hw : Supported z Z wl) (T : ℕ) :
    ‖∑ I ∈ S, (sieveWeight wl T I.absNorm:ℂ)*w I‖ ≤ E*(T:ℝ)^(Module.finrank ℚ K+1) := by
  have hE := (norm_nonneg _).trans (hD 1 one_ne_zero)
  rw [sieve_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _d ∈ Icc 1 T, (T:ℝ)^(Module.finrank ℚ K)*E := by
      apply sum_le_sum
      intro d hd
      by_cases hz : wl d = 0
      · rw [hz,Complex.ofReal_zero,zero_mul,norm_zero]
        positivity
      have hdT : (d:ℝ) ≤ T := by exact_mod_cast (mem_Icc.mp hd).2
      have hsf := (squarefree_primorial z).squarefree_of_dvd (hw.support d hz).1
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      apply (mul_le_of_le_one_left (norm_nonneg _) (hw.small d)).trans
      exact (norm_rows S w hD hsf).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hdT _) hE)
    _ = _ := by rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,pow_succ]; ring

theorem complex_sandwich (S : Finset (Ideal (𝓞 K))) (w : Ideal (𝓞 K) → ℂ)
    (hw : ∀ I ∈ S, ‖w I‖ ≤ 1) (hV : 0 ≤ V) (hE : 0 ≤ E)
    (hD : ∀ D : Ideal (𝓞 K), D ≠ ⊥ → ‖∑ I ∈ S with D ∣ I, w I‖ ≤ E)
    (hrow : ∀ d : ℕ, d ∣ primorial z →
      |((S.filter (fun I => d ∣ I.absNorm)).card:ℝ) -
        V * ArithmeticFunction.prodPrimeFactors (localDensity K) d| ≤ E*(d:ℝ)^Module.finrank ℚ K)
    (hwl : Supported z Z wl) (hwh : Supported z Z wh)
    (hs : ∀ n : ℕ, sieveWeight wl T n ≤ (if (primorial z).Coprime n then (1:ℝ) else 0) ∧
      (if (primorial z).Coprime n then (1:ℝ) else 0) ≤ sieveWeight wh T n)
    (hl : MainEstimate (localDensity K) z u T wl) (hh : MainEstimate (localDensity K) z u T wh) :
    ‖∑ I ∈ S, (roughWeight z I:ℂ) * w I‖ ≤
      40*(1/2:ℝ)^u * (V*euler (localDensity K) z) + 3*E*(T:ℝ)^(Module.finrank ℚ K+1) := by
  let A := ∑ I ∈ S, (roughWeight z I:ℂ) * w I
  let B := ∑ I ∈ S, (sieveWeight wl T I.absNorm:ℂ) * w I
  have hlo := (abs_le.mp (weighted_remainder K S hV hE hrow hwl hl)).1
  have hhi := (abs_le.mp (weighted_remainder K S hV hE hrow hwh hh)).2
  have hdiff : ‖A-B‖ ≤ (∑ I ∈ S, sieveWeight wh T I.absNorm) -
      ∑ I ∈ S, sieveWeight wl T I.absNorm := by
    unfold A B
    rw [←sum_sub_distrib,←sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro I hI
    have h₁ : sieveWeight wl T I.absNorm ≤ roughWeight z I := (hs _).1
    have h₂ : roughWeight z I ≤ sieveWeight wh T I.absNorm := (hs _).2
    rw [← sub_mul,←Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr h₁)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr h₁) (hw I hI)).trans (sub_le_sub h₂ le_rfl)
  apply (norm_le_norm_sub_add A B).trans
  apply (add_le_add hdiff (sieve_sum_bound S w hD hwl T)).trans
  linarith only [hlo,hhi]

end
end MaynardComplexSift

namespace MaynardComplexSift

open NumberField CMGold Finset MaynardClassOrbit MaynardClassPower MaynardClassChar
open MaynardFiniteRay MaynardMixedModes MaynardBrunSandwich MaynardIdealPreSieve
open MaynardTruncated MaynardSquarefreeNormSupport MaynardQuantitativeBrun
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)}
variable {J : (Ideal (𝓞 K))⁰} {X E C : ℝ}

theorem class_multiples (J D : (Ideal (𝓞 K))⁰) (hX : 0 ≤ X) :
    (classBall J ⌊X⌋₊).filter (fun I => D.val ∣ I) =
      (classBall (D*J) ⌊X/D.val.absNorm⌋₊).image (fun I => D.val*I) := by
  have hD := nonZeroDivisors.coe_ne_zero D
  have hp : 0 < (D.val.absNorm:ℝ) := Nat.cast_pos.mpr (CMGold.absNorm_pos hD)
  have he (I : Ideal (𝓞 K)) :
      D.val * I ∈ classBall J ⌊X⌋₊ ↔ I ∈ classBall (D*J) ⌊X/D.val.absNorm⌋₊ := by
    by_cases hi : I = 0
    · simp [hi,classBall,mem_idealBall]
    let I' : (Ideal (𝓞 K))⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero hi⟩
    change (D*I').val ∈ classBall J ⌊X⌋₊ ↔ I'.val ∈ classBall (D*J) _
    rw [mem_classBall,mem_classBall,Nat.le_floor_iff hX,Nat.le_floor_iff (by positivity),
      le_div_iff₀ hp,Submonoid.coe_mul,map_mul,Nat.cast_mul,mul_comm (D.val.absNorm:ℝ),
      map_mul,map_mul,mul_inv_rev,mul_comm (ClassGroup.mk0 J)⁻¹,eq_inv_mul_iff_mul_eq]
  ext I
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨h,L,rfl⟩
    exact ⟨L,(he L).mp h,rfl⟩
  · rintro ⟨L,h,rfl⟩
    exact ⟨(he L).mpr h,dvd_mul_right ..⟩

theorem class_zero (J : (Ideal (𝓞 K))⁰) : classBall J 0 = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun I hI => ?_
  obtain ⟨h,hle⟩ := mem_idealBall.mp (mem_filter.mp hI).1
  exact (CMGold.absNorm_pos h).not_ge hle

theorem class_row_count (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℝ, 1 ≤ X → ∀ J : (Ideal (𝓞 K))⁰, ∀ D : Ideal (𝓞 K), D ≠ 0 →
      |(((classBall J ⌊X⌋₊).filter fun I => D ∣ I).card:ℝ) -
        X * classDensity K / (D.absNorm:ℝ)| ≤ C*X^(1-saving K) := by
  obtain ⟨C,hC,h⟩ := class_count_power K
  have hd := classDensity_pos K
  have hs : 0 ≤ 1-saving K := by linarith [(saving_bounds K).2]
  refine ⟨max C (classDensity K),hC.trans (le_max_left ..),fun X hX J D hD => ?_⟩
  let D' : (Ideal (𝓞 K))⁰ := ⟨D,mem_nonZeroDivisors_of_ne_zero hD⟩
  have hD1 : 1 ≤ (D.absNorm:ℝ) := by exact_mod_cast CMGold.absNorm_pos hD
  have hX0 := zero_lt_one.trans_le hX
  have hD0 := zero_lt_one.trans_le hD1
  have hX' := div_nonneg hX0.le hD0.le
  rw [class_multiples J D' hX0.le,card_image_of_injective _
    (fun _ _ he => mul_left_cancel₀ hD he),mul_div_right_comm]
  by_cases h1 : 1 ≤ X/D.absNorm
  · apply (h _ h1 (D'*J)).trans
    exact mul_le_mul (le_max_left ..) (Real.rpow_le_rpow hX' (div_le_self hX0.le hD1) hs)
      (by positivity) (hd.le.trans (le_max_right ..))
  have he : ⌊X/(D'.val.absNorm:ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (lt_of_not_ge h1)
  rw [he,class_zero,card_empty,Nat.cast_zero,zero_sub,abs_neg,abs_of_nonneg (mul_nonneg hX' hd.le)]
  exact ((mul_le_of_le_one_left hd.le (le_of_not_ge h1)).trans (le_max_right ..)).trans
    (le_mul_of_one_le_right (hd.le.trans (le_max_right ..)) (Real.one_le_rpow hX hs))


theorem class_row_twist (J : (Ideal (𝓞 K))⁰) (hX : 1 ≤ X)
    (ξ : Ideal (𝓞 K) →*₀ ℂ) (hξ : ∀ I, ‖ξ I‖ ≤ 1) (hC : 0 ≤ C)
    (hb : ∀ ρ : Character K, DirBound (idealTwist ρ * ξ) (saving K) C)
    (D : Ideal (𝓞 K)) (hD : D ≠ 0) :
    ‖∑ I ∈ classBall J ⌊X⌋₊ with D ∣ I, ξ I‖ ≤ C * X^(1-saving K) := by
  let D' : (Ideal (𝓞 K))⁰ := ⟨D,mem_nonZeroDivisors_of_ne_zero hD⟩
  have hD1 : 1 ≤ (D.absNorm:ℝ) := by exact_mod_cast CMGold.absNorm_pos hD
  have hX0 := zero_lt_one.trans_le hX
  have hD0 := zero_lt_one.trans_le hD1
  have hX' := div_nonneg hX0.le hD0.le
  have hs : 0 ≤ 1-saving K := by linarith [(saving_bounds K).2]
  rw [class_multiples J D' hX0.le,sum_image (Function.Injective.injOn
    (show Function.Injective (fun I => D'.val*I) from fun _ _ he => mul_left_cancel₀ hD he))]
  simp only [map_mul,←Finset.mul_sum]
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (hξ D)).trans
  by_cases hN : 1 ≤ ⌊X/(D'.val.absNorm:ℝ)⌋₊
  · apply class_projection_plain
    intro ρ
    apply (hb ρ _ hN).trans
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
      ((Nat.floor_le hX').trans (div_le_self hX0.le hD1)) hs) hC
  rw [show ⌊X/(D'.val.absNorm:ℝ)⌋₊ = 0 by omega,class_zero,sum_empty,norm_zero]
  positivity

open R32JT in
theorem class_norm_rows (J : (Ideal (𝓞 K))⁰) {V E : ℝ}
    (hD : ∀ D : Ideal (𝓞 K), D ≠ 0 →
      |(((classBall J ⌊X⌋₊).filter fun I => D ∣ I).card:ℝ) -
        V/(D.absNorm:ℝ)| ≤ E) (z d : ℕ) (hd : d ∣ primorial z) :
    |(((classBall J ⌊X⌋₊).filter (fun I => d ∣ I.absNorm)).card:ℝ) -
        V * ArithmeticFunction.prodPrimeFactors (localDensity K) d| ≤ E*(d:ℝ)^Module.finrank ℚ K := by
  have hsf := (squarefree_primorial z).squarefree_of_dvd hd
  rw [ArithmeticFunction.prodPrimeFactors_apply hsf.ne_zero,mul_comm E]
  exact norm_support_error K _ (fun I h => (mem_idealBall.mp (mem_filter.mp h).1).1) hD hsf

theorem rough_coprime {z : ℕ} (hd : d ≠ 0) (hsize : d.absNorm ≤ z)
    {I : Ideal (𝓞 K)} (hc : (primorial z).Coprime I.absNorm) : IsCoprime I d := by
  have h : I.absNorm.Coprime d.absNorm := by
    apply Nat.coprime_of_dvd'
    intro p hp hI hD
    have hle := (Nat.le_of_dvd (CMGold.absNorm_pos hd) hD).trans hsize
    exact (hp.coprime_iff_not_dvd.mp (hc.of_dvd_left (hp.dvd_primorial_iff.mpr hle)) hI).elim
  have hdiv : (I ⊔ d).absNorm ∣ I.absNorm.gcd d.absNorm :=
    Nat.dvd_gcd (map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr le_sup_left))
      (map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr le_sup_right))
  rw [h.gcd_eq_one] at hdiv
  exact Ideal.isCoprime_iff_sup_eq.mpr (Ideal.absNorm_eq_one_iff.mp (Nat.eq_one_of_dvd_one hdiv))

theorem class_card_le (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → ∀ J : (Ideal (𝓞 K))⁰, ((classBall J ⌊X⌋₊).card:ℝ) ≤ C*X := by
  obtain ⟨C,hC,h⟩ := class_count_power K
  have hc := zero_lt_one.trans_le hC
  have hr := classDensity_pos K
  refine ⟨C + classDensity K,by positivity,fun X hX J => ?_⟩
  have he := (abs_le.mp (h X hX J)).2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_self_of_one_le hX (sub_le_self _ (saving_bounds K).1.le)) hc.le)
  linarith only [he]

end
end MaynardComplexSift

namespace MaynardComplexSift

open NumberField CMGold Finset MaynardClassOrbit MaynardClassPower MaynardClassChar
open MaynardFiniteRay MaynardMixedModes MaynardBrunSandwich MaynardIdealPreSieve
open MaynardTruncated MaynardQuantitativeBrun
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)}
variable {J : (Ideal (𝓞 K))⁰} {X E C L : ℝ} {z N : ℕ}
variable {g : Ideal (𝓞 K) → 𝓞 K} {χ : MulChar (𝓞 K ⧸ d) ℂ} {ψ : Arch K → ℂ}

theorem product_eq (K : Type) [Field K] [NumberField K] (z : ℕ) :
    euler (localDensity K) z = idealProduct K z := by
  simp only [euler,localDensity,sub_sub_cancel,idealProduct]

private theorem principal_cross (hd : d ≠ 0) (hsize : d.absNorm ≤ z)
    (hc : IsCoprime J.val d) (hg : HasGenerators J g) (ht : TrivialOnLattice ψ) :
    ‖∑ I ∈ classBall J N, cross (roughWeight z) (idealProduct K z)
        (1:MulChar (𝓞 K ⧸ d) ℂ) g I * ψ (emb (g I))‖ =
      |(((classBall J N).filter fun I => (primorial z).Coprime I.absNorm).card:ℝ) -
        ((classBall J N).card:ℝ)*idealProduct K z| := by
  have he (I) (hi : I ∈ classBall J N) :
      cross (roughWeight z) (idealProduct K z) (1:MulChar (𝓞 K ⧸ d) ℂ) g I * ψ (emb (g I)) =
      (((if (primorial z).Coprime I.absNorm then (1:ℝ) else 0) - idealProduct K z:ℝ):ℂ) := by
    obtain ⟨hn,hI⟩ := hg.on_ball hi
    rw [ht _ hn,mul_one,cross,ite_eq_left rfl,Complex.ofReal_sub,roughWeight]
    by_cases h : (primorial z).Coprime I.absNorm
    · have hu : IsUnit (Ideal.Quotient.mk d (g I)) := by
        rw [unit_residue,←hI]
        exact IsCoprime.mul_left_iff.mpr ⟨rough_coprime hd hsize h,hc⟩
      rw [MulChar.one_apply hu,mul_one]
    · simp [h]
  rw [sum_congr rfl he,←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,sum_sub_distrib,
    ←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]

private theorem nonprincipal_cross {ξ : Ideal (𝓞 K) →*₀ ℂ}
    (hd : d ≠ 0) (hψ : GoodMode ψ L) (hg : HasGenerators J g) (hξ : AngularRealizes χ ψ ξ)
    (hE : 0 ≤ E) (hplain : χ = 1 → ‖∑ I ∈ classBall J N, ψ (emb (g I))‖ ≤ E) :
    ‖∑ I ∈ classBall J N, cross (roughWeight z) (idealProduct K z) χ g I * ψ (emb (g I))‖ ≤
      ‖∑ I ∈ classBall J N, (roughWeight z I:ℂ)*ξ I‖ + E := by
  let q := if χ = 1 then (idealProduct K z:ℂ) else 0
  have he : (∑ I ∈ classBall J N, cross (roughWeight z) (idealProduct K z) χ g I * ψ (emb (g I))) =
      ξ J.val * (∑ I ∈ classBall J N, (roughWeight z I:ℂ)*ξ I) -
        q * ∑ I ∈ classBall J N, ψ (emb (g I)) := by
    rw [mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro I hi
    obtain ⟨hn,hI⟩ := hg.on_ball hi
    rw [cross,sub_mul,mul_assoc,←hξ _ hn,←hI,map_mul]
    unfold q
    ring
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul]
  apply add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hξ.norm_le hd hψ _))
  unfold q
  by_cases hp : χ = 1
  · rw [ite_eq_left hp,Complex.norm_of_nonneg (idealProduct_pos K z).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (idealProduct_le_one K z)).trans (hplain hp)
  rw [ite_eq_right hp,norm_zero,zero_mul]
  exact hE

theorem rough_cross_mass (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → ∀ (d : Ideal (𝓞 K)), d ≠ 0 →
      ∀ (χ : MulChar (𝓞 K ⧸ d) ℂ) (g : Ideal (𝓞 K) → 𝓞 K) (J : (Ideal (𝓞 K))⁰) (z : ℕ),
      (∑ I ∈ classBall J ⌊X⌋₊, ‖cross (roughWeight z) (idealProduct K z) χ g I‖) ≤ C*X := by
  obtain ⟨C,hC,h⟩ := class_card_le K
  refine ⟨2*C,by positivity,fun X hX d hd χ g J z => ?_⟩
  let : Finite (𝓞 K ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  let : Fintype (𝓞 K ⧸ d) := Fintype.ofFinite _
  calc
    _ ≤ ∑ _I ∈ classBall J ⌊X⌋₊, (2:ℝ) := by
      apply sum_le_sum
      intro I _
      unfold cross
      apply (norm_sub_le _ _).trans
      rw [norm_mul,Complex.norm_of_nonneg (roughWeight_nonneg z I),show (2:ℝ) = 1+1 by norm_num]
      apply add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (roughWeight_le z I)).trans
        (MaynardExceptional.character_norm_le_one _ _))
      split
      · rw [Complex.norm_of_nonneg (idealProduct_pos K z).le]
        exact idealProduct_le_one K z
      simp
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_comm,mul_assoc]
      exact mul_le_mul_of_nonneg_left (h X hX J) (by norm_num)


theorem rough_mode_finite (K : Type) [Field K] [NumberField K] :
    ∃ A z₀ M : ℕ, ∃ C : ℝ, 0 < A ∧ 1 ≤ C ∧
      ∀ u : ℕ, 3 ≤ u → ∀ z : ℕ, z₀ ≤ z → ∀ T : ℕ, 1 ≤ T → z^(A*u) ≤ T →
      ∀ X : ℝ, 1 ≤ X → ∀ d : Ideal (𝓞 K), d ≠ 0 → d.absNorm ≤ z →
      ∀ (χ : MulChar (𝓞 K ⧸ d) ℂ) {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
      (∀ u : (𝓞 K)ˣ, χ (Ideal.Quotient.mk d u) * ψ (emb (u:𝓞 K)) = 1) →
      ∀ {J : (Ideal (𝓞 K))⁰}, IsCoprime J.val d →
      ∀ {g : Ideal (𝓞 K) → 𝓞 K}, HasGenerators J g →
      ‖∑ I ∈ classBall J ⌊X⌋₊, cross (roughWeight z) (idealProduct K z) χ g I * ψ (emb (g I))‖ ≤
        40*(1/2:ℝ)^u * (X*classDensity K) +
          4*(C*L*(d.absNorm:ℝ)^M * X^(1-saving K))*(T:ℝ)^(Module.finrank ℚ K+1) := by
  obtain ⟨A,z₀,hA,hbrun⟩ := brun_sandwich (localDensity K) (local_bounds K)
    (Y₀:=0) (K:=(Module.finrank ℚ K:ℝ)) (fun _ _ hp => local_density_le K hp)
  obtain ⟨C₀,h₀,hcount⟩ := class_row_count K
  obtain ⟨C₁,M,h₁,hang⟩ := angular_dir_bound K
  obtain ⟨C₂,h₂,hplain⟩ := plain_mode_power K
  let C := max C₀ (max C₁ C₂)
  have hc₀ : C₀ ≤ C := le_max_left ..
  have hc₁ : C₁ ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hc₂ : C₂ ≤ C := (le_max_right ..).trans (le_max_right ..)
  have hC := h₀.trans hc₀
  refine ⟨A,z₀,M,C,hA,hC,?_⟩
  intro u hu z hz T hT hbudget X hX d hd hsize χ ψ L hψ hv J hc g hg
  obtain ⟨wl,wh,hwl,hwh,hws⟩ := hbrun u hu z hz
  obtain ⟨hs,hl,hh⟩ := hws T hbudget
  let S := classBall J ⌊X⌋₊
  let V := X*classDensity K
  let R := C*L*(d.absNorm:ℝ)^M
  let E := R*X^(1-saving K)
  let b := (T:ℝ)^(Module.finrank ℚ K+1)
  have hd1 : 1 ≤ (d.absNorm:ℝ) := by exact_mod_cast CMGold.absNorm_pos hd
  have hl1 := hψ.one_le
  have hl0 := zero_lt_one.trans_le hl1
  have hx0 := zero_lt_one.trans_le hX
  have hC0 := zero_lt_one.trans_le hC
  have hR : C*L ≤ R := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hd1)
  have hR0 := (mul_pos hC0 hl0).trans_le hR
  have hC' := (le_mul_of_one_le_right hC0.le hl1).trans hR
  have hE : 0 ≤ E := by unfold E; positivity
  have hV : 0 ≤ V := mul_nonneg hx0.le (classDensity_pos K).le
  have hb : 1 ≤ b := one_le_pow₀ (by exact_mod_cast hT)
  have hEb : E ≤ E*b := le_mul_of_one_le_right hE hb
  have hD (D : Ideal (𝓞 K)) (hD : D ≠ 0) :
      |((S.filter fun I => D ∣ I).card:ℝ) - V/(D.absNorm:ℝ)| ≤ E :=
    (hcount X hX J D hD).trans (mul_le_mul_of_nonneg_right (hc₀.trans hC') (by positivity))
  have hrow := class_norm_rows J hD z
  have hve : V * euler (localDensity K) z ≤ V := by
    rw [product_eq]
    exact mul_le_of_le_one_right hV (idealProduct_le_one K z)
  have hp := idealProduct_pos K z
  have hp' := idealProduct_le_one K z
  have hv0 : 0 ≤ (1/2:ℝ)^u*V := by positivity
  have hve' := mul_le_mul_of_nonneg_left hve (by positivity : 0 ≤ (1/2:ℝ)^u)
  change _ ≤ 40*(1/2:ℝ)^u * V + 4*E*b
  by_cases hm : χ = 1 ∧ TrivialOnLattice ψ
  · obtain ⟨rfl,ht⟩ := hm
    rw [principal_cross hd hsize hc hg ht]
    have hcnt : |(S.card:ℝ)-V| ≤ E := by
      simpa only [one_dvd,filter_true,map_one,Nat.cast_one,div_one] using hD 1 one_ne_zero
    have hc' : |V*euler (localDensity K) z - (S.card:ℝ)*idealProduct K z| ≤ E := by
      rw [product_eq,←sub_mul,abs_mul,abs_of_pos hp,abs_sub_comm]
      exact (mul_le_of_le_one_right (abs_nonneg _) hp').trans hcnt
    have hbnd := apply_sandwich K S hV hE hrow hwl hwh hs hl hh
    apply (abs_sub_le _ (V*euler (localDensity K) z) _).trans
    apply (add_le_add hbnd hc').trans
    change 20*(1/2:ℝ)^u * (V*euler (localDensity K) z) + E*b + E ≤ _
    linarith only [hEb,hE,hv0,hve']
  have hn : χ ≠ 1 ∨ ∃ x : 𝓞 K, x ≠ 0 ∧ ψ (emb x) ≠ 1 := by
    by_contra! he
    exact hm ⟨he.1,he.2⟩
  obtain ⟨ξ,hξ⟩ := exists_angular_realizing χ hψ hv
  have ht (ρ : Character K) : DirBound (idealTwist ρ * ξ) (saving K) R := by
    intro N hN
    apply (hang d hd χ hψ hn _ (hξ.twist ρ) N hN).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc₁ hl0.le) (by positivity)) (by positivity)
  have hsum := class_row_twist J hX ξ (hξ.norm_le hd hψ) hR0.le ht
  have he (hχ : χ = 1) : ‖∑ I ∈ S, ψ (emb (g I))‖ ≤ E := by
    subst χ
    have hv' (u : (𝓞 K)ˣ) : ψ (emb (u:𝓞 K)) = 1 := by
      have h := hv u
      rwa [MulChar.one_apply (u.isUnit.map _),one_mul] at h
    have hnt : ¬ TrivialOnLattice ψ := fun h => hm ⟨rfl,h⟩
    have hN : 1 ≤ ⌊X⌋₊ := Nat.floor_pos.mpr hX
    apply (hplain hψ hv' hnt hg _ hN).trans
    exact mul_le_mul ((mul_le_mul_of_nonneg_right hc₂ hl0.le).trans hR)
      (Real.rpow_le_rpow (by positivity) (Nat.floor_le hx0.le)
        (by linarith [(saving_bounds K).2])) (by positivity) hR0.le
  apply (nonprincipal_cross hd hψ hg hξ hE he).trans
  have hmain := complex_sandwich S ξ (fun I _ => hξ.norm_le hd hψ I)
    hV hE hsum hrow hwl hwh hs hl hh
  apply (add_le_add hmain le_rfl).trans
  change 40*(1/2:ℝ)^u * (V*euler (localDensity K) z) + 3*E*b + E ≤ _
  linarith only [hEb,hve']

end
end MaynardComplexSift

namespace MaynardMixedModes

open NumberField CMGold Finset Filter MaynardClassOrbit MaynardClassPower MaynardClassChar
open MaynardFiniteRay MaynardComplexSift MaynardBoxPreSieve
open MaynardTruncated MaynardQuantitativeBrun
open scoped Classical nonZeroDivisors

noncomputable section

variable {A B C D L X h t Y ρ a δ : ℝ} {M d H T : ℕ}

open UniqueFactorizationMonoid in
theorem rough_factor_eq {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)}
    (hd : d ≠ 0) (z : ℕ) :
    (idealProduct K z:ℂ)/(Nat.card (𝓞 K ⧸ d)ˣ:ℂ) =
      ((idealProduct K z / (∏ P ∈ (normalizedFactors d).toFinset, (1-1/(P.absNorm:ℝ))) : ℝ):ℂ) /
        (d.absNorm:ℂ) := by
  have hnorm : (d.absNorm:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (CMGold.absNorm_pos hd).ne'
  rw [← MaynardModulusMain.ideal_unit_density hd,Complex.ofReal_div,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_natCast,div_div_eq_mul_div,div_right_comm _ _ (d.absNorm:ℂ),
    mul_div_cancel_right₀ _ hnorm]

theorem rough_sum_eq_filter {K : Type} [Field K] [NumberField K] (z : ℕ)
    (S : Finset (Ideal (𝓞 K))) (f : Ideal (𝓞 K) → ℂ) :
    (∑ I ∈ S, (roughWeight z I:ℂ)*f I) = ∑ I ∈ S with (primorial z).Coprime I.absNorm, f I := by
  rw [sum_filter]
  apply sum_congr rfl
  intro I _
  unfold roughWeight
  split <;> simp_all

private theorem mode_power_error (hD : 0 < D) (hx : 0 < X) (ht : 0 < t)
    (hY : 0 ≤ Y) (hY' : Y ≤ t^B) (hL' : L ≤ t^B)
    (htr : (T:ℝ)^d * X^(1-δ) ≤ X/h)
    (he : 4*D/h ≤ (1/2:ℝ)/t^(A+(B+B*M))) :
    4*(D*L*Y^M*X^(1-δ))*(T:ℝ)^d ≤ (1/2:ℝ)*(X/t^A) := by
  have hl : L*Y^M ≤ t^(B+B*M) := by
    rw [Real.rpow_add ht,Real.rpow_mul_natCast ht.le]
    exact mul_le_mul hL' (pow_le_pow_left₀ hY hY' _) (by positivity) (by positivity)
  calc
    _ = 4*D*(L*Y^M)*((T:ℝ)^d*X^(1-δ)) := by ring
    _ ≤ 4*D*t^(B+B*M)*(X/h) := mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity))
      htr (by positivity) (by positivity)
    _ = 4*D/h * (t^(B+B*M)*X) := by ring
    _ ≤ (1/2:ℝ)/t^(A+(B+B*M)) * (t^(B+B*M)*X) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by rw [Real.rpow_add ht]; field_simp

private theorem mode_brun_error (hC : threshold A 1 ≤ C) (hx : 0 < X)
    (hlog : 40 ≤ Real.log H) (hD : 2*D ≤ Real.log H) :
    40*(1/2:ℝ)^(order C H) * (X*D) ≤ (1/2:ℝ)*(X/(Real.log H)^A) := by
  have h := brun_factor (m:=1) hC hlog (by norm_num;linarith)
  rw [pow_one,Nat.cast_one,one_mul] at h
  calc
    _ = 20*(1/2:ℝ)^(order C H) * (2*D) * X := by ring
    _ ≤ 20*(1/2:ℝ)^(order C H) * (1+Real.log H) * X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hx.le
    _ ≤ (1/2:ℝ)/(Real.log H)^A*X := mul_le_mul_of_nonneg_right h hx.le
    _ = _ := by ring


theorem rough_mode_discrepancy (K : Type) [Field K] [NumberField K] (a : ℝ) (ha : 0 < a)
    (A B : ℝ) (hA : 0 < A) (_hB : 0 ≤ B) :
    ∃ κ₀ C₀ : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ ∀ κ C : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ C →
      ∀ᶠ H : ℕ in atTop, ∀ X : ℝ, (H:ℝ)^a ≤ X →
      ∀ {d : Ideal (𝓞 K)}, d ≠ 0 → (d.absNorm:ℝ) ≤ (Real.log H)^B →
      ∀ (χ : MulChar (𝓞 K ⧸ d) ℂ) {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
      L ≤ (Real.log H)^B → (∀ u : (𝓞 K)ˣ, χ (Ideal.Quotient.mk d u) * ψ (emb (u:𝓞 K)) = 1) →
      ∀ {J : (Ideal (𝓞 K))⁰}, IsCoprime J.val d →
      ∀ {g : Ideal (𝓞 K) → 𝓞 K}, HasGenerators J g →
      let z := cutoff κ C H
      ‖∑ I ∈ classBall J ⌊X⌋₊, cross (roughWeight z) (idealProduct K z) χ g I * ψ (emb (g I))‖ ≤
        X/(Real.log H)^A := by
  obtain ⟨U,z₀,M,D,hU,hD,hbr⟩ := rough_mode_finite K
  let n := Module.finrank ℚ K + 1
  have hn : 0 < (n:ℝ) := by unfold n; positivity
  have hs := (saving_bounds K).1
  let ρ := a * saving K / 2 / n
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρn : ρ*(n:ℝ) = a * saving K / 2 := div_mul_cancel₀ _ hn.ne'
  have hD0 := zero_lt_one.trans_le hD
  refine ⟨ρ/U,threshold A 1,by positivity,threshold_pos hA 1,fun κ C hκ hκ₀ hC₀ => ?_⟩
  have hC := (threshold_pos hA 1).trans_le hC₀
  have ht : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he := error_ratio (show 0 < 4*D by positivity)
    (show 0 < a*saving K/2 by positivity) (A+(B+B*M))
  filter_upwards [(order_tendsto hC).eventually_ge_atTop 3,
    (cutoff_tendsto hκ hC).eventually_ge_atTop z₀,eventually_ge_atTop 1,
    ht.eventually_ge_atTop 40,ht.eventually_ge_atTop (2*classDensity K),
    cutoff_log_lower hκ hC B 1,he] with H hu hz hH hlog hdlog hlevel herr
  intro X hX d hd hsize χ ψ L hψ hL hv J hc g hg z
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hX' := (Real.one_le_rpow hH' ha.le).trans hX
  have hx := zero_lt_one.trans_le hX'
  have ht' : 0 < Real.log H := by linarith
  let T := ⌊(H:ℝ)^ρ⌋₊
  have hT : 1 ≤ T := Nat.floor_pos.mpr (Real.one_le_rpow hH' hρ.le)
  have hu' : 0 < (order C H:ℝ) := by exact_mod_cast (by omega : 0 < order C H)
  have hsupp : z ^ (U*order C H) ≤ T := by
    apply power_support hH
    rw [Nat.cast_mul]
    calc
      _ = κ * U := by field_simp
      _ ≤ ρ := (le_div_iff₀ (by positivity : 0 < (U:ℝ))).mp hκ₀
  rw [one_mul] at hlevel
  have hdz : d.absNorm ≤ z := Nat.cast_le.mp (hsize.trans hlevel)
  have htr : (T:ℝ)^n * X^(1-saving K) ≤ X/(H:ℝ)^(a*saving K/2) :=
    truncation_term ha hs hH' (Nat.floor_le (by positivity)) hX hρn
  apply (hbr _ hu z hz T hT hsupp X hX' d hd hdz χ hψ hv hc hg).trans
  apply (add_le_add (mode_brun_error hC₀ hx hlog hdlog)
    (mode_power_error hD0 hx ht' (Nat.cast_nonneg _) hsize hL htr herr)).trans_eq
  ring


theorem rough_orbit_discrepancy (K : Type) [Field K] [NumberField K] (a : ℝ) (ha : 0 < a)
    (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ κ₀ C₀ : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ ∀ κ C : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ C →
      ∀ᶠ H : ℕ in atTop, ∀ X : ℝ, (H:ℝ)^a ≤ X →
      ∀ {d : Ideal (𝓞 K)}, d ≠ 0 → (d.absNorm:ℝ) ≤ (Real.log H)^B →
      ∀ {J : (Ideal (𝓞 K))⁰}, IsCoprime J.val d →
      ∀ {g : Ideal (𝓞 K) → 𝓞 K}, HasGenerators J g →
      ∀ (r : (𝓞 K ⧸ d)ˣ) (F : Arch K → ℂ), ShellWeight F ((Real.log H)^B) →
      let z := cutoff κ C H
      ‖(∑ I ∈ classBall J ⌊X⌋₊, (roughWeight z I:ℂ) * orbitResidue r F (g I)) -
        (idealProduct K z:ℂ)/(Nat.card (𝓞 K ⧸ d)ˣ:ℂ) *
          ∑ I ∈ classBall J ⌊X⌋₊, orbitSum F (g I)‖ ≤ X/(Real.log H)^A := by
  obtain ⟨A',B',U,hA',hB',hU,htransfer⟩ := transfer_orbit K (A+1) B (by positivity) hB
  obtain ⟨D,hD,hmass⟩ := rough_cross_mass K
  obtain ⟨κ₀,C₀,hκ₀,hC₀,hm⟩ := rough_mode_discrepancy K a ha A' B' hA' (hB.trans hB')
  refine ⟨κ₀,C₀,hκ₀,hC₀,fun κ C hκ hκ' hC => ?_⟩
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [ht.eventually htransfer,hm κ C hκ hκ' hC,eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop (2*D*U+1)] with H htr hmode hH hl
  intro X hX d hd hn J hc g hg r F hF z
  change 2*D*U+1 ≤ Real.log H at hl
  have hlog : 1 ≤ Real.log H := by linarith [mul_pos hD hU]
  have hlog0 := zero_lt_one.trans_le hlog
  have hX' := (Real.one_le_rpow (by exact_mod_cast hH : (1:ℝ) ≤ H) ha.le).trans hX
  have hx := zero_lt_one.trans_le hX'
  have hn' := hn.trans (Real.rpow_le_rpow_of_exponent_le hlog hB')
  have h := htr X hx.le hd hn hg (roughWeight z) (idealProduct K z) D 1 hD zero_lt_one
    (fun χ => hmass X hX' d hd χ g J z)
    (fun χ _ _ hψ hL hv => by
      rw [one_mul]
      exact hmode X hX hd hn' χ hψ hL hv hc hg) r F hF
  apply h.trans
  rw [Real.rpow_add_one hlog0.ne',←div_div]
  exact (div_le_iff₀ hlog0).mpr (by
    rw [div_mul_eq_mul_div,mul_comm X (Real.log H)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hl hx.le) (by positivity))

end
end MaynardMixedModes
