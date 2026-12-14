import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.IdealSiftingRemainder
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.BoxPreSieve
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.PrimeUpper
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.PreSieveMass
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.TruncatedSupport

namespace MaynardIdealPreSieve

open NumberField CMGold Filter Finset MaynardIdealMertens MaynardIdealSifting MaynardComparison
open MaynardPrimeSupport MaynardPrimeUpper MaynardPureNorm MaynardWeightedResidues MaynardBrunSandwich
open MaynardTruncated
open scoped Classical

noncomputable section

variable (K : Type) [Field K] [NumberField K]

def localDensity (p : ℕ) : ℝ := 1 - primeIdealEulerFactor K p

def mainTerm (n : ℕ) (a c : ℝ) (X z : ℕ) (D : Ideal (𝓞 K)) : ℝ :=
  (window K n a c X).card / (D.absNorm:ℝ) * ∏ p ∈ Nat.primesLE z, primeIdealEulerFactor K p

private theorem norm_pos {D : Ideal (𝓞 K)} (hD : D ≠ ⊥) :
    0 < (D.absNorm:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hD))

theorem local_bounds (p : ℕ) (hp : p.Prime) :
    0 ≤ localDensity K p ∧ localDensity K p < 1 := by
  obtain ⟨hl,hu⟩ := ideal_factor_bounds K hp
  exact ⟨sub_nonneg.mpr hu,sub_lt_self _ hl⟩

private theorem one_sub_product {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∏ i ∈ S, (1-f i) ≤ ∑ i ∈ S, f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hs := fun j h => hf j (mem_insert_of_mem h)
    have hprod : (∏ j ∈ S, (1-f j)) ≤ 1 :=
      prod_le_one₀ (fun j h => sub_nonneg.mpr (hs j h).2) (fun j h => sub_le_self _ (hs j h).1)
    have hmul := mul_le_mul_of_nonneg_left hprod (hf i (mem_insert_self ..)).1
    rw [prod_insert hi,sum_insert hi]
    linarith only [ih hs,hmul]

theorem local_density_le {p : ℕ} (hp : p.Prime) :
    localDensity K p ≤ (Module.finrank ℚ K:ℝ) / p := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.pos
  let I := Ideal.span {(p:ℤ)}
  let : I.IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)
  have hcard : (above K p).card ≤ Module.finrank ℚ K := by
    rw [← Set.ncard_coe_finset]
    have hset : (above K p : Set (Ideal (𝓞 K))) = I.primesOver (𝓞 K) :=
      Set.ext fun _ => mem_above K
    rw [hset]
    exact primes_above_card_le K I
  have hP (P : Ideal (𝓞 K)) (hP : P ∈ above K p) :
      (P.absNorm:ℝ)⁻¹ ≤ (p:ℝ)⁻¹ := by
    have hnz : P ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver
      (Ideal.span_singleton_eq_bot.not.mpr (Int.natCast_ne_zero.mpr hp.ne_zero)) ((mem_above K).mp hP)
    have hdiv := Int.absNorm_under_dvd_absNorm P
    rw [below_of_mem_above K hP] at hdiv
    have hpos := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hnz)
    exact inv_anti₀ (by exact_mod_cast hp.pos) (by exact_mod_cast Nat.le_of_dvd hpos hdiv)
  rw [localDensity,primeIdealEulerFactor_eq]
  calc
    _ ≤ ∑ P ∈ above K p, (P.absNorm:ℝ)⁻¹ :=
      one_sub_product _ _ fun P h => ⟨by positivity,(hP P h).trans (inv_le_one_of_one_le₀ hp')⟩
    _ ≤ ∑ _P ∈ above K p, (p:ℝ)⁻¹ := sum_le_sum hP
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)

private theorem divided_count (n : ℕ) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (X : ℕ)
    {D : Ideal (𝓞 K)} (hD : D ≠ ⊥) (P : Ideal (𝓞 K) → Prop) [DecidablePred P] :
    (((window K n a c X).filter (fun I => D ∣ I)).filter P).card =
      ((window K n (a/D.absNorm) (c/D.absNorm) X).filter (fun J => P (D*J))).card := by
  have hp := norm_pos K hD
  have hs (J : Ideal (𝓞 K)) :
      J ∈ window K n (a/D.absNorm) (c/D.absNorm) X ↔ D*J ∈ window K n a c X := by
    rw [mem_window K n (by positivity) (by positivity),mem_window K n ha hc,
      div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ hp,le_div_iff₀ hp,
      map_mul,Nat.cast_mul,mul_comm (D.absNorm:ℝ)]
  symm
  refine Finset.card_bij (fun J _ => D*J) ?_ ?_ ?_
  · intro J hJ
    obtain ⟨hw,h⟩ := mem_filter.mp hJ
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(hs J).mp hw,dvd_mul_right D J⟩,h⟩
  · exact fun _ _ _ _ h => mul_left_cancel₀ hD h
  · intro I hI
    obtain ⟨hw,h⟩ := mem_filter.mp hI
    obtain ⟨hi,J,rfl⟩ := mem_filter.mp hw
    exact ⟨J,mem_filter.mpr ⟨(hs J).mpr hi,h⟩,rfl⟩

theorem centered_scaled_window :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (a c : ℝ), 0 ≤ a → a ≤ c →
      ∀ X : ℕ, ∀ D : Ideal (𝓞 K), D ≠ ⊥ →
      |(((window K n a c X).filter (fun I => D ∣ I)).card : ℝ) -
        (window K n a c X).card / (D.absNorm:ℝ)| ≤
          C * (c*(X:ℝ)^n / D.absNorm)^(1-saving K) := by
  obtain ⟨C,hC,h⟩ := scaled_window_remainder K
  refine ⟨2*C, by positivity, fun n a c ha hac X D hD => ?_⟩
  let V := dedekindZeta_residue K * ((c-a)*(X:ℝ)^n)
  let B := c * (X:ℝ)^n
  have hB : 0 ≤ B := mul_nonneg (ha.trans hac) (by positivity)
  have hmain : |((window K n a c X).card:ℝ) - V| ≤ C * B^(1-saving K) := by
    simpa only [V,B,one_dvd,filter_true,map_one,Nat.cast_one,div_one] using
      h n a c ha hac X 1 (show (1:Ideal (𝓞 K)) ≠ ⊥ from one_ne_zero)
  have hp := norm_pos K hD
  have hp' : (1:ℝ) ≤ D.absNorm := by
    exact_mod_cast (show 1 ≤ D.absNorm from Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hD))
  have hdiff : |V/D.absNorm - (window K n a c X).card/(D.absNorm:ℝ)| ≤
      C * (B/D.absNorm)^(1-saving K) := by
    rw [← sub_div,abs_div,abs_of_pos hp,abs_sub_comm,Real.div_rpow hB hp.le,←mul_div_assoc]
    apply (div_le_div_of_nonneg_right hmain hp.le).trans
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_self_of_one_le hp' (sub_le_self _ (saving_pos K).le))
  apply (abs_sub_le _ (V/D.absNorm) _).trans
  rw [mul_assoc, two_mul]
  exact add_le_add (h n a c ha hac X D hD) hdiff

theorem window_joint_density :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (a c : ℝ), 0 ≤ a → a ≤ c →
      ∀ X : ℕ, ∀ D : Ideal (𝓞 K), D ≠ ⊥ → ∀ d : ℕ, Squarefree d → d.Coprime D.absNorm →
      |((((window K n a c X).filter (fun I => D ∣ I)).filter (fun I => d ∣ I.absNorm)).card : ℝ) -
        (window K n a c X).card / (D.absNorm:ℝ) * ArithmeticFunction.prodPrimeFactors (localDensity K) d| ≤
          C * (d:ℝ)^Module.finrank ℚ K * (c*(X:ℝ)^n / D.absNorm)^(1-saving K) := by
  obtain ⟨C,hC,h⟩ := centered_scaled_window K
  have hδ : 0 ≤ 1 - saving K := by linarith [saving_le K]
  refine ⟨C,hC,fun n a c ha hac X D hD d hd hcop => ?_⟩
  let S := window K n (a/D.absNorm) (c/D.absNorm) X
  let B := c * (X:ℝ)^n / D.absNorm
  have hc := ha.trans hac
  have hB : 0 ≤ B := by unfold B; positivity
  have hs (I : Ideal (𝓞 K)) (hi : I ∈ S) : I ≠ ⊥ := (mem_idealBall.mp (Finset.mem_sdiff.mp hi).1).1
  have hmul (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) :
      |((S.filter (fun I => J ∣ I)).card:ℝ) -
        ((window K n a c X).card/(D.absNorm:ℝ)) / J.absNorm| ≤ C * B^(1-saving K) := by
    have hcount : ((window K n a c X).filter (fun I => D*J ∣ I)).card =
        (S.filter (fun I => J ∣ I)).card := by
      have he := divided_count K n ha hc X hD (fun I => D*J ∣ I)
      simp only [Finset.filter_filter,mul_dvd_mul_iff_left hD] at he
      refine Eq.trans (congrArg Finset.card ?_) he
      apply filter_congr
      intro I _
      exact ⟨fun hi => ⟨(dvd_mul_right D J).trans hi,hi⟩,And.right⟩
    have he := h n a c ha hac X (D*J) (mul_ne_zero hD hJ)
    rw [hcount,map_mul,Nat.cast_mul,←div_div,←div_div] at he
    have hp : (1:ℝ) ≤ J.absNorm := by
      exact_mod_cast (show 1 ≤ J.absNorm from Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ))
    exact he.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (div_le_self hB hp) hδ) hC.le)
  rw [divided_count K n ha hc X hD, ArithmeticFunction.prodPrimeFactors_apply hd.ne_zero]
  simp only [map_mul,hcop.dvd_mul_left]
  have H := MaynardSquarefreeNormSupport.norm_support_error K S hs hmul hd
  exact H.trans_eq (by unfold B;ring)

private theorem weighted_count (S : Finset (Ideal (𝓞 K))) (T : ℕ) (w : ℕ → ℝ) :
    (∑ I ∈ S, sieveWeight w T I.absNorm) =
      ∑ d ∈ Icc 1 T, w d * ((S.filter (fun I => d ∣ I.absNorm)).card:ℝ) := by
  unfold sieveWeight
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

theorem weighted_remainder (S : Finset (Ideal (𝓞 K))) {z Z u T : ℕ}
    {V E : ℝ} (hV : 0 ≤ V) (hE : 0 ≤ E)
    (hrow : ∀ d : ℕ, d ∣ primorial z →
      |((S.filter (fun I => d ∣ I.absNorm)).card:ℝ) -
        V * ArithmeticFunction.prodPrimeFactors (localDensity K) d| ≤ E*(d:ℝ)^Module.finrank ℚ K)
    {w : ℕ → ℝ} (hw : Supported z Z w) (hm : MainEstimate (localDensity K) z u T w) :
    |(∑ I ∈ S, sieveWeight w T I.absNorm) - V * euler (localDensity K) z| ≤
      20*(1/2:ℝ)^u * (V * euler (localDensity K) z) + E*(T:ℝ)^(Module.finrank ℚ K + 1) := by
  let L := ∑ d ∈ Icc 1 T, w d * ArithmeticFunction.prodPrimeFactors (localDensity K) d
  have hmain : |V*L - V * euler (localDensity K) z| ≤
      20*(1/2:ℝ)^u * (V * euler (localDensity K) z) := by
    rw [←mul_sub, abs_mul, abs_of_nonneg hV]
    exact (mul_le_mul_of_nonneg_left hm hV).trans_eq (by ring)
  rw [weighted_count]
  refine (abs_sub_le _ (V*L) _).trans ?_
  rw [add_comm (20*(1/2:ℝ)^u * _)]
  apply add_le_add _ hmain
  unfold L
  rw [Finset.mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _d ∈ Icc 1 T, E*(T:ℝ)^Module.finrank ℚ K := by
      apply sum_le_sum
      intro d hd
      have hdT : (d:ℝ) ≤ T := by exact_mod_cast (mem_Icc.mp hd).2
      by_cases hwd : w d = 0
      · rw [hwd,zero_mul,zero_mul,mul_zero,sub_zero,abs_zero]
        positivity
      rw [mul_left_comm V,←mul_sub,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hw.small d)).trans
        ((hrow d (hw.support d hwd).1).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hdT _) hE))
    _ = _ := by
      rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,pow_succ]
      ring

theorem apply_sandwich (S : Finset (Ideal (𝓞 K))) {z Z u T : ℕ}
    {V E : ℝ} (hV : 0 ≤ V) (hE : 0 ≤ E)
    (hrow : ∀ d : ℕ, d ∣ primorial z →
      |((S.filter (fun I => d ∣ I.absNorm)).card:ℝ) -
        V * ArithmeticFunction.prodPrimeFactors (localDensity K) d| ≤ E*(d:ℝ)^Module.finrank ℚ K)
    {wl wh : ℕ → ℝ} (hwl : Supported z Z wl) (hwh : Supported z Z wh)
    (hs : ∀ n : ℕ, sieveWeight wl T n ≤ (if (primorial z).Coprime n then (1:ℝ) else 0) ∧
      (if (primorial z).Coprime n then (1:ℝ) else 0) ≤ sieveWeight wh T n)
    (hl : MainEstimate (localDensity K) z u T wl) (hh : MainEstimate (localDensity K) z u T wh) :
    |((S.filter (fun I => (primorial z).Coprime I.absNorm)).card:ℝ) -
       V * euler (localDensity K) z| ≤
      20*(1/2:ℝ)^u * (V * euler (localDensity K) z) + E*(T:ℝ)^(Module.finrank ℚ K + 1) := by
  have hleft := (abs_le.mp (weighted_remainder K S hV hE hrow hwl hl)).1
  have hright := (abs_le.mp (weighted_remainder K S hV hE hrow hwh hh)).2
  rw [Finset.natCast_card_filter]
  refine abs_le.mpr ⟨hleft.trans (sub_le_sub ?_ le_rfl),?_⟩
  · exact sum_le_sum fun I _ => (hs I.absNorm).1
  · exact (sub_le_sub (sum_le_sum fun I _ => (hs I.absNorm).2) le_rfl).trans hright

theorem window_presieve :
    ∃ A z₀ : ℕ, ∃ C : ℝ, 0 < A ∧ 0 < C ∧
      ∀ u : ℕ, 3 ≤ u → ∀ z : ℕ, z₀ ≤ z → ∀ T : ℕ, z^(A*u) ≤ T →
      ∀ (n : ℕ) (a c : ℝ), 0 ≤ a → a ≤ c → ∀ X : ℕ, ∀ D : Ideal (𝓞 K), D ≠ ⊥ →
      (primorial z).Coprime D.absNorm →
      |((preSift (window K n a c X) z D).card:ℝ) - mainTerm K n a c X z D| ≤
        20*(1/2:ℝ)^u * mainTerm K n a c X z D +
        C*(T:ℝ)^(Module.finrank ℚ K+1)*(c*(X:ℝ)^n/D.absNorm)^(1-saving K) := by
  obtain ⟨C,hC,hjoint⟩ := window_joint_density K
  obtain ⟨A,z₀,hA,hbrun⟩ := brun_sandwich (localDensity K) (local_bounds K)
    (Y₀:=0) (K:=(Module.finrank ℚ K:ℝ)) (fun _ _ hp => local_density_le K hp)
  refine ⟨A,z₀,C,hA,hC,fun u hu z hz T hT n a c ha hac X D hD hcop => ?_⟩
  obtain ⟨wl,wh,hwl,hwh,hweights⟩ := hbrun u hu z hz
  obtain ⟨hs,hl,hh⟩ := hweights T hT
  let S := (window K n a c X).filter (fun I => D ∣ I)
  let V := (window K n a c X).card / (D.absNorm:ℝ)
  let B := (c*(X:ℝ)^n/D.absNorm)^(1-saving K)
  have hc := ha.trans hac
  have hV : 0 ≤ V := by unfold V;positivity
  have hB : 0 ≤ B := by unfold B;positivity
  have hrow (d : ℕ) (hd : d ∣ primorial z) :
      |((S.filter (fun I => d ∣ I.absNorm)).card:ℝ) -
        V * ArithmeticFunction.prodPrimeFactors (localDensity K) d| ≤ C*B*(d:ℝ)^Module.finrank ℚ K := by
    have hsf := (squarefree_primorial z).squarefree_of_dvd hd
    exact (hjoint n a c ha hac X D hD d hsf (Nat.Coprime.of_dvd_left hd hcop)).trans_eq
      (by unfold B; ring)
  have hset : S.filter (fun I => (primorial z).Coprime I.absNorm) =
      preSift (window K n a c X) z D := by
    ext I
    simp only [S,preSift,mem_filter]
    tauto
  have he : V * euler (localDensity K) z = mainTerm K n a c X z D := by
    simp only [V,euler,localDensity,sub_sub_cancel,mainTerm]
  have ht := apply_sandwich K S hV (mul_nonneg hC.le hB) hrow hwl hwh hs hl hh
  rw [hset,he] at ht
  exact ht.trans_eq (by unfold B;ring)

theorem sum_mainTerm (n : ℕ) (a c : ℝ) (X z : ℕ) (S : Finset (Ideal (𝓞 K))) :
    (∑ D ∈ S, mainTerm K n a c X z D) =
      ((window K n a c X).card:ℝ) * (∏ p ∈ Nat.primesLE z, primeIdealEulerFactor K p) *
        ∑ D ∈ S, 1/(D.absNorm:ℝ) := by
  rw [Finset.mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  unfold mainTerm
  ring

private theorem truncation_power {n d z m X : ℕ} {b c τ δ : ℝ} (hc : 0 ≤ c) (hX : 1 < (X:ℝ))
    (hz : (z:ℝ) ≤ (X:ℝ)^τ) (hbudget : τ*(m:ℝ)*(d:ℝ) ≤ ((n:ℝ)-b)*δ/2) :
    ((z^m : ℕ):ℝ)^d * (c*(X:ℝ)^n)^(1-δ) * (X:ℝ)^(b*δ) ≤
      c^(1-δ)*(X:ℝ)^((n:ℝ)-((n:ℝ)-b)*δ/2) := by
  have hx := zero_lt_one.trans hX
  rw [Nat.cast_pow,Real.mul_rpow hc (by positivity)]
  calc
    _ ≤ (((X:ℝ)^τ)^m)^d * (c^(1-δ)*((X:ℝ)^n)^(1-δ)) * (X:ℝ)^(b*δ) := by
      gcongr
    _ = c^(1-δ) * (X:ℝ)^(τ*(m:ℝ)*(d:ℝ) + (n:ℝ)*(1-δ) + b*δ) := by
      rw [Real.rpow_add hx,Real.rpow_add hx,Real.rpow_mul_natCast hx.le,
        Real.rpow_mul_natCast hx.le, Real.rpow_natCast_mul hx.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX.le (by linarith only [hbudget])) (by positivity)

theorem window_presieve_sum :
    ∃ A : ℕ, ∃ C : ℝ, 0 < A ∧ 0 < C ∧
      ∀ (n : ℕ) (a c b : ℝ), 0 ≤ a → a ≤ c → b < n → ∀ u : ℕ, 3 ≤ u →
      ∀ τ : ℝ, 0 < τ → τ ≤ b →
      τ * ((A*u:ℕ):ℝ) * ((Module.finrank ℚ K+1:ℕ):ℝ) ≤ ((n:ℝ)-b)*saving K/2 →
      ∀ᶠ X : ℕ in atTop,
        let z := ⌊(X:ℝ)^τ⌋₊
        ∀ S : Finset (Ideal (𝓞 K)),
          (∀ D ∈ S, D ≠ ⊥ ∧ (D.absNorm:ℝ) ≤ (X:ℝ)^b ∧ (primorial z).Coprime D.absNorm) →
          (∑ D ∈ S, |((preSift (window K n a c X) z D).card:ℝ) - mainTerm K n a c X z D|) ≤
            20*(1/2:ℝ)^u * (∑ D ∈ S, mainTerm K n a c X z D) +
            C*(1+b/τ)*c^(1-saving K)*(X:ℝ)^((n:ℝ)-((n:ℝ)-b)*saving K/2) := by
  obtain ⟨A,z₀,C,hA,hC,hrow⟩ := window_presieve K
  obtain ⟨B,hB,hmass⟩ := MaynardPreSieve.remainder_mass K
  refine ⟨A,C*B,hA,by positivity,?_⟩
  intro n a c b ha hac _ u hu τ hτ hτb hbudget
  have hc := ha.trans hac
  have hb := hτ.trans_le hτb
  have hr := (tendsto_rpow_atTop hτ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop (1:ℕ),hr.eventually (eventually_ge_atTop 2),
    (tendsto_nat_floor_atTop.comp hr).eventually (eventually_ge_atTop z₀)] with X hx hlarge hz
  intro z S hS
  have hX : 1 < (X:ℝ) := by exact_mod_cast hx
  let T := z^(A*u)
  let R := fun D : Ideal (𝓞 K) => (c*(X:ℝ)^n / D.absNorm)^(1-saving K)
  let d := Module.finrank ℚ K + 1
  have he := hmass X τ b hX hτ hτb hlarge S hS (c*(X:ℝ)^n) (saving K) (by positivity)
    (saving_pos K) ((saving_le K).trans (by norm_num))
  have ht := truncation_power (z:=z) hc hX (Nat.floor_le (by positivity)) hbudget
  have hsum : (∑ D ∈ S, C*(T:ℝ)^d*R D) ≤
      C*B*(1+b/τ)*c^(1-saving K)*(X:ℝ)^((n:ℝ)-((n:ℝ)-b)*saving K/2) := by
    rw [← Finset.mul_sum]
    calc
      _ ≤ C*(T:ℝ)^d * (B*(1+b/τ)*(c*(X:ℝ)^n)^(1-saving K)*(X:ℝ)^(b*saving K)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = C*B*(1+b/τ) * ((T:ℝ)^d*(c*(X:ℝ)^n)^(1-saving K)*(X:ℝ)^(b*saving K)) := by ring
      _ ≤ _ := by
        rw [mul_assoc (C*B*(1+b/τ)) (c^(1-saving K))]
        exact mul_le_mul_of_nonneg_left ht (by positivity)
  rw [Finset.mul_sum]
  apply le_trans _ (add_le_add le_rfl hsum)
  rw [← Finset.sum_add_distrib]
  exact sum_le_sum fun D hD =>
    hrow u hu z hz T le_rfl n a c ha hac X D (hS D hD).1 (hS D hD).2.2

theorem critical_presieve_sum :
    ∃ A : ℕ, ∃ C : ℝ, 0 < A ∧ 0 < C ∧
      ∀ (n k : ℕ), 1 ≤ k → 4*k ≤ n → Module.finrank ℚ K = n →
      ∀ (a c : ℝ), 0 ≤ a → a ≤ c → ∀ u : ℕ, 3 ≤ u → ∀ τ : ℝ, 0 < τ →
      τ * ((A*u:ℕ):ℝ) * ((n+1:ℕ):ℝ) ≤ 1/16 →
      ∀ᶠ X : ℕ in atTop,
        let z := ⌊(X:ℝ)^τ⌋₊
        ∀ ε : ℝ, MaynardHarman.buffer n ε → ∀ S : Finset (Ideal (𝓞 K)),
          (∀ D ∈ S, D ≠ ⊥ ∧ (D.absNorm:ℝ) ≤ (X:ℝ)^((k:ℝ)+2*ε) ∧ (primorial z).Coprime D.absNorm) →
          (∑ D ∈ S, |((preSift (window K n a c X) z D).card:ℝ) - mainTerm K n a c X z D|) ≤
            20*(1/2:ℝ)^u * (∑ D ∈ S, mainTerm K n a c X z D) +
            C*(1+((n:ℝ)/2)/τ)*c^(1-saving K)*(X:ℝ)^((n:ℝ)-1/16) := by
  obtain ⟨A,C,hA,hC,h⟩ := window_presieve_sum K
  refine ⟨A,C,hA,hC,?_⟩
  intro n k hk hn hdeg a c ha hac u hu τ hτ hbudget
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hnk : (4:ℝ)*k ≤ n := by exact_mod_cast hn
  have hAu : (1:ℝ) ≤ ((A*u:ℕ):ℝ) := by
    exact_mod_cast Nat.mul_pos hA (show 0<u by omega)
  have ht : τ ≤ (n:ℝ)/2 := by
    have h1 : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (show 1≤n+1 by omega)
    have h2 := (le_mul_of_one_le_right hτ.le hAu).trans
      ((le_mul_of_one_le_right (by positivity) h1).trans hbudget)
    linarith
  have heq : ((n:ℝ)-(n:ℝ)/2)*saving K/2 = 1/16 := by
    rw [saving,hdeg]
    field_simp
    ring
  have hlevel := h n a c (n/2:ℝ) ha hac (by linarith) u hu τ hτ ht (by rw [hdeg,heq]; exact hbudget)
  filter_upwards [hlevel,eventually_ge_atTop (1:ℕ)] with X hX hx
  intro z ε hε S hS
  have hb : (k:ℝ)+2*ε ≤ (n:ℝ)/2 := by
    have he := hε.2
    nlinarith only [hk',hnk,he,hε.1,mul_nonneg hn'.le hε.1.le]
  have hh := hX S (fun D hD => ⟨(hS D hD).1,(hS D hD).2.1.trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) hb),(hS D hD).2.2⟩)
  rw [heq] at hh
  exact hh

end
end MaynardIdealPreSieve

namespace MaynardIdealPreSieve

open NumberField Filter Finset MaynardTruncated MaynardComparison MaynardIdealSifting
  MaynardIdealMertens MaynardPrimeSupport MaynardPrimeUpper
open scoped Classical Topology

variable (K : Type) [Field K] [NumberField K] {n : ℕ} {a c B : ℝ}

theorem euler_log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → ∀ᶠ X : ℕ in atTop,
      (∏ p ∈ Nat.primesLE ⌊(X:ℝ)^τ⌋₊, primeIdealEulerFactor K p) * Real.log X ≤ C / τ := by
  obtain ⟨C,hC,x₀,_,he⟩ := rational_prime_euler_bound_real K
  refine ⟨C,hC,fun τ hτ => ?_⟩
  have ht := (tendsto_rpow_atTop hτ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop x₀,eventually_gt_atTop (1:ℕ)] with X hpow hX
  have hx : (1:ℝ) < X := by exact_mod_cast hX
  have hlog := Real.log_pos hx
  rw [Nat.primesLE_eq_filter_Icc_two]
  refine (mul_le_mul_of_nonneg_right (he ((X:ℝ)^τ) hpow) hlog.le).trans_eq ?_
  rw [Real.log_rpow (zero_lt_one.trans hx)]
  field_simp

theorem window_error_vanish (hn : 1 ≤ n) (ha : 0 < a) (hac : a < c) (D : ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun X : ℕ => D * (X:ℝ)^((n:ℝ)-γ) *
      (Real.log X / (window K n a c X).card)) atTop (𝓝 0) := by
  have hlim := ((isLittleO_log_rpow_atTop hγ).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul D
  have hden := mul_pos (dedekindZeta_residue_pos K) (sub_pos.mpr hac)
  have h := hlim.div (window_limit K hn ha hac) hden.ne'
  rw [mul_zero,zero_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with X hX
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  simp only [Pi.div_apply,Function.comp_apply,Real.rpow_sub hx,Real.rpow_natCast]
  rw [div_div_eq_mul_div]
  ring

private theorem norm_sum_bound {X z : ℕ} {τ E M : ℝ}
    (n : ℕ) (a c : ℝ) (u : ℕ) (S : Finset (Ideal (𝓞 K)))
    (hτ : 0 < τ) (hE : 0 < E) (hM : 0 < M) (hB : 0 < B)
    (he : (∏ p ∈ Nat.primesLE z, primeIdealEulerFactor K p) * Real.log X ≤ E / τ)
    (hm : ∑ D ∈ S, 1/(D.absNorm:ℝ) ≤ M*(1+B/τ)) :
    20*(1/2:ℝ)^u * (∑ D ∈ S, mainTerm K n a c X z D) *
      (Real.log X / (window K n a c X).card) ≤
      (20*E*M)*(1/2:ℝ)^u/τ*(1+B/τ) := by
  rw [sum_mainTerm]
  let V := ((window K n a c X).card:ℝ)
  let R := ∏ p ∈ Nat.primesLE z, primeIdealEulerFactor K p
  let L := ∑ D ∈ S, 1/(D.absNorm:ℝ)
  by_cases hv : V = 0
  · change 20*(1/2:ℝ)^u * (V*R*L) * (Real.log X / V) ≤ _
    rw [hv,zero_mul,zero_mul,mul_zero,zero_mul]
    positivity
  have hL : 0 ≤ L := sum_nonneg fun _ _ => by positivity
  calc
    _ = 20*(1/2:ℝ)^u * ((R*Real.log X)*L) := by
      change 20*(1/2:ℝ)^u * (V*R*L) * (Real.log X / V) = _
      field_simp
    _ ≤ 20*(1/2:ℝ)^u * ((E/τ)*(M*(1+B/τ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul he hm hL (by positivity)) (by positivity)
    _ = _ := by ring

private theorem truncation_budget {A d u : ℕ} {B τ δ : ℝ} (hA : 0 < A)
    (hκ : τ*u ≤ ((n:ℝ)-B)*δ/2 / ((A:ℝ)*((d+1:ℕ):ℝ))) :
    τ * ((A*u:ℕ):ℝ) * ((d+1:ℕ):ℝ) ≤ ((n:ℝ)-B)*δ/2 := by
  have h := (le_div_iff₀ (by positivity : 0 < (A:ℝ)*((d+1:ℕ):ℝ))).mp hκ
  rw [Nat.cast_mul]
  exact le_trans (le_of_eq (by ring)) h

theorem truncated_window_estimate (hn : 1 ≤ n) (ha : 0 < a) (hac : a < c)
    (hB : 0 < B) (hBn : B < n) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ u : ℕ, 3 ≤ u → ∀ τ : ℝ, 0 < τ → τ ≤ B →
      τ*u ≤ κ → ∀ η : ℝ, 0 < η → ∀ᶠ X : ℕ in atTop,
      let z := ⌊(X:ℝ)^τ⌋₊
      ∀ l : ℝ,
        (∑ D ∈ smallModuli K X z l ((X:ℝ)^B),
          |((preSift (window K n a c X) z D).card:ℝ) - mainTerm K n a c X z D|) *
          (Real.log X / (window K n a c X).card) ≤
            C*(1/2:ℝ)^u/τ*(1+B/τ) + η := by
  obtain ⟨A,D,hA,_,hrows⟩ := window_presieve_sum K
  obtain ⟨M,hM,hm⟩ := MaynardPreSieve.reciprocal_mass K
  obtain ⟨E,hE,he⟩ := euler_log_bound K
  let γ := ((n:ℝ)-B)*saving K/2
  have hγ : 0 < γ := half_pos (mul_pos (sub_pos.mpr hBn) (saving_pos K))
  let κ := γ / ((A:ℝ)*((Module.finrank ℚ K+1:ℕ):ℝ))
  refine ⟨κ,20*E*M,by unfold κ;positivity,by positivity,?_⟩
  intro u hu τ hτ hτB hκ η hη
  have hrow := hrows n a c B ha.le hac.le hBn u hu τ hτ hτB (truncation_budget hA hκ)
  have herr := window_error_vanish K hn ha hac (D*(1+B/τ)*c^(1-saving K)) hγ
  have htop := (tendsto_rpow_atTop hτ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hrow, herr.eventually_lt_const hη, he τ hτ,
    htop.eventually_ge_atTop 2, eventually_gt_atTop (1:ℕ)] with X hx hu' he' hz hX
  intro z l
  have hX' : 1 < (X:ℝ) := by exact_mod_cast hX
  let S := smallModuli K X z l ((X:ℝ)^B)
  have hS : ∀ D ∈ S, D ≠ ⊥ ∧ (D.absNorm:ℝ) ≤ (X:ℝ)^B ∧ (primorial z).Coprime D.absNorm := by
    intro D hD
    obtain ⟨h0,hcp,hN⟩ := smallModuli_spec hD
    exact ⟨h0,hN,hcp⟩
  have hmass := hm X τ B hX' hτ hτB hz S hS
  have hmain := norm_sum_bound K n a c u S hτ hE hM hB he' hmass
  have hlog := Real.log_pos hX'
  refine (mul_le_mul_of_nonneg_right (hx S hS)
    (by positivity : 0 ≤ Real.log X / (window K n a c X).card)).trans ?_
  rw [add_mul]
  exact add_le_add hmain hu'.le

end MaynardIdealPreSieve
