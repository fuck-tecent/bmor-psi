import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.IdealPrimeTheorem
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.HarmanDecomposition

namespace MaynardIdealRough

open NumberField Finset Filter CMGold UniqueFactorizationMonoid MaynardIdealDirichlet
open MaynardIdealMertens MaynardIdealAnalytic MaynardIdealNormConv MaynardIdealVonMangoldt
open scoped Classical nonZeroDivisors

variable (K : Type) [Field K] [NumberField K]

noncomputable def roughBall (Z Y : ℝ) : Finset (Ideal (𝓞 K)) :=
  (idealBall K ⌊Y⌋₊).filter fun J => ∀ P : Ideal (𝓞 K), Prime P → P ∣ J → Z < (P.absNorm : ℝ)

theorem mem_roughBall {Z Y : ℝ} {J : Ideal (𝓞 K)} :
    J ∈ roughBall K Z Y ↔ J ∈ idealBall K ⌊Y⌋₊ ∧
      ∀ P : Ideal (𝓞 K), Prime P → P ∣ J → Z < (P.absNorm : ℝ) := mem_filter

private theorem norm_pos {J : Ideal (𝓞 K)} (hJ : J ≠ 0) : 0 < (J.absNorm:ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ))

private theorem small_relprime {Z Y : ℝ} (hZ : 0 ≤ Z) {I J : Ideal (𝓞 K)}
    (hi : I ∈ idealBall K ⌊Z⌋₊) (hj : J ∈ roughBall K Z Y) : IsRelPrime I J := by
  obtain ⟨hi0,hiZ⟩ := mem_idealBall.mp hi
  apply (isRelPrime_iff_no_prime_factors hi0).mpr
  intro P hPI hPJ hP
  have hIP := Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hi0))
    (map_dvd Ideal.absNorm hPI)
  exact ((mem_roughBall K).mp hj).2 P hP hPJ |>.not_ge ((Nat.le_floor_iff hZ).mp (hIP.trans hiZ))

private theorem product_injective {Z Y : ℝ} (hZ : 0 ≤ Z) :
    Set.InjOn (fun z : Ideal (𝓞 K) × Ideal (𝓞 K) => z.1*z.2)
      (↑(idealBall K ⌊Z⌋₊ ×ˢ roughBall K Z Y)) := by
  rintro ⟨I,J⟩ h ⟨I',J'⟩ h' he
  obtain ⟨hi,hj⟩ := mem_product.mp h
  obtain ⟨hi',hj'⟩ := mem_product.mp h'
  change I*J = I'*J' at he
  have hI : I = I' := dvd_antisymm
    ((small_relprime K hZ hi hj').dvd_of_dvd_mul_right (he ▸ dvd_mul_right I J))
    ((small_relprime K hZ hi' hj).dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right I' J'))
  subst I'
  exact Prod.ext rfl (mul_left_cancel₀ (mem_idealBall.mp hi).1 he)

private theorem harmonic_eq (X : ℝ) :
    idealHarmonic K ⌊X⌋₊ = ∑ I ∈ idealBall K ⌊X⌋₊, (I.absNorm:ℝ)⁻¹ := by
  unfold idealHarmonic
  apply sum_bij (fun (I : (Ideal (𝓞 K))⁰) _ => (I : Ideal (𝓞 K)))
  · intro I hi
    exact mem_idealBall.mpr ⟨mem_nonZeroDivisors_iff_ne_zero.mp I.property,(mem_boundedIdeals K).mp hi⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro J hj
    obtain ⟨hj0,hjX⟩ := mem_idealBall.mp hj
    exact ⟨⟨J,mem_nonZeroDivisors_iff_ne_zero.mpr hj0⟩,(mem_boundedIdeals K).mpr hjX,rfl⟩
  · exact fun _ _ => rfl

theorem harmonic_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, Real.exp 1 ≤ X → idealHarmonic K ⌊X⌋₊ ≤ C * Real.log X := by
  obtain ⟨C,hC,h⟩ := dirichlet_partial_le K
  refine ⟨Real.exp 1 * C, by positivity, fun X hx => ?_⟩
  have hx0 := (Real.exp_pos 1).trans_le hx
  have hL : 1 ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos 1) hx
  let t := 1 / Real.log X
  have hp : 0 < t := div_pos zero_lt_one (zero_lt_one.trans_le hL)
  have hu : t ≤ 1 := (div_le_one (zero_lt_one.trans_le hL)).mpr hL
  have he : X^t = Real.exp 1 := by
    rw [Real.rpow_def_of_pos hx0,show Real.log X * t = 1 from mul_one_div_cancel
      (zero_lt_one.trans_le hL).ne']
  let S := boundedIdeals K ⌊X⌋₊
  calc
    _ ≤ ∑ I ∈ S, Real.exp 1 * (Ideal.absNorm (I:Ideal (𝓞 K)) : ℝ)^(-(1+t)) := by
      apply sum_le_sum
      intro I hI
      let z := (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)
      have hz : 0 < z := Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I)
      have hzX : z ≤ X := (Nat.le_floor_iff hx0.le).mp ((mem_boundedIdeals K).mp hI)
      have hzt := (Real.rpow_le_rpow hz.le hzX hp.le).trans_eq he
      calc
        _ = z^t * z^(-(1+t)) := by rw [← Real.rpow_add hz,show t + -(1+t) = -1 by ring,Real.rpow_neg_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right hzt (Real.rpow_nonneg hz.le _)
    _ ≤ Real.exp 1 * (C/t) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (h t hp hu S) (Real.exp_pos 1).le
    _ = _ := by simp [t,div_eq_mul_inv,mul_assoc]

theorem rough_harmonic_product {Z Y : ℝ} (hZ : 0 ≤ Z) (hY : 0 ≤ Y) :
    idealHarmonic K ⌊Z⌋₊ * (∑ J ∈ roughBall K Z Y, (J.absNorm:ℝ)⁻¹) ≤
      idealHarmonic K ⌊Z*Y⌋₊ := by
  let S := idealBall K ⌊Z⌋₊ ×ˢ roughBall K Z Y
  let φ := fun z : Ideal (𝓞 K) × Ideal (𝓞 K) => z.1*z.2
  have hsub : S.image φ ⊆ idealBall K ⌊Z*Y⌋₊ := by
    intro U hU
    obtain ⟨⟨I,J⟩,h,rfl⟩ := mem_image.mp hU
    obtain ⟨hi,hj⟩ := mem_product.mp h
    obtain ⟨hi0,hiZ⟩ := mem_idealBall.mp hi
    obtain ⟨hj0,hjY⟩ := mem_idealBall.mp ((mem_roughBall K).mp hj).1
    apply mem_idealBall.mpr
    refine ⟨mul_ne_zero hi0 hj0,(Nat.le_floor_iff (mul_nonneg hZ hY)).mpr ?_⟩
    change ((I*J).absNorm:ℝ) ≤ _
    rw [map_mul,Nat.cast_mul]
    exact mul_le_mul ((Nat.le_floor_iff hZ).mp hiZ) ((Nat.le_floor_iff hY).mp hjY) (Nat.cast_nonneg _) hZ
  rw [harmonic_eq,harmonic_eq]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  rw [sum_image (product_injective K hZ),sum_product,sum_mul_sum]
  simp only [map_mul,Nat.cast_mul,mul_inv]
  exact le_rfl

private theorem rough_of_dvd {Y Z : ℝ} {J L : Ideal (𝓞 K)} (hJ : J ∈ roughBall K Z Y)
    (hl : L ∣ J) : L ∈ roughBall K Z Y := by
  obtain ⟨hball,hr⟩ := (mem_roughBall K).mp hJ
  obtain ⟨hj0,hjY⟩ := mem_idealBall.mp hball
  have hpos := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hj0)
  have hnorm := Nat.le_of_dvd hpos (map_dvd Ideal.absNorm hl)
  exact (mem_roughBall K).mpr ⟨mem_idealBall.mpr
    ⟨ne_zero_of_dvd_ne_zero hj0 hl,hnorm.trans hjY⟩, fun P hp hd => hr P hp (hd.trans hl)⟩

private theorem sum_log_le_double {Z Y : ℝ} (hY : 0 ≤ Y) :
    (∑ I ∈ roughBall K Z Y, Real.log (I.absNorm:ℝ)) ≤
      ∑ J ∈ roughBall K Z Y, ∑ L ∈ idealBall K ⌊Y/(J.absNorm:ℝ)⌋₊, vonMangoldt L := by
  let S := roughBall K Z Y
  let T := S.sigma divisors
  let U := S.sigma fun J => idealBall K ⌊Y/(J.absNorm:ℝ)⌋₊
  let φ := fun pair : Σ _ : Ideal (𝓞 K), Ideal (𝓞 K) =>
    (⟨idealComplement K pair.1 pair.2,pair.2⟩ : Σ _ : Ideal (𝓞 K), Ideal (𝓞 K))
  have hdiv {I L : Ideal (𝓞 K)} (h : (⟨I,L⟩ : Σ _ : Ideal (𝓞 K), Ideal (𝓞 K)) ∈ T) :
      L * idealComplement K I L = I := by
    obtain ⟨hi,hl⟩ := mem_sigma.mp h
    have hi0 := (mem_idealBall.mp ((mem_roughBall K).mp hi).1).1
    exact mul_idealComplement K ((mem_divisors hi0).mp hl)
  have hi : Set.InjOn φ T := by
    rintro ⟨I,L⟩ h ⟨I',L'⟩ h' he
    have h1 : I = I' := (hdiv h).symm.trans
      ((congrArg (fun p : Σ _ : Ideal (𝓞 K), Ideal (𝓞 K) => p.2*p.1) he).trans (hdiv h'))
    have h2 : L = L' := congrArg (fun p : Σ _ : Ideal (𝓞 K), Ideal (𝓞 K) => p.2) he
    rw [h1,h2]
  have hsub : T.image φ ⊆ U := by
    intro pair hp
    obtain ⟨⟨I,L⟩,h,rfl⟩ := mem_image.mp hp
    obtain ⟨hi,hl⟩ := mem_sigma.mp h
    obtain ⟨hi0,hile⟩ := mem_idealBall.mp ((mem_roughBall K).mp hi).1
    let J := idealComplement K I L
    have he : L*J = I := hdiv h
    have hj : J ∣ I := he ▸ dvd_mul_left J L
    have hJ0 := norm_pos K (ne_zero_of_dvd_ne_zero hi0 hj)
    apply mem_sigma.mpr
    refine ⟨rough_of_dvd K hi hj,mem_idealBall.mpr ⟨ne_zero_of_dvd_ne_zero hi0 ((mem_divisors hi0).mp hl),?_⟩⟩
    change L.absNorm ≤ ⌊Y/(J.absNorm:ℝ)⌋₊
    rw [Nat.le_floor_iff (div_nonneg hY hJ0.le),le_div_iff₀ hJ0, ← Nat.cast_mul, ← map_mul,he]
    exact (Nat.le_floor_iff hY).mp hile
  calc
    _ = ∑ I ∈ S, ∑ L ∈ divisors I, vonMangoldt L := by
      exact sum_congr rfl fun I hi =>
        (vonMangoldt_divisor_sum (mem_idealBall.mp ((mem_roughBall K).mp hi).1).1).symm
    _ = ∑ pair ∈ T, vonMangoldt pair.2 := sum_sigma' S divisors _
    _ ≤ ∑ pair ∈ U, vonMangoldt pair.2 :=
      sum_le_sum_of_injOn φ hi hsub (fun _ _ => le_rfl) (fun _ _ _ => vonMangoldt_nonneg _)
    _ = _ := Finset.sum_sigma _ _ _

private theorem ball_chebyshev {X : ℝ} (hX : 0 ≤ X) :
    (∑ J ∈ idealBall K ⌊X⌋₊, vonMangoldt J) ≤ (Module.finrank ℚ K : ℝ)*(Real.log 4+4)*X := by
  rw [← show ∑ J ∈ idealBall K ⌊X⌋₊, vm J = ∑ J ∈ idealBall K ⌊X⌋₊, vonMangoldt J
    from sum_congr rfl fun J _ => MaynardHeckeBoundary.vm_eq J, ←lambdaReal_sum_eq_vm,
    ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _),lambdaReal_of_not_prime_pow K not_isPrimePow_zero, zero_add]
  exact sum_lambda_le K hX

theorem log_card_le_harmonic {Y Z : ℝ} (hY : 0 < Y) :
    ((roughBall K Z Y).card : ℝ)*Real.log Y ≤
      ((Module.finrank ℚ K : ℝ)*(Real.log 4+4)+1)*Y*
        ∑ J ∈ roughBall K Z Y, (J.absNorm:ℝ)⁻¹ := by
  let S := roughBall K Z Y
  let d := (Module.finrank ℚ K : ℝ)*(Real.log 4+4)
  have hsum : (∑ I ∈ S, Real.log (I.absNorm:ℝ)) ≤ ∑ I ∈ S, d * (Y/(I.absNorm:ℝ)) := by
    apply (sum_log_le_double K hY.le).trans
    exact sum_le_sum fun J _ => ball_chebyshev K (by positivity)
  have he (I) (hI : I ∈ S) :
      Real.log Y ≤ Real.log (I.absNorm:ℝ) + Y/(I.absNorm:ℝ) := by
    have hI0 := norm_pos K (mem_idealBall.mp ((mem_roughBall K).mp hI).1).1
    have h := Real.log_le_self (div_nonneg hY.le hI0.le)
    rw [Real.log_div hY.ne' hI0.ne'] at h
    linarith only [h]
  calc
    _ = ∑ _I ∈ S, Real.log Y := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ I ∈ S, (Real.log (I.absNorm:ℝ) + Y/(I.absNorm:ℝ)) := sum_le_sum he
    _ ≤ (∑ I ∈ S, d * (Y/(I.absNorm:ℝ))) + ∑ I ∈ S, Y/(I.absNorm:ℝ) := by
      rw [sum_add_distrib]; exact add_le_add hsum le_rfl
    _ = _ := by
      rw [← sum_add_distrib,mul_sum]
      apply sum_congr rfl
      intro J _
      unfold d
      ring

theorem rough_harmonic_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop, ∀ Y : ℝ, Z ≤ Y →
      (∑ J ∈ roughBall K Z Y, (J.absNorm:ℝ)⁻¹) ≤ C*Real.log Y/Real.log Z := by
  obtain ⟨c,hc,T,hT,hsmall⟩ := idealHarmonic_log_lower_real K
  obtain ⟨C,hC,hlarge⟩ := harmonic_upper K
  refine ⟨2*C/c, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (Real.exp 1)] with Z hz hze
  intro Y hY
  have hz1 : 1 < Z := one_lt_two.trans_le (hT.trans hz)
  have hz0 := zero_lt_one.trans hz1
  have hy0 := hz0.trans_le hY
  have hzl := Real.log_pos hz1
  have hprod : Real.exp 1 ≤ Z*Y := hze.trans (le_mul_of_one_le_right hz0.le (hz1.le.trans hY))
  let A := ∑ J ∈ roughBall K Z Y, (J.absNorm:ℝ)⁻¹
  have hu : c * Real.log Z * A ≤ 2*C*Real.log Y := by
    calc
      _ ≤ idealHarmonic K ⌊Z⌋₊ * A := mul_le_mul_of_nonneg_right (hsmall Z hz)
        (sum_nonneg (fun _ _ => by positivity))
      _ ≤ idealHarmonic K ⌊Z*Y⌋₊ := rough_harmonic_product K hz0.le hy0.le
      _ ≤ C*Real.log (Z*Y) := hlarge _ hprod
      _ ≤ _ := by
        rw [Real.log_mul hz0.ne' hy0.ne']
        linarith only [mul_le_mul_of_nonneg_left (Real.log_le_log hz0 hY) hC.le]
  exact ((le_div_iff₀' (mul_pos hc hzl)).mpr hu).trans_eq (by ring)

theorem rough_upper_threshold :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop, ∀ Y : ℝ, Z ≤ Y →
      ((roughBall K Z Y).card:ℝ) ≤ C*Y/Real.log Z := by
  obtain ⟨C,hC,hu⟩ := rough_harmonic_upper K
  let d := (Module.finrank ℚ K : ℝ)*(Real.log 4+4)+1
  have hd : 0 < d := by
    have h4 := Real.log_pos (by norm_num : (1:ℝ) < 4)
    unfold d
    positivity
  refine ⟨d*C, by positivity,?_⟩
  filter_upwards [hu,eventually_gt_atTop (1:ℝ)] with Z hz h1
  intro Y hY
  have hpos := zero_lt_one.trans (h1.trans_le hY)
  apply le_of_mul_le_mul_right _ (Real.log_pos (h1.trans_le hY))
  refine (log_card_le_harmonic K hpos).trans ?_
  refine (mul_le_mul_of_nonneg_left (hz Y hY) (mul_pos hd hpos).le).trans_eq ?_
  ring

theorem rough_upper {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, X^r ≤ Y →
      ((roughBall K (X^r) Y).card:ℝ) ≤ C*Y/Real.log X := by
  obtain ⟨C,hC,hu⟩ := rough_upper_threshold K
  refine ⟨C/r, by positivity, ?_⟩
  filter_upwards [(tendsto_rpow_atTop hr).eventually hu,eventually_gt_atTop (0:ℝ)] with X hX hx
  intro Y hY
  refine (hX Y hY).trans_eq ?_
  rw [Real.log_rpow hx]
  ring

theorem roughBall_eq_sift {X : ℝ} (hX : 1 < X) (r Y : ℝ) :
    roughBall K (X^r) Y = MaynardHarman.siftIdeals (idealBall K ⌊Y⌋₊) X r := by
  have hiff {P : Ideal (𝓞 K)} (hP : P ≠ 0) :
      X^r < (P.absNorm:ℝ) ↔ r < MaynardHarman.exponent X P.absNorm := by
    have hx := zero_lt_one.trans hX
    rw [MaynardHarman.exponent,lt_div_iff₀ (Real.log_pos hX),
      ← Real.log_rpow hx,Real.log_lt_log_iff (Real.rpow_pos_of_pos hx r) (norm_pos K hP)]
  ext J
  rw [mem_roughBall,MaynardHarman.siftIdeals, mem_filter]
  refine and_congr_right (fun _ => ⟨?_,?_⟩)
  · intro h P hP hp hd
    exact (hiff hP).mp (h P (Ideal.prime_of_isPrime hP hp) hd)
  · intro h P hp hd
    exact (hiff hp.ne_zero).mpr (h P hp.ne_zero (Ideal.isPrime_of_prime hp) hd)

theorem sift_upper {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, X^r ≤ Y →
      ((MaynardHarman.siftIdeals (idealBall K ⌊Y⌋₊) X r).card:ℝ) ≤ C*Y/Real.log X := by
  obtain ⟨C,hC,h⟩ := rough_upper K hr
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with X hu hX
  intro Y hY
  rw [←roughBall_eq_sift K hX]
  exact hu Y hY

end MaynardIdealRough

namespace MaynardPreSieve

open NumberField Filter Finset CMGold MaynardIdealRough MaynardIdealMertens
open scoped Topology nonZeroDivisors

variable (K : Type) [Field K] [NumberField K]

private theorem harmonic_ge_one {Z : ℝ} (hz : 1 ≤ Z) :
    1 ≤ idealHarmonic K ⌊Z⌋₊ := by
  have hunit : (1 : (Ideal (𝓞 K))⁰) ∈ boundedIdeals K ⌊Z⌋₊ := by
    apply (mem_boundedIdeals K).mpr
    simpa using (Nat.le_floor (show ((1:ℕ):ℝ) ≤ Z by simpa using hz))
  have h := single_le_sum (f:=fun I : (Ideal (𝓞 K))⁰ => (Ideal.absNorm (I:Ideal (𝓞 K)):ℝ)⁻¹)
    (fun _ _ => by positivity) hunit
  simpa [idealHarmonic] using h

theorem harmonic_global :
    ∃ C : ℝ, 0 < C ∧ ∀ Z Y : ℝ, 2 ≤ Z → Z ≤ Y →
      (∑ J ∈ roughBall K Z Y, (J.absNorm:ℝ)⁻¹) ≤ C*(1+Real.log Y / Real.log Z) := by
  obtain ⟨A,hA,hrough⟩ := rough_harmonic_upper K
  obtain ⟨T,hT⟩ := eventually_atTop.mp hrough
  obtain ⟨B,hB,harm⟩ := harmonic_upper K
  let C := max A (B*Real.log T)
  have hC := hA.trans_le (le_max_left A (B*Real.log T))
  refine ⟨C,hC, fun Z Y hZ hY => ?_⟩
  have hZ1 := one_lt_two.trans_le hZ
  have hZ0 := zero_lt_one.trans hZ1
  have hY0 := hZ0.trans_le hY
  have hlZ := Real.log_pos hZ1
  have hlY := Real.log_pos (hZ1.trans_le hY)
  rcases le_total T Z with ht | ht
  · apply (hT Z ht Y hY).trans
    rw [mul_div_assoc]
    exact mul_le_mul (le_max_left ..) (le_add_of_nonneg_left zero_le_one) (by positivity) hC.le
  · have hlarge : Real.exp 1 ≤ Z*Y := Real.exp_one_lt_three.le.trans
      (by nlinarith [mul_le_mul hZ (hZ.trans hY) (by norm_num) hZ0.le])
    calc
      _ ≤ idealHarmonic K ⌊Z⌋₊ * (∑ J ∈ roughBall K Z Y, (J.absNorm:ℝ)⁻¹) :=
        le_mul_of_one_le_left (sum_nonneg fun _ _ => by positivity) (harmonic_ge_one K hZ1.le)
      _ ≤ _ := rough_harmonic_product K hZ0.le hY0.le
      _ ≤ B*Real.log (Z*Y) := harm _ hlarge
      _ = (B*Real.log Z)*(1+Real.log Y / Real.log Z) := by
        rw [Real.log_mul hZ0.ne' hY0.ne',mul_assoc B, mul_add (Real.log Z),
          mul_div_cancel₀ _ hlZ.ne',mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (Real.log_le_log hZ0 ht) hB.le).trans (le_max_right ..))
        (by positivity)

theorem rough_of_norm_coprime {Z : ℝ} (hZ : 0 ≤ Z) {D : Ideal (𝓞 K)}
    (hcop : (primorial ⌊Z⌋₊).Coprime D.absNorm) {P : Ideal (𝓞 K)} (hp : Prime P) (hd : P ∣ D) :
    Z < (P.absNorm:ℝ) := by
  by_contra! hle
  have hpn : P.absNorm ≠ 1 := fun h => (Ideal.isPrime_of_prime hp).ne_top
    (Ideal.absNorm_eq_one_iff.mp h)
  obtain ⟨p,hp',hpP⟩ := Nat.exists_prime_and_dvd hpn
  have hn : 0 < P.absNorm := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hp.ne_zero)
  have hsmall : p ≤ ⌊Z⌋₊ := (Nat.le_of_dvd hn hpP).trans ((Nat.le_floor_iff hZ).mpr hle)
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp',hp'.dvd_primorial_iff.mpr hsmall,
    hpP.trans (map_dvd Ideal.absNorm hd)⟩) hcop

theorem reciprocal_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ X τ b : ℝ, 1 < X → 0 < τ → τ ≤ b → 2 ≤ X^τ →
      ∀ S : Finset (Ideal (𝓞 K)),
      (∀ D ∈ S, D ≠ ⊥ ∧ (D.absNorm:ℝ) ≤ X^b ∧ (primorial ⌊X^τ⌋₊).Coprime D.absNorm) →
      (∑ D ∈ S, 1/(D.absNorm:ℝ)) ≤ C*(1+b/τ) := by
  obtain ⟨C,hC,h⟩ := harmonic_global K
  refine ⟨C,hC, fun X τ b hX hτ hb hz S hS => ?_⟩
  have hx := zero_lt_one.trans hX
  have hsub : S ⊆ roughBall K (X^τ) (X^b) := by
    intro D hD
    obtain ⟨hne,hd,hcop⟩ := hS D hD
    exact (mem_roughBall K).mpr ⟨mem_idealBall.mpr ⟨hne,(Nat.le_floor_iff (by positivity)).mpr hd⟩,
      fun _ hp hdiv => rough_of_norm_coprime K (by positivity) hcop hp hdiv⟩
  simp only [one_div]
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
  have hh := h _ _ hz (Real.rpow_le_rpow_of_exponent_le hX.le hb)
  rwa [Real.log_rpow hx, Real.log_rpow hx, mul_div_mul_right _ _ (Real.log_pos hX).ne'] at hh

private theorem weighted_term {X b Y δ d : ℝ} (hx : 0 < X) (hy : 0 ≤ Y)
    (hδ : 0 < δ) (hd : 0 < d) (hle : d ≤ X^b) :
    (Y/d)^(1-δ) ≤ 1/d * Y^(1-δ) * X^(b*δ) := by
  rw [Real.div_rpow hy hd.le, Real.rpow_sub hd, Real.rpow_one,Real.rpow_mul hx.le]
  calc
    _ = 1/d * Y^(1-δ) * d^δ := by rw [div_div_eq_mul_div]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le hle hδ.le) (by positivity)

theorem remainder_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ X τ b : ℝ, 1 < X → 0 < τ → τ ≤ b → 2 ≤ X^τ →
      ∀ S : Finset (Ideal (𝓞 K)),
      (∀ D ∈ S, D ≠ ⊥ ∧ (D.absNorm:ℝ) ≤ X^b ∧ (primorial ⌊X^τ⌋₊).Coprime D.absNorm) →
      ∀ Y δ : ℝ, 0 ≤ Y → 0 < δ → δ ≤ 1 →
      (∑ D ∈ S, (Y/(D.absNorm:ℝ))^(1-δ)) ≤ C*(1+b/τ)*Y^(1-δ)*X^(b*δ) := by
  obtain ⟨C,hC,hm⟩ := reciprocal_mass K
  refine ⟨C,hC,fun X τ b hX hτ hb hz S hS Y δ hY hδ _ => ?_⟩
  have hx := zero_lt_one.trans hX
  calc
    _ ≤ ∑ D ∈ S, 1/(D.absNorm:ℝ) * Y^(1-δ) * X^(b*δ) := by
      apply sum_le_sum
      intro D hD
      obtain ⟨hne,hd,_⟩ := hS D hD
      exact weighted_term hx hY hδ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero
        (Ideal.absNorm_eq_zero_iff.not.mpr hne))) hd
    _ ≤ _ := by
      rw [←sum_mul,←sum_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hm X τ b hX hτ hb hz S hS)
        (by positivity)) (by positivity)

theorem truncation_limit (κ b : ℝ) :
    Tendsto (fun u : ℕ => (1/2:ℝ)^u / (κ/u) * (1+b/(κ/u))) atTop (𝓝 0) := by
  have h₁ := tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h₂ := tendsto_pow_const_mul_const_pow_of_lt_one 2 (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h := (h₁.div_const κ).add ((h₂.mul_const b).div_const (κ^2))
  rw [zero_mul,zero_div,zero_div,zero_add] at h
  apply h.congr
  intro u
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end MaynardPreSieve
