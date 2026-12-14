import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part028
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part031
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part036

/-! Rosser row estimates and the raw score used by the numerical sieve. -/

section
namespace RootTwoDot.HinzIdealRosserUpper
open HinzRosserPruning HinzIdealRosser HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open GoldenTypeI GoldenDirectSieve HinzSwitch HinzMobius UniqueFactorizationMonoid
open scoped Classical
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

noncomputable def upperSupport (D : ℝ) (L : List Id) : Finset Id :=
  ((retainedPaths (normStop idealSize D) false 1 L).toFinset).image List.prod

private theorem real_signedHit_eq {q : Id} (hq : q≠⊥) {P : List Id}
    (hP : P.Nodup) (hp : ∀ p∈P,Prime p) :
    (signedHit (fun p => decide (p∣q)) P:ℝ) =
      if P.prod∣q then muI P.prod else 0 := by
  unfold signedHit muI
  rw [(list_prime_product hp).2]
  have hco : (P : Multiset Id).Nodup := by simpa using hP
  by_cases h : P.prod∣q
  · have htrue := (all_prime_hits_iff_product_dvd hP hp hq).mpr h
    simp [h,htrue,hco]
  · have hf : ¬P.all (fun p => decide (p∣q))=true :=
      fun hh => h ((all_prime_hits_iff_product_dvd hP hp hq).mp hh)
    simp [h,hf]

theorem actual_upper_ideal_rosser {D : ℝ} {L : List Id} (hL : L.Nodup)
    (hprime : ∀ p∈L,Prime p) {q : Id} (hq : q≠⊥) :
    (exactIndicator (fun p => decide (p∣q)) L:ℝ) ≤
      ∑ d∈upperSupport D L, if d∣q then muI d else 0 := by
  let P := retainedPaths (normStop idealSize D) false (1:Id) L
  let hits (p : Id) := decide (p∣q)
  have hnd : P.Nodup := nodup_retained _ _ _ hL
  have heq := pruned_eq_path_sum hits (normStop idealSize D) false 1 L
  have hprod : Set.InjOn List.prod (P.toFinset : Set (List Id)) := by
    intro X hX Y hY he
    exact prime_product_unique_on_sublists hL hprime
      (retained_sublist _ _ _ (List.mem_toFinset.mp hX))
      (retained_sublist _ _ _ (List.mem_toFinset.mp hY)) he
  have hrow : (∑ d∈upperSupport D L, if d∣q then muI d else 0) =
      (prunedLower hits (normStop idealSize D) false 1 L:ℝ) := by
    rw [heq]
    change (∑ d∈P.toFinset.image List.prod, if d∣q then muI d else 0)=((P.map (signedHit hits)).sum:ℝ)
    rw [Finset.sum_image hprod,List.sum_toFinset _ hnd,Int.cast_list_sum]
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro R hR
    have hsub : R.Sublist L := retained_sublist _ _ _ hR
    exact (real_signedHit_eq hq (hL.sublist hsub) (fun p hp=>hprime p (hsub.subset hp))).symm
  rw [hrow]
  exact_mod_cast (pruning_comparison hits (normStop idealSize D) L).2 (1:Id)

theorem ideal_rosser_upper_bound {α : Type*} {D X : ℝ} {L : List Id}
    (hL : L.Nodup) (hprime : ∀ p∈L,Prime p) (A : Finset α) (q : α→Id)
    (hq : ∀ a∈A,q a≠⊥) (density : Id→ℝ) :
    ((A.filter fun a => ∀ p∈L, ¬p∣q a).card:ℝ) ≤
      X*(∑ d∈upperSupport D L,muI d*density d) +
      (∑ d∈upperSupport D L,|((divisorRow A q d).card:ℝ)-X*density d|) := by
  let S := upperSupport D L
  have hsum : ((A.filter fun a => ∀ p∈L,¬p∣q a).card:ℝ) ≤
      ∑ a∈A,∑ d∈S,if d∣q a then muI d else 0 := by
    have hh := Finset.sum_le_sum (s:=A) (fun a ha =>
      actual_upper_ideal_rosser (D:=D) hL hprime (hq a ha))
    simpa only [exact_ideal_indicator,Int.cast_ite,Int.cast_one,Int.cast_zero,
      ←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] using hh
  rw [Finset.sum_comm] at hsum
  have hswap (d : Id) : (∑ a∈A, if d∣q a then muI d else 0)=
      muI d*((divisorRow A q d).card:ℝ) := by
    rw [←Finset.sum_filter]
    simp [divisorRow,mul_comm]
  simp_rw [hswap] at hsum
  let R (d : Id) := ((divisorRow A q d).card:ℝ)-X*density d
  have herr (d : Id) : muI d*((divisorRow A q d).card:ℝ)≤muI d*(X*density d)+|R d| := by
    have hh : muI d*R d≤|R d| := by
      have habs : |muI d*R d|≤|R d| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_muI_le _)
      exact (le_abs_self _).trans habs
    dsimp [R] at *
    rw [mul_sub] at hh
    linarith only [hh]
  refine hsum.trans ?_
  calc
    _ ≤ ∑ d∈S,(muI d*(X*density d)+|R d|) := Finset.sum_le_sum (fun d _ => herr d)
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun _ _ => by ring)


end RootTwoDot.HinzIdealRosserUpper

end

section
namespace RootTwoDot.HinzWeightedFinalBridge
open HinzRosserPruning HinzRosserPrimeBox HinzIdealRosser HinzIdealRosserUpper
  HinzVaughan HinzDivisorEnergy HinzDivisorMoment GoldenTypeI GoldenDirectSieve HinzSwitch
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem rosser_mem_small {ξ : GZ} {z : ℝ} {p : Id} (hp : p∈rosserPrimes ξ z) :
    p∈lemma2SmallPrimes z := (Finset.mem_filter.mp (mem_rosserPrimes.mp hp)).1

theorem rosser_nodup (ξ : GZ) (z : ℝ) : (rosserPrimes ξ z).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

theorem retained_dvd_primorial {ξ : GZ} {z D : ℝ} {e : Bool} {L : List Id}
    (hL : L∈retainedPaths (normStop idealSize D) e 1 (rosserPrimes ξ z)) :
    L.prod∣lemma2Primorial z := by
  have hsub := retained_sublist _ _ _ hL
  have hnd := (rosser_nodup ξ z).sublist hsub
  have hm : (↑L:Multiset Id)≤(lemma2SmallPrimes z).val := by
    apply Multiset.le_iff_count.mpr
    intro p
    by_cases hp : p∈(↑L:Multiset Id)
    · have hm' : p∈(lemma2SmallPrimes z).val :=
        Finset.mem_val.mpr (rosser_mem_small (hsub.subset (by simpa using hp)))
      have h₁ := (Multiset.nodup_iff_count_le_one.mp (show (↑L:Multiset Id).Nodup by simpa using hnd)) p
      exact h₁.trans (Multiset.count_pos.mpr hm')
    · rw [Multiset.count_eq_zero_of_notMem hp]
      exact Nat.zero_le _
  exact Multiset.prod_dvd_prod_of_le hm

theorem upper_support_le_level {ξ : GZ} {z D : ℝ} (hz : 0≤z) (hD : 1≤D) {d : Id}
    (hd : d∈upperSupport D (rosserPrimes ξ z)) : normI d≤D := by
  obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hd
  have hOne : idealSize (1:Id)=1 := map_one _
  have hh := retained_level idealSize D idealSize_nonneg (rosserPrimes ξ z) (rosserPrimes_order ξ z)
    (fun p hp=>normI_ge_one ((mem_lemma2SmallPrimes hz).mp (rosser_mem_small hp)).1.ne_zero)
    false 1 (hOne.symm ▸ hD) (by simp) (List.mem_toFinset.mp hP)
  rwa [one_mul] at hh

theorem upper_support_subset_lemma2 {ξ : GZ} {x A₀ z : ℝ} (hz : 0≤z) (q : Id) :
    upperSupport (lemma2Cutoff x A₀ q) (rosserPrimes ξ z) ⊆ lemma2Divisors x A₀ z q := by
  intro d hd
  have hD : 1≤lemma2Cutoff x A₀ q := le_max_left _ _
  have hNorm := upper_support_le_level hz hD hd
  obtain ⟨L,hL,rfl⟩ := Finset.mem_image.mp hd
  exact mem_lemma2Divisors.mpr ⟨retained_dvd_primorial (List.mem_toFinset.mp hL),hNorm⟩

theorem lower_support_subset_lemma2 {ξ : GZ} {x A₀ z : ℝ} (hz : 0≤z)
    (hD : z≤lemma2Cutoff x A₀ (⊤:Id)) :
    idealSupport (lemma2Cutoff x A₀ (⊤:Id)) (rosserPrimes ξ z) ⊆ lemma2Divisors x A₀ z ⊤ := by
  intro d hd
  have hp (p : Id) (hp : p∈rosserPrimes ξ z) := (mem_lemma2SmallPrimes hz).mp (rosser_mem_small hp)
  have hNorm := idealSupport_level (le_max_left _ _) (rosserPrimes_order ξ z)
    (fun p h=>normI_ge_one (hp p h).1.ne_zero) (fun p h=>(hp p h).2.le.trans hD) hd
  obtain ⟨L,hL,rfl⟩ := Finset.mem_image.mp hd
  exact mem_lemma2Divisors.mpr ⟨retained_dvd_primorial (List.mem_toFinset.mp hL),hNorm⟩

end RootTwoDot.HinzWeightedFinalBridge

end

section
namespace RootTwoDot.HinzWeightedFinalBridge
open HinzRosserPruning HinzRosserPrimeBox HinzIdealRosser HinzIdealRosserUpper HinzRosserActualMain
  HinzRosserMainRecurrence HinzSieveTailMass HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzMobius
  GoldenTypeI GoldenDirectSieve HinzSwitch UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem rosser_mem_allowed {ξ : GZ} {z : ℝ} (hz : 0≤z) {p : Id} (hp : p∈rosserPrimes ξ z) :
    Prime p ∧ normI p<z ∧ ¬p∣prin ξ := by
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp (mem_rosserPrimes.mp hp)
  exact ⟨(mem_lemma2SmallPrimes hz |>.mp h1).1,(mem_lemma2SmallPrimes hz |>.mp h1).2,h2⟩

theorem large_prime_coprime_small_product {p : Id} (hp : Prime p) {L : List Id}
    (hL : ∀ d∈L,Prime d ∧ d≠p) : IsCoprime p L.prod := by
  rw [Ideal.isCoprime_iff_sup_eq]
  induction L with
  | nil => simp [Ideal.one_eq_top]
  | cons q L ih =>
      have hq := hL q (by simp)
      have hpm := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
      have hqm := (Ideal.isPrime_of_prime hq.1).isMaximal hq.1.ne_zero
      have he : p⊔q=⊤ := by
        by_contra hne
        have F := hpm.eq_of_le hne (le_sup_left : p≤p⊔q)
        have G := hqm.eq_of_le hne (le_sup_right : q≤p⊔q)
        exact hq.2 (G.trans F.symm)
      rw [List.prod_cons,Ideal.sup_mul_eq_of_coprime_left he]
      exact ih (fun d hd=>hL d (by simp [hd]))

theorem edge_density_product {ξ : GZ} {p : Id} (hp : Prime p) (hpx : ¬p∣prin ξ)
    (hSafe : Safe ξ) {L : List Id} (hL : L.Nodup) (hpL : p∉L) (hall : ∀ q∈L,Prime q ∧ ¬q∣prin ξ) :
    (if coprimeResidue ξ (L.prod*p) then (phi (L.prod*p):ℝ)⁻¹ else 0) =
      directDensity p*(L.map directDensity).prod := by
  let R := p::L
  have hR : R.Nodup := List.nodup_cons.mpr ⟨hpL,hL⟩
  have hR' : ∀ q∈R,Prime q ∧ ¬q∣prin ξ := by
    intro q hq
    change q∈p::L at hq
    rcases List.mem_cons.mp hq with rfl | h
    · exact ⟨hp,hpx⟩
    · exact hall _ h
  have he : R.prod=L.prod*p := by simp [R,mul_comm]
  rw [←he,ite_eq_left (allowed_list_coprime hR'),←directDensity_phi_prod hR
    (fun q hq=>(hR' q hq).1) (fun q hq=>hSafe.three_le_norm (hR' q hq).1 (hR' q hq).2)]
  rfl

theorem upper_prunedMass_edge {ξ : GZ} {p : Id} (hp : Prime p) (hpx : ¬p∣prin ξ)
    (hSafe : Safe ξ) {L : List Id} (hL : L.Nodup) (hpL : p∉L) (hall : ∀ q∈L,Prime q ∧ ¬q∣prin ξ) (D : ℝ) :
    (∑ d∈upperSupport D L,muI d*(if coprimeResidue ξ (d*p) then (phi (d*p):ℝ)⁻¹ else 0)) =
      directDensity p*prunedMass directDensity (normStop idealSize D) false 1 L := by
  let P := retainedPaths (normStop idealSize D) false (1:Id) L
  have hnd : P.Nodup := nodup_retained _ _ _ hL
  have hprod : Set.InjOn List.prod (P.toFinset : Set (List Id)) := by
    intro X hX Y hY he
    exact prime_product_unique_on_sublists hL (fun q hq=>(hall q hq).1)
      (retained_sublist _ _ _ (List.mem_toFinset.mp hX))
      (retained_sublist _ _ _ (List.mem_toFinset.mp hY)) he
  rw [prunedMass_paths]
  change (∑ d∈P.toFinset.image List.prod,muI d*(if coprimeResidue ξ (d*p) then (phi (d*p):ℝ)⁻¹ else 0)) =
    directDensity p*(P.map (signedMass directDensity)).sum
  rw [Finset.sum_image hprod,List.sum_toFinset _ hnd]
  rw [←List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro R hR
  have hsub : R.Sublist L := retained_sublist _ _ _ hR
  have hR' := hL.sublist hsub
  have hPrime (q : Id) (hq : q∈R) : Prime q ∧ ¬q∣prin ξ := hall _ (hsub.subset hq)
  have hF := list_prime_product (fun q hq=>(hPrime q hq).1)
  rw [edge_density_product hp hpx hSafe hR' (fun h=>hpL (hsub.subset h)) hPrime]
  unfold signedMass muI
  rw [hF.2]
  have hh : (R : Multiset Id).Nodup := by simpa using hR'
  rw [ite_eq_left hh,Multiset.coe_card]
  ring

end RootTwoDot.HinzWeightedFinalBridge

end

section
namespace RootTwoDot.HinzWeightedFinalBridge
open HinzRosserPruning HinzRosserPrimeBox HinzIdealRosser HinzIdealRosserUpper HinzRosserActualMain
  HinzRosserMainRecurrence HinzSieveTailMass HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzMobius
  HinzDirectEligibleBox GoldenTypeI GoldenDirectSieve HinzSwitch UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem primebox_coprime_double_row {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (p d : Id) (hpd : IsCoprime p d) :
    divisorRow (divisorRow (primeBox ht hn ξ hr hs) (fun ω=>prin (ξ-ω)) p)
      (fun ω=>prin (ξ-ω)) d=primeResidueSet ht hn ξ hr hs (d*p) := by
  rw [←divisorRow_primeBox]
  ext ω
  simp only [divisorRow,Finset.mem_filter]
  constructor
  · rintro ⟨⟨hω,hp⟩,hd⟩
    exact ⟨hω,hpd.symm.mul_dvd hd hp⟩
  · rintro ⟨hω,hp⟩
    exact ⟨⟨hω,(dvd_mul_left _ _).trans hp⟩,(dvd_mul_right _ _).trans hp⟩

theorem complement_sifted_edge_card {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (p : Id) (z : ℝ) :
    ((directComplementSifted ht hn ξ hr hs z).filter (fun β=>p∣prin β)).card =
      (((divisorRow (primeBox ht hn ξ hr hs) (fun ω=>prin (ξ-ω)) p).filter
        (fun ω=>∀ d∈rosserPrimes ξ z,¬d∣prin (ξ-ω))).card) := by
  let S := ((directComplementSifted ht hn ξ hr hs z).filter (fun β=>p∣prin β))
  let T := ((divisorRow (primeBox ht hn ξ hr hs) (fun ω=>prin (ξ-ω)) p).filter
        (fun ω=>∀ d∈rosserPrimes ξ z,¬d∣prin (ξ-ω)))
  have hKey (β : GZ) : β∈S ↔ ξ-β∈T := by
    unfold S T directComplementSifted divisorRow primeBox
    simp only [Finset.mem_filter, mem_rosserPrimes, sub_sub_cancel]
    rw [←complement_mem_strictBox ht hn hr hs]
    tauto
  have hEq : S.image (fun β=>ξ-β)=T := by
    ext ω
    constructor
    · intro h
      obtain ⟨β,hβ,rfl⟩ := Finset.mem_image.mp h
      exact (hKey β).mp hβ
    · intro h
      exact Finset.mem_image.mpr ⟨ξ-ω,(hKey (ξ-ω)).mpr (by simpa only [sub_sub_cancel] using h),
        sub_sub_cancel _ _⟩
  change S.card=T.card
  rw [←hEq,Finset.card_image_of_injective _ (sub_right_injective (b:=ξ))]

theorem actual_sifted_edge_upper {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hSafe : Safe ξ) {p : Id} (hp : Prime p)
    {z A₀ I : ℝ} (hz : 0≤z) (hpz : z≤normI p) (hpx : ¬p∣prin ξ) :
    let x := σ r ξ*σ s ξ
    let D := lemma2Cutoff x A₀ p
    (((directComplementSifted ht hn ξ hr hs z).filter (fun β=>p∣prin β)).card:ℝ) ≤
      I*(directDensity p*prunedMass directDensity (normStop idealSize D) false 1 (rosserPrimes ξ z))+
        lemma2R₀ ht hn ξ hr hs I A₀ z p := by
  dsimp only
  let x := σ r ξ*σ s ξ
  let D := lemma2Cutoff x A₀ p
  let L := rosserPrimes ξ z
  let A := divisorRow (primeBox ht hn ξ hr hs) (fun ω=>prin (ξ-ω)) p
  have hnd := rosser_nodup ξ z
  have hallow (q : Id) (hq : q∈L) : Prime q ∧ ¬q∣prin ξ :=
    ⟨(rosser_mem_allowed hz hq).1,(rosser_mem_allowed hz hq).2.2⟩
  have hnot (q : Id) (hq : q∈L) : q≠p := fun e =>
    not_lt_of_ge hpz (e ▸ (rosser_mem_allowed hz hq).2.1)
  have hq (ω : GZ) (hω : ω∈A) : prin (ξ-ω)≠⊥ := by
    have hv := (Finset.mem_filter.mp (Finset.mem_filter.mp hω).1).1
    have hβ := (complement_mem_strictBox ht hn hr hs).mpr hv
    apply prin_ne
    intro he
    have hh := (mem_strictBox ht hn hr hs).mp hβ
    rw [he] at hh
    simp [σ] at hh
  let den (d : Id) : ℝ := if coprimeResidue ξ (d*p) then (phi (d*p):ℝ)⁻¹ else 0
  have huv := ideal_rosser_upper_bound (D:=D) (X:=I) hnd (fun q h=> (hallow q h).1) A
    (fun ω=>prin (ξ-ω)) hq den
  have hSub := upper_support_subset_lemma2 (ξ:=ξ) (x:=x) (A₀:=A₀) hz p
  have hErr : (∑ d∈upperSupport D L,|((divisorRow A (fun ω=>prin (ξ-ω)) d).card:ℝ)-I*den d|) ≤
      lemma2R₀ ht hn ξ hr hs I A₀ z p := by
    unfold lemma2R₀
    refine (Finset.sum_le_sum (fun d hd=>?_)).trans (Finset.sum_le_sum_of_subset_of_nonneg hSub ?_)
    · have hpd : IsCoprime p d := by
        obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp hd
        have hsub := retained_sublist _ _ _ (List.mem_toFinset.mp hR)
        exact large_prime_coprime_small_product hp (fun q h=>⟨(hallow q (hsub.subset h)).1,hnot q (hsub.subset h)⟩)
      unfold A den
      rw [primebox_coprime_double_row ht hn ξ hr hs p d hpd]
      have w : 1≤weight 3 d := one_le_pow₀ (by norm_num)
      have he : |((primeResidueSet ht hn ξ hr hs (d*p)).card:ℝ) -
          I*(if coprimeResidue ξ (d*p) then (phi (d*p):ℝ)⁻¹ else 0)| =
          directError ht hn ξ hr hs I (d*p) := by
        simp only [directError,mul_ite,mul_zero,div_eq_mul_inv]
      rw [he]
      exact le_mul_of_one_le_left (abs_nonneg _) w
    · intro d _ _
      exact mul_nonneg (zero_le_one.trans (show 1≤weight 3 d from one_le_pow₀ (by norm_num))) (abs_nonneg _)
  have hC := upper_prunedMass_edge hp hpx hSafe hnd (fun h=>hnot p h rfl) hallow D
  unfold den at huv
  rw [hC] at huv
  rw [complement_sifted_edge_card ht hn ξ hr hs p z]
  exact huv.trans (add_le_add_right (by simpa only [den] using hErr) _)

end RootTwoDot.HinzWeightedFinalBridge

end

section
namespace RootTwoDot.HinzWeightedFinalBridge
open HinzRosserPruning HinzRosserPrimeBox HinzIdealRosser HinzIdealRosserUpper HinzRosserActualMain
  HinzRosserMainRecurrence HinzSieveTailMass HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzMobius
  HinzDirectEligibleBox GoldenTypeI GoldenDirectSieve HinzSwitch UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

noncomputable def rawWeightedRosserMain (ξ : GZ) (x A₀ : ℝ) : ℝ :=
  let L := rosserPrimes ξ (lemma2PaperZ x)
  prunedMass directDensity (normStop idealSize (lemma2Cutoff x A₀ (⊤:Id))) true 1 L -
    (∑ p∈lemma2PaperPrimes ξ x,
      directDensity p*prunedMass directDensity (normStop idealSize (lemma2Cutoff x A₀ p)) false 1 L)/2

theorem actual_sifted_root_lower {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hSafe : Safe ξ) {z A₀ I : ℝ} (hz : 0≤z)
    (hD : z≤lemma2Cutoff (σ r ξ*σ s ξ) A₀ (⊤:Id)) :
    let x := σ r ξ*σ s ξ
    let D := lemma2Cutoff x A₀ (⊤:Id)
    let L := rosserPrimes ξ z
    I*prunedMass directDensity (normStop idealSize D) true 1 L - lemma2R₀ ht hn ξ hr hs I A₀ z ⊤ ≤
      ((directComplementSifted ht hn ξ hr hs z).card:ℝ) := by
  dsimp only
  let x := σ r ξ*σ s ξ
  let D := lemma2Cutoff x A₀ (⊤:Id)
  let L := rosserPrimes ξ z
  have he := complement_sifted_edge_card ht hn ξ hr hs ⊤ z
  have hTop (d : Id) : (⊤:Id)∣d := by rw [←Ideal.one_eq_top]; exact one_dvd _
  have hh (S : Finset GZ) (f : GZ→Id) : divisorRow S f ⊤=S :=
    Finset.filter_eq_self.mpr (fun _ _=>hTop _)
  rw [Finset.filter_eq_self.mpr (fun _ _=>hTop _),hh] at he
  have hBound := direct_rosser_box ht hn ξ hr hs (D:=D) (M:=I) hz
  dsimp only at hBound
  have he' := prunedMass_actual_phi (rosser_nodup ξ z) (ξ:=ξ)
    (fun p hm=>⟨(rosser_mem_allowed hz hm).1,(rosser_mem_allowed hz hm).2.2⟩) hSafe D
  rw [←he'] at hBound
  have hES : (∑ d∈idealSupport D L,directError ht hn ξ hr hs I d) ≤ lemma2R₀ ht hn ξ hr hs I A₀ z ⊤ := by
    unfold lemma2R₀
    refine (Finset.sum_le_sum (fun d _=>?_)).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (lower_support_subset_lemma2 (ξ:=ξ) hz hD) (fun d _ _=>mul_nonneg (zero_le_one.trans (show 1≤weight 3 d from one_le_pow₀ (by norm_num))) (abs_nonneg _)))
    rw [←Ideal.one_eq_top,mul_one]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ)≤3))
  have hP : ((primeBox ht hn ξ hr hs).filter (fun p=>
        ∀ d∈paperSmallPrimes ξ z,¬d∣prin (ξ-p))) =
      ((primeBox ht hn ξ hr hs).filter (fun p=>
        ∀ d∈rosserPrimes ξ z,¬d∣prin (ξ-p))) := by
    apply Finset.filter_congr
    intro p _
    simp only [mem_rosserPrimes]
  rw [hP,←he] at hBound
  linarith only [hES,hBound]

theorem actual_weighted_direct_rosser {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hSafe : Safe ξ) (I A₀ : ℝ)
    (hD : lemma2PaperZ (σ r ξ*σ s ξ)≤lemma2Cutoff (σ r ξ*σ s ξ) A₀ (⊤:Id)) :
    let x := σ r ξ*σ s ξ
    let z := lemma2PaperZ x
    let S := directComplementSifted ht hn ξ hr hs z
    I*rawWeightedRosserMain ξ x A₀ -
      (lemma2R₀ ht hn ξ hr hs I A₀ z ⊤ +
        (∑ p∈lemma2PaperPrimes ξ x,lemma2R₀ ht hn ξ hr hs I A₀ z p)/2) ≤
      (S.card:ℝ) - (∑ p∈lemma2PaperPrimes ξ x,(((S.filter (fun β=>p∣prin β)).card):ℝ))/2 := by
  dsimp only
  let x := σ r ξ*σ s ξ
  let z := lemma2PaperZ x
  let L := rosserPrimes ξ z
  let S := directComplementSifted ht hn ξ hr hs z
  have hz : 0≤z := Real.rpow_nonneg (mul_nonneg hr.le hs.le) _
  have hroot := actual_sifted_root_lower ht hn ξ hr hs hSafe (I:=I) hz hD
  have hrow (p : Id) (hp : p∈lemma2PaperPrimes ξ x) :
      (((S.filter (fun β=>p∣prin β)).card):ℝ) ≤
        I*(directDensity p*prunedMass directDensity
          (normStop idealSize (lemma2Cutoff x A₀ p)) false 1 L)+lemma2R₀ ht hn ξ hr hs I A₀ z p := by
    have hp' := (Finset.mem_filter.mp hp).2
    exact actual_sifted_edge_upper ht hn ξ hr hs hSafe hp'.1 hz hp'.2.1.le hp'.2.2.2
  have hR := Finset.sum_le_sum hrow
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at hR
  unfold rawWeightedRosserMain
  change _≤(S.card:ℝ)-_/2
  linarith only [hroot,hR]

end RootTwoDot.HinzWeightedFinalBridge

end

namespace RootTwoDot.HinzWeightedFinalBridge
open GoldenTypeI HinzSwitch HinzMitsuiUnweightedSector

set_option maxHeartbeats 1800000 in
def BalancedRawRosserLower (r s : ℝ) (raw : GZ→ℝ→ℝ) : Prop :=
  ∃ X₀ : ℝ, 1<X₀ ∧ ∀ (ξ : GZ) (_hr : 0<σ r ξ) (_hs : 0<σ s ξ),
    let x := σ r ξ*σ s ξ
    X₀≤x → σ r ξ+σ s ξ≤4*Real.sqrt x →
      (51/50:ℝ)*paperSwitchSingularFactor ξ/(idealDensity r s*Real.log x) ≤ raw ξ x

abbrev ActualRawRosserLower (r s : ℝ) : Prop :=
  BalancedRawRosserLower r s (fun ξ x=>rawWeightedRosserMain ξ x 147)

end RootTwoDot.HinzWeightedFinalBridge
