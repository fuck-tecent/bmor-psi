import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part082
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part031
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part074
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part069

section
namespace GoldbachDot.HinzWeightedFinalBridge
open HinzRosserPruning HinzRosserPrimeBox HinzIdealRosser HinzIdealRosserUpper HinzRosserActualMain
  HinzRosserMainRecurrence HinzSieveTailMass HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzMobius
  HinzDirectEligibleBox GoldenTypeI GoldenDirectSieve HinzSwitch UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem primebox_coprime_double_row {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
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

theorem complement_sifted_edge_card {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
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

theorem actual_sifted_edge_upper {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) {p : Id} (hp : Prime p)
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
  have hC := upper_prunedMass_edge hp hpx hnd (fun h=>hnot p h rfl) hallow D
  unfold den at huv
  rw [hC] at huv
  rw [complement_sifted_edge_card ht hn ξ hr hs p z]
  exact huv.trans (add_le_add_right (by simpa only [den] using hErr) _)

end GoldbachDot.HinzWeightedFinalBridge

end

section
namespace GoldbachDot.HinzWeightedFinalBridge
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

theorem actual_sifted_root_lower {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) {z A₀ I : ℝ} (hz : 0≤z)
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
    (fun p hm=>⟨(rosser_mem_allowed hz hm).1,(rosser_mem_allowed hz hm).2.2⟩) D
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

theorem actual_weighted_direct_rosser {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (I A₀ : ℝ)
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
  have hroot := actual_sifted_root_lower ht hn ξ hr hs (I:=I) hz hD
  have hrow (p : Id) (hp : p∈lemma2PaperPrimes ξ x) :
      (((S.filter (fun β=>p∣prin β)).card):ℝ) ≤
        I*(directDensity p*prunedMass directDensity
          (normStop idealSize (lemma2Cutoff x A₀ p)) false 1 L)+lemma2R₀ ht hn ξ hr hs I A₀ z p := by
    have hp' := (Finset.mem_filter.mp hp).2
    exact actual_sifted_edge_upper ht hn ξ hr hs hp'.1 hz hp'.2.1.le hp'.2.2.2
  have hR := Finset.sum_le_sum hrow
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at hR
  unfold rawWeightedRosserMain
  change _≤(S.card:ℝ)-_/2
  linarith only [hroot,hR]

end GoldbachDot.HinzWeightedFinalBridge

end

section
namespace GoldbachDot.HinzWeightedFinalBridge
open Filter GoldenTypeI GoldenDirectSieve HinzVaughan HinzDivisorMoment
open scoped Topology

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem sieve_root_cutoff_eventual :
    ∀ᶠ x : ℝ in atTop, lemma2PaperZ x≤lemma2Cutoff x 147 (⊤:Id) := by
  have ht := HinzDirectErrorsAsymptotic.log_pow_mul_x_rpow_tends_zero 294
    (by norm_num : (3/5:ℝ)<1)
  filter_upwards [ht.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1)),
    eventually_gt_atTop (1:ℝ)] with x h hx
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hs : 0<Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hL : Real.log (Real.sqrt x)=(Real.log x)/2 := by
    rw [Real.sqrt_eq_rpow,Real.log_rpow hx0]
    ring
  have hL0 : 0<Real.log (Real.sqrt x) := by rw [hL]; positivity
  have hE : (1+Real.log x)^294≤x^(2/5:ℝ) := by
    have he : (1+Real.log x)^294/x*x^(3/5:ℝ)=(1+Real.log x)^294/x^(2/5:ℝ) := by
      rw [show (2/5:ℝ)=1-3/5 by norm_num,Real.rpow_sub hx0,Real.rpow_one]
      field_simp [hx0.ne', (Real.rpow_pos_of_pos hx0 (3/5:ℝ)).ne']
    rw [he] at h
    exact ((div_lt_iff₀ (Real.rpow_pos_of_pos hx0 _)).mp h).le.trans_eq (one_mul _)
  have hPow : (Real.log (Real.sqrt x))^294≤(1+Real.log x)^294 := by
    apply pow_le_pow_left₀ hL0.le
    rw [hL]
    linarith
  have hN : normI (⊤:Id)=1 := by
    unfold normI
    rw [←Ideal.absNorm_eq_natCard,Ideal.absNorm_top, Nat.cast_one]
  unfold lemma2Cutoff
  rw [hN,div_one]
  apply le_max_of_le_right
  rw [show (-(2*(147:ℝ)))= -((294:ℕ):ℝ) by norm_num,Real.rpow_neg hL0.le,Real.rpow_natCast,
    ←div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos hL0 _)).mpr
  calc
    _ ≤ lemma2PaperZ x*x^(2/5:ℝ) := mul_le_mul_of_nonneg_left (hPow.trans hE) (by
      unfold lemma2PaperZ; exact Real.rpow_nonneg hx0.le _)
    _ = _ := by unfold lemma2PaperZ; rw [←Real.rpow_add hx0,Real.sqrt_eq_rpow]; congr 1; norm_num

end GoldbachDot.HinzWeightedFinalBridge

end

section
namespace GoldbachDot.HinzWeightedFinalBridge
open GoldenTypeI GoldenDirectSieve HinzSwitch HinzDirectEligibleBox HinzDeweightMeasures
  HinzVaughan HinzDivisorMoment HinzMitsuiUnweightedSector Filter
open scoped Classical BigOperators Topology
noncomputable section

 

abbrev ActualRawRosserLower (r s : ℝ) : Prop :=
  BalancedRawRosserLower r s (fun ξ x=>rawWeightedRosserMain ξ x 147)

 

theorem actual_raw_rosser_row {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) :
    BalancedRawRosserRow ht hn (fun ξ x=>rawWeightedRosserMain ξ x 147) := by
  obtain ⟨Y,hY⟩ := eventually_atTop.1 sieve_root_cutoff_eventual
  refine ⟨max 2 Y,(by norm_num : (1:ℝ)<2).trans_le (le_max_left _ _),?_⟩
  intro ξ hr hs W H x I z S hx _
  have hD := hY x ((le_max_right _ _).trans hx)
  exact actual_weighted_direct_rosser ht hn ξ hr hs I 147 hD

 

theorem balancedWeightedLower_of_actual_raw {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (hr : 1<r) (h : ActualRawRosserLower r s) : BalancedDirectWeightedLower ht hn :=
  balancedWeightedLower_of_raw ht hn hr h (actual_raw_rosser_row ht hn)

 

theorem analyticRepresentation_of_actual_raw {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (hr : 1<r) (h : ActualRawRosserLower r s) : HinzBridge.AnalyticRepresentation :=
  analyticRepresentation_of_balanced_direct_lower ht hn hr
    (balancedWeightedLower_of_actual_raw ht hn hr h)

end
end GoldbachDot.HinzWeightedFinalBridge

end

section
namespace GoldbachDot.HinzWeightedFinalBridge

 

theorem frozen_hinz_of_actual_raw {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (hr : 1<r) (h : ActualRawRosserLower r s) :
    (by
  classical
  exact ∃ N : ℕ, ∀ z : QuadraticAlgebra ℤ 1 1,
    0 < 2 * z.re + z.im → 0 < QuadraticAlgebra.norm z →
    (N : ℤ) ≤ QuadraticAlgebra.norm z →
    ∃ p q : QuadraticAlgebra ℤ 1 1,
      Prime p ∧ 0 < 2 * p.re + p.im ∧ 0 < QuadraticAlgebra.norm p ∧
      0 < 2 * q.re + q.im ∧ 0 < QuadraticAlgebra.norm q ∧
      (Prime q ∨ ∃ a b : QuadraticAlgebra ℤ 1 1,
        Prime a ∧ Prime b ∧
        0 < 2 * a.re + a.im ∧ 0 < QuadraticAlgebra.norm a ∧
        0 < 2 * b.re + b.im ∧ 0 < QuadraticAlgebra.norm b ∧ q = a * b) ∧
      p + q = z) :=
  HinzBridge.frozen_hinz_of_analytic_representation
    (analyticRepresentation_of_actual_raw ht hn hr h)

end GoldbachDot.HinzWeightedFinalBridge

end
