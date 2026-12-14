import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part028
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part014A
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part026

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Part030.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment GoldenDirectSieve
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem paperPrimorial_ne {ξ : GZ} {z : ℝ} : paperPrimorial ξ z ≠ ⊥ := by
  apply Multiset.prod_ne_zero
  intro hz
  have h := (Finset.mem_filter.mp (Finset.mem_filter.mp
    (show (0:Id) ∈ paperSmallPrimes ξ z from hz)).1).2.1
  exact h.ne_zero rfl


noncomputable def selbergLevel (ξ : GZ) (z : ℝ) : Finset Id :=
  (divs (paperPrimorial ξ z)).filter (fun d => normI d ≤ z)

theorem mem_selbergLevel {ξ : GZ} {z : ℝ} {d : Id} :
    d ∈ selbergLevel ξ z ↔ d ∣ paperPrimorial ξ z ∧ normI d ≤ z := by
  rw [selbergLevel,Finset.mem_filter,mem_divs paperPrimorial_ne]


theorem lcm_selbergLevel {ξ : GZ} {z : ℝ} (hz : 1 ≤ z) {d e : Id}
    (hd : d ∈ selbergLevel ξ z) (he : e ∈ selbergLevel ξ z) :
    d⊓e ∣ paperPrimorial ξ z ∧ d⊓e ≠ ⊥ ∧ normI (d⊓e) ≤ z^2 := by
  obtain ⟨hdV,hdN⟩ := mem_selbergLevel.mp hd
  obtain ⟨heV,heN⟩ := mem_selbergLevel.mp he
  have hVle := le_inf (Ideal.dvd_iff_le.mp hdV) (Ideal.dvd_iff_le.mp heV)
  have hde0 : d⊓e ≠ ⊥ := fun h => paperPrimorial_ne (le_bot_iff.mp (h ▸ hVle))
  have hd0 : d ≠ ⊥ := fun h => paperPrimorial_ne (zero_dvd_iff.mp (h ▸ hdV))
  have he0 : e ≠ ⊥ := fun h => paperPrimorial_ne (zero_dvd_iff.mp (h ▸ heV))
  have hL : d⊓e ∣ d*e := Ideal.dvd_iff_le.mpr Ideal.mul_le_inf
  refine ⟨Ideal.dvd_iff_le.mpr hVle,hde0,(normI_le_of_dvd (mul_ne_zero hd0 he0) hL).trans ?_⟩
  rw [normI_mul,pow_two]
  exact mul_le_mul hdN heN (zero_le_one.trans (normI_ge_one he0)) (zero_le_one.trans hz)


theorem switched_modulus_unit {ξ : GZ} {z : ℝ} {q : Id} (hq : q ∣ paperPrimorial ξ z) :
    IsUnit (Ideal.Quotient.mk q ξ) := by
  have hzero : siftCondition ξ z 0 := by
    intro p hp
    simpa only [sub_zero] using (Finset.mem_filter.mp hp).2
  have hc := (siftCondition_iff_coprime ξ z 0).mp hzero
  rw [sub_zero] at hc
  have htop : prin ξ ⊔ q = ⊤ := by
    apply top_unique
    rw [←hc.sup_eq]
    exact sup_le_sup_left (Ideal.dvd_iff_le.mp hq) _
  obtain ⟨a,ha,b,hb,hab⟩ := Ideal.isCoprime_iff_exists.mp (Ideal.isCoprime_iff_sup_eq.mpr htop)
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp ha
  have h := congrArg (Ideal.Quotient.mk q) hab
  rw [map_add,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr hb,add_zero,map_one] at h
  exact isUnit_iff_dvd_one.mpr ⟨Ideal.Quotient.mk q c,h.symm⟩


noncomputable def switchedProgression {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x : ℝ) (q : Id) : ℝ :=
  ∑ β ∈ strictBox htr hnm hr hs with q ∣ prin (ξ-β), paperA₀ ξ x β

theorem dvd_complement_iff_residue {q : Id} {ξ β : GZ} :
    q ∣ prin (ξ-β) ↔ Ideal.Quotient.mk q ξ = Ideal.Quotient.mk q β := by
  rw [Ideal.dvd_iff_le,prin,Ideal.span_singleton_le_iff_mem,Ideal.Quotient.mk_eq_mk_iff_sub_mem]

private theorem lcm_dvd_iff {d e I : Id} : d⊓e ∣ I ↔ d∣I ∧ e∣I := by
  simp only [Ideal.dvd_iff_le,le_inf_iff]


theorem switched_selberg_squared_majorant {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) (hz : 1 ≤ z)
    (hx : 1<σ r ξ*σ s ξ) (Lamb : Id → ℝ) (hLamb : Lamb ⊤ = 1) :
    let x := σ r ξ*σ s ξ
    (∑ β ∈ switchedSet htr hnm ξ hr hs z, paperA₀ ξ x β) ≤
      ∑ d ∈ selbergLevel ξ z, ∑ e ∈ selbergLevel ξ z,
        Lamb d * Lamb e * switchedProgression htr hnm ξ hr hs x (d⊓e) := by
  let x := σ r ξ*σ s ξ
  let B := strictBox htr hnm hr hs
  let S := switchedSet htr hnm ξ hr hs z
  let D := selbergLevel ξ z
  let A := paperA₀ ξ x
  let f (β : GZ) (d : Id) : ℝ := if d ∣ prin (ξ-β) then Lamb d else 0
  have hA (β : GZ) : 0 ≤ A β := Finset.sum_nonneg (fun d hd => rowWeight_nonneg hx hd β)
  have hone : (⊤:Id) ∈ D := by
    apply mem_selbergLevel.mpr
    rw [←Ideal.one_eq_top]
    refine ⟨one_dvd _,?_⟩
    have he : normI (1:Id) = 1 := by
      rw [Ideal.one_eq_top,normI,←Ideal.absNorm_eq_natCard,Ideal.absNorm_top,Nat.cast_one]
    rwa [he]
  have hrow (β : GZ) (hb : β ∈ S) : ∑ d ∈ D, f β d = 1 := by
    obtain ⟨_,hb₀⟩ := Finset.mem_filter.mp hb
    have hc := (siftCondition_iff_coprime ξ z β).mp hb₀
    rw [Finset.sum_eq_single_of_mem ⊤ hone]
    · simp [f,hLamb]
    · intro d hd hd₁
      apply ite_eq_right
      intro hdβ
      have hdV := (mem_selbergLevel.mp hd).1
      apply hd₁
      apply top_unique
      rw [←hc.sup_eq]
      exact sup_le (Ideal.dvd_iff_le.mp hdβ) (Ideal.dvd_iff_le.mp hdV)
  have hpoint (β : GZ) :
      A β * (∑ d ∈ D, f β d)^2 =
        ∑ d ∈ D, ∑ e ∈ D, Lamb d * Lamb e * (if d⊓e ∣ prin (ξ-β) then A β else 0) := by
    rw [pow_two,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e he => ?_)
    rw [lcm_dvd_iff]
    by_cases h₁ : d ∣ prin (ξ-β) <;> by_cases h₂ : e ∣ prin (ξ-β)
      <;> simp [f,h₁,h₂]
    ring
  change (∑ β∈S,A β) ≤ _
  calc
    _ = ∑ β ∈ S, A β * (∑ d ∈ D, f β d)^2 := by
      exact Finset.sum_congr rfl (fun b hb => by rw [hrow b hb,one_pow,mul_one])
    _ ≤ ∑ β ∈ B, A β * (∑ d ∈ D, f β d)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun β _ _ =>
        mul_nonneg (hA β) (sq_nonneg _))
    _ = ∑ d ∈ D, ∑ e ∈ D, Lamb d * Lamb e * switchedProgression htr hnm ξ hr hs x (d⊓e) := by
      simp_rw [hpoint]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun e he => ?_)
      rw [switchedProgression,Finset.sum_filter,Finset.mul_sum]


noncomputable def selbergBigLevel (ξ : GZ) (z : ℝ) : Finset Id :=
  (divs (paperPrimorial ξ z)).filter (fun d => normI d ≤ z^2)

theorem mem_selbergBigLevel {ξ : GZ} {z : ℝ} {d : Id} :
    d ∈ selbergBigLevel ξ z ↔ d ∣ paperPrimorial ξ z ∧ normI d ≤ z^2 := by
  rw [selbergBigLevel,Finset.mem_filter,mem_divs paperPrimorial_ne]

noncomputable def selbergLcmRows (ξ : GZ) (z : ℝ) (q : Id) : Finset (Id × Id) :=
  ((selbergLevel ξ z).product (selbergLevel ξ z)).filter (fun p => p.1⊓p.2=q)


noncomputable def selbergCoefficient (ξ : GZ) (z : ℝ) (Lamb : Id → ℝ) (q : Id) : ℝ :=
  ∑ p ∈ selbergLcmRows ξ z q, Lamb p.1 * Lamb p.2


theorem switched_selberg_grouped {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) (hz : 1 ≤ z)
    (hx : 1<σ r ξ*σ s ξ) (Lamb : Id → ℝ) (hLamb : Lamb ⊤ = 1) :
    let x := σ r ξ*σ s ξ
    (∑ β ∈ switchedSet htr hnm ξ hr hs z, paperA₀ ξ x β) ≤
      ∑ q ∈ selbergBigLevel ξ z, selbergCoefficient ξ z Lamb q *
        switchedProgression htr hnm ξ hr hs x q := by
  dsimp only
  let D := selbergLevel ξ z
  let Δ := selbergBigLevel ξ z
  let E := switchedProgression htr hnm ξ hr hs (σ r ξ*σ s ξ)
  let g (p : Id×Id) := p.1⊓p.2
  let f (p : Id×Id) := Lamb p.1 * Lamb p.2 * E (g p)
  have hD (p : Id×Id) (hp : p ∈ D.product D) : g p ∈ Δ := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hp
    obtain ⟨hd,_,hN⟩ := lcm_selbergLevel hz h₁ h₂
    exact mem_selbergBigLevel.mpr ⟨hd,hN⟩
  apply (switched_selberg_squared_majorant htr hnm ξ hr hs z hz hx Lamb hLamb).trans
  apply le_of_eq
  calc
    _ = ∑ p ∈ D.product D, f p := (Finset.sum_product D D f).symm
    _ = ∑ q ∈ Δ, ∑ p ∈ selbergLcmRows ξ z q, f p :=
      (Finset.sum_fiberwise_of_maps_to hD f).symm
    _ = _ := by
      refine Finset.sum_congr rfl (fun q hq => ?_)
      rw [selbergCoefficient,Finset.sum_mul]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      dsimp only [f,g,E]
      rw [(Finset.mem_filter.mp hp).2]

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem selberg_big_squarefree {ξ : GZ} {z : ℝ} {q : Id} (hq : q ∈ selbergBigLevel ξ z) :
    q ≠ ⊥ ∧ sf q := by
  have hqV := (mem_selbergBigLevel.mp hq).1
  have hV : paperPrimorial ξ z ≠ ⊥ := paperPrimorial_ne
  have hq0 : q ≠ ⊥ := by rintro rfl; exact hV (zero_dvd_iff.mp hqV)
  have hf : normalizedFactors (paperPrimorial ξ z) = (paperSmallPrimes ξ z).val :=
    normalizedFactors_prod_of_prime (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp
      (show p ∈ paperSmallPrimes ξ z from hp)).1).2.1)
  have h := (dvd_iff_normalizedFactors_le_normalizedFactors hq0 hV).mp hqV
  rw [hf] at h
  exact ⟨hq0, Multiset.nodup_of_le h (paperSmallPrimes ξ z).nodup⟩


theorem selberg_lcm_rows_card {ξ : GZ} {z : ℝ} {q : Id} (hq0 : q ≠ ⊥) (hqs : sf q) :
    (selbergLcmRows ξ z q).card ≤ 3^(omegaI q) := by
  let F := selbergLcmRows ξ z q
  let S := (divs q).sigma divs
  let code (p : Id×Id) : (_ : Id) × Id := ⟨p.1,p.1⊔p.2⟩
  have div₁ {p : Id×Id} (hp : p ∈ F) : p.1 ∣ q := by
    rw [←(Finset.mem_filter.mp hp).2]
    exact Ideal.dvd_iff_le.mpr inf_le_left
  have left0 {p : Id×Id} (hp : p ∈ F) : p.1 ≠ ⊥ :=
    by
      intro h
      have hd := div₁ hp
      rw [h,←Ideal.zero_eq_bot] at hd
      exact hq0 (zero_dvd_iff.mp hd)
  have hmap : Set.MapsTo code (F:Set (Id×Id)) (S:Set ((_ : Id) × Id)) := by
    intro p hp
    exact Finset.mem_sigma.mpr
      ⟨(mem_divs hq0).mpr (div₁ hp),(mem_divs (left0 hp)).mpr (Ideal.dvd_iff_le.mpr le_sup_left)⟩
  have hinj : Set.InjOn code (F:Set (Id×Id)) := by
    intro p hp p' hp' h
    have h₁ : p.1 = p'.1 := congrArg Sigma.fst h
    have h₂ : p.1⊔p.2 = p'.1⊔p'.2 := congrArg (fun p : (_ : Id) × Id => p.2) h
    have hp'₁ := Ideal.sup_mul_inf p.1 p.2
    have hp'₂ := Ideal.sup_mul_inf p'.1 p'.2
    rw [(Finset.mem_filter.mp hp).2] at hp'₁
    rw [(Finset.mem_filter.mp hp').2] at hp'₂
    have hpP : p.1*p.2 = p.1*p'.2 := calc
      _ = (p.1⊔p.2)*q := hp'₁.symm
      _ = (p'.1⊔p'.2)*q := congrArg (·*q) h₂
      _ = p'.1*p'.2 := hp'₂
      _ = p.1*p'.2 := congrArg (·*p'.2) h₁.symm
    exact Prod.ext h₁ (mul_left_cancel₀ (left0 hp) hpP)
  have hc := Finset.card_le_card_of_injOn code hmap hinj
  have hc' : (S.card:ℝ) = (3:ℝ)^(omegaI q) := by
    dsimp only [S]
    rw [Finset.card_sigma,Nat.cast_sum]
    calc
      _ = ∑ d ∈ divs q, weight 2 d := by
        refine Finset.sum_congr rfl (fun d hd => ?_)
        have hdd := (mem_divs hq0).mp hd
        have hd0 : d ≠ ⊥ := by
          intro h
          rw [h,←Ideal.zero_eq_bot] at hdd
          exact hq0 (zero_dvd_iff.mp hdd)
        have hds : sf d := Multiset.nodup_of_le ((dvd_iff_normalizedFactors_le_normalizedFactors hd0 hq0).mp hdd) hqs
        simpa [weight] using sf_weight_succ hd0 hds 1
      _ = _ := sf_weight_succ hq0 hqs 2
  have hcard : S.card = 3^(omegaI q) := by exact_mod_cast hc'
  exact hc.trans_eq hcard


theorem selbergCoefficient_abs_le {ξ : GZ} {z : ℝ} {q : Id}
    (hq : q ∈ selbergBigLevel ξ z) (Lamb : Id → ℝ)
    (hLamb : ∀ d ∈ selbergLevel ξ z, |Lamb d| ≤ 1) :
    |selbergCoefficient ξ z Lamb q| ≤ weight 3 q := by
  let F := selbergLcmRows ξ z q
  obtain ⟨hq0,hqs⟩ := selberg_big_squarefree hq
  calc
    _ ≤ ∑ p ∈ F, |Lamb p.1 * Lamb p.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ F, (1:ℝ) := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      rw [abs_mul]
      exact (mul_le_mul (hLamb p.1 h₁) (hLamb p.2 h₂) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    _ = (F.card:ℝ) := by simp
    _ ≤ _ := by
      unfold weight
      exact_mod_cast selberg_lcm_rows_card (ξ:=ξ) (z:=z) hq0 hqs


theorem switched_selberg_centered {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) (hz : 1 ≤ z)
    (hx : 1<σ r ξ*σ s ξ) (Lamb : Id → ℝ) (hLamb : Lamb ⊤ = 1)
    (hLe : ∀ d ∈ selbergLevel ξ z, |Lamb d| ≤ 1) :
    let x := σ r ξ*σ s ξ
    let M := ∑ β ∈ strictBox htr hnm hr hs, paperA₀ ξ x β
    (∑ β ∈ switchedSet htr hnm ξ hr hs z, paperA₀ ξ x β) ≤
      M * (∑ q ∈ selbergBigLevel ξ z, selbergCoefficient ξ z Lamb q / (phi q:ℝ)) +
      ∑ q ∈ selbergBigLevel ξ z, weight 3 q *
        |switchedProgression htr hnm ξ hr hs x q - M / (phi q:ℝ)| := by
  let x := σ r ξ*σ s ξ
  let M := ∑ β ∈ strictBox htr hnm hr hs, paperA₀ ξ x β
  let D := selbergBigLevel ξ z
  let c := selbergCoefficient ξ z Lamb
  let P := switchedProgression htr hnm ξ hr hs x
  let E (q : Id) := P q - M/(phi q:ℝ)
  change _ ≤ M * (∑ q∈D,c q/(phi q:ℝ)) + ∑ q∈D, weight 3 q * |E q|
  apply (switched_selberg_grouped htr hnm ξ hr hs z hz hx Lamb hLamb).trans
  change (∑ q∈D,c q * P q) ≤ _
  calc
    _ = ∑ q∈D, (M * (c q/(phi q:ℝ)) + c q * E q) := by
      apply Finset.sum_congr rfl
      intro q _
      dsimp only [E]
      ring
    _ = M * (∑ q∈D,c q/(phi q:ℝ)) + ∑ q∈D,c q * E q := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum]
    _ ≤ _ := by
      refine add_le_add le_rfl ?_
      refine Finset.sum_le_sum (fun q hq => ?_)
      calc
        _ ≤ |c q * E q| := le_abs_self _
        _ = |c q| * |E q| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right (selbergCoefficient_abs_le hq Lamb hLe) (abs_nonneg _)

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ


theorem exists_nonintegral_switch_cutoff (T : ℝ) (hT : (3/2:ℝ) ≤ T) :
    ∃ z : ℝ, 1 ≤ z ∧ T-1 < z ∧ z ≤ T ∧ ∀ I : Id, normI I ≠ z := by
  let n := ⌊T-1/2⌋₊
  have h0 : (0:ℝ) ≤ T-1/2 := by linarith
  have hn : 1 ≤ n := by apply Nat.le_floor; norm_num; linarith
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hle : (n:ℝ) ≤ T-1/2 := Nat.floor_le h0
  have hlt : T-1/2 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨(n:ℝ)+1/2,by linarith,by linarith,by linarith,?_⟩
  intro I hI
  unfold normI at hI
  have hl : (n:ℝ) < (Nat.card (GI ⧸ I):ℝ) := by linarith
  have hu : (Nat.card (GI ⧸ I):ℝ) < ((n+1:ℕ):ℝ) := by push_cast; linarith
  have hl' : n < Nat.card (GI ⧸ I) := by exact_mod_cast hl
  have hu' : Nat.card (GI ⧸ I) < n+1 := by exact_mod_cast hu
  omega

private theorem paperPrimorial_factors (ξ : GZ) (z : ℝ) :
    normalizedFactors (paperPrimorial ξ z) = (paperSmallPrimes ξ z).val :=
  normalizedFactors_prod_of_prime (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp
    (show p ∈ paperSmallPrimes ξ z from hp)).1).2.1)

private theorem div_paperPrimorial_coprime {ξ : GZ} {z : ℝ} {a : Id}
    (ha : a ∣ paperPrimorial ξ z) : IsCoprime a (prin ξ) := by
  have hzero : siftCondition ξ z 0 := by
    intro p hp
    simpa only [sub_zero] using (Finset.mem_filter.mp hp).2
  have h := (siftCondition_iff_coprime ξ z 0).mp hzero
  rw [sub_zero] at h
  apply Ideal.isCoprime_iff_sup_eq.mpr
  apply top_unique
  rw [←h.symm.sup_eq]
  exact sup_le_sup_right (Ideal.dvd_iff_le.mp ha) _


theorem dvd_paperPrimorial_iff {ξ : GZ} {a : Id} {z : ℝ} (hz : 0 ≤ z)
    (ha0 : a ≠ ⊥) (has : sf a) (haN : normI a < z) :
    a ∣ paperPrimorial ξ z ↔ IsCoprime a (prin ξ) := by
  constructor
  · exact div_paperPrimorial_coprime
  · intro hc
    have hV : paperPrimorial ξ z ≠ ⊥ := paperPrimorial_ne
    rw [dvd_iff_normalizedFactors_le_normalizedFactors ha0 hV,paperPrimorial_factors]
    apply (Multiset.le_iff_subset has).mpr
    intro p hp
    have hP := prime_of_normalized_factor _ hp
    have hd := dvd_of_mem_normalizedFactors hp
    have hn := (normI_le_of_dvd ha0 hd).trans_lt haN
    have hξ : ¬ p ∣ prin ξ := by
      intro hpξ
      have htop := sup_le (Ideal.dvd_iff_le.mp hd) (Ideal.dvd_iff_le.mp hpξ)
      rw [hc.sup_eq] at htop
      exact (Ideal.isPrime_of_prime hP).ne_top (top_le_iff.mp htop)
    exact Finset.mem_filter.mpr ⟨(mem_lemma2SmallPrimes hz).mpr ⟨hP,hn⟩,hξ⟩


noncomputable def paperGSupport (ξ : GZ) (d : Id) (y : ℝ) : Finset Id :=
  (bounded y).filter (fun a => sf a ∧ IsCoprime a (prin ξ) ∧ IsCoprime a d)


noncomputable def primorialGSupport (ξ : GZ) (d : Id) (z y : ℝ) : Finset Id :=
  (divs (paperPrimorial ξ z)).filter (fun a => normI a ≤ y ∧ IsCoprime a d)

theorem paperGSupport_eq_primorial_of_nonintegral {ξ : GZ} {d : Id} {z y : ℝ}
    (hy : 0 ≤ y) (hyz : y ≤ z) (hz : ∀ a : Id, normI a ≠ z) :
    paperGSupport ξ d y = primorialGSupport ξ d z y := by
  have hV : paperPrimorial ξ z ≠ ⊥ := paperPrimorial_ne
  ext a
  rw [paperGSupport,primorialGSupport,Finset.mem_filter,Finset.mem_filter,mem_bounded hy,mem_divs hV]
  constructor
  · rintro ⟨⟨ha0,hN⟩,has,hξ,hd⟩
    have hlt : normI a < z := lt_of_le_of_ne (hN.trans hyz) (hz a)
    exact ⟨(dvd_paperPrimorial_iff (hy.trans hyz) ha0 has hlt).mpr hξ,hN,hd⟩
  · rintro ⟨hVd,hN,hd⟩
    have ha0 : a ≠ ⊥ := by rintro rfl; exact hV (zero_dvd_iff.mp hVd)
    have h := (dvd_iff_normalizedFactors_le_normalizedFactors ha0 hV).mp hVd
    rw [paperPrimorial_factors] at h
    exact ⟨⟨ha0,hN⟩,Multiset.nodup_of_le h (paperSmallPrimes ξ z).nodup,
      div_paperPrimorial_coprime hVd,hd⟩

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzMobius HinzDivisorEnergy HinzDivisorMoment GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

private theorem prime_norm_gt_two {p : Id} (_hp : Prime p) : 2 < sieveN p :=
  (by norm_num : (2:ℝ)<3).trans_le (sieveN_ge p)

noncomputable def localG (p : Id) : ℝ := (sieveN p-2)⁻¹


noncomputable def sieveG (a : Id) : ℝ :=
  ∏ p ∈ (normalizedFactors a).toFinset, localG p

noncomputable def paperG (ξ : GZ) (d : Id) (y : ℝ) : ℝ :=
  ∑ a ∈ paperGSupport ξ d y, sieveG a

noncomputable def paperRho (ξ : GZ) (z : ℝ) (d : Id) : ℝ :=
  if d ∈ selbergLevel ξ z then
    muI d * (∏ p ∈ (normalizedFactors d).toFinset, (1+localG p)) *
      paperG ξ d (z/normI d) / paperG ξ ⊤ z
  else 0

private theorem localG_pos {p : Id} (hP : Prime p) : 0< localG p :=
  inv_pos.mpr (sub_pos.mpr (prime_norm_gt_two hP))

theorem sieveG_pos (a : Id) : 0 < sieveG a :=
  Finset.prod_pos (fun _p hp => localG_pos (prime_of_normalized_factor _ (Multiset.mem_toFinset.mp hp)))

theorem paperG_nonneg (ξ : GZ) (d : Id) (y : ℝ) : 0 ≤ paperG ξ d y :=
  Finset.sum_nonneg (fun a _ => (sieveG_pos a).le)

private theorem top_norm : normI (⊤:Id) = 1 := by
  rw [normI,←Ideal.absNorm_eq_natCard,Ideal.absNorm_top,Nat.cast_one]

private theorem top_factors : normalizedFactors (⊤:Id) = 0 := by
  rw [←Ideal.one_eq_top,normalizedFactors_one]

theorem paperG_top_pos (ξ : GZ) {z : ℝ} (hz : 1 ≤ z) : 0 < paperG ξ ⊤ z := by
  have htop : (⊤:Id) ∈ paperGSupport ξ ⊤ z := by
    apply Finset.mem_filter.mpr
    refine ⟨(mem_bounded (zero_le_one.trans hz)).mpr ⟨top_ne_bot,top_norm ▸ hz⟩, ?_⟩
    refine ⟨?_,Ideal.isCoprime_iff_sup_eq.mpr (top_sup_eq _),Ideal.isCoprime_iff_sup_eq.mpr (top_sup_eq _)⟩
    simp [sf,top_factors]
  apply (sieveG_pos (⊤:Id)).trans_le
  exact Finset.single_le_sum (fun a _ => (sieveG_pos a).le) htop

theorem paperRho_top (ξ : GZ) {z : ℝ} (hz : 1 ≤ z) : paperRho ξ z ⊤ = 1 := by
  have hd : (⊤:Id) ∈ selbergLevel ξ z := by
    apply mem_selbergLevel.mpr
    refine ⟨?_,by simpa only [top_norm] using hz⟩
    rw [←Ideal.one_eq_top]
    exact one_dvd _
  rw [paperRho,ite_eq_left hd,top_norm,div_one,top_factors]
  simp [muI,top_factors,(paperG_top_pos ξ hz).ne']


theorem paperRho_printed {ξ : GZ} {z : ℝ} {d : Id} (hd : d ∈ selbergLevel ξ z) :
    paperRho ξ z d =
      muI d * (∏ p ∈ (normalizedFactors d).toFinset, (1-1/(sieveN p-1))⁻¹) *
        paperG ξ d (z/normI d) / paperG ξ ⊤ z := by
  rw [paperRho,ite_eq_left hd]
  congr 1
  congr 1
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have h := prime_norm_gt_two (prime_of_normalized_factor _ (Multiset.mem_toFinset.mp hp))
  have h₁ : sieveN p-1 ≠ 0 := by linarith
  have h₂ : sieveN p-2 ≠ 0 := by linarith
  have h₃ : 1-1/(sieveN p-1) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have h := (eq_div_iff h₁).mp he
    linarith
  have he : 1-1/(sieveN p-1) = (sieveN p-2)/(sieveN p-1) := by
    field_simp [h₁]
    ring
  rw [he,inv_div,localG,←one_div]
  field_simp [h₂]
  ring

private theorem divisorProduct_sum {d : Id} (hd0 : d ≠ ⊥) (hds : sf d) :
    (∑ e ∈ divs d, sieveG e) =
      ∏ p ∈ (normalizedFactors d).toFinset, (1+localG p) := by
  let S := (normalizedFactors d).toFinset
  let F (U : Finset Id) : Id := U.val.prod
  have spec (U : Finset Id) (hU : U∈S.powerset) : normalizedFactors (F U) = U.val := by
    apply normalizedFactors_prod_eq_self_of_subset (a:=d)
    intro p hp
    exact Multiset.mem_toFinset.mp (Finset.mem_powerset.mp hU (show p∈U from hp))
  have hinj : Set.InjOn F (S.powerset : Finset (Finset Id)) := by
    intro U hu V hv he
    apply Finset.val_inj.mp
    rw [←spec U hu,←spec V hv,he]
  have him : S.powerset.image F = divs d := by
    ext e
    rw [Finset.mem_image,mem_divs hd0]
    constructor
    · rintro ⟨U,hu,rfl⟩
      have hU0 : F U ≠ 0 := by
        apply Multiset.prod_ne_zero
        intro hp
        have h' : (0:Id)∈normalizedFactors d := Multiset.mem_toFinset.mp
           (Finset.mem_powerset.mp hu (show (0:Id)∈U from hp))
        exact (prime_of_normalized_factor _ h').ne_zero rfl
      rw [dvd_iff_normalizedFactors_le_normalizedFactors hU0 hd0, spec U hu]
      exact (Multiset.le_iff_subset U.nodup).mpr
        (fun p hp => Multiset.mem_toFinset.mp (Finset.mem_powerset.mp hu (show p∈U from hp)))
    · intro h
      have he0 : e ≠ ⊥ := by rintro rfl; exact hd0 (zero_dvd_iff.mp h)
      have hle := (dvd_iff_normalizedFactors_le_normalizedFactors he0 hd0).mp h
      have hes := Multiset.nodup_of_le hle hds
      let U := (normalizedFactors e).toFinset
      have hU : U⊆S := by
        intro p hp
        exact Multiset.mem_toFinset.mpr (Multiset.subset_of_le hle (Multiset.mem_toFinset.mp hp))
      refine ⟨U,Finset.mem_powerset.mpr hU,?_⟩
      dsimp [F,U]
      simpa [hes.dedup] using Ideal.prod_normalizedFactors_eq_self he0
  rw [←him,Finset.sum_image hinj]
  calc
    _ = ∑ U ∈ S.powerset, ∏ p ∈ U, localG p := by
      refine Finset.sum_congr rfl (fun U hU => ?_)
      rw [sieveG,spec U hU]
      simp
    _ = _ := by
      simpa only [add_comm] using (Finset.prod_add_one (f:=localG) S).symm

private theorem coprime_of_dvd_right {a d e : Id} (h : IsCoprime a d) (hd : e∣d) :
    IsCoprime a e := by
  apply Ideal.isCoprime_iff_sup_eq.mpr
  apply top_unique
  rw [←h.sup_eq]
  exact sup_le_sup_left (Ideal.dvd_iff_le.mp hd) _

private theorem sieveG_mul {a b : Id} (ha : a≠⊥) (hb : b≠⊥) (hc : IsCoprime a b) :
    sieveG (a*b) = sieveG a * sieveG b := by
  unfold sieveG
  rw [normalizedFactors_mul ha hb,Multiset.toFinset_add,Finset.prod_union]
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have hp' := Multiset.mem_toFinset.mp hp
  have hq' := Multiset.mem_toFinset.mp hq
  have h := sup_le (Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hp'))
    (Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hq'))
  rw [hc.sup_eq] at h
  exact (Ideal.isPrime_of_prime (prime_of_normalized_factor _ hp')).ne_top (top_le_iff.mp h)

private theorem paperG_top_eq_level {ξ : GZ} {z : ℝ} (hz : 1 ≤ z) (hzN : ∀ I : Id, normI I ≠ z) :
    paperG ξ ⊤ z = ∑ a ∈ selbergLevel ξ z, sieveG a := by
  rw [paperG,paperGSupport_eq_primorial_of_nonintegral (zero_le_one.trans hz) le_rfl hzN]
  have h : primorialGSupport ξ ⊤ z z = selbergLevel ξ z := by
    ext a
    simp only [primorialGSupport,selbergLevel,Finset.mem_filter]
    have ha : IsCoprime a (⊤:Id) := Ideal.isCoprime_iff_sup_eq.mpr (sup_top_eq _)
    simp [ha]
  rw [h]


theorem paperRho_abs_le {ξ : GZ} {z : ℝ} (hz : 1 ≤ z) (hzN : ∀ I : Id, normI I ≠ z)
    {d : Id} (hd : d ∈ selbergLevel ξ z) : |paperRho ξ z d| ≤ 1 := by
  let V := paperPrimorial ξ z
  obtain ⟨hdV,hdz⟩ := mem_selbergLevel.mp hd
  have hV : V≠⊥ := paperPrimorial_ne
  have hd0 : d≠⊥ := by rintro rfl; exact hV (zero_dvd_iff.mp hdV)
  have hD1 := normI_ge_one hd0
  have hD0 := zero_lt_one.trans_le hD1
  have hds : sf d :=
    (selberg_big_squarefree (ξ:=ξ) (z:=z) (q:=d)
      (mem_selbergBigLevel.mpr ⟨hdV,hdz.trans (by nlinarith)⟩)).2
  let A := primorialGSupport ξ d z (z/normI d)
  let E := divs d
  let S := selbergLevel ξ z
  let f (p : Id×Id) := p.1*p.2
  have hy : 0 ≤ z/normI d := div_nonneg (zero_le_one.trans hz) hD0.le
  have hyz := div_le_self (zero_le_one.trans hz) hD1
  have hGa : paperG ξ d (z/normI d) = ∑ a ∈ A, sieveG a := by
    rw [paperG,paperGSupport_eq_primorial_of_nonintegral hy hyz hzN]
  have facts (p : Id×Id) (hp : p ∈ A.product E) :
      p.1∣V ∧ normI p.1≤ z/normI d ∧ IsCoprime p.1 d ∧ p.2∣d := by
    obtain ⟨hpA,hpE⟩ := Finset.mem_product.mp hp
    obtain ⟨ha,han,hc⟩ := Finset.mem_filter.mp hpA
    exact ⟨(mem_divs hV).mp ha,han,hc,(mem_divs hd0).mp hpE⟩
  have hmap : (A.product E).image f ⊆ S := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨ha,hn,hc,he⟩ := facts p hp
    apply mem_selbergLevel.mpr
    constructor
    · change p.1*p.2 ∣ V
      rw [Ideal.mul_eq_inf_of_isCoprime (coprime_of_dvd_right hc he)]
      exact Ideal.dvd_iff_le.mpr (le_inf (Ideal.dvd_iff_le.mp ha)
        (Ideal.dvd_iff_le.mp (he.trans hdV)))
    · change normI (p.1*p.2) ≤ z
      rw [normI_mul]
      have ha0 : p.1≠⊥ := by intro h; rw [h,←Ideal.zero_eq_bot] at ha; exact hV (zero_dvd_iff.mp ha)
      calc
        _ ≤ normI p.1 * normI d := mul_le_mul_of_nonneg_left (normI_le_of_dvd hd0 he)
          (zero_le_one.trans (normI_ge_one ha0))
        _ ≤ _ := (le_div_iff₀ hD0).mp hn
  have hinj : Set.InjOn f (A.product E : Finset (Id×Id)) := by
    intro p hp p' hp' he
    change p.1*p.2=p'.1*p'.2 at he
    obtain ⟨_,_,hc,hdp⟩ := facts p hp
    obtain ⟨_,_,hc',hdp'⟩ := facts p' hp'
    have hpp' : p.2 ∣ p'.2 := (coprime_of_dvd_right hc' hdp).symm.dvd_of_dvd_mul_left
      (by rw [←he]; exact ⟨p.1,mul_comm _ _⟩)
    have hp'p : p'.2 ∣ p.2 := (coprime_of_dvd_right hc hdp').symm.dvd_of_dvd_mul_left
      (by rw [he]; exact ⟨p'.1,mul_comm _ _⟩)
    have h₂ : p.2=p'.2 := le_antisymm (Ideal.dvd_iff_le.mp hp'p) (Ideal.dvd_iff_le.mp hpp')
    have hp0 : p.2≠⊥ := by
      intro h; rw [h,←Ideal.zero_eq_bot] at hdp; exact hd0 (zero_dvd_iff.mp hdp)
    have h₁ : p.1=p'.1 := mul_right_cancel₀ hp0 (by
      change p.1*p.2=p'.1*p'.2 at he
      rw [←h₂] at he
      exact he)
    exact Prod.ext h₁ h₂
  have hconvol : (∏ p ∈ (normalizedFactors d).toFinset, (1+localG p)) *
      paperG ξ d (z/normI d) ≤ paperG ξ ⊤ z := by
    rw [←divisorProduct_sum hd0 hds,hGa,paperG_top_eq_level hz hzN,mul_comm]
    calc
      _ = ∑ a ∈ A, ∑ e ∈ E, sieveG a * sieveG e := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.mul_sum]
      _ = ∑ p ∈ A.product E,sieveG p.1 * sieveG p.2 :=
        (Finset.sum_product A E (fun p=> sieveG p.1*sieveG p.2)).symm
      _ = ∑ t ∈ (A.product E).image f, sieveG t := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl (fun p hp => ?_)
        obtain ⟨ha,_,hc,he⟩ := facts p hp
        have ha0 : p.1≠⊥ := by intro h; rw [h,←Ideal.zero_eq_bot] at ha; exact hV (zero_dvd_iff.mp ha)
        have he0 : p.2≠⊥ := by intro h; rw [h,←Ideal.zero_eq_bot] at he; exact hd0 (zero_dvd_iff.mp he)
        exact (sieveG_mul ha0 he0 (coprime_of_dvd_right hc he)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hmap (fun a _ _ => (sieveG_pos a).le)
  have hprod : 0 ≤ ∏ p ∈ (normalizedFactors d).toFinset, (1+localG p) := by
    refine Finset.prod_nonneg (fun p hp => ?_)
    have h := localG_pos (prime_of_normalized_factor _ (Multiset.mem_toFinset.mp hp))
    linarith
  have hG := paperG_top_pos ξ hz
  rw [paperRho,ite_eq_left hd,abs_div,abs_mul,abs_mul,abs_of_pos hG,abs_of_nonneg hprod,
    abs_of_nonneg (paperG_nonneg _ _ _)]
  apply (div_le_iff₀ hG).mpr
  rw [one_mul,mul_assoc]
  exact (mul_le_of_le_one_left (mul_nonneg hprod (paperG_nonneg _ _ _)) (abs_muI_le d)).trans hconvol

theorem paperRho_zero_of_norm_gt {ξ : GZ} {z : ℝ} {d : Id} (hd : z < normI d) :
    paperRho ξ z d = 0 := by
  rw [paperRho,ite_eq_right]
  exact fun h => (not_lt_of_ge (mem_selbergLevel.mp h).2) hd


theorem switched_paperRho_centered {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) (hz : 1 ≤ z)
    (hzN : ∀ I : Id, normI I ≠ z) (hx : 1<σ r ξ*σ s ξ) :
    let x := σ r ξ*σ s ξ
    let M := ∑ β ∈ strictBox htr hnm hr hs, paperA₀ ξ x β
    (∑ β ∈ switchedSet htr hnm ξ hr hs z, paperA₀ ξ x β) ≤
      M * (∑ q ∈ selbergBigLevel ξ z, selbergCoefficient ξ z (paperRho ξ z) q / (phi q:ℝ)) +
      ∑ q ∈ selbergBigLevel ξ z, weight 3 q *
        |switchedProgression htr hnm ξ hr hs x q - M / (phi q:ℝ)| :=
  switched_selberg_centered htr hnm ξ hr hs z hz hx (paperRho ξ z) (paperRho_top ξ hz)
    (fun d hd => paperRho_abs_le hz hzN hd)

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzMobius HinzDivisorEnergy HinzDivisorMoment GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem sf_divisor_products (a : Id → ℝ) {d : Id} (hd0 : d ≠ ⊥) (hds : sf d) :
    (∑ e ∈ divs d, ∏ p ∈ (normalizedFactors e).toFinset, a p) =
      ∏ p ∈ (normalizedFactors d).toFinset, (1+a p) := by
  let S := (normalizedFactors d).toFinset
  let F (U : Finset Id) : Id := U.val.prod
  have spec (U : Finset Id) (hU : U∈S.powerset) : normalizedFactors (F U) = U.val := by
    apply normalizedFactors_prod_eq_self_of_subset (a:=d)
    intro p hp
    exact Multiset.mem_toFinset.mp (Finset.mem_powerset.mp hU (show p∈U from hp))
  have hinj : Set.InjOn F (S.powerset : Finset (Finset Id)) := by
    intro U hu V hv he
    apply Finset.val_inj.mp
    rw [←spec U hu,←spec V hv,he]
  have him : S.powerset.image F = divs d := by
    ext e
    rw [Finset.mem_image,mem_divs hd0]
    constructor
    · rintro ⟨U,hu,rfl⟩
      have hU0 : F U ≠ 0 := by
        apply Multiset.prod_ne_zero
        intro hp
        have h' : (0:Id)∈normalizedFactors d := Multiset.mem_toFinset.mp
           (Finset.mem_powerset.mp hu (show (0:Id)∈U from hp))
        exact (prime_of_normalized_factor _ h').ne_zero rfl
      rw [dvd_iff_normalizedFactors_le_normalizedFactors hU0 hd0, spec U hu]
      exact (Multiset.le_iff_subset U.nodup).mpr
        (fun p hp => Multiset.mem_toFinset.mp (Finset.mem_powerset.mp hu (show p∈U from hp)))
    · intro h
      have he0 : e ≠ ⊥ := by rintro rfl; exact hd0 (zero_dvd_iff.mp h)
      have hle := (dvd_iff_normalizedFactors_le_normalizedFactors he0 hd0).mp h
      have hes := Multiset.nodup_of_le hle hds
      let U := (normalizedFactors e).toFinset
      have hU : U⊆S := by
        intro p hp
        exact Multiset.mem_toFinset.mpr (Multiset.subset_of_le hle (Multiset.mem_toFinset.mp hp))
      refine ⟨U,Finset.mem_powerset.mpr hU,?_⟩
      dsimp [F,U]
      simpa [hes.dedup] using Ideal.prod_normalizedFactors_eq_self he0
  rw [←him,Finset.sum_image hinj]
  calc
    _ = ∑ U ∈ S.powerset, ∏ p ∈ U, a p := by
      refine Finset.sum_congr rfl (fun U hU => ?_)
      rw [spec U hU]
      simp
    _ = _ := by
      simpa only [add_comm] using (Finset.prod_add_one (f:=a) S).symm


noncomputable def sieveNu (a : Id) : ℝ :=
  ((normalizedFactors a).map fun p => (sieveN p-1)⁻¹).prod

theorem sieveNu_finset {a : Id} (ha : sf a) :
    sieveNu a = ∏ p ∈ (normalizedFactors a).toFinset, (sieveN p-1)⁻¹ := by
  unfold sieveNu
  have h (S : Multiset Id) (hs : S.Nodup) :
      (S.map fun p => (sieveN p-1)⁻¹).prod = ∏ p∈S.toFinset,(sieveN p-1)⁻¹ := by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons p S ih =>
      obtain ⟨hno,hd⟩ := Multiset.nodup_cons.mp hs
      rw [Multiset.map_cons,Multiset.prod_cons,Multiset.toFinset_cons,
        Finset.prod_insert (fun hm => hno (Multiset.mem_toFinset.mp hm)),ih hd]
  exact h _ ha

theorem prime_norm_gt_one {p : Id} (hp : Prime p) : 1 < normI p := by
  have h0 : Ideal.absNorm p ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hp.ne_zero
  have h1 : Ideal.absNorm p ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr (fun h=> hp.not_isUnit (Ideal.isUnit_iff.mpr h))
  have h : 1 < Ideal.absNorm p := by omega
  unfold normI
  rw [←Ideal.absNorm_eq_natCard]
  exact_mod_cast h

theorem sieveNu_pos (a : Id) : 0 < sieveNu a := by
  apply Multiset.prod_pos
  intro v hv
  obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hv
  exact inv_pos.mpr (sub_pos.mpr ((by norm_num : (1:ℝ)<3).trans_le (sieveN_ge p)))

theorem sieveNu_mul {a b : Id} (ha : a≠⊥) (hb : b≠⊥) : sieveNu (a*b) = sieveNu a * sieveNu b := by
  rw [sieveNu,sieveNu,sieveNu,normalizedFactors_mul ha hb,Multiset.map_add,Multiset.prod_add]

theorem phi_inv_eq_sieveNu {a : Id} (ha0 : a≠⊥) (has : sf a)
    {ξ : GZ} (hParity : (⟨0,1⟩ : GZ) ∣ ξ) (hc : IsCoprime a (prin ξ)) :
    ((phi a:ℝ)⁻¹) = sieveNu a := by
  rw [squarefree_phi_product a ha0 has,Nat.cast_prod,←Finset.prod_inv_distrib,sieveNu_finset has]
  calc
    _ = ∏ p : (normalizedFactors a).toFinset, (sieveN (p:Id)-1)⁻¹ := by
      refine Finset.prod_congr rfl (fun p _ => ?_)
      have h := normI_ge_one (prime_of_normalized_factor _ (Multiset.mem_toFinset.mp p.property)).ne_zero
      have h1 : 1 ≤ Nat.card (GZ ⧸ (p:Id)) := by unfold normI at h; exact_mod_cast h
      have hm := Multiset.mem_toFinset.mp p.property
      have hP := prime_of_normalized_factor _ hm
      have hd := dvd_of_mem_normalizedFactors hm
      have hξ : ¬ p.val ∣ prin ξ := by
        intro hpξ
        have htop := sup_le (Ideal.dvd_iff_le.mp hd) (Ideal.dvd_iff_le.mp hpξ)
        rw [hc.sup_eq] at htop
        exact (Ideal.isPrime_of_prime hP).ne_top (top_le_iff.mp htop)
      rw [Nat.cast_sub h1,Nat.cast_one,sieveN_eq hP (norm_ne_two_of_allowed hParity hP hξ)]
      rfl
    _ = _ := Finset.prod_coe_sort (normalizedFactors a).toFinset (fun p : Id => (sieveN p-1)⁻¹)

theorem dvd_mem_selbergLevel {ξ : GZ} {z : ℝ} {d e : Id}
    (hd : d ∈ selbergLevel ξ z) (he : e ∣ d) : e ∈ selbergLevel ξ z := by
  obtain ⟨hV,hNd⟩ := mem_selbergLevel.mp hd
  have hd0 : d≠⊥ := by rintro rfl; exact paperPrimorial_ne (zero_dvd_iff.mp hV)
  exact mem_selbergLevel.mpr ⟨he.trans hV,(normI_le_of_dvd hd0 he).trans hNd⟩

theorem selbergLevel_squarefree {ξ : GZ} {z : ℝ} {d : Id} (hd : d ∈ selbergLevel ξ z) :
    d ≠ ⊥ ∧ sf d := by
  have hV : paperPrimorial ξ z ≠ ⊥ := paperPrimorial_ne
  have h := (mem_selbergLevel.mp hd).1
  have h0 : d≠⊥ := by rintro rfl; exact hV (zero_dvd_iff.mp h)
  have hf : normalizedFactors (paperPrimorial ξ z) = (paperSmallPrimes ξ z).val :=
    normalizedFactors_prod_of_prime (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp
      (show p ∈ paperSmallPrimes ξ z from hp)).1).2.1)
  have hle := (dvd_iff_normalizedFactors_le_normalizedFactors h0 hV).mp h
  rw [hf] at hle
  exact ⟨h0,Multiset.nodup_of_le hle (paperSmallPrimes ξ z).nodup⟩

private theorem inv_sieveNu_eq_divisor_sum {a : Id} (ha0 : a≠⊥) (has : sf a) :
    (sieveNu a)⁻¹ = ∑ k ∈ divs a, (sieveG k)⁻¹ := by
  calc
    _ = ∏ p ∈ (normalizedFactors a).toFinset, (1+(localG p)⁻¹) := by
      rw [sieveNu_finset has,←Finset.prod_inv_distrib]
      simp only [inv_inv]
      apply Finset.prod_congr rfl
      intro p _
      unfold localG
      simp only [inv_inv]
      ring
    _ = ∑ k ∈ divs a, ∏ p ∈ (normalizedFactors k).toFinset, (localG p)⁻¹ :=
      (sf_divisor_products (fun p => (localG p)⁻¹) ha0 has).symm
    _ = _ := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [sieveG,←Finset.prod_inv_distrib]


theorem switched_selberg_diagonal (ξ : GZ) (hParity : (⟨0,1⟩ : GZ) ∣ ξ) {z : ℝ} (hz : 1 ≤ z) (Lamb : Id → ℝ) :
    (∑ d ∈ selbergLevel ξ z, ∑ e ∈ selbergLevel ξ z,
      Lamb d * Lamb e / (phi (d⊓e):ℝ)) =
      ∑ k ∈ selbergLevel ξ z, (sieveG k)⁻¹ *
        (∑ d ∈ selbergLevel ξ z with k ∣ d, sieveNu d * Lamb d)^2 := by
  let D := selbergLevel ξ z
  let f (d : Id) := sieveNu d * Lamb d
  have local_diag (d e : Id) (hd : d∈D) (he : e∈D) :
      Lamb d * Lamb e / (phi (d⊓e):ℝ) =
        ∑ k ∈ D, if k ∣ d ∧ k ∣ e then (sieveG k)⁻¹ * f d * f e else 0 := by
    obtain ⟨_,_,_⟩ := lcm_selbergLevel hz hd he
    have hdeL : d⊓e ∈ selbergBigLevel ξ z := by
      obtain ⟨h,_,hN⟩ := lcm_selbergLevel hz hd he
      exact mem_selbergBigLevel.mpr ⟨h,hN⟩
    obtain ⟨hde0,hdes⟩ := selberg_big_squarefree hdeL
    obtain ⟨hd0,_⟩ := selbergLevel_squarefree hd
    obtain ⟨he0,_⟩ := selbergLevel_squarefree he
    have hsupD : d⊔e∈D := dvd_mem_selbergLevel hd (Ideal.dvd_iff_le.mpr le_sup_left)
    obtain ⟨hsup0,hsups⟩ := selbergLevel_squarefree hsupD
    have hprod : sieveNu (d⊔e)*sieveNu (d⊓e) = sieveNu d * sieveNu e := by
      rw [←sieveNu_mul hsup0 hde0,Ideal.sup_mul_inf,sieveNu_mul hd0 he0]
    have hEq : sieveNu (d⊓e) = sieveNu d * sieveNu e * (sieveNu (d⊔e))⁻¹ := by
      rw [←hprod,mul_comm (sieveNu (d⊔e)),mul_assoc,mul_inv_cancel₀ (sieveNu_pos _).ne',mul_one]
    have hS : (D.filter (fun k => k ∣ d ∧ k ∣ e)) = divs (d⊔e) := by
      ext k
      rw [Finset.mem_filter,mem_divs hsup0]
      have hh : k ∣ d ⊔ e ↔ k ∣ d ∧ k ∣ e := by simp only [Ideal.dvd_iff_le,sup_le_iff]
      exact ⟨fun h => hh.mpr h.2,fun h => ⟨dvd_mem_selbergLevel hsupD h,hh.mp h⟩⟩
    rw [div_eq_mul_inv,phi_inv_eq_sieveNu hde0 hdes hParity
        (div_paperPrimorial_coprime (mem_selbergBigLevel.mp hdeL).1),hEq,←Finset.sum_filter,hS,
      inv_sieveNu_eq_divisor_sum hsup0 hsups]
    simp only [f,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    ring
  calc
    _ = ∑ d ∈ D, ∑ e ∈ D, ∑ k ∈ D,
        if k ∣ d ∧ k ∣ e then (sieveG k)⁻¹ * f d * f e else 0 := by
      refine Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (fun e he => local_diag d e hd he))
    _ = ∑ k ∈ D, ∑ d ∈ D, ∑ e ∈ D,
        if k ∣ d ∧ k ∣ e then (sieveG k)⁻¹ * f d * f e else 0 := by
      calc
        _ = ∑ d ∈ D, ∑ k ∈ D, ∑ e ∈ D,
            if k ∣ d ∧ k ∣ e then (sieveG k)⁻¹ * f d * f e else 0 :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = _ := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [pow_two]
      simp only [Finset.sum_filter,Finset.sum_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (fun e he => ?_))
      by_cases hd' : k ∣ d <;> by_cases he' : k ∣ e <;> simp [f,hd',he']
      ring

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzMobius HinzDivisorEnergy HinzDivisorMoment GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem quotientIdeal_unique {d k a : Id} (hk : k≠⊥) (he : d=k*a) : quotI d k = a := by
  have h : k ∣ d := ⟨a,he⟩
  exact mul_left_cancel₀ hk ((quotI_spec (Ideal.dvd_iff_le.mp h)).symm.trans he)

private theorem coprime_sq_product {k a : Id} (hk0 : k≠⊥) (ha0 : a≠⊥) (h : sf (k*a)) :
    sf k ∧ sf a ∧ IsCoprime k a := by
  have hN := (Multiset.nodup_add.mp (by simpa only [sf,normalizedFactors_mul hk0 ha0] using h :
    (normalizedFactors k + normalizedFactors a).Nodup))
  refine ⟨hN.1,hN.2.1,?_⟩
  rw [Ideal.isCoprime_iff_sup_eq,Ideal.sup_eq_prod_inf_factors hk0 ha0,
    Multiset.inter_eq_zero_iff_disjoint.mpr hN.2.2,Multiset.prod_zero,Ideal.one_eq_top]

theorem sf_divisor_of_sf {d a : Id} (hd0 : d≠⊥) (hds : sf d) (ha : a ∣ d) : a≠⊥ ∧ sf a := by
  have ha0 : a≠⊥ := by rintro rfl; exact hd0 (zero_dvd_iff.mp ha)
  exact ⟨ha0,Multiset.nodup_of_le ((dvd_iff_normalizedFactors_le_normalizedFactors ha0 hd0).mp ha) hds⟩

private theorem muI_sq_of_sf {d : Id} (hd : sf d) : (muI d)^2=1 := by
  have h : |muI d| = 1 := by simp [muI,show (normalizedFactors d).Nodup from hd,abs_pow]
  rw [←sq_abs,h,one_pow]

private theorem muG_split {k a : Id} (hk : k≠⊥) (ha : a≠⊥) (h : sf (k*a)) :
    (muI (k*a) * sieveG (k*a)) * muI a = (muI k * sieveG k) * sieveG a := by
  obtain ⟨hks,has,hc⟩ := coprime_sq_product hk ha h
  have hμ : muI (k*a) = muI k * muI a := by
    have hn : (normalizedFactors k + normalizedFactors a).Nodup := by
      simpa only [sf,normalizedFactors_mul hk ha] using h
    simp only [muI,show (normalizedFactors k).Nodup from hks,
      show (normalizedFactors a).Nodup from has,ite_true,normalizedFactors_mul hk ha,hn,
      Multiset.card_add,pow_add]
  have hG : sieveG (k*a) = sieveG k * sieveG a := by
    unfold sieveG
    rw [normalizedFactors_mul hk ha,Multiset.toFinset_add,Finset.prod_union]
    have hdis : Disjoint (normalizedFactors k) (normalizedFactors a) := by
      apply (Multiset.nodup_add.mp _).2.2
      simpa only [sf,normalizedFactors_mul hk ha] using h
    exact Finset.disjoint_left.mpr (fun p hp hp' =>
      (Multiset.disjoint_left.mp hdis (Multiset.mem_toFinset.mp hp)) (Multiset.mem_toFinset.mp hp'))
  rw [hμ,hG]
  calc
    _ = (muI k * sieveG k) * sieveG a * (muI a)^2 := by ring
    _ = _ := by rw [muI_sq_of_sf has,mul_one]

private theorem nu_mul_primeProduct {k : Id} (hk : sf k) :
    sieveNu k * (∏ p ∈ (normalizedFactors k).toFinset, (1+localG p)) = sieveG k := by
  rw [sieveNu_finset hk,←Finset.prod_mul_distrib,sieveG]
  apply Finset.prod_congr rfl
  intro p hp
  have hP := prime_of_normalized_factor _ (Multiset.mem_toFinset.mp hp)
  have hN := sieveN_ge p
  have h₁ : sieveN p-1 ≠ 0 := by linarith
  have h₂ : sieveN p-2 ≠ 0 := by linarith
  unfold localG
  rw [←one_div,←one_div]
  field_simp [h₁,h₂]
  ring


theorem selberg_upper_quotient_image {ξ : GZ} {z : ℝ} {k : Id}
    (hk : k ∈ selbergLevel ξ z) :
    ((selbergLevel ξ z).filter (fun d => k∣d)).image (fun d => quotI d k) =
      primorialGSupport ξ k z (z/normI k) := by
  have hV : paperPrimorial ξ z≠⊥ := paperPrimorial_ne
  obtain ⟨hk0,hks⟩ := selbergLevel_squarefree hk
  have hkN := zero_lt_one.trans_le (normI_ge_one hk0)
  ext a
  rw [Finset.mem_image,primorialGSupport,Finset.mem_filter,mem_divs hV]
  constructor
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨hD,hK⟩ := Finset.mem_filter.mp hd
    obtain ⟨hVd,hz⟩ := mem_selbergLevel.mp hD
    obtain ⟨hd0,hds⟩ := selbergLevel_squarefree hD
    let b := quotI d k
    have hb : d=k*b := quotI_spec (Ideal.dvd_iff_le.mp hK)
    have hbD : b∣d := ⟨k,hb.trans (mul_comm _ _)⟩
    obtain ⟨hb0,_⟩ := sf_divisor_of_sf hd0 hds hbD
    have hcd := (coprime_sq_product hk0 hb0 (hb ▸ hds)).2.2
    have hbn : normI b≤ z/normI k := by
      apply (le_div_iff₀ hkN).mpr
      rw [mul_comm,←normI_mul,←hb]
      exact hz
    exact ⟨hbD.trans hVd,hbn,hcd.symm⟩
  · rintro ⟨haV,haN,hac⟩
    let d := k*a
    have kd : k∣d := ⟨a,rfl⟩
    have hVd : d ∣ paperPrimorial ξ z := by
      change k*a ∣ paperPrimorial ξ z
      rw [Ideal.mul_eq_inf_of_isCoprime hac.symm]
      exact Ideal.dvd_iff_le.mpr (le_inf (Ideal.dvd_iff_le.mp (mem_selbergLevel.mp hk).1)
        (Ideal.dvd_iff_le.mp haV))
    have hdn : normI d ≤ z := by
      rw [show d=k*a from rfl,normI_mul,mul_comm]
      exact (le_div_iff₀ hkN).mp haN
    exact ⟨d,Finset.mem_filter.mpr ⟨mem_selbergLevel.mpr ⟨hVd,hdn⟩,kd⟩,quotientIdeal_unique hk0 rfl⟩

noncomputable def idealY (ξ : GZ) (z : ℝ) (d : Id) : ℝ :=
    muI d * sieveG d / paperG ξ ⊤ z


theorem paperRho_mobius_tail {ξ : GZ} {z : ℝ} (hz : 1 ≤ z) (hzN : ∀ I : Id, normI I ≠ z)
    {k : Id} (hk : k ∈ selbergLevel ξ z) :
    sieveNu k * paperRho ξ z k =
      ∑ d ∈ selbergLevel ξ z with k ∣ d, idealY ξ z d * muI (quotI d k) := by
  let D := selbergLevel ξ z
  let B := D.filter (fun d => k∣d)
  let f (d : Id) := quotI d k
  let A := primorialGSupport ξ k z (z/normI k)
  let C := muI k * sieveG k / paperG ξ ⊤ z
  obtain ⟨hk0,hks⟩ := selbergLevel_squarefree hk
  have hN1 := normI_ge_one hk0
  have hN0 := zero_lt_one.trans_le hN1
  have hinj : Set.InjOn f (B:Set Id) := by
    intro a ha b hb he
    have h₁ := quotI_spec (Ideal.dvd_iff_le.mp (Finset.mem_filter.mp ha).2)
    have h₂ := quotI_spec (Ideal.dvd_iff_le.mp (Finset.mem_filter.mp hb).2)
    change quotI a k = quotI b k at he
    rw [h₁,h₂,he]
  have hG : paperG ξ k (z/normI k) = ∑ a ∈ A, sieveG a := by
    rw [paperG,paperGSupport_eq_primorial_of_nonintegral (div_nonneg (zero_le_one.trans hz) hN0.le)
      (div_le_self (zero_le_one.trans hz) hN1) hzN]
  calc
    _ = C * paperG ξ k (z/normI k) := by
      rw [paperRho,ite_eq_left hk]
      have h := nu_mul_primeProduct hks
      dsimp only [C]
      calc
        _ = muI k *
            (sieveNu k * (∏ p ∈ (normalizedFactors k).toFinset, (1+localG p))) *
              paperG ξ k (z/normI k) / paperG ξ ⊤ z := by ring
        _ = _ := by rw [h]; ring
    _ = ∑ d ∈ B, C * sieveG (f d) := by
      have hF : B.image f = A := selberg_upper_quotient_image hk
      rw [hG,←hF,Finset.mul_sum,Finset.sum_image hinj]
    _ = _ := by
      refine Finset.sum_congr rfl (fun d hd => ?_)
      obtain ⟨hD,hdK⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd0,hds⟩ := selbergLevel_squarefree hD
      have he : d=k*f d := quotI_spec (Ideal.dvd_iff_le.mp hdK)
      have hf0 : f d≠⊥ := (sf_divisor_of_sf hd0 hds ⟨k,he.trans (mul_comm _ _)⟩).1
      have h := muG_split hk0 hf0 (he ▸ hds)
      change muI (k*f d) * sieveG (k*f d) * muI (f d) = _ at h
      rw [←he] at h
      dsimp only [C,idealY]
      calc
        _ = ((muI k * sieveG k) * sieveG (f d)) / paperG ξ ⊤ z := by ring
        _ = ((muI d * sieveG d) * muI (f d)) / paperG ξ ⊤ z := congrArg (· / paperG ξ ⊤ z) h.symm
        _ = _ := by ring

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzMobius HinzDivisorEnergy HinzDivisorMoment GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ


theorem selberg_interval_mobius {ξ : GZ} {z : ℝ} {k n : Id}
    (hn : n ∈ selbergLevel ξ z) (hk : k ∣ n) :
    (∑ d ∈ selbergLevel ξ z with k∣d ∧ d∣n, muI (quotI n d)) = if k=n then 1 else 0 := by
  obtain ⟨hn0,_⟩ := selbergLevel_squarefree hn
  obtain ⟨t,ht⟩ := (inferInstance : n.IsPrincipal).principal
  change n = Ideal.span ({t}:Set GZ) at ht
  have ht0 : t ≠ 0 := fun h => hn0 (ht.trans (Ideal.span_singleton_eq_bot.mpr h))
  let _ : NeZero t := ⟨ht0⟩
  have htn : t∈n := by rw [ht]; exact Ideal.mem_span_singleton_self _
  let N : DivWindow t := ⟨n,htn⟩
  let K : DivWindow t := ⟨k, (Ideal.dvd_iff_le.mp hk) htn⟩
  have hNK : N ≤ K := Ideal.dvd_iff_le.mp hk
  let E := (selbergLevel ξ z).filter (fun d => k∣d ∧ d∣n)
  let f (b : DivWindow t) : Id := b.1
  have hi : (Finset.Icc N K).image f = E := by
    ext d
    rw [Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨hL,hU⟩ := Finset.mem_Icc.mp hb
      have hd : b.1∣n := Ideal.dvd_iff_le.mpr hL
      exact ⟨dvd_mem_selbergLevel hn hd,Ideal.dvd_iff_le.mpr hU,hd⟩
    · rintro ⟨_,hk',hn'⟩
      have hnd := Ideal.dvd_iff_le.mp hn'
      let b : DivWindow t := ⟨d,hnd htn⟩
      exact ⟨b,Finset.mem_Icc.mpr ⟨hnd,Ideal.dvd_iff_le.mp hk'⟩,rfl⟩
  have hinj : Set.InjOn f (Finset.Icc N K : Set (DivWindow t)) := fun _ _ _ _ h => Subtype.ext h
  have hq := quotI_spec (Ideal.dvd_iff_le.mp hk)
  have hq0 : quotI n k ≠ ⊥ := by
    intro h
    rw [h,←Ideal.zero_eq_bot,mul_zero,Ideal.zero_eq_bot] at hq
    exact hn0 hq
  have hsum := muI_divisor_sum (quotI n k) hq0 (divs (quotI n k)) (fun d => mem_divs hq0)
  have hone : quotI n k = (1:Id) ↔ k=n := by
    constructor
    · intro h
      rw [h,mul_one] at hq
      exact hq.symm
    · intro he
      have hk0 : k≠⊥ := by rwa [he]
      exact quotientIdeal_unique hk0 (by simp only [he,mul_one])
  change (∑ d ∈ E, muI (quotI n d)) = _
  calc
    _ = ∑ d ∈ Finset.Icc N K, muI (quotI n d.1) := by rw [←hi,Finset.sum_image hinj]
    _ = ∑ a ∈ divs (quotI n k), muI a :=
      HinzTypeIICoefficient.left_divisor_sum t hNK muI
    _ = _ := by rw [hsum]; simp only [hone]


theorem paperRho_zeta_tail {ξ : GZ} {z : ℝ} (hz : 1 ≤ z) (hzN : ∀ I : Id, normI I ≠ z)
    {k : Id} (hk : k ∈ selbergLevel ξ z) :
    (∑ d ∈ selbergLevel ξ z with k∣d, sieveNu d * paperRho ξ z d) = idealY ξ z k := by
  let D := selbergLevel ξ z
  let Y := idealY ξ z
  calc
    _ = ∑ d ∈ D with k∣d, ∑ n ∈ D with d∣n, Y n * muI (quotI n d) := by
      refine Finset.sum_congr rfl (fun d hd => paperRho_mobius_tail hz hzN (Finset.mem_filter.mp hd).1)
    _ = ∑ d ∈ D, ∑ n ∈ D, if k∣d ∧ d∣n then Y n * muI (quotI n d) else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      by_cases hd : k∣d <;> simp [hd,Finset.sum_filter]
    _ = ∑ n ∈ D, if k=n then Y n else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      rw [←Finset.sum_filter,←Finset.mul_sum]
      by_cases hkn : k∣n
      · rw [selberg_interval_mobius hn hkn]
        by_cases he : k=n <;> simp [he]
      · have hE : D.filter (fun d=> k∣d ∧ d∣n) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro d hd
          obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hd
          exact hkn (h₁.trans h₂)
        have hh : k≠n := fun he => hkn (he ▸ dvd_rfl)
        rw [hE,Finset.sum_empty,mul_zero,ite_eq_right (fun h => hh h)]
    _ = _ := by
      have hkD : k∈D := hk
      simp [Finset.sum_ite_eq, hkD, Y]

private theorem G_top_sum {ξ : GZ} {z : ℝ} (hz : 1 ≤ z) (hzN : ∀ I : Id, normI I ≠ z) :
    paperG ξ ⊤ z = ∑ u ∈ selbergLevel ξ z, sieveG u := by
  rw [paperG,paperGSupport_eq_primorial_of_nonintegral (zero_le_one.trans hz) le_rfl hzN]
  have h : primorialGSupport ξ ⊤ z z = selbergLevel ξ z := by
    ext u
    have hc : IsCoprime u (⊤:Id) := Ideal.isCoprime_iff_sup_eq.mpr (sup_top_eq _)
    simp [primorialGSupport,selbergLevel,hc]
  rw [h]


theorem paperRho_quadratic (ξ : GZ) (hParity : (⟨0,1⟩ : GZ) ∣ ξ) {z : ℝ} (hz : 1 ≤ z) (hzN : ∀ I : Id, normI I ≠ z) :
    (∑ d ∈ selbergLevel ξ z, ∑ e ∈ selbergLevel ξ z,
      paperRho ξ z d * paperRho ξ z e / (phi (d⊓e):ℝ)) = (paperG ξ ⊤ z)⁻¹ := by
  rw [switched_selberg_diagonal ξ hParity hz (paperRho ξ z)]
  have hG := (paperG_top_pos ξ hz).ne'
  calc
    _ = ∑ k ∈ selbergLevel ξ z, sieveG k / (paperG ξ ⊤ z)^2 := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [paperRho_zeta_tail hz hzN hk,idealY,div_pow,mul_pow]
      have hs := (selbergLevel_squarefree hk).2
      have hμ : (muI k)^2 = 1 := by
        have h : |muI k|=1 := by simp [muI,show (normalizedFactors k).Nodup from hs,abs_pow]
        rw [←sq_abs,h,one_pow]
      rw [hμ,one_mul,←mul_div_assoc,pow_two,←mul_assoc,inv_mul_cancel₀ (sieveG_pos k).ne',one_mul]
    _ = _ := by
      rw [←Finset.sum_div,←G_top_sum hz hzN]
      field_simp


theorem paperRho_grouped_main (ξ : GZ) (hParity : (⟨0,1⟩ : GZ) ∣ ξ) {z : ℝ} (hz : 1 ≤ z)
    (hzN : ∀ I : Id, normI I ≠ z) :
    (∑ q ∈ selbergBigLevel ξ z, selbergCoefficient ξ z (paperRho ξ z) q / (phi q:ℝ)) =
      (paperG ξ ⊤ z)⁻¹ := by
  let D := selbergLevel ξ z
  let Δ := selbergBigLevel ξ z
  let L := paperRho ξ z
  let f (p : Id × Id) := L p.1 * L p.2 / (phi (p.1⊓p.2):ℝ)
  let g (p : Id × Id) := p.1⊓p.2
  have hmap (p : Id×Id) (hp : p ∈ D.product D) : g p ∈ Δ := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hp
    obtain ⟨hd,_,hN⟩ := lcm_selbergLevel hz h₁ h₂
    exact mem_selbergBigLevel.mpr ⟨hd,hN⟩
  calc
    _ = ∑ q ∈ Δ, ∑ p ∈ selbergLcmRows ξ z q, f p := by
      refine Finset.sum_congr rfl (fun q hq => ?_)
      rw [selbergCoefficient,Finset.sum_div]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      dsimp only [f,L]
      rw [(Finset.mem_filter.mp hp).2]
    _ = ∑ p ∈ D.product D, f p := Finset.sum_fiberwise_of_maps_to hmap f
    _ = _ := (Finset.sum_product D D f).trans (paperRho_quadratic ξ hParity hz hzN)


theorem switched_paperRho_optimal_bound {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hParity : (⟨0,1⟩ : GZ) ∣ ξ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) (hz : 1 ≤ z)
    (hzN : ∀ I : Id, normI I ≠ z) (hx : 1<σ r ξ*σ s ξ) :
    let x := σ r ξ*σ s ξ
    let M := ∑ β ∈ strictBox htr hnm hr hs, paperA₀ ξ x β
    (∑ β ∈ switchedSet htr hnm ξ hr hs z, paperA₀ ξ x β) ≤
      M / paperG ξ ⊤ z +
      ∑ q ∈ selbergBigLevel ξ z, weight 3 q *
        |switchedProgression htr hnm ξ hr hs x q - M / (phi q:ℝ)| := by
  have h := switched_paperRho_centered htr hnm ξ hr hs z hz hzN hx
  rw [paperRho_grouped_main ξ hParity hz hzN] at h
  simpa only [div_eq_mul_inv] using h

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

def sigmaOneTripleCondition (ξ : GZ) (m : Pair) (β : GZ) : Prop :=
  Prime (prin (ξ-β)) ∧ pairIdeal m ∣ prin β ∧ Prime (quotI (prin β) (pairIdeal m))

noncomputable def sigmaOneRows {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (m : Pair) : Finset GZ :=
  (strictBox htr hnm hr hs).filter (sigmaOneTripleCondition ξ m)

noncomputable def smallOmegaBox {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) : Finset GZ :=
  (strictBox htr hnm hr hs).filter (fun β => normI (prin (ξ-β)) ≤ z)

noncomputable def smallOmegaRows {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) (m : Pair) : Finset GZ :=
  (smallOmegaBox htr hnm ξ hr hs z).filter (sigmaOneTripleCondition ξ m)

theorem sigmaOneRows_partition {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) (m : Pair) :
    (smallOmegaRows htr hnm ξ hr hs z m).card +
    (primeTripleRowsAbove htr hnm ξ hr hs z m).card =
    (sigmaOneRows htr hnm ξ hr hs m).card := by
  let P (β : GZ) := normI (prin (ξ-β)) ≤ z
  let R := sigmaOneRows htr hnm ξ hr hs m
  have h1 : R.filter P = smallOmegaRows htr hnm ξ hr hs z m := by
    ext β
    simp only [R,P,sigmaOneRows,smallOmegaRows,smallOmegaBox,Finset.mem_filter,and_assoc]
    tauto
  have h2 : R.filter (fun β => ¬P β) = primeTripleRowsAbove htr hnm ξ hr hs z m := by
    ext β
    simp only [R,P,sigmaOneRows,primeTripleRowsAbove,sigmaOneTripleCondition,
      Finset.mem_filter,not_le,and_assoc]
    tauto
  rw [←h1,←h2]
  exact Finset.card_filter_add_card_filter_not _


theorem sigmaOne_pair_fiber_card_le {ξ β : GZ} {x : ℝ} (hx : 1 < x) :
    ((paperSigmaOnePairs ξ x).filter (fun m => sigmaOneTripleCondition ξ m β)).card ≤ 9 := by
  let B := (paperSigmaOnePairs ξ x).filter (fun m => sigmaOneTripleCondition ξ m β)
  change B.card ≤ 9
  by_cases hB : B.Nonempty
  · obtain ⟨m,hm⟩ := hB
    have hpairs {e : Pair} (he : e ∈ B) : e ∈ paperPairs ξ x :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
    obtain ⟨hp,hq,_,_,_,_⟩ := (mem_paperPairs hx).mp (hpairs hm)
    obtain ⟨_,hd,ht⟩ := (Finset.mem_filter.mp hm).2
    have he := quotI_spec (Ideal.dvd_iff_le.mp hd)
    let F := normalizedFactors (prin β)
    have hprβ : prin β ≠ ⊥ := by
      rw [he,pairIdeal]
      exact mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) ht.ne_zero
    have hFc : F.card = 3 := by
      rw [show F = normalizedFactors (prin β) from rfl,he,pairIdeal,
        normalizedFactors_mul (mul_ne_zero hp.ne_zero hq.ne_zero) ht.ne_zero,
        normalizedFactors_mul hp.ne_zero hq.ne_zero,
        normalizedFactors_irreducible hp.irreducible,normalizedFactors_irreducible hq.irreducible,
        normalizedFactors_irreducible ht.irreducible]
      simp
    have hSub : B ⊆ F.toFinset.product F.toFinset := by
      intro e he
      obtain ⟨h₁,h₂,_,_,_,_⟩ := (mem_paperPairs hx).mp (hpairs he)
      obtain ⟨_,hde,_⟩ := (Finset.mem_filter.mp he).2
      have h1d : e.1 ∣ prin β := dvd_trans ⟨e.2,rfl⟩ hde
      have h2d : e.2 ∣ prin β := dvd_trans ⟨e.1,mul_comm _ _⟩ hde
      refine Finset.mem_product.mpr ⟨Multiset.mem_toFinset.mpr ?_,Multiset.mem_toFinset.mpr ?_⟩
      · exact (Ideal.mem_normalizedFactors_iff hprβ).mpr ⟨Ideal.isPrime_of_prime h₁,Ideal.dvd_iff_le.mp h1d⟩
      · exact (Ideal.mem_normalizedFactors_iff hprβ).mpr ⟨Ideal.isPrime_of_prime h₂,Ideal.dvd_iff_le.mp h2d⟩
    have h3 : F.toFinset.card ≤ 3 := (Multiset.toFinset_card_le F).trans hFc.le
    calc
      _ ≤ (F.toFinset.product F.toFinset).card := Finset.card_le_card hSub
      _ = F.toFinset.card * F.toFinset.card := Finset.card_product _ _
      _ ≤ _ := Nat.mul_le_mul h3 h3
  · have he : B=∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    simp [he]

private theorem smallOmegaBox_card {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) {z : ℝ} (hz : 1≤ z)
    (K : ℕ) (hK : σ r ξ*σ s ξ < (2:ℝ)^K) :
    ((smallOmegaBox htr hnm ξ hr hs z).card:ℝ) ≤ 2*(K:ℝ)*z := by
  let B := smallOmegaBox htr hnm ξ hr hs z
  let E := B.image (fun b => ξ-b)
  have hE : E.card = B.card :=
    Finset.card_image_of_injOn (sub_right_injective (b:=ξ)).injOn
  have hcard :=
    small_norm_box_count htr hnm hr hs (zero_lt_one.trans_le hz) K hK E (by
      intro ω hω
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hω
      obtain ⟨hbB,hbN⟩ := Finset.mem_filter.mp hb
      obtain ⟨h1,h2,h3,h4⟩ := (mem_strictBox htr hnm hr hs).mp
        ((complement_mem_strictBox htr hnm hr hs).mpr hbB)
      refine ⟨h1,h2.le,h3,h4.le,?_⟩
      rwa [norm_prin htr hnm h1.le h3.le] at hbN)
  have hcast : (B.card:ℝ) ≤ (K:ℝ)*((⌊z⌋₊:ℝ)+1) := by
    rw [←hE]
    exact_mod_cast hcard
  apply hcast.trans
  have hfloor := Nat.floor_le (zero_le_one.trans hz)
  nlinarith only [mul_le_mul_of_nonneg_left (show (⌊z⌋₊:ℝ)+1 ≤ 2*z by linarith) (Nat.cast_nonneg K)]

private theorem card_filter_indicator {α : Type*} (B : Finset α) (P : α → Prop) :
    ((B.filter P).card:ℝ) = ∑ b∈B, if P b then (1:ℝ) else 0 := by
  rw [←Finset.sum_filter]
  simp


theorem paper_sigma_one_small_omega {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) {z : ℝ} (hz : 1≤ z)
    (hx : 1<σ r ξ*σ s ξ) :
    let x := σ r ξ*σ s ξ
    (∑ m ∈ paperSigmaOnePairs ξ x, ((smallOmegaRows htr hnm ξ hr hs z m).card:ℝ)) ≤
      18*(3+1/Real.log 2)*(1+Real.log x)*z := by
  let x := σ r ξ*σ s ξ
  let B := smallOmegaBox htr hnm ξ hr hs z
  let P := paperSigmaOnePairs ξ x
  obtain ⟨K,hK,hKL⟩ := choose_dyadic_depth x hx.le
  have hbox : (B.card:ℝ) ≤ 2*(K:ℝ)*z := smallOmegaBox_card htr hnm ξ hr hs hz K hK
  change (∑ m ∈ P, ((B.filter (sigmaOneTripleCondition ξ m)).card:ℝ)) ≤ _
  calc
    _ = ∑ β ∈ B, ((P.filter (fun m => sigmaOneTripleCondition ξ m β)).card:ℝ) := by
      simp only [card_filter_indicator]
      exact Finset.sum_comm
    _ ≤ ∑ _ ∈ B, (9:ℝ) := Finset.sum_le_sum (fun β _ => by
      exact_mod_cast sigmaOne_pair_fiber_card_le (ξ:=ξ) (β:=β) hx)
    _ = 9*(B.card:ℝ) := by simp [mul_comm]
    _ ≤ 9*(2*(K:ℝ)*z) := mul_le_mul_of_nonneg_left hbox (by norm_num)
    _ ≤ _ := by
      have hk : (K:ℝ) ≤ (3+1/Real.log 2)*(1+Real.log x) := by linarith
      nlinarith only [mul_le_mul_of_nonneg_right hk (zero_le_one.trans hz)]


theorem paper_sigma_one_full_eventual {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r) :
    ∃ X : ℝ, 1< X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ),
      X ≤ σ r ξ*σ s ξ → 1≤ z → z≤(σ r ξ*σ s ξ)^(1/3:ℝ) →
      let x := σ r ξ*σ s ξ
      let δ := paperThirdSlack x
      (∑ m ∈ paperSigmaOnePairs ξ x, ((sigmaOneRows htr hnm ξ hr hs m).card:ℝ)) ≤
        (1+2*δ)*(∑ β ∈ switchedSet htr hnm ξ hr hs z,paperA₀ ξ x β) +
          2*x^(1-δ/4) := by
  obtain ⟨Y,hY,hhigh⟩ := paper_sigma_one_above_bound htr hnm hr1
  obtain ⟨A,hA,habs⟩ := paper_third_absorb_logs
  refine ⟨max Y A,hY.trans_le (le_max_left _ _),?_⟩
  intro ξ hr hs z hx hz₀ hz₁
  let x := σ r ξ*σ s ξ
  let δ := paperThirdSlack x
  let M := ∑ β ∈ switchedSet htr hnm ξ hr hs z,paperA₀ ξ x β
  let S := paperSigmaOnePairs ξ x
  let B := ∑ m ∈ S, ((smallOmegaRows htr hnm ξ hr hs z m).card:ℝ)
  let R := ∑ m ∈ S, ((primeTripleRowsAbove htr hnm ξ hr hs z m).card:ℝ)
  have hy : Y≤ x := (le_max_left _ _).trans hx
  have hx₁ := hY.trans_le hy
  have hhi : R ≤ (1+2*δ)*M+x^(1-δ/4) := hhigh ξ hr hs z hy
  obtain ⟨hδ₀,hδ₁,habs'⟩ := habs x ((le_max_right _ _).trans hx)
  let H : ℝ := (3+1/Real.log 2)*(1+Real.log x)
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hxlog := Real.log_nonneg hx₁.le
  have hH : 1≤ H := by
    have hbase : 1 ≤ (3:ℝ)+1/Real.log 2 := by
      linarith [div_nonneg (show (0:ℝ)≤1 by norm_num) hlog₂.le]
    exact one_le_mul_of_one_le_of_one_le hbase (by linarith)
  have hCoef : 18*H ≤ 128*H^3 := by
    have hsq := one_le_pow₀ hH (n:=2)
    nlinarith only [mul_nonneg (zero_le_one.trans hH) (show 0≤128*H^2-18 by linarith)]
  have hz' : z ≤ x^(1-δ/3) := hz₁.trans
    (Real.rpow_le_rpow_of_exponent_le hx₁.le (by linarith))
  have hlo : B ≤ x^(1-δ/4) := calc
    _ ≤ 18*(3+1/Real.log 2)*(1+Real.log x)*z :=
      paper_sigma_one_small_omega htr hnm ξ hr hs hz₀ hx₁
    _ = 18*H*z := by dsimp [H]; ring
    _ ≤ 128*H^3*x^(1-δ/3) := mul_le_mul hCoef hz' (zero_le_one.trans hz₀) (by positivity)
    _ = 128*(3+1/Real.log 2)^3*(1+Real.log x)^3*x^(1-δ/3) := by dsimp [H]; ring
    _ ≤ _ := habs'
  have hsplit : B+R = ∑ m ∈ S, ((sigmaOneRows htr hnm ξ hr hs m).card:ℝ) := by
    dsimp only [B,R]
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    exact_mod_cast sigmaOneRows_partition htr hnm ξ hr hs z m
  change (∑ m ∈ S, ((sigmaOneRows htr hnm ξ hr hs m).card:ℝ)) ≤ (1+2*δ)*M + _
  rw [←hsplit]
  linarith only [hhi,hlo]


theorem paper_sigma_one_optimal_bound {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r) :
    ∃ X : ℝ, 1< X ∧ ∀ (ξ : GZ) (hParity : (⟨0,1⟩ : GZ) ∣ ξ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ),
      X ≤ σ r ξ*σ s ξ → 1≤ z → z≤(σ r ξ*σ s ξ)^(1/3:ℝ) →
      (∀ I : Id, normI I ≠ z) →
      let x := σ r ξ*σ s ξ
      let δ := paperThirdSlack x
      let M := ∑ β ∈ strictBox htr hnm hr hs, paperA₀ ξ x β
      (∑ m ∈ paperSigmaOnePairs ξ x, ((sigmaOneRows htr hnm ξ hr hs m).card:ℝ)) ≤
        (1+2*δ)*(M / paperG ξ ⊤ z +
          ∑ q ∈ selbergBigLevel ξ z, weight 3 q *
            |switchedProgression htr hnm ξ hr hs x q - M / (phi q:ℝ)|) +
          2*x^(1-δ/4) := by
  obtain ⟨X,hX,hbound⟩ := paper_sigma_one_full_eventual htr hnm hr1
  refine ⟨X,hX,?_⟩
  intro ξ hParity hr hs z hx hz₀ hz₁ hzN
  apply (hbound ξ hr hs z hx hz₀ hz₁).trans
  have hδ : 0≤ paperThirdSlack (σ r ξ*σ s ξ) := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hSw := switched_paperRho_optimal_bound htr hnm ξ hParity hr hs z hz₀ hzN (hX.trans_le hx)
  exact add_le_add_left (mul_le_mul_of_nonneg_left hSw (by positivity)) _


end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzDirectEligibleBox
open HinzDirectSquareTail HinzDirectChenExactWeight HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open GoldenTypeI GoldenDirectSieve HinzSwitch UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

noncomputable def directComplementSifted {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (ξ : GZ)
    (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) : Finset GZ :=
  (strictBox ht hn hr hs).filter (fun β => Prime (prin (ξ-β)) ∧
     ∀ p∈paperSmallPrimes ξ z, ¬p∣prin β)

theorem rough_of_sifted_away_boundary {ξ β : GZ} {z U : ℝ} (hz : 0≤ z) (hzU : z≤ U)
    (hω : Prime (prin (ξ-β))) (hωN : U≤ normI (prin (ξ-β)))
    (hsift : ∀ p∈paperSmallPrimes ξ z, ¬p∣prin β)
    (hborder : ¬∃ p : Id,Prime p ∧ normI p=z ∧ p∣prin β) :
    ∀ p : Id,Prime p → p∣prin β → z< normI p := by
  intro p hp hd
  rcases lt_trichotomy (normI p) z with hlt|he|hgt
  · exfalso
    have hξ := avoiding_xi_of_large_omega hω hωN hp hd (hlt.trans_le hzU)
    exact hsift p (Finset.mem_filter.mpr ⟨(mem_lemma2SmallPrimes hz).mpr ⟨hp,hlt⟩,hξ⟩) hd
  · exact False.elim (hborder ⟨p,hp,he,hd⟩)
  · exact hgt

theorem smallNormStrictBox_bound {r s W H z : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (hW : 0< W) (hH : 0< H) (hx : 1≤ W*H) (hz : 1≤ z) :
    (((strictBox ht hn hW hH).filter (fun β => normI (prin β)≤ z)).card:ℝ)≤
      2*(3+1/Real.log 2)*(1+Real.log (W*H))*z := by
  let S := (strictBox ht hn hW hH).filter (fun β=> normI (prin β)≤ z)
  obtain ⟨K,hK,hKL⟩ := choose_dyadic_depth (W*H) hx
  have hh := small_norm_box_count ht hn hW hH (zero_lt_one.trans_le hz) K hK S (by
    intro b hb
    obtain ⟨hB,hN⟩ := Finset.mem_filter.mp hb
    obtain ⟨h1,h2,h3,h4⟩ := (mem_strictBox ht hn hW hH).mp hB
    refine ⟨h1,h2.le,h3,h4.le,?_⟩
    rwa [norm_prin ht hn h1.le h3.le] at hN)
  have hcast : (S.card:ℝ)≤(K:ℝ)*((⌊z⌋₊:ℝ)+1) := by exact_mod_cast hh
  have hK' : (K:ℝ)≤(3+1/Real.log 2)*(1+Real.log (W*H)) := by linarith
  have hz' : (⌊z⌋₊:ℝ)+1 ≤ 2*z := by linarith [Nat.floor_le (zero_le_one.trans hz)]
  exact hcast.trans ((mul_le_mul hK' hz' (by positivity) (Nat.cast_nonneg K |>.trans hK')).trans_eq (by ring))

theorem smallOmegaStrictBox_bound {r s z : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1≤σ r ξ*σ s ξ) (hz : 1≤ z) :
    ((smallOmegaBox ht hn ξ hr hs z).card:ℝ)≤
      2*(3+1/Real.log 2)*(1+Real.log (σ r ξ*σ s ξ))*z := by
  let E := (strictBox ht hn hr hs).filter (fun ω=> normI (prin ω)≤ z)
  have he : (smallOmegaBox ht hn ξ hr hs z).image (fun β=>ξ-β)=E := by
    ext ω
    rw [Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨β,hβ,rfl⟩
      have hβ' := Finset.mem_filter.mp hβ
      exact ⟨(complement_mem_strictBox ht hn hr hs).mpr hβ'.1,hβ'.2⟩
    · rintro ⟨hω,hN⟩
      refine ⟨ξ-ω,?_,by ring⟩
      refine Finset.mem_filter.mpr ⟨(complement_mem_strictBox ht hn hr hs).mpr hω,?_⟩
      rwa [show ξ-(ξ-ω)=ω by ring]
  have hcard := Finset.card_image_of_injective (smallOmegaBox ht hn ξ hr hs z)
    (sub_right_injective (b:=ξ))
  rw [←hcard,he]
  exact smallNormStrictBox_bound ht hn hr hs hx hz

noncomputable def directExceptionBudget (x z U : ℝ) : ℝ :=
  2*(3+1/Real.log 2)*(1+Real.log x)*(U+1)+
  2*(x/z+1)+(30*x/Real.sqrt z+3*Real.sqrt x+1)

noncomputable def directGoodComplement {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) : Finset GZ :=
  (strictBox ht hn hr hs).filter (fun β => Prime (prin (ξ-β)) ∧
    1≤(normalizedFactors (prin β)).card ∧ (normalizedFactors (prin β)).card≤2)


theorem direct_box_weighted_bound {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr1 : 3<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ) :
    let x := σ r ξ*σ s ξ
    let z := lemma2PaperZ x
    let U := Real.sqrt x
    let S := directComplementSifted ht hn ξ hr hs z
    (S.card:ℝ) - (∑ β∈S,((smallRow ξ x (prin β)).card:ℝ))/2 -
        (∑ β∈S,((tripleRow ξ x (prin β)).card:ℝ))/2 -
          directExceptionBudget x z U ≤ (directGoodComplement ht hn ξ hr hs).card := by
  let x := σ r ξ*σ s ξ
  let z := lemma2PaperZ x
  let U := Real.sqrt x
  let S := directComplementSifted ht hn ξ hr hs z
  let B := strictBox ht hn hr hs
  let Bad1 := smallOmegaBox ht hn ξ hr hs U
  let Bad2 := B.filter (fun β => ∃ p : Id,Prime p ∧ normI p=z ∧ p∣prin β)
  let Bad3 := B.filter (fun β => ¬(normalizedFactors (prin β)).Nodup ∧
    ∀ p : Id,Prime p → p∣prin β → z≤ normI p)
  let Bad4 := B.filter (fun β => normI (prin β)≤1)
  let E := Bad1∪Bad2∪Bad3∪Bad4
  let T := S\E
  have hz : 1< z := Real.one_lt_rpow hx (by norm_num)
  have hU : 1≤ U := by simpa [U] using Real.sqrt_le_sqrt hx.le
  have hzU : z≤ U := by
    unfold U z lemma2PaperZ
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
  have hB (β : GZ) (hβ : β∈T) : β∈B := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hβ).1).1
  have hnot (β : GZ) (hβ : β∈T) : β∉Bad1 ∧ β∉Bad2 ∧ β∉Bad3 ∧ β∉Bad4 := by
    have h := (Finset.mem_sdiff.mp hβ).2
    simp only [E,Finset.mem_union,not_or] at h
    tauto
  have hω (β : GZ) (hβ : β∈T) : Prime (prin (ξ-β)) ∧ U≤ normI (prin (ξ-β)) := by
    have hp := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hβ).1).2.1
    have hN : ¬normI (prin (ξ-β))≤ U :=
      fun h=> (hnot β hβ).1 (Finset.mem_filter.mpr ⟨hB β hβ,h⟩)
    exact ⟨hp,(lt_of_not_ge hN).le⟩
  have hrough (β : GZ) (hβ : β∈T) :
      ∀ p : Id,Prime p → p∣prin β → z< normI p :=
    rough_of_sifted_away_boundary (zero_lt_one.trans hz).le hzU (hω β hβ).1 (hω β hβ).2
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hβ).1).2.2
      (fun h=> (hnot β hβ).2.1 (Finset.mem_filter.mpr ⟨hB β hβ,h⟩))
  have hsf (β : GZ) (hβ : β∈T) : (normalizedFactors (prin β)).Nodup := by
    by_contra h
    exact (hnot β hβ).2.2.1 (Finset.mem_filter.mpr ⟨hB β hβ,h,
      fun p hp hd=>(hrough β hβ p hp hd).le⟩)
  have hpositive (β : GZ) (hβ : β∈T) : 1≤(normalizedFactors (prin β)).card := by
    obtain ⟨h1,_,h3,_⟩ := (mem_strictBox ht hn hr hs).mp (hB β hβ)
    have h0 : β≠0 := by rintro rfl; simp [σ] at h1
    have hg : ¬normI (prin β)≤1 := fun h => (hnot β hβ).2.2.2 (Finset.mem_filter.mpr ⟨hB β hβ,h⟩)
    by_contra h
    have he : normalizedFactors (prin β)=0 := Multiset.card_eq_zero.mp (by omega)
    have hprod := Ideal.prod_normalizedFactors_eq_self (prin_ne h0)
    rw [he,Multiset.prod_zero] at hprod
    apply hg
    rw [←hprod,Ideal.one_eq_top,HinzMitsuiNormGrouping.normI_eq_absNorm,Ideal.absNorm_top,Nat.cast_one]
  have hcount : ((T.filter fun β => (normalizedFactors (prin β)).card≤2).card:ℝ)≤
      (directGoodComplement ht hn ξ hr hs).card := by
    exact_mod_cast Finset.card_le_card (by
      intro β hβ
      obtain ⟨hT,hC⟩ := Finset.mem_filter.mp hβ
      exact Finset.mem_filter.mpr ⟨hB β hT,(hω β hT).1,hpositive β hT,hC⟩)
  have hbound := (direct_weight_sum_box ht hn ξ hr hs T hB hx hω hrough hsf).trans hcount
  have h1 : (Bad1.card:ℝ)≤2*(3+1/Real.log 2)*(1+Real.log x)*U :=
    smallOmegaStrictBox_bound ht hn ξ hr hs hx.le hU
  have h2 : (Bad2.card:ℝ)≤2*(x/z+1) := boundary_norm_box_bound ht hn hr1 hr hs hz
  have h3 : (Bad3.card:ℝ)≤30*x/Real.sqrt z+3*Real.sqrt x+1 :=
    direct_squareful_box_bound ht hn hr1 hr hs hx.le (zero_lt_one.trans hz)
  have h4 : (Bad4.card:ℝ)≤2*(3+1/Real.log 2)*(1+Real.log x)*1 :=
    smallNormStrictBox_bound ht hn hr hs hx.le le_rfl
  have hE : (E.card:ℝ)≤ directExceptionBudget x z U := by
    have he : (E.card:ℝ)≤ Bad1.card+Bad2.card+Bad3.card+Bad4.card := by
      exact_mod_cast calc
        E.card ≤ (Bad1∪Bad2∪Bad3).card+Bad4.card := Finset.card_union_le (Bad1∪Bad2∪Bad3) Bad4
        _ ≤ (Bad1∪Bad2).card+Bad3.card+Bad4.card :=
          Nat.add_le_add_right (Finset.card_union_le (Bad1∪Bad2) Bad3) _
        _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le Bad1 Bad2) _) _
    unfold directExceptionBudget
    nlinarith only [he,h1,h2,h3,h4]
  have hcard : (S.card:ℝ) ≤ (T.card:ℝ)+E.card := by
    exact_mod_cast (Finset.card_le_card_sdiff_add_card (s:=S) (t:=E))
  have hsmall : (∑ β∈T,((smallRow ξ x (prin β)).card:ℝ))≤∑ β∈S,((smallRow ξ x (prin β)).card:ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
  have htriple : (∑ β∈T,((tripleRow ξ x (prin β)).card:ℝ))≤∑ β∈S,((tripleRow ξ x (prin β)).card:ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
  change (S.card:ℝ) - (∑ β∈S,((smallRow ξ x (prin β)).card:ℝ))/2 -
        (∑ β∈S,((tripleRow ξ x (prin β)).card:ℝ))/2 -
          directExceptionBudget x z U ≤ _
  linarith only [hbound,hE,hcard,hsmall,htriple]

end Zsqrt3Chen.HinzDirectEligibleBox

end

section
namespace Zsqrt3Chen.HinzDirectSwitchLink
open HinzDirectEligibleBox HinzDirectChenExactWeight HinzRosserPrimeBox
open HinzVaughan HinzDivisorEnergy HinzDivisorMoment GoldenTypeI GoldenDirectSieve HinzSwitch
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem directComplement_card_eq_primeBox {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (ξ : GZ)
    (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) :
    (directComplementSifted ht hn ξ hr hs z).card =
      ((primeBox ht hn ξ hr hs).filter (fun p => ∀ d∈paperSmallPrimes ξ z,¬d∣prin (ξ-p))).card := by
  let L := directComplementSifted ht hn ξ hr hs z
  let R := (primeBox ht hn ξ hr hs).filter (fun p => ∀ d∈paperSmallPrimes ξ z,¬d∣prin (ξ-p))
  have he : L.image (fun β=>ξ-β)=R := by
    ext p
    rw [Finset.mem_image]
    constructor
    · rintro ⟨β,hβ,rfl⟩
      obtain ⟨hB,hPrime,hS⟩ := Finset.mem_filter.mp hβ
      have he : ξ-(ξ-β)=β := by ring
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(complement_mem_strictBox ht hn hr hs).mpr hB,hPrime⟩,he.symm ▸ hS⟩
    · intro hp
      obtain ⟨hpB,hsf⟩ := Finset.mem_filter.mp hp
      obtain ⟨hB,hP⟩ := Finset.mem_filter.mp hpB
      have he : ξ-(ξ-p)=p := by ring
      refine ⟨ξ-p,Finset.mem_filter.mpr
        ⟨(complement_mem_strictBox ht hn hr hs).mpr hB,he.symm ▸ hP,hsf⟩,he⟩
  change L.card=R.card
  rw [←he,Finset.card_image_of_injective _ (sub_right_injective (b:=ξ))]

theorem small_rows_transpose {ξ : GZ} {x : ℝ} (S : Finset GZ) :
    (∑ β∈S,((smallRow ξ x (prin β)).card:ℝ)) =
      ∑ p∈lemma2PaperPrimes ξ x, (((S.filter (fun β => p∣prin β)).card):ℝ) := by
  unfold smallRow
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact Finset.sum_comm

theorem triple_rows_le_sigma_one {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (ξ : GZ)
    (hr : 0<σ r ξ) (hs : 0<σ s ξ) {x z : ℝ} (hx : 1< x) :
    (∑ β∈directComplementSifted ht hn ξ hr hs z,((tripleRow ξ x (prin β)).card:ℝ)) ≤
      ∑ m∈paperSigmaOnePairs ξ x,((sigmaOneRows ht hn ξ hr hs m).card:ℝ) := by
  let S := directComplementSifted ht hn ξ hr hs z
  let P := paperPairs ξ x
  let R (β : GZ) (m : Pair) : Prop := (¬m.1∣prin ξ ∧ ¬m.2∣prin ξ) ∧ ∃ p : Id,Prime p ∧ prin β=pairIdeal m*p
  have hsum : (∑ β∈S,((tripleRow ξ x (prin β)).card:ℝ)) =
      ∑ m∈P,(((S.filter (fun β=> R β m)).card):ℝ) := by
    unfold tripleRow
    simp only [R,P,and_assoc,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    exact Finset.sum_comm
  rw [hsum]
  have he (m : Pair) : (S.filter (fun β=> R β m)).card =
      (if ¬m.1∣prin ξ ∧ ¬m.2∣prin ξ then (S.filter (fun β=>∃ p : Id,Prime p ∧ prin β=pairIdeal m*p)).card else 0) := by
    by_cases h : m.1∣prin ξ <;> by_cases h' : m.2∣prin ξ <;> simp [R,h,h']
  simp_rw [he,Nat.cast_ite,Nat.cast_zero]
  rw [←Finset.sum_filter]
  change (∑ m∈paperSigmaOnePairs ξ x,(((S.filter (fun β=>∃ p : Id,Prime p ∧ prin β=pairIdeal m*p)).card):ℝ)) ≤
    ∑ m∈paperSigmaOnePairs ξ x,((sigmaOneRows ht hn ξ hr hs m).card:ℝ)
  refine Finset.sum_le_sum ?_
  intro m hm
  have hp : m∈P := (Finset.mem_filter.mp hm).1
  have hsub : S.filter (fun β=>∃ p : Id,Prime p ∧ prin β=pairIdeal m*p) ⊆
      sigmaOneRows ht hn ξ hr hs m := by
    intro β hβ
    obtain ⟨hb,hf⟩ := Finset.mem_filter.mp hβ
    have hh := (third_prime_iff (β:=β) (pair_norm_lt hx hp).1).mp hf
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hb).1,(Finset.mem_filter.mp hb).2.1,hh.1,hh.2⟩
  exact_mod_cast Finset.card_le_card hsub

end Zsqrt3Chen.HinzDirectSwitchLink

end
