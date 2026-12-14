import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part029

section
namespace GoldbachDot.HinzSwitch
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

 
noncomputable def switchedProgression {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x : ℝ) (q : Id) : ℝ :=
  ∑ β ∈ strictBox htr hnm hr hs with q ∣ prin (ξ-β), paperA₀ ξ x β

theorem dvd_complement_iff_residue {q : Id} {ξ β : GZ} :
    q ∣ prin (ξ-β) ↔ Ideal.Quotient.mk q ξ = Ideal.Quotient.mk q β := by
  rw [Ideal.dvd_iff_le,prin,Ideal.span_singleton_le_iff_mem,Ideal.Quotient.mk_eq_mk_iff_sub_mem]

private theorem lcm_dvd_iff {d e I : Id} : d⊓e ∣ I ↔ d∣I ∧ e∣I := by
  simp only [Ideal.dvd_iff_le,le_inf_iff]

 


theorem switched_selberg_squared_majorant {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1)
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

 

theorem switched_selberg_grouped {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1)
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

end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzSwitch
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

 


theorem switched_selberg_centered {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1)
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

end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzSwitch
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

end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzMobius HinzDivisorEnergy HinzDivisorMoment GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

private theorem prime_norm_gt_two {p : Id} (hp : Prime p) : 2 < normI p := by
  have h0 : Ideal.absNorm p ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hp.ne_zero
  have h1 : Ideal.absNorm p ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr (fun h=>hp.not_isUnit (Ideal.isUnit_iff.mpr h))
  have h2 : Ideal.absNorm p ≠ 2 := by
    rw [Ideal.absNorm_eq_natCard]
    exact HinzBridge.no_golden_ideal_of_norm_two p
  have h : 2 < Ideal.absNorm p := by omega
  unfold normI
  rw [←Ideal.absNorm_eq_natCard]
  exact_mod_cast h

noncomputable def localG (p : Id) : ℝ := (normI p-2)⁻¹

 
noncomputable def sieveG (a : Id) : ℝ :=
  ∏ p ∈ (normalizedFactors a).toFinset, localG p

noncomputable def paperG (ξ : GZ) (d : Id) (y : ℝ) : ℝ :=
  ∑ a ∈ paperGSupport ξ d y, sieveG a

noncomputable def paperRho (ξ : GZ) (z : ℝ) (d : Id) : ℝ :=
  if d ∈ selbergLevel ξ z then
    muI d * (∏ p ∈ (normalizedFactors d).toFinset, (1+localG p)) *
      paperG ξ d (z/normI d) / paperG ξ ⊤ z
  else 0

private theorem localG_pos {p : Id} (hP : Prime p) : 0<localG p :=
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
      muI d * (∏ p ∈ (normalizedFactors d).toFinset, (1-1/(normI p-1))⁻¹) *
        paperG ξ d (z/normI d) / paperG ξ ⊤ z := by
  rw [paperRho,ite_eq_left hd]
  congr 1
  congr 1
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have h := prime_norm_gt_two (prime_of_normalized_factor _ (Multiset.mem_toFinset.mp hp))
  have h₁ : normI p-1 ≠ 0 := by linarith
  have h₂ : normI p-2 ≠ 0 := by linarith
  have h₃ : 1-1/(normI p-1) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have h := (eq_div_iff h₁).mp he
    linarith
  have he : 1-1/(normI p-1) = (normI p-2)/(normI p-1) := by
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
      p.1∣V ∧ normI p.1≤z/normI d ∧ IsCoprime p.1 d ∧ p.2∣d := by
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
        (Finset.sum_product A E (fun p=>sieveG p.1*sieveG p.2)).symm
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

 

theorem switched_paperRho_centered {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1)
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

end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzSwitch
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
  ((normalizedFactors a).map fun p => (normI p-1)⁻¹).prod

theorem sieveNu_finset {a : Id} (ha : sf a) :
    sieveNu a = ∏ p ∈ (normalizedFactors a).toFinset, (normI p-1)⁻¹ := by
  unfold sieveNu
  have h (S : Multiset Id) (hs : S.Nodup) :
      (S.map fun p => (normI p-1)⁻¹).prod = ∏ p∈S.toFinset,(normI p-1)⁻¹ := by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons p S ih =>
      obtain ⟨hno,hd⟩ := Multiset.nodup_cons.mp hs
      rw [Multiset.map_cons,Multiset.prod_cons,Multiset.toFinset_cons,
        Finset.prod_insert (fun hm => hno (Multiset.mem_toFinset.mp hm)),ih hd]
  exact h _ ha

theorem prime_norm_gt_one {p : Id} (hp : Prime p) : 1 < normI p := by
  have h0 : Ideal.absNorm p ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hp.ne_zero
  have h1 : Ideal.absNorm p ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr (fun h=>hp.not_isUnit (Ideal.isUnit_iff.mpr h))
  have h : 1 < Ideal.absNorm p := by omega
  unfold normI
  rw [←Ideal.absNorm_eq_natCard]
  exact_mod_cast h

theorem sieveNu_pos (a : Id) : 0 < sieveNu a := by
  apply Multiset.prod_pos
  intro v hv
  obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hv
  exact inv_pos.mpr (sub_pos.mpr (prime_norm_gt_one (prime_of_normalized_factor _ hp)))

theorem sieveNu_mul {a b : Id} (ha : a≠⊥) (hb : b≠⊥) : sieveNu (a*b) = sieveNu a * sieveNu b := by
  rw [sieveNu,sieveNu,sieveNu,normalizedFactors_mul ha hb,Multiset.map_add,Multiset.prod_add]

theorem phi_inv_eq_sieveNu {a : Id} (ha0 : a≠⊥) (has : sf a) :
    ((phi a:ℝ)⁻¹) = sieveNu a := by
  rw [squarefree_phi_product a ha0 has,Nat.cast_prod,←Finset.prod_inv_distrib,sieveNu_finset has]
  calc
    _ = ∏ p : (normalizedFactors a).toFinset, (normI (p:Id)-1)⁻¹ := by
      refine Finset.prod_congr rfl (fun p _ => ?_)
      have h := normI_ge_one (prime_of_normalized_factor _ (Multiset.mem_toFinset.mp p.property)).ne_zero
      have h1 : 1 ≤ Nat.card (GZ ⧸ (p:Id)) := by unfold normI at h; exact_mod_cast h
      rw [Nat.cast_sub h1,Nat.cast_one]
      rfl
    _ = _ := Finset.prod_coe_sort (normalizedFactors a).toFinset (fun p : Id => (normI p-1)⁻¹)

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

 

theorem switched_selberg_diagonal (ξ : GZ) {z : ℝ} (hz : 1 ≤ z) (Lamb : Id → ℝ) :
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
    rw [div_eq_mul_inv,phi_inv_eq_sieveNu hde0 hdes,hEq,←Finset.sum_filter,hS,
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

end GoldbachDot.HinzSwitch

end
