import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart075
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart076

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitRestrictionDensity

namespace Wu2008DoubleSieve.HighNonunit

open Finset Real

open scoped Classical

theorem source_restrict_R1_theta_relative (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      ∀ high : Bool, ∀ P : Profile → Prop, ∀ Z : ℝ,
        ((sourceFamily N δ Δ V p high).restrictLabels P).R1 (⌊(N:ℝ)^(1/2-δ)⌋₊+1) Z ≤
          ε * boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  let η := wuLocalExponent k δ / 10
  let H := max 1 (1/η)
  let F := H^(k+5)
  have hη : 0 < η := div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  obtain ⟨T1,hT1,hd⟩ := LabelledPhysical.Family.R1_theta_relative k hδ hδhi hε hη
    (show 0 ≤ F by dsimp [F,H]; positivity)
  obtain ⟨T2,_,hm⟩ := source_multiplicities k hδ hδhi
  refine ⟨max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro N hN i Δ V hb p hp high P Z
  have hN1 := (le_max_left T1 T2).trans hN
  have hN2 := (le_max_right T1 T2).trans hN
  have hNtwo : 2 ≤ N := by have := hT1.trans hN1; omega
  let L := (sourceFamily N δ Δ V p high).restrictLabels P
  have hsub : L.labels ⊆ (sourceFamily N δ Δ V p high).labels := filter_subset _ _
  have hdata (x : Profile) : L.weight x =
      (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ) ∧
      L.cofactor x = cofactor x := ⟨rfl,rfl⟩
  have hf := (hm N hN2 i Δ V hb p hp high).1
  apply hd N hN1 i Δ V hb Profile L _ _ _ Z
  · intro x hx
    have hg := actual_source_geometry hNtwo hδ hδhi hb p hp high (hsub hx)
    rw [(hdata x).2]
    exact ⟨hg.power_lower,hg.power_upper⟩
  · intro x hx
    rw [(hdata x).1]
    exact_mod_cast actual_coefficient_pos (mem_filter.mp (hsub hx)).1
  · intro e
    have hs : L.layerFibre e ⊆
        (actualProfiles N δ p (convolutionWuWindows N Δ V) high).filter (fun x => cofactor x = e) := by
      intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp (hsub hx)).1, (hdata x).2.symm.trans he⟩
    calc
      _ = ∑ x ∈ L.layerFibre e, (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ) :=
        sum_congr rfl (fun x _ => (hdata x).1)
      _ ≤ ∑ x ∈ (actualProfiles N δ p (convolutionWuWindows N Δ V) high).filter
          (fun x => cofactor x = e), (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ H^(k+arity high) := hf e
      _ ≤ F := pow_le_pow_right₀ (le_max_left 1 _) (by cases high <;> simp [arity])

theorem source_restrict_prime_pair_paid (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      ∀ P0 P1 : Profile → Prop,
      let L0 := (sourceFamily N δ Δ V p false).restrictLabels P0
      let L1 := (sourceFamily N δ Δ V p true).restrictLabels P1
      let Q := (N : ℝ)^(1/2-δ)
      L0.primeMass + L1.primeMass ≤
        (L0.mass + L1.mass) * ordinaryRosserMainSum true N 1 (⌊Q⌋₊+1) (sqrt Q) +
          ε * boxTheta N Q (convolutionWuWindows N Δ V) := by
  obtain ⟨T0,hT0,hr⟩ := source_restrict_R1_theta_relative k hδ hδhi
    (show 0 < ε/4 by positivity)
  obtain ⟨T1,_,he⟩ := source_R2_small_payment k hδ hδhi
    (show 0 < ε/2 by positivity)
  refine ⟨max T0 T1,hT0.trans (le_max_left _ _),?_⟩
  intro N hN hn i Δ V hb p hp P0 P1
  have hN0 := (le_max_left T0 T1).trans hN
  have hN1 := (le_max_right T0 T1).trans hN
  let Q := (N : ℝ)^(1/2-δ)
  let D := ⌊Q⌋₊+1
  let Z := sqrt Q
  let A0 := sourceFamily N δ Δ V p false
  let A1 := sourceFamily N δ Δ V p true
  let L0 := A0.restrictLabels P0
  let L1 := A1.restrictLabels P1
  obtain ⟨hD,hZ,_,_,_,_,_,hpaid⟩ := he N hN1 i Δ V hb p hp false false
  have h0 := L0.prime_upper_finite hn D Z hD hZ
  have h1 := L1.prime_upper_finite hn D Z hD hZ
  have hr0 := hr N hN0 i Δ V hb p hp false P0 Z
  have hr1 := hr N hN0 i Δ V hb p hp true P1 Z
  have he' : L0.R2 D Z + L1.R2 D Z + (L0.small Z + L1.small Z) ≤
      (ε/2)*boxTheta N Q (convolutionWuWindows N Δ V) := by
    calc
      _ ≤ A0.R2 D Z + A1.R2 D Z + (A0.small Z + A1.small Z) := by
        linarith only [A0.restrictLabels_R2_le P0 D Z, A1.restrictLabels_R2_le P1 D Z,
          A0.restrictLabels_small_le P0 Z, A1.restrictLabels_small_le P1 Z]
      _ ≤ _ := hpaid
  change L0.primeMass + L1.primeMass ≤
    (L0.mass + L1.mass) * ordinaryRosserMainSum true N 1 D Z +
      ε * boxTheta N Q (convolutionWuWindows N Δ V)
  nlinarith only [h0,h1,hr0,hr1,he']

theorem source_restrict_prime_pair_density (k : ℕ) {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      ∀ P0 P1 : Profile → Prop,
      let L0 := (sourceFamily N δ Δ V p false).restrictLabels P0
      let L1 := (sourceFamily N δ Δ V p true).restrictLabels P1
      L0.primeMass + L1.primeMass ≤ (L0.mass + L1.mass) *
        ((1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))*
          wuSingularSeries N/log N) +
        ε * boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T0,hT0,hf⟩ := source_restrict_prime_pair_paid k hδ hδhi hε
  obtain ⟨T1,_,hd⟩ := omega3_source_rosser_density hδ hδhi hρ
  refine ⟨max T0 T1,hT0.trans (le_max_left _ _),?_⟩
  intro N hN hn i Δ V hb p hp P0 P1
  have hf' := hf N ((le_max_left _ _).trans hN) hn i Δ V hb p hp P0 P1
  have hd' := hd N ((le_max_right _ _).trans hN) hn
  let L0 := (sourceFamily N δ Δ V p false).restrictLabels P0
  let L1 := (sourceFamily N δ Δ V p true).restrictLabels P1
  have hm (L : LabelledPhysical.Family Profile N) : 0 ≤ L.mass :=
    sum_nonneg (fun x hx => mul_nonneg (L.weight_nonneg x hx) (Nat.cast_nonneg _))
  have hx := mul_le_mul_of_nonneg_left hd' (add_nonneg (hm L0) (hm L1))
  exact hf'.trans (add_le_add hx le_rfl)

end Wu2008DoubleSieve.HighNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitRoughFamily

namespace Wu2008DoubleSieve.HighNonunit

open Finset Real

open scoped Classical

def profileRough (x : Profile) : Prop :=
  LiLiuPrereqBuchstab.Rough (x.2.2.1 : ℝ) x.2.2.2

noncomputable def roughFamily {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (high : Bool) : LabelledPhysical.Family Profile N :=
  (sourceFamily N δ Δ V p high).restrictLabels profileRough

theorem mem_roughFamily_labels {i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (p : SecondFunctionalParameters) (high : Bool) (x : Profile) :
    x ∈ (roughFamily N δ Δ V p high).labels ↔
      x ∈ (sourceFamily N δ Δ V p high).labels ∧ profileRough x := by
  exact mem_filter

theorem rough_prime_pair_density (k : ℕ) {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      (roughFamily N δ Δ V p false).primeMass +
        (roughFamily N δ Δ V p true).primeMass ≤
        ((roughFamily N δ Δ V p false).mass + (roughFamily N δ Δ V p true).mass) *
          ((1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))*
            wuSingularSeries N/log N) +
        ε * boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T,hT,hd⟩ := source_restrict_prime_pair_density k hδ hδhi hρ hε
  exact ⟨T,hT,fun N hN he i Δ V hb p hp => hd N hN he i Δ V hb p hp profileRough profileRough⟩

end Wu2008DoubleSieve.HighNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitRoughMassFinite

namespace Wu2008DoubleSieve.HighNonunit

open Finset

open scoped Classical

open LiLiuPrereqBuchstab

abbrev PrimeTuple := List ℕ × (ℕ × ℕ)

def tupleList (t : PrimeTuple) : List ℕ := t.1 ++ [t.2.1,t.2.2]

def tupleProduct (d : ℕ) (t : PrimeTuple) : ℕ := d * (tupleList t).prod

def prefixOK (b c e : ℝ) (cs pre : List ℕ) (p : ℕ) : Prop :=
  (pre ++ [p]).Pairwise (· < ·) ∧
  (pre ++ [p]).map (secondFunctionalMotherColour b c e) = cs.take (cs.length-1)

def lastOK (e f : ℝ) (p q : ℕ) : Prop :=
  q.Prime ∧ p < q ∧ e ≤ (q : ℝ) ∧ (q : ℝ) ≤ f

noncomputable def primeTuples (N : ℕ) (a b c e f : ℝ) (cs : List ℕ) : Finset PrimeTuple :=
  ((secondFunctionalMotherTuples (primeWindow N a f) (cs.length-2)).product
    ((primeWindow N a f).product (range (N+1)))).filter fun t =>
      prefixOK b c e cs t.1 t.2.1 ∧ lastOK e f t.2.1 t.2.2

theorem mem_primeTuples {N : ℕ} {a b c e f : ℝ} {cs : List ℕ} {t : PrimeTuple} :
    t ∈ primeTuples N a b c e f cs ↔
    t.1 ∈ secondFunctionalMotherTuples (primeWindow N a f) (cs.length-2) ∧
    t.2.1 ∈ primeWindow N a f ∧ t.2.2 ≤ N ∧
    prefixOK b c e cs t.1 t.2.1 ∧ lastOK e f t.2.1 t.2.2 := by
  rcases t with ⟨pre,p,q⟩
  simp only [primeTuples, mem_filter, Finset.product_eq_sprod, Finset.mem_product, mem_range, Nat.lt_succ_iff]
  tauto

theorem tuple_length {N : ℕ} {a b c e f : ℝ} {cs : List ℕ} {t : PrimeTuple}
    (hcs : 2 ≤ cs.length) (ht : t ∈ primeTuples N a b c e f cs) :
    (tupleList t).length = cs.length := by
  have hh := ((secondFunctionalMother_tuple_mem _ _ _).mp
    (mem_primeTuples.mp ht).1).1
  simp only [tupleList, List.length_append, List.length_cons, List.length_nil]
  omega

theorem rough_sifted (M p n : ℕ) (h : Rough (p : ℝ) n) : Sifted M n p := by
  intro r hr _ hrp hrd
  exact (not_le_of_gt hrp) (h r hr hrd)

theorem cofactor_tuple (d n : ℕ) (t : PrimeTuple) :
    cofactor ⟨d,t.1,t.2.1,n⟩ * t.2.2 = n * tupleProduct d t := by
  simp only [cofactor, tupleProduct, tupleList, List.prod_append, List.prod_cons,
    List.prod_nil]
  ring

theorem mem_nonunit_rough {x y : ℝ} {n : ℕ} :
    n ∈ (roughNumbers x y).erase 1 ↔ 2 ≤ n ∧ (n : ℝ) ≤ x ∧ Rough y n := by
  rw [mem_erase, mem_roughNumbers]
  constructor
  · rintro ⟨hn, hp, hx, hr⟩
    exact ⟨by omega, hx, hr⟩
  · rintro ⟨hn, hx, hr⟩
    exact ⟨by omega, by omega, hx, hr⟩

theorem residual_dictionary (N D p : ℕ) (hD : 0 < D) :
    ((range (N+1)).filter fun n => 2 ≤ n ∧ Rough (p : ℝ) n ∧ n*D ≤ N) =
      (roughNumbers ((N : ℝ)/D) p).erase 1 := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  ext n
  rw [mem_filter, mem_range, mem_nonunit_rough, le_div_iff₀ hDR]
  have hc : (n : ℝ) * D ≤ N ↔ n*D ≤ N := by exact_mod_cast Iff.rfl
  rw [hc]
  constructor
  · rintro ⟨_,hn,hr,hcap⟩
    exact ⟨hn,hcap,hr⟩
  · rintro ⟨hn,hcap,hr⟩
    exact ⟨Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right n hD).trans hcap),hn,hr,hcap⟩

theorem tupleProduct_pos {N d : ℕ} {a b c e f : ℝ} {cs : List ℕ}
    (hd : 0 < d) {t : PrimeTuple} (ht : t ∈ primeTuples N a b c e f cs) :
    0 < tupleProduct d t := by
  obtain ⟨hpre,hp,_,_,hq⟩ := mem_primeTuples.mp ht
  apply Nat.mul_pos hd
  apply List.prod_pos
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact (mem_primeWindow.mp
      (((secondFunctionalMother_tuple_mem _ _ _).mp hpre).2.2 r hr)).1.pos
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (mem_primeWindow.mp hp).1.pos
    · exact hq.1.pos

theorem rough_atom_iff (N d p n q : ℕ) (pre cs : List ℕ) (b c e f : ℝ) :
    (2 ≤ n ∧ Sifted (d*pre.prod*N) n p ∧
      prefixOK b c e cs pre p ∧ cofactor ⟨d,pre,p,n⟩*p ≤ N) ∧
      lastOK e f p q ∧ cofactor ⟨d,pre,p,n⟩*q ≤ N ∧ Rough (p : ℝ) n ↔
    (prefixOK b c e cs pre p ∧ lastOK e f p q) ∧
      2 ≤ n ∧ Rough (p : ℝ) n ∧ n*tupleProduct d (pre,p,q) ≤ N := by
  rw [← cofactor_tuple]
  constructor
  · rintro ⟨⟨hn,_,hpre,_⟩,hq,hcap,hr⟩
    exact ⟨⟨hpre,hq⟩,hn,hr,hcap⟩
  · rintro ⟨⟨hpre,hq⟩,hn,hr,hcap⟩
    exact ⟨⟨hn,rough_sifted _ _ _ hr,hpre,
      (Nat.mul_le_mul_left _ hq.2.1.le).trans hcap⟩,hq,hcap,hr⟩

theorem ite_sum_zero {α : Type*} (s : Finset α) (P : Prop) [Decidable P] (g : α → ℝ) :
    (if P then ∑ x ∈ s, g x else 0) = ∑ x ∈ s, if P then g x else 0 := by
  by_cases h : P <;> simp [h]

theorem rough_profiles_dictionary {i : ℕ} (N : ℕ) (W : Fin i → Finset ℕ)
    (a b c e f : ℕ → ℝ) (cs : List ℕ)
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d) :
    (∑ x ∈ profiles N W a b c e f cs, ∑ _q ∈ rawFibre N e f x,
      if profileRough x then (convolutionCoeff W x.1 : ℝ) else 0) =
    ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
      ∑ t ∈ primeTuples N (a d) (b d) (c d) (e d) (f d) cs,
        (((roughNumbers ((N : ℝ)/tupleProduct d t) t.2.1).erase 1).card : ℝ) := by
  have hres : ∀ d ∈ boxConvolutionSupport W,
      ∀ t ∈ primeTuples N (a d) (b d) (c d) (e d) (f d) cs,
      (((roughNumbers ((N : ℝ)/tupleProduct d t) t.2.1).erase 1).card : ℝ) =
        ∑ n ∈ range (N+1),
          if 2 ≤ n ∧ Rough (t.2.1 : ℝ) n ∧ n*tupleProduct d t ≤ N then 1 else 0 := by
    intro d hd' t ht
    rw [← residual_dictionary N _ _ (tupleProduct_pos (hd d hd') ht), sum_boole]
  simp only [profiles, sum_sigma, sum_filter, Finset.product_eq_sprod, Finset.sum_product]
  apply sum_congr rfl
  intro d hd'
  have hs := sum_congr rfl (hres d hd')
  rw [hs, mul_sum]
  simp only [mul_sum]
  simp only [primeTuples, sum_filter, Finset.product_eq_sprod, Finset.sum_product]
  apply sum_congr rfl
  intro pre _
  apply sum_congr rfl
  intro p _
  simp only [rawFibre, sum_filter]
  simp_rw [ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro n _

  have ha := rough_atom_iff N d p n q pre cs (b d) (c d) (e d) (f d)
  simp only [mul_ite, mul_one, mul_zero, ← ite_and]
  apply if_congr
  · simpa only [and_assoc, prefixOK, lastOK, profileRough] using ha
  · rfl
  · rfl

theorem roughFamily_mass_dictionary {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (high : Bool) :
    (roughFamily N δ Δ V p high).mass =
    ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
      ∑ t ∈ primeTuples N (wuLocalCutoff N δ d p.S)
        (wuLocalCutoff N δ d p.kappa1) (wuLocalCutoff N δ d p.kappa2)
        (wuLocalCutoff N δ d p.kappa3) (wuLocalCutoff N δ d p.s) (word high),
        (((roughNumbers ((N : ℝ)/tupleProduct d t) t.2.1).erase 1).card : ℝ) := by
  let W := convolutionWuWindows N Δ V
  have hd : ∀ d ∈ boxConvolutionSupport W, 0 < d :=
    fun _ h => boxConvolutionSupport_pos
      (fun _ _ hq => (mem_convolutionWuWindows.mp hq).1.pos) h
  have hh := actualFamily_test_dictionary (N := N) (δ := δ) p W high hd
    (fun x _ => if profileRough x then (convolutionCoeff W x.1 : ℝ) else 0)
  have hm : (roughFamily N δ Δ V p high).mass =
      ∑ x ∈ actualProfiles N δ p W high, ∑ q ∈ actualRawFibre N δ p x,
        if profileRough x then (convolutionCoeff W x.1 : ℝ) else 0 := by
    rw [← hh]
    simp only [roughFamily, sourceFamily, LabelledPhysical.Family.mass,
      LabelledPhysical.Family.restrictLabels, sum_filter, sum_const, nsmul_eq_mul]
    apply sum_congr rfl
    intro x _
    by_cases hx : profileRough x <;> simp [hx, actualFamily, physicalFamily, LabelledPhysical.Family.primes, W, mul_comm]
  rw [hm]
  exact rough_profiles_dictionary N W _ _ _ _ _ _ hd

theorem high_tuple_length {N : ℕ} {a b c e f : ℝ} (high : Bool) {t : PrimeTuple}
    (ht : t ∈ primeTuples N a b c e f (word high)) :
    (tupleList t).length = if high then 6 else 5 := by
  have hh := tuple_length (cs := word high) (by
    cases high <;> simp [word, HighUnitSource.word20, HighUnitSource.word21]) ht
  cases high <;> simpa [word, HighUnitSource.word20, HighUnitSource.word21] using hh

end Wu2008DoubleSieve.HighNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitRoughMassScalar

namespace Wu2008DoubleSieve.HighNonunit

open Finset Real LiLiuPrereqBuchstab

open scoped Classical

noncomputable def actualPrimeTuples (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (high : Bool) (d : ℕ) : Finset PrimeTuple :=
  primeTuples N (wuLocalCutoff N δ d p.S) (wuLocalCutoff N δ d p.kappa1)
    (wuLocalCutoff N δ d p.kappa2) (wuLocalCutoff N δ d p.kappa3)
    (wuLocalCutoff N δ d p.s) (word high)

noncomputable def legalPrimeTuples (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (high : Bool) (d : ℕ) : Finset PrimeTuple :=
  (actualPrimeTuples N δ p high d).filter fun t => tupleProduct d t * t.2.1 ≤ N

noncomputable def finiteBuchstabMain {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (high : Bool) : ℝ :=
  ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
    (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
    ∑ t ∈ legalPrimeTuples N δ p high d,
      buchstab (log ((N : ℝ)/tupleProduct d t) / log t.2.1) *
        ((N : ℝ)/tupleProduct d t) / log t.2.1

noncomputable def finiteErrorMass {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (high : Bool) : ℝ :=
  ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
    (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
    ∑ t ∈ legalPrimeTuples N δ p high d,
      ((N : ℝ)/tupleProduct d t) / log t.2.1

theorem legal_gate_iff (N d : ℕ) (t : PrimeTuple) (hD : 0 < tupleProduct d t) :
    tupleProduct d t * t.2.1 ≤ N ↔ (t.2.1 : ℝ) ≤ (N : ℝ)/tupleProduct d t := by
  rw [le_div_iff₀ (by exact_mod_cast hD : (0 : ℝ) < tupleProduct d t)]
  simpa only [mul_comm] using
    (show tupleProduct d t * t.2.1 ≤ N ↔ (tupleProduct d t : ℝ) * t.2.1 ≤ N by
      exact_mod_cast Iff.rfl)

theorem rough_mass_finite_buchstab (k : ℕ) {δ τ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hτ : 0 < τ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → ∀ high : Bool,
        (roughFamily N δ Δ V p high).mass ≤
          finiteBuchstabMain N δ Δ V p high + τ * finiteErrorMass N δ Δ V p high := by
  have hη : 0 < wuLocalExponent k δ / 10 := by
    exact div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  obtain ⟨T,hT,hscalar⟩ := NonunitRoughUniform.uniform_upper hη hτ
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp high
  let W := convolutionWuWindows N Δ V
  have hd : ∀ d ∈ boxConvolutionSupport W, 0 < d :=
    fun _ h => boxConvolutionSupport_pos
      (fun _ _ hq => (mem_convolutionWuWindows.mp hq).1.pos) h
  have hterm : ∀ d ∈ boxConvolutionSupport W,
      ∀ t ∈ actualPrimeTuples N δ p high d,
      (((roughNumbers ((N : ℝ)/tupleProduct d t) t.2.1).erase 1).card : ℝ) ≤
      if tupleProduct d t * t.2.1 ≤ N then
        (buchstab (log ((N : ℝ)/tupleProduct d t)/log t.2.1)+τ) *
          ((N : ℝ)/tupleProduct d t)/log t.2.1 else 0 := by
    intro d hd' t ht
    have hD := tupleProduct_pos (hd d hd') ht
    have hD1 : (1 : ℝ) ≤ tupleProduct d t := by exact_mod_cast hD
    have hx : (N : ℝ)/tupleProduct d t ≤ N :=
      div_le_self (Nat.cast_nonneg N) hD1
    have hy := (mother_window_lower (by omega : 2 ≤ N) hδ hδhi hb p hp hd'
      (mem_primeTuples.mp ht).2.1).2
    obtain ⟨hz,hu⟩ := hscalar N hN _ _ hx hy
    by_cases hg : tupleProduct d t * t.2.1 ≤ N
    · rw [ite_eq_left hg]
      exact hu ((legal_gate_iff N d t hD).mp hg)
    · rw [ite_eq_right hg, hz (lt_of_not_ge (fun h => hg ((legal_gate_iff N d t hD).mpr h)))]
      norm_num
  rw [roughFamily_mass_dictionary]
  change (∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
    ∑ t ∈ actualPrimeTuples N δ p high d,
      (((roughNumbers ((N : ℝ)/tupleProduct d t) t.2.1).erase 1).card : ℝ)) ≤ _
  calc
    _ ≤ ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
        ∑ t ∈ actualPrimeTuples N δ p high d,
          if tupleProduct d t * t.2.1 ≤ N then
            (buchstab (log ((N : ℝ)/tupleProduct d t)/log t.2.1)+τ) *
              ((N : ℝ)/tupleProduct d t)/log t.2.1 else 0 := by
      apply sum_le_sum
      intro d hd'
      exact mul_le_mul_of_nonneg_left (sum_le_sum (hterm d hd')) (Nat.cast_nonneg _)
    _ = _ := by
      unfold finiteBuchstabMain finiteErrorMass legalPrimeTuples
      simp only [sum_filter, mul_sum, Finset.mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro t _
      split_ifs <;> ring

theorem rough_mass_pair_finite_buchstab (k : ℕ) {δ τ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hτ : 0 < τ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
        (roughFamily N δ Δ V p false).mass + (roughFamily N δ Δ V p true).mass ≤
          finiteBuchstabMain N δ Δ V p false + finiteBuchstabMain N δ Δ V p true +
            τ * (finiteErrorMass N δ Δ V p false + finiteErrorMass N δ Δ V p true) := by
  obtain ⟨T,hT,h⟩ := rough_mass_finite_buchstab k hδ hδhi hτ
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp
  have hpair := add_le_add (h N hN i Δ V hb p hp false) (h N hN i Δ V hb p hp true)
  simpa only [mul_add, add_assoc, add_left_comm, add_comm] using hpair

end Wu2008DoubleSieve.HighNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitFiniteErrorPayment

namespace Wu2008DoubleSieve.HighNonunit

open Finset Real Filter LiLiuPrereqBuchstab

open scoped Classical Topology

def tupleCoordinates (m : ℕ) (t : PrimeTuple) : Fin m → ℕ :=
  fun j => (tupleList t).getD j 0

theorem tupleCoordinates_injective {m : ℕ} {t u : PrimeTuple}
    (ht : (tupleList t).length = m) (hu : (tupleList u).length = m)
    (h : tupleCoordinates m t = tupleCoordinates m u) : t = u := by
  have hl := list_eq_of_getD ht hu h
  have hlen : t.1.length = u.1.length := by
    simp only [tupleList, List.length_append, List.length_cons, List.length_nil] at ht hu
    omega
  have hh := List.append_inj hl hlen
  rcases t with ⟨pre,p,q⟩
  rcases u with ⟨pre',p',q'⟩
  simpa only [List.cons.injEq, and_true, Prod.mk.injEq] using hh

theorem tupleCoordinates_ofFn {m : ℕ} {t : PrimeTuple}
    (ht : (tupleList t).length = m) : List.ofFn (tupleCoordinates m t) = tupleList t := by
  subst m
  rw [show tupleCoordinates (tupleList t).length t =
    (fun j : Fin (tupleList t).length => (tupleList t)[j.val]) from by
      funext j
      exact List.getD_eq_getElem _ _ j.isLt]
  exact List.ofFn_getElem

theorem tupleCoordinates_product {m : ℕ} {t : PrimeTuple}
    (ht : (tupleList t).length = m) :
    (∏ j, (tupleCoordinates m t j : ℝ)) = ((tupleList t).prod : ℝ) := by
  rw [← tupleCoordinates_ofFn ht, Nat.cast_list_prod, List.map_ofFn, List.prod_ofFn]
  rfl

theorem actual_tuple_cube {k i N d : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V))
    {high : Bool} {t : PrimeTuple} (ht : t ∈ actualPrimeTuples N δ p high d) :
    ∀ r ∈ tupleList t, r ∈ primeSlabPrimes ((N:ℝ)^(1/2-δ)/d) := by
  let R := (N:ℝ)^(1/2-δ)/d
  have hR := (omega3XPhi_source_bounds hN hδ hδhi hb hd).2.1
  have hS : 0 < p.S := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1)
    (hp.one_le_s.trans (hp.s_le_kappa3.trans (hp.kappa3_lt_kappa2.le.trans
      (hp.kappa2_lt_kappa1.le.trans hp.kappa1_le_S))))
  have hlo : R^(1/10:ℝ) ≤ wuLocalCutoff N δ d p.S :=
    rpow_le_rpow_of_exponent_le hR.le (one_div_le_one_div_of_le hS hp.S_le_ten)
  have hhi : wuLocalCutoff N δ d p.s ≤ R^(1/2:ℝ) :=
    rpow_le_rpow_of_exponent_le hR.le (one_div_le_one_div_of_le (by norm_num) hs)
  obtain ⟨hpre,hp',_,_,hq⟩ := mem_primeTuples.mp ht
  have hw (r : ℕ) (hr : r ∈ primeWindow N (wuLocalCutoff N δ d p.S)
      (wuLocalCutoff N δ d p.s)) : r ∈ primeSlabPrimes R := by
    have hh := mem_primeWindow.mp hr
    exact (mem_primesIcc (rpow_nonneg (le_of_lt (lt_trans zero_lt_one hR)) _)).mpr
      ⟨hh.1,hlo.trans hh.2.2.1,hh.2.2.2.le.trans hhi⟩
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact hw r (((secondFunctionalMother_tuple_mem _ _ _).mp hpre).2.2 r hr)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hw _ hp'
    · exact (mem_primesIcc (rpow_nonneg (le_of_lt (lt_trans zero_lt_one hR)) _)).mpr
        ⟨hq.1,hlo.trans ((mem_primeWindow.mp hp').2.2.1.trans
          (by exact_mod_cast hq.2.1.le)),hq.2.2.2.trans hhi⟩

noncomputable def tupleCubeEmbedding {m : ℕ} {R : ℝ} (S : Finset PrimeTuple)
    (hlen : ∀ t ∈ S, (tupleList t).length = m)
    (hmem : ∀ t ∈ S, ∀ r ∈ tupleList t, r ∈ primeSlabPrimes R) :
    S ↪ (Fin m → primeSlabPrimes R) where
  toFun t j := ⟨tupleCoordinates m t.val j, hmem t.val t.property _ (by
    have hj : j.val < (tupleList t.val).length := by rw [hlen _ t.property]; exact j.isLt
    simp only [tupleCoordinates, List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj)⟩
  inj' := by
    intro t u h
    apply Subtype.ext
    apply tupleCoordinates_injective (hlen _ t.property) (hlen _ u.property)
    funext j
    exact congrArg Subtype.val (congr_fun h j)

theorem tupleCubeEmbedding_weight {m : ℕ} {R : ℝ} (S : Finset PrimeTuple)
    (hlen : ∀ t ∈ S, (tupleList t).length = m)
    (hmem : ∀ t ∈ S, ∀ r ∈ tupleList t, r ∈ primeSlabPrimes R) (t : S) :
    primeSlabWeight R (tupleCubeEmbedding S hlen hmem t) =
      1 / ((tupleList t.val).prod : ℝ) := by
  change (∏ j, 1 / (tupleCoordinates m t.val j : ℝ)) = _
  rw [prod_div_distrib, prod_const_one, tupleCoordinates_product (hlen _ t.property)]

theorem tuple_reciprocal_le {m : ℕ} {R : ℝ} (S : Finset PrimeTuple)
    (hlen : ∀ t ∈ S, (tupleList t).length = m)
    (hmem : ∀ t ∈ S, ∀ r ∈ tupleList t, r ∈ primeSlabPrimes R)
    (hmass : (∑ q ∈ primeSlabPrimes R, 1/(q:ℝ)) ≤ 5) :
    (∑ t ∈ S, 1/((tupleList t).prod : ℝ)) ≤ 5^m := by
  let E := tupleCubeEmbedding S hlen hmem
  have hsub := sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image E))
    (fun t _ _ => show 0 ≤ primeSlabWeight R t by unfold primeSlabWeight; positivity)
  have he : (∑ t ∈ univ.image E, primeSlabWeight R t) =
      ∑ t ∈ S, 1/((tupleList t).prod : ℝ) := by
    rw [sum_image (fun a _ b _ h => E.injective h)]
    dsimp only [E]
    simp_rw [tupleCubeEmbedding_weight S hlen hmem]
    exact sum_coe_sort S (fun t : PrimeTuple => 1/((tupleList t).prod : ℝ))
  rw [he] at hsub
  exact hsub.trans (by
    rw [show (∑ t : Fin m → primeSlabPrimes R, primeSlabWeight R t) =
      (∑ q ∈ primeSlabPrimes R, 1/(q:ℝ))^m from by
        simpa only [primeSlabWeight, Fintype.card_fin] using primeSlab_product_mass (α := Fin m) R]
    exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity)) hmass _)

theorem source_cube_mass (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      (∑ q ∈ primeSlabPrimes ((N:ℝ)^(1/2-δ)/d), 1/(q:ℝ)) ≤ 5 := by
  have he : ∀ᶠ R : ℝ in atTop, (∑ q ∈ primeSlabPrimes R, 1/(q:ℝ)) ≤ 5 := by
    filter_upwards [eventually_gt_atTop 1,
      (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).eventually
        (eventually_ge_atTop primeOrderedMertensStart),
      primeOrderedDiscrepancy_tendsto.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
      with R hR hs he
    have hh := primeSlab_interval_mass hR hs
      (by norm_num : (1/10:ℝ) ≤ 1/10) (by norm_num : (1/10:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) ≤ 1/2)
    change (∑ q ∈ primesIcc (R^(1/10:ℝ)) (R^(1/2:ℝ)), 1/(q:ℝ)) ≤ 5
    linarith
  obtain ⟨R0,hR0⟩ := eventually_atTop.mp he
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (wuLocalExponent_pos k hδ hδhi)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop R0))
  refine ⟨max 4 T,le_max_left _ _,?_⟩
  intro N hN i Δ V hb d hd
  exact hR0 _ ((hT N ((le_max_right _ _).trans hN)).trans
    (omega3XPhi_source_bounds (by omega) hδ hδhi hb hd).1)

theorem finiteErrorMass_le {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) (high : Bool)
    (hmass : ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      (∑ q ∈ primeSlabPrimes ((N:ℝ)^(1/2-δ)/d), 1/(q:ℝ)) ≤ 5) :
    finiteErrorMass N δ Δ V p high ≤
      5^(if high then 6 else 5) / (wuLocalExponent k δ / 10) *
        ((N:ℝ)/log N) * boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := by
  let η := wuLocalExponent k δ / 10
  have hη : 0 < η := div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  have hlogN : 0 < log (N:ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hinner (d : ℕ) (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V)) :
      (∑ t ∈ legalPrimeTuples N δ p high d, ((N:ℝ)/tupleProduct d t)/log t.2.1) ≤
      ((N:ℝ)/d)/(η*log N) * 5^(if high then 6 else 5) := by
    have hrec := tuple_reciprocal_le (legalPrimeTuples N δ p high d)
      (fun t ht => high_tuple_length high (mem_filter.mp ht).1)
      (fun t ht => actual_tuple_cube (by omega) hδ hδhi hb p hp hs hd (mem_filter.mp ht).1)
      (hmass d hd)
    calc
      _ ≤ ∑ t ∈ legalPrimeTuples N δ p high d,
          (((N:ℝ)/d)/(η*log N)) * (1/((tupleList t).prod : ℝ)) := by
        apply sum_le_sum
        intro t ht
        have hp' := mother_window_lower (by omega) hδ hδhi hb p hp hd
          (mem_primeTuples.mp (mem_filter.mp ht).1).2.1
        have hy := log_le_log (rpow_pos_of_pos (by positivity : (0:ℝ) < N) η) hp'.2
        rw [log_rpow (by positivity : (0:ℝ) < N)] at hy
        have heq : ((N:ℝ)/tupleProduct d t)/log t.2.1 =
            ((N:ℝ)/d) * (1/((tupleList t).prod : ℝ)) / log t.2.1 := by
          simp only [tupleProduct, Nat.cast_mul]
          ring
        rw [heq]
        calc
          _ ≤ ((N:ℝ)/d) * (1/((tupleList t).prod : ℝ)) / (η*log N) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hη hlogN) hy
          _ = _ := by ring
      _ = (((N:ℝ)/d)/(η*log N)) *
          (∑ t ∈ legalPrimeTuples N δ p high d, 1/((tupleList t).prod : ℝ)) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hrec (by positivity)
  unfold finiteErrorMass boxConvolutionReciprocalMass
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  calc
    _ ≤ (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
      (((N:ℝ)/d)/(η*log N) * 5^(if high then 6 else 5)) :=
      mul_le_mul_of_nonneg_left (hinner d hd) (Nat.cast_nonneg _)
    _ = _ := by dsimp only [η]; ring

theorem finiteErrorMass_pair_payment (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      finiteErrorMass N δ Δ V p false + finiteErrorMass N δ Δ V p true ≤
        ((5:ℝ)^5+5^6)/(wuLocalExponent k δ/10) * ((N:ℝ)/log N) *
          boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := by
  obtain ⟨T,hT,hm⟩ := source_cube_mass k hδ hδhi
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp hs
  have h0 := finiteErrorMass_le (hT.trans hN) hδ hδhi hb p hp hs false (hm N hN i Δ V hb)
  have h1 := finiteErrorMass_le (hT.trans hN) hδ hδhi hb p hp hs true (hm N hN i Δ V hb)
  simpa only [Bool.false_eq_true, ↓reduceIte, add_div, add_mul] using add_le_add h0 h1

theorem rough_mass_pair_finite_paid (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      (roughFamily N δ Δ V p false).mass + (roughFamily N δ Δ V p true).mass ≤
        finiteBuchstabMain N δ Δ V p false + finiteBuchstabMain N δ Δ V p true +
          ε * ((N:ℝ)/log N) * boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := by
  let C := ((5:ℝ)^5+5^6)/(wuLocalExponent k δ/10)
  have hC : 0 < C := div_pos (by positivity)
    (div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num))
  obtain ⟨T0,hT0,h0⟩ := rough_mass_pair_finite_buchstab k hδ hδhi (div_pos hε hC)
  obtain ⟨T1,_,h1⟩ := finiteErrorMass_pair_payment k hδ hδhi
  refine ⟨max T0 T1,hT0.trans (le_max_left _ _),?_⟩
  intro N hN i Δ V hb p hp hs
  have hraw := h0 N ((le_max_left _ _).trans hN) i Δ V hb p hp
  have herr := mul_le_mul_of_nonneg_left
    (h1 N ((le_max_right _ _).trans hN) i Δ V hb p hp hs) (div_pos hε hC).le
  have hcancel : (ε/C) * (C * ((N:ℝ)/log N) *
      boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) =
      ε * ((N:ℝ)/log N) * boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := by
    field_simp
  change (ε/C) * _ ≤ (ε/C) * (C * _ * _) at herr
  rw [hcancel] at herr
  exact hraw.trans (add_le_add le_rfl herr)

end Wu2008DoubleSieve.HighNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitExceptionPayment

namespace Wu2008DoubleSieve.HighNonunit

open Finset Real

open scoped Classical

theorem actualFamily_weightAt_prime {i N ell : ℕ} {δ : ℝ}
    (p : SecondFunctionalParameters) (W : Fin i → Finset ℕ) (high : Bool)
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d) (hell : ell.Prime) :
    (actualFamily N δ p W high hd).weightAt ell =
      ∑ x ∈ actualProfiles N δ p W high, (convolutionCoeff W x.1 : ℝ) *
        ((actualFibre N δ p x).filter (fun q => N-cofactor x*q = ell)).card := by
  have ht := actualFamily_test_dictionary (N := N) (δ := δ) p W high hd
    (fun x q => if N-cofactor x*q = ell then (convolutionCoeff W x.1 : ℝ) else 0)
  have hf (x : Profile) (hx : x ∈ actualProfiles N δ p W high) :
      (actualRawFibre N δ p x).filter (fun q => N-cofactor x*q = ell) =
        (actualFibre N δ p x).filter (fun q => N-cofactor x*q = ell) := by
    rw [← (actualFamily_fibres p W high hd hx).2,
      (actualFamily_fibres p W high hd hx).1]
    ext q
    simp only [mem_filter]
    constructor
    · rintro ⟨hq, he⟩
      exact ⟨⟨hq, he ▸ hell⟩, he⟩
    · rintro ⟨⟨hq, _⟩, he⟩
      exact ⟨hq, he⟩
  change (∑ x ∈ (actualFamily N δ p W high hd).labels,
    (convolutionCoeff W x.1 : ℝ) *
      (((actualFamily N δ p W high hd).primes x).filter
        (fun q => N-cofactor x*q = ell)).card) = _
  simp only [← sum_filter, sum_const, nsmul_eq_mul] at ht
  simp only [show ∀ a b : ℝ, a*b=b*a from mul_comm] at ht
  rw [ht]
  exact sum_congr rfl (fun x hx => by rw [hf x hx])

theorem sourceFamily_weightAt_prime {i N ell : ℕ} {δ Δ : ℝ} (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (high : Bool) (hell : ell.Prime) :
    (sourceFamily N δ Δ V p high).weightAt ell =
      ∑ x ∈ actualProfiles N δ p (convolutionWuWindows N Δ V) high,
        (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ) *
          ((actualFibre N δ p x).filter (fun q => N-cofactor x*q = ell)).card :=
  actualFamily_weightAt_prime p _ high _ hell

theorem source_prime_weightAt_uniform (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → ∀ high : Bool,
      ∀ ell : ℕ, ell.Prime →
        (sourceFamily N δ Δ V p high).weightAt ell ≤
          (max 1 (1/(wuLocalExponent k δ / 10)))^(k+arity high+1) := by
  obtain ⟨T,hT,hm⟩ := source_multiplicities k hδ hδhi
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp high ell hell
  rw [sourceFamily_weightAt_prime V p high hell]
  exact (hm N hN i Δ V hb p hp high).2 ell

theorem source_bad_primeMass_log_uniform (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → ∀ high : Bool,
        (sourceFamily N δ Δ V p high).noncoprimePart.primeMass ≤
          (max 1 (1/(wuLocalExponent k δ / 10)))^(k+arity high+1) * log N / log 2 := by
  obtain ⟨T,hT,hm⟩ := source_prime_weightAt_uniform k hδ hδhi
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp high
  apply LabelledPhysical.Family.noncoprimePart_primeMass_le_log
    (sourceFamily N δ Δ V p high) (by have := hT.trans hN; omega) (by positivity)
  intro ell hell
  exact hm N hN i Δ V hb p hp high ell (Nat.prime_of_mem_primeFactors hell)

theorem source_bad_primeMass_pair_log_uniform (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
        (sourceFamily N δ Δ V p false).noncoprimePart.primeMass +
        (sourceFamily N δ Δ V p true).noncoprimePart.primeMass ≤
          2 * (max 1 (1/(wuLocalExponent k δ / 10)))^(k+6) * log N / log 2 := by
  obtain ⟨T,hT,hm⟩ := source_bad_primeMass_log_uniform k hδ hδhi
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp
  have hlog : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ N by have := hT.trans hN; omega))
  have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hone (high : Bool) :
      (sourceFamily N δ Δ V p high).noncoprimePart.primeMass ≤
        (max 1 (1/(wuLocalExponent k δ / 10)))^(k+6) * log N / log 2 := by
    apply (hm N hN i Δ V hb p hp high).trans
    apply div_le_div_of_nonneg_right _ hlog2.le
    apply mul_le_mul_of_nonneg_right _ hlog
    exact pow_le_pow_right₀ (le_max_left 1 _) (by cases high <;> simp [arity])
  calc
    _ ≤ _ := add_le_add (hone false) (hone true)
    _ = _ := by ring

theorem source_bad_primeMass_pair_theta_relative (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
        (sourceFamily N δ Δ V p false).noncoprimePart.primeMass +
        (sourceFamily N δ Δ V p true).noncoprimePart.primeMass ≤
          ε * boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  let C := 2 * (max 1 (1/(wuLocalExponent k δ / 10)))^(k+6) / log 2
  have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨T1,hT1,hm⟩ := source_bad_primeMass_pair_log_uniform k hδ hδhi
  obtain ⟨T2,_,ha⟩ := omega3_absolute_power_log_relative k 1 hδ hδhi hε hC
    (show (0 : ℝ) < 1 by norm_num)
  refine ⟨max T1 T2,hT1.trans (le_max_left _ _),?_⟩
  intro N hN i Δ V hb p hp
  have hN1 := (le_max_left T1 T2).trans hN
  have hN2 := (le_max_right T1 T2).trans hN
  have hNpos : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by have := hT1.trans hN1; omega)
  apply (hm N hN1 i Δ V hb p hp).trans
  have hpay := ha N hN2 i Δ V hb
  have hid : C * N * log N ^ 1 / (N : ℝ) ^ (1 : ℝ) =
      2 * (max 1 (1/(wuLocalExponent k δ / 10)))^(k+6) * log N / log 2 := by
    rw [rpow_one, pow_one]
    dsimp [C]
    field_simp
  rw [hid] at hpay
  exact hpay

end Wu2008DoubleSieve.HighNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighUnitDensity

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.HighUnitSieve

open Real Finset HighUnitSource

theorem mother_envelope_pair_density (k : ℕ) {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      let W := convolutionWuWindows N Δ V
      let Q := (N : ℝ)^(1/2-δ)
      let R := fun d : ℕ => Q/d
      let a2 := fun _ : ℕ => 1/p.kappa2
      let a3 := fun _ : ℕ => 1/p.kappa3
      let b := fun _ : ℕ => 1/p.s
      HighUnitPrimeOutput.envelope20 N W R a2 a3 b +
        HighUnitPrimeOutput.envelope21 N W R a3 b ≤
        (HighUnit.boxedSigma20 N δ W a2 a3 b + HighUnit.boxedSigma21 N δ W a3 b) *
          (((1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))) *
            wuSingularSeries N / log N) + ε*boxTheta N Q W := by
  have heps : 0 < ε/2 := by positivity
  obtain ⟨T0,hT0,hpaid⟩ := mother_prime_pair_R2_small_paid k hδ hδhi heps
  obtain ⟨T1,_,hR1⟩ := mother_R1_sieve_relative k hδ hδhi heps
  obtain ⟨T2,_,hden⟩ := omega3_source_rosser_density hδ hδhi hρ
  refine ⟨max T0 (max T1 T2), hT0.trans (le_max_left _ _), ?_⟩
  intro N hN heven i Δ V hb p hp hs
  have hN0 := (le_max_left T0 _).trans hN
  have hN1 := (le_max_left T1 T2).trans ((le_max_right T0 _).trans hN)
  have hN2 := (le_max_right T1 T2).trans ((le_max_right T0 _).trans hN)
  have hf := hpaid N hN0 i Δ V hb p hp hs heven
  have hr := hR1 N hN1 i Δ V hb p
  have hx : 0 ≤ HighUnit.boxedSigma20 N δ (convolutionWuWindows N Δ V)
      (fun _ => 1/p.kappa2) (fun _ => 1/p.kappa3) (fun _ => 1/p.s) +
      HighUnit.boxedSigma21 N δ (convolutionWuWindows N Δ V)
      (fun _ => 1/p.kappa3) (fun _ => 1/p.s) := by
    apply add_nonneg <;> apply sum_nonneg <;> intro d _ <;>
      apply mul_nonneg (Nat.cast_nonneg _) <;>
      exact sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hm := mul_le_mul_of_nonneg_left (hden N hN2 heven) hx
  dsimp only at hf hr hm ⊢
  linarith

theorem mother_unit_pair_density (k : ℕ) {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      let W := convolutionWuWindows N Δ V
      let Q := (N : ℝ)^(1/2-δ)
      let a0 := fun d => wuLocalCutoff N δ d p.S
      let a1 := fun d => wuLocalCutoff N δ d p.kappa1
      let a2 := fun d => wuLocalCutoff N δ d p.kappa2
      let a3 := fun d => wuLocalCutoff N δ d p.kappa3
      let b := fun d => wuLocalCutoff N δ d p.s
      FourPrimeUnit.source N W a0 a1 a2 a3 b word20 +
        FourPrimeUnit.source N W a0 a1 a2 a3 b word21 ≤
        (HighUnit.boxedSigma20 N δ W (fun _ => 1/p.kappa2) (fun _ => 1/p.kappa3) (fun _ => 1/p.s) +
          HighUnit.boxedSigma21 N δ W (fun _ => 1/p.kappa3) (fun _ => 1/p.s)) *
          (((1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))) *
            wuSingularSeries N / log N) + ε*boxTheta N Q W := by
  obtain ⟨T,hT,hd⟩ := mother_envelope_pair_density k hδ hδhi hρ hε
  refine ⟨T,hT,?_⟩
  intro N hN heven i Δ V hb p hp hs
  have hN2 : 2 ≤ N := by have := hT.trans hN; omega
  exact (HighUnitPrimeOutput.mother_unit_pair_filtered hN2 hδ hδhi hb p hp hs).trans
    (hd N hN heven i Δ V hb p hp hs)

end Wu2008DoubleSieve.HighUnitSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighUnitThetaJoinedSource

open scoped BigOperators Classical

namespace Wu2008DoubleSieve

open Finset FourthRowPhiOmega2 HighUnitSource

noncomputable def secondFunctionalHighUnitPair (p : SecondFunctionalParameters)
    {i : ℕ} (N : ℕ) (δ : ℝ) (W : Fin i → Finset ℕ) : ℝ :=
  FourPrimeUnit.source N W (fun d => wuLocalCutoff N δ d p.S)
    (fun d => wuLocalCutoff N δ d p.kappa1) (fun d => wuLocalCutoff N δ d p.kappa2)
    (fun d => wuLocalCutoff N δ d p.kappa3) (fun d => wuLocalCutoff N δ d p.s) word20 +
  FourPrimeUnit.source N W (fun d => wuLocalCutoff N δ d p.S)
    (fun d => wuLocalCutoff N δ d p.kappa1) (fun d => wuLocalCutoff N δ d p.kappa2)
    (fun d => wuLocalCutoff N δ d p.kappa3) (fun d => wuLocalCutoff N δ d p.s) word21

noncomputable def secondFunctionalHighNonunitGammaLedger (p : SecondFunctionalParameters)
    {i : ℕ} (N : ℕ) (δ : ℝ) (W : Fin i → Finset ℕ) : ℝ :=
  (∑ j ∈ Icc 5 15, secondFunctionalMotherGammaSum p N δ W j) +
  (∑ j : Fin 4, FourPrimeNonunit.actualEnvelope N δ p W j) +
  FourPrimeNonunit.source N W (fun d => wuLocalCutoff N δ d p.S)
    (fun d => wuLocalCutoff N δ d p.kappa1) (fun d => wuLocalCutoff N δ d p.kappa2)
    (fun d => wuLocalCutoff N δ d p.kappa3) (fun d => wuLocalCutoff N δ d p.s) word20 +
  FourPrimeNonunit.source N W (fun d => wuLocalCutoff N δ d p.S)
    (fun d => wuLocalCutoff N δ d p.kappa1) (fun d => wuLocalCutoff N δ d p.kappa2)
    (fun d => wuLocalCutoff N δ d p.kappa3) (fun d => wuLocalCutoff N δ d p.s) word21

theorem secondFunctional_high_unit_ledger_partition (p : SecondFunctionalParameters)
    {i : ℕ} (N : ℕ) (δ : ℝ) (W : Fin i → Finset ℕ) :
    secondFunctionalSwitchedGammaLedger p N δ W =
      secondFunctionalHighNonunitGammaLedger p N δ W + secondFunctionalHighUnitPair p N δ W := by
  have h20 := weighted_partition20 N W (fun d => wuLocalCutoff N δ d p.S)
    (fun d => wuLocalCutoff N δ d p.kappa1) (fun d => wuLocalCutoff N δ d p.kappa2)
    (fun d => wuLocalCutoff N δ d p.kappa3) (fun d => wuLocalCutoff N δ d p.s)
  have h21 := weighted_partition21 N W (fun d => wuLocalCutoff N δ d p.S)
    (fun d => wuLocalCutoff N δ d p.kappa1) (fun d => wuLocalCutoff N δ d p.kappa2)
    (fun d => wuLocalCutoff N δ d p.kappa3) (fun d => wuLocalCutoff N δ d p.s)
  unfold secondFunctionalSwitchedGammaLedger secondFunctionalHighNonunitGammaLedger
    secondFunctionalHighUnitPair FourPrimeNonunit.source secondFunctionalMotherGammaSum
  linarith only [h20,h21]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitDensityJoinedSource

open scoped BigOperators Classical

namespace Wu2008DoubleSieve

open Finset Real FourthRowPhiOmega2 HighUnitSource

noncomputable def secondFunctionalLowerGammaLedger (p : SecondFunctionalParameters)
    {i : ℕ} (N : ℕ) (δ : ℝ) (W : Fin i → Finset ℕ) : ℝ :=
  (∑ j ∈ Icc 5 15, secondFunctionalMotherGammaSum p N δ W j) +
    ∑ j : Fin 4, FourPrimeNonunit.actualEnvelope N δ p W j

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeSieveMultiplicity

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.FourPrimeNonunit

open Finset

def selected (x : Gamma16Profile) : Fin 3 → ℕ := ![x.2.2.2.1, x.2.2.1, x.2.1]

theorem profile_recover {x y : Gamma16Profile}
    (hd : x.1 = y.1) (ht : selected x = selected y)
    (hp : 0 < x.1*x.2.2.2.1*x.2.2.1*x.2.1)
    (hc : gamma16Cofactor x = gamma16Cofactor y) : x = y := by
  have h1 : x.2.2.2.1 = y.2.2.2.1 := congr_fun ht 0
  have h2 : x.2.2.1 = y.2.2.1 := congr_fun ht 1
  have h3 : x.2.1 = y.2.1 := congr_fun ht 2
  have hn : x.2.2.2.2 = y.2.2.2.2 := by
    apply Nat.eq_of_mul_eq_mul_left hp
    change x.1*x.2.2.2.2*x.2.2.2.1*x.2.2.1*x.2.1 =
      y.1*y.2.2.2.2*y.2.2.2.1*y.2.2.1*y.2.1 at hc
    simpa only [← hd, ← h1, ← h2, ← h3, mul_assoc, mul_left_comm, mul_comm] using hc
  rcases x with ⟨d,p3,p2,p1,n⟩
  rcases y with ⟨d',p3',p2',p1',n'⟩
  dsimp only at hd h1 h2 h3 hn
  subst d'; subst p3'; subst p2'; subst p1'; subst n'
  rfl

theorem selected_dvd (x : Gamma16Profile) (j : Fin 3) : selected x j ∣ gamma16Cofactor x := by
  fin_cases j <;> dsimp [selected, gamma16Cofactor]
  · exact (dvd_mul_left _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  · exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  · exact dvd_mul_left _ _

theorem actual_profile_data {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (j : Fin 4) {x : Gamma16Profile}
    (hx : x ∈ actualProfiles N δ p (convolutionWuWindows N Δ V) j) :
    (∀ r, (selected x r).Prime ∧
      (N : ℝ)^(wuLocalExponent k δ / 10) ≤ (selected x r : ℝ)) ∧
    0 < x.1*x.2.2.2.1*x.2.2.1*x.2.1 ∧
    0 < gamma16Cofactor x ∧ gamma16Cofactor x ≤ N := by
  obtain ⟨hd,h3,h2,h1,_,hn,_,_,_,_,hcap⟩ := profile_data hx
  have g1 := HighNonunit.mother_window_lower hN hδ hδhi hb p hp hd h1
  have g2 := HighNonunit.mother_window_lower hN hδ hδhi hb p hp hd h2
  have g3 := HighNonunit.mother_window_lower hN hδ hδhi hb p hp hd h3
  have hdpos := (omega3_source_support_le_Q hN hδ hδhi hb hd).1
  refine ⟨?_, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hdpos g1.1.pos) g2.1.pos) g3.1.pos,
    ?_, (Nat.le_mul_of_pos_right _ g3.1.pos).trans hcap⟩
  · intro r
    fin_cases r
    · exact g1
    · exact g2
    · exact g3
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hdpos (by omega))
      g1.1.pos) g2.1.pos) g3.1.pos

theorem actual_fixed_cofactor {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (j : Fin 4)
    (hW : ∀ r q, q ∈ convolutionWuWindows N Δ V r →
      q.Prime ∧ (N : ℝ)^(wuLocalExponent k δ / 10) ≤ (q : ℝ)) (e : ℕ) :
    (∑ x ∈ (actualProfiles N δ p (convolutionWuWindows N Δ V) j).filter
      (fun x => gamma16Cofactor x = e),
      (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ)) ≤
      (max 1 (1/(wuLocalExponent k δ / 10)))^(k+3) := by
  let S := (actualProfiles N δ p (convolutionWuWindows N Δ V) j).filter
    (fun x => gamma16Cofactor x = e)
  by_cases hs : S.Nonempty
  · obtain ⟨x,hx⟩ := hs
    have gx := actual_profile_data hN hδ hδhi hb p hp j (mem_filter.mp hx).1
    have he := (mem_filter.mp hx).2
    apply HighNonunit.weighted_labels_le _ S (fun x => x.1) selected hb.1 (by omega)
      (he ▸ gx.2.2.1) (he ▸ gx.2.2.2)
      (div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)) hW
    · intro a ha
      rw [← (mem_filter.mp ha).2]
      exact (((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans
        (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
    · intro a ha r
      have ga := actual_profile_data hN hδ hδhi hb p hp j (mem_filter.mp ha).1
      exact ⟨(ga.1 r).1, (mem_filter.mp ha).2 ▸ selected_dvd a r, (ga.1 r).2⟩
    · intro a ha b hb' hd ht
      have ga := actual_profile_data hN hδ hδhi hb p hp j (mem_filter.mp ha).1
      exact profile_recover hd ht ga.2.1
        ((mem_filter.mp ha).2.trans (mem_filter.mp hb').2.symm)
  · change (∑ x ∈ S, _) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
    positivity

theorem actual_fixed_output {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (j : Fin 4)
    (hW : ∀ r q, q ∈ convolutionWuWindows N Δ V r →
      q.Prime ∧ (N : ℝ)^(wuLocalExponent k δ / 10) ≤ (q : ℝ)) (ell : ℕ) :
    (∑ x ∈ actualProfiles N δ p (convolutionWuWindows N Δ V) j,
      (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ) *
        ((actualFibre N δ p j x).filter (fun q => N-gamma16Cofactor x*q = ell)).card) ≤
      (max 1 (1/(wuLocalExponent k δ / 10)))^(k+4) := by
  let S := (actualProfiles N δ p (convolutionWuWindows N Δ V) j).sigma fun x =>
    (actualFibre N δ p j x).filter (fun q => N-gamma16Cofactor x*q = ell)
  let t (a : Σ _ : Gamma16Profile, ℕ) : Fin (3+1) → ℕ :=
    Fin.append (selected a.1) (fun _ : Fin 1 => a.2)
  have data (a : Σ _ : Gamma16Profile, ℕ) (ha : a ∈ S) :
      a.1 ∈ actualProfiles N δ p (convolutionWuWindows N Δ V) j ∧
      a.2.Prime ∧ (N : ℝ)^(wuLocalExponent k δ / 10) ≤ (a.2 : ℝ) ∧
      gamma16Cofactor a.1*a.2 = N-ell := by
    obtain ⟨hx,hq,he⟩ := mem_sigma.mp ha |>.imp_right mem_filter.mp
    obtain ⟨_,hpr,ho,_,_,hcap,_⟩ := mem_filter.mp hq
    have gx := actual_profile_data hN hδ hδhi hb p hp j hx
    have hl : (N : ℝ)^(wuLocalExponent k δ / 10) ≤ (a.1.2.1 : ℝ) := (gx.1 2).2
    refine ⟨hx,hpr,hl.trans (by exact_mod_cast ho.le), ?_⟩
    omega
  have heq : (∑ a ∈ S, (convolutionCoeff (convolutionWuWindows N Δ V) a.1.1 : ℝ)) =
      ∑ x ∈ actualProfiles N δ p (convolutionWuWindows N Δ V) j,
      (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ) *
        ((actualFibre N δ p j x).filter (fun q => N-gamma16Cofactor x*q = ell)).card := by
    simp only [S, sum_sigma, sum_const, nsmul_eq_mul, mul_comm]
  rw [← heq]
  by_cases hs : S.Nonempty
  · obtain ⟨a,ha⟩ := hs
    have da := data a ha
    have ga := actual_profile_data hN hδ hδhi hb p hp j da.1
    have hepos : 0 < N-ell := da.2.2.2 ▸ Nat.mul_pos ga.2.2.1 da.2.1.pos
    apply HighNonunit.weighted_labels_le (convolutionWuWindows N Δ V) S (fun a => a.1.1) t
      hb.1 (by omega) hepos (Nat.sub_le N ell)
      (div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)) hW
    · intro a ha
      rw [← (data a ha).2.2.2]
      exact ((((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans
        (dvd_mul_right _ _)).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
    · intro a ha r
      have da := data a ha
      have ga := actual_profile_data hN hδ hδhi hb p hp j da.1
      refine Fin.addCases (fun r => ?_) (fun r => ?_) r
      · have hdv : selected a.1 r ∣ N-ell := by
          rw [← da.2.2.2]
          exact (selected_dvd a.1 r).trans (dvd_mul_right _ _)
        simpa only [t, Fin.append_left] using
          And.intro (ga.1 r).1 (And.intro hdv (ga.1 r).2)
      · have hdv : a.2 ∣ N-ell := by rw [← da.2.2.2]; exact dvd_mul_left _ _
        simpa only [t, Fin.append_right] using And.intro da.2.1 (And.intro hdv da.2.2.1)
    · intro a ha b hb' hd ht
      have da := data a ha
      have db := data b hb'
      have ga := actual_profile_data hN hδ hδhi hb p hp j da.1
      have hs : selected a.1 = selected b.1 := by
        funext r
        simpa only [t, Fin.append_left] using congr_fun ht (Fin.castAdd 1 r)
      have hq : a.2 = b.2 := by
        simpa only [t, Fin.append_right] using congr_fun ht (Fin.natAdd 3 0)
      have hc : gamma16Cofactor a.1 = gamma16Cofactor b.1 := by
        apply Nat.eq_of_mul_eq_mul_right da.2.1.pos
        exact da.2.2.2.trans (by simpa only [← hq] using db.2.2.2.symm)
      exact Sigma.ext (profile_recover hd hs ga.2.1 hc) (heq_of_eq hq)
  · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
    positivity

theorem source_multiplicities (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → ∀ j : Fin 4,
      let W := convolutionWuWindows N Δ V
      let H := max 1 (1/(wuLocalExponent k δ / 10))
      (∀ e, (∑ x ∈ (actualProfiles N δ p W j).filter (fun x => gamma16Cofactor x = e),
        (convolutionCoeff W x.1 : ℝ)) ≤ H^(k+3)) ∧
      (∀ ell, (∑ x ∈ actualProfiles N δ p W j, (convolutionCoeff W x.1 : ℝ) *
        ((actualFibre N δ p j x).filter (fun q => N-gamma16Cofactor x*q = ell)).card) ≤ H^(k+4)) := by
  obtain ⟨T,hT,hw⟩ := omega3_source_window_lower k hδ hδhi
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp j
  have hW : ∀ r q, q ∈ convolutionWuWindows N Δ V r →
      q.Prime ∧ (N : ℝ)^(wuLocalExponent k δ / 10) ≤ (q : ℝ) := by
    intro r q hq
    have h := hw N hN i Δ V hb r q hq
    exact ⟨h.1,h.2.2⟩
  exact ⟨actual_fixed_cofactor (by omega) hδ hδhi hb p hp j hW,
    actual_fixed_output (by omega) hδ hδhi hb p hp j hW⟩

end Wu2008DoubleSieve.FourPrimeNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeSieveSmall

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.FourPrimeNonunit

open Finset

noncomputable def closedSmall {i : ℕ} (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (W : Fin i → Finset ℕ) (j : Fin 4) (Z : ℝ) : ℝ :=
  ∑ x ∈ actualProfiles N δ p W j, (convolutionCoeff W x.1 : ℝ) *
    ((actualFibre N δ p j x).filter (fun q => ((N-gamma16Cofactor x*q : ℕ) : ℝ) ≤ Z)).card

theorem small_card_disintegration (N Z : ℕ) (δ : ℝ) (p : SecondFunctionalParameters) (j : Fin 4)
    (x : Gamma16Profile) :
    (∑ ell ∈ Icc 1 Z, ((actualFibre N δ p j x).filter
      (fun q => N-gamma16Cofactor x*q = ell)).card) =
      ((actualFibre N δ p j x).filter (fun q => N-gamma16Cofactor x*q ≤ Z)).card := by
  rw [sum_card_fiberwise_eq_card_filter]
  congr 1
  ext q
  simp only [mem_filter, mem_Icc]
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  · intro h
    have hp : (N-gamma16Cofactor x*q).Prime := (mem_filter.mp h.1).2.2.2.2.2.2
    exact ⟨h.1,hp.pos,h.2⟩

theorem closedSmall_disintegration {i : ℕ} (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (W : Fin i → Finset ℕ) (j : Fin 4) {Z : ℝ} (hZ : 0 ≤ Z) :
    closedSmall N δ p W j Z =
      ∑ ell ∈ Icc 1 ⌊Z⌋₊, ∑ x ∈ actualProfiles N δ p W j,
        (convolutionCoeff W x.1 : ℝ) *
          ((actualFibre N δ p j x).filter (fun q => N-gamma16Cofactor x*q = ell)).card := by
  rw [sum_comm]
  unfold closedSmall
  apply sum_congr rfl
  intro x _
  rw [← mul_sum, ← Nat.cast_sum, small_card_disintegration]
  simp only [Nat.le_floor_iff hZ]

theorem closedSmall_le_of_output_bound {i N : ℕ} {δ C Z : ℝ}
    (p : SecondFunctionalParameters) (W : Fin i → Finset ℕ) (j : Fin 4)
    (hZ : 0 ≤ Z) (hC : 0 ≤ C)
    (h : ∀ ell, (∑ x ∈ actualProfiles N δ p W j, (convolutionCoeff W x.1 : ℝ) *
      ((actualFibre N δ p j x).filter (fun q => N-gamma16Cofactor x*q = ell)).card) ≤ C) :
    closedSmall N δ p W j Z ≤ C*Z := by
  rw [closedSmall_disintegration N δ p W j hZ]
  calc
    _ ≤ ∑ _ell ∈ Icc 1 ⌊Z⌋₊, C := sum_le_sum (fun ell _ => h ell)
    _ = C*(⌊Z⌋₊ : ℝ) := by simp [mul_comm]
    _ ≤ C*Z := mul_le_mul_of_nonneg_left (Nat.floor_le hZ) hC

theorem source_layer_le_actual {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (j : Fin 4) (e : ℕ) :
    (∑ x ∈ (sourceFamily N δ Δ V p j).layerFibre e,
      (sourceFamily N δ Δ V p j).weight x) ≤
    ∑ x ∈ (actualProfiles N δ p (convolutionWuWindows N Δ V) j).filter
      (fun x => gamma16Cofactor x = e), (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ) := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,he⟩
  · intro x _ _
    exact Nat.cast_nonneg _

theorem source_layer_card_le_weight {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (j : Fin 4) (e : ℕ) :
    (((sourceFamily N δ Δ V p j).layerFibre e).card : ℝ) ≤
    ∑ x ∈ (sourceFamily N δ Δ V p j).layerFibre e,
      (sourceFamily N δ Δ V p j).weight x := by
  calc
    _ = ∑ _x ∈ (sourceFamily N δ Δ V p j).layerFibre e, (1 : ℝ) := by simp
    _ ≤ _ := sum_le_sum fun x hx => by
      have hp : x ∈ actualProfiles N δ p (convolutionWuWindows N Δ V) j :=
        (mem_filter.mp (mem_filter.mp hx).1).1
      have hd := (profile_data hp).1
      change (1 : ℝ) ≤ (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ)
      exact_mod_cast (show 1 ≤ convolutionCoeff (convolutionWuWindows N Δ V) x.1 from
        mem_boxConvolutionSupport.mp hd)

theorem source_small_le_closed {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (j : Fin 4) (Z : ℝ) :
    (sourceFamily N δ Δ V p j).small Z ≤
      closedSmall N δ p (convolutionWuWindows N Δ V) j Z := by
  let L := sourceFamily N δ Δ V p j
  have hsub : L.labels ⊆ actualProfiles N δ p (convolutionWuWindows N Δ V) j :=
    filter_subset _ _
  calc
    _ ≤ ∑ x ∈ L.labels, (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ) *
        ((actualFibre N δ p j x).filter (fun q => ((N-gamma16Cofactor x*q : ℕ) : ℝ) ≤ Z)).card := by
      apply sum_le_sum
      intro x hx
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Nat.cast_le.mpr
      apply card_le_card
      intro q hq
      obtain ⟨hq,hprime,hlt⟩ := mem_filter.mp hq
      have hd : ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V), 0 < d :=
        fun _ hd => boxConvolutionSupport_pos
          (fun _ _ hq => (mem_convolutionWuWindows.mp hq).1.pos) hd
      have he := (actualFamily_fibres p (convolutionWuWindows N Δ V) j hd (hsub hx)).2
      have hmem : q ∈ ((actualFamily N δ p (convolutionWuWindows N Δ V) j hd).primes x).filter
          (fun q => (N-gamma16Cofactor x*q).Prime) := mem_filter.mpr ⟨hq,hprime⟩
      rw [he] at hmem
      exact mem_filter.mpr ⟨hmem,hlt.le⟩
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

theorem source_all_multiplicities (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      let W := convolutionWuWindows N Δ V
      let H := max 1 (1/(wuLocalExponent k δ / 10))
      (∀ j : Fin 4,
        (∀ e, (∑ x ∈ (actualProfiles N δ p W j).filter (fun x => gamma16Cofactor x = e),
          (convolutionCoeff W x.1 : ℝ)) ≤ H^(k+3)) ∧
        (∀ ell, (∑ x ∈ actualProfiles N δ p W j, (convolutionCoeff W x.1 : ℝ) *
          ((actualFibre N δ p j x).filter (fun q => N-gamma16Cofactor x*q = ell)).card) ≤ H^(k+4)) ∧
        (∀ e, (∑ x ∈ (sourceFamily N δ Δ V p j).layerFibre e,
          (sourceFamily N δ Δ V p j).weight x) ≤ H^(k+3)) ∧
        (∀ e, (((sourceFamily N δ Δ V p j).layerFibre e).card : ℝ) ≤ H^(k+3)) ∧
        (∀ Z : ℝ, 0 ≤ Z → closedSmall N δ p W j Z ≤ H^(k+4)*Z) ∧
        (∀ Z : ℝ, 0 ≤ Z → (sourceFamily N δ Δ V p j).small Z ≤ H^(k+4)*Z)) ∧
      (∀ Z : ℝ, 0 ≤ Z → (∑ j : Fin 4, closedSmall N δ p W j Z) ≤ 4*H^(k+4)*Z) ∧
      (∀ Z : ℝ, 0 ≤ Z → (∑ j : Fin 4, (sourceFamily N δ Δ V p j).small Z) ≤ 4*H^(k+4)*Z) := by
  obtain ⟨T,hT,hm⟩ := source_multiplicities k hδ hδhi
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp
  let W := convolutionWuWindows N Δ V
  let H := max 1 (1/(wuLocalExponent k δ / 10))
  have hf (j : Fin 4) := hm N hN i Δ V hb p hp j
  have hl (j : Fin 4) (e : ℕ) :
      (∑ x ∈ (sourceFamily N δ Δ V p j).layerFibre e,
        (sourceFamily N δ Δ V p j).weight x) ≤ H^(k+3) :=
    (source_layer_le_actual N δ Δ V p j e).trans ((hf j).1 e)
  have hc (j : Fin 4) (Z : ℝ) (hZ : 0 ≤ Z) :
      closedSmall N δ p W j Z ≤ H^(k+4)*Z :=
    closedSmall_le_of_output_bound p W j hZ (by dsimp [H]; positivity) (hf j).2
  have hs (j : Fin 4) (Z : ℝ) (hZ : 0 ≤ Z) :
      (sourceFamily N δ Δ V p j).small Z ≤ H^(k+4)*Z :=
    (source_small_le_closed N δ Δ V p j Z).trans (hc j Z hZ)
  refine ⟨fun j => ⟨(hf j).1,(hf j).2,hl j,
    fun e => (source_layer_card_le_weight N δ Δ V p j e).trans (hl j e), hc j, hs j⟩, ?_, ?_⟩
  · intro Z hZ
    calc
      _ ≤ ∑ _j : Fin 4, H^(k+4)*Z := sum_le_sum (fun j _ => hc j Z hZ)
      _ = _ := by simp [H]; ring
  · intro Z hZ
    calc
      _ ≤ ∑ _j : Fin 4, H^(k+4)*Z := sum_le_sum (fun j _ => hs j Z hZ)
      _ = _ := by simp [H]; ring

end Wu2008DoubleSieve.FourPrimeNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeR1Transport

namespace Wu2008DoubleSieve.FourPrimeNonunit

open Finset

open scoped Classical

theorem source_restricted_R1_theta (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → ∀ j : Fin 4,
      ∀ P : Gamma16Profile → Prop, ∀ Z : ℝ,
      ((sourceFamily N δ Δ V p j).restrictLabels P).R1
        (⌊(N:ℝ)^(1/2-δ)⌋₊+1) Z ≤
        ε * boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  let η := wuLocalExponent k δ / 10
  let H := max 1 (1/η)
  have hη : 0 < η := div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  obtain ⟨T1,hT1,hr⟩ := LabelledPhysical.Family.R1_theta_relative k hδ hδhi hε hη
    (show 0 ≤ H^(k+3) by dsimp [H]; positivity)
  obtain ⟨T2,_,hm⟩ := source_all_multiplicities k hδ hδhi
  refine ⟨max T1 T2,hT1.trans (le_max_left _ _),?_⟩
  intro N hN i Δ V hb p hp j P Z
  have hN1 := (le_max_left T1 T2).trans hN
  have hN2 := (le_max_right T1 T2).trans hN
  have hNtwo : 2 ≤ N := by have := hT1.trans hN1; omega
  have hf := ((hm N hN2 i Δ V hb p hp).1 j).2.2.1
  apply hr N hN1 i Δ V hb Gamma16Profile ((sourceFamily N δ Δ V p j).restrictLabels P)
    _ _ _ Z
  · intro x hx
    have hg := actual_source_geometry hNtwo hδ hδhi hb p hp j (mem_filter.mp hx).1
    exact ⟨hg.power_lower,hg.power_upper⟩
  · intro x hx
    have hprof : x ∈ actualProfiles N δ p (convolutionWuWindows N Δ V) j :=
      (mem_filter.mp (mem_filter.mp hx).1).1
    change (1 : ℝ) ≤ (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ)
    exact_mod_cast (mem_boxConvolutionSupport.mp (profile_data hprof).1)
  · intro e
    exact ((sourceFamily N δ Δ V p j).restrictLabels_fibre_le P e).trans (hf e)

theorem source_restricted_R1_four_theta (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      ∀ P : Fin 4 → Gamma16Profile → Prop, ∀ Z : ℝ,
      (∑ j : Fin 4, ((sourceFamily N δ Δ V p j).restrictLabels (P j)).R1
        (⌊(N:ℝ)^(1/2-δ)⌋₊+1) Z) ≤
        ε * boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T,hT,hr⟩ := source_restricted_R1_theta k hδ hδhi
    (show 0 < ε/4 by positivity)
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp P Z
  calc
    _ ≤ ∑ _j : Fin 4, (ε/4) *
        boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) :=
      sum_le_sum (fun j _ => hr N hN i Δ V hb p hp j (P j) Z)
    _ = _ := by simp; ring

end Wu2008DoubleSieve.FourPrimeNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitSquarePayment

namespace Wu2008DoubleSieve.HighNonunit

open Finset Real Filter

open scoped Classical

theorem source_squareRawMass_payment (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      let Y := (N : ℝ)^(wuLocalExponent k δ / 10)
      (sourceFamily N δ Δ V p false).squareRawMass Y +
        (sourceFamily N δ Δ V p true).squareRawMass Y ≤
          ε * boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  let η := wuLocalExponent k δ / 10
  let H := max 1 (1/η)
  let F := H^(k+5)
  have hη : 0 < η := div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  have hH : 1 ≤ H := le_max_left _ _
  have hF : 0 < F := pow_pos (lt_of_lt_of_le zero_lt_one hH) _
  obtain ⟨T0,hT04,hT0⟩ := source_error_inputs k hδ hδhi
  obtain ⟨T1,_,hT1⟩ := omega3_absolute_power_log_relative k 1 hδ hδhi hε
    (show 0 < 8*F by positivity) hη
  obtain ⟨T2,hT2⟩ := eventually_atTop.mp
    (box_eventually_log_power_budget 0 (show (0 : ℝ) < 2 by norm_num) hη)
  have hlogTop : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T3,hT3⟩ := eventually_atTop.mp
    (hlogTop.eventually (eventually_ge_atTop (1 : ℝ)))
  let T := max T0 (max T1 (max T2 T3))
  refine ⟨T,hT04.trans (le_max_left _ _),?_⟩
  intro N hN i Δ V hb p hp
  have hN0 : T0 ≤ N := (le_max_left _ _).trans hN
  have hN1 : T1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN2 : T2 ≤ N := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN3 : T3 ≤ N := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  let Y := (N : ℝ)^η
  have hY : 2 ≤ Y := by simpa only [pow_zero, mul_one] using hT2 N hN2
  have hY0 : 0 < Y := by linarith
  have hYm : 0 < Y-1 := by linarith
  have hlog1 := hT3 N hN3
  have hin := hT0 N hN0 i Δ V hb p hp
  have hf (high : Bool) : ∀ e,
      (∑ x ∈ (sourceFamily N δ Δ V p high).labels.filter
        (fun x => (sourceFamily N δ Δ V p high).cofactor x = e),
          (sourceFamily N δ Δ V p high).weight x) ≤ F := by
    exact (hin.1 high false).2
  have h0 := (sourceFamily N δ Δ V p false).squareRawMass_le hY hF.le (hf false)
  have h1 := (sourceFamily N δ Δ V p true).squareRawMass_le hY hF.le (hf true)
  have hd : 1/(Y-1) ≤ 2/Y := by
    apply (div_le_div_iff₀ hYm hY0).mpr
    linarith
  change (sourceFamily N δ Δ V p false).squareRawMass Y +
    (sourceFamily N δ Δ V p true).squareRawMass Y ≤ _
  calc
    _ ≤ 2*F*N*(1+log N)/(Y-1) :=
      (add_le_add h0 h1).trans_eq (by ring)
    _ = (2*F*N*(1+log N))*(1/(Y-1)) := by ring
    _ ≤ (2*F*N*(1+log N))*(2/Y) := by
      apply mul_le_mul_of_nonneg_left hd
      have : 0 ≤ log (N : ℝ) := by linarith
      positivity
    _ ≤ (2*F*N*(2*log N))*(2/Y) := by
      gcongr
      linarith
    _ = (8*F)*N*log N^1/(N : ℝ)^η := by dsimp only [Y]; ring
    _ ≤ _ := hT1 N hN1 i Δ V hb

end Wu2008DoubleSieve.HighNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitRoughPurification

namespace Wu2008DoubleSieve.HighNonunit

open Finset Real

open scoped Classical

theorem residual_dvd_cofactor (x : Profile) : x.2.2.2 ∣ cofactor x := by
  exact (dvd_mul_left x.2.2.2 x.1).trans (dvd_mul_right _ _)

theorem masked_good_nonrough_square {N : ℕ} {Y : ℝ} {x : Profile}
    (hs : Sifted (x.1*x.2.1.prod*N) x.2.2.2 x.2.2.1)
    (hc : (cofactor x).Coprime N) (hn : ¬ profileRough x)
    (hrel : ∀ r, r.Prime → r ∣ cofactor x → r.Coprime N → Y ≤ (r : ℝ)) :
    LabelledPhysical.Sq (cofactor x) Y := by
  obtain ⟨r, hr, hrn, hsmall⟩ : ∃ r : ℕ, r.Prime ∧ r ∣ x.2.2.2 ∧
      (r : ℝ) < x.2.2.1 := by
    simpa only [profileRough, LiLiuPrereqBuchstab.Rough, not_forall,
      Classical.not_imp, not_le, exists_prop] using hn
  have hre : r ∣ cofactor x := hrn.trans (residual_dvd_cofactor x)
  have hrN : r.Coprime N := hc.of_dvd_left hre
  have hmask : r ∣ x.1*x.2.1.prod*N := by
    by_contra h
    exact hs r hr (hr.coprime_iff_not_dvd.mpr h) hsmall hrn
  have hrpre : r ∣ x.1*x.2.1.prod :=
    (hr.dvd_mul.mp hmask).resolve_right (hr.coprime_iff_not_dvd.mp hrN)
  refine ⟨r, hr, hrel r hr hre hrN, ?_⟩
  have hd := (Nat.mul_dvd_mul hrpre hrn).trans
    (dvd_mul_right (x.1*x.2.1.prod*x.2.2.2) x.2.2.1)
  simpa only [pow_two, cofactor, List.prod_append, List.prod_singleton,
    mul_assoc, mul_left_comm, mul_comm] using hd

end Wu2008DoubleSieve.HighNonunit

namespace Wu2008DoubleSieve.LabelledPhysical.Family

open Finset

open scoped Classical

theorem primeMass_le_restrict_add_square_add_bad {α : Type*} {N : ℕ}
    (L : Family α N) (P : α → Prop) (Y : ℝ)
    (hs : ∀ x ∈ L.labels, (L.cofactor x).Coprime N → ¬ P x → Sq (L.cofactor x) Y) :
    L.primeMass ≤ (L.restrictLabels P).primeMass + L.squareRawMass Y +
      L.noncoprimePart.primeMass := by
  let f := fun x => L.weight x *
    (((L.primes x).filter (fun q => (N-L.cofactor x*q).Prime)).card : ℝ)
  let g := fun x => L.weight x * ((L.primes x).card : ℝ)
  change (∑ x ∈ L.labels, f x) ≤ (∑ x ∈ L.labels.filter P, f x) +
    (∑ x ∈ L.labels.filter (fun x => Sq (L.cofactor x) Y), g x) +
    ∑ x ∈ L.labels.filter (fun x => ¬ (L.cofactor x).Coprime N), f x
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have hf : 0 ≤ f x := mul_nonneg (L.weight_nonneg x hx) (Nat.cast_nonneg _)
  have hg : 0 ≤ g x := mul_nonneg (L.weight_nonneg x hx) (Nat.cast_nonneg _)
  have hfg : f x ≤ g x := mul_le_mul_of_nonneg_left
    (by exact_mod_cast card_filter_le (L.primes x) _) (L.weight_nonneg x hx)
  by_cases hp : P x
  · simp only [ite_eq_left hp]
    split_ifs <;> linarith
  · by_cases hc : (L.cofactor x).Coprime N
    · simp only [ite_eq_right hp, ite_eq_left (hs x hx hc hp), ite_eq_right (not_not.mpr hc)]
      linarith
    · simp only [ite_eq_right hp, ite_eq_left hc]
      split_ifs <;> linarith

end Wu2008DoubleSieve.LabelledPhysical.Family

namespace Wu2008DoubleSieve.HighNonunit

open Finset Real

open scoped Classical

theorem source_primeMass_rough_square_bad (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → ∀ high : Bool,
      (sourceFamily N δ Δ V p high).primeMass ≤
        (roughFamily N δ Δ V p high).primeMass +
        (sourceFamily N δ Δ V p high).squareRawMass ((N : ℝ)^(wuLocalExponent k δ/10)) +
        (sourceFamily N δ Δ V p high).noncoprimePart.primeMass := by
  obtain ⟨T,hT,hu⟩ := actual_family_uniform k hδ hδhi
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp high
  apply LabelledPhysical.Family.primeMass_le_restrict_add_square_add_bad
  intro x hx hc hn
  have hi := ((hu N hN i Δ V hb).2 p hp high).2.2 x hx
  exact masked_good_nonrough_square hi.2.1 hc hn hi.2.2

theorem source_prime_pair_le_rough (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      (sourceFamily N δ Δ V p false).primeMass +
        (sourceFamily N δ Δ V p true).primeMass ≤
        (roughFamily N δ Δ V p false).primeMass +
        (roughFamily N δ Δ V p true).primeMass +
        ε * boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T0,hT0,h0⟩ := source_primeMass_rough_square_bad k hδ hδhi
  obtain ⟨T1,_,h1⟩ := source_squareRawMass_payment k hδ hδhi (half_pos hε)
  obtain ⟨T2,_,h2⟩ := source_bad_primeMass_pair_theta_relative k hδ hδhi (half_pos hε)
  refine ⟨max T0 (max T1 T2),hT0.trans (le_max_left _ _),?_⟩
  intro N hN i Δ V hb p hp
  have hN0 := (le_max_left T0 (max T1 T2)).trans hN
  have hN12 := (le_max_right T0 (max T1 T2)).trans hN
  have ha := h0 N hN0 i Δ V hb p hp false
  have hb' := h0 N hN0 i Δ V hb p hp true
  have hs := h1 N ((le_max_left _ _).trans hN12) i Δ V hb p hp
  have he := h2 N ((le_max_right _ _).trans hN12) i Δ V hb p hp
  dsimp only at hs
  linarith

theorem actual_source_pair_le_rough (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      actualSource N δ p (convolutionWuWindows N Δ V) false +
        actualSource N δ p (convolutionWuWindows N Δ V) true ≤
        (roughFamily N δ Δ V p false).primeMass +
        (roughFamily N δ Δ V p true).primeMass +
        ε * boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T,hT,hu⟩ := source_prime_pair_le_rough k hδ hδhi hε
  refine ⟨T,hT,?_⟩
  intro N hN he i Δ V hb p hp hs
  exact (add_le_add (mother_source_le_family p hp hs (hT.trans hN) he hδ hδhi hb false)
    (mother_source_le_family p hp hs (hT.trans hN) he hδ hδhi hb true)).trans
      (hu N hN i Δ V hb p hp)

theorem actual_source_pair_rough_density (k : ℕ) {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      actualSource N δ p (convolutionWuWindows N Δ V) false +
        actualSource N δ p (convolutionWuWindows N Δ V) true ≤
        ((roughFamily N δ Δ V p false).mass + (roughFamily N δ Δ V p true).mass) *
          ((1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))*
            wuSingularSeries N/log N) +
        ε * boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T0,hT0,h0⟩ := actual_source_pair_le_rough k hδ hδhi (half_pos hε)
  obtain ⟨T1,_,h1⟩ := rough_prime_pair_density k hδ hδhi hρ (half_pos hε)
  refine ⟨max T0 T1,hT0.trans (le_max_left _ _),?_⟩
  intro N hN he i Δ V hb p hp hs
  have ha := h0 N ((le_max_left _ _).trans hN) he i Δ V hb p hp hs
  have hd := h1 N ((le_max_right _ _).trans hN) he i Δ V hb p hp
  linarith

end Wu2008DoubleSieve.HighNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitFiniteDensity

namespace Wu2008DoubleSieve.HighNonunit

open Finset Real

open scoped Classical

theorem actual_source_pair_finite_density (k : ℕ) {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      actualSource N δ p (convolutionWuWindows N Δ V) false +
        actualSource N δ p (convolutionWuWindows N Δ V) true ≤
        (finiteBuchstabMain N δ Δ V p false + finiteBuchstabMain N δ Δ V p true) *
          ((1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))*
            wuSingularSeries N/log N) +
        ε * boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  let A := (1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))
  have hA : 0 < A := mul_pos (mul_pos (by linarith)
    (by positivity)) (div_pos (by norm_num) (by linarith))
  obtain ⟨T0,hT0,h0⟩ := actual_source_pair_rough_density k hδ hδhi hρ (half_pos hε)
  obtain ⟨T1,_,h1⟩ := rough_mass_pair_finite_paid k hδ hδhi (div_pos hε hA)
  refine ⟨max T0 T1,hT0.trans (le_max_left _ _),?_⟩
  intro N hN he i Δ V hb p hp hs
  have hN4 := hT0.trans ((le_max_left T0 T1).trans hN)
  have hC : 0 ≤ wuSingularSeries N / log N := div_nonneg
    (wuSingularSeries_pos N (by omega)).le
    (log_pos (by exact_mod_cast (show 1 < N by omega))).le
  have ha := h0 N ((le_max_left _ _).trans hN) he i Δ V hb p hp hs
  have hb' := mul_le_mul_of_nonneg_right
    (h1 N ((le_max_right _ _).trans hN) i Δ V hb p hp hs) (mul_nonneg hA.le hC)
  have hc := mul_le_mul_of_nonneg_left
    (HighUnitSource.reciprocalMass_theta_payment hN4 hδ hδhi hb) hε.le
  have hcancel : (ε/A) * ((N:ℝ)/log N) *
      boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) *
      (A * (wuSingularSeries N/log N)) =
      ε * (wuSingularSeries N/log N * ((N:ℝ)/log N) *
        boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) := by
    field_simp
  simp only [add_mul] at hb'
  rw [hcancel] at hb'
  change _ ≤ _ * (A * wuSingularSeries N / log N) + _ at ha
  change _ ≤ _ * (A * wuSingularSeries N / log N) + _
  rw [mul_div_assoc] at ha ⊢
  linarith

end Wu2008DoubleSieve.HighNonunit

namespace Wu2008DoubleSieve

open Finset Real FourthRowPhiOmega2 HighUnitSource

open scoped Classical

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitSourceKMasses

namespace Wu2008DoubleSieve.HighNonunit

open Finset Real HighNonunitLegal

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open scoped Classical

noncomputable def sourceClosedK (N d : ℕ) (δ : ℝ)
    (p : SecondFunctionalParameters) (high : Bool) : ℝ :=
  if high then
    closedPrimeK21 ((N:ℝ)^(1/2-δ)/d) (1/p.kappa3) (1/p.s) (omega3XPhi N d δ)
  else
    closedPrimeK20 ((N:ℝ)^(1/2-δ)/d) (1/p.kappa2) (1/p.kappa3) (1/p.s)
      (omega3XPhi N d δ)

noncomputable def sourceLegalK (N d : ℕ) (δ : ℝ)
    (p : SecondFunctionalParameters) (high : Bool) : ℝ :=
  if high then K21 (1/p.kappa3) (1/p.s) (omega3XPhi N d δ)
  else K20 (1/p.kappa2) (1/p.kappa3) (1/p.s) (omega3XPhi N d δ)

noncomputable def sourceClosedKMass (N : ℕ) (δ Δ : ℝ) {i : ℕ} (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (high : Bool) : ℝ :=
  ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
    (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
      ((N:ℝ)/d/log ((N:ℝ)^(1/2-δ)/d)) * sourceClosedK N d δ p high

noncomputable def sourceLegalKMass (N : ℕ) (δ Δ : ℝ) {i : ℕ} (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (high : Bool) : ℝ :=
  ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
    (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
      ((N:ℝ)/d/log ((N:ℝ)^(1/2-δ)/d)) * sourceLegalK N d δ p high

noncomputable def sourceKTheta (N : ℕ) (δ Δ : ℝ) {i : ℕ} (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) : ℝ :=
  4 * logarithmicIntegral N *
    ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      ((convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) * wuSingularSeries (d*N) /
        ((Nat.totient d : ℝ) * log ((N:ℝ)^(1/2-δ)/d))) *
          (sourceLegalK N d δ p false + sourceLegalK N d δ p true)

end Wu2008DoubleSieve.HighNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitKThetaNormalization

namespace Wu2008DoubleSieve.HighNonunit

open Finset Real HighNonunitLegal

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open scoped Classical

def sourceKCap : ℝ := 10 * (4^5 + 4^6)

theorem sourceKCap_pos : 0 < sourceKCap := by unfold sourceKCap; positivity

theorem sourceLegalK_pair_bounds (N d : ℕ) (δ : ℝ)
    {p : SecondFunctionalParameters} (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) :
    0 ≤ sourceLegalK N d δ p false + sourceLegalK N d δ p true ∧
      sourceLegalK N d δ p false + sourceLegalK N d δ p true ≤ sourceKCap := by
  obtain ⟨ha, haa, _, hb⟩ := HighUnitSource.parameter_log_cap_bounds hp hs
  have h20 := K20_bounds (a3 := 1/p.kappa3) ha hb (omega3XPhi N d δ)
  have h21 := K21_bounds (ha.trans haa) hb (omega3XPhi N d δ)
  simp only [sourceLegalK, Bool.false_eq_true, ↓reduceIte]
  constructor
  · exact add_nonneg h20.1 h21.1
  · unfold sourceKCap
    nlinarith only [h20.2, h21.2]

theorem sourceKTheta_weight_nonneg {i k N d : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V)) :
    0 ≤ (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
      wuSingularSeries (d*N) / ((Nat.totient d : ℝ) * log ((N:ℝ)^(1/2-δ)/d)) := by
  have hd0 := (omega3_source_support_le_Q (by omega) hδ hδhi hb hd).1
  have hl := log_pos (omega3XPhi_source_bounds (by omega) hδ hδhi hb hd).2.1
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (wuSingularSeries_pos (d*N) (Nat.mul_pos hd0 (by omega))).le)
    (mul_nonneg (Nat.cast_nonneg _) hl.le)

theorem sourceKTheta_bounds {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) {p : SecondFunctionalParameters}
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) :
    0 ≤ sourceKTheta N δ Δ V p ∧ sourceKTheta N δ Δ V p ≤
      sourceKCap * boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  have hli : 0 ≤ logarithmicIntegral N :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 le_rfl
      (by exact_mod_cast (show 2 ≤ N by omega))
  constructor
  · unfold sourceKTheta
    apply mul_nonneg (mul_nonneg (by norm_num) hli)
    exact sum_nonneg fun d hd => mul_nonneg
      (sourceKTheta_weight_nonneg hN hδ hδhi hb hd)
      (sourceLegalK_pair_bounds N d δ hp hs).1
  · unfold sourceKTheta boxTheta
    rw [mul_left_comm sourceKCap (4 * logarithmicIntegral N)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hli)
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    rw [mul_comm sourceKCap]
    exact mul_le_mul_of_nonneg_left (sourceLegalK_pair_bounds N d δ hp hs).2
      (sourceKTheta_weight_nonneg hN hδ hδhi hb hd)

theorem sourceLegalKMass_theta_comparison {i k N : ℕ} {δ Δ τ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) {p : SecondFunctionalParameters}
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) (hτ : 0 ≤ τ)
    (hli : (N:ℝ)/log N ≤ (1+τ)*logarithmicIntegral N) :
    wuSingularSeries N / log N *
      (sourceLegalKMass N δ Δ V p false + sourceLegalKMass N δ Δ V p true) ≤
      (1+τ)/4 * sourceKTheta N δ Δ V p := by
  let W := convolutionWuWindows N Δ V
  let Q := (N:ℝ)^(1/2-δ)
  let K := fun d => sourceLegalK N d δ p false + sourceLegalK N d δ p true
  have hK : ∀ d, 0 ≤ K d := fun d => (sourceLegalK_pair_bounds N d δ hp hs).1
  have hC0 := (wuSingularSeries_pos N (by omega)).le
  have hli0 : 0 ≤ logarithmicIntegral N :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 le_rfl
      (by exact_mod_cast (show 2 ≤ N by omega))
  have hmass0 : 0 ≤ ∑ d ∈ boxConvolutionSupport W,
      (convolutionCoeff W d : ℝ) / ((d:ℝ)*log (Q/d)) * K d := by
    apply sum_nonneg
    intro d hd
    have hR := (omega3XPhi_source_bounds (by omega) hδ hδhi hb hd).2.1
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (log_pos hR).le)) (hK d)
  have hsum : wuSingularSeries N *
      (∑ d ∈ boxConvolutionSupport W,
        (convolutionCoeff W d : ℝ) / ((d:ℝ)*log (Q/d)) * K d) ≤
      ∑ d ∈ boxConvolutionSupport W,
        ((convolutionCoeff W d : ℝ) * wuSingularSeries (d*N) /
          ((Nat.totient d : ℝ)*log (Q/d))) * K d := by
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    have hR := omega3XPhi_source_bounds (by omega) hδ hδhi hb hd
    have hd0 := (omega3_source_support_le_Q (by omega) hδ hδhi hb hd).1
    have hd0' : (0:ℝ) < d := by exact_mod_cast hd0
    have ht0 : (0:ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr hd0
    have ht : (Nat.totient d : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
    have hl : 0 < log (Q/d) := log_pos hR.2.1
    have hC := wuSingularSeries_le_mul (N := N) (by omega) hd0
    have hCd0 := hC0.trans hC
    calc
      _ = ((convolutionCoeff W d : ℝ)*wuSingularSeries N /
          ((d:ℝ)*log (Q/d))) * K d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by gcongr) (hK d)
  have heq : sourceLegalKMass N δ Δ V p false + sourceLegalKMass N δ Δ V p true =
      (N:ℝ) * ∑ d ∈ boxConvolutionSupport W,
        (convolutionCoeff W d : ℝ) / ((d:ℝ)*log (Q/d)) * K d := by
    unfold sourceLegalKMass
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro d _
    dsimp only [K, Q]
    ring
  calc
    _ = ((N:ℝ)/log N) * (wuSingularSeries N *
        ∑ d ∈ boxConvolutionSupport W,
          (convolutionCoeff W d : ℝ) / ((d:ℝ)*log (Q/d)) * K d) := by rw [heq]; ring
    _ ≤ ((1+τ)*logarithmicIntegral N) * (wuSingularSeries N *
        ∑ d ∈ boxConvolutionSupport W,
          (convolutionCoeff W d : ℝ) / ((d:ℝ)*log (Q/d)) * K d) :=
      mul_le_mul_of_nonneg_right hli (mul_nonneg hC0 hmass0)
    _ ≤ ((1+τ)*logarithmicIntegral N) *
        (∑ d ∈ boxConvolutionSupport W,
          ((convolutionCoeff W d : ℝ)*wuSingularSeries (d*N) /
            ((Nat.totient d : ℝ)*log (Q/d))) * K d) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg (by linarith) hli0)
    _ = _ := by unfold sourceKTheta; dsimp only [W, Q, K]; ring

theorem sourceK_positive_slack {D epsilon E : ℝ}
    (hD : 0 < D) (he : 0 < epsilon) (hE : 0 ≤ E) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ((1+ρ)*(1+ρ*E)*(8/D))*((1+ρ)/4) ≤ 2/D + epsilon/sourceKCap := by
  have hB := sourceKCap_pos
  have hL : 0 < 3+4*E := by positivity
  let η := epsilon*D/(2*sourceKCap)
  have hη : 0 < η := by dsimp [η]; positivity
  let ρ := min 1 (η/(3+4*E))
  have hr : 0 < ρ := lt_min (by norm_num) (div_pos hη hL)
  have hr1 : ρ ≤ 1 := min_le_left _ _
  have hrη : ρ*(3+4*E) ≤ η :=
    (le_div_iff₀ hL).mp (min_le_right _ _)
  have hsq : (1+ρ)^2 ≤ 1+3*ρ := by nlinarith only [hr.le, hr1]
  have hsq4 : (1+ρ)^2 ≤ 4 := by nlinarith only [hsq, hr1]
  have hprod : (1+ρ)*(1+ρ*E)*(1+ρ) ≤ 1+η := by
    have hm := mul_le_mul_of_nonneg_right hsq4 (mul_nonneg hr.le hE)
    nlinarith only [hm, hsq, hrη]
  refine ⟨ρ, hr, ?_⟩
  calc
    _ = (2/D)*((1+ρ)*(1+ρ*E)*(1+ρ)) := by ring
    _ ≤ (2/D)*(1+η) := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _ := by dsimp only [η]; field_simp

theorem sourceLegalKMass_theta_density_slack (k : ℕ) {δ epsilon : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (he : 0 < epsilon) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      ((1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))) *
        (wuSingularSeries N/log N) *
        (sourceLegalKMass N δ Δ V p false + sourceLegalKMass N δ Δ V p true) ≤
      (2/(1-2*δ))*sourceKTheta N δ Δ V p +
        epsilon*boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  have hD : 0 < 1-2*δ := by linarith
  have hB := sourceKCap_pos
  obtain ⟨ρ, hr, hcoef⟩ := sourceK_positive_slack hD he (exp_pos (-eulerMascheroniConstant)).le
  obtain ⟨T, hT4, hT⟩ := HighUnitSource.trueLi_near_one hr
  refine ⟨ρ, hr, T, hT4, ?_⟩
  intro N hN i Δ V hb p hp hs
  let A := (1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hc := sourceKTheta_bounds (hT4.trans hN) hδ hδhi hb hp hs
  have hm := sourceLegalKMass_theta_comparison (hT4.trans hN) hδ hδhi hb hp hs
    hr.le (hT N hN)
  have hpay := mul_le_mul_of_nonneg_left hc.2
    (show 0 ≤ epsilon/sourceKCap by positivity)
  have hcancel : epsilon/sourceKCap * (sourceKCap *
      boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V)) =
      epsilon * boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by field_simp
  rw [hcancel] at hpay
  calc
    _ = A * (wuSingularSeries N/log N *
        (sourceLegalKMass N δ Δ V p false + sourceLegalKMass N δ Δ V p true)) := by ring
    _ ≤ A * ((1+ρ)/4 * sourceKTheta N δ Δ V p) := mul_le_mul_of_nonneg_left hm hA
    _ = (A*((1+ρ)/4))*sourceKTheta N δ Δ V p := by ring
    _ ≤ (2/(1-2*δ)+epsilon/sourceKCap)*sourceKTheta N δ Δ V p :=
      mul_le_mul_of_nonneg_right hcoef hc.1
    _ ≤ _ := by rw [add_mul]; exact add_le_add_right hpay _

end Wu2008DoubleSieve.HighNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitSourceKQuadrature

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.HighNonunit

open Finset Real Filter HighNonunitLegal

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem sourceClosedK_pair_uniform (k : ℕ) {δ epsilon : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (he : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
        |(sourceClosedK N d δ p false + sourceClosedK N d δ p true) -
          (sourceLegalK N d δ p false + sourceLegalK N d δ p true)| < epsilon := by
  let Phi := max 2 (1 / wuLocalExponent k δ)
  obtain ⟨R0, _, hR0⟩ := closedPrimeK_pair_uniform Phi (le_max_left _ _) epsilon he
  have heta := wuLocalExponent_pos k hδ hδhi
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop heta).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop R0))
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N hN i Δ V hb p hp hs d hd
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hg := omega3XPhi_source_bounds (by omega) hδ hδhi hb hd
  have hphi : 2 ≤ omega3XPhi N d δ := by
    have hgap : 0 < 2 * δ / (1/2-δ) := by positivity
    linarith [hg.2.2.1]
  obtain ⟨ha, h23, _, hbhi⟩ := HighUnitSource.parameter_log_cap_bounds hp hs
  have hlarge := (hT N ((le_max_right _ _).trans hN)).trans hg.1
  simpa only [sourceClosedK, sourceLegalK, Bool.false_eq_true, ite_false, ite_true] using
    hR0 _ hlarge _ ⟨hphi, hg.2.2.2.trans (le_max_right _ _)⟩
      _ _ _ ha h23 hbhi

theorem sourceClosedKMass_pair_uniform (k : ℕ) {δ epsilon : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (he : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
        |(sourceClosedKMass N δ Δ V p false + sourceClosedKMass N δ Δ V p true) -
          (sourceLegalKMass N δ Δ V p false + sourceLegalKMass N δ Δ V p true)| ≤
        epsilon * ((N:ℝ)/log N) *
          boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := by
  have heta := wuLocalExponent_pos k hδ hδhi
  obtain ⟨T, hT4, hT⟩ := sourceClosedK_pair_uniform k hδ hδhi (mul_pos he heta)
  refine ⟨T, hT4, ?_⟩
  intro N hN i Δ V hb p hp hs
  have hN2 : 2 ≤ N := by omega
  let W := convolutionWuWindows N Δ V
  let w := fun d : ℕ => (convolutionCoeff W d : ℝ) *
    ((N:ℝ)/d/log ((N:ℝ)^(1/2-δ)/d))
  let E := fun d => (sourceClosedK N d δ p false + sourceClosedK N d δ p true) -
    (sourceLegalK N d δ p false + sourceLegalK N d δ p true)
  have hid : (sourceClosedKMass N δ Δ V p false + sourceClosedKMass N δ Δ V p true) -
      (sourceLegalKMass N δ Δ V p false + sourceLegalKMass N δ Δ V p true) =
      ∑ d ∈ boxConvolutionSupport W, w d * E d := by
    unfold sourceClosedKMass sourceLegalKMass
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro d _
    dsimp only [w, E, W]
    ring
  rw [hid]
  calc
    _ ≤ ∑ d ∈ boxConvolutionSupport W, |w d * E d| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ boxConvolutionSupport W,
        epsilon * ((N:ℝ)/log N) * ((convolutionCoeff W d : ℝ)/d) := by
      apply sum_le_sum
      intro d hd
      have hg := omega3XPhi_source_bounds hN2 hδ hδhi hb hd
      have hlog := log_pos hg.2.1
      have hw : 0 ≤ w d := by dsimp only [w]; positivity
      have hE : |E d| ≤ epsilon * wuLocalExponent k δ :=
        (hT N hN i Δ V hb p hp hs d hd).le
      have hscale := omega3X_log_scale_error_le hN2 hδ hδhi hb hd he.le
      calc
        _ = w d * |E d| := by rw [abs_mul, abs_of_nonneg hw]
        _ ≤ w d * (epsilon * wuLocalExponent k δ) :=
          mul_le_mul_of_nonneg_left hE hw
        _ = (convolutionCoeff W d : ℝ) *
            ((N:ℝ) / ((d:ℝ) * log ((N:ℝ)^(1/2-δ)/d)) *
              (epsilon * wuLocalExponent k δ)) := by dsimp only [w]; ring
        _ ≤ (convolutionCoeff W d : ℝ) * (epsilon * ((N:ℝ)/log N) / d) :=
          mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg _)
        _ = _ := by ring
    _ = _ := by rw [← mul_sum]; rfl

theorem sourceClosedKMass_pair_theta (k : ℕ) {δ epsilon A : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hA : 0 ≤ A) (he : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
        A * (wuSingularSeries N / log N) *
          |(sourceClosedKMass N δ Δ V p false + sourceClosedKMass N δ Δ V p true) -
            (sourceLegalKMass N δ Δ V p false + sourceLegalKMass N δ Δ V p true)| ≤
        epsilon * boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  have hAp : 0 < A+1 := by positivity
  have he' : 0 < epsilon/(A+1) := div_pos he hAp
  obtain ⟨T, hT4, hT⟩ := sourceClosedKMass_pair_uniform k hδ hδhi he'
  refine ⟨T, hT4, ?_⟩
  intro N hN i Δ V hb p hp hs
  have hN4 := hT4.trans hN
  let W := convolutionWuWindows N Δ V
  let Theta := boxTheta N ((N:ℝ)^(1/2-δ)) W
  let X := wuSingularSeries N / log N * ((N:ℝ)/log N) *
    boxConvolutionReciprocalMass W
  have hlog : 0 < log (N:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC : 0 ≤ wuSingularSeries N := (wuSingularSeries_pos N (by omega)).le
  have hmass : 0 ≤ boxConvolutionReciprocalMass W :=
    sum_nonneg fun d _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg d)
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hpay : X ≤ Theta/2 := HighUnitSource.reciprocalMass_theta_payment hN4 hδ hδhi hb
  have hTheta : 0 ≤ Theta := by linarith
  have hbudget : A * (epsilon/(A+1)) ≤ epsilon := by
    rw [← mul_div_assoc, div_le_iff₀ hAp]
    nlinarith
  calc
    _ ≤ A * (wuSingularSeries N / log N) *
        ((epsilon/(A+1)) * ((N:ℝ)/log N) * boxConvolutionReciprocalMass W) :=
      mul_le_mul_of_nonneg_left (hT N hN i Δ V hb p hp hs)
        (mul_nonneg hA (div_nonneg hC hlog.le))
    _ = (A * (epsilon/(A+1))) * X := by dsimp only [X]; ring
    _ ≤ (A * (epsilon/(A+1))) * (Theta/2) :=
      mul_le_mul_of_nonneg_left hpay (mul_nonneg hA he'.le)
    _ ≤ epsilon * (Theta/2) := mul_le_mul_of_nonneg_right hbudget (by positivity)
    _ ≤ epsilon * Theta := mul_le_mul_of_nonneg_left (by linarith) he.le

end Wu2008DoubleSieve.HighNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitTupleLogs

namespace Wu2008DoubleSieve.HighNonunit

open Finset Real HighNonunitLegal LiLiuPrereqBuchstab

open scoped Classical

theorem tupleCubeEmbedding_coordinate {m : ℕ} {R : ℝ} (S : Finset PrimeTuple)
    (hlen : ∀ t ∈ S, (tupleList t).length = m)
    (hmem : ∀ t ∈ S, ∀ r ∈ tupleList t, r ∈ primeSlabPrimes R)
    (t : S) (j : Fin m) :
    gridCoordinates R (tupleCubeEmbedding S hlen hmem t) j =
      log (tupleCoordinates m t.val j : ℝ) / log R := rfl

theorem tuple_penultimate {m : ℕ} {t : PrimeTuple}
    (hlen : (tupleList t).length = m + 2) :
    tupleCoordinates (m + 2) t ⟨m, by omega⟩ = t.2.1 := by
  have hpre : t.1.length = m := by
    simp only [tupleList, List.length_append, List.length_cons, List.length_nil] at hlen
    omega
  simp [tupleCoordinates, tupleList, hpre]

theorem tupleCubeEmbedding_log_sum {m : ℕ} {R : ℝ} (hR : 1 < R)
    (S : Finset PrimeTuple) (hlen : ∀ t ∈ S, (tupleList t).length = m)
    (hmem : ∀ t ∈ S, ∀ r ∈ tupleList t, r ∈ primeSlabPrimes R) (t : S) :
    (∑ j, gridCoordinates R (tupleCubeEmbedding S hlen hmem t) j) =
      log ((tupleList t.val).prod : ℝ) / log R := by
  simp only [tupleCubeEmbedding_coordinate, ← sum_div]
  congr 1
  rw [← tupleCoordinates_product (hlen _ t.property), log_prod]
  intro j _
  have hh := hmem t.val t.property (tupleCoordinates m t.val j) (by
    have hj : j.val < (tupleList t.val).length := by rw [hlen _ t.property]; exact j.isLt
    simp only [tupleCoordinates, List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj)
  have hp := ((mem_primesIcc (rpow_nonneg (le_of_lt (lt_trans zero_lt_one hR)) _)).mp hh).1
  exact_mod_cast hp.ne_zero

theorem tuple_log_sub {N d : ℕ} {t : PrimeTuple} (hN : 0 < N) (hd : 0 < d)
    (ht : 0 < (tupleList t).prod) :
    log ((N : ℝ) / d) - log ((tupleList t).prod : ℝ) =
      log ((N : ℝ) / tupleProduct d t) := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have ht' : ((tupleList t).prod : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ht)
  simp only [tupleProduct, Nat.cast_mul, log_div hn hd',
    log_div hn (mul_ne_zero hd' ht'), log_mul hd' ht']
  ring

theorem tupleCubeEmbedding_legal_kernel {m N d : ℕ} {δ : ℝ}
    (hN : 0 < N) (hd : 0 < d) (hR : 1 < (N : ℝ)^(1/2-δ)/d)
    (S : Finset PrimeTuple) (hlen : ∀ t ∈ S, (tupleList t).length = m + 2)
    (hmem : ∀ t ∈ S, ∀ r ∈ tupleList t, r ∈ primeSlabPrimes ((N : ℝ)^(1/2-δ)/d))
    (t : S) (hprod : 0 < (tupleList t.val).prod) (hp : 1 < t.val.2.1)
    (hgate : tupleProduct d t.val * t.val.2.1 ≤ N) :
    let R := (N : ℝ)^(1/2-δ)/d
    let x := gridCoordinates R (tupleCubeEmbedding S hlen hmem t)
    let j : Fin (m+2) := ⟨m, by omega⟩
    x ∈ legal j (omega3XPhi N d δ) ∧
    (omega3XPhi N d δ - ∑ i, x i) / x j =
      log ((N : ℝ)/tupleProduct d t.val) / log t.val.2.1 ∧
    buchstab (log ((N : ℝ)/tupleProduct d t.val) / log t.val.2.1) *
      ((N : ℝ)/tupleProduct d t.val) / log t.val.2.1 =
      ((N : ℝ)/d/log R) * primeSlabWeight R (tupleCubeEmbedding S hlen hmem t) *
        G j (omega3XPhi N d δ) x := by
  dsimp only
  let R := (N : ℝ)^(1/2-δ)/d
  let x := gridCoordinates R (tupleCubeEmbedding S hlen hmem t)
  let j : Fin (m+2) := ⟨m, by omega⟩
  have hlogR : 0 < log R := log_pos hR
  have hlogp : 0 < log (t.val.2.1 : ℝ) := log_pos (by exact_mod_cast hp)
  have hx : x j = log (t.val.2.1 : ℝ) / log R := by
    exact congrArg (fun q : ℕ => log (q : ℝ) / log R) (tuple_penultimate (hlen _ t.property))
  have hsum := tupleCubeEmbedding_log_sum hR S hlen hmem t
  have hsub := tuple_log_sub hN hd hprod
  have harg : (omega3XPhi N d δ - ∑ i, x i) / x j =
      log ((N : ℝ)/tupleProduct d t.val) / log t.val.2.1 := by
    rw [hx, hsum]
    unfold omega3XPhi
    rw [← sub_div, hsub, div_div_div_cancel_right₀ hlogR.ne']
  have hD : 0 < tupleProduct d t.val := Nat.mul_pos hd hprod
  have hl := log_le_log (by exact_mod_cast (lt_trans Nat.zero_lt_one hp) :
    (0 : ℝ) < t.val.2.1) ((legal_gate_iff N d t.val hD).mp hgate)
  have hlegal : x ∈ legal j (omega3XPhi N d δ) := by
    change (∑ i, x i) + x j ≤ _
    rw [hx, hsum]
    unfold omega3XPhi
    change log ((tupleList t.val).prod : ℝ) / log R + log (t.val.2.1 : ℝ) / log R ≤ _
    rw [← add_div]
    apply (div_le_div_iff_of_pos_right hlogR).mpr
    rw [← hsub] at hl
    linarith
  refine ⟨hlegal, harg, ?_⟩
  rw [G_of_legal hlegal, harg, hx, tupleCubeEmbedding_weight]
  simp only [tupleProduct, Nat.cast_mul]
  change _ = ((N : ℝ)/d/log R) * (1/((tupleList t.val).prod : ℝ)) *
    (buchstab (log ((N : ℝ)/(d * ((tupleList t.val).prod : ℝ))) / log t.val.2.1) /
      (log (t.val.2.1 : ℝ)/log R))
  field_simp

end Wu2008DoubleSieve.HighNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalGamma9IntegralUpper

namespace Wu2008DoubleSieve

open Finset Real

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open scoped Classical

theorem secondFunctionalMother_gamma9_eq_wuOmega3Sum
    (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) :
    secondFunctionalMotherGammaSum p N δ (convolutionWuWindows N Δ V) 9 =
      wuOmega3Sum N δ p.kappa3 p.kappa1 (convolutionWuWindows N Δ V) := by
  rw [secondFunctionalMother_gamma9_weighted_ordered_source p hp hN hδ hδhi hb]
  unfold wuOmega3Sum
  apply sum_congr rfl
  intro d _
  congr 1
  have h := congrArg (fun z : ℤ => (z : ℝ))
    (sum_s3_orderedTriples_descending N (wuLocalCutoff N δ d p.kappa1)
      (wuLocalCutoff N δ d p.kappa3)
      (fun t => (sourceSieveCount N (d*t.1*t.2.1*t.2.2) (d*t.1*N) t.2.1 : ℤ)))
  simpa only [Int.cast_sum, Int.cast_natCast, wuOmega3] using h

theorem omega3XIntegralEnvelope_uniform_cap {s t : ℝ}
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10) :
    0 ≤ omega3XIntegralEnvelope s t ∧ omega3XIntegralEnvelope s t ≤ 10000 := by
  have h := omega3XIntegralEnvelope_bounds hs hst ht
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := hs0.trans_le hst
  have hw0 : 0 ≤ 1/s - 1/t := sub_nonneg.mpr (one_div_le_one_div_of_le hs0 hst)
  have hw1 : 1/s - 1/t ≤ 1 := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hs
    have := one_div_pos.mpr ht0
    linarith
  have hp := pow_le_pow_left₀ hw0 hw1 3
  norm_num only [one_pow] at hp
  exact ⟨h.1, h.2.trans (by nlinarith only [hp])⟩

theorem omega3_envelope_uniform_slack {δ ε : ℝ} (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      (1+ρ)*((1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ)))/4 *
        omega3XIntegralEnvelope s t ≤
      (2/(1-2*δ))*omega3XIntegralEnvelope s t + ε/3 := by
  have hD : 0 < 1-2*δ := by linarith
  have he : 0 < (ε/(3*10001))*HighNonunit.sourceKCap := by
    exact mul_pos (by positivity) HighNonunit.sourceKCap_pos
  obtain ⟨ρ, hr, hc⟩ := HighNonunit.sourceK_positive_slack hD he
    (exp_pos (-eulerMascheroniConstant)).le
  have hc' : (1+ρ)*((1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ)))/4 ≤
      2/(1-2*δ) + ε/(3*10001) := by
    have hz := ne_of_gt HighNonunit.sourceKCap_pos
    have hcancel : ε/(3*10001)*HighNonunit.sourceKCap/HighNonunit.sourceKCap = ε/(3*10001) := by
      field_simp
    rw [hcancel] at hc
    convert hc using 1
    ring
  refine ⟨ρ, hr, ?_⟩
  intro s t hs hst ht
  have hI := omega3XIntegralEnvelope_uniform_cap hs hst ht
  have h1 := mul_le_mul_of_nonneg_right hc' hI.1
  have h2 := mul_le_mul_of_nonneg_left hI.2 (show 0 ≤ ε/(3*10001) by positivity)
  nlinarith only [h1, h2, hε]

theorem wuOmega3Sum_uniform_integral_upper (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      wuOmega3Sum N δ s t (convolutionWuWindows N Δ V) ≤
        ((2/(1-2*δ))*omega3XIntegralEnvelope s t + ε) *
          boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨ρ, hr, hc⟩ := omega3_envelope_uniform_slack hδhi hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨T1, hT14, hT1⟩ := wu04_54 k hδ hδhi he
  obtain ⟨T2, _, hT2⟩ := omega3_switched_upper_envelope k hδ hδhi hr hr he
  refine ⟨max T1 T2, hT14.trans (le_max_left _ _), ?_⟩
  intro N hN heven i Δ V hb s t hs hst ht
  have hN4 : 4 ≤ N := hT14.trans ((le_max_left _ _).trans hN)
  have h1 := hT1 N ((le_max_left _ _).trans hN) N le_rfl heven i Δ V hb s t hs hst ht
  have h2 := hT2 N ((le_max_right _ _).trans hN) heven i Δ V hb s t hs hst ht
  have hli : 0 ≤ logarithmicIntegral N :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 le_rfl
      (by exact_mod_cast (show 2 ≤ N by omega))
  have hTheta : 0 ≤ boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
    unfold boxTheta
    apply mul_nonneg (mul_nonneg (by norm_num) hli)
    exact sum_nonneg fun d hd => HighNonunit.sourceKTheta_weight_nonneg hN4 hδ hδhi hb hd
  have h3 := mul_le_mul_of_nonneg_right (hc s t hs hst ht) hTheta
  dsimp only at h1 h2
  nlinarith only [h1, h2, h3]

theorem secondFunctionalMother_gamma9_integral_upper (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      secondFunctionalMotherGammaSum p N δ (convolutionWuWindows N Δ V) 9 ≤
        ((2/(1-2*δ))*omega3XIntegralEnvelope p.kappa3 p.kappa1 + ε) *
          boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T, hT4, hT⟩ := wuOmega3Sum_uniform_integral_upper k hδ hδhi hε
  refine ⟨T, hT4, ?_⟩
  intro N hN he i Δ V hb p hp hs
  rw [secondFunctionalMother_gamma9_eq_wuOmega3Sum p hp (by omega) hδ hδhi hb]
  exact hT N hN he i Δ V hb p.kappa3 p.kappa1 (hs.trans hp.s_le_kappa3)
    (hp.kappa3_lt_kappa2.trans hp.kappa2_lt_kappa1).le (hp.kappa1_le_S.trans hp.S_le_ten)

end Wu2008DoubleSieve

end
