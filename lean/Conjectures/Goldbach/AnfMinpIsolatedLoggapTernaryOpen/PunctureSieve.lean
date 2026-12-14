import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.ModFourScale
import Conjectures.Goldbach.FareyInitialSieveLower
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.PunctureSieveScale

namespace Goldbach.IsolatedLoggap

open Filter Finset ErdosStraus.PrimeEstimates.Mertens
open ErdosStraus.RoughEstimates ErdosStraus.BrunHooley
open scoped Classical Topology


noncomputable def centerRoots (b N : ℤ) (p : ℕ) : Finset (ZMod p) :=
  {((-b : ℤ) : ZMod p), ((N-b : ℤ) : ZMod p)}

noncomputable def centerRootDensity (b N : ℤ) (p : ℕ) : ℝ :=
  ((centerRoots b N p).card:ℝ)/p

theorem mem_centerRoots_iff (b N : ℤ) (p : ℕ) (t : ℕ) :
    (t:ZMod p) ∈ centerRoots b N p ↔
      (p:ℤ) ∣ b+t ∨ (p:ℤ) ∣ N-b-t := by
  rw [centerRoots,mem_insert,mem_singleton,← ZMod.intCast_zmod_eq_zero_iff_dvd,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  constructor
  · rintro (h|h)
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination -h)
  · rintro (h|h)
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination -h)

theorem centerRoots_card_le (b N : ℤ) (p : ℕ) : (centerRoots b N p).card ≤ 2 := by
  unfold centerRoots
  exact card_insert_le _ _

private theorem centerRoots_two_card_le (b N : ℤ) (hN : Even N) :
    (centerRoots b N 2).card ≤ 1 := by
  have hn : (N:ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd N 2).mpr (even_iff_two_dvd.mp hN)
  have he : ((N-b:ℤ):ZMod 2) = ((-b:ℤ):ZMod 2) := by push_cast; rw [hn,zero_sub]
  simp [centerRoots,he]

theorem centerRootDensity_bounds (b N : ℤ) {p : ℕ} (hp : p.Prime) (hN : Even N) :
    0 ≤ centerRootDensity b N p ∧ centerRootDensity b N p ≤ (2:ℝ)/3 ∧
      centerRootDensity b N p ≤ 2/(p:ℝ) := by
  unfold centerRootDensity
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hm : ((centerRoots b N p).card:ℝ) ≤ 2 := by exact_mod_cast centerRoots_card_le b N p
  refine ⟨by positivity,?_,div_le_div_of_nonneg_right hm hp0.le⟩
  by_cases he : p = 2
  · subst p
    have hh : ((centerRoots b N 2).card:ℝ) ≤ 1 := by exact_mod_cast centerRoots_two_card_le b N hN
    norm_num only [Nat.cast_ofNat]
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2 (by linarith)
  · have hp3 : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have hh := hp.two_le; omega)
    exact (div_le_div_of_nonneg_right hm hp0.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp3)

noncomputable def protectedShifts (b N : ℤ) (L z : ℕ) : Finset ℕ :=
  (Icc 0 L).filter (fun t => ∀ p ∈ primesUpTo z, (t:ZMod p) ∉ centerRoots b N p)




private theorem centerIntersection_count (b N : ℤ) (L : ℕ) (U : Finset ℕ)
    (hP : ∀ p ∈ U, p.Prime) :
    |(((Icc 0 L).filter (fun t => ∀ p ∈ U, (t:ZMod p) ∈ centerRoots b N p)).card:ℝ) -
      (L+1:ℝ)*(∏ p ∈ U, centerRootDensity b N p)| ≤ (2:ℝ)^U.card := by
  classical
  let d := ∏ p : U, (p:ℕ)
  have hdp : 0 < d := prod_pos (fun p _ => (hP p p.property).pos)
  letI : NeZero d := ⟨hdp.ne'⟩
  have hpr : Pairwise (fun i j : U => Nat.Coprime (i:ℕ) (j:ℕ)) := by
    intro i j hij
    exact (Nat.coprime_primes (hP i i.property) (hP j j.property)).2
      (fun h => hij (Subtype.ext h))
  let e : ZMod d ≃+* ((p : U) → ZMod (p:ℕ)) := ZMod.prodEquivPi (fun p : U => (p:ℕ)) hpr
  let A := (Fintype.piFinset (fun p : U => centerRoots b N p)).map e.symm.toEmbedding
  have he (t : ℕ) (p : U) : e (t:ZMod d) p = (t:ZMod (p:ℕ)) := by
    simp [e]
  have hA (t : ℕ) : (t:ZMod d) ∈ A ↔ ∀ p ∈ U, (t:ZMod p) ∈ centerRoots b N p := by
    dsimp only [A]
    rw [Finset.mem_map]
    constructor
    · rintro ⟨f,hf,heq⟩ p hp
      have hf' := (Fintype.mem_piFinset.mp hf) ⟨p,hp⟩
      have hs : f ⟨p,hp⟩ = (t:ZMod p) := by
        have heq' : e.symm f = (t:ZMod d) := heq
        calc
          _ = e (e.symm f) ⟨p,hp⟩ := by rw [e.apply_symm_apply]
          _ = _ := heq' ▸ he t ⟨p,hp⟩
      exact hs ▸ hf'
    · intro h
      exact ⟨e (t:ZMod d),Fintype.mem_piFinset.mpr (fun p => he t p ▸ h p p.property),by simp⟩
  have hval (a : ZMod d) (t : ℕ) : t ≡ a.val [MOD d] ↔ (t:ZMod d) = a := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  let C (a : ZMod d) := (Icc 0 L).filter (fun t => t ≡ a.val [MOD d])
  have hset : ((Icc 0 L).filter (fun t => ∀ p ∈ U, (t:ZMod p) ∈ centerRoots b N p)) =
      A.biUnion C := by
    ext t
    simp only [mem_filter, mem_biUnion, C, hval, ← hA]
    constructor
    · rintro ⟨hl,ha⟩
      exact ⟨(t:ZMod d),ha,hl,rfl⟩
    · rintro ⟨a,ha,hl,rfl⟩
      exact ⟨hl,ha⟩
  have hdis : (↑A : Set (ZMod d)).PairwiseDisjoint C := by
    intro a _ a' _ hne
    apply disjoint_left.mpr
    intro t ht ht'
    exact hne (((hval a t).mp (mem_filter.mp ht).2).symm.trans ((hval a' t).mp (mem_filter.mp ht').2))
  have hcard : A.card = ∏ p ∈ U, (centerRoots b N p).card := by
    simp only [A,card_map,Fintype.card_piFinset]
    exact Finset.prod_attach U (fun p => (centerRoots b N p).card)
  have hd : d = ∏ p ∈ U, p := Finset.prod_attach U id
  have hmain : (L+1:ℝ)*(∏ p ∈ U, centerRootDensity b N p) =
      ∑ a ∈ A, (L+1:ℝ)/d := by
    simp only [centerRootDensity,prod_div_distrib,sum_const,nsmul_eq_mul,hcard,hd,Nat.cast_prod]
    ring
  rw [hset,card_biUnion hdis,Nat.cast_sum,hmain,← sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ A, |((C a).card:ℝ)-(L+1:ℝ)/d| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ A, (1:ℝ) := by
      apply sum_le_sum
      intro a _
      simpa only [C,Nat.zero_le,Nat.sub_zero,Nat.cast_add,Nat.cast_one] using
        Conjectures.Goldbach.FareyFullSieveRemainder_aux.card_modEq_Icc d a.val 0 L hdp (by omega)
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,mul_one,hcard,Nat.cast_prod]
      calc
        _ ≤ ∏ _p ∈ U, (2:ℝ) := prod_le_prod₀ (fun _ _ => by positivity)
          (fun p _ => by exact_mod_cast centerRoots_card_le b N p)
        _ = _ := by simp

private theorem elementary_le_geometric_tail (P : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (m : ℕ) :
    elementary P w m ≤ Real.exp (2*∑ p ∈ P, w p)/(2:ℝ)^m := by
  apply (le_div_iff₀ (by positivity)).2
  rw [mul_comm,elementary,mul_sum]
  calc
    _ = ∑ U ∈ P.powersetCard m, ∏ p ∈ U, 2*w p := by
      apply sum_congr rfl
      intro U hU
      rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp hU).2]
    _ ≤ ∑ U ∈ P.powerset, ∏ p ∈ U, 2*w p := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun U hU => mem_powerset.mpr (mem_powersetCard.mp hU).1
      · intro U hU _
        exact prod_nonneg (fun p hp => mul_nonneg (by norm_num) (hw p ((mem_powerset.mp hU) hp)))
    _ = ∏ p ∈ P, (1+2*w p) := (prod_one_add P).symm
    _ ≤ _ := by
      rw [mul_sum,Real.exp_sum]
      exact prod_le_prod₀ (fun p hp => by linarith [hw p hp])
        (fun p _ => by linarith [Real.add_one_le_exp (2*w p)])

private theorem protected_shift_remainder (P : Finset ℕ) {z m : ℕ} (hz : 1 ≤ z)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ z) :
    (∑ U ∈ smallSubsets P m, (2:ℝ)^U.card) ≤ ((z:ℝ)^m+1)*2^m := by
  let f (U : Finset ℕ) := ∏ p ∈ U, p
  have hcount : (smallSubsets P m).card ≤ z^m+1 := by
    rw [← card_range (z^m+1)]
    apply card_le_card_of_injOn f
    · intro U hU
      obtain ⟨hs,hm⟩ := mem_filter.mp hU
      have hsub := mem_powerset.mp hs
      have hp : f U ≤ z^U.card := by
        unfold f
        rw [← prod_const]
        exact prod_le_prod (fun p hp => (hP p (hsub hp)).2)
      exact mem_range.mpr (Nat.lt_succ_of_le (hp.trans (pow_le_pow_right' hz hm)))
    · intro U hU V hV he
      have hU' := Nat.primeFactors_prod (fun p hp => (hP p ((mem_powerset.mp (mem_filter.mp hU).1) hp)).1)
      have hV' := Nat.primeFactors_prod (fun p hp => (hP p ((mem_powerset.mp (mem_filter.mp hV).1) hp)).1)
      change f U = f V at he
      exact hU'.symm.trans ((congrArg Nat.primeFactors he).trans hV')
  calc
    _ ≤ ∑ _U ∈ smallSubsets P m, (2:ℝ)^m := sum_le_sum
      (fun U hU => pow_le_pow_right₀ (by norm_num) (mem_filter.mp hU).2)
    _ = ((smallSubsets P m).card:ℝ)*2^m := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (by positivity)



theorem protectedShifts_card_lower (b N : ℤ) (hN : Even N) (L z r : ℕ) (hz : 1 ≤ z) :
    let P := primesUpTo z
    let w := centerRootDensity b N
    let m := 2*r+1
    (L+1:ℝ)*((∏ p ∈ P, (1-w p)) -
      Real.exp (2*∑ p ∈ P, w p)/(2:ℝ)^(m+1)) - ((z:ℝ)^m+1)*2^m ≤
      ((protectedShifts b N L z).card:ℝ) := by
  dsimp only
  let P := primesUpTo z
  let w := centerRootDensity b N
  let m := 2*r+1
  let A := Icc 0 L
  let hit (p t : ℕ) := (t:ZMod p) ∈ centerRoots b N p
  let v (t p : ℕ) : ℝ := if hit p t then 1 else 0
  let E := ((z:ℝ)^m+1)*2^m
  have hP (p : ℕ) (hp : p ∈ P) := mem_primesUpTo.mp hp
  have hw (p : ℕ) (hp : p ∈ P) : 0 ≤ w p ∧ w p ≤ 1 := by
    have h := centerRootDensity_bounds b N (hP p hp).1 hN
    exact ⟨h.1,h.2.1.trans (by norm_num)⟩
  have hmodel := (bonferroni P w hw m).2
  have hsign : (-1:ℝ)^m = -1 := by simp [m,pow_add,pow_mul]
  rw [hsign] at hmodel
  have hdensity : (∏ p ∈ P,(1-w p)) - Real.exp (2*∑ p ∈ P,w p)/(2:ℝ)^(m+1) ≤
      truncation P w m := by
    linarith only [hmodel,elementary_le_geometric_tail P w (fun p hp => (hw p hp).1) (m+1)]
  have hpoint : (∑ t ∈ A, truncation P (v t) m) ≤ ((protectedShifts b N L z).card:ℝ) := by
    have hpoint' (t : ℕ) :
        truncation P (v t) m ≤ if ∀ p ∈ P, ¬hit p t then (1:ℝ) else 0 := by
      have h := (bonferroni P (v t) (fun p _ => by dsimp [v]; split_ifs <;> norm_num) m).1
      rw [hsign] at h
      have hprod : (∏ p ∈ P, (1-v t p)) = if ∀ p ∈ P, ¬hit p t then (1:ℝ) else 0 := by
        simp_rw [show ∀ p, 1-v t p = if ¬hit p t then (1:ℝ) else 0 from
          fun p => by by_cases h : hit p t <;> simp [v,h]]
        rw [prod_boole]
      linarith only [h,hprod]
    have h := sum_le_sum (s := A) (fun t _ => hpoint' t)
    rw [← sum_filter] at h
    simpa [protectedShifts,P,A,hit] using h
  have hemp : (∑ t ∈ A, truncation P (v t) m) =
      ∑ U ∈ smallSubsets P m, (-1:ℝ)^U.card*((A.filter (fun t => ∀ p ∈ U, hit p t)).card:ℝ) := by
    simp_rw [truncation_eq_smallSubsets]
    rw [sum_comm]
    apply sum_congr rfl
    intro U _
    rw [← mul_sum]
    simp_rw [v,prod_boole]
    rw [← sum_filter]
    simp
  have herr : |(∑ t ∈ A, truncation P (v t) m)-(L+1:ℝ)*truncation P w m| ≤ E := by
    rw [hemp,truncation_eq_smallSubsets,mul_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun U hU => ?_)).trans
      (protected_shift_remainder P hz hP))
    have hsub := mem_powerset.mp (mem_filter.mp hU).1
    have hh := centerIntersection_count b N L U (fun p hp => (hP p (hsub hp)).1)
    rw [show (-1:ℝ)^U.card*((A.filter (fun t => ∀ p ∈ U, hit p t)).card:ℝ) -
      (L+1:ℝ)*((-1:ℝ)^U.card*∏ p ∈ U,w p) =
      (-1:ℝ)^U.card*(((A.filter (fun t => ∀ p ∈ U, hit p t)).card:ℝ) -
        (L+1:ℝ)*(∏ p ∈ U,w p)) by ring,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact hh
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left hdensity (by positivity)) _).trans
    ((by linarith only [(abs_le.mp herr).1] :
      (L+1:ℝ)*truncation P w m-E ≤ ∑ t ∈ A, truncation P (v t) m).trans hpoint)



theorem centerDensity_product_lower (b N : ℤ) (hN : Even N) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    Real.exp (-3*∑ p ∈ P, centerRootDensity b N p) ≤
      ∏ p ∈ P, (1-centerRootDensity b N p) := by
  rw [mul_sum,Real.exp_sum]
  apply prod_le_prod₀ (fun p _ => (Real.exp_pos _).le)
  intro p hp
  let d := centerRootDensity b N p
  have hd := centerRootDensity_bounds b N (hP p hp) hN
  have hd' : 0 < 1-d := by dsimp [d]; linarith only [hd.2.1]
  change Real.exp (-3*d) ≤ 1-d
  apply (Real.log_le_log_iff (Real.exp_pos _) hd').1
  rw [Real.log_exp]
  have hrec : (1-d)⁻¹ ≤ 1+3*d := by
    rw [← one_div,div_le_iff₀ hd']
    have h : 0 ≤ d*(2-3*d) := mul_nonneg hd.1 (by dsimp [d]; linarith only [hd.2.1])
    nlinarith only [h]
  linarith only [Real.one_sub_inv_le_log_of_pos hd',hrec]




theorem eventually_protectedShifts_card {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    ∀ᶠ x : ℝ in atTop,
      let y := ⌈x*(Real.log x)^δ⌉₊
      let z := ⌊(Real.log x)^10⌋₊
      ∀ b N : ℤ, Even N →
        (y:ℝ)/(16*Real.log x) ≤ ((protectedShifts b N (y/4) z).card:ℝ) := by
  filter_upwards [eventually_puncture_sieve_scale,eventually_puncture_sieve_window hδ hδ',
    eventually_puncture_reciprocal_sum,Real.tendsto_log_atTop.eventually_ge_atTop 2]
    with x hscale hwindow hsum hlog
  dsimp only
  intro b N hN
  let ℓ := Real.log x
  let y := ⌈x*ℓ^δ⌉₊
  let L := y/4
  let z := ⌊ℓ^10⌋₊
  let r := ⌊Real.sqrt ℓ⌋₊
  let m := 2*r+1
  let P := primesUpTo z
  let w := centerRootDensity b N
  have hℓ : 0 < ℓ := by linarith
  have hz : 1 ≤ z := (Nat.le_floor_iff (by positivity)).2 (one_le_pow₀ (show 1 ≤ ℓ by linarith))
  have hW : (∑ p ∈ P, w p) ≤ Real.log ℓ/3 :=
    (sum_le_sum (fun p hp => (centerRootDensity_bounds b N (mem_primesUpTo.mp hp).1 hN).2.2)).trans hsum
  have hproduct : 1/ℓ ≤ ∏ p ∈ P, (1-w p) := by
    have hlower : 1/ℓ ≤ Real.exp (-3*∑ p ∈ P,w p) := by
      rw [show 1/ℓ = Real.exp (-Real.log ℓ) by rw [Real.exp_neg,Real.exp_log hℓ,one_div],
        Real.exp_le_exp]
      linarith only [hW]
    exact hlower.trans (centerDensity_product_lower b N hN P (fun p hp => (mem_primesUpTo.mp hp).1))
  have hexp : Real.exp (2*∑ p ∈ P, w p) ≤ Real.exp (2*(Real.log ℓ/3)) :=
    Real.exp_le_exp.mpr (by linarith only [hW])
  have htail : 1/(2*ℓ) ≤ (∏ p ∈ P, (1-w p)) - Real.exp (2*∑ p ∈ P,w p)/(2:ℝ)^(m+1) :=
    hscale.1.trans (sub_le_sub hproduct (div_le_div_of_nonneg_right hexp (by positivity)))
  have hround : ((z:ℝ)^m+1)*2^m ≤ (L+1:ℝ)/(4*ℓ) := hscale.2 L hwindow.1
  have hmain :=
    sub_le_sub (mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ (L+1:ℝ))) hround
  have hlower := protectedShifts_card_lower b N hN L z r hz
  calc
    _ ≤ ((L:ℝ)+1)/(4*ℓ) := by
      calc
        _ = ((y:ℝ)/4)/(4*ℓ) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hwindow.2.1 (by positivity)
    _ = (L+1:ℝ)*(1/(2*ℓ))-(L+1:ℝ)/(4*ℓ) := by ring
    _ ≤ _ := hmain.trans hlower

end Goldbach.IsolatedLoggap
