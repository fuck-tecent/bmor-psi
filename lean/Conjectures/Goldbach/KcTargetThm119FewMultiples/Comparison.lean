import Conjectures.Goldbach.KcTargetThm119FewMultiples.Factors

/- Adapted from the Apache-2.0 Goldbach Proofs VaughanClosure and SmallRadical
arguments by adnxuic and uctpexx-hs. Here only the divisors in each sum
are required to be coprime to the target. -/
namespace GoldbachFewMultiples
open Finset Filter ArithmeticFunction GoldbachPreparation
open GoldbachPreparation.TypeIWeights GoldbachPreparation.TypeIMain
open GoldbachPreparation.TypeIBrun GoldbachPreparation.TypeICenter GoldbachPreparation.TypeICombined
open GoldbachPreparation.VaughanClosure
open KcOmegaTargetModmV2.PrincipalMuPhi KcOmegaTargetModmV2.PrincipalRoughBounds
open KcOmegaTargetModmV2.PrincipalMuPhiRough
open scoped Classical ArithmeticFunction.Moebius

noncomputable section

lemma domain_of_small_divisor {v N Z h U : ℕ} (hv : 0<v) (hc : h.Coprime N) (hr : Rough Z v)
    (hd : h ∣ v) (hU : h ≤ U) : h ∈ domain N Z U := by
  have pos := Nat.pos_of_dvd_of_pos hd hv
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨pos,hU⟩,hc,pos,?_⟩
  intro p hp
  exact lt_of_not_ge (fun small => hr p (Nat.prime_of_mem_primeFactors hp) small
      ((Nat.dvd_of_mem_primeFactors hp).trans hd))

theorem remove_small_masks {v N Z : ℕ} (hv : 0<v) (hr : Rough Z v)
    (U V : ℕ) (hUV : U≤V) (hc : ∀ t : ℕ, t∣v → t≤V → 0<t → t.Coprime N) : basicOne U v - basicTwo U V v = rowValue N Z U V v - degSum Z U V v := by
  have member {t B : ℕ} (hB : B≤V) (ht : t∣v) (hsmall : t≤B) :=
    domain_of_small_divisor (N:=N) hv (hc t ht (hsmall.trans hB) (Nat.pos_of_dvd_of_pos ht hv)) hr ht hsmall
  have fst (h) (hd : h ∈ Icc 1 U) (hn : h ∉ domain N Z U) :
      (μ h:ℝ)*(Real.log v-Real.log h)*hit v h=0 := by
    have nd : ¬h∣v := fun dvd => hn (member hUV dvd (Finset.mem_Icc.mp hd).2)
    simp [hit,nd]
  have stepOne := Finset.sum_subset (Finset.filter_subset (s:=Icc 1 U) _) fst
  let T := (allPairs U V).filter (fun t => t.1.Coprime t.2)
  let bad := (allPairs U V).filter (fun t => ¬ t.1.Coprime t.2)
  have ss : pairSet N Z U V ⊆ T := by
    intro t ht; obtain ⟨d,m,com⟩ := pair_facts ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp d).1,(Finset.mem_filter.mp m).1⟩,com⟩
  have adj : (∑ t ∈ pairSet N Z U V, pairTerm v t) = ∑ t ∈ T, pairTerm v t := by
    apply Finset.sum_subset ss
    intro t ht hn
    obtain ⟨hh,com⟩ := Finset.mem_filter.mp ht
    obtain ⟨d,m⟩ := Finset.mem_product.mp hh
    have nd : ¬product t ∣ v := by
      intro dv
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨member hUV ((dvd_mul_right ..).trans dv) (Finset.mem_Icc.mp d).2,
          member le_rfl ((dvd_mul_left ..).trans dv) (Finset.mem_Icc.mp m).2⟩,com⟩)
    simp [pairTerm,hit,nd]
  have deq : bad.filter (fun t => product t ∣ v) = degSet Z U V v := by
    ext t
    simp only [bad,allPairs,TypeIDegenerate.pairs,degSet,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨d,m⟩,hn⟩,dvd⟩
      have dv := (dvd_mul_right t.1 t.2).trans dvd
      have mv := (dvd_mul_left t.2 t.1).trans dvd
      exact ⟨⟨⟨⟨dv,hv.ne'⟩,mv,hv.ne'⟩,dvd,(Finset.mem_filter.mp (member hUV dv d.2)).2.2.2,hn⟩,d.2,m.2⟩
    · rintro ⟨⟨⟨⟨dv,_⟩,mv,_⟩,dvd,_,hn⟩,d,m⟩
      exact ⟨⟨⟨⟨Nat.pos_of_dvd_of_pos dv hv,d⟩,Nat.pos_of_dvd_of_pos mv hv,m⟩,hn⟩,dvd⟩
  have badEq : (∑ t ∈ bad, pairTerm v t) = degSum Z U V v := by
    rw [degSum,← deq,Finset.sum_filter (s:=bad) (p:=fun t => product t ∣ v)]
    apply Finset.sum_congr rfl; intro t ht
    by_cases hd : product t∣v <;> simp [pairTerm,hit,hd]
  have split := Finset.sum_filter_add_sum_filter_not (s:=allPairs U V) (p:=fun t => t.1.Coprime t.2) (f:=pairTerm v)
  change (∑ t ∈ T, pairTerm v t)+(∑ t ∈ bad, pairTerm v t) = basicTwo U V v at split
  rw [← adj,badEq] at split
  unfold rowValue
  rw [← split]
  change (∑ d ∈ Icc 1 U, _)-(_+_) = (∑ d ∈ domain N Z U, _)-_-_
  rw [← stepOne]; unfold domain pairTerm pairWeight; ring

lemma signed_small_decomposition (N Z U V : ℕ) (fam : Finset ℕ) (hUV : U≤V)
    (hs : ∀ v, primeCenterF N fam v ≠ 0 →
      (∀ t : ℕ, t∣v → t≤V → 0<t → t.Coprime N) ∧ V<v) :
    (∑ v ∈ Icc 1 N, vonMangoldt v*roughInd Z v*primeCenterF N fam v) =
    (∑ v ∈ Icc 1 N, primeCenterF N fam v*(roughInd Z v*rowValue N Z U V v)) -
    (∑ v ∈ Icc 1 N, primeCenterF N fam v*(roughInd Z v*degSum Z U V v)) +
    (∑ d ∈ Ioc U N, ∑ r ∈ Ioc V N, tailTerm N Z U V fam d r) := by
  rw [← tail_as_bilinear,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro v hv
  by_cases fz : primeCenterF N fam v=0
  · simp [fz]
  by_cases rough : Rough Z v
  · rw [pointwise (hs v fz).2,remove_small_masks (Finset.mem_Icc.mp hv).1 rough U V hUV (hs v fz).1]
    ring
  · simp [roughInd,rough]

theorem comparison (ζ A D : ℝ) (hζ : 0<ζ) (hζ1 : ζ<1) (hA : 0<A) (hD : 0≤D) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, let L := Real.log (N:ℝ)
      let Z := ⌊Real.exp (L^ζ)⌋₊
      ∀ fam : Finset ℕ, Even N →
      (∀ a ∈ fam, 0<a ∧ a.Coprime N ∧ (a:ℝ)≤L^D) →
      finiteMain N fam-finiteMang N fam ≤ C*N*L^(-A)*(∑ a ∈ fam, 1/(a:ℝ)) - remaining N Z fam := by
  obtain ⟨C,hC,rows⟩ := prime_F_typeI ζ A D hζ hζ1 hA hD
  have gr := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/5)).comp tendsto_natCast_atTop_atTop
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [rows,discarded_rows ζ A D hζ hζ1.le hA.le hD,GoldbachFewMultiples.F_small_masks D, cutoff_sizes D,
    gr.eventually_gt_atTop 4,eventually_ge_atTop (1:ℕ)] with N hrow hdeg hcop hcutoffs h4 hN
  dsimp only
  intro fam he ha
  let L := Real.log (N:ℝ)
  let Z := ⌊Real.exp (L^ζ)⌋₊
  have np : (0:ℝ)<N := by exact_mod_cast hN
  have scale : (N:ℝ)^(3/5:ℝ)*(N:ℝ)^(2/5:ℝ)=N := by rw [← Real.rpow_add np]; norm_num
  change (4:ℝ)<(N:ℝ)^(3/5:ℝ) at h4
  have cut : 4*Vcut N<N := by
    have lim := (mul_lt_mul_of_pos_right h4 (Real.rpow_pos_of_pos np (2/5:ℝ))).trans_eq scale
    exact_mod_cast (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity) :
        (Vcut N:ℝ) ≤ (N:ℝ)^(2/5:ℝ)) (by norm_num : (0:ℝ)≤4)).trans_lt lim
  have id := signed_small_decomposition N Z (Ucut N) (Vcut N) fam hcutoffs.1 (fun v hv =>
    ⟨(hcop fam ha v hv).1, by have := (F_support hv).1.1; omega⟩)
  have row := (abs_le.mp (hrow fam he ha)).1
  have deg := (abs_le.mp (hdeg fam (Ucut N) (Vcut N) (fun a hm => ⟨(ha a hm).1,(ha a hm).2.2⟩))).2
  have sampleB := main_le_sample hN fam (fun a hm => (ha a hm).1)
  have upper := dominate_mang N fam Z
  unfold remaining
  change _ ≤ (C+1)*N*L^(-A)*(∑ a ∈ fam, 1/(a:ℝ))-_
  dsimp only [L,Z] at *
  linarith only [id,row,deg,sampleB,upper]

theorem comparison_margin (ζ D ε : ℝ) (hζ : 0<ζ) (hζ1 : ζ<1) (hD : 0≤D) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log (N:ℝ)
      let Z := ⌊Real.exp (L^ζ)⌋₊
      ∀ fam : Finset ℕ, Even N →
      (∀ a ∈ fam, 0<a ∧ a.Coprime N ∧ (a:ℝ)≤L^D) →
      finiteMain N fam-finiteMang N fam ≤ ε*N*massWeight N fam - remaining N Z fam := by
  obtain ⟨C,hC,h⟩ := GoldbachFewMultiples.comparison ζ 1 D hζ hζ1 zero_lt_one hD
  have gr := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have cp : 0 < ε*(2*C2) := by positivity [C2_pos]
  filter_upwards [h,gr.eventually_ge_atTop (C/(ε*(2*C2))),gr.eventually_gt_atTop 0] with N hh hc hl
  dsimp only
  intro fam he ha
  let L := Real.log (N:ℝ)
  let V := ∑ a ∈ fam, 1/(a:ℝ)
  have vp : 0≤V := Finset.sum_nonneg (fun _ _ => by positivity)
  change 0<L at hl
  have coef : C/L ≤ ε*(2*C2) := (div_le_iff₀ hl).mpr
    ((div_le_iff₀ cp).mp hc |>.trans_eq (mul_comm ..))
  have e := hh fam he ha
  apply e.trans
  apply sub_le_sub_right
  change C*N*L^(-(1:ℝ))*V ≤ ε*N*massWeight N fam
  rw [Real.rpow_neg_one]
  calc _ = N*(C/L)*V := by ring
       _ ≤ N*(ε*(2*C2))*V := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left coef (Nat.cast_nonneg _)) vp
       _ = (ε*N)*((2*C2)*V) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocal_mass ..) (by positivity)

theorem comparison_of_remainder (fam : ℕ → Finset ℕ)
    (hfam : ∀ᶠ N : ℕ in atTop, ∀ a ∈ fam N, 0<a ∧ a.Coprime N ∧ (a:ℝ)≤(Real.log (N:ℝ))^(6300000000:ℝ))
    (hrs : ∀ᶠ N : ℕ in atTop, Even N →
      |remaining N ⌊Real.exp ((Real.log (N:ℝ))^(99/100:ℝ))⌋₊ (fam N)| ≤ (N:ℝ)/16*massWeight N (fam N)) :
    ∃ T : ℕ, ∀ N ≥ T, Even N →
      finiteMain N (fam N)-finiteMang N (fam N) ≤ (N:ℝ)/8*massWeight N (fam N) := by
  apply eventually_atTop.mp
  filter_upwards [hfam,hrs,GoldbachFewMultiples.comparison_margin (99/100:ℝ) 6300000000 (1/16) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)] with N ha hR h
  intro he
  have p := h (fam N) he ha
  have q := (abs_le.mp (hR he)).1
  linarith only [p,q]

end
end GoldbachFewMultiples
