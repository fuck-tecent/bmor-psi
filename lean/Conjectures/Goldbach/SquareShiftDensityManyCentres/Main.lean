import Conjectures.Goldbach.SquareShiftDensityManyCentres.FunctionalSplit

/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.EulerBudget. -/

namespace OAI

section

open Finset

namespace SquareDifference

lemma euler_step_bound {x : ℝ} (hx : 2≤x) :
    ((x-1)/x)*(1+1/x^3)≤x/(x+1) := by
  have hx0 : 0<x := by linarith
  have hx1 : 0<x+1 := by linarith
  have he : ((x-1)/x)*(1+1/x^3)=((x-1)*(x^3+1))/(x*x^3) := by
    field_simp
  rw [he]
  apply (div_le_div_iff₀ (mul_pos hx0 (pow_pos hx0 3)) hx1).mpr
  nlinarith [mul_nonneg (sq_nonneg x) (show 0≤x-1 by linarith)]

lemma euler_interval_bound (P L : ℕ) (hP : 2≤P) (hPL : P≤L) :
    (∏n∈Ico P L, (1+1/(n : ℝ)^3))≤
      ((P : ℝ)/(P-1))*(((L : ℝ)-1)/L) := by
  induction L, hPL using Nat.le_induction with
  | base =>
    simp only [Ico_self,prod_empty]
    have hP0 : (P : ℝ)≠0 := by exact_mod_cast (by omega : P≠0)
    have hP1 : (P : ℝ)-1≠0 := by
      have hpR : (2 : ℝ)≤P := by exact_mod_cast hP
      linarith
    field_simp
    norm_num
  | @succ L hPL ih =>
    rw [prod_Ico_succ_top hPL]
    have hL : (2 : ℝ)≤L := by exact_mod_cast hP.trans hPL
    have hC : 0≤(P : ℝ)/(P-1) := by
      have hpR : (2 : ℝ)≤P := by exact_mod_cast hP
      exact div_nonneg (by positivity) (by linarith)
    calc
      _ ≤ ((P : ℝ)/(P-1))*(((L : ℝ)-1)/L)*(1+1/(L : ℝ)^3) :=
        mul_le_mul_of_nonneg_right ih (by positivity)
      _ ≤ ((P : ℝ)/(P-1))*((L : ℝ)/(L+1)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (euler_step_bound hL) hC
      _ = _ := by push_cast; congr 1; ring

lemma euler_finite_bound (S : Finset ℕ) (hS : ∀n∈S, 5≤n) :
    (∏n∈S, (1+1/(n : ℝ)^3))≤5/4 := by
  let L := max 5 (S.sup id+1)
  have hSL : S⊆Ico 5 L := by
    intro n hn
    apply mem_Ico.mpr
    refine ⟨hS n hn,?_⟩
    exact lt_of_lt_of_le (Nat.lt_succ_of_le (le_sup (f:=id) hn)) (le_max_right _ _)
  have h1 : (∏n∈S, (1+1/(n : ℝ)^3))≤∏n∈Ico 5 L, (1+1/(n : ℝ)^3) := by
    apply prod_le_prod_of_subset_of_one_le₀ hSL
    · intro n hn; positivity
    · intro n hn _; linarith [one_div_nonneg.mpr (show 0≤(n : ℝ)^3 by positivity)]
  apply h1.trans
  apply (euler_interval_bound 5 L (by omega) (le_max_left _ _)).trans
  have hL : 0<(L : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0<5) (le_max_left _ _))
  norm_num
  have hq : ((L : ℝ)-1)/L≤1 := (div_le_one hL).mpr (by linarith)
  nlinarith

lemma weighted_exceptional_budget {I : Type*} [DecidableEq I]
    (S : Finset I) (p : I → ℕ) (hinj : Set.InjOn p (↑S : Set I))
    (hp : ∀i∈S, 5≤p i) (η : I → ℝ)
    (hη : ∀i∈S, 0≤η i) (hηp : ∀i∈S, η i≤1/(p i : ℝ)^3) :
    (∑B∈S.powerset.erase ∅, ∏i∈B, η i)≤1/4 := by
  classical
  have hprod : (∏i∈S, (1+η i))≤5/4 := by
    calc
      _ ≤ ∏i∈S, (1+1/(p i : ℝ)^3) := by
        apply prod_le_prod₀ (fun i hi => by linarith [hη i hi])
        intro i hi
        linarith [hηp i hi]
      _ = ∏n∈S.image p, (1+1/(n : ℝ)^3) := (prod_image (f:=fun n : ℕ => (1 : ℝ)+1/(n : ℝ)^3) hinj).symm
      _ ≤ 5/4 := euler_finite_bound (S.image p) (by
        intro n hn; obtain ⟨i,hi,rfl⟩ := mem_image.mp hn; exact hp i hi)
  have he : (∑B∈S.powerset.erase ∅, ∏i∈B, η i)+1=∏i∈S, (1+η i) := by
    rw [prod_one_add, ← sum_erase_add _ _ (empty_mem_powerset S)]
    simp only [prod_empty]
  linarith

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.ExceptionalBudget. -/

namespace OAI

section

open Finset Filter

open scoped BigOperators Topology

namespace SquareDifference

lemma exists_exceptional_threshold :
    ∃P : ℕ,64≤P ∧ ∀{p : ℕ} [Fact p.Prime],P≤p →
      max tupleMassThreshold tupleConditionalThreshold≤(p:ℝ) ∧
      tupleReflectionThreshold≤(p:ℝ) ∧ tupleEta p≤1/(p:ℝ)^4 := by
  have he := eventually_rpow_dominate tupleExceptionalConstant (-(81:ℝ)/16) (-4) (by norm_num)
  have ht : ∀ᶠ p : ℕ in atTop,
      max (max tupleMassThreshold tupleConditionalThreshold) tupleReflectionThreshold≤(p:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨P,hP⟩ := eventually_atTop.mp (he.and ht)
  refine ⟨max P 64,le_max_right _ _,?_⟩
  intro p _ hp
  have hp' := hP p ((le_max_left _ _).trans hp)
  have hm := (le_max_left _ _).trans hp'.2
  have hr := (le_max_right _ _).trans hp'.2
  refine ⟨hm,hr,?_⟩
  have hh := (tupleEta_le ((le_max_left _ _).trans hm)).trans hp'.1
  simpa only [Real.rpow_neg (Nat.cast_nonneg _),show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast,one_div] using hh

section Budget

variable {J : Type*} [instFintypeJ : Fintype J] [instDecidableEqJ : DecidableEq J] (p : J → ℕ) [∀j,Fact (p j).Prime]

lemma primeProduct_one_le {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), Fact (Nat.Prime (p j))] (B : Finset J) : 1≤(∏j∈B,p j:ℝ) :=
  one_le_prod₀ (fun j _ => by exact_mod_cast (Fact.out : (p j).Prime).one_lt.le)

lemma tupleEta_le_one_of_fourth {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), Fact (Nat.Prime (p j))] (h : ∀j,tupleEta (p j)≤1/(p j:ℝ)^4) (j : J) : tupleEta (p j)≤1 := by
  apply (h j).trans
  apply (div_le_one (pow_pos (by exact_mod_cast (Fact.out : (p j).Prime).pos) 4)).mpr
  exact one_le_pow₀ (by exact_mod_cast (Fact.out : (p j).Prime).one_lt.le)

lemma exceptional_weight_budget (hinj : Function.Injective p) (hp : ∀j,5≤p j)
    (heta : ∀j,tupleEta (p j)≤1/(p j:ℝ)^4) :
    (∑B∈(univ : Finset (Finset J)).erase ∅,(∏j∈B,p j:ℝ)*exceptionalProduct p B)≤1/4 := by
  have hb := weighted_exceptional_budget (univ : Finset J) p hinj.injOn (fun j _ => hp j)
    (fun j => (p j:ℝ)*tupleEta (p j))
    (fun j _ => mul_nonneg (Nat.cast_nonneg _) (tupleEta_nonneg _)) (fun j _ => ?_)
  · simpa only [powerset_univ,prod_mul_distrib,exceptionalProduct] using hb
  · have h0 : (p j:ℝ)≠0 := by exact_mod_cast (Fact.out : (p j).Prime).ne_zero
    calc
      _ ≤ (p j:ℝ)*(1/(p j:ℝ)^4) := mul_le_mul_of_nonneg_left (heta j) (Nat.cast_nonneg _)
      _ = _ := by field_simp

lemma exceptional_large_tail (hinj : Function.Injective p) (hp : ∀j,5≤p j)
    (heta : ∀j,tupleEta (p j)≤1/(p j:ℝ)^4) (N : ℕ) (hN : 0<N) (t : ℝ) :
    (∑B∈((univ : Finset (Finset J)).erase ∅).filter (fun B => (N:ℝ)^t<(∏j∈B,p j:ℝ)),exceptionalProduct p B)≤
      (N:ℝ)^(-t)/4 := by
  let S := ((univ : Finset (Finset J)).erase ∅).filter (fun B => (N:ℝ)^t<(∏j∈B,p j:ℝ))
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have he : (N:ℝ)^(-t)*(N:ℝ)^t=1 := by rw [←Real.rpow_add hn,neg_add_cancel,Real.rpow_zero]
  calc
    _ ≤ ∑B∈S,(N:ℝ)^(-t)*((∏j∈B,p j:ℝ)*exceptionalProduct p B) := by
      apply sum_le_sum
      intro B hB
      have hq := (mem_filter.mp hB).2.le
      have hh : 1≤(N:ℝ)^(-t)*(∏j∈B,p j:ℝ) := by
        rw [←he]; exact mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg hn.le _)
      simpa only [one_mul,mul_assoc] using mul_le_mul_of_nonneg_right hh (exceptionalProduct_nonneg p B)
    _ = (N:ℝ)^(-t)*∑B∈S,(∏j∈B,p j:ℝ)*exceptionalProduct p B := (mul_sum ..).symm
    _ ≤ (N:ℝ)^(-t)*(1/4) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hn.le _)
      apply le_trans _ (exceptional_weight_budget p hinj hp heta)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun B _ _ =>
        mul_nonneg (prod_nonneg (fun j _ => Nat.cast_nonneg _)) (exceptionalProduct_nonneg p B))
    _ = _ := by ring

lemma exceptional_small_power_budget (hinj : Function.Injective p) (hp : ∀j,5≤p j)
    (heta : ∀j,tupleEta (p j)≤1/(p j:ℝ)^4) (S : Finset (Finset J))
    (hS : S⊆(univ : Finset (Finset J)).erase ∅) (a : ℝ) (ha : a≤1) :
    (∑B∈S,exceptionalProduct p B*(∏j∈B,p j:ℝ)^a)≤1/4 := by
  calc
    _ ≤ ∑B∈S,(∏j∈B,p j:ℝ)*exceptionalProduct p B := by
      apply sum_le_sum
      intro B _
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_right _ (exceptionalProduct_nonneg p B)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (primeProduct_one_le p B) ha
    _ ≤ _ := le_trans (sum_le_sum_of_subset_of_nonneg hS (fun B _ _ =>
        mul_nonneg (prod_nonneg (fun j _ => Nat.cast_nonneg _)) (exceptionalProduct_nonneg p B)))
      (exceptional_weight_budget p hinj hp heta)

end Budget

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.MixedCrude. -/

namespace OAI

section

open Finset Filter

open scoped BigOperators Topology

namespace SquareDifference

open LiftTheory.SquareDifference

lemma crude_rpow_identity (d N : ℕ) (C b η : ℝ) :
    η*(2*(C*(N:ℝ)^b)^(2*d))=η*((2*C^(2*d))*(N:ℝ)^(2*(d:ℝ)*b)) := by
  rw [mul_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  have he : b*((2*d:ℕ):ℝ)=2*(d:ℝ)*b := by push_cast; ring
  rw [he]
  ring

lemma source_mixed_crude (M : ℕ) :
    ∃C : ℝ,0<C ∧ ∀ᶠ N : ℕ in atTop,
      ∀{J : Type} [Fintype J] [DecidableEq J] (p : J → ℕ) [∀j,Fact (p j).Prime],
      Function.Injective p → (∀j,tupleMassThreshold≤(p j:ℝ)) →
      ∀(B : Finset J) (A : Finset ℕ) (s : TupleVertex → ZMod M),
      |multilinearIntegral (actualMixedLaw p B)
        (fun v => actualTruncatedLift p N (powerCutoff N sourceBeta) (smallResidueInput M A (s v)))|≤
      exceptionalProduct p B*(C*(N:ℝ)^(2*(Fintype.card TupleVertex:ℝ)*sourceLoss (Fintype.card TupleVertex))) := by
  let d := Fintype.card TupleVertex
  obtain ⟨C,hC,hb⟩ := uniform_partial_lift_moments (sourceLoss d) (sourceLoss_pos d)
  let C' := C*(M:ℝ)+1
  have hC' : 1≤C' := by dsimp [C']; nlinarith [Nat.cast_nonneg (α:=ℝ) M]
  refine ⟨2*C'^(2*d),?_,?_⟩
  · generalize 2*d = k
    generalize C' = y at hC' ⊢
    exact mul_pos (by norm_num) (pow_pos (lt_of_lt_of_le zero_lt_one hC') _)
  filter_upwards [eventual_cutoff_size sourceBeta sourceBeta_pos (by norm_num [sourceBeta]),eventually_ge_atTop 1] with N hsz hN
  intro J _ _ p _ hinj hp B A s
  have hR : 1≤C'*(N:ℝ)^(sourceLoss d) := one_le_mul_of_one_le_of_one_le hC'
    (Real.one_le_rpow (by exact_mod_cast hN) (sourceLoss_pos d).le)
  have hm (v : TupleVertex) (r : ℕ) (hr : r+1=d) :
      (𝔼 x,actualTruncatedLift p N (powerCutoff N sourceBeta) (smallResidueInput M A (s v)) x^(2*r))≤
      (C'*(N:ℝ)^(sourceLoss d))^(2*r) := by
    apply (hb p hinj N (powerCutoff N sourceBeta) N hsz
      (powerCutoff_le_self N hN sourceBeta sourceBeta_le) _ M (Nat.cast_nonneg _)
      (fun n _ => smallResidueInput_bound M A (s v) n) _ (Subset.refl _) r (Or.inr hr)).trans
    apply pow_le_pow_left₀ (mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    dsimp [C']; linarith
  have hh := actualMixedLaw_crude p hp B _ _ hR hm
  exact hh.trans_eq (crude_rpow_identity d N C' (sourceLoss d) (exceptionalProduct p B))

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.InductionParameters. -/

namespace OAI

section

open Finset Filter

open scoped Topology

namespace SquareDifference

lemma childLength_rpow_bound (N D : ℕ) (hN : 0<N) (hD : 0<D) (a : ℝ) (ha : 0≤a) :
    (childLength N D:ℝ)^(-a)≤(D:ℝ)^(2*a)*(N:ℝ)^(-a) := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  calc
    _ ≤ ((N:ℝ)/(D:ℝ)^2)^(-a) := Real.rpow_le_rpow_of_nonpos (div_pos hn (pow_pos hd 2)) (childLength_lower N D) (neg_nonpos.mpr ha)
    _ = _ := by
      rw [Real.div_rpow hn.le (sq_nonneg _),←Real.rpow_natCast_mul hd.le]
      norm_num only [Nat.cast_ofNat]
      rw [show (2:ℝ)*(-a)= -(2*a) by ring,Real.rpow_neg hd.le,div_inv_eq_mul,mul_comm]

lemma childLength_product_rpow_bound (N M q : ℕ) (hN : 0<N) (hM : 0<M) (hq : 0<q) (a : ℝ) (ha : 0≤a) :
    (childLength N (M*q):ℝ)^(-a)≤(M:ℝ)^(2*a)*(N:ℝ)^(-a)*(q:ℝ)^(2*a) := by
  have hh := childLength_rpow_bound N (M*q) hN (Nat.mul_pos hM hq) a ha
  rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hh
  exact hh.trans_eq (by ring)

lemma source_crude_tail_exponent (d : ℕ) :
    2*(d:ℝ)*sourceLoss d-sourceTau d≤ -sourceSigma d := by
  have ht := sourceTau_pos d
  have hd : (0:ℝ)<(d:ℝ)+1 := by positivity
  unfold sourceLoss sourceSigma
  unfold sourceGamma
  apply (sub_le_iff_le_add).mpr
  field_simp
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) ht.le]

lemma crude_tail_rate (d N : ℕ) (hN : 1≤N) (C : ℝ) (hC : 0≤C) :
    ((N:ℝ)^(-sourceTau d)/4)*(C*(N:ℝ)^(2*(d:ℝ)*sourceLoss d))≤
      C*(N:ℝ)^(-sourceSigma d) := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have he : ((N:ℝ)^(-sourceTau d)/4)*(C*(N:ℝ)^(2*(d:ℝ)*sourceLoss d))=
      (C/4)*(N:ℝ)^(2*(d:ℝ)*sourceLoss d-sourceTau d) := by
    rw [show 2*(d:ℝ)*sourceLoss d-sourceTau d= -sourceTau d+2*(d:ℝ)*sourceLoss d by ring,Real.rpow_add hn]
    ring
  rw [he]
  apply mul_le_mul (by linarith : C/4≤C) _ (Real.rpow_nonneg hn.le _) hC
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (source_crude_tail_exponent d)

lemma exists_induction_exponent (M : ℕ) (hM : 0<M) (ρ σ : ℝ) (hρ : 0<ρ) (_ : ρ≤1) (hσ : 0<σ) :
    ∃a : ℝ,0<a ∧ a<σ ∧ 2*a≤1 ∧ (M:ℝ)^(2*a)*(1-3*ρ/4)<1 := by
  have hm : (M:ℝ)≠0 := by exact_mod_cast hM.ne'
  have hc : ContinuousAt (fun a : ℝ => (M:ℝ)^(2*a)*(1-3*ρ/4)) 0 :=
    ((Real.continuous_const_rpow hm).continuousAt.comp (continuousAt_const.mul continuousAt_id)).mul_const _
  have hg : (M:ℝ)^(2*(0:ℝ))*(1-3*ρ/4)<1 := by simp only [mul_zero,Real.rpow_zero,one_mul]; linarith
  have he : ∀ᶠ a : ℝ in 𝓝 0,(M:ℝ)^(2*a)*(1-3*ρ/4)<1 ∧ a<σ ∧ a<(1:ℝ)/2 :=
    (hc.eventually (eventually_lt_nhds hg)).and ((eventually_lt_nhds hσ).and (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)))
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp he
  have hh := hb (show dist (δ/2) (0:ℝ)<δ by rw [Real.dist_eq,sub_zero,abs_of_pos (by linarith)]; linarith)
  exact ⟨δ/2,by linarith,hh.2.1,by linarith [hh.2.2],hh.1⟩

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.InductiveBounds. -/

namespace OAI

section

open Finset Filter

open scoped BigOperators Topology

namespace SquareDifference

open LiftTheory.SquareDifference

lemma weighted_affine_sum_bound {I : Type*} (S : Finset I) (w k : I → ℝ)
    (c e : ℝ) (hc : 0≤c) (he : 0≤e)
    (hwk : (∑i∈S,w i*k i)≤1/4) (hw : (∑i∈S,w i)≤1) :
    (∑i∈S,w i*(c*k i+e))≤c/4+e := by
  have heq : (∑i∈S,w i*(c*k i+e))=c*(∑i∈S,w i*k i)+e*(∑i∈S,w i) := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [heq]
  nlinarith

lemma source_inductive_step {S : Type} [Fintype S] [DecidableEq S]
    (ps : S → ℕ) [∀s,Fact (ps s).Prime] (hM2 : 2 ≤ smallModulus ps) :
    ∃E : ℝ,0<E ∧ ∀ᶠ N : ℕ in atTop,
      ∀{J : Type} [Fintype J] [DecidableEq J] (p : J → ℕ) [∀j,Fact (p j).Prime],
      Function.Injective (extendedPrime ps p) → (∀j,64≤p j) →
      (∀j,max tupleMassThreshold tupleConditionalThreshold≤(p j:ℝ)) →
      (∀j,tupleReflectionThreshold≤(p j:ℝ)) → (∀j,(smallModulus ps).Coprime (p j)) →
      (∀j,tupleEta (p j)≤1/(p j:ℝ)^4) →
      (∀r : ℕ,r.Prime → r≤N → ∃i,extendedPrime ps p i=r) →
      ∀a : ℝ,0≤a → 2*a≤1 → ∀D : ℝ,0≤D →
      (∀ n : ℕ,1≤n → n<N → ∀A' : Finset ℕ,A'⊆range n → NatSquareFree A' →
        setFunctional p n (powerCutoff n sourceBeta) A'≤D*(n:ℝ)^(-a)) →
      ∀A : Finset ℕ,A⊆range N → NatSquareFree A →
      setFunctional p N (powerCutoff N sourceBeta) A≤E*(N:ℝ)^(-sourceSigma (Fintype.card TupleVertex))+
        transferFactor (Fintype.card TupleVertex) (smallModulus ps) N*D*(N:ℝ)^(-a)*
          ((smallModulus ps:ℝ)^(2*a)*(1-3*goodSmallProbability ps/4)) := by
  classical
  let d := Fintype.card TupleVertex
  let M := smallModulus ps
  let : NeZero M := ⟨by omega⟩
  obtain ⟨Ct,hCt,ht⟩ := source_mixed_transfer M hM2
  obtain ⟨Cc,hCc,hc⟩ := source_mixed_crude M
  obtain ⟨Co,hCo,ho⟩ := source_ordered_contraction ps
  let E := Co+Ct+Cc
  have hE : 0<E := by dsimp [E]; linarith
  refine ⟨E,hE,?_⟩
  filter_upwards [ht,hc,ho,eventually_ge_atTop 2] with N ht hc ho hN
  intro J _ _ p _ hinj hp hmass href hcop heta hcover a ha ha1 D hD hind A hA hfree
  have hN1 : 1≤N := by omega
  have hN0 : 0<N := by omega
  have hinjp : Function.Injective p := fun i j hij => Sum.inr.inj (hinj hij)
  have hmass' (j : J) := (le_max_left _ _).trans (hmass j)
  let q : Finset J → ℕ := fun B => ∏j∈B,p j
  have hq (B : Finset J) : 0<q B := prod_pos (fun j _ => (Fact.out : (p j).Prime).pos)
  let X := D*(M:ℝ)^(2*a)*(N:ℝ)^(-a)
  let T := transferFactor d M N
  let e := (N:ℝ)^(-sourceSigma d)
  have hX : 0≤X := mul_nonneg (mul_nonneg hD (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hT : 0≤T := transferFactor_nonneg _ _ _
  have he : 0≤e := Real.rpow_nonneg (Nat.cast_nonneg _) _
  let F : (TupleVertex → ZMod M) → TupleVertex → ResidueSpace p → ℝ :=
    fun s v => actualTruncatedLift p N (powerCutoff N sourceBeta) (smallResidueInput M A (s v))
  have hsmall (B : Finset J) (hB : (∏j∈B,p j:ℝ)≤(N:ℝ)^(sourceTau d)) (s : TupleVertex → ZMod M) :
      |multilinearIntegral (actualMixedLaw p B) (F s)|≤exceptionalProduct p B*(T*(X*(∏j∈B,p j:ℝ)^(2*a))+Ct*e) := by
    have hL : 0<childLength N (M*q B) := childLength_pos N _ hN0 (Nat.mul_pos (by omega) (hq B))
    have hLN : childLength N (M*q B)<N := childLength_lt N _ hN (by
      calc
        2 ≤ M := hM2
        _ = M*1 := (Nat.mul_one M).symm
        _ ≤ M*q B := Nat.mul_le_mul_left M (hq B))
    have ht' := ht p hinjp hmass href hcop B hB s A hA hfree
      (D*(childLength N (M*q B):ℝ)^(-a))
      (mul_nonneg hD (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (fun A' hA' hf => hind _ (by omega) hLN A' hA' hf)
    apply ht'.trans
    apply mul_le_mul_of_nonneg_left _ (exceptionalProduct_nonneg p B)
    apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_left _ hT
    have hl := mul_le_mul_of_nonneg_left (childLength_product_rpow_bound N M (q B) hN0 (by omega) (hq B) a ha) hD
    apply hl.trans_eq
    dsimp [X,q]
    rw [Nat.cast_prod]
    ring
  have hbad (s : TupleVertex → ZMod M) :
      |multilinearIntegral (productTupleLaw p) (F s)|≤T*X+E*e := by
    have hh := hsmall ∅ (by simpa only [prod_empty] using Real.one_le_rpow (by exact_mod_cast hN1) (sourceTau_pos d).le) s
    simp only [actualMixedLaw_empty,exceptionalProduct,prod_empty,Real.one_rpow,mul_one,one_mul] at hh
    apply hh.trans
    have hCtE : Ct≤E := by dsimp [E]; linarith
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hCtE he)
  have hgood (s : TupleVertex → ZMod M) (hs : goodSmallAssignment ps s) :
      |multilinearIntegral (productTupleLaw p) (F s)|≤T*X/4+E*e := by
    have ho' := ho p hinj hp hmass hcover A hA hfree s hs
    have hi := actual_exceptional_bound p hmass' (tupleEta_le_one_of_fourth p heta) (F s)
    let U : Finset (Finset J) := univ.erase ∅
    let V := U.filter (fun B => (∏j∈B,p j:ℝ)≤(N:ℝ)^(sourceTau d))
    let W := U.filter (fun B => (N:ℝ)^(sourceTau d)<(∏j∈B,p j:ℝ))
    have hps (j : J) : 5≤p j := (by omega : 5≤64).trans (hp j)
    have hsw := exceptional_small_power_budget p hinjp hps heta V (filter_subset _ _) (2*a) ha1
    have hw : (∑B∈V,exceptionalProduct p B)≤1 := by
      have hh := exceptional_small_power_budget p hinjp hps heta V (filter_subset _ _) 0 (by norm_num)
      simp only [Real.rpow_zero,mul_one] at hh
      linarith
    have hvs : (∑B∈V,|multilinearIntegral (actualMixedLaw p B) (F s)|)≤T*X/4+Ct*e := by
      apply le_trans (sum_le_sum (fun B hB => hsmall B (mem_filter.mp hB).2 s))
      simpa only [mul_assoc] using weighted_affine_sum_bound V (exceptionalProduct p) (fun B => (∏j∈B,p j:ℝ)^(2*a))
        (T*X) (Ct*e) (mul_nonneg hT hX) (mul_nonneg hCt.le he) hsw hw
    have hws : (∑B∈W,|multilinearIntegral (actualMixedLaw p B) (F s)|)≤Cc*e := by
      have hh := exceptional_large_tail p hinjp hps heta N hN0 (sourceTau d)
      calc
        _ ≤ ∑B∈W,exceptionalProduct p B*(Cc*(N:ℝ)^(2*(d:ℝ)*sourceLoss d)) :=
          sum_le_sum (fun B _ => hc p hinjp hmass' B A s)
        _ = (∑B∈W,exceptionalProduct p B)*(Cc*(N:ℝ)^(2*(d:ℝ)*sourceLoss d)) := (sum_mul ..).symm
        _ ≤ ((N:ℝ)^(-sourceTau d)/4)*(Cc*(N:ℝ)^(2*(d:ℝ)*sourceLoss d)) :=
          mul_le_mul_of_nonneg_right hh (mul_nonneg hCc.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        _ ≤ _ := crude_tail_rate d N hN1 Cc hCc.le
    have hu : (∑B∈U,|multilinearIntegral (actualMixedLaw p B) (F s)|)=
        (∑B∈V,|multilinearIntegral (actualMixedLaw p B) (F s)|)+(∑B∈W,|multilinearIntegral (actualMixedLaw p B) (F s)|) := by
      simpa only [not_le] using (sum_filter_add_sum_filter_not U (fun B => (∏j∈B,p j:ℝ)≤(N:ℝ)^(sourceTau d))
        (fun B => |multilinearIntegral (actualMixedLaw p B) (F s)|)).symm
    rw [hu] at hi
    dsimp [E]
    linarith
  rw [setFunctional_small_average p N (powerCutoff N sourceBeta) M A]
  apply (le_abs_self _).trans
  have hav := event_average_bound (goodSmallAssignment ps) (fun s => multilinearIntegral (productTupleLaw p) (F s))
    (T*X/4+E*e) (T*X+E*e) hgood (fun s _ => hbad s)
  apply hav.trans_eq
  change goodSmallExpectation ps*(T*X/4+E*e)+(1-goodSmallExpectation ps)*(T*X+E*e)=_
  rw [← goodSmallProbability_spec]
  dsimp [X,T,e]
  ring

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.PrimeSetup. -/

namespace OAI

section

open Finset

namespace SquareDifference

structure SourcePrimeHyp {S J : Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
    (ps : S → ℕ) (p : J → ℕ) [∀s,Fact (ps s).Prime] [∀j,Fact (p j).Prime] (N : ℕ) : Prop where
  injective : Function.Injective (extendedPrime ps p)
  lower : ∀j,64≤p j
  mass : ∀j,max tupleMassThreshold tupleConditionalThreshold≤(p j:ℝ)
  reflection : ∀j,tupleReflectionThreshold≤(p j:ℝ)
  coprime : ∀j,(smallModulus ps).Coprime (p j)
  exceptional : ∀j,tupleEta (p j)≤1/(p j:ℝ)^4
  cover : ∀r : ℕ,r.Prime → r≤N → ∃i,extendedPrime ps p i=r

lemma SourcePrimeHyp.mono {S J : Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
    {ps : S → ℕ} {p : J → ℕ} [∀s,Fact (ps s).Prime] [∀j,Fact (p j).Prime]
    {N n : ℕ} (h : SourcePrimeHyp ps p N) (hn : n≤N) : SourcePrimeHyp ps p n :=
  ⟨h.injective,h.lower,h.mass,h.reflection,h.coprime,h.exceptional,fun r hr hrn => h.cover r hr (hrn.trans hn)⟩

def smallPrimeSet (P : ℕ) : Finset ℕ := (range P).filter Nat.Prime

def largePrimeSet (P N : ℕ) : Finset ℕ := (Icc P N).filter Nat.Prime

abbrev SmallPrime (P : ℕ) := ↥(smallPrimeSet P)

abbrev LargePrime (P N : ℕ) := ↥(largePrimeSet P N)

def smallPrimes (P : ℕ) : SmallPrime P → ℕ := Subtype.val

def largePrimes (P N : ℕ) : LargePrime P N → ℕ := Subtype.val

instance smallPrimes_fact (P : ℕ) (s : SmallPrime P) : Fact (smallPrimes P s).Prime :=
  ⟨(mem_filter.mp s.property).2⟩

instance largePrimes_fact (P N : ℕ) (s : LargePrime P N) : Fact (largePrimes P N s).Prime :=
  ⟨(mem_filter.mp s.property).2⟩

lemma smallPrimes_lt (P : ℕ) (s : SmallPrime P) : smallPrimes P s<P := mem_range.mp (mem_filter.mp s.property).1

lemma largePrimes_ge (P N : ℕ) (s : LargePrime P N) : P≤largePrimes P N s := (mem_Icc.mp (mem_filter.mp s.property).1).1

lemma smallPrimes_injective (P : ℕ) : Function.Injective (smallPrimes P) := Subtype.val_injective

lemma actualPrime_injective (P N : ℕ) : Function.Injective (extendedPrime (smallPrimes P) (largePrimes P N)) := by
  intro i j hij
  cases i with
  | inl i => cases j with
    | inl j => exact congrArg Sum.inl (Subtype.ext hij)
    | inr j => have h1 := smallPrimes_lt P i; have h2 := largePrimes_ge P N j; change smallPrimes P i=largePrimes P N j at hij; omega
  | inr i => cases j with
    | inl j => have h1 := largePrimes_ge P N i; have h2 := smallPrimes_lt P j; change largePrimes P N i=smallPrimes P j at hij; omega
    | inr j => exact congrArg Sum.inr (Subtype.ext hij)

lemma actualPrime_cover (P N : ℕ) (r : ℕ) (hr : r.Prime) (hrN : r≤N) :
    ∃i,extendedPrime (smallPrimes P) (largePrimes P N) i=r := by
  by_cases h : r<P
  · exact ⟨Sum.inl ⟨r,mem_filter.mpr ⟨mem_range.mpr h,hr⟩⟩,rfl⟩
  · exact ⟨Sum.inr ⟨r,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hrN⟩,hr⟩⟩,rfl⟩

lemma smallQuadraticModulus_coprime {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q≠p) :
    (smallQuadraticModulus q).Coprime p := by
  have hc := (Nat.coprime_primes hq hp).mpr hne
  by_cases h2 : q=2
  · subst q
    simpa only [smallQuadraticModulus,ite_true,show 2^3=8 by norm_num] using hc.pow_left 3
  · simpa only [smallQuadraticModulus,h2,ite_false] using hc

lemma actualPrime_coprime (P N : ℕ) (j : LargePrime P N) :
    (smallModulus (smallPrimes P)).Coprime (largePrimes P N j) := by
  apply Nat.Coprime.prod_left
  intro s _
  apply smallQuadraticModulus_coprime (Fact.out : (smallPrimes P s).Prime) (Fact.out : (largePrimes P N j).Prime)
  have hs := smallPrimes_lt P s
  have hj := largePrimes_ge P N j
  omega

lemma actualSmallModulus_ge_two (P : ℕ) (hP : 3≤P) : 2 ≤ smallModulus (smallPrimes P) := by
  let s : SmallPrime P := ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩⟩
  have hd := smallModulus_dvd (smallPrimes P) s
  have he : smallQuadraticModulus (smallPrimes P s)=8 := by simp only [smallPrimes,s,smallQuadraticModulus,ite_true]
  rw [he] at hd
  have hh := Nat.le_of_dvd (smallModulus_pos (smallPrimes P)) hd
  omega

lemma actualPrime_hyp (P : ℕ) (hP : 64≤P)
    (ht : ∀{p : ℕ} [Fact p.Prime],P≤p → max tupleMassThreshold tupleConditionalThreshold≤(p:ℝ) ∧
      tupleReflectionThreshold≤(p:ℝ) ∧ tupleEta p≤1/(p:ℝ)^4) (N : ℕ) :
    SourcePrimeHyp (smallPrimes P) (largePrimes P N) N := by
  have hh (j : LargePrime P N) := ht (largePrimes_ge P N j)
  exact ⟨actualPrime_injective P N,fun j => hP.trans (largePrimes_ge P N j),fun j => (hh j).1,
    fun j => (hh j).2.1,actualPrime_coprime P N,fun j => (hh j).2.2,actualPrime_cover P N⟩

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.UniformBase. -/

namespace OAI

section

open Finset

open scoped BigOperators

namespace SquareDifference

open LiftTheory.SquareDifference

lemma positiveLaw_diagonal_pointwise {V X : Type*} [Fintype V]
    (L : ((V → X) → ℝ) →ₗ[ℝ] ℝ) (hpos : ∀F,(∀z,0≤F z) → 0≤L F)
    (hm : L (fun _ => 1)=1) (f : X → ℝ) (R : ℝ) (hf : ∀x,|f x|≤R) :
    diagonalIntegral L f≤R^(Fintype.card V) := by
  change L (fun z => ∏v,f (z v))≤_
  calc
    _ ≤ L (fun _ => R^(Fintype.card V)) := by
      apply positiveLaw_mono L hpos
      intro z
      calc
        _ ≤ |∏v,f (z v)| := le_abs_self _
        _ = ∏v,|f (z v)| := abs_prod _ _
        _ ≤ ∏_v : V,R := prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun v _ => hf (z v))
        _ = _ := by rw [prod_const,card_univ]
    _ = _ := by rw [positiveLaw_const,hm,mul_one]

lemma setFunctional_base {J : Type} [Fintype J] [DecidableEq J]
    (p : J → ℕ) [∀j,Fact (p j).Prime] (hinj : Function.Injective p)
    (hp : ∀j,tupleMassThreshold≤(p j:ℝ)) (N : ℕ) (hN : 1≤N) (A : Finset ℕ) :
    setFunctional p N (powerCutoff N sourceBeta) A≤(N:ℝ)^(2*Fintype.card TupleVertex) := by
  have hcop : Pairwise fun i j => (p i).Coprime (p j) := by
    intro i j hij
    exact ((Fact.out : (p i).Prime).coprime_iff_not_dvd.mpr
      (fun h => hij (hinj ((Nat.prime_dvd_prime_iff_eq (Fact.out : (p i).Prime) (Fact.out : (p j).Prime)).mp h))))
  have hpt (x : ResidueSpace p) : |actualTruncatedLift p N (powerCutoff N sourceBeta) (natIndicator A) x|≤(powerCutoff N sourceBeta:ℝ)^2 := by
    simpa only [mul_one] using (PairBridge.actualLift_pointwise_bound p hcop N (powerCutoff N sourceBeta) (by omega) (natIndicator A) 1 (by norm_num) (fun n _ => natIndicator_bound A n) x)
  have hh := positiveLaw_diagonal_pointwise (productTupleLaw p) (tensorLaw_nonneg (fun j => tupleLaw (p:=p j)) (fun _ => tupleLaw_nonneg))
    (productTupleLaw_probability p hp) (actualTruncatedLift p N (powerCutoff N sourceBeta) (natIndicator A))
    ((powerCutoff N sourceBeta:ℝ)^2) hpt
  apply hh.trans
  rw [←pow_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast powerCutoff_le_self N hN sourceBeta sourceBeta_le) _

lemma inverse_power_base (n T k : ℕ) (hn : 0<n) (hnT : n≤T) (a D : ℝ) (ha : 0≤a)
    (hD : (T:ℝ)^k*(T:ℝ)^a≤D) : (n:ℝ)^k≤D*(n:ℝ)^(-a) := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have h1 : (n:ℝ)^k*(n:ℝ)^a≤D := by
    apply le_trans _ hD
    exact mul_le_mul (pow_le_pow_left₀ hn0.le (by exact_mod_cast hnT) _)
      (Real.rpow_le_rpow hn0.le (by exact_mod_cast hnT) ha)
      (Real.rpow_nonneg hn0.le _) (pow_nonneg (Nat.cast_nonneg _) _)
  have hh := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn0.le (-a))
  rwa [mul_assoc,←Real.rpow_add hn0,add_neg_cancel,Real.rpow_zero,mul_one] at hh

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.UniformInduction. -/

namespace OAI

section

open Finset Filter

open scoped Topology

namespace SquareDifference

lemma induction_error_absorb (N : ℕ) (hN : 0<N) (E a σ κ D : ℝ)
    (hκ : 0≤κ) (hD : 1≤D) (he : E*(N:ℝ)^(a-σ)≤κ) :
    E*(N:ℝ)^(-σ)≤κ*(D*(N:ℝ)^(-a)) := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  calc
    _ = (E*(N:ℝ)^(a-σ))*(N:ℝ)^(-a) := by
      rw [mul_assoc,←Real.rpow_add hn]
      congr 2
      ring
    _ ≤ κ*(N:ℝ)^(-a) := mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hn.le _)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hD hκ
      rw [mul_one] at hh
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hn.le (-a))

private lemma eventual_pair_le (f g : ℕ → ℝ) (u v : ℝ)
    (hf : ∀ᶠ n in atTop, f n < u) (hg : ∀ᶠ n in atTop, g n < v) :
    ∀ᶠ n in atTop, f n ≤ u ∧ g n ≤ v := by
  filter_upwards [hf,hg] with n h₁ h₂
  exact ⟨h₁.le,h₂.le⟩

lemma uniform_functional_decay {S : Type} [Fintype S] [DecidableEq S]
    (ps : S → ℕ) [∀s,Fact (ps s).Prime] (hinj : Function.Injective ps)
    (hM : 2 ≤ smallModulus ps) :
    ∃a D : ℝ,0<a ∧ 1≤D ∧ ∀N : ℕ,1≤N →
      ∀{J : Type} [Fintype J] [DecidableEq J] (p : J → ℕ) [∀j,Fact (p j).Prime],
      SourcePrimeHyp ps p N → ∀A : Finset ℕ,A⊆range N → NatSquareFree A →
      setFunctional p N (powerCutoff N sourceBeta) A≤D*(N:ℝ)^(-a) := by
  let d := Fintype.card TupleVertex
  let M := smallModulus ps
  let ρ := goodSmallProbability ps
  let σ := sourceSigma d
  have hρ : 0<ρ := goodSmallProbability_pos ps hinj
  have hρ1 : ρ≤1 := goodSmallProbability_le_one ps
  have hσ : 0<σ := sourceSigma_pos d
  obtain ⟨a,ha,haσ,ha1,hθ⟩ := exists_induction_exponent M (by omega) ρ σ hρ hρ1 hσ
  let θ := (M:ℝ)^(2*a)*(1-3*ρ/4)
  change θ<1 at hθ
  let κ := (1-θ)/2
  have hκ : 0<κ := by dsimp [κ]; linarith
  have hgap : θ<1-κ := by dsimp [κ]; linarith
  obtain ⟨E,hE,hs⟩ := source_inductive_step ps hM
  have htf : Tendsto (fun N : ℕ => transferFactor d M N*θ) atTop (𝓝 θ) := by
    simpa only [one_mul] using (transferFactor_limit d M).mul_const θ
  have herr : Tendsto (fun N : ℕ => E*(N:ℝ)^(a-σ)) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop (sub_pos.mpr haσ)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    have he : -(σ-a)=a-σ := by ring
    simpa only [he,Function.comp_def,mul_zero] using hh.const_mul E
  have ht : ∀ᶠ N : ℕ in atTop, transferFactor d M N*θ≤1-κ ∧ E*(N:ℝ)^(a-σ)≤κ := by
    exact eventual_pair_le (fun N => transferFactor d M N*θ) (fun N => E*(N:ℝ)^(a-σ)) (1-κ) κ (htf.eventually_lt_const hgap) (herr.eventually_lt_const hκ)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hs.and (ht.and (eventually_ge_atTop 2)))
  obtain ⟨D,hDspec⟩ : ∃ D : ℝ, D = max 1 ((T:ℝ)^(2*d)*(T:ℝ)^a) := ⟨_, rfl⟩
  have hD : 1≤D := hDspec.symm ▸ le_max_left _ _
  have hD0 : 0≤D := by linarith
  refine ⟨a,D,ha,hD,?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hN J _ _ p _ hp A hA hfree
    have hN0 : 0<N := by omega
    have hinjp : Function.Injective p := fun i j hij => Sum.inr.inj (hp.injective (show extendedPrime ps p (Sum.inr i)=extendedPrime ps p (Sum.inr j) from hij))
    by_cases hnT : N≤T
    · apply (setFunctional_base p hinjp (fun j => (le_max_left _ _).trans (hp.mass j)) N hN A).trans
      exact inverse_power_base N T (2*d) hN0 hnT a D ha.le ((le_max_right _ _).trans_eq hDspec.symm)
    · have hlarge := hT N (by omega)
      have hh := hlarge.1 p hp.injective hp.lower hp.mass hp.reflection hp.coprime hp.exceptional hp.cover
        a ha.le ha1 D hD0 (fun n hn hnN A' hA' hf => ih n hnN hn p (hp.mono hnN.le) A' hA' hf)
        A hA hfree
      apply hh.trans
      have hr := induction_error_absorb N hN0 E a σ κ D hκ.le hD hlarge.2.1.2
      have hn : 0≤D*(N:ℝ)^(-a) := mul_nonneg hD0 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have hc := mul_le_mul_of_nonneg_right hlarge.2.1.1 hn
      change E*(N:ℝ)^(-σ)+transferFactor d M N*D*(N:ℝ)^(-a)*θ≤D*(N:ℝ)^(-a)
      calc
        _ = E*(N:ℝ)^(-σ)+(transferFactor d M N*θ)*(D*(N:ℝ)^(-a)) := by ring
        _ ≤ κ*(D*(N:ℝ)^(-a))+(1-κ)*(D*(N:ℝ)^(-a)) := add_le_add hr hc
        _ = _ := by ring

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.Main. -/

namespace OAI

section

open Finset

namespace SquareDifference

lemma density_root_bound (d N : ℕ) (hd : 0<d) (hN : 0<N) (δ D a : ℝ)
    (hδ : 0≤δ) (hD : 0≤D) (hh : δ^d≤D*(N:ℝ)^(-a)) :
    δ≤D^((d:ℝ)⁻¹)*(N:ℝ)^(-(a*(d:ℝ)⁻¹)) := by
  have hd0 : (0:ℝ)<d := by exact_mod_cast hd
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have he := Real.rpow_le_rpow (pow_nonneg hδ _) hh (inv_nonneg.mpr hd0.le)
  rw [←Real.rpow_natCast_mul hδ,mul_inv_cancel₀ hd0.ne',Real.rpow_one] at he
  rw [Real.mul_rpow hD (Real.rpow_nonneg hn.le _),←Real.rpow_mul hn.le] at he
  simpa only [neg_mul] using he

lemma nat_power_saving :
    ∃c C : ℝ,0<c ∧ ∀N : ℕ,1≤N → ∀A : Finset ℕ,A⊆range N → NatSquareFree A →
      (A.card:ℝ)≤C*(N:ℝ)^(1-c) := by
  obtain ⟨P,hP,hpt⟩ := exists_exceptional_threshold
  obtain ⟨a,D,ha,hD,hdec⟩ := uniform_functional_decay (smallPrimes P) (smallPrimes_injective P)
    (actualSmallModulus_ge_two P (by omega))
  let d := Fintype.card TupleVertex
  have hd : 0<d := Fintype.card_pos
  have hd0 : (0:ℝ)<d := by exact_mod_cast hd
  let c := a*(d:ℝ)⁻¹
  let C := D^((d:ℝ)⁻¹)
  refine ⟨c,C,mul_pos ha (inv_pos.mpr hd0),?_⟩
  intro N hN A hA hf
  let p := largePrimes P N
  have hp := actualPrime_hyp P hP hpt N
  have hh := hdec N hN p hp A hA hf
  have hmass (j : LargePrime P N) : max tupleMassThreshold tupleReflectionThreshold≤(p j:ℝ) :=
    max_le ((le_max_left _ _).trans (hp.mass j)) (hp.reflection j)
  have hl := setFunctional_density p hmass N (powerCutoff N sourceBeta)
    (powerCutoff_pos N (by omega) sourceBeta (by norm_num [sourceBeta])) A hA
  have hb := density_root_bound d N hd (by omega) ((A.card:ℝ)/(N:ℝ)) D a
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith) (hl.trans hh)
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hb' := mul_le_mul_of_nonneg_right hb hn.le
  rw [div_mul_cancel₀ _ hn.ne'] at hb'
  apply hb'.trans_eq
  change C*(N:ℝ)^(-c)*(N:ℝ)=C*(N:ℝ)^(1-c)
  have hr : (N:ℝ)^(-c)*(N:ℝ)=(N:ℝ)^(1-c) := by
    calc
      _ = (N:ℝ)^(-c)*(N:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hn]; congr 1; ring
  rw [mul_assoc,hr]

def natTranslate (A : Finset ℤ) : Finset ℕ := A.image (fun z => (z-1).toNat)

lemma natTranslate_sub (N : ℕ) (A : Finset ℤ) (hA : A⊆Icc 1 (N:ℤ)) : natTranslate A⊆range N := by
  intro n hn
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
  have hz' := mem_Icc.mp (hA hz)
  rw [mem_range]
  omega

lemma natTranslate_card (N : ℕ) (A : Finset ℤ) (hA : A⊆Icc 1 (N:ℤ)) : (natTranslate A).card=A.card := by
  apply card_image_iff.mpr
  intro z hz w hw he
  change (z-1).toNat=(w-1).toNat at he
  have hz' := (mem_Icc.mp (hA hz)).1
  have hw' := (mem_Icc.mp (hA hw)).1
  omega

lemma natTranslate_free (N : ℕ) (A : Finset ℤ) (hA : A⊆Icc 1 (N:ℤ)) (hf : IsSquareDifferenceFree A) :
    NatSquareFree (natTranslate A) := by
  intro a ha b hb m hm he
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
  apply hf w hw z hz m hm
  have hz' := (mem_Icc.mp (hA hz)).1
  have hw' := (mem_Icc.mp (hA hw)).1
  have he' := congrArg (fun n : ℕ => (n:ℤ)) he
  push_cast at he'
  omega

theorem power_saving :
    ∃ c C : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ,
      A ⊆ Finset.Icc 1 (N : ℤ) → IsSquareDifferenceFree A →
        (A.card : ℝ) ≤ C * (N : ℝ) ^ (1 - c) := by
  obtain ⟨c,C,hc,h⟩ := nat_power_saving
  refine ⟨c,C,hc,?_⟩
  intro N hN A hA hf
  have hh := h N hN (natTranslate A) (natTranslate_sub N A hA) (natTranslate_free N A hA hf)
  rwa [natTranslate_card N A hA] at hh

end SquareDifference

end

end OAI

