import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series04
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series17
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series24
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series26
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series27
import Mathlib.Tactic.Linarith

-- Adapted for this bundle from SuperPolyChar2.Part46kSquarefreePrimeDensity. See entry for licenses and changes.
section Part46kSquarefreePrimeDensity
namespace SuperPolyChar2.Part46k

open Polynomial Finset Filter GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part33a Part36b1a Part46e
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite28x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite28x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
theorem cutoff_error (h : K[X]) (n k : ℕ) (hn : h.natDegree< n) :
    let S := cutoffPrimes K h k
    let u := (qK K : ℝ)⁻¹
    |primeMass K n (fun P => ∀ Q∈ S, ¬Q^2∣P+h) - primeMass K n (fun P => Squarefree (P+h))| ≤
      64*u^(k+1)/(1-u) + 2*n*u^(n/4+1)/(1-u) := by
  classical
  intro S u
  let (P : K[X]) : Decidable (∀ Q∈ S, ¬Q^2∣P+h) := Classical.propDecidable _
  let I := monicIrredFinsetK K n
  let avoided := @Finset.filter (K[X]) (fun P => ∀ Q∈ S, ¬Q^2∣P+h) (fun _ => Classical.propDecidable _) I
  let sqfree := @Finset.filter (K[X]) (fun P => Squarefree (P+h)) (fun _ => Classical.propDecidable _) I
  have hs : sqfree ⊆ avoided := by
    intro P hP
    refine mem_filter.mpr ⟨(mem_filter.mp hP).1,?_⟩
    intro Q hQ hbad
    have hi := (mem_smoothPrimesK_iff.mp (mem_filter.mp hQ).1).2.1
    exact hi.not_isUnit ((mem_filter.mp hP).2 Q (by simpa [sq] using hbad))
  have cover : avoided \ sqfree ⊆ (Icc (k+1) (n/2)).biUnion (fun j =>
      (monicIrredFinsetK K j).biUnion fun Q => I.filter fun P => Q^2∣P+h) := by
    intro P hP
    obtain ⟨hA,hN⟩ := mem_sdiff.mp hP
    obtain ⟨hPI,havoid⟩ := mem_filter.mp hA
    obtain ⟨hPm,hPi,hPd⟩ := mem_monicIrredFinsetK_iff.mp hPI
    have HM : (P+h).Monic := hPm.add_of_left (degree_lt_degree (hPd ▸ hn))
    have HD : (P+h).natDegree=n := (natDegree_add_eq_left_of_natDegree_lt (hPd ▸ hn)).trans hPd
    have hsf : ¬ Squarefree (P+h) := fun hh => hN (mem_filter.mpr ⟨hPI,hh⟩)
    rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero HM.ne_zero] at hsf
    push Not at hsf
    obtain ⟨x,hx,hx2⟩ := hsf
    let Q := normalize x
    have hQ : Q.Monic := Polynomial.monic_normalize hx.ne_zero
    have hQi : Irreducible Q := (associated_normalize x).irreducible_iff.mp hx
    have hdiv : Q^2 ∣ P+h := dvd_trans (show Associated (x^2) (Q^2) from (associated_normalize x).pow_pow).symm.dvd
      (by simpa [sq] using hx2)
    have hwidth := natDegree_le_of_dvd hdiv HM.ne_zero
    rw [natDegree_pow,HD] at hwidth
    have hh : ¬Q∣h := by
      intro hd
      have qp : Q∣P := by
        have h0 := dvd_sub (dvd_trans (dvd_pow_self Q (by decide : 2≠0)) hdiv) hd
        simpa using h0
      have eq := monic_prime_dvd_prime_eq hQ hPm hQi.prime hPi.prime qp
      rw [eq,hPd] at hwidth
      omega
    have hbig : k< Q.natDegree := by
      by_contra! hsmall
      exact havoid Q (mem_filter.mpr ⟨mem_smoothPrimesK_iff.mpr ⟨hQ,hQi,hsmall⟩,hh⟩) hdiv
    exact mem_biUnion.mpr ⟨Q.natDegree,mem_Icc.mpr ⟨hbig,by omega⟩,mem_biUnion.mpr
      ⟨Q,mem_monicIrredFinsetK_iff.mpr ⟨hQ,hQi,rfl⟩,mem_filter.mpr ⟨hPI,hdiv⟩⟩⟩
  have hbound : (avoided \ sqfree).card ≤ ∑ j∈ Icc (k+1) (n/2), ∑ Q ∈ monicIrredFinsetK K j,
      (I.filter (fun P => Q^2 ∣ P+h)).card := (card_le_card cover).trans (Finset.card_biUnion_le.trans
    (sum_le_sum fun j _ => Finset.card_biUnion_le))
  have he : (avoided.card:ℝ)-(sqfree.card:ℝ) = (avoided \ sqfree).card := by
    rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
  change |(avoided.card:ℝ)/Iq K n-(sqfree.card:ℝ)/Iq K n|≤_
  rw [←sub_div,he,abs_of_nonneg (by positivity)]
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr hbound : ((avoided \ sqfree).card:ℝ) ≤
      ((∑ j∈ Icc (k+1) (n/2), ∑ Q ∈ monicIrredFinsetK K j,
        (I.filter (fun P => Q^2∣P+h)).card : ℕ):ℝ)) (Nat.cast_nonneg (Iq K n))).trans
  have H := prime_tail_total h (k+1) n (by omega)
  unfold primeMass at H
  simpa only [Nat.cast_sum,Finset.sum_div,I] using H

set_option maxHeartbeats 4000000 in
private theorem tail_at_quarter {u : ℝ} (h0 : 0≤ u) (h1 : u<1) :
    Tendsto (fun n : ℕ => 2*(n:ℝ)*u^(n/4+1)/(1-u)) atTop (nhds 0) := by
  have hidx : Tendsto (fun n : ℕ => n/4+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop (4*m)] with n hn
    omega
  have hp := (tendsto_self_mul_const_pow_of_lt_one h0 h1).comp hidx
  have hupper : Tendsto (fun n : ℕ => 8*((n/4+1:ℕ):ℝ)*u^(n/4+1)/(1-u)) atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_assoc, mul_zero, zero_div] using
      ((tendsto_const_nhds (x:= (8:ℝ))).mul hp).div_const (1-u)
  apply squeeze_zero (fun n => div_nonneg (by positivity) (by linarith)) _ hupper
  intro n
  apply div_le_div_of_nonneg_right _ (by linarith)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg h0 _)
  exact_mod_cast (by omega : 2*n ≤ 8*(n/4+1))

set_option maxHeartbeats 4000000 in
theorem squarefree_prime_density (h : K[X]) (hap : FixedPrimeAP K h) :
    Tendsto (fun n => primeMass K n (fun P => Squarefree (P+h))) atTop
      (nhds (squarefreeConstant K h)) := by
  classical
  let u := (qK K:ℝ)⁻¹
  have hu : 0≤ u := (inv_pos.mpr (qK_cast_pos (K:=K))).le
  have h1 : u<1 := (inv_lt_one₀ (qK_cast_pos (K:=K))).mpr (by linarith [qK_cast_ge_two (K:=K)])
  have early : Tendsto (fun k : ℕ => 64*u^(k+1)/(1-u)) atTop (nhds 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hu h1
    simpa only [pow_succ,mul_zero,zero_mul,zero_div] using
      ((tendsto_const_nhds (x:=(64:ℝ))).mul (hp.mul_const u)).div_const (1-u)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have small : 0 < ε/5 := by linarith
  have A := (Metric.tendsto_nhds.mp early (ε/5) small).and
    (Metric.tendsto_nhds.mp (finiteDensity_tendsto (K:=K) h) (ε/5) small)
  obtain ⟨k,hk₁,hk₂⟩ := A.exists
  have hk' : 64*u^(k+1)/(1-u)<ε/5 := by
    rw [Real.dist_eq,sub_zero] at hk₁
    exact (le_abs_self _).trans_lt hk₁
  have hf := finite_prime_euler h hap (cutoffPrimes K h k) (fun Q hQ => by
    obtain ⟨hS,hh⟩ := mem_filter.mp hQ
    obtain ⟨hm,hi,_⟩ := mem_smoothPrimesK_iff.mp hS
    exact ⟨hm,hi,hh⟩)
  have late := Metric.tendsto_nhds.mp (tail_at_quarter hu h1) (ε/5) small
  filter_upwards [Metric.tendsto_nhds.mp hf (ε/5) small,late,
    eventually_ge_atTop (h.natDegree+1)] with n hfn hlate hn
  have ht := cutoff_error h n k (by omega)
  have hcut : dist (primeMass K n fun P => Squarefree (P+h))
      (primeMass K n fun P => ∀ Q∈ cutoffPrimes K h k, ¬Q^2∣P+h) < 2*ε/5 := by
    rw [dist_comm,Real.dist_eq]
    apply ht.trans_lt
    rw [Real.dist_eq,sub_zero] at hlate
    change 64*u^(k+1)/(1-u)+2*(n:ℝ)*u^(n/4+1)/(1-u)<_
    linarith [le_abs_self (2*(n:ℝ)*u^(n/4+1)/(1-u))]
  change dist _ _ < _
  have htri := dist_triangle (primeMass K n fun P => Squarefree (P+h))
    (primeMass K n fun P => ∀ Q∈ cutoffPrimes K h k, ¬Q^2∣P+h) (squarefreeConstant K h)
  have htri' := dist_triangle
    (primeMass K n fun P => ∀ Q∈ cutoffPrimes K h k, ¬Q^2∣P+h)
    (finiteDensity K h k) (squarefreeConstant K h)
  change dist _ (finiteDensity K h k) < _ at hfn
  linarith

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem local_small {Q : K[X]} (hir : Irreducible Q) :
    localBad K Q ≤ 2/((qK K:ℝ)^Q.natDegree)^2 ∧ localBad K Q < 1 := by
  let z := (qK K:ℝ)^Q.natDegree
  have hq : 2 ≤ (qK K:ℝ) := by exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hz : 2≤ z := hq.trans (by
    have h := pow_le_pow_right₀ (by linarith : 1 ≤ (qK K:ℝ)) hir.natDegree_pos
    simpa [z] using h)
  have hp : 0< z*(z-1) := mul_pos (by linarith) (by linarith)
  change (z*(z-1))⁻¹ ≤ 2/z^2 ∧ (z*(z-1))⁻¹<1
  constructor
  · rw [←one_div,div_le_div_iff₀ hp (sq_pos_of_pos (by linarith))]
    nlinarith [mul_nonneg (show 0≤ z by linarith) (show 0≤ z-2 by linarith)]
  · apply (inv_lt_one₀ hp).mpr
    nlinarith [mul_nonneg (show 0≤ z-1 by linarith) (show 0≤ z-2 by linarith)]

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem local_degree_sum (j : ℕ) :
    ∑ Q ∈ monicIrredFinsetK K j, localBad K Q ≤ 2*((qK K:ℝ)⁻¹)^j := by
  have hp := pow_pos (show 0<(qK K:ℝ) by exact_mod_cast (Fintype.card_pos (α:=K))) j
  calc
    _ ≤ ∑ _Q ∈ monicIrredFinsetK K j, 2/((qK K:ℝ)^j)^2 := by
      apply sum_le_sum
      intro Q hQ
      obtain ⟨_,hi,hd⟩ := mem_monicIrredFinsetK_iff.mp hQ
      simpa only [hd] using (local_small hi).1
    _ ≤ (qK K:ℝ)^j*(2/((qK K:ℝ)^j)^2) := by
      rw [sum_const,nsmul_eq_mul];gcongr
      exact_mod_cast prime_card_le_pow (K:=K) j
    _ = _ := by rw [inv_pow];field_simp

set_option maxHeartbeats 4000000 in
private theorem one_sub_sum_le_product {α : Type*} (s : Finset α) (v : α → ℝ)
    (hv : ∀ a∈ s, 0≤ v a ∧ v a≤1) : 1-(∑ a∈ s,v a) ≤ ∏ a∈ s,(1-v a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [sum_insert ha,prod_insert ha]
    have h0 := hv a (mem_insert_self _ _)
    have hmem (i) (hi : i∈ t) := hv i (mem_insert_of_mem hi)
    have hsum := Finset.sum_nonneg (fun i hi => (hmem i hi).1)
    have hh := mul_le_mul_of_nonneg_left (ih hmem) (sub_nonneg.mpr h0.2)
    nlinarith [mul_nonneg h0.1 hsum]

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem squarefreeConstant_pos (h : K[X]) : 0 < squarefreeConstant K h := by
  classical
  let T := cutoffPrimes K h 3
  have good (n : ℕ) (Q : K[X]) (hq : Q∈ cutoffPrimes K h n) := (mem_smoothPrimesK_iff.mp (mem_filter.mp hq).1)
  have hprod : 0< finiteDensity K h 3 :=
    Finset.prod_pos fun Q hQ => sub_pos.mpr (local_small (good 3 Q hQ).2.1).2
  have hq : 2≤(qK K:ℝ) := by exact_mod_cast (Fintype.one_lt_card (α:=K))
  let u := (qK K:ℝ)⁻¹
  have hu : 0≤ u := (inv_pos.mpr (by linarith : 0<(qK K:ℝ))).le
  have hh : u≤1/2 := by
    change ((qK K:ℝ))⁻¹ ≤ 1/2
    rw [←one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq
  have mono {i j : ℕ} (hle : i≤ j) : cutoffPrimes K h i ⊆ cutoffPrimes K h j := by
    intro Q hQ
    obtain ⟨hm,hi,hd⟩ := good i Q hQ
    exact mem_filter.mpr ⟨mem_smoothPrimesK_iff.mpr ⟨hm,hi,hd.trans hle⟩,(mem_filter.mp hQ).2⟩
  have lb (k : ℕ) : finiteDensity K h 3 / 2 ≤ finiteDensity K h k := by
    by_cases hk : k<3
    · have le : finiteDensity K h 3 ≤ finiteDensity K h k :=
        prod_le_prod_of_subset_of_le_one₀ (mono hk.le)
          (fun Q hQ => sub_nonneg.mpr (local_range (good 3 Q hQ).2.1).2)
          (fun Q hQ _ => by linarith [(local_range (good 3 Q hQ).2.1).1])
      linarith
    let S := cutoffPrimes K h k
    let A := S \ T
    have hS := mono (i:=3) (by omega : 3≤ k)
    have tail : ∑ Q∈ A,localBad K Q ≤ 1/2 := by
      have hc : A ⊆ (Icc 4 k).biUnion (monicIrredFinsetK K) := by
        intro Q hQ
        obtain ⟨hsk,hst⟩ := mem_sdiff.mp hQ
        obtain ⟨hm,hi,hd⟩ := good k Q hsk
        have hlow : 4 ≤ Q.natDegree := by
          by_contra! hh
          exact hst (mem_filter.mpr ⟨mem_smoothPrimesK_iff.mpr ⟨hm,hi,by omega⟩,(mem_filter.mp hsk).2⟩)
        exact mem_biUnion.mpr ⟨Q.natDegree,mem_Icc.mpr ⟨hlow,hd⟩,mem_monicIrredFinsetK_iff.mpr ⟨hm,hi,rfl⟩⟩
      have hpos (Q : K[X]) (hq : Q ∈ (Icc 4 k).biUnion (monicIrredFinsetK K)) : 0≤ localBad K Q := by
        obtain ⟨j,_,hQ⟩ := mem_biUnion.mp hq
        exact (local_range (mem_monicIrredFinsetK_iff.mp hQ).2.1).1
      apply (sum_le_sum_of_subset_of_nonneg hc (fun Q hQ _ => hpos Q hQ)).trans
      rw [sum_biUnion]
      · apply (sum_le_sum (fun j _ => local_degree_sum (K:=K) j)).trans
        rw [←mul_sum]
        have bound := geom_tail hu (by linarith : u<1) 4 k
        change 2*(∑ i ∈ Icc 4 k,u^i) ≤ _
        apply (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ)≤2)).trans
        have hp := pow_le_pow_left₀ hu hh 4
        rw [mul_div_assoc',div_le_iff₀ (by linarith)]
        norm_num at hp;linarith
      · intro a ha b hb hab
        apply Finset.disjoint_left.mpr
        intro Q hQa hQb
        exact hab ((mem_monicIrredFinsetK_iff.mp hQa).2.2.symm.trans (mem_monicIrredFinsetK_iff.mp hQb).2.2)
    have hprodA := one_sub_sum_le_product A (localBad K) (fun Q hQ => local_range (good k Q (mem_sdiff.mp hQ).1).2.1)
    have he : finiteDensity K h k = (∏ Q∈ A,(1-localBad K Q))*finiteDensity K h 3 := by
      exact (Finset.prod_sdiff hS).symm
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_right (show 1/2≤∏ Q∈ A,(1-localBad K Q) by linarith) hprod.le]
  exact lt_of_lt_of_le (half_pos hprod) (le_ciInf lb)

end SuperPolyChar2.Part46k

end Part46kSquarefreePrimeDensity

-- Adapted for this bundle from SuperPolyChar2.Part48e2DivisorMoment. See entry for licenses and changes.
section Part48e2DivisorMoment
namespace SuperPolyChar2.Part48e
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part29b Part36b1b
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance localFinite28x2 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
private abbrev PairRows (K : Type*) [Field K] [Fintype K] (B : ℕ) :=
  (F : MonicDegK K B) × ((monicDivisorsK F.1) × (monicDivisorsK F.1))

set_option maxHeartbeats 4000000 in
private theorem split_pair (B : ℕ) (w : PairRows K B) :
    ∃ g u v t : K[X], g.Monic ∧ u.Monic ∧ v.Monic ∧ t.Monic ∧
    w.2.1.1=g*u ∧ w.2.2.1=g*v ∧ w.1.1=g*u*v*t := by
  classical
  obtain ⟨fd,x,y⟩ := w
  obtain ⟨xm,z,hF⟩ := (mem_monicDivisorsK fd.2.1.ne_zero).mp x.2
  obtain ⟨ym,b,hG⟩ := (mem_monicDivisorsK fd.2.1.ne_zero).mp y.2
  let g := monicGcdK x.1 y.1
  let u := x.1 /ₘ g
  let v := y.1 /ₘ g
  obtain ⟨gm,um,xg,yg,cop⟩ := Part36b2a.coprime_quotient_by_monicGcdK (b:=y.1) xm
  have vm : v.Monic := Monic.of_mul_monic_left gm (yg ▸ ym)
  have eq : g*(u*z)=g*(v*b) := by
    dsimp only [g,u,v]
    rw [←mul_assoc,←mul_assoc,←xg,←yg,←hF,←hG]
  have dv : v ∣ u*z := ⟨b,mul_left_cancel₀ gm.ne_zero eq⟩
  obtain ⟨t,zt⟩ := cop.symm.dvd_of_dvd_mul_left dv
  have zm : z.Monic := Monic.of_mul_monic_left xm (hF ▸ fd.2.1)
  have tm := Monic.of_mul_monic_left vm (zt ▸ zm)
  refine ⟨g,u,v,t,gm,um,vm,tm,xg,yg,?_⟩
  change fd.1 = g*u*v*t
  calc fd.1 = x.1*z := hF
       _ = (g*u)*(v*t) := congrArg₂ (·*·) xg zt
       _ = _ := by ring

set_option maxHeartbeats 4000000 in
private abbrev DegreeBox (B : ℕ) := Fin (B+1) × Fin (B+1) × Fin (B+1)

set_option maxHeartbeats 4000000 in
private abbrev FactorLayer (K : Type*) [Field K] (B : ℕ) (i : DegreeBox B) :=
  MonicDegK K i.1.val × MonicDegK K i.2.1.val × MonicDegK K i.2.2.val ×
    MonicDegK K (B - (i.1.val+i.2.1.val+i.2.2.val))

set_option maxHeartbeats 4000000 in
private noncomputable def factors (B : ℕ) (w : PairRows K B) :
    (i : DegreeBox B) × FactorLayer K B i := by
  classical
  choose g u v t hm hu hv ht hx hy hF using split_pair (K:=K) B
  have deg := w.1.2.2
  rw [hF,(((hm w).mul (hu w)).mul (hv w)).natDegree_mul (ht w),
    ((hm w).mul (hu w)).natDegree_mul (hv w),(hm w).natDegree_mul (hu w)] at deg
  let i : DegreeBox B := (⟨(g w).natDegree,by omega⟩,⟨(u w).natDegree,by omega⟩,
    ⟨(v w).natDegree,by omega⟩)
  exact ⟨i,⟨g w,hm w,rfl⟩,⟨u w,hu w,rfl⟩,⟨v w,hv w,rfl⟩,⟨t w,ht w,by dsimp [i];omega⟩⟩

set_option maxHeartbeats 4000000 in
private noncomputable def decoded {B : ℕ} (q : (i : DegreeBox B) × FactorLayer K B i) : K[X] × K[X] × K[X] :=
  (q.2.1.1*q.2.2.1.1*q.2.2.2.1.1*q.2.2.2.2.1,
   q.2.1.1*q.2.2.1.1, q.2.1.1*q.2.2.2.1.1)

set_option maxHeartbeats 4000000 in
private theorem factors_decode (B : ℕ) (w : PairRows K B) :
    decoded (factors B w)=(w.1.1,w.2.1.1,w.2.2.1) := by
  classical
  dsimp only [decoded,factors]
  exact Prod.ext (split_pair B w).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.symm
    (Prod.ext (split_pair B w).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.1.symm
      (split_pair B w).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1.symm)

set_option maxHeartbeats 4000000 in
private theorem factors_injective (B : ℕ) : Function.Injective (factors (K:=K) B) := by
  intro x y eq
  have he := congrArg decoded eq
  rw [factors_decode,factors_decode] at he
  obtain ⟨⟨F,hm⟩,⟨a,ha⟩,⟨b,hb⟩⟩ := x
  obtain ⟨⟨G,gm⟩,⟨c,hc⟩,⟨d,hd⟩⟩ := y
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  rfl

set_option maxHeartbeats 4000000 in
private abbrev Fitted (B : ℕ) := {i : DegreeBox B // i.1.val+i.2.1.val+i.2.2.val ≤ B}

set_option maxHeartbeats 4000000 in
private theorem factors_fit (B : ℕ) (w : PairRows K B) :
    let i := (factors B w).1
    i.1.val+i.2.1.val+i.2.2.val ≤ B := by
  let x := (factors B w).2
  have hF := congrArg Prod.fst (factors_decode B w)
  change x.1.1*x.2.1.1*x.2.2.1.1*x.2.2.2.1=w.1.1 at hF
  have deg := congrArg Polynomial.natDegree hF
  rw [((x.1.2.1.mul x.2.1.2.1).mul x.2.2.1.2.1).natDegree_mul x.2.2.2.2.1,
    (x.1.2.1.mul x.2.1.2.1).natDegree_mul x.2.2.1.2.1,x.1.2.1.natDegree_mul x.2.1.2.1,
    x.1.2.2,x.2.1.2.2,x.2.2.1.2.2,w.1.2.2] at deg
  dsimp only
  omega

set_option maxHeartbeats 4000000 in
private noncomputable def fittedFactors (B : ℕ) (w : PairRows K B) :
    (i : Fitted B) × FactorLayer K B i.val :=
  ⟨⟨(factors B w).1,factors_fit B w⟩,(factors B w).2⟩

set_option maxHeartbeats 4000000 in
theorem divisor_second_moment (B : ℕ) :
    (∑ b : MonicDegK K B, ((monicDivisorsK b.1).card:ℝ)^2) ≤
      ((B+1:ℕ):ℝ)^3*(qK K:ℝ)^B := by
  classical
  let _ : Fintype (PairRows K B) := inferInstanceAs (Fintype (Sigma _))
  have inj : Function.Injective (fittedFactors (K:=K) B) := by
    intro w y he
    apply factors_injective B
    exact congrArg (fun z : (i : Fitted B) × FactorLayer K B i.val =>
      (⟨z.1.val,z.2⟩ : (i : DegreeBox B) × FactorLayer K B i)) he
  have H := Fintype.card_le_of_injective _ inj
  have left : Fintype.card (PairRows K B) = ∑ b : MonicDegK K B, (monicDivisorsK b.1).card^2 := by
    simp [PairRows,Fintype.card_sigma,Fintype.card_prod,pow_two]
  have layer (i : Fitted B) : Fintype.card (FactorLayer K B i.val) = qK K^B := by
    simp only [FactorLayer,Fintype.card_prod,card_monicDegK,←pow_add]
    congr 1
    have fit := i.2
    omega
  rw [left,Fintype.card_sigma] at H
  simp only [layer,sum_const,card_univ,nsmul_eq_mul] at H
  have box : Fintype.card (Fitted B) ≤ (B+1)^3 := by
    apply (Fintype.card_subtype_le _).trans
    simp [DegreeBox,pow_succ,mul_assoc]
  exact_mod_cast H.trans (Nat.mul_le_mul_right _ box)

end SuperPolyChar2.Part48e

end Part48e2DivisorMoment

-- Adapted for this bundle from SuperPolyChar2.Part63DivisorMoments. See entry for licenses and changes.
section Part63DivisorMoments
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part36b1b
open scoped Classical
noncomputable section
noncomputable local instance localFinite28x3 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


variable (K : Type*) [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
private def divisorMomentPair (n : ℕ) :
    (Σ i : Fin (n+1), MonicDegK K i.val × MonicDegK K (n-i.val)) ≃
      (Σ F : MonicDegK K n, ↥(monicDivisorsK F.val)) := by
  let g : (Σ i : Fin (n+1), MonicDegK K i.val × MonicDegK K (n-i.val)) →
      (Σ F : MonicDegK K n, ↥(monicDivisorsK F.val)) := fun x => by
    let A := x.2.1
    let B := x.2.2
    have hm := A.property.1.mul B.property.1
    have hd : (A.val*B.val).natDegree = n := by
      rw [A.property.1.natDegree_mul B.property.1, A.property.2, B.property.2]
      exact Nat.add_sub_of_le (Nat.lt_succ_iff.mp x.1.isLt)
    exact ⟨⟨A.val*B.val,hm,hd⟩,⟨A.val,(mem_monicDivisorsK hm.ne_zero).mpr
      ⟨A.property.1,dvd_mul_right _ _⟩⟩⟩
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · rintro ⟨i,A,B⟩ ⟨j,C,D⟩ he
    have hac : A.val = C.val := congrArg
      (fun x : (Σ F : MonicDegK K n, ↥(monicDivisorsK F.val)) => x.2.val) he
    have heq : A.val*B.val = C.val*D.val := congrArg
      (fun x : (Σ F : MonicDegK K n, ↥(monicDivisorsK F.val)) => x.1.val) he
    have hij : i = j := Fin.ext (A.property.2.symm.trans
      ((congrArg natDegree hac).trans C.property.2))
    subst j
    obtain rfl : A = C := Subtype.ext hac
    obtain rfl : B = D := Subtype.ext (mul_left_cancel₀ A.property.1.ne_zero heq)
    rfl
  · rintro ⟨⟨F,hF,hd⟩,⟨A,hA⟩⟩
    obtain ⟨hm,⟨B,rfl⟩⟩ := (mem_monicDivisorsK hF.ne_zero).mp hA
    have hB := Monic.of_mul_monic_left hm hF
    rw [hm.natDegree_mul hB] at hd
    refine ⟨⟨⟨A.natDegree,by omega⟩,⟨A,hm,rfl⟩,⟨B,hB,?_⟩⟩,rfl⟩
    change B.natDegree = n-A.natDegree
    omega

set_option maxHeartbeats 4000000 in
theorem divisor_pair_reindex {W : Type*} [AddCommMonoid W] (n : ℕ) (w : K[X] → K[X] → W) :
    (∑ F : MonicDegK K n, ∑ A ∈ monicDivisorsK F.val, w F.val A) =
      ∑ i : Fin (n+1), ∑ A : MonicDegK K i.val, ∑ B : MonicDegK K (n-i.val),
        w (A.val*B.val) A.val := by
  have he := (divisorMomentPair K n).sum_comp
    (fun x : (Σ F : MonicDegK K n, ↥(monicDivisorsK F.val)) => w x.1.val x.2.val)
  symm
  rw [Fintype.sum_sigma, Fintype.sum_sigma] at he
  simp_rw [Fintype.sum_prod_type] at he
  refine he.trans ?_
  apply sum_congr rfl
  intro F _
  exact sum_coe_sort _ _

set_option maxHeartbeats 4000000 in
theorem divisor_moment_card_le (a n : ℕ) :
    (∑ F : MonicDegK K n, (monicDivisorsK F.val).card^a) ≤
      (n+1)^(2^a-1) * qK K^n := by
  induction a generalizing n with
  | zero =>
    simp only [pow_zero, sum_const, card_univ, card_monicDegK, smul_eq_mul, mul_one,
      Nat.sub_self, one_mul, le_refl]
  | succ a ih =>
    have hr : (∑ F : MonicDegK K n, (monicDivisorsK F.val).card^(a+1)) =
        ∑ i : Fin (n+1), ∑ A : MonicDegK K i.val, ∑ B : MonicDegK K (n-i.val),
          (monicDivisorsK (A.val*B.val)).card^a := by
      simpa only [sum_const, smul_eq_mul, pow_succ'] using
        divisor_pair_reindex K n (fun F _ => (monicDivisorsK F).card^a)
    let u := 2^a-1
    have h (i : Fin (n+1)) :
        (∑ A : MonicDegK K i.val, ∑ B : MonicDegK K (n-i.val),
          (monicDivisorsK (A.val*B.val)).card^a) ≤
            (n+1)^(u+u)*qK K^n := by
      calc
        _ ≤ (∑ A : MonicDegK K i.val, (monicDivisorsK A.val).card^a) *
            ∑ B : MonicDegK K (n-i.val), (monicDivisorsK B.val).card^a := by
              rw [sum_mul_sum]
              apply sum_le_sum
              intro A _
              apply sum_le_sum
              intro B _
              rw [← mul_pow]
              exact Nat.pow_le_pow_left (divisor_card_mul_le A.property.1 B.property.1) _
        _ ≤ ((n+1)^u * qK K^i.val) * ((n+1)^u * qK K^(n-i.val)) := by
              exact Nat.mul_le_mul ((ih i.val).trans (Nat.mul_le_mul_right _
                (Nat.pow_le_pow_left (by omega) _))) ((ih (n-i.val)).trans
                  (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)))
        _ = _ := by
              rw [mul_mul_mul_comm, ← pow_add, ← pow_add, Nat.add_sub_of_le (by omega : i.val ≤ n)]
    rw [hr]
    refine (sum_le_sum (s := univ) fun i _ => h i).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc, ← pow_succ']
    congr 2
    dsimp [u]
    have hp : 0 < (2:ℕ)^a := by positivity
    rw [pow_succ]
    omega

set_option maxHeartbeats 4000000 in
theorem divisor_moment_real_le (a n : ℕ) :
    (∑ F : MonicDegK K n, ((monicDivisorsK F.val).card:ℝ)^a) ≤
      ((n:ℝ)+1)^(2^a-1) * (qK K:ℝ)^n := by
  exact_mod_cast divisor_moment_card_le K a n

set_option maxHeartbeats 4000000 in
theorem divisor_product_sum_le (d a : ℕ) (w : K[X] → ℝ) (hw : ∀ F, 0 ≤ w F) :
    (∑ D : MonicDegK K d, ∑ A : MonicDegK K a, w (D.val*A.val)) ≤
      ∑ F : MonicDegK K (d+a), (monicDivisorsK F.val).card * w F.val := by
  have he := divisor_pair_reindex K (d+a) (fun F _ => w F)
  simp only [sum_const,nsmul_eq_mul] at he
  rw [he]
  let b := fun i : Fin (d+a+1) =>
    ∑ D : MonicDegK K i.val, ∑ A : MonicDegK K (d+a-i.val), w (D.val*A.val)
  let i : Fin (d+a+1) := ⟨d,by omega⟩
  have hsingle := single_le_sum (s := univ) (f := b)
    (fun _ _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => hw _))) (mem_univ i)
  refine le_trans (le_of_eq ?_) hsingle
  dsimp [b,i]
  rw [show d+a-d=a by omega]

variable {K} [CharP K 2] {h : K[X]}

set_option maxHeartbeats 4000000 in
theorem divisor_shifted_product_moment (d a c : ℕ)
    (hh : h.degree < ((d+a : ℕ) : WithBot ℕ)) :
    (∑ D : MonicDegK K d, ∑ A : MonicDegK K a,
        (((monicDivisorsK (D.val*A.val)).card:ℝ) *
          ((monicDivisorsK (D.val*A.val+h)).card:ℝ))^c) ≤
        ((↑(d+a:ℕ):ℝ)+1)^(2^((c+1)*2)-1) * (qK K:ℝ)^(d+a) := by
  let T := fun X : K[X] => ((monicDivisorsK X).card:ℝ)
  let w := fun X : K[X] => (T X*T (X+h))^c
  refine (divisor_product_sum_le K d a w (by intro F; unfold w T; positivity)).trans ?_
  have hpoint (F : MonicDegK K (d+a)) :
      2 * (T F.val * w F.val) ≤ T F.val^((c+1)*2) + T (F.val+h)^((c+1)*2) := by
    have hlt : h.degree < F.val.degree := by
      rw [degree_eq_natDegree F.property.1.ne_zero, F.property.2]
      exact hh
    have hf := (F.property.1.add_of_left hlt).ne_zero
    have hpos : 1 ≤ T (F.val+h) := by
      have hn : 0 < (monicDivisorsK (F.val+h)).card :=
        card_pos.mpr ⟨1,(mem_monicDivisorsK hf).mpr ⟨monic_one,one_dvd _⟩⟩
      unfold T
      exact_mod_cast (show 1 ≤ (monicDivisorsK (F.val+h)).card from hn)
    have ht : T F.val * w F.val ≤ T F.val^(c+1)*T (F.val+h)^(c+1) := by
      rw [← mul_pow,pow_succ]
      calc
        _ = (T F.val*T (F.val+h))^c * T F.val := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (by unfold T; positivity) hpos) (by unfold T; positivity)
    rw [pow_mul,pow_mul]
    nlinarith only [ht,sq_nonneg (T F.val^(c+1)-T (F.val+h)^(c+1))]
  have hsum := sum_le_sum (s := univ) (fun F _ => hpoint F)
  rw [← mul_sum,sum_add_distrib] at hsum
  have hshift : (∑ F : MonicDegK K (d+a), T (F.val+h)^((c+1)*2)) =
      ∑ F : MonicDegK K (d+a), T F.val^((c+1)*2) :=
    Equiv.sum_comp (monicMovingShift hh) (fun F => T F.val^((c+1)*2))
  rw [hshift, ← two_mul] at hsum
  exact (le_of_mul_le_mul_left hsum (by norm_num : (0:ℝ) < 2)).trans
    (divisor_moment_real_le K _ _)

end
end SuperPolyChar2.Part63

end Part63DivisorMoments

-- Adapted for this bundle from SuperPolyChar2.Part63CompactAxisSquareTail. See entry for licenses and changes.
section Part63CompactAxisSquareTail
namespace SuperPolyChar2.Part63

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part36b1b
open scoped Classical
noncomputable section
noncomputable local instance localFinite28x4 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
def compactDivisorMass (f : K[X]) : ℝ := (monicDivisorsK f).card

set_option maxHeartbeats 4000000 in
theorem compactDivisorMass_nonneg (f : K[X]) : 0 ≤ compactDivisorMass f := by
  unfold compactDivisorMass
  positivity

set_option maxHeartbeats 4000000 in
theorem compactDivisorMass_one_le {f : K[X]} (hf : f ≠ 0) : 1 ≤ compactDivisorMass f := by
  have hpos : 0 < (monicDivisorsK f).card :=
    card_pos.mpr ⟨1,(mem_monicDivisorsK hf).mpr ⟨monic_one,one_dvd _⟩⟩
  unfold compactDivisorMass
  exact_mod_cast (show 1 ≤ (monicDivisorsK f).card from hpos)

set_option maxHeartbeats 4000000 in
theorem compactDivisorMass_mono {f g : K[X]} (hfg : f ∣ g) (hg : g ≠ 0) :
    compactDivisorMass f ≤ compactDivisorMass g := by
  have hf : f ≠ 0 := ne_zero_of_dvd_ne_zero hg hfg
  have hsub : monicDivisorsK f ⊆ monicDivisorsK g := by
    intro d hd
    obtain ⟨hm,hdvd⟩ := (mem_monicDivisorsK hf).mp hd
    exact (mem_monicDivisorsK hg).mpr ⟨hm,hdvd.trans hfg⟩
  exact Nat.cast_le.mpr (card_le_card hsub)

set_option maxHeartbeats 4000000 in
theorem compact_quotient_divisors {Y M : K[X]} (hY : Y ≠ 0)
    (hM : M ∈ monicDivisorsK Y) : monicDivisorsK (Y /ₘ M) ⊆ monicDivisorsK Y := by
  obtain ⟨hm,⟨F,hF⟩⟩ := (mem_monicDivisorsK hY).mp hM
  rw [hF,mul_divByMonic_cancel_left _ hm]
  have h0 : M * F ≠ 0 := hF ▸ hY
  intro E hE
  obtain ⟨he,hdvd⟩ := (mem_monicDivisorsK (right_ne_zero_of_mul h0)).mp hE
  exact (mem_monicDivisorsK h0).mpr ⟨he,dvd_mul_of_dvd_right hdvd _⟩

set_option maxHeartbeats 4000000 in
theorem compact_axis_inner_weight_le {D A Y : K[X]} (hX : D*A ≠ 0) (hY : Y ≠ 0)
    (C : ℕ) (S : Finset K[X]) (T : K[X] → Finset K[X]) (w : K[X] → K[X] → ℂ)
    (hS : S ⊆ monicDivisorsK Y)
    (hT : ∀ M ∈ S, T M ⊆ monicDivisorsK (Y /ₘ M))
    (hw : ∀ M ∈ S, ∀ E ∈ T M, ‖w M E‖ ≤
      compactDivisorMass D ^ C * compactDivisorMass A ^ C *
        (compactDivisorMass M ^ C * compactDivisorMass E ^ C)) :
    ‖∑ M ∈ S, ∑ E ∈ T M, w M E‖ ≤
      (compactDivisorMass (D*A)*compactDivisorMass Y)^(2*C+2) := by
  let X := D*A
  let R := compactDivisorMass X * compactDivisorMass Y
  have hX1 : 1 ≤ compactDivisorMass X := compactDivisorMass_one_le hX
  have hY1 : 1 ≤ compactDivisorMass Y := compactDivisorMass_one_le hY
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hX1 hY1
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hYr : compactDivisorMass Y ≤ R :=
    le_mul_of_one_le_left (compactDivisorMass_nonneg _) hX1
  have hTY (M) (hM : M ∈ S) : T M ⊆ monicDivisorsK Y :=
    (hT M hM).trans (compact_quotient_divisors hY (hS hM))
  have hc (M) (hM : M ∈ S) (E) (hE : E ∈ T M) : ‖w M E‖ ≤ R^(2*C) := by
    have h : ∀ {f g : K[X]}, f ∣ g → g ≠ 0 →
        compactDivisorMass f ^ C ≤ compactDivisorMass g ^ C :=
      fun hfg hg => pow_le_pow_left₀ (compactDivisorMass_nonneg _)
        (compactDivisorMass_mono hfg hg) _
    refine (hw M hM E hE).trans ?_
    have hp := mul_le_mul
      (h (dvd_mul_right D A) hX) (h (dvd_mul_left A D) hX)
      (pow_nonneg (compactDivisorMass_nonneg _) _) (pow_nonneg (compactDivisorMass_nonneg _) _)
    have hq := mul_le_mul
      (h ((mem_monicDivisorsK hY).mp (hS hM)).2 hY)
      (h ((mem_monicDivisorsK hY).mp (hTY M hM hE)).2 hY)
      (pow_nonneg (compactDivisorMass_nonneg _) _) (pow_nonneg (compactDivisorMass_nonneg _) _)
    refine (mul_le_mul hp hq
      (mul_nonneg (pow_nonneg (compactDivisorMass_nonneg _) _)
        (pow_nonneg (compactDivisorMass_nonneg _) _))
      (mul_nonneg (pow_nonneg (compactDivisorMass_nonneg _) _)
        (pow_nonneg (compactDivisorMass_nonneg _) _))).trans_eq ?_
    unfold R X
    rw [two_mul,pow_add,mul_pow,mul_mul_mul_comm]
  have htag (M) (hM : M ∈ S) : ‖∑ E ∈ T M, w M E‖ ≤ R * R^(2*C) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (hc M hM)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (card_le_card (hTY M hM))).trans hYr) (pow_nonneg hR0 _)
  refine (norm_sum_le _ _).trans ((sum_le_sum htag).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_le_card hS)).trans hYr)
    (mul_nonneg hR0 (pow_nonneg hR0 _))).trans_eq ?_
  change R * (R * R^(2*C)) = R^(2*C+2)
  rw [pow_add,sq,← mul_assoc,mul_comm]

set_option maxHeartbeats 4000000 in
def compactAxisMassExponent (c : ℕ) : ℕ := 2^((c*2+1)*2)-1

variable [CharP K 2] {h : K[X]} {d a : ℕ}

set_option maxHeartbeats 4000000 in
theorem compact_axis_weight_second_moment (c : ℕ)
    (hh : h.degree < ((d+a:ℕ) : WithBot ℕ))
    (w : MonicDegK K d → MonicDegK K a → ℂ)
    (hw : ∀ D A, ‖w D A‖ ≤
      (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    (∑ D, ∑ A, ‖w D A‖^2) ≤
      ((↑(d+a:ℕ):ℝ)+1)^compactAxisMassExponent c * (qK K:ℝ)^(d+a) := by
  refine le_trans ?_ (divisor_shifted_product_moment d a (c*2) hh)
  refine sum_le_sum fun D _ => sum_le_sum fun A _ => ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (hw D A) 2

set_option maxHeartbeats 4000000 in
theorem compact_axis_bad_square_weighted (t c : ℕ)
    (hh : h.degree < ((d+a:ℕ) : WithBot ℕ))
    (w : MonicDegK K d → MonicDegK K a → ℂ)
    (hw : ∀ D A, ‖w D A‖ ≤
      (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    ‖∑ D ∈ compactAxisBadSquare K d t, ∑ A, w D A‖^2 * (qK K:ℝ)^t ≤
      ((↑(d+a:ℕ):ℝ)+1)^(compactAxisMassExponent c + 1) * ((qK K:ℝ)^(d+a))^2 := by
  have hdeg : (d:ℝ)+1 ≤ (↑(d+a:ℕ):ℝ)+1 := by push_cast; linarith
  refine (compact_axis_bad_square_cauchy d a t w).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hdeg (by positivity))
    (compact_axis_weight_second_moment c hh w hw)
      (by positivity) (by positivity)).trans_eq ?_
  rw [pow_succ',sq,mul_mul_mul_comm]

set_option maxHeartbeats 4000000 in
theorem compact_axis_clog_square_absorb {q n p : ℕ} (hq : 2 ≤ q)
    (hn : 2^(2*p+1) ≤ n) :
    (n+1)^p ≤ q^(Nat.clog 2 n)^2 := by
  let u := Nat.clog 2 n
  have hu : 2*p+1 ≤ u :=
    (Nat.le_log_of_pow_le (by decide : 1 < 2) hn).trans (Nat.log_le_clog _ _)
  have hpow : n+1 ≤ 2^(u+1) := by
    have hn' : n ≤ 2^u := Nat.le_pow_clog (by decide : 1 < 2) n
    have hp : 0 < 2^u := by positivity
    rw [pow_succ]
    omega
  have he : (u+1)*p ≤ u^2 := calc
    _ ≤ (2*u)*p := Nat.mul_le_mul_right p (by omega)
    _ = u*(2*p) := by ring
    _ ≤ u*u := Nat.mul_le_mul_left u (by omega)
    _ = _ := (sq u).symm
  refine (Nat.pow_le_pow_left hpow _).trans ?_
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans
    (Nat.pow_le_pow_left hq _)

set_option maxHeartbeats 4000000 in
theorem compact_axis_bad_square_power (B c : ℕ)
    (hh : h.degree < ((d+a:ℕ) : WithBot ℕ))
    (hn : 2^(2*(compactAxisMassExponent c + 1 + B*2)+1) ≤ d+a)
    (w : MonicDegK K d → MonicDegK K a → ℂ)
    (hw : ∀ D A, ‖w D A‖ ≤
      (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    ‖∑ D ∈ compactAxisBadSquare K d ((Nat.clog 2 (d+a))^2), ∑ A, w D A‖ *
        (↑(d+a:ℕ):ℝ)^B ≤ (qK K:ℝ)^(d+a) := by
  let n := d+a
  let E := compactAxisMassExponent c + 1
  let t := (Nat.clog 2 n)^2
  let z := ‖∑ D ∈ compactAxisBadSquare K d t, ∑ A, w D A‖
  let Q := (qK K:ℝ)
  have hQ : 0 < Q := by
    unfold Q
    exact_mod_cast (show 0 < qK K from Fintype.card_pos)
  have hp : ((n:ℝ)+1)^E * ((n:ℝ)^B)^2 ≤ Q^t := by
    rw [← pow_mul]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) (le_add_of_nonneg_right zero_le_one) _) (by positivity)).trans ?_
    rw [← pow_add]
    unfold Q
    exact_mod_cast (show (n+1)^(E+B*2) ≤ qK K^t from
      compact_axis_clog_square_absorb (show 2 ≤ qK K from Fintype.one_lt_card) hn)
  have hw' : z^2 * Q^t ≤ ((n:ℝ)+1)^E * (Q^n)^2 :=
    compact_axis_bad_square_weighted t c hh w hw
  change z * (n:ℝ)^B ≤ Q^n
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  apply le_of_mul_le_mul_right _ (pow_pos hQ t)
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hw' (sq_nonneg _)).trans ?_
  rw [mul_comm _ ((Q^n)^2),mul_assoc]
  exact mul_le_mul_of_nonneg_left hp (sq_nonneg _)

set_option maxHeartbeats 4000000 in
theorem compact_axis_bad_square_labels (B C : ℕ)
    (hh : h.degree < ((d+a:ℕ) : WithBot ℕ))
    (hn : 2^(2*(compactAxisMassExponent (2*C+2) + 1 + B*2)+1) ≤ d+a)
    (S : MonicDegK K d → MonicDegK K a → Finset K[X])
    (T : MonicDegK K d → MonicDegK K a → K[X] → Finset K[X])
    (w : MonicDegK K d → MonicDegK K a → K[X] → K[X] → ℂ)
    (hS : ∀ D A, S D A ⊆ monicDivisorsK (D.val*A.val+h))
    (hT : ∀ D A, ∀ M ∈ S D A, T D A M ⊆ monicDivisorsK ((D.val*A.val+h) /ₘ M))
    (hw : ∀ D A, ∀ M ∈ S D A, ∀ E ∈ T D A M, ‖w D A M E‖ ≤
      compactDivisorMass D.val ^ C * compactDivisorMass A.val ^ C *
        (compactDivisorMass M ^ C * compactDivisorMass E ^ C)) :
    ‖∑ D ∈ compactAxisBadSquare K d ((Nat.clog 2 (d+a))^2), ∑ A,
      ∑ M ∈ S D A, ∑ E ∈ T D A M, w D A M E‖ *
        (↑(d+a:ℕ):ℝ)^B ≤ (qK K:ℝ)^(d+a) := by
  refine compact_axis_bad_square_power B (2*C+2) hh hn _ ?_
  intro D A
  have hX := D.property.1.mul A.property.1
  have hlt : h.degree < (D.val*A.val).degree := by
    rw [degree_eq_natDegree hX.ne_zero, D.property.1.natDegree_mul A.property.1,
      D.property.2,A.property.2]
    exact hh
  exact compact_axis_inner_weight_le hX.ne_zero (hX.add_of_left hlt).ne_zero
    C _ _ _ (hS D A) (hT D A) (hw D A)

set_option maxHeartbeats 4000000 in
def compactAxisAlphaCut (B c C : ℕ) : ℕ := 2 * (2^((c+C+1)*2)-1) + B

set_option maxHeartbeats 4000000 in
theorem compact_axis_bad_alpha (B c C : ℕ)
    (hh : h.degree < ((d+a:ℕ) : WithBot ℕ)) (hn : 2 ≤ d+a)
    (R : Finset (MonicDegK K d)) (α : MonicDegK K a → ℂ)
    (hα : ∀ A, ‖α A‖ ≤ compactDivisorMass A.val ^ C)
    (w : MonicDegK K d → MonicDegK K a → ℂ)
    (hw : ∀ D A, ‖w D A‖ ≤
      (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    ‖∑ D ∈ R, ∑ A ∈ univ.filter (fun A => (↑(d+a:ℕ):ℝ)^compactAxisAlphaCut B c C < ‖α A‖),
      w D A‖ * (↑(d+a:ℕ):ℝ)^B ≤ (qK K:ℝ)^(d+a) := by
  let n := d+a
  let H := 2^((c+C+1)*2)-1
  let S := univ.filter (fun A => (n:ℝ)^compactAxisAlphaCut B c C < ‖α A‖)
  let T := fun (D : MonicDegK K d) (A : MonicDegK K a) =>
    compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h)
  have hi (D A) (hA : A ∈ S) : ‖w D A‖ * (n:ℝ)^(2*H+B) ≤ T D A^(c+C) := by
    have hX := D.property.1.mul A.property.1
    have hlt : h.degree < (D.val*A.val).degree := by
      rw [degree_eq_natDegree hX.ne_zero, D.property.1.natDegree_mul A.property.1,
        D.property.2,A.property.2]
      exact hh
    have ha : compactDivisorMass A.val ≤ T D A :=
      (compactDivisorMass_mono (dvd_mul_left A.val D.val) hX.ne_zero).trans
        (le_mul_of_one_le_right (compactDivisorMass_nonneg _)
          (compactDivisorMass_one_le (hX.add_of_left hlt).ne_zero))
    have hb : (n:ℝ)^(2*H+B) ≤ T D A ^ C :=
      ((mem_filter.mp hA).2.le.trans (hα A)).trans
        (pow_le_pow_left₀ (compactDivisorMass_nonneg _) ha _)
    rw [pow_add (T D A)]
    exact mul_le_mul (hw D A) hb (by positivity) ((norm_nonneg _).trans (hw D A))
  have ht (D A) : 0 ≤ T D A^(c+C) :=
    pow_nonneg (mul_nonneg (compactDivisorMass_nonneg _) (compactDivisorMass_nonneg _)) _
  have hw' : ‖∑ D ∈ R, ∑ A ∈ S, w D A‖ * (n:ℝ)^(2*H+B) ≤
      ((n:ℝ)+1)^H * (qK K:ℝ)^n := by
    refine le_trans ?_ (divisor_shifted_product_moment d a (c+C) hh)
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
    rw [sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ R)
      (fun D _ _ => sum_nonneg fun A _ => ht D A))
    refine sum_le_sum fun D _ => ?_
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
    rw [sum_mul]
    exact (sum_le_sum (hi D)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun A _ _ => ht D A))
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hpoly : ((n:ℝ)+1)^H ≤ (n:ℝ)^(2*H) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  change ‖∑ D ∈ R, ∑ A ∈ S, w D A‖ * (n:ℝ)^B ≤ (qK K:ℝ)^n
  have hpos : (0:ℝ) < n := by linarith
  apply le_of_mul_le_mul_right _ (pow_pos hpos (2*H))
  rw [mul_assoc,mul_comm ((n:ℝ)^B),←pow_add,mul_comm ((qK K:ℝ)^n)]
  exact hw'.trans (mul_le_mul_of_nonneg_right hpoly (by positivity))

end
end SuperPolyChar2.Part63

end Part63CompactAxisSquareTail

