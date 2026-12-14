import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part070
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part041
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part074
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part023

section
namespace GoldbachDot.HinzPrimeInduction
open HinzVaughan HinzDivisorMoment HinzScalarPrimeInputs HinzHigherPrimePowers HinzConductorGrouping
open HinzPrimitivePrimeConditional HinzTypeIIBlock HinzFiniteConductor HinzImprimitiveError GoldenTypeI
open GoldenDirectSieve (phi)
open GoldenModulus (GMod)
open scoped Classical BigOperators

noncomputable def peak {r s W H : ℝ} (tr : r+s=1) (nm : r*s= -1) (hw : 0<W) (hh : 0<H)
    (d : Ideal GI) (c : Ch d) := ⨆ z : ℝ×ℝ,‖primeSum tr nm hw hh d c z‖

theorem le_peak {r s W H : ℝ} (tr : r+s=1) (nm : r*s= -1) (hw : 0<W) (hh : 0<H)
    (d : Ideal GI) (c : Ch d) (z : ℝ×ℝ) : ‖primeSum tr nm hw hh d c z‖ ≤ peak tr nm hw hh d c := by
  let S:=cellPoints tr nm 0 0 hw hh
  let f (B : Finset GI):=‖∑ n∈B,(primeWeight n:ℂ)*c (Ideal.Quotient.mk d n)‖
  apply le_ciSup (f:=fun z : ℝ×ℝ=>‖primeSum tr nm hw hh d c z‖) _ z
  apply (S.powerset.finite_toSet.image f).bddAbove.mono
  rintro _ ⟨a,rfl⟩; exact ⟨_,Finset.mem_powerset.mpr (Finset.filter_subset _ _),rfl⟩

theorem cut_mem {r s W H : ℝ} (tr : r+s=1) (nm : r*s= -1) (hw : 0<W) (hh : 0<H)
    (z : ℝ×ℝ) {n : GI} (h : n∈cutoffPoints tr nm 0 0 hw hh z.1 z.2) :
    0<σ r n ∧ σ r n≤W ∧ 0<σ s n ∧ σ s n≤H := by
  simpa [inCell] using (mem_cellPoints tr nm hw hh n).mp (Finset.mem_filter.mp h).1

theorem prime_restrict (A : Finset GI) (d : Ideal GI) (c : Ch d) :
    (∑ n∈A,(primeWeight n:ℂ)*c (Ideal.Quotient.mk d n)) =
    ∑ n∈A.filter Prime,(lambdaI (prin n):ℂ)*c (Ideal.Quotient.mk d n) := by
  rw [←Finset.sum_subset (s₁:=A.filter Prime) (Finset.filter_subset _ _) (f:=fun n=>(primeWeight n:ℂ)*c (Ideal.Quotient.mk d n)) (by
    intro n hn hnot; have hh : ¬Prime n:=fun h=>hnot (Finset.mem_filter.mpr ⟨hn,h⟩); simp [primeWeight,hh])]
  exact Finset.sum_congr rfl (fun n hn=>by rw [lambdaI_prime (Finset.mem_filter.mp hn).2])

theorem prime_induction {r s W H : ℝ} (tr : r+s=1) (nm : r*s= -1) (hw : 0<W) (hh : 0<H)
    (K : ℕ) (hK : W*H<(2:ℝ)^K) {q d : Ideal GI} (hq : q≠⊥) (h : q≤d)
    {c : Ch q} {ψ : Ch d} (hc : Induces h c ψ) (z : ℝ×ℝ) :
    ‖primeSum tr nm hw hh q c z-primeSum tr nm hw hh d ψ z‖≤(K:ℝ)^2*Real.log (normI q) := by
  let S:=cutoffPoints tr nm 0 0 hw hh z.1 z.2
  unfold primeSum; rw [prime_restrict S q c,prime_restrict S d ψ]
  exact imprimitive_error tr nm hh K hK (S.filter Prime) (fun n hn=>cut_mem tr nm hw hh z (Finset.mem_filter.mp hn).1) hq h hc

 

theorem ideal_primitive_mean (sw : NonprincipalPrimeSW) (A : ℕ) :
    ∃ C X₀ : ℝ, 0<C ∧ 1≤X₀ ∧
    ∀ {r s W H Q : ℝ} (tr : r+s=1) (nm : r*s= -1), 1<r →
    ∀ (hw : 0<W) (hh : 0<H), X₀≤W*H → 2≤1+Real.log (W*H) → 1≤Q →
       Q≤Real.sqrt (W*H)/(1+Real.log (W*H))^(5*A+37) →
       (∑ d∈conductors Q,(∑ ψ∈prim d,peak tr nm hw hh d ψ)/(phi d:ℝ)) ≤
       C*(W*H)/(1+Real.log (W*H))^A := by
  obtain ⟨C,X₀,hC,hX,hbase⟩:=all_primitive_prime_mean sw A
  refine ⟨C,X₀,hC,hX,?_⟩
  intro r s W H Q tr nm hr hw hh hx hL hQ hQ'
  let B:=conductors Q
  let a:=rep tr nm hr
  let D:=B.image a
  have hs (d) (hm : d∈B) : d≠⊥ ∧ 1<normI d ∧ normI d≤Q := by
    obtain ⟨hd,hl⟩:=Finset.mem_filter.mp hm; obtain ⟨hn,hu⟩:=(mem_bounded (zero_le_one.trans hQ)).mp hd
    exact ⟨hn,hl,hu⟩
  have he (d) (hm : d∈B) : prin (a d)=d := (rep_spec tr nm hr (hs d hm).1).1
  have inj : Set.InjOn a B := fun d hd e he' h=>(he d hd).symm.trans ((congrArg prin h).trans (he e he'))
  have g {c} (hc : c∈D) : c≠0 ∧ 1<normI (prin c) ∧ normI (prin c)≤Q := by
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hc; rw [he d hd]
    exact ⟨fun hz=>(hs d hd).1 ((he d hd).symm.trans (by rw [hz]; exact Ideal.span_singleton_zero)),(hs d hd).2⟩
  have dist : (D:Set GI).InjOn prin := by
    intro c hc e he' h; obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hc; obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp he'
    rw [he d hd,he j hj] at h; rw [h]
  let J (c : GI) : Finset (MulChar (GMod c) ℂ):=prim (prin c)
  have H:=hbase tr nm hr hw hh hx hL hQ hQ' D (fun _ hc=>g hc) dist J (fun c hc ψ hψ=>
    (mem_prim (prin_ne (g hc).1) _).mp hψ)
  let V (d : Ideal GI):=(∑ ψ∈prim d,peak tr nm hw hh d ψ)/(phi d:ℝ)
  change (∑ c∈D,V (prin c))≤_ at H
  change (∑ d∈B,V d)≤_
  rw [Finset.sum_image inj] at H
  exact (Finset.sum_congr rfl (fun d hd=>congrArg V (he d hd).symm)).le.trans H
end GoldbachDot.HinzPrimeInduction

end

section
namespace GoldbachDot.HinzWeightedAPRow
open HinzVaughan HinzDivisorMoment HinzDivisorEnergy HinzFiniteConductor HinzImprimitiveError
open HinzScalarPrimeInputs HinzPrimeInduction HinzConductorGrouping GoldenTypeI
open GoldenDirectSieve (phi phi_pos)
open scoped Classical BigOperators

noncomputable def apValue {r s W H : ℝ} (tr : r+s=1) (nm : r*s= -1) (hw : 0<W) (hh : 0<H)
    (q : Ideal GI) (a : (GI ⧸ q)ˣ) (z : ℝ×ℝ) : ℂ :=
  ∑ n∈(cutoffPoints tr nm 0 0 hw hh z.1 z.2).filter (fun n=>Ideal.Quotient.mk q n=(a:GI ⧸ q)),(primeWeight n:ℂ)
noncomputable def main (r W H : ℝ) (z : ℝ×ℝ) : ℂ := (clippedArea W H z/(2*Real.log r):ℝ)
noncomputable def apMax {r s W H : ℝ} (tr : r+s=1) (nm : r*s= -1) (hw : 0<W) (hh : 0<H)
    (q : Ideal GI) :=
  ⨆ p : (GI ⧸ q)ˣ × (ℝ×ℝ),‖apValue tr nm hw hh q p.1 p.2-main r W H p.2/(phi q:ℂ)‖

theorem induces_trivial (q : Ideal GI) : Induces (show q≤⊤ from le_top) (1:Ch q) (1:Ch ⊤) := by
  unfold Induces; ext u; simp

theorem weighted_ap_row {r s W H Q : ℝ} (tr : r+s=1) (nm : r*s= -1) (hw : 0<W) (hh : 0<H)
    (q : Ideal GI) (hq : q≠⊥) (hQ : 0≤Q) (hqQ : normI q≤Q) (K : ℕ) (hK : W*H<(2:ℝ)^K)
    {δ : ℝ} (hmain : ∀ z,‖primeSum tr nm hw hh ⊤ 1 z-main r W H z‖≤δ) :
    apMax tr nm hw hh q ≤
      (∑ d∈conductors Q with d∣q,∑ ψ∈prim d,peak tr nm hw hh d ψ)/(phi q:ℝ)
        + 2*((K:ℝ)^2*Real.log (normI q)) + δ/(phi q:ℝ) := by
  let : Finite (GI ⧸ q):=Ring.HasFiniteQuotients.finiteQuotient hq
  let : Fintype (GI ⧸ q):=Fintype.ofFinite _
  let : Fintype (Ch q):=Fintype.ofFinite _
  let U:=Finset.univ.erase (1:Ch q)
  let e:=(K:ℝ)^2*Real.log (normI q)
  have he : 0≤e:=mul_nonneg (sq_nonneg _) (Real.log_nonneg (normI_ge_one hq))
  have hphi : 1≤(phi q:ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr (phi_pos hq))
  have hphi₀: 0<(phi q:ℝ) := zero_lt_one.trans_le hphi
  have hG (d) (ψ : Ch d) : 0≤peak tr nm hw hh d ψ :=
    (norm_nonneg _).trans (le_peak tr nm hw hh d ψ (0,0))
  apply ciSup_le; rintro ⟨a,z⟩
  let S:=cutoffPoints tr nm 0 0 hw hh z.1 z.2
  let F (c : Ch q):=‖primeSum tr nm hw hh q c z‖
  have hrow:=HinzConductorGrouping.row hq hQ hqQ U (fun _ h=> (Finset.mem_erase.mp h).1) F
    (peak tr nm hw hh) hG he (by
      intro c _ d h ψ hc _
      have hind:=prime_induction tr nm hw hh K hK hq h hc z
      calc
        _ = ‖(primeSum tr nm hw hh q c z-primeSum tr nm hw hh d ψ z)+primeSum tr nm hw hh d ψ z‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (by linarith [hind,le_peak tr nm hw hh d ψ z]))
  have hzero : ‖primeSum tr nm hw hh q 1 z-main r W H z‖≤e+δ := by
    have hind:=prime_induction tr nm hw hh K hK hq le_top (induces_trivial q) z
    calc
      _ = ‖(primeSum tr nm hw hh q 1 z-primeSum tr nm hw hh ⊤ 1 z)+(primeSum tr nm hw hh ⊤ 1 z-main r W H z)‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hind (hmain z))
  have hap:=HinzAPOrthogonality.ap_centered S a (Ideal.Quotient.mk q) (fun n=>(primeWeight n:ℂ)) (main r W H z)
  change ‖apValue tr nm hw hh q a z-main r W H z/(Fintype.card (GI ⧸ q)ˣ:ℂ)‖ ≤
    (‖primeSum tr nm hw hh q 1 z-main r W H z‖+∑ c∈U,F c)/(Fintype.card (GI ⧸ q)ˣ:ℝ) at hap
  rw [←Nat.card_eq_fintype_card] at hap
  have hcor : e/(phi q:ℝ)≤e := div_le_self he hphi
  apply hap.trans
  change (‖primeSum tr nm hw hh q 1 z-main r W H z‖+∑ c∈U,F c)/(phi q:ℝ)≤_
  rw [add_div]
  have hh' := div_le_div_of_nonneg_right hzero hphi₀.le
  rw [add_div] at hh'
  linarith
end GoldbachDot.HinzWeightedAPRow

end

section
namespace GoldbachDot.HinzWeightedAPConditional
open HinzVaughan HinzDivisorMoment HinzDivisorEnergy HinzScalarPrimeInputs HinzPrimeInduction
open HinzConductorGrouping HinzConductorMultiplicity HinzWeightedAPRow HinzHighPrimeMean GoldenTypeI
open GoldenDirectSieve (phi)
open scoped Classical BigOperators

 



theorem weighted_AP (sw : NonprincipalPrimeSW) (pnt : UnitPrimePNT) (A : ℕ) :
    ∃ C X₀ : ℝ, 0<C ∧ 1≤X₀ ∧
    ∀ {r s W H Q : ℝ} (tr : r+s=1) (nm : r*s= -1), 1<r →
    ∀ (hw : 0<W) (hh : 0<H), X₀≤W*H → 2≤1+Real.log (W*H) → 1≤Q →
      Q≤Real.sqrt (W*H)/(1+Real.log (W*H))^(5*A+42) →
    ∀ (S : Finset (Ideal GI)), (∀ q∈S,q≠⊥ ∧ normI q≤Q) →
      ∑ q∈S,apMax tr nm hw hh q ≤ C*(W*H)/(1+Real.log (W*H))^A := by
  obtain ⟨P,X₁,hP,hX₁,pS⟩:=ideal_primitive_mean sw (A+1)
  obtain ⟨U,X₂,hU,hX₂,uS⟩:=pnt (A+1)
  have hΦ : 0<CΦ := by dsimp [CΦ]; have h:=Real.log_pos (by norm_num : (1:ℝ)<2); positivity
  have hc₀ : 0≤c₀ := sq_nonneg _
  refine ⟨CΦ*(P+U)+8*c₀,max X₁ X₂,by positivity,hX₁.trans (le_max_left _ _),?_⟩
  intro r s W H Q tr nm hr hw hh hx hL hQ hQ' S hS
  let x:=W*H
  let L:=1+Real.log x
  have hx₁:= (le_max_left X₁ X₂).trans hx
  have hx₂:= (le_max_right X₁ X₂).trans hx
  have hx1 : 1≤x:=hX₁.trans hx₁
  have hx0:=zero_lt_one.trans_le hx1
  have hl : 1≤L := by linarith
  have hp:=zero_lt_one.trans_le hl
  have hQx : Q≤x := hQ'.trans ((div_le_self (Real.sqrt_nonneg _) (one_le_pow₀ hl)).trans
    (Real.sqrt_le_self_iff.mpr (Or.inr hx1)))
  have hQl:=Real.log_le_log (zero_lt_one.trans_le hQ) hQx
  let G (d : Ideal GI):=∑ ψ∈prim d,peak tr nm hw hh d ψ
  have hG (d) : 0≤G d := Finset.sum_nonneg fun ψ _=>(norm_nonneg _).trans (le_peak tr nm hw hh d ψ (0,0))
  have hlog : 0≤1+Real.log Q := by linarith [Real.log_nonneg hQ]
  have hfac : CΦ*(1+Real.log Q)≤CΦ*L := mul_le_mul_of_nonneg_left (by dsimp [L]; linarith) hΦ.le
  let V (q : Ideal GI):=(∑ d∈conductors Q with d∣q,G d)/(phi q:ℝ)
  have hprim : (∑ d∈conductors Q,G d/(phi d:ℝ))≤P*x/L^(A+1) :=
    pS tr nm hr hw hh hx₁ hL hQ (by simpa only [show 5*(A+1)+37=5*A+42 by omega] using hQ')
  have hV : ∑ q∈S,V q ≤ CΦ*L*(P*x/L^(A+1)) :=
    (exchange_conductors tr nm hr hQ S hS G hG).trans (mul_le_mul hfac hprim
      (Finset.sum_nonneg (fun d _=>div_nonneg (hG d) (Nat.cast_nonneg _))) (mul_nonneg hΦ.le hp.le))
  let δ:=U*x/L^(A+1)
  have hδ : 0≤δ := by dsimp [δ]; positivity
  have hM (z) : ‖primeSum tr nm hw hh ⊤ 1 z-main r W H z‖≤δ:=uS tr nm hr hw hh hx₂ z
  have hU' : (∑ q∈S,δ/(phi q:ℝ))≤δ*(CΦ*L) := by
    calc
      _ = δ*∑ q∈S,(phi q:ℝ)⁻¹ := by simp [Finset.mul_sum,div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left ((harmonic_totient tr nm hr hQ S hS).trans hfac) hδ
  obtain ⟨K,hK,hK'⟩:=choose_dyadic_depth x hx1
  have hk : (K:ℝ)^2≤c₀*L^2 := by
    rw [c₀,←mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith : (K:ℝ)≤(3+1/Real.log 2)*L) 2
  have hcost (q) (hm : q∈S) : (K:ℝ)^2*Real.log (normI q)≤c₀*L^3 := by
    have hqN := normI_ge_one (hS q hm).1
    have hqL := Real.log_le_log (zero_lt_one.trans_le hqN) (hS q hm).2
    have hle : Real.log (normI q)≤L := by dsimp [L]; linarith
    have h := mul_le_mul hk hle (Real.log_nonneg hqN) (mul_nonneg hc₀ (sq_nonneg _))
    exact h.trans_eq (by ring)
  have hcard : (S.card:ℝ)≤4*Q := (card_real tr nm hr (zero_lt_one.trans_le hQ) S hS).trans (by linarith)
  have hQ's : Q≤x/L^(A+3) := hQ'.trans (div_le_div₀ hx0.le
    (Real.sqrt_le_self_iff.mpr (Or.inr hx1)) (pow_pos hp _) (pow_le_pow_right₀ hl (by omega : A+3≤5*A+42)))
  have hE : ∑ _q∈S,2*(c₀*L^3) ≤ 8*c₀*x/L^A := by
    rw [Finset.sum_const,nsmul_eq_mul]
    calc
      _ ≤ (4*(x/L^(A+3)))*(2*(c₀*L^3)) := mul_le_mul_of_nonneg_right
        (hcard.trans (mul_le_mul_of_nonneg_left hQ's (by norm_num))) (by positivity)
      _ = _ := by rw [pow_add]; field_simp [hp.ne']; ring
  have hpoint (q) (hm : q∈S) : apMax tr nm hw hh q ≤ V q+2*(c₀*L^3)+δ/(phi q:ℝ) :=
    (weighted_ap_row tr nm hw hh q (hS q hm).1 (zero_le_one.trans hQ) (hS q hm).2 K hK hM).trans
      (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hcost q hm) (by norm_num))) le_rfl)
  calc
    _ ≤ ∑ q∈S,(V q+2*(c₀*L^3)+δ/(phi q:ℝ)) := Finset.sum_le_sum hpoint
    _ ≤ CΦ*L*(P*x/L^(A+1))+8*c₀*x/L^A+δ*(CΦ*L) := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib]; exact add_le_add (add_le_add hV hE) hU'
    _ = _ := by
      change _ = (CΦ*(P+U)+8*c₀)*x/L^A
      dsimp [δ]; rw [pow_succ L A]; field_simp [hp.ne']; ring
end GoldbachDot.HinzWeightedAPConditional

end

section
namespace GoldbachDot.HinzUnweightEdges
open GoldenTypeI HinzVaughan
open scoped Classical BigOperators

 
theorem pack {r s L V W H : ℝ} (tr : r+s=1) (nm : r*s= -1) (hw : 0≤W) (hh : 0<H)
    (S : Finset GI) (h : ∀ n∈S,L≤σ r n ∧ σ r n≤L+W ∧ V≤σ s n ∧ σ s n≤V+H) :
    (S.card:ℝ)≤W*H+1 := by
  have hc:=rectangle_pack tr nm hw hh S h
  have hc' : (S.card:ℝ)≤(⌊W*H⌋₊:ℝ)+1 := by exact_mod_cast hc
  linarith [Nat.floor_le (mul_nonneg hw hh.le)]

 


theorem edge_count {r s W H : ℝ} (tr : r+s=1) (nm : r*s= -1) (hw : 0<W) (hh : 0<H)
    (S : Finset GI) (hS : ∀ n∈S,0<σ r n ∧ σ r n≤W ∧ 0<σ s n ∧ σ s n≤H) :
    |((S.filter (fun n=>σ r n<W ∧ σ s n<H)).card:ℝ)-
     ((S.filter (fun n=>2<σ r n ∧ 2<σ s n)).card:ℝ)| ≤ 2*(W+H)+2 := by
  let A:=S.filter (fun n=>σ r n<W ∧ σ s n<H)
  let B:=S.filter (fun n=>2<σ r n ∧ 2<σ s n)
  let L:=S.filter (fun n=>σ r n≤2)
  let D:=S.filter (fun n=>σ s n≤2)
  let R:=S.filter (fun n=>σ r n=W)
  let T:=S.filter (fun n=>σ s n=H)
  have hL : (L.card:ℝ)≤2*H+1 := pack (L:=0) (V:=0) tr nm (by norm_num) hh L (by
    intro n hn; obtain ⟨hn,hr⟩:=Finset.mem_filter.mp hn; obtain ⟨hp,_,hs,hsh⟩:=hS n hn
    exact ⟨hp.le,by simpa using hr,hs.le,by simpa using hsh⟩)
  have hD : (D.card:ℝ)≤W*2+1 := pack (L:=0) (V:=0) tr nm hw.le (by norm_num) D (by
    intro n hn; obtain ⟨hn,hs⟩:=Finset.mem_filter.mp hn; obtain ⟨hp,hr,hs',_⟩:=hS n hn
    exact ⟨hp.le,by simpa using hr,hs'.le,by simpa using hs⟩)
  have hR : (R.card:ℝ)≤1 := by
    have h:=pack (L:=W) (V:=0) tr nm (W:=0) (by norm_num) hh R (by
      intro n hn; obtain ⟨hn,hr⟩:=Finset.mem_filter.mp hn; obtain ⟨_,_,hs,hsh⟩:=hS n hn
      exact ⟨hr.ge,by simpa using hr.le,hs.le,by simpa using hsh⟩)
    simpa using h
  have hT : (T.card:ℝ)≤1 := by
    have h:=pack (L:=H) (V:=0) (r:=s) (s:=r) (by linarith) (by linarith [mul_comm r s]) (W:=0) (by norm_num) hw T (by
      intro n hn; obtain ⟨hn,hs⟩:=Finset.mem_filter.mp hn; obtain ⟨hp,hr,_,_⟩:=hS n hn
      exact ⟨hs.ge,by simpa using hs.le,hp.le,by simpa using hr⟩)
    simpa using h
  have hA : A⊆B∪(L∪D) := by
    intro n hn; have hn':=(Finset.mem_filter.mp hn).1
    by_cases hr : 2<σ r n <;> by_cases hs : 2<σ s n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn',hr,hs⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn',le_of_not_gt hs⟩))
    all_goals exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn',le_of_not_gt hr⟩))
  have hB : B⊆A∪(R∪T) := by
    intro n hn; have hn':=(Finset.mem_filter.mp hn).1
    by_cases hr : σ r n<W <;> by_cases hs : σ s n<H
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn',hr,hs⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn',le_antisymm (hS n hn').2.2.2 (le_of_not_gt hs)⟩))
    all_goals exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn',le_antisymm (hS n hn').2.1 (le_of_not_gt hr)⟩))
  have bound (a b c e : Finset GI) (h : a⊆b∪(c∪e)) : (a.card:ℝ)≤b.card+(c.card+e.card) := by
    exact_mod_cast (Finset.card_le_card h).trans ((Finset.card_union_le b (c∪e)).trans (Nat.add_le_add_left (Finset.card_union_le c e) _))
  have h1:=bound A B L D hA; have h2:=bound B A R T hB
  change |(A.card:ℝ)-(B.card:ℝ)|≤_
  apply abs_le.mpr; constructor <;> linarith
end GoldbachDot.HinzUnweightEdges

end

section
namespace GoldbachDot.HinzUnweightAPPoint
open HinzVaughan HinzDivisorMoment HinzHigherPrimePowers HinzScalarPrimeInputs HinzWeightedAPRow
open HinzRectangleTransfer HinzCoreUnweight HinzDeweightMeasures HinzUnweightEdges GoldenTypeI GoldenDirectSieve
open scoped Classical BigOperators

noncomputable def density (r : ℝ) (q : Ideal GI) : ℝ := (2*Real.log r*(phi q:ℝ))⁻¹

theorem main_as_real (r W H : ℝ) (q : Ideal GI) (p : Plane) :
    main r W H p/(phi q:ℂ)=((density r q*clippedArea W H p:ℝ):ℂ) := by
  unfold main density; push_cast; ring

theorem discrepancy_le_max {r s W H : ℝ} (tr : r+s=1) (nm : r*s= -1) (hw : 0<W) (hh : 0<H)
    (q : Ideal GI) (a : (GI ⧸ q)ˣ) (p : Plane) :
    ‖apValue tr nm hw hh q a p-main r W H p/(phi q:ℂ)‖≤apMax tr nm hw hh q := by
  let S:=cellPoints tr nm 0 0 hw hh
  let B:=∑ n∈S,‖(primeWeight n:ℂ)‖
  apply le_ciSup (f:=fun j : (GI ⧸ q)ˣ×Plane=>‖apValue tr nm hw hh q j.1 j.2-main r W H j.2/(phi q:ℂ)‖) _ (a,p)
  refine ⟨B+|density r q| *(W*H),?_⟩
  rintro _ ⟨⟨b,z⟩,rfl⟩
  apply (norm_sub_le _ _).trans; apply add_le_add
  · apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) (fun i _ _=>norm_nonneg _)
  · rw [main_as_real,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h1 : 0≤clippedArea W H z := mul_nonneg (le_max_left _ _) (le_max_left _ _)
    rw [abs_of_nonneg h1]
    exact mul_le_mul (max_le hw.le (min_le_left _ _)) (max_le hh.le (min_le_left _ _)) (le_max_left _ _) hw.le

noncomputable def pts {r s W H : ℝ} (tr : r+s=1) (nm : r*s= -1) (hw : 0<W) (hh : 0<H)
    (q : Ideal GI) (a : (GI ⧸ q)ˣ) :=
  (cellPoints tr nm 0 0 hw hh).filter (fun n=>Prime n ∧ Ideal.Quotient.mk q n=(a:GI ⧸ q))
noncomputable def emb (r s : ℝ) (n : GI) : Plane := (σ r n,σ s n)
noncomputable def weightN (n : GI) := Real.log (normI (prin n))

theorem prefix_value {r s W H : ℝ} (tr : r+s=1) (nm : r*s= -1) (hw : 0<W) (hh : 0<H)
    (q : Ideal GI) (a : (GI ⧸ q)ˣ) (p : Plane) :
    (prefixMass (pts tr nm hw hh q a) (emb r s) weightN p:ℂ)=apValue tr nm hw hh q a p := by
  unfold prefixMass pts apValue cutoffPoints
  simp only [Finset.sum_filter,Complex.ofReal_sum]
  apply Finset.sum_congr rfl; intro n _
  unfold emb weightN box primeWeight
  by_cases hp : Prime n <;> by_cases hm : Ideal.Quotient.mk q n=(a:GI ⧸ q) <;>
    by_cases hr : σ r n≤p.1 <;> by_cases hs : σ s n≤p.2 <;> simp [hp,hm,hr,hs]

theorem paper_point {r s : ℝ} (tr : r+s=1) (nm : r*s= -1) (hr : 1<r) (ξ : GI)
    (hw : 0<σ r ξ) (hh : 0<σ s ξ) (hW : 2≤σ r ξ) (hH : 2≤σ s ξ) (q : Ideal GI) (hq : q≠⊥) (hcop : coprimeResidue ξ q) :
    let W:=σ r ξ; let H:=σ s ξ
    directError tr nm ξ hw hh (paperIntegral W H/(2*Real.log r)) q ≤
      4*apMax tr nm hw hh q+(2*(W+H)+2) := by
  dsimp only
  let W:=σ r ξ; let H:=σ s ξ
  obtain ⟨a,ha⟩:=hcop
  let S:=pts tr nm hw hh q a
  have hc : 0≤density r q := by unfold density; have h:=Real.log_pos hr; positivity
  have hS (n) (hn : n∈S) : 0<σ r n ∧ σ r n≤W ∧ 0<σ s n ∧ σ s n≤H := by
    have h:=(mem_cellPoints tr nm hw hh n).mp (Finset.mem_filter.mp hn).1
    simpa only [inCell,zero_add] using h
  have hwt (n) (hn : n∈core S (emb r s)) : weightN n=Real.log ((emb r s n).1*(emb r s n).2) :=
    congrArg Real.log (norm_prin tr nm (hS n (Finset.mem_filter.mp hn).1).1.le (hS n (Finset.mem_filter.mp hn).1).2.2.1.le)
  have hpre (p : Plane) : |prefixMass S (emb r s) weightN p-density r q*clippedArea W H p|≤apMax tr nm hw hh q := by
    have h:=discrepancy_le_max tr nm hw hh q a p
    rw [←prefix_value tr nm hw hh q a p,main_as_real,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
    exact h
  have hU:=unweight_core hW hH hc S (emb r s) weightN hwt hpre
  have hE:=edge_count tr nm hw hh S hS
  have hs : primeResidueSet tr nm ξ hw hh q=S.filter (fun n=>σ r n<W ∧ σ s n<H) := by
    ext n
    by_cases hn : n∈cellPoints tr nm 0 0 hw hh
    · have hn0 : n≠0 := by
        rintro rfl; have ht:=(mem_cellPoints tr nm hw hh 0).mp hn
        simpa [inCell,σ] using ht.1
      have heq : Prime (Ideal.span ({n}:Set GI)) ↔ Prime n := (prime_iff_prin hn0).symm
      simp only [primeResidueSet,S,pts,Finset.mem_filter,hn,true_and,ha,heq,W,H]
      tauto
    · simp [primeResidueSet,S,pts,hn]
  rw [directError,if_pos (show coprimeResidue ξ q from ⟨a,ha⟩),hs]
  have hterm : paperIntegral W H/(2*Real.log r)/(phi q:ℝ)=density r q*paperIntegral W H := by dsimp [density]; ring
  rw [hterm]
  calc
    _ ≤ |((S.filter (fun n=>σ r n<W ∧ σ s n<H)).card:ℝ)-((core S (emb r s)).card:ℝ)|+
        |((core S (emb r s)).card:ℝ)-density r q*paperIntegral W H| := abs_sub_le _ _ _
    _ ≤ _ := (add_le_add hE hU).trans_eq (add_comm _ _)
end GoldbachDot.HinzUnweightAPPoint

end
