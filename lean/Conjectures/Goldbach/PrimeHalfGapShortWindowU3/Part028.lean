import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.LinearForms
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part001
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part002
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part003
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part005
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part027

/- SixSelbergBox.  -/
section
open Finset GreenTao
open private blk7_box blk7_box_crt blk7_Sp blk7_cover blk7_Pr blk7_mem_Pr blk7_sqf_dvd blk7_supp_sq blk7_supp_mem blk7_nu_expand from Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.LinearForms

namespace PrimeHalfGap.Dispersion.SixSieve

def box (H:ℕ) : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ => range H

theorem box_crt (H : ℕ) (hH : 1≤H) (P : Finset ℕ) (hP:∀p∈P,p.Prime)
    (F : (p:ℕ) → (Fin 3 → ZMod p) → ℝ) (hF:∀p z,0≤F p z ∧ F p z≤1)
    (c:ℕ→ℝ) (hc:∀p∈P,∀ [NeZero p], (∑ z:Fin 3 → ZMod p,F p z)=c p) :
    |(∑ y∈box H,∏p∈P,F p (fun i=>(y i:ZMod p)))/(H:ℝ)^3-
      ∏p∈P,c p/(p:ℝ)^3| ≤ 8*(∏p∈P,(p:ℝ))/H := by
  simpa only [box,blk7_box,Fintype.card_fin,show (2:ℝ)^3=8 by norm_num] using
    (blk7_box_crt H hH P hP F hF c hc)

theorem box_predicate (H : ℕ) (hH : 1≤H) (P : Finset ℕ) (hP:∀p∈P,p.Prime)
    (pred : (p:ℕ) → (Fin 3 → ZMod p) → Prop) [∀ p, DecidablePred (pred p)]
    (c:ℕ→ℝ) (hc:∀p∈P,∀ [NeZero p], (((univ:Finset (Fin 3 → ZMod p)).filter (pred p)).card:ℝ)=c p) :
    let count:=((box H).filter (fun y=>∀p∈P,pred p (fun i=>(y i:ZMod p)))).card
    |(count:ℝ)/(H:ℝ)^3-∏p∈P,c p/(p:ℝ)^3|≤8*(∏p∈P,(p:ℝ))/H := by
  classical
  intro count
  let F (p:ℕ) (z:Fin 3 → ZMod p) : ℝ := if pred p z then 1 else 0
  have hF (p:ℕ) (z:Fin 3 → ZMod p) : 0≤F p z ∧ F p z≤1 := by dsimp [F];split <;> norm_num
  have hcs (p:ℕ) (hp:p∈P) [NeZero p] : (∑ z,F p z)=c p := by
    simpa only [F,Finset.sum_boole] using hc p hp
  have eq : (∑ y∈box H, ∏p∈P,F p (fun i=>(y i:ZMod p)))=(count:ℝ) := by
    simp [F,count,prod_boole,Finset.sum_boole]
  simpa only [eq] using box_crt H hH P hP F hF c hcs

end PrimeHalfGap.Dispersion.SixSieve
end

/- SixSieveBoxCount.  -/
section
open Finset
open scoped Classical
namespace PrimeHalfGap.Dispersion.SixSieve

def sixValue (M H:ℕ) (y:Fin 3→ℕ) : ℕ :=
  let m:=M+1+y 0;let d:=H+1+y 1;let e:=H+1+y 2
  d*(m-d)*(m+d)*e*(m-e)*(m+e)

def shiftedCount (M H t:ℕ) : ℕ := ((box H).filter fun y=>t∣sixValue M H y).card

def shiftedCoords {R:Type*} [AddCommGroup R] (b c:R) : (Fin 3 → R) ≃ R×R×R where
  toFun z:=(b+z 0,c+z 1,c+z 2)
  invFun q:=![q.1-b,q.2.1-c,q.2.2-c]
  left_inv := by intro z;funext i;fin_cases i <;> simp
  right_inv := by rintro ⟨u,v,w⟩;simp

def realBad (p M H:ℕ) (y:Fin 3→ZMod p) : Prop :=
  let t:=shiftedCoords ((M+1:ℕ):ZMod p) ((H+1:ℕ):ZMod p) y
  t.2.1*(t.1-t.2.1)*(t.1+t.2.1)*t.2.2*(t.1-t.2.2)*(t.1+t.2.2)=0

theorem realBad_density {p:ℕ} [Fact p.Prime] (hp:5≤p) (M H:ℕ) :
    (∑ y:Fin 3→ZMod p,if realBad p M H y then (1:ℝ) else 0) =
      (p:ℝ)^3*badDensity p := by
  classical
  let T:=shiftedCoords ((M+1:ℕ):ZMod p) ((H+1:ℕ):ZMod p)
  let F (t:ZMod p×ZMod p×ZMod p) : ℝ := if t∈(goodClasses p)ᶜ then 1 else 0
  have h (y:Fin 3→ZMod p) : (if realBad p M H y then (1:ℝ) else 0)=F (T y) := by
    dsimp only [F,T,realBad]
    congr 1
    rw [mem_compl,mem_goodClasses]
    simp only [mul_eq_zero,not_and_or,not_not]
    simp only [or_assoc]
  simp_rw [h]
  rw [T.sum_comp]
  have sumF : (∑ t,F t)=((goodClasses p)ᶜ.card:ℝ) := by
    simp only [F,sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [sumF,←badDensity_actual hp]
  have hpr : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  field_simp

theorem prime_dvd_six_iff {M H:ℕ} (hM:2*H≤M) {y:Fin 3→ℕ} (hy:y∈box H) (p:ℕ) :
    p∣sixValue M H y ↔ realBad p M H (fun i=>(y i:ZMod p)) := by
  have h1 : y 1 < H := mem_range.mp <| Fintype.mem_piFinset.mp hy 1
  have h2 : y 2 < H := mem_range.mp <| Fintype.mem_piFinset.mp hy 2
  have hd : H+1+y 1≤M+1+y 0 := by omega
  have he : H+1+y 2≤M+1+y 0 := by omega
  rw [←ZMod.natCast_eq_zero_iff]
  simp only [sixValue,realBad,shiftedCoords,Equiv.coe_fn_mk,Nat.cast_mul,Nat.cast_sub hd,Nat.cast_sub he,Nat.cast_add,Nat.cast_one]

theorem shiftedCount_remainder {M H t:ℕ} (hH:1≤H) (hM:2*H≤M) (ht:Squarefree t)
    (hfac:∀p∈t.primeFactors,5≤p) :
    |(shiftedCount M H t:ℝ) - (H:ℝ)^3*(∏p∈t.primeFactors,badDensity p)| ≤
      8*(H:ℝ)^2*t := by
  classical
  let c (p:ℕ):=(p:ℝ)^3*badDensity p
  have hc (p:ℕ) (hp:p∈t.primeFactors) [NeZero p] :
      (((univ:Finset (Fin 3→ZMod p)).filter (realBad p M H)).card:ℝ)=c p := by
    letI : Fact p.Prime:=⟨Nat.prime_of_mem_primeFactors hp⟩
    simpa only [sum_boole,c] using realBad_density (hfac p hp) M H
  have b:=box_predicate H hH t.primeFactors (fun _ hp=>Nat.prime_of_mem_primeFactors hp) (fun p=>realBad p M H) c hc
  have sets : ((box H).filter fun y=>∀p∈t.primeFactors,realBad p M H (fun i=>(y i:ZMod p))) =
      (box H).filter (fun y=>t∣sixValue M H y) := by
    apply filter_congr
    intro y hy
    simp_rw [←prime_dvd_six_iff hM hy]
    constructor
    · intro h
      rw [←Nat.prod_primeFactors_of_squarefree ht]
      exact prod_primes_dvd _ (fun p hp=>(Nat.prime_of_mem_primeFactors hp).prime) h
    · exact fun hv p hp=>dvd_trans (Nat.dvd_of_mem_primeFactors hp) hv
  have rho (p:ℕ) (hp:p∈t.primeFactors) : c p/(p:ℝ)^3=badDensity p := by
    have hp0 : (p:ℝ)≠0:=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    dsimp [c];field_simp
  dsimp only at b
  rw [sets,prod_congr rfl rho,←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree ht] at b
  have hHr : 0<(H:ℝ):=by exact_mod_cast hH
  have scaled:=mul_le_mul_of_nonneg_right b (pow_nonneg hHr.le 3)
  let D:=∏p∈t.primeFactors,badDensity p
  change |(shiftedCount M H t:ℝ)/(H:ℝ)^3-D| * (H:ℝ)^3≤_ at scaled
  change |(shiftedCount M H t:ℝ)-(H:ℝ)^3*D| ≤ _
  calc
    _ = |((shiftedCount M H t:ℝ)/(H:ℝ)^3-D)*(H:ℝ)^3| := by congr 1;field_simp
    _ = _ := abs_mul ..
    _ ≤ (8*(t:ℝ)/(H:ℝ))*(H:ℝ)^3 := by rw [abs_of_pos (pow_pos hHr 3)];exact scaled
    _ = _ := by field_simp <;> ring

end PrimeHalfGap.Dispersion.SixSieve
end

/- SixSieveTrueCount.  -/
section
open Finset Filter
namespace PrimeHalfGap.Dispersion.SixSieve

def survived (M H z:ℕ) : Finset (Fin 3→ℕ) :=
  (box H).filter (fun y=>∀p∈rowPrimes z, ¬p∣sixValue M H y)

theorem actual_box_sum (M H:ℕ) (F:ℕ→ℕ→ℕ→ℝ) :
    (∑ m∈Ioc M (M+H),∑ d∈Ioc H (2*H),∑ e∈Ioc H (2*H),F m d e)=
      ∑ y∈box H,F (M+1+y 0) (H+1+y 1) (H+1+y 2) := by
  let I:=Ioc M (M+H)
  let J:=Ioc H (2*H)
  let s (y:Fin 3→ℕ):ℕ×ℕ×ℕ:=(M+1+y 0,H+1+y 1,H+1+y 2)
  let t (x:ℕ×ℕ×ℕ): Fin 3→ℕ:=![x.1-(M+1),x.2.1-(H+1),x.2.2-(H+1)]
  have bij : (∑ y∈box H,F (M+1+y 0) (H+1+y 1) (H+1+y 2))=
      ∑ x∈I×ˢ(J×ˢJ),F x.1 x.2.1 x.2.2 := by
    apply sum_nbij' s t
    · intro y hy
      have h i:y i<H:=mem_range.mp <| Fintype.mem_piFinset.mp hy i
      simp only [s,I,J,mem_product,mem_Ioc];exact ⟨⟨by omega,by have:=h 0;omega⟩,⟨by omega,by have:=h 1;omega⟩,by omega,by have:=h 2;omega⟩
    · rintro ⟨m,d,e⟩ hx
      simp only [I,J,mem_product,mem_Ioc] at hx
      apply Fintype.mem_piFinset.mpr;intro i
      fin_cases i <;> simp [t] <;> omega
    · intro y _;funext i;fin_cases i <;> simp [t,s]
    · rintro ⟨m,d,e⟩ hx;simp only [I,J,mem_product,mem_Ioc] at hx
      simp only [s,t,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
      ext <;> simp <;> omega
    · intro _ _;rfl
  rw [bij,sum_product];simp only [sum_product,I,J]

theorem weight_ne_zero_prime {n:ℕ} (h:weight n≠0) : n.Prime := by
  by_contra nh;simp [weight,nh] at h

theorem prime_support_survives {H M z:ℕ} (hz:z≤H) (hfit:2*H+z≤M)
    (y:Fin 3→ℕ) (hy:y∈box H) (h:term (M+1+y 0) (H+1+y 1)*term (M+1+y 0) (H+1+y 2)≠0) :
    y∈survived M H z := by
  have hY i:y i<H:=mem_range.mp <| Fintype.mem_piFinset.mp hy i
  let m:=M+1+y 0;let d:=H+1+y 1;let e:=H+1+y 2
  have h0 : z<d:=by dsimp [d];omega
  have h₁ : z < m-d:=by dsimp [m,d];have:=hY 1;omega
  have he : z<e:=by dsimp [e];omega
  have h₂ : z < m-e:=by dsimp [m,e];have:=hY 2;omega
  change (weight d*weight (m-d)*weight (m+d))*(weight e*weight (m-e)*weight (m+e))≠0 at h
  simp only [mul_ne_zero_iff] at h
  refine mem_filter.mpr ⟨hy,?_⟩;intro p hp
  obtain ⟨hpz,hpr⟩:=mem_filter.mp hp
  have hpz':p≤z:=(mem_Icc.mp hpz).2
  have good (n:ℕ) (hn:z<n) (hw:weight n≠0): ¬p∣n :=
    fun hd=> (by omega : p≠n) ((Nat.prime_dvd_prime_iff_eq hpr (weight_ne_zero_prime hw)).mp hd)
  change ¬ p∣d*(m-d)*(m+d)*e*(m-e)*(m+e)
  simp only [hpr.dvd_mul,not_or]
  exact ⟨⟨⟨⟨⟨good d h0 h.1.1.1,good _ h₁ h.1.1.2⟩,good _ (by omega) h.1.2⟩,good _ he h.2.1.1⟩,good _ h₂ h.2.1.2⟩,good _ (by omega) h.2.2⟩

theorem count_square_le_survived {X H M z:ℕ} (hX:5≤X) (hM:M≤2*X) (hH:H≤X)
    (hz:z≤H) (hfit:2*H+z≤M) :
    (∑ m∈Ioc M (M+H),(count H m)^2) ≤ (survived M H z).card*(2*Real.log X)^6 := by
  let w (y:Fin 3→ℕ):=term (M+1+y 0) (H+1+y 1)*term (M+1+y 0) (H+1+y 2)
  have tot : (∑ m∈Ioc M (M+H),(count H m)^2)=∑ y∈box H,w y := by
    simp_rw [count,pow_two,sum_mul,mul_sum]
    exact actual_box_sum M H _
  rw [tot]
  have hs : (∑ y∈box H,w y)=(∑ y∈survived M H z,w y) :=
    (sum_subset (filter_subset _ _) (fun y hy hn => by by_contra h;exact hn (prime_support_survives hz hfit y hy h))).symm
  rw [hs]
  have hb (y) (hy:y∈survived M H z) : w y ≤ (2*Real.log X)^6 := by
    have hy':y∈box H:=(mem_filter.mp hy).1
    have hyV i:y i<H:=mem_range.mp <| Fintype.mem_piFinset.mp hy' i
    let m:=M+1+y 0;let d:=H+1+y 1;let e:=H+1+y 2
    have hm:m≤M+H:=by dsimp [m];have:=hyV 0;omega
    have hd:d≤2*H:=by dsimp [d];have:=hyV 1;omega
    have he:e≤2*H:=by dsimp [e];have:=hyV 2;omega
    let L:=2*Real.log X
    have bound (n:ℕ) (hn:n≤5*X) : 0≤weight n ∧ weight n≤L:= weight_bounds hX hn
    have hd':=bound d (by omega);have he':=bound e (by omega)
    have hmd:=bound (m-d) (by omega);have hme:=bound (m-e) (by omega)
    have hpd:=bound (m+d) (by omega);have hpe:=bound (m+e) (by omega)
    have tr (a b c:ℝ) (ha:0≤a ∧ a≤L) (hb:0≤b ∧ b≤L) (hc:0≤c ∧ c≤L) :
        0≤a*b*c ∧ a*b*c≤L^3 := by
      refine ⟨mul_nonneg (mul_nonneg ha.1 hb.1) hc.1,?_⟩
      calc
        _ ≤ (L*L)*L := mul_le_mul (mul_le_mul ha.2 hb.2 hb.1 (ha.1.trans ha.2)) hc.2 hc.1 (mul_nonneg (ha.1.trans ha.2) (ha.1.trans ha.2))
        _ = _ := by ring
    have h1:=tr _ _ _ hd' hmd hpd;have h2:=tr _ _ _ he' hme hpe
    exact (mul_le_mul h1.2 h2.2 h2.1 (h1.1.trans h1.2)).trans_eq (by ring)
  refine (sum_le_sum hb).trans_eq ?_
  simp

end PrimeHalfGap.Dispersion.SixSieve
end

/- SixSieveInstance.  -/
section
open Finset
open scoped Classical
namespace PrimeHalfGap.Dispersion.SixSieve

noncomputable def tupleSieve (M H z:ℕ) : BoundingSieve :=
  imageSieve (box H) (sixValue M H) ((H:ℝ)^3) z

theorem tuple_multSum (M H z d:ℕ) : (tupleSieve M H z).multSum d = (shiftedCount M H d:ℝ) :=
  image_multSum (box H) (sixValue M H) ((H:ℝ)^3) z d

theorem tuple_siftedSum (M H z:ℕ) :
    (tupleSieve M H z).siftedSum =
    (((box H).filter (fun a=>∀p∈rowPrimes z,¬p∣sixValue M H a)).card:ℝ) :=
  image_siftedSum (box H) (sixValue M H) ((H:ℝ)^3) z

theorem tuple_prime_factors (M H z:ℕ) : (tupleSieve M H z).prodPrimes.primeFactors=rowPrimes z :=
  row_modulus_primeFactors z

theorem tuple_density_at_prime {M H z p:ℕ} (hp:p.Prime) :
    (tupleSieve M H z).nu p = badDensity p := density_at_prime hp

theorem tuple_remainder {M H z d:ℕ} (hH:1≤H) (hM:2*H≤M) (hd:d∣(tupleSieve M H z).prodPrimes) :
    |(tupleSieve M H z).rem d| ≤ 8*(H:ℝ)^2*d := by
  have hs : Squarefree d:=BoundingSieve.squarefree_of_dvd_prodPrimes hd
  have hfac (p:ℕ) (hp:p∈d.primeFactors) : 5≤p := by
    have prime:=Nat.prime_of_mem_primeFactors hp
    have hz:= (row_dvd_iff (z:=z) prime).mp ((Nat.dvd_of_mem_primeFactors hp).trans hd)
    exact (mem_Icc.mp (mem_filter.mp hz).1).1
  rw [BoundingSieve.rem,tuple_multSum]
  change |(shiftedCount M H d:ℝ) - ArithmeticFunction.prodPrimeFactors badDensity d * (H:ℝ)^3| ≤ _
  rw [ArithmeticFunction.prodPrimeFactors_apply hs.ne_zero,mul_comm]
  exact shiftedCount_remainder hH hM hs hfac

end PrimeHalfGap.Dispersion.SixSieve
end

/- SixSieveAssembly.  -/
section
open Finset Real Filter
namespace PrimeHalfGap.Dispersion.SixSieve
open Geometry

theorem scale_normalized_upper :
    ∃ C:ℝ, 0<C ∧ ∀ᶠ X:ℕ in atTop, let H:=width X; let z:=zCut X
      ∀ s:BoundingSieve, s.totalMass=(H:ℝ)^3 →
        s.prodPrimes.primeFactors=rowPrimes z →
        (∀ p ∈ rowPrimes z,s.nu p=badDensity p) →
        (∀ d:ℕ,d∣s.prodPrimes → |s.rem d| ≤ 8*(H:ℝ)^2*d) →
        (2*Real.log X)^6*s.siftedSum ≤ C*(H:ℝ)^3 := by
  obtain ⟨K,hK,upper⟩ := box_selberg_upper
  refine ⟨K*(4000:ℝ)^6+8,by positivity,?_⟩
  filter_upwards [scales] with X hs
  intro H z s hm hp hv hr
  obtain ⟨hz,hbig,_,_,hlog,hscale⟩ := hs
  have hL : 0<Real.log z := Real.log_pos (by exact_mod_cast (show 1<z by omega))
  let A := (2*Real.log X)^6
  have hA : 0≤A := by dsimp only [A]; positivity
  have hAL : A ≤ 4000^6*(Real.log z)^6 := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hlog] : 2*Real.log X≤4000*Real.log z) _
  have hmain : A*(K*(H:ℝ)^3/(Real.log z)^6) ≤ K*4000^6*(H:ℝ)^3 := by
    apply (mul_le_mul_of_nonneg_right hAL (by positivity : 0≤K*(H:ℝ)^3/(Real.log z)^6)).trans_eq
    field_simp [hL.ne']
  have herr : A*(8*(H:ℝ)^2*(z:ℝ)^96)≤8*(H:ℝ)^3 := by
    calc
      _ = 8*(H:ℝ)^2*(A*(z:ℝ)^96) := by ring
      _ ≤ 8*(H:ℝ)^2*H := mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = _ := by ring
  apply (mul_le_mul_of_nonneg_left (upper z H s hz hbig hm hp hv hr) hA).trans
  rw [mul_add]
  exact (add_le_add hmain herr).trans_eq (by ring)

theorem variance_of_count_second_upper {K:ℝ}
    (hb : ∀ᶠ X:ℕ in atTop,∀ M:ℕ,X≤M → M≤2*X →
      ∑ m ∈ centers M (width X), (count (width X) m)^2 ≤ K*(width X:ℝ)^3)
    (ε : ℝ) (hε:0<ε) :
    ∀ᶠ X:ℕ in atTop,∀ M:ℕ,X≤M → M≤2*X →
       variance X M (width X)≤(K+ε)*(width X:ℝ)^3 := by
  have hfirst := full_center_first_small center_singular_prime_first_moment
  filter_upwards [hb,hfirst (ε/2) (by positivity)] with X hb hf
  intro M hM hM'
  let H:=width X
  let S:=localModel X
  let term (m:ℕ) := S m*(count H m-(H:ℝ)*S m)
  have hm := hb M hM hM'
  have hlo := (abs_le.mp (hf M hM hM')).1
  change -(ε/2*(H:ℝ)^2) ≤ ∑ m ∈ centers M H,term m at hlo
  have id : variance X M H =
      (∑ m ∈ centers M H,(count H m)^2) - (H:ℝ)^2*(∑ m ∈ centers M H,(S m)^2) -
        2*H*(∑ m ∈ centers M H,term m) := by
    unfold variance;rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_sub_distrib]
    apply sum_congr rfl; intro m _;dsimp only [S,term];ring
  rw [id]
  have hS : 0≤(H:ℝ)^2*(∑ m ∈ centers M H,(S m)^2) := by positivity
  change (∑ m ∈ centers M H,(count H m)^2) ≤ K*(H:ℝ)^3 at hm
  nlinarith only [hS,hm,mul_le_mul_of_nonneg_left hlo (by positivity : 0≤2*(H:ℝ))]

end PrimeHalfGap.Dispersion.SixSieve
end

/- SixPrimeUniformBound.  -/
section
open Finset Filter
namespace PrimeHalfGap.Dispersion.SixSieve

theorem actual_second_moment_uniform :
    ∃ C:ℝ,0<C ∧ ∀ᶠ X:ℕ in atTop,∀ M:ℕ,X≤M → M≤2*X →
      ∑ m ∈ Ioc M (M+width X), (count (width X) m)^2 ≤ C*(width X:ℝ)^3 := by
  obtain ⟨C,hC,ub⟩ := scale_normalized_upper
  refine ⟨C,hC,?_⟩
  filter_upwards [ub,scales,eventually_ge_atTop (5:ℕ)] with X hu hs hX
  intro M hXM hMX
  let H := width X
  let z := zCut X
  have hH : 1≤H := by have h₁ : 5≤z := hs.1;have h₂ : z≤H := hs.2.2.1;omega
  have hgeo : 4*H<X := hs.2.2.2.1
  have hzH : z≤H := hs.2.2.1
  have hfit : 2*H+z≤M := by omega
  let s := tupleSieve M H z
  have hbound := hu s rfl (tuple_prime_factors M H z) (fun p hp => tuple_density_at_prime (mem_filter.mp hp).2)
      (fun d hd => tuple_remainder hH (by omega) hd)
  apply (count_square_le_survived hX hMX (width_le (by omega)) hzH hfit).trans
  simpa only [s,tuple_siftedSum,survived,mul_comm ((2*Real.log X)^6)] using hbound

theorem actual_distinct_six_uniform :
    ∃ C:ℝ,0<C ∧ ∀ᶠ X:ℕ in atTop,∀ M:ℕ,X≤M → M≤2*X →
      ∑ m ∈ centers M (width X),distinctPairs (width X) m ≤ C*(width X:ℝ)^3 := by
  obtain ⟨C,hC,b⟩ := actual_second_moment_uniform
  refine ⟨C,hC,?_⟩
  filter_upwards [b] with X hb
  intro M hM hM'
  let H := width X
  have h (m:ℕ) : distinctPairs H m ≤ (count H m)^2 := by
    rw [square_count_eq]
    exact le_add_of_nonneg_left (sum_nonneg (fun _ _ => sq_nonneg _))
  exact (sum_le_sum (fun m _ => h m)).trans <|
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun m _ _ => sq_nonneg _)).trans (hb M hM hM')

theorem actual_variance_uniform :
    ∃ C:ℝ,0<C ∧ ∀ᶠ X:ℕ in atTop,∀ M:ℕ,X≤M → M≤2*X →
      variance X M (width X) ≤ C*(width X:ℝ)^3 := by
  obtain ⟨C,hC,b⟩ := actual_second_moment_uniform
  refine ⟨C+1,by positivity,variance_of_count_second_upper ?_ 1 zero_lt_one⟩
  filter_upwards [b] with X hb
  intro M hM hM'
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun m _ _ => sq_nonneg _)).trans (hb M hM hM')

end PrimeHalfGap.Dispersion.SixSieve
end

/- PositiveDensityGapCenters.  -/
section
open Finset Filter
namespace PrimeHalfGap.Dispersion.Geometry

noncomputable def goodPrimeCenters (M H:ℕ) := by
  classical
  exact (centers M H).filter fun m => (3:ℝ)*H ≤ count H m

theorem positive_proportion_centers :
    ∃ δ:ℝ, 0<δ ∧ ∀ᶠ X:ℕ in atTop, let H:=width X
      ∀ M:ℕ,X≤M → M≤2*X → δ*(H:ℝ) ≤ ((goodPrimeCenters M H).card:ℝ) := by
  classical
  obtain ⟨C,hC,second⟩:=SixSieve.actual_second_moment_uniform
  refine ⟨1/(40^2*C),by positivity,?_⟩
  filter_upwards [second,full_unweighted_prime_first (1/100) (by norm_num),
    Wheel.width_tendsto_atTop.eventually_ge_atTop 42,eventually_ge_atTop (5:ℕ)] with X h2 h1 h42 hX
  intro H M hlo hhi
  let I:=centers M H
  let G:=goodPrimeCenters M H
  have hH:(0:ℝ)<H := by exact_mod_cast (show 0<H by change 42≤H at h42;omega)
  have hn:(H:ℝ)≤7*(I.card:ℝ) := by
    have hc:=many_centers M H;change 42≤H at h42
    exact_mod_cast (show H≤7*I.card by dsimp [I];omega)
  have main : (I.card:ℝ)*((27/8:ℝ)*H) ≤ ∑ m∈I,(H:ℝ)*localModel X m := by
    apply (sum_le_sum (s:=I) (f:=fun _ => (27/8:ℝ)*H) (g:=fun m=>(H:ℝ)*localModel X m) (fun m _=>?_)) |> fun h=>by simpa using h
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (HalfGapEuler.singular_series_lower X m (by omega)) hH.le
  have hmass := (abs_le.mp (h1 M hlo hhi)).1
  change -(1/100*(H:ℝ)^2) ≤ ∑ m∈I, (count H m - (H:ℝ)*localModel X m) at hmass
  rw [sum_sub_distrib] at hmass
  have hsum : ∑ m∈I,count H m ≤ (I.card:ℝ)*(3*H) + ∑ m∈G,count H m := by
    change _ ≤ _+∑ m∈I.filter (fun m=> (3:ℝ)*H≤count H m),count H m
    rw [sum_filter]
    calc
      _ ≤ ∑ m∈I, ((3:ℝ)*H + if 3*(H:ℝ)≤count H m then count H m else 0) := by
        apply sum_le_sum;intro m _
        split_ifs with h
        · linarith
        · linarith
      _ = _ := by simp [sum_add_distrib]
  have lower : (H:ℝ)^2/40 ≤ ∑ m∈G,count H m := by
    nlinarith only [main,hmass,hsum,mul_le_mul_of_nonneg_right hn hH.le,sq_nonneg (H:ℝ)]
  have hG : G ⊆ Ioc M (M+H) := (filter_subset _ _).trans (filter_subset _ _)
  have energy : ∑ m∈G,(count H m)^2 ≤ C*(H:ℝ)^3 :=
    (sum_le_sum_of_subset_of_nonneg hG (fun _ _ _ => sq_nonneg _)).trans (h2 M hlo hhi)
  have cs := sum_mul_sq_le_sq_mul_sq G (fun _ => (1:ℝ)) (count H)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  have row : ((H:ℝ)^2/40)^2 ≤ (G.card:ℝ)*(C*(H:ℝ)^3) :=
    (pow_le_pow_left₀ (by positivity) lower 2).trans (cs.trans
      (mul_le_mul_of_nonneg_left energy (Nat.cast_nonneg _)))
  have row' : (H:ℝ)*(H:ℝ)^3 ≤ (40^2*C*(G.card:ℝ))*(H:ℝ)^3 := by
    nlinarith only [row]
  have scaled := (mul_le_mul_iff_left₀ (pow_pos hH 3)).mp row'
  change 1/(40^2*C)*(H:ℝ) ≤ (G.card:ℝ)
  field_simp [hC.ne']
  linarith only [scaled]

theorem positive_proportion_many_prime_gaps :
    ∃ δ:ℝ,0<δ ∧ ∀ᶠ X:ℕ in atTop, let H:=width X
      ∀ M:ℕ,X≤M → M≤2*X →
        δ*(H:ℝ) ≤ (((centers M H).filter (fun m=>
          (3/8:ℝ)*H/(Real.log X)^3 ≤ ((primeGaps H m).card:ℝ))).card:ℝ) := by
  classical
  obtain ⟨δ,hδ,hgood⟩ := positive_proportion_centers
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hgood,eventually_ge_atTop (5:ℕ)] with X hx hX
  intro H M hlo hhi
  apply (hx M hlo hhi).trans
  exact_mod_cast card_le_card (show goodPrimeCenters M H ⊆ (centers M H).filter _ from by
    intro m hm
    obtain ⟨hm,hr⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨hm,?_⟩
    have hu:=center_count_le_card X M H m hX (width_le (by omega)) hhi hm
    have hL:0<Real.log (X:ℝ):= Real.log_pos (by exact_mod_cast (show 1<X by omega))
    apply (div_le_iff₀ (pow_pos hL _)).mpr
    nlinarith only [hu,hr])

end PrimeHalfGap.Dispersion.Geometry
end

/- CenterProbabilityReduction.  -/
section
open Finset Filter
namespace PrimeHalfGap.Dispersion.Geometry

def SparseUpperExcess : Prop :=
  ∀ t:ℝ, 0<t → ∀ δ:ℝ, 0<δ → ∀ᶠ X:ℕ in atTop, let H:=width X
    ∀ M:ℕ, X≤M → M≤2*X →
      (((centers M H).filter (fun m=> (H:ℝ)*(localModel X m+t)<count H m)).card:ℝ) ≤ δ*H

def CountThirdBound : Prop :=
  ∃ C:ℝ, 0<C ∧ ∀ᶠ X:ℕ in atTop, ∀ M:ℕ,X≤M → M≤2*X →
    ∑ m∈centers M (width X),(count (width X) m)^3 ≤ C*(width X:ℝ)^4

private theorem prime_count_nonneg (H m:ℕ) : 0≤count H m := by
  apply sum_nonneg
  intro d _
  have w (x:ℕ) : 0≤weight x := by unfold weight;split <;> positivity
  exact mul_nonneg (mul_nonneg (w _) (w _)) (w _)

theorem sparse_upper_of_frozen (h:FrozenHalfGapStatement) : SparseUpperExcess := by
  change ∀ ε:ℝ, 0<ε → ∃ X₀:ℕ,10≤X₀ ∧ ∀ X≥X₀,∀ M:ℕ,X≤M → M≤2*X →
    variance X M (width X)≤ ε*(width X:ℝ)^3 at h
  intro t ht δ hδ
  obtain ⟨N,_,hN⟩:=h (δ*t^2) (by positivity)
  filter_upwards [eventually_ge_atTop N,Wheel.width_tendsto_atTop.eventually_ge_atTop 1] with X hX hpos
  intro H M hlo hhi
  let B:=(centers M H).filter (fun m=> (H:ℝ)*(localModel X m+t)<count H m)
  have hH:0<(H:ℝ) := by exact_mod_cast (show 0<H from hpos)
  have markov : (B.card:ℝ)*(t*H)^2 ≤ variance X M H := calc
    _ = ∑ _m∈B,(t*H)^2 := by simp
    _ ≤ ∑ m∈B,(count H m - (H:ℝ)*localModel X m)^2 := by
      apply sum_le_sum; intro m hm
      have hx: (H:ℝ)*(localModel X m+t)<count H m := (mem_filter.mp hm).2
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hx]) 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>sq_nonneg _)
  apply (le_of_mul_le_mul_right (a:=(t*H)^2) _ (by positivity))
  have hh:=hN X hX M hlo hhi
  change variance X M H≤δ*t^2*(H:ℝ)^3 at hh
  exact markov.trans (hh.trans_eq (by ring))

theorem second_upper_of_sparse (hc:CountThirdBound) (h:SparseUpperExcess) : SixPrimeUpper := by
  classical
  obtain ⟨C,hC,hcube⟩ := hc
  intro ε hε
  let K:=1+3*C/ε
  have hK:0<K := by dsimp [K];positivity
  let t:=ε/(6*K)
  let δ:=ε/(3*K^2)
  have ht:0<t := by dsimp [t];positivity
  have hδ:0<δ := by dsimp [δ];positivity
  filter_upwards [hcube,h t ht δ hδ,Wheel.width_tendsto_atTop.eventually_ge_atTop 1] with X h3 hsmall hw
  intro H M hlo hhi
  have hH:0<(H:ℝ) := by exact_mod_cast (show 0<H from hw)
  let I:=centers M H
  let R:=count H
  let S:=fun m=>(H:ℝ)*localModel X m
  let B:=I.filter (fun m=> (H:ℝ)*(localModel X m+t)<R m)
  have hn:(I.card:ℝ)≤H := by exact_mod_cast
    (show I.card≤H from (card_filter_le ..).trans (by simp))
  have hB: (B.card:ℝ)≤δ*H := hsmall M hlo hhi
  have point (m:ℕ) : R m^2 ≤ (S m)^2+2*K*t*(H:ℝ)^2 +
      (if (H:ℝ)*(localModel X m+t)<R m then K^2*(H:ℝ)^2 else 0) + R m^3/(K*H) := by
    have hR:0≤R m := prime_count_nonneg H m
    have hp:0≤R m^3/(K*H) := by positivity
    have he:0≤2*K*t*(H:ℝ)^2 := by positivity
    have hi:0≤(if (H:ℝ)*(localModel X m+t)<R m then K^2*(H:ℝ)^2 else 0) := by split <;> positivity
    by_cases large : K*(H:ℝ) ≤ R m
    · have tail : R m^2 ≤ R m^3/(K*H) := by
        apply (le_div_iff₀ (by positivity)).mpr
        nlinarith only [mul_le_mul_of_nonneg_left large (sq_nonneg (R m))]
      linarith only [tail,he,hi,sq_nonneg (S m)]
    · have cap:R m≤K*H := le_of_lt (lt_of_not_ge large)
      split_ifs with bad
      · have lim := pow_le_pow_left₀ hR cap 2
        nlinarith only [lim,sq_nonneg (S m),he,hp]
      · have small:R m-S m≤t*H := by dsimp [S]; have bad := le_of_not_gt bad;linarith only [bad]
        nlinarith only [sq_nonneg (R m-S m),mul_le_mul_of_nonneg_left small hR,
          mul_le_mul_of_nonneg_right cap (show 0≤t*(H:ℝ) by positivity),hp]
  have hb : (∑ m∈I,if (H:ℝ)*(localModel X m+t)<R m then K^2*(H:ℝ)^2 else 0) =
      (B.card:ℝ)*(K^2*(H:ℝ)^2) := by rw [← sum_filter];simp [B]
  have sumub := sum_le_sum (s:=I) (fun m _ => point m)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_div,hb] at sumub
  have tail : (∑m∈I,R m^3)/(K*H) ≤ (C/K)*(H:ℝ)^3 := by
    apply (div_le_iff₀ (by positivity)).mpr
    exact (h3 M hlo hhi).trans_eq (by change C*(H:ℝ)^4 = _;field_simp)
  have ck : C/K ≤ ε/3 := by
    apply (div_le_iff₀ hK).mpr
    dsimp [K];field_simp;linarith only [hε]
  have first:2*K*t=ε/3 := by dsimp [t];field_simp;ring
  have second:δ*K^2=ε/3 := by dsimp [δ];field_simp
  have sparse := mul_le_mul_of_nonneg_right hB (show 0≤K^2*(H:ℝ)^2 by positivity)
  have total := mul_le_mul_of_nonneg_right hn (show 0≤2*K*t*(H:ℝ)^2 by positivity)
  have id : ∑m∈I,(S m)^2=(H:ℝ)^2*(∑m∈I,(localModel X m)^2) := by simp [S,mul_pow,mul_sum]
  rw [id] at sumub
  have smalltot: δ*(H:ℝ)*(K^2*(H:ℝ)^2)=(ε/3)*(H:ℝ)^3 := by rw [←second];ring
  rw [smalltot] at sparse
  rw [first] at total sumub
  apply (sum_le_sum (s:=I) (g:=fun m=>R m^2) (fun m _=>?_)).trans
  · nlinarith only [sumub,tail,total,sparse,mul_le_mul_of_nonneg_right ck (pow_nonneg hH.le 3)]
  · rw [show R m=count H m from rfl,square_count_eq]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _=>sq_nonneg _)

theorem frozen_iff_sparse_upper_given_third (h:CountThirdBound) : FrozenHalfGapStatement ↔ SparseUpperExcess :=
  ⟨sparse_upper_of_frozen,fun hs=>frozen_iff_off_diagonal_six.mpr (second_upper_of_sparse h hs)⟩

end PrimeHalfGap.Dispersion.Geometry
end

/- CenterDeficitReduction.  -/
section
open Finset Filter
namespace PrimeHalfGap.Dispersion.Geometry

def SparseCenterDeficit : Prop :=
  ∀ t:ℝ, 0<t → ∀ δ:ℝ, 0<δ → ∀ᶠ X:ℕ in atTop, let H:=width X
    ∀ M:ℕ, X≤M → M≤2*X →
      (((centers M H).filter (fun m=> count H m < (H:ℝ)*(localModel X m-t))).card:ℝ) ≤ δ*H

def CenterAbsoluteFirst : Prop :=
  ∀ ε:ℝ, 0<ε → ∀ᶠ X:ℕ in atTop, ∀ M:ℕ,X≤M → M≤2*X →
    ∑m∈centers M (width X), |count (width X) m-(width X:ℝ)*localModel X m| ≤ ε*(width X:ℝ)^2

private theorem lower_tail_to_absolute (I:Finset ℕ) (f:ℕ→ℝ) (H C t δ:ℝ)
    (hH:0≤H) (hC:0≤C) (ht:0≤t) (hδ:0≤δ)
    (hn:(I.card:ℝ)≤H) (he:∑m∈I,(f m)^2 ≤ C*H^3)
    (hs:(((I.filter (fun m=> f m < -t*H)).card):ℝ) ≤ δ*H) :
    ∑m∈I, |f m| ≤ |∑m∈I,f m| + 2*(t+Real.sqrt (δ*C))*H^2 := by
  classical
  let B:=I.filter (fun m=>f m < -t*H)
  have energy : ∑m∈B, |f m|^2 ≤ C*H^3 := by
    simp only [sq_abs]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>sq_nonneg _)).trans he
  have cs:=sum_mul_sq_le_sq_mul_sq B (fun _=>(1:ℝ)) (fun m=>|f m|)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  have tail : ∑m∈B,|f m| ≤ Real.sqrt (δ*C)*H^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ _ := cs
      _ ≤ (δ*H)*(C*H^3) :=
        mul_le_mul hs energy (sum_nonneg fun _ _=>sq_nonneg _) (by positivity)
      _ = _ := by rw [mul_pow,Real.sq_sqrt (mul_nonneg hδ hC)];ring
  have row (m:ℕ) : |f m| ≤ f m + 2*(t*H) + 2*(if f m < -t*H then |f m| else 0) := by
    have hp : 0≤t*H := mul_nonneg ht hH
    split_ifs with bad
    · rw [abs_of_neg (by linarith only [bad,hp])];linarith
    · rw [mul_zero,add_zero,abs_le];constructor <;> linarith
  have sum:=sum_le_sum (s:=I) (fun m _=>row m)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,←sum_filter] at sum
  change ∑m∈I,|f m| ≤ (∑m∈I,f m)+(I.card:ℝ)*(2*(t*H))+2*(∑m∈B,|f m|) at sum
  nlinarith only [sum,tail,le_abs_self (∑m∈I,f m),mul_le_mul_of_nonneg_right hn (show 0≤2*(t*H) by positivity)]

theorem absolute_first_of_sparse_deficit (h : SparseCenterDeficit) : CenterAbsoluteFirst := by
  obtain ⟨C,hC,v⟩:=SixSieve.actual_variance_uniform
  intro ε hε
  let δ:=(ε/8)^2/C
  have hd:0<δ := by dsimp [δ];positivity
  filter_upwards [v,full_unweighted_prime_first (ε/2) (by positivity),h (ε/8) (by positivity) δ hd] with X hv hf hb
  intro M hM hMX
  let H:=width X
  let I:=centers M H
  let f:=fun m=>count H m-(H:ℝ)*localModel X m
  have hz : I.filter (fun m=>f m < -(ε/8)*(H:ℝ)) =
      I.filter (fun m=>count H m < (H:ℝ)*(localModel X m-ε/8)) := by
    apply filter_congr;intro m _;dsimp only [f];constructor <;> intro hh <;> linarith only [hh]
  have hn:(I.card:ℝ)≤H := by exact_mod_cast
    (show I.card≤H from (card_filter_le ..).trans (by simp))
  have T:= lower_tail_to_absolute I f H C (ε/8) δ (Nat.cast_nonneg _) hC.le (by positivity) hd.le
    hn (hv M hM hMX) (by rw [hz];exact hb M hM hMX)
  have sq : Real.sqrt (δ*C) = ε/8 := by
    rw [show δ*C=(ε/8)^2 by dsimp [δ];field_simp,Real.sqrt_sq (by positivity)]
  rw [sq] at T
  have first:=hf M hM hMX
  change |∑m∈I,f m|≤ε/2*(H:ℝ)^2 at first
  change ∑m∈I,|f m|≤ε*(H:ℝ)^2
  linarith only [T,first]

theorem sparse_upper_of_absolute_first (h:CenterAbsoluteFirst) : SparseUpperExcess := by
  intro t ht δ hδ
  filter_upwards [h (δ*t) (by positivity),Wheel.width_tendsto_atTop.eventually_ge_atTop 1] with X hx hw
  intro H M hlo hhi
  let I:=centers M H
  let B:=I.filter (fun m=> (H:ℝ)*(localModel X m+t)<count H m)
  have hH:0<(H:ℝ) := by exact_mod_cast (show 0<H from hw)
  have bd : (B.card:ℝ)*(t*H) ≤ δ*t*(H:ℝ)^2 := calc
    _ = ∑ _m∈B,t*(H:ℝ) := by simp
    _ ≤ ∑m∈B,|count H m-(H:ℝ)*localModel X m| := by
      apply sum_le_sum;intro m hm
      have h:= (mem_filter.mp hm).2
      change (H:ℝ)*(localModel X m+t)<count H m at h
      exact (show t*(H:ℝ)≤count H m-(H:ℝ)*localModel X m by linarith only [h]).trans (le_abs_self _)
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>abs_nonneg _)).trans (hx M hlo hhi)
  apply (le_of_mul_le_mul_right (a:=t*(H:ℝ)) _ (by positivity))
  nlinarith only [bd]

theorem frozen_of_sparse_deficit_given_third (h3:CountThirdBound) (h:SparseCenterDeficit) : FrozenHalfGapStatement :=
  (frozen_iff_sparse_upper_given_third h3).mpr (sparse_upper_of_absolute_first (absolute_first_of_sparse_deficit h))

end PrimeHalfGap.Dispersion.Geometry
end
