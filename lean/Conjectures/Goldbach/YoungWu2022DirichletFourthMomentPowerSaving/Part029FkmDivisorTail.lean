import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part025OppositeIntervalTransform
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part022SignedRayDecay
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part002EstermannDual
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part009WeightDecay
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part015OppositeHaarChord

-- FkmDivisorTail
section
open Finset Real
open scoped ComplexConjugate
namespace YoungWu

private theorem physical_size : ∃ C : ℝ,0≤C ∧ ∀ {p n : ℕ},0<p → 0<n → ∀ s : Bool,
    ‖hurwitzMellinAreaWeight p s n‖≤C*(1+log p)/sqrt n := by
  obtain ⟨C,cp,ws⟩:=hurwitz_mellin_signed_window_variation
  refine ⟨C,cp,fun {p n} pp np s=>?_⟩
  have p1 : (1:ℝ)≤p := by exact_mod_cast pp
  have n1 : (1:ℝ)≤n := by exact_mod_cast np
  have bound:=ws (k:=1) (H:=n) (B:=n) pp (by decide) np le_rfl (by omega) s
  have e : hurwitzMellinSignedRayWeight p ((n,1),s)=hurwitzMellinAreaWeight p s n := by
    simp only [hurwitzMellinSignedRayWeight,hurwitzMellinParityWeight,hurwitzRayArea,mul_one,hurwitzMellinAreaWeight]
  have ll : max 0 (log ((p:ℝ)/n))≤log p := max_le (log_nonneg p1)
    (log_le_log (div_pos (Nat.cast_pos.mpr pp) (Nat.cast_pos.mpr np)) (div_le_self (Nat.cast_nonneg _) n1))
  simp only [hurwitzWindowVariation,Ioc_eq_empty (by omega : ¬n<n-1),sum_empty,add_zero,e,Nat.cast_one,mul_one] at bound
  exact bound.trans (by gcongr)

private theorem farey_scale {η : ℝ} (ep : 0<η) : ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime]
    (s : Bool) {D : ℝ},1≤D → ∀ (S : Finset ((ℕ×ℕ)×(ℕ×ℕ))), (∀ z∈S,let a:=hurwitzCrossProducts z
      0<a.1 ∧ 0<a.2 ∧ a.1≠a.2 ∧ (a.2:ZMod p)=(if s then -(a.1:ZMod p) else a.1) ∧
      (a.1:ℝ)*a.2≤((p:ℝ)/D)^2) →
    (∑ z∈S,1/sqrt (((z.1.1*z.1.2:ℕ):ℝ)*(z.2.1*z.2.2:ℕ)))≤C*(p:ℝ)^η/D := by
  obtain ⟨C,cp,W⟩:=hurwitz_farey_cross_mass ep
  refine ⟨C,cp,fun p _ s {D} d1 S ok=>?_⟩
  let P:ℝ:=p
  have p1 : 1<P := by dsimp only [P];exact_mod_cast (Fact.out : p.Prime).one_lt
  have pp:=zero_lt_one.trans p1
  have dp:=zero_lt_one.trans_le d1
  let δ:=Real.logb P D
  have d0 : 0≤δ := Real.logb_nonneg p1 d1
  have eq : P^δ=D := Real.rpow_logb pp p1.ne' dp
  have neg : P^(-δ)=D⁻¹ := by rw [rpow_neg pp.le,eq]
  have cap : P^(2-2*δ)=(P/D)^2 := by
    rw [show 2-2*δ=(1+-δ)*(2:ℕ) by push_cast;ring,rpow_mul pp.le,rpow_natCast,rpow_add pp,rpow_one,neg,div_eq_mul_inv]
  have h:=W p s d0 S (fun z hz=>by rw [cap];exact ok z hz)
  apply h.trans_eq
  change C*P^(-δ+η)=_
  rw [rpow_add pp,neg];ring

theorem hurwitz_fkm_large_divisor_collisions {ε : ℝ} (ep : 0<ε) :
    ∃ C : ℝ,0≤C ∧ ∀ (p d e : ℕ) [Fact p.Prime],0<d → 0<e → ∀ (sgn s t : Bool) {D : ℝ},1≤D →
    ∀ (S : Finset ((ℕ×ℕ)×(ℕ×ℕ))), (∀ z∈S,let a:=hurwitzCrossProducts z
      0<a.1 ∧ 0<a.2 ∧ a.1≠a.2 ∧ (a.2:ZMod p)=(if sgn then -(a.1:ZMod p) else a.1) ∧
      (a.1:ℝ)*a.2≤((p:ℝ)/D)^2) →
    (∑ z∈S,‖hurwitzMellinAreaWeight p s (d^2*(z.1.1*z.1.2))‖*‖hurwitzMellinAreaWeight p t (e^2*(z.2.1*z.2.2))‖)
      ≤ C*(p:ℝ)^ε/((d:ℝ)*e*D) := by
  let η:=ε/2
  have hp:0<η := by dsimp [η];linarith
  obtain ⟨A,ap,wt⟩:=physical_size
  obtain ⟨C,cp,far⟩:=farey_scale hp
  let T:=(1+6/η)^6
  have t0 : 0≤T := by dsimp [T];positivity
  refine ⟨A^2*C*T,by positivity,fun p d e _ dp e0 sgn s t {D} d1 S ok=>?_⟩
  have pr:=(Fact.out : p.Prime).pos
  have p0:=Nat.cast_pos (α:=ℝ).mpr pr
  have p1 : (1:ℝ)≤p := by exact_mod_cast pr
  let L:=1+log (p:ℝ)
  have l1 : 1≤L := by dsimp only [L];linarith [log_nonneg p1]
  have pw : L^2≤T*(p:ℝ)^η := (pow_le_pow_right₀ l1 (by decide : 2≤6)).trans (hurwitz_log_six hp p1)
  let G:=A^2*L^2/((d:ℝ)*e)
  have gp : 0≤G := by dsimp only [G];positivity
  have h:=mul_le_mul_of_nonneg_left (far p sgn d1 S ok) gp
  apply le_trans _ (h.trans ?_)
  · rw [mul_sum];apply sum_le_sum;intro z hz
    obtain ⟨a,b,_,_,_⟩:=ok z hz
    have positive (i j : ℕ) (ij : 0 < i*j) : 0 < i ∧ 0<j := by
      constructor
      · apply Nat.pos_of_ne_zero;intro eq;rw [eq,zero_mul] at ij;exact (lt_irrefl _ ij)
      · apply Nat.pos_of_ne_zero;intro eq;rw [eq,mul_zero] at ij;exact (lt_irrefl _ ij)
    have a': 0<z.1.1*z.1.2 := Nat.mul_pos (positive _ _ a).1 (positive _ _ b).2
    have b': 0<z.2.1*z.2.2 := Nat.mul_pos (positive _ _ b).1 (positive _ _ a).2
    have h1:=wt pr (Nat.mul_pos (pow_pos dp 2) a') s
    have h2:=wt pr (Nat.mul_pos (pow_pos e0 2) b') t
    apply (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq
    push_cast;rw [sqrt_mul (sq_nonneg _),sqrt_mul (sq_nonneg _),sqrt_sq (Nat.cast_nonneg d),sqrt_sq (Nat.cast_nonneg e)]
    dsimp only [G,L];rw [sqrt_mul (by positivity : (0:ℝ)≤z.1.1*z.1.2)];ring
  · dsimp only [G]
    have v:=mul_le_mul_of_nonneg_left pw (show (0:ℝ)≤A^2*C*(p:ℝ)^η/((d:ℝ)*e*D) by positivity)
    rw [show ε=η+η by dsimp only [η];ring,rpow_add p0]
    calc
      _=A^2*C*(p:ℝ)^η/((d:ℝ)*e*D)*L^2 := by ring
      _≤_ := v
      _=_ := by ring

end YoungWu
end

-- FkmIndependentTail
section
open Finset Real
namespace YoungWu

open private hz_sum_invsqrt from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part002EstermannDual

private theorem mass {C : ℝ} (cp : 0≤C) (wt : ∀ {p n : ℕ},0<p → 0<n → ∀ s : Bool,
    ‖hurwitzMellinAreaWeight p s n‖≤C*(1+log p)/sqrt n) {p d : ℕ}
    (pp : 0<p) (dp : 0<d) (M B : ℕ) (s : Bool) :
    (∑ m∈Icc 1 (M/d),∑ h∈Icc 1 (B/d),‖hurwitzMellinAreaWeight p s (d^2*(h*m))‖)≤
      4*C*(1+log p)*sqrt (M:ℝ)*sqrt (B:ℝ)/(d:ℝ)^2 := by
  have p1 : (1:ℝ)≤p := by exact_mod_cast pp
  let T:=C*(1+log p)/(d:ℝ)
  have t0 : 0≤T := by dsimp only [T];positivity [log_nonneg p1]
  have dr:=Nat.cast_pos (α:=ℝ).mpr dp
  have sub (n : ℕ) : sqrt ((n/d:ℕ):ℝ)≤ sqrt (n:ℝ)/sqrt (d:ℝ) := by
    rw [←sqrt_div (Nat.cast_nonneg _)]
    apply sqrt_le_sqrt;apply (le_div_iff₀ dr).mpr;exact_mod_cast Nat.div_mul_le_self n d
  calc
    _ ≤ ∑ m∈Icc 1 (M/d),∑ h∈Icc 1 (B/d),T*((1/sqrt (m:ℝ))*(1/sqrt (h:ℝ))) := by
      apply sum_le_sum;intro m hm;apply sum_le_sum;intro h hh
      have e:=wt pp (Nat.mul_pos (pow_pos dp 2) (Nat.mul_pos (mem_Icc.mp hh).1 (mem_Icc.mp hm).1)) s
      apply e.trans_eq
      push_cast;rw [sqrt_mul (sq_nonneg _),sqrt_sq dr.le,sqrt_mul (Nat.cast_nonneg _)]
      dsimp only [T];ring
    _ = T*((∑ m∈Icc 1 (M/d),1/sqrt (m:ℝ))*(∑ h∈Icc 1 (B/d),1/sqrt (h:ℝ))) := by simp only [mul_sum,sum_mul];rw [sum_comm (s:=Icc 1 (B/d)) (t:=Icc 1 (M/d))]
    _ ≤ T*((2*(sqrt (M:ℝ)/sqrt (d:ℝ)))*(2*(sqrt (B:ℝ)/sqrt (d:ℝ)))) := by
      apply mul_le_mul_of_nonneg_left _ t0
      exact mul_le_mul ((hz_sum_invsqrt _).trans (by gcongr;exact sub M)) ((hz_sum_invsqrt _).trans (by gcongr;exact sub B))
        (sum_nonneg fun _ _=>by positivity) (by positivity)
    _ = _ := by dsimp only [T];field_simp [(sqrt_pos.mpr dr).ne',dr.ne'];rw [sq_sqrt dr.le];ring

theorem hurwitz_fkm_large_divisor_density {ε : ℝ} (ep : 0<ε) :
    ∃ C : ℝ,0≤C ∧ ∀ (p d e M B U E : ℕ) [Fact p.Prime],0<d → 0<e → ∀ {W : ℝ},0≤W →
      ((sqrt (M:ℝ)*sqrt (B:ℝ))*(sqrt (U:ℝ)*sqrt (E:ℝ)))≤W*p → ∀ s t : Bool,
      ((p:ℝ)-1)⁻¹*(∑ m∈Icc 1 (M/d),∑ h∈Icc 1 (B/d),‖hurwitzMellinAreaWeight p s (d^2*(h*m))‖)*
        (∑ u∈Icc 1 (U/e),∑ v∈Icc 1 (E/e),‖hurwitzMellinAreaWeight p t (e^2*(v*u))‖)≤
        C*W*(p:ℝ)^ε/((d:ℝ)*e)^2 := by
  obtain ⟨A,ap,wt⟩:=physical_size
  let T:=(1+6/ε)^6
  have t0 : 0≤T := by dsimp [T];positivity
  refine ⟨32*A^2*T,by positivity,fun p d e M B U E _ dp e0 {W} w0 cap s t=>?_⟩
  have pr:=(Fact.out:p.Prime)
  have p2 : 2≤(p:ℝ) := by exact_mod_cast pr.two_le
  have p0 : 0<(p:ℝ) := by linarith
  have p1 : 1≤(p:ℝ) := by linarith
  let L:=1+log (p:ℝ)
  have l1 : 1≤L := by dsimp only [L];linarith [log_nonneg p1]
  have pwr := (pow_le_pow_right₀ l1 (by decide : 2≤6)).trans (hurwitz_log_six ep p1)
  have den : ((p:ℝ)-1)⁻¹≤2/(p:ℝ) := by rw [←one_div,div_le_div_iff₀ (by linarith) p0];linarith
  have z:=mul_le_mul (mul_le_mul den (mass ap wt pr.pos dp M B s) (sum_nonneg fun _ _=>sum_nonneg fun _ _=>norm_nonneg _) (by positivity))
    (mass ap wt pr.pos e0 U E t) (sum_nonneg fun _ _=>sum_nonneg fun _ _=>norm_nonneg _) (by positivity [log_nonneg p1])
  apply z.trans
  let J:=32*A^2/((p:ℝ)*((d:ℝ)*e)^2)
  have j0 : 0≤J := by dsimp [J];positivity
  calc
    _ = J*(L^2*((sqrt (M:ℝ)*sqrt (B:ℝ))*(sqrt (U:ℝ)*sqrt (E:ℝ)))) := by dsimp only [J,L];ring
    _ ≤ J*((T*(p:ℝ)^ε)*(W*p)) := mul_le_mul_of_nonneg_left (mul_le_mul pwr cap (by positivity) (by positivity)) j0
    _ = _ := by dsimp only [J];field_simp [p0.ne']

end YoungWu
end

-- CenteredMellinReplacement
section
open Finset
open scoped ComplexConjugate Classical
namespace YoungWu

noncomputable def hurwitzCenteredPairSum (p : ℕ) [Fact p.Prime] (ρ : ℂ) (T : Finset ((ℕ×ℕ)×(ℕ×ℕ)))
    (s t : Bool) (W : HurwitzSignedRay→ℂ) : ℂ :=
  ∑ z∈T,(W (z.1,s)*conj (W (z.2,t)))*((if hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t) then 1 else 0)-ρ)

private theorem centered_split (p : ℕ) [Fact p.Prime] (ρ : ℂ) (T : Finset ((ℕ×ℕ)×(ℕ×ℕ)))
    (s t : Bool) (W : HurwitzSignedRay→ℂ) :
    hurwitzCenteredPairSum p ρ T s t W=
    (∑ z∈T.filter (fun z => hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t)),W (z.1,s)*conj (W (z.2,t)))-
    (∑ z∈T,W (z.1,s)*conj (W (z.2,t)))*ρ := by
  simp only [hurwitzCenteredPairSum,sum_filter,sum_mul,←sum_sub_distrib]
  apply sum_congr rfl;intro z _
  split <;> ring

theorem hurwitz_centered_mellin_replacement {B : ℝ} (bp : 0≤B) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] (T : Finset ((ℕ×ℕ)×(ℕ×ℕ))),T⊆hurwitzRayPairs p (p^2) →
    ∀ (s t : Bool) {ρ : ℂ},‖ρ‖≤1 →
    ‖hurwitzCenteredPairSum p ρ T s t (hurwitzSignedRayWeight p (p^2))-
      hurwitzCenteredPairSum p ρ T s t (hurwitzMellinSignedRayWeight p)‖≤C*(p:ℝ)^(-B) := by
  obtain ⟨D,dp,H⟩ := hurwitz_mellin_signed_pair_replacement bp
  refine ⟨2*D,by positivity,fun p _ T sub s t {ρ} rm => ?_⟩
  let X (U : Finset ((ℕ×ℕ)×(ℕ×ℕ))) (W : HurwitzSignedRay→ℂ) := ∑ z∈U,W (z.1,s)*conj (W (z.2,t))
  let F := T.filter (fun z => hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t))
  let W := hurwitzSignedRayWeight p (p^2)
  let M := hurwitzMellinSignedRayWeight p
  have f : ‖X F W-X F M‖≤D*(p:ℝ)^(-B) := H p F ((filter_subset ..).trans sub) s t
  have a : ‖X T W-X T M‖≤D*(p:ℝ)^(-B) := H p T sub s t
  rw [centered_split,centered_split]
  change ‖(X F W-X T W*ρ)-(X F M-X T M*ρ)‖≤_
  rw [show (X F W-X T W*ρ)-(X F M-X T M*ρ)=(X F W-X F M)-(X T W-X T M)*ρ by ring]
  apply (norm_sub_le ..).trans
  rw [norm_mul]
  exact (add_le_add f ((mul_le_of_le_one_right (norm_nonneg _) rm).trans a)).trans_eq (by ring)

end YoungWu
end

-- CrossMeanTotient
section
open Real MeasureTheory Finset
open scoped Classical
namespace YoungWu

theorem HurwitzCrossControl.totient {C:ℝ} {f:ℝ→ℝ} {a b M:ℕ} (h:HurwitzCrossControl C f)
    (ab:a≤b) (mp:0<M) (bm:b≤M):
    |(∑k∈Ioc a b,(k.totient:ℝ)/k*f k)-(6/π^2)*(∫x in (a:ℝ)..b,f x)|≤
      7*C*(1+log M):=by
  let G:=fun d:ℕ=>(∑k∈(Ioc a b).filter (fun k=>d∣k),f k)/(d:ℝ)
  have e:(∑k∈Ioc a b,(k.totient:ℝ)/k*f k)=
      ∑d∈Icc 1 M,(ArithmeticFunction.moebius d:ℝ)*G d:=by
    simp only [G,sum_div,sum_filter,mul_sum,ite_div,zero_div,mul_ite,mul_zero]
    rw [sum_comm (s:=Icc 1 M)]
    apply sum_congr rfl;intro k hk
    have kp:=Nat.zero_lt_of_lt (mem_Ioc.mp hk).1
    have m:(Icc 1 M).filter (fun d=>d∣k)=k.divisors:=by
      ext d;simp only [mem_filter,mem_Icc,Nat.mem_divisors]
      exact ⟨fun z=>⟨z.2,kp.ne'⟩,fun z=>⟨⟨Nat.pos_of_dvd_of_pos z.1 kp,
        (Nat.le_of_dvd kp z.1).trans ((mem_Ioc.mp hk).2.trans bm)⟩,z.1⟩⟩
    rw [←hurwitz_totient_moebius_fraction kp,←sum_filter,m,sum_mul]
    apply sum_congr rfl;intro d _;ring
  rw [e]
  apply hurwitz_cross_mu mp h.nonneg
  · intro d dp
    dsimp only [G]
    rw [sq,←div_div,←sub_div,abs_div,abs_of_pos (Nat.cast_pos.mpr dp:0<(d:ℝ)),←div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (h.grid dp ab) (Nat.cast_nonneg _)
  · exact (h.mass (Nat.cast_nonneg _) (Nat.cast_le.mpr ab)).trans
      (mul_le_mul_of_nonneg_left ((sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr bm)) h.nonneg)

noncomputable def hurwitzCrossLowerWidth (x X k:ℝ):ℝ:=max 0 (X-max x k)
noncomputable def hurwitzCrossUpperWidth (y Y l:ℝ):ℝ:=max 0 (min Y l-y)

theorem hurwitz_cross_width_lower {x X:ℝ} (x0:0≤x) (X0:0≤X):
    HurwitzCrossControl X (hurwitzCrossLowerWidth x X):=by
  apply HurwitzCrossControl.of_antitone X0 (by unfold hurwitzCrossLowerWidth;fun_prop)
  · intro k _
    rw [hurwitzCrossLowerWidth,abs_of_nonneg (le_max_left ..)]
    exact max_le X0 (sub_le_self _ (x0.trans (le_max_left ..)))
  · intro k _ l _ kl
    exact max_le_max le_rfl (sub_le_sub_left (max_le_max le_rfl kl) _)

theorem hurwitz_cross_width_upper {y Y:ℝ} (y0:0≤y) (Y0:0≤Y):
    HurwitzCrossControl Y (hurwitzCrossUpperWidth y Y):=by
  apply HurwitzCrossControl.of_monotone Y0 (by unfold hurwitzCrossUpperWidth;fun_prop)
  · intro l _
    rw [hurwitzCrossUpperWidth,abs_of_nonneg (le_max_left ..)]
    exact max_le Y0 ((sub_le_self _ y0).trans (min_le_left ..))
  · intro k _ l _ kl
    exact max_le_max le_rfl (sub_le_sub (min_le_min le_rfl kl) le_rfl)

private theorem cast_width (u v:ℕ):((u-v:ℕ):ℝ)=max 0 ((u:ℝ)-v):=by
  rcases le_total v u with h|h
  · rw [Nat.cast_sub h,max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr h))]

private theorem phi_cap {l:ℕ} (lp:0<l):(l.totient:ℝ)/l≤1:=
  (div_le_one (Nat.cast_pos.mpr lp)).mpr (Nat.cast_le.mpr (Nat.totient_le l))

private theorem shifted_width (A B y Y:ℕ):
    |(∑l∈Ioc (max A y) B,(l.totient:ℝ)/l*((min Y (l-1)-y:ℕ):ℝ))-
       (∑l∈Ioc A B,(l.totient:ℝ)/l*hurwitzCrossUpperWidth y Y l)|≤Y:=by
  have e:(Ioc (max A y) B)=(Ioc A B).filter (fun l=>y<l):=by
    ext l;simp only [mem_Ioc,mem_filter];omega
  rw [e,sum_filter,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine (sum_le_sum (g:=fun l:ℕ=>if l≤Y then (1:ℝ) else 0) ?_).trans ?_
  · intro l hl
    have lp:=Nat.zero_lt_of_lt (mem_Ioc.mp hl).1
    rw [hurwitzCrossUpperWidth,←Nat.cast_min,←cast_width]
    by_cases yl:y<l
    · rw [ite_eq_left yl,←mul_sub,abs_mul,abs_of_nonneg (show 0≤(l.totient:ℝ)/l by positivity)]
      by_cases ly:l≤Y
      · rw [ite_eq_left ly]
        have s:min Y l-y=min Y (l-1)-y+1:=by omega
        rw [s,Nat.cast_add,Nat.cast_one,sub_add_cancel_left,abs_neg,abs_one,mul_one]
        exact phi_cap lp
      · rw [ite_eq_right ly,show min Y (l-1)=min Y l by omega,sub_self,abs_zero,mul_zero]
    · rw [ite_eq_right yl,show min Y l-y=0 by omega,Nat.cast_zero,mul_zero,sub_zero,abs_zero]
      split <;>norm_num
  · rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have sub:((Ioc A B).filter (fun l=>l≤Y))⊆Ioc 0 Y:=by
      intro l hl;exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp hl).1).1,(mem_filter.mp hl).2⟩
    simpa only [Nat.card_Ioc, tsub_zero] using (Nat.cast_le (α:=ℝ)).mpr (card_le_card sub)

end YoungWu
end

-- CrossMeanIndependent
section
open Real MeasureTheory Finset
open scoped Classical
namespace YoungWu



noncomputable def hurwitzCrossMeanPerimeter (b B:ℕ):ℝ:=
  ((b:ℝ)+B)*(1+log (1+(b:ℝ)+B))

theorem hurwitz_cross_perimeter_nonneg (b B:ℕ):0≤hurwitzCrossMeanPerimeter b B:=
  mul_nonneg (by positivity) (add_nonneg zero_le_one (log_nonneg
    ((le_add_of_nonneg_right (Nat.cast_nonneg b)).trans (le_add_of_nonneg_right (Nat.cast_nonneg B)))))

noncomputable def hurwitzCrossTotientBox (p a b A B x X y Y:ℕ):ℝ:=
  (1/(p:ℝ))*(∑k∈Ioc a b,(k.totient:ℝ)/k*((X-max x k:ℕ):ℝ))*
     (∑l∈Ioc (max A y) B,(l.totient:ℝ)/l*((min Y (l-1)-y:ℕ):ℝ))

noncomputable def hurwitzCrossIndependentBox (p a b A B x X y Y:ℕ):ℝ:=
  (1/(p:ℝ))*((6/π^2)*(∫k in (a:ℝ)..b,hurwitzCrossLowerWidth x X k))*
    ((6/π^2)*(∫l in (A:ℝ)..B,hurwitzCrossUpperWidth y Y l))

theorem hurwitz_cross_mean_independent {a b A B:ℕ} (ab:a≤b) (AB:A≤B)
    (p x X y Y:ℕ):
    |hurwitzCrossTotientBox p a b A B x X y Y-hurwitzCrossIndependentBox p a b A B x X y Y|≤
       8*((X:ℝ)*Y/p)*hurwitzCrossMeanPerimeter b B:=by
  let M:=1+b+B
  let L:=1+log (M:ℝ)
  have mp:0<M:=by dsimp [M];omega
  have l1:1≤L:=le_add_of_nonneg_right (log_nonneg (by exact_mod_cast mp))
  have l0:=zero_le_one.trans l1
  have eq:hurwitzCrossMeanPerimeter b B=((b:ℝ)+B)*L:=by
    dsimp only [hurwitzCrossMeanPerimeter,L,M];push_cast;rfl
  let u:=∑k∈Ioc a b,(k.totient:ℝ)/k*((X-max x k:ℕ):ℝ)
  let v:=∑l∈Ioc (max A y) B,(l.totient:ℝ)/l*((min Y (l-1)-y:ℕ):ℝ)
  let u':=(6/π^2)*(∫k in (a:ℝ)..b,hurwitzCrossLowerWidth x X k)
  let v':=(6/π^2)*(∫l in (A:ℝ)..B,hurwitzCrossUpperWidth y Y l)
  have lo:=hurwitz_cross_width_lower (Nat.cast_nonneg x) (Nat.cast_nonneg X)
  have hi:=hurwitz_cross_width_upper (Nat.cast_nonneg y) (Nat.cast_nonneg Y)
  have left:|u-u'|≤7*(X:ℝ)*L:=by
    have e:=lo.totient ab mp (by dsimp [M];omega)
    simpa only [u,u',L,cast_width,Nat.cast_max,hurwitzCrossLowerWidth] using e
  have right:|v-v'|≤8*(Y:ℝ)*L:=by
    have e:=hi.totient AB mp (by dsimp [M];omega)
    apply (abs_sub_le _ _ _).trans ((add_le_add (shifted_width A B y Y) e).trans _)
    change (Y:ℝ)+7*Y*L≤_
    linarith only [le_mul_of_one_le_right (Nat.cast_nonneg Y) l1]
  have ub:|u|≤(X:ℝ)*b:=by
    apply (abs_sum_le_sum_abs ..).trans
    refine (sum_le_sum (g:=fun _:ℕ=>(X:ℝ)) ?_).trans ?_
    · intro k hk
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul (phi_cap (Nat.zero_lt_of_lt (mem_Ioc.mp hk).1))
        (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity) zero_le_one).trans_eq (by ring)
    · rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le ..)) (Nat.cast_nonneg _)
  have vb:|v'|≤(Y:ℝ)*B:=by
    have z:(6:ℝ)/π^2≤1:=(div_le_one (sq_pos_of_pos pi_pos)).mpr (by nlinarith [pi_gt_three])
    dsimp only [v'];rw [abs_mul,abs_of_nonneg (show (0:ℝ)≤6/π^2 by positivity)]
    apply (mul_le_mul z (hi.mass (Nat.cast_nonneg _) (Nat.cast_le.mpr AB)) (abs_nonneg _) zero_le_one).trans
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  change |1/(p:ℝ)*u*v-1/p*u'*v'|≤_
  rw [show 1/(p:ℝ)*u*v-1/p*u'*v'=1/p*(u*(v-v')+(u-u')*v') by ring,
      abs_mul,abs_of_nonneg (show 0≤1/(p:ℝ) by positivity),eq]
  have lhs:=abs_add_le (u*(v-v')) ((u-u')*v')
  rw [abs_mul,abs_mul] at lhs
  have l:=mul_le_mul ub right (abs_nonneg _) (by positivity)
  have r:=mul_le_mul left vb (abs_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left (lhs.trans (add_le_add l r)) (by positivity:0≤1/(p:ℝ))).trans ?_
  rw [show 8*((X:ℝ)*Y/p)*(((b:ℝ)+B)*L)=
    1/p*(X*b*(8*(Y:ℝ)*L)+7*X*L*((Y:ℝ)*B))+1/p*(X*Y*B*L) by ring]
  exact le_add_of_nonneg_right (by positivity)

end YoungWu
end

-- CrossMeanEndpoint
section
open Real MeasureTheory Finset
open scoped Classical
namespace YoungWu

open private upper lower chord_eq from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part025OppositeIntervalTransform
open private harmonic_bound from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part009WeightDecay

private theorem step_point {k l:ℝ} (kp:0<k) (lp:0<l) (m x X y Y:ℝ) (s:Bool):
    |hurwitzCrossChordWindow m 1 x X y Y s k l-
     hurwitzCrossChordWindow m 0 x X y Y s k l|≤l⁻¹:=by
  have p:0≤l⁻¹:=by positivity
  have d:|min Y (l-1)/l-min Y (l-0)/l|≤l⁻¹:=by
    rw [←sub_div,abs_div,abs_of_pos lp,←one_div]
    apply div_le_div_of_nonneg_right _ lp.le
    apply (abs_min_sub_min_le_max ..).trans
    norm_num
  rw [chord_eq kp lp,chord_eq kp lp]
  apply (abs_max_sub_max_le_max ..).trans
  simp only [sub_self,abs_zero]
  apply max_le p
  cases s
  · simp only [lower,upper,Bool.false_eq_true,ite_false,sub_sub_sub_cancel_right]
    exact (abs_min_sub_min_le_max ..).trans (max_le (by simpa using p) d)
  · simp only [lower,upper,ite_true,sub_sub_sub_cancel_left]
    rw [abs_sub_comm]
    apply (abs_max_sub_max_le_max ..).trans
    exact max_le (by simpa using p) (by rw [neg_sub_neg,abs_sub_comm];exact d)

theorem hurwitz_cross_endpoint {a b A B:ℕ} (ab:a≤b) (AB:A≤B)
    {y:ℝ} (y0:0≤y) (m x X Y:ℝ) (s:Bool):
    |hurwitzCrossMeanIntegral (hurwitzCrossChordWindow m 1 x X y Y s) a b A B-
     hurwitzCrossMeanIntegral (hurwitzCrossChordWindow m 0 x X y Y s) a b A B|≤
       85*hurwitzCrossMeanPerimeter b B:=by
  let F:=fun δ:ℝ=>hurwitzCrossChordWindow m δ x X y Y s
  let I:=fun δ:ℝ=>hurwitzCrossMeanIntegral (F δ) a b A B
  let S:=fun δ:ℝ=>∑k∈Ioc a b,∑l∈Ioc A B,F δ k l
  let L:=1+log (1+(b:ℝ)+B)
  have l1:1≤L:=le_add_of_nonneg_right (log_nonneg
    ((le_add_of_nonneg_right (Nat.cast_nonneg b)).trans (le_add_of_nonneg_right (Nat.cast_nonneg B))))
  have l0:=zero_le_one.trans l1
  have err (δ:ℝ) (d0:0≤δ):|S δ-I δ|≤42*((b:ℝ)+B):=by
    have t:=(hurwitz_cross_chord_regular d0 y0 m x X Y s).grid ab AB Nat.one_pos Nat.one_pos
    norm_num [hurwitzCrossGrid] at t
    exact t
  have row (k:ℕ) (hk:k∈Ioc a b):|(∑l∈Ioc A B,F 1 k l)-(∑l∈Ioc A B,F 0 k l)|≤L:=by
    rw [←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    have h (l:ℕ) (hl:l∈Ioc A B):|F 1 k l-F 0 k l|≤(l:ℝ)⁻¹:=
      step_point (Nat.cast_pos.mpr (Nat.zero_lt_of_lt (mem_Ioc.mp hk).1))
        (Nat.cast_pos.mpr (Nat.zero_lt_of_lt (mem_Ioc.mp hl).1)) m x X y Y s
    apply (sum_le_sum h).trans
    have sub:Ioc A B⊆Icc 1 (1+b+B):=by
      intro l hl;obtain ⟨_,_⟩:=mem_Ioc.mp hl;apply mem_Icc.mpr;omega
    apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>by positivity)).trans
    simpa only [L,Nat.cast_add,Nat.cast_one] using harmonic_bound (1+b+B)
  have d:|S 1-S 0|≤((b:ℝ)+B)*L:=by
    dsimp only [S];rw [←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum row).trans _)
    rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.sub_le ..)).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg _))) l0
  change |I 1-I 0|≤_
  apply (abs_sub_le _ (S 1) _).trans
  rw [abs_sub_comm (I 1)]
  apply (add_le_add (err 1 zero_le_one)
    ((abs_sub_le _ (S 0) _).trans (add_le_add d (err 0 le_rfl)))).trans
  change _≤85*(((b:ℝ)+B)*L)
  linarith only [le_mul_of_one_le_right (by positivity:0≤(b:ℝ)+B) l1]

end YoungWu
end

-- ReciprocityGain
section
open Real Finset Fkm2014Kl
namespace YoungWu

open private folding_cost Fourier_endpoint from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part015OppositeHaarChord

noncomputable def hurwitzReciprocityGainCost (P m u H V : ℝ) :=
  4 * m*u*sqrt H*P*sqrt P +
  (4*sqrt (m*u)*sqrt V*P*sqrt P + 4*m*u*P^2/sqrt P) *
    P^((1:ℝ)/4)*sqrt (3+2*log P)

noncomputable def hurwitzReciprocityGainProfile (P m u H V : ℝ) :=
  m*u*sqrt H/P + sqrt (m*u)*sqrt V*P^((1:ℝ)/4)/P + m*u*P^((1:ℝ)/4)/P

set_option maxHeartbeats 900000 in
theorem hurwitz_reciprocity_gain_packet_budget {p M U R S D : ℕ}
    (pp : 0<p) (mp : 0<M) (up : 0<U) (dr : D≤R) (rp : 0<R) (sp : 0<S)
    {H V : ℝ} (hp : 0≤H) (vp : 0≤V) :
    let P:ℝ:=p
    let N:=M*S*U
    let j:ℝ:=((min p (N+1):ℕ):ℝ)
    let w:ℝ:=(N/p+1:ℕ)
    let F:=min H (P/R)*min V (P/S)
    F*(w*(2*sqrt (D:ℝ)*j+2*(D:ℝ)*sqrt j*P^((1:ℝ)/4)*sqrt (3+2*log P))) ≤
      hurwitzReciprocityGainCost P M U H V := by
  intro P N j w F
  have P0 : 0<P := Nat.cast_pos.mpr pp
  have r0 : 0<(R:ℝ) := Nat.cast_pos.mpr rp
  have s0 : 0<(S:ℝ) := Nat.cast_pos.mpr sp
  have dR : (D:ℝ)≤R := Nat.cast_le.mpr dr
  have fR : 0 ≤ min H (P/R) := le_min hp (div_nonneg P0.le r0.le)
  have fS : 0 ≤ min V (P/S) := le_min vp (div_nonneg P0.le s0.le)
  have f0 : 0 ≤ F := mul_nonneg fR fS
  have fold:=folding_cost pp (Nat.mul_pos (Nat.mul_pos mp sp) up)
  change w*j ≤ 2*(N:ℝ) ∧ w*sqrt j ≤ 2*sqrt (N:ℝ)+2*(N:ℝ)/sqrt P at fold
  have n : (N:ℝ)=(M:ℝ)*U*S := by dsimp only [N];push_cast;ring
  have a:=Fourier_endpoint P0 hp r0
  have b:=Fourier_endpoint P0 vp s0
  have af:= (mul_le_mul_of_nonneg_left dR fR).trans a.1
  have asq:= (mul_le_mul_of_nonneg_left (sqrt_le_sqrt dR) fR).trans a.2
  have fa : F*sqrt D*(N:ℝ) ≤ (M:ℝ)*U*sqrt H*P*sqrt P := by
    rw [n]
    calc
      _ = (M:ℝ)*U*((min H (P/R)*sqrt D)*(min V (P/S)*S)) := by dsimp only [F];ring
      _ ≤ (M:ℝ)*U*((sqrt H*sqrt P)*P) :=
        mul_le_mul_of_nonneg_left (mul_le_mul asq b.1 (mul_nonneg fS s0.le) (by positivity)) (by positivity)
      _ = _ := by ring
  have fb : F*D*sqrt (N:ℝ) ≤ sqrt ((M:ℝ)*U)*sqrt V*P*sqrt P := by
    rw [n,sqrt_mul (by positivity : 0≤(M:ℝ)*U)]
    calc
      _ = sqrt ((M:ℝ)*U)*((min H (P/R)*D)*(min V (P/S)*sqrt S)) := by dsimp only [F];ring
      _ ≤ sqrt ((M:ℝ)*U)*(P*(sqrt V*sqrt P)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul af b.2 (mul_nonneg fS (sqrt_nonneg _)) P0.le) (sqrt_nonneg _)
      _ = _ := by ring
  have fc : F*D*(N:ℝ) ≤ (M:ℝ)*U*P^2 := by
    rw [n]
    calc
      _ = (M:ℝ)*U*((min H (P/R)*D)*(min V (P/S)*S)) := by dsimp only [F];ring
      _ ≤ (M:ℝ)*U*(P*P) :=
        mul_le_mul_of_nonneg_left (mul_le_mul af b.1 (mul_nonneg fS s0.le) P0.le) (by positivity)
      _ = _ := by ring
  let L:=P^((1:ℝ)/4)*sqrt (3+2*log P)
  have l0 : 0 ≤ L := mul_nonneg (rpow_nonneg P0.le _) (sqrt_nonneg _)
  calc
    _ = 2*(F*sqrt D)*(w*j)+2*(F*D)*(w*sqrt j)*L := by dsimp only [L];ring
    _ ≤ 2*(F*sqrt D)*(2*(N:ℝ))+2*(F*D)*(2*sqrt (N:ℝ)+2*(N:ℝ)/sqrt P)*L := by
      exact add_le_add (mul_le_mul_of_nonneg_left fold.1 (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left fold.2 (by positivity)) l0)
    _ = 4*(F*sqrt D*(N:ℝ))+(4*(F*D*sqrt (N:ℝ))+4*(F*D*(N:ℝ))/sqrt P)*L := by ring
    _ ≤ 4*((M:ℝ)*U*sqrt H*P*sqrt P)+(4*(sqrt ((M:ℝ)*U)*sqrt V*P*sqrt P)+4*((M:ℝ)*U*P^2)/sqrt P)*L := by
      gcongr
    _ = _ := by dsimp only [hurwitzReciprocityGainCost,L];ring

theorem hurwitz_reciprocity_gain_profile {P m u H V : ℝ} (p1 : 1≤P) (m0 : 0 ≤ m) (u0 : 0 ≤ u) :
    sqrt P*hurwitzReciprocityGainCost P m u H V ≤
    4*P^3*sqrt (3+2*log P)*hurwitzReciprocityGainProfile P m u H V := by
  let z:=P^((1:ℝ)/4)
  have pp:=zero_lt_one.trans_le p1
  have sp:=sqrt_pos.mpr pp
  let L:=sqrt (3+2*log P)
  have l1 : 1≤L := by apply (le_sqrt (by norm_num) (by linarith [log_nonneg p1])).mpr;linarith [log_nonneg p1]
  apply sub_nonneg.mp
  have eq : 4*P^3*L*hurwitzReciprocityGainProfile P m u H V-sqrt P*hurwitzReciprocityGainCost P m u H V =
      4*m*u*sqrt H*P^2*(L-1) := by
    unfold hurwitzReciprocityGainProfile hurwitzReciprocityGainCost
    change 4*P^3*L*(m*u*sqrt H/P+sqrt (m*u)*sqrt V*z/P+m*u*z/P)-
      sqrt P*(4*m*u*sqrt H*P*sqrt P+(4*sqrt (m*u)*sqrt V*P*sqrt P+4*m*u*P^2/sqrt P)*z*L)=_
    rw [←sq_sqrt pp.le,sqrt_sq (sqrt_nonneg _)]
    field_simp
    ring
  rw [eq]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr l1)

end YoungWu
end

-- ReciprocityGainPacket
section
open Real Finset Fkm2014Kl
open scoped Classical ComplexConjugate
namespace YoungWu

open private four_partition four_swap from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part022SignedRayDecay

theorem hurwitz_reciprocity_gain_packet {ε : ℝ} (ep : 0<ε) : ∃ C : ℝ,0<C ∧ ∀ (p M U : ℕ) [Fact p.Prime],
    M<p → 0<U → U≤p → ∀ (a : ZMod p),a≠0 → ∀ f g : ℕ→ℂ,
    (∀ k∈Icc 1 M,‖f k‖≤1) → (∀ k∈Icc 1 U,‖g k‖≤1) →
    ∀ (H V : ℝ),0<H → 0<V → ∀ (b c : Bool) (i j : ℕ) (F G : ZMod p→ℂ),
    (∀ n∈hurwitzOppositePacket p b i,‖F (hurwitzOppositeSign b*(n:ZMod p))‖≤4*min H ((p:ℝ)/(hurwitzOppositePacketCap p i:ℝ))) →
    (∀ n∈hurwitzOppositePacket p c j,‖G (hurwitzOppositeSign c*(n:ZMod p))‖≤4*min V ((p:ℝ)/(hurwitzOppositePacketCap p j:ℝ))) →
    ‖∑ m∈Icc 1 M,f m*∑ u∈Icc 1 U,∑ r∈hurwitzOppositePacket p b i,∑ s∈hurwitzOppositePacket p c j,
       (F (hurwitzOppositeSign b*(r:ZMod p))*G (hurwitzOppositeSign c*(s:ZMod p)))*
        (g u*normKl p (a*(m:ZMod p)*(u:ZMod p)*(hurwitzOppositeSign b*(r:ZMod p))*(hurwitzOppositeSign c*(s:ZMod p))))‖≤
      C*(p:ℝ)^ε*hurwitzReciprocityGainCost p M U H V := by
  obtain ⟨D0,dp,applyf⟩:=hurwitz_four_short_fkm ep
  refine ⟨16*D0,by positivity,fun p M U _ mp up upl a an f g hf hg H V hp vp b c i j F G Fbound Gbound=>?_⟩
  by_cases m0 : 0<M
  case neg =>
    have mz : M=0 := by omega
    subst M
    simp only [Icc_eq_empty (by omega : ¬1≤(0:ℕ)),sum_empty,norm_zero]
    unfold hurwitzReciprocityGainCost
    positivity
  let R := hurwitzOppositePacketCap p i
  let S := hurwitzOppositePacketCap p j
  have pp:= (Fact.out : Nat.Prime p).pos
  have p0:=Nat.cast_pos (α:=ℝ).mpr pp
  have rp : 0<R := lt_min pp (pow_pos (by decide) _)
  have sp : 0<S := lt_min pp (pow_pos (by decide) _)
  let X:=min H ((p:ℝ)/R)
  let Y:=min V ((p:ℝ)/S)
  have xp : 0<X := lt_min hp (div_pos p0 (Nat.cast_pos.mpr rp))
  have yp : 0<Y := lt_min vp (div_pos p0 (Nat.cast_pos.mpr sp))
  let I:=hurwitzOppositePacket p b i
  let J:=hurwitzOppositePacket p c j
  let z (b : Bool) (n : ℕ) : ZMod p:=hurwitzOppositeSign b*(n:ZMod p)
  let v (r : ℕ) := if r∈I then F (z b r)/((4*X:ℝ):ℂ) else 0
  let w (s : ℕ) := if s∈J then G (z c s)/((4*Y:ℝ):ℂ) else 0
  have vp' (r:ℕ) (_ : r∈Icc 1 R) : ‖v r‖≤1 := by
    dsimp only [v];split_ifs with h
    · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),div_le_one (by positivity)];exact Fbound r h
    · simp
  have wp' (s:ℕ) (_ : s∈Icc 1 S) : ‖w s‖≤1 := by
    dsimp only [w];split_ifs with h
    · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),div_le_one (by positivity)];exact Gbound s h
    · simp
  let k:=a*hurwitzOppositeSign b*hurwitzOppositeSign c
  have sgn (b : Bool) : hurwitzOppositeSign (p:=p) b≠0 := by cases b <;> simp [hurwitzOppositeSign]
  have kernel (m u r s : ℕ) : normKl p (a*(m:ZMod p)*(u:ZMod p)*(z b r)*(z c s))=
      normKl p (k*(m:ZMod p)*((r*s*u:ℕ):ZMod p)) := by congr 1;dsimp only [k,z];push_cast;ring
  let D:=min R (p-1)
  have dr : D≤R := min_le_left ..
  have dlt : D<p := lt_of_le_of_lt (min_le_right ..) (by omega)
  have t:=applyf p D U M S dlt upl mp.le (min_le_left ..) k (mul_ne_zero (mul_ne_zero an (sgn b)) (sgn c))
    v g f w (fun x hx=>vp' x (mem_Icc.mpr ⟨(mem_Icc.mp hx).1,(mem_Icc.mp hx).2.trans dr⟩)) hg hf wp'
  let C:ℝ:=16*X*Y
  have cp : 0<C := by dsimp only [C];positivity
  let W (m u r s : ℕ) := v r*w s*(g u*normKl p (k*(m:ZMod p)*((r*s*u:ℕ):ZMod p)))
  have good (r) (hr : r∈I) (s) (hs : s∈J) :
      F (z b r)*G (z c s)=(C:ℂ)*(v r*w s) := by
    simp only [v,w,ite_eq_left hr,ite_eq_left hs,C];push_cast
    field_simp [Complex.ofReal_ne_zero.mpr xp.ne',Complex.ofReal_ne_zero.mpr yp.ne'];ring
  have inc : I⊆Icc 1 D := by
    intro n hn
    obtain ⟨nr,_,np⟩:=hurwitz_opposite_packet_facts hn
    obtain ⟨n1,nr⟩:=mem_Icc.mp nr
    exact mem_Icc.mpr ⟨n1,le_min nr (by omega)⟩
  have zz (m u) : (∑ r∈I,∑ s∈J,W m u r s)=∑ r∈Icc 1 D,∑ s∈Icc 1 S,W m u r s := by
    apply Eq.trans (sum_congr rfl (fun r _=>sum_subset (fun s hs=>(hurwitz_opposite_packet_facts hs).1) (fun s _ ns=>by change s∉J at ns;simp [W,w,ns])))
    apply sum_subset inc
    intro r _ nr;change r∉I at nr;simp [W,v,nr]
  have row (m u : ℕ) : (∑ r∈I,∑ s∈J,F (z b r)*G (z c s)*(g u*normKl p (a*(m:ZMod p)*(u:ZMod p)*z b r*z c s)))=
       (C:ℂ)*(∑ r∈Icc 1 D,∑ s∈Icc 1 S,W m u r s) := by
    rw [←zz,mul_sum]
    apply sum_congr rfl;intro r hr;rw [mul_sum];apply sum_congr rfl;intro s hs
    rw [kernel,good r hr s hs];dsimp only [W];ring
  change ‖∑ m∈Icc 1 M,f m*∑ u∈Icc 1 U,∑ r∈I,∑ s∈J,
    F (z b r)*G (z c s)*(g u*normKl p (a*(m:ZMod p)*(u:ZMod p)*z b r*z c s))‖≤_
  simp_rw [row,←mul_sum (Icc 1 U),mul_left_comm (f _) (C:ℂ),←mul_sum (Icc 1 M)]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos cp]
  have swap :
      (∑ m∈Icc 1 M,f m*∑ u∈Icc 1 U,∑ r∈Icc 1 D,∑ s∈Icc 1 S,W m u r s)=
      ∑ r∈Icc 1 D,v r*∑ u∈Icc 1 U,∑ m∈Icc 1 M,∑ s∈Icc 1 S,(f m*w s)*(g u*
        normKl p (k*(r:ZMod p)*((m*s*u:ℕ):ZMod p))) := by
    simp only [mul_sum]
    simp_rw [sum_comm (s:=Icc 1 U) (t:=Icc 1 D)]
    rw [sum_comm (s:=Icc 1 M) (t:=Icc 1 D)]
    apply sum_congr rfl;intro r _
    rw [sum_comm (s:=Icc 1 M) (t:=Icc 1 U)]
    apply sum_congr rfl;intro u _
    apply sum_congr rfl;intro m _
    apply sum_congr rfl;intro s _
    have changeKl : k*(m:ZMod p)*((r*s*u:ℕ):ZMod p)=k*(r:ZMod p)*((m*s*u:ℕ):ZMod p) := by push_cast;ring
    dsimp only [W];rw [changeKl];ring
  rw [swap]
  apply (mul_le_mul_of_nonneg_left t cp.le).trans
  have geo := hurwitz_reciprocity_gain_packet_budget pp m0 up dr rp sp hp.le vp.le
  dsimp only at geo ⊢
  change (X*Y)*_≤hurwitzReciprocityGainCost p M U H V at geo
  dsimp only [C]
  have bnd:=mul_le_mul_of_nonneg_left geo (show 0≤16*D0*(p:ℝ)^ε by positivity)
  convert bnd using 1;ring

theorem hurwitz_reciprocity_gain_spectrum {ε : ℝ} (ep : 0<ε) : ∃ C : ℝ,0<C ∧ ∀ (p M U : ℕ) [Fact p.Prime],
    M<p → 0<U → U≤p → ∀ (a : ZMod p),a≠0 → ∀ f g : ℕ→ℂ,
    (∀ k∈Icc 1 M,‖f k‖≤1) → (∀ k∈Icc 1 U,‖g k‖≤1) →
    ∀ (H V : ℝ),0<H → 0<V → ∀ (F G : ZMod p→ℂ),
    (∀ (b : Bool) (i n : ℕ),n∈hurwitzOppositePacket p b i →
      ‖F (hurwitzOppositeSign b*(n:ZMod p))‖≤4*min H ((p:ℝ)/(hurwitzOppositePacketCap p i:ℝ))) →
    (∀ (b : Bool) (i n : ℕ),n∈hurwitzOppositePacket p b i →
      ‖G (hurwitzOppositeSign b*(n:ZMod p))‖≤4*min V ((p:ℝ)/(hurwitzOppositePacketCap p i:ℝ))) →
    ‖∑ m∈Icc 1 M,f m*∑ u∈Icc 1 U,∑ r∈Ico 1 p,∑ s∈Ico 1 p,
       (F (r:ZMod p)*G (s:ZMod p))*(g u*normKl p (a*(m:ZMod p)*(u:ZMod p)*(r:ZMod p)*(s:ZMod p)))‖≤
      C*((Nat.log 2 p+1:ℕ):ℝ)^2*(p:ℝ)^ε*hurwitzReciprocityGainCost p M U H V := by
  obtain ⟨D,dp,h⟩:=hurwitz_reciprocity_gain_packet ep
  refine ⟨4*D,by positivity,fun p M U _ mp up ul a an f g hf hg H V hp vp F G hf' hg'=>?_⟩
  let N:=Nat.log 2 p+1
  let I:=range N
  let T:=D*(p:ℝ)^ε*hurwitzReciprocityGainCost p M U H V
  let z (m u : ℕ) (r s : ZMod p) := F r*G s*(g u*normKl p (a*(m:ZMod p)*(u:ZMod p)*r*s))
  let K (r s : ZMod p) := ∑ m∈Icc 1 M,f m*∑ u∈Icc 1 U,z m u r s
  have band (b c : Bool) (i j : ℕ) :
      ‖∑ r∈hurwitzOppositePacket p b i,∑ s∈hurwitzOppositePacket p c j,
        K (hurwitzOppositeSign b*(r:ZMod p)) (hurwitzOppositeSign c*(s:ZMod p))‖≤T := by
    dsimp only [K]
    rw [four_swap]
    exact h p M U mp up ul a an f g hf hg H V hp vp b c i j F G (hf' b i) (hg' c j)
  have e:=four_partition (p:=p) K
  change ‖∑ m∈Icc 1 M,f m*∑ u∈Icc 1 U,∑ r∈Ico 1 p,∑ s∈Ico 1 p,z m u r s‖≤_
  rw [←four_swap]
  change ‖∑ r∈Ico 1 p,∑ s∈Ico 1 p,K r s‖≤_
  rw [e]
  calc
    _ ≤ ∑ _b : Bool,∑ _i∈range (Nat.log 2 p+1),∑ _c : Bool,∑ _j∈range (Nat.log 2 p+1),T := by
      apply (norm_sum_le ..).trans;apply sum_le_sum;intro b _
      apply (norm_sum_le ..).trans;apply sum_le_sum;intro i _
      apply (norm_sum_le ..).trans;apply sum_le_sum;intro c _
      apply (norm_sum_le ..).trans;apply sum_le_sum;intro j _
      exact band b c i j
    _ = _ := by
      simp only [sum_const,card_range,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
      dsimp only [T];ring

end YoungWu
end

-- ReciprocityGainBound
section
open Real Finset Fkm2014Kl
open scoped Classical ComplexConjugate
namespace YoungWu

open private prefix_bound from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part025OppositeIntervalTransform

theorem hurwitz_reciprocity_gain_interval {ε : ℝ} (et : 0<ε) : ∃ C : ℝ,0<C ∧
    ∀ (p M U A B D E : ℕ) [Fact p.Prime], M<p → 0<U → U<p → A<B → B<p → D<E → E<p →
    ∀ (a : (ZMod p)ˣ) (f g : ℕ→ℂ),(∀ k∈Icc 1 M,‖f k‖≤1) → (∀ k∈Icc 1 U,‖g k‖≤1) →
    (p:ℝ)^2*‖hurwitzOppositeIntervalCell a M U A B D E f g‖≤
      sqrt (p:ℝ)*(C*((Nat.log 2 p+1:ℕ):ℝ)^2*(p:ℝ)^ε*
        hurwitzReciprocityGainCost p M U ((B-A:ℕ):ℝ) ((E-D:ℕ):ℝ))+
      ((p:ℝ)-1)⁻¹*M*U*((B-A:ℕ):ℝ)*((E-D:ℕ):ℝ) := by
  obtain ⟨C,c0,est⟩:=hurwitz_reciprocity_gain_spectrum et
  refine ⟨C,c0,fun p M U A B D E _ mp u0 up ab bp de ep a f g hf hg=>?_⟩
  let F:=hurwitzIntervalDft p A B
  let G:=hurwitzIntervalDft p D E
  have bound:=est p M U mp u0 up.le a a.ne_zero f g hf hg _ _ (Nat.cast_pos.mpr (Nat.sub_pos_of_lt ab))
    (Nat.cast_pos.mpr (Nat.sub_pos_of_lt de)) F G (fun _ _ _ h=>hurwitz_interval_dft_envelope _ _ h)
    (fun _ _ _ h=>hurwitz_interval_dft_envelope _ _ h)
  have pr : 2≤p := (Fact.out : Nat.Prime p).two_le
  have p1 : (1:ℝ)≤(p:ℝ) := by exact_mod_cast (show 1≤p by omega)
  have n1 : ‖((p:ℂ)-1)⁻¹‖=((p:ℝ)-1)⁻¹ := by
    rw [norm_inv];congr 1
    rw [show (p:ℂ)-1=(((p:ℝ)-1:ℝ):ℂ) by push_cast;rfl]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr p1)]
  have rank:=mul_le_mul (prefix_bound hf) (prefix_bound hg) (norm_nonneg _) (Nat.cast_nonneg _)
  have tr:=congrArg norm (hurwitz_opposite_interval_transform (A:=A) (D:=D) a mp up bp ep f g)
  simp only [norm_mul,norm_pow,Complex.norm_natCast] at tr
  rw [tr]
  apply (norm_sub_le ..).trans
  apply add_le_add
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left bound (sqrt_nonneg _)
  · simp only [norm_mul,n1,Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left rank (inv_nonneg.mpr (sub_nonneg.mpr p1))

theorem hurwitz_reciprocity_gain_normalized {ε : ℝ} (et : 0<ε) : ∃ C : ℝ,0<C ∧
    ∀ (p M U A B D E : ℕ) [Fact p.Prime], M<p → 0<U → U<p → A<B → B<p → D<E → E<p →
    ∀ (a : (ZMod p)ˣ) (f g : ℕ→ℂ),(∀ k∈Icc 1 M,‖f k‖≤1) → (∀ k∈Icc 1 U,‖g k‖≤1) →
    ‖hurwitzOppositeIntervalCell a M U A B D E f g‖/(p:ℝ)≤
      C*(p:ℝ)^ε*hurwitzReciprocityGainProfile p M U ((B-A:ℕ):ℝ) ((E-D:ℕ):ℝ) := by
  let η:=ε/2
  have ht : 0<η := by dsimp [η];linarith
  obtain ⟨C,cp,W⟩:=hurwitz_reciprocity_gain_interval ht
  obtain ⟨T,tp,Lg⟩:=hurwitz_fkm_log_budget ht
  refine ⟨4*C*T+1,by positivity,fun p M U A B D E _ mp u0 up ab bp de ep a f g hf hg=>?_⟩
  let P:ℝ:=p
  let H:ℝ:=(B-A:ℕ)
  let V:ℝ:=(E-D:ℕ)
  let Q:=hurwitzReciprocityGainProfile P M U H V
  let l:=sqrt (3+2*log P)
  let j:ℝ:=(Nat.log 2 p+1:ℕ)
  let X:=‖hurwitzOppositeIntervalCell a M U A B D E f g‖
  have pr:2≤p := (Fact.out : p.Prime).two_le
  have pr' : 2≤P := Nat.cast_ofNat (R:=ℝ) (n:=2) ▸ Nat.cast_le.mpr pr
  have p1 : 1≤P := by linarith
  have pp:=zero_lt_one.trans_le p1
  have h0 : 0≤H := Nat.cast_nonneg _
  have v0 : 0≤V := Nat.cast_nonneg _
  have hp : H≤P := Nat.cast_le.mpr ((Nat.sub_le ..).trans bp.le)
  have vp : V≤P := Nat.cast_le.mpr ((Nat.sub_le ..).trans ep.le)
  have q0 : 0≤Q := by dsimp only [Q,hurwitzReciprocityGainProfile];positivity
  have x1 : 1≤P^ε := one_le_rpow p1 et.le
  have w:=W p M U A B D E mp u0 up ab bp de ep a f g hf hg
  change P^2*X≤ sqrt P*(C*j^2*P^η*hurwitzReciprocityGainCost P M U H V)+(P-1)⁻¹*M*U*H*V at w
  have prof:=hurwitz_reciprocity_gain_profile (H:=H) (V:=V) p1 (Nat.cast_nonneg M) (Nat.cast_nonneg U)
  change sqrt P*hurwitzReciprocityGainCost P M U H V≤4*P^3*l*Q at prof
  have logb:=Lg (p:=p) (Fact.out : p.Prime).pos
  change j^2*l≤T*P^η at logb
  have pot : P^η*P^η=P^ε := by rw [←rpow_add pp];congr 1;dsimp [η];ring
  have one : (P-1)⁻¹≤1 := inv_le_one_of_one_le₀ (by linarith)
  have rank : (P-1)⁻¹*M*U*H*V≤ P^3*Q := by
    have t:=one_le_rpow p1 (by norm_num : (0:ℝ)≤1/4)
    calc
      _ ≤ 1*M*U*P*P := by gcongr
      _ ≤ P^2*M*U*P^((1:ℝ)/4) := by
        have e:=mul_le_mul_of_nonneg_left t (show (0:ℝ)≤P^2*M*U by positivity)
        linarith only [e]
      _ = P^3*((M:ℝ)*U*P^((1:ℝ)/4)/P) := by field_simp [pp.ne']
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact le_add_of_nonneg_left (by positivity)
  calc
    X/P = P^2*X/P^3 := by field_simp [pp.ne']
    _ ≤ (sqrt P*(C*j^2*P^η*hurwitzReciprocityGainCost P M U H V)+(P-1)⁻¹*M*U*H*V)/P^3 :=
      div_le_div_of_nonneg_right w (by positivity)
    _ ≤ (C*j^2*P^η*(4*P^3*l*Q)+P^3*Q)/P^3 := by
      apply div_le_div_of_nonneg_right _ (by positivity);apply add_le_add _ rank
      calc
        _ = C*j^2*P^η*(sqrt P*hurwitzReciprocityGainCost P M U H V) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left prof (by positivity)
    _ = 4*C*(j^2*l)*P^η*Q+Q := by field_simp [pp.ne']
    _ ≤ 4*C*(T*P^η)*P^η*Q+P^ε*Q := by gcongr;simpa only [one_mul] using mul_le_mul_of_nonneg_right x1 q0
    _ = _ := by rw [show 4*C*(T*P^η)*P^η*Q=4*C*T*(P^η*P^η)*Q by ring,pot];ring

end YoungWu
end

-- ReciprocityGainShape
section
open Real
namespace YoungWu

set_option maxHeartbeats 1000000 in

theorem hurwitz_reciprocity_gain_shape {P H M V U d e h m v u D δ : ℝ}
    (p1 : 1≤P) (d1 : 1≤d) (e1 : 1≤e) (c1 : 1≤D) (d0 : 0≤δ)
    (hp : 0≤h) (mp : 0≤ m) (vp : 0≤ v) (up : 0≤u)
    (hd : h*d≤2*H) (md : m*d≤M) (ve : v*e≤2*V) (ue : u*e≤U)
    (first : M*U≤D*V*P^(-2*δ))
    (second : d≤D*H*P^(-(1/2:ℝ)-2*δ)) :
    (d*e)*(hurwitzReciprocityGainProfile P m u h v*P) ≤
      5*D*P^(-δ)*(sqrt (H*M)*sqrt (V*U)) := by
  have pp:=zero_lt_one.trans_le p1
  have dp:=zero_lt_one.trans_le d1
  have ep:=zero_lt_one.trans_le e1
  have cp:=zero_lt_one.trans_le c1
  have H0 : 0≤H := by linarith only [hd,mul_nonneg hp dp.le]
  have M0 : 0≤M := (mul_nonneg mp dp.le).trans md
  have V0 : 0≤V := by linarith only [ve,mul_nonneg vp ep.le]
  have U0 : 0≤U := (mul_nonneg up ep.le).trans ue
  let z:=P^((1:ℝ)/4)
  have zp : 0<z := rpow_pos_of_pos pp _
  have z2 : z^2=P^((1:ℝ)/2) := by
    dsimp only [z];rw [←rpow_mul_natCast pp.le];norm_num
  let R:=D*P^(-δ)*(sqrt (H*M)*sqrt (V*U))
  have rp : 0≤R := by dsimp only [R];positivity
  have r2 : R^2=D^2*P^(-2*δ)*(H*M)*(V*U) := by
    dsimp only [R]
    rw [mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),←rpow_mul_natCast pp.le]
    push_cast;rw [show -δ*2=-2*δ by ring];ring
  have s2 : d*z^2 ≤ D*H*P^(-2*δ) := by
    apply (mul_le_mul_of_nonneg_right second (sq_nonneg z)).trans_eq
    rw [z2,mul_assoc (D*H),←rpow_add pp,show -(1/2:ℝ)-2*δ+1/2=-2*δ by ring]
  have rt : 2*D*P^(-2*δ)*(H*M)*(V*U) ≤ (2*R)^2 := by
    rw [mul_pow,r2,show 2^2*(D^2*P^(-2*δ)*(H*M)*(V*U))=(2^2*D^2)*P^(-2*δ)*(H*M)*(V*U) by ring]
    gcongr <;> nlinarith only [c1,sq_nonneg (D-1)]
  have a : d*e*(m*u*sqrt h)≤2*R := by
    apply le_of_sq_le_sq _ (by positivity)
    have hh : h≤2*H := (le_mul_of_one_le_right hp d1).trans hd
    calc
      _ = ((m*d)*(u*e))^2*h := by simp only [mul_pow,sq_sqrt hp];ring
      _ ≤ (M*U)^2*(2*H) := by gcongr
      _ = (M*U)*(M*U)*(2*H) := by ring
      _ ≤ (D*V*P^(-2*δ))*(M*U)*(2*H) := by gcongr
      _ = 2*D*P^(-2*δ)*(H*M)*(V*U) := by ring
      _ ≤ _ := rt
  have b : d*e*(sqrt (m*u)*sqrt v*z)≤2*R := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ = (m*d)*(u*e)*(v*e)*(d*z^2) := by
        simp only [mul_pow,sq_sqrt (mul_nonneg mp up),sq_sqrt vp];ring
      _ ≤ M*U*(2*V)*(D*H*P^(-2*δ)) := by gcongr
      _ = 2*D*P^(-2*δ)*(H*M)*(V*U) := by ring
      _ ≤ _ := rt
  have c : d*e*(m*u*z)≤R := by
    apply le_of_sq_le_sq _ rp
    have zz : z^2≤D*H := by
      exact ((le_mul_of_one_le_left (sq_nonneg _) d1).trans s2).trans
        (mul_le_of_le_one_right (by positivity) (rpow_le_one_of_one_le_of_nonpos p1 (by linarith)))
    calc
      _ = ((m*d)*(u*e))^2*z^2 := by ring
      _ ≤ (M*U)^2*(D*H) := by gcongr
      _ = (M*U)*(M*U)*(D*H) := by ring
      _ ≤ (D*V*P^(-2*δ))*(M*U)*(D*H) := by gcongr
      _ = _ := by rw [r2];ring
  calc
    _ = d*e*(m*u*sqrt h)+d*e*(sqrt (m*u)*sqrt v*z)+d*e*(m*u*z) := by
      dsimp only [hurwitzReciprocityGainProfile,z];field_simp <;> ring
    _ ≤ 2*R+2*R+R := add_le_add (add_le_add a b) c
    _ = _ := by dsimp only [R];ring

end YoungWu
end
