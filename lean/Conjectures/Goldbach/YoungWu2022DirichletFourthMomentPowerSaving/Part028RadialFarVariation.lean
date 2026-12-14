import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part022SignedRayDecay
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part009WeightDecay
import Mathlib.MeasureTheory.Integral.Prod
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part021RayMean
import Conjectures.Goldbach.FareyHyperbolaRectangles
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part002EstermannDual
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part025OppositeIntervalTransform
import Mathlib.GroupTheory.IndexNSmul

-- RadialFarVariation
section
open Finset Real
namespace YoungWu
open private inverse_root_step from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass

private theorem radial_bounded_variation (κ : ℕ) {p k H B : ℕ}
    (pn : 0<p) (kn : 0<k) (hn : 0<H) (hb : H≤B) (cap : B≤2*H) {M : ℝ} (m0 : 0≤M)
    (env : ∀ w : ℝ, ((H:ℝ)*k)/p≤w → DifferentiableAt ℝ (hurwitzRadialIntegral κ) w ∧
      ‖hurwitzRadialIntegral κ w‖≤M ∧ ‖(w:ℂ)*deriv (hurwitzRadialIntegral κ) w‖≤M) :
    hurwitzWindowVariation H B (fun i=>hurwitzMellinParityWeight κ p (i,k))≤3*M/sqrt ((H:ℝ)*k) := by
  let Q := (H:ℝ)*k
  let b := sqrt Q
  have hr := Nat.cast_pos (α:=ℝ).mpr hn
  have kr := Nat.cast_pos (α:=ℝ).mpr kn
  have pr := Nat.cast_pos (α:=ℝ).mpr pn
  have qp : 0<Q := mul_pos hr kr
  have bp : 0<b := sqrt_pos.mpr qp
  have sq : b^2=Q := sq_sqrt qp.le
  let q (i : ℕ) := (i:ℝ)*k
  let y (i) := q i/p
  let r (i) := sqrt (q i)
  have qm {i : ℕ} (hi : H ≤ i) : Q≤q i := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) kr.le
  have ac {i : ℕ} (hi : H ≤ i) : ‖hurwitzRadialIntegral κ (y i)‖≤M := (env _ (div_le_div_of_nonneg_right (qm hi) pr.le)).2.1
  have val (i) : hurwitzMellinParityWeight κ p (i,k)=hurwitzRadialIntegral κ (y i)/(r i:ℂ) := by
    simp only [hurwitzMellinParityWeight,hurwitzRayArea,Nat.cast_mul,r,y,q]
  have endb : ‖hurwitzMellinParityWeight κ p (B,k)‖≤M/b := by
    rw [val,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
    exact div_le_div₀ (by positivity) (ac hb) bp (sqrt_le_sqrt (qm hb))
  have step (i : ℕ) (hi : i∈Ioc H (B-1)) :
      ‖hurwitzMellinParityWeight κ p (i+1,k)-hurwitzMellinParityWeight κ p (i,k)‖≤(M+M)/(H*b) := by
    have h := (mem_Ioc.mp hi).1.le
    have qi := qp.trans_le (qm h)
    have yr := div_pos qi pr
    have di : y (i+1)-y i=(k:ℝ)/p := by dsimp only [y,q];push_cast;ring
    have yl : y i≤y (i+1) := by linarith [div_pos kr pr]
    have yb : Q/p≤y i := div_le_div_of_nonneg_right (qm h) pr.le
    have yp : 0<Q/(p:ℝ) := div_pos qp pr
    have gd (w : ℝ) (hw : w∈Set.Icc (y i) (y (i+1))) := env w (yb.trans hw.1)
    have sl : ‖hurwitzRadialIntegral κ (y (i+1))-hurwitzRadialIntegral κ (y i)‖≤M/H := by
      have a := norm_image_sub_le_of_norm_deriv_le_segment' (f:=hurwitzRadialIntegral κ) (a:=y i) (b:=y (i+1))
        (fun w hw => (gd w hw).1.hasDerivAt.hasDerivWithinAt) (C:=M/(Q/p)) (fun w hw => ?_)
        (y (i+1)) ⟨yl,le_rfl⟩
      · rw [di] at a
        exact a.trans_eq (by dsimp only [Q];field_simp)
      · have wl := yb.trans hw.1
        have wp := yp.trans_le wl
        have eq := (gd w ⟨hw.1,hw.2.le⟩).2.2
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos wp] at eq
        apply (le_div_iff₀ yp).mpr
        exact (mul_le_mul_of_nonneg_left wl (norm_nonneg _)).trans ((mul_comm ..).le.trans eq)
    have br : b≤r i := sqrt_le_sqrt (qm h)
    have rt : r i≤r (i+1) := sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) kr.le)
    have iq : (r (i+1))^2-(r i)^2=k := by dsimp [r,q];rw [sq_sqrt (by positivity),sq_sqrt (by positivity)];push_cast;ring
    have inv := inverse_root_step bp br rt kr.le iq
    have idem : (k:ℝ)/(b*b^2)=(H*b)⁻¹ := by rw [sq];dsimp only [Q];field_simp
    rw [idem] at inv
    rw [val,val]
    have alg : hurwitzRadialIntegral κ (y (i+1))/(r (i+1):ℂ)-hurwitzRadialIntegral κ (y i)/(r i:ℂ)=
        (hurwitzRadialIntegral κ (y (i+1))-hurwitzRadialIntegral κ (y i))/(r (i+1):ℂ)+hurwitzRadialIntegral κ (y i)*(((r (i+1))⁻¹-(r i)⁻¹:ℝ):ℂ) := by
      push_cast;ring
    rw [alg]
    apply (norm_add_le ..).trans
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (add_le_add (div_le_div₀ (by positivity) sl bp (br.trans rt))
      (mul_le_mul (ac h) inv (abs_nonneg _) (by positivity))).trans_eq (by ring)
  have card : ((Ioc H (B-1)).card:ℝ)≤H := by rw [Nat.card_Ioc];exact_mod_cast (show B-1-H≤H by omega)
  have bound := (sum_le_sum step).trans (show (∑ _i∈Ioc H (B-1),(M+M)/(H*b))≤(M+M)/b by
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right card (by positivity)).trans_eq (by field_simp))
  exact (add_le_add endb bound).trans_eq (by ring)

private theorem far_parity_variation (κ : ℕ) {A : ℝ} (a0 : 0≤A) :
    ∃ C : ℝ,0≤C ∧ ∀ {p k H B : ℕ},0<p → 0<k → 0<H → H≤B → B≤2*H → (p:ℝ)≤(H:ℝ)*k →
    hurwitzWindowVariation H B (fun i=>hurwitzMellinParityWeight κ p (i,k))≤
      C*(((H:ℝ)*k)/(p:ℝ))^(-A)/sqrt ((H:ℝ)*k) := by
  obtain ⟨C,c0,decay⟩ := hurwitz_radial_far_derivative κ A
  refine ⟨3*C,by positivity,?_⟩;intro p k H B pn kn hn hb cap hi
  have pr := Nat.cast_pos (α:=ℝ).mpr pn
  have q0 : 0<((H:ℝ)*k)/(p:ℝ) := by positivity
  have q1 : 1≤((H:ℝ)*k)/(p:ℝ) := (one_le_div pr).mpr hi
  have r := radial_bounded_variation κ pn kn hn hb cap (M:=C*(((H:ℝ)*k)/(p:ℝ))^(-A)) (by positivity)
    (fun w hw=>by
      obtain ⟨d,f,g⟩ := decay (q1.trans hw)
      have u := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos q0 hw (neg_nonpos.mpr a0)) c0
      exact ⟨d,f.trans u,g.trans u⟩)
  exact r.trans_eq (by ring)

theorem hurwitz_mellin_signed_far_variation {A : ℝ} (a0 : 0≤A) :
    ∃ E : ℝ,0≤E ∧ ∀ {p k H B : ℕ},0<p → 0<k → 0<H → H≤B → B≤2*H → (p:ℝ)≤(H:ℝ)*k → ∀ s : Bool,
    hurwitzWindowVariation H B (fun i=>hurwitzMellinSignedRayWeight p ((i,k),s)) ≤
      E*(((H:ℝ)*k)/(p:ℝ))^(-A)/sqrt ((H:ℝ)*k) := by
  obtain ⟨A₀,ap,F⟩ := far_parity_variation 0 a0
  obtain ⟨D,dp,G⟩ := far_parity_variation 1 a0
  refine ⟨(A₀+D)/2,by positivity,fun {p k H B} pp kp hp hb cap hi s => ?_⟩
  let f (i : ℕ) := hurwitzMellinParityWeight 0 p (i,k)
  let g (i : ℕ) := hurwitzMellinParityWeight 1 p (i,k)
  let a : ℂ := 1/2
  let b : ℂ := if s then -(1/2) else 1/2
  have rwf (i : ℕ) : hurwitzMellinSignedRayWeight p ((i,k),s)=a*f i+b*g i := by
    cases s <;> simp only [hurwitzMellinSignedRayWeight,Bool.false_eq_true,ite_false,ite_true,a,b,f,g] <;> ring
  have na : ‖a‖=(1/2:ℝ) := by simp [a]
  have nb : ‖b‖=(1/2:ℝ) := by cases s <;> simp [b]
  simp_rw [rwf]
  have v := hurwitz_window_variation_linear H B f g a b
  rw [na,nb] at v
  exact v.trans ((add_le_add (mul_le_mul_of_nonneg_left (F pp kp hp hb cap hi) (by norm_num : (0:ℝ)≤1/2))
    (mul_le_mul_of_nonneg_left (G pp kp hp hb cap hi) (by norm_num : (0:ℝ)≤1/2))).trans_eq (by ring))

end YoungWu
end

-- RadialEnvelopeVariation
section
open Finset Real
namespace YoungWu

noncomputable def hurwitzSieveRadialEnvelope (A p Q : ℝ) :=
  (1+max 0 (log (p/Q)))/sqrt Q*min 1 ((p/Q)^A)

theorem hurwitz_sieve_radial_envelope_nonneg {A p Q : ℝ} (pp : 0≤p) (qp : 0≤Q) :
    0≤hurwitzSieveRadialEnvelope A p Q := by
  unfold hurwitzSieveRadialEnvelope
  exact mul_nonneg (div_nonneg (by linarith [le_max_left (0:ℝ) (log (p/Q))]) (sqrt_nonneg Q))
    (le_min zero_le_one (rpow_nonneg (div_nonneg pp qp) _))

theorem hurwitz_sieve_radial_envelope_antitone {A p Q q : ℝ} (a0 : 0≤A) (pp : 0<p)
    (qp : 0<Q) (leq : Q≤q) : hurwitzSieveRadialEnvelope A p q≤hurwitzSieveRadialEnvelope A p Q := by
  have q0 := qp.trans_le leq
  have h := div_le_div_of_nonneg_left pp.le qp leq
  have l := log_le_log (div_pos pp q0) h
  have s := div_le_div₀ (by linarith [le_max_left (0:ℝ) (log (p/Q))] : 0≤1+max 0 (log (p/Q)))
    (add_le_add (le_refl (1:ℝ)) (max_le_max_left (0:ℝ) l)) (sqrt_pos.mpr qp) (sqrt_le_sqrt leq)
  exact mul_le_mul s (min_le_min le_rfl (rpow_le_rpow (div_nonneg pp.le q0.le) h a0))
    (le_min zero_le_one (rpow_nonneg (div_nonneg pp.le q0.le) _))
    (div_nonneg (by linarith [le_max_left (0:ℝ) (log (p/Q))]) (sqrt_nonneg Q))

theorem hurwitz_mellin_signed_envelope_variation {A : ℝ} (a0 : 0≤A) :
    ∃ C : ℝ,0≤C ∧ ∀ {p k K H B : ℕ},0<p → 0<K → K≤k → 0<H → H≤B → B≤2*H → ∀ s : Bool,
    hurwitzWindowVariation H B (fun i=>hurwitzMellinSignedRayWeight p ((i,k),s))≤
      C*hurwitzSieveRadialEnvelope A p ((H:ℝ)*K) := by
  obtain ⟨D,d0,L⟩ := hurwitz_mellin_signed_window_variation
  obtain ⟨E,e0,F⟩ := hurwitz_mellin_signed_far_variation a0
  refine ⟨max D E,le_max_of_le_left d0,?_⟩
  intro p k K H B pp kp kk hp hb cap s
  let Q := (H:ℝ)*k
  let q := (H:ℝ)*K
  have pr := Nat.cast_pos (α:=ℝ).mpr pp
  have qr : 0<q := by dsimp [q];positivity
  have order : q≤Q := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr kk) (Nat.cast_nonneg H)
  have Qr := qr.trans_le order
  have den := hurwitz_sieve_radial_envelope_nonneg (A:=A) pr.le Qr.le
  apply le_trans _ (mul_le_mul_of_nonneg_left (hurwitz_sieve_radial_envelope_antitone a0 pr qr order) (d0.trans (le_max_left D E)))
  rcases le_total Q (p:ℝ) with low|high
  · have q1 : 1≤(p:ℝ)/Q := (one_le_div Qr).mpr low
    have use_ := L pp (kp.trans_le kk) hp hb cap s
    apply (use_.trans_eq _).trans (mul_le_mul_of_nonneg_right (le_max_left D E) den)
    dsimp only [hurwitzSieveRadialEnvelope]
    rw [min_eq_left (one_le_rpow q1 a0),mul_one];ring
  · have h1 : (p:ℝ)/Q≤1 := (div_le_one Qr).mpr high
    have use_ := F pp (kp.trans_le kk) hp hb cap high s
    apply (use_.trans_eq _).trans (mul_le_mul_of_nonneg_right (le_max_right D E) den)
    change E*(Q/(p:ℝ))^(-A)/sqrt Q=E*hurwitzSieveRadialEnvelope A p Q
    unfold hurwitzSieveRadialEnvelope
    rw [min_eq_right (rpow_le_one (div_nonneg pr.le Qr.le) h1 a0),max_eq_left (log_nonpos (div_nonneg pr.le Qr.le) h1), add_zero,rpow_neg (div_nonneg Qr.le pr.le),←inv_rpow (div_nonneg Qr.le pr.le),inv_div]
    ring

end YoungWu
end

-- UnitRadialVariation
section
open Finset Real
open scoped Classical
namespace YoungWu

open private mult_card from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part022SignedRayDecay

theorem hurwitz_unit_mask_variation (p x B : ℕ) (pp : 0<p) (f : ℕ→ℂ) {M : ℝ} (m0 : 0≤M)
    (bounded : ∀ i∈Icc x B,‖f i‖≤M) :
    hurwitzWindowVariation x B (fun i=>if p∣i then 0 else f i)≤
      hurwitzWindowVariation x B f+2*((B:ℝ)/p)*M := by
  let I := Ioc x (B-1)
  let dm (i : ℕ) : ℝ := if p∣i then 1 else 0
  have end_ : ‖(if p∣B then 0 else f B)‖≤‖f B‖ := by split <;> simp
  have step (i : ℕ) (hi : i∈I) :
      ‖(if p∣i+1 then 0 else f (i+1))-(if p∣i then 0 else f i)‖≤
        ‖f (i+1)-f i‖+(dm i+dm (i+1))*M := by
    obtain ⟨lo,up⟩ := mem_Ioc.mp hi
    have v := bounded i (mem_Icc.mpr ⟨lo.le,by omega⟩)
    have w := bounded (i+1) (mem_Icc.mpr ⟨by omega,by omega⟩)
    by_cases a : p∣i <;> by_cases b : p∣i+1 <;>
      simp [dm,a,b] <;> linarith only [v,w,m0,norm_nonneg (f (i+1)-f i)]
  let Q := (Ioc 0 B).filter (fun i=>p∣i)
  have count (n : ℕ) (n1 : n≤1) : (∑ i∈I,dm (i+n))≤(B:ℝ)/p := by
    let T := I.filter (fun i=>p∣i+n)
    have maps (i : ℕ) (hi : i∈T) : i+n∈Q := by
      obtain ⟨u,d⟩ := mem_filter.mp hi;obtain ⟨l,r⟩ := mem_Ioc.mp u
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,d⟩
    have c := card_le_card_of_injOn (fun i=>i+n) maps (fun i _ j _ h=>Nat.add_right_cancel h)
    have c' : (T.card:ℝ)≤(Q.card:ℝ) := by exact_mod_cast c
    dsimp only [dm];rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact c'.trans (mult_card B p pp)
  have v0 : (∑ i∈I,dm i)≤(B:ℝ)/p := by simpa only [Nat.add_zero] using count 0 (by decide)
  have v1 := count 1 le_rfl
  have summed := add_le_add end_ (sum_le_sum step)
  simp only [sum_add_distrib,←sum_mul] at summed
  apply summed.trans
  change _≤‖f B‖+(∑i∈I,‖f (i+1)-f i‖)+2*((B:ℝ)/p)*M
  linarith only [mul_le_mul_of_nonneg_right (add_le_add v0 v1) m0]

private theorem absorb_jump {A p Q : ℝ} (a0 : 0≤A) (pp : 0<p) (qp : 0<Q) :
    (1+4*(Q/p))*hurwitzSieveRadialEnvelope (A+1) p Q≤5*hurwitzSieveRadialEnvelope A p Q := by
  let x := p/Q
  have xp : 0<x := div_pos pp qp
  have e : Q/p=x⁻¹ := by dsimp only [x];rw [inv_div]
  let F := (1+max 0 (log x))/sqrt Q
  have f0 : 0≤F := div_nonneg (by linarith [le_max_left (0:ℝ) (log x)]) (sqrt_nonneg _)
  change (1+4*(Q/p))*(F*min 1 (x^(A+1)))≤5*(F*min 1 (x^A))
  rw [e]
  rcases le_total 1 x with h|h
  · rw [min_eq_left (one_le_rpow h (by linarith)),min_eq_left (one_le_rpow h a0),mul_one]
    exact mul_le_mul_of_nonneg_right (by linarith [inv_le_one_of_one_le₀ h]) f0
  · rw [min_eq_right (rpow_le_one xp.le h (by linarith)),min_eq_right (rpow_le_one xp.le h a0),rpow_add_one xp.ne']
    have id : (1+4*x⁻¹)*(F*(x^A*x))=(x+4)*(F*x^A) := by field_simp
    rw [id]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg f0 (rpow_nonneg xp.le _))

noncomputable def hurwitzSieveUnitWeight (p k : ℕ) (s : Bool) (h : ℕ) :=
  if p∣h then (0:ℂ) else hurwitzMellinSignedRayWeight p ((h,k),s)

theorem hurwitz_mellin_unit_window_envelope {A : ℝ} (a0 : 0≤A) :
    ∃ C : ℝ,0≤C ∧ ∀ {p k K H x B : ℕ},0<p → 0<K → K≤k → 0<H → H≤x → x≤B → B≤2*H →
    ∀ s : Bool,hurwitzWindowVariation x B (hurwitzSieveUnitWeight p k s)≤
      C*hurwitzSieveRadialEnvelope A p ((H:ℝ)*K) := by
  obtain ⟨C,c0,V⟩ := hurwitz_mellin_signed_envelope_variation (A:=A+1) (by linarith)
  refine ⟨5*C,by positivity,?_⟩;intro p k K H x B pp kp kk hp hX xB cap s
  let Q := (H:ℝ)*K
  let f (i : ℕ) := hurwitzMellinSignedRayWeight p ((i,k),s)
  let M := C*hurwitzSieveRadialEnvelope (A+1) p Q
  have pr := Nat.cast_pos (α:=ℝ).mpr pp
  have qr : 0<Q := by dsimp [Q];positivity
  have m0 : 0≤M := mul_nonneg c0 (hurwitz_sieve_radial_envelope_nonneg pr.le qr.le)
  have use_ {j : ℕ} (hj : H≤j) (jb : j≤2*H) := V pp kp kk hp hj jb s
  have bound (i : ℕ) (hi : i∈Icc x B) : ‖f i‖≤M := by
    obtain ⟨l,r⟩ := mem_Icc.mp hi
    apply le_trans _ (use_ (hX.trans l) (r.trans cap))
    exact le_add_of_nonneg_right (sum_nonneg (fun _ _=>norm_nonneg _))
  have wle : hurwitzWindowVariation x B f≤hurwitzWindowVariation H B f := by
    unfold hurwitzWindowVariation
    apply add_le_add le_rfl
    apply sum_le_sum_of_subset_of_nonneg (fun i h=>mem_Ioc.mpr ⟨hX.trans_lt (mem_Ioc.mp h).1,(mem_Ioc.mp h).2⟩)
    exact fun i _ _=>norm_nonneg _
  have z := hurwitz_unit_mask_variation p x B pp f m0 bound
  have x0 : (B:ℝ)≤2*Q := by
    have h : (B:ℝ)≤2*H := by exact_mod_cast cap
    exact h.trans (by dsimp [Q];nlinarith only [le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) H) (by exact_mod_cast kp : (1:ℝ)≤K)])
  have cap' := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right x0 pr.le) m0
  change hurwitzWindowVariation x B (fun i=>if p∣i then 0 else f i)≤_
  apply z.trans
  have w : hurwitzWindowVariation x B f≤M := wle.trans (use_ (hX.trans xB) cap)
  have b := mul_le_mul_of_nonneg_left (absorb_jump a0 pr qr) c0
  change hurwitzWindowVariation x B f+2*((B:ℝ)/p)*M≤5*C*hurwitzSieveRadialEnvelope A p Q
  dsimp only [M] at w cap' ⊢
  ring_nf at w cap' b ⊢
  linarith only [w,cap',b]

end YoungWu
end

-- DeterminantMellin
section
open Finset
open scoped Classical ComplexConjugate
namespace YoungWu
open private recover from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass

private theorem variation_sum (x X : ℕ) (f : ℕ→ℂ) :
    (∑ r∈Ioc x X,‖hurwitzAbelDifference f X r‖) ≤ hurwitzWindowVariation x X f := by
  by_cases h : x<X
  · have part : Ioc x X=insert X (Ioc x (X-1)) := by ext i;simp only [mem_Ioc,mem_insert];omega
    rw [part,sum_insert (by intro m;have := (mem_Ioc.mp m).2;omega),hurwitzWindowVariation]
    have last : hurwitzAbelDifference f X X=f X := by simp [hurwitzAbelDifference]
    rw [last]
    apply add_le_add le_rfl
    apply sum_le_sum;intro r hr
    have hi := (mem_Ioc.mp hr).2
    have a : r ≤ X := by omega
    have b : r+1 ≤ X := by omega
    rw [hurwitzAbelDifference,ite_eq_left a,ite_eq_left b,norm_sub_rev]
  · rw [Ioc_eq_empty h,sum_empty]
    exact hurwitz_window_variation_nonneg ..

noncomputable def hurwitzWeightedChord (k l : ℕ) (m : ℤ) (s : Bool) (x X y Y : ℕ) (f g : ℕ→ℂ) :=
  ∑ r∈Ioc x X,∑ t∈Ioc y Y,hurwitzAbelDifference f X r*hurwitzAbelDifference g Y t*
    (hurwitzDeterminantLength k l (m:ℝ) s x r y t:ℂ)

theorem hurwitz_primitive_determinant_weighted {p k l : ℕ} (hp : p.Prime) (uk : ¬p∣k) (ul : ¬p∣l)
    (kp : 0<k) (lp : 0<l) (n : ℤ) (s : Bool) (x X y Y : ℕ) (f g : ℕ→ℂ) :
    ‖(∑ z∈hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*n) s x X y Y,f z.1*g z.2)-
      ((hurwitzDeterminantDensity n.natAbs k l:ℂ)/k)*hurwitzWeightedChord k l ((p:ℤ)*n) s x X y Y f g‖
      ≤ 2*(k.divisors.card:ℝ)*l.divisors.card*hurwitzWindowVariation x X f*hurwitzWindowVariation y Y g := by
  let m : ℤ := (p:ℤ)*n
  let P (r t : ℕ) := hurwitzPrimitiveDeterminantPoints k l m s x r y t
  let F := hurwitzAbelDifference f X
  let G := hurwitzAbelDifference g Y
  let I := Ioc x X
  let J := Ioc y Y
  let L (r t : ℕ) := hurwitzDeterminantLength k l (m:ℝ) s x r y t
  let c := hurwitzDeterminantDensity n.natAbs k l
  let E := 2*(k.divisors.card:ℝ)*l.divisors.card
  have e0 : 0 ≤ E := by dsimp [E];positivity
  have id (r : ℕ) (hr : r∈I) (t : ℕ) (ht : t∈J) :
      (P X Y).filter (fun z=>z.1 ≤ r ∧ z.2 ≤ t)=P r t := by
    have rX := (mem_Ioc.mp hr).2
    have tY := (mem_Ioc.mp ht).2
    ext z
    simp only [P,hurwitzPrimitiveDeterminantPoints,mem_filter,mem_product,mem_Ioc]
    grind
  have expand : (∑ z∈P X Y,f z.1*g z.2)=∑ r∈I,∑ t∈J,F r*G t*((P r t).card:ℂ) := by
    calc
      _=∑ z∈P X Y,∑ r∈I,∑ t∈J,if z.1 ≤ r ∧ z.2 ≤ t then F r*G t else 0 := by
        apply sum_congr rfl;intro z hz
        obtain ⟨u,v⟩ := mem_product.mp (mem_filter.mp hz).1
        rw [←recover f (mem_filter.mp u).1,←recover g (mem_filter.mp v).1,sum_mul]
        apply sum_congr rfl;intro r _
        rw [mul_sum]
        apply sum_congr rfl;intro t _
        change (if z.1 ≤ r then F r else 0)*(if z.2 ≤ t then G t else 0)=_
        split_ifs <;> simp_all
      _=_ := by
        rw [sum_comm]
        apply sum_congr rfl;intro r hr
        rw [sum_comm]
        apply sum_congr rfl;intro t ht
        rw [←sum_filter,id r hr t ht,sum_const,nsmul_eq_mul,mul_comm]
  have err (r t : ℕ) : ‖((P r t).card:ℂ)-((c:ℂ)/k)*(L r t:ℂ)‖ ≤ E := by
    have h := hurwitz_primitive_determinant_prefix hp uk ul kp lp n s x r y t
    change |((P r t).card:ℝ)-c*L r t/k| ≤ E at h
    rw [show ((c:ℂ)/k)*(L r t:ℂ)=((c*L r t/k:ℝ):ℂ) by push_cast;ring]
    rw [←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact h
  change ‖(∑ z∈P X Y,f z.1*g z.2)-((c:ℂ)/k)*(∑ r∈I,∑ t∈J,F r*G t*(L r t:ℂ))‖ ≤ _
  rw [expand,mul_sum,←sum_sub_distrib]
  calc
    _ ≤ ∑ r∈I,∑ t∈J,‖F r‖*‖G t‖*E := by
      apply (norm_sum_le ..).trans;apply sum_le_sum;intro r _
      rw [mul_sum,←sum_sub_distrib]
      apply (norm_sum_le ..).trans;apply sum_le_sum;intro t _
      rw [show (c:ℂ)/k*(F r*G t*(L r t:ℂ))=F r*G t*((c/k)*(L r t:ℂ)) by ring,←mul_sub,norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_left (err r t) (by positivity)
    _=E*(∑ r∈I,‖F r‖)*(∑ t∈J,‖G t‖) := by simp_rw [←sum_mul,←mul_sum];rw [←sum_mul];ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (variation_sum x X f) e0) (variation_sum y Y g)
      (sum_nonneg fun _ _=>norm_nonneg _) (mul_nonneg e0 (hurwitz_window_variation_nonneg ..))

end YoungWu
end

-- NormalizedChord
section
open Real Finset
namespace YoungWu

noncomputable def hurwitzNormalizedChord (u v m : ℝ) (s : Bool) (x X y Y : ℝ) :=
  hurwitzDeterminantLength u v m s x X y Y/u

private theorem quotient_error {a b u v : ℝ} (u1 : 1 ≤ u) (v1 : 1 ≤ v) :
    |a/u-b/v| ≤ |a-b|+|b| * |u-v| := by
  have up : 0<u := by linarith
  have vp : 0<v := by linarith
  have uv : 1 ≤ u*v := one_le_mul_of_one_le_of_one_le u1 v1
  have eq : a/u-b/v=(a-b)/u+b*(v-u)/(u*v) := by field_simp;ring
  rw [eq]
  apply (abs_add_le ..).trans
  rw [abs_div,abs_div,abs_of_pos up,abs_of_pos (mul_pos up vp),abs_mul,abs_sub_comm v u]
  exact add_le_add (div_le_self (abs_nonneg _) u1) (div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) uv)

private theorem endpoint_move {u v u' v' m z B : ℝ} (v1 : 1 ≤ v) (v1' : 1 ≤ v')
    (u1' : 1 ≤ u') (u2' : u' ≤ 2) (zz : |z| ≤ B) :
    |(m+u*z)/v-(m+u'*z)/v'| ≤ B*|u-u'|+(|m|+2*B)*|v-v'| := by
  have h := quotient_error (a:=m+u*z) (b:=m+u'*z) v1 v1'
  rw [show m+u*z-(m+u'*z)=(u-u')*z by ring,abs_mul] at h
  apply h.trans
  have t : |m+u'*z| ≤ |m|+2*B := by
    apply (abs_add_le ..).trans;rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ u')]
    exact add_le_add le_rfl (mul_le_mul u2' zz (abs_nonneg _) (by norm_num))
  exact add_le_add ((mul_le_mul_of_nonneg_left zz (abs_nonneg _)).trans_eq (mul_comm ..))
    (mul_le_mul_of_nonneg_right t (abs_nonneg _))

theorem hurwitz_normalized_chord_lipschitz {B u v u' v' m x X y Y : ℝ}
    (u1 : 1 ≤ u) (v1 : 1 ≤ v) (u1' : 1 ≤ u') (u2' : u' ≤ 2) (v1' : 1 ≤ v')
    (x0 : 0 ≤ x) (XB : X ≤ B) (yy : |y| ≤ B) (YY : |Y| ≤ B) (s : Bool) :
    |hurwitzNormalizedChord u v m s x X y Y-hurwitzNormalizedChord u' v' m s x X y Y|
      ≤ 4*(1+|m|+B)*(|u-u'|+|v-v'|) := by
  let R := B*|u-u'|+(|m|+2*B)*|v-v'|
  have b0 : 0 ≤ B := (abs_nonneg _).trans yy
  have pos (z : ℝ) (h : |z| ≤ B) : |(m+u*z)/v-(m+u'*z)/v'| ≤ R :=
    endpoint_move v1 v1' u1' u2' h
  have neg (z : ℝ) (h : |z| ≤ B) : |(m+ -(u*z))/v-(m+ -(u'*z))/v'| ≤ R := by
    simpa only [mul_neg] using pos (-z) (by simpa only [abs_neg] using h)
  let a := hurwitzDeterminantLower u v m x y Y s
  let b := hurwitzDeterminantUpper u v m X y Y s
  let a' := hurwitzDeterminantLower u' v' m x y Y s
  let b' := hurwitzDeterminantUpper u' v' m X y Y s
  have lo : |a-a'| ≤ R := by
    dsimp only [a,a',hurwitzDeterminantLower]
    apply (abs_max_sub_max_le_max ..).trans
    rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]
    cases s
    · exact pos y yy
    · exact neg Y YY
  have hi : |b-b'| ≤ R := by
    dsimp only [b,b',hurwitzDeterminantUpper]
    apply (abs_min_sub_min_le_max ..).trans
    rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]
    cases s
    · exact pos Y YY
    · exact neg y yy
  let L := max 0 (b-a)
  let L' := max 0 (b'-a')
  have LL : |L-L'| ≤ R+R := by
    apply (abs_max_sub_max_le_max ..).trans
    rw [sub_self,abs_zero,max_eq_right (abs_nonneg _),show b-a-(b'-a')=(b-b')+ -(a-a') by ring]
    exact (abs_add_le ..).trans (add_le_add hi (by simpa only [abs_neg] using lo))
  have small : |L'| ≤ B := by
    rw [abs_of_nonneg (le_max_left 0 _)];apply max_le b0
    have hb : b' ≤ X := min_le_left ..
    have ha : x ≤ a' := le_max_left ..
    linarith only [ha,hb,x0,XB]
  change |L/u-L'/u'| ≤ _
  have q := (quotient_error (a:=L) (b:=L') u1 u1').trans (add_le_add LL (mul_le_mul_of_nonneg_right small (abs_nonneg _)))
  apply q.trans
  dsimp only [R]
  nlinarith only [mul_nonneg (abs_nonneg m) (abs_nonneg (u-u')),mul_nonneg b0 (abs_nonneg (u-u')),
    mul_nonneg (abs_nonneg m) (abs_nonneg (v-v')),abs_nonneg (u-u'),abs_nonneg (v-v')]

end YoungWu
end

-- CompactRadialProfile
section
open Real Finset
namespace YoungWu
open private radial_log_derivative inverse_root_step from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass
open private mellin_envelope from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass

noncomputable def hurwitzNormalizedParityProfile (κ : ℕ) (y : ℝ) : ℂ :=
  hurwitzRadialIntegral κ y/(sqrt y:ℂ)

noncomputable def hurwitzNormalizedSignedProfile (s : Bool) (y : ℝ) : ℂ :=
  (hurwitzNormalizedParityProfile 0 y+(if s then -(1:ℂ) else 1)*hurwitzNormalizedParityProfile 1 y)/2

theorem hurwitz_signed_profile_exact (p : ℕ) (pp : 0<p) (h k : ℕ) (s : Bool) :
    (sqrt p:ℂ)*hurwitzMellinSignedRayWeight p ((h,k),s)=
      hurwitzNormalizedSignedProfile s (((h:ℝ)*k)/p) := by
  have _hp : 0<(p:ℝ) := Nat.cast_pos.mpr pp
  have eq (κ : ℕ) : (sqrt p:ℂ)*hurwitzMellinParityWeight κ p (h,k)=
      hurwitzNormalizedParityProfile κ (((h:ℝ)*k)/p) := by
    unfold hurwitzMellinParityWeight hurwitzNormalizedParityProfile hurwitzRayArea
    simp only [Nat.cast_mul,sqrt_div (mul_nonneg (Nat.cast_nonneg h) (Nat.cast_nonneg k)),Complex.ofReal_div]
    rw [div_div_eq_mul_div];ring
  cases s <;> simp only [hurwitzMellinSignedRayWeight,hurwitzNormalizedSignedProfile,
    Bool.false_eq_true,ite_false,ite_true,neg_mul,one_mul,←sub_eq_add_neg,←eq] <;> ring

private theorem parity_profile_bounds (κ : ℕ) {a : ℝ} (ap : 0<a) :
    ∃ C : ℝ,0 ≤ C ∧ (∀x : ℝ,a ≤ x → ‖hurwitzNormalizedParityProfile κ x‖ ≤ C) ∧
    ∀{x y : ℝ},a ≤ x → a ≤ y →
      ‖hurwitzNormalizedParityProfile κ x-hurwitzNormalizedParityProfile κ y‖ ≤ C*|x-y| := by
  obtain ⟨D,d0,G⟩ := radial_log_derivative κ
  obtain ⟨C,c0,F⟩ := mellin_envelope κ (J:=0) le_rfl
  let b := sqrt a
  have bp : 0<b := sqrt_pos.mpr ap
  let M := C*(1+max 0 (log a⁻¹))
  have m0 : 0 ≤ M := mul_nonneg c0 (by linarith [le_max_left (0:ℝ) (log a⁻¹)])
  have bound {x : ℝ} (h : a ≤ x) : ‖hurwitzRadialIntegral κ x‖ ≤ M := by
    have t := F (ap.trans_le h)
    simp only [rpow_zero,min_self,mul_one] at t
    apply t.trans;dsimp only [M]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (max_le_max_left 0 (log_le_log (inv_pos.mpr (ap.trans_le h)) (inv_anti₀ ap h)))) c0
  have diff {x y : ℝ} (hx : a ≤ x) (hy : a ≤ y) :
      ‖hurwitzRadialIntegral κ x-hurwitzRadialIntegral κ y‖ ≤ (D/a)*|x-y| := by
    have t := (convex_Ici a).norm_image_sub_le_of_norm_deriv_le
      (f:=hurwitzRadialIntegral κ) (𝕜:=ℝ) (C:=D/a)
      (fun w hw=>(G (ap.trans_le hw)).1)
      (fun w hw=>by
        have wp := ap.trans_le hw
        have g := (G wp).2
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos wp] at g
        apply (le_div_iff₀ ap).mpr
        exact (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans ((mul_comm ..).le.trans g))
      (show y∈Set.Ici a from hy) (show x∈Set.Ici a from hx)
    simpa only [Real.norm_eq_abs] using t
  have sqrtinv {x y : ℝ} (hx : a ≤ x) (xy : x ≤ y) :
      |(sqrt y)⁻¹-(sqrt x)⁻¹| ≤ |y-x|/(b*b^2) := by
    rw [abs_of_nonneg (sub_nonneg.mpr xy)]
    exact inverse_root_step bp (sqrt_le_sqrt hx) (sqrt_le_sqrt xy) (sub_nonneg.mpr xy)
      (by rw [sq_sqrt (ap.le.trans (hx.trans xy)),sq_sqrt (ap.le.trans hx)])
  let V := (D/a)/b+M/(b*b^2)
  have v0 : 0 ≤ V := add_nonneg (div_nonneg (div_nonneg d0 ap.le) bp.le) (div_nonneg m0 (by positivity))
  have step {x y : ℝ} (hx : a ≤ x) (xy : x ≤ y) :
      ‖hurwitzNormalizedParityProfile κ y-hurwitzNormalizedParityProfile κ x‖ ≤ V*|y-x| := by
    let f := hurwitzRadialIntegral κ
    have id : hurwitzNormalizedParityProfile κ y-hurwitzNormalizedParityProfile κ x=
        (f y-f x)/(sqrt y:ℂ)+f x*(((sqrt y)⁻¹-(sqrt x)⁻¹:ℝ):ℂ) := by
      unfold hurwitzNormalizedParityProfile;dsimp only [f];push_cast;ring
    rw [id]
    apply (norm_add_le ..).trans
    rw [norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg y)]
    apply (add_le_add (div_le_div₀ (mul_nonneg (div_nonneg d0 ap.le) (abs_nonneg _)) (diff (hx.trans xy) hx) bp (sqrt_le_sqrt (hx.trans xy)))
      (mul_le_mul (bound hx) (sqrtinv hx xy) (abs_nonneg _) m0)).trans_eq
    dsimp only [V];ring
  refine ⟨M/b+V,add_nonneg (div_nonneg m0 bp.le) v0,fun x hx=>?_,fun {x y} hx hy=>?_⟩
  · unfold hurwitzNormalizedParityProfile
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
    exact (div_le_div₀ m0 (bound hx) bp (sqrt_le_sqrt hx)).trans (le_add_of_nonneg_right v0)
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (div_nonneg m0 bp.le)) (abs_nonneg _))
    rcases le_total y x with yx|xy
    · exact step hy yx
    · rw [norm_sub_rev,abs_sub_comm];exact step hx xy

theorem hurwitz_signed_profile_lipschitz {a : ℝ} (ap : 0<a) : ∃ C : ℝ,0 ≤ C ∧
    ∀s : Bool,(∀x : ℝ,a ≤ x → ‖hurwitzNormalizedSignedProfile s x‖ ≤ C) ∧
      ∀{x y : ℝ},a ≤ x → a ≤ y →
        ‖hurwitzNormalizedSignedProfile s x-hurwitzNormalizedSignedProfile s y‖ ≤ C*|x-y| := by
  obtain ⟨A,a0,va,da⟩ := parity_profile_bounds 0 ap
  obtain ⟨B,b0,vb,db⟩ := parity_profile_bounds 1 ap
  refine ⟨(A+B)/2,by positivity,fun s=>?_⟩
  let c : ℂ := if s then -1 else 1
  have c1 : ‖c‖=1 := by cases s <;> simp [c]
  constructor
  · intro x hx;unfold hurwitzNormalizedSignedProfile
    rw [norm_div,Complex.norm_two]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply (norm_add_le ..).trans
    rw [norm_mul,c1,one_mul]
    exact add_le_add (va x hx) (vb x hx)
  · intro x y hx hy
    let f := hurwitzNormalizedParityProfile 0
    let g := hurwitzNormalizedParityProfile 1
    change ‖(f x+c*g x)/2-(f y+c*g y)/2‖ ≤ _
    rw [show (f x+c*g x)/2-(f y+c*g y)/2=((f x-f y)+c*(g x-g y))/2 by ring,norm_div,Complex.norm_two]
    calc
      _ ≤ (A*|x-y|+B*|x-y|)/2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        apply (norm_add_le ..).trans
        rw [norm_mul,c1,one_mul]
        exact add_le_add (da hx hy) (db hx hy)
      _=_ := by ring

end YoungWu
end

-- ExplicitDiagonalAffine
section
open Finset Real Set
namespace YoungWu
open private paritySquareMass from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part021RayMean
open private radial_model_add from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part021RayMean

noncomputable def hurwitzRadialTransitionDerivative (κ : ℕ) : ℝ→ℝ :=
  hurwitzRayBranchDerivative (hurwitzRadialSquareLow κ) (hurwitzRadialSquareHigh κ)

noncomputable def hurwitzParityTransitionCoefficients (κ : ℕ) : Fin 5→ℝ :=
  ![hurwitzRayTransitionOffset (hurwitzRadialTransitionDerivative κ),
    hurwitzRayTransitionLinear (hurwitzRadialTransitionDerivative κ),0,0,0]

noncomputable def hurwitzExactParityCoefficients (κ : ℕ) (i : Fin 5) : ℝ :=
  hurwitzParityModelCoeffs κ i+hurwitzParityTransitionCoefficients κ i

noncomputable def hurwitzExactDiagonalCoefficients (i : Fin 5) : ℝ :=
  (hurwitzExactParityCoefficients 0 i+hurwitzExactParityCoefficients 1 i)/2

private theorem explicit_radial (κ : ℕ) :
    HurwitzPrimeError (fun p _ => hurwitzFullRadialEnergy κ p-hurwitzPolynomial (hurwitzExactParityCoefficients κ) p) := by
  let v := hurwitzRadialConstant κ
  let hi (y : ℝ) := ‖hurwitzRadialIntegral κ y‖^2
  let lo (y : ℝ) := hi y-‖v-(log y:ℂ)‖^2
  let F (y : ℝ) := if y≤1 then lo y else hi y
  obtain ⟨D,d0,dl,dh,sl,sh⟩ := hurwitz_radial_square_branches κ
  let l := hurwitzRayTransitionLinear (hurwitzRadialTransitionDerivative κ)
  let k := hurwitzRayTransitionOffset (hurwitzRadialTransitionDerivative κ)
  obtain ⟨C,c0,H⟩ := hurwitz_ray_abel_of_branches_explicit lo hi d0 dl dh sl sh
  let T (p : ℕ) := ∑' z : ℕ×ℕ,hurwitzRayArithmeticWeight z*F (((z.1*z.2:ℕ):ℝ)/(p:ℝ))
  have check (p : ℕ) (hp : 0<p) : HasSum (fun z : ℕ×ℕ => hurwitzRayArithmeticWeight z*
      ‖hurwitzRadialIntegral κ (((z.1*z.2:ℕ):ℝ)/(p:ℝ))‖^2) (T p+hurwitzRayFullModel v.re v.im p) := by
    have trans := (H (Nat.cast_pos (α:=ℝ).mpr hp)).1.hasSum
    have exactSum := trans.add (hurwitz_ray_baseline_hasSum v hp)
    exact exactSum.congr_fun (fun z => (radial_model_add κ z _).symm)
  let a:=hurwitzParityModelCoeffs κ
  have A : HurwitzPrimeError (fun p _ => hurwitzRayFullModel v.re v.im p-hurwitzPolynomial a p) := by
    simpa only [rpow_one,Nat.floor_natCast,hurwitzRayFullModel,a,hurwitzParityModelCoeffs,v] using
      hurwitz_ray_model_prime_explicit (β:=1) (by norm_num) (by norm_num) v.re v.im
  let d : Fin 5→ℝ := ![k,l,0,0,0]
  have poly (p : ℕ) : hurwitzPolynomial (fun j=>a j+d j) p=hurwitzPolynomial a p+(l*log p+k) := by
    simp [hurwitzPolynomial,d,Fin.sum_univ_succ];ring
  intro ε ep
  obtain ⟨B,bp,E⟩ := A ε ep
  refine ⟨C+B,by positivity,fun p _ hp => ?_⟩
  have pp : 0<p := by omega
  have p1 : (1:ℝ)≤p := by exact_mod_cast (show 1≤p by omega)
  have p0 : 0<(p:ℝ) := Nat.cast_pos.mpr pp
  have qt : (p:ℝ)^(-(1/14:ℝ))≤(p:ℝ)^(-(1/14:ℝ)+ε) := rpow_le_rpow_of_exponent_le p1 (by linarith)
  have ht := (H p0).2
  change |T p-(l*log p+k)|≤_ at ht
  change |hurwitzFullRadialEnergy κ p-hurwitzPolynomial (fun j=>a j+d j) p|≤_
  rw [hurwitzFullRadialEnergy,(check p pp).tsum_eq,poly,
    show T p+hurwitzRayFullModel v.re v.im p-(hurwitzPolynomial a p+(l*log p+k))=
      (T p-(l*log p+k))+(hurwitzRayFullModel v.re v.im p-hurwitzPolynomial a p) by ring]
  exact (abs_add_le ..).trans ((add_le_add (ht.trans (mul_le_mul_of_nonneg_left qt c0)) (E p hp)).trans_eq (add_mul ..).symm)

private theorem explicit_parity (κ : ℕ) : HurwitzPrimeError (fun p _ => paritySquareMass κ p-hurwitzPolynomial (hurwitzExactParityCoefficients κ) p) := by
  let a:=hurwitzExactParityCoefficients κ
  have model := explicit_radial κ
  obtain ⟨D,dp,est⟩ := hurwitz_all_ray_parity_comparison κ
  intro ε ep
  obtain ⟨C,cp,b⟩ := model ε ep
  refine ⟨D+C,by positivity,fun p _ hp => ?_⟩
  have P : (1:ℝ)≤p := by exact_mod_cast (show 1≤p by omega)
  have budget : 1/(p:ℝ)≤(p:ℝ)^(-(1/14:ℝ)+ε) := by
    rw [one_div,←rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le P (by linarith)
  have e := (est p).trans ((show D/(p:ℝ)=D*(1/p) by ring).le.trans (mul_le_mul_of_nonneg_left budget dp))
  exact (abs_sub_le _ (hurwitzFullRadialEnergy κ p) _).trans ((add_le_add e (b p hp)).trans_eq (add_mul ..).symm)

theorem hurwitz_exact_diagonal_quartic : HurwitzPrimeError
    (fun p _ => hurwitzAllRayDiagonalMass p (p^2)-hurwitzPolynomial hurwitzExactDiagonalCoefficients p) := by
  let a:=hurwitzExactParityCoefficients 0
  let b:=hurwitzExactParityCoefficients 1
  have H:=explicit_parity 0
  have J:=explicit_parity 1
  let f (i : Fin 5) := (a i+b i)/2
  intro ε ep
  obtain ⟨A,ap,hs⟩ := H ε ep
  obtain ⟨B,bp,js⟩ := J ε ep
  refine ⟨(A+B)/2,by positivity,fun p _ hp => ?_⟩
  have eq : hurwitzAllRayDiagonalMass p (p^2)=(paritySquareMass 0 p+paritySquareMass 1 p)/2 := by
    simp only [hurwitzAllRayDiagonalMass,hurwitzRayParitySquare,paritySquareMass]
    rw [←sum_div,sum_add_distrib]
  have pol : hurwitzPolynomial f p=(hurwitzPolynomial a p+hurwitzPolynomial b p)/2 := by
    unfold hurwitzPolynomial
    rw [←sum_add_distrib,sum_div];apply sum_congr rfl;intro i _;dsimp only [f];ring
  change |hurwitzAllRayDiagonalMass p (p^2)-hurwitzPolynomial f p|≤_
  rw [eq,pol,show (paritySquareMass 0 p+paritySquareMass 1 p)/2-(hurwitzPolynomial a p+hurwitzPolynomial b p)/2=
    ((paritySquareMass 0 p-hurwitzPolynomial a p)+(paritySquareMass 1 p-hurwitzPolynomial b p))/2 by ring,
    abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_div_of_nonneg_right ((abs_add_le ..).trans (add_le_add (hs p hp) (js p hp))) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

theorem hurwitz_exact_diagonal_linear :
    hurwitzExactDiagonalCoefficients 1=hurwitzDiagonalModelCoeffs 1+
      (hurwitzRayTransitionLinear (hurwitzRadialTransitionDerivative 0)+
       hurwitzRayTransitionLinear (hurwitzRadialTransitionDerivative 1))/2 := by
  simp [hurwitzExactDiagonalCoefficients,hurwitzExactParityCoefficients,hurwitzParityTransitionCoefficients,
    hurwitzDiagonalModelCoeffs];ring

end YoungWu
end

-- RadialAbelMoments
section
open Set Real Filter MeasureTheory
open scoped Topology Classical
namespace YoungWu
open private branch_tails from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part021RayMean

private theorem log_power_ends {lo hi : ℝ→ℝ} {B : ℝ} (m : ℕ)
    (sl : ∀ x∈Ioc (0:ℝ) 1,|lo x|≤B*x^(1/7:ℝ))
    (sh : ∀ x∈Ici (1:ℝ),|hi x|≤B/x) :
    Tendsto (fun x => (log x)^m*lo x) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun x => (log x)^m*hi x) atTop (𝓝 0) := by
  constructor
  · have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (m:ℝ)
        (by norm_num : -(1/7:ℝ)<0)).tendsto_div_nhds_zero.const_mul B
    apply squeeze_zero_norm' (a:=fun x:ℝ => B*(|log x|^m/x^(-(1/7:ℝ)))) _ (by simpa using h)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))] with x hx hx1
    have xp : 0<x := hx
    have h1 : x<1 := hx1
    rw [Real.norm_eq_abs,abs_mul,abs_pow,rpow_neg xp.le,div_inv_eq_mul]
    exact (mul_le_mul_of_nonneg_left (sl _ ⟨xp,h1.le⟩) (pow_nonneg (abs_nonneg _) _)).trans_eq (by ring)
  · have h := (isLittleO_log_rpow_rpow_atTop (m:ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.const_mul B
    apply squeeze_zero_norm' (a:=fun x:ℝ => B*((log x)^m/x)) _ (by simpa using h)
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (log_nonneg hx)]
    exact (mul_le_mul_of_nonneg_left (sh _ hx) (pow_nonneg (log_nonneg hx) _)).trans_eq (by ring)

noncomputable def hurwitzRayTransitionIntegrand (lo hi : ℝ→ℝ) (x : ℝ) :=
  ((Ioc (0:ℝ) 1).indicator lo x+(Ioi (1:ℝ)).indicator hi x)/x

theorem hurwitz_ray_abel_moment {lo hi : ℝ→ℝ} {B : ℝ} (b0 : 0≤B)
    (dl : ∀ x∈Ioc (0:ℝ) 1,DifferentiableAt ℝ lo x)
    (dh : ∀ x∈Ici (1:ℝ),DifferentiableAt ℝ hi x)
    (sl : ∀ x∈Ioc (0:ℝ) 1,|lo x|≤B*x^(1/7:ℝ) ∧ |x*deriv lo x|≤B*x^(1/7:ℝ))
    (sh : ∀ x∈Ici (1:ℝ),|hi x|≤B/x ∧ |x*deriv hi x|≤B/x)
    (n : ℕ) (nn : n≤1) :
    (∫ x in Ioi (0:ℝ),(log x)^(n+1)*hurwitzRayBranchDerivative lo hi x)=
    ((n:ℝ)+1)*(∫ x in Ioi (0:ℝ),(log x)^n*hurwitzRayTransitionIntegrand lo hi x) := by
  let f := hurwitzRayTransitionIntegrand lo hi
  let g := hurwitzRayBranchDerivative lo hi
  have fm : Measurable f := by
    have l : Measurable ((Ioc (0:ℝ) 1).indicator lo) := by
      rw [show (Ioc (0:ℝ) 1).indicator lo=(Ioc 0 1).piecewise lo 0 by funext x; by_cases e:x∈Ioc (0:ℝ) 1 <;>simp [e,Set.piecewise]]
      exact ContinuousOn.measurable_piecewise (fun x hx => (dl x hx).continuousAt.continuousWithinAt) continuous_zero.continuousOn measurableSet_Ioc
    have h : Measurable ((Ioi (1:ℝ)).indicator hi) := by
      rw [show (Ioi (1:ℝ)).indicator hi=(Ioi 1).piecewise hi 0 by funext x; by_cases e:x∈Ioi (1:ℝ) <;>simp [e,Set.piecewise]]
      exact ContinuousOn.measurable_piecewise (fun x hx => (dh x (show 1<x from hx).le).continuousAt.continuousWithinAt) continuous_zero.continuousOn measurableSet_Ioi
    exact (l.add h).div measurable_id
  have gm : Measurable g := (measurable_deriv lo).neg.ite measurableSet_Iic (measurable_deriv hi).neg
  have left (x : ℝ) (hx : x∈Ioc (0:ℝ) 1) : f x=lo x/x ∧ g x= -deriv lo x := by
    simp [f,g,hurwitzRayTransitionIntegrand,hurwitzRayBranchDerivative,hx,not_lt.mpr hx.2,hx.2]
  have right (x : ℝ) (hx : 1<x) : f x=hi x/x ∧ g x= -deriv hi x := by
    simp [f,g,hurwitzRayTransitionIntegrand,hurwitzRayBranchDerivative,hx,not_le.mpr hx]
  have small (x : ℝ) (hx : x∈Ioc (0:ℝ) 1) :
      |f x|≤B*x^(-(6/7:ℝ)) ∧ |g x|≤B*x^(-(6/7:ℝ)) := by
    have h := sl x hx
    rw [(left x hx).1,(left x hx).2,abs_neg,abs_div,abs_of_pos hx.1]
    have eq : B*x^(-(6/7:ℝ))*x=B*x^(1/7:ℝ) := by rw [mul_assoc,←rpow_add_one hx.1.ne'];norm_num
    refine ⟨(div_le_iff₀ hx.1).mpr (h.1.trans_eq eq.symm),?_⟩
    rw [←mul_le_mul_iff_left₀ hx.1,eq,mul_comm |deriv lo x| x]
    simpa only [eq,abs_mul,abs_of_pos hx.1] using h.2
  have big (x : ℝ) (hx : 1<x) :
      |f x|≤B*x^(-(2:ℝ)) ∧ |g x|≤B*x^(-(2:ℝ)) := by
    have xp := zero_lt_one.trans hx
    have h := sh x hx.le
    rw [(right x hx).1,(right x hx).2,abs_neg,abs_div,abs_of_pos xp]
    have eq : B*x^(-(2:ℝ))*x=B/x := by rw [mul_assoc,←rpow_add_one xp.ne'];norm_num [div_eq_mul_inv,Real.rpow_neg_one]
    refine ⟨(div_le_iff₀ xp).mpr (h.1.trans_eq eq.symm),?_⟩
    rw [←mul_le_mul_iff_left₀ xp,eq,mul_comm |deriv hi x| x]
    simpa only [eq,abs_mul,abs_of_pos xp] using h.2
  have hF := hurwitz_ray_derivative_moments fm b0 (fun x hx => (small x hx).1) (fun x hx => (big x hx).1)
  have hG := hurwitz_ray_derivative_moments gm b0 (fun x hx => (small x hx).2) (fun x hx => (big x hx).2)
  have fi : IntegrableOn (fun x => (log x)^n*f x) (Ioi 0) := by
    interval_cases n
    · simpa using hF.1
    · simpa using hF.2.1
  have gi : IntegrableOn (fun x => (log x)^(n+1)*g x) (Ioi 0) := by
    interval_cases n
    · simpa using hG.2.1
    · simpa using hG.2.2.1
  let G (x : ℝ) := (log x)^(n+1)*g x-((n:ℝ)+1)*((log x)^n*f x)
  have Gi : IntegrableOn G (Ioi 0) := gi.sub (fi.const_mul _)
  have d (v : ℝ→ℝ) (x : ℝ) (xp : 0<x) (hv : DifferentiableAt ℝ v x) (h : f x=v x/x) (k : g x= -deriv v x) :
      HasDerivAt (fun y => (log y)^(n+1)*v y) (-G x) x := by
    apply (((Real.hasDerivAt_log xp.ne').pow (n+1)).mul hv.hasDerivAt).congr_deriv
    dsimp only [G];rw [h,k];simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,Pi.pow_apply];ring
  have lim := log_power_ends (n+1) (fun x hx => (sl x hx).1) (fun x hx => (sh x hx).1)
  have co : ContinuousAt (fun x => (log x)^(n+1)*hi x) 1 :=
    ((continuousAt_log (by norm_num)).pow _).mul (dh 1 (mem_Ici.mpr le_rfl)).continuousAt
  have t := (branch_tails (fun x => (log x)^(n+1)*lo x) (fun x => (log x)^(n+1)*hi x) G
    (fun x hx => d lo x hx.1 (dl _ hx) (left _ hx).1 (left _ hx).2)
    (fun x (hx : 1<x) => d hi x (zero_lt_one.trans hx) (dh _ hx.le) (right _ hx).1 (right _ hx).2)
    co lim.1 lim.2 Gi).2
  simp only [log_one,zero_pow (Nat.succ_ne_zero n),zero_mul,sub_zero,zero_add] at t
  rw [show (∫ x in Ioi (0:ℝ),G x)=(∫ x in Ioi (0:ℝ),(log x)^(n+1)*g x)-
    ((n:ℝ)+1)*(∫ x in Ioi (0:ℝ),(log x)^n*f x) by
      unfold G;rw [integral_sub gi (fi.const_mul _),integral_const_mul]] at t
  exact sub_eq_zero.mp t

noncomputable def hurwitzRadialAbelMoment (κ n : ℕ) : ℝ :=
  ∫ x in Ioi (0:ℝ),(log x)^n*hurwitzRayTransitionIntegrand (hurwitzRadialSquareLow κ) (hurwitzRadialSquareHigh κ) x

theorem hurwitz_radial_transition_values (κ : ℕ) :
    hurwitzRayTransitionLinear (hurwitzRadialTransitionDerivative κ)=
      (6/π^2)*hurwitzRadialAbelMoment κ 0 ∧
    hurwitzRayTransitionOffset (hurwitzRadialTransitionDerivative κ)=
      (2*Real.eulerMascheroniConstant*(6/π^2)-2*(deriv riemannZeta 2/(riemannZeta 2)^2).re)*hurwitzRadialAbelMoment κ 0+
        (6/π^2)*hurwitzRadialAbelMoment κ 1 := by
  obtain ⟨B,b,dl,dh,sl,sh⟩:=hurwitz_radial_square_branches κ
  have a:=hurwitz_ray_abel_moment b dl dh sl sh 0 (by decide)
  have c:=hurwitz_ray_abel_moment b dl dh sl sh 1 (by decide)
  have a' : (∫ x in Ioi (0:ℝ),log x*hurwitzRadialTransitionDerivative κ x)=hurwitzRadialAbelMoment κ 0 := by
    simpa only [hurwitzRadialAbelMoment,hurwitzRadialTransitionDerivative,Nat.cast_zero,zero_add,pow_one,one_mul,pow_zero] using a
  have c' : (∫ x in Ioi (0:ℝ),(log x)^2*hurwitzRadialTransitionDerivative κ x)=2*hurwitzRadialAbelMoment κ 1 := by
    simpa only [hurwitzRadialAbelMoment,hurwitzRadialTransitionDerivative,Nat.cast_one,one_add_one_eq_two,pow_one] using c
  unfold hurwitzRayTransitionLinear hurwitzRayTransitionOffset
  rw [a',c',hurwitz_ray_mass_linear_value]
  constructor <;>ring

end YoungWu
end

-- MobiusThirdMoment
section
open Real Filter
open scoped Topology
namespace YoungWu

theorem hurwitz_moebius_log_moment (j : ℕ) :
    HasSum (fun n : ℕ=>(ArithmeticFunction.moebius n:ℝ)/(n:ℝ)^2*(log n)^j)
      (((-1:ℂ)^j*iteratedDeriv j (fun z : ℂ=>(riemannZeta z)⁻¹) 2)).re := by
  let f (n : ℕ) : ℂ := ArithmeticFunction.moebius n
  have ab : LSeries.abscissaOfAbsConv f<(2:ℂ).re := by
    rw [show LSeries.abscissaOfAbsConv f=1 from ArithmeticFunction.abscissaOfAbsConv_moebius]
    exact EReal.coe_lt_coe_iff.mpr (by norm_num : (1:ℝ)<(2:ℂ).re)
  have high : ∀ᶠ z : ℂ in 𝓝 2,1<z.re := (Complex.continuous_re.continuousAt (x:=2)).eventually (lt_mem_nhds (by norm_num))
  have e : LSeries f=ᶠ[𝓝 (2:ℂ)] (fun z=>(riemannZeta z)⁻¹) := by
    filter_upwards [high] with z hz
    have h:=ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hz
    rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hz] at h
    rw [←one_div,eq_div_iff (riemannZeta_ne_zero_of_one_lt_re hz),mul_comm];exact h
  have v:=LSeries_iteratedDeriv j ab
  rw [e.iteratedDeriv_eq j] at v
  have mul : (-1:ℂ)^j*iteratedDeriv j (fun z : ℂ=>(riemannZeta z)⁻¹) 2=LSeries (LSeries.logMul^[j] f) 2 := by
    rw [v,←mul_assoc,←mul_pow];norm_num
  have abj (i : ℕ) : LSeries.abscissaOfAbsConv (LSeries.logMul^[i] f)=LSeries.abscissaOfAbsConv f := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',LSeries.abscissaOfAbsConv_logMul,ih]
  have term (i n : ℕ) : (LSeries.logMul^[i] f) n=(Complex.log n)^i*f n := by
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply',LSeries.logMul,ih,pow_succ];ring
  have hs := (LSeriesSummable_of_abscissaOfAbsConv_lt_re (f:=LSeries.logMul^[j] f) (s:=2) (by rwa [abj])).LSeriesHasSum
  rw [mul]
  have h := RCLike.hasSum_re ℂ hs
  convert h using 1
  ext n
  by_cases hn : n=0
  · simp [hn]
  · rw [LSeries.term_of_ne_zero hn]
    have eq : (LSeries.logMul^[j] f) n/(n:ℂ)^(2:ℂ)=
        (((ArithmeticFunction.moebius n:ℝ)/(n:ℝ)^2*(log n)^j:ℝ):ℂ) := by
      simp only [term,f,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_intCast,
        Complex.ofReal_natCast,Complex.ofReal_log (Nat.cast_nonneg n),Complex.cpow_ofNat]
      ring
    change _=(((LSeries.logMul^[j] f) n)/(n:ℂ)^(2:ℂ)).re
    rw [eq,Complex.ofReal_re]

end YoungWu
end

-- StieltjesSecondMellin
section
open Real Finset Filter MeasureTheory Set Asymptotics
open scoped Topology
namespace YoungWu
open private firstCoefficient harmonic_growth from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass

theorem hurwitz_mellin_log_cube {t : ℝ} (tp : 0<t) :
    IntegrableOn (fun x : ℝ => (log x)^3*x^(-(t+1))) (Ioi 1) ∧
    (∫ x in Ioi (1:ℝ),(log x)^3*x^(-(t+1)))=6/t^4 := by
  let f (x : ℝ) := -((log x)^3/t+3*(log x)^2/t^2+6*log x/t^3+6/t^4)*x^(-t)
  have h (x : ℝ) (hx : x∈Ici (1:ℝ)) : HasDerivAt f ((log x)^3*x^(-(t+1))) x := by
    have xp:=zero_lt_one.trans_le (show 1≤x from hx)
    have a:=Real.hasDerivAt_log xp.ne'
    have b:=Real.hasDerivAt_rpow_const (p := -t) (Or.inl xp.ne')
    apply ((((((a.pow 3).div_const t).add (((a.pow 2).const_mul 3).div_const (t^2))).add ((a.const_mul 6).div_const (t^3))).add_const (6/t^4)).neg.mul b).congr_deriv
    rw [show -t-1= -(t+1) by ring,show x^(-t)=x^(-(t+1))*x by rw [←rpow_add_one xp.ne'];ring_nf]
    simp only [Pi.pow_apply,Pi.neg_apply,Pi.add_apply]
    field_simp [tp.ne',xp.ne'];ring
  have lim (n : ℕ) : Tendsto (fun x : ℝ => (log x)^n*x^(-t)) atTop (𝓝 0) := by
    apply ((isLittleO_log_rpow_rpow_atTop (n:ℝ) tp).tendsto_div_nhds_zero).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    rw [rpow_natCast,rpow_neg hx,div_eq_mul_inv]
  have l : Tendsto f atTop (𝓝 0) := by
    have e := (((((lim 3).div_const t).add (((lim 2).const_mul 3).div_const (t^2))).add
      (((lim 1).const_mul 6).div_const (t^3))).add ((lim 0).const_mul (6/t^4))).neg
    convert e using 1
    · ext x;dsimp [f];ring
    · simp
  have hI := integrableOn_Ioi_deriv_of_nonneg' h (fun x hx => mul_nonneg (pow_nonneg (log_nonneg hx.le) _) (rpow_nonneg (zero_le_one.trans hx.le) _)) l
  refine ⟨hI,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' h hI l];simp [f]

private noncomputable def secondCoefficient (n : ℕ) := (log (n:ℝ))^2/(n:ℝ)

private theorem growth_second {r : ℝ} (rp : 0<r) :
    (fun n : ℕ => ∑ k∈Finset.Icc 1 n,secondCoefficient k) =O[atTop] fun n=>(n:ℝ)^r := by
  obtain ⟨C,cp,hC⟩:=(harmonic_growth (half_pos rp)).exists_nonneg
  apply IsBigO.of_bound (C/(r/2))
  filter_upwards [hC.bound,eventually_ge_atTop 1] with n hn n1
  have np : (0:ℝ)<n := Nat.cast_pos.mpr n1
  let P:=(n:ℝ)^(r/2)
  have p0 : 0≤P:=rpow_nonneg np.le _
  have e : P*P=(n:ℝ)^r:=by dsimp only [P];rw [←rpow_add np];congr 1;ring
  have lg:=log_le_rpow_div np.le (half_pos rp)
  have hz (k : ℕ) (hk : k∈Finset.Icc 1 n) : 0≤firstCoefficient k := by
    dsimp [firstCoefficient]
    exact div_nonneg (log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hk).1)) (Nat.cast_nonneg _)
  simp only [Real.norm_of_nonneg (sum_nonneg hz),Real.norm_of_nonneg (rpow_nonneg np.le (r/2))] at hn
  have nz (k : ℕ) : 0 ≤ secondCoefficient k:=div_nonneg (sq_nonneg _) (Nat.cast_nonneg k)
  rw [Real.norm_of_nonneg (sum_nonneg (fun k _=>nz k)),
    Real.norm_of_nonneg (rpow_nonneg np.le _)]
  have u : (∑ k∈Finset.Icc 1 n,secondCoefficient k)≤∑ k∈Finset.Icc 1 n,log (n:ℝ)*firstCoefficient k := by
    apply sum_le_sum;intro k hk
    obtain ⟨kl,kr⟩:=Finset.mem_Icc.mp hk
    have b:=log_le_log (Nat.cast_pos.mpr kl) (Nat.cast_le.mpr kr : (k:ℝ)≤n)
    simpa only [secondCoefficient,firstCoefficient,pow_two,mul_div_assoc] using
      mul_le_mul_of_nonneg_right b (hz k hk)
  apply u.trans
  rw [←mul_sum]
  exact (mul_le_mul lg hn (sum_nonneg hz) (div_nonneg p0 (half_pos rp).le)).trans_eq (by rw [←e];dsimp only [P];ring)

private theorem shifted_zeta_second {t : ℝ} (tp : 0<t) :
    LSeries (fun n : ℕ=>(secondCoefficient n:ℂ)) (t:ℂ)=deriv (deriv riemannZeta) (1+(t:ℂ)) := by
  let s:=1+(t:ℂ)
  have sp : 1<s.re := by simp [s,tp]
  have ab : LSeries.abscissaOfAbsConv 1<s.re := by rw [LSeries.abscissaOfAbsConv_one];exact_mod_cast sp
  have eq : LSeries 1=ᶠ[𝓝 s] riemannZeta := (Complex.continuous_re.continuousAt.eventually (lt_mem_nhds sp)).mono
    (fun z h => LSeries_one_eq_riemannZeta h)
  have v:=LSeries_iteratedDeriv 2 ab
  rw [eq.iteratedDeriv_eq 2] at v
  simp only [iteratedDeriv_succ,Function.iterate_succ_apply',Function.iterate_zero_apply] at v
  change deriv (deriv riemannZeta) s=(-1:ℂ)^2*LSeries (LSeries.logMul (LSeries.logMul 1)) s at v
  rw [show (-1:ℂ)^2=1 by norm_num,one_mul] at v
  rw [v]
  unfold LSeries;apply tsum_congr;intro n
  by_cases hn : n=0
  · simp [hn]
  have cn : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn
  simp only [LSeries.term_of_ne_zero hn,secondCoefficient,LSeries.logMul,Pi.one_apply,mul_one,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_log (Nat.cast_nonneg n),Complex.ofReal_natCast,s,Complex.cpow_add _ _ cn,Complex.cpow_one]
  ring

theorem hurwitz_second_harmonic_mellin {t : ℝ} (tp : 0<t) :
    deriv (deriv riemannZeta) (1+(t:ℂ))=
    ((t*∫ x in Ioi (1:ℝ),hurwitzLogHarmonic 2 ⌊x⌋₊*x^(-(t+1)):ℝ):ℂ) := by
  rw [←shifted_zeta_second tp,LSeries_eq_mul_integral_of_nonneg secondCoefficient (r:=t/2) (half_pos tp).le
    (by simpa using half_lt_self tp) (growth_second (half_pos tp)) (fun n=>div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)),
    Complex.ofReal_mul,←integral_complex_ofReal]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x (hx : 1<x)
  have xp:=zero_lt_one.trans hx
  simp only [hurwitzLogHarmonic,hurwitzLogTerm,Complex.ofReal_mul,Complex.ofReal_sum,secondCoefficient,
    Complex.ofReal_cpow xp.le,Complex.ofReal_neg,Complex.ofReal_add,Complex.ofReal_one]

end YoungWu
end

-- StieltjesSecondConstant
section
open Real Finset Filter MeasureTheory Set Asymptotics
open scoped Topology
namespace YoungWu

private theorem zeta_second_pole {s : ℂ} (ne : s≠1) :
    deriv (deriv riemannZeta) s=2/(s-1)^3+deriv (deriv riemannZeta₀) s := by
  have e : deriv riemannZeta=ᶠ[𝓝 s] fun z=> -((z-1)⁻¹)^2+deriv riemannZeta₀ z := by
    filter_upwards [compl_singleton_mem_nhds ne] with z hz using deriv_riemannZeta_eq_neg_inv_sub_sq_add hz
  have d:=((differentiable_riemannZeta₀.analyticAt s).deriv.differentiableAt.hasDerivAt)
  have q:=(((((hasDerivAt_id s).sub_const 1).inv (sub_ne_zero.mpr ne)).pow 2).neg).add d
  rw [e.deriv_eq];apply q.deriv.trans
  let a:=s-1
  have an : a≠0:=sub_ne_zero.mpr ne
  change -(2*(a⁻¹)^1*(-1/a^2))+deriv (deriv riemannZeta₀) s=2/a^3+deriv (deriv riemannZeta₀) s
  field_simp [an]

private theorem regularized_bound :
    ∃ C : ℝ,0≤C ∧ ∀ {t : ℝ},0<t →
    ‖deriv (deriv riemannZeta₀) (1+(t:ℂ))-(hurwitzStieltjes 2:ℝ)‖≤C*t := by
  obtain ⟨D,dp,H⟩:=hurwitz_log_error_bounds
  let weight (x : ℝ) := 25*D*x^(-(3/2:ℝ))
  have wi : IntegrableOn weight (Ioi 1) := (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ)< -1) zero_lt_one).const_mul _
  let C := ∫ x in Ioi (1:ℝ),weight x
  have pos : ∀ᵐ x ∂volume.restrict (Ioi (1:ℝ)),1<x := ae_restrict_mem measurableSet_Ioi
  have cp : 0≤C := integral_nonneg_of_ae (pos.mono (fun x hx => by dsimp [weight];positivity [zero_lt_one.trans hx]))
  refine ⟨C,cp,fun {t} tp => ?_⟩
  let W (x : ℝ) := x^(-(t+1))
  let E (x : ℝ) := hurwitzUpperLogError 2 x
  have em : Measurable E := by
    have a : Measurable (fun x : ℝ => hurwitzLogHarmonic 2 ⌊x⌋₊) := (measurable_of_countable (f:=hurwitzLogHarmonic 2)).comp Nat.measurable_floor
    have b : Measurable (hurwitzLogPrimitive 2) := by unfold hurwitzLogPrimitive;fun_prop
    exact (a.sub b).sub measurable_const
  have wm : Measurable W := by dsimp [W];fun_prop
  have eb (x : ℝ) (hx : 1<x) : ‖E x*W x‖≤weight x := by
    have xp:=zero_lt_one.trans hx
    have h := (H 2 (by decide)).1 x hx.le
    simp only [hurwitzLogEnvelope] at h
    have w0 : 0≤W x := rpow_nonneg xp.le _
    have small : W x≤x^(-(1:ℝ)) := rpow_le_rpow_of_exponent_le hx.le (by linarith)
    have r1:=one_le_rpow hx.le (by norm_num : (0:ℝ)≤1/4)
    have lx:=log_le_rpow_div xp.le (by norm_num : (0:ℝ)<1/4)
    have lt1 : 1+log x≤5*x^(1/4:ℝ):=by linarith only [lx,r1]
    have lt2:=pow_le_pow_left₀ (by linarith only [log_nonneg hx.le] : 0≤1+log x) lt1 2
    have sq : (x^(1/4:ℝ))^2=x^(1/2:ℝ) := by rw [←rpow_mul_natCast xp.le];norm_num
    have lt : (1+log x)^2≤25*x^(1/2:ℝ) := by rw [mul_pow,sq] at lt2;linarith only [lt2]
    change |E x*W x|≤_
    rw [abs_mul,abs_of_nonneg w0]
    apply (mul_le_mul h small w0 (mul_nonneg dp (div_nonneg (sq_nonneg _) xp.le))).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right lt xp.le) dp) (rpow_nonneg xp.le _)).trans_eq
    dsimp [weight]
    rw [div_eq_mul_inv,←rpow_neg_one x]
    have pow : x^(1/2:ℝ)*x^(-(1:ℝ))*x^(-(1:ℝ))=x^(-(3/2:ℝ)) := by rw [←rpow_add xp,←rpow_add xp];norm_num
    linear_combination 25*D*pow
  have ei : IntegrableOn (fun x=>E x*W x) (Ioi 1) :=
    wi.mono' (em.mul wm).aestronglyMeasurable (pos.mono eb)
  have ib : |∫ x in Ioi (1:ℝ),E x*W x|≤C := (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
    (integral_mono_ae ei.norm wi (pos.mono eb))
  have wI : IntegrableOn W (Ioi 1) := integrableOn_Ioi_rpow_of_lt (by linarith : -(t+1)< -1) zero_lt_one
  have wv : (∫ x in Ioi (1:ℝ),W x)=1/t := by rw [show W=fun x=>x^(-(t+1)) from rfl,integral_Ioi_rpow_of_lt (by linarith) zero_lt_one];simp
  obtain ⟨sqI,sqv⟩:=hurwitz_mellin_log_cube tp
  let I := ∫ x in Ioi (1:ℝ),E x*W x
  have eq : (∫ x in Ioi (1:ℝ),hurwitzLogHarmonic 2 ⌊x⌋₊*W x)=
      2/t^4+hurwitzStieltjes 2/t+I := by
    have d (x : ℝ) : hurwitzLogHarmonic 2 ⌊x⌋₊*W x=
        (1/3)*((log x)^3*x^(-(t+1)))+hurwitzStieltjes 2*W x+E x*W x := by
      dsimp only [E,W,hurwitzUpperLogError,hurwitzLogPrimitive,Nat.cast_ofNat,show 2+1=3 by decide];ring
    simp_rw [d]
    have sumI : IntegrableOn (fun x => (1/3)*((log x)^3*x^(-(t+1)))+hurwitzStieltjes 2*W x) (Ioi 1) := (sqI.const_mul (1/3)).add (wI.const_mul (hurwitzStieltjes 2))
    rw [integral_add sumI ei,integral_add (sqI.const_mul (1/3)) (wI.const_mul (hurwitzStieltjes 2)),
        integral_const_mul,integral_const_mul,sqv,wv]
    dsimp only [I];ring
  have aa := hurwitz_second_harmonic_mellin tp
  change deriv (deriv riemannZeta) (1+(t:ℂ))=((t*(∫ x in Ioi (1:ℝ),hurwitzLogHarmonic 2 ⌊x⌋₊*W x):ℝ):ℂ) at aa
  have sn : 1+(t:ℂ)≠1 := by intro e;have := congrArg Complex.re e;simp at this;linarith
  rw [eq,zeta_second_pole sn] at aa
  have val : deriv (deriv riemannZeta₀) (1+(t:ℂ))-(hurwitzStieltjes 2:ℝ)=((t*I:ℝ):ℂ) := by
    push_cast at aa ⊢
    have tn : (t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr tp.ne'
    rw [add_sub_cancel_left,show (t:ℂ)*(2/(t:ℂ)^4+(hurwitzStieltjes 2:ℝ)/(t:ℂ)+I)=2/(t:ℂ)^3+(hurwitzStieltjes 2:ℝ)+(t:ℂ)*I by field_simp [tn]] at aa
    linear_combination aa
  rw [val,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos tp,mul_comm C t]
  exact mul_le_mul_of_nonneg_left ib tp.le

theorem hurwitz_stieltjes_two_derivative : deriv (deriv riemannZeta₀) 1= (hurwitzStieltjes 2:ℝ) := by
  obtain ⟨C,_,b⟩:=regularized_bound
  have q : Tendsto (fun t : ℝ => deriv (deriv riemannZeta₀) (1+(t:ℂ))-(hurwitzStieltjes 2:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun t:ℝ=>C*t) _ (by simpa using (tendsto_id (x:=𝓝 (0:ℝ))).mono_left (nhdsWithin_le_nhds (s:=Ioi 0)) |>.const_mul C)
    filter_upwards [self_mem_nhdsWithin] with t ht using b ht
  have g : Tendsto (fun t:ℝ=>1+(t:ℂ)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)) |>.const_add 1
  have c:=((differentiable_riemannZeta₀.analyticAt (1:ℂ)).deriv.deriv.continuousAt.tendsto.comp g).sub_const ((hurwitzStieltjes 2:ℝ):ℂ)
  exact sub_eq_zero.mp (tendsto_nhds_unique c q)

end YoungWu
end

-- ShortRiemann
section
open Finset MeasureTheory
open scoped Interval
namespace YoungWu

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem mean_integrable (f : ℝ→E) {D : ℝ} (d0 : 0 ≤ D)
    (lip : ∀x∈Set.Icc (1:ℝ) 2,∀y∈Set.Icc (1:ℝ) 2,‖f x-f y‖ ≤ D*|x-y|) :
    IntervalIntegrable f volume 1 2 := by
  have h : LipschitzOnWith ⟨D,d0⟩ f (Set.Icc (1:ℝ) 2) :=
    lipschitzOnWith_iff_norm_sub_le.mpr (fun x hx y hy=>by change ‖f x-f y‖ ≤ D*‖x-y‖;simpa only [Real.norm_eq_abs] using lip x hx y hy)
  exact h.continuousOn.intervalIntegrable_of_Icc (by norm_num)

theorem hurwitz_short_riemann_interval (K : ℕ) (kp : 0<K) (f : ℝ→E) {D : ℝ} (d0 : 0 ≤ D)
    (lip : ∀x∈Set.Icc (1:ℝ) 2,∀y∈Set.Icc (1:ℝ) 2,‖f x-f y‖ ≤ D*|x-y|) :
    ‖((K:ℝ)⁻¹) • (∑ k∈Ioc K (2*K),f ((k:ℝ)/K))-(∫x in (1:ℝ)..2,f x)‖ ≤ D/K := by
  let t (i : ℕ) : ℝ := (i:ℝ)/K
  let q := (K:ℝ)⁻¹
  have kr := Nat.cast_pos (α:=ℝ).mpr kp
  have q0 : 0 ≤ q := (inv_pos.mpr kr).le
  have tk : t K=1 := div_self kr.ne'
  have t2 : t (2*K)=2 := by dsimp only [t];push_cast;field_simp
  have dist (i : ℕ) : t (i+1)-t i=q := by dsimp only [t,q];push_cast;ring
  have mon : Monotone t := fun _ _ e=>div_le_div_of_nonneg_right (Nat.cast_le.mpr e) kr.le
  have A := mean_integrable f d0 lip
  have interval {i : ℕ} (mi : i∈Ico K (2*K)) :
      IntervalIntegrable f volume (t i) (t (i+1)) := by
    apply A.mono_set
    rw [Set.uIcc_of_le (mon (Nat.le_succ _)),Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
    exact Set.Icc_subset_Icc (tk ▸ mon (mem_Ico.mp mi).1) (t2 ▸ mon (mem_Ico.mp mi).2)
  have term {i : ℕ} (mi : i∈Ico K (2*K)) :
      ‖q • f (t (i+1))-(∫x in t i..t (i+1),f x)‖ ≤ D*q*q := by
    have order := mon (Nat.le_succ i)
    have right : t (i+1)∈Set.Icc (1:ℝ) 2 := ⟨tk ▸ mon (by have := (mem_Ico.mp mi).1;omega),t2 ▸ mon (mem_Ico.mp mi).2⟩
    have eq := intervalIntegral.integral_const (a:=t i) (b:=t (i+1)) (f (t (i+1)))
    rw [dist] at eq
    rw [←eq,←intervalIntegral.integral_sub intervalIntegrable_const (interval mi)]
    have g := intervalIntegral.norm_integral_le_of_norm_le_const (C:=D*q)
      (a:=t i) (b:=t (i+1)) (f:=fun x=>f (t (i+1))-f x) (fun x hx=>by
        rw [Set.uIoc_of_le order] at hx
        have sub : x∈Set.Icc (1:ℝ) 2 := ⟨(tk ▸ mon (mem_Ico.mp mi).1).trans hx.1.le,hx.2.trans right.2⟩
        apply (lip _ right x sub).trans (mul_le_mul_of_nonneg_left _ d0)
        rw [abs_of_nonneg (sub_nonneg.mpr hx.2),←dist i];linarith only [hx.1])
    simpa only [dist,abs_of_nonneg q0] using g
  have split := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a:=t) (show K ≤ 2*K by omega) (fun _ m=>interval (mem_Ico.mpr m))
  rw [tk,t2] at split
  have reindex : (∑ k∈Ioc K (2*K),f (t k))=∑ i∈Ico K (2*K),f (t (i+1)) := by
    symm;apply sum_bij (fun i _=>i+1)
    · intro i m;obtain ⟨a,b⟩ := mem_Ico.mp m;exact mem_Ioc.mpr ⟨by omega,by omega⟩
    · intro i _ j _ e;omega
    · intro k m;obtain ⟨a,b⟩ := mem_Ioc.mp m;exact ⟨k-1,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro i _;rfl
  change ‖q • (∑ k∈Ioc K (2*K),f (t k))-_‖ ≤ _
  rw [reindex,←split,smul_sum,←sum_sub_distrib]
  apply (norm_sum_le ..).trans
  apply (sum_le_sum (fun i mi=>term mi)).trans_eq
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*K-K=K by omega]
  dsimp only [q];field_simp

end YoungWu
end

-- PhysicalMicrotile
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu

private theorem radial_product {a C A B x y : ℝ} (ar : a ≤ A) (br : a ≤ B) (xa : a ≤ x) (ya : a ≤ y)
    (c0 : 0 ≤ C) (s t : Bool)
    (H : ∀z : Bool,(∀w : ℝ,a ≤ w → ‖hurwitzNormalizedSignedProfile z w‖ ≤ C) ∧
      ∀{w v : ℝ},a ≤ w → a ≤ v → ‖hurwitzNormalizedSignedProfile z w-hurwitzNormalizedSignedProfile z v‖ ≤ C*|w-v|) :
    ‖hurwitzNormalizedSignedProfile s x*conj (hurwitzNormalizedSignedProfile t y)-
      hurwitzNormalizedSignedProfile s A*conj (hurwitzNormalizedSignedProfile t B)‖ ≤
        C^2*(|x-A|+|y-B|) := by
  let f := hurwitzNormalizedSignedProfile s
  let g := hurwitzNormalizedSignedProfile t
  have eq : f x*conj (g y)-f A*conj (g B)=(f x-f A)*conj (g y)+f A*conj (g y-g B) := by rw [map_sub];ring
  rw [eq]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
  exact (add_le_add (mul_le_mul ((H s).2 xa ar) ((H t).1 y ya) (norm_nonneg _) (mul_nonneg c0 (abs_nonneg _)))
    (mul_le_mul ((H s).1 A ar) ((H t).2 ya br) (norm_nonneg _) c0)).trans_eq (by ring)

end YoungWu
end

-- ContinuousRadialChord
section
open MeasureTheory Real
open scoped ComplexConjugate
namespace YoungWu

noncomputable def hurwitzChordPartner (u v m : ℝ) (s : Bool) (h : ℝ) :=
  if s then (m-v*h)/u else (v*h-m)/u

noncomputable def hurwitzChordDomain (u v m : ℝ) (s : Bool) (x X y Y : ℝ) :=
  Set.Ioc x X ∩ (hurwitzChordPartner u v m s)⁻¹' (Set.Ioc y Y)

theorem hurwitz_chord_domain_volume {u v : ℝ} (up : 0<u) (vp : 0<v) (m : ℝ) (s : Bool) (x X y Y : ℝ) :
    volume.real (hurwitzChordDomain u v m s x X y Y)=hurwitzDeterminantLength u v m s x X y Y := by
  let a:=hurwitzDeterminantLower u v m x y Y s
  let b:=hurwitzDeterminantUpper u v m X y Y s
  let D:=hurwitzChordDomain u v m s x X y Y
  have proj (h : ℝ) := hurwitz_determinant_projection (n:=m) (h:=h) (j:=hurwitzChordPartner u v m s h) up vp s
    (by cases s <;> simp [hurwitzChordPartner] <;> field_simp <;> ring) x X y Y
  have left : Set.Ioo a b⊆D := fun h hh=>by
    obtain ⟨i,j,k,l⟩ := (proj h).2 hh
    exact ⟨⟨i,j⟩,⟨k,l⟩⟩
  have right : D⊆Set.Icc a b := fun h hh=>(proj h).1 ⟨hh.1.1,hh.1.2,hh.2.1,hh.2.2⟩
  have volumeD : volume D=ENNReal.ofReal (b-a) := le_antisymm
    ((measure_mono right).trans_eq Real.volume_Icc)
    (Real.volume_Ioo.symm.le.trans (measure_mono left))
  change (volume D).toReal=max 0 (b-a)
  rw [volumeD,ENNReal.toReal_ofReal',max_comm]

private theorem profile_extended {a : ℝ} (ap : 0<a) (s : Bool) :
    Continuous (fun x : ℝ=>hurwitzNormalizedSignedProfile s (max a x)) := by
  obtain ⟨C,c0,F⟩ := hurwitz_signed_profile_lipschitz ap
  apply LipschitzWith.continuous (K:=⟨C,c0⟩)
  apply lipschitzWith_iff_norm_sub_le.mpr;intro x y
  change ‖hurwitzNormalizedSignedProfile s (max a x)-hurwitzNormalizedSignedProfile s (max a y)‖ ≤ C*‖x-y‖
  rw [Real.norm_eq_abs]
  apply ((F s).2 (le_max_left ..) (le_max_left ..)).trans
  apply mul_le_mul_of_nonneg_left _ c0
  simpa only [sub_self,abs_zero,max_eq_right (abs_nonneg (x-y))] using abs_max_sub_max_le_max a x a y

private theorem domain_meas (u v m : ℝ) (s : Bool) (x X y Y : ℝ) :
    MeasurableSet (hurwitzChordDomain u v m s x X y Y) := by
  have f : Continuous (hurwitzChordPartner u v m s) := by cases s <;> unfold hurwitzChordPartner <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  exact measurableSet_Ioc.inter (f.measurable measurableSet_Ioc)

private theorem domain_fin (u v m : ℝ) (s : Bool) (x X y Y : ℝ) :
    volume (hurwitzChordDomain u v m s x X y Y)<⊤ :=
  (measure_mono (Set.inter_subset_left (s:=Set.Ioc x X))).trans_lt (by rw [Real.volume_Ioc];exact ENNReal.ofReal_lt_top)

end YoungWu
end

-- RadialChordSquare
section
open MeasureTheory Real
open scoped ComplexConjugate
namespace YoungWu


theorem hurwitz_signed_profile_measurable (s : Bool) : Measurable (hurwitzNormalizedSignedProfile s) := by
  apply measurable_of_continuousOn_compl_singleton 0
  intro x hx
  change x≠0 at hx
  rcases lt_or_gt_of_ne hx with xn|xp
  · apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds xn] with y hy
    simp [hurwitzNormalizedSignedProfile,hurwitzNormalizedParityProfile,Real.sqrt_eq_zero_of_nonpos hy.le]
  · have ap : 0<x/2 := by positivity
    apply ContinuousAt.continuousWithinAt
    apply (profile_extended ap s).continuousAt.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show x/2<x by linarith)] with y hy
    simp [max_eq_right hy.le]

end YoungWu
end

-- CollisionDoubleMellin
section
open Finset MeasureTheory Complex
open scoped ComplexConjugate Classical
namespace YoungWu

noncomputable def hurwitzSignedMellinKernel (p : ℕ) (s : Bool) (u : ℝ) : ℂ :=
  let z := vertical 1 u
  let K (κ : ℕ) := hurwitzRadialKernel κ 1 z
  (2*(Real.pi:ℂ))⁻¹*((if s then K 0-K 1 else K 0+K 1)/2)*(p:ℂ)^z

noncomputable def hurwitzAreaMonomial (n : ℕ) (z : ℂ) : ℂ := (n:ℂ)^(-z)/(Real.sqrt n:ℂ)

private theorem raw_line_integrable (κ : ℕ) {y : ℝ} (yp : 0<y) :
    Integrable (fun u : ℝ => hurwitzRadialKernel κ y (vertical 1 u)) := by
  obtain ⟨C,_,B⟩ := hurwitz_radial_right_bound κ (A:=1) le_rfl
  have v : Continuous (vertical 1) := by unfold vertical;fun_prop
  have vn (u : ℝ) : vertical 1 u≠0 := by intro e;have := congrArg re e;simp at this
  have c : Continuous (fun u : ℝ => hurwitzRadialKernel κ y (vertical 1 u)) := by
    apply continuous_iff_continuousAt.mpr;intro u
    have a := (hurwitz_radial_numerator_analytic (κ:=κ) yp (z:=vertical 1 u) (by simp;norm_num)).continuousAt
    have d := (a.div (continuousAt_id.pow 2) (pow_ne_zero _ (vn u))).comp v.continuousAt
    exact d.congr (Filter.Eventually.of_forall fun x => hurwitz_radial_kernel_regular (vn x))
  have g : Integrable (fun t : ℝ => Real.exp (-t^2)) := by simpa using integrable_exp_neg_mul_sq (b:=1) zero_lt_one
  exact (g.const_mul (C*y^(-(1:ℝ)))).mono' c.aestronglyMeasurable (.of_forall fun t => B yp 1 t le_rfl le_rfl)

set_option maxHeartbeats 600000 in
private theorem on_line {p n : ℕ} (pp : 0<p) (np : 0<n) (s : Bool) :
    Integrable (fun u => hurwitzSignedMellinKernel p s u*hurwitzAreaMonomial n (vertical 1 u)) ∧
    (∫ u : ℝ,hurwitzSignedMellinKernel p s u*hurwitzAreaMonomial n (vertical 1 u))=hurwitzMellinAreaWeight p s n := by
  let y := (n:ℝ)/p
  let c := (2*(Real.pi:ℂ))⁻¹/(2*(Real.sqrt n:ℂ))
  let U (κ : ℕ) (u : ℝ) := hurwitzRadialKernel κ y (vertical 1 u)
  let F (u : ℝ) := if s then U 0 u-U 1 u else U 0 u+U 1 u
  have yp : 0<y := div_pos (Nat.cast_pos.mpr np) (Nat.cast_pos.mpr pp)
  have ui (κ : ℕ) : Integrable (U κ) := raw_line_integrable κ yp
  have h (u : ℝ) : hurwitzSignedMellinKernel p s u*hurwitzAreaMonomial n (vertical 1 u)=c*F u := by
    let z := vertical 1 u
    have py : (y:ℂ)^(-z)=(n:ℂ)^(-z)*(p:ℂ)^z := by
      dsimp only [y];rw [Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg p)]
      simp only [Complex.ofReal_natCast,div_eq_mul_inv,Complex.cpow_neg,inv_inv]
    have ueq (κ) : U κ u=hurwitzRadialKernel κ 1 z*((n:ℂ)^(-z)*(p:ℂ)^z) := by
      rw [←py];exact (hurwitz_radial_kernel_scale κ y z).symm
    cases s <;> simp only [hurwitzSignedMellinKernel,hurwitzAreaMonomial,c,F,Bool.false_eq_true,
      ite_false,ite_true,ueq] <;> dsimp only [z] <;> ring
  simp_rw [h]
  constructor
  · cases s
    · change Integrable (fun x => c*(U 0 x+U 1 x))
      exact ((ui 0).add (ui 1)).const_mul c
    · change Integrable (fun x => c*(U 0 x-U 1 x))
      exact ((ui 0).sub (ui 1)).const_mul c
  · rw [integral_const_mul]
    cases s <;> simp only [F,hurwitzMellinAreaWeight,Bool.false_eq_true,ite_false,ite_true,
      integral_add (ui 0) (ui 1),integral_sub (ui 0) (ui 1),hurwitzRadialIntegral,c,U,y] <;> ring

end YoungWu
end

-- FkmPhysicalIntegrator
section
open Finset MeasureTheory Complex
open scoped ComplexConjugate Classical
namespace YoungWu


private theorem kernel_gaussian : ∃ D : ℝ,0≤D ∧ ∀ {p : ℕ},0<p → ∀ (s : Bool) (x : ℝ),
    ‖hurwitzSignedMellinKernel p s x‖≤D*p*Real.exp (-x^2) := by
  obtain ⟨A,ap,ea⟩:=hurwitz_radial_right_bound 0 (A:=1) le_rfl
  obtain ⟨B,bp,eb⟩:=hurwitz_radial_right_bound 1 (A:=1) le_rfl
  let c:ℂ:=(2*(Real.pi:ℂ))⁻¹
  refine ⟨‖c‖*((A+B)/2),by positivity,fun {p} pp s x=>?_⟩
  have a:=ea (y:=1) zero_lt_one 1 x le_rfl le_rfl
  have b:=eb (y:=1) zero_lt_one 1 x le_rfl le_rfl
  simp only [Real.one_rpow,mul_one] at a b
  have pw : ‖(p:ℂ)^(vertical 1 x)‖=(p:ℝ) := by
    rw [show (p:ℂ)=((p:ℝ):ℂ) by simp,Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr pp),vertical_re,Real.rpow_one]
  have diff : ‖if s then hurwitzRadialKernel 0 1 (vertical 1 x)-hurwitzRadialKernel 1 1 (vertical 1 x)
      else hurwitzRadialKernel 0 1 (vertical 1 x)+hurwitzRadialKernel 1 1 (vertical 1 x)‖≤(A+B)*Real.exp (-x^2) := by
    rw [add_mul];cases s
    · exact (norm_add_le ..).trans (add_le_add a b)
    · exact (norm_sub_le ..).trans (add_le_add a b)
  unfold hurwitzSignedMellinKernel
  simp only [norm_mul,norm_div,pw,Complex.norm_ofNat]
  change ‖c‖*(_/2)*(p:ℝ)≤_
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right diff (by norm_num : (0:ℝ)≤2)) (norm_nonneg c)) (Nat.cast_nonneg p)).trans_eq
  ring

theorem hurwitz_fkm_physical_integrator : ∃ C : ℝ,0≤C ∧ ∀ {p : ℕ},0<p →
    ∀ {ι : Type} (T : Finset ι) (n m : ι→ℕ) (c : ι→ℂ) (s t : Bool) {B : ℝ},0≤B →
    (∀ i∈T,0<n i ∧ 0 < m i) →
    (∀ x y : ℝ,‖∑ i∈T,c i*(hurwitzAreaMonomial (n i) (vertical 1 x)*conj (hurwitzAreaMonomial (m i) (vertical 1 y)))‖
      ≤B*(1+|x|)*(1+|y|)) →
    ‖∑ i∈T,c i*(hurwitzMellinAreaWeight p s (n i)*conj (hurwitzMellinAreaWeight p t (m i)))‖≤C*p^2*B := by
  obtain ⟨D,dp,dk⟩:=kernel_gaussian
  let G (x : ℝ):=Real.exp (-x^2)*(1+|x|)
  have I : Integrable G := by
    have g : Integrable (fun x:ℝ=>Real.exp (-x^2)) := by simpa using integrable_exp_neg_mul_sq (b:=1) zero_lt_one
    have z : Integrable (fun x:ℝ=>|x| *Real.exp (-x^2)) := by
      simpa only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),neg_mul,one_mul] using (integrable_mul_exp_neg_mul_sq (b:=1) zero_lt_one).norm
    apply (g.add z).congr
    exact .of_forall fun x => by dsimp only [G,Pi.add_apply];ring
  let J:=∫ x:ℝ,G x
  have Gp (x : ℝ):0≤G x := by dsimp [G];positivity
  have jp : 0≤J := integral_nonneg Gp
  refine ⟨D^2*J^2,by positivity,fun {p} pp {ι} T n m c s t {B} bp pos bound=>?_⟩
  let W (s : Bool) (n : ℕ) (x : ℝ):=hurwitzSignedMellinKernel p s x*hurwitzAreaMonomial n (vertical 1 x)
  let F (x y : ℝ):=∑ i∈T,(c i*W s (n i) x)*conj (W t (m i) y)
  have int1 (x : ℝ) : (∫ y:ℝ,F x y)=∑ i∈T,W s (n i) x*(c i*conj (hurwitzMellinAreaWeight p t (m i))) := by
    dsimp only [F];rw [integral_finsetSum T]
    · apply sum_congr rfl;intro i hi
      rw [integral_const_mul,integral_conj,(on_line pp (pos i hi).2 t).2];ring
    · intro i hi
      exact ((@RCLike.conjLIE ℂ _).integrable_comp_iff.mpr (on_line pp (pos i hi).2 t).1).const_mul _
  have eq : (∫ x:ℝ,∫ y:ℝ,F x y)=∑ i∈T,c i*(hurwitzMellinAreaWeight p s (n i)*conj (hurwitzMellinAreaWeight p t (m i))) := by
    simp_rw [int1];rw [integral_finsetSum T (fun i hi=>((on_line pp (pos i hi).1 s).1.mul_const _))]
    apply sum_congr rfl;intro i hi
    rw [integral_mul_const,(on_line pp (pos i hi).1 s).2];ring
  let L:=D^2*p^2*B
  have L0 : 0≤L := by dsimp [L];positivity
  have point (x y : ℝ) : ‖F x y‖≤(L*G x)*G y := by
    have e : F x y=hurwitzSignedMellinKernel p s x*conj (hurwitzSignedMellinKernel p t y)*
        ∑ i∈T,c i*(hurwitzAreaMonomial (n i) (vertical 1 x)*conj (hurwitzAreaMonomial (m i) (vertical 1 y))) := by
      rw [mul_sum];apply sum_congr rfl;intro i _;dsimp only [W];rw [map_mul];ring
    rw [e,norm_mul,norm_mul,RCLike.norm_conj]
    apply (mul_le_mul (mul_le_mul (dk pp s x) (dk pp t y) (norm_nonneg _) (by positivity))
      (bound x y) (norm_nonneg _) (by positivity)).trans_eq
    dsimp only [G,L];ring
  have inner (x : ℝ) : ‖∫ y:ℝ,F x y‖≤(L*J)*G x := by
    have q:=norm_integral_le_of_norm_le (I.const_mul (L*G x)) (.of_forall (point x))
    rw [integral_const_mul] at q;apply q.trans_eq;dsimp only [J];ring
  rw [←eq]
  have q:=norm_integral_le_of_norm_le (I.const_mul (L*J)) (.of_forall inner)
  rw [integral_const_mul] at q;apply q.trans_eq;dsimp only [L,J];ring

end YoungWu
end

-- FkmAreaPowers
section
open Real Complex
namespace YoungWu

noncomputable def hurwitzFkmExponent (x : ℝ) : ℂ := -vertical 1 x-1/2

theorem hurwitz_fkm_monomial_power {n : ℕ} (hn : 0<n) (x : ℝ) :
    hurwitzAreaMonomial n (vertical 1 x)=(n:ℂ)^(hurwitzFkmExponent x) := by
  unfold hurwitzAreaMonomial hurwitzFkmExponent
  have e : (n:ℂ)^(1/2:ℂ)=(Real.sqrt (n:ℝ):ℂ) := by rw [sqrt_eq_rpow,Complex.ofReal_cpow (Nat.cast_nonneg n)];norm_num
  rw [Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr hn.ne'),e]

theorem hurwitz_fkm_monomial_mul {n m : ℕ} (hn : 0<n) (hm : 0 < m) (x : ℝ) :
    hurwitzAreaMonomial (n*m) (vertical 1 x)=hurwitzAreaMonomial n (vertical 1 x)*hurwitzAreaMonomial m (vertical 1 x) := by
  rw [hurwitz_fkm_monomial_power (Nat.mul_pos hn hm),hurwitz_fkm_monomial_power hn,hurwitz_fkm_monomial_power hm,Nat.cast_mul]
  simpa using Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) m) (hurwitzFkmExponent x)

theorem hurwitz_fkm_exponent_re (x : ℝ) : (hurwitzFkmExponent x).re= -(3/2:ℝ) := by
  unfold hurwitzFkmExponent;rw [Complex.sub_re,Complex.neg_re,vertical_re];norm_num

theorem hurwitz_fkm_monomial_size {n : ℕ} (hn : 0<n) (x : ℝ) :
    ‖hurwitzAreaMonomial n (vertical 1 x)‖=(n:ℝ)^(-(3/2:ℝ)) := by
  rw [hurwitz_fkm_monomial_power hn,show (n:ℂ)=((n:ℝ):ℂ) by simp,Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn),hurwitz_fkm_exponent_re]

theorem hurwitz_fkm_monomial_variation {A B : ℕ} (ap : 0<A) (ab : A≤B) (bl : B≤3*A) (x : ℝ) :
    hurwitzWindowVariation A B (fun n=>hurwitzAreaMonomial n (vertical 1 x)) ≤
      4*(1+|x|)*(A:ℝ)^(-(3/2:ℝ)) := by
  let s:=hurwitzFkmExponent x
  have sr := hurwitz_fkm_exponent_re x
  have vr : hurwitzWindowVariation A B (fun n=>hurwitzAreaMonomial n (vertical 1 x))=
      hurwitzWindowVariation A B (fun n=>(n:ℂ)^s) := by
    unfold hurwitzWindowVariation
    dsimp only
    rw [hurwitz_fkm_monomial_power (ap.trans_le ab)]
    congr 1;apply Finset.sum_congr rfl;intro n hn
    rw [hurwitz_fkm_monomial_power (Nat.zero_lt_succ n),hurwitz_fkm_monomial_power (ap.trans (Finset.mem_Ioc.mp hn).1)]
  rw [vr]
  have q:=hurwitz_power_window_variation ap ab bl (s:=s) (by rw [sr];norm_num)
  rw [sr] at q;apply q.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have r:=norm_sub_le (-vertical 1 x) (1/2:ℂ)
  have v:=Complex.norm_le_abs_re_add_abs_im (vertical 1 x)
  rw [vertical_re,vertical_im,abs_one] at v
  change ‖s‖≤_ at r
  rw [norm_neg,norm_div,norm_one,Complex.norm_ofNat] at r
  linarith [abs_nonneg x]

end YoungWu
end

-- OppositeHyperbola
section
open Real Finset
namespace YoungWu

noncomputable def hurwitzHyperbolaDensity (p : ℕ) : ℝ := (p.totient:ℝ)/(p:ℝ)^2

noncomputable def hurwitzHyperbolaDiscrepancy (p : ℕ) (c : ZMod p) (x y : ℕ) : ℝ :=
  (if (x:ZMod p)*(y:ZMod p)=c then 1 else 0)-hurwitzHyperbolaDensity p

private theorem basic_box {ε : ℝ} (ep : 0<ε) :
    ∃ E : ℝ,0≤E ∧ ∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),c≠0 → ∀ (A B C D : ℕ),B<p → D<p →
    |∑ x∈Ioc A B,∑ y∈Ioc C D,hurwitzHyperbolaDiscrepancy p c x y|≤E*(p:ℝ)^((1/2:ℝ)+ε) := by
  obtain ⟨E,e0,U⟩ := Conjectures.Goldbach.FareyHyperbolaRectangles ε ep
  refine ⟨E,e0.le,fun p _ c cn A B C D bp dp => ?_⟩
  have pr := (Fact.out : p.Prime)
  have vp : 0<c.val := Nat.pos_of_ne_zero (fun eq => cn (c.val_eq_zero.mp eq))
  have cop : c.val.Coprime p := (pr.coprime_iff_not_dvd.mpr (fun dv => (c.val_lt.not_ge (Nat.le_of_dvd vp dv)))).symm
  have tocc (a b : ℕ) : Icc (a+1) b=Ioc a b := by ext;simp only [mem_Icc,mem_Ioc,Nat.add_one_le_iff]
  have raw := U p pr.one_lt c.val (A+1) B (C+1) D cop bp dp
  dsimp only at raw;rw [tocc,tocc] at raw
  let S := Ioc A B ×ˢ Ioc C D
  have test (x y : ℕ) : (x:ZMod p)*(y:ZMod p)=c ↔ (x*y) % p=c.val % p := by
    rw [←ZMod.natCast_eq_natCast_iff',Nat.cast_mul,ZMod.natCast_zmod_val]
  have count : (∑ z∈S,if (z.1:ZMod p)*(z.2:ZMod p)=c then (1:ℝ) else 0)=
      ((S.filter (fun z => (z.1*z.2) % p=c.val % p)).card:ℝ) := by
    simp_rw [test];rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  change |∑ x∈Ioc A B,∑ y∈Ioc C D,((if (x:ZMod p)*(y:ZMod p)=c then (1:ℝ) else 0)-hurwitzHyperbolaDensity p)|≤_
  let f (z : ℕ×ℕ) := (if (z.1:ZMod p)*z.2=c then (1:ℝ) else 0)-hurwitzHyperbolaDensity p
  rw [←sum_product (f:=f)]
  change |∑ z∈S,((if (z.1:ZMod p)*z.2=c then (1:ℝ) else 0)-hurwitzHyperbolaDensity p)|≤_
  rw [sum_sub_distrib,count,sum_const,nsmul_eq_mul]
  have sz : S.card=(Ioc A B).card*(Ioc C D).card := card_product ..
  rw [sz,Nat.cast_mul,hurwitzHyperbolaDensity]
  convert raw using 3;ring

theorem hurwitz_opposite_primitive_hyperbola {ε : ℝ} (ep : 0<ε) :
    ∃ E : ℝ,0≤E ∧ ∀ (p : ℕ) [Fact p.Prime] {k u : ℕ},0<k → k<p → 0<u → u<p →
    ∀ (A B C D : ℕ),B<p → D<p → ∀ (c : ZMod p),c≠0 →
    |∑ h∈(Ioc A B).filter (fun h => h.Coprime k),∑ v∈(Ioc C D).filter (fun v => v.Coprime u),
      hurwitzHyperbolaDiscrepancy p c h v|≤(k.divisors.card:ℝ)*u.divisors.card*(E*(p:ℝ)^((1/2:ℝ)+ε)) := by
  obtain ⟨E,e0,U⟩ := basic_box ep
  refine ⟨E,e0,fun p _ {k u} kp kl up ul A B C D bp dp c cn => ?_⟩
  rw [hurwitz_primitive_rectangle_moebius kp up]
  let M := E*(p:ℝ)^((1/2:ℝ)+ε)
  have m0 : 0≤M := by dsimp [M];positivity
  have small {n d : ℕ} (lt : n<p) (hd : d∈n.divisors) : (d:ZMod p)≠0 := by
    have dp := Nat.pos_of_mem_divisors hd
    have dl := (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1).trans_lt lt
    intro zz
    have vd := congrArg ZMod.val zz
    simp only [ZMod.val_natCast,Nat.mod_eq_of_lt dl,ZMod.val_zero] at vd
    omega
  have block (d) (hd : d∈k.divisors) (e) (he : e∈u.divisors) :
      |(ArithmeticFunction.moebius d:ℝ)*(ArithmeticFunction.moebius e:ℝ)*
        (∑ x∈Ioc (A/d) (B/d),∑ y∈Ioc (C/e) (D/e),hurwitzHyperbolaDiscrepancy p c (d*x) (e*y))|≤M := by
    have nz := mul_ne_zero (small kl hd) (small ul he)
    let g := c/((d:ZMod p)*(e:ZMod p))
    have ch (x y : ℕ) : hurwitzHyperbolaDiscrepancy p c (d*x) (e*y)=hurwitzHyperbolaDiscrepancy p g x y := by
      unfold hurwitzHyperbolaDiscrepancy
      have eq : ((d*x:ℕ):ZMod p)*((e*y:ℕ):ZMod p)=c ↔ (x:ZMod p)*y=g := by
        dsimp [g];rw [eq_div_iff nz,Nat.cast_mul,Nat.cast_mul];ring_nf
      simp only [eq]
    simp_rw [ch]
    have tail := U p g (div_ne_zero cn nz) (A/d) (B/d) (C/e) (D/e)
      ((Nat.div_le_self ..).trans_lt bp) ((Nat.div_le_self ..).trans_lt dp)
    have md : |(ArithmeticFunction.moebius d:ℝ)|≤1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
    have me : |(ArithmeticFunction.moebius e:ℝ)|≤1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=e)
    rw [abs_mul,abs_mul]
    exact (mul_le_mul ((mul_le_mul md me (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) tail (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum fun d hd => (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun e he => block d hd e he))).trans_eq
  simp only [sum_const,nsmul_eq_mul];dsimp only [M];ring

end YoungWu
end

-- OppositeRayWindow
section
open Finset Real
open scoped ComplexConjugate
namespace YoungWu

noncomputable def hurwitzRayWindowEnvelope (p k H : ℕ) : ℝ :=
  (1+max 0 (log ((p:ℝ)/((H:ℝ)*k))))/sqrt ((H:ℝ)*k)

noncomputable def hurwitzOppositeSignedWindow (p k u A B C D : ℕ) [Fact p.Prime] (s t : Bool) : ℂ :=
  ∑ h∈(Ioc A B).filter (fun h => h.Coprime k),∑ v∈(Ioc C D).filter (fun v => v.Coprime u),
    (hurwitzMellinSignedRayWeight p ((h,k),s)*conj (hurwitzMellinSignedRayWeight p ((u,v),t)))*
    ((if hurwitzSignedRayResidue p ((h,k),s)=hurwitzSignedRayResidue p ((u,v),t) then 1 else 0)-(hurwitzHyperbolaDensity p:ℂ))

private theorem nonzero {p n : ℕ} (hp : 0<n) (lp : n<p) : (n:ZMod p)≠0 := by
  have : NeZero p := ⟨(hp.trans lp).ne'⟩
  intro z;have a := congrArg ZMod.val z
  simp only [ZMod.val_natCast,Nat.mod_eq_of_lt lp,ZMod.val_zero] at a;omega

private theorem cross {p h k u v : ℕ} [Fact p.Prime] (hn : (h:ZMod p)≠0) (un : (u:ZMod p)≠0)
    (s t : Bool) : hurwitzSignedRayResidue p ((h,k),s)=hurwitzSignedRayResidue p ((u,v),t) ↔
    (h:ZMod p)*v=hurwitzSignedArea p (k*u) (s.xor t) := by
  cases s <;> cases t <;> simp only [hurwitzSignedRayResidue,hurwitzSignedArea,Bool.false_eq_true,ite_false,ite_true,
    Bool.xor_false,Bool.xor_true,Bool.not_false,Bool.not_true,Nat.cast_mul,div_eq_div_iff hn un] <;>
    constructor <;> intro e <;> first | linear_combination e | linear_combination -e

theorem hurwitz_opposite_ray_window {ε : ℝ} (ep : 0<ε) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] {k u H B V D : ℕ},0<k → k<p → 0<u → u<p →
    0<H → H≤B → B≤2*H → B<p → 0<V → V≤D → D≤2*V → D<p → ∀ s t : Bool,
    ‖hurwitzOppositeSignedWindow p k u H B V D s t‖≤
    C*(p:ℝ)^((1/2:ℝ)+ε)*k.divisors.card*u.divisors.card*hurwitzRayWindowEnvelope p k H*hurwitzRayWindowEnvelope p u V := by
  obtain ⟨E,epos,U⟩ := hurwitz_opposite_primitive_hyperbola ep
  obtain ⟨R,rpos,Z⟩ := hurwitz_mellin_signed_window_variation
  refine ⟨E*R^2,by positivity,?_⟩
  intro p _ k u H B V D kp kl up ul hp hb bl bp vp vd dl dp s t
  let c := hurwitzSignedArea p (k*u) (s.xor t)
  have un := nonzero up ul
  have cn : c≠0 := by
    have n : (k:ZMod p)*u≠0 := mul_ne_zero (nonzero kp kl) un
    dsimp only [c,hurwitzSignedArea];split <;> simp only [Nat.cast_mul,ne_eq,neg_eq_zero];all_goals exact n
  let W (a i : ℕ) (s : Bool) := hurwitzMellinSignedRayWeight p ((i,a),s)
  let X (i j : ℕ) : ℂ := if i.Coprime k ∧ j.Coprime u then (hurwitzHyperbolaDiscrepancy p c i j:ℂ) else 0
  let M := (k.divisors.card:ℝ)*u.divisors.card*(E*(p:ℝ)^((1/2:ℝ)+ε))
  have m0 : 0≤M := by dsimp [M];positivity
  have pref (x) (hx : x∈Ioc H B) (y) (hy : y∈Ioc V D) :
      ‖∑ i∈Ioc H x,∑ j∈Ioc V y,X i j‖≤M := by
    have z := U p kp kl up ul H x V y ((mem_Ioc.mp hx).2.trans_lt bp) ((mem_Ioc.mp hy).2.trans_lt dp) c cn
    have eq : (∑ i∈Ioc H x,∑ j∈Ioc V y,X i j)=
        ((∑ i∈(Ioc H x).filter (fun i => i.Coprime k),∑ j∈(Ioc V y).filter (fun j => j.Coprime u),hurwitzHyperbolaDiscrepancy p c i j:ℝ):ℂ) := by
      push_cast
      simp only [sum_filter];apply sum_congr rfl;intro i _
      dsimp only [X]
      by_cases h : i.Coprime k
      · rw [ite_eq_left h];apply sum_congr rfl;intro j _
        by_cases ij : j.Coprime u
        · rw [ite_eq_left ij,ite_eq_left ⟨h,ij⟩]
        · rw [ite_eq_right ij,ite_eq_right (fun e => ij e.2)]
      · simp only [h,false_and,ite_false,sum_const_zero]
    rw [eq,Complex.norm_real,Real.norm_eq_abs];exact z
  have equiv : hurwitzOppositeSignedWindow p k u H B V D s t=
      ∑ i∈Ioc H B,∑ j∈Ioc V D,(W k i s*conj (W u j t))*X i j := by
    unfold hurwitzOppositeSignedWindow
    simp only [sum_filter];apply sum_congr rfl;intro i hi
    by_cases ic : i.Coprime k
    · rw [ite_eq_left ic]
      apply sum_congr rfl;intro j _
      have hw : hurwitzMellinSignedRayWeight p ((u,j),t)=W u j t := by
        simp only [W,hurwitzMellinSignedRayWeight,hurwitzMellinParityWeight,hurwitzRayArea,Nat.mul_comm u j]
      have il := nonzero (hp.trans (mem_Ioc.mp hi).1) ((mem_Ioc.mp hi).2.trans_lt bp)
      rw [hw];dsimp only [X]
      by_cases jc : j.Coprime u
      · rw [ite_eq_left jc,ite_eq_left (show i.Coprime k ∧ j.Coprime u from ⟨ic,jc⟩)];unfold hurwitzHyperbolaDiscrepancy
        by_cases z : (i:ZMod p)*j=c
        · rw [ite_eq_left ((cross il un s t).mpr z),ite_eq_left z];push_cast;rfl
        · rw [ite_eq_right (fun eq => z ((cross il un s t).mp eq)),ite_eq_right z];push_cast;rfl
      · rw [ite_eq_right jc,ite_eq_right (fun e => jc e.2),mul_zero]
    · simp [ic,X]
  rw [equiv]
  have est := hurwitz_rectangle_abel H B V D (fun i => W k i s) (fun j => conj (W u j t)) X m0 pref
  rw [hurwitz_window_variation_conj] at est
  have pr := (Fact.out : p.Prime).pos
  have lhs := Z pr kp hp hb bl s
  have rhs := Z pr up vp vd dl t
  have r0 : 0≤R*(1+max 0 (log ((p:ℝ)/((H:ℝ)*k))))/sqrt ((H:ℝ)*k) := by positivity
  apply est.trans
  exact (mul_le_mul (mul_le_mul_of_nonneg_left lhs m0) rhs (hurwitz_window_variation_nonneg ..)
    (mul_nonneg m0 r0)).trans_eq (by dsimp only [M,hurwitzRayWindowEnvelope];ring)

end YoungWu
end

-- FkmMellinBox
section
open Finset Real
open scoped ComplexConjugate Classical
namespace YoungWu

abbrev HurwitzFkmIndex := (ℕ×ℕ)×(ℕ×ℕ)
def hurwitzFkmBox (H B V E M U : ℕ) : Finset HurwitzFkmIndex :=
  (Ioc H B×ˢIoc V E)×ˢ(Icc 1 M×ˢIcc 1 U)

noncomputable def hurwitzFkmBoxCoefficient {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ) (K L : ℕ)
    (b : HurwitzFkmIndex) : ℂ :=
  if K<b.2.1 ∧ L<b.2.2 then (if (b.1.1:ZMod p)*b.1.2=(a:ZMod p)*(b.2.1:ZMod p)*b.2.2 then 1 else 0)-((p:ℂ)-1)⁻¹ else 0

def hurwitzFkmFirstArea (b : HurwitzFkmIndex) := b.1.1*b.2.1
def hurwitzFkmSecondArea (b : HurwitzFkmIndex) := b.1.2*b.2.2

theorem hurwitz_fkm_box_areas {H B V E M U : ℕ} {b : HurwitzFkmIndex} (hb : b∈hurwitzFkmBox H B V E M U) :
    0<hurwitzFkmFirstArea b ∧ 0<hurwitzFkmSecondArea b := by
  obtain ⟨⟨h,v⟩,⟨m,u⟩⟩:=b
  simp only [hurwitzFkmBox,mem_product,mem_Ioc,mem_Icc] at hb
  exact ⟨Nat.mul_pos ((Nat.zero_le H).trans_lt hb.1.1.1) hb.2.1.1,Nat.mul_pos ((Nat.zero_le V).trans_lt hb.1.2.1) hb.2.2.1⟩

theorem hurwitz_fkm_mellin_box {ε : ℝ} (et : 0<ε) : ∃ C : ℝ,0<C ∧
    ∀ (p H B V E K M L U : ℕ) [Fact p.Prime],0<H → H≤B → B≤3*H → B<p → 0<V → V≤E → E≤3*V → E<p →
    0<K → M<p → 0<L → 0<U → U<p → ∀ (a : (ZMod p)ˣ) (x y : ℝ),
    ‖∑ b∈hurwitzFkmBox H B V E M U,hurwitzFkmBoxCoefficient a K L b*
        (hurwitzAreaMonomial (hurwitzFkmFirstArea b) (vertical 1 x)*
          conj (hurwitzAreaMonomial (hurwitzFkmSecondArea b) (vertical 1 y)))‖≤
      (C*(p:ℝ)^ε*hurwitzOppositeFkmProfile p M U ((B-H:ℕ):ℝ) ((E-V:ℕ):ℝ)*p*
        ((H:ℝ)^(-(3/2:ℝ))*(K:ℝ)^(-(3/2:ℝ))*(V:ℝ)^(-(3/2:ℝ))*(L:ℝ)^(-(3/2:ℝ))))*
      (1+|x|)*(1+|y|) := by
  obtain ⟨C,cp,win⟩:=hurwitz_opposite_fkm_variation et
  refine ⟨16*C,by positivity,fun p H B V E K M L U _ hp hb bl bp vp ve el ep kp mp lp u0 up a x y=>?_⟩
  let F (n:ℕ):=hurwitzAreaMonomial n (vertical 1 x)
  let G (n:ℕ):=conj (hurwitzAreaMonomial n (vertical 1 y))
  let S:ℝ:=(K:ℝ)^(-(3/2:ℝ))
  let T:ℝ:=(L:ℝ)^(-(3/2:ℝ))
  have S0 : 0<S := rpow_pos_of_pos (Nat.cast_pos.mpr kp) _
  have T0 : 0<T := rpow_pos_of_pos (Nat.cast_pos.mpr lp) _
  let f (n:ℕ):=if K<n then F n/(S:ℂ) else 0
  let g (n:ℕ):=if L<n then G n/(T:ℂ) else 0
  have hf (n : ℕ) (_ : n∈Icc 1 M) : ‖f n‖≤1 := by
    dsimp only [f];split_ifs with h
    · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg S0.le]
      apply (div_le_one S0).mpr;rw [show ‖F n‖=_ from hurwitz_fkm_monomial_size (kp.trans h) x]
      exact rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr kp) (Nat.cast_le.mpr h.le) (by norm_num)
    · simp
  have hg (n : ℕ) (_ : n∈Icc 1 U) : ‖g n‖≤1 := by
    dsimp only [g];split_ifs with h
    · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg T0.le]
      apply (div_le_one T0).mpr;dsimp only [G];rw [RCLike.norm_conj,hurwitz_fkm_monomial_size (lp.trans h)]
      exact rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr lp) (Nat.cast_le.mpr h.le) (by norm_num)
    · simp
  let J:=C*(p:ℝ)^ε*hurwitzOppositeFkmProfile p M U ((B-H:ℕ):ℝ) ((E-V:ℕ):ℝ)*p
  have prof : 0≤hurwitzOppositeFkmProfile p M U ((B-H:ℕ):ℝ) ((E-V:ℕ):ℝ) := by unfold hurwitzOppositeFkmProfile;positivity
  have J0 : 0≤J := by dsimp only [J];positivity
  have w:=win p M U H B V E mp u0 up bp ep a f g F G hf hg
  have sf: (S:ℂ)≠0 := Complex.ofReal_ne_zero.mpr S0.ne'
  have tf: (T:ℂ)≠0 := Complex.ofReal_ne_zero.mpr T0.ne'
  have eq : (∑ b∈hurwitzFkmBox H B V E M U,hurwitzFkmBoxCoefficient a K L b*
        (hurwitzAreaMonomial (hurwitzFkmFirstArea b) (vertical 1 x)*
          conj (hurwitzAreaMonomial (hurwitzFkmSecondArea b) (vertical 1 y))))=
    ((S:ℂ)*(T:ℂ))*(∑ h∈Ioc H B,∑ v∈Ioc V E,(F h*G v)*hurwitzOppositeMatrix a M U f g h v) := by
    simp only [hurwitzFkmBox,sum_product,hurwitzOppositeMatrix,mul_sum]
    apply sum_congr rfl;intro h hh;apply sum_congr rfl;intro v hv
    apply sum_congr rfl;intro m hm;apply sum_congr rfl;intro u hu
    simp only [hurwitzFkmFirstArea,hurwitzFkmSecondArea,hurwitzFkmBoxCoefficient,f,g,F,G]
    rw [hurwitz_fkm_monomial_mul (hp.trans (mem_Ioc.mp hh).1) (mem_Icc.mp hm).1,
      hurwitz_fkm_monomial_mul (vp.trans (mem_Ioc.mp hv).1) (mem_Icc.mp hu).1,map_mul]
    by_cases km : K < m <;> by_cases lu : L<u <;> simp only [km,lu,and_self,true_and,false_and,ite_true,ite_false,zero_mul,mul_zero]
    field_simp [sf,tf]
  rw [eq,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg S0.le,Real.norm_of_nonneg T0.le]
  apply (mul_le_mul_of_nonneg_left w (mul_nonneg S0.le T0.le)).trans
  have fv:=hurwitz_fkm_monomial_variation hp hb bl x
  have gv:=hurwitz_fkm_monomial_variation vp ve el y
  change hurwitzWindowVariation H B F≤_ at fv
  have gv' : hurwitzWindowVariation V E G≤_ := (hurwitz_window_variation_conj ..).le.trans gv
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left fv J0) gv'
    (hurwitz_window_variation_nonneg ..) (by positivity)) (mul_nonneg S0.le T0.le)).trans_eq
  dsimp only [J,S,T];ring

end YoungWu
end

-- FkmRadialBox
section
open Finset Real
open scoped ComplexConjugate Classical
namespace YoungWu

theorem hurwitz_fkm_radial_box {ε : ℝ} (et : 0<ε) : ∃ C : ℝ,0≤C ∧
    ∀ (p H B V E K M L U d e : ℕ) [Fact p.Prime],0<H → H≤B → B≤3*H → B<p → 0<V → V≤E → E≤3*V → E<p →
    0<K → M<p → 0<L → 0<U → U<p → 0<d → 0<e → ∀ (a : (ZMod p)ˣ) (s t : Bool),
    ‖∑ b∈hurwitzFkmBox H B V E M U,hurwitzFkmBoxCoefficient a K L b*
        (hurwitzMellinAreaWeight p s (d^2*hurwitzFkmFirstArea b)*
          conj (hurwitzMellinAreaWeight p t (e^2*hurwitzFkmSecondArea b)))‖≤
      C*(p:ℝ)^ε*hurwitzOppositeFkmProfile p M U ((B-H:ℕ):ℝ) ((E-V:ℕ):ℝ)*p^3*
        (((d^2:ℕ):ℝ)^(-(3/2:ℝ))*((e^2:ℕ):ℝ)^(-(3/2:ℝ))*
        (H:ℝ)^(-(3/2:ℝ))*(K:ℝ)^(-(3/2:ℝ))*(V:ℝ)^(-(3/2:ℝ))*(L:ℝ)^(-(3/2:ℝ))) := by
  obtain ⟨T,tp,integ⟩:=hurwitz_fkm_physical_integrator
  obtain ⟨C,cp,poly⟩:=hurwitz_fkm_mellin_box et
  refine ⟨T*C,by positivity,fun p H B V E K M L U d e _ hp hb bl bp vp ve el ep kp mp lp u0 up dp e0 a s t=>?_⟩
  let S:=hurwitzFkmBox H B V E M U
  let Z:=hurwitzFkmBoxCoefficient a K L
  let Q:=hurwitzOppositeFkmProfile p M U ((B-H:ℕ):ℝ) ((E-V:ℕ):ℝ)
  let X:=C*(p:ℝ)^ε*Q*p*((H:ℝ)^(-(3/2:ℝ))*(K:ℝ)^(-(3/2:ℝ))*(V:ℝ)^(-(3/2:ℝ))*(L:ℝ)^(-(3/2:ℝ)))
  let D:=((d^2:ℕ):ℝ)^(-(3/2:ℝ))*((e^2:ℕ):ℝ)^(-(3/2:ℝ))
  have q0 : 0≤Q := by dsimp only [Q,hurwitzOppositeFkmProfile];positivity
  have dd:=pow_pos dp 2
  have ee:=pow_pos e0 2
  have z:=integ (Fact.out : p.Prime).pos S (fun b=>d^2*hurwitzFkmFirstArea b) (fun b=>e^2*hurwitzFkmSecondArea b)
    Z s t (B:=D*X) (by dsimp only [D,X];positivity)
    (fun b bh=>⟨Nat.mul_pos dd (hurwitz_fkm_box_areas bh).1,Nat.mul_pos ee (hurwitz_fkm_box_areas bh).2⟩) (fun x y=>?_ )
  · apply z.trans_eq;dsimp only [D,X,Q];ring
  · let F (n:ℕ):=hurwitzAreaMonomial n (vertical 1 x)
    let G (n:ℕ):=conj (hurwitzAreaMonomial n (vertical 1 y))
    have eq : (∑ b∈S,Z b*(F (d^2*hurwitzFkmFirstArea b)*G (e^2*hurwitzFkmSecondArea b)))=
        (F (d^2)*G (e^2))*(∑ b∈S,Z b*(F (hurwitzFkmFirstArea b)*G (hurwitzFkmSecondArea b))) := by
      rw [mul_sum];apply sum_congr rfl;intro b bh
      obtain ⟨ll,rr⟩:=hurwitz_fkm_box_areas bh
      dsimp only [F,G];rw [hurwitz_fkm_monomial_mul dd ll,hurwitz_fkm_monomial_mul ee rr,map_mul];ring
    change ‖∑ b∈S,Z b*(F (d^2*hurwitzFkmFirstArea b)*G (e^2*hurwitzFkmSecondArea b))‖≤_
    rw [eq,norm_mul]
    have w:=poly p H B V E K M L U hp hb bl bp vp ve el ep kp mp lp u0 up a x y
    change ‖∑ b∈S,Z b*(F (hurwitzFkmFirstArea b)*G (hurwitzFkmSecondArea b))‖≤X*(1+|x|)*(1+|y|) at w
    have id : ‖F (d^2)*G (e^2)‖=D := by dsimp only [F,G,D];rw [norm_mul,RCLike.norm_conj,hurwitz_fkm_monomial_size dd,hurwitz_fkm_monomial_size ee]
    rw [id];exact (mul_le_mul_of_nonneg_left w (by dsimp only [D];positivity)).trans_eq (by ring)

end YoungWu
end

-- FkmPrimitiveReduction
section
open Finset
open scoped ComplexConjugate Classical
namespace YoungWu

noncomputable def hurwitzFkmKernel {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ) (k h u v : ℕ) : ℂ :=
  (if (h:ZMod p)*v=(a:ZMod p)*(k:ZMod p)*u then 1 else 0)-((p:ℂ)-1)⁻¹

noncomputable def hurwitzFkmDivisorBlock {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ) (s t : Bool)
    (H B V E K M L U d e : ℕ) : ℂ :=
  ∑ b∈hurwitzFkmBox (H/d) (B/d) (V/e) (E/e) (M/d) (U/e),hurwitzFkmBoxCoefficient a (K/d) (L/e) b*
    (hurwitzMellinAreaWeight p s (d^2*hurwitzFkmFirstArea b)*conj (hurwitzMellinAreaWeight p t (e^2*hurwitzFkmSecondArea b)))

private theorem reorder {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ)
    (H B V E K M L U : ℕ) (F : HurwitzFkmIndex→ℂ) :
    (∑ b∈hurwitzFkmBox H B V E M U,hurwitzFkmBoxCoefficient a K L b*F b)=
    ∑ m∈Ioc K M,∑ x∈Ioc H B,∑ n∈Ioc L U,∑ y∈Ioc V E,hurwitzFkmKernel a m x n y*F ((x,y),(m,n)) := by
  have filters (A B : ℕ) : Ioc A B=(Icc 1 B).filter (fun n=>A<n) := by ext;simp;omega
  rw [filters K M,filters L U,sum_filter]
  simp_rw [sum_filter]
  simp only [hurwitzFkmBox,sum_product]
  let f (x y m n : ℕ):=hurwitzFkmBoxCoefficient a K L ((x,y),(m,n))*F ((x,y),(m,n))
  change (∑ x∈Ioc H B,∑ y∈Ioc V E,∑ m∈Icc 1 M,∑ n∈Icc 1 U,f x y m n)=_
  simp_rw [sum_comm (s:=Ioc V E) (t:=Icc 1 M)]
  rw [sum_comm (s:=Ioc H B) (t:=Icc 1 M)]
  apply sum_congr rfl;intro m _
  by_cases km:K < m
  · rw [ite_eq_left km]
    apply sum_congr rfl;intro x _
    rw [sum_comm (s:=Ioc V E) (t:=Icc 1 U)]
    apply sum_congr rfl;intro n _
    by_cases ln:L<n
    · simp only [ln,ite_true,f,hurwitzFkmBoxCoefficient,km,and_self,hurwitzFkmKernel]
    · simp only [ln,ite_false,f,hurwitzFkmBoxCoefficient,km,true_and,zero_mul,sum_const_zero]
  · simp only [km,ite_false,f,hurwitzFkmBoxCoefficient,false_and,zero_mul,sum_const_zero]

noncomputable def hurwitzFkmPrimitiveCell {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ) (s t : Bool)
    (H B V E K M L U : ℕ) : ℂ :=
    ∑ k∈Ioc K M,∑ h∈(Ioc H B).filter (fun h=>h.Coprime k),∑ u∈Ioc L U,∑ v∈(Ioc V E).filter (fun v=>v.Coprime u),
      hurwitzFkmKernel a k h u v*(hurwitzMellinAreaWeight p s (h*k)*conj (hurwitzMellinAreaWeight p t (v*u)))

theorem hurwitz_fkm_primitive_reduction {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ) (s t : Bool)
    (H B V E K M L U : ℕ) (mp : M<p) (up : U<p) :
    hurwitzFkmPrimitiveCell a s t H B V E K M L U =
    ∑ d∈Icc 1 M,∑ e∈Icc 1 U,(ArithmeticFunction.moebius d:ℂ)*(ArithmeticFunction.moebius e:ℂ)*
       hurwitzFkmDivisorBlock a s t H B V E K M L U d e := by
  rw [hurwitzFkmPrimitiveCell,hurwitz_fkm_double_inversion]
  apply sum_congr rfl;intro d hd;apply sum_congr rfl;intro e he;congr 1
  rw [hurwitzFkmDivisorBlock,reorder]
  have nz {n N : ℕ} (np : n∈Icc 1 N) (np' : N<p) : (n:ZMod p)≠0 := by
    intro q;have z:=congrArg ZMod.val q
    rw [ZMod.val_natCast_of_lt ((mem_Icc.mp np).2.trans_lt np'),ZMod.val_zero] at z
    have :=(mem_Icc.mp np).1;omega
  have de:=mul_ne_zero (nz hd mp) (nz he up)
  apply sum_congr rfl;intro m _;apply sum_congr rfl;intro x _
  apply sum_congr rfl;intro n _;apply sum_congr rfl;intro y _
  have c : ((d*x:ℕ):ZMod p)*((e*y:ℕ):ZMod p)=(a:ZMod p)*((d*m:ℕ):ZMod p)*((e*n:ℕ):ZMod p) ↔
      (x:ZMod p)*y=(a:ZMod p)*(m:ZMod p)*n := by
    push_cast
    rw [show (d:ZMod p)*x*((e:ZMod p)*y)=((d:ZMod p)*e)*((x:ZMod p)*y) by ring,
      show (a:ZMod p)*((d:ZMod p)*m)*((e:ZMod p)*n)=((d:ZMod p)*e)*((a:ZMod p)*(m:ZMod p)*n) by ring,mul_right_inj' de]
  simp only [hurwitzFkmKernel,c,hurwitzFkmFirstArea,hurwitzFkmSecondArea,
    show d*x*(d*m)=d^2*(x*m) by ring,show e*y*(e*n)=e^2*(y*n) by ring]

end YoungWu
end

-- HeckePhysicalOrbit
section
open Finset
open scoped Classical ComplexConjugate
namespace YoungWu

def hurwitzHeckeLattice {p : ℕ} (c : ZMod p) : AddSubgroup (ℤ × ℤ) :=
  { carrier := {z | (z.1 : ZMod p) = c * z.2}, add_mem' := by
      rintro x y hx hy
      change ((x.1 + y.1 : ℤ) : ZMod p) = c * ((x.2 + y.2 : ℤ) : ZMod p)
      push_cast
      change (x.1 : ZMod p) = c * x.2 at hx
      change (y.1 : ZMod p) = c * y.2 at hy
      rw [hx, hy, mul_add]
    neg_mem' := by
      rintro x hx
      change ((-x.1 : ℤ) : ZMod p) = c * ((-x.2 : ℤ) : ZMod p)
      change (x.1 : ZMod p) = c * x.2 at hx
      simp [hx]
    zero_mem' := by simp }

theorem hurwitz_hecke_lattice_basis {p : ℕ} [NeZero p] (c : ZMod p) (x y : ℤ) :
    (x,y) ∈ hurwitzHeckeLattice c ↔ ∃ n : ℤ, x = p*n + (c.val:ℤ)*y := by
  change (x : ZMod p) = c*y ↔ _
  have cast : (((c.val:ℤ):ZMod p))=c := by simp
  nth_rw 1 [← cast]
  rw [← Int.cast_mul, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by linarith⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by linarith⟩

noncomputable def hurwitzHeckeLineWeight {p : ℕ} [Fact p.Prime] (c : Option (ZMod p))
    (x y : ZMod p) : ℂ :=
  match c with
  | none => if y=0 then 1 else 0
  | some t => if x=t*y then 1 else 0

theorem hurwitz_hecke_kernel_incidence {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ) (k h u v : ℕ)
    (hk : (k:ZMod p)≠0) (hv : (v:ZMod p)≠0) :
    hurwitzFkmKernel a k h u v =
      (∑ c : Option (ZMod p), hurwitzHeckeLineWeight c h k *
        hurwitzHeckeLineWeight c ((a:ZMod p)*u) v) - ((p:ℂ)-1)⁻¹ := by
  classical
  unfold hurwitzFkmKernel
  congr 1
  rw [Fintype.sum_option]
  simp only [hurwitzHeckeLineWeight,hk,hv,ite_false,zero_mul,zero_add]
  have line (c : ZMod p) : (h:ZMod p)=c*k ↔ h/k=c := (div_eq_iff hk).symm
  have det : (a:ZMod p)*u=((h:ZMod p)/k)*v ↔ (h:ZMod p)*v=(a:ZMod p)*k*u := by
    field_simp [hk]
    constructor <;> intro e <;> linear_combination -e
  simp_rw [line]
  rw [sum_eq_single ((h:ZMod p)/k)]
  · simp [det]
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

theorem hurwitz_hecke_physical_orbit {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ)
    (X Y : Finset (ℕ × ℕ)) (f g : ℕ × ℕ → ℂ)
    (hx : ∀ x∈X, (x.2:ZMod p)≠0) (hy : ∀ y∈Y, (y.2:ZMod p)≠0) :
    (∑ x∈X, ∑ y∈Y, hurwitzFkmKernel a x.2 x.1 y.1 y.2 * (f x * g y)) =
      (∑ c : Option (ZMod p),
        (∑ x∈X, hurwitzHeckeLineWeight c x.1 x.2 * f x) *
        (∑ y∈Y, hurwitzHeckeLineWeight c ((a:ZMod p)*y.1) y.2 * g y)) -
      ((p:ℂ)-1)⁻¹ * (∑ x∈X, f x) * (∑ y∈Y, g y) := by
  classical
  calc
    _ = ∑ x∈X, ∑ y∈Y, ((∑ c : Option (ZMod p),
        (hurwitzHeckeLineWeight c x.1 x.2 * f x) *
        (hurwitzHeckeLineWeight c ((a:ZMod p)*y.1) y.2 * g y)) -
        ((p:ℂ)-1)⁻¹ * f x * g y) := by
      apply sum_congr rfl
      intro x xX
      apply sum_congr rfl
      intro y yY
      rw [hurwitz_hecke_kernel_incidence a _ _ _ _ (hx x xX) (hy y yY), sub_mul, sum_mul]
      congr 1
      · apply sum_congr rfl
        intro c _
        ring
      · ring
    _ = _ := by
      simp_rw [sum_sub_distrib]
      congr 1
      · simp_rw [sum_comm (s:=Y) (t:=univ)]
        rw [sum_comm (s:=X) (t:=univ)]
        apply sum_congr rfl
        intro c _
        rw [sum_mul]
        simp_rw [mul_sum]
      · simp_rw [← mul_sum]
        rw [← sum_mul, ← mul_sum]

end YoungWu
end

-- HeckeClassification
section
namespace YoungWu

def hurwitzHeckeProjection {p : ℕ} (L : Option (ZMod p)) : ℤ × ℤ →+ ZMod p where
  toFun := fun z => match L with
    | none => z.2
    | some c => (z.1:ZMod p) - c * z.2
  map_zero' := by cases L <;> simp
  map_add' := by
    intro x y
    cases L <;> simp
    ring

theorem hurwitz_hecke_projection_surjective {p : ℕ} [NeZero p] (L : Option (ZMod p)) :
    Function.Surjective (hurwitzHeckeProjection L) := by
  intro r
  cases L with
  | none => exact ⟨(0,r.val),by simp [hurwitzHeckeProjection]⟩
  | some c => exact ⟨(r.val,0),by simp [hurwitzHeckeProjection]⟩

def hurwitzHeckeOrbitLattice {p : ℕ} (L : Option (ZMod p)) : AddSubgroup (ℤ × ℤ) :=
  (hurwitzHeckeProjection L).ker

theorem hurwitz_hecke_line_integers {p : ℕ} (c : ZMod p) :
    hurwitzHeckeOrbitLattice (some c) = hurwitzHeckeLattice c := by
  ext z
  change ((z.1:ZMod p)-c*z.2=0) ↔ (z.1:ZMod p)=c*z.2
  exact sub_eq_zero

theorem hurwitz_hecke_orbit_index {p : ℕ} [NeZero p] (L : Option (ZMod p)) :
    (hurwitzHeckeOrbitLattice L).index = p := by
  rw [hurwitzHeckeOrbitLattice, AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.mpr (hurwitz_hecke_projection_surjective L)]
  simp [Nat.card_eq_fintype_card, ZMod.card]

private theorem p_lift {p : ℕ} (H : AddSubgroup (ℤ × ℤ)) (hp : H.index=p)
    {x y : ℤ} (hx : (x:ZMod p)=0) (hy : (y:ZMod p)=0) : (x,y)∈H := by
  obtain ⟨u,ru⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx
  obtain ⟨v,rv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy
  have t := H.nsmul_index_mem (u,v)
  rwa [hp,Prod.smul_mk, nsmul_eq_mul,nsmul_eq_mul,←ru,←rv] at t

private theorem index_compare {p : ℕ} [NeZero p] {A B : AddSubgroup (ℤ×ℤ)}
    (a:A.index=p) (b:B.index=p) (q:A≤B) : A=B := by
  have : A.FiniteIndex := ⟨by rw [a];exact NeZero.ne p⟩
  by_contra ne
  have h := AddSubgroup.index_strictAnti (lt_of_le_of_ne q ne)
  omega

theorem hurwitz_hecke_orbit_surjective {p : ℕ} [Fact p.Prime]
    (H : AddSubgroup (ℤ × ℤ)) (idx : H.index = p) :
    ∃ L : Option (ZMod p), hurwitzHeckeOrbitLattice L = H := by
  classical
  by_cases all : ∀ z∈H, (z.2:ZMod p)=0
  · refine ⟨none, (index_compare idx (hurwitz_hecke_orbit_index none) ?_).symm⟩
    exact fun z zH => all z zH
  push Not at all
  obtain ⟨⟨x,y⟩,xyH,yu⟩ := all
  change (y:ZMod p)≠0 at yu
  let t : ZMod p := (y:ZMod p)⁻¹
  let c : ZMod p := t*x
  have ct : (c.val:ZMod p)=c := ZMod.natCast_zmod_val c
  have tt : (t.val:ZMod p)=t := ZMod.natCast_zmod_val t
  have py : ((1-(t.val:ℤ)*y:ℤ):ZMod p)=0 := by
    push_cast
    rw [tt]
    simp [t,yu]
  have px : (((c.val:ℤ)-(t.val:ℤ)*x:ℤ):ZMod p)=0 := by
    push_cast
    rw [ct,tt,sub_eq_zero]
  have m := p_lift H idx px py
  have n := H.nsmul_mem xyH t.val
  have v : ((c.val:ℤ),1) ∈ H := by
    convert H.add_mem m n using 1
    ext <;> simp
  have u : ((p:ℤ),0)∈H := p_lift H idx
    ((ZMod.intCast_zmod_eq_zero_iff_dvd (p:ℤ) p).mpr (dvd_refl _)) (by simp)
  refine ⟨some c, index_compare (hurwitz_hecke_orbit_index _) idx ?_⟩
  rw [hurwitz_hecke_line_integers]
  rintro ⟨i,j⟩ ij
  obtain ⟨r,ri⟩ := (hurwitz_hecke_lattice_basis c i j).mp ij
  convert H.add_mem (H.zsmul_mem u r) (H.zsmul_mem v j) using 1
  ext <;> simp [ri]
  ring

theorem hurwitz_hecke_orbit_injective {p : ℕ} [Fact p.Prime] :
    Function.Injective (hurwitzHeckeOrbitLattice (p:=p)) := by
  rintro (_|c) (_|d) eqn
  · rfl
  · have v : ((d.val:ℤ),1) ∈ hurwitzHeckeOrbitLattice (some d) := by
      change (((d.val:ℤ):ZMod p)-d*(1:ℤ)=0)
      simp
    rw [←eqn] at v
    change ((1:ℤ):ZMod p)=0 at v
    simp at v
  · have v : ((c.val:ℤ),1) ∈ hurwitzHeckeOrbitLattice (some c) := by
      change (((c.val:ℤ):ZMod p)-c*(1:ℤ)=0)
      simp
    rw [eqn] at v
    change ((1:ℤ):ZMod p)=0 at v
    simp at v
  · have v : ((c.val:ℤ),1) ∈ hurwitzHeckeOrbitLattice (some c) := by
      change (((c.val:ℤ):ZMod p)-c*(1:ℤ)=0)
      simp
    rw [eqn] at v
    change (((c.val:ℤ):ZMod p)-d*(1:ℤ)=0) at v
    simpa [sub_eq_zero] using v

end YoungWu
end

-- HeckePhysicalCell
section
open Finset
open scoped Classical ComplexConjugate
namespace YoungWu

def hurwitzHeckePrimitiveBox (L U J T : ℕ) : Finset (ℕ×ℕ) :=
  ((Ioc L U) ×ˢ (Ioc J T)).filter (fun z=>z.1.Coprime z.2)

private theorem sum_by_second (L U J T : ℕ) (f : ℕ×ℕ→ℂ) :
    (∑ z∈hurwitzHeckePrimitiveBox L U J T, f z) =
    ∑ j∈Ioc J T, ∑ i∈(Ioc L U).filter (fun i=>i.Coprime j), f (i,j) := by
  rw [hurwitzHeckePrimitiveBox, sum_filter,sum_product,sum_comm]
  simp_rw [sum_filter]

private theorem sum_by_first (L U J T : ℕ) (f : ℕ×ℕ→ℂ) :
    (∑ z∈hurwitzHeckePrimitiveBox L U J T, f z) =
    ∑ i∈Ioc L U, ∑ j∈(Ioc J T).filter (fun j=>j.Coprime i), f (i,j) := by
  rw [hurwitzHeckePrimitiveBox,sum_filter,sum_product]
  simp_rw [sum_filter]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change (if i.Coprime j then f (i,j) else 0) = if j.Coprime i then f (i,j) else 0
  by_cases e : i.Coprime j
  · rw [ite_eq_left e,ite_eq_left e.symm]
  · rw [ite_eq_right e,ite_eq_right (fun h=>e h.symm)]

private theorem second_unit {p L U J T : ℕ} [Fact p.Prime] (tp:T<p)
    (z:ℕ×ℕ) (hz:z∈hurwitzHeckePrimitiveBox L U J T) : (z.2:ZMod p)≠0 := by
  obtain ⟨jl,ju⟩ := mem_Ioc.mp (mem_product.mp (mem_filter.mp hz).1).2
  exact fun n=> Nat.not_dvd_of_pos_of_lt (by omega) (ju.trans_lt tp)
    ((ZMod.natCast_eq_zero_iff ..).mp n)

noncomputable def hurwitzHeckePacket {p : ℕ} [Fact p.Prime] (c:Option (ZMod p))
    (a:ZMod p) (S:Finset (ℕ×ℕ)) (w:ℕ×ℕ→ℂ) : ℂ :=
  ∑ z∈S, hurwitzHeckeLineWeight c (a*z.1) z.2 * w z

theorem hurwitz_hecke_primitive_cell {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ) (s t : Bool)
    (H B V E K M L U : ℕ) (mp : M<p) (ep : E<p) :
    let X := hurwitzHeckePrimitiveBox H B K M
    let Y := hurwitzHeckePrimitiveBox L U V E
    let f := fun z : ℕ×ℕ => hurwitzMellinAreaWeight p s (z.1*z.2)
    let g := fun z : ℕ×ℕ => conj (hurwitzMellinAreaWeight p t (z.2*z.1))
    hurwitzFkmPrimitiveCell a s t H B V E K M L U =
    (∑ c : Option (ZMod p), hurwitzHeckePacket c 1 X f * hurwitzHeckePacket c a Y g) -
      ((p:ℂ)-1)⁻¹*(∑ x∈X,f x)*(∑ y∈Y,g y) := by
  dsimp only
  have e:=hurwitz_hecke_physical_orbit a (hurwitzHeckePrimitiveBox H B K M)
    (hurwitzHeckePrimitiveBox L U V E)
    (fun z=>hurwitzMellinAreaWeight p s (z.1*z.2))
    (fun z=>conj (hurwitzMellinAreaWeight p t (z.2*z.1)))
    (second_unit mp) (second_unit ep)
  simp only [hurwitzHeckePacket,one_mul]
  rw [←e,sum_by_second]
  simp_rw [sum_by_first]
  rfl

theorem hurwitz_hecke_packet_mean {p : ℕ} [Fact p.Prime] (a:ZMod p)
    (S:Finset (ℕ×ℕ)) (w:ℕ×ℕ→ℂ) (hs : ∀z∈S, (z.2:ZMod p)≠0) :
    (∑ c:Option (ZMod p), hurwitzHeckePacket c a S w) = ∑z∈S,w z := by
  classical
  simp only [hurwitzHeckePacket]
  rw [sum_comm]
  apply sum_congr rfl
  intro z zS
  rw [←sum_mul,Fintype.sum_option]
  have zn:=hs z zS
  have test (c:ZMod p) : a*z.1=c*z.2 ↔ a*z.1/z.2=c := (div_eq_iff zn).symm
  simp [hurwitzHeckeLineWeight,zn,test]

end YoungWu
end

-- ChordRamps
section
open Real
namespace YoungWu

private theorem overlap (x X y Y : ℝ) (hx : x≤X) (hy : y≤Y) :
  max 0 (min X Y-max x y)=max 0 (X-y)-max 0 (x-y)-max 0 (X-Y)+max 0 (x-Y) := by
  simp only [max_def,min_def];split_ifs <;> linarith

theorem hurwitz_chord_four_ramps {u v : ℝ} (up : 0<u) (vp : 0<v)
    (m : ℝ) (s : Bool) (x X y Y : ℝ) (hx : x≤X) (hy : y≤Y) :
    let a:=if s then -Y else y
    let b:=if s then -y else Y
    let R (w t : ℝ):=max 0 (v*w-(m+u*t))/(u*v)
    hurwitzNormalizedChord u v m s x X y Y=R X a-R x a-R X b+R x b := by
  intro a b R
  have ab : a≤b := by dsimp only [a,b];cases s <;> simp [hy]
  have ord : (m+u*a)/v≤(m+u*b)/v :=
    div_le_div_of_nonneg_right (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ab up.le)) vp.le
  have id : hurwitzNormalizedChord u v m s x X y Y=
      max 0 (min X ((m+u*b)/v)-max x ((m+u*a)/v))/u := by
    cases s <;> simp [hurwitzNormalizedChord,hurwitzDeterminantLength,hurwitzDeterminantUpper,hurwitzDeterminantLower,a,b]
  have one (w t : ℝ) : max 0 (w-(m+u*t)/v)/u=R w t := by
    dsimp only [R]
    rw [show w-(m+u*t)/v=(v*w-(m+u*t))/v by field_simp]
    rw [show max 0 ((v*w-(m+u*t))/v)=(max 0 (v*w-(m+u*t)))/v by
      rw [div_eq_mul_inv,div_eq_mul_inv,max_mul_of_nonneg _ _ (inv_nonneg.mpr vp.le),zero_mul]]
    ring
  rw [id,overlap _ _ _ _ hx ord,add_div,sub_div,sub_div,one,one,one,one]

end YoungWu
end
