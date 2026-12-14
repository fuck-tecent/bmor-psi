import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part022SignedRayDecay
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part010PowerWindow
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part002EstermannDual
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part015OppositeHaarChord
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part003SwitchedDivisorRectangle
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part023HeckeParameterProfile
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part009WeightDecay
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

-- OppositeIntervalTransform
section
open Real Finset Fkm2014Kl
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace YoungWu
open private long_dft_invert from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part002EstermannDual
open private range_residue_sum from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

noncomputable def hurwitzIntervalDft (p A B : ℕ) [NeZero p] :=
  ZMod.dft (oppositeResidueWeight (p:=p) (Ioc A B) (fun _=>1))

theorem hurwitz_interval_dft_value {p : ℕ} [NeZero p] (A B : ℕ) (x : ZMod p) :
    hurwitzIntervalDft p A B x=intervalFourier p (A+1:ℕ) (B-A) (-x) := by
  rw [hurwitzIntervalDft,hard_collected_dft]
  simp only [one_mul,intervalFourier]
  have eq : Ioc A B=Ico (A+1) (B+1) := by ext n;simp only [mem_Ioc,mem_Ico];omega
  rw [eq,sum_Ico_eq_sum_range,Nat.add_sub_add_right]
  apply sum_congr rfl;intro n _;congr 1;push_cast;ring

theorem hurwitz_interval_dft_envelope {p : ℕ} [NeZero p] (A B : ℕ) {n j : ℕ} {a : Bool}
    (hn : n∈hurwitzOppositePacket p a j) :
    ‖hurwitzIntervalDft p A B (hurwitzOppositeSign a*(n:ZMod p))‖≤
      4*min ((B-A:ℕ):ℝ) ((p:ℝ)/(hurwitzOppositePacketCap p j:ℝ)) := by
  rw [hurwitz_interval_dft_value]
  have z : -(hurwitzOppositeSign a*(n:ZMod p))=hurwitzOppositeSign (!a)*(n:ZMod p) := by cases a <;> simp [hurwitzOppositeSign]
  rw [z];exact hurwitz_opposite_interval_sign_envelope _ _ hn _

theorem hurwitz_interval_frequency_total {p : ℕ} [Fact p.Prime] {A B : ℕ} (bp : B<p) :
    (∑ r∈Ico 1 p,hurwitzIntervalDft p A B (r:ZMod p))= -((B-A:ℕ):ℂ) := by
  let F:=oppositeResidueWeight (p:=p) (Ioc A B) (fun _=>1)
  have pp:0<p:=(Fact.out : Nat.Prime p).pos
  have f0 : F 0=0 := by
    apply sum_eq_zero;intro n hn
    have nz : (n:ZMod p)≠0 := by
      intro h;have v:=congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt ((mem_Ioc.mp hn).2.trans_lt bp),ZMod.val_zero] at v
      have :=(mem_Ioc.mp hn).1;omega
    exact ite_eq_right nz
  have t:=long_dft_invert F (0:ZMod p)
  simp only [zero_mul,AddChar.map_zero_eq_one,mul_one,f0,mul_zero] at t
  change (∑ r : ZMod p,hurwitzIntervalDft p A B r)=0 at t
  rw [←range_residue_sum,Finset.sum_range_eq_add_Ico _ pp] at t
  have k : hurwitzIntervalDft p A B 0=((B-A:ℕ):ℂ) := by simp [hurwitz_interval_dft_value,intervalFourier]
  simpa only [Nat.cast_zero,k] using (eq_neg_of_add_eq_zero_right t)

noncomputable def hurwitzOppositeIntervalCell {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ)
    (M U A B D E : ℕ) (f g : ℕ→ℂ) := ∑ m∈Icc 1 M,∑ u∈Icc 1 U,
      f m*g u*hurwitzOppositePrimitiveRow a (Ioc A B) (Ioc D E) (fun _=>1) (fun _=>1) m u

theorem hurwitz_opposite_interval_transform {p M U A B D E : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ)
    (mp : M<p) (up : U<p) (bp : B<p) (ep : E<p) (f g : ℕ→ℂ) :
    let F:=hurwitzIntervalDft p A B
    let G:=hurwitzIntervalDft p D E
    (p:ℂ)^2*hurwitzOppositeIntervalCell a M U A B D E f g =
      ((sqrt (p:ℝ):ℝ):ℂ)*(∑ m∈Icc 1 M,f m*∑ u∈Icc 1 U,∑ r∈Ico 1 p,∑ s∈Ico 1 p,
        (F (r:ZMod p)*G (s:ZMod p))*(g u*normKl p ((a:ZMod p)*(m:ZMod p)*(u:ZMod p)*(r:ZMod p)*(s:ZMod p))))-
     ((p:ℂ)-1)⁻¹*(∑ m∈Icc 1 M,f m)*(∑ u∈Icc 1 U,g u)*((B-A:ℕ):ℂ)*((E-D:ℕ):ℂ) := by
  intro F G
  have nz (n : ℕ) (pn : 0<n) (np : n<p) : (n:ZMod p)≠0 := by
    intro z;have h:=congrArg ZMod.val z;simp only [ZMod.val_natCast_of_lt np,ZMod.val_zero] at h;omega
  have Z:=hurwitz_opposite_double_transform a (Icc 1 M) (Icc 1 U) (Ioc A B) (Ioc D E) f g (fun _=>1) (fun _=>1)
    (fun n hn=>nz n (mem_Icc.mp hn).1 ((mem_Icc.mp hn).2.trans_lt mp))
    (fun n hn=>nz n (mem_Icc.mp hn).1 ((mem_Icc.mp hn).2.trans_lt up))
    (fun n hn=>nz n (Nat.zero_le A|>.trans_lt (mem_Ioc.mp hn).1) ((mem_Ioc.mp hn).2.trans_lt bp))
    (fun n hn=>nz n (Nat.zero_le D|>.trans_lt (mem_Ioc.mp hn).1) ((mem_Ioc.mp hn).2.trans_lt ep))
  rw [hurwitzOppositeIntervalCell,Z]
  change (∑ m∈Icc 1 M,∑ u∈Icc 1 U,∑ r∈Ico 1 p,∑ s∈Ico 1 p,f m*g u*(F (r:ZMod p)*G (s:ZMod p))*(_*normKl p _-_))=_
  have fe:=hurwitz_interval_frequency_total (A:=A) bp
  have ge:=hurwitz_interval_frequency_total (A:=D) ep
  change (∑ r∈Ico 1 p,F r)=_ at fe
  change (∑ s∈Ico 1 p,G s)=_ at ge
  rw [show ((B-A:ℕ):ℂ)= -(∑ r∈Ico 1 p,F r) by rw [fe,neg_neg],show ((E-D:ℕ):ℂ)= -(∑ s∈Ico 1 p,G s) by rw [ge,neg_neg]]
  simp only [mul_neg,neg_mul,neg_neg,mul_sub,sum_sub_distrib]
  congr 1
  · simp only [mul_sum];apply sum_congr rfl;intro m _;apply sum_congr rfl;intro u _
    apply sum_congr rfl;intro r _;apply sum_congr rfl;intro s _;ring
  · let k:=((p:ℂ)-1)⁻¹
    calc
      _ = (∑ m∈Icc 1 M,f m*(∑ u∈Icc 1 U,g u*(∑ r∈Ico 1 p,F r*(∑ s∈Ico 1 p,G s*k)))) := by
        simp only [mul_sum];apply sum_congr rfl;intro m _;apply sum_congr rfl;intro u _
        apply sum_congr rfl;intro r _;apply sum_congr rfl;intro s _;dsimp only [k];ring
      _ = _ := by simp only [←sum_mul];dsimp only [k];ring

end YoungWu
end

-- OppositeFkmWindow
section
open Real Finset Fkm2014Kl
namespace YoungWu

private theorem prefix_bound {M : ℕ} {f : ℕ→ℂ} (hf : ∀ k∈Icc 1 M,‖f k‖≤1) : ‖∑ k∈Icc 1 M,f k‖≤M := by
  apply (norm_sum_le ..).trans
  exact (sum_le_sum hf).trans_eq (by simp)

theorem hurwitz_opposite_fkm_interval {ε : ℝ} (et : 0<ε) : ∃ C : ℝ,0<C ∧
    ∀ (p M U A B D E : ℕ) [Fact p.Prime], M<p → 0<U → U<p → A<B → B<p → D<E → E<p →
    ∀ (a : (ZMod p)ˣ) (f g : ℕ→ℂ),(∀ k∈Icc 1 M,‖f k‖≤1) → (∀ k∈Icc 1 U,‖g k‖≤1) →
    (p:ℝ)^2*‖hurwitzOppositeIntervalCell a M U A B D E f g‖≤
      sqrt (p:ℝ)*(C*((Nat.log 2 p+1:ℕ):ℝ)^2*(p:ℝ)^ε*
        hurwitzFkmWindowCost p M U ((B-A:ℕ):ℝ) ((E-D:ℕ):ℝ))+
      ((p:ℝ)-1)⁻¹*M*U*((B-A:ℕ):ℝ)*((E-D:ℕ):ℝ) := by
  obtain ⟨C,c0,est⟩:=hurwitz_full_fkm_spectrum et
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

end YoungWu
end

-- FkmProfile
section
open Real Finset
namespace YoungWu

noncomputable def hurwitzOppositeFkmProfile (P m u H V : ℝ) :=
  sqrt m*u/sqrt P + m*sqrt u*(sqrt H*sqrt V)/(P*P^((1:ℝ)/4)) + m*u*P^((1:ℝ)/4)/P

theorem hurwitz_fkm_window_profile {P m u H V : ℝ} (p1 : 1≤P) (u0 : 0≤u) :
    sqrt P*hurwitzFkmWindowCost P m u H V ≤
    4*P^3*sqrt (3+2*log P)*hurwitzOppositeFkmProfile P m u H V := by
  let z:=P^((1:ℝ)/4)
  have pp:=zero_lt_one.trans_le p1
  have zp : 0<z := rpow_pos_of_pos pp _
  have z4 : z^4=P := by rw [←rpow_natCast,←rpow_mul pp.le];norm_num
  have z2 : z^2=sqrt P := by rw [←rpow_natCast,←rpow_mul pp.le,sqrt_eq_rpow];norm_num
  let L:=sqrt (3+2*log P)
  have l1 : 1≤L := by apply (le_sqrt (by norm_num) (by linarith [log_nonneg p1])).mpr;linarith [log_nonneg p1]
  change sqrt P*(4*sqrt m*u*P^2+(4*m*sqrt u*(sqrt H*sqrt V)*P+4*m*u*P^2/sqrt P)*z*L) ≤
    4*P^3*L*(sqrt m*u/sqrt P+m*sqrt u*(sqrt H*sqrt V)/(P*z)+m*u*z/P)
  rw [←z2,←z4]
  apply sub_nonneg.mp
  have eq : 4*(z^4)^3*L*(sqrt m*u/z^2+m*sqrt u*(sqrt H*sqrt V)/(z^4*z)+m*u*z/z^4)-
      z^2*(4*sqrt m*u*(z^4)^2+(4*m*sqrt u*(sqrt H*sqrt V)*z^4+4*m*u*(z^4)^2/z^2)*z*L)=
      4*sqrt m*u*z^10*(L-1) := by field_simp [zp.ne'];ring
  rw [eq];exact mul_nonneg (by positivity) (sub_nonneg.mpr l1)

theorem hurwitz_fkm_log_budget {η : ℝ} (et : 0<η) : ∃ C : ℝ,0<C ∧ ∀ {p : ℕ},0<p →
    ((Nat.log 2 p+1:ℕ):ℝ)^2*sqrt (3+2*log (p:ℝ))≤C*(p:ℝ)^η := by
  let D:=1+1/log 2
  have t2 : 0<log 2 := log_pos (by norm_num)
  have d0 : 0<D := by dsimp [D];positivity
  refine ⟨2*D^2*(1+6/η)^6,by positivity,fun {p} pp=>?_⟩
  have p1 : (1:ℝ)≤(p:ℝ) := by exact_mod_cast pp
  let L:=1+log (p:ℝ)
  have lp:=log_nonneg p1
  have l1 : 1≤L := by dsimp [L];linarith
  have pw : (2:ℝ)^(Nat.log 2 p)≤(p:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 pp.ne'
  have lb:=log_le_log (by positivity) pw
  rw [log_pow] at lb
  have n:= (le_div_iff₀ t2).mpr lb
  have a : ((Nat.log 2 p+1:ℕ):ℝ)≤D*L := by
    push_cast;dsimp [D,L];rw [show (1+1/log 2)*(1+log (p:ℝ))=1+1/log 2+log p+log p/log 2 by ring]
    linarith only [n,lp,div_pos (show (0:ℝ)<1 by norm_num) t2]
  have b : sqrt (3+2*log (p:ℝ))≤2*L := by
    apply (sqrt_le_iff).mpr ⟨by linarith,?_⟩
    dsimp [L];nlinarith [sq_nonneg (log (p:ℝ))]
  have c:=mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) a 2) b (sqrt_nonneg _) (sq_nonneg _)
  calc
    _ ≤ (D*L)^2*(2*L) := c
    _ = 2*D^2*L^3 := by ring
    _ ≤ 2*D^2*((1+6/η)^6*(p:ℝ)^η) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (pow_le_pow_right₀ l1 (by decide : 3≤6)).trans (hurwitz_log_six et p1)
    _ = _ := by ring

end YoungWu
end

-- OppositeFkmNormalized
section
open Real Finset
namespace YoungWu

theorem hurwitz_opposite_fkm_normalized {ε : ℝ} (et : 0<ε) : ∃ C : ℝ,0<C ∧
    ∀ (p M U A B D E : ℕ) [Fact p.Prime], M<p → 0<U → U<p → A<B → B<p → D<E → E<p →
    ∀ (a : (ZMod p)ˣ) (f g : ℕ→ℂ),(∀ k∈Icc 1 M,‖f k‖≤1) → (∀ k∈Icc 1 U,‖g k‖≤1) →
    ‖hurwitzOppositeIntervalCell a M U A B D E f g‖/(p:ℝ)≤
      C*(p:ℝ)^ε*hurwitzOppositeFkmProfile p M U ((B-A:ℕ):ℝ) ((E-D:ℕ):ℝ) := by
  let η:=ε/2
  have ht : 0<η := by dsimp [η];linarith
  obtain ⟨C,cp,W⟩:=hurwitz_opposite_fkm_interval ht
  obtain ⟨T,tp,Lg⟩:=hurwitz_fkm_log_budget ht
  refine ⟨4*C*T+1,by positivity,fun p M U A B D E _ mp u0 up ab bp de ep a f g hf hg=>?_⟩
  let P:ℝ:=p
  let H:ℝ:=(B-A:ℕ)
  let V:ℝ:=(E-D:ℕ)
  let Q:=hurwitzOppositeFkmProfile P M U H V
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
  have q0 : 0≤Q := by dsimp only [Q,hurwitzOppositeFkmProfile];positivity
  have x1 : 1≤P^ε := one_le_rpow p1 et.le
  have w:=W p M U A B D E mp u0 up ab bp de ep a f g hf hg
  change P^2*X≤ sqrt P*(C*j^2*P^η*hurwitzFkmWindowCost P M U H V)+(P-1)⁻¹*M*U*H*V at w
  have prof:=hurwitz_fkm_window_profile (H:=H) (V:=V) (m:=(M:ℝ)) p1 (Nat.cast_nonneg U)
  change sqrt P*hurwitzFkmWindowCost P M U H V≤4*P^3*l*Q at prof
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
    _ ≤ (sqrt P*(C*j^2*P^η*hurwitzFkmWindowCost P M U H V)+(P-1)⁻¹*M*U*H*V)/P^3 :=
      div_le_div_of_nonneg_right w (by positivity)
    _ ≤ (C*j^2*P^η*(4*P^3*l*Q)+P^3*Q)/P^3 := by
      apply div_le_div_of_nonneg_right _ (by positivity);apply add_le_add _ rank
      calc
        _ = C*j^2*P^η*(sqrt P*hurwitzFkmWindowCost P M U H V) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left prof (by positivity)
    _ = 4*C*(j^2*l)*P^η*Q+Q := by field_simp [pp.ne']
    _ ≤ 4*C*(T*P^η)*P^η*Q+P^ε*Q := by gcongr;simpa only [one_mul] using mul_le_mul_of_nonneg_right x1 q0
    _ = _ := by rw [show 4*C*(T*P^η)*P^η*Q=4*C*T*(P^η*P^η)*Q by ring,pot];ring

end YoungWu
end

-- FkmWindowVariation
section
open Real Finset
namespace YoungWu

noncomputable def hurwitzOppositeMatrix {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ) (M U : ℕ)
    (f g : ℕ→ℂ) (h v : ℕ) := ∑ m∈Icc 1 M,∑ u∈Icc 1 U,f m*g u*
      ((if (h:ZMod p)*v=(a:ZMod p)*(m:ZMod p)*u then (1:ℂ) else 0)-((p:ℂ)-1)⁻¹)

private theorem matrix_sum {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ) (M U A B D E : ℕ) (f g : ℕ→ℂ) :
    (∑ h∈Ioc A B,∑ v∈Ioc D E,hurwitzOppositeMatrix a M U f g h v)=
      hurwitzOppositeIntervalCell a M U A B D E f g := by
  unfold hurwitzOppositeMatrix hurwitzOppositeIntervalCell
  rw [sum_comm (s:=Ioc A B) (t:=Ioc D E)]
  simp_rw [sum_comm (s:=Ioc A B) (t:=Icc 1 M)]
  rw [sum_comm (s:=Ioc D E) (t:=Icc 1 M)]
  apply sum_congr rfl;intro m _
  simp_rw [sum_comm (s:=Ioc A B) (t:=Icc 1 U)]
  rw [sum_comm (s:=Ioc D E) (t:=Icc 1 U)]
  apply sum_congr rfl;intro u _
  rw [sum_comm (s:=Ioc D E) (t:=Ioc A B)]
  simp only [←mul_sum];congr 1
  unfold hurwitzOppositePrimitiveRow
  simp only [one_mul,sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

theorem hurwitz_opposite_fkm_variation {ε : ℝ} (et : 0<ε) : ∃ C : ℝ,0<C ∧
    ∀ (p M U A B D E : ℕ) [Fact p.Prime], M<p → 0<U → U<p → B<p → E<p →
    ∀ (a : (ZMod p)ˣ) (f g F G : ℕ→ℂ),(∀ k∈Icc 1 M,‖f k‖≤1) → (∀ k∈Icc 1 U,‖g k‖≤1) →
    ‖∑ h∈Ioc A B,∑ v∈Ioc D E,(F h*G v)*hurwitzOppositeMatrix a M U f g h v‖≤
      (C*(p:ℝ)^ε*hurwitzOppositeFkmProfile p M U ((B-A:ℕ):ℝ) ((E-D:ℕ):ℝ)*p)*
        hurwitzWindowVariation A B F*hurwitzWindowVariation D E G := by
  obtain ⟨C,cp,w⟩:=hurwitz_opposite_fkm_normalized et
  refine ⟨C,cp,fun p M U A B D E _ mp u0 up bp ep a f g F G hf hg=>?_⟩
  have pp : 0<(p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have z : 0≤hurwitzOppositeFkmProfile p M U ((B-A:ℕ):ℝ) ((E-D:ℕ):ℝ) := by unfold hurwitzOppositeFkmProfile;positivity
  apply hurwitz_rectangle_abel _ _ _ _ _ _ _ (by positivity)
  intro x hx y hy
  rw [matrix_sum]
  have h:=w p M U A x D y mp u0 up (mem_Ioc.mp hx).1 ((mem_Ioc.mp hx).2.trans_lt bp)
    (mem_Ioc.mp hy).1 ((mem_Ioc.mp hy).2.trans_lt ep) a f g hf hg
  apply ((div_le_iff₀ pp).mp h).trans
  have bx : (((x-A:ℕ):ℝ))≤((B-A:ℕ):ℝ) := Nat.cast_le.mpr (Nat.sub_le_sub_right (mem_Ioc.mp hx).2 _)
  have ey : (((y-D:ℕ):ℝ))≤((E-D:ℕ):ℝ) := Nat.cast_le.mpr (Nat.sub_le_sub_right (mem_Ioc.mp hy).2 _)
  unfold hurwitzOppositeFkmProfile
  gcongr

end YoungWu
end

-- KswxPacket
section
open Finset Real
namespace YoungWu

noncomputable def hurwitzSingleKswxCost (P M U H V : ℝ) :=
  P^(3/4:ℝ)*(H^(1/4:ℝ)*(M*U)^(3/4:ℝ)+M*U)*hurwitzKswxLength P V

noncomputable def hurwitzSinglePhase {p : ℕ} [NeZero p] (a : ZMod p) (m u : ℕ)
    (r : ZMod p) (t : ℕ) := ZMod.stdAddChar (a*(m:ZMod p)*(u:ZMod p)*r*(t:ZMod p)⁻¹)

theorem hurwitz_kswx_packet {ε : ℝ} (he : 0<ε) : ∃ C : ℝ,0<C ∧
    ∀ (p M U A V : ℕ) [Fact p.Prime],3≤p → 0<M → M≤p → 0<U → U≤p → 0<V → A+V<p →
    ∀ (a : ℤ),a.natAbs.Coprime p → ∀ (f g h : ℕ→ℂ),
    (∀ m∈Icc 1 M,‖f m‖≤1) → (∀ u∈Icc 1 U,‖g u‖≤1) → (∀ t∈Ioc A (A+V),‖h t‖≤1) →
    ∀ {H : ℝ},0<H → ∀ (b : Bool) (i : ℕ) (F : ZMod p→ℂ),
    (∀ r∈hurwitzOppositePacket p b i,‖F (hurwitzOppositeSign b*(r:ZMod p))‖≤4*min H ((p:ℝ)/(hurwitzOppositePacketCap p i:ℝ))) →
    ‖∑ u∈Icc 1 U,∑ m∈Icc 1 M,∑ r∈hurwitzOppositePacket p b i,
       (f m*F (hurwitzOppositeSign b*(r:ZMod p)))*(g u*(∑ t∈Ioc A (A+V),h t*
         hurwitzSinglePhase (a:ZMod p) m u (hurwitzOppositeSign b*(r:ZMod p)) t))‖≤
      C*(p:ℝ)^ε*hurwitzSingleKswxCost p M U H V := by
  obtain ⟨D,dp,ks⟩:=hurwitz_three_short_kswx he
  refine ⟨8*D,by positivity,fun p M U A V _ p3 m0 mp u0 up v0 av a ac f g h hf hg hh {H} hp b i F hF=>?_⟩
  let R:=hurwitzOppositePacketCap p i
  have pp:=(Fact.out:p.Prime).pos
  have r0 : 0<R := lt_min pp (pow_pos (by decide) _)
  let I:=hurwitzOppositePacket p b i
  let z (r:ℕ):=hurwitzOppositeSign b*(r:ZMod p)
  let X:=min H ((p:ℝ)/R)
  have xp : 0<X := lt_min hp (div_pos (Nat.cast_pos.mpr pp) (Nat.cast_pos.mpr r0))
  let w (r:ℕ) := if r∈I then F (z r)/((4*X:ℝ):ℂ) else 0
  have wb (r:ℕ) (_:r∈Icc 1 R) : ‖w r‖≤1 := by
    dsimp only [w];split_ifs with e
    · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity),div_le_one (by positivity)]
      exact hF r e
    · simp
  let c:ℤ := if b then -a else a
  have cc : c.natAbs.Coprime p := by cases b <;> simpa [c] using ac
  have phase (m u r t :ℕ) : hurwitzSinglePhase (a:ZMod p) m u (z r) t=
    ZMod.stdAddChar ((c:ZMod p)*((m*r*u:ℕ):ZMod p)*(t:ZMod p)⁻¹) := by
    unfold hurwitzSinglePhase
    apply congrArg (fun x : ZMod p=>ZMod.stdAddChar x)
    dsimp only [z,c,hurwitzOppositeSign]
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul,Int.cast_neg,Nat.cast_mul] <;> ring
  let K (m u r :ℕ):=g u*∑ t∈Ioc A (A+V),h t*ZMod.stdAddChar ((c:ZMod p)*((m*r*u:ℕ):ZMod p)*(t:ZMod p)⁻¹)
  have row (m u : ℕ) : (∑ r∈I,(f m*F (z r))*(g u*∑ t∈Ioc A (A+V),h t*hurwitzSinglePhase (a:ZMod p) m u (z r) t))=
      ((4*X:ℝ):ℂ)*∑ r∈Icc 1 R,(f m*w r)*K m u r := by
    rw [mul_sum]
    apply Eq.trans _ (sum_subset (s₁:=I) (fun r hr=>(hurwitz_opposite_packet_facts hr).1) (fun r _ nr=>by change r∉I at nr;simp [w,nr]))
    apply sum_congr rfl;intro r hr
    simp only [phase,w,ite_eq_left hr,K]
    have nz : ((4*X:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp
  change ‖∑ u∈Icc 1 U,∑ m∈Icc 1 M,∑ r∈I,(f m*F (z r))*(g u*∑ t∈Ioc A (A+V),h t*hurwitzSinglePhase (a:ZMod p) m u (z r) t)‖≤_
  simp_rw [row,←mul_sum (Icc 1 M),←mul_sum (Icc 1 U)]
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have e:=ks p M R U A V p3 m0 mp r0 (min_le_left ..) u0 up v0 av c cc f w g h hf wb hg hh
  apply (mul_le_mul_of_nonneg_left e (show 0≤4*X by positivity)).trans
  have geo:=hurwitz_kswx_packet_geometry (M:=M) (U:=U) pp r0 hp
  have lp:0≤hurwitzKswxLength p V := by unfold hurwitzKswxLength;positivity
  have h':=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left geo
    (show 0≤4*D*(p:ℝ)^ε by positivity)) lp
  dsimp only [hurwitzSingleKswxCost,X] at ⊢
  convert h' using 1 <;> ring

end YoungWu
end

-- FkmCentralCone
section
open Real
namespace YoungWu

theorem hurwitz_fkm_central_cone {P m u H V W δ : ℝ} (p1 : 1≤P)
    (m0 : 0 ≤ m) (u0 : 0≤u) (w0 : 0≤W) (d0 : 0≤δ)
    (mh : m*H≤W*P) (uv : u*V≤W*P)
    (short : sqrt m*u ≤ sqrt P*P^(-δ)) (singleton : sqrt m≤P^((1:ℝ)/4)*P^(-δ)) :
    hurwitzOppositeFkmProfile P m u H V≤(2+W)*P^(-δ) := by
  let q:=P^((1:ℝ)/4)
  have pp:=zero_lt_one.trans_le p1
  have qp : 0<q := rpow_pos_of_pos pp _
  have q2 : q^2=sqrt P := by rw [←rpow_natCast,←rpow_mul pp.le,sqrt_eq_rpow];norm_num
  have q4 : q^4=P := by rw [←rpow_natCast,←rpow_mul pp.le];norm_num
  have ps := rpow_nonneg pp.le (-δ)
  have sub : P^(-δ)≤1 := rpow_le_one_of_one_le_of_nonpos p1 (neg_nonpos.mpr d0)
  change sqrt m≤q*P^(-δ) at singleton
  have sm : sqrt m≤q := singleton.trans (mul_le_of_le_one_right qp.le sub)
  have a : sqrt m*u/sqrt P≤P^(-δ) := (div_le_iff₀ (sqrt_pos.mpr pp)).mpr (short.trans_eq (mul_comm ..))
  have geo : m*sqrt u*(sqrt H*sqrt V)≤ sqrt m*(W*P) := by
    have h:=mul_le_mul (sqrt_le_sqrt mh) (sqrt_le_sqrt uv) (sqrt_nonneg _) (sqrt_nonneg _)
    rw [sqrt_mul m0,sqrt_mul u0,←sq,sq_sqrt (mul_nonneg w0 pp.le)] at h
    have e:=mul_le_mul_of_nonneg_left h (sqrt_nonneg m)
    calc
      _ = sqrt m*(sqrt m*sqrt H*(sqrt u*sqrt V)) := by rw [show sqrt m*(sqrt m*sqrt H*(sqrt u*sqrt V))=(sqrt m)^2*sqrt u*(sqrt H*sqrt V) by ring,sq_sqrt m0]
      _ ≤ _ := e
  have b : m*sqrt u*(sqrt H*sqrt V)/(P*q)≤W*P^(-δ) := by
    apply (div_le_iff₀ (mul_pos pp qp)).mpr
    exact geo.trans ((mul_le_mul_of_nonneg_right singleton (mul_nonneg w0 pp.le)).trans_eq (by ring))
  have c : m*u*q/P≤P^(-δ) := by
    have z:=mul_le_mul short sm (sqrt_nonneg _) (by positivity)
    apply (div_le_iff₀ pp).mpr
    calc
      _ = (sqrt m*u*sqrt m)*q := by rw [show sqrt m*u*sqrt m=(sqrt m)^2*u by ring,sq_sqrt m0]
      _ ≤ (sqrt P*P^(-δ)*q)*q := mul_le_mul_of_nonneg_right z qp.le
      _ = _ := by rw [←q2,←q4];ring
  unfold hurwitzOppositeFkmProfile
  change sqrt m*u/sqrt P+m*sqrt u*(sqrt H*sqrt V)/(P*q)+m*u*q/P≤_
  linarith only [a,b,c]

theorem hurwitz_fkm_central_powers {P m u H V W δ a b : ℝ} (p1 : 1≤P)
    (m0 : 0 ≤ m) (u0 : 0≤u) (w0 : 0≤W) (d0 : 0≤δ)
    (mh : m*H≤W*P) (uv : u*V≤W*P) (ma : m≤P^a) (ub : u≤P^b)
    (first : a/2+b+δ≤1/2) (second : a/2+δ≤1/4) :
    hurwitzOppositeFkmProfile P m u H V≤(2+W)*P^(-δ) := by
  have pp:=zero_lt_one.trans_le p1
  have sm : sqrt m≤P^(a/2) := by
    apply (sqrt_le_sqrt ma).trans_eq
    rw [sqrt_eq_rpow,←rpow_mul pp.le];congr 1;ring
  apply hurwitz_fkm_central_cone p1 m0 u0 w0 d0 mh uv
  · apply (mul_le_mul sm ub u0 (rpow_nonneg pp.le _)).trans
    rw [sqrt_eq_rpow,←rpow_add pp,←rpow_add pp]
    apply rpow_le_rpow_of_exponent_le p1;linarith
  · apply sm.trans
    rw [←rpow_add pp];apply rpow_le_rpow_of_exponent_le p1;linarith

end YoungWu
end

-- FkmDivisorGeometry
section
open Real
namespace YoungWu

theorem hurwitz_fkm_floor_bounds {d n : ℕ} (dp : 0<d) (dn : d≤n) :
    0<n/d ∧ n≤2*(d*(n/d)) ∧ ∀ b : ℕ,b≤2*n → b/d≤3*(n/d) := by
  have k:=Nat.div_pos dn dp
  have eq:=Nat.mod_add_div n d
  have r:=Nat.mod_lt n dp
  have lo : d≤d*(n/d) := by simpa using Nat.mul_le_mul_left d (show 1≤n/d from k)
  refine ⟨k,by omega,fun b hb=>?_⟩
  have up:=Nat.mul_div_le b d
  have t : d*(b/d)<d*(2*(n/d)+2) := by nlinarith only [hb,eq,r,up]
  have s : b/d<2*(n/d)+2 := Nat.lt_of_mul_lt_mul_left t
  omega

theorem hurwitz_fkm_rescaled_mass {p d e H K V L : ℕ} {T : ℝ} (_pp : 0<p) (dp : 0<d) (ep : 0<e)
    (dh : d≤H) (dk : d≤K) (ev : e≤V) (el : e≤L) (t0 : 0≤T)
    (mass : (p:ℝ)^2≤T*((H:ℝ)*K*V*L)) :
    (p:ℝ)^3*(((d^2:ℕ):ℝ)^(-(3/2:ℝ))*((e^2:ℕ):ℝ)^(-(3/2:ℝ))*
      ((H/d:ℕ):ℝ)^(-(3/2:ℝ))*((K/d:ℕ):ℝ)^(-(3/2:ℝ))*((V/e:ℕ):ℝ)^(-(3/2:ℝ))*((L/e:ℕ):ℝ)^(-(3/2:ℝ)))≤(16*T)^(3/2:ℝ) := by
  let R:=((d^2:ℕ):ℝ)*((e^2:ℕ):ℝ)*(H/d:ℕ)*(K/d:ℕ)*(V/e:ℕ)*(L/e:ℕ)
  have rp : 0<R := by dsimp only [R];positivity [Nat.div_pos dh dp,Nat.div_pos dk dp,Nat.div_pos ev ep,Nat.div_pos el ep]
  have bound (n a : ℕ) (ap : 0<a) (an : a≤n) : (n:ℝ)≤2*((a:ℝ)*(n/a:ℕ)) := by
    exact_mod_cast (hurwitz_fkm_floor_bounds ap an).2.1
  have g:=mul_le_mul (mul_le_mul (mul_le_mul (bound H d dp dh) (bound K d dp dk) (Nat.cast_nonneg _) (by positivity))
    (bound V e ep ev) (Nat.cast_nonneg _) (by positivity)) (bound L e ep el) (Nat.cast_nonneg _) (by positivity)
  have r : (p:ℝ)^2/R≤16*T := by
    apply (div_le_iff₀ rp).mpr
    apply mass.trans
    apply (mul_le_mul_of_nonneg_left g t0).trans_eq
    dsimp only [R];push_cast;ring
  have powe : (p:ℝ)^3=((p:ℝ)^2)^(3/2:ℝ) := by
    rw [←rpow_natCast_mul (Nat.cast_nonneg _)];norm_num
  apply le_trans _ (rpow_le_rpow (div_nonneg (sq_nonneg _) rp.le) r (by norm_num : (0:ℝ)≤3/2))
  rw [div_rpow (sq_nonneg _) rp.le,powe,div_eq_mul_inv (((p:ℝ)^2)^(3/2:ℝ)) (R^(3/2:ℝ)),←rpow_neg rp.le]
  dsimp only [R]
  repeat' rw [mul_rpow (by positivity) (by positivity)]

end YoungWu
end

-- SievePrefix
section
open Finset Real
open scoped Classical
namespace YoungWu

open private mult_card from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part022SignedRayDecay

private theorem equal_line_count {a b H J : ℕ} (ap : 0<a) (bp : 0<b) (S : Finset (ℕ×ℕ))
    (scope : ∀z∈S,0<z.1 ∧ z.1≤H ∧ 0<z.2 ∧ z.2≤J ∧ b*z.1=a*z.2) :
    (S.card:ℝ)≤(Nat.gcd a b:ℝ)*min ((H:ℝ)/a) ((J:ℝ)/b) := by
  let g := a.gcd b
  let u := a/g
  let v := b/g
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ ap
  have up : 0<u := Nat.div_gcd_pos_of_pos_left _ ap
  have vp : 0<v := Nat.div_gcd_pos_of_pos_right _ bp
  have cop : u.Coprime v := Nat.coprime_div_gcd_div_gcd gp
  have a' : u*g=a := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have b' : v*g=b := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have same {z : _} (m : z∈S) : v*z.1=u*z.2 := by
    apply Nat.eq_of_mul_eq_mul_right gp
    calc
      _=b*z.1 := by rw [←b'];ring
      _=a*z.2 := (scope _ m).2.2.2.2
      _=_ := by rw [←a'];ring
  let I (n D : ℕ) := (Ioc 0 n).filter (fun k=>D∣k)
  have left (z : _) (m : z∈S) : z.1∈I H u :=
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨(scope z m).1,(scope z m).2.1⟩,
      cop.dvd_of_dvd_mul_left ((same m).symm ▸ dvd_mul_right u z.2)⟩
  have right (z : _) (m : z∈S) : z.2∈I J v :=
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨(scope z m).2.2.1,(scope z m).2.2.2.1⟩,
      cop.symm.dvd_of_dvd_mul_left ((same m) ▸ dvd_mul_right v z.1)⟩
  have ux : Set.InjOn (Prod.fst : ℕ×ℕ→ℕ) (S : Set (ℕ×ℕ)) := by
    intro x hx y hy eq;apply Prod.ext eq
    apply Nat.eq_of_mul_eq_mul_left up
    exact (same hx).symm.trans ((congrArg (v*·) eq).trans (same hy))
  have vy : Set.InjOn (Prod.snd : ℕ×ℕ→ℕ) (S : Set (ℕ×ℕ)) := by
    intro x hx y hy eq;apply Prod.ext _ eq
    apply Nat.eq_of_mul_eq_mul_left vp
    exact (same hx).trans ((congrArg (u*·) eq).trans (same hy).symm)
  have L : (S.card:ℝ)≤((I H u).card:ℝ) := by exact_mod_cast card_le_card_of_injOn Prod.fst left ux
  have R : (S.card:ℝ)≤((I J v).card:ℝ) := by exact_mod_cast card_le_card_of_injOn Prod.snd right vy
  have ll := L.trans (mult_card _ _ up)
  have rr := R.trans (mult_card _ _ vp)
  have hl : H/(u:ℝ)=(g:ℝ)*((H:ℝ)/a) := by rw [←a',Nat.cast_mul];field_simp
  have hr : J/(v:ℝ)=(g:ℝ)*((J:ℝ)/b) := by rw [←b',Nat.cast_mul];field_simp
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
  exact le_min (ll.trans_eq hl) (rr.trans_eq hr)

theorem hurwitz_distinct_gcd_rectangle (p a b : ℕ) [Fact p.Prime] (ap : 0<a) (bp : 0<b)
    (gp : ¬p∣a.gcd b) (s : Bool) (x y H J : ℕ) :
    let Q := hurwitzCongruenceRectangle p a b s x y H J
    |((Q.filter (fun z=>b*z.1≠a*z.2)).card:ℝ)-(H:ℝ)*J/p| ≤
    1+((b:ℝ)*H+a*J)/((a.gcd b:ℝ)*p)+
      2*(a.gcd b:ℝ)*min (((x+H:ℕ):ℝ)/a) (((y+J:ℕ):ℝ)/b) := by
  intro Q
  let E := Q.filter (fun z=>b*z.1=a*z.2)
  have hi : (E.card:ℝ)≤(a.gcd b:ℝ)*min (((x+H:ℕ):ℝ)/a) (((y+J:ℕ):ℝ)/b) := by
    apply equal_line_count ap bp
    intro z hz
    obtain ⟨q,e⟩ := mem_filter.mp hz
    obtain ⟨u,v⟩ := mem_product.mp (mem_filter.mp q).1
    obtain ⟨l,r⟩ := mem_Ioc.mp u;obtain ⟨l',r'⟩ := mem_Ioc.mp v
    exact ⟨Nat.zero_lt_of_lt l,r,Nat.zero_lt_of_lt l',r',e⟩
  have card : ((Q.filter (fun z=>b*z.1≠a*z.2)).card:ℝ)=(Q.card:ℝ)-E.card := by
    have h := congrArg (fun n : ℕ=>(n:ℝ)) (card_filter_add_card_filter_not (s:=Q) (fun z=>b*z.1=a*z.2))
    push_cast at h;dsimp only [E];linarith only [h]
  have all := hurwitz_lattice_gcd_rectangle p a b ap bp gp s x y H J
  change |(Q.card:ℝ)-_|≤_ at all
  have min_ : min ((H:ℝ)/a) ((J:ℝ)/b)≤ min (((x+H:ℕ):ℝ)/a) (((y+J:ℕ):ℝ)/b) := by
    apply min_le_min <;> apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _) <;> exact_mod_cast Nat.le_add_left _ _
  rw [card,show (Q.card:ℝ)-E.card-(H:ℝ)*J/p=((Q.card:ℝ)-(H:ℝ)*J/p)-E.card by ring]
  apply (abs_sub ..).trans
  rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) E.card)]
  linarith only [all,hi,mul_le_mul_of_nonneg_left min_ (Nat.cast_nonneg (α:=ℝ) (a.gcd b))]

end YoungWu
end

-- SieveScaledPrefix
section
open Finset Real
open scoped Classical
namespace YoungWu

noncomputable def hurwitzSievedPrefix (p k l d e : ℕ) (s : Bool) (x X y Y : ℕ) :=
  ((Ioc (x/d) (X/d))×ˢ(Ioc (y/e) (Y/e))).filter (fun z=>
    d*z.1*l≠e*z.2*k ∧ ((d*z.1*l:ℕ):ZMod p)=(if s then -((e*z.2*k:ℕ):ZMod p) else ((e*z.2*k:ℕ):ZMod p)))

private theorem reduce_prefix {p k l d e : ℕ} [Fact p.Prime] (uk : ¬p∣k) (ul : ¬p∣l)
    (dk : d∣k) (el : e∣l) (s : Bool) {x X y Y : ℕ} (xx : x≤X) (yy : y≤Y) :
    let u := k/d
    let v := l/e
    let Q := hurwitzCongruenceRectangle p u v s (x/d) (y/e) (X/d-x/d) (Y/e-y/e)
    hurwitzSievedPrefix p k l d e s x X y Y=Q.filter (fun z=>v*z.1≠u*z.2) := by
  intro u v Q
  have k' : u*d=k := Nat.div_mul_cancel dk
  have l' : v*e=l := Nat.div_mul_cancel el
  have nz : ((d*e:ℕ):ZMod p)≠0 := by
    rw [Nat.cast_mul];exact mul_ne_zero (fun z=>uk (((ZMod.natCast_eq_zero_iff ..).mp z).trans dk))
      (fun z=>ul (((ZMod.natCast_eq_zero_iff ..).mp z).trans el))
  have dn : d≠0 := fun h=>nz (by simp [h])
  have en : e≠0 := fun h=>nz (by simp [h])
  ext z
  simp only [Q,hurwitzCongruenceRectangle,hurwitzSievedPrefix,mem_filter,
    Nat.add_sub_of_le (Nat.div_le_div_right xx),Nat.add_sub_of_le (Nat.div_le_div_right yy)]
  have A : d*z.1*l=(d*e)*(v*z.1) := by rw [←l'];ring
  have B : e*z.2*k=(d*e)*(u*z.2) := by rw [←k'];ring
  have integer : d*z.1*l≠e*z.2*k ↔ v*z.1≠u*z.2 := by rw [A,B];exact not_congr (mul_right_inj' (mul_ne_zero dn en))
  have congruence : ((d*z.1*l:ℕ):ZMod p)=(if s then -((e*z.2*k:ℕ):ZMod p) else ((e*z.2*k:ℕ):ZMod p)) ↔
      (v:ZMod p)*z.1=(if s then -(u:ZMod p)*z.2 else (u:ZMod p)*z.2) := by
    have cancel (m n : ZMod p) : ((d*e:ℕ):ZMod p)*m=((d*e:ℕ):ZMod p)*n ↔ m=n := mul_right_inj' nz
    rw [A,B]
    cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · simpa only [Nat.cast_mul] using cancel ((v:ZMod p)*z.1) ((u:ZMod p)*z.2)
    · simpa only [Nat.cast_mul,mul_neg,neg_mul] using cancel ((v:ZMod p)*z.1) (-((u:ZMod p)*z.2))
  rw [integer,congruence];tauto

theorem hurwitz_sieved_prefix_estimate {p k l d e : ℕ} [Fact p.Prime]
    (kp : 0<k) (lp : 0<l) (uk : ¬p∣k) (ul : ¬p∣l) (dk : d∣k) (el : e∣l) (s : Bool)
    {x X y Y : ℕ} (xx : x≤X) (yy : y≤Y) :
    let g := Nat.gcd (k/d) (l/e)
    |((hurwitzSievedPrefix p k l d e s x X y Y).card:ℝ)-((X/d-x/d:ℕ):ℝ)*(Y/e-y/e:ℕ)/p| ≤
      1+((l:ℝ)*X+k*Y)/((p:ℝ)*d*e*g)+2*(g:ℝ)*min ((X:ℝ)/k) ((Y:ℝ)/l) := by
  intro g
  let u := k/d
  let v := l/e
  let A := X/d-x/d
  let B := Y/e-y/e
  have dp := Nat.pos_of_dvd_of_pos dk kp;have ep := Nat.pos_of_dvd_of_pos el lp
  have up : 0<u := Nat.div_pos (Nat.le_of_dvd kp dk) dp
  have vp : 0<v := Nat.div_pos (Nat.le_of_dvd lp el) ep
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ up
  have k' : u*d=k := Nat.div_mul_cancel dk
  have l' : v*e=l := Nat.div_mul_cancel el
  have ng : ¬p∣g := fun w=>uk ((w.trans (Nat.gcd_dvd_left u v)).trans ⟨d,k'.symm⟩)
  have z := hurwitz_distinct_gcd_rectangle p u v up vp ng s (x/d) (y/e) A B
  have ex : x/d+A=X/d := Nat.add_sub_of_le (Nat.div_le_div_right xx)
  have ey : y/e+B=Y/e := Nat.add_sub_of_le (Nat.div_le_div_right yy)
  dsimp only at z
  rw [ex,ey] at z
  rw [reduce_prefix uk ul dk el s xx yy]
  apply z.trans
  have floorD (N t : ℕ) (tp : 0<t) : ((N/t:ℕ):ℝ)≤(N:ℝ)/t :=
    (le_div_iff₀ (Nat.cast_pos.mpr tp)).mpr (by exact_mod_cast Nat.div_mul_le_self N t)
  have aa : (A:ℝ)≤(X:ℝ)/d := (Nat.cast_le.mpr (Nat.sub_le ..)).trans (floorD X d dp)
  have bb : (B:ℝ)≤(Y:ℝ)/e := (Nat.cast_le.mpr (Nat.sub_le ..)).trans (floorD Y e ep)
  have kg : (u:ℝ)*d=k := by exact_mod_cast k'
  have lg : (v:ℝ)*e=l := by exact_mod_cast l'
  have qr (X d k u : ℕ) (hp : 0<d) (eq : (u:ℝ)*d=k) :
      ((X/d:ℕ):ℝ)/u≤(X:ℝ)/k := by
    apply (div_le_div_of_nonneg_right (floorD X d hp) (Nat.cast_nonneg u)).trans_eq
    rw [←eq];ring
  have m := min_le_min (qr X d k u dp kg) (qr Y e l v ep lg)
  have mass := add_le_add (mul_le_mul_of_nonneg_left aa (Nat.cast_nonneg v)) (mul_le_mul_of_nonneg_left bb (Nat.cast_nonneg u))
  have mass' := div_le_div_of_nonneg_right mass (show 0≤(g:ℝ)*p by positivity)
  have id : ((v:ℝ)*(X/d)+u*(Y/e))/((g:ℝ)*p)=((l:ℝ)*X+k*Y)/((p:ℝ)*d*e*g) := by
    rw [←kg,←lg];field_simp
  exact add_le_add (add_le_add (le_refl 1) (mass'.trans_eq id)) (mul_le_mul_of_nonneg_left m (by positivity))

end YoungWu
end

-- SieveDensityTail
section
open Finset Real
open scoped Classical
namespace YoungWu

open private mult_card from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part022SignedRayDecay

theorem hurwitz_divisor_product_tail :
    ∃ C : ℝ,0≤C ∧ ∀ {R : ℝ},0<R → ∀ (P : Finset (ℕ×ℕ×ℕ)),
    (∀ x∈P,0<x.1 ∧ 0<x.2.1 ∧ 0<x.2.2 ∧ R≤(x.1:ℝ)*x.2.1*x.2.2) →
    (∑ x∈P,((x.1:ℝ)*x.2.1*x.2.2)^(-2:ℝ))≤C/sqrt R := by
  let a (n : ℕ) := (n:ℝ)^(-(3/2):ℝ)
  let Z := ∑' n : ℕ,a n
  have z0 : 0≤Z := tsum_nonneg (fun n=>rpow_nonneg (Nat.cast_nonneg _) _)
  have summ : Summable a := summable_nat_rpow.mpr (by norm_num)
  have finite (S : Finset ℕ) : (∑ x∈S,a x)≤Z := summ.sum_le_tsum _ (fun n _=>rpow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨Z^3,by positivity,?_⟩
  intro R rp P scope
  let D := P.image Prod.fst
  let E := P.image (fun x=>x.2.1)
  let G := P.image (fun x=>x.2.2)
  let Q := D×ˢ(E×ˢG)
  let f (x : ℕ×ℕ×ℕ) := a x.1*a x.2.1*a x.2.2
  have sub : P⊆Q := fun z h=>mem_product.mpr ⟨mem_image_of_mem _ h,mem_product.mpr ⟨mem_image_of_mem _ h,mem_image_of_mem _ h⟩⟩
  have total : (∑ x∈P,f x)≤Z^3 := by
    apply (sum_le_sum_of_subset_of_nonneg sub (fun z _ _=>by dsimp [f,a];positivity)).trans
    have form : (∑ x∈Q,f x)=(∑ x∈D,a x)*(∑ x∈E,a x)*(∑ x∈G,a x) := by
      dsimp only [Q,f];simp only [sum_product,←mul_sum];simp only [←sum_mul,←mul_sum]
    rw [form,pow_succ,pow_two]
    exact mul_le_mul (mul_le_mul (finite D) (finite E) (sum_nonneg (fun n _=>rpow_nonneg (Nat.cast_nonneg _) _)) z0)
      (finite G) (sum_nonneg (fun n _=>rpow_nonneg (Nat.cast_nonneg _) _)) (mul_nonneg z0 z0)
  apply (le_div_iff₀ (sqrt_pos.mpr rp)).mpr
  rw [sum_mul]
  apply (sum_le_sum (g:=f) (fun x hx=>?_)).trans total
  obtain ⟨dp,ep,gp,h⟩ := scope x hx
  let b := (x.1:ℝ)*x.2.1*x.2.2
  have bp : 0<b := by dsimp [b];positivity
  change b^(-2:ℝ)*sqrt R≤f x
  apply (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (rpow_nonneg bp.le _)).trans_eq
  rw [sqrt_eq_rpow,←rpow_add bp,show (-2:ℝ)+1/2= -(3/2) by norm_num]
  dsimp only [b,a,f]
  rw [mul_rpow (by positivity : 0≤(x.1:ℝ)*x.2.1) (Nat.cast_nonneg x.2.2),mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

theorem hurwitz_sieve_density_tail :
    ∃ C : ℝ,0≤C ∧ ∀ (H K J L : ℕ) {R : ℝ},0<R →
    ∀ (S : Finset (((ℕ×ℕ)×(ℕ×ℕ))×(ℕ×ℕ))),
    (∀ z∈S,
      0<z.1.1.1 ∧ z.1.1.1≤H ∧ 0<z.1.1.2 ∧ z.1.1.2≤K ∧
      0<z.1.2.1 ∧ z.1.2.1≤J ∧ 0<z.1.2.2 ∧ z.1.2.2≤L ∧
      z.2.1∣z.1.1.1 ∧ z.2.1∣z.1.1.2 ∧ z.2.2∣z.1.2.1 ∧ z.2.2∣z.1.2.2 ∧
      R≤(z.2.1:ℝ)*z.2.2*Nat.gcd (z.1.1.2/z.2.1) (z.1.2.2/z.2.2)) →
    (S.card:ℝ)≤(H:ℝ)*K*J*L*(C/sqrt R) := by
  obtain ⟨C,c0,tail⟩ := hurwitz_divisor_product_tail
  refine ⟨C,c0,?_⟩
  intro H K J L R rp S scope
  let g (z : ((ℕ×ℕ)×(ℕ×ℕ))×(ℕ×ℕ)) := Nat.gcd (z.1.1.2/z.2.1) (z.1.2.2/z.2.2)
  let f (z : ((ℕ×ℕ)×(ℕ×ℕ))×(ℕ×ℕ)) := (z.2.1,z.2.2,g z)
  let P := S.image f
  let V := (H:ℝ)*K*J*L
  have props (a : _) (ha : a∈P) : 0<a.1 ∧ 0<a.2.1 ∧ 0<a.2.2 ∧ R≤(a.1:ℝ)*a.2.1*a.2.2 := by
    obtain ⟨z,h,rfl⟩ := mem_image.mp ha
    obtain ⟨_,_,k,_,_,_,l,_,_,dk,_,el,t⟩ := scope z h
    have d := Nat.pos_of_dvd_of_pos dk k
    exact ⟨d,Nat.pos_of_dvd_of_pos el l,Nat.gcd_pos_of_pos_left _ (Nat.div_pos (Nat.le_of_dvd k dk) d),t⟩
  have row (a : _) (ha : a∈P) : ((S.filter (fun z=>f z=a)).card:ℝ)≤V*((a.1:ℝ)*a.2.1*a.2.2)^(-2:ℝ) := by
    let Z := S.filter (fun z=>f z=a)
    let I (n D : ℕ) := (Ioc 0 n).filter (fun x=>D∣x)
    let Q := (I H a.1 ×ˢ I K (a.1*a.2.2))×ˢ(I J a.2.1 ×ˢ I L (a.2.1*a.2.2))
    obtain ⟨d,e,v,_⟩ := props a ha
    have eqs {z : _} (h : z∈Z) : z.2.1=a.1 ∧ z.2.2=a.2.1 ∧ g z=a.2.2 := by
      have q := (mem_filter.mp h).2
      exact ⟨congrArg Prod.fst q,congrArg (fun b : ℕ×ℕ×ℕ=>b.2.1) q,congrArg (fun b : ℕ×ℕ×ℕ=>b.2.2) q⟩
    have full {D G k : ℕ} (dv : D∣k) (gv : G∣k/D) : D*G∣k := by
      obtain ⟨x,hx⟩ := gv
      exact ⟨x,by rw [Nat.mul_assoc,←hx,Nat.mul_div_cancel' dv]⟩
    have maps (z : _) (hz : z∈Z) : z.1∈Q := by
      obtain ⟨h,h',k,k',j,j',l,l',dh,dk,ej,el,_⟩ := scope z (mem_filter.mp hz).1
      obtain ⟨u,w,b⟩ := eqs hz
      dsimp only [Q,I];rw [←u,←w,←b]
      exact mem_product.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,h'⟩,dh⟩,
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨k,k'⟩,full dk (Nat.gcd_dvd_left ..)⟩⟩,
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨j,j'⟩,ej⟩,
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,l'⟩,full el (Nat.gcd_dvd_right ..)⟩⟩⟩
    have inj : Set.InjOn Prod.fst Z := fun x hx y hy xy =>
      Prod.ext xy (Prod.ext ((eqs hx).1.trans (eqs hy).1.symm) ((eqs hx).2.1.trans (eqs hy).2.1.symm))
    have bd : (Z.card:ℝ)≤(Q.card:ℝ) := by exact_mod_cast card_le_card_of_injOn Prod.fst maps inj
    apply bd.trans
    dsimp only [Q]
    simp only [card_product,Nat.cast_mul]
    have one (n D : ℕ) (dp : 0<D) : ((I n D).card:ℝ)≤n/(D:ℝ) := mult_card n D dp
    apply (mul_le_mul (mul_le_mul (one H _ d) (one K _ (Nat.mul_pos d v)) (Nat.cast_nonneg _) (by positivity))
      (mul_le_mul (one J _ e) (one L _ (Nat.mul_pos e v)) (Nat.cast_nonneg _) (by positivity)) (by positivity) (by positivity)).trans_eq
    have tr : ((a.1:ℝ)*a.2.1*a.2.2)^(-2:ℝ)=(((a.1:ℝ)*a.2.1*a.2.2)^2)⁻¹ := by
      rw [rpow_neg (by positivity)];norm_num
    dsimp [V];rw [tr];push_cast;ring
  have c := sum_fiberwise_of_maps_to (t:=P) (fun z hz=>mem_image_of_mem f hz) (fun _=>(1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at c
  rw [←c]
  apply (sum_le_sum row).trans
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (tail rp P props) (by dsimp [V];positivity)

end YoungWu
end

-- SieveBoxCost
section
open Finset Real
open scoped Classical
namespace YoungWu

def hurwitzSieveCommon (k l : ℕ) (v : ℕ×ℕ) := Nat.gcd (k/v.1) (l/v.2)
def hurwitzSieveDivisor (k l : ℕ) (v : ℕ×ℕ) := v.1*v.2*hurwitzSieveCommon k l v

noncomputable def hurwitzSieveBoxCost (p k l X Y R : ℕ) (A B : ℝ) :=
  ∑ v∈k.divisors×ˢl.divisors,if hurwitzSieveDivisor k l v≤R then
    1+A*((hurwitzSieveDivisor k l v:ℕ):ℝ)⁻¹+B*hurwitzSieveCommon k l v
    else ((X/v.1:ℕ):ℝ)*(Y/v.2:ℕ)/p

noncomputable def hurwitzDistinctDensityKernel (p k l : ℕ) (s : Bool) (h j : ℕ) :=
  hurwitzDistinctLinearWeight (R:=ℝ) p k l s (fun _ _=>1) h j-1/p

private theorem scaled_kernel {p k l d e : ℕ} [Fact p.Prime] (s : Bool) (x X y Y : ℕ) :
    (∑ h∈Ioc (x/d) (X/d),∑ j∈Ioc (y/e) (Y/e),hurwitzDistinctDensityKernel p k l s (d*h) (e*j))=
    ((hurwitzSievedPrefix p k l d e s x X y Y).card:ℝ)-((X/d-x/d:ℕ):ℝ)*(Y/e-y/e:ℕ)/p := by
  let T := Ioc (x/d) (X/d) ×ˢ Ioc (y/e) (Y/e)
  rw [←sum_product (f:=fun z : ℕ×ℕ=>hurwitzDistinctDensityKernel p k l s (d*z.1) (e*z.2))]
  simp only [hurwitzDistinctDensityKernel,sum_sub_distrib,hurwitzDistinctLinearWeight,←sum_filter,sum_const,
    nsmul_eq_mul,mul_one,hurwitzSievedPrefix,card_product,Nat.cast_mul,Nat.card_Ioc]
  ring

theorem hurwitz_sieve_box_prefix (p k l X Y R : ℕ) [Fact p.Prime]
    (kp : 0<k) (lp : 0<l) (uk : ¬p∣k) (ul : ¬p∣l) (cap : X*l+Y*k≤p*R)
    {A B : ℝ} (a : ((l:ℝ)*X+k*Y)/p≤A) (b : 2*min ((X:ℝ)/k) ((Y:ℝ)/l)≤B)
    (s : Bool) {x X' y Y' : ℕ} (xx : x≤X') (xX : X'≤X) (yy : y≤Y') (yY : Y'≤Y) :
    |∑ h∈(Ioc x X').filter (fun h=>h.Coprime k),∑ j∈(Ioc y Y').filter (fun j=>j.Coprime l),
      hurwitzDistinctDensityKernel p k l s h j|≤hurwitzSieveBoxCost p k l X Y R A B := by
  rw [hurwitz_primitive_rectangle_moebius kp lp,hurwitzSieveBoxCost,sum_product]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum;intro d hd
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum;intro e he
  have dk := (Nat.mem_divisors.mp hd).1;have el := (Nat.mem_divisors.mp he).1
  have dp := Nat.pos_of_mem_divisors hd;have ep := Nat.pos_of_mem_divisors he
  have mu (n : ℕ) : |(ArithmeticFunction.moebius n:ℝ)|≤1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n)
  rw [scaled_kernel s,abs_mul,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_mul (mu d) (mu e) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))).trans
  let g := Nat.gcd (k/d) (l/e)
  let D := d*e*g
  change |_ - _|≤ if D≤R then 1+A*(D:ℝ)⁻¹+B*g else _
  split_ifs with small
  · have z := hurwitz_sieved_prefix_estimate kp lp uk ul dk el s xx yy
    apply z.trans
    have ineq : ((l:ℝ)*X'+k*Y')/p≤A := (div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr xX) (Nat.cast_nonneg l))
       (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr yY) (Nat.cast_nonneg k))) (Nat.cast_nonneg p)).trans a
    have u := mul_le_mul_of_nonneg_right ineq (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) D))
    have v := min_le_min (div_le_div_of_nonneg_right (Nat.cast_le.mpr xX) (Nat.cast_nonneg (α:=ℝ) k))
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr yY) (Nat.cast_nonneg (α:=ℝ) l))
    have w := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ)≤2)).trans b) (Nat.cast_nonneg (α:=ℝ) g)
    have eq : ((l:ℝ)*X'+k*Y')/((p:ℝ)*d*e*g)=(((l:ℝ)*X'+k*Y')/p)*(D:ℝ)⁻¹ := by dsimp [D];push_cast;ring
    rw [show Nat.gcd (k/d) (l/e)=g from rfl,eq]
    linarith only [u,w]
  · have empty : hurwitzSievedPrefix p k l d e s x X' y Y'=∅ := by
      apply eq_empty_iff_forall_notMem.mpr;intro z hz
      obtain ⟨m,ne,eq⟩ := mem_filter.mp hz
      obtain ⟨h,j⟩ := mem_product.mp m
      have bound {t a b n : ℕ} (tp : 0<t) (m : n∈Ioc (a/t) (b/t)) :
          0<t*n ∧ t*n≤b := ⟨Nat.mul_pos tp (Nat.zero_lt_of_lt (mem_Ioc.mp m).1),
            Nat.mul_comm t n ▸ (Nat.le_div_iff_mul_le tp).mp (mem_Ioc.mp m).2⟩
      obtain ⟨hp,hX⟩ := bound dp h;obtain ⟨jp,jY⟩ := bound ep j
      have orig := hurwitz_moebius_collision_cap hp kp jp lp uk ul (dvd_mul_right ..) dk (dvd_mul_right ..) el ne s eq
      have r := (orig.trans (Nat.add_le_add (Nat.mul_le_mul_right l (hX.trans xX)) (Nat.mul_le_mul_right k (jY.trans yY)))).trans cap
      exact small (Nat.le_of_mul_le_mul_left r (Fact.out : p.Prime).pos)
    rw [empty,card_empty,Nat.cast_zero,zero_sub,abs_neg,abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
    exact mul_le_mul (Nat.cast_le.mpr ((Nat.sub_le ..).trans (Nat.div_le_div_right xX)))
      (Nat.cast_le.mpr ((Nat.sub_le ..).trans (Nat.div_le_div_right yY))) (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end YoungWu
end

-- SieveBoundaryMean
section
open Finset Real
open scoped Classical
namespace YoungWu

open private mult_card from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part022SignedRayDecay

theorem hurwitz_divisor_inverse_mean :
    ∃ C : ℝ,0≤C ∧ ∀ (K L : ℕ) (S : Finset ((ℕ×ℕ)×(ℕ×ℕ))),
    (∀ z∈S,0<z.1.1 ∧ z.1.1≤K ∧ 0<z.1.2 ∧ z.1.2≤L ∧ z.2.1∣z.1.1 ∧ z.2.2∣z.1.2) →
    (∑ z∈S,((z.2.1:ℝ)*z.2.2*Nat.gcd (z.1.1/z.2.1) (z.1.2/z.2.2))⁻¹)≤C*((K:ℝ)*L) := by
  let w (n : ℕ) := (n:ℝ)^(-2:ℝ)
  let B := ∑' n : ℕ,w n
  have b0 : 0≤B := tsum_nonneg (fun n=>rpow_nonneg (Nat.cast_nonneg _) _)
  have summ : Summable w := summable_nat_rpow.mpr (by norm_num)
  have zeta (T : Finset ℕ) : (∑ n∈T,w n)≤B := summ.sum_le_tsum _ (fun n _=>rpow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨B^2,sq_nonneg _,?_⟩
  intro K L S scope
  let P := Icc 1 K ×ˢ Icc 1 L
  have into (z : _) (h : z∈S) : z.2∈P := by
    obtain ⟨k,kl,l,ll,dk,el⟩ := scope z h
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos dk k,(Nat.le_of_dvd k dk).trans kl⟩,
      mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos el l,(Nat.le_of_dvd l el).trans ll⟩⟩
  let F (z : (ℕ×ℕ)×(ℕ×ℕ)) := ((z.2.1:ℝ)*z.2.2*Nat.gcd (z.1.1/z.2.1) (z.1.2/z.2.2))⁻¹
  have row (v : ℕ×ℕ) (hv : v∈P) : (∑ z∈S.filter (fun z=>z.2=v),F z)≤(K:ℝ)*L*(w v.1*w v.2) := by
    let T := S.filter (fun z=>z.2=v)
    let I (k d : ℕ) := (Ioc 0 k).filter (fun x=>d∣x)
    obtain ⟨a,b⟩ := mem_product.mp hv
    have dp : 0<v.1 := (mem_Icc.mp a).1
    have ep : 0<v.2 := (mem_Icc.mp b).1
    have maps (z : _) (hz : z∈T) : z.1∈I K v.1 ×ˢ I L v.2 := by
      obtain ⟨m,q⟩ := mem_filter.mp hz
      obtain ⟨k,kl,l,ll,dk,el⟩ := scope z m
      rw [←q]
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨k,kl⟩,dk⟩,mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,ll⟩,el⟩⟩
    have inj : Set.InjOn (Prod.fst : (ℕ×ℕ)×(ℕ×ℕ)→ℕ×ℕ) T := fun x hx y hy e=>
      Prod.ext e ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    have u := card_le_card_of_injOn Prod.fst maps inj;rw [card_product] at u
    have c : (T.card:ℝ)≤((I K v.1).card:ℝ)*(I L v.2).card := by exact_mod_cast u
    have cb := c.trans (mul_le_mul (mult_card K _ dp) (mult_card L _ ep) (Nat.cast_nonneg _) (by positivity))
    change (∑ z∈T,F z)≤_
    apply (sum_le_sum (g:=fun _=>((v.1:ℝ)*v.2)⁻¹) (fun z hz=>?_)).trans
    · rw [sum_const,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right cb (by positivity)).trans_eq
      have wt (n : ℕ) : w n=((n:ℝ)^2)⁻¹ := by dsimp only [w];rw [rpow_neg (Nat.cast_nonneg _)];norm_num
      rw [wt,wt];ring
    · obtain ⟨m,eq⟩ := mem_filter.mp hz
      obtain ⟨k,_,_,_,dk,_⟩ := scope z m
      have c1 : (1:ℝ)≤Nat.gcd (z.1.1/z.2.1) (z.1.2/z.2.2) := by
        exact_mod_cast Nat.gcd_pos_of_pos_left (z.1.2/z.2.2) (Nat.div_pos (Nat.le_of_dvd k dk) (Nat.pos_of_dvd_of_pos dk k))
      dsimp only [F]
      rw [eq] at c1 ⊢
      apply inv_anti₀ (by positivity)
      exact le_mul_of_one_le_right (by positivity) c1
  change (∑ z∈S,F z)≤_
  rw [←sum_fiberwise_of_maps_to (t:=P) into F]
  apply (sum_le_sum row).trans
  rw [←mul_sum]
  dsimp only [P]
  simp only [sum_product,←mul_sum,←sum_mul]
  rw [mul_comm (B^2),pow_two]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul (zeta _) (zeta _) (sum_nonneg (fun _ _=>rpow_nonneg (Nat.cast_nonneg _) _)) b0

theorem hurwitz_truncated_sieve_boundary_mean :
    ∃ C : ℝ,0≤C ∧ ∀ (K L R : ℕ) (S : Finset ((ℕ×ℕ)×(ℕ×ℕ))),
    (∀ z∈S,0<z.1.1 ∧ z.1.1≤K ∧ 0<z.1.2 ∧ z.1.2≤L ∧ z.2.1∣z.1.1 ∧ z.2.2∣z.1.2 ∧
      z.2.1*z.2.2*Nat.gcd (z.1.1/z.2.1) (z.1.2/z.2.2)≤R) →
    ∀ {A B : ℝ},0≤A → 0≤B →
    (∑ z∈S,let g := Nat.gcd (z.1.1/z.2.1) (z.1.2/z.2.2);
            1+A*((z.2.1:ℝ)*z.2.2*g)⁻¹+g*B) ≤
        (K:ℝ)*L*((1+B)*(1+log R)^3+C*A) := by
  obtain ⟨C,c0,cinv⟩ := hurwitz_divisor_inverse_mean
  refine ⟨C,c0,?_⟩;intro K L R S scope A B a0 b0
  let g (z : (ℕ×ℕ)×(ℕ×ℕ)) := (Nat.gcd (z.1.1/z.2.1) (z.1.2/z.2.2):ℝ)
  let invw (z : (ℕ×ℕ)×(ℕ×ℕ)) := ((z.2.1:ℝ)*z.2.2*g z)⁻¹
  have d := hurwitz_truncated_divisor_gcd_budget K L R S scope
  have i := cinv K L S (fun z hz=>by obtain ⟨k,kl,l,ll,h,e,_⟩ := scope z hz;exact ⟨k,kl,l,ll,h,e⟩)
  change (∑z∈S,g z)≤_ at d;change (∑z∈S,invw z)≤_ at i
  have all_one : (∑ _z∈S,(1:ℝ))≤∑ z∈S,g z := by
    apply sum_le_sum;intro z hz
    obtain ⟨k,_,_,_,dk,_,_⟩ := scope z hz
    dsimp only [g]
    exact_mod_cast Nat.gcd_pos_of_pos_left (z.1.2/z.2.2) (Nat.div_pos (Nat.le_of_dvd k dk) (Nat.pos_of_dvd_of_pos dk k))
  change (∑z∈S,(1+A*invw z+g z*B))≤_
  simp only [sum_add_distrib,←mul_sum,←sum_mul]
  nlinarith only [all_one.trans d,mul_le_mul_of_nonneg_left i a0,mul_le_mul_of_nonneg_right d b0]

end YoungWu
end

-- SieveBoxMean
section
open Finset Real
open scoped Classical
namespace YoungWu

private theorem large_multiplicity :
    ∃ C : ℝ,0≤C ∧ ∀ (H K J L : ℕ) {R : ℝ},0<R → ∀ (S : Finset ((ℕ×ℕ)×(ℕ×ℕ))),
    (∀ z∈S,0<z.1.1 ∧ z.1.1≤K ∧ 0<z.1.2 ∧ z.1.2≤L ∧ z.2.1∣z.1.1 ∧ z.2.2∣z.1.2 ∧
      R≤(hurwitzSieveDivisor z.1.1 z.1.2 z.2:ℝ)) →
    (∑ z∈S,((H/z.2.1:ℕ):ℝ)*(J/z.2.2:ℕ))≤(H:ℝ)*K*J*L*(C/sqrt R) := by
  obtain ⟨C,c0,tail⟩ := hurwitz_sieve_density_tail
  refine ⟨C,c0,?_⟩;intro H K J L R rp S scope
  let D := Ioc 0 H ×ˢ Ioc 0 J
  let use_ (q : ((ℕ×ℕ)×(ℕ×ℕ))×(ℕ×ℕ)) := q.1.2.1∣q.2.1 ∧ q.1.2.2∣q.2.2
  let U := (S×ˢD).filter use_
  let f (q : ((ℕ×ℕ)×(ℕ×ℕ))×(ℕ×ℕ)) := (((q.2.1,q.1.1.1),(q.2.2,q.1.1.2)),q.1.2)
  have inj : Function.Injective f := by rintro ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨h,j⟩⟩ ⟨⟨⟨u,v⟩,⟨i,l⟩⟩,⟨r,s⟩⟩ eq;simp [f] at eq ⊢;tauto
  have bound := tail H K J L rp (U.image f) (fun z hz=>by
    obtain ⟨q,h,rfl⟩ := mem_image.mp hz
    obtain ⟨m,dh,ej⟩ := mem_filter.mp h
    obtain ⟨b,a⟩ := mem_product.mp m
    obtain ⟨hh,j⟩ := mem_product.mp a
    obtain ⟨k,kl,l,ll,dk,el,R'⟩ := scope q.1 b
    refine ⟨(mem_Ioc.mp hh).1,(mem_Ioc.mp hh).2,k,kl,(mem_Ioc.mp j).1,(mem_Ioc.mp j).2,l,ll,dh,dk,ej,el,?_⟩
    simpa only [f,hurwitzSieveDivisor,hurwitzSieveCommon,Nat.cast_mul] using R')
  rw [card_image_of_injective _ inj] at bound
  have nc (n t : ℕ) (tp : 0<t) : ((Ioc 0 n).filter (fun x=>t∣x)).card=n/t := by
    have h := hurwitz_divisor_window tp 0 n (fun _=>(1:ℕ))
    simpa only [sum_const,smul_eq_mul,mul_one,Nat.zero_div,Nat.card_Ioc,Nat.sub_zero] using h
  have cells (z : _) (hz : z∈S) : (∑ a∈D,if use_ (z,a) then (1:ℕ) else 0)=(H/z.2.1)*(J/z.2.2) := by
    obtain ⟨k,_,l,_,dk,el,_⟩ := scope z hz
    have id : D.filter (fun a=>use_ (z,a)) = ((Ioc 0 H).filter (fun h=>z.2.1∣h))×ˢ((Ioc 0 J).filter (fun j=>z.2.2∣j)) := by
      ext v;simp only [D,use_,mem_filter,mem_product];tauto
    rw [←sum_filter,id,sum_const,smul_eq_mul,mul_one,card_product,nc _ _ (Nat.pos_of_dvd_of_pos dk k),nc _ _ (Nat.pos_of_dvd_of_pos el l)]
  have count : U.card=∑ z∈S,(H/z.2.1)*(J/z.2.2) := by
    calc
      _=∑ a∈S×ˢD,if use_ a then (1:ℕ) else 0 := by rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
      _=_ := by rw [sum_product];exact sum_congr rfl cells
  rw [count,Nat.cast_sum] at bound
  simpa only [Nat.cast_mul] using bound

theorem hurwitz_sieve_box_mean :
    ∃ C : ℝ,0≤C ∧ ∀ (p H K J L R : ℕ),0<R → ∀ (S : Finset (ℕ×ℕ)), S⊆Ioc 0 K ×ˢ Ioc 0 L →
    ∀ {A B : ℝ},0≤A → 0≤B →
    (∑ z∈S,hurwitzSieveBoxCost p z.1 z.2 H J R A B)≤
      (K:ℝ)*L*((1+B)*(1+log R)^3+C*A)+((H:ℝ)*K*J*L/p)*(C/sqrt R) := by
  obtain ⟨C,c0,cm⟩ := hurwitz_truncated_sieve_boundary_mean
  obtain ⟨D,d0,dm⟩ := large_multiplicity
  refine ⟨max C D,le_max_of_le_left c0,?_⟩
  intro p H K J L R rp S sub A B a0 b0
  let Z := (S×ˢ(Icc 1 K ×ˢ Icc 1 L)).filter (fun z=>z.2.1∣z.1.1 ∧ z.2.2∣z.1.2)
  let low (z : (ℕ×ℕ)×(ℕ×ℕ)) := hurwitzSieveDivisor z.1.1 z.1.2 z.2≤R
  let F (z : (ℕ×ℕ)×(ℕ×ℕ)) := (1+A*((hurwitzSieveDivisor z.1.1 z.1.2 z.2:ℕ):ℝ)⁻¹+B*hurwitzSieveCommon z.1.1 z.1.2 z.2)
  let G (z : (ℕ×ℕ)×(ℕ×ℕ)) := ((H/z.2.1:ℕ):ℝ)*(J/z.2.2:ℕ)
  have into {z : _} (m : z∈Z) : 0<z.1.1 ∧ z.1.1≤K ∧ 0<z.1.2 ∧ z.1.2≤L ∧ z.2.1∣z.1.1 ∧ z.2.2∣z.1.2 := by
    obtain ⟨m,dk,el⟩ := mem_filter.mp m
    obtain ⟨a,b⟩ := mem_product.mp (sub (mem_product.mp m).1)
    exact ⟨(mem_Ioc.mp a).1,(mem_Ioc.mp a).2,(mem_Ioc.mp b).1,(mem_Ioc.mp b).2,dk,el⟩
  have fiber (k : ℕ×ℕ) (h : k∈S) : ((Icc 1 K ×ˢ Icc 1 L).filter (fun v=>v.1∣k.1 ∧ v.2∣k.2))=k.1.divisors×ˢk.2.divisors := by
    obtain ⟨a,b⟩ := mem_product.mp (sub h)
    obtain ⟨u,v⟩ := mem_Ioc.mp a;obtain ⟨t,w⟩ := mem_Ioc.mp b
    ext z;simp only [mem_filter,mem_product,mem_Icc,Nat.mem_divisors]
    exact ⟨fun ⟨_,h,j⟩=>⟨⟨h,u.ne'⟩,j,t.ne'⟩,fun ⟨⟨h,_⟩,j,_⟩=>⟨⟨⟨Nat.pos_of_dvd_of_pos h u,(Nat.le_of_dvd u h).trans v⟩,
      Nat.pos_of_dvd_of_pos j t,(Nat.le_of_dvd t j).trans w⟩,h,j⟩⟩
  have split : (∑ k∈S,hurwitzSieveBoxCost p k.1 k.2 H J R A B)=
      (∑ z∈Z.filter low,F z)+(∑ z∈Z.filter (fun z=>¬low z),G z)/p := by
    let f (z : (ℕ×ℕ)×(ℕ×ℕ)) := if low z then F z else G z/p
    have expand : (∑z∈Z,f z)=∑k∈S,hurwitzSieveBoxCost p k.1 k.2 H J R A B := by
      dsimp only [Z];rw [sum_filter,sum_product];apply sum_congr rfl;intro k hk
      rw [←sum_filter,fiber k hk];rfl
    rw [←expand,sum_div]
    rw [←sum_filter_add_sum_filter_not Z low f]
    congr 1
    · exact sum_congr rfl (fun z hz=>ite_eq_left (mem_filter.mp hz).2)
    · exact sum_congr rfl (fun z hz=>ite_eq_right (mem_filter.mp hz).2)
  have L1 := cm K L R (Z.filter low) (fun z hz=>by
    obtain ⟨m,h⟩ := mem_filter.mp hz;obtain ⟨k,kl,l,ll,dk,el⟩ := into m;exact ⟨k,kl,l,ll,dk,el,h⟩) a0 b0
  have E1 : (∑z∈Z.filter low,F z)≤(K:ℝ)*L*((1+B)*(1+log R)^3+C*A) := by
    simpa only [F,hurwitzSieveDivisor,hurwitzSieveCommon,Nat.cast_mul,mul_comm B] using L1
  have E2 := dm H K J L (Nat.cast_pos.mpr rp) (Z.filter (fun z=>¬low z)) (fun z hz=>by
    obtain ⟨m,h⟩ := mem_filter.mp hz;obtain ⟨k,kl,l,ll,dk,el⟩ := into m;refine ⟨k,kl,l,ll,dk,el,?_⟩
    exact_mod_cast (le_of_not_ge h))
  have g2 : (∑z∈Z.filter (fun z=>¬low z),G z)/p≤((H:ℝ)*K*J*L/p)*(D/sqrt R) := by
    exact (div_le_div_of_nonneg_right E2 (Nat.cast_nonneg p)).trans_eq (by ring)
  rw [split]
  apply (add_le_add E1 g2).trans
  gcongr
  · exact le_max_left _ _
  · exact le_max_right _ _

end YoungWu
end

-- SieveWeightedBox
section
open Finset Real
open scoped Classical
namespace YoungWu

noncomputable def hurwitzDistinctPrimitiveBox (p k l : ℕ) (s : Bool) (x X y Y : ℕ) (f g : ℕ→ℂ) :=
    ∑ h∈(Ioc x X).filter (fun h=>h.Coprime k),∑ j∈(Ioc y Y).filter (fun j=>j.Coprime l),
    (f h*g j)*(hurwitzDistinctDensityKernel p k l s h j:ℂ)

private theorem unmask {B : Type*} [AddCommMonoid B] (k l x X y Y : ℕ) (f : ℕ→ℕ→B) :
    (∑ h∈Ioc x X,∑ j∈Ioc y Y,if h.Coprime k ∧ j.Coprime l then f h j else 0)=
    ∑ h∈(Ioc x X).filter (fun h=>h.Coprime k),∑ j∈(Ioc y Y).filter (fun j=>j.Coprime l),f h j := by
  rw [sum_filter];apply sum_congr rfl;intro h _
  by_cases m : h.Coprime k
  · rw [ite_eq_left m,sum_filter]
    apply sum_congr rfl;intro j _
    by_cases n : j.Coprime l
    · rw [ite_eq_left ⟨m,n⟩,ite_eq_left n]
    · rw [ite_eq_right (fun e : h.Coprime k ∧ j.Coprime l=>n e.2),ite_eq_right n]
  · simp [m]

private theorem cost_nonneg (p k l X Y R : ℕ) {A B : ℝ} (a : 0≤A) (b : 0≤B) :
    0≤hurwitzSieveBoxCost p k l X Y R A B := by
  apply sum_nonneg;intro v _;split <;> positivity

theorem hurwitz_distinct_primitive_weighted_variable_box :
    ∃ C : ℝ,0≤C ∧ ∀ (p H K J L R : ℕ) [Fact p.Prime],0<R → H*L+J*K≤p*R →
    ∀ (S : Finset (ℕ×ℕ)),S⊆Ioc 0 K ×ˢ Ioc 0 L →
    ∀ {A B : ℝ},0≤A → 0≤B →
    (∀ v∈S,¬p∣v.1 ∧ ¬p∣v.2 ∧ ((v.2:ℝ)*H+v.1*J)/p≤A ∧ 2*min ((H:ℝ)/v.1) ((J:ℝ)/v.2)≤B) →
    ∀ (s : Bool) (x X y Y : ℕ→ℕ) (f g : ℕ→ℕ→ℂ) {E F : ℝ},0≤E → 0≤F →
    (∀ v∈S,X v.1≤H ∧ Y v.2≤J ∧ hurwitzWindowVariation (x v.1) (X v.1) (f v.1)≤E ∧ hurwitzWindowVariation (y v.2) (Y v.2) (g v.2)≤F) →
    (∑ v∈S,‖hurwitzDistinctPrimitiveBox p v.1 v.2 s (x v.1) (X v.1) (y v.2) (Y v.2) (f v.1) (g v.2)‖)≤
      ((K:ℝ)*L*((1+B)*(1+log R)^3+C*A)+((H:ℝ)*K*J*L/p)*(C/sqrt R))*E*F := by
  obtain ⟨C,c0,mean⟩ := hurwitz_sieve_box_mean
  refine ⟨C,c0,?_⟩
  intro p H K J L R _ rp cap S sub A B a b scope s x X y Y f g E F e0 f0 var
  let cost (v : ℕ×ℕ) := hurwitzSieveBoxCost p v.1 v.2 H J R A B
  have one (v : _) (hv : v∈S) : ‖hurwitzDistinctPrimitiveBox p v.1 v.2 s (x v.1) (X v.1) (y v.2) (Y v.2) (f v.1) (g v.2)‖≤cost v*E*F := by
    let ker (h j : ℕ) : ℂ := if h.Coprime v.1 ∧ j.Coprime v.2 then (hurwitzDistinctDensityKernel p v.1 v.2 s h j:ℂ) else 0
    obtain ⟨m,n⟩ := mem_product.mp (sub hv)
    obtain ⟨k,kl⟩ := mem_Ioc.mp m;obtain ⟨l,ll⟩ := mem_Ioc.mp n
    obtain ⟨uk,ul,ca,cb⟩ := scope v hv
    obtain ⟨bx,by_,vr⟩ := var v hv
    have c0 : 0≤cost v := cost_nonneg p v.1 v.2 H J R a b
    have row := hurwitz_rectangle_abel (x v.1) (X v.1) (y v.2) (Y v.2) (f v.1) (g v.2) ker c0 (fun X' hx Y' hy=>by
      have u := mem_Ioc.mp hx;have w := mem_Ioc.mp hy
      have z := hurwitz_sieve_box_prefix p v.1 v.2 H J R k l uk ul
        ((Nat.add_le_add (Nat.mul_le_mul_left H ll) (Nat.mul_le_mul_left J kl)).trans cap)
        ca cb s u.1.le (u.2.trans bx) w.1.le (w.2.trans by_)
      dsimp only [ker];rw [unmask]
      simpa only [←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] using z)
    have id : (∑h∈Ioc (x v.1) (X v.1),∑ j∈Ioc (y v.2) (Y v.2),(f v.1 h*g v.2 j)*ker h j)=
        hurwitzDistinctPrimitiveBox p v.1 v.2 s (x v.1) (X v.1) (y v.2) (Y v.2) (f v.1) (g v.2) := by
      dsimp only [ker,hurwitzDistinctPrimitiveBox]
      simp only [mul_ite,mul_zero]
      exact unmask ..
    rw [id] at row
    exact row.trans (mul_le_mul (mul_le_mul_of_nonneg_left vr.1 c0) vr.2 (hurwitz_window_variation_nonneg ..) (mul_nonneg c0 e0))
  apply (sum_le_sum one).trans
  rw [←sum_mul,←sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mean p H K J L R rp S sub a b) e0) f0

end YoungWu
end

-- AngularConvolution
section
open Finset Real
namespace YoungWu

noncomputable def hurwitzAngularBump (b x c : ℝ) := exp (-b*|x-c|)

private theorem uniform_bump {b : ℝ} (hb : 0<b) : ∃ B : ℝ,0≤B ∧ ∀ (S : Finset ℕ) (c : ℝ),
    (∑ i∈S,hurwitzAngularBump b i c)≤B := by
  let w (z : ℤ) := exp (-b*|(z:ℝ)|)
  have g := Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hb)
  have sw : Summable w := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [w,mul_comm,abs_of_nonneg] using g
  refine ⟨exp b*(∑' z,w z),mul_nonneg (exp_nonneg _) (tsum_nonneg fun _=>exp_nonneg _),fun S c=>?_⟩
  let f (i : ℕ) : ℤ := i-⌊c⌋
  have inj : Function.Injective f := by intro a d h;dsimp only [f] at h;omega
  have bd (i : ℕ) : hurwitzAngularBump b i c≤exp b*w (f i) := by
    have hd : |c-(⌊c⌋:ℝ)|≤1 := by rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le c))];linarith [Int.lt_floor_add_one c]
    have d : |(i:ℝ)-(⌊c⌋:ℝ)|≤|(i:ℝ)-c|+1 := (abs_sub_le _ c _).trans (add_le_add (le_refl _) hd)
    dsimp [hurwitzAngularBump,w,f];rw [←exp_add,exp_le_exp]
    push_cast;nlinarith only [mul_le_mul_of_nonneg_left d hb.le]
  have sm := sw.sum_le_tsum (S.image f) (fun i _=>exp_nonneg _)
  rw [sum_image inj.injOn] at sm
  exact (sum_le_sum (fun i _=>bd i)).trans (by rw [←mul_sum];exact mul_le_mul_of_nonneg_left sm (exp_nonneg _))

private def indices (v : ℕ×ℕ) : ℕ×ℕ := (v.1+v.2,v.1-v.2)

private theorem oriented_sum {S : Finset (ℕ×ℕ)} {N : ℕ} (hs : ∀ v∈S,v.2≤v.1 ∧ v.1≤N)
    (F G : ℕ→ℝ) (fp : ∀ i,0≤F i) (gp : ∀ i,0≤G i) :
    (∑ v∈S,F (v.1+v.2)*G (v.1-v.2))≤
      (∑ r∈range (2*N+1),F r)*(∑ t∈range (N+1),G t) := by
  classical
  let S' := S.image indices
  have inj : Set.InjOn indices S := by
    rintro ⟨i,j⟩ h ⟨k,l⟩ h' e
    obtain ⟨a,_⟩:=hs _ h
    obtain ⟨c,_⟩:=hs _ h'
    simp only [indices,Prod.mk.injEq] at e
    exact Prod.ext (by dsimp at *;omega) (by dsimp at *;omega)
  have sub : S'⊆range (2*N+1)×ˢrange (N+1) := by
    intro v hv;obtain ⟨z,hz,rfl⟩:=mem_image.mp hv
    obtain ⟨a,c⟩:=hs _ hz
    simp only [indices,mem_product,mem_range];omega
  have H := sum_le_sum_of_subset_of_nonneg (f:=fun v : ℕ×ℕ=>F v.1*G v.2) sub (fun v _ _=>mul_nonneg (fp _) (gp _))
  dsimp only [S'] at H;rw [sum_image inj,sum_product] at H
  simpa only [indices,←mul_sum,←sum_mul] using H

theorem hurwitz_angular_convolution {b : ℝ} (hb : 0<b) : ∃ C : ℝ,0≤C ∧
    ∀ (N : ℕ) (m : ℝ) (S : Finset (ℕ×ℕ)),(∀ v∈S,v.2≤v.1 ∧ v.1≤N) →
    let R (v : ℕ×ℕ) := hurwitzAngularBump b (v.1+v.2) m
    let t (v : ℕ×ℕ) : ℝ := (v.1-v.2:ℕ)
    (∑ v∈S,∑ w∈S,R v*R w*(hurwitzAngularBump b (t w) (t v)+
      hurwitzAngularBump b (t v) 0+hurwitzAngularBump b (t w) 0))≤C*(N+1) := by
  obtain ⟨B,b0,bound⟩:=uniform_bump hb
  refine ⟨3*B^3,by positivity,fun N m S hs=>?_⟩
  intro R t
  let F (i : ℕ) := hurwitzAngularBump b i m
  have rf (v : ℕ×ℕ) : R v=F (v.1+v.2) := by dsimp [R,F];norm_cast
  have rn (v : ℕ×ℕ) : 0≤R v := exp_nonneg _
  have fn (i : ℕ) : 0≤F i := exp_nonneg _
  have single (c : ℝ) : (∑ w∈S,R w*hurwitzAngularBump b (t w) c)≤B^2 := by
    simp_rw [rf]
    apply (oriented_sum hs F (fun i=>hurwitzAngularBump b i c) fn (fun i=>exp_nonneg _)).trans
    exact (mul_le_mul (bound _ m) (bound _ c) (sum_nonneg (fun _ _=>exp_nonneg _)) b0).trans_eq (pow_two B).symm
  have mass : (∑ w∈S,R w)≤B*(N+1) := by
    have o:=oriented_sum hs F (fun _=>1) fn (fun _=>zero_le_one)
    simp only [mul_one,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at o
    simp_rw [rf]
    exact o.trans (mul_le_mul_of_nonneg_right (bound _ m) (by positivity))
  have row (v : ℕ×ℕ) :
      (∑ w∈S,R v*R w*(hurwitzAngularBump b (t w) (t v)+hurwitzAngularBump b (t v) 0+hurwitzAngularBump b (t w) 0))≤
      R v*(2*B^2)+(R v*hurwitzAngularBump b (t v) 0)*(B*(N+1)) := by
    have eq (w : ℕ×ℕ) : R v*R w*(hurwitzAngularBump b (t w) (t v)+hurwitzAngularBump b (t v) 0+hurwitzAngularBump b (t w) 0)=
        R v*(R w*hurwitzAngularBump b (t w) (t v))+R v*(R w*hurwitzAngularBump b (t w) 0)+(R v*hurwitzAngularBump b (t v) 0)*R w := by ring
    simp_rw [eq,sum_add_distrib,←mul_sum]
    nlinarith only [mul_le_mul_of_nonneg_left (single (t v)) (rn v),
      mul_le_mul_of_nonneg_left (single 0) (rn v),mul_le_mul_of_nonneg_left mass (mul_nonneg (rn v) (show 0≤hurwitzAngularBump b (t v) 0 from exp_nonneg _))]
  apply (sum_le_sum (fun v _=>row v)).trans
  rw [sum_add_distrib,←sum_mul,←sum_mul]
  nlinarith only [mul_le_mul_of_nonneg_right mass (show 0≤2*B^2 by positivity),
    mul_le_mul_of_nonneg_right (single 0) (show 0≤B*((N:ℝ)+1) by positivity)]

end YoungWu
end

-- UnequalProductCount
section
open Real Finset
namespace YoungWu
open private common_residue_count from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part003SwitchedDivisorRectangle

theorem hurwitz_unequal_product_count {ε:ℝ} (ep:0<ε) :
    ∃ C:ℝ,0≤C ∧ ∀ (p V N:ℕ) [Fact p.Prime],V≤p → N≤p →
    ∀ (S T:Finset ℕ),S⊆Icc 1 V → T⊆Icc 1 N → ∀ c:ZMod p,
    ((((S×ˢT).filter (fun z=>(z.1:ZMod p)*z.2=c)).card:ℝ)≤
      C*(p:ℝ)^ε*(1+(V:ℝ)*N/p)) := by
  obtain ⟨C,cp,divs⟩:=QuarticEqualGapDivisors.card_divisors_le_rpow (show 0<ε/2 by linarith)
  refine ⟨C,cp.le,fun p V N _ vp np S T hS hT c=>?_⟩
  let A:=(S×ˢT).filter (fun z=>(z.1:ZMod p)*z.2=c)
  let B:=(Icc 1 (V*N)).filter (fun n:ℕ=>(n:ZMod p)=c)
  let f:ℕ×ℕ→ℕ:=fun z=>z.1*z.2
  have fB {z:ℕ×ℕ} (hz:z∈A):f z∈B:=by
    obtain ⟨st,eq⟩:=mem_filter.mp hz
    obtain ⟨s,t⟩:=mem_product.mp st
    obtain ⟨s0,sV⟩:=mem_Icc.mp (hS s)
    obtain ⟨t0,tN⟩:=mem_Icc.mp (hT t)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos s0 t0,Nat.mul_le_mul sV tN⟩,by simpa [f] using eq⟩
  have fiber (n:ℕ) (hn:n∈B) : (A.filter fun z=>f z=n).card≤n.divisors.card:=by
    have pos:=((mem_Icc.mp (mem_filter.mp hn).1).1 : 0<n)
    apply card_le_card_of_injOn Prod.fst
    · intro z hz;have eq: z.1*z.2=n:=(mem_filter.mp hz).2
      exact Nat.mem_divisors.mpr ⟨⟨z.2,eq.symm⟩,(by omega)⟩
    · rintro ⟨x,y⟩ hx ⟨x',y'⟩ hy eq
      change x=x' at eq;subst x'
      have ex:x*y=n:=(mem_filter.mp hx).2
      have ey:x*y'=n:=(mem_filter.mp hy).2
      have x0:0<x:=(mem_Icc.mp (hS (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1)).1
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left x0 (ex.trans ey.symm))
  have pp:=Nat.cast_pos (α:=ℝ).mpr (Fact.out:p.Prime).pos
  have single (n:ℕ) (hn:n∈B):((A.filter fun z=>f z=n).card:ℝ)≤C*(p:ℝ)^ε:=by
    obtain ⟨lo,hi⟩:=mem_Icc.mp (mem_filter.mp hn).1
    apply (Nat.cast_le.mpr (fiber n hn)).trans ((divs n (by omega)).trans _)
    apply mul_le_mul_of_nonneg_left _ cp.le
    have le:n≤p^2:=by rw [sq];exact hi.trans (Nat.mul_le_mul vp np)
    apply (rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast le : (n:ℝ)≤(p:ℝ)^2) (by linarith : 0≤ε/2)).trans_eq
    rw [←rpow_natCast_mul pp.le];congr 1;ring
  have nc:(B.card:ℝ)≤1+(V:ℝ)*N/p:=by
    have hi:=common_residue_count (p:=p) (V*N) c
    apply (Nat.cast_le.mpr hi).trans
    push_cast
    have div:((V*N/p:ℕ):ℝ)≤(V:ℝ)*N/p:=by
      rw [le_div_iff₀ pp];exact_mod_cast Nat.div_mul_le_self (V*N) p
    linarith only [div]
  change (A.card:ℝ)≤_
  rw [card_eq_sum_card_fiberwise (f:=f) (t:=B) (fun _ h=>fB h),Nat.cast_sum]
  apply (sum_le_sum single).trans
  rw [sum_const,nsmul_eq_mul,mul_comm];exact mul_le_mul_of_nonneg_left nc (by positivity)

end YoungWu
end

-- UnequalSpectrum
section
open Real Finset
namespace YoungWu
open private four_partition from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part022SignedRayDecay

private theorem geometry {p M N E B D:ℝ} (pp:0<p) (mp:0<M) (np:0<N)
    (ep:0≤E) (_bp:0≤B) (dp:0≤D) :
    M*(min B (p/M))*(min D (p/N))*(1+E*N/p) ≤ p*(D+E) := by
  have hM : M*min B (p/M)≤p := by
    apply (mul_le_mul_of_nonneg_left (min_le_right ..) mp.le).trans_eq;field_simp
  have hN : min D (p/N)*N≤p := by
    apply (mul_le_mul_of_nonneg_right (min_le_right ..) np.le).trans_eq;field_simp
  have a : 0 ≤ min D (p/N) := le_min dp (div_nonneg pp.le np.le)
  have b : 0≤1+E*N/p := by positivity
  have c : min D (p/N)*(1+E*N/p)≤ D+E := by
    rw [mul_add,mul_one]
    apply add_le_add (min_le_left ..)
    calc
      _ = (min D (p/N)*N)*(E/p) := by ring
      _ ≤ p*(E/p) := mul_le_mul_of_nonneg_right hN (div_nonneg ep pp.le)
      _ = E := by field_simp
  rw [mul_assoc _ (min D (p/N))]
  exact mul_le_mul hM c (mul_nonneg a b) pp.le

private theorem unsigned_sign {p:ℕ} [Fact p.Prime] (c:Bool) (x v n:ZMod p) :
    x+v*(hurwitzOppositeSign c*n)=0 ↔ v*n= -(hurwitzOppositeSign c*x) := by
  cases c <;> simp only [hurwitzOppositeSign,Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul,mul_neg,neg_neg]
  · constructor <;> intro h <;> linear_combination h
  · constructor <;> intro h <;> linear_combination -h

private theorem packet_card {p:ℕ} [Fact p.Prime] (i:ℕ) (b:Bool) :
    ((hurwitzOppositePacket p b i).card:ℝ)≤(hurwitzOppositePacketCap p i:ℝ) := by
  have t:=card_le_card (show hurwitzOppositePacket p b i⊆Icc 1 (hurwitzOppositePacketCap p i) from
    fun _ h=>(hurwitz_opposite_packet_facts h).1)
  simpa using (Nat.cast_le (α:=ℝ).mpr t)

theorem hurwitz_unequal_spectrum {ε:ℝ} (ep:0<ε) :
    ∃C:ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime] (a:ZMod p) (V E K M:ℕ),E≤p →
    ∀ (A D:ℝ),0≤A → 0≤D → ∀ (F G:ZMod p→ℂ),
    (∀ (b:Bool) (i n:ℕ),n∈hurwitzOppositePacket p b i →
      ‖F (hurwitzOppositeSign b*(n:ZMod p))‖≤4*min A ((p:ℝ)/(hurwitzOppositePacketCap p i:ℝ))) →
    (∀ (b:Bool) (i n:ℕ),n∈hurwitzOppositePacket p b i →
      ‖G (hurwitzOppositeSign b*(n:ZMod p))‖≤4*min D ((p:ℝ)/(hurwitzOppositePacketCap p i:ℝ))) →
    ‖∑m∈Ico 1 p,∑n∈Ico 1 p,∑k∈Ioc K M,∑v∈Ioc V E,
       if a*(k:ZMod p)*(m:ZMod p)+(v:ZMod p)*n=0 then F m*G n else 0‖ ≤
       C*(p:ℝ)^ε*(p:ℝ)*(M:ℝ)*(D+E) := by
  have eps : 0<ε/2 := by linarith
  obtain ⟨C,c0,cnt⟩:=hurwitz_unequal_product_count eps
  obtain ⟨J,j0,logcost⟩:=hurwitz_fkm_log_budget eps
  refine ⟨64*C*J,by positivity,fun p _ a V E K M ep A D a0 d0 F G hf hg=>?_⟩
  have pp:=Nat.cast_pos (α:=ℝ).mpr (Fact.out:p.Prime).pos
  let W:=C*(p:ℝ)^(ε/2)
  have w0 : 0≤W := by dsimp [W];positivity
  let Z (m n:ZMod p) (k v:ℕ) := if a*(k:ZMod p)*m+(v:ZMod p)*n=0 then F m*G n else 0
  let T:=16*W*(p:ℝ)*(M:ℝ)*(D+E)
  let f (m n:ZMod p):=∑k∈Ioc K M,∑v∈Ioc V E,Z m n k v
  have band (b c:Bool) (i j:ℕ) :
      ‖∑m∈hurwitzOppositePacket p b i,∑n∈hurwitzOppositePacket p c j,
           f (hurwitzOppositeSign b*(m:ZMod p)) (hurwitzOppositeSign c*(n:ZMod p))‖≤T := by
    let X:=hurwitzOppositePacket p b i
    let Y:=hurwitzOppositePacket p c j
    let P:ℝ:=hurwitzOppositePacketCap p i
    let Q:ℝ:=hurwitzOppositePacketCap p j
    let A':=min A ((p:ℝ)/P)
    let D':=min D ((p:ℝ)/Q)
    have hp : 0<P := Nat.cast_pos.mpr (lt_min (Fact.out:p.Prime).pos (by positivity))
    have hq : 0<Q := Nat.cast_pos.mpr (lt_min (Fact.out:p.Prime).pos (by positivity))
    have ha : 0≤A' := le_min a0 (by positivity)
    have hd : 0≤D' := le_min d0 (by positivity)
    let B:=16*A'*D'
    have b0 : 0≤B := by dsimp only [B];positivity
    have inn (m:ℕ) (hm:m∈X) (k:ℕ) :
        ‖∑v∈Ioc V E,∑n∈Y,Z (hurwitzOppositeSign b*(m:ZMod p)) (hurwitzOppositeSign c*(n:ZMod p)) k v‖ ≤
          W*(1+(E:ℝ)*Q/p)*B := by
      let s:ZMod p:=a*(k:ZMod p)*(hurwitzOppositeSign b*(m:ZMod p))
      let t:ZMod p:= -(hurwitzOppositeSign c*s)
      have bound:=cnt p E (hurwitzOppositePacketCap p j) ep (min_le_left ..) (Ioc V E) Y
        (fun _ h=>mem_Icc.mpr ⟨by have := (mem_Ioc.mp h).1;omega,(mem_Ioc.mp h).2⟩)
        (fun _ h=>(hurwitz_opposite_packet_facts h).1) t
      let S:=((Ioc V E)×ˢY).filter (fun z=>(z.1:ZMod p)*z.2=t)
      have prod: (∑v∈Ioc V E,∑n∈Y,Z (hurwitzOppositeSign b*(m:ZMod p)) (hurwitzOppositeSign c*(n:ZMod p)) k v)=
          ∑z∈S,F (hurwitzOppositeSign b*(m:ZMod p))*G (hurwitzOppositeSign c*(z.2:ZMod p)) := by
        rw [sum_filter,sum_product];simp only [Z,unsigned_sign,s,t]
      rw [prod];apply (norm_sum_le ..).trans
      calc
        _ ≤ ∑ _z∈S,B := by
          apply sum_le_sum;intro z hz
          have hn:= (mem_product.mp (mem_filter.mp hz).1).2
          rw [norm_mul]
          have e:=mul_le_mul (hf b i m hm) (hg c j z.2 hn) (norm_nonneg _) (show 0≤4*A' by positivity)
          apply e.trans_eq;dsimp only [B];ring
        _ = (S.card:ℝ)*B := by rw [sum_const,nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right bound b0
    dsimp only [f]
    simp_rw [sum_comm (s:=hurwitzOppositePacket p c j) (t:=Ioc K M)]
    simp_rw [sum_comm (s:=hurwitzOppositePacket p c j) (t:=Ioc V E)]
    calc
      _ ≤ ∑ _m∈X,∑ _k∈Ioc K M,W*(1+(E:ℝ)*Q/p)*B := by
        apply (norm_sum_le ..).trans;apply sum_le_sum;intro m hm
        apply (norm_sum_le ..).trans;apply sum_le_sum;intro k _;exact inn m hm k
      _ = (X.card:ℝ)*((M-K:ℕ):ℝ)*(W*(1+(E:ℝ)*Q/p)*B) := by
        simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc];ring
      _ ≤ P*(M:ℝ)*(W*(1+(E:ℝ)*Q/p)*B) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul (packet_card i b) (Nat.cast_le.mpr (Nat.sub_le ..)) (Nat.cast_nonneg _) hp.le
      _ = 16*W*(M:ℝ)*(P*A'*D'*(1+(E:ℝ)*Q/p)) := by dsimp only [B];ring
      _ ≤ 16*W*(M:ℝ)*((p:ℝ)*(D+E)) := by
        exact mul_le_mul_of_nonneg_left (geometry pp hp hq (Nat.cast_nonneg E) a0 d0) (by positivity)
      _ = T := by dsimp only [T];ring
  change ‖∑m∈Ico 1 p,∑n∈Ico 1 p,f m n‖≤_
  rw [four_partition]
  calc
    _ ≤ ∑_b:Bool,∑_i∈range (Nat.log 2 p+1),∑_c:Bool,∑_j∈range (Nat.log 2 p+1),T := by
      apply (norm_sum_le ..).trans;apply sum_le_sum;intro b _
      apply (norm_sum_le ..).trans;apply sum_le_sum;intro i _
      apply (norm_sum_le ..).trans;apply sum_le_sum;intro c _
      apply (norm_sum_le ..).trans;apply sum_le_sum;intro j _;exact band b c i j
    _ = ((Nat.log 2 p+1:ℕ):ℝ)^2*(4*T) := by
      simp only [sum_const,nsmul_eq_mul,card_univ,card_range,Fintype.card_bool,Nat.cast_ofNat];ring
    _ ≤ (J*(p:ℝ)^(ε/2))*(4*T) := by
      apply mul_le_mul_of_nonneg_right _ (by dsimp only [T];positivity)
      apply le_trans _ (logcost (Fact.out:p.Prime).pos)
      apply le_mul_of_one_le_right (sq_nonneg _)
      apply (le_sqrt (by norm_num) (by have := log_nonneg (show 1≤(p:ℝ) by exact_mod_cast (Fact.out:p.Prime).pos);linarith)).mpr
      nlinarith [log_nonneg (show 1≤(p:ℝ) by exact_mod_cast (Fact.out:p.Prime).pos)]
    _ = _ := by
      rw [show (p:ℝ)^ε=(p:ℝ)^(ε/2)*(p:ℝ)^(ε/2) by rw [←rpow_add pp];congr 1;ring]
      dsimp only [T,W];ring

end YoungWu
end

-- ModularReindex
section
open Finset
open scoped Classical
namespace YoungWu
open private hit_iff recover from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part002EstermannDual

theorem hurwitz_modular_reindex {n k l:ℕ} (np:0<n) (kp:0<k) (lp:0<l) (F:ℕ→ℕ→ℕ→ℝ):
    (∑d∈k.divisors,∑e∈l.divisors,
      let g:=(k/d).gcd (l/e)
      if d*e*g∣n then F d e g else 0)=
    ∑z∈(hurwitzDeterminantTriples n).filter (hurwitzDeterminantHit k l),F z.2.1 z.2.2 (hurwitzDeterminantG z):=by
  let g (x : ℕ×ℕ) := (k/x.1).gcd (l/x.2)
  let m (x : ℕ×ℕ) := x.1*x.2*g x
  let S := (k.divisors×ˢl.divisors).filter fun x=>m x∣n
  let f (x : ℕ×ℕ) : HurwitzDeterminantIndex := ⟨m x,⟨x.1,x.2⟩⟩
  trans ∑x∈S,F x.1 x.2 (g x)
  · rw [sum_filter,sum_product]
  apply sum_bij (fun x _=>f x)
  · intro x hx
    obtain ⟨x0,mn⟩:=mem_filter.mp hx
    obtain ⟨hd,he⟩:=mem_product.mp x0
    have dp:=Nat.pos_of_mem_divisors hd;have ep:=Nat.pos_of_mem_divisors he
    have dk:=(Nat.mem_divisors.mp hd).1;have el:=(Nat.mem_divisors.mp he).1
    have gp : 0<g x := Nat.gcd_pos_of_pos_left _ (Nat.div_pos (Nat.le_of_dvd kp dk) dp)
    have md : m x/x.1=x.2*g x := by dsimp only [m];rw [mul_assoc,Nat.mul_div_cancel_left _ dp]
    have r : hurwitzDeterminantG (f x)=g x := recover dp ep rfl
    apply mem_filter.mpr
    constructor
    · change (⟨m x,⟨x.1,x.2⟩⟩ : HurwitzDeterminantIndex)∈n.divisors.sigma _
      simp only [mem_sigma,Nat.mem_divisors,md]
      exact ⟨⟨mn,np.ne'⟩,⟨⟨x.2*g x,by dsimp only [m];ring⟩,(Nat.mul_pos (Nat.mul_pos dp ep) gp).ne'⟩,
        dvd_mul_right ..,(Nat.mul_pos ep gp).ne'⟩
    · dsimp only [hurwitzDeterminantHit];rw [r]
      exact (hit_iff dp ep gp).mpr ⟨dk,el,rfl⟩
  · intro a _ b _ h
    exact Prod.ext (congrArg (fun z : HurwitzDeterminantIndex=>z.2.1) h) (congrArg (fun z : HurwitzDeterminantIndex=>z.2.2) h)
  · intro z hz
    obtain ⟨i,h⟩:=mem_filter.mp hz
    obtain ⟨dp,ep,gp,id,mn⟩:=hurwitz_determinant_index_facts i
    obtain ⟨dk,el,gr⟩:=(hit_iff dp ep gp).mp h
    let x:ℕ×ℕ:=(z.2.1,z.2.2)
    have eq : m x=z.1 := by dsimp only [m,g,x];rw [gr];exact id
    refine ⟨x,mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dk,kp.ne'⟩,Nat.mem_divisors.mpr ⟨el,lp.ne'⟩⟩,eq.symm ▸ mn⟩,?_⟩
    rcases z with ⟨j,a,b⟩;change (⟨m x,⟨a,b⟩⟩ : HurwitzDeterminantIndex)=⟨j,⟨a,b⟩⟩
    rw [eq]
  · intro x hx
    obtain ⟨hd,he⟩:=mem_product.mp (mem_filter.mp hx).1
    have gg : hurwitzDeterminantG (f x)=g x := recover (Nat.pos_of_mem_divisors hd) (Nat.pos_of_mem_divisors he) rfl
    rw [gg]

end YoungWu
end

-- HeckeSingleFrequency
section
open Finset Real
open scoped Classical
namespace YoungWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private theorem est_complete_eq {q:ℕ} [NeZero q] (a b:ℤ):
    integerEstKloosterman q a b=completeKloosterman q (a:ZMod q) b:=by
  rw [integerEstKloosterman,dite_eq_right (NeZero.ne q),completeKloosterman_eq,←sum_filter]
  unfold estKloosterman
  apply sum_bij (fun (u:(ZMod q)ˣ) _=>(u:ZMod q))
  · intro u _;exact mem_filter.mpr ⟨mem_univ _,u.isUnit⟩
  · intro _ _ _ _ h;exact Units.ext h
  · intro v hv;obtain ⟨u,rfl⟩:=(mem_filter.mp hv).2;exact ⟨u,mem_univ _,rfl⟩
  · intro u _;simp [ZMod.inv_coe_unit]

private theorem est_symmetric {q:ℕ} [NeZero q] (a b:ℤ):
    integerEstKloosterman q a b=integerEstKloosterman q b a:=by
  simp only [integerEstKloosterman,dite_eq_right (NeZero.ne q),estKloosterman]
  let f (u:(ZMod q)ˣ):=ZMod.stdAddChar ((b:ZMod q)*(u:ZMod q)+(a:ZMod q)*(↑u⁻¹:ZMod q))
  rw [←Equiv.sum_comp (Equiv.inv (ZMod q)ˣ) f]
  apply sum_congr rfl;intro u _;simp [f,add_comm]

theorem hurwitz_hecke_single_gcd {q:ℕ} (qp:0<q) (n:ℤ):
    ‖integerEstKloosterman q 0 n‖≤(q.gcd n.natAbs:ℝ) ∧
    ‖integerEstKloosterman q n 0‖≤(q.gcd n.natAbs:ℝ):=by
  let _:NeZero q:=⟨qp.ne'⟩
  have h:‖integerEstKloosterman q 0 n‖≤(q.gcd n.natAbs:ℝ):=by
    rw [est_complete_eq,Int.cast_zero];exact hurwitz_reciprocal_ramanujan_zero q n
  exact ⟨h,by rwa [est_symmetric n 0]⟩

theorem hurwitz_hecke_single_moduli (p Q:ℕ) (S:Finset ℕ) (scope:S⊆Ioc 0 Q)
    (unit:∀q∈S,q.Coprime p) (n:ℤ) (nz:n≠0):
    (∑q∈S,‖integerEstKloosterman q 0 (-((p:ℤ)^2)*n)‖)≤(n.natAbs.divisors.card:ℝ)*Q ∧
    (∑q∈S,‖integerEstKloosterman q n 0‖)≤(n.natAbs.divisors.card:ℝ)*Q:=by
  have total:(∑q∈S,(n.natAbs.gcd q:ℝ))≤(n.natAbs.divisors.card:ℝ)*Q:=
    (sum_le_sum_of_subset_of_nonneg scope (fun _ _ _=>Nat.cast_nonneg _)).trans
      (hurwitz_reciprocal_gcd_mean (Int.natAbs_pos.mpr nz) Q)
  constructor
  · apply le_trans _ total;apply sum_le_sum;intro q hq
    have z:= (hurwitz_hecke_single_gcd (mem_Ioc.mp (scope hq)).1 (-((p:ℤ)^2)*n)).1
    have gcd:q.gcd (p^2*n.natAbs)=q.gcd n.natAbs:=by
      exact ((unit q hq).pow_right 2).symm.gcd_mul_left_cancel_right _
    simpa only [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_pow,Int.natAbs_natCast,gcd,Nat.gcd_comm q n.natAbs] using z
  · apply le_trans _ total;apply sum_le_sum;intro q hq
    simpa only [Nat.gcd_comm q n.natAbs] using (hurwitz_hecke_single_gcd (mem_Ioc.mp (scope hq)).1 n).2

theorem hurwitz_hecke_single_frequency_sum :
    ∃ C:ℝ,0≤C ∧ ∀ (p Q M:ℕ),0<M → ∀ (S:Finset ℕ),S⊆Ioc 0 Q →
      (∀q∈S,q.Coprime p) → ∀ (u:ℕ→ℤ),(∀m∈Icc 1 M,(u m).natAbs=m) →
      ∀ (w v:ℕ→ℕ→ℂ) {A:ℝ},0≤A →
      (∀q∈S,∀m∈Icc 1 M,‖w q m‖≤A ∧ ‖v q m‖≤A) →
      ‖∑q∈S,∑m∈Icc 1 M,(w q m*integerEstKloosterman q 0 (-((p:ℤ)^2)*u m)+
        v q m*integerEstKloosterman q (u m) 0)‖≤C*A*Q*M*(log (2*M:ℝ))^2:=by
  obtain ⟨B,b0,F⟩:=FouvryRadziwill.sum_tau_pow_le 1
  refine ⟨2*B,by positivity,?_⟩
  intro p Q M mp S sub unit u ua w v A a0 dom
  let I:=Icc 1 M
  have tau:(∑m∈I,(m.divisors.card:ℝ))≤B*M*(log (2*M:ℝ))^2:=by
    have z:=F (M:ℝ) (by exact_mod_cast mp)
    simpa only [I,FouvryRadziwill.tau,Nat.floor_natCast,pow_one] using z
  rw [sum_comm]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑m∈I,(2*A*Q)*(m.divisors.card:ℝ):=by
      apply sum_le_sum;intro m hm
      have m0:0 < m :=(mem_Icc.mp hm).1
      have nz:u m≠0:=by intro e;have k:=ua m hm;rw [e,Int.natAbs_zero] at k;omega
      obtain ⟨x,y⟩:=hurwitz_hecke_single_moduli p Q S sub unit (u m) nz
      rw [ua m hm] at x y
      apply (norm_sum_le ..).trans
      calc
        _ ≤ ∑q∈S,(A*‖integerEstKloosterman q 0 (-((p:ℤ)^2)*u m)‖+A*‖integerEstKloosterman q (u m) 0‖):=by
          apply sum_le_sum;intro q hq
          apply (norm_add_le ..).trans;rw [norm_mul,norm_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right (dom q hq m hm).1 (norm_nonneg _)) (mul_le_mul_of_nonneg_right (dom q hq m hm).2 (norm_nonneg _))
        _ ≤ _:=by rw [sum_add_distrib,←mul_sum,←mul_sum];nlinarith only [mul_le_mul_of_nonneg_left x a0,mul_le_mul_of_nonneg_left y a0]
    _ ≤ _:=by rw [←mul_sum];exact (mul_le_mul_of_nonneg_left tau (by positivity : 0≤2*A*Q)).trans_eq (by ring)

end YoungWu
end

-- CrossMeanGrid
section
open Real MeasureTheory Finset
open scoped Classical
namespace YoungWu

structure HurwitzCrossControl (C:ℝ) (f:ℝ→ℝ):Prop where
  nonneg:0≤C
  meas:Measurable f
  cap:∀x:ℝ,0<x→|f x|≤C
  jump:∃g:ℝ→ℝ,(∀x:ℝ,0≤x→0≤g x ∧ g x≤2*C) ∧
    ∀x y z:ℝ,0≤x→x<y→y≤z→|f z-f y|≤g z-g x

namespace HurwitzCrossControl
variable {C D:ℝ} {f g:ℝ→ℝ}

theorem of_monotone (c0:0≤C) (fm:Measurable f) (cap:∀x:ℝ,0<x→|f x|≤C)
    (h:MonotoneOn f (Set.Ioi 0)):
    HurwitzCrossControl C f:=by
  refine ⟨c0,fm,cap,fun x=>if 0<x then f x+C else 0,?_,?_⟩
  · intro x _
    dsimp only
    split
    · rename_i xp;constructor <;> linarith [(abs_le.mp (cap x xp)).1,(abs_le.mp (cap x xp)).2]
    · constructor <;> linarith
  · intro x y z x0 xy yz
    have yp:=x0.trans_lt xy
    have zp:=yp.trans_le yz
    dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr (h yp zp yz)),ite_eq_left zp]
    by_cases xp:0<x
    · rw [ite_eq_left xp];linarith only [h xp yp xy.le]
    · rw [ite_eq_right xp];linarith only [(abs_le.mp (cap y yp)).1]

theorem of_antitone (c0:0≤C) (fm:Measurable f) (cap:∀x:ℝ,0<x→|f x|≤C)
    (h:AntitoneOn f (Set.Ioi 0)):
    HurwitzCrossControl C f:=by
  refine ⟨c0,fm,cap,fun x=>if 0<x then C-f x else 0,?_,?_⟩
  · intro x _
    dsimp only
    split
    · rename_i xp;constructor <;> linarith [(abs_le.mp (cap x xp)).1,(abs_le.mp (cap x xp)).2]
    · constructor <;> linarith
  · intro x y z x0 xy yz
    have yp:=x0.trans_lt xy
    have zp:=yp.trans_le yz
    dsimp only
    rw [abs_of_nonpos (sub_nonpos.mpr (h yp zp yz)),ite_eq_left zp]
    by_cases xp:0<x
    · rw [ite_eq_left xp];linarith only [h xp yp xy.le]
    · rw [ite_eq_right xp];linarith only [(abs_le.mp (cap y yp)).2]

theorem zero:HurwitzCrossControl 0 (fun _=>0):=
  of_monotone le_rfl measurable_const (fun _ _=>by simp) (fun _ _ _ _ _=>le_rfl)

theorem congr (h:HurwitzCrossControl C f) (gm:Measurable g) (eq:∀x:ℝ,0<x→ g x=f x):
    HurwitzCrossControl C g:=by
  obtain ⟨u,bu,ju⟩:=h.jump
  refine ⟨h.nonneg,gm,fun x hx=>by rw [eq x hx];exact h.cap x hx,u,bu,?_⟩
  intro x y z x0 xy yz
  have yp:=x0.trans_lt xy
  rw [eq z (yp.trans_le yz),eq y yp]
  exact ju x y z x0 xy yz

private theorem ops (h:HurwitzCrossControl C f) (j:HurwitzCrossControl D g)
    (op:ℝ→ℝ→ℝ) (m:Measurable (fun x=>op (f x) (g x)))
    (o:op 0 0=0) (l:∀a b c d:ℝ,|op a b-op c d|≤|a-c|+|b-d|):
    HurwitzCrossControl (C+D) (fun x=>op (f x) (g x)):=by
  obtain ⟨u,bu,ju⟩:=h.jump
  obtain ⟨v,bv,jv⟩:=j.jump
  refine ⟨add_nonneg h.nonneg j.nonneg,m,?_,fun x=>u x+v x,?_,?_⟩
  · intro x xp
    have a:=l (f x) (g x) 0 0
    rw [o,sub_zero,sub_zero,sub_zero] at a
    exact a.trans (add_le_add (h.cap x xp) (j.cap x xp))
  · intro x x0
    exact ⟨add_nonneg (bu x x0).1 (bv x x0).1,(add_le_add (bu x x0).2 (bv x x0).2).trans_eq (by ring)⟩
  · intro x y z x0 xy yz
    exact (l ..).trans ((add_le_add (ju x y z x0 xy yz) (jv x y z x0 xy yz)).trans_eq (by ring))

theorem inf (h:HurwitzCrossControl C f) (j:HurwitzCrossControl D g):
    HurwitzCrossControl (C+D) (fun x=>min (f x) (g x)):=by
  apply ops h j min (h.meas.min j.meas) (min_self _)
  intro a b c d
  exact (abs_min_sub_min_le_max ..).trans (max_le (le_add_of_nonneg_right (abs_nonneg _))
    (le_add_of_nonneg_left (abs_nonneg _)))

theorem sup (h:HurwitzCrossControl C f) (j:HurwitzCrossControl D g):
    HurwitzCrossControl (C+D) (fun x=>max (f x) (g x)):=by
  apply ops h j max (h.meas.max j.meas) (max_self _)
  intro a b c d
  exact (abs_max_sub_max_le_max ..).trans (max_le (le_add_of_nonneg_right (abs_nonneg _))
    (le_add_of_nonneg_left (abs_nonneg _)))

theorem sub (h:HurwitzCrossControl C f) (j:HurwitzCrossControl D g):
    HurwitzCrossControl (C+D) (fun x=>f x-g x):=by
  apply ops h j (·-·) (h.meas.sub j.meas) (sub_self _)
  intro a b c d;rw [sub_sub_sub_comm];exact abs_sub ..

theorem integral {a b:ℝ} (h:HurwitzCrossControl C f) (a0:0≤a) (ab:a≤b):
    IntervalIntegrable f volume a b:=by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mpr
  apply IntegrableOn.of_bound measure_Ioc_lt_top h.meas.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
  exact (Real.norm_eq_abs _).trans_le (h.cap x (a0.trans_lt hx.1))

theorem mass {a b:ℝ} (h:HurwitzCrossControl C f) (a0:0≤a) (ab:a≤b):
    |∫x in a..b,f x|≤C*(b-a):=by
  have k:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b) (f:=f) (C:=C)
    (fun x hx=>by
      rw [Set.uIoc_of_le ab] at hx
      exact (Real.norm_eq_abs _).trans_le (h.cap x (a0.trans_lt hx.1)))
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ab)] using k

private theorem initial_grid {u:ℕ} (h:HurwitzCrossControl C f) (up:0<u) (b:ℕ):
    |(∑k∈(Ioc 0 b).filter (fun k=>u∣k),f k)-(∫x in (0:ℝ)..b,f x)/u|≤3*C:=by
  let N:=b/u
  let t:=fun i:ℕ=>(u:ℝ)*i
  have ur:=Nat.cast_pos (α:=ℝ).mpr up
  have c0:=h.nonneg
  obtain ⟨g,gb,gj⟩:=h.jump
  have t0 (i:ℕ):0≤t i:=by dsimp only [t];positivity
  have dist (i:ℕ):t (i+1)-t i=u:=by dsimp only [t];push_cast;ring
  have order (i:ℕ):t i≤t (i+1):=by linarith only [dist i,ur]
  have ii (i:ℕ):IntervalIntegrable f volume (t i) (t (i+1)):=h.integral (t0 _) (order _)
  have step (i:ℕ):
      |(u:ℝ)*f (t (i+1))-(∫x in t i..t (i+1),f x)|≤(g (t (i+1))-g (t i))*u:=by
    have v:=intervalIntegral.norm_integral_le_of_norm_le_const (C:=g (t (i+1))-g (t i))
      (a:=t i) (b:=t (i+1)) (f:=fun x=>f (t (i+1))-f x)
      (fun x hx=>by
        rw [Set.uIoc_of_le (order _)] at hx
        exact (Real.norm_eq_abs _).trans_le (gj _ _ _ (t0 i) hx.1 hx.2))
    rw [intervalIntegral.integral_sub intervalIntegrable_const (ii i),intervalIntegral.integral_const,
      Real.norm_eq_abs,smul_eq_mul,dist,abs_of_pos ur] at v
    exact v
  have eq:(∑k∈(Ioc 0 b).filter (fun k=>u∣k),f k)=∑i∈range N,f (t (i+1)):=by
    rw [hurwitz_divisor_window up,Nat.zero_div]
    symm
    apply sum_bij (fun i _=>i+1)
    · intro i hi
      have l:i<N:=mem_range.mp hi
      exact mem_Ioc.mpr ⟨Nat.succ_pos _,l⟩
    · intro i _ j _ e;omega
    · intro j hj
      obtain ⟨l,r⟩:=mem_Ioc.mp hj
      exact ⟨j-1,mem_range.mpr (by dsimp only [N];omega),by omega⟩
    · intro i _;simp only [t,Nat.cast_mul]
  have glue:=intervalIntegral.sum_integral_adjacent_intervals (a:=t) (n:=N) (fun i _=>ii i)
  have total:|(u:ℝ)*(∑i∈range N,f (t (i+1)))-(∫x in (0:ℝ)..t N,f x)|≤2*C*u:=by
    rw [show t 0=0 by simp [t]] at glue
    rw [←glue,mul_sum,←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (fun i _=>step i)).trans
    rw [←sum_mul,sum_range_sub (fun i=>g (t i))]
    exact mul_le_mul_of_nonneg_right ((sub_le_self _ (gb _ (t0 0)).1).trans (gb _ (t0 N)).2) ur.le
  have maxb:t N≤b:=by
    dsimp only [t,N]
    exact_mod_cast Nat.mul_div_le b u
  have rem:(b:ℝ)-t N≤u:=by
    have h:b≤u*(b/u)+u:=by
      have a:=Nat.mod_add_div b u
      have d:=Nat.mod_lt b up
      omega
    exact sub_le_iff_le_add'.mpr (by dsimp only [t,N];exact_mod_cast h)
  have tail:|∫x in t N..b,f x|≤C*u:=
    (h.mass (t0 _) maxb).trans (mul_le_mul_of_nonneg_left rem c0)
  rw [eq,←intervalIntegral.integral_add_adjacent_intervals (h.integral le_rfl (t0 N)) (h.integral (t0 N) maxb)]
  rw [←mul_le_mul_iff_right₀ ur,←abs_of_pos ur,←abs_mul,abs_of_pos ur,mul_sub,mul_div_cancel₀ _ ur.ne',
    sub_add_eq_sub_sub]
  exact (abs_sub ..).trans ((add_le_add total tail).trans_eq (by ring))

theorem grid {a b u:ℕ} (h:HurwitzCrossControl C f) (up:0<u) (ab:a≤b):
    |(∑k∈(Ioc a b).filter (fun k=>u∣k),f k)-(∫x in (a:ℝ)..b,f x)/u|≤6*C:=by
  have e:(∑k∈(Ioc a b).filter (fun k=>u∣k),f k)=
      (∑k∈(Ioc 0 b).filter (fun k=>u∣k),f k)-(∑k∈(Ioc 0 a).filter (fun k=>u∣k),f k):=by
    simp only [sum_filter]
    exact eq_sub_of_add_eq' (sum_Ioc_consecutive _ (Nat.zero_le _) ab)
  have t:=intervalIntegral.integral_add_adjacent_intervals (h.integral le_rfl (Nat.cast_nonneg a))
    (h.integral (Nat.cast_nonneg a) (Nat.cast_le.mpr ab))
  rw [e,eq_sub_of_add_eq' t,sub_div,sub_sub_sub_comm]
  exact (abs_sub ..).trans ((add_le_add (h.initial_grid up b) (h.initial_grid up a)).trans_eq (by ring))

end HurwitzCrossControl
end YoungWu
end

-- CrossMeanRectangle
section
open Real MeasureTheory Finset
open scoped Classical
namespace YoungWu

structure HurwitzCrossRegular (C:ℝ) (F:ℝ→ℝ→ℝ):Prop where
  nonneg:0≤C
  meas:Measurable (Function.uncurry F)
  left:∀l:ℝ,0<l→HurwitzCrossControl C (fun k=>F k l)
  right:∀k:ℝ,0<k→HurwitzCrossControl C (F k)

noncomputable def hurwitzCrossMeanIntegral (F:ℝ→ℝ→ℝ) (a b A B:ℕ):ℝ:=
  ∫k in (a:ℝ)..b,∫l in (A:ℝ)..B,F k l

noncomputable def hurwitzCrossGrid (F:ℝ→ℝ→ℝ) (a b A B u v:ℕ):ℝ:=
  ∑k∈(Ioc a b).filter (fun k=>u∣k),∑l∈(Ioc A B).filter (fun l=>v∣l),F k l

private theorem grid_card {a b u:ℕ} (up:0<u):
    (((Ioc a b).filter (fun k=>u∣k)).card:ℝ)≤(b:ℝ)/u:=by
  have e:=hurwitz_divisor_window up a b (fun _=>(1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc] at e
  rw [e,le_div_iff₀ (Nat.cast_pos.mpr up)]
  exact_mod_cast (Nat.mul_le_mul_right u (Nat.sub_le (b/u) (a/u))).trans (Nat.div_mul_le_self b u)

namespace HurwitzCrossRegular
variable {C:ℝ} {F:ℝ→ℝ→ℝ} {a b A B u v:ℕ}

theorem inner (h:HurwitzCrossRegular C F) (ab:a≤b) (AB:A≤B):
    IntervalIntegrable (fun x=>∫y in (A:ℝ)..B,F x y) volume (a:ℝ) (b:ℝ):=by
  have m:Measurable (fun x=>∫y in (A:ℝ)..B,F x y):=by
    simp_rw [intervalIntegral.integral_of_le (Nat.cast_le.mpr AB:(A:ℝ)≤B)]
    exact (h.meas.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Set.Ioc (A:ℝ) (B:ℝ)))).measurable
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_le.mpr ab)).mpr
  apply IntegrableOn.of_bound measure_Ioc_lt_top m.aestronglyMeasurable (C*((B:ℝ)-A))
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
  have xp:0<x:=(Nat.cast_nonneg a).trans_lt hx.1
  exact (Real.norm_eq_abs _).trans_le ((h.right x xp).mass (Nat.cast_nonneg A) (Nat.cast_le.mpr AB))

theorem mass (h:HurwitzCrossRegular C F) (ab:a≤b) (AB:A≤B):
    |hurwitzCrossMeanIntegral F a b A B|≤C*b*B:=by
  have e:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(a:ℝ)) (b:=(b:ℝ))
    (C:=C*((B:ℝ)-A)) (f:=fun x=>∫y in (A:ℝ)..B,F x y) (fun x hx=>by
      rw [Set.uIoc_of_le (Nat.cast_le.mpr ab)] at hx
      exact (Real.norm_eq_abs _).trans_le ((h.right x ((Nat.cast_nonneg _).trans_lt hx.1)).mass
        (Nat.cast_nonneg _) (Nat.cast_le.mpr AB)))
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ab))] at e
  apply e.trans
  rw [mul_right_comm C (b:ℝ)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) h.nonneg)
    (sub_le_self _ (Nat.cast_nonneg _)) (sub_nonneg.mpr (Nat.cast_le.mpr ab)) (mul_nonneg h.nonneg (Nat.cast_nonneg _))

theorem grid (h:HurwitzCrossRegular C F) (ab:a≤b) (AB:A≤B) (up:0<u) (vp:0<v):
    |hurwitzCrossGrid F a b A B u v-hurwitzCrossMeanIntegral F a b A B/((u:ℝ)*v)|≤
      6*C*((b:ℝ)/u+(B:ℝ)/v):=by
  let I:=(Ioc a b).filter (fun k=>u∣k)
  let J:=(Ioc A B).filter (fun l=>v∣l)
  let M:=fun k:ℝ=>∑l∈J,F k l
  let N:=fun k:ℝ=>∫l in (A:ℝ)..B,F k l
  have c0:=h.nonneg
  have ur:=Nat.cast_pos (α:=ℝ).mpr up
  have lp (l:ℕ) (hl:l∈J):0<(l:ℝ):=Nat.cast_pos.mpr (Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp hl).1).1)
  have fi (l:ℕ) (hl:l∈J):IntervalIntegrable (fun x=>F x l) volume (a:ℝ) (b:ℝ):=
    (h.left l (lp l hl)).integral (Nat.cast_nonneg _) (Nat.cast_le.mpr ab)
  have mi:IntervalIntegrable M volume (a:ℝ) (b:ℝ):=by
    rw [show M=(∑l∈J,fun x:ℝ=>F x l) from by funext k;rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum _ fi
  have j:|hurwitzCrossGrid F a b A B u v-(∫x in (a:ℝ)..b,M x)/u|≤6*C*((B:ℝ)/v):=by
    dsimp only [hurwitzCrossGrid,M]
    rw [sum_comm,intervalIntegral.integral_finsetSum fi,Finset.sum_div,←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (fun (l:ℕ) (hl:l∈J)=>(h.left l (lp l hl)).grid up ab)).trans
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (grid_card vp) (by positivity)
  have k:|(∫x in (a:ℝ)..b,M x)/u-hurwitzCrossMeanIntegral F a b A B/((u:ℝ)*v)|≤6*C*((b:ℝ)/u):=by
    have d:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(a:ℝ)) (b:=(b:ℝ))
      (C:=6*C) (f:=fun x=>M x-N x/v) (fun x hx=>by
        rw [Set.uIoc_of_le (Nat.cast_le.mpr ab)] at hx
        exact (Real.norm_eq_abs _).trans_le ((h.right x ((Nat.cast_nonneg _).trans_lt hx.1)).grid vp AB))
    have ni:IntervalIntegrable N volume (a:ℝ) (b:ℝ):=h.inner ab AB
    rw [Real.norm_eq_abs,intervalIntegral.integral_sub mi (ni.div_const _),intervalIntegral.integral_div,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ab))] at d
    have e:hurwitzCrossMeanIntegral F a b A B/((u:ℝ)*v)=((∫x in (a:ℝ)..b,N x)/v)/u:=by
      dsimp only [hurwitzCrossMeanIntegral,N];ring
    rw [e,←sub_div,abs_div,abs_of_pos ur,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (d.trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (Nat.cast_nonneg _)) (by positivity))) ur.le
  exact (abs_sub_le _ ((∫x in (a:ℝ)..b,M x)/u) _).trans ((add_le_add j k).trans_eq (by ring))

end HurwitzCrossRegular
end YoungWu
end

-- CrossMeanSieve
section
open Real MeasureTheory Finset
open scoped Classical
namespace YoungWu

open private density_tail harmonic_bound from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part009WeightDecay
open private select_common from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part002EstermannDual

private theorem mu_bound (d:ℕ):|(ArithmeticFunction.moebius d:ℝ)|≤1:=by
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)

theorem hurwitz_cross_mu {M:ℕ} {E I:ℝ} {G:ℕ→ℝ} (mp:0<M) (e0:0≤E)
    (grid:∀d:ℕ,0<d→|G d-I/(d:ℝ)^2|≤6*E*(d:ℝ)⁻¹)
    (mass:|I|≤E*M):
    |(∑d∈Icc 1 M,(ArithmeticFunction.moebius d:ℝ)*G d)-(6/π^2)*I|≤7*E*(1+log M):=by
  let S:=∑d∈Icc 1 M,(ArithmeticFunction.moebius d:ℝ)/(d:ℝ)^2
  have first:|(∑d∈Icc 1 M,(ArithmeticFunction.moebius d:ℝ)*G d)-S*I|≤6*E*(1+log M):=by
    dsimp only [S];rw [sum_mul,←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    refine (sum_le_sum (g:=fun d:ℕ=>6*E*(d:ℝ)⁻¹) ?_).trans ?_
    · intro d hd
      rw [div_mul_eq_mul_div, mul_div_assoc, ←mul_sub, abs_mul]
      exact (mul_le_mul_of_nonneg_right (mu_bound d) (abs_nonneg _)).trans
        ((one_mul _).trans_le (grid d (mem_Icc.mp hd).1))
    · rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (harmonic_bound _) (by positivity)
  have last:|S*I-(6/π^2)*I|≤E*(1+log M):=by
    rw [←sub_mul,abs_mul,abs_sub_comm]
    apply (mul_le_mul (density_tail mp) mass (abs_nonneg _) (by positivity)).trans
    rw [show (1:ℝ)/M*(E*M)=E by field_simp]
    exact le_mul_of_one_le_right e0 (le_add_of_nonneg_right (log_nonneg (by exact_mod_cast mp)))
  exact (abs_sub_le _ (S*I) _).trans ((add_le_add first last).trans_eq (by ring))

noncomputable def hurwitzCrossPrimitiveGrid (F:ℝ→ℝ→ℝ) (a b A B u v:ℕ):ℝ:=
  ∑k∈Ioc a b,∑l∈Ioc A B,
    if u∣k ∧ v∣l ∧ (k/u).Coprime (l/v) then F k l else 0

private theorem primitive_mask {k l M u v:ℕ} (lp:0<l) (lm:l≤M) (f:ℝ):
    (if u∣k ∧ v∣l ∧ (k/u).Coprime (l/v) then f else 0)=
    ∑d∈Icc 1 M,if u*d∣k ∧ v*d∣l then (ArithmeticFunction.moebius d:ℝ)*f else 0:=by
  by_cases h:u∣k ∧ v∣l
  · have q:=Nat.div_pos (Nat.le_of_dvd lp h.2) (Nat.pos_of_dvd_of_pos h.2 lp)
    have e:(Icc 1 M).filter (fun d=>u*d∣k ∧ v*d∣l)=
        (l/v).divisors.filter (fun d=>d∣k/u):=by
      ext d
      simp only [mem_filter,mem_Icc,Nat.mem_divisors,Nat.dvd_div_iff_mul_dvd h.1,
        Nat.dvd_div_iff_mul_dvd h.2]
      refine ⟨fun i=>⟨⟨i.2.2,q.ne'⟩,i.2.1⟩,fun i=>⟨?_,i.2,i.1.1⟩⟩
      have dl:=((dvd_mul_left d v).trans i.1.1)
      exact ⟨Nat.pos_of_dvd_of_pos dl lp,(Nat.le_of_dvd lp dl).trans lm⟩
    rw [←sum_filter,e,←sum_mul,select_common q (k/u)]
    simp [h.1,h.2]
  · have n:¬(u∣k ∧ v∣l ∧ (k/u).Coprime (l/v)):=fun i=>h ⟨i.1,i.2.1⟩
    rw [ite_eq_right n,eq_comm];apply sum_eq_zero
    intro d _
    exact ite_eq_right (fun i=>h ⟨(dvd_mul_right u d).trans i.1,(dvd_mul_right v d).trans i.2⟩)

private theorem primitive_sieve (F:ℝ→ℝ→ℝ) (a b A B u v M:ℕ) (bm:B≤M):
    hurwitzCrossPrimitiveGrid F a b A B u v=
      ∑d∈Icc 1 M,(ArithmeticFunction.moebius d:ℝ)*hurwitzCrossGrid F a b A B (u*d) (v*d):=by
  dsimp only [hurwitzCrossPrimitiveGrid,hurwitzCrossGrid]
  simp only [sum_filter,mul_sum,mul_ite,mul_zero]
  conv_rhs=>rw [sum_comm]
  apply sum_congr rfl;intro k _
  simp only [ite_sum_zero]
  rw [sum_comm (s:=Icc 1 M)]
  apply sum_congr rfl;intro l hl
  rw [primitive_mask (u:=u) (v:=v) (Nat.zero_lt_of_lt (mem_Ioc.mp hl).1) ((mem_Ioc.mp hl).2.trans bm)]
  apply sum_congr rfl;intro d _
  split_ifs <;> simp_all

theorem HurwitzCrossRegular.primitive {C:ℝ} {F:ℝ→ℝ→ℝ} {a b A B u v:ℕ}
    (h:HurwitzCrossRegular C F) (ab:a≤b) (AB:A≤B) (up:0<u) (vp:0<v):
    |hurwitzCrossPrimitiveGrid F a b A B u v-(6/π^2)*(hurwitzCrossMeanIntegral F a b A B/((u:ℝ)*v))|≤
      7*(C*((b:ℝ)/u+(B:ℝ)/v))*(1+log (1+(b:ℝ)+B)):=by
  let M:=1+b+B
  have mp:0<M:=by dsimp [M];omega
  have bm:B≤M:=by dsimp [M];omega
  have c0:=h.nonneg
  rw [primitive_sieve F a b A B u v M bm,←show (M:ℝ)=1+(b:ℝ)+B by dsimp only [M];push_cast;rfl]
  refine hurwitz_cross_mu mp (by positivity) ?_ ?_
  · intro d dp
    have t:=h.grid ab AB (Nat.mul_pos up dp) (Nat.mul_pos vp dp)
    push_cast at t
    convert t using 1
    · congr 1;ring
    · ring
  · rw [abs_div,abs_of_pos (show 0<(u:ℝ)*v by positivity)]
    calc
      _ ≤ C*b*B/((u:ℝ)*v):=div_le_div_of_nonneg_right (h.mass ab AB) (by positivity)
      _ = C*((b:ℝ)/u)*((B:ℝ)/v):=by ring
      _ ≤ C*((b:ℝ)/u+(B:ℝ)/v)*M:=mul_le_mul
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) c0)
        ((div_le_self (Nat.cast_nonneg _) (by exact_mod_cast vp)).trans (Nat.cast_le.mpr bm))
        (by positivity) (by positivity)

end YoungWu
end

-- CrossMeanDensity
section
open Real MeasureTheory Finset
open scoped Classical
namespace YoungWu

open private card_budget from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part009WeightDecay


private theorem sum_decomposition {n:ℕ} (np:0<n) (a b A B:ℕ) (F:ℝ→ℝ→ℝ):
    (∑k∈Ioc a b,∑l∈Ioc A B,hurwitzDeterminantDensity n k l * F k l)=
    ∑z∈hurwitzDeterminantTriples n,hurwitzDeterminantWeight z*
      hurwitzCrossPrimitiveGrid F a b A B (z.2.1*hurwitzDeterminantG z) (z.2.2*hurwitzDeterminantG z):=by
  simp only [hurwitzCrossPrimitiveGrid, mul_sum, mul_ite, mul_zero]
  conv_rhs=>rw [sum_comm]
  apply sum_congr rfl;intro k hk
  rw [sum_comm (s:=hurwitzDeterminantTriples n)]
  apply sum_congr rfl;intro l hl
  rw [hurwitz_determinant_triples_formula np (Nat.zero_lt_of_lt (mem_Ioc.mp hk).1)
    (Nat.zero_lt_of_lt (mem_Ioc.mp hl).1),sum_filter,sum_mul]
  apply sum_congr rfl;intro z _
  rw [ite_mul, zero_mul]
  simp only [hurwitzDeterminantHit];split
  · apply ite_eq_left;assumption
  · apply ite_eq_right;assumption

private theorem scale_cross {t C L:ℝ} {u v b B:ℕ} (c0:0≤C) (l0:0≤L)
    (up:0<u) (vp:0<v) (tu:t≤u) (tv:t≤v):
    t*(7*(C*((b:ℝ)/u+(B:ℝ)/v))*L)≤7*C*((b:ℝ)+B)*L:=by
  have e (k d:ℕ) (dp:0<d) (td:t≤d):t*((k:ℝ)/d)≤k:=by
    rw [←mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr dp),mul_comm t]
    exact mul_le_mul_of_nonneg_left td (Nat.cast_nonneg _)
  rw [show t*(7*(C*((b:ℝ)/u+(B:ℝ)/v))*L)=7*C*(t*((b:ℝ)/u)+t*((B:ℝ)/v))*L by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (e b u up tu) (e B v vp tv)) (by positivity)) l0

theorem hurwitz_cross_density {ε:ℝ} (ep:0<ε):
    ∃H:ℝ,0≤H ∧ ∀{n a b A B:ℕ},0<n → a≤b → A≤B → ∀{C:ℝ} {F:ℝ→ℝ→ℝ},
    HurwitzCrossRegular C F →
    |(∑k∈Ioc a b,∑l∈Ioc A B,hurwitzDeterminantDensity n k l * F k l)-
        hurwitzMeanDeterminant n*hurwitzCrossMeanIntegral F a b A B|≤
      H*(n:ℝ)^ε*C*((b:ℝ)+B)*(1+log (1+(b:ℝ)+B)):=by
  obtain ⟨Q,qp,divs⟩:=QuarticEqualGapDivisors.card_divisors_le_rpow (by positivity:0<ε/3)
  refine ⟨7*Q^3,by positivity,?_⟩
  intro n a b A B np ab AB C F h
  let u (z:HurwitzDeterminantIndex):=z.2.1*hurwitzDeterminantG z
  let v (z:HurwitzDeterminantIndex):=z.2.2*hurwitzDeterminantG z
  let w:=hurwitzDeterminantWeight
  let I:=hurwitzCrossMeanIntegral F a b A B
  let L:=1+log (1+(b:ℝ)+B)
  have l0:0≤L:=add_nonneg zero_le_one (log_nonneg
    ((le_add_of_nonneg_right (Nat.cast_nonneg b)).trans (le_add_of_nonneg_right (Nat.cast_nonneg B))))
  have c0:=h.nonneg
  have one (z:HurwitzDeterminantIndex) (hz:z∈hurwitzDeterminantTriples n):
      |w z*hurwitzCrossPrimitiveGrid F a b A B (u z) (v z)-
       (6/π^2)*(w z/((u z:ℝ)*v z))*I|≤7*C*((b:ℝ)+B)*L:=by
    obtain ⟨dp,ep',gp,_,_⟩:=hurwitz_determinant_index_facts hz
    let g:=hurwitzDeterminantG z
    have up:0<u z:=Nat.mul_pos dp gp
    have vp:0<v z:=Nat.mul_pos ep' gp
    have gu:g≤u z:=Nat.le_mul_of_pos_left _ dp
    have gv:g≤v z:=Nat.le_mul_of_pos_left _ ep'
    have wt:|w z|≤(g:ℝ):=by
      change |(ArithmeticFunction.moebius z.2.1:ℝ)*(ArithmeticFunction.moebius z.2.2:ℝ)*(g:ℝ)|≤g
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) g)]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul (mu_bound _) (mu_bound _) (abs_nonneg _) zero_le_one) (Nat.cast_nonneg (α:=ℝ) g)).trans_eq (by ring)
    rw [show w z*hurwitzCrossPrimitiveGrid F a b A B (u z) (v z)-
       (6/π^2)*(w z/((u z:ℝ)*v z))*I=
       w z*(hurwitzCrossPrimitiveGrid F a b A B (u z) (v z)-(6/π^2)*(I/((u z:ℝ)*v z))) by ring,abs_mul]
    exact (mul_le_mul_of_nonneg_left (h.primitive ab AB up vp) (abs_nonneg _)).trans
      (scale_cross c0 l0 up vp (wt.trans (Nat.cast_le.mpr gu)) (wt.trans (Nat.cast_le.mpr gv)))
  have num:((hurwitzDeterminantTriples n).card:ℝ)≤Q^3*(n:ℝ)^ε:=by
    have t:=pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _) (divs n np.ne') 3
    rw [mul_pow,←rpow_mul_natCast (Nat.cast_nonneg n),show ε/3*(3:ℕ)=ε by push_cast;ring] at t
    apply le_trans _ t;exact_mod_cast card_budget n
  rw [sum_decomposition np,hurwitzMeanDeterminant,←hurwitz_determinant_triple_mass np,
    mul_sum,sum_mul,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun z hz=>one z hz)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right num (by positivity)).trans_eq (by dsimp [L];ring)

end YoungWu
end

-- CrossMeanChord
section
open Real MeasureTheory Finset
open scoped Classical
namespace YoungWu

noncomputable def hurwitzCrossChordWindow (m δ x X y Y:ℝ) (s:Bool) (k l:ℝ):ℝ:=
  hurwitzDeterminantLength k l m s (max x k) X y (min Y (l-δ))/k

private noncomputable def upper (δ y Y:ℝ) (s:Bool) (l:ℝ):ℝ:=
  if s then -(y/l) else min Y (l-δ)/l
private noncomputable def lower (δ y Y:ℝ) (s:Bool) (l:ℝ):ℝ:=
  if s then -(min Y (l-δ)/l) else y/l

private theorem chord_eq {k l:ℝ} (kp:0<k) (lp:0<l) (m δ x X y Y:ℝ) (s:Bool):
    hurwitzCrossChordWindow m δ x X y Y s k l=
      max 0 (min ((X-m/l)/k) (upper δ y Y s l)-
        max (max ((x-m/l)/k) (1+(-m/l)/k)) (lower δ y Y s l)):=by
  let f:ℝ→ℝ:=fun v=>(v-m/l)/k
  have mono:Monotone f:=fun _ _ h=>div_le_div_of_nonneg_right (sub_le_sub h le_rfl) kp.le
  have diff (a b:ℝ):(a-b)/k=f a-f b:=by dsimp only [f];ring
  have plus (v:ℝ):f ((m+k*v)/l)=v/l:=by dsimp only [f];field_simp;ring
  have minus (v:ℝ):f ((m+ -(k*v))/l)= -(v/l):=by dsimp only [f];field_simp;ring
  have fk:f k=1+(-m/l)/k:=by dsimp only [f];field_simp;ring
  rw [hurwitzCrossChordWindow,hurwitzDeterminantLength,hurwitzDeterminantLower,hurwitzDeterminantUpper,
    ←max_div_div_right kp.le,zero_div,diff,mono.map_min,mono.map_max,mono.map_max,fk]
  cases s <;>simp only [upper,lower,Bool.false_eq_true,ite_false,ite_true,plus,minus] <;> rfl

private noncomputable def clip (x:ℝ):ℝ:=max (-1) (min 1 x)
private theorem clip_mono:Monotone clip:=fun _ _ h=>max_le_max le_rfl (min_le_min le_rfl h)
private theorem clip_abs (x:ℝ):|clip x|≤1:=
  abs_le.mpr ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩

private theorem clip_diff {u v:ℝ} (hu:u≤1) (hv:-1≤v):
    max 0 (u-v)=max 0 (clip u-clip v):=by
  rcases le_total v u with e|e
  · rw [clip,clip,min_eq_right hu,min_eq_right (e.trans hu),max_eq_right (hv.trans e),max_eq_right hv]
  · rw [max_eq_left (sub_nonpos.mpr e),max_eq_left (sub_nonpos.mpr (clip_mono e))]

private theorem clipped_eq {k l δ y:ℝ} (kp:0<k) (lp:0<l) (d0:0≤δ) (y0:0≤y) (m x X Y:ℝ) (s:Bool):
    hurwitzCrossChordWindow m δ x X y Y s k l=
      max 0 (min (clip ((X-m/l)/k)) (clip (upper δ y Y s l))-
        max (max (clip ((x-m/l)/k)) (clip (1+(-m/l)/k))) (clip (lower δ y Y s l))):=by
  have a:0≤y/l:=by positivity
  have b:min Y (l-δ)/l≤1:=(div_le_one lp).mpr ((min_le_right ..).trans (sub_le_self _ d0))
  have ub:upper δ y Y s l≤1:=by cases s <;>simp [upper] <;>linarith only [a,b]
  have lb:-1≤lower δ y Y s l:=by cases s <;>simp [lower] <;>linarith only [a,b]
  rw [chord_eq kp lp,clip_diff ((min_le_right ..).trans ub) (lb.trans (le_max_right ..)),
    clip_mono.map_min,clip_mono.map_max,clip_mono.map_max]

private theorem atom (a b:ℝ):HurwitzCrossControl 1 (fun x=>clip (a+b/x)):=by
  rcases le_total 0 b with h|h
  · refine HurwitzCrossControl.of_antitone zero_le_one (by unfold clip;fun_prop) (fun _ _=>clip_abs _) ?_
    intro x hx y _ xy
    exact clip_mono (add_le_add le_rfl (div_le_div_of_nonneg_left h hx xy))
  · refine HurwitzCrossControl.of_monotone zero_le_one (by unfold clip;fun_prop) (fun _ _=>clip_abs _) ?_
    intro x hx y _ xy
    apply clip_mono
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact add_le_add le_rfl (mul_le_mul_of_nonpos_left (inv_anti₀ hx xy) h)

private theorem const_atom (x:ℝ):HurwitzCrossControl 2 (fun _=>clip x):=
  HurwitzCrossControl.of_monotone (by norm_num) measurable_const
    (fun _ _=>(clip_abs _).trans (by norm_num)) (fun _ _ _ _ _=>le_rfl)

private theorem upper_atom (δ y Y:ℝ) (s:Bool):
    HurwitzCrossControl 2 (fun l=>clip (upper δ y Y s l)):=by
  rw [show (2:ℝ)=1+1 by norm_num]
  cases s
  · apply ((atom 0 Y).inf (atom 1 (-δ))).congr (by unfold upper clip;fun_prop)
    intro l lp
    simp only [upper, Bool.false_eq_true,ite_false,←min_div_div_right lp.le,clip_mono.map_min,zero_add]
    rw [sub_div,div_self lp.ne',neg_div,sub_eq_add_neg]
  · apply ((atom 0 (-y)).inf (atom 0 (-y))).congr (by unfold upper clip;fun_prop)
    intro l _
    simp [upper,neg_div]

private theorem lower_atom (δ y Y:ℝ) (s:Bool):
    HurwitzCrossControl 2 (fun l=>clip (lower δ y Y s l)):=by
  rw [show (2:ℝ)=1+1 by norm_num]
  cases s
  · apply ((atom 0 y).sup (atom 0 y)).congr (by unfold lower clip;fun_prop)
    intro l _
    simp [lower]
  · apply ((atom 0 (-Y)).sup (atom (-1) δ)).congr (by unfold lower clip;fun_prop)
    intro l lp
    have neg_min (a b:ℝ): -(min a b)=max (-a) (-b):=by
      rcases le_total a b with h|h
      · rw [min_eq_left h,max_eq_left (neg_le_neg h)]
      · rw [min_eq_right h,max_eq_right (neg_le_neg h)]
    simp only [lower,ite_true,←min_div_div_right lp.le,neg_min,clip_mono.map_max,zero_add]
    rw [sub_div,div_self lp.ne',neg_div,neg_sub,sub_eq_add_neg,add_comm (δ/l)]

private theorem chord_meas (m δ x X y Y:ℝ) (s:Bool):
    Measurable (Function.uncurry (hurwitzCrossChordWindow m δ x X y Y s)):=by
  cases s <;>unfold Function.uncurry hurwitzCrossChordWindow hurwitzDeterminantLength
    hurwitzDeterminantLower hurwitzDeterminantUpper <;>fun_prop

theorem hurwitz_cross_chord_regular {δ y:ℝ} (d0:0≤δ) (y0:0≤y) (m x X Y:ℝ) (s:Bool):
    HurwitzCrossRegular 7 (hurwitzCrossChordWindow m δ x X y Y s):=by
  have me:=chord_meas m δ x X y Y s
  refine ⟨by norm_num,me,?_,?_⟩
  · intro l lp
    rw [show (7:ℝ)=0+((1+2)+((1+1)+2)) by norm_num]
    apply (HurwitzCrossControl.zero.sup (((atom 0 (X-m/l)).inf (const_atom (upper δ y Y s l))).sub
      (((atom 0 (x-m/l)).sup (atom 1 (-m/l))).sup (const_atom (lower δ y Y s l))))).congr
      (me.comp (measurable_id.prodMk measurable_const))
    intro k kp
    simpa only [Function.comp_apply,Function.uncurry,id_eq,zero_add] using clipped_eq kp lp d0 y0 m x X Y s
  · intro k kp
    rw [show (7:ℝ)=0+((1+2)+((1+1)+2)) by norm_num]
    apply (HurwitzCrossControl.zero.sup (((atom (X/k) (-m/k)).inf (upper_atom δ y Y s)).sub
      (((atom (x/k) (-m/k)).sup (atom 1 (-m/k))).sup (lower_atom δ y Y s)))).congr
      (me.comp (measurable_const.prodMk measurable_id))
    intro l lp
    dsimp only [Function.comp_apply,Function.uncurry,id_eq]
    rw [clipped_eq kp lp d0 y0 m x X Y s,show (X-m/l)/k=X/k+(-m/k)/l by ring,
      show (x-m/l)/k=x/k+(-m/k)/l by ring,show (-m/l)/k=(-m/k)/l by ring]

end YoungWu
end
