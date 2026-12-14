import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part029FkmDivisorTail
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part027SameVariableBoxes
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part009WeightDecay
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part022SignedRayDecay
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part032RelativeMellinVariation
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part015OppositeHaarChord
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part025OppositeIntervalTransform

-- PhysicalOppositeSector
section
open Finset Real
open scoped ComplexConjugate Classical
namespace YoungWu

noncomputable def hurwitzOppositeBoxSet (H V : ℕ) (S : Finset (ℕ×ℕ)) (b d : ℕ×ℕ→ℕ) :
    Finset ((ℕ×ℕ)×(ℕ×ℕ)) :=
  (S.sigma (fun z => ((Ioc H (b z)).filter (fun h => h.Coprime z.1))×ˢ
    ((Ioc V (d z)).filter (fun v => v.Coprime z.2)))).image
    (fun i => ((i.2.1,i.1.1),(i.1.2,i.2.2)))

theorem hurwitz_opposite_box_sum {R : Type*} [AddCommMonoid R] (H V : ℕ) (S : Finset (ℕ×ℕ)) (b d : ℕ×ℕ→ℕ)
    (w : (ℕ×ℕ)×(ℕ×ℕ)→R) :
    (∑ z∈hurwitzOppositeBoxSet H V S b d,w z)=∑ z∈S,
    ∑ h∈(Ioc H (b z)).filter (fun h => h.Coprime z.1),∑ v∈(Ioc V (d z)).filter (fun v => v.Coprime z.2),w ((h,z.1),(z.2,v)) := by
  let f (i : Σ _ : ℕ×ℕ,ℕ×ℕ) := ((i.2.1,i.1.1),(i.1.2,i.2.2))
  have inj : Function.Injective f := by
    rintro ⟨⟨k,u⟩,h,v⟩ ⟨⟨l,a⟩,x,y⟩ eq
    simp only [f,Prod.mk.injEq] at eq
    rcases eq with ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
    rfl
  unfold hurwitzOppositeBoxSet
  rw [sum_image inj.injOn,sum_sigma]
  apply sum_congr rfl;intro z _
  rw [sum_product]

open private nonzero from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation

theorem hurwitz_opposite_box_unit {p H V : ℕ} [Fact p.Prime] {S : Finset (ℕ×ℕ)} {b d : ℕ×ℕ→ℕ}
    (bound : ∀ z∈S,0<z.1 ∧ z.1<p ∧ 0<z.2 ∧ z.2<p ∧ b z<p ∧ d z<p) :
    hurwitzOppositeBoxSet H V S b d⊆hurwitzRayPairs p (p^2) := by
  intro pair hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  obtain ⟨mem,win⟩ := mem_sigma.mp hi
  obtain ⟨h,v⟩ := mem_product.mp win
  obtain ⟨k0,kl,u0,ul,bl,dl⟩ := bound i.1 mem
  have hp := Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp h).1).1
  have vp := Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp v).1).1
  have hl := (mem_Ioc.mp (mem_filter.mp h).1).2.trans_lt bl
  have vl := (mem_Ioc.mp (mem_filter.mp v).1).2.trans_lt dl
  have perp {a b : ℕ} (x : 0<a) (y : 0<b) (ax : a<p) (by' : b<p) (cop : a.Coprime b) : (a,b)∈hurwitzUnitRays p (p^2) :=
    mem_filter.mpr ⟨hurwitz_second_rays_iff.mpr ⟨x,y,cop,(Nat.mul_le_mul ax.le by'.le).trans_eq (pow_two p).symm⟩,nonzero x ax,nonzero y by'⟩
  exact mem_product.mpr ⟨perp hp k0 hl kl (mem_filter.mp h).2,perp u0 vp ul vl (mem_filter.mp v).2.symm⟩

theorem hurwitz_physical_opposite_sector {ε : ℝ} (ep : 0<ε) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] {K U H V : ℕ},0<K → 0<U → 0<H → 0<V →
    (p:ℝ)^(8/7:ℝ)*((K:ℝ)*U)≤(H:ℝ)*V →
    ∀ (S : Finset (ℕ×ℕ)),S⊆Icc K (2*K)×ˢIcc U (2*U) → ∀ (b d : ℕ×ℕ→ℕ),
    (∀ z∈S,z.1<p ∧ z.2<p ∧ H≤b z ∧ b z≤2*H ∧ b z<p ∧ V≤d z ∧ d z≤2*V ∧ d z<p) →
    ∀ s t : Bool,‖hurwitzCenteredPairSum p (hurwitzHyperbolaDensity p) (hurwitzOppositeBoxSet H V S b d)
      s t (hurwitzSignedRayWeight p (p^2))‖≤C*(p:ℝ)^(-(1/14:ℝ)+ε) := by
  obtain ⟨C,cp,E⟩ := hurwitz_opposite_sector_saving ep
  obtain ⟨D,dp,T⟩ := hurwitz_centered_mellin_replacement (by norm_num : (0:ℝ)≤1)
  refine ⟨D+C,by positivity,?_⟩
  intro p _ K U H V kn un hn vn sec S sub b d ok s t
  let F := hurwitzOppositeBoxSet H V S b d
  have good : F⊆hurwitzRayPairs p (p^2) := by
    apply hurwitz_opposite_box_unit
    intro z hz
    obtain ⟨k,u⟩ := mem_product.mp (sub hz)
    obtain ⟨kl,ul,_,_,bl,_,_,dl⟩ := ok z hz
    exact ⟨kn.trans_le (mem_Icc.mp k).1,kl,un.trans_le (mem_Icc.mp u).1,ul,bl,dl⟩
  let ρ := (hurwitzHyperbolaDensity p:ℂ)
  have pp := Nat.cast_pos (α:=ℝ).mpr (Fact.out : p.Prime).pos
  have p1 : (1:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have norm : ‖ρ‖≤1 := by
    dsimp [ρ,hurwitzHyperbolaDensity];rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_one (by positivity)]
    exact (show (p.totient:ℝ)≤p by exact_mod_cast Nat.totient_le _).trans (by nlinarith)
  let Z := hurwitzCenteredPairSum p ρ F s t
  have t1 := T p F good s t norm
  have m : ‖Z (hurwitzMellinSignedRayWeight p)‖≤C*(p:ℝ)^(-(1/14:ℝ)+ε) := by
    dsimp only [Z,hurwitzCenteredPairSum,F]
    rw [hurwitz_opposite_box_sum]
    exact E p kn un hn vn sec S sub b d ok s t
  have tri := norm_add_le (Z (hurwitzSignedRayWeight p (p^2))-Z (hurwitzMellinSignedRayWeight p)) (Z (hurwitzMellinSignedRayWeight p))
  rw [sub_add_cancel] at tri
  apply tri.trans ((add_le_add (t1.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le p1 (by linarith : -(1:ℝ)≤ -(1/14:ℝ)+ε)) dp)) m).trans_eq ?_)
  ring

end YoungWu
end

-- FiniteOppositeGrid
section
open Finset Real
open scoped Classical
namespace YoungWu
open private polylog_loss grid_card from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices

noncomputable def hurwitzFiniteOppositeBox (p H K V L : ℕ) [Fact p.Prime] (s t : Bool) :=
    hurwitzCenteredPairSum p (hurwitzHyperbolaDensity p)
      (hurwitzOppositeBoxSet H V (Ioc K (2*K)×ˢIoc L (2*L)) (fun _=>2*H) (fun _=>2*V)) s t
      (hurwitzSignedRayWeight p (p^2))

theorem hurwitz_finite_opposite_difference {B : ℝ} (b0 : 0 ≤ B) : ∃ C : ℝ,0 ≤ C ∧
    ∀ (p H K V L : ℕ) [Fact p.Prime],2*H<p → 2*K<p → 2*V<p → 2*L<p → ∀ s t : Bool,
    ‖hurwitzFiniteOppositeBox p H K V L s t-hurwitzFkmSignedBox p H K V L s t‖ ≤ C*(p:ℝ)^(-B) := by
  obtain ⟨C,cp,rep⟩:=hurwitz_centered_mellin_replacement b0
  refine ⟨C,cp,fun p H K V L _ hk kk vv ll s t=>?_⟩
  let F:=hurwitzOppositeBoxSet H V (Ioc K (2*K)×ˢIoc L (2*L)) (fun _=>2*H) (fun _=>2*V)
  have sup : F⊆hurwitzRayPairs p (p^2) := by
    apply hurwitz_opposite_box_unit
    intro z hz
    obtain ⟨m,u⟩:=mem_product.mp hz
    exact ⟨Nat.zero_lt_of_lt (mem_Ioc.mp m).1,((mem_Ioc.mp m).2.trans_lt kk),
      Nat.zero_lt_of_lt (mem_Ioc.mp u).1,((mem_Ioc.mp u).2.trans_lt ll),hk,vv⟩
  have p1 : (1:ℝ)≤p := by exact_mod_cast (Fact.out:p.Prime).one_le
  have norm : ‖(hurwitzHyperbolaDensity p:ℂ)‖ ≤ 1 := by
    dsimp [hurwitzHyperbolaDensity];rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),div_le_one (by positivity)]
    exact (show (p.totient:ℝ)≤p by exact_mod_cast Nat.totient_le _).trans (by nlinarith)
  have eq : hurwitzCenteredPairSum p (hurwitzHyperbolaDensity p) F s t (hurwitzMellinSignedRayWeight p)=
      hurwitzFkmSignedBox p H K V L s t := by
    unfold hurwitzCenteredPairSum F;rw [hurwitz_opposite_box_sum,sum_product];rfl
  unfold hurwitzFiniteOppositeBox
  rw [←eq]
  exact rep p F sup s t norm

noncomputable def hurwitzFiniteOppositeGridValue (p : ℕ) [Fact p.Prime] (i : HurwitzFkmGridIndex) (s t : Bool) :=
    hurwitzFiniteOppositeBox p (2^i.1.1) (2^i.1.2) (2^i.2.1) (2^i.2.2) s t

theorem hurwitz_finite_opposite_grid {ε : ℝ} (ep : 0<ε) (A : ℕ) {D : ℝ} (d1 : 1 ≤ D) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] {δ : ℝ},0 ≤ δ → δ ≤ 1 →
      ∀ (S : Finset HurwitzFkmGridIndex) (s t : HurwitzFkmGridIndex→Bool),
      (∀ i∈S,∃ W T : ℝ,1 ≤ W ∧ 0 ≤ T ∧ W ≤ D*(1+log p)^A ∧ T ≤ D*(1+log p)^A ∧
         (HurwitzFkmGridCell p W T δ i ∨ HurwitzKswxGridCell p W T δ i)) →
      (∑ i∈S,‖hurwitzFiniteOppositeGridValue p i (s i) (t i)‖) ≤ C*(p:ℝ)^(-δ/3+ε) := by
  classical
  obtain ⟨B,bp,fkm⟩:=hurwitz_fkm_dyadic_grid ep A d1
  obtain ⟨C,cp,ks⟩:=hurwitz_kswx_dyadic_grid ep A d1
  obtain ⟨T,tp,tail⟩:=hurwitz_finite_opposite_difference (by norm_num : (0:ℝ) ≤ 2)
  obtain ⟨G,gp,l⟩:=polylog_loss 4 (by norm_num : (0:ℝ)<1)
  let R:=(1+1/log 2)^4
  have rp : 0 ≤ R := by dsimp only [R];positivity
  refine ⟨R*G*T+(B+C),by positivity,fun p _ {δ} d0 du S s t valid=>?_⟩
  let Z:=D*(1+log (p:ℝ))^A
  let good (i : HurwitzFkmGridIndex) := ∃ W T : ℝ,1 ≤ W ∧ 0 ≤ T ∧ W ≤ Z ∧ T ≤ Z ∧ HurwitzFkmGridCell p W T δ i
  let X:=S.filter good
  let Y:=S\X
  let gain:=(p:ℝ)^(-δ/3+ε)
  have sub : X⊆S := filter_subset ..
  have a : ∑ i∈X,‖hurwitzFkmGridValue p i (s i) (t i)‖ ≤ B*gain := fkm p d0 du X s t (fun i hi=>(mem_filter.mp hi).2)
  have b : ∑ i∈Y,‖hurwitzFkmGridValue p i (s i) (t i)‖ ≤ C*gain := by
    apply ks p d0 du Y s t
    intro i hi
    obtain ⟨si,xi⟩:=mem_sdiff.mp hi
    obtain ⟨w,t,w1,t0,wz,tz,h|h⟩:=valid i si
    · exact False.elim (xi (mem_filter.mpr ⟨si,w,t,w1,t0,wz,tz,h⟩))
    · exact ⟨w,t,w1,t0,wz,tz,h⟩
  have g : (∑ i∈S,‖hurwitzFkmGridValue p i (s i) (t i)‖) ≤ (B+C)*gain := by
    rw [←sum_sdiff sub,add_mul];exact (add_le_add b a).trans_eq (add_comm ..)
  have ends (i) (hi:i∈S) : 2*2^i.1.1<p ∧ 2*2^i.1.2<p ∧ 2*2^i.2.1<p ∧ 2*2^i.2.2<p := by
    obtain ⟨_,_,_,_,_,_,h|h⟩:=valid i hi
    all_goals rcases h with h|h
    all_goals first | exact ⟨h.longLeft,h.shortLeft,h.longRight,h.shortRight⟩ | exact ⟨h.longRight,h.shortRight,h.longLeft,h.shortLeft⟩
  have p0:=Nat.cast_pos (α:=ℝ).mpr (Fact.out:p.Prime).pos
  have p1 : (1:ℝ)≤p := by exact_mod_cast (Fact.out:p.Prime).one_le
  have card' : (S.card:ℝ) ≤ R*G*(p:ℝ) := by
    apply (grid_card S ends).trans
    have q:=l p1;rw [rpow_one] at q
    exact (mul_le_mul_of_nonneg_left q rp).trans_eq (by ring)
  have point (i) (hi:i∈S) : ‖hurwitzFiniteOppositeGridValue p i (s i) (t i)‖ ≤
       T*(p:ℝ)^(-(2:ℝ))+‖hurwitzFkmGridValue p i (s i) (t i)‖ := by
    obtain ⟨v,w,x,y⟩:=ends i hi
    have e:=tail p _ _ _ _ v w x y (s i) (t i)
    let w:=hurwitzFiniteOppositeGridValue p i (s i) (t i)
    let m:=hurwitzFkmGridValue p i (s i) (t i)
    have h:=norm_add_le (w-m) m
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add e le_rfl)
  have exp : (p:ℝ)^(-(1:ℝ)) ≤ gain := rpow_le_rpow_of_exponent_le p1 (show -(1:ℝ) ≤ -δ/3+ε by linarith)
  calc
    _ ≤ _ := sum_le_sum point
    _ = (S.card:ℝ)*(T*(p:ℝ)^(-(2:ℝ)))+∑ i∈S,‖hurwitzFkmGridValue p i (s i) (t i)‖ := by simp only [sum_add_distrib,sum_const,nsmul_eq_mul]
    _ ≤ (R*G*(p:ℝ))*(T*(p:ℝ)^(-(2:ℝ)))+(B+C)*gain := add_le_add (mul_le_mul_of_nonneg_right card' (by positivity)) g
    _ = R*G*T*(p:ℝ)^(-(1:ℝ))+(B+C)*gain := by rw [rpow_neg p0.le,rpow_neg p0.le,rpow_two,rpow_one];field_simp
    _ ≤ R*G*T*gain+(B+C)*gain := add_le_add (mul_le_mul_of_nonneg_left exp (by positivity)) le_rfl
    _ = _ := (add_mul ..).symm
end YoungWu
end

-- LowRegularGeometry
section
open Real Finset
namespace YoungWu

structure HurwitzLowRegularCell (p H K V L:ℕ) (B:ℝ) : Prop where
  leftLong : 2*H<p
  leftShort : 2*K<p
  rightLong : 2*V<p
  rightShort : 2*L<p
  leftLower : (p:ℝ)≤B*((H:ℝ)*K)
  rightLower : (p:ℝ)≤B*((V:ℝ)*L)
  leftUpper : (H:ℝ)*K≤B*p
  rightUpper : (V:ℝ)*L≤B*p
  leftCap : (K:ℝ)≤(p:ℝ)^(8/25:ℝ)
  rightCap : (L:ℝ)≤(p:ℝ)^(8/25:ℝ)

theorem hurwitz_low_regular_dichotomy {p H K V L:ℕ} [Fact p.Prime] {B:ℝ}
    (b1:1≤B) (budget:8*B≤(p:ℝ)^(1/1000:ℝ))
    (hp:0<H) (kp:0<K) (vp:0<V) (lp:0<L) (z:HurwitzLowRegularCell p H K V L B) :
    (p:ℝ)^(8/7:ℝ)*((K:ℝ)*L)≤(H:ℝ)*V ∨ HurwitzFkmDirectedCell p H K V L (4*B) (B^2) (1/200) := by
  let P (x:ℝ):=(p:ℝ)^x
  have pp:=Nat.cast_pos (α:=ℝ).mpr (Fact.out:p.Prime).pos
  have p1:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have mono {x y:ℝ} (h:x≤y):P x≤P y:=rpow_le_rpow_of_exponent_le p1 h
  have prod (x y:ℝ):P x*P y=P (x+y):=(rpow_add pp ..).symm
  have pos (x:ℝ):0<P x:=rpow_pos_of_pos pp _
  have one:P 1=(p:ℝ):=rpow_one _
  have b0:=zero_lt_one.trans_le b1
  have b:P (1/1000)≥B:=by change B≤(p:ℝ)^(1/1000:ℝ);linarith
  have twice:2≤P (1/1000):=by dsimp only [P];linarith
  have hr:=Nat.cast_pos (α:=ℝ).mpr hp;have kr:=Nat.cast_pos (α:=ℝ).mpr kp
  have vr:=Nat.cast_pos (α:=ℝ).mpr vp;have lr:=Nat.cast_pos (α:=ℝ).mpr lp
  have mass:(p:ℝ)^2≤B^2*((H:ℝ)*K*V*L):=by
    have v:=mul_le_mul z.leftLower z.rightLower pp.le (by positivity)
    nlinarith only [v]
  have long {h k:ℕ} (k0:0<(k:ℝ)) (cap:(k:ℝ)≤P (8/25)) (minn:(p:ℝ)≤B*((h:ℝ)*k)) :
      P (2/3)≤(h:ℝ) := by
    have upper:(B*(k:ℝ))*P (2/3)≤(p:ℝ):=by
      apply (mul_le_mul_of_nonneg_right (mul_le_mul b cap k0.le (pos _).le) (pos _).le).trans
      rw [prod,prod,←one];apply mono;norm_num
    exact le_of_mul_le_mul_left (show (B*(k:ℝ))*P (2/3)≤(B*(k:ℝ))*(h:ℝ) by
      apply upper.trans (minn.trans_eq (by ring))) (mul_pos b0 k0)
  have HL:=long kr z.leftCap z.leftLower
  have VL:=long lr z.rightCap z.rightLower
  have twiceShort {k:ℕ} (cap:(k:ℝ)≤P (8/25)) : ((2*k:ℕ):ℝ)≤P (13/40):=by
    push_cast
    apply (mul_le_mul twice cap (Nat.cast_nonneg _) (pos _).le).trans
    rw [prod];apply mono;norm_num
  by_cases small:(K:ℝ)≤P (1/10) ∨ (L:ℝ)≤P (1/10)
  · left
    have kl:(K:ℝ)*L≤P (21/50):=by
      rcases small with left|right
      · apply (mul_le_mul left z.rightCap lr.le (pos _).le).trans_eq
        rw [prod];congr 1;norm_num
      · apply (mul_le_mul z.leftCap right lr.le (pos _).le).trans_eq
        rw [prod];congr 1;norm_num
    have near:B*((K:ℝ)*L)≤P (3/7):=by
      apply (mul_le_mul b kl (by positivity) (pos _).le).trans
      rw [prod];apply mono;norm_num
    have bound : P (8/7)*(B*((K:ℝ)*L))^2≤(p:ℝ)^2:=by
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) near 2) (pos _).le).trans_eq
      rw [sq (P (3/7)),prod,prod,show (8/7:ℝ)+(3/7+3/7)=2 by norm_num];exact rpow_two _
    have cancel:0<B^2*((K:ℝ)*L):=by positivity
    apply le_of_mul_le_mul_right (show (P (8/7)*((K:ℝ)*L))*(B^2*((K:ℝ)*L))≤((H:ℝ)*V)*(B^2*((K:ℝ)*L)) by
      nlinarith only [bound,mass]) cancel
  · right
    have sk:P (1/10)≤(K:ℝ):=le_of_lt (lt_of_not_ge (fun e=>small (Or.inl e)))
    have sl:P (1/10)≤(L:ℝ):=le_of_lt (lt_of_not_ge (fun e=>small (Or.inr e)))
    refine ⟨z.leftLong,z.leftShort,z.rightLong,z.rightShort,?_,?_,?_,mass,?_,?_,?_⟩
    · have g:=mul_le_mul (twiceShort z.leftCap) (twiceShort z.rightCap) (Nat.cast_nonneg _) (pos _).le
      have h:=mul_le_mul HL VL (pos _).le hr.le
      have e:= (show P (13/40)*P (13/40)≤P (2/3)*P (2/3) by rw [prod,prod];apply mono;norm_num)
      exact_mod_cast g.trans (e.trans h)
    · push_cast;nlinarith only [z.leftUpper]
    · push_cast;nlinarith only [z.rightUpper]
    · apply (show 2*(4*B)=8*B by ring).le.trans (budget.trans _)
      apply mono;norm_num
    · exact ⟨(mono (by norm_num)).trans HL,(mono (by norm_num)).trans sk,(mono (by norm_num)).trans VL,(mono (by norm_num)).trans sl⟩
    · exact ⟨13/40,13/40,twiceShort z.leftCap,twiceShort z.rightCap,by norm_num,by norm_num⟩

theorem hurwitz_low_log_conductor (A:ℕ) : ∃ N:ℕ,∀ p≥N,1≤p → 8*(1+log (p:ℝ))^A≤(p:ℝ)^(1/1000:ℝ) := by
  obtain ⟨M,m⟩:=hurwitz_window_large_conductor (A*2000)
  refine ⟨max M (8^2000),fun p big pp=>?_⟩
  have p1:1≤(p:ℝ):=by exact_mod_cast pp
  have pr:=zero_lt_one.trans_le p1
  let L:=1+log (p:ℝ)
  have lp:0≤L:=by dsimp only [L];linarith [log_nonneg p1]
  have y:L^(A*2000)≤p:=m p ((le_max_left ..).trans big)
  have x:(8:ℝ)^2000≤p:=by exact_mod_cast ((le_max_right ..).trans big : 8^2000≤p)
  have root {q:ℝ} (q0:0≤q) (qh:q^2000≤p):q≤(p:ℝ)^(1/2000:ℝ):=by
    apply le_trans _ (rpow_le_rpow (pow_nonneg q0 _) qh (by norm_num : 0≤(1/2000:ℝ)))
    rw [←rpow_natCast_mul q0];norm_num
  have first:=root (by norm_num:0≤(8:ℝ)) x
  rw [pow_mul] at y
  have second:=root (pow_nonneg lp _) y
  apply (mul_le_mul first second (pow_nonneg lp _) (by positivity)).trans_eq
  rw [←rpow_add pr];norm_num

end YoungWu
end

-- LowRegularGrid
section
open Finset Real
open scoped Classical
namespace YoungWu
open private grid_card polylog_loss from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices

private theorem short_sector {ε:ℝ} (ep:0<ε) :
    ∃C:ℝ,0≤C ∧ ∀ (p H K V L:ℕ) [Fact p.Prime],0<H → 0<K → 0<V → 0<L →
      2*H<p → 2*K<p → 2*V<p → 2*L<p → (p:ℝ)^(8/7:ℝ)*((K:ℝ)*L)≤(H:ℝ)*V →
      ∀s t:Bool,‖hurwitzFiniteOppositeBox p H K V L s t‖≤C*(p:ℝ)^(-(1/14:ℝ)+ε) := by
  obtain ⟨C,c0,h⟩:=hurwitz_physical_opposite_sector ep
  refine ⟨C,c0,fun p H K V L _ hp kp vp lp ph pk pv pl condition s t=>?_⟩
  exact h p kp lp hp vp condition (Ioc K (2*K)×ˢIoc L (2*L))
    (product_subset_product Ioc_subset_Icc_self Ioc_subset_Icc_self) (fun _=>2*H) (fun _=>2*V)
    (fun z hz=>by obtain ⟨k,l⟩:=mem_product.mp hz;exact ⟨(mem_Ioc.mp k).2.trans_lt pk,(mem_Ioc.mp l).2.trans_lt pl,by omega,le_rfl,ph,by omega,le_rfl,pv⟩) s t

private theorem large_grid (A:ℕ) : ∃ N:ℕ,∃ C:ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime],N≤p →
    ∀(S:Finset HurwitzFkmGridIndex) (s t:HurwitzFkmGridIndex→Bool),
    (∀i∈S,∃ B:ℝ,1≤B ∧ B≤(1+log (p:ℝ))^A ∧
       HurwitzLowRegularCell p (2^i.1.1) (2^i.1.2) (2^i.2.1) (2^i.2.2) B) →
    (∑i∈S,‖hurwitzFiniteOppositeGridValue p i (s i) (t i)‖)≤C*(p:ℝ)^(-(1/1200:ℝ)) := by
  obtain ⟨N,nb⟩:=hurwitz_low_log_conductor A
  obtain ⟨G,g0,grid⟩:=hurwitz_finite_opposite_grid (by norm_num : 0<(1/1200:ℝ)) (A*2) (by norm_num : (1:ℝ)≤4)
  obtain ⟨U,u0,wu⟩:=short_sector (by norm_num : 0<(1/100:ℝ))
  obtain ⟨X,x0,logpay⟩:=polylog_loss 4 (by norm_num : 0<(1/100:ℝ))
  let D:ℝ:=(1+1/log 2)^4
  have d0:0≤D:=by dsimp [D];positivity
  refine ⟨N,G+D*X*U,by positivity,fun p _ nP S s t mem=>?_⟩
  have pp:=Nat.cast_pos (α:=ℝ).mpr (Fact.out:p.Prime).pos
  have p1:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  let L:=1+log (p:ℝ)
  have l1:1≤L:=by dsimp [L];linarith [log_nonneg p1]
  have l0:=zero_le_one.trans l1
  let sector (i:HurwitzFkmGridIndex):Prop := (p:ℝ)^(8/7:ℝ)*(((2^i.1.2:ℕ):ℝ)*(2^i.2.2:ℕ))≤((2^i.1.1:ℕ):ℝ)*(2^i.2.1:ℕ)
  let S₀:=S.filter sector
  let S₁:=S\S₀
  have w (i:HurwitzFkmGridIndex) (hi:i∈S₀) :
      ‖hurwitzFiniteOppositeGridValue p i (s i) (t i)‖≤U*(p:ℝ)^(-(1/14:ℝ)+1/100) := by
    obtain ⟨B,_,_,z⟩:=mem i (mem_filter.mp hi).1
    exact wu p _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity)
      z.leftLong z.leftShort z.rightLong z.rightShort (mem_filter.mp hi).2 _ _
  have ss:(S₀.card:ℝ)≤D*X*(p:ℝ)^(1/100:ℝ) := by
    have q:=grid_card S₀ (fun i hi=>by obtain ⟨B,_,_,z⟩:=mem i (mem_filter.mp hi).1;exact ⟨z.leftLong,z.leftShort,z.rightLong,z.rightShort⟩)
    exact q.trans ((mul_le_mul_of_nonneg_left (logpay p1) d0).trans_eq (by ring))
  have first : (∑i∈S₀,‖hurwitzFiniteOppositeGridValue p i (s i) (t i)‖)≤D*X*U*(p:ℝ)^(-(1/1200:ℝ)) := by
    apply (sum_le_sum w).trans
    rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right ss (by positivity : 0≤U*(p:ℝ)^(-(1/14:ℝ)+1/100))).trans
    calc
      _ = D*X*U*((p:ℝ)^(1/100:ℝ)*(p:ℝ)^(-(1/14:ℝ)+1/100)) := by ring
      _ ≤ _ := by rw [←rpow_add pp];gcongr;norm_num
  have other:=grid p (δ:=1/200) (by norm_num) (by norm_num) S₁ s t (fun i hi=>by
    obtain ⟨si,neg⟩:=mem_sdiff.mp hi
    obtain ⟨B,b1,bL,z⟩:=mem i si
    have cap:8*B≤(p:ℝ)^(1/1000:ℝ):=(mul_le_mul_of_nonneg_left bL (by norm_num)).trans (nb p nP (Fact.out:p.Prime).one_le)
    have g:=hurwitz_low_regular_dichotomy b1 cap (by positivity) (by positivity) (by positivity) (by positivity) z
    rcases g with old|fkm
    · exact False.elim (neg (mem_filter.mpr ⟨si,old⟩))
    · refine ⟨4*B,B^2,by linarith,by positivity,?_,?_,Or.inl (Or.inl fkm)⟩
      · apply mul_le_mul_of_nonneg_left (bL.trans _) (by norm_num);apply pow_le_pow_right₀ l1;omega
      · change B^2≤4*L^(A*2)
        rw [pow_mul];apply (pow_le_pow_left₀ (zero_le_one.trans b1) bL 2).trans
        nlinarith only [sq_nonneg (L^A)])
  rw [show (-(1/200:ℝ))/3+1/1200= -(1/1200:ℝ) by norm_num] at other
  have all:=add_le_add other first
  rw [←sum_sdiff (show S₀⊆S from filter_subset ..)]
  exact all.trans_eq (by ring)

private noncomputable def finite_price (p:ℕ) : ℝ :=
  if hp:p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    let R:=range p
    (p:ℝ)^(1/1200:ℝ)*∑i∈(R×ˢR)×ˢ(R×ˢR),∑ s:Bool,∑ t:Bool,‖hurwitzFiniteOppositeGridValue p i s t‖
  else 0

private theorem finite_pos (p:ℕ):0≤finite_price p:=by unfold finite_price;split <;> positivity

theorem hurwitz_low_regular_grid (A:ℕ) : ∃C:ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime],
    ∀(S:Finset HurwitzFkmGridIndex) (s t:HurwitzFkmGridIndex→Bool),
    (∀i∈S,∃ B:ℝ,1≤B ∧ B≤(1+log (p:ℝ))^A ∧
       HurwitzLowRegularCell p (2^i.1.1) (2^i.1.2) (2^i.2.1) (2^i.2.2) B) →
    (∑i∈S,‖hurwitzFiniteOppositeGridValue p i (s i) (t i)‖)≤C*(p:ℝ)^(-(1/1200:ℝ)) := by
  obtain ⟨N,C,c0,big⟩:=large_grid A
  let D:=∑q∈range N,finite_price q
  have d0:0≤D:=sum_nonneg (fun q _=>finite_pos q)
  refine ⟨C+D,add_nonneg c0 d0,fun p _ S s t mem=>?_⟩
  have pp:=Nat.cast_pos (α:=ℝ).mpr (Fact.out:p.Prime).pos
  have px:=rpow_pos_of_pos pp (1/1200:ℝ)
  by_cases good:N≤p
  · exact (big p good S s t mem).trans (mul_le_mul_of_nonneg_right (by linarith) (rpow_nonneg pp.le _))
  · let I:=(range p×ˢrange p)×ˢ(range p×ˢrange p)
    have geom {i:ℕ} (e:2*2^i<p):i∈range p:=by have :=Nat.lt_two_pow_self (n:=i);apply mem_range.mpr;omega
    have sub:S⊆I:=fun i hi=>by
      obtain ⟨B,_,_,z⟩:=mem i hi
      exact mem_product.mpr ⟨mem_product.mpr ⟨geom z.leftLong,geom z.leftShort⟩,mem_product.mpr ⟨geom z.rightLong,geom z.rightShort⟩⟩
    let w (i:HurwitzFkmGridIndex) (a b:Bool):=‖hurwitzFiniteOppositeGridValue p i a b‖
    have hz (i:HurwitzFkmGridIndex) (a b:Bool):0≤w i a b:=norm_nonneg _
    have hi: (∑i∈S,w i (s i) (t i))≤∑i∈I,∑a:Bool,∑b:Bool,w i a b:=by
      apply (sum_le_sum (fun i (_:i∈S)=>(single_le_sum (fun b _=>hz i (s i) b) (mem_univ (t i))).trans
        (single_le_sum (fun a _=>sum_nonneg (fun b _=>hz i a b)) (mem_univ (s i))))).trans
      exact sum_le_sum_of_subset_of_nonneg sub (fun i _ _=>sum_nonneg (fun a _=>sum_nonneg (fun b _=>hz i a b)))
    have dp:finite_price p≤D:=single_le_sum (fun q _=>finite_pos q) (mem_range.mpr (lt_of_not_ge good))
    rw [finite_price,dite_eq_left (Fact.out:p.Prime)] at dp
    change (p:ℝ)^(1/1200:ℝ)*(∑i∈I,∑a:Bool,∑b:Bool,w i a b)≤D at dp
    rw [rpow_neg pp.le,←div_eq_mul_inv,le_div_iff₀ px]
    apply le_trans _ (show D≤C+D by linarith)
    exact (mul_le_mul_of_nonneg_right hi px.le).trans ((mul_comm ..).le.trans dp)

theorem hurwitz_low_or_separated_or_large {P x y:ℝ} (p1:1≤P) :
    max x y≤P^(8/25:ℝ) ∨ min x y*P^(1/100:ℝ) ≤ max x y ∨ P^(31/100:ℝ) < min x y := by
  by_cases h:max x y≤P^(8/25:ℝ)
  · exact Or.inl h
  by_cases s:min x y*P^(1/100:ℝ) ≤ max x y
  · exact Or.inr (Or.inl s)
  right;right
  have pp:=zero_lt_one.trans_le p1
  by_contra hm
  have mul := mul_le_mul_of_nonneg_right (le_of_not_gt hm) (rpow_nonneg pp.le (1/100:ℝ))
  rw [←rpow_add pp,show (31/100:ℝ)+1/100=8/25 by norm_num] at mul
  exact (not_lt_of_ge mul) ((lt_of_not_ge h).trans (lt_of_not_ge s))

end YoungWu
end

-- AxialCollision
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu
open private primitive_le_raw from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part027SameVariableBoxes
open private swap_unit from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part027SameVariableBoxes

theorem hurwitz_axial_distinct_collision {ε:ℝ} (ep:0<ε) :
    ∃ C:ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime] (S : Finset ((ℕ×ℕ)×(ℕ×ℕ))),
    S⊆hurwitzRayPairs p (p^2) →
    (∀ z∈S,z.1≠z.2 ∧ (z.1=(1,1) ∨ z.2=(1,1))) →
    hurwitzRayAbsoluteBucket p (p^2) S≤C*(p:ℝ)^(-(1/4:ℝ)+ε) := by
  obtain ⟨A,a0,F⟩:=hurwitz_primitive_absolute_bucket_saving ep
  obtain ⟨B,b0,G⟩:=hurwitz_far_ray_absolute_decay (by norm_num : (0:ℝ)<1/2)
  refine ⟨A+B,by positivity,?_⟩;intro p _ S sub axis
  let P (z : (ℕ×ℕ)×(ℕ×ℕ)):=hurwitzPrimitiveCrossArea z≤(p:ℝ)^(2-2*(1/4:ℝ))
  let V:=S.filter P;let U:=S.filter (fun z=>¬P z)
  have low:=F p (by norm_num : (0:ℝ)≤1/4) V (fun z hz=>⟨sub (mem_filter.mp hz).1,(axis z (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩)
  have one:hurwitzRayArea (1,1)=1:=by norm_num [hurwitzRayArea]
  have far (z : _) (hz:z∈U) : (p:ℝ)^(1+1/2:ℝ)≤hurwitzRayArea z.1 ∨ (p:ℝ)^(1+1/2:ℝ)≤hurwitzRayArea z.2:=by
    obtain ⟨m,o⟩:=mem_filter.mp hz
    have bound:=(lt_of_not_ge o).le.trans (primitive_le_raw z)
    change (p:ℝ)^(2-2*(1/4:ℝ))≤_ at bound
    rw [show (2-2*(1/4:ℝ))=1+1/2 by norm_num] at bound
    rcases (axis z m).2 with x|x
    · exact Or.inr (by simpa only [x,one,one_mul] using bound)
    · exact Or.inl (by simpa only [x,one,mul_one] using bound)
  have high:=G p U ((filter_subset ..).trans sub) far
  have pw: (p:ℝ)^(-(3:ℝ))≤(p:ℝ)^(-(1/4:ℝ)+ε):=rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fact.out:p.Prime).one_le) (by linarith only [ep])
  have eq:=hurwitz_absolute_partition p (p^2) S V U P (fun _=>mem_filter) (fun _=>mem_filter)
  rw [←eq]
  exact (add_le_add low (high.trans (mul_le_mul_of_nonneg_left pw b0))).trans_eq (by ring)

noncomputable def hurwitzNonsquareRays (p:ℕ) := (hurwitzUnitRays p (p^2)).erase (1,1)

theorem hurwitz_nonsquare_orientations (p:ℕ) [Fact p.Prime] :
    hurwitzNonsquareRays p=hurwitzForwardRays p ∪ (hurwitzForwardRays p).image Prod.swap := by
  ext v
  constructor
  · intro hv
    obtain ⟨nu,mem⟩:=mem_erase.mp hv
    have unequal:v.1≠v.2:=by
      intro h;have co:=(hurwitz_second_ray_facts (mem_filter.mp mem).1).2.2.1
      rw [h,Nat.coprime_self] at co
      exact nu (Prod.ext (h.trans co) co)
    rcases lt_or_gt_of_ne unequal with l|r
    · exact mem_union_right _ (mem_image.mpr ⟨v.swap,mem_filter.mpr ⟨swap_unit mem,l⟩,Prod.swap_swap _⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,r⟩)
  · intro hv
    rcases mem_union.mp hv with a|b
    · obtain ⟨mem,lt⟩:=mem_filter.mp a
      exact mem_erase.mpr ⟨fun h=>by rw [h] at lt;exact (lt_irrefl 1) lt,mem⟩
    · obtain ⟨w,hw,rfl⟩:=mem_image.mp b
      obtain ⟨mem,lt⟩:=mem_filter.mp hw
      exact mem_erase.mpr ⟨fun h=>by have eq:=congrArg Prod.swap h;change w=(1,1) at eq;rw [eq] at lt;exact (lt_irrefl 1) lt,swap_unit mem⟩
end YoungWu
end

-- TwoAxisLayer
section
open Finset Real
namespace YoungWu

noncomputable def hurwitzTwoAxisLayerChord (p K L : ℕ) (m : ℤ) (s : Bool) (x X y Y : ℕ) (u v : ℝ) :=
  let H := (p:ℝ)/L
  let J := (p:ℝ)/K
  hurwitzNormalizedChord u v (m:ℝ) s (x/H) (X/H) (y/J) (Y/J)

theorem hurwitz_two_axis_rounding_sum : ∃ A : ℝ,0 ≤ A ∧ ∀(K L : ℕ),0<K → 0<L →
    (∑ k∈Ioc K (2*K),∑ l∈Ioc L (2*L),2*(k.divisors.card:ℝ)*l.divisors.card) ≤
    A*(K:ℝ)*L*(log (4*K:ℝ))^2*(log (4*L:ℝ))^2 := by
  obtain ⟨D,d0,F⟩ := FouvryRadziwill.sum_tau_pow_le 1
  refine ⟨8*D^2,by positivity,fun K L kp lp=>?_⟩
  have each (K : ℕ) (kp : 0<K) : (∑ k∈Ioc K (2*K),(k.divisors.card:ℝ)) ≤ D*(2*K)*(log (4*K:ℝ))^2 := by
    let S := Ioc K (2*K)
    have h := F ((2*K:ℕ):ℝ) (by exact_mod_cast (show 1 ≤ 2*K by omega))
    simp only [Nat.floor_natCast,pow_one] at h
    have sub : S⊆Icc 1 (2*K) := fun i hi=>mem_Icc.mpr ⟨by have := (mem_Ioc.mp hi).1;omega,(mem_Ioc.mp hi).2⟩
    apply (sum_le_sum_of_subset_of_nonneg sub (fun i _ _=>Nat.cast_nonneg (α:=ℝ) i.divisors.card)).trans
    change (∑ j∈Icc 1 (2*K),hurwitzTau j) ≤ _ at h
    simpa only [Nat.cast_mul,Nat.cast_ofNat,show (2:ℝ)*(2*K)=4*K by ring] using h
  have box : (∑ k∈Ioc K (2*K),∑ l∈Ioc L (2*L),2*(k.divisors.card:ℝ)*l.divisors.card)=2*((∑ k∈Ioc K (2*K),(k.divisors.card:ℝ))*(∑ l∈Ioc L (2*L),(l.divisors.card:ℝ))) := by simp_rw [←mul_sum];rw [←sum_mul,←mul_sum];ring
  rw [box]
  have q:=mul_le_mul (each K kp) (each L lp) (sum_nonneg (fun l _=>Nat.cast_nonneg (α:=ℝ) l.divisors.card)) (by positivity)
  exact (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

theorem hurwitz_two_axis_layer_fiber {p K L : ℕ} (hp : p.Prime) (kp : 0<K) (lp : 0<L) (below : 2*K<p) (belowL : 2*L<p)
    (m : ℤ) (s : Bool) (x X y Y : ℕ) {k l : ℕ} (hk : k∈Ioc K (2*K)) (hl : l∈Ioc L (2*L)) :
    let J := hurwitzTwoAxisLayerChord p K L m s x X y Y
    |((hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*m) s x X y Y).card:ℝ)/p-
      hurwitzDeterminantDensity m.natAbs k l*J (k/K) (l/L)/((K:ℝ)*L)|
      ≤ (2*(k.divisors.card:ℝ)*l.divisors.card)/p := by
  intro J
  let S := Ioc K (2*K)
  let D (k l : ℕ) := hurwitzDeterminantDensity m.natAbs k l
  let P (k l : ℕ) := ((hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*m) s x X y Y).card:ℝ)
  have pr := Nat.cast_pos (α:=ℝ).mpr hp.pos
  have kr := Nat.cast_pos (α:=ℝ).mpr kp
  have hit (k : ℕ) (h : k∈S) := (mem_Ioc.mp h)
  change |P k l/p-D k l*J (k/K) (l/L)/((K:ℝ)*L)| ≤ _
  have ku := kp.trans (hit k hk).1
  have lu := lp.trans (mem_Ioc.mp hl).1
  have b := hurwitz_primitive_determinant_prefix hp (Nat.not_dvd_of_pos_of_lt ku ((hit k hk).2.trans_lt below))
    (Nat.not_dvd_of_pos_of_lt lu ((mem_Ioc.mp hl).2.trans_lt belowL)) ku lu m s x X y Y
  have len := hurwitz_two_axis_length_normalize pr kr (Nat.cast_pos.mpr lp) (Nat.cast_pos.mpr ku) (Nat.cast_pos.mpr lu)
    (m:ℝ) s (x:ℝ) (X:ℝ) (y:ℝ) (Y:ℝ)
  rw [mul_div_assoc,Int.cast_mul,Int.cast_natCast,len] at b
  change |P k l-D k l*((p:ℝ)/((K:ℝ)*L)*J (k/K) (l/L))| ≤ _ at b
  have q := div_le_div_of_nonneg_right b pr.le
  rw [←abs_of_pos pr,←abs_div,abs_of_pos pr] at q
  apply le_trans _ q
  apply le_of_eq;congr 1;field_simp

end YoungWu
end

-- TwoAxisPrefixCount
section
open Finset Real
namespace YoungWu

noncomputable def hurwitzTwoAxisPrefixCount (p K L U V : ℕ) (m : ℤ) (s : Bool) (x X y Y : ℕ) : ℝ :=
  ∑ k∈Ioc K U,∑ l∈Ioc L V,((hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*m) s x X y Y).card:ℝ)

private theorem shorten_prefix {p K L U V : ℕ} (hp : p.Prime) (kp : 0<K) (lp : 0<L) (below : 2*K<p) (belowL : 2*L<p) (uk : U≤2*K) (vl : V≤2*L)
    (m : ℤ) (s : Bool) (x X y Y : ℕ) :
    let J := hurwitzTwoAxisLayerChord p K L m s x X y Y
    |hurwitzTwoAxisPrefixCount p K L U V m s x X y Y/p-
      (∑ k∈Ioc K U,∑ l∈Ioc L V,hurwitzDeterminantDensity m.natAbs k l*J (k/K) (l/L))/((K:ℝ)*L)|
      ≤ (∑ k∈Ioc K U,∑ l∈Ioc L V,2*(k.divisors.card:ℝ)*l.divisors.card)/p := by
  intro J
  let S := Ioc K U
  let T := Ioc L V
  let D (k l : ℕ) := hurwitzDeterminantDensity m.natAbs k l
  let P (k l : ℕ) := ((hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*m) s x X y Y).card:ℝ)
  have row (k : ℕ) (hk : k∈S) (l : ℕ) (hl : l∈T) :
      |P k l/p-D k l*J (k/K) (l/L)/((K:ℝ)*L)| ≤ (2*(k.divisors.card:ℝ)*l.divisors.card)/p :=
    hurwitz_two_axis_layer_fiber hp kp lp below belowL m s x X y Y (mem_Ioc.mpr ⟨(mem_Ioc.mp hk).1,(mem_Ioc.mp hk).2.trans uk⟩) (mem_Ioc.mpr ⟨(mem_Ioc.mp hl).1,(mem_Ioc.mp hl).2.trans vl⟩)
  change |(∑ k∈S,∑ l∈T,P k l)/p-(∑ k∈S,∑ l∈T,D k l*J (k/K) (l/L))/((K:ℝ)*L)| ≤ _
  simp_rw [sum_div]
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans;apply sum_le_sum;intro k hk
  rw [←sum_sub_distrib];exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (row k hk))
set_option maxHeartbeats 650000 in

theorem hurwitz_two_axis_conductor_prefix {ε : ℝ} (ep : 0<ε) : ∃ C A : ℝ,0 ≤ C ∧ 0 ≤ A ∧
    ∀{p K L U V : ℕ},p.Prime → 0<K → 0<L → 2*K<p → 2*L<p → K≤U → U≤2*K → L≤V → V≤2*L → ∀(m : ℤ),m≠0 →
    ∀(s : Bool) {x X y Y : ℕ} {B : ℝ},x ≤ X → y ≤ Y →
    let H:ℝ:=(p:ℝ)/L
    let G:ℝ:=(p:ℝ)/K
    (X:ℝ)/H ≤ B → (Y:ℝ)/G ≤ B →
    let J:=hurwitzTwoAxisLayerChord p K L m s x X y Y
    |hurwitzTwoAxisPrefixCount p K L U V m s x X y Y/p-
      hurwitzMeanDeterminant m.natAbs*(∫u in (1:ℝ)..((U:ℝ)/K),∫v in (1:ℝ)..((V:ℝ)/L),J u v)| ≤
      A*(K:ℝ)*L*(log (4*K:ℝ))^2*(log (4*L:ℝ))^2/p+
      (C*(m.natAbs:ℝ)^ε*(|(m:ℝ)|+2*B)*(2+6/π^2+log (1+4*((K:ℝ)+L)))+4*(1+|(m:ℝ)|+B))*(1/(K:ℝ)+1/(L:ℝ)) := by
  obtain ⟨C,c0,con⟩ := hurwitz_two_axis_short_prefix_mean ep
  obtain ⟨A,a0,rnd⟩ := hurwitz_two_axis_rounding_sum
  refine ⟨C,A,c0,a0,?_⟩
  intro p K L U V hp kp lp less lessL ku uk lv vl m mn s x X y Y B xX yY H G XB YB J
  have pr := Nat.cast_pos (α:=ℝ).mpr hp.pos
  have kr := Nat.cast_pos (α:=ℝ).mpr kp
  have hpos : 0<H := div_pos pr (Nat.cast_pos.mpr lp)
  have gpos : 0<G := div_pos pr kr
  have left := div_le_div_of_nonneg_right (Nat.cast_le.mpr xX : (x:ℝ) ≤ X) hpos.le
  have right := div_le_div_of_nonneg_right (Nat.cast_le.mpr yY : (y:ℝ) ≤ Y) gpos.le
  have abs' (j : ℕ) {z : ℝ} (zz : 0<z) : |(j:ℝ)/z|=(j:ℝ)/z := abs_of_nonneg (div_nonneg (Nat.cast_nonneg j) zz.le)
  have e := con m.natAbs K L U V (Int.natAbs_pos.mpr mn) kp lp (by omega) (by omega) (m:ℝ) s left right
    ((abs' x hpos).symm ▸ left.trans XB) ((abs' X hpos).symm ▸ XB) ((abs' y gpos).symm ▸ right.trans YB) ((abs' Y gpos).symm ▸ YB)
  let S:=Ioc K U
  let T:=Ioc L V
  let F (k l : ℕ) := J ((k:ℝ)/K) ((l:ℝ)/L)
  let d:=hurwitzMeanDeterminant m.natAbs
  let M:=(∑k∈S,∑l∈T,hurwitzDeterminantDensity m.natAbs k l*F k l)/((K:ℝ)*L)
  let V0:=(∑k∈S,∑l∈T,F k l)/((K:ℝ)*L)
  let I:=∫u in (1:ℝ)..((U:ℝ)/K),∫v in (1:ℝ)..((V:ℝ)/L),J u v
  let R:=hurwitzTwoAxisPrefixCount p K L U V m s x X y Y/p
  have model : M-d*V0=hurwitzTwoAxisPrefixDiscrepancy m.natAbs K L U V J := by
    dsimp only [M,V0,d,hurwitzTwoAxisPrefixDiscrepancy,S,T,F,hurwitzShortDeterminantError]
    simp only [sub_mul,sum_sub_distrib,←mul_sum];ring
  let W:=4*(1+|(m:ℝ)|+B)
  have b0:=(div_nonneg (Nat.cast_nonneg X) hpos.le).trans XB
  have w0 : 0≤W:=by dsimp only [W];positivity
  have quad:=hurwitz_short_prefix_riemann_rectangle K L U V kp lp ku uk lv vl J w0 (fun u hu v hv a ha b hb=>by
    rw [Real.norm_eq_abs]
    exact hurwitz_normalized_chord_lipschitz hu.1 hv.1 ha.1 ha.2 hb.1 (div_nonneg (Nat.cast_nonneg x) hpos.le) XB
      ((abs' y gpos).symm ▸ right.trans YB) ((abs' Y gpos).symm ▸ YB) s)
  rw [smul_eq_mul,←div_eq_inv_mul,Real.norm_eq_abs] at quad
  change |V0-I| ≤ W/L+W/K at quad
  have e2 : |d*V0-d*I| ≤ W/L+W/K := by
    rw [←mul_sub,abs_mul,abs_of_nonneg (hurwitz_mean_determinant_bounds _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hurwitz_mean_determinant_bounds _).2).trans quad
  let cost (k l : ℕ):=2*(k.divisors.card:ℝ)*l.divisors.card
  have in1 : Ioc K U ⊆ Ioc K (2*K):=Ioc_subset_Ioc_right uk
  have in2 : Ioc L V ⊆ Ioc L (2*L):=Ioc_subset_Ioc_right vl
  have nn (k l : ℕ) : 0≤cost k l:=by dsimp only [cost];positivity
  have sub : (∑ k∈S,∑ l∈T,cost k l)≤∑ k∈Ioc K (2*K),∑ l∈Ioc L (2*L),cost k l := by
    trans ∑ k∈S,∑ l∈Ioc L (2*L),cost k l
    · exact sum_le_sum (fun k _=>sum_le_sum_of_subset_of_nonneg in2 (fun l _ _=>nn k l))
    · exact sum_le_sum_of_subset_of_nonneg in1 (fun k _ _=>sum_nonneg (fun l _=>nn k l))
  have e0 : |R-M| ≤ A*(K:ℝ)*L*(log (4*K:ℝ))^2*(log (4*L:ℝ))^2/p :=
    (shorten_prefix hp kp lp less lessL uk vl m s x X y Y).trans
      (div_le_div_of_nonneg_right (sub.trans (rnd K L kp lp)) pr.le)
  change |R-d*I| ≤ _
  apply (abs_sub_le R M (d*I)).trans
  have mid := (abs_sub_le M (d*V0) (d*I)).trans (add_le_add (model ▸ e) e2)
  exact (add_le_add e0 mid).trans_eq (by dsimp only [W];ring)

end YoungWu
end

-- FourCellMass
section
open Finset Real
open scoped ComplexConjugate
namespace YoungWu

private def increment {E : Type*} [AddCommGroup E] (a : ℕ) (f : ℕ→E) (i : ℕ) :=
  f i-(if a < i-1 then f (i-1) else 0)

private theorem telescope {E : Type*} [AddCommGroup E] {a k : ℕ} (ak : a<k) (f : ℕ→E) :
    (∑i∈Ioc a k,increment a f i)=f k := by
  let g (i : ℕ) := if a < i then f i else 0
  have change' (i : ℕ) (hi : i∈Ioc a k) : increment a f i=g i-g (i-1) := by
    dsimp only [g,increment];rw [ite_eq_left (mem_Ioc.mp hi).1]
  rw [sum_congr rfl change']
  have shift : (∑i∈Ioc a k,(g i-g (i-1)))=∑i∈Ico a k,(g (i+1)-g i) := by
    symm;apply sum_bij (fun i _=>i+1)
    · intro i m;obtain ⟨l,r⟩:=mem_Ico.mp m;exact mem_Ioc.mpr ⟨by omega,by omega⟩
    · intro i _ j _ h;omega
    · intro i m;obtain ⟨l,r⟩:=mem_Ioc.mp m;exact ⟨i-1,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro i _;simp
  rw [shift,sum_Ico_eq_sub _ ak.le,sum_range_sub,sum_range_sub]
  simp [g,ak]

def hurwitzFourCellMass {E : Type*} [AddCommGroup E] (a b x y : ℕ) (F : ℕ→ℕ→ℕ→ℕ→E) (k l h j : ℕ) :=
  increment y (fun j=>increment x (fun h=>increment b (fun l=>increment a (fun k=>F k l h j) k) l) h) j

theorem hurwitz_four_cell_recover {E : Type*} [AddCommGroup E] {a b x y k l h j : ℕ}
    (ka : a<k) (lb : b<l) (hx : x<h) (jy : y<j) (F : ℕ→ℕ→ℕ→ℕ→E) :
    (∑k'∈Ioc a k,∑l'∈Ioc b l,∑h'∈Ioc x h,∑j'∈Ioc y j,hurwitzFourCellMass a b x y F k' l' h' j')=F k l h j := by
  unfold hurwitzFourCellMass;simp_rw [telescope jy,telescope hx,telescope lb,telescope ka]

noncomputable def hurwitzConductorReferencePrefix (p K L : ℕ) (m : ℤ) (s : Bool) (x y k l h j : ℕ) : ℝ :=
  hurwitzMeanDeterminant m.natAbs*(∫u in (1:ℝ)..((k:ℝ)/K),∫v in (1:ℝ)..((l:ℝ)/L),
      hurwitzTwoAxisLayerChord p K L m s x h y j u v)

noncomputable def hurwitzPrimitiveLayerIndicator (p : ℕ) (m : ℤ) (s : Bool) (k l h j : ℕ) : ℝ :=
  if h.Coprime k ∧ j.Coprime l ∧ hurwitzDeterminantForm k l s h j=(p:ℤ)*m then 1 else 0

theorem hurwitz_primitive_indicator_sum (p K L k l : ℕ) (m : ℤ) (s : Bool) (x h y j : ℕ) :
    (∑k'∈Ioc K k,∑l'∈Ioc L l,∑h'∈Ioc x h,∑j'∈Ioc y j,hurwitzPrimitiveLayerIndicator p m s k' l' h' j')=
    hurwitzTwoAxisPrefixCount p K L k l m s x h y j := by
  unfold hurwitzTwoAxisPrefixCount
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro b _
  let box := Ioc x h×ˢIoc y j
  let cond (z : ℕ×ℕ) := z.1.Coprime i ∧ z.2.Coprime b ∧ hurwitzDeterminantForm i b s z.1 z.2=(p:ℤ)*m
  have eq : box.filter cond=hurwitzPrimitiveDeterminantPoints i b ((p:ℤ)*m) s x h y j := by
    ext z;simp only [box,cond,hurwitzPrimitiveDeterminantPoints,mem_filter,mem_product];tauto
  change (∑u∈Ioc x h,∑v∈Ioc y j,if cond (u,v) then (1:ℝ) else 0)=_
  rw [←sum_product (f:=fun z : ℕ×ℕ=>if cond z then (1:ℝ) else 0),←sum_filter,sum_const,nsmul_eq_mul,mul_one,eq]

noncomputable def hurwitzConductorPrefixBudget (C A ε : ℝ) (p K L : ℕ) (m : ℤ) (B : ℝ) :=
  A*(K:ℝ)*L*(log (4*K:ℝ))^2*(log (4*L:ℝ))^2/p+
  (C*(m.natAbs:ℝ)^ε*(|(m:ℝ)|+2*B)*(2+6/π^2+log (1+4*((K:ℝ)+L)))+4*(1+|(m:ℝ)|+B))*(1/(K:ℝ)+1/(L:ℝ))

theorem hurwitz_four_cell_prefix_bound {ε : ℝ} (ep : 0<ε) : ∃ C A : ℝ,0 ≤ C ∧ 0 ≤ A ∧
    ∀{p K L x X y Y : ℕ},p.Prime → 0<K → 0<L → 2*K<p → 2*L<p → ∀(m : ℤ),m≠0 → ∀(s : Bool) {B : ℝ},
    (X:ℝ)/((p:ℝ)/L) ≤ B → (Y:ℝ)/((p:ℝ)/K) ≤ B →
    let ref:=hurwitzFourCellMass K L x y (hurwitzConductorReferencePrefix p K L m s x y)
    let c:=fun k l h j=>(hurwitzPrimitiveLayerIndicator p m s k l h j-(p:ℝ)*ref k l h j:ℝ)
    ∀k∈Ioc K (2*K),∀l∈Ioc L (2*L),∀h∈Ioc x X,∀j∈Ioc y Y,
        |∑k'∈Ioc K k,∑l'∈Ioc L l,∑h'∈Ioc x h,∑j'∈Ioc y j,c k' l' h' j'| ≤
        (p:ℝ)*hurwitzConductorPrefixBudget C A ε p K L m B := by
  obtain ⟨C,A,c0,a0,H⟩:=hurwitz_two_axis_conductor_prefix ep
  refine ⟨C,A,c0,a0,?_⟩
  intro p K L x X y Y hp kp lp less lessL m mn s B XB YB ref c k hk l hl h hh j hj
  have Kr:=Nat.cast_pos (α:=ℝ).mpr kp
  have Lr:=Nat.cast_pos (α:=ℝ).mpr lp
  have pr:=Nat.cast_pos (α:=ℝ).mpr hp.pos
  obtain ⟨ak,bk⟩:=mem_Ioc.mp hk;obtain ⟨al,bl⟩:=mem_Ioc.mp hl
  obtain ⟨ah,bh⟩:=mem_Ioc.mp hh;obtain ⟨aj,bj⟩:=mem_Ioc.mp hj
  have res:=H hp kp lp less lessL ak.le bk al.le bl m mn s ah.le aj.le
    ((div_le_div_of_nonneg_right (Nat.cast_le.mpr bh) (div_pos pr Lr).le).trans XB)
    ((div_le_div_of_nonneg_right (Nat.cast_le.mpr bj) (div_pos pr Kr).le).trans YB)
  let N:=hurwitzTwoAxisPrefixCount p K L k l m s x h y j
  let R:=hurwitzConductorReferencePrefix p K L m s x y k l h j
  change |N/p-R| ≤ hurwitzConductorPrefixBudget C A ε p K L m B at res
  dsimp only [c,ref];simp_rw [sum_sub_distrib,←mul_sum]
  rw [hurwitz_primitive_indicator_sum,hurwitz_four_cell_recover ak al ah aj]
  change |N-(p:ℝ)*R| ≤ _
  rw [show N-(p:ℝ)*R=(p:ℝ)*(N/p-R) by field_simp,abs_mul,abs_of_pos pr]
  exact mul_le_mul_of_nonneg_left res pr.le

end YoungWu
end

-- LosslessMellinBins
section
open Finset Real
open scoped ComplexConjugate
namespace YoungWu

noncomputable def hurwitzLayerWeightSum (p K L x X y Y : ℕ) (w z : Bool) (c : ℕ→ℕ→ℕ→ℕ→ℝ) : ℂ :=
  ∑k∈Ioc K (2*K),∑l∈Ioc L (2*L),∑h∈Ioc x X,∑j∈Ioc y Y,
    (c k l h j:ℂ)*(hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l)))

theorem hurwitz_lossless_mellin_bins {ε : ℝ} (ep : 0 < ε) :
    ∃ C A Q : ℝ,0 ≤ C ∧ 0 ≤ A ∧ 0 ≤ Q ∧
    ∀{p K L x X y Y : ℕ},p.Prime → 0 < K → 0 < L → 2*K < p → 2*L < p →
    0 < x → 0 < y → x ≤ X → y ≤ Y → ∀ (m : ℤ),m ≠ 0 → ∀ (s w z : Bool) {B R : ℝ},
    2 ≤ R → (X:ℝ) ≤ R*x → (Y:ℝ) ≤ R*y → (X:ℝ)/((p:ℝ)/L) ≤ B → (Y:ℝ)/((p:ℝ)/K) ≤ B →
    let P:=hurwitzPrimitiveLayerIndicator p m s
    let T:=hurwitzFourCellMass K L x y (hurwitzConductorReferencePrefix p K L m s x y)
    ‖hurwitzLayerWeightSum p K L x X y Y w z P-(p:ℂ)*hurwitzLayerWeightSum p K L x X y Y w z T‖ ≤
    Q*(p:ℝ)^3*hurwitzConductorPrefixBudget C A ε p K L m B*(4*R)^4*((K:ℝ)*L*x*y)^(-(3/2:ℝ)) := by
  obtain ⟨C,A,c0,a0,hc⟩:=hurwitz_four_cell_prefix_bound ep
  obtain ⟨Q,q0,hq⟩:=hurwitz_four_mellin_transfer
  refine ⟨C,A,Q,c0,a0,q0,?_⟩
  intro p K L x X y Y hp kp lp below belowL xp yp xX yY m mn s w z B R R2 xR yR XB YB P T
  let E:=hurwitzConductorPrefixBudget C A ε p K L m B
  let f (k l h j : ℕ) := (P k l h j-(p:ℝ)*T k l h j:ℝ)
  have kr:=Nat.cast_pos (α:=ℝ).mpr kp
  have lr:=Nat.cast_pos (α:=ℝ).mpr lp
  have pr:=Nat.cast_pos (α:=ℝ).mpr hp.pos
  have b0 : 0 ≤ B := (div_nonneg (Nat.cast_nonneg X) (div_pos pr lr).le).trans XB
  have log0 : 0 ≤ log (1+4*((K:ℝ)+L)) := log_nonneg (by linarith)
  have e0 : 0 ≤ E := by dsimp only [E,hurwitzConductorPrefixBudget];positivity
  have bound:=hc (x:=x) (y:=y) hp kp lp below belowL m mn s XB YB
  have bnd (k : ℕ) (hk : k∈Ioc K (2*K)) (l : ℕ) (hl : l∈Ioc L (2*L)) (h : ℕ) (hh : h∈Ioc x X) (j : ℕ) (hj : j∈Ioc y Y) :
      ‖∑i∈Ioc K k,∑b∈Ioc L l,∑u∈Ioc x h,∑v∈Ioc y j,(f i b u v:ℂ)‖ ≤ (p:ℝ)*E := by
    simp_rw [←Complex.ofReal_sum]
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact bound k hk l hl h hh j hj
  have main:=hq hp.pos kp lp xp yp (A:=2*K) (B:=2*L) (by omega) (by omega) xX yY (by linarith : 1 ≤ R)
    (mul_nonneg pr.le e0) (by push_cast;exact mul_le_mul_of_nonneg_right R2 kr.le)
    (by push_cast;exact mul_le_mul_of_nonneg_right R2 lr.le) xR yR (fun i b u v=>(f i b u v:ℂ)) bnd w z
  have id : hurwitzLayerWeightSum p K L x X y Y w z P-(p:ℂ)*hurwitzLayerWeightSum p K L x X y Y w z T =
      ∑k∈Ioc K (2*K),∑l∈Ioc L (2*L),∑h∈Ioc x X,∑j∈Ioc y Y,
      (f k l h j:ℂ)*(hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l))) := by
    unfold hurwitzLayerWeightSum
    dsimp only [f];push_cast
    simp_rw [sub_mul,sum_sub_distrib,mul_assoc,←mul_sum]
  rw [id];exact main.trans_eq (by ring)

end YoungWu
end

-- LayerVolume
section
open Real MeasureTheory Finset
namespace YoungWu

abbrev HurwitzLayerPoint := (ℝ×ℝ)×ℝ
abbrev HurwitzLayerIndex := (ℕ×ℕ)×(ℕ×ℕ)

noncomputable def hurwitzLayerLabel (K L H G m : ℝ) (s : Bool) (z : HurwitzLayerPoint) : HurwitzLayerIndex :=
  ((⌈z.1.1*K⌉₊,⌈z.1.2*L⌉₊),(⌈z.2*H⌉₊,⌈hurwitzChordPartner z.1.1 z.1.2 m s z.2*G⌉₊))

noncomputable def hurwitzLayerBox (a A b B x X y Y : ℕ) : Finset HurwitzLayerIndex :=
  (Ioc a A×ˢIoc b B)×ˢ(Ioc x X×ˢIoc y Y)

theorem hurwitz_layer_label_meas (K L H G m : ℝ) (s : Bool) :
    Measurable (hurwitzLayerLabel K L H G m s) := by
  unfold hurwitzLayerLabel hurwitzChordPartner
  cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

noncomputable def hurwitzLayerRegion (a A b B x X y Y m : ℝ) (s : Bool) : Set HurwitzLayerPoint :=
  {z | z.1.1∈Set.Ioc a A ∧ z.1.2∈Set.Ioc b B ∧ z.2∈hurwitzChordDomain z.1.1 z.1.2 m s x X y Y}

theorem hurwitz_layer_region_meas (a A b B x X y Y m : ℝ) (s : Bool) :
    MeasurableSet (hurwitzLayerRegion a A b B x X y Y m s) := by
  have jm : Measurable (fun z : HurwitzLayerPoint=>hurwitzChordPartner z.1.1 z.1.2 m s z.2) := by
    cases s <;> dsimp [hurwitzChordPartner] <;> fun_prop
  exact ((measurable_fst.comp measurable_fst) measurableSet_Ioc).inter
    (((measurable_snd.comp measurable_fst) measurableSet_Ioc).inter
    ((measurable_snd measurableSet_Ioc).inter (jm measurableSet_Ioc)))

theorem hurwitz_layer_label_region {K L H G : ℝ} (kp : 0 < K) (lp : 0 < L) (hp : 0 < H) (gp : 0 < G)
    (a A b B x X y Y : ℕ) (m : ℝ) (s : Bool) :
    (hurwitzLayerLabel K L H G m s)⁻¹' (↑(hurwitzLayerBox a A b B x X y Y) : Set HurwitzLayerIndex) =
    hurwitzLayerRegion (a/K) (A/K) (b/L) (B/L) (x/H) (X/H) (y/G) (Y/G) m s := by
  ext z
  simp only [hurwitzLayerBox,hurwitzLayerLabel,Set.mem_preimage,Finset.mem_coe,mem_product,mem_Ioc,
    hurwitzLayerRegion,hurwitzChordDomain,Set.mem_ofPred_eq,Set.mem_Ioc,Set.mem_inter_iff,
    Nat.lt_ceil,Nat.ceil_le,div_lt_iff₀ kp,le_div_iff₀ kp,div_lt_iff₀ lp,le_div_iff₀ lp,
    div_lt_iff₀ hp,le_div_iff₀ hp,div_lt_iff₀ gp,le_div_iff₀ gp]
  tauto

theorem hurwitz_layer_region_finite (a A b B x X y Y m : ℝ) (s : Bool) :
    volume (hurwitzLayerRegion a A b B x X y Y m s)<⊤ := by
  have sub : hurwitzLayerRegion a A b B x X y Y m s ⊆ (Set.Ioc a A×ˢSet.Ioc b B)×ˢSet.Ioc x X :=
    fun z hz=>⟨⟨hz.1,hz.2.1⟩,hz.2.2.1⟩
  apply (measure_mono sub).trans_lt
  rw [Measure.volume_eq_prod (ℝ×ℝ) ℝ,Measure.prod_prod,Measure.volume_eq_prod ℝ ℝ,Measure.prod_prod]
  simp only [Real.volume_Ioc];finiteness

theorem hurwitz_layer_density_integrable {a A b B x X y Y m : ℝ} (a1 : 1 ≤ a) (s : Bool) :
    IntegrableOn (fun z : HurwitzLayerPoint=>z.1.1⁻¹) (hurwitzLayerRegion a A b B x X y Y m s) := by
  apply IntegrableOn.of_bound (hurwitz_layer_region_finite _ _ _ _ _ _ _ _ _ _) (by fun_prop) 1
  filter_upwards [ae_restrict_mem (hurwitz_layer_region_meas _ _ _ _ _ _ _ _ _ _)] with z hz
  have h : 1 ≤ z.1.1 := a1.trans hz.1.1.le
  rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans h))]
  simpa using inv_anti₀ zero_lt_one h

theorem hurwitz_layer_density_integral {a A b B : ℝ} (a1 : 1 ≤ a) (aA : a ≤ A) (b0 : 0 ≤ b) (bB : b ≤ B)
    (x X y Y m : ℝ) (s : Bool) :
    (∫z : HurwitzLayerPoint in hurwitzLayerRegion a A b B x X y Y m s,z.1.1⁻¹)=
    ∫u in a..A,∫v in b..B,hurwitzNormalizedChord u v m s x X y Y := by
  classical
  let D:=hurwitzLayerRegion a A b B x X y Y m s
  let f (z : HurwitzLayerPoint) := z.1.1⁻¹
  have dm : MeasurableSet D := hurwitz_layer_region_meas ..
  have fi : Integrable (D.indicator f) := (integrable_indicator_iff dm).mpr (hurwitz_layer_density_integrable a1 s)
  rw [←integral_indicator dm]
  change (∫z,D.indicator f z)=_
  rw [Measure.volume_eq_prod (ℝ×ℝ) ℝ] at fi ⊢
  rw [integral_prod _ fi]
  have eq (i : ℝ×ℝ) : (∫r : ℝ,D.indicator f (i,r))=
      (Set.Ioc a A×ˢSet.Ioc b B).indicator (fun i : ℝ×ℝ=>hurwitzNormalizedChord i.1 i.2 m s x X y Y) i := by
    by_cases hi : i∈Set.Ioc a A×ˢSet.Ioc b B
    · rw [Set.indicator_of_mem hi]
      have id (r : ℝ) : D.indicator f (i,r)=(hurwitzChordDomain i.1 i.2 m s x X y Y).indicator (fun _=>i.1⁻¹) r := by
        by_cases hr : r∈hurwitzChordDomain i.1 i.2 m s x X y Y
        · rw [Set.indicator_of_mem (show (i,r)∈D from ⟨hi.1,hi.2,hr⟩),Set.indicator_of_mem hr]
        · rw [Set.indicator_of_notMem hr,Set.indicator_of_notMem (fun h : (i,r)∈D=>hr h.2.2)]
      simp_rw [id]
      have dmeas : MeasurableSet (hurwitzChordDomain i.1 i.2 m s x X y Y) := by
        refine measurableSet_Ioc.inter ((show Measurable (hurwitzChordPartner i.1 i.2 m s) by
          unfold hurwitzChordPartner;cases s <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> fun_prop) measurableSet_Ioc)
      rw [integral_indicator dmeas,setIntegral_const,smul_eq_mul,
        hurwitz_chord_domain_volume (zero_lt_one.trans_le (a1.trans hi.1.1.le)) (b0.trans_lt hi.2.1)]
      rfl
    · rw [Set.indicator_of_notMem hi]
      have id (r : ℝ) : D.indicator f (i,r)=0 := Set.indicator_of_notMem (fun h : (i,r)∈D=>hi ⟨h.1,h.2.1⟩) _
      simp [id]
  simp_rw [eq]
  have sm := (measurableSet_Ioc (a:=a) (b:=A)).prod (measurableSet_Ioc (a:=b) (b:=B))
  rw [integral_indicator sm,Measure.volume_eq_prod ℝ ℝ]
  simp_rw [intervalIntegral.integral_of_le aA,intervalIntegral.integral_of_le bB]
  apply setIntegral_prod
  have F:=fi.integral_prod_left
  simp_rw [eq] at F
  rw [Measure.volume_eq_prod ℝ ℝ,integrable_indicator_iff sm] at F
  exact F

end YoungWu
end

-- LayerAtoms
section
open Real MeasureTheory Finset
namespace YoungWu

theorem hurwitz_integral_disjoint_labels {α ι E : Type*} [MeasurableSpace α] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α}
    (L : α→ι) (lm : Measurable L) (S : Finset ι) (f : α→E) (fi : IntegrableOn f (L⁻¹'(S:Set ι)) μ) :
    (∑i∈S,∫x in L⁻¹'({i}:Set ι),f x ∂μ)=∫x in L⁻¹'(S:Set ι),f x ∂μ := by
  classical
  have un : L⁻¹'(S:Set ι)=⋃i∈S,L⁻¹'({i}:Set ι) := by ext x;simp
  rw [un]
  symm;apply integral_biUnion_finset
  · intro i _;exact lm (measurableSet_singleton i)
  · intro i _ j _ neq
    exact Set.disjoint_left.mpr (fun x xi xj=>neq (xi.symm.trans xj))
  · intro i hi;exact fi.mono_set (fun x hx=>show L x∈S from hx.symm ▸ hi)

noncomputable def hurwitzPhysicalLabel (p K L : ℕ) (m : ℤ) (s : Bool) : HurwitzLayerPoint→HurwitzLayerIndex :=
  hurwitzLayerLabel K L ((p:ℝ)/L) ((p:ℝ)/K) m s

noncomputable def hurwitzLayerAtom (p K L : ℕ) (m : ℤ) (s : Bool) (k l h j : ℕ) : ℝ :=
  hurwitzMeanDeterminant m.natAbs*(∫z : HurwitzLayerPoint in (hurwitzPhysicalLabel p K L m s)⁻¹'({((k,l),(h,j))}:Set HurwitzLayerIndex),z.1.1⁻¹)

theorem hurwitz_layer_atom_prefix {p K L : ℕ} (pp : 0 < p) (kp : 0 < K) (lp : 0 < L)
    (m : ℤ) (s : Bool) (x y k l h j : ℕ) (Kk : K ≤ k) (Ll : L ≤ l) :
    (∑i∈Ioc K k,∑b∈Ioc L l,∑u∈Ioc x h,∑v∈Ioc y j,hurwitzLayerAtom p K L m s i b u v)=
      hurwitzConductorReferencePrefix p K L m s x y k l h j := by
  let Lb:=hurwitzPhysicalLabel p K L m s
  let S:=hurwitzLayerBox K k L l x h y j
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have kr:=Nat.cast_pos (α:=ℝ).mpr kp
  have lr:=Nat.cast_pos (α:=ℝ).mpr lp
  have geo:=hurwitz_layer_label_region kr lr (div_pos pr lr) (div_pos pr kr) K k L l x h y j (m:ℝ) s
  rw [div_self kr.ne',div_self lr.ne'] at geo
  change Lb⁻¹'(S:Set HurwitzLayerIndex)=_ at geo
  have fi : IntegrableOn (fun z : HurwitzLayerPoint=>z.1.1⁻¹) (Lb⁻¹'(S:Set HurwitzLayerIndex)) := by
    rw [geo];exact hurwitz_layer_density_integrable le_rfl s
  have id:=hurwitz_integral_disjoint_labels Lb (hurwitz_layer_label_meas ..) S _ fi
  rw [geo,hurwitz_layer_density_integral le_rfl ((one_le_div kr).mpr (Nat.cast_le.mpr Kk))
    zero_le_one ((one_le_div lr).mpr (Nat.cast_le.mpr Ll))] at id
  dsimp only [S,hurwitzLayerBox] at id;simp_rw [sum_product] at id
  unfold hurwitzLayerAtom hurwitzConductorReferencePrefix
  simp_rw [←mul_sum];exact congrArg (hurwitzMeanDeterminant m.natAbs*·) id



private theorem atomize {E : Type*} [AddCommGroup E] (a i : ℕ) (ai : a < i) (f : ℕ→E) :
    increment a (fun n=>∑k∈Ioc a n,f k) i=f i := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  have an : a ≤ n := by omega
  unfold increment
  simp only [Nat.succ_sub_one,Nat.succ_eq_add_one]
  rw [sum_Ioc_succ_top an]
  by_cases n0 : a < n
  · simp [n0]
  · have id : n=a := by omega
    subst n
    simp [Finset.Ioc_eq_empty_of_le (le_rfl : a ≤ a)]

theorem hurwitz_four_mass_eq_atom {p K L x y k l h j : ℕ} (pp : 0 < p) (kp : 0 < K) (lp : 0 < L)
    (m : ℤ) (s : Bool) (Kk : K < k) (Ll : L < l) (xh : x < h) (yj : y < j) :
    hurwitzFourCellMass K L x y (hurwitzConductorReferencePrefix p K L m s x y) k l h j=
      hurwitzLayerAtom p K L m s k l h j := by
  let q:=hurwitzLayerAtom p K L m s
  let F (i b u v : ℕ) := ∑i'∈Ioc K i,∑b'∈Ioc L b,∑u'∈Ioc x u,∑v'∈Ioc y v,q i' b' u' v'
  have eq (i b u v : ℕ) (Ki : K < i) (Lb : L < b) : hurwitzConductorReferencePrefix p K L m s x y i b u v=F i b u v :=
    (hurwitz_layer_atom_prefix pp kp lp m s x y i b u v Ki.le Lb.le).symm
  have inner (b u v : ℕ) (Lb : L < b) :
      increment K (fun i=>hurwitzConductorReferencePrefix p K L m s x y i b u v) k=
        ∑b'∈Ioc L b,∑u'∈Ioc x u,∑v'∈Ioc y v,q k b' u' v' := by
    rw [←atomize K k Kk (fun i=>∑b'∈Ioc L b,∑u'∈Ioc x u,∑v'∈Ioc y v,q i b' u' v')]
    simp only [increment,eq k b u v Kk Lb]
    by_cases I : K < k-1
    · simp [I,eq (k-1) b u v I Lb,F]
    · simp [I,F]
  have second (u v : ℕ) : increment L (fun b=>increment K (fun i=>hurwitzConductorReferencePrefix p K L m s x y i b u v) k) l=
      ∑u'∈Ioc x u,∑v'∈Ioc y v,q k l u' v' := by
    rw [←atomize L l Ll (fun b=>∑u'∈Ioc x u,∑v'∈Ioc y v,q k b u' v')]
    change (increment K _ k-(if L < l-1 then increment K _ k else 0))=_
    rw [inner l u v Ll]
    by_cases I : L < l-1
    · rw [ite_eq_left I,inner (l-1) u v I];simp only [increment,ite_eq_left I]
    · simp only [increment,ite_eq_right I,sub_zero]
  unfold hurwitzFourCellMass
  simp_rw [second,atomize x h xh,atomize y j yj];rfl

end YoungWu
end

-- LayerProfileOscillation
section
open Finset Real MeasureTheory
open scoped ComplexConjugate
namespace YoungWu
open private radial_product from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation

noncomputable def hurwitzLayerAreaTest (p K L : ℕ) (m : ℤ) (s w z : Bool) (r : HurwitzLayerPoint) : ℂ :=
  hurwitzNormalizedSignedProfile w ((r.1.1*K)*(r.2*((p:ℝ)/L))/p)*
  conj (hurwitzNormalizedSignedProfile z ((r.1.2*L)*(hurwitzChordPartner r.1.1 r.1.2 m s r.2*((p:ℝ)/K))/p))

noncomputable def hurwitzLayerGridTest (p : ℕ) (w z : Bool) (i : HurwitzLayerIndex) : ℂ :=
  hurwitzNormalizedSignedProfile w ((i.1.1:ℝ)*i.2.1/p)*
  conj (hurwitzNormalizedSignedProfile z ((i.1.2:ℝ)*i.2.2/p))

theorem hurwitz_layer_area_test_meas (p K L : ℕ) (m : ℤ) (s w z : Bool) :
    Measurable (hurwitzLayerAreaTest p K L m s w z) := by
  unfold hurwitzLayerAreaTest
  apply ((hurwitz_signed_profile_measurable w).comp ?_).mul
  · apply Complex.continuous_conj.measurable.comp ((hurwitz_signed_profile_measurable z).comp ?_)
    unfold hurwitzChordPartner
    cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  · fun_prop

private theorem rounded_area {p : ℕ} (pp : 0 < p) {k K x X a b : ℝ}
    (k0 : 0 ≤ k) (x0 : 0 ≤ x) (ka : k ≤ a) (xb : x ≤ b) (aK : (⌈a⌉₊:ℝ) ≤ K) (bX : (⌈b⌉₊:ℝ) ≤ X) :
    k*x/p ≤ a*b/p ∧ a*b/p ≤ (⌈a⌉₊:ℝ)*⌈b⌉₊/p ∧
    |(⌈a⌉₊:ℝ)*⌈b⌉₊/p-a*b/p| ≤ (K+X)/p := by
  have aa:=Nat.le_ceil a
  have bb:=Nat.le_ceil b
  have a0:=k0.trans ka
  have b0:=x0.trans xb
  have hi:=mul_le_mul aa bb b0 (Nat.cast_nonneg _)
  have pos:=Nat.cast_pos (α:=ℝ).mpr pp
  refine ⟨div_le_div_of_nonneg_right (mul_le_mul ka xb x0 a0) pos.le,div_le_div_of_nonneg_right hi pos.le,?_⟩
  rw [←sub_div,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hi) pos.le)]
  apply div_le_div_of_nonneg_right _ pos.le
  have d₁ : (⌈a⌉₊:ℝ)-a ≤ 1 := by linarith [Nat.ceil_lt_add_one a0]
  have d₂ : (⌈b⌉₊:ℝ)-b ≤ 1 := by linarith [Nat.ceil_lt_add_one b0]
  have e₁:=mul_le_mul_of_nonneg_right d₁ (Nat.cast_nonneg (α:=ℝ) ⌈b⌉₊)
  have e₂:=mul_le_mul_of_nonneg_left d₂ a0
  nlinarith [aa.trans aK]

theorem hurwitz_layer_test_oscillation {a : ℝ} (ap : 0 < a) :
    ∃ C : ℝ,0 ≤ C ∧ ∀{p K L x X y Y : ℕ},0 < p → a ≤ (K:ℝ)*x/p → a ≤ (L:ℝ)*y/p →
    ∀(m : ℤ) (s w z : Bool) (r : HurwitzLayerPoint),
    let i:=hurwitzLayerLabel K L ((p:ℝ)/L) ((p:ℝ)/K) m s r
    i∈hurwitzLayerBox K (2*K) L (2*L) x X y Y →
    ‖hurwitzLayerGridTest p w z i-hurwitzLayerAreaTest p K L m s w z r‖ ≤
      C*((2*(K:ℝ)+X)/p+(2*(L:ℝ)+Y)/p) ∧ ‖hurwitzLayerAreaTest p K L m s w z r‖ ≤ C := by
  obtain ⟨F,f0,H⟩:=hurwitz_signed_profile_lipschitz ap
  refine ⟨F^2,sq_nonneg _,?_⟩
  intro p K L x X y Y pp ax ay m s w z r i hi
  rcases mem_product.mp hi with ⟨kl,hj⟩
  rcases mem_product.mp kl with ⟨hk,hl⟩
  rcases mem_product.mp hj with ⟨hh,hj⟩
  dsimp only [i,hurwitzLayerLabel] at hk hl hh hj
  obtain ⟨ka,Ka⟩:=mem_Ioc.mp hk;obtain ⟨lb,Lb⟩:=mem_Ioc.mp hl
  obtain ⟨xu,Xu⟩:=mem_Ioc.mp hh;obtain ⟨yv,Yv⟩:=mem_Ioc.mp hj
  have d:=rounded_area pp (Nat.cast_nonneg K) (Nat.cast_nonneg x) (Nat.lt_ceil.mp ka).le (Nat.lt_ceil.mp xu).le
    (show (⌈r.1.1*(K:ℝ)⌉₊:ℝ) ≤ 2*K by exact_mod_cast Ka) (Nat.cast_le.mpr Xu)
  have e:=rounded_area pp (Nat.cast_nonneg L) (Nat.cast_nonneg y) (Nat.lt_ceil.mp lb).le (Nat.lt_ceil.mp yv).le
    (show (⌈r.1.2*(L:ℝ)⌉₊:ℝ) ≤ 2*L by exact_mod_cast Lb) (Nat.cast_le.mpr Yv)
  have a₁:=ax.trans d.1;have a₂:=ay.trans e.1
  constructor
  · exact (radial_product a₁ a₂ (a₁.trans d.2.1) (a₂.trans e.2.1) f0 w z H).trans
      (mul_le_mul_of_nonneg_left (add_le_add d.2.2 e.2.2) (sq_nonneg F))
  · unfold hurwitzLayerAreaTest;rw [norm_mul,Complex.norm_conj,pow_two]
    exact mul_le_mul ((H w).1 _ a₁) ((H z).1 _ a₂) (norm_nonneg _) f0

theorem hurwitz_layer_grid_weight {p : ℕ} (pp : 0 < p) (w z : Bool) (i : HurwitzLayerIndex) :
    (p:ℂ)*(hurwitzMellinAreaWeight p w (i.2.1*i.1.1)*conj (hurwitzMellinAreaWeight p z (i.2.2*i.1.2)))=
    hurwitzLayerGridTest p w z i := by
  have f:=hurwitz_signed_profile_exact p pp i.2.1 i.1.1 w
  have g:=hurwitz_signed_profile_exact p pp i.2.2 i.1.2 z
  change (sqrt p:ℂ)*hurwitzMellinAreaWeight p w (i.2.1*i.1.1)=_ at f
  change (sqrt p:ℂ)*hurwitzMellinAreaWeight p z (i.2.2*i.1.2)=_ at g
  unfold hurwitzLayerGridTest
  rw [mul_comm (i.1.1:ℝ) _,mul_comm (i.1.2:ℝ) _,←f,←g,map_mul,Complex.conj_ofReal]
  have eq : (sqrt p:ℂ)*(sqrt p:ℂ)=p := by exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (α:=ℝ) p)
  linear_combination (hurwitzMellinAreaWeight p w (i.2.1*i.1.1)*conj (hurwitzMellinAreaWeight p z (i.2.2*i.1.2)))*(-eq)

end YoungWu
end

-- ContinuousLayerTransfer
section
open Finset Real MeasureTheory
open scoped ComplexConjugate
namespace YoungWu

noncomputable def hurwitzLayerProfileIntegral (p K L x X y Y : ℕ) (m : ℤ) (s w z : Bool) : ℂ :=
  let H:ℝ:=(p:ℝ)/L
  let G:ℝ:=(p:ℝ)/K
  ∫r : HurwitzLayerPoint in hurwitzLayerRegion 1 2 1 2 (x/H) (X/H) (y/G) (Y/G) m s,
    ((r.1.1⁻¹:ℝ):ℂ)*hurwitzLayerAreaTest p K L m s w z r

private theorem label_quadrature {α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {μ : Measure α} (L : α→ι) (lm : Measurable L) (S : Finset ι) (f : α→ℝ) (fm : Measurable f)
    (W : ι→ℂ) (wm : Measurable W) (g : α→ℂ) (gm : Measurable g) {C d : ℝ}
    (size : μ (L⁻¹'(S:Set ι)) < ⊤)
    (bound : ∀z,L z∈S → ‖f z‖ ≤ 1 ∧ ‖W (L z)-g z‖ ≤ d ∧ ‖g z‖ ≤ C) :
    ‖(∑i∈S,((∫z in L⁻¹'({i}:Set ι),f z ∂μ:ℝ):ℂ)*W i)-
      (∫z in L⁻¹'(S:Set ι),(f z:ℂ)*g z ∂μ)‖ ≤ d*μ.real (L⁻¹'(S:Set ι)) := by
  classical
  let D:=L⁻¹'(S:Set ι)
  let F (z : α):=(f z:ℂ)*W (L z)
  let G (z : α):=(f z:ℂ)*g z
  have dm : MeasurableSet D := lm S.finite_toSet.measurableSet
  have fi : IntegrableOn F D μ := by
    apply IntegrableOn.of_bound size ((Complex.continuous_ofReal.measurable.comp fm).mul (wm.comp lm)).aestronglyMeasurable (d+C)
    filter_upwards [ae_restrict_mem dm] with z hz
    obtain ⟨h,h',h''⟩:=bound z hz
    have t:=norm_add_le (W (L z)-g z) (g z)
    rw [sub_add_cancel] at t
    change ‖(f z:ℂ)*_‖ ≤ _;rw [norm_mul,Complex.norm_real]
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans ((one_mul _).le.trans (t.trans (add_le_add h' h'')))
  have gi : IntegrableOn G D μ := by
    apply IntegrableOn.of_bound size ((Complex.continuous_ofReal.measurable.comp fm).mul gm).aestronglyMeasurable C
    filter_upwards [ae_restrict_mem dm] with z hz
    obtain ⟨h,_,e⟩:=bound z hz
    change ‖(f z:ℂ)*_‖ ≤ _;rw [norm_mul,Complex.norm_real]
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans ((one_mul _).le.trans e)
  have atom (i : ι) : ((∫z in L⁻¹'({i}:Set ι),f z ∂μ:ℝ):ℂ)*W i =
      ∫z in L⁻¹'({i}:Set ι),F z ∂μ := by
    rw [←integral_complex_ofReal,←integral_mul_const]
    apply setIntegral_congr_fun (lm (measurableSet_singleton i))
    intro z hz;change L z=i at hz;simp [F,hz]
  simp_rw [atom]
  rw [hurwitz_integral_disjoint_labels L lm S F fi]
  change ‖(∫z in D,F z ∂μ)-(∫z in D,G z ∂μ)‖ ≤ _
  rw [←integral_sub fi gi]
  apply norm_setIntegral_le_of_norm_le_const size
  intro z hz
  obtain ⟨h,h',_⟩:=bound z hz
  change ‖(f z:ℂ)*_-(f z:ℂ)*_‖ ≤ _
  rw [←mul_sub,norm_mul,Complex.norm_real]
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans ((one_mul _).le.trans h')

private theorem size_bound {a A b B : ℝ} (a0 : 0 ≤ a) (aA : a ≤ A) (_bB : b ≤ B) (m : ℤ) (s : Bool) :
    volume.real (hurwitzLayerRegion 1 2 1 2 a A b B m s) ≤ A := by
  let D:=hurwitzLayerRegion 1 2 1 2 a A b B m s
  let Q: Set HurwitzLayerPoint := (Set.Ioc (1:ℝ) 2×ˢSet.Ioc (1:ℝ) 2)×ˢSet.Ioc a A
  have sub : D⊆Q:=fun r hr=>⟨⟨hr.1,hr.2.1⟩,hr.2.2.1⟩
  have vol : volume Q=ENNReal.ofReal (A-a) := by
    dsimp only [Q]
    rw [Measure.volume_eq_prod (ℝ×ℝ) ℝ,Measure.prod_prod,Measure.volume_eq_prod ℝ ℝ,Measure.prod_prod]
    simp only [Real.volume_Ioc];norm_num
  have id:=ENNReal.toReal_mono (show volume Q≠⊤ from vol.trans_ne ENNReal.ofReal_ne_top) (measure_mono sub)
  rw [vol,ENNReal.toReal_ofReal (sub_nonneg.mpr aA)] at id
  exact id.trans (sub_le_self _ a0)

theorem hurwitz_layer_bin_quadrature {a : ℝ} (ap : 0 < a) : ∃ C : ℝ,0 ≤ C ∧
    ∀{p K L x X y Y : ℕ},0 < p → 0 < K → 0 < L → x ≤ X → y ≤ Y → a ≤ (K:ℝ)*x/p → a ≤ (L:ℝ)*y/p →
    ∀(m : ℤ) (s w z : Bool),
    let T:=hurwitzFourCellMass K L x y (hurwitzConductorReferencePrefix p K L m s x y)
    ‖(p:ℂ)*hurwitzLayerWeightSum p K L x X y Y w z T-(hurwitzMeanDeterminant m.natAbs:ℂ)*
      hurwitzLayerProfileIntegral p K L x X y Y m s w z‖ ≤
      C*((2*(K:ℝ)+X)/p+(2*(L:ℝ)+Y)/p)*((X:ℝ)/((p:ℝ)/L)) := by
  obtain ⟨C,c0,bnd⟩:=hurwitz_layer_test_oscillation ap
  refine ⟨C,c0,?_⟩
  intro p K L x X y Y pp kp lp xX yY ax ay m s w z T
  let S:=hurwitzLayerBox K (2*K) L (2*L) x X y Y
  let F:=hurwitzLayerAreaTest p K L m s w z
  let W:=hurwitzLayerGridTest p w z
  let f (r : HurwitzLayerPoint):=r.1.1⁻¹
  let Lb:=hurwitzPhysicalLabel p K L m s
  let H:ℝ:=(p:ℝ)/L
  let G:ℝ:=(p:ℝ)/K
  let D:=hurwitzLayerRegion 1 2 1 2 (x/H) (X/H) (y/G) (Y/G) m s
  let c:=hurwitzMeanDeterminant m.natAbs
  let d:=C*((2*(K:ℝ)+X)/p+(2*(L:ℝ)+Y)/p)
  have kr:=Nat.cast_pos (α:=ℝ).mpr kp
  have lr:=Nat.cast_pos (α:=ℝ).mpr lp
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have hp : 0 < H := div_pos pr lr
  have gp : 0 < G := div_pos pr kr
  have geo:=hurwitz_layer_label_region kr lr hp gp K (2*K) L (2*L) x X y Y (m:ℝ) s
  push_cast at geo
  rw [div_self kr.ne',div_self lr.ne',mul_div_cancel_right₀ _ kr.ne',mul_div_cancel_right₀ _ lr.ne'] at geo
  change Lb⁻¹'(S:Set HurwitzLayerIndex)=D at geo
  have dm : volume (Lb⁻¹'(S:Set HurwitzLayerIndex))<⊤ := by rw [geo];exact hurwitz_layer_region_finite ..
  have bound (r : HurwitzLayerPoint) (mem : Lb r∈S) :
      ‖f r‖ ≤ 1 ∧ ‖W (Lb r)-F r‖ ≤ d ∧ ‖F r‖ ≤ C := by
    have hr : r∈D := geo ▸ (show r∈Lb⁻¹'(S:Set HurwitzLayerIndex) from mem)
    have u1 : 1 ≤ r.1.1:=hr.1.1.le
    refine ⟨?_,bnd pp ax ay m s w z r mem⟩
    change ‖r.1.1⁻¹‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans u1))]
    simpa using inv_anti₀ zero_lt_one u1
  have quad:=label_quadrature Lb (hurwitz_layer_label_meas ..) S f (by dsimp [f];fun_prop) W
    (measurable_of_countable W) F (hurwitz_layer_area_test_meas ..) dm bound
  rw [geo] at quad
  have id : (p:ℂ)*hurwitzLayerWeightSum p K L x X y Y w z T=
      (c:ℂ)*(∑i∈S,((∫r in Lb⁻¹'({i}:Set HurwitzLayerIndex),f r:ℝ):ℂ)*W i) := by
    dsimp only [S,hurwitzLayerBox,hurwitzLayerWeightSum]
    simp_rw [sum_product,mul_sum]
    apply sum_congr rfl;intro k hk;apply sum_congr rfl;intro l hl
    apply sum_congr rfl;intro h hh;apply sum_congr rfl;intro j hj
    rw [show T k l h j=hurwitzLayerAtom p K L m s k l h j from hurwitz_four_mass_eq_atom pp kp lp m s
      (mem_Ioc.mp hk).1 (mem_Ioc.mp hl).1 (mem_Ioc.mp hh).1 (mem_Ioc.mp hj).1]
    unfold hurwitzLayerAtom;rw [Complex.ofReal_mul]
    have eq:=hurwitz_layer_grid_weight pp w z ((k,l),(h,j))
    dsimp only at eq
    dsimp only [W];rw [←eq];ring
  rw [id,←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hurwitz_mean_determinant_bounds _).1]
  have den : 0 ≤ d := by dsimp [d];positivity
  have vol:=size_bound (div_nonneg (Nat.cast_nonneg x) hp.le) (div_le_div_of_nonneg_right (Nat.cast_le.mpr xX) hp.le)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr yY) gp.le) m s
  exact (mul_le_mul_of_nonneg_right (hurwitz_mean_determinant_bounds _).2 (norm_nonneg _)).trans
    ((one_mul _).le.trans (quad.trans (mul_le_mul_of_nonneg_left vol den)))

end YoungWu
end

-- LosslessRadialLayer
section
open Finset Real MeasureTheory
open scoped ComplexConjugate
namespace YoungWu

noncomputable def hurwitzPrimitiveRadialLayer (p K L x X y Y : ℕ) (m : ℤ) (s w z : Bool) : ℂ :=
  ∑k∈Ioc K (2*K),∑l∈Ioc L (2*L),∑q∈hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*m) s x X y Y,
    hurwitzMellinAreaWeight p w (q.1*k)*conj (hurwitzMellinAreaWeight p z (q.2*l))

theorem hurwitz_primitive_radial_layer_eq (p K L x X y Y : ℕ) (m : ℤ) (s w z : Bool) :
    hurwitzPrimitiveRadialLayer p K L x X y Y m s w z=
      hurwitzLayerWeightSum p K L x X y Y w z (hurwitzPrimitiveLayerIndicator p m s) := by
  unfold hurwitzPrimitiveRadialLayer hurwitzLayerWeightSum
  apply sum_congr rfl;intro k _;apply sum_congr rfl;intro l _
  unfold hurwitzPrimitiveDeterminantPoints hurwitzPrimitiveLayerIndicator
  rw [sum_filter,sum_product,sum_filter];apply sum_congr rfl;intro i _
  by_cases hik : i.Coprime k
  · rw [ite_eq_left hik,sum_filter];apply sum_congr rfl;intro j _
    by_cases hjl : j.Coprime l <;> simp [hjl];split_ifs <;> simp_all
  · simp [hik]

private theorem scale {a p k l x y : ℝ} (ap : 0 < a) (pp : 0 < p) (kp : 0 ≤ k) (_lp : 0 ≤ l) (xp : 0 ≤ x) (_yp : 0 ≤ y)
    (ax : a ≤ k*x/p) (ay : a ≤ l*y/p) :
    p^3*(k*l*x*y)^(-(3/2:ℝ)) ≤ (a^3)⁻¹ := by
  have lo : (a*p)^2 ≤ k*l*x*y := by
    have z:=mul_le_mul ((le_div_iff₀ pp).mp ax) ((le_div_iff₀ pp).mp ay) (mul_nonneg ap.le pp.le) (mul_nonneg kp xp)
    nlinarith only [z]
  have zz := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (mul_pos ap pp)) lo (show -(3/2:ℝ) ≤ 0 by norm_num)
  apply (mul_le_mul_of_nonneg_left zz (pow_nonneg pp.le 3)).trans_eq
  rw [←Real.rpow_natCast (a*p) 2,←Real.rpow_mul (mul_nonneg ap.le pp.le)]
  norm_num only [Nat.cast_ofNat,show (2:ℝ)*(-(3/2:ℝ))= -(3:ℝ) by norm_num]
  rw [Real.rpow_neg (mul_nonneg ap.le pp.le),show (a*p)^(3:ℝ)=(a*p)^3 by exact Real.rpow_natCast ..,mul_pow]
  field_simp

theorem hurwitz_lossless_radial_layer {ε a B R : ℝ} (ep : 0 < ε) (ap : 0 < a) (B0 : 0 ≤ B) (R2 : 2 ≤ R) :
    ∃ C A Q : ℝ,0 ≤ C ∧ 0 ≤ A ∧ 0 ≤ Q ∧
    ∀{p K L x X y Y : ℕ},p.Prime → 0 < K → 0 < L → 2*K < p → 2*L < p →
    0 < x → 0 < y → x ≤ X → y ≤ Y → a ≤ (K:ℝ)*x/p → a ≤ (L:ℝ)*y/p →
    (X:ℝ) ≤ R*x → (Y:ℝ) ≤ R*y → (X:ℝ)/((p:ℝ)/L) ≤ B → (Y:ℝ)/((p:ℝ)/K) ≤ B →
    ∀ (m : ℤ),m ≠ 0 → ∀(s w z : Bool),
    ‖hurwitzPrimitiveRadialLayer p K L x X y Y m s w z-(hurwitzMeanDeterminant m.natAbs:ℂ)*
       hurwitzLayerProfileIntegral p K L x X y Y m s w z‖ ≤
    Q*(hurwitzConductorPrefixBudget C A ε p K L m B+(K:ℝ)*L/p+(1/(K:ℝ)+1/(L:ℝ))) := by
  obtain ⟨C,A,Q,c0,a0,q0,disc⟩:=hurwitz_lossless_mellin_bins ep
  obtain ⟨D,d0,cont⟩:=hurwitz_layer_bin_quadrature ap
  let M:=Q*(4*R)^4*(a^3)⁻¹
  let N:=D*B*(4+B)
  have m0 : 0 ≤ M := by dsimp [M];positivity
  have n0 : 0 ≤ N := by dsimp [N];positivity
  refine ⟨C,A,M+N,c0,a0,add_nonneg m0 n0,?_⟩
  intro p K L x X y Y hp kp lp below belowL xp yp xX yY ax ay XR YR XB YB m mn s w z
  have kr:=Nat.cast_pos (α:=ℝ).mpr kp;have lr:=Nat.cast_pos (α:=ℝ).mpr lp
  have pr:=Nat.cast_pos (α:=ℝ).mpr hp.pos
  let E:=hurwitzConductorPrefixBudget C A ε p K L m B
  let Z:ℝ:=(K:ℝ)*L/p
  let I:ℝ:=1/(K:ℝ)+1/(L:ℝ)
  have i0 : 0 ≤ I := by dsimp [I];positivity
  have z0 : 0 ≤ Z := by dsimp [Z];positivity
  have log0 : 0 ≤ log (1+4*((K:ℝ)+L)) := log_nonneg (by linarith)
  have e0 : 0 ≤ E := by dsimp [E,hurwitzConductorPrefixBudget];positivity
  have hdisc:=disc hp kp lp below belowL xp yp xX yY m mn s w z R2 XR YR XB YB
  have hcont:=cont hp.pos kp lp xX yY ax ay m s w z
  have sc:=scale ap pr kr.le lr.le (Nat.cast_nonneg x) (Nat.cast_nonneg y) ax ay
  have pay : Q*(p:ℝ)^3*E*(4*R)^4*((K:ℝ)*L*x*y)^(-(3/2:ℝ)) ≤ M*E := by
    dsimp [M]
    have z:=mul_le_mul_of_nonneg_left sc (show 0 ≤ Q*(4*R)^4*E by positivity)
    linarith only [z]
  have xB : (X:ℝ)/p ≤ B/L := by
    apply (div_le_div_iff₀ pr lr).mpr
    have h:=((le_div_iff₀ lr).mp (show (X:ℝ) ≤ (B*p)/L by
      have d:=(div_le_iff₀ (div_pos pr lr)).mp XB
      simpa only [←mul_div_assoc] using d))
    exact h
  have yB : (Y:ℝ)/p ≤ B/K := by
    apply (div_le_div_iff₀ pr kr).mpr
    have d:=(div_le_iff₀ (div_pos pr kr)).mp YB
    exact (le_div_iff₀ kr).mp (by simpa only [←mul_div_assoc] using d)
  have kZ : (K:ℝ)/p ≤ Z := div_le_div_of_nonneg_right (le_mul_of_one_le_right kr.le (by exact_mod_cast lp)) pr.le
  have lZ : (L:ℝ)/p ≤ Z := div_le_div_of_nonneg_right (le_mul_of_one_le_left lr.le (by exact_mod_cast kp)) pr.le
  have diam : (2*(K:ℝ)+X)/p+(2*(L:ℝ)+Y)/p ≤ (4+B)*(Z+I) := by
    simp only [add_div,mul_div_assoc]
    have eq : B/L+B/K=B*I := by dsimp [I];ring
    nlinarith only [kZ,lZ,xB,yB,eq,mul_nonneg B0 z0,i0]
  have cost : D*((2*(K:ℝ)+X)/p+(2*(L:ℝ)+Y)/p)*((X:ℝ)/((p:ℝ)/L)) ≤ N*(Z+I) := by
    have h:=mul_le_mul (mul_le_mul_of_nonneg_left diam d0) XB (by positivity) (by positivity)
    exact h.trans_eq (by dsimp only [N];ring)
  rw [hurwitz_primitive_radial_layer_eq]
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
  apply (add_le_add (hdisc.trans pay) (hcont.trans cost)).trans
  change M*E+N*(Z+I) ≤ (M+N)*(E+Z+I)
  nlinarith only [mul_nonneg m0 z0,mul_nonneg m0 i0,mul_nonneg n0 e0]

end YoungWu
end

-- LayerShape
section
open Real Finset MeasureTheory
open scoped ComplexConjugate
namespace YoungWu

noncomputable def hurwitzNormalizedLayerIntegral (ρ : ℝ) (x X y Y : ℝ) (m : ℤ) (s w z : Bool) : ℂ :=
  ∫r : HurwitzLayerPoint in hurwitzLayerRegion 1 2 1 2 x X y Y m s,
    ((r.1.1⁻¹:ℝ):ℂ)*(hurwitzNormalizedSignedProfile w (ρ*r.1.1*r.2)*
    conj (hurwitzNormalizedSignedProfile z (ρ⁻¹*r.1.2*hurwitzChordPartner r.1.1 r.1.2 m s r.2)))

theorem hurwitz_layer_shape_exact {p K L : ℕ} (pp : 0 < p) (kp : 0 < K) (lp : 0 < L)
    (x X y Y : ℕ) (m : ℤ) (s w z : Bool) :
    hurwitzLayerProfileIntegral p K L x X y Y m s w z =
    hurwitzNormalizedLayerIntegral ((K:ℝ)/L) (x/((p:ℝ)/L)) (X/((p:ℝ)/L))
      (y/((p:ℝ)/K)) (Y/((p:ℝ)/K)) m s w z := by
  have kr:=(Nat.cast_pos (α:=ℝ).mpr kp).ne'
  have lr:=(Nat.cast_pos (α:=ℝ).mpr lp).ne'
  have pr:=(Nat.cast_pos (α:=ℝ).mpr pp).ne'
  unfold hurwitzLayerProfileIntegral hurwitzNormalizedLayerIntegral hurwitzLayerAreaTest
  apply integral_congr_ae;filter_upwards with r
  have first : r.1.1*K*(r.2*((p:ℝ)/L))/p=((K:ℝ)/L)*r.1.1*r.2 := by field_simp
  have second : r.1.2*L*(hurwitzChordPartner r.1.1 r.1.2 m s r.2*((p:ℝ)/K))/p=
      ((K:ℝ)/L)⁻¹*r.1.2*hurwitzChordPartner r.1.1 r.1.2 m s r.2 := by field_simp
  simp_rw [first,second]

theorem hurwitz_layer_floor_width {H a : ℝ} (hp : 0 < H) (a0 : 0 ≤ a) :
    (⌊a*H⌋₊:ℝ)/H ≤ a ∧ a-(⌊a*H⌋₊:ℝ)/H ≤ 1/H := by
  have lo:=Nat.floor_le (mul_nonneg a0 hp.le)
  have hi:=Nat.lt_floor_add_one (a*H)
  refine ⟨(div_le_iff₀ hp).mpr lo,?_⟩
  rw [sub_div' hp.ne',div_le_div_iff_of_pos_right hp];linarith

end YoungWu
end

-- LayerStrips
section
open Real MeasureTheory
namespace YoungWu

theorem hurwitz_layer_strip_volume {x X y Y : ℝ} (xX : x ≤ X) (yY : y ≤ Y) (m : ℤ) (s : Bool) :
    volume.real (hurwitzLayerRegion 1 2 1 2 x X y Y m s) ≤ 2*min (X-x) (Y-y) := by
  let D:=hurwitzLayerRegion 1 2 1 2 x X y Y m s
  let δ:=min (X-x) (Y-y)
  let J (u v : ℝ):=hurwitzNormalizedChord u v m s x X y Y
  have d0 : 0 ≤ δ := le_min (sub_nonneg.mpr xX) (sub_nonneg.mpr yY)
  have jbound (u : ℝ) (hu:u∈Set.uIoc (1:ℝ) 2) (v : ℝ) (hv:v∈Set.uIoc (1:ℝ) 2) : ‖J u v‖ ≤ δ := by
    rw [Set.uIoc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hu hv
    have up:=zero_lt_one.trans hu.1
    have vp:=zero_lt_one.trans hv.1
    let a:=hurwitzDeterminantLower u v m x y Y s
    let b:=hurwitzDeterminantUpper u v m X y Y s
    change ‖max 0 (b-a)/u‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (le_max_left ..) up.le)]
    apply le_min
    · apply (div_le_self (le_max_left _ _) hu.1.le).trans;apply max_le (sub_nonneg.mpr xX)
      exact sub_le_sub (min_le_left ..) (le_max_left ..)
    · apply (div_le_iff₀ up).mpr;apply max_le (mul_nonneg (sub_nonneg.mpr yY) up.le)
      have bnd:=sub_le_sub (min_le_right X (((m:ℝ)+(if s then -(u*y) else u*Y))/v))
        (le_max_right x (((m:ℝ)+(if s then -(u*Y) else u*y))/v))
      apply bnd.trans
      have aeq : ((m:ℝ)+(if s then -(u*y) else u*Y))/v-((m:ℝ)+(if s then -(u*Y) else u*y))/v=
          ((Y-y)*u)/v := by cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> ring
      rw [aeq];exact div_le_self (mul_nonneg (sub_nonneg.mpr yY) up.le) hv.1.le
  have bnd:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(1:ℝ)) (b:=2) (C:=δ) (fun u hu=>
    (intervalIntegral.norm_integral_le_of_norm_le_const (jbound u hu)).trans_eq (by norm_num))
  norm_num only [show |(2:ℝ)-1|=1 by norm_num,mul_one] at bnd
  have dm : MeasurableSet D:=hurwitz_layer_region_meas ..
  have df : volume D<⊤:=hurwitz_layer_region_finite ..
  have fi:=hurwitz_layer_density_integrable (a:=1) (A:=2) (b:=1) (B:=2) (x:=x) (X:=X) (y:=y) (Y:=Y) (m:=m) le_rfl s
  have h:=setIntegral_mono_on (integrableOn_const (μ:=volume) (C:=(1:ℝ)) df.ne) (fi.const_mul 2) dm
    (fun r hr=>show (1:ℝ) ≤ 2*r.1.1⁻¹ from (by rw [←div_eq_mul_inv,le_div_iff₀ (zero_lt_one.trans hr.1.1),one_mul];exact hr.1.2))
  rw [setIntegral_const,smul_eq_mul,mul_one,integral_const_mul,hurwitz_layer_density_integral
    le_rfl (by norm_num) zero_le_one (by norm_num)] at h
  apply h.trans
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans bnd) (by norm_num)

private theorem volume_union {S A B : Set HurwitzLayerPoint} (sub : S⊆A∪B) (a : volume A<⊤) (b : volume B<⊤) :
    volume.real S ≤ volume.real A+volume.real B :=
  (measureReal_mono sub (measure_union_lt_top a b).ne).trans (measureReal_union_le ..)

theorem hurwitz_layer_endpoint_volume {x' X' y' Y' x X y Y : ℝ}
    (xx : x' ≤ x) (XX : X' ≤ X) (yy : y' ≤ y) (YY : Y' ≤ Y)
    (xX' : x' ≤ X') (xX : x ≤ X) (yY' : y' ≤ Y') (yY : y ≤ Y) (m : ℤ) (s : Bool) :
    let R:=fun a b c d=>hurwitzLayerRegion 1 2 1 2 a b c d m s
    let A:=R x' X' y' Y';let B:=R x X y Y
    volume.real (A\B)+volume.real (B\A) ≤ 2*((x-x')+(X-X')+(y-y')+(Y-Y')) := by
  intro R A B
  have l : A\B⊆R x' x y' Y' ∪ R x' X' y' y := by
    intro r h
    obtain ⟨hr,hn⟩:=h
    by_cases hx : r.2 ≤ x
    · exact Or.inl ⟨hr.1,hr.2.1,⟨hr.2.2.1.1,hx⟩,hr.2.2.2⟩
    · right;refine ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,?_⟩
      by_contra! hy
      exact hn ⟨hr.1,hr.2.1,⟨lt_of_not_ge hx,(hr.2.2.1.2).trans XX⟩,hy,(hr.2.2.2.2).trans YY⟩
  have r : B\A⊆R X' X y Y ∪ R x X Y' Y := by
    intro r h
    obtain ⟨hr,hn⟩:=h
    by_cases hx : X' < r.2
    · exact Or.inl ⟨hr.1,hr.2.1,⟨hx,hr.2.2.1.2⟩,hr.2.2.2⟩
    · right;refine ⟨hr.1,hr.2.1,hr.2.2.1,?_,hr.2.2.2.2⟩
      by_contra! hy
      exact hn ⟨hr.1,hr.2.1,⟨xx.trans_lt hr.2.2.1.1,le_of_not_gt hx⟩,yy.trans_lt hr.2.2.2.1,hy⟩
  have lsize:=volume_union l (hurwitz_layer_region_finite ..) (hurwitz_layer_region_finite ..)
  have rsize:=volume_union r (hurwitz_layer_region_finite ..) (hurwitz_layer_region_finite ..)
  have h₁:=(hurwitz_layer_strip_volume xx yY' m s).trans (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num : (0:ℝ)≤2))
  have h₂:=(hurwitz_layer_strip_volume xX' yy m s).trans (mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num : (0:ℝ)≤2))
  have h₃:=(hurwitz_layer_strip_volume XX yY m s).trans (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num : (0:ℝ)≤2))
  have h₄:=(hurwitz_layer_strip_volume xX YY m s).trans (mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num : (0:ℝ)≤2))
  exact (add_le_add (lsize.trans (add_le_add h₁ h₂)) (rsize.trans (add_le_add h₃ h₄))).trans_eq (by ring)

end YoungWu
end

-- NormalizedLayerFloor
section
open Real MeasureTheory
open scoped ComplexConjugate
namespace YoungWu

private theorem displace {α : Type*} [MeasurableSpace α] {μ : Measure α} {A B : Set α} {f : α→ℂ}
    (am : MeasurableSet A) (bm : MeasurableSet B) (af : μ A<⊤) (bf : μ B<⊤)
    (fm : Measurable f) {C : ℝ} (bound : ∀r,r∈A ∨ r∈B → ‖f r‖ ≤ C) :
    ‖(∫r in A,f r ∂μ)-(∫r in B,f r ∂μ)‖ ≤ C*(μ.real (A\B)+μ.real (B\A)) := by
  have ai:=IntegrableOn.of_bound af fm.aestronglyMeasurable C ((ae_restrict_mem am).mono (fun r hr=>bound r (Or.inl hr)))
  have bi:=IntegrableOn.of_bound bf fm.aestronglyMeasurable C ((ae_restrict_mem bm).mono (fun r hr=>bound r (Or.inr hr)))
  have fa:=(measure_mono (Set.sdiff_subset (s:=A) (t:=B))).trans_lt af
  have fb:=(measure_mono (Set.sdiff_subset (s:=B) (t:=A))).trans_lt bf
  have ae:=integral_inter_add_sdiff bm ai
  have be:=integral_inter_add_sdiff am bi
  rw [Set.inter_comm B A] at be
  rw [←ae,←be,add_sub_add_left_eq_sub]
  apply (norm_sub_le ..).trans
  exact (add_le_add (norm_setIntegral_le_of_norm_le_const fa (fun r hr=>bound r (Or.inl hr.1)))
    (norm_setIntegral_le_of_norm_le_const fb (fun r hr=>bound r (Or.inr hr.1)))).trans_eq (by ring)

theorem hurwitz_normalized_layer_endpoints {a : ℝ} (ap : 0 < a) : ∃ C : ℝ,0 ≤ C ∧
    ∀{ρ x' X' y' Y' x X y Y : ℝ},0 < ρ → a ≤ ρ*x' → a ≤ ρ⁻¹*y' →
    x' ≤ x → X' ≤ X → y' ≤ y → Y' ≤ Y → x' ≤ X' → x ≤ X → y' ≤ Y' → y ≤ Y →
    ∀(m : ℤ) (s w z : Bool),
    ‖hurwitzNormalizedLayerIntegral ρ x' X' y' Y' m s w z-hurwitzNormalizedLayerIntegral ρ x X y Y m s w z‖ ≤
    C*((x-x')+(X-X')+(y-y')+(Y-Y')) := by
  obtain ⟨F,f0,W⟩:=hurwitz_signed_profile_lipschitz ap
  refine ⟨2*F^2,by positivity,?_⟩
  intro ρ x' X' y' Y' x X y Y rp xa ya xx XX yy YY xX' xX yY' yY m s w z
  let J (r : HurwitzLayerPoint):=hurwitzChordPartner r.1.1 r.1.2 m s r.2
  let f (r : HurwitzLayerPoint):=((r.1.1⁻¹:ℝ):ℂ)*(hurwitzNormalizedSignedProfile w (ρ*r.1.1*r.2)*
    conj (hurwitzNormalizedSignedProfile z (ρ⁻¹*r.1.2*J r)))
  have jm : Measurable J := by
    dsimp only [J,hurwitzChordPartner];cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  have fm : Measurable f := by
    unfold f
    apply ((Complex.continuous_ofReal.measurable.comp ((measurable_fst.comp measurable_fst).inv))).mul
    apply ((hurwitz_signed_profile_measurable w).comp (by fun_prop)).mul
    exact Complex.continuous_conj.measurable.comp ((hurwitz_signed_profile_measurable z).comp (by fun_prop))
  let R:=fun a b c d=>hurwitzLayerRegion 1 2 1 2 a b c d m s
  have r0:=inv_pos.mpr rp
  have x0 : 0 < x' := pos_of_mul_pos_right (ap.trans_le xa) rp.le
  have y0 : 0 < y' := pos_of_mul_pos_right (ap.trans_le ya) r0.le
  have bound {a b c d : ℝ} (ax : x' ≤ a) (ay : y' ≤ c) (r : HurwitzLayerPoint) (hr:r∈R a b c d) : ‖f r‖ ≤ F^2 := by
    have u1:=hr.1.1.le;have v1:=hr.2.1.1.le
    have hx:=ax.trans hr.2.2.1.1.le;have jy:=ay.trans hr.2.2.2.1.le
    have i0:=inv_nonneg.mpr (zero_le_one.trans u1)
    dsimp only [f];rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg i0,Complex.norm_conj]
    have hx' : ρ*x' ≤ ρ*r.1.1*r.2 := by
      rw [mul_assoc];exact mul_le_mul_of_nonneg_left (hx.trans (le_mul_of_one_le_left (x0.le.trans hx) u1)) rp.le
    have hy' : ρ⁻¹*y' ≤ ρ⁻¹*r.1.2*J r := by
      rw [mul_assoc];exact mul_le_mul_of_nonneg_left (jy.trans (le_mul_of_one_le_left (y0.le.trans jy) v1)) r0.le
    apply (mul_le_mul_of_nonneg_right (show r.1.1⁻¹ ≤ 1 by simpa using inv_anti₀ zero_lt_one u1) (by positivity)).trans
    rw [one_mul,pow_two];exact mul_le_mul ((W w).1 _ (xa.trans hx')) ((W z).1 _ (ya.trans hy')) (norm_nonneg _) f0
  have osc:=displace (μ:=volume) (A:=R x' X' y' Y') (B:=R x X y Y) (hurwitz_layer_region_meas ..) (hurwitz_layer_region_meas ..)
    (hurwitz_layer_region_finite ..) (hurwitz_layer_region_finite ..) fm (fun r h=>h.elim (bound le_rfl le_rfl r) (bound xx yy r))
  exact (osc.trans (mul_le_mul_of_nonneg_left (hurwitz_layer_endpoint_volume xx XX yy YY xX' xX yY' yY m s) (sq_nonneg _))).trans_eq (by ring)

theorem hurwitz_layer_fixed_floor {a : ℝ} (ap : 0 < a) : ∃ C : ℝ,0 ≤ C ∧ ∀{ρ H G x X y Y : ℝ},
    0 < ρ → 0 < H → 0 < G → 0 ≤ x → x ≤ X → 0 ≤ y → y ≤ Y →
    a ≤ ρ*((⌊x*H⌋₊:ℝ)/H) → a ≤ ρ⁻¹*((⌊y*G⌋₊:ℝ)/G) → ∀(m : ℤ) (s w z : Bool),
    ‖hurwitzNormalizedLayerIntegral ρ ((⌊x*H⌋₊:ℝ)/H) ((⌊X*H⌋₊:ℝ)/H)
      ((⌊y*G⌋₊:ℝ)/G) ((⌊Y*G⌋₊:ℝ)/G) m s w z-hurwitzNormalizedLayerIntegral ρ x X y Y m s w z‖ ≤ C*(1/H+1/G) := by
  obtain ⟨C,c0,e⟩:=hurwitz_normalized_layer_endpoints ap
  refine ⟨2*C,by positivity,?_⟩
  intro ρ H G x X y Y rp hp gp x0 xX y0 yY xa ya m s w z
  have a:=hurwitz_layer_floor_width hp x0;have b:=hurwitz_layer_floor_width hp (x0.trans xX)
  have c:=hurwitz_layer_floor_width gp y0;have d:=hurwitz_layer_floor_width gp (y0.trans yY)
  have eq:=e rp xa ya a.1 b.1 c.1 d.1 (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.floor_mono (mul_le_mul_of_nonneg_right xX hp.le))) hp.le)
    xX (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.floor_mono (mul_le_mul_of_nonneg_right yY gp.le))) gp.le) yY m s w z
  exact (eq.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add a.2 b.2) c.2) d.2) c0)).trans_eq (by ring)

end YoungWu
end

-- CompactPhysicalLevels
section
open Finset Real
namespace YoungWu

def hurwitzCompactLevels (N : ℕ) := (Finset.Icc (-(N:ℤ)) (N:ℤ)).erase 0

private theorem detect {p N : ℕ} (pp : 0<p) {f : ℤ} (cap : |f|≤(p:ℤ)*N) :
    (if f≠0 ∧ (p:ℤ)∣f then (1:ℝ) else 0)=
    ∑ n∈hurwitzCompactLevels N,if f=(p:ℤ)*n then (1:ℝ) else 0 := by
  have zp : (0:ℤ)<p:=by exact_mod_cast pp
  by_cases havehit : f≠0 ∧ (p:ℤ)∣f
  · obtain ⟨fn,n,rfl⟩:=havehit
    have mn : n≠0:=fun e=>by simp [e] at fn
    have nr : |n|≤(N:ℤ):=by
      rw [abs_mul,abs_of_pos zp] at cap
      exact le_of_mul_le_mul_left cap zp
    have pos : n∈hurwitzCompactLevels N:=mem_erase.mpr ⟨mn,mem_Icc.mpr (abs_le.mp nr)⟩
    rw [sum_eq_single_of_mem n pos (fun z _ ne=>ite_eq_right (fun h=>ne ((mul_right_inj' zp.ne').mp h).symm))]
    simp [fn]
  · rw [ite_eq_right havehit]
    symm;apply sum_eq_zero;intro n hn;apply ite_eq_right;intro eq
    exact havehit ⟨eq ▸ mul_ne_zero zp.ne' (mem_erase.mp hn).1,⟨n,eq⟩⟩

private theorem detect_congruence {p k l h j : ℕ} [Fact p.Prime] (odd : p≠2) (hh : 0<h)
    (lp : 0<l) (hu : ¬p∣h) (lu : ¬p∣l) (s : Bool) :
    (h*l≠j*k ∧ ((h*l:ℕ):ZMod p)=(if s then -((j*k:ℕ):ZMod p) else ((j*k:ℕ):ZMod p))) ↔
      hurwitzDeterminantForm k l s h j≠0 ∧ (p:ℤ)∣hurwitzDeterminantForm k l s h j := by
  have cast (a b : ℕ) : (a:ZMod p)*b=((b*a:ℕ):ZMod p) := by push_cast;ring
  have eq : (p:ℤ)∣hurwitzDeterminantForm k l s h j ↔
      ((h*l:ℕ):ZMod p)=(if s then -((j*k:ℕ):ZMod p) else ((j*k:ℕ):ZMod p)) := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd];cases s <;>
      simp [hurwitzDeterminantForm,hurwitzDetSign,←sub_eq_add_neg,sub_eq_zero,add_eq_zero_iff_eq_neg,mul_comm]
  rw [eq];cases s with
  | false =>
    have ne : h*l≠j*k ↔ hurwitzDeterminantForm k l false h j≠0:=by
      simp only [hurwitzDeterminantForm,hurwitzDetSign,Bool.false_eq_true,ite_false,mul_neg,←sub_eq_add_neg,sub_ne_zero]
      rw [mul_comm (l:ℤ),mul_comm (k:ℤ)];exact_mod_cast Iff.rfl (a:=h*l≠j*k)
    rw [ne]
  | true =>
    have nz : 0<hurwitzDeterminantForm k l true h j := by
      simp only [hurwitzDeterminantForm,hurwitzDetSign,ite_true]
      have pos:=(Nat.cast_pos (α:=ℤ)).mpr (Nat.mul_pos lp hh)
      push_cast at pos;linarith only [pos,mul_nonneg (Nat.cast_nonneg (α:=ℤ) k) (Nat.cast_nonneg (α:=ℤ) j)]
    constructor
    · rintro ⟨_,cg⟩;exact ⟨nz.ne',cg⟩
    · rintro ⟨_,cg⟩;refine ⟨?_,cg⟩;intro same
      have two : (2:ZMod p)≠0 := by
        have notdvd : ¬p∣2:=fun d=>odd (((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp d))
        exact_mod_cast (fun q=>notdvd ((ZMod.natCast_eq_zero_iff (2:ℕ) p).mp q) : ((2:ℕ):ZMod p)≠0)
      have u : ((h*l:ℕ):ZMod p)≠0:=fun z=> (Nat.Prime.not_dvd_mul (Fact.out:p.Prime) hu lu) ((ZMod.natCast_eq_zero_iff ..).mp z)
      change ((h*l:ℕ):ZMod p)= -((j*k:ℕ):ZMod p) at cg
      rw [←same] at cg
      exact (mul_ne_zero two u) (by linear_combination cg)

theorem hurwitz_compact_levels_fiber {p N k l : ℕ} [Fact p.Prime] (odd : p≠2) (lp : 0<l) (lu : l<p)
    {x X y Y : ℕ} (below : X<p) (cap : X*l+Y*k≤p*N) (s : Bool) :
    (∑ h∈(Ioc x X).filter (fun h=>h.Coprime k),∑ j∈(Ioc y Y).filter (fun j=>j.Coprime l),
      hurwitzDistinctLinearWeight p k l s (fun _ _=>(1:ℝ)) h j)=
    ∑ n∈hurwitzCompactLevels N,((hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*n) s x X y Y).card:ℝ) := by
  classical
  let A:=(Ioc x X).filter (fun h=>h.Coprime k)
  let B:=(Ioc y Y).filter (fun j=>j.Coprime l)
  let F:=hurwitzDeterminantForm k l s
  have row (h : ℕ) (hh : h∈A) (j : ℕ) (hj : j∈B) : hurwitzDistinctLinearWeight p k l s (fun _ _=>(1:ℝ)) h j =
      ∑ n∈hurwitzCompactLevels N,if F h j=(p:ℤ)*n then (1:ℝ) else 0 := by
    have a:=mem_Ioc.mp (mem_filter.mp hh).1;have b:=mem_Ioc.mp (mem_filter.mp hj).1
    have hp : 0<h:=lt_of_le_of_lt (Nat.zero_le _) a.1
    have C := detect_congruence (k:=k) (j:=j) odd hp lp (Nat.not_dvd_of_pos_of_lt hp (a.2.trans_lt below)) (Nat.not_dvd_of_pos_of_lt lp lu) s
    unfold hurwitzDistinctLinearWeight;rw [if_congr C rfl rfl]
    apply detect (Fact.out:p.Prime).pos
    apply (abs_add_le ..).trans
    have sum : l*h+k*j≤p*N:=by simpa only [mul_comm l h,mul_comm k j] using (Nat.add_le_add (Nat.mul_le_mul_right l a.2) (Nat.mul_le_mul_right k b.2)).trans cap
    cases s <;> simpa [hurwitzDetSign,abs_mul] using (show (l:ℤ)*h+k*j≤(p:ℤ)*N by exact_mod_cast sum)
  change (∑ h∈A,∑ j∈B,_) = _
  calc
    _=∑ h∈A,∑ j∈B,∑ n∈hurwitzCompactLevels N,if F h j=(p:ℤ)*n then (1:ℝ) else 0 := sum_congr rfl (fun h hh=>sum_congr rfl (row h hh))
    _=_ := by
      simp_rw [sum_comm (s:=B) (t:=hurwitzCompactLevels N)]
      rw [sum_comm];apply sum_congr rfl;intro n _
      rw [←sum_product (f:=fun z:ℕ×ℕ=>if F z.1 z.2=(p:ℤ)*n then (1:ℝ) else 0),←sum_filter,sum_const,nsmul_eq_mul,mul_one]
      rfl

end YoungWu
end

-- IndependentConductor
section
open Real Finset
namespace YoungWu
open private rectangle split_rect from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part009WeightDecay

noncomputable def hurwitzPrimitiveWindow (a A b B : ℕ) : ℝ :=
  ∑ k∈Ioc a A,∑ _h∈(Ioc b B).filter (fun h=>h.Coprime k),(1:ℝ)

theorem hurwitz_primitive_window_card_bounds (a A b B : ℕ) :
    0≤hurwitzPrimitiveWindow a A b B ∧
    hurwitzPrimitiveWindow a A b B≤((A-a:ℕ):ℝ)*(B-b:ℕ) := by
  constructor
  · unfold hurwitzPrimitiveWindow;positivity
  · unfold hurwitzPrimitiveWindow
    trans ∑ _k∈Ioc a A,∑ _h∈Ioc b B,(1:ℝ)
    · apply sum_le_sum;intro k _
      exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _=>by norm_num)
    · simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc,mul_one];exact le_rfl

theorem hurwitz_primitive_window_mean {a A b B : ℕ} (aa : a≤A) (bb : b≤B) :
    |hurwitzPrimitiveWindow a A b B-(6/π^2)*((A:ℝ)-a)*((B:ℝ)-b)|≤
      4*((A:ℝ)+B)*(2+log (1+(A:ℝ)+B)) := by
  let Z:ℝ:=6/π^2
  let f (k h : ℕ):=(if h.Coprime k then (1:ℝ) else 0)-Z
  let E:=((A:ℝ)+B)*(2+log (1+(A:ℝ)+B))
  have ident {a A b B : ℕ} (aa : a≤A) (bb : b≤B) : rectangle f a A b B=
      hurwitzPrimitiveWindow a A b B-Z*((A:ℝ)-a)*((B:ℝ)-b) := by
    have row (k : ℕ) : (∑ h∈Ioc b B,if h.Coprime k then (1:ℝ) else 0)=((Ioc b B).filter (fun h=>h.Coprime k)).card := by
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    simp only [rectangle,f,hurwitzPrimitiveWindow,sum_sub_distrib,sum_const,nsmul_eq_mul,
      Nat.card_Ioc,Nat.cast_sub aa,Nat.cast_sub bb,row,mul_one];ring
  have pre (u v : ℕ) (ua : u≤A) (vb : v≤B) : |rectangle f 0 u 0 v|≤E := by
    rw [ident (Nat.zero_le u) (Nat.zero_le v)]
    simp only [Nat.cast_zero,sub_zero]
    have e:=hurwitz_coprime_prefix_mean u v
    apply e.trans
    have t : (u:ℝ)+v≤(A:ℝ)+B:=add_le_add (Nat.cast_le.mpr ua) (Nat.cast_le.mpr vb)
    have lg:=log_nonneg (show (1:ℝ)≤1+A+B by linarith only [Nat.cast_nonneg (α:=ℝ) A,Nat.cast_nonneg (α:=ℝ) B])
    by_cases z : u+v=0
    · obtain ⟨rfl,rfl⟩:=Nat.add_eq_zero_iff.mp z
      simp only [Nat.cast_zero,add_zero,zero_mul]
      dsimp only [E];positivity
    · have up : (0:ℝ)<(u:ℝ)+v:=by exact_mod_cast Nat.pos_of_ne_zero z
      have l:=log_le_log up (by linarith only [t] : (u:ℝ)+v≤1+A+B)
      have one : (1:ℝ)≤(u:ℝ)+v:=by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr z)
      exact mul_le_mul t (by linarith only [l]) (by linarith only [log_nonneg one]) (by positivity)
  change |hurwitzPrimitiveWindow a A b B-Z*((A:ℝ)-a)*((B:ℝ)-b)|≤_
  rw [←ident aa bb,split_rect _ aa bb]
  have q := (abs_sub ..).trans (add_le_add ((abs_sub ..).trans (add_le_add (pre A B le_rfl le_rfl) (pre a B aa le_rfl)))
    ((abs_sub ..).trans (add_le_add (pre A b le_rfl bb) (pre a b aa bb))))
  exact q.trans_eq (by dsimp only [E];ring)

end YoungWu
end

-- CompactRadialSplit
section
open Finset Real
open scoped ComplexConjugate
namespace YoungWu


noncomputable def hurwitzCompactOneRay (p K x X : ℕ) (w : Bool) : ℂ :=
  ∑k∈Ioc K (2*K),∑h∈(Ioc x X).filter (fun h=>h.Coprime k),hurwitzMellinAreaWeight p w (h*k)

noncomputable def hurwitzCompactIndependentMass (p K L x X y Y : ℕ) (w z : Bool) : ℂ :=
  hurwitzCompactOneRay p K x X w*conj (hurwitzCompactOneRay p L y Y z)/(p:ℂ)

noncomputable def hurwitzCenteredRadialBox (p K L x X y Y : ℕ) (s w z : Bool) : ℂ :=
  ∑k∈Ioc K (2*K),∑l∈Ioc L (2*L),∑h∈(Ioc x X).filter (fun h=>h.Coprime k),
    ∑j∈(Ioc y Y).filter (fun j=>j.Coprime l),(hurwitzDistinctDensityKernel p k l s h j:ℂ)*
      (hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l)))

set_option maxHeartbeats 650000 in
theorem hurwitz_compact_radial_split {p K L N x X y Y : ℕ} [Fact p.Prime] (odd : p≠2) (lp : 0 < L)
    (lu : 2*L < p) (xu : X < p) (cap : X*(2*L)+Y*(2*K) ≤ p*N) (s w z : Bool) :
    hurwitzCenteredRadialBox p K L x X y Y s w z =
    (∑ n∈hurwitzCompactLevels N,hurwitzPrimitiveRadialLayer p K L x X y Y n s w z)-
      hurwitzCompactIndependentMass p K L x X y Y w z := by
  let S:=Ioc K (2*K)
  let T:=Ioc L (2*L)
  let A (k : ℕ):=(Ioc x X).filter (fun h=>h.Coprime k)
  let B (l : ℕ):=(Ioc y Y).filter (fun j=>j.Coprime l)
  let f (k h : ℕ):=hurwitzMellinAreaWeight p w (h*k)
  let g (l j : ℕ):=conj (hurwitzMellinAreaWeight p z (j*l))
  let W (k l h j : ℕ):=f k h*g l j
  let P (k l h j : ℕ) := hurwitzDistinctLinearWeight (R:=ℝ) p k l s (fun _ _=>1) h j
  let Z:=hurwitzCompactLevels N
  have row {k l h j : ℕ} (hk:k∈S) (hl:l∈T) (hh:h∈A k) (hj:j∈B l) :
      P k l h j=∑n∈Z,if hurwitzDeterminantForm k l s h j=(p:ℤ)*n then (1:ℝ) else 0 := by
    obtain ⟨hhp,hup⟩:=mem_Ioc.mp (mem_filter.mp hh).1
    obtain ⟨_,jup⟩:=mem_Ioc.mp (mem_filter.mp hj).1
    have hpos:=(Nat.zero_le x).trans_lt hhp
    have lpos:=lp.trans (mem_Ioc.mp hl).1
    have eq:=detect_congruence (k:=k) (j:=j) odd hpos lpos
      (Nat.not_dvd_of_pos_of_lt hpos (hup.trans_lt xu)) (Nat.not_dvd_of_pos_of_lt lpos ((mem_Ioc.mp hl).2.trans_lt lu)) s
    unfold P hurwitzDistinctLinearWeight;rw [if_congr eq rfl rfl]
    apply detect (Fact.out:p.Prime).pos
    apply (abs_add_le ..).trans
    have ub:= (Nat.add_le_add (Nat.mul_le_mul hup (mem_Ioc.mp hl).2) (Nat.mul_le_mul jup (mem_Ioc.mp hk).2)).trans cap
    have ub' : (l:ℤ)*h+k*j≤(p:ℤ)*N := by
      exact_mod_cast (show l*h+k*j≤p*N by simpa only [mul_comm l h,mul_comm k j] using ub)
    cases s <;> simpa [hurwitzDetSign,abs_mul] using ub'
  have each {k l : ℕ} (hk : k∈S) (hl : l∈T) :
      (∑h∈A k,∑j∈B l,(P k l h j:ℂ)*W k l h j) =
      ∑n∈Z,∑q∈hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*n) s x X y Y,W k l q.1 q.2 := by
    calc
      _=∑h∈A k,∑j∈B l,∑n∈Z,if hurwitzDeterminantForm k l s h j=(p:ℤ)*n then W k l h j else 0 := by
        apply sum_congr rfl;intro h hh;apply sum_congr rfl;intro j hj
        rw [row hk hl hh hj,Complex.ofReal_sum,sum_mul];apply sum_congr rfl;intro n _
        split_ifs <;> simp
      _=_ := by
        simp_rw [sum_comm (s:=B l) (t:=Z)];rw [sum_comm];apply sum_congr rfl;intro n _
        symm;change (∑q∈(A k×ˢB l).filter (fun q=>hurwitzDeterminantForm k l s q.1 q.2=(p:ℤ)*n),W k l q.1 q.2)=_
        rw [sum_filter,sum_product]
  have eq (k l h j : ℕ) : (hurwitzDistinctDensityKernel p k l s h j:ℂ)*W k l h j=
      (P k l h j:ℂ)*W k l h j-W k l h j/(p:ℂ) := by
    unfold hurwitzDistinctDensityKernel;push_cast;dsimp only [P];ring
  have unc : (∑k∈S,∑l∈T,∑h∈A k,∑j∈B l,W k l h j/(p:ℂ))=hurwitzCompactIndependentMass p K L x X y Y w z := by
    simp_rw [←sum_div]
    unfold hurwitzCompactIndependentMass hurwitzCompactOneRay
    apply congrArg (fun v : ℂ=>v/(p:ℂ))
    simp_rw [map_sum]
    change (∑k∈S,∑l∈T,∑h∈A k,∑j∈B l,f k h*g l j)=(∑k∈S,∑h∈A k,f k h)*(∑l∈T,∑j∈B l,g l j)
    simp_rw [←mul_sum,←sum_mul,←mul_sum];rw [sum_mul]
  change (∑k∈S,∑l∈T,∑h∈A k,∑j∈B l,(hurwitzDistinctDensityKernel p k l s h j:ℂ)*W k l h j)=_
  simp_rw [eq,sum_sub_distrib];rw [unc];apply congrArg (fun v : ℂ=>v-hurwitzCompactIndependentMass p K L x X y Y w z)
  calc
    _=∑k∈S,∑l∈T,∑n∈Z,∑q∈hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*n) s x X y Y,W k l q.1 q.2 :=
      sum_congr rfl (fun _ hk=>sum_congr rfl (fun _ hl=>each hk hl))
    _=_ := by simp_rw [sum_comm (s:=T) (t:=Z)];rw [sum_comm];rfl

theorem hurwitz_compact_radial_error {ε a B R : ℝ} (ep : 0 < ε) (ap : 0 < a) (B0 : 0 ≤ B) (R2 : 2 ≤ R) :
    ∃ C A Q : ℝ,0 ≤ C ∧ 0 ≤ A ∧ 0 ≤ Q ∧ ∀{p K L N x X y Y : ℕ} [Fact p.Prime],p≠2 →
    0 < K → 0 < L → 2*K < p → 2*L < p → X < p → X*(2*L)+Y*(2*K) ≤ p*N →
    0 < x → 0 < y → x ≤ X → y ≤ Y → a ≤ (K:ℝ)*x/p → a ≤ (L:ℝ)*y/p →
    (X:ℝ) ≤ R*x → (Y:ℝ) ≤ R*y → (X:ℝ)/((p:ℝ)/L) ≤ B → (Y:ℝ)/((p:ℝ)/K) ≤ B →
    ∀(s w z : Bool), ‖hurwitzCenteredRadialBox p K L x X y Y s w z-
      ((∑m∈hurwitzCompactLevels N,(hurwitzMeanDeterminant m.natAbs:ℂ)*hurwitzLayerProfileIntegral p K L x X y Y m s w z)-
       hurwitzCompactIndependentMass p K L x X y Y w z)‖ ≤
    Q*(∑m∈hurwitzCompactLevels N,(hurwitzConductorPrefixBudget C A ε p K L m B+(K:ℝ)*L/p+(1/(K:ℝ)+1/(L:ℝ)))) := by
  obtain ⟨C,A,Q,c0,a0,q0,phys⟩:=hurwitz_lossless_radial_layer ep ap B0 R2
  refine ⟨C,A,Q,c0,a0,q0,?_⟩
  intro p K L N x X y Y _ odd kp lp below belowL xu cap xp yp xX yY ax ay XR YR XB YB s w z
  rw [hurwitz_compact_radial_split odd lp belowL xu cap,sub_sub_sub_cancel_right,←sum_sub_distrib,mul_sum]
  apply (norm_sum_le ..).trans;apply sum_le_sum;intro n hn
  exact phys Fact.out kp lp below belowL xp yp xX yY ax ay XR YR XB YB n (mem_erase.mp hn).1 s w z

end YoungWu
end

-- IndependentWeights
section
open Finset Real
open scoped ComplexConjugate
namespace YoungWu

noncomputable def hurwitzUniformBoxMass (p K L x X y Y : ℕ) (w z : Bool) : ℂ :=
  ((6/π^2:ℝ):ℂ)^2/(p:ℂ)*hurwitzLayerWeightSum p K L x X y Y w z (fun _ _ _ _=>1)

private theorem one_count (K k x h : ℕ) :
    (∑i∈Ioc K k,∑u∈Ioc x h,if u.Coprime i then (1:ℝ) else 0)=hurwitzPrimitiveWindow K k x h := by
  unfold hurwitzPrimitiveWindow;simp_rw [←sum_filter]

private theorem product_count (K k L l x h y j : ℕ) :
    (∑i∈Ioc K k,∑b∈Ioc L l,∑u∈Ioc x h,∑v∈Ioc y j,if u.Coprime i ∧ v.Coprime b then (1:ℝ) else 0)=
      hurwitzPrimitiveWindow K k x h*hurwitzPrimitiveWindow L l y j := by
  have id (i b u v : ℕ) : (if u.Coprime i ∧ v.Coprime b then (1:ℝ) else 0)=
      (if u.Coprime i then 1 else 0)*(if v.Coprime b then 1 else 0) := by split_ifs <;> simp_all
  simp_rw [id,←mul_sum,←sum_mul,←mul_sum,←sum_mul,one_count]

set_option maxHeartbeats 550000 in

theorem hurwitz_independent_uniform_grid : ∃ C : ℝ,0 ≤ C ∧ ∀{p K L x X y Y : ℕ},
    0 < p → 0 < K → 0 < L → 0 < x → 0 < y → x ≤ X → y ≤ Y → ∀{R : ℝ},2 ≤ R →
    (X:ℝ) ≤ R*x → (Y:ℝ) ≤ R*y → ∀(w z : Bool),
    ‖hurwitzCompactIndependentMass p K L x X y Y w z-hurwitzUniformBoxMass p K L x X y Y w z‖ ≤
      C*(p:ℝ)*(4*R)^4*((K:ℝ)*L*x*y)^(-(3/2:ℝ))*
      (4*(2*(K:ℝ)+X)*(2+log (1+2*(K:ℝ)+X))*L*Y+
       4*(2*(L:ℝ)+Y)*(2+log (1+2*(L:ℝ)+Y))*K*X) := by
  obtain ⟨C,c0,abel⟩:=hurwitz_four_mellin_transfer
  refine ⟨C,c0,?_⟩
  intro p K L x X y Y pp kp lp xp yp xX yY R R2 XR YR w z
  let Z:ℝ:=6/π^2
  have z0 : 0 ≤ Z:=by dsimp [Z];positivity
  have z1 : Z ≤ 1:=by dsimp [Z];rw [div_le_iff₀ (sq_pos_of_pos pi_pos)];nlinarith [pi_gt_three]
  let prec (k h : ℕ):=4*(2*(k:ℝ)+h)*(2+log (1+2*(k:ℝ)+h))
  let U:=prec K X*L*Y+prec L Y*K*X
  let coeff (i b u v : ℕ) := (if u.Coprime i ∧ v.Coprime b then (1:ℝ) else 0)-Z^2
  have pre {k h i u k' h' : ℕ} (ki:k ≤ i) (ih:i ≤ 2*k') (hu:h ≤ u) (uu:u ≤ h') :
      |hurwitzPrimitiveWindow k i h u-Z*((i:ℝ)-k)*((u:ℝ)-h)| ≤ prec k' h' := by
    apply (hurwitz_primitive_window_mean ki hu).trans
    have sl : (i:ℝ)+u ≤ 2*k'+h' := by exact_mod_cast (Nat.add_le_add ih uu)
    have gl:=log_le_log (show 0 < 1+(i:ℝ)+u by positivity) (by linarith only [sl]:1+(i:ℝ)+u ≤ 1+2*k'+h')
    have lg:=log_nonneg (show 1 ≤ 1+(i:ℝ)+u by linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) u])
    exact mul_le_mul (mul_le_mul_of_nonneg_left sl (by norm_num)) (by linarith only [gl]) (by linarith) (by positivity)
  have p0 (k h : ℕ) : 0 ≤ prec k h := by
    have l:=log_nonneg (show 1 ≤ 1+2*(k:ℝ)+h by linarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) h])
    dsimp [prec];positivity
  have u0 : 0 ≤ U := by have h:=p0 K X;have l:=p0 L Y;dsimp only [U];positivity
  have box {k i u x K X : ℕ} (ki : k ≤ i) (ui : u ≤ x) (a : i-k ≤ K) (b : x-u ≤ X) :
      0 ≤ Z*((i:ℝ)-k)*((x:ℝ)-u) ∧ Z*((i:ℝ)-k)*((x:ℝ)-u) ≤ K*X := by
    have ka : (i:ℝ)-k ≤ K := by simpa only [Nat.cast_sub ki] using (Nat.cast_le.mpr a : ((i-k:ℕ):ℝ) ≤ K)
    have xb : (x:ℝ)-u ≤ X := by simpa only [Nat.cast_sub ui] using (Nat.cast_le.mpr b : ((x-u:ℕ):ℝ) ≤ X)
    have ai:=sub_nonneg.mpr (Nat.cast_le.mpr ki : (k:ℝ) ≤ i)
    have bu:=sub_nonneg.mpr (Nat.cast_le.mpr ui : (u:ℝ) ≤ x)
    exact ⟨mul_nonneg (mul_nonneg z0 ai) bu,mul_le_mul ((mul_le_mul_of_nonneg_right z1 ai).trans ((one_mul _).le.trans ka)) xb bu (Nat.cast_nonneg _)⟩
  have bound (k : ℕ) (hk : k∈Ioc K (2*K)) (l : ℕ) (hl : l∈Ioc L (2*L)) (h : ℕ) (hh : h∈Ioc x X) (j : ℕ) (hj : j∈Ioc y Y) :
      ‖∑i∈Ioc K k,∑b∈Ioc L l,∑u∈Ioc x h,∑v∈Ioc y j,(coeff i b u v:ℂ)‖ ≤ U := by
    obtain ⟨Ki,kK⟩:=mem_Ioc.mp hk;obtain ⟨Ll,lL⟩:=mem_Ioc.mp hl
    obtain ⟨xh,hX⟩:=mem_Ioc.mp hh;obtain ⟨yj,jY⟩:=mem_Ioc.mp hj
    simp_rw [←Complex.ofReal_sum];rw [Complex.norm_real,Real.norm_eq_abs]
    dsimp only [coeff];simp_rw [sum_sub_distrib,product_count,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.cast_sub Ki.le,Nat.cast_sub Ll.le,Nat.cast_sub xh.le,Nat.cast_sub yj.le]
    let d:=Z*((k:ℝ)-K)*(h-x)
    let e:=Z*((l:ℝ)-L)*(j-y)
    let A:=hurwitzPrimitiveWindow K k x h;let B:=hurwitzPrimitiveWindow L l y j
    have id : A*B-((k:ℝ)-K)*((l:ℝ)-L)*((h:ℝ)-x)*((j:ℝ)-y)*Z^2=(A-d)*B+d*(B-e) := by dsimp [d,e];ring
    have b:=hurwitz_primitive_window_card_bounds L l y j
    have bb : B≤(L:ℝ)*Y := b.2.trans (mul_le_mul (Nat.cast_le.mpr (by omega : l-L≤L)) (Nat.cast_le.mpr (by omega : j-y≤Y)) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have de:=box Ki.le xh.le (by omega : k-K≤K) (by omega : h-x≤X)
    have r:=abs_add_le ((A-d)*B) (d*(B-e))
    rw [abs_mul,abs_mul,abs_of_nonneg b.1,abs_of_nonneg de.1] at r
    have out:=r.trans (add_le_add (mul_le_mul (pre Ki.le kK xh.le hX) bb b.1 (p0 K X))
      (mul_le_mul de.2 (pre Ll.le lL yj.le jY) (abs_nonneg _) (by positivity)))
    apply le_trans (le_of_eq (congrArg abs ?_)) (out.trans_eq (by dsimp only [U];ring))
    dsimp only [A,B,d,e];ring
  have main:=abel pp kp lp xp yp (A:=2*K) (B:=2*L) (by omega) (by omega) xX yY (by linarith : 1 ≤ R) u0
    (by push_cast;exact mul_le_mul_of_nonneg_right R2 (Nat.cast_nonneg _))
    (by push_cast;exact mul_le_mul_of_nonneg_right R2 (Nat.cast_nonneg _)) XR YR (fun i b u v=>(coeff i b u v:ℂ)) bound w z
  let S:=hurwitzLayerWeightSum p K L x X y Y w z
  let ind (i b u v : ℕ):ℝ:=if u.Coprime i ∧ v.Coprime b then 1 else 0
  have id : S ind=hurwitzCompactOneRay p K x X w*conj (hurwitzCompactOneRay p L y Y z) := by
    dsimp only [S,hurwitzLayerWeightSum,ind,hurwitzCompactOneRay];simp_rw [map_sum,sum_filter]
    rw [sum_mul];apply sum_congr rfl;intro k _
    rw [mul_sum];apply sum_congr rfl;intro l _
    rw [sum_mul];apply sum_congr rfl;intro h _
    rw [mul_sum];apply sum_congr rfl;intro j _
    split_ifs <;> norm_num <;> tauto
  have id' : S coeff=S ind-(Z:ℂ)^2*S (fun _ _ _ _=>1) := by
    dsimp only [S,hurwitzLayerWeightSum,coeff,ind];push_cast
    simp only [sub_mul,sum_sub_distrib,one_mul,←mul_sum]
  change ‖S coeff‖ ≤ _ at main
  rw [id',id] at main
  unfold hurwitzUniformBoxMass hurwitzCompactIndependentMass
  change ‖_/p-(Z:ℂ)^2/p*S (fun _ _ _ _=>1)‖ ≤ _
  rw [div_mul_eq_mul_div,←sub_div,norm_div,Complex.norm_natCast]
  apply (div_le_div_of_nonneg_right main (Nat.cast_nonneg p)).trans_eq
  dsimp only [U,prec];field_simp

end YoungWu
end

-- IndependentQuadrature
section
open Finset Real MeasureTheory
open scoped ComplexConjugate
namespace YoungWu

noncomputable def hurwitzIndependentProfile (α β : ℝ) (w : Bool) : ℂ :=
  (β-α:ℂ)*(∫u in (1:ℝ)..2,∫v in (1:ℝ)..2,
      hurwitzNormalizedSignedProfile w (u*(α+(β-α)*(v-1))))

noncomputable def hurwitzIndependentGridRay (p K x X : ℕ) (w : Bool) : ℂ :=
  (∑k∈Ioc K (2*K),∑h∈Ioc x X,hurwitzNormalizedSignedProfile w ((k:ℝ)*h/p))/(p:ℂ)

private theorem grid_shift {k n a p : ℕ} (np : 0 < n) (kp : 0 < k) (pp : 0 < p) (w : Bool) (i : ℕ) :
    (∑j∈Ioc n (2*n),hurwitzNormalizedSignedProfile w
      ((i/k)*((k:ℝ)*a/p+((k:ℝ)*n/p)*((j:ℝ)/n-1))))=
    ∑j∈Ioc a (a+n),hurwitzNormalizedSignedProfile w ((i:ℝ)*j/p) := by
  have nk:=(Nat.cast_pos (α:=ℝ).mpr kp).ne'
  have nn:=(Nat.cast_pos (α:=ℝ).mpr np).ne'
  have np':=(Nat.cast_pos (α:=ℝ).mpr pp).ne'
  apply sum_bij (fun j _=>a+(j-n))
  · intro j hj;obtain ⟨l,r⟩:=mem_Ioc.mp hj;exact mem_Ioc.mpr ⟨by omega,by omega⟩
  · intro i hi j hj eq;have l:=(mem_Ioc.mp hi).1;have r:=(mem_Ioc.mp hj).1;omega
  · intro j hj;obtain ⟨l,r⟩:=mem_Ioc.mp hj;exact ⟨n+(j-a),mem_Ioc.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro j hj;apply congrArg (hurwitzNormalizedSignedProfile w)
    push_cast [Nat.cast_sub (mem_Ioc.mp hj).1.le];field_simp

theorem hurwitz_independent_ray_quadrature {a : ℝ} (ap : 0 < a) : ∃ C : ℝ,0 ≤ C ∧
    ∀{p K x X : ℕ},0 < p → 0 < K → x < X → a ≤ (K:ℝ)*x/p → ∀(w : Bool),
    let α:ℝ:=(K:ℝ)*x/p
    let β:ℝ:=(K:ℝ)*X/p
    ‖hurwitzIndependentGridRay p K x X w-hurwitzIndependentProfile α β w‖ ≤
      2*C*β*((K:ℝ)/p+((X:ℝ)-x)/p) := by
  obtain ⟨C,c0,H⟩:=hurwitz_signed_profile_lipschitz ap
  refine ⟨C,c0,?_⟩
  intro p K x X pp kp xX ax w α β
  let n:=X-x
  have np : 0 < n:=Nat.sub_pos_of_lt xX
  have add : x+n=X := by dsimp [n];omega
  have nr:=Nat.cast_pos (α:=ℝ).mpr np
  have kr:=Nat.cast_pos (α:=ℝ).mpr kp
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have de : β-α=(K:ℝ)*n/p := by dsimp [β,α,n];push_cast [Nat.cast_sub xX.le];ring
  have a0:=ap.le.trans ax
  have d0 : 0 ≤ β-α := by rw [de];positivity
  have b0 : 0 ≤ β:=by linarith
  let P (v : ℝ):=α+(β-α)*(v-1)
  let f (u v : ℝ):=hurwitzNormalizedSignedProfile w (u*P v)
  have ran {v : ℝ} (hv:v∈Set.Icc (1:ℝ) 2) : α ≤ P v ∧ P v ≤ β := by
    have h₁:=mul_nonneg d0 (sub_nonneg.mpr hv.1)
    have h₂:=mul_le_mul_of_nonneg_left (show v-1 ≤ 1 by linarith [hv.2]) d0
    dsimp [P];constructor <;> linarith
  have lip (u : ℝ) (hu:u∈Set.Icc (1:ℝ) 2) (v : ℝ) (hv:v∈Set.Icc (1:ℝ) 2)
      (t : ℝ) (ht:t∈Set.Icc (1:ℝ) 2) (r : ℝ) (hr:r∈Set.Icc (1:ℝ) 2) :
      ‖f u v-f t r‖ ≤ 2*C*β*(|u-t|+|v-r|) := by
    have va:=a0.trans (ran hv).1
    have ra:=a0.trans (ran hr).1
    apply ((H w).2 (ax.trans ((ran hv).1.trans (le_mul_of_one_le_left va hu.1)))
      (ax.trans ((ran hr).1.trans (le_mul_of_one_le_left ra ht.1)))).trans
    have id : u*P v-t*P r=(u-t)*P v+t*((β-α)*(v-r)) := by dsimp [P];ring
    rw [id]
    have h:=abs_add_le ((u-t)*P v) (t*((β-α)*(v-r)))
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg va,abs_of_nonneg (zero_le_one.trans ht.1),abs_of_nonneg d0] at h
    have t₁:=mul_le_mul_of_nonneg_left (ran hv).2 (abs_nonneg (u-t))
    have t₂:=mul_le_mul_of_nonneg_right (mul_le_mul ht.2 (sub_le_self β a0) d0 (by norm_num)) (abs_nonneg (v-r))
    have h': |(u-t)*P v+t*((β-α)*(v-r))| ≤ 2*β*(|u-t|+|v-r|) := by
      nlinarith only [h,t₁,t₂,mul_nonneg b0 (abs_nonneg (u-t))]
    exact (mul_le_mul_of_nonneg_left h' c0).trans_eq (by ring)
  have re:=hurwitz_short_prefix_riemann_rectangle K n (2*K) (2*n) kp np (by omega) le_rfl (by omega) le_rfl f (by positivity) lip
  have span : ((2*K:ℕ):ℝ)/K=2:=by push_cast;field_simp
  have span' : ((2*n:ℕ):ℝ)/n=2:=by push_cast;field_simp
  rw [span,span'] at re
  have weighted:=mul_le_mul_of_nonneg_left re d0
  have eq (i : ℕ) : (∑j∈Ioc n (2*n),f ((i:ℝ)/K) ((j:ℝ)/n))=∑j∈Ioc x X,hurwitzNormalizedSignedProfile w ((i:ℝ)*j/p) := by
    dsimp only [f,P];rw [de];rw [←add];exact grid_shift np kp pp w i
  simp_rw [eq] at weighted
  let S:=∑i∈Ioc K (2*K),∑j∈Ioc x X,hurwitzNormalizedSignedProfile w ((i:ℝ)*j/p)
  let I:=∫u in (1:ℝ)..2,∫v in (1:ℝ)..2,f u v
  change (β-α)*‖((K:ℝ)*n)⁻¹ • S-I‖ ≤ _ at weighted
  have link : hurwitzIndependentGridRay p K x X w-hurwitzIndependentProfile α β w=
      ((β-α:ℝ):ℂ)*(((K:ℝ)*n)⁻¹ • S-I) := by
    dsimp only [hurwitzIndependentGridRay,hurwitzIndependentProfile]
    change S/(p:ℂ)-((β:ℂ)-α)*I=_
    simp only [Algebra.smul_def]
    rw [mul_sub,Complex.ofReal_sub];congr 1
    rw [←Complex.ofReal_sub,de];push_cast
    have k' : (K:ℂ)≠0:=by exact_mod_cast kp.ne'
    have n' : (n:ℂ)≠0:=by exact_mod_cast np.ne'
    field_simp
  rw [link,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg d0]
  apply weighted.trans_eq
  rw [de,←show (n:ℝ)=(X:ℝ)-x by dsimp [n];exact Nat.cast_sub xX.le]
  field_simp [nr.ne',kr.ne',pr.ne']

end YoungWu
end

-- RightDyadic
section
open Finset
namespace YoungWu

def hurwitzRightDyadicIndex (k : ℕ) := Nat.log 2 (k-1)

theorem hurwitz_right_dyadic_mem {k j : ℕ} (kp : 1 < k) :
    k∈Ioc (2^j) (2*2^j) ↔ hurwitzRightDyadicIndex k=j := by
  constructor
  · intro h
    obtain ⟨a,b⟩:=mem_Ioc.mp h
    exact Nat.log_eq_of_pow_le_of_lt_pow (by change 2^j ≤ k-1;omega) (by rw [pow_succ,mul_comm];omega)
  · rintro rfl
    have a:=Nat.pow_log_le_self 2 (by omega : k-1≠0)
    have b:=Nat.lt_pow_succ_log_self (b:=2) (by decide) (k-1)
    rw [pow_succ,mul_comm] at b
    apply mem_Ioc.mpr;dsimp only [hurwitzRightDyadicIndex];omega

end YoungWu
end
