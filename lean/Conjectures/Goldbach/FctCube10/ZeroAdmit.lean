import Conjectures.Goldbach.FctCube10.Zero
import Conjectures.Goldbach.FctCube10.CleanSquareCard
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
section
-- Zero parameter square-class norm
open Polynomial NumberField Module IsDedekindDomain
open IsDedekindDomain.HeightOneSpectrum
namespace FctCube10.PureCubic.Five.ZeroSeed.Model
noncomputable section
set_option maxHeartbeats 1900000 in
set_option maxRecDepth 7000 in
def N := Units.ModPow.map (Algebra.norm ℚ : L →* ℚ) 2
end
end FctCube10.PureCubic.Five.ZeroSeed.Model
end
section
-- C10ZeroExclusion
open Module Algebra Polynomial
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Pure
open Local Sieve
noncomputable section
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 9000 in
instance : Fact (Irreducible (g ℚ)) := ⟨irr_g⟩
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 9000 in
noncomputable def evQ (z : V ℚ) : K :=
  algebraMap ℚ K z.1 + algebraMap ℚ K z.2.1*a +
  algebraMap ℚ K z.2.2.1*a^2 + algebraMap ℚ K z.2.2.2.1*a^3 +
  algebraMap ℚ K z.2.2.2.2*a^4
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 9000 in
noncomputable def BA : Basis (Fin 5) ℚ K := pb.basis.reindex (finCongr dim)
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 9000 in
theorem BA_pow (i : Fin 5) : BA i = a ^ i.val := by
  rw [BA,Basis.reindex_apply,pb.basis_eq_pow,pb_gen]
  rfl
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 9000 in
def coords (z : V ℚ) : Fin 5 → ℚ :=
  ![z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2]
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 9000 in
theorem evQ_repr (z : V ℚ) : BA.equivFun.symm (coords z) = evQ z := by
  rw [Basis.equivFun_symm_apply]
  simp [Fin.sum_univ_succ,BA_pow,Algebra.smul_def,coords,evQ]
  ring
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 9000 in
theorem exists_ev (x : K) : ∃ z : V ℚ, x=evQ z := by
  let v := BA.equivFun x
  refine ⟨(v 0,v 1,v 2,v 3,v 4),?_⟩
  rw [←evQ_repr]
  have he : coords (v 0,v 1,v 2,v 3,v 4) = v := by funext i;fin_cases i <;> rfl
  rw [he];exact (BA.equivFun.symm_apply_apply x).symm
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 9000 in
theorem ev_injective : Function.Injective evQ := by
  rintro ⟨p,q,r,s,t⟩ ⟨p',q',r',s',t'⟩ h
  rw [← evQ_repr, ← evQ_repr,BA.equivFun.symm.injective.eq_iff] at h
  exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (Prod.ext (congrFun h 2)
    (Prod.ext (congrFun h 3) (congrFun h 4))))
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 9000 in
theorem ev_mul (z w : V ℚ) : evQ (Local.mul z w) = evQ z * evQ w := by
  let cast (y : V ℚ) : V K := (algebraMap ℚ K y.1,algebraMap ℚ K y.2.1,
    algebraMap ℚ K y.2.2.1,algebraMap ℚ K y.2.2.2.1,algebraMap ℚ K y.2.2.2.2)
  have h := (mul_spec a a5 (cast z) (cast w)).symm
  simpa only [evQ,cast,Local.mul,Local.ev,map_mul,map_add,map_ofNat] using h
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 9000 in
def vec (A B C:ℚ) : V ℚ :=
  (72000*A+C,45000*A-120*B,36000*A-120*B,36000*A-90*B,36000*A-60*B)
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 9000 in
theorem ev_vec (A B C:ℚ) : evQ (vec A B C) =
    algebraMap ℚ K A*γ^2 + algebraMap ℚ K B*γ + algebraMap ℚ K C := by
  dsimp [evQ,vec,γ]
  simp only [map_mul,map_add,map_sub,map_ofNat]
  change _ = algebraMap ℚ K A*(-30*a*(2*a^3+3*a^2+4*a+4))^2 +
    algebraMap ℚ K B*(-30*a*(2*a^3+3*a^2+4*a+4)) + algebraMap ℚ K C
  linear_combination -algebraMap ℚ K A*(3600*a^3+10800*a^2+22500*a+36000)*a5
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 9000 in
theorem no_form (i:Tag) {A B C : ℚ} (hh:IsSquare (90000*A) ∨ IsSquare (-(90000*A)))
    {z:K} (hz:z≠0) (he:algebraMap ℚ K A*γ^2+algebraMap ℚ K B*γ+algebraMap ℚ K C =
      evQ (base ℚ i)*z^2) : False := by
  obtain ⟨u,rfl⟩ := exists_ev z
  have hu : u≠0 := by
    intro h
    apply hz
    rw [h];simp [evQ]
  have h : form i u = vec A B C := by
    apply ev_injective
    rw [form,ev_mul,ev_mul,ev_vec,he,sq]
  apply Sieve.exclude (i:=i) hu
  · rw [h];dsimp [E₁,T₁,A₁,vec];ring
  · rw [h];dsimp [E₂,T₁,A₁,vec];ring
  · rw [h,show 10*A₁ (vec A B C)=90000*A by dsimp [A₁,vec];ring]
    exact hh
/-- A quadratic representative with square leading coefficient. -/
def Admits (z : Units.ModPow K 2) : Prop :=
  ∀ u : Kˣ, (u : Units.ModPow K 2) = z →
    ∃ A B C : ℚ, IsSquare (90000*A) ∧ ∃ t:K, t≠0 ∧
      algebraMap ℚ K A*γ^2+algebraMap ℚ K B*γ+algebraMap ℚ K C=(u:K)*t^2

theorem admits_mk (u : Kˣ) {A B C : ℚ} (ha : IsSquare A)
    {t : K} (ht : t ≠ 0)
    (he : algebraMap ℚ K A*γ^2+algebraMap ℚ K B*γ+algebraMap ℚ K C=(u:K)*t^2) :
    Admits u := by
  intro w hw
  obtain ⟨v,hv⟩ := Units.ModPow.mk_eq_mk_iff.mp hw.symm
  refine ⟨A,B,C,(show IsSquare (90000:ℚ) from ⟨300,by norm_num⟩).mul ha,
    (v:K)*t,mul_ne_zero v.ne_zero ht,?_⟩
  rw [he,hv,Units.val_mul,Units.val_pow_eq_pow_val,mul_pow,mul_assoc]

theorem D_ne : (300:K)-γ ≠ 0 := by
  intro h
  have he := root_g
  rw [←sub_eq_zero.mp h] at he
  norm_num [g,map_ofNat] at he

def dUnit := Units.mk0 (300-γ) D_ne
def dClass : Units.ModPow K 2 := dUnit

theorem dClass_sq : dClass * dClass = 1 := by
  rw [← sq, Units.ModPow.pow_eq_one]

def Admissible (z : Units.ModPow K 2) : Prop :=
  N z = 1 ∧ Admits z ∧ Admits (dClass*z)

theorem admissible_one : Admissible 1 := by
  refine ⟨map_one _,?_,?_⟩
  · apply admits_mk (1:Kˣ) (A:=0) (B:=0) (C:=1) ⟨0,by simp⟩ one_ne_zero
    simp
  · rw [mul_one]
    apply admits_mk dUnit (A:=0) (B:=-1) (C:=300) ⟨0,by simp⟩ one_ne_zero
    change _ = (300-γ)*1^2
    rw [map_zero,map_neg,map_one,map_ofNat]
    ring

theorem admissible_shift {z : Units.ModPow K 2} (h : Admissible z) (hn : N dClass=1) :
    Admissible (dClass*z) :=
  ⟨by rw [map_mul,hn,h.1,one_mul],h.2.2,by rw [← mul_assoc,dClass_sq,one_mul]; exact h.2.1⟩
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 9000 in
theorem not_image (i:Tag) {u:Kˣ}
    (hu:(u:K)=evQ (base ℚ i) ∨ (u:K)= -evQ (base ℚ i)) :
    ¬ Admits u := by
  intro h
  obtain ⟨A,B,C,hh,z,hn,hz⟩ := h u rfl
  rcases hu with he|he
  · exact no_form i (Or.inl hh) hn (by rw [he] at hz; exact hz)
  · refine no_form (A:= -A) (B:= -B) (C:= -C) i (Or.inr ?_) hn ?_
    · rw [mul_neg,neg_neg]; exact hh
    · rw [he] at hz
      rw [map_neg,map_neg,map_neg]
      linear_combination -hz
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 9000 in
theorem D_rep : ∃ u:Kˣ, (u:K)=9-6*a+3*a^2 ∧ dClass=(u:Units.ModPow K 2) := by
  let w := dUnit
  have hw : (w:K)=300-γ := rfl
  have hy : dClass=(w:Units.ModPow K 2) := rfl
  have ha : a ≠ 2 := by
    intro h
    have hh := a5
    rw [h] at hh
    norm_num at hh
  let t := Units.mk0 ((2-a)/10) (div_ne_zero (sub_ne_zero.mpr ha.symm) (by norm_num))
  refine ⟨w*t^2,?_,?_⟩
  · rw [Units.val_mul,Units.val_pow_eq_pow_val,hw]
    change (300-γ)*((2-a)/10)^2 = _
    have h : γ*(2-a)^2=300*(1-2*a) := root_rational
    linear_combination -h/100
  · let q : Units.ModPow K 2 := (w : Units.ModPow K 2)
    calc
      dClass = q := hy
      _ = q * (1 : Units.ModPow K 2) := (mul_one q).symm
      _ = q * (t : Units.ModPow K 2)^2 :=
        congrArg (fun z : Units.ModPow K 2 => q * z)
          (Units.ModPow.pow_eq_one (t : Units.ModPow K 2)).symm
      _ = ((w*t^2 : Kˣ) : Units.ModPow K 2) := by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow]
end
end FctCube10.PureCubic.Five.ZeroSeed.Model.Pure
end
section
-- C10ZeroUnits
open NumberField Module IsDedekindDomain
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Pure
open Local Sieve
noncomputable section
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
theorem unit_rank : finrank ℤ (Additive (𝓞 K)ˣ) = 2 := by
  have h := NumberField.Units.finrank_add_nrComplexPlaces_add_one K
  rw [degree,complex_places] at h
  omega
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
theorem unit_square_classes : Nat.card (Units.ModPow (𝓞 K) 2) = 8 := by
  rw [Units.card_modPow_two (by rw [ringChar.eq_zero]; decide), unit_rank]; decide
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
noncomputable def iU := Units.ModPow.map (algebraMap (𝓞 K) K : (𝓞 K) →* K) 2
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
def U0 : (𝓞 K)ˣ := (isUnit_iff_exists_inv.mpr ⟨_,(Local.units A5).1⟩).unit
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
def V0 : (𝓞 K)ˣ := (isUnit_iff_exists_inv.mpr ⟨_,(Local.units A5).2⟩).unit
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
def mp := Units.map (algebraMap (𝓞 K) K : (𝓞 K) →* K)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
theorem U_val : (mp U0:K)=a-1 := by
  change algebraMap (𝓞 K) K (A-1)=_
  rw [map_sub,map_one];rfl
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
theorem V_val : (mp V0:K)=a^3+a^2-1 := by
  change algebraMap (𝓞 K) K (A^3+A^2-1)=_
  rw [map_sub,map_add,map_pow,map_pow,map_one];rfl
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
theorem neg_val : (mp (-1):K)= -1 := by
  change algebraMap (𝓞 K) K (-1)=_
  rw [map_neg,map_one]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
theorem neg_not_in : ¬ Admissible (iU (-1:(𝓞 K)ˣ)) := by
  intro h
  have hneg : N (iU (-1:(𝓞 K)ˣ)) = 1 := h.1
  rw [N,iU,Units.ModPow.map_mk,Units.ModPow.map_mk] at hneg
  obtain ⟨x,hx⟩ := Units.ModPow.mk_eq_one_iff_exists_val_eq_pow.mp hneg
  change Algebra.norm ℚ (algebraMap (𝓞 K) K (-1)) = x^2 at hx
  rw [map_neg,map_one,show (-1:K)=algebraMap ℚ K (-1) by simp,Algebra.norm_algebraMap,degree] at hx
  nlinarith [sq_nonneg x]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
theorem exclude_U {z:(𝓞 K)ˣ} (he : (mp z:K)=a-1 ∨ (mp z:K)= -(a-1)) :
    ¬ Admissible (iU z) := by
  rw [iU,Units.ModPow.map_mk]
  intro h
  apply fun hn => not_image .u (u:=mp z) hn h.2.1
  have hh : evQ (base ℚ .u) = a-1 := by simp [evQ,base];ring
  rwa [hh]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
theorem exclude_UV {z:(𝓞 K)ˣ}
    (he : (mp z:K)=(a-1)*(a^3+a^2-1) ∨ (mp z:K)= -((a-1)*(a^3+a^2-1))) :
    ¬ Admissible (iU z) := by
  rw [iU,Units.ModPow.map_mk]
  intro h
  apply fun hn => not_image .uv (u:=mp z) hn h.2.1
  have hh : evQ (base ℚ .uv) = (a-1)*(a^3+a^2-1) := by simp [evQ,base];ring
  rwa [hh]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
theorem exclude_V {z:(𝓞 K)ˣ}
    (he : (mp z:K)=a^3+a^2-1 ∨ (mp z:K)= -(a^3+a^2-1)) :
    ¬ Admissible (iU z) := by
  intro h
  obtain ⟨u,hu,hd⟩ := D_rep
  have hmul := h.2.2
  rw [hd,iU,Units.ModPow.map_mk,← QuotientGroup.mk_mul] at hmul
  apply not_image .pv (u:=u*mp z) _ hmul
  have hh : evQ (base ℚ .pv) = (9-6*a+3*a^2)*(a^3+a^2-1) := by
    simp only [evQ,base,map_neg,map_ofNat]
    linear_combination -3*a5
  rw [hh,Units.val_mul,hu]
  rcases he with he|he
  · exact Or.inl (by rw [he])
  · exact Or.inr (by rw [he,mul_neg])
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
abbrev Bits := Bool × Bool × Bool
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
def code (t:Bits) : Units.ModPow (𝓞 K) 2 :=
  ((if t.1 then (-1:(𝓞 K)ˣ) else 1)*(if t.2.1 then U0 else 1)*(if t.2.2 then V0 else 1) : (𝓞 K)ˣ)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
theorem code_trivial (t:Bits) (h:Admissible (iU (code t))) : t=(false,false,false) := by
  rcases t with ⟨(_|_),(_|_),(_|_)⟩ <;> simp only [code,Bool.false_eq_true,ite_false,ite_true,
    one_mul,mul_one] at h
  · rfl
  · exact (exclude_V (Or.inl V_val) h).elim
  · exact (exclude_U (Or.inl U_val) h).elim
  · exact (exclude_UV (z:=U0*V0) (Or.inl (by rw [map_mul,Units.val_mul,U_val,V_val])) h).elim
  · exact (neg_not_in h).elim
  · exact (exclude_V (z:=(-1)*V0) (Or.inr (by rw [map_mul,Units.val_mul,neg_val,V_val,neg_one_mul])) h).elim
  · exact (exclude_U (z:=(-1)*U0) (Or.inr (by rw [map_mul,Units.val_mul,neg_val,U_val,neg_one_mul])) h).elim
  · exact (exclude_UV (z:=(-1)*U0*V0) (Or.inr (by rw [map_mul,map_mul,Units.val_mul,Units.val_mul,
      neg_val,U_val,V_val,neg_one_mul,neg_mul])) h).elim
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
private def diff (u v : Bits) : Bits :=
  (Bool.xor u.1 v.1,Bool.xor u.2.1 v.2.1,Bool.xor u.2.2 v.2.2)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
private theorem pick_xor (u v:Bool) (j:(𝓞 K)ˣ) :
    ((if Bool.xor u v then j else 1 : (𝓞 K)ˣ) : Units.ModPow (𝓞 K) 2) =
      ((if u then j else 1 : (𝓞 K)ˣ) : Units.ModPow (𝓞 K) 2)*
      ((if v then j else 1 : (𝓞 K)ˣ) : Units.ModPow (𝓞 K) 2) := by
  cases u <;> cases v
  · exact (one_mul (1 : Units.ModPow (𝓞 K) 2)).symm
  · exact (one_mul (j : Units.ModPow (𝓞 K) 2)).symm
  · exact (mul_one (j : Units.ModPow (𝓞 K) 2)).symm
  · calc
      (1 : Units.ModPow (𝓞 K) 2) = (j : Units.ModPow (𝓞 K) 2)^2 :=
        (Units.ModPow.pow_eq_one (j : Units.ModPow (𝓞 K) 2)).symm
      _ = (j : Units.ModPow (𝓞 K) 2) * (j : Units.ModPow (𝓞 K) 2) := pow_two _
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
private theorem diff_eval (u v:Bits) : code (diff u v) = code u * code v := by
  simp only [code,QuotientGroup.mk_mul]
  refine Eq.trans (congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (pick_xor u.1 v.1 (-1)) (pick_xor u.2.1 v.2.1 U0))
      (pick_xor u.2.2 v.2.2 V0)) ?_
  exact (show ∀ {G:Type} [CommGroup G] (a b c d f g:G),
      a*b*(c*d)*(f*g) = a*c*f*(b*d*g) from by
    intro G _ a b c d f g; ac_rfl) _ _ _ _ _ _
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
theorem code_injective : Function.Injective code := by
  intro u v h
  have ht : code (diff u v)=1 := by
    rw [diff_eval,h,←sq,Units.ModPow.pow_eq_one]
  have h0 := code_trivial (diff u v) (by rw [ht,map_one];exact admissible_one)
  exact (show ∀ i j:Bits, diff i j=(false,false,false) → i=j by decide +kernel) _ _ h0
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
theorem code_bijective : Function.Bijective code := by
  let : Finite (Units.ModPow (𝓞 K) 2) :=
    Nat.finite_of_card_ne_zero (unit_square_classes.trans_ne (by decide))
  apply code_injective.bijective_of_nat_card_le
  rw [unit_square_classes]
  exact (show (8:ℕ)=Nat.card Bits by rw [Nat.card_eq_fintype_card]; decide).le
end
end FctCube10.PureCubic.Five.ZeroSeed.Model.Pure
end

