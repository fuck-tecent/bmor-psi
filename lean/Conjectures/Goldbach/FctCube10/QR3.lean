import Conjectures.Goldbach.FctCube10.QR2
import Conjectures.Goldbach.FctCube10.QR1
import Mathlib.Data.Rat.Sqrt
import Conjectures.Goldbach.FctCube10.Cubic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Norm.Transitivity

section
-- C10CubicS2Conditional
open NumberField FctCube10.PureCubic FctCube10.PureCubic.Five
namespace FctCube10.CubicQR.S2
open S2Residue
noncomputable section
theorem combine_coords (f g : Tr ℤ) :
    ((f.1:K)+f.2.1*a+f.2.2*a^2)*((g.1:K)+g.2.1*a+g.2.2*a^2) =
      ((mul f g).1:K)+(mul f g).2.1*a+(mul f g).2.2*a^2 := by
  have h := congrArg (algebraMap (𝓞 K) K) (ev_mul f g)
  symm
  simpa only [ev,map_add,map_mul,map_pow,map_intCast,show algebraMap (𝓞 K) K A=a from rfl] using h
theorem full_contradiction_from_bits (H : SteinbergSign K)
    (hE : ∀ x y : ℤ, x % 2=1 → H.bit (1-a) ((x:K)+y*a) = linearE x y)
    (hL : ∀ x y : ℤ, x % 2=1 → H.bit (1-2*a) ((x:K)+y*a) = linearL x y)
    {u v z : ℤ} {α:K} (hu:u % 2=1) (he:u^3-2*v^3=z^5) (ha:α≠0)
    (hee : q u v = PureCubic.eps 2*α^5)
    (hQ₁ : H.bit (-3) (actualR1 z α)=0) (hQ₂ : H.bit (-15) (actualR2 z α)=0)
    (hPl : H.bit (D b1) (c z α-b1) + H.bit (D b2) (c z α-b2) = 0) : False := by
  obtain ⟨f,g,hf,hg,hfx,hfy,hMx,hMy,hbit⟩ := actual_bits hu he hee
  have hr₁ : actualR1 z α=(α^4)^2*(c z α-b1) := by
    unfold actualR1 c x t actualT b1
    field_simp [ha]
  have hr₂ : actualR2 z α=(α^4)^2*(c z α-b2) := by
    unfold actualR2 c x t actualT b2
    field_simp [ha]
  have hb₁ : D b1≠0 := fun h => nonsq_one (h.symm ▸ IsSquare.zero)
  have hb₂ : D b2≠0 := fun h => nonsq_two (h.symm ▸ IsSquare.zero)
  have hn₁ := r_ne he ha hee b1 nonsq_one
  have hn₂ := r_ne he ha hee b2 nonsq_two
  have hα4 : α^4 ≠ 0 := pow_ne_zero _ ha
  have hE₀ : E₀ ≠ 0 := by intro h; have hh := one_sub; rw [h,mul_zero] at hh; exact (by norm_num : (0:K)≠ -1) hh
  have hD₁ : D b1=((-3)*E₀^2)*((1-a)*(1-2*a)) := by rw [fixed_one_unit];ring
  have hD₂ : D b2=((-15)*(E₀^2)^2)*(1-a) := by rw [fixed_two_modsq];ring
  have hPos : H.bit (D b1) (actualR1 z α)+H.bit (D b2) (actualR2 z α)=0 := by
    rw [hr₁,hr₂,scale_arg_sq H hb₁ hn₁ hα4,scale_arg_sq H hb₂ hn₂ hα4]
    exact hPl
  have h₁ : H.bit (1-2*a) (actualR1 z α)=1 := by rw [hf]; exact cubicL H hL hfx hfy
  have hZero : H.bit (1-a) ((actualR1 z α)*(actualR2 z α))=0 := by
    rw [hf,hg,combine_coords,cubicE H hE hMx hMy]
    exact hbit
  have he₀ : (1-a:K)≠0 := by simpa [sub_eq_add_neg] using (linear_ne (x:=1) (y:=-1) (by decide))
  have hL₀ : (1-2*a:K)≠0 := by simpa [sub_eq_add_neg] using (linear_ne (x:=1) (y:=-2) (by decide))
  apply odd_sign_contradiction H he₀ hL₀ (by norm_num : (-3:K)≠0) (by norm_num : (-15:K)≠0)
    hE₀ (pow_ne_zero _ hE₀) (hr₁.symm ▸ mul_ne_zero (pow_ne_zero _ hα4) hn₁)
    (hr₂.symm ▸ mul_ne_zero (pow_ne_zero _ hα4) hn₂) hD₁ hD₂ hQ₁ hQ₂ hPos hZero h₁
end
end FctCube10.CubicQR.S2
end
section
-- C10CubicM1Nonzero
open NumberField
namespace FctCube10.PureCubic.Five.CubicM1
noncomputable section
set_option maxHeartbeats 1200000 in
theorem d1_norm : Algebra.norm ℚ (D b1)=3375 := by
  have hx : D b1=((-39:ℤ):K)+(9:ℤ)*a+(18:ℤ)*a^2 := by
    rw [d1];push_cast
    linear_combination (8*a-20)*a_relation
  rw [hx,norm_q]
  norm_num [N]
set_option maxHeartbeats 1200000 in
theorem d2_norm : Algebra.norm ℚ (D b2)= -2025 := by
  have hx : D b2=((15:ℤ):K)+(-3:ℤ)*a+(-9:ℤ)*a^2 := by
    rw [d2];push_cast
    linear_combination (-4*a^2+7)*a_relation
  rw [hx,norm_q]
  norm_num [N]
set_option maxHeartbeats 1200000 in
theorem d1_ns : ¬ IsSquare (D b1) := by
  intro h
  have hh := h.map (Algebra.norm ℚ)
  rw [d1_norm] at hh
  exact (by decide +kernel : ¬IsSquare (3375:ℚ)) hh
set_option maxHeartbeats 1200000 in
theorem d2_ns : ¬ IsSquare (D b2) := by
  intro h
  have hh := h.map (Algebra.norm ℚ)
  rw [d2_norm] at hh
  exact (by decide +kernel : ¬IsSquare (-2025:ℚ)) hh
set_option maxHeartbeats 1200000 in
theorem d1_ne : D b1 ≠ 0 := fun h => d1_ns ⟨0,by rw [h,zero_mul]⟩
set_option maxHeartbeats 1200000 in
theorem d2_ne : D b2 ≠ 0 := fun h => d2_ns ⟨0,by rw [h,zero_mul]⟩
set_option maxHeartbeats 1200000 in
theorem r_ne {u v z:ℤ} {α:K} (he:u^3-2*v^3=z^5) (hα:α≠0)
    (ee : (u:K)-v*a=eps (-1)*α^5) : r1 z α≠0 ∧ r2 z α≠0 := by
  have hh : IsSquare (D (c z α)) := (isSquare_iff_exists_sq _).mpr ⟨_,square_eq he hα ee⟩
  constructor
  · intro h
    unfold r1 at h
    rw [sub_eq_zero.mp h] at hh
    exact d1_ns hh
  · intro h
    unfold r2 at h
    rw [sub_eq_zero.mp h] at hh
    exact d2_ns hh
set_option maxHeartbeats 1200000 in
theorem real_pos (σ:K →+* ℝ) {u v z:ℤ} {α:K} (he:u^3-2*v^3=z^5) (hα:α≠0)
    (ee : (u:K)-v*a=eps (-1)*α^5) : 0<σ (D b1) ∧ 0<σ (r2 z α) := by
  have h3 : σ a^3=2 := by rw [← map_pow,sub_eq_zero.mp a_relation,map_ofNat]
  have ha : 1<σ a := by
    by_contra! hn
    have hs := (show StrictMono (fun x:ℝ => x^3) from
      (show Odd (3:ℕ) by decide).strictMono_pow).monotone hn
    norm_num [h3] at hs
  have ht : 0<σ t := by
    simp only [t,map_add,map_mul,map_pow,map_ofNat]
    have ha' : 0<σ a := by linarith
    positivity
  have hh := congrArg σ (c_spec he hα ee)
  simp only [map_mul,map_pow,map_add,map_one,map_ofNat] at hh
  have hc : 0<σ (c z α) := by
    by_contra! hneg
    have hh' : σ (c z α)^5≤0 := (by decide : Odd (5:ℕ)).pow_nonpos hneg
    have hs := mul_nonpos_of_nonneg_of_nonpos ht.le hh'
    nlinarith [sq_nonneg (σ (w u v))]
  constructor
  · rw [d1]
    simp only [map_mul,map_pow,map_sub,map_one,map_ofNat]
    exact mul_pos_of_neg_of_neg (by linarith) ((show Odd (3:ℕ) by decide).pow_neg (by linarith))
  · rw [r2,b2,map_sub,map_sub,map_one]
    linarith
end
end FctCube10.PureCubic.Five.CubicM1
end
section
-- C10CubicQRPlusBits
open FctCube10.PureCubic NumberField IsDedekindDomain WithZero
namespace FctCube10.CubicQR.S2
open Tame
noncomputable section
variable (P:W)
set_option maxHeartbeats 1500000 in
local instance : Field (k P) := kFld P
set_option maxHeartbeats 1500000 in
theorem non_square (h5:(5:k P)=0) (y:k P) (n:ℕ)
    (hcard:Ideal.absNorm P.asIdeal=4*n+1) (hy:y^n=3) :
    ¬IsSquare y := by
  rw [Ideal.absNorm_eq_natCard] at hcard
  have : Finite (k P) := Nat.finite_of_card_ne_zero (by rw [show Nat.card (k P)=4*n+1 from hcard];omega)
  letI : Fintype (k P) := Fintype.ofFinite _
  have hh : Fintype.card (k P)=4*n+1 := by rw [←Nat.card_eq_fintype_card];exact hcard
  rintro ⟨z,rfl⟩
  have hz : z≠0 := by
    intro h
    rw [h,mul_zero] at hy
    by_cases hn:n=0
    · rw [hn,pow_zero] at hy
      exact one_ne_zero (show (1:k P)=0 by linear_combination 2*hy + h5)
    · rw [zero_pow hn] at hy
      exact one_ne_zero (show (1:k P)=0 by linear_combination -2*hy - h5)
  have he := FiniteField.pow_card_sub_one_eq_one z hz
  rw [hh,Nat.add_sub_cancel,show z^(4*n)=((z*z)^n)^2 by ring,hy] at he
  exact one_ne_zero (show (1:k P)=0 by linear_combination 2*he-3*h5)
set_option maxHeartbeats 1500000 in
theorem nsP : ¬IsSquare (3:k P5) := non_square P5 (p_five P5 memP5) _ 1 p_norm (pow_one _)
set_option maxHeartbeats 1500000 in
theorem nsQ : ¬IsSquare (2*(1+aP Q5)) := by
  apply non_square Q5 (p'_five Q5 memQ5) _ 6 p'_norm
  linear_combination (64*aP Q5^3+384*aP Q5^2+960*aP Q5+1408)*aP3 Q5+
    aP_of_p' Q5 memQ5+(346*aP Q5^2+461*aP Q5+576)*p'_five Q5 memQ5
set_option maxHeartbeats 1500000 in
theorem p_at_one : (p:K)=a^2-a-1 := by
  simp only [p,map_sub,map_pow,map_one];rfl
set_option maxHeartbeats 1500000 in
theorem v_of_not_mem {b:𝓞 K} (hb:b∉P.asIdeal) : V P (b:K)=1 :=
  P.valuation_eq_one_iff_notMem.mpr hb
set_option maxHeartbeats 1500000 in
theorem ord_gen {b:𝓞 K} (hb:Prime b) (he:P.asIdeal=Ideal.span {b}) :
    ord P (b:K)=1 := by
  rw [ord,P.valuation_of_algebraMap,P.intValuation_singleton hb.ne_zero he,log_exp,neg_neg]
set_option maxHeartbeats 1500000 in
theorem v_E : V P E₀=1 := by
  have ht : V P E₀≤1 := by
    have h := P.valuation_le_one (K:=K) (1+A+A^2)
    simp only [map_add,map_pow,map_one] at h;exact h
  have he : V P ((1-a)*E₀)=1 := by rw [one_sub,Valuation.map_neg,map_one]
  rw [map_mul] at he
  exact le_antisymm ht (he ▸ mul_le_of_le_one_left zero_le (Vsub P (map_one _).le (VA P)))
set_option maxHeartbeats 1500000 in
theorem V3 (h3:(3:𝓞 K)∉P.asIdeal) : V P 3=1 := by
  simpa only [map_ofNat] using v_of_not_mem P h3
set_option maxHeartbeats 1500000 in
theorem V5 (h5:(5:𝓞 K)∉P.asIdeal) : V P 5=1 := by
  simpa only [map_ofNat] using v_of_not_mem P h5
set_option maxHeartbeats 1500000 in
theorem no_three_of_5 (h5:(5:k P)=0) : (3:𝓞 K)∉P.asIdeal := by
  intro h3
  exact one_ne_zero (show (1:k P)=0 by linear_combination 2*char_three P h3-h5)
set_option maxHeartbeats 1500000 in
theorem no_two_of_5 (h5:(5:k P)=0) : (2:𝓞 K)∉P.asIdeal := by
  intro h2
  have h2' : (2:k P)=0 := by rw [←map_ofNat (ρ P)];exact Ideal.Quotient.eq_zero_iff_mem.mpr h2
  exact one_ne_zero (show (1:k P)=0 by linear_combination h5-2*h2')
set_option maxHeartbeats 1500000 in
theorem D1_factor : D b1 = (1+a)^4*(p:K) := by rw [p_at_one,fixed_one_at_three]
set_option maxHeartbeats 1500000 in
theorem D2_factor : D b2 = (3*E₀^3)*((p:K)*(p':K)) := by
  rw [fixed_two_unit,←map_mul,p_prod,map_ofNat];ring
set_option maxHeartbeats 1500000 in
theorem vp : V Q5 (p:K)=1 := v_of_not_mem Q5 (fun h => sep (eqP Q5 h).symm)
set_option maxHeartbeats 1500000 in
theorem vp' : V P5 (p':K)=1 := v_of_not_mem P5 (fun h => sep (eqQ P5 h))
set_option maxHeartbeats 1500000 in
theorem D1_bit (y:K) : localBit P (D b1) y=localBit P (p:K) y := by
  have hD : D b1 ≠ 0 := fun h => nonsq_one (by rw [h]; exact IsSquare.zero)
  rw [D1_factor] at hD ⊢
  rw [localBit_mul P (left_ne_zero_of_mul hD) (right_ne_zero_of_mul hD)]
  have hh : (1+a)^2 ≠ 0 := pow_ne_zero _ (left_ne_zero_of_mul (show (1+a)*(1+a)^3≠0 by
    rw [←pow_succ'];exact left_ne_zero_of_mul hD))
  rw [show (1+a)^4=(1+a)^2*(1+a)^2 by ring,localBit_mul P hh hh,
    SteinbergSign.sum_self,zero_add]
set_option maxHeartbeats 1500000 in
theorem D2_ord (h5:(5:k P)=0) (he:P=P5 ∨ P=Q5) : ord P (D b2)=1 := by
  have hD : D b2 ≠ 0 := fun h => nonsq_two (by rw [h];exact IsSquare.zero)
  rw [D2_factor] at hD ⊢
  have hp := right_ne_zero_of_mul hD
  have h' : V P (3*E₀^3)=1 := by rw [map_mul,map_pow,V3 P (no_three_of_5 P h5),v_E,one_pow,one_mul]
  rw [ord_mul P (left_ne_zero_of_mul hD) hp,(ord_zero P (left_ne_zero_of_mul hD)).mpr h',zero_add,
    ord_mul P (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp)]
  rcases he with rfl|rfl
  · rw [ord_gen P5 p_prime rfl,(ord_zero _ (right_ne_zero_of_mul hp)).mpr vp',add_zero]
  · rw [ord_gen Q5 p'_prime rfl,(ord_zero _ (left_ne_zero_of_mul hp)).mpr vp,zero_add]
end
end FctCube10.CubicQR.S2
end
section
-- C10TameOver
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace FctCube10.CubicQR.Tame
open FctCube10.PureCubic
variable (p:ℕ) [fp:Fact p.Prime]
abbrev SpecK := HeightOneSpectrum (𝓞 K)
def Over := {P:SpecK // (p:𝓞 K)∈P.asIdeal}
instance overFin : Fintype (Over p) := by
  have hp : (p:𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr fp.out.ne_zero
  have h : {v:SpecK | (p:𝓞 K)∈v.asIdeal}.Finite := by
    apply (finite_int hp).subset
    intro v hv
    exact ((v.valuation_lt_one_iff_mem (K:=K) (p:𝓞 K)).mpr hv).ne
  exact h.fintype
namespace Over
variable {p}
def point (P:Over p) : SpecK := P.1
def res (P:Over p) := 𝓞 K ⧸ P.point.asIdeal
instance resField (P:Over p) : Field P.res := Ideal.Quotient.field P.point.asIdeal
instance resFinite (P:Over p) : Finite P.res := by
  have : Infinite (𝓞 K) := Infinite.of_injective (Nat.cast : ℕ → 𝓞 K) Nat.cast_injective
  exact (Ideal.absNorm_ne_zero_iff _).mp (mt Ideal.absNorm_eq_zero_iff.mp P.point.ne_bot)
def mk (P:Over p) : 𝓞 K →+* P.res := Ideal.Quotient.mk _
theorem mk_zero (P:Over p) (a:𝓞 K) : P.mk a=0 ↔ a ∈ P.point.asIdeal :=
  Ideal.Quotient.eq_zero_iff_mem
theorem mk_surj (P:Over p) : Function.Surjective P.mk := Ideal.Quotient.mk_surjective
theorem p_mem (P:Over p) : (p:𝓞 K)∈P.point.asIdeal := P.2
instance resChar (P:Over p) : CharP P.res p :=
  (CharP.charP_iff_prime_eq_zero fp.out).mpr (by
    rw [←map_natCast P.mk, mk_zero];exact P.p_mem)
instance resAlg (P:Over p) : Algebra (ZMod p) P.res := ZMod.algebra P.res p
abbrev Ω (p:ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)
abbrev Emb (p:ℕ) [Fact p.Prime] := Σ P : Over p, (P.res →ₐ[ZMod p] Ω p)
def ev (m:Emb p) : 𝓞 K →+* Ω p := m.2.toRingHom.comp m.1.mk
theorem ev_zero (m:Emb p) (z:𝓞 K) : ev m z=0 ↔ z ∈ m.1.point.asIdeal := by
  change m.2 (m.1.mk z) = 0 ↔ _
  rw [map_eq_zero,m.1.mk_zero]
theorem ev_injective : Function.Injective (ev (p:=p)) := by
  rintro ⟨P,f⟩ ⟨Q,g⟩ he
  have hpq : P=Q := by
    apply Subtype.ext
    apply HeightOneSpectrum.ext
    apply Ideal.ext
    intro x
    change x∈P.point.asIdeal ↔ x∈Q.point.asIdeal
    rw [← ev_zero ⟨P,f⟩ x,← ev_zero ⟨Q,g⟩ x,he]
  subst Q
  have hfg : f=g := by
    ext x
    obtain ⟨z,rfl⟩ := P.mk_surj x
    exact DFunLike.congr_fun he z
  rw [hfg]
theorem ev_surjective : Function.Surjective (ev (p:=p)) := by
  intro f
  have hp : (p:𝓞 K) ∈ RingHom.ker f := by
    rw [RingHom.mem_ker,map_natCast,CharP.cast_eq_zero]
  have hne : RingHom.ker f ≠ ⊥ := by
    intro h
    rw [h,Ideal.mem_bot] at hp
    exact Nat.cast_ne_zero.mpr fp.out.ne_zero hp
  let P:Over p := ⟨⟨RingHom.ker f,RingHom.ker_isPrime f,hne⟩,hp⟩
  let g : P.res →+* Ω p := RingHom.kerLift f
  let G : P.res →ₐ[ZMod p] Ω p := { g with
    commutes' := by
      intro x
      obtain ⟨n,rfl⟩ := ZMod.intCast_surjective x
      exact (congrArg g (map_intCast (algebraMap (ZMod p) P.res) n)).trans
        ((map_intCast g n).trans (map_intCast (algebraMap (ZMod p) (Ω p)) n).symm) }
  exact ⟨⟨P,G⟩,rfl⟩
theorem root_injective : Function.Injective (fun m:Emb p => ev m A) := by
  intro f g he
  apply ev_injective
  ext x
  obtain ⟨u,v,w,rfl⟩ := integralCoordinates x
  simp [he]
theorem root_at (r:Ω p) (hr:r^3=2) : ∃ m:Emb p,ev m A=r := by
  obtain ⟨f,hf⟩ := specialise hr
  obtain ⟨m,rfl⟩ := ev_surjective f
  exact ⟨m,hf⟩
theorem root_cube (m:Emb p) : ev m A ^3=2 := by
  rw [←map_pow,sub_eq_zero.mp A_relation,map_ofNat]
theorem norm_square {k:Type} [Field k] [Finite k] [Algebra (ZMod p) k] [CharP k p]
    (ho:p ≠ 2) (a:k) (ha:a≠0) :
    IsSquare (Algebra.norm (ZMod p) a) ↔ IsSquare a := by
  let : Fintype k := Fintype.ofFinite _
  have h1 : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have h2 : ringChar k ≠ 2 := by rwa [ringChar.eq k p]
  have he : (∑ i ∈ Finset.range (Module.finrank (ZMod p) k), p^i)*(p/2) =
      Fintype.card k/2 := by
    rw [Module.card_eq_pow_finrank (K:=ZMod p), ZMod.card]
    have hp := fp.out.odd_of_ne_two ho
    have hi : p/2*2+1=p := by rw [Nat.odd_iff] at hp; omega
    have hh := geom_sum_mul_add (p/2*2) (Module.finrank (ZMod p) k)
    rw [hi,←mul_assoc] at hh
    omega
  rw [FiniteField.isSquare_iff h1 (by simpa [Algebra.norm_eq_zero_iff] using ha),
      FiniteField.isSquare_iff h2 ha,←(algebraMap (ZMod p) k).injective.eq_iff,
      map_pow,map_one,FiniteField.algebraMap_norm_eq_pow_sum,←pow_mul,
      Nat.card_eq_fintype_card,ZMod.card,he]
end Over
end FctCube10.CubicQR.Tame
end
end
section
-- C10RationalGen
open NumberField IsDedekindDomain WithZero
open scoped Classical
noncomputable section
namespace FctCube10.CubicQR.Rational
def eps (a:ℤ) : ZMod 2 := if a % 4=3 then 1 else 0
def omg (a:ℤ) : ZMod 2 := if a % 8=3 ∨ a % 8=5 then 1 else 0
theorem h_neg_neg : h.bit (-1) (-1) = 1 := by
  have hz (v:HeightOneSpectrum (𝓞 ℚ)) : Tame.oddBit v (-1) (-1) = 0 := by
    simp [Tame.oddBit,Tame.localBit_units v (show v.valuation ℚ (-1) = 1 by simp)
      (show v.valuation ℚ (-1) = 1 by simp)]
  simp [h,Tame.H,Tame.realBit,hz]
theorem odd_two_unit (P:HeightOneSpectrum (𝓞 ℚ)) {a:ℚ} (ha:P.valuation ℚ a=1) :
    Tame.oddBit P a 2 = 0 := by
  by_cases hP : P=place 2
  · subst P
    have h2 : (2:𝓞 ℚ) ∈ (place 2).asIdeal := by
      simpa using (nat_mem_place 2 2).mpr (dvd_refl _)
    simp [Tame.oddBit,h2]
  · have hh : P.valuation ℚ 2=1 := by simpa using prime_unit 2 P hP
    simp [Tame.oddBit,Tame.localBit_units P ha hh]
theorem h_neg_two : h.bit (-1) 2 = 0 := by
  have hz (v:HeightOneSpectrum (𝓞 ℚ)) : Tame.oddBit v (-1) 2 = 0 :=
    odd_two_unit v (by simp)
  norm_num [h,Tame.H,Tame.realBit,hz]
theorem h_two_two : h.bit 2 2 = 0 := by
  rw [h.diagonal (by norm_num),h.symmetric (by norm_num) (by norm_num),h_neg_two]
variable (p:ℕ) [fp:Fact p.Prime]
theorem sum_at (ho:p≠2) (a:ℤ) (ha:¬(p:ℤ) ∣ a)
    (hf:∀ v:HeightOneSpectrum (𝓞 ℚ), v ≠ place p → Tame.oddBit v (a:ℚ) (p:ℚ) = 0) :
    h.bit (a:ℚ) (p:ℚ) = if jacobiSym a p = -1 then 1 else 0 := by
  change Tame.realBit _ _ _ + ∑ᶠ v, Tame.oddBit v (a:ℚ) (p:ℚ) = _
  rw [finsum_eq_single _ (place p) hf,odd_at p ho a ha]
  simp [Tame.realBit]
theorem h_neg_p (ho:p≠2) : h.bit (-1) (p:ℚ) = eps p := by
  have ha : ¬(p:ℤ) ∣ -1 := by
    simpa using (show ¬ (p:ℤ) ∣ 1 from
      (Nat.prime_iff_prime_int.mp fp.out).not_dvd_one)
  have hf (v:HeightOneSpectrum (𝓞 ℚ)) (hv:v≠place p) :
      Tame.oddBit v ((-1:ℤ):ℚ) (p:ℚ) = 0 := by
    simp [Tame.oddBit,Tame.localBit_units v (show v.valuation ℚ (-1)=1 by simp) (prime_unit p v hv)]
  have hh := sum_at p ho (-1) ha hf
  rw [neg_one_at ((fp.out.mod_two_eq_one_iff_ne_two).mpr ho)] at hh
  by_cases hp : p % 4=3 <;> simp [eps,hp,show ((p:ℤ) % 4=3) ↔ p % 4=3 by omega] at hh ⊢ <;>
    exact hh
theorem h_two_p (ho:p≠2) : h.bit 2 (p:ℚ) = omg p := by
  have ha : ¬(p:ℤ) ∣ 2 := by
    exact_mod_cast mt (Nat.prime_dvd_prime_iff_eq fp.out Nat.prime_two).mp ho
  have hf (v:HeightOneSpectrum (𝓞 ℚ)) (hv:v≠place p) :
      Tame.oddBit v ((2:ℤ):ℚ) (p:ℚ) = 0 := by
    have hh := odd_two_unit v (prime_unit p v hv)
    rw [Tame.oddBit,Tame.localBit_symm] at hh
    simpa [Tame.oddBit] using hh
  have hh := sum_at p ho 2 ha hf
  rw [two_at ((fp.out.mod_two_eq_one_iff_ne_two).mpr ho)] at hh
  by_cases hp : p % 8=3 ∨ p % 8=5 <;>
    simp only [Int.cast_ofNat,omg, show ((p:ℤ) % 8=3 ∨ (p:ℤ) % 8=5) ↔ (p % 8=3 ∨ p % 8=5) by omega,
      hp,ite_true,ite_false] at hh ⊢ <;> norm_num at hh <;> exact hh
variable (q:ℕ) [fq:Fact q.Prime]
theorem h_distinct (ho:p≠2) (hq:q≠2) (hne:p≠q) :
    h.bit (p:ℚ) (q:ℚ) =
      (if jacobiSym q p = -1 then 1 else 0) + (if jacobiSym p q = -1 then 1 else 0) := by
  have hpq : place p ≠ place q := mt (place_prime_iff p q).mp hne
  let S : Finset (HeightOneSpectrum (𝓞 ℚ)) := {place p,place q}
  have hf : Function.support (fun v => Tame.oddBit v (p:ℚ) (q:ℚ)) ⊆ (S:Set _) := by
    intro v hv
    simp only [S, Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton]
    by_contra! hn
    exact hv (by simp [Tame.oddBit,Tame.localBit_units v (prime_unit p v hn.1) (prime_unit q v hn.2)])
  have ha : ¬ (p:ℤ) ∣ (q:ℤ) := by
    exact_mod_cast mt (Nat.prime_dvd_prime_iff_eq fp.out fq.out).mp hne
  have hb : ¬ (q:ℤ) ∣ (p:ℤ) := by
    exact_mod_cast mt (Nat.prime_dvd_prime_iff_eq fq.out fp.out).mp (Ne.symm hne)
  have hu : Tame.oddBit (place p) (p:ℚ) (q:ℚ) =
      if jacobiSym q p = -1 then 1 else 0 := by
    rw [Tame.oddBit,Tame.localBit_symm]
    simpa [Tame.oddBit] using odd_at p ho q ha
  have hv : Tame.oddBit (place q) (p:ℚ) (q:ℚ) =
      if jacobiSym p q = -1 then 1 else 0 := by
    simpa using odd_at q hq p hb
  change Tame.realBit _ _ _ + ∑ᶠ v, Tame.oddBit v (p:ℚ) (q:ℚ) = _
  rw [finsum_eq_sum_of_support_subset _ hf]
  simp [Tame.realBit,S,hpq,hu,hv]
theorem h_p_q (ho:p≠2) (hq:q≠2) :
    h.bit (p:ℚ) (q:ℚ) = eps p * eps q := by
  have hp0 : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fp.out.ne_zero
  by_cases hne : p = q
  · subst q
    rw [h.diagonal hp0,h.symmetric hp0 (by norm_num),h_neg_p p ho]
    unfold eps; split <;> simp
  have hc := (Nat.coprime_primes fp.out fq.out).mpr hne
  have hm := (fp.out.mod_two_eq_one_iff_ne_two).mpr ho
  have hn := (fq.out.mod_two_eq_one_iff_ne_two).mpr hq
  have he := odd_positive hm hn hc
  have h1 : (p:ℤ).gcd q = 1 := by rw [Int.gcd_natCast_natCast]; exact hc
  have h2 : (q:ℤ).gcd p = 1 := by rw [Int.gcd_natCast_natCast]; exact hc.symm
  rw [h_distinct p q ho hq hne]
  simp only [eps,show ((p:ℤ) % 4=3) ↔ p % 4=3 by omega,show ((q:ℤ) % 4=3) ↔ q % 4=3 by omega]
  rcases jacobiSym.eq_one_or_neg_one h1 with hpq|hpq <;>
    rcases jacobiSym.eq_one_or_neg_one h2 with hqp|hqp <;>
    by_cases hp3:p % 4=3 <;> by_cases hq3:q % 4=3 <;>
    norm_num [hpq,hqp,hp3,hq3] at he <;> simp [hpq,hqp,hp3,hq3,SteinbergSign.sum_self]
end FctCube10.CubicQR.Rational
end
end
section
-- C10RationalReal
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace FctCube10.CubicQR.Rational
open FctCube10.PureCubic
set_option maxHeartbeats 800000 in
theorem real_factor (u v w t:ℝ) (ht:t^3=2) :
    ∃ s:ℝ, 0 ≤ s ∧ N u v w=(u+v*t+w*t^2)*s := by
  refine ⟨((u-v*t)^2+(v*t-w*t^2)^2+(w*t^2-u)^2)/2,by positivity,?_⟩
  unfold N
  linear_combination (-v^3-w^3*(t^3+2)+3*u*v*w)*ht
variable (σ:K →+* ℝ)
set_option maxHeartbeats 800000 in
theorem real_int (r:𝓞 K) (hr:(r:K)≠0) :
    ∃ s:ℝ, 0<s ∧ (Algebra.norm ℚ (r:K):ℝ) = σ r * s := by
  have hne : (Algebra.norm ℚ (r:K):ℝ)≠0 := Rat.cast_ne_zero.mpr
    (Algebra.norm_ne_zero_iff.mpr hr)
  obtain ⟨u,v,w,rfl⟩ := integralCoordinates r
  have ht := congrArg σ (sub_eq_zero.mp a_relation)
  rw [map_pow,map_ofNat] at ht
  obtain ⟨s,hs,he⟩ := real_factor u v w (σ a) ht
  have he' : (Algebra.norm ℚ (((u:𝓞 K)+v*A+w*A^2:𝓞 K):K):ℝ) =
      σ (((u:𝓞 K)+v*A+w*A^2:𝓞 K):K) * s := by
    have hm : (((u:𝓞 K)+v*A+w*A^2:𝓞 K):K)=(u:K)+v*a+w*a^2 := by
      change algebraMap (𝓞 K) K _ = _
      simp only [map_add,map_mul,map_intCast,map_pow]
      rfl
    rw [hm,norm_q]
    simp only [map_add,map_mul,map_intCast,map_pow,N]
    push_cast
    exact he
  refine ⟨s,lt_of_le_of_ne hs ?_,he'⟩
  intro h
  exact hne (by rw [he',←h,mul_zero])
set_option maxHeartbeats 800000 in
theorem real_all {z:K} (hz:z≠0) :
    ∃ s:ℝ, 0<s ∧ (Algebra.norm ℚ z:ℝ) = σ z * s := by
  obtain ⟨u,v,_,rfl⟩ := IsFractionRing.div_surjective (𝓞 K) z
  change (u:K)/(v:K)≠0 at hz
  have hu : (u:K)≠0 := by intro h; exact hz (by rw [h,zero_div])
  have hv : (v:K)≠0 := by intro h; exact hz (by rw [h,div_zero])
  obtain ⟨s,hs,he⟩ := real_int σ u hu
  obtain ⟨r,hr,he'⟩ := real_int σ v hv
  refine ⟨s/r,div_pos hs hr,?_⟩
  change (Algebra.norm ℚ ((u:K)/(v:K)):ℝ) = σ ((u:K)/(v:K)) * (s/r)
  rw [map_div₀ σ,div_eq_mul_inv (u:K),map_mul,Algebra.norm_inv,
      ←div_eq_mul_inv,Rat.cast_div,he,he',mul_div_mul_comm]
set_option maxHeartbeats 800000 in
theorem real_project (q:ℚ) {z:K} (hz:z≠0) :
    Tame.realBit σ (q:K) z = Tame.realBit (algebraMap ℚ ℝ) q (Algebra.norm ℚ z) := by
  obtain ⟨s,hs,he⟩ := real_all σ hz
  have hlt : (Algebra.norm ℚ z:ℝ) < 0 ↔ σ z < 0 := by
    rw [he,mul_neg_iff]
    simp [hs,not_lt.mpr hs.le]
  unfold Tame.realBit
  rw [map_ratCast]
  change (if (q:ℝ)<0 ∧ σ z < 0 then 1 else 0 : ZMod 2) =
    if (q:ℝ)<0 ∧ (Algebra.norm ℚ z:ℝ)<0 then 1 else 0
  simp only [hlt]
end FctCube10.CubicQR.Rational
end
end
section
-- C10CubicM1Local
open NumberField IsDedekindDomain FctCube10.CubicQR FctCube10.CubicQR.Tame
namespace FctCube10.PureCubic.Five.CubicM1
noncomputable section
set_option maxHeartbeats 1400000 in
abbrev O := 𝓞 K
set_option maxHeartbeats 1400000 in
abbrev Place := HeightOneSpectrum O
set_option maxHeartbeats 1400000 in
def L : K := 1-2*a
set_option maxHeartbeats 1400000 in
def S : K := 1+a
set_option maxHeartbeats 1400000 in
def B1 : O := A^2-1
set_option maxHeartbeats 1400000 in
def B2 : O := 1-A
set_option maxHeartbeats 1400000 in
def Cc (z:ℤ) : O := A*(1-A)*z
set_option maxHeartbeats 1400000 in
def num (z:ℤ) (γ B:O) : O := Cc z - B*γ^3
set_option maxHeartbeats 1400000 in
theorem γexists {u v:ℤ} {α:K} (ee:(u:K)-v*a=eps (-1)*α^5) :
    ∃ γ:O, (γ:K)=α ∧ γ^5=(1-A)*(u-v*A) := by
  have h : α^5=algebraMap O K ((1-A)*(u-v*A)) := by
    rw [fifth_eq ee,map_mul,map_sub,map_sub,map_mul,map_one,map_intCast,map_intCast]
    rfl
  have hi : IsIntegral ℤ α := by
    apply IsIntegral.of_pow (n:=5) (by decide)
    rw [h]
    exact RingOfIntegers.isIntegral_coe _
  let γ : O := ⟨α,hi⟩
  refine ⟨γ,rfl,?_⟩
  apply RingOfIntegers.coe_injective
  rw [map_pow]
  exact h
set_option maxHeartbeats 1400000 in
theorem num_spec (z:ℤ) {α:K} (hα:α≠0) {γ:O} (hg:(γ:K)=α) :
    r1 z α*(γ^3:O)=(num z γ B1:K) ∧ r2 z α*(γ^3:O)=(num z γ B2:K) := by
  have hc : c z α*α^3=(Cc z:K) := by
    unfold c Cc
    rw [div_mul_cancel₀ _ (pow_ne_zero 3 hα)]
    change _ = algebraMap O K _
    rw [map_mul,map_mul,map_sub,map_one,map_intCast]
    rfl
  have hb : algebraMap O K B1=b1 := by
    change algebraMap O K (A^2-1) = b1
    rw [map_sub,map_pow,map_one];rfl
  have hd : algebraMap O K B2=b2 := by
    change algebraMap O K (1-A) = b2
    rw [map_sub,map_one];rfl
  change algebraMap O K γ=α at hg
  constructor
  · unfold r1 num
    change (c z α-b1)*algebraMap O K (γ^3)=algebraMap O K _
    simp only [map_pow,map_sub,map_mul,hg,hb]
    rw [sub_mul,hc]
  · unfold r2 num
    change (c z α-b2)*algebraMap O K (γ^3)=algebraMap O K _
    simp only [map_pow,map_sub,map_mul,hg,hd]
    rw [sub_mul,hc]
set_option maxHeartbeats 1400000 in
theorem e_ne : 1-a ≠ 0 := by rw [←eps_one];exact eps_ne 1
set_option maxHeartbeats 1400000 in
theorem L_ne : L ≠ 0 := by
  intro h
  change 1-2*a=0 at h
  apply d1_ne
  rw [d1,h];ring
set_option maxHeartbeats 1400000 in
theorem S_ne : S ≠ 0 := by
  intro h
  change 1+a=0 at h
  apply d2_ne
  rw [d2,h];ring
set_option maxHeartbeats 1400000 in
theorem quotient_match {p:ℕ} [Fact p.Prime] (P:Place) (φ:O →+* ZMod p)
    (ψ:ZMod p →+* (O ⧸ P.asIdeal)) (ha:ψ (φ A)=Ideal.Quotient.mk P.asIdeal A)
    (x:O) : Tame.red P (x:K)=ψ (φ x) := by
  rw [red_int]
  obtain ⟨i,j,k,h⟩ := integralCoordinates x
  simp only [h,map_add,map_mul,map_intCast,map_pow,ha]
set_option maxHeartbeats 1400000 in
theorem val_one (P:Place) (x:O) (h:Tame.red P (x:K)≠0) : P.valuation K (x:K)=1 := by
  have hu := P.valuation_le_one (K:=K) x
  exact hu.eq_or_lt.resolve_right (fun hh => h ((red_eq_zero P hu).mpr hh))
set_option maxHeartbeats 1400000 in
theorem frac_eval {p:ℕ} [Fact p.Prime] (P:Place) (φ:O →+* ZMod p)
    (ψ:ZMod p →+* (O ⧸ P.asIdeal)) (ha:ψ (φ A)=Ideal.Quotient.mk P.asIdeal A)
    {x:K} {y z:O} (he : x*(z:K)=(y:K)) (hz:φ z≠0)
    {b:ZMod p} (hb:b≠0) (hf:φ y=b*φ z) :
    P.valuation K x=1 ∧ Tame.red P x=ψ b := by
  have hu := quotient_match P φ ψ ha
  have hv : P.valuation K (z:K) = 1 :=
    val_one P z (by rw [hu];exact (map_ne_zero ψ).mpr hz)
  have hv' : P.valuation K (y:K) = 1 :=
    val_one P y (by rw [hu,hf];exact (map_ne_zero ψ).mpr (mul_ne_zero hb hz))
  have hx : P.valuation K x=1 := by rw [← he,map_mul,hv,mul_one] at hv';exact hv'
  refine ⟨hx,?_⟩
  apply mul_right_cancel₀ (red_ne_zero P hv)
  rw [← Tame.red_mul P hx.le hv.le,he,hu,hf,map_mul,hu]
set_option maxHeartbeats 1400000 in
theorem e_val (P:Place) : P.valuation K (1-a)=1 := by
  have h : P.valuation K (1-a)≤1 := P.valuation_le_one (K:=K) (1-A)
  have hs : P.valuation K (-1-a-a^2)≤1 := P.valuation_le_one (K:=K) (-1-A-A^2)
  have hp : (1-a)*(-1-a-a^2)=1 := by linear_combination a_relation
  have hu : 1 ≤ P.valuation K (1-a) := by
    have hh : P.valuation K (1-a)*P.valuation K (-1-a-a^2) ≤ P.valuation K (1-a) := mul_le_of_le_one_right zero_le hs
    rwa [← map_mul,hp,map_one] at hh
  exact le_antisymm h hu
set_option maxHeartbeats 1400000 in
theorem join_bit (P:Place) {x y:K} (hx:x≠0) (hy:y≠0) :
    localBit P (D b1) x + localBit P (D b2) y =
    localBit P (1-a) x + localBit P (1-a) y + localBit P L x := by
  have h1 : D b1=(1-a)*L*L^2 := by rw [d1,L];ring
  have h2 : D b2=(1-a)*(S*L)^2 := by rw [d2,S,L];ring
  have hsq (r f:K) (hr:r≠0) : localBit P (r^2) f=0 := by
    rw [sq,localBit_mul P hr hr,SteinbergSign.sum_self]
  rw [h1,h2,localBit_mul P (mul_ne_zero e_ne L_ne) (pow_ne_zero 2 L_ne),
    localBit_mul P e_ne L_ne,hsq L x L_ne,localBit_mul P e_ne (pow_ne_zero 2 (mul_ne_zero S_ne L_ne)),
    hsq _ y (mul_ne_zero S_ne L_ne)]
  abel
end
end FctCube10.PureCubic.Five.CubicM1
end
section
-- C10CubicQRPlusLocal
open FctCube10.PureCubic NumberField IsDedekindDomain
namespace FctCube10.CubicQR.S2
open Tame
noncomputable section
variable (P:W)
set_option maxHeartbeats 1800000 in
local instance : Field (k P) := kFld P
set_option maxHeartbeats 1800000 in
theorem Vb1 : V P b1 ≤ 1 := (map_one _).le
set_option maxHeartbeats 1800000 in
theorem Vb2 : V P b2 ≤ 1 := Vsub P (by rw [Valuation.map_neg,map_one]) (VA P)
set_option maxHeartbeats 1800000 in
theorem red_b1 : red P b1=1 := red_one P
set_option maxHeartbeats 1800000 in
theorem red_b2 : red P b2= -1-aP P := by
  have he : P.valuation K (-1)≤1 := by rw [Valuation.map_neg,map_one]
  have hh : red P (-1)= -1 := by simpa using red_cast P (-1)
  rw [b2,red_sub P he (VA P),hh,red_a]
set_option maxHeartbeats 1800000 in
theorem v_t (h2:(2:𝓞 K)∉P.asIdeal) : V P t=1 := by
  have h : V P a=1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le (by decide : (3:ℕ)≠0)).mp
    rw [←map_pow,sub_eq_zero.mp a_relation]
    simpa only [map_ofNat] using v_of_not_mem P h2
  rw [show t= -a*E₀ by unfold t E₀;linear_combination a_relation,
    map_mul,Valuation.map_neg,h,v_E,one_mul]
set_option maxHeartbeats 1800000 in
theorem D_units (h3:(3:𝓞 K)∉P.asIdeal) (h5:(5:𝓞 K)∉P.asIdeal) :
    V P (D b1)=1 ∧ V P (D b2)=1 := by
  have hs : V P (1+a)=1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le (by decide : (3:ℕ)≠0)).mp
    rw [←map_pow,s_cube,map_mul,V3 P h3,v_E,one_mul]
  have hp : p∉P.asIdeal := fun h => h5 (by rw [←p_prod];exact P.asIdeal.mul_mem_right _ h)
  constructor
  · rw [D1_factor,map_mul,map_pow,hs,v_of_not_mem P hp,one_pow,one_mul]
  · rw [fixed_two_unit,show (15:K)=3*5 by norm_num,map_mul,map_mul,map_pow,V3 P h3,
      V5 P h5,v_E,one_pow,one_mul,one_mul]
set_option maxHeartbeats 1800000 in
theorem red_one_bit {y:K} (hy:V P y≤1) (hr:red P y=1) (x:K) (hx:x≠0) :
    localBit P x y=0 := by
  have hu := red_unit P hy (by rw [hr];exact one_ne_zero)
  rw [localBit_symm,localBit_unit_left P hu hx,hr,sqBit,if_pos IsSquare.one,mul_zero]
set_option maxHeartbeats 1800000 in
theorem nonsq_bit {x y:K} (hx:x≠0) (hx1:ord P x=1) (hy:V P y≤1)
    (hr:¬IsSquare (red P y)) : localBit P x y=1 := by
  have hu := red_unit P hy (by intro h;apply hr;rw [h];exact IsSquare.zero)
  rw [localBit_symm,localBit_unit_left P hu hx,hx1,sqBit,if_neg hr,Int.cast_one,mul_one]
set_option maxHeartbeats 1800000 in
theorem p_ne : (p:K)≠0 := (map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr p_prime.ne_zero
set_option maxHeartbeats 1800000 in
theorem D1_ne : D b1≠0 := fun h => nonsq_one (by rw [h];exact IsSquare.zero)
set_option maxHeartbeats 1800000 in
theorem D2_ne : D b2≠0 := fun h => nonsq_two (by rw [h];exact IsSquare.zero)
variable {u v z:ℤ} {α:K}
set_option maxHeartbeats 1800000 in
theorem three_bits (hz:¬3∣z) (eq:u^3-2*v^3=z^5) (hα:α≠0) (hee:q u v=eps 2*α^5)
    (h3:(3:𝓞 K)∈P.asIdeal) :
    localBit P (D b1) (c z α-b1)=0 ∧ localBit P (D b2) (c z α-b2)=0 := by
  have hchar := char_three P h3
  have ha := aP_of_three P hchar
  obtain ⟨hc,hc'⟩ := at_three P eq hα hee hz hchar
  constructor
  · rw [D1_bit,localBit_symm]
    apply red_one_bit P (P.valuation_le_one p) _ _ (r_ne eq hα hee _ nonsq_one)
    rw [red_int,p,map_sub,map_sub,map_pow,map_one,show Ideal.Quotient.mk P.asIdeal A= -1 from ha]
    ring
  · apply red_one_bit P (Vsub P hc (Vb2 P)) _ _ D2_ne
    rw [red_sub P hc (Vb2 P),hc',red_b2,ha];ring
set_option maxHeartbeats 1800000 in
theorem five_P_bits (hc:IsCoprime u v) (eq:u^3-2*v^3=z^5) (hα:α≠0)
    (hee:q u v=eps 2*α^5) :
    localBit P5 (D b1) (c z α-b1)=1 ∧ localBit P5 (D b2) (c z α-b2)=1 := by
  have h5 := p_five P5 memP5
  obtain ⟨hx,hy⟩ := at_five P5 hc eq hα hee h5
  rw [aP_of_p P5 memP5] at hy
  constructor
  · rw [D1_bit]
    apply nonsq_bit P5 p_ne (ord_gen P5 p_prime rfl) (Vsub P5 hx (Vb1 P5))
    rw [red_sub P5 hx (Vb1 P5),hy,red_b1,add_sub_cancel_left]
    exact nsP
  · apply nonsq_bit P5 D2_ne (D2_ord P5 h5 (.inl rfl)) (Vsub P5 hx (Vb2 P5))
    rw [red_sub P5 hx (Vb2 P5),hy,red_b2,aP_of_p P5 memP5,
       show (1:k P5)+3-(-1-3)=3 by linear_combination h5]
    exact nsP
set_option maxHeartbeats 1800000 in
theorem five_Q_bits (hc:IsCoprime u v) (eq:u^3-2*v^3=z^5) (hα:α≠0)
    (hee:q u v=eps 2*α^5) :
    localBit Q5 (D b1) (c z α-b1)=0 ∧ localBit Q5 (D b2) (c z α-b2)=1 := by
  have h5 := p'_five Q5 memQ5
  obtain ⟨hx,hy⟩ := at_five Q5 hc eq hα hee h5
  constructor
  · rw [D1_bit]
    apply localBit_units Q5 vp
    apply red_unit Q5 (Vsub Q5 hx (Vb1 Q5))
    rw [red_sub Q5 hx (Vb1 Q5),hy,red_b1,add_sub_cancel_left]
    intro h
    have ha := aP3 Q5
    rw [h,zero_pow (by decide : (3:ℕ)≠0)] at ha
    exact one_ne_zero (show (1:k Q5)=0 by linear_combination h5+2*ha)
  · apply nonsq_bit Q5 D2_ne (D2_ord Q5 h5 (.inr rfl)) (Vsub Q5 hx (Vb2 Q5))
    rw [red_sub Q5 hx (Vb2 Q5),hy,red_b2,
      show 1+aP Q5-(-1-aP Q5)=2*(1+aP Q5) by ring]
    exact nsQ
end
end FctCube10.CubicQR.S2
end
section
-- C10ThreePlace
open NumberField IsDedekindDomain WithZero
open FctCube10.PureCubic
open scoped Classical nonZeroDivisors
noncomputable section
namespace FctCube10.CubicQR.Tame.Over
def s3 : 𝓞 K := 1+A
theorem s3_norm : Algebra.norm ℤ s3 = 3 := by
  simpa [s3,N] using norm_z 1 1 0
theorem s3_ne : s3 ≠ 0 := Algebra.norm_ne_zero_iff.mp (by rw [s3_norm];decide)
theorem s3_prime : Prime s3 := by
  apply (Ideal.span_singleton_prime s3_ne).mp
  have h : Nat.Prime (Ideal.absNorm (Ideal.span {s3})) := by
    rw [Ideal.absNorm_span_singleton,s3_norm];decide
  exact Ideal.isPrime_of_irreducible_absNorm h.prime.irreducible
theorem s3_cube : s3^3=3*(1+A+A^2) := by
  unfold s3
  linear_combination A_relation
def P3 : Over 3 :=
  ⟨⟨Ideal.span {s3}, (Ideal.span_singleton_prime s3_ne).mpr s3_prime,
    mt Ideal.span_singleton_eq_bot.mp s3_ne⟩,by
      apply Ideal.mem_span_singleton.mpr
      refine ⟨1-A+A^2,?_⟩
      norm_num [s3]
      linear_combination - A_relation⟩
theorem P3_eq (P:Over 3) : P=P3 := by
  apply Subtype.ext
  apply HeightOneSpectrum.ext
  apply Eq.symm
  apply P3.point.isMaximal.eq_of_le P.point.isPrime.ne_top
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  apply P.point.isPrime.mem_of_pow_mem (n:=3)
  rw [s3_cube]
  have h : (3:𝓞 K) ∈ P.point.asIdeal := by simpa using P.p_mem
  exact Ideal.mul_mem_right _ _ h
theorem ord_s3 : ord P3.point (s3:K)=1 := by
  have he := P3.point.intValuation_singleton s3_ne rfl
  rw [← HeightOneSpectrum.valuation_of_algebraMap (K:=K)] at he
  rw [ord,show P3.point.valuation K (s3:K)=exp (-1:ℤ) from he,log_exp,neg_neg]
theorem mk3_A : P3.mk A = -1 := by
  have h : P3.mk s3 = 0 := (P3.mk_zero _).mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  rw [s3,map_add,map_one,add_comm] at h
  exact eq_neg_of_add_eq_zero_left h
theorem mk3_norm (b:𝓞 K) : P3.mk b = (Algebra.norm ℤ b:P3.res) := by
  obtain ⟨u,v,w,rfl⟩ := integralCoordinates b
  have he : ((u-v+w:ℤ):ZMod 3) = ((N u v w:ℤ):ZMod 3) := by
    unfold N
    push_cast
    exact (show ∀ i j k : ZMod 3,i-j+k = i^3+2*j^3+4*k^3-6*i*j*k by decide +kernel) _ _ _
  have he' := congrArg (algebraMap (ZMod 3) P3.res) he
  rw [map_intCast,map_intCast] at he'
  rw [norm_z,←he',map_add,map_add,map_mul,map_mul,map_pow,mk3_A,map_intCast,map_intCast,map_intCast]
  push_cast
  ring
theorem mk3_sq (n:ℤ) : IsSquare (n:P3.res) ↔ IsSquare (n:ZMod 3) := by
  let f := algebraMap (ZMod 3) P3.res
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨b,rfl⟩ := P3.mk_surj x
    rw [mk3_norm] at hx
    refine ⟨(Algebra.norm ℤ b:ZMod 3), f.injective ?_⟩
    rw [map_intCast,map_mul,map_intCast]
    exact hx
  · intro h
    have hh := h.map f
    rw [map_intCast] at hh
    exact hh
theorem norm3_cast (z:𝓞 K) : Algebra.norm ℚ (z:K)=((Algebra.norm ℤ z:ℤ):ℚ) :=
  Algebra.norm_localization (Rₘ:=ℚ) (Sₘ:=K) ℤ (nonZeroDivisors ℤ) z
theorem sq3_unit (b:𝓞 K) {n:ℤ} (h:P3.mk b=(n:P3.res)) :
    sqBit (red P3.point (b:K))=sqBit (red (Rational.place 3) (n:ℚ)) := by
  rw [red_int]
  change sqBit (P3.mk b)=_
  rw [h]
  simp only [sqBit,mk3_sq,Rational.square_red]
theorem P3_unit (b:𝓞 K) (h:P3.mk b ≠ 0) : P3.point.valuation K (b:K)=1 := by
  have hh := HeightOneSpectrum.intValuation_eq_one_iff.mpr (mt (P3.mk_zero b).mpr h)
  rw [← HeightOneSpectrum.valuation_of_algebraMap (K:=K)] at hh
  exact hh
theorem s3_K_ne : (s3:K)≠0 := by
  exact (map_ne_zero_iff (algebraMap (𝓞 K) K) (IsFractionRing.injective (𝓞 K) K)).mpr s3_ne
end FctCube10.CubicQR.Tame.Over
end
end
section
-- C10TameNorm
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace FctCube10.CubicQR.Tame.Over
open FctCube10.PureCubic
variable {p:ℕ} [fp:Fact p.Prime]
set_option maxHeartbeats 1500000 in
theorem roots3 {F:Type} [Field F] [IsAlgClosed F] (h2:(2:F)≠0) (h3:(3:F)≠0) :
    ∃ r s t:F, r^3=2 ∧ s^3=2 ∧ t^3=2 ∧ r≠s ∧ r≠t ∧ s≠t ∧ s+t= -r ∧ s*t=r^2 := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (2:F) (by decide : (0:ℕ)<3)
  have hn:r≠0 := fun h => h2 (by rw [← hr,h];norm_num)
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (-3*r^2) (by decide : (0:ℕ)<2)
  let s := (-r+u)/2
  let t := (-r-u)/2
  have hst : s+t= -r := by dsimp [s,t]; field_simp; ring
  have hst' : s*t=r^2 := by
    dsimp [s,t]
    field_simp
    linear_combination -hu
  have hs : s^2+r*s+r^2=0 := by linear_combination s*hst-hst'
  have ht : t^2+r*t+r^2=0 := by linear_combination t*hst-hst'
  refine ⟨r,s,t,hr,by linear_combination hr + (s-r)*hs,
    by linear_combination hr + (t-r)*ht,?_,?_,?_,hst,hst'⟩
  · intro h
    rw [←h] at hs
    exact mul_ne_zero h3 (pow_ne_zero 2 hn) (by linear_combination hs)
  · intro h
    rw [←h] at ht
    exact mul_ne_zero h3 (pow_ne_zero 2 hn) (by linear_combination ht)
  · intro h
    have h0:u=0 := by
      dsimp [s,t] at h
      field_simp at h
      exact (mul_eq_zero.mp (show 2*u=0 by linear_combination h)).resolve_left h2
    rw [h0,zero_pow (by decide : (2:ℕ)≠0)] at hu
    exact mul_ne_zero (neg_ne_zero.mpr h3) (pow_ne_zero 2 hn) hu.symm
set_option maxHeartbeats 1500000 in
theorem char_ne {k:Type} [Field k] [CharP k p] {n:ℕ} (hn:n.Prime) (h:p≠n) :
    (n:k) ≠ 0 := mt ((CharP.cast_eq_zero_iff k p n).trans
        (Nat.prime_dvd_prime_iff_eq fp.out hn)).mp h
section Generic
variable (F E W:Type) [Field F] [Field E] [Field W] [Finite F] [Finite E]
    [Algebra F E] [Algebra F W] [IsAlgClosed W]
set_option maxHeartbeats 1500000 in
def embs : Fintype (E →ₐ[F] W) := by
  let : Fintype F := Fintype.ofFinite F
  let : Fintype E := Fintype.ofFinite E
  infer_instance
set_option maxHeartbeats 1500000 in
theorem embs_card : @Fintype.card _ (embs F E W) = Module.finrank F E := by
  let : Fintype F := Fintype.ofFinite F
  let : Fintype E := Fintype.ofFinite E
  exact AlgHom.card F E W
set_option maxHeartbeats 1500000 in
theorem embs_norm (a:E) :
    algebraMap F W (Algebra.norm F a) = (letI := embs F E W; ∏ σ:E →ₐ[F] W,σ a) := by
  let : Fintype F := Fintype.ofFinite F
  let : Fintype E := Fintype.ofFinite E
  exact Algebra.norm_eq_prod_embeddings F W a
set_option maxHeartbeats 1500000 in
theorem embs_deg : Nat.card E=Nat.card F ^ Module.finrank F E := by
  let : Fintype F := Fintype.ofFinite F
  let : Fintype E := Fintype.ofFinite E
  exact Module.natCard_eq_pow_finrank
end Generic
set_option maxHeartbeats 1500000 in
instance algFintype (P:Over p) : Fintype (P.res →ₐ[ZMod p] Ω p) :=
  embs (ZMod p) P.res (Ω p)
set_option maxHeartbeats 1500000 in
theorem three_embeddings (h2:p≠2) (h3:p≠3) :
    ∃ i j k:Emb p, i≠j ∧ i≠k ∧ j≠k ∧ ev j A + ev k A = -ev i A ∧
      ev j A * ev k A = ev i A^2 ∧ Finset.univ = ({i,j,k}:Finset (Emb p)) := by
  have h2' : (2:Ω p) ≠ 0 := by simpa using char_ne (k:=Ω p) Nat.prime_two h2
  have h3' : (3:Ω p) ≠ 0 := by simpa using char_ne (k:=Ω p) Nat.prime_three h3
  obtain ⟨r,s,t,hr,hs,ht,hrs,hrt,hst,ha,hm⟩ := roots3 h2' h3'
  obtain ⟨i,rfl⟩ := root_at r hr
  obtain ⟨j,rfl⟩ := root_at s hs
  obtain ⟨k,rfl⟩ := root_at t ht
  refine ⟨i,j,k,fun h => hrs (by rw [h]),fun h => hrt (by rw [h]),
    fun h => hst (by rw [h]),ha,hm,?_⟩
  ext m
  have hz : (ev m A-ev i A)*(ev m A-ev j A)*(ev m A-ev k A)=0 := by
    rw [mul_assoc, show (ev m A-ev j A)*(ev m A-ev k A) =
      ev m A^2-ev m A*(ev j A+ev k A)+ev j A*ev k A by ring,ha,hm]
    linear_combination root_cube m-hr
  simp only [mul_eq_zero,sub_eq_zero] at hz
  simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
  rcases hz with (h|h)|h
  · exact Or.inl (root_injective h)
  · exact Or.inr (Or.inl (root_injective h))
  · exact Or.inr (Or.inr (root_injective h))
set_option maxHeartbeats 1500000 in
theorem degree_sum (h2:p≠2) (h3:p≠3) :
    ∑ P : Over p, Module.finrank (ZMod p) P.res = 3 := by
  have h : Fintype.card (Emb p) = 3 := by
    obtain ⟨i,j,k,hij,hik,hjk,_,_,hu⟩ := three_embeddings h2 h3
    rw [←Finset.card_univ,hu]
    simp [hij,hik,hjk]
  rw [show Fintype.card (Emb p) = ∑ P : Over p, Fintype.card (P.res →ₐ[ZMod p] Ω p) from Fintype.card_sigma] at h
  refine Eq.trans (Finset.sum_congr rfl (fun P _ => ?_)) h
  exact (embs_card (ZMod p) P.res (Ω p)).symm
set_option maxHeartbeats 1500000 in
theorem root_prod {F:Type} [Field F] (x y z r s t:F) (hr:r^3=2)
    (ha:s+t= -r) (hm:s*t=r^2) :
    (x+y*r+z*r^2)*(x+y*s+z*s^2)*(x+y*t+z*t^2)=N x y z := by
  have hp : (x+y*s+z*s^2)*(x+y*t+z*t^2)=x^2+x*y*(s+t)+x*z*((s+t)^2-2*(s*t))+
      y^2*(s*t)+y*z*(s+t)*(s*t)+z^2*(s*t)^2 := by ring
  rw [mul_assoc,hp,ha,hm,N]
  linear_combination (y^3 - 3*x*y*z + z^3*(r^3+2))*hr
set_option maxHeartbeats 1500000 in
theorem norm_prod (h2:p≠2) (h3:p≠3) (a : 𝓞 K) :
    ∏ P : Over p, Algebra.norm (ZMod p) (P.mk a) = (Algebra.norm ℤ a:ZMod p) := by
  apply (algebraMap (ZMod p) (Ω p)).injective
  simp only [map_prod,map_intCast]
  have he : (∏ m:Emb p, ev m a) = ∏ P : Over p, ∏ σ : P.res →ₐ[ZMod p] Ω p, σ (P.mk a) :=
    Fintype.prod_sigma (fun m:Emb p => ev m a)
  have he' : (∏ P : Over p, algebraMap (ZMod p) (Ω p) (Algebra.norm (ZMod p) (P.mk a)))
      = ∏ m:Emb p, ev m a := by
    rw [he]
    exact Finset.prod_congr rfl fun P _ => embs_norm (ZMod p) P.res (Ω p) (P.mk a)
  rw [he']
  obtain ⟨i,j,k,hij,hik,hjk,ha,hm,hu⟩ := three_embeddings h2 h3
  rw [hu,Finset.prod_insert (by simp [hij,hik]),Finset.prod_insert (by simp [hjk]),Finset.prod_singleton]
  obtain ⟨x,y,z,rfl⟩ := integralCoordinates a
  rw [norm_z,N,←mul_assoc]
  simp only [map_add,map_mul,map_pow,map_intCast]
  push_cast
  exact root_prod _ _ _ _ _ _ (root_cube i) ha hm
end FctCube10.CubicQR.Tame.Over
end
end
