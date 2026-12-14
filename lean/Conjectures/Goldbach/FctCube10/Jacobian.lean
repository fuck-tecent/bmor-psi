import Conjectures.Goldbach.FctCube10.Split
import Conjectures.Goldbach.FctCube10.CleanSignedImage
import Conjectures.Goldbach.FctCube10.CleanNormSquare
import Conjectures.Goldbach.FctCube10.CleanLocalSelmer
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.NumberTheory.Padics.RingHoms
import Conjectures.Goldbach.FctCube10.Cubic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Ideal.Int

section
-- C10EvenJac
open Polynomial Module
namespace FctCube10.PureCubic.Five
set_option maxHeartbeats 1500000 in
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
noncomputable section
set_option maxHeartbeats 1500000 in
def c (s : ℤ) : K := 12/eps s
set_option maxHeartbeats 1500000 in
def b (s : ℤ) : K := 3*(c s)^4*(eps s)^2
set_option maxHeartbeats 1500000 in
def f (s : ℤ) : K[X] := X^5 - C (b s)
set_option maxHeartbeats 1500000 in
theorem c_ne (s : ℤ) : c s ≠ 0 := div_ne_zero (by norm_num) (eps_ne s)
set_option maxHeartbeats 1500000 in
theorem b_ne (s : ℤ) : b s ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (c_ne s))) (pow_ne_zero _ (eps_ne s))
set_option maxHeartbeats 1500000 in
theorem degree_f (s : ℤ) : (f s).natDegree=5 := natDegree_X_pow_sub_C (b s)
set_option maxHeartbeats 1500000 in
instance odd_f (s : ℤ) : Fact (Odd (f s).natDegree) := ⟨by rw [degree_f];decide⟩
set_option maxHeartbeats 1500000 in
instance sqfree_f (s : ℤ) : Fact (Squarefree (f s)) :=
  ⟨(separable_X_pow_sub_C (n:=5) (b s) (by norm_num) (b_ne s)).squarefree⟩
set_option maxHeartbeats 1500000 in
theorem on_model {s : ℤ} {x y : K} (h : IsTwist s x y) :
    ((c s)^2*y)^2=(f s).eval (c s*x) := by
  unfold IsTwist at h
  rw [f,eval_sub,eval_pow,eval_X,eval_C,b,mul_pow,h,c]
  field_simp [eps_ne s]
  ring
end
end FctCube10.PureCubic.Five
end
section
-- C10EvenIrr
open NumberField Polynomial
open scoped nonZeroDivisors
namespace FctCube10.PureCubic.Five
noncomputable section
set_option maxHeartbeats 1600000 in
theorem b_eq_eps (s : ℤ) : b s = 62208*(eps (-s))^2 := by
  have hh : eps (-s) = (eps s)⁻¹ := by
    apply mul_right_cancel₀ (eps_ne s)
    rw [←eps_add,neg_add_cancel,eps_zero,inv_mul_cancel₀ (eps_ne s)]
  rw [hh,b,c]
  field_simp [eps_ne s]
  ring
set_option maxHeartbeats 1600000 in
def bZ (s : ℤ) : 𝓞 K := 62208*((E^(-s) : (𝓞 K)ˣ) : 𝓞 K)^2
set_option maxHeartbeats 1600000 in
theorem bZ_map (s : ℤ) : algebraMap (𝓞 K) K (bZ s) = b s := by
  rw [b_eq_eps,bZ,map_mul,map_pow,map_ofNat];rfl
set_option maxHeartbeats 1600000 in
theorem norm_eps_sq (s : ℤ) : (Algebra.norm ℚ (eps s))^2 = 1 := by
  let u := E^s
  have hh := u.isUnit.map (Algebra.norm ℤ)
  have he : (Algebra.norm ℤ (u : 𝓞 K))^2=1 := by
    rcases Int.isUnit_iff.mp hh with h|h <;> rw [h] <;> norm_num
  change (Algebra.norm ℚ (algebraMap (𝓞 K) K (u:𝓞 K)))^2=1
  rw [Algebra.norm_localization (Rₘ:=ℚ) (Sₘ:=K) ℤ (nonZeroDivisors ℤ),←map_pow,he,map_one]
set_option maxHeartbeats 1600000 in
theorem norm_b (s : ℤ) : Algebra.norm ℚ (b s) = (62208:ℚ)^3 := by
  rw [b_eq_eps,map_mul,map_pow,norm_eps_sq,mul_one]
  simpa [PureCubic.degree] using Algebra.norm_natCast (R:=ℚ) (S:=K) 62208
set_option maxHeartbeats 1600000 in
theorem irreducible_f (s : ℤ) : Irreducible (f s) := by
  apply irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 5)
  intro x h
  have he := congrArg (Algebra.norm ℚ) h
  rw [map_pow,norm_b] at he
  have hv := congrArg (padicValRat 2) he
  have h8 : padicValRat 2 (62208:ℚ) = 8 := by
    have hm : multiplicity 2 (62208:ℕ)=8 :=
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
    simpa using (padicValRat.of_nat (p:=2) (n:=62208)).trans (congrArg Nat.cast hm)
  rw [padicValRat.pow,padicValRat.pow,h8] at hv
  norm_num at hv
  omega
set_option maxHeartbeats 1600000 in
instance irr_f (s : ℤ) : Fact (Irreducible (f s)) := ⟨irreducible_f s⟩
set_option maxHeartbeats 1600000 in
theorem finrank_ext (s : ℤ) : Module.finrank K (AdjoinRoot (f s))=5 := by
  rw [(AdjoinRoot.powerBasis (irreducible_f s).ne_zero).finrank]
  exact degree_f s
end
end FctCube10.PureCubic.Five
end
section
-- C10EvenSupport
open NumberField Polynomial IsDedekindDomain
open IsDedekindDomain.HeightOneSpectrum
namespace FctCube10.PureCubic.Five
noncomputable section
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def S235 : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | (2 : 𝓞 K) ∈ v.asIdeal ∨ (3 : 𝓞 K) ∈ v.asIdeal ∨ (5 : 𝓞 K) ∈ v.asIdeal}
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem bad_bZ (s : ℤ) (v : HeightOneSpectrum (𝓞 K)) (hv : bZ s ∈ v.asIdeal) :
    2 ∈ v.asIdeal ∨ 3 ∈ v.asIdeal := by
  rw [bZ,show (62208:𝓞 K) = 2^8*3^5 by norm_num] at hv
  rcases v.isPrime.mem_or_mem hv with hx|hx
  · rcases v.isPrime.mem_or_mem hx with h|h
    · exact .inl (v.isPrime.mem_of_pow_mem 8 h)
    · exact .inr (v.isPrime.mem_of_pow_mem 5 h)
  · exact (v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx ((E^(-s)).isUnit.pow 2))).elim
variable {L : Type} [Field L] [NumberField L] [Algebra K L] {s : ℤ}
  (e : AdjoinRoot (f s) ≃ₐ[K] L)
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def τ : Units.ModPow (AdjoinRoot (f s)) 2 ≃* Units.ModPow L 2 :=
  Units.ModPow.congr e.toMulEquiv 2
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
abbrev ImageElt (s : ℤ) := SignedImage.Member (f s)
abbrev μ : ImageElt s →* Units.ModPow L 2 := SignedImage.transport e
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem norm_μ : (μ e).range ≤ (Units.ModPow.map (Algebra.norm K : L →* K) 2).ker := by
  apply SignedImage.transport_le
  intro U V w hm hd hv hw
  rw [MonoidHom.mem_ker,Units.ModPow.map_mk,Units.ModPow.mk_eq_one_iff_isSquare]
  change IsSquare (Algebra.norm K (w : L))
  have h := Clean.norm_signed_mk_isSquare
    (show (f s).Monic from monic_X_pow_sub_C (b s) (n:=5) (by decide))
    (degree_f s) hm hd hv
  rw [hw,← map_one e,← map_neg e,← map_pow e,← map_mul e,Algebra.norm_eq_of_algEquiv]
  exact h
end
end FctCube10.PureCubic.Five
end
section
-- C10EvenRamification
open NumberField Module IsDedekindDomain
open IsDedekindDomain.HeightOneSpectrum
namespace FctCube10.Ramification
noncomputable section
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxSize 2048 in
theorem fibre {R S : Type} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S] [Algebra R S]
    [Module.IsTorsionFree R S] [Module.Finite R S] [Module.Flat R S]
    (w : HeightOneSpectrum S) :
    w.asIdeal.ramificationIdx R ≤ finrank R S ∧
    (finrank R S ≤ w.asIdeal.ramificationIdx R →
      primesAbove R S {w.under R} = {w} ∧ w.asIdeal.inertiaDeg R = 1) := by
  classical
  let v := w.under R
  let T := v.asIdeal.primesOver S
  let W : T := ⟨w.asIdeal, w.isPrime, inferInstance⟩
  let g (q : T) := q.val.ramificationIdx R * q.val.inertiaDeg R
  have hs : ∑ q : T, g q = finrank R S := Ideal.sum_ramification_inertia_eq_finrank v.asIdeal S
  have he : 0 < w.asIdeal.ramificationIdx R := w.asIdeal.ramificationIdx_pos R
  have hi : 0 < w.asIdeal.inertiaDeg R := w.asIdeal.inertiaDeg_pos R
  have h1 : w.asIdeal.ramificationIdx R ≤ g W := Nat.le_mul_of_pos_right _ hi
  have h2 : g W ≤ finrank R S := by
    rw [← hs]
    exact Finset.single_le_sum (f:=g) (fun _ _ => Nat.zero_le _) (Finset.mem_univ W)
  refine ⟨h1.trans h2, fun h => ⟨?_,?_⟩⟩
  · ext z
    rw [mem_primesAbove_singleton_iff,Set.mem_singleton_iff]
    refine ⟨fun hz => ?_,fun hz => by rw [hz]⟩
    have hl : z.asIdeal.LiesOver v.asIdeal := by
      change z.asIdeal.LiesOver (w.under R).asIdeal
      rw [← hz]
      infer_instance
    let Z : T := ⟨z.asIdeal,z.isPrime,hl⟩
    by_contra hne
    have hzw : Z ≠ W := fun h' => hne (HeightOneSpectrum.ext (congrArg Subtype.val h'))
    have ht : g W + g Z ≤ finrank R S := by
      rw [← hs,← Finset.add_sum_erase _ _ (Finset.mem_univ W)]
      exact Nat.add_le_add_left (Finset.single_le_sum (f:=g) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hzw,Finset.mem_univ Z⟩)) _
    have hz' : 0 < g Z := Nat.mul_pos (z.asIdeal.ramificationIdx_pos R) (z.asIdeal.inertiaDeg_pos R)
    omega
  · have hm : w.asIdeal.ramificationIdx R * w.asIdeal.inertiaDeg R ≤
        w.asIdeal.ramificationIdx R * 1 := by rw [mul_one]; exact h2.trans h
    exact le_antisymm ((Nat.mul_le_mul_left_iff he).mp hm) hi
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxSize 2048 in
theorem prime_divisor {B : Type} [CommRing B] [IsDedekindDomain B] [CharZero B]
    (w : HeightOneSpectrum B) (p : ℕ) [Fact (Nat.Prime p)] (hw : (p:B) ∈ w.asIdeal)
    (y u : B) (hy : y^p=(p:B)*u) (hu : u ∉ w.asIdeal) :
    p ∣ w.asIdeal.ramificationIdx ℤ := by
  have hn : (p:B) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  have hu0 : u ≠ 0 := fun h => hu (h.symm ▸ w.asIdeal.zero_mem)
  let P : Ideal ℤ := Ideal.span {(p:ℤ)}
  have hl : w.asIdeal.LiesOver P := by
    rw [Ideal.liesOver_iff]
    refine Ideal.IsMaximal.eq_of_le (Int.ideal_span_isMaximal_of_prime p) Ideal.IsPrime.ne_top' ?_
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (show algebraMap ℤ B (p:ℤ) ∈ w.asIdeal by simpa using hw))
  have hm : P.map (algebraMap ℤ B) = Ideal.span {(p:B)} := by simp [P,Ideal.map_span]
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity P w.asIdeal
    (by rw [hm];simpa using hn),hm]
  have he : Ideal.span {(p:B)} * Ideal.span {u} = (Ideal.span {y})^p := by
    rw [Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_pow,hy]
  have hh := congrArg (multiplicity w.asIdeal) he
  have hd : ¬w.asIdeal ∣ Ideal.span {u} :=
    fun h => hu (Ideal.dvd_iff_le.mp h (Ideal.subset_span (Set.mem_singleton _)))
  have hne : Ideal.span {(p:B)} * Ideal.span {u} ≠ 0 := by
    rw [Ideal.span_singleton_mul_span_singleton]
    simpa using mul_ne_zero hn hu0
  rw [multiplicity_mul w.prime (FiniteMultiplicity.of_prime_left w.prime hne),
      multiplicity_eq_zero_of_not_dvd hd,add_zero,multiplicity_pow w.prime] at hh
  exact ⟨_,hh⟩
end
end FctCube10.Ramification
end
section
-- C10S2Five
open NumberField Module IsDedekindDomain
open IsDedekindDomain.HeightOneSpectrum
open FctCube10.PureCubic FctCube10.PureCubic.Five
namespace FctCube10.Ramification
noncomputable section
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem shifted {B : Type} [CommRing B] [IsDedekindDomain B] [CharZero B]
    (w : HeightOneSpectrum B) (hw : (5:B) ∈ w.asIdeal)
    {y T c : B} (hy : y^5=T) (h : T - T^25 = 5*c) (hc : c ∉ w.asIdeal) :
    5 ∣ w.asIdeal.ramificationIdx ℤ := by
  let b := T^5
  let d := y-b
  let e := y*b*(y^2-y*b+b^2)
  have hb : b^5=T^25 := by unfold b;rw [←pow_mul]
  have hd : d^5 = 5*(c-d*e) := by
    unfold d e
    linear_combination hy - hb + h
  have hm : d ∈ w.asIdeal :=
    w.isPrime.mem_of_pow_mem 5 (hd.symm ▸ w.asIdeal.mul_mem_right (c-d*e) hw)
  refine prime_divisor w 5 hw d (c-d*e) hd ?_
  intro h'
  exact hc (by simpa using w.asIdeal.add_mem h' (w.asIdeal.mul_mem_right e hm))
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem five_fibre {L : Type} [Field L] [NumberField L] [Algebra K L]
    (hL : finrank K L = 5) (w : HeightOneSpectrum (𝓞 L))
    (hw : 5 ∣ w.asIdeal.ramificationIdx ℤ) :
    primesAbove (𝓞 K) (𝓞 L) {w.under (𝓞 K)} = {w} ∧ w.asIdeal.inertiaDeg (𝓞 K) = 1 := by
  let v := w.under (𝓞 K)
  have hle := (fibre (R:=ℤ) v).1
  rw [RingOfIntegers.rank,PureCubic.degree] at hle
  have hn : ¬5 ∣ v.asIdeal.ramificationIdx ℤ := fun h =>
    (by have := Nat.le_of_dvd (v.asIdeal.ramificationIdx_pos ℤ) h; omega)
  rw [Ideal.ramificationIdx_tower (R:=ℤ) v.asIdeal w.asIdeal] at hw
  have hr := ((by decide : Nat.Prime 5).dvd_mul.mp hw).resolve_left hn
  apply (fibre (R:=𝓞 K) w).2
  rw [← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L,hL]
  exact Nat.le_of_dvd (w.asIdeal.ramificationIdx_pos (𝓞 K)) hr
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem t_certificate {B : Type} [CommRing B] (T : B) (h : T^3+6*T^2+6*T+2=0) :
    ∃ c d e : B, T-T^25 = 5*c ∧ c*d+5*e=1 := by
  refine ⟨1498340478796800*T^2 + 1727103953792973*T + 618213705345024,
    -2*T^2-T+1, 12330065859039549*T^2 + 14212594398287595*T + 5087372202602537, ?_, ?_⟩
  · linear_combination (-T^22 + 6*T^21 - 30*T^20 + 146*T^19 - 708*T^18 + 3432*T^17 -
      16636*T^16 + 80640*T^15 - 390888*T^14 + 1894760*T^13 - 9184512*T^12 +
      44520288*T^11 - 215804176*T^10 + 1046072352*T^9 - 5070649632*T^8 +
      24579072032*T^7 - 119142679104*T^6 + 577522941696*T^5 - 2799439719616*T^4 +
      13569786025728*T^3 - 65777123720064*T^2 + 318842905605248*T - 1545534263362560)*h
  · linear_combination (13027537359178854 - 2996680957593600*T)*h
end
end FctCube10.Ramification
end
section
-- C10EvenEndpoint
open Polynomial Module
namespace FctCube10.PureCubic.Five
set_option maxHeartbeats 1600000 in
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
noncomputable section
set_option maxHeartbeats 1600000 in
def Proj (s u v : ℤ) (x y : K) : Prop :=
  IsCoprime u v ∧ IsTwist s x y ∧ y*((u:K)-v*a)=3*eps s*(u+v*a)
end
end FctCube10.PureCubic.Five
end
section
-- C10EvenChart
open Polynomial
namespace FctCube10.PureCubic.Five.Mum
noncomputable section
def r₀ (s:ℤ) (a b c d : K) :=
  a^3*b-2*a*b^2-Five.b s-c^2+b*d^2
def r₁ (_s:ℤ) (a b c d : K) :=
  a^4-3*a^2*b+b^2-2*c*d+a*d^2
theorem remainder_identity (s:ℤ) (a b c d : K) :
    X^5-C (Five.b s)-(C c+C d*X)^2 =
    (X^2+C a*X+C b)*(X^3-C a*X^2+(C a^2-C b)*X+(2*C a*C b-C a^3)-C (d^2)) +
      (C (r₀ s a b c d)+C (r₁ s a b c d)*X) := by
  simp [r₀,r₁,map_ofNat]
  ring
def U (a b : K) : K[X] := X^2 + C a * X + C b
def V (c d : K) : K[X] := C c + C d * X
theorem monic_U (a b : K) : (U a b).Monic := by
  rw [U,add_assoc]
  exact monic_X_pow_add degree_linear_lt
theorem natDegree_U (a b : K) : (U a b).natDegree = 2 := by
  simpa [U] using natDegree_quadratic (b:=a) (c:=b) (one_ne_zero : (1:K) ≠ 0)
theorem lt_U (a b c d : K) : (V c d).degree < (U a b).degree := by
  apply degree_lt_degree
  rw [natDegree_U,V,add_comm]
  exact Nat.lt_succ_of_le natDegree_linear_le
theorem U_injective {a b a' b' : K} (h : U a b = U a' b') : a=a' ∧ b=b' := by
  constructor
  · simpa [U,coeff_X_pow] using congrArg (fun P : K[X] => P.coeff 1) h
  · simpa [U,coeff_X_pow] using congrArg (fun P : K[X] => P.coeff 0) h
theorem V_injective {c d c' d' : K} (h : V c d = V c' d') : c=c' ∧ d=d' := by
  constructor
  · simpa [V] using congrArg (fun P : K[X] => P.coeff 0) h
  · simpa [V] using congrArg (fun P : K[X] => P.coeff 1) h
variable (s:ℤ)
theorem dvd_U (a b c d : K) :
    U a b ∣ (V c d)^2 - f s ↔ r₀ s a b c d=0 ∧ r₁ s a b c d=0 := by
  rw [← dvd_neg,neg_sub,V,f,remainder_identity s a b c d, ← U]
  rw [dvd_add_right (dvd_mul_right (U a b) _)]
  constructor
  · intro h
    have h0 : V (r₀ s a b c d) (r₁ s a b c d) = 0 := by
      by_contra hne
      exact (lt_U a b _ _).not_ge (degree_le_of_dvd h hne)
    exact V_injective (c':=0) (d':=0) (by simpa [V] using h0)
  · rintro ⟨h0,h1⟩
    simp [h0,h1]
theorem dvd_X (x y : K) : X-C x ∣ (C y)^2-f s ↔ y^2=x^5-Five.b s := by
  simp [dvd_iff_isRoot, IsRoot,f,sub_eq_zero]
end
end FctCube10.PureCubic.Five.Mum
end
