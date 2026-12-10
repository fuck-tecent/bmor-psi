import Conjectures.Goldbach.FqMonicThreeIrreducibles.FiniteCore
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases



open Polynomial

open Polynomial Finset
namespace FqFiniteCenter
variable {K:Type*} [Field K]

theorem trace_after_taylor (n:ℕ) (b:K) (f:K[X]) (d:f.natDegree=n+1) :
    (taylor b f).coeff n=f.coeff n+f.coeff (n+1)*((n+1:ℕ):K)*b := by
  have z : ∑ j∈Finset.range n, f.coeff j*(b^(j-n)*(j.choose n:K))=0 := by
    apply Finset.sum_eq_zero; intro j hj
    simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj)]
  have e : FqMonicThreeOrbit.affine (n+1) 1 b f=taylor b f := by
    simp [FqMonicThreeOrbit.affine,taylor_apply]
  rw [←e,FqMonicThreeOrbit.affine_coeff _ one_ne_zero,d]
  simp only [one_pow,inv_one,div_one,one_mul,Finset.sum_range_succ,z,Nat.sub_self,pow_zero,
    Nat.choose_self, Nat.cast_one, mul_one,zero_add,Nat.add_sub_cancel_left,pow_one,Nat.choose_succ_self_right]
  ring

def triple (f:K[X]) : Prop :=
  ∃ g h k : K[X],g.Monic ∧ h.Monic ∧ k.Monic ∧ Irreducible g ∧
    Irreducible h ∧ Irreducible k ∧ f=g+h+k

theorem triple_taylor (b:K) (f:K[X]) (hf:triple f) : triple (taylor b f) := by
  obtain ⟨g,h,k,gm,hm,km,gi,hi,ki,rfl⟩ := hf
  have mo (v:K[X]) (m:v.Monic) : (taylor b v).Monic := by
    simpa only [Monic,leadingCoeff_taylor] using m
  have ir (v:K[X]) (i:Irreducible v) : Irreducible (taylor b v) :=
    (MulEquiv.irreducible_iff (taylorEquiv b)).mpr i
  exact ⟨_,_,_,mo _ gm,mo _ hm,mo _ km,ir _ gi,ir _ hi,ir _ ki,by simp⟩

theorem three_of_center (n:ℕ) (hn:((n+1:ℕ):K)≠0)
    (test:∀f:K[X],f.Monic → f.natDegree=n+1 → f.coeff n=0 → triple f)
    (f:K[X]) (m:f.Monic) (d:f.natDegree=n+1) : triple f := by
  let b:= -(f.coeff n)/((n+1:ℕ):K)
  have cf : f.coeff (n+1)=1 := d ▸ m.coeff_natDegree
  have c : (taylor b f).coeff n=0 := by
    rw [trace_after_taylor n b f d,cf,one_mul]
    dsimp only [b]
    field_simp
    ring
  have mt : (taylor b f).Monic := by simpa only [Monic,leadingCoeff_taylor] using m
  have hh := test (taylor b f) mt (by simpa using d) c
  simpa only [taylor_taylor,neg_add_cancel,taylor_zero] using triple_taylor (-b) _ hh

end FqFiniteCenter

namespace FqMonicThreeOrbit

variable {K : Type*} [Field K]

noncomputable def Q5 (A B D t e : K) : K[X] :=
  X^5 + C A*X^4 + C B*X^3 + C D*X^2 + C t*X + C e

noncomputable def Q2 (u v : K) : K[X] := X^2+C u*X+C v

def jetGate (A B D t e : K) : Prop :=
  (∀ x : K, x^5 + A*x^4 + B*x^3 + D*x^2 + t*x + e ≠ 0) ∧
  (∀ u v : K, let s := A - u
               let y := B - u*s - v
               let z := D - u*y - v*s
               t - u*z - v*y ≠ 0 ∨ e - v*z ≠ 0)

theorem q5_monic (A B D t e : K) : (Q5 A B D t e).Monic := by
  unfold Q5
  monicity!

theorem q5_degree (A B D t e : K) : (Q5 A B D t e).natDegree = 5 := by
  unfold Q5
  compute_degree!

theorem q2_monic (u v : K) : (Q2 u v).Monic := by unfold Q2; monicity!

theorem q2_degree (u v : K) : (Q2 u v).natDegree = 2 := by unfold Q2; compute_degree!

theorem q2_irreducible {u v : K} (h : ∀ x : K, x^2 + u*x+v ≠ 0) :
    Irreducible (Q2 u v) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [q2_degree]; decide
  · intro x hx
    exact h x (by simpa [IsRoot,Q2] using hx)

private theorem quadratic_form {p : K[X]} (hm : p.Monic) (hd : p.natDegree=2) :
    p = Q2 (p.coeff 1) (p.coeff 0) := by
  have hc : p.coeff 2=1 := hd ▸ hm.coeff_natDegree
  calc p = _ := p.as_sum_range_C_mul_X_pow
       _ = _ := by rw [hd]; simp [Q2,Finset.sum_range_succ,hc]; ring

private theorem quintic_form {p : K[X]} (hm : p.Monic) (hd : p.natDegree=5) :
    p = Q5 (p.coeff 4) (p.coeff 3) (p.coeff 2) (p.coeff 1) (p.coeff 0) := by
  have hc : p.coeff 5=1 := hd ▸ hm.coeff_natDegree
  calc p = _ := p.as_sum_range_C_mul_X_pow
       _ = _ := by rw [hd]; simp [Q5,Finset.sum_range_succ,hc]; ring

 
theorem q5_irreducible_of_gate {A B D t e : K} (hg : jetGate A B D t e) :
    Irreducible (Q5 A B D t e) := by
  obtain ⟨hg1,hg2⟩ := hg
  have absurdFactor (p h : K[X]) (hm : p.Monic) (hp : p.natDegree = 1 ∨ p.natDegree = 2)
      (ph : p*h = Q5 A B D t e) : False := by
    rcases hp with h1 | h2
    · have px : p = X + C (p.coeff 0) := hm.eq_X_add_C h1
      have he := congrArg (fun f : K[X] => f.eval (-(p.coeff 0))) ph
      rw [px] at he
      simp only [eval_mul, eval_add, eval_X, eval_C] at he
      exact (hg1 (-(p.coeff 0))) (by simpa [Q5] using he.symm)
    · let u := p.coeff 1
      let v := p.coeff 0
      let s := A-u
      let y := B-u*s-v
      let z := D-u*y-v*s
      let r₁ := t-u*z-v*y
      let r₀ := e-v*z
      let g : K[X] := X^3+C s*X^2+C y*X+C z
      have eqn : Q5 A B D t e = p*g + (C r₁*X+C r₀) := by
        have hform : p = Q2 u v := quadratic_form hm h2
        rw [hform]
        dsimp [Q5,Q2,g,s,y,z,r₁,r₀]
        simp only [map_sub,map_mul]
        ring
      have dvdR : p ∣ C r₁*X+C r₀ := by
        refine ⟨h-g, ?_⟩
        calc C r₁*X+C r₀ = Q5 A B D t e - p*g := by rw [eqn]; abel
             _ = p*(h-g) := by rw [← ph, mul_sub]
      have hnon : (C r₁*X+C r₀ : K[X]) ≠ 0 := by
        intro hz
        have hbad : r₁ ≠ 0 ∨ r₀ ≠ 0 := hg2 u v
        rcases hbad with hr | hr
        · apply hr
          simpa [coeff_add, coeff_C_mul_X, coeff_C] using
            (congrArg (fun f : K[X] => f.coeff 1) hz)
        · apply hr
          simpa [coeff_add, coeff_C_mul_X, coeff_C] using
            (congrArg (fun f : K[X] => f.coeff 0) hz)
      have hlo := natDegree_le_of_dvd dvdR hnon
      have hhi : (C r₁*X+C r₀).natDegree ≤ 1 := natDegree_linear_le
      omega
  rw [(q5_monic A B D t e).irreducible_iff_natDegree]
  refine ⟨?_, ?_⟩
  · intro h
    have hn := q5_degree A B D t e
    rw [h,natDegree_one] at hn
    contradiction
  · intro p h hp hh he
    have hd : p.natDegree + h.natDegree = 5 := by rw [← hp.natDegree_mul hh,he,q5_degree]
    by_cases hp0 : p.natDegree=0
    · exact Or.inl hp0
    by_cases hh0 : h.natDegree=0
    · exact Or.inr hh0
    rcases le_total p.natDegree h.natDegree with hph | hhp
    · exact (absurdFactor p h hp (by omega) he).elim
    · exact (absurdFactor h p hh (by omega) ((mul_comm h p).trans he)).elim

 
theorem quintic_of_two_gates
    (HG : ∀ A B D : K, ∃ t e : K, jetGate A B D t e)
    (HP : ∀ T W : K, ∃ u v : K, (∀ x : K, x^2+u*x+v≠0) ∧
      (∀ x : K, x^2+(T-u)*x+(W-v)≠0))
    (f : K[X]) (hm : f.Monic) (hd : f.natDegree = 5) :
    ∃ g h k : K[X], g.Monic ∧ h.Monic ∧ k.Monic ∧
      Irreducible g ∧ Irreducible h ∧ Irreducible k ∧ f=g+h+k := by
  obtain ⟨t,e,hg⟩ := HG (f.coeff 4) (f.coeff 3) (f.coeff 2-2)
  obtain ⟨u,v,hu,hv⟩ := HP (f.coeff 1-t) (f.coeff 0-e)
  refine ⟨_,_,_,q5_monic _ _ _ _ _,q2_monic _ _,q2_monic _ _,
    q5_irreducible_of_gate hg,q2_irreducible hu,q2_irreducible hv,?_⟩
  conv_lhs => rw [quintic_form hm hd]
  simp only [Q5,Q2,map_sub,map_ofNat]
  ring

end FqMonicThreeOrbit



namespace FqMonicThreeOrbit


abbrev K5 := ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def table : Array Nat := #[21,2,1,4,3,12,3,3,1,1,1,7,2,2,6,2,1,6,8,1,11,1,2,1,2,4,13,2,1,3,3,2,7,1,1,7,4,1,1,12,2,3,6,4,7,1,2,1,9,1,3,4,1,11,1,2,2,1,4,8,3,7,9,1,3,9,2,14,3,2,1,9,2,4,2,2,3,14,4,1,3,7,1,3,2,1,2,4,6,8,6,3,2,11,3,4,3,1,2,6,1,2,2,3,12,2,1,4,8,3,8,13,4,4,1,1,8,1,9,2,4,2,6,1,3]
private def choice (a b d : K5) : Nat := table[25*a.val+5*b.val+d.val]?.getD 0
private def ct (a b d : K5) : K5 := ((choice a b d / 5 : ℕ) : K5)
private def ce (a b d : K5) : K5 := ((choice a b d % 5 : ℕ) : K5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem cert5 : ∀ a b d : K5, jetGate a b d (ct a b d) (ce a b d) := by
  unfold jetGate
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem cert2 : ∀ T W : K5, ∃ u v : K5, (∀ x : K5, x^2+u*x+v≠0) ∧
      (∀ x : K5, x^2+(T-u)*x+(W-v)≠0) := by decide

 
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem f5_quintic (f : Polynomial (ZMod 5)) (hm : f.Monic) (hd : f.natDegree=5) :
    ∃ g h k : Polynomial (ZMod 5), g.Monic ∧ h.Monic ∧ k.Monic ∧
      Irreducible g ∧ Irreducible h ∧ Irreducible k ∧ f=g+h+k :=
  quintic_of_two_gates (fun a b d ↦ ⟨_,_,cert5 a b d⟩) cert2 f hm hd

end FqMonicThreeOrbit



namespace FqSmallGate.FS5_6
open Polynomial
abbrev K := ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def loS : Array Nat := #[26,9,9,6,6,17,14,14,11,11,6,18,6,9,17,6,23,6,9,22,11,9,9,6,6,9,22,6,14,6,9,9,6,6,11,6,14,9,9,6,11,23,14,14,11,6,17,6,9,22,6,9,23,6,17,9,14,6,11,6,6,17,9,9,6,11,9,9,6,6,17,14,14,11,11,9,18,6,22,6,6,9,11,6,11,9,9,6,6,18,14,9,9,6,6,18,14,14,11,11,6,9,11,6,22,6,14,9,9,6,9,9,6,6,11,14,14,11,11,22,6,22,6,9,17]
private def loN (w0 w1 w2 : K) : Nat := loS[1*w0.val+5*w1.val+25*w2.val]?.getD 0
private def lo0 (w0 w1 w2 : K) : K := (((loN w0 w1 w2/1) % 5 : Nat) : K)
private def lo1 (w0 w1 w2 : K) : K := (((loN w0 w1 w2/5) % 5 : Nat) : K)
private def lo2 (w0 w1 w2 : K) : K := (((loN w0 w1 w2/25) % 5 : Nat) : K)
private def hiS : Array Nat := #[7,1,3,3,1,2,1,2,2,1,3,4,2,2,4,2,3,1,1,3,3,2,4,4,2]
private def hiN (h0 h1 h2 : K) : Nat := hiS[1*h0.val+5*h1.val+25*h2.val]?.getD 0
private def hi0 (h0 h1 h2 : K) : K := (((hiN h0 h1 h2/1) % 5 : Nat) : K)
private def hi1 (h0 h1 h2 : K) : K := (((hiN h0 h1 h2/5) % 5 : Nat) : K)
private def hi2 (h0 h1 h2 : K) : K := (((hiN h0 h1 h2/25) % 5 : Nat) : K)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hiC0 : ∀ h0 h1 : K, Gate6 (hi0 h0 h1 0) (hi1 h0 h1 0) (hi2 h0 h1 0) h0 h1 0 := by unfold Gate6; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem loC : ∀ w0 w1 w2 : K, Gate3 (lo0 w0 w1 w2) (lo1 w0 w1 w2) (lo2 w0 w1 w2) ∧ Gate3 (w0-(lo0 w0 w1 w2)) (w1-(lo1 w0 w1 w2)) (w2-(lo2 w0 w1 w2)) := by unfold Gate3; decide
 
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem centered (f : K[X]) (hm : f.Monic) (hd : f.natDegree=6) (hc:f.coeff 5=0) :
    ∃ g h k : K[X], g.Monic ∧ h.Monic ∧ k.Monic ∧ Irreducible g ∧ Irreducible h ∧
      Irreducible k ∧ f=g+h+k := by
  let a0 := hi0 (f.coeff 3-2) (f.coeff 4) (f.coeff 5)
  let a1 := hi1 (f.coeff 3-2) (f.coeff 4) (f.coeff 5)
  let a2 := hi2 (f.coeff 3-2) (f.coeff 4) (f.coeff 5)
  have hg : Gate6 a0 a1 a2 (f.coeff 3-2) (f.coeff 4) (f.coeff 5) := by
    simpa only [a0,a1,a2,hc] using hiC0 (f.coeff 3-2) (f.coeff 4)
  let w0 := f.coeff 0-a0
  let w1 := f.coeff 1-a1
  let w2 := f.coeff 2-a2
  let b0 := lo0 w0 w1 w2
  let b1 := lo1 w0 w1 w2
  let b2 := lo2 w0 w1 w2
  have hj : Gate3 b0 b1 b2 ∧ Gate3 (w0-b0) (w1-b1) (w2-b2) := loC w0 w1 w2
  refine ⟨_,_,_,monic6 _ _ _ _ _ _,monic3 _ _ _,monic3 _ _ _, irr6 hg,irr3 hj.1,irr3 hj.2,?_⟩
  conv_lhs => rw [form6 hm hd]
  simp only [P6,P3,w0,w1,w2,map_sub,map_ofNat]
  ring

theorem exact_three (f : K[X]) (hm:f.Monic) (hd:f.natDegree=6) :
    ∃ g h k : K[X], g.Monic ∧ h.Monic ∧ k.Monic ∧ Irreducible g ∧ Irreducible h ∧
      Irreducible k ∧ f=g+h+k :=
  FqFiniteCenter.three_of_center 5 (by decide) centered f hm hd
end FqSmallGate.FS5_6



namespace FqSmallGate.FS7_6
open Polynomial
abbrev K := ZMod 7
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def loS : Array Nat := #[2,3,4,5,2,2,2,23,2,3,2,3,4,5,8,2,3,2,3,4,5,2,3,4,5,2,3,4,15,2,3,2,3,4,5,2,3,4,5,2,3,4,2,3,4,5,2,3,4,4,5,13,2,3,2,3,2,3,4,5,2,3,4,3,2,3,4,5,23,2,2,3,4,2,3,4,5,4,2,3,4,5,2,3,3,4,5,2,2,2,2,2,3,4,5,8,2,3,4,5,8,2,3,2,3,3,2,3,4,5,15,2,4,2,3,4,5,2,3,2,3,4,5,8,2,3,2,3,4,5,2,3,4,2,3,4,2,3,4,5,3,4,5,2,2,2,2,3,2,3,4,5,13,2,3,4,5,2,3,4,2,2,3,4,5,2,3,4,2,2,3,4,5,2,2,4,5,13,2,3,2,3,3,4,5,20,2,3,2,5,2,3,4,2,3,4,4,5,8,2,3,2,3,4,2,3,4,5,2,3,2,3,4,5,2,3,4,3,4,5,2,2,2,2,3,2,3,4,5,8,2,2,3,4,5,15,2,3,2,3,4,2,3,4,5,3,2,3,4,5,8,2,4,5,20,2,3,2,3,3,4,5,2,3,4,2,3,4,5,13,2,3,2,2,3,4,5,2,3,4,5,2,3,4,2,3,4,2,2,3,4,5,2,2,3,2,3,4,5,8,2,2,3,4,5,2,3,4,4,5,26,2,3,2,3,5,2,3,4,2,3,4,3,4,5,2,3,4,2,2,2,3,4,5,2,2,3,4,5,13,2,3,2]
private def loN (w0 w1 w2 : K) : Nat := loS[1*w0.val+7*w1.val+49*w2.val]?.getD 0
private def lo0 (w0 w1 w2 : K) : K := (((loN w0 w1 w2/1) % 7 : Nat) : K)
private def lo1 (w0 w1 w2 : K) : K := (((loN w0 w1 w2/7) % 7 : Nat) : K)
private def lo2 (w0 w1 w2 : K) : K := (((loN w0 w1 w2/49) % 7 : Nat) : K)
private def hiS : Array Nat := #[2,3,2,5,5,2,3,1,2,11,10,13,8,2,1,2,9,17,12,15,2,4,18,4,2,2,4,9,1,2,11,27,19,25,2,4,11,4,2,2,4,13,4,10,4,2,2,4,11]
private def hiN (h0 h1 h2 : K) : Nat := hiS[1*h0.val+7*h1.val+49*h2.val]?.getD 0
private def hi0 (h0 h1 h2 : K) : K := (((hiN h0 h1 h2/1) % 7 : Nat) : K)
private def hi1 (h0 h1 h2 : K) : K := (((hiN h0 h1 h2/7) % 7 : Nat) : K)
private def hi2 (h0 h1 h2 : K) : K := (((hiN h0 h1 h2/49) % 7 : Nat) : K)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hiC0 : ∀ h0 h1 : K, Gate6 (hi0 h0 h1 0) (hi1 h0 h1 0) (hi2 h0 h1 0) h0 h1 0 := by unfold Gate6; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem loC : ∀ w0 w1 w2 : K, Gate3 (lo0 w0 w1 w2) (lo1 w0 w1 w2) (lo2 w0 w1 w2) ∧ Gate3 (w0-(lo0 w0 w1 w2)) (w1-(lo1 w0 w1 w2)) (w2-(lo2 w0 w1 w2)) := by unfold Gate3; decide
 
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem centered (f : K[X]) (hm : f.Monic) (hd : f.natDegree=6) (hc:f.coeff 5=0) :
    ∃ g h k : K[X], g.Monic ∧ h.Monic ∧ k.Monic ∧ Irreducible g ∧ Irreducible h ∧
      Irreducible k ∧ f=g+h+k := by
  let a0 := hi0 (f.coeff 3-2) (f.coeff 4) (f.coeff 5)
  let a1 := hi1 (f.coeff 3-2) (f.coeff 4) (f.coeff 5)
  let a2 := hi2 (f.coeff 3-2) (f.coeff 4) (f.coeff 5)
  have hg : Gate6 a0 a1 a2 (f.coeff 3-2) (f.coeff 4) (f.coeff 5) := by
    simpa only [a0,a1,a2,hc] using hiC0 (f.coeff 3-2) (f.coeff 4)
  let w0 := f.coeff 0-a0
  let w1 := f.coeff 1-a1
  let w2 := f.coeff 2-a2
  let b0 := lo0 w0 w1 w2
  let b1 := lo1 w0 w1 w2
  let b2 := lo2 w0 w1 w2
  have hj : Gate3 b0 b1 b2 ∧ Gate3 (w0-b0) (w1-b1) (w2-b2) := loC w0 w1 w2
  refine ⟨_,_,_,monic6 _ _ _ _ _ _,monic3 _ _ _,monic3 _ _ _, irr6 hg,irr3 hj.1,irr3 hj.2,?_⟩
  conv_lhs => rw [form6 hm hd]
  simp only [P6,P3,w0,w1,w2,map_sub,map_ofNat]
  ring

theorem exact_three (f : K[X]) (hm:f.Monic) (hd:f.natDegree=6) :
    ∃ g h k : K[X], g.Monic ∧ h.Monic ∧ k.Monic ∧ Irreducible g ∧ Irreducible h ∧
      Irreducible k ∧ f=g+h+k :=
  FqFiniteCenter.three_of_center 5 (by decide) centered f hm hd
end FqSmallGate.FS7_6



namespace FqSmallGate
 
theorem six_small (q : ℕ) [Fact q.Prime] (hq : q=5 ∨ q=7)
    (f : Polynomial (ZMod q)) (hm : f.Monic) (hn : f.natDegree=6) :
    ∃ g h k : Polynomial (ZMod q), g.Monic ∧ h.Monic ∧ k.Monic ∧
      Irreducible g ∧ Irreducible h ∧ Irreducible k ∧ f=g+h+k := by
  rcases hq with rfl|rfl
  · exact FS5_6.exact_three f hm hn
  · exact FS7_6.exact_three f hm hn
end FqSmallGate

