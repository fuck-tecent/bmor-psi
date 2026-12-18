import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.KSmall

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

noncomputable section
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

variable {x : M}
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem vg2 : R2.V p₀ 1 := R2.vt
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem twoG : R2.G 2 1 := by
  have h := ((vg2.g.mul_reg (regq _)).mul_reg (regr _)).div_u (unitf _)
  rwa [two,mul_div_cancel_right₀ _ fne] at h

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma minusOne2 : R2.Cong 1 (-1) 1 := by
  rw [Place.Cong, show (-1:M)-1= -2 by ring];exact twoG.neg
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma minus2 (h : R2.Reg x) : R2.Cong 1 (-x) x := by simpa using minusOne2.right h
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma θ2c : R2.Cong 1 θ 1 := vg2.g
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma ρ2c : R2.Cong 1 ρ 1 := by
  have h : R2.G ((ρ-1)*(ρ-1)) 1 := by
    rw [show (ρ-1)*(ρ-1)= -(θ-1)-2*ρ by unfold θ;ring]
    exact θ2c.g.neg.sub (twoG.mul_reg (regρ _))
  have e := (regρ R2).sub R2.r1
  exact (Place.product h e e).elim id id
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma w2c : R2.Cong 1 w 1 := ρ2c.cube_plus (by decide) 3
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma q2c : R2.Cong 1 π₁ ζ := by
  rw [Place.Cong,show π₁-ζ=ρ-1+2 by unfold π₁;ring]
  exact ρ2c.g.add twoG
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma e2c : R2.Cong 1 ε ζ := by
  rw [Place.Cong,show ε-ζ=θ-1+(ρ-1)+2 by unfold ε;ring]
  exact (θ2c.g.add ρ2c.g).add twoG
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma r2c : R2.Cong 1 π₂ (ζ^2) := by
  simpa only [barπ₁,barζsq] using q2c.bar st2
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma q2u : R2.U π₁ := q2c.unit (unitζ _) (by decide)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma r2u : R2.U π₂ := by rw [←barπ₁];exact q2u.bar st2
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma H2c : R2.Cong 1 H ζ := by
  have h := (q2c.pow (regq _) (regζ _) 2).mul r2c ((regζ _).pow _) (regr _)
  rw [show ζ^2*ζ^2=ζ by rw [show ζ^2*ζ^2=ζ^3*ζ by ring,ζ3,one_mul]] at h
  exact h.neg.trans (minus2 (regζ R2))
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Hu2 : R2.U H := H2c.unit (unitζ _) (by decide)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma vtwo2 : R2.V 2 1 := by
  have h := ((vg2.mulU q2u).mulU r2u).divU (unitf _)
  rwa [two,mul_div_cancel_right₀ _ fne] at h
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma uthree2 : R2.U 3 := by
  rw [show (3:M)=1+2 by ring]
  exact R2.u1.addG twoG (by decide)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma zeta_not_one : ¬R2.Cong 1 ζ 1 := by
  intro e
  have h : R2.Cong 1 (ζ^2+ζ+1) (1+1+1) :=
    ((e.cube_plus (by decide) 2).add e).add (.refl ..)
  rw [ζ2,show (1:M)+1+1=3 by ring] at h
  apply uthree2.not_g;simpa using h.symm.g
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma zeta_sq_not_one : ¬R2.Cong 1 (ζ^2) 1 := by
  intro h
  apply zeta_not_one
  have k := h.bar st2
  rw [←barζsq,invol,map_one] at k
  exact k

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma zeta_sep (i j : Fin 3) (h : R2.Cong 1 (ζ^i.val) (ζ^j.val)) : i=j :=
  Place.Cong.separate zeta_not_one zeta_sq_not_one (unitζ R2) i j h

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem res2 (h : R2.U x) : ∃ i : Fin 3, R2.Cong 1 x (ζ^i.val) := by
  have g := (cube2 h).g
  rw [show x^3-1=(x-1)*((x-ζ)*(x-ζ^2)) by
    linear_combination (x-1)*x*ζ2 - (x-1)*ζ3] at g
  have u := h.reg
  have v := u.sub (regζ R2)
  have z := u.sub ((regζ R2).pow 2)
  rcases Place.product g (u.sub R2.r1) (v.mul z) with e|e
  · exact ⟨0,by simpa [Place.Cong] using e⟩
  rcases Place.product e v z with g|g
  · exact ⟨1,by simpa [Place.Cong] using g⟩
  · exact ⟨2,g⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma fixed2 (h : R2.U x) (e : bar x=x) : R2.Cong 1 x 1 := by
  obtain ⟨i,g⟩ := res2 h
  have f := g.bar st2
  rw [e,map_pow,barζsq] at f
  have l := g.symm.trans f
  fin_cases i
  · simpa using g
  · change R2.Cong 1 (ζ^1) ((ζ^2)^1) at l
    rw [pow_one,pow_one] at l
    exact (by have := zeta_sep 1 2 (by simpa using l);contradiction)
  · change R2.Cong 1 (ζ^2) ((ζ^2)^2) at l
    rw [show (ζ^2)^2=ζ^1 by
      rw [show (ζ^2)^2=ζ^3*ζ by ring,ζ3];ring] at l
    exact (by have := zeta_sep 2 1 l;contradiction)
end Next672.K6
noncomputable section
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
abbrev Trio := Fin 3 × Fin 3 × Fin 3
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def combos (x y z : M) (t : Trio) := x^t.1.val*y^t.2.1.val*z^t.2.2.val
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def combo := combos ζ ε f

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma normpart (i j k : ℕ) : ζ^i*ε^j*f^k*bar (ζ^i*ε^j*f^k)=(f^k)^2 := by
  simp only [map_mul,map_pow,barf]
  calc
    _ = (ζ*bar ζ)^i * (ε*bar ε)^j * (f^k)^2 := by simp only [mul_pow];ring
    _ = _ := by rw [normζ,norm_eps,one_pow,one_pow,one_mul,one_mul]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma eqF (i j : Fin 3) (h : Cb (f^i.val) (f^j.val)) : i=j := by
  have a : R3.Cong 4 f 1 := f3v.g
  have g := (a.cube_plus (by decide) i.val).trans (a.cube_plus (by decide) j.val).symm
  exact separate3 f3v (by decide) (by decide : (4:ℤ)<6) i j
    (h.same6 ((unitf _).pow _) ((unitf _).pow _) (by simp) (by simp) (g.mono (by decide)))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma eqE (i j k l : Fin 3) (h : Cb (ζ^i.val*ε^j.val) (ζ^k.val*ε^l.val)) : j=l := by
  have a := (ζ3c.mono (by decide : (1:ℤ)≤3))
  have b : R3.Cong 1 ε 1 := ε3v.g
  have c : ∀ i j, R3.Cong 1 (ζ^i*ε^j) 1 :=
    fun i j => (a.cube_plus (by decide) i).mul_one (b.cube_plus (by decide) j) (by decide)
  have d (i j : ℕ) : R3.U (ζ^i*ε^j) := (c i j).unit R3.u1 (by decide)
  have e := h.same2 (d _ _) (d _ _) ((c _ _).trans (c _ _).symm)
  have t (i j : ℕ) : R3.Cong 2 (ζ^i*ε^j) (ε^j) := by
    simpa using ((ζ3c.cube_plus (by decide) i).mono (by decide : (2:ℤ)≤3)).right ((regε _).pow j)
  exact separate3 ε3v (by decide) (by decide : (1:ℤ)<2) j l
    ((t _ _).symm.trans (e.trans (t _ _)))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma distinct_combo (i j : Trio) (h : Cb (combo i) (combo j)) : i=j := by
  rcases i with ⟨a,b,c⟩
  rcases j with ⟨d,e,g⟩
  change Cb (ζ^a.val*ε^b.val*f^c.val) (ζ^d.val*ε^e.val*f^g.val) at h
  have y := h.mul h.bar
  rw [normpart,normpart] at y
  have ce := eqF c g (y.sqrt (pow_ne_zero _ fne))
  subst g
  have u := h.cancel (pow_ne_zero _ fne)
  have be := eqE a b d e u
  subst e
  have z := u.cancel (pow_ne_zero _ εne)
  have ad := zeta_sep a d (z.same_p ((unitζ _).pow _) ((unitζ _).pow _))
  subst d
  rfl

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def unitZ : Oˣ := ⟨Z,Z^2,by rw [←pow_succ',Z3],by rw [←pow_succ,Z3]⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def unitE : Oˣ :=
  let g : E*cO E=1 := by apply inc_inj;simpa using norm_eps
  ⟨E,cO E,g,(mul_comm ..).trans g⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def unitCombo (i : Trio) : Oˣ := unitZ^i.1.val*unitE^i.2.1.val*f_unit.unit^i.2.2.val
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem unitCombo_eq (i : Trio) : inc (unitCombo i : O) = combo i := by
  simp only [unitCombo,Units.val_mul,Units.val_pow_eq_pow_val,IsUnit.unit_spec,map_mul,map_pow]
  rfl

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma systems :
    ∃ a b c : Oˣ, ∀ x : Oˣ, ∃ i j k : ℤ, x=a^i*b^j*c^k := by
  obtain ⟨t,ht⟩ := IsCyclic.exists_generator (α:=NumberField.Units.torsion M)
  let g := (finCongr rank).symm
  let d := NumberField.Units.fundSystem M
  refine ⟨t.1,d (g 0),d (g 1),fun x => ?_⟩
  obtain ⟨⟨s,e⟩,z,_⟩ := NumberField.Units.exist_unique_eq_mul_prod M x
  obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp (ht s)
  refine ⟨i,e (g 0),e (g 1),?_⟩
  change x=s.val*∏ j,d j^e j at z
  rw [←g.prod_comp (fun j => d j^e j),Fin.prod_univ_two,←hi,Subgroup.coe_zpow] at z
  rwa [mul_assoc]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma cubic_cover :
    ∃ c : Trio → M, ∀ x : Oˣ, ∃ i, Cb (inc (x:O)) (c i) := by
  obtain ⟨a,b,c,h⟩ := systems
  refine ⟨combos (inc a) (inc b) (inc c),fun x => ?_⟩
  obtain ⟨i,j,k,rfl⟩ := h x
  let t (i : ℤ) : Fin 3 := ⟨(i % 3).toNat,by omega⟩
  refine ⟨(t i,t j,t k),?_⟩
  have u (x : Oˣ) (a : ℤ) : inc ((x^a:Oˣ):O) = inc (x:O)^a :=
    NumberField.Units.coe_zpow x a
  rw [Units.val_mul,Units.val_mul,map_mul,map_mul,u,u,u]
  exact ((Cb.zreduce _ (inc_nz a.ne_zero) i).mul (Cb.zreduce _ (inc_nz b.ne_zero) j)).mul
    (Cb.zreduce _ (inc_nz c.ne_zero) k)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem classify_unit (x : Oˣ) : ∃ i, Cb (inc (x:O)) (combo i) := by
  obtain ⟨c,h⟩ := cubic_cover
  choose g hg using h
  let r : Trio → Trio := fun i => g (unitCombo i)
  have k (i : Trio) : Cb (combo i) (c (r i)) := unitCombo_eq i ▸ hg (unitCombo i)
  have inj : Function.Injective r := by
    intro i j e
    exact distinct_combo i j ((k i).trans (by rw [e];exact (k j).symm))
  obtain ⟨i,e⟩ := Finite.surjective_of_injective inj (g x)
  exact ⟨i,(hg x).trans (by rw [←e];exact (k i).symm)⟩
end Next672.K6
end
end

end
