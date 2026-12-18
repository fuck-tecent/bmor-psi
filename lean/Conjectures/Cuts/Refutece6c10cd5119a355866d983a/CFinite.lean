import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.CNorm

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

noncomputable section
namespace Next672.C150

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
def residue (x y z : ℤ) : Prop :=
  let a := x % 4
  let b := y % 4
  let c := z % 4
  (a=0 ∧ b=0 ∧ (c=0 ∨ c=3)) ∨ (a=0 ∧ b=1 ∧ c=0) ∨
    (a=1 ∧ b=0 ∧ c=0) ∨ (a=1 ∧ b=1 ∧ c=2) ∨ (a=1 ∧ b=2 ∧ c=3) ∨
    (a=2 ∧ b=1 ∧ c=3) ∨ (a=3 ∧ b=3 ∧ c=1)
set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
instance (x y z : ℤ) : Decidable (residue x y z) := by unfold residue;dsimp only;infer_instance

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma reduce {n : ℕ} (hn : 0<n) (x : ℤ) :
    ∃ i : Fin n, (i.val:ℤ) ≡ x [ZMOD n] := by
  have l := Int.emod_lt_of_pos x (show 0<(n:ℤ) by exact_mod_cast hn)
  have h := Int.emod_nonneg x (show (n:ℤ)≠0 by exact_mod_cast hn.ne')
  refine ⟨⟨(x % n).toNat,by omega⟩,?_⟩
  change ((x % n).toNat:ℤ) ≡ x [ZMOD n]
  rw [Int.toNat_of_nonneg h]
  exact Int.mod_modEq x n

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma residue_equiv {a b c x y z : ℤ} (ea : a ≡ x [ZMOD 4]) (eb : b ≡ y [ZMOD 4])
    (ec : c ≡ z [ZMOD 4]) : residue a b c ↔ residue x y z := by
  unfold residue
  unfold Int.ModEq at *
  rw [ea,eb,ec]

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma residue_sq (u v w : ℤ) :
    residue (u^2+30*v*w) (2*u*v+5*w^2) (2*u*w+3*v^2) := by
  have tab : ∀ i j k : Fin 4, let x:ℤ:=i;let y:ℤ:=j;let z:ℤ:=k
      residue (x^2+30*y*z) (2*x*y+5*z^2) (2*x*z+3*y^2) := by decide +kernel
  obtain ⟨i,a⟩ := reduce (by decide : 0<4) u
  obtain ⟨j,b⟩ := reduce (by decide : 0<4) v
  obtain ⟨k,c⟩ := reduce (by decide : 0<4) w
  exact (residue_equiv ((a.pow 2).add ((b.mul_left 30).mul c))
    (((a.mul_left 2).mul b).add ((c.pow 2).mul_left 5))
    (((a.mul_left 2).mul c).add ((b.pow 2).mul_left 3))).mp (tab i j k)

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
def Shape (a r : ℤ) : Prop := (a % 4=1 ∧ r % 4=0) ∨ (a % 4=3 ∧ r % 4=3)

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma shape {a b c : ℤ} (cop : IsCoprime a b) (eq : a^3-151875*b^6 = c^2) :
    Shape a (15*b^2) := by
  have tab : ∀ i j k : Fin 8, let x:ℤ:=i;let y:ℤ:=j;let z:ℤ:=k
      (x % 2≠0 ∨ y % 2≠0) → (x^3-151875*y^6) % 8=z^2 % 8 →
      ((x % 4=1 ∧ 15*y^2 % 4=0) ∨ (x % 4=3 ∧ 15*y^2 % 4=3)) := by decide +kernel
  obtain ⟨i,di⟩ := reduce (by decide : 0<8) a
  obtain ⟨j,dj⟩ := reduce (by decide : 0<8) b
  obtain ⟨k,dk⟩ := reduce (by decide : 0<8) c
  have xy : (i.val:ℤ) % 2≠0 ∨ (j.val:ℤ) % 2≠0 := by
    by_contra! h
    unfold Int.ModEq at di dj
    norm_num at di dj
    exact Int.prime_two.not_isUnit (cop.isUnit_of_dvd' (by omega : 2 ∣ a) (by omega))
  have m := ((di.pow 3).sub ((dj.pow 6).mul_left 151875))
  rw [eq] at m
  have t := tab i j k xy (m.trans (dk.pow 2).symm)
  have q := (dj.pow 2).mul_left 15
  unfold Int.ModEq at q di
  norm_num at q di
  unfold Shape
  omega

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma even_coords {u v w : ℤ} (h1 : 2 ∣ u^2+30*v*w)
    (h2 : 2 ∣ 2*u*v+5*w^2) (h3 : 2 ∣ 2*u*w+3*v^2) :
    2 ∣ u ∧ 2 ∣ v ∧ 2 ∣ w := by
  rw [mul_assoc] at h1
  rw [mul_assoc] at h2 h3
  exact ⟨Int.prime_two.dvd_of_dvd_pow (by omega : 2 ∣ u^2),
    Int.prime_two.dvd_of_dvd_pow (by omega : 2 ∣ v^2),
    Int.prime_two.dvd_of_dvd_pow (by omega : 2 ∣ w^2)⟩

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma impossible_unit {a r u v w : ℤ} (sh : Shape a r) (e : Rel a r u v w 1 1 (-1)) : False := by
  obtain ⟨x,y,z⟩ := e
  have rs := residue_sq u v w
  rw [←x,←y,←z] at rs
  ring_nf at x y z rs
  have fr : a % 4=3 ∧ r % 4=3 := by
    unfold Shape at sh
    unfold residue at rs
    omega
  obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩⟩ :=
    even_coords (u:=u) (v:=v) (w:=w) (by convert (show 2 ∣ a+15*r by omega) using 1;linarith)
      (by convert (show 2 ∣ a-r by omega) using 1;linarith)
      (by convert (show 2 ∣ -a-3*r by omega) using 1;linarith)
  have g : a+15*r=4*(i^2+30*j*k) := by linarith only [x]
  have h : a-r=4*(2*i*j+5*k^2) := by linarith only [y]
  have l : -a-3*r=4*(2*i*k+3*j^2) := by linarith only [z]
  have s := residue_sq i j k
  unfold residue at s
  omega

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma impossible_four {a r u v w : ℤ} (sh : Shape a r) (e : Rel a r u v w 4 4 (-4)) : False := by
  obtain ⟨x,y,z⟩ := e
  obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩⟩ :=
    even_coords (u:=u) (v:=v) (w:=w) (by rw [←x];omega) (by rw [←y];omega) (by rw [←z];omega)
  apply impossible_unit (u:=i) (v:=j) (w:=k) sh
  exact ⟨by linarith only [x],by linarith only [y],by linarith only [z]⟩
end Next672.C150
end

end

section

noncomputable section
namespace Next672.C150

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
def FourOK (x y z : ℤ) := residue x y z ∨ residue (3*x-15*3*z) (3*y-3*x) (3*z-3*3*y)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
instance (x y z : ℤ) : Decidable (FourOK x y z) := by unfold FourOK;infer_instance

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
lemma four_ok {a r u v w x y z : ℤ} (sh : Shape a r) (q : Rel a r u v w x y z) :
    FourOK x y z := by
  have eq := residue_sq u v w
  rw [←q.1,←q.2.1,←q.2.2] at eq
  have reduce4 {i j : ℤ} (a0 : a ≡ i [ZMOD 4]) (r0 : r ≡ j [ZMOD 4]) :
      residue (i*x-15*j*z) (i*y-j*x) (i*z-3*j*y) :=
    (residue_equiv ((a0.mul_right x).sub ((r0.mul_left 15).mul_right z))
      ((a0.mul_right y).sub (r0.mul_right x))
      ((a0.mul_right z).sub ((r0.mul_left 3).mul_right y))).mp eq
  rcases sh with ⟨ha,hr⟩|⟨ha,hr⟩
  · exact .inl (by simpa using reduce4 (i:=1) (j:=0) ha hr)
  · exact .inr (reduce4 (i:=3) (j:=3) ha hr)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
def Few (x y z : ℤ) : Prop :=
  (x=1 ∧ y= -2 ∧ z=3) ∨ (x=1 ∧ y=0 ∧ z=0) ∨
  (x=4 ∧ y= -4 ∧ z=3) ∨ (x=4 ∧ y=0 ∧ z=0) ∨ (x=4 ∧ y=5 ∧ z= -4) ∨
  (x=9 ∧ y=0 ∧ z=0) ∨ (x=1 ∧ y=1 ∧ z= -1) ∨ (x=4 ∧ y=4 ∧ z= -4)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
instance (x y z : ℤ) : Decidable (Few x y z) := by unfold Few;infer_instance

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
def Band (x y z : ℤ) : Prop :=
  -21≤x ∧ x≤21 ∧ -5≤y ∧ y≤5 ∧ -4≤z ∧ z≤4 ∧
    -10≤1000*x+3557*y+4217*z ∧ 1000*x+3557*y+4217*z≤9010

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem table :
    ∀ i : Fin 43, ∀ j : Fin 11, ∀ k : Fin 9,
    let x := (i.val:ℤ)-21
    let y := (j.val:ℤ)-5
    let z := (k.val:ℤ)-4
    let m := norm3 x y z;
    -10≤1000*x+3557*y+4217*z → 1000*x+3557*y+4217*z≤9010 →
    0< m → FourOK x y z → m.natAbs.sqrt^2=m.natAbs → Few x y z := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
lemma finite_cases {x y z m : ℤ} (h : Band x y z) (ok : FourOK x y z)
    (eq : norm3 x y z=m^2) (ne : norm3 x y z≠0) : Few x y z := by
  obtain ⟨xl,xh,yl,yh,zl,zh,lo,hi⟩ := h
  have test := table ⟨(x+21).toNat,by omega⟩ ⟨(y+5).toNat,by omega⟩ ⟨(z+4).toNat,by omega⟩
  dsimp only at test
  rw [show ((x+21).toNat:ℤ)-21=x by omega,show ((y+5).toNat:ℤ)-5=y by omega,
    show ((z+4).toNat:ℤ)-4=z by omega] at test
  apply test lo hi (lt_of_le_of_ne (eq.symm ▸ sq_nonneg m) ne.symm) ok
  rw [eq,Int.natAbs_pow,sq m.natAbs,Nat.sqrt_eq,sq]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
def IsSq (x y z : ℤ) : Prop :=
  ∃ a b c : ℤ, x=a^2+30*b*c ∧ y=2*a*b+5*c^2 ∧ z=2*a*c+3*b^2

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem square_factor {x y z a r u v w m : ℤ} (h : Band x y z) (sh : Shape a r)
    (q : Rel a r u v w x y z) (eq : norm3 x y z=m^2) (ne : norm3 x y z≠0) : IsSq x y z := by
  rcases finite_cases h (four_ok sh q) eq ne with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨1,-1,0,by decide⟩
  · exact ⟨1,0,0,by decide⟩
  · exact ⟨2,-1,0,by decide⟩
  · exact ⟨2,0,0,by decide⟩
  · exact ⟨2,0,-1,by decide⟩
  · exact ⟨3,0,0,by decide⟩
  · exact (impossible_unit sh q).elim
  · exact (impossible_four sh q).elim
end Next672.C150
end

end
