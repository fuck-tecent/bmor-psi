import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.CHalf
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.AnchorEnd
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.CNorm
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Rows11K6To9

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

namespace Point
variable {P R : Point} {h D : ℤ}

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma denominator (d : P.Double R) (s : R.Split h D) : D^2*R.b^2 ∣ P.b^2 := by
  have db : IsCoprime D (R.a^3+8*(151875*R.b^6)) := by
    rw [show R.a^3+8*(151875*R.b^6)=3^2*151875*R.b^6+D*(h^4*D) by
      have e := R.eq
      rw [s.2.1] at e
      linarith only [e]]
    exact ((s.2.2.1.pow_right.mul_right s.dc).mul_right
      s.2.2.2.2.pow_right).add_mul_left_right _
  have bb : IsCoprime R.b (R.a^3+8*(151875*R.b^6)) := by
    rw [show R.a^3+8*(151875*R.b^6)=R.a^3+R.b*(8*151875*R.b^5) by ring]
    exact R.co.symm.pow_right.add_mul_left_right _
  have m : IsCoprime (D^2*R.b^2) (R.a*(R.a^3+8*(151875*R.b^6))) :=
    (s.da.mul_right db).pow_left.mul_left (R.co.symm.mul_right bb).pow_left
  apply m.dvd_of_dvd_mul_right
  unfold Double at d
  rw [←mul_assoc,←d,s.2.1]
  exact ⟨4*h^4*P.a,by ring⟩

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma decrease (d : P.Double R) : R.a < P.a := by
  obtain ⟨h,D,s⟩ := R.split_point
  have bp := P.hb
  have br := R.hb
  have ap := P.ha
  have ar := R.ha
  have bound := Int.le_of_dvd (by positivity : 0<P.b^2) (denominator d s)
  have lim : 4*R.c^2*R.b^2 ≤ 2500*P.b^2 := by
    rw [s.2.1,show 4*(h^2*D)^2*R.b^2 = (4*h^4)*(D^2*R.b^2) by ring]
    exact mul_le_mul (by linarith only [s.h4]) bound (by positivity) (by norm_num)
  have la : 2500<R.a^3 := by
    have b1 : 1≤R.b^6 := by
      have : 0<R.b^6 := by positivity
      omega
    linarith only [R.eq,b1,sq_nonneg R.c]
  have m : (2500*P.b^2)*R.a < (2500*P.b^2)*P.a := by
    calc
      _ = P.b^2*R.a*2500 := by ring
      _ < P.b^2*R.a*(R.a^3+8*(151875*R.b^6)) := by
        apply mul_lt_mul_of_pos_left _ (by positivity)
        linarith only [la,show 0<151875*R.b^6 by positivity]
      _ = 4*R.c^2*R.b^2*P.a := d.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right lim ap.le
  exact lt_of_mul_lt_mul_left m (by positivity)

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
theorem empty (P : Point) : False := by
  suffices h : ∀ n : ℕ, ∀ R : Point, R.a.natAbs ≤ n → False from h _ P le_rfl
  intro n
  induction n with
  | zero =>
    intro R m
    have := R.ha
    omega
  | succ n ih =>
    intro R m
    obtain ⟨S,d⟩ := R.exists_half
    exact ih S (by have := decrease d;have := R.ha;have := S.ha;omega)

end Point

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
theorem no150 : No150 := by
  intro x y z _ _ nz e
  have ne : x+y≠0 := by
    intro h
    rw [show x= -y by omega] at e
    have t : z^3=0 := by linarith only [e]
    exact pow_ne_zero 3 nz t
  have nx : (x:ℚ)+y≠0 := by exact_mod_cast ne
  have eq : (x:ℚ)^3+y^3=150*(z:ℚ)^3 := by exact_mod_cast e
  have p : (450*(z:ℚ)/(x+y))^3-151875=(675*((x:ℚ)-y)/(x+y))^2 := by
    field_simp
    linarith only [eq]
  obtain ⟨P,_,_⟩ := rational_point p
  exact P.empty
end Next672.C150
end

end

section

namespace Next672
open Step672 (NoPower FinsetForm)
open Finset
variable {k l : ℕ}

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 100000 in
theorem cube_from_5 (lo : 5≤k) : NoPower k 3 := by
  by_cases hi : 8≤k
  · exact cube_from_8 hi
  by_cases f : k=5
  · exact f.symm ▸ five_complete (by decide : 2≤3)
  have e := (Oct.class_cube (by omega : 6≤k) (by omega)).cubic (by omega)
    (fun _ => C150.no150)
  rwa [Nat.sub_add_cancel (by omega : 1≤k)] at e

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 100000 in
theorem all_odd_from_5 (hk : 5≤k) (hl : 2≤l) (od : Odd l) : NoPower k l := by
  obtain ⟨q,hp,d⟩ := Nat.exists_prime_and_dvd (show l ≠ 1 by omega)
  apply Step672.of_dvd d
  have q2 : q≠2 := by rintro rfl;exact od.not_two_dvd_nat d
  have q4 : q≠4 := by rintro rfl;revert hp;decide
  by_cases q3 : q=3
  · rw [q3];exact cube_from_5 hk
  exact all_large_prime (by omega) hp (by have := hp.two_le;omega)

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 100000 in
def pairs8 : Finset (ℕ × ℕ) := insert (4,3) (Icc 6 12 ×ˢ {2})
set_option maxHeartbeats 3800000 in
set_option maxRecDepth 100000 in
theorem pairs8_size : pairs8.card=8 := by decide +kernel
set_option maxHeartbeats 3800000 in
set_option maxRecDepth 100000 in
def Remaining8 : Prop := ∀ z ∈ pairs8, NoPower z.1 z.2

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 100000 in
theorem reduction8 (hr : Remaining8) : Remaining10 := by
  intro ⟨k,q⟩ hz
  by_cases sm : (k,q) ∈ pairs8
  · exact hr _ sm
  simp only [pairs8,pairs10,mem_product,mem_union,mem_Icc,mem_insert,mem_singleton,
    Prod.mk.injEq] at hz sm
  have hq : q=3 := by omega
  rw [hq]
  exact cube_from_5 (by omega)

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 100000 in
theorem finset_of_8 (hr : Remaining8) :
    True ↔ ∀ k l : ℕ, l > 1 → k ≥ 4 → FinsetForm k l :=
  finset_of_10 (reduction8 hr)
end Next672

end

section

noncomputable section
namespace Next672.SQ

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
def many (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => many f n ||| f n

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
def mark (j : ℕ) : ℕ := 1 <<< j

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
def residues (m c : ℕ) : ℕ := many (fun j => mark ((c*j*j) % m)) m

variable {n i m j p c b : ℕ}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma mark_yes (j : ℕ) : (mark j).testBit j = true := by
  simp [mark,Nat.testBit_shiftLeft]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma many_yes {f : ℕ → ℕ} (hi : i<n) (ok : (f i).testBit j = true) :
    (many f n).testBit j=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [many,Nat.testBit_or,Bool.or_eq_true]
    by_cases e : i=n
    · right;rwa [←e]
    exact .inl (ih (by omega))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma yes_square (hm : 0< m) {z : ℕ} (e : b ≡ c*z^2 [MOD m]) :
    (residues m c).testBit (b % m)=true := by
  apply many_yes (Nat.mod_lt z hm)
  have f : c*(z % m)*(z % m) ≡ b [MOD m] := by
    rw [mul_assoc,←sq]
    exact ((Nat.mod_modEq z m).pow 2 |>.mul_left c).trans e.symm
  rw [show c*(z % m)*(z % m) % m=b % m from f]
  exact mark_yes _

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
def pairMask (m p i c : ℕ) :=
  many (fun j =>
    let a := j % m
    let d := j/m
    if (a % p=0 ∧ d % p=0) then 0
    else if (residues m c).testBit ((a+i*d) % m) then mark j else 0) (m*m)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
def common (m p : ℕ) (C : ℕ → ℕ) : ℕ → ℕ
  | 0 => pairMask m p 0 (C 0)
  | n+1 => common m p C n &&& pairMask m p (n+1) (C (n+1))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma common_yes {C : ℕ → ℕ} (h : ∀ i≤n, (pairMask m p i (C i)).testBit j=true) :
    (common m p C n).testBit j=true := by
  induction n with
  | zero => exact h _ (by omega)
  | succ n ih =>
    rw [common,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨ih (fun i hi => h i (by omega)),h _ le_rfl⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem compatible (P : AP) (C : ℕ → ℕ) (hm : 0< m) (hp : p.Prime) (dv : p ∣ m)
    (h : ∀ i≤P.n, ∃ x : ℕ, P.term i=C i*x^2) : common m p C P.n ≠ 0 := by
  let j := P.a % m + m*(P.d % m)
  have l : j< m*m := by
    have a := Nat.mod_lt P.a hm
    have b := Nat.mod_lt P.d hm
    have e := Nat.mul_le_mul_left m (Nat.succ_le_of_lt b)
    rw [Nat.mul_succ] at e
    unfold j;omega
  have good : (common m p C P.n).testBit j=true := by
    apply common_yes
    intro i hi
    obtain ⟨x,ex⟩ := h i hi
    have e : P.a % m+i*(P.d % m) ≡ C i*x^2 [MOD m] := by
      rw [←ex]
      exact (Nat.mod_modEq _ _).add ((Nat.mod_modEq _ _).mul_left _)
    have g := P.mod_pair hp
    apply many_yes l
    dsimp only [j]
    rw [Nat.add_mul_mod_self_left,Nat.mod_mod,Nat.add_mul_div_left _ _ hm,
      Nat.div_eq_of_lt (Nat.mod_lt _ hm),zero_add,Nat.mod_mod_of_dvd _ dv,Nat.mod_mod_of_dvd _ dv,
      ite_eq_right (by omega),yes_square hm e]
    exact mark_yes _
  intro h
  rw [h,Nat.zero_testBit] at good
  contradiction

end Next672.SQ
end

end
