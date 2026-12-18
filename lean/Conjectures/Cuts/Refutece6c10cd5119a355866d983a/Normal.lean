import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.GapBits
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.AnchorEnd
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.SStatement
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.GapEnd

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

noncomputable section
namespace Next672
open Finset
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
def TwoCol (n q a b i : ℕ) :=
  2^(column n q 2 a i).val*3^(column n q 3 b i).val
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
def AtPair (n q r m a b x y : ℕ) : Prop :=
  (x≠0 ∨ y≠0) ∧ ∀ i : Fin (n+1), (x+i.val*y) % r=0 ∨
    (x+i.val*y)^m % r=(TwoCol n q a b i.val)^m % r
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
instance (n q r m a b x y : ℕ) : Decidable (AtPair n q r m a b x y) := by
  unfold AtPair;infer_instance
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
def MatchTwo (n q a b t : ℕ) : Prop :=
  (∀ i : Fin (n+1), column n q 2 a i.val=column n q 2 t i.val) ∧
  (∀ i : Fin (n+1), column n q 3 b i.val=column n q 3 t i.val)
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
instance (n q a b t : ℕ) : Decidable (MatchTwo n q a b t) := by
  unfold MatchTwo;infer_instance
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
theorem check_five : ∀ a b : Fin 6, (∃ x y : Fin 7, AtPair 4 3 7 2 a b x y) →
    ∃ t : Fin 6, MatchTwo 4 3 a b t := by decide +kernel

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
theorem check_square_five : ∀ a b : Fin 6, (∃ x y : Fin 3, AtPair 4 2 3 1 a b x y) →
    TwoCol 4 2 a b 0=1 ∨ TwoCol 4 2 a b 4=1 := by decide +kernel

namespace AP
variable (P : AP)
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
lemma two_basis (hn : P.n ≤ 4) (q i : ℕ) :
    basisCoef P.n q P.peak i = TwoCol P.n q (P.peak 2) (P.peak 3) i := by
  have t : (range (P.n+1)).filter Nat.Prime = {2,3} := by
    have := P.hn
    rcases show P.n=3 ∨ P.n=4 by omega with e|e <;> rw [e] <;> decide
  rw [basisCoef,t,prod_insert (by decide : (2:ℕ) ∉ ({3}:Finset ℕ)),prod_singleton,TwoCol]

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
lemma two_necessary {q r m : ℕ} (hn : P.n ≤ 4) (hw : P.IsPower q) (hq : 0<q) (pr : r.Prime)
    (he : q*m=r-1) : ∃ x y : Fin r, AtPair P.n q r m (P.peak 2) (P.peak 3) x y := by
  refine ⟨⟨_,Nat.mod_lt P.a pr.pos⟩,⟨_,Nat.mod_lt P.d pr.pos⟩,P.mod_pair pr,?_⟩
  intro i
  have e := P.test_residue hw hq pr he (show i.val ≤ P.n by omega)
  rwa [P.two_basis hn] at e

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
lemma from_match {q t : ℕ} (hn : P.n ≤ 4)
    (h : MatchTwo P.n q (P.peak 2) (P.peak 3) t) : P.Pattern q t := by
  intro p pr hp i hi
  have pl := pr.two_le
  have p4 : p ≠ 4 := by intro e; subst p;revert pr;decide
  rcases show p=2 ∨ p=3 by omega with rfl|rfl
  · exact h.1 ⟨i,by omega⟩
  · exact h.2 ⟨i,by omega⟩

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
lemma five_cube (hn : P.n=4) (hw : P.IsPower 3) : False := by
  have e := P.two_necessary hn.le hw (by decide) (by decide : Nat.Prime 7) (by decide : 3*2=7-1)
  rw [hn] at e
  have u : P.peak 2 < 6 := by have := P.peak_le 2;omega
  have v : P.peak 3 < 6 := by have := P.peak_le 3;omega
  obtain ⟨t,ht⟩ := check_five ⟨_,u⟩ ⟨_,v⟩ e
  apply P.cubic_pattern (t:=t) hw
  · apply P.from_match hn.le
    rw [hn]
    exact ht
  · intro h;omega

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
lemma end_sq {i : ℕ} (hn : P.n=4) (hw : P.IsPower 2) (hi : i≤4)
    (e : TwoCol 4 2 (P.peak 2) (P.peak 3) i=1) : IsSquare (P.term i) := by
  have t := P.representatives hw (by decide) (show i ≤ P.n by omega)
  rw [P.two_basis hn.le,hn,e] at t
  simpa only [one_mul, isSquare_iff_exists_sq] using t

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
lemma five_square (hn : P.n=4) (hw : P.IsPower 2) : False := by
  have e := P.two_necessary hn.le hw (by decide) Nat.prime_three (by decide : 2*1=3-1)
  rw [hn] at e
  have u : P.peak 2 < 6 := by have := P.peak_le 2;omega
  have v : P.peak 3 < 6 := by have := P.peak_le 3;omega
  obtain ⟨y,hy⟩ := (show ∃ y : ℕ, P.total = y^2 from hw)
  rw [total,hn,show 4+1=5 by rfl] at hy
  simp only [prod_range_succ,prod_range_zero,one_mul] at hy
  rcases check_square_five ⟨_,u⟩ ⟨_,v⟩ e with h|h
  · obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp (P.end_sq hn hw (show 0 ≤ 4 by decide) h)
    have zp : 0 < z := Nat.pos_of_ne_zero (by intro a;have := P.term_pos 0;rw [a] at hz;norm_num at hz;omega)
    apply euler (P.term_pos 1) P.hd
    apply remove_square zp
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨y,?_⟩
    rw [←hz,←hy]
    unfold term;ring
  · obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp (P.end_sq hn hw (show 4 ≤ 4 by decide) h)
    have zp : 0 < z := Nat.pos_of_ne_zero (by intro a;have := P.term_pos 4;rw [a] at hz;norm_num at hz;omega)
    apply euler P.ha P.hd
    apply remove_square zp
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨y,?_⟩
    rw [←hz,←hy]
    unfold term;ring
end AP

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
theorem five_small {q : ℕ} (hq : q = 2 ∨ q = 3) : Step672.NoPower 5 q := by
  intro a d ha hd hc y eq
  let P : AP := ⟨a,d,4,ha,hd,by decide,hc⟩
  have hw : P.IsPower q := ⟨y,eq⟩
  rcases hq with rfl|rfl
  · exact P.five_square rfl hw
  · exact P.five_cube rfl hw
end Next672
end

end

section

noncomputable section
namespace Next672
variable {q : ℕ}

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 100000 in
def Listed (q : ℕ) : Prop := q=5 ∨ q=7 ∨ q=11 ∨ q=13 ∨ q=17 ∨ q=19

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 100000 in
lemma Listed.odd (hq : Listed q) : Odd q := by
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 100000 in
theorem Listed.bounded (hq : Listed q) : NoBounded q := by
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Gap.bounded (.inl rfl)
  · exact Gap.bounded (.inr rfl)
  · exact b11
  · exact b13
  · exact b17
  · exact b19

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 100000 in
theorem Listed.no_triple (hq : Listed q) : NoTriple q :=
  triple_of_bounded (by unfold PrimeWindow;unfold Listed at hq;omega) hq.odd hq.bounded

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 100000 in
theorem Listed.no_scaled (hq : Listed q) : NoScaled q :=
  scaled_of_bounded (by unfold PrimeWindow;unfold Listed at hq;omega) hq.odd hq.bounded

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 100000 in
theorem AP.listed_pattern (P : AP) {t : ℕ} (hw : P.IsPower q) (hp : P.Pattern q t)
    (hq : Listed q) : False :=
  P.binary_end hw hp (by unfold PrimeWindow;unfold Listed at hq;omega) hq.odd hq.bounded
end Next672
end

end

section

noncomputable section
namespace Next672
variable {q r m n a d j : ℕ}

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 100000 in
def scaleRow (r j i : ℕ) := if j=r then i else 1+i*j
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 100000 in
def baseIndex (r j : ℕ) := if j=r then 1 else 0

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 100000 in
def Normal (n r m : ℕ) (C : ℕ → ℕ) : Prop :=
  ∃ j : Fin (r+1), ∀ i : Fin (n+1), let w := scaleRow r j i
    w % r=0 ∨ ((C (baseIndex r j))*w)^m % r = (C i)^m % r

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 100000 in
instance (n r m : ℕ) (C : ℕ → ℕ) : Decidable (Normal n r m C) := by
  unfold Normal;infer_instance

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 100000 in
lemma dir_exists (pr : r.Prime) (cop : a.Coprime d) :
    ∃ j : Fin (r+1), (a + baseIndex r j*d : ℕ) % r ≠ 0 ∧
    ∀ i : ℕ, (a+i*d : ℕ) ≡ (a+baseIndex r j*d)*scaleRow r j i [MOD r] := by
  let _ : Fact r.Prime := ⟨pr⟩
  by_cases s : a % r=0
  · have nd : d % r≠0 := by
      intro g;exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨r,pr,Nat.dvd_of_mod_eq_zero s,Nat.dvd_of_mod_eq_zero g⟩) cop
    refine ⟨⟨r,by omega⟩,?_,?_⟩
    · simpa [baseIndex,Nat.add_mod,s] using nd
    intro i
    simp only [baseIndex,scaleRow,ite_true,one_mul]
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    push_cast
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero s)]
    ring
  let y := (d:ZMod r) / (a:ZMod r)
  have h : y.val < r := ZMod.val_lt y
  have ne : (a:ZMod r) ≠ 0 := fun e => s (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp e))
  refine ⟨⟨y.val,by omega⟩,?_,?_⟩
  · simpa [baseIndex,h.ne] using s
  intro i
  simp only [baseIndex,scaleRow,h.ne,ite_false,zero_mul,add_zero]
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  push_cast
  rw [ZMod.natCast_zmod_val,mul_add,mul_one,mul_left_comm (a:ZMod r) (i:ZMod r),
    show (a:ZMod r)*y=(d:ZMod r) from mul_div_cancel₀ _ ne]

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 100000 in
theorem AP.normal (P : AP) (hw : P.IsPower q) (hq : 0<q) (pr : r.Prime)
    (he : q*m=r-1) : Normal P.n r m (basisCoef P.n q P.peak) := by
  obtain ⟨j,nj,mj⟩ := dir_exists pr P.cop
  have hj : baseIndex r j ≤ P.n := by have := P.hn;unfold baseIndex;split <;> omega
  obtain ⟨z,ez⟩ := P.representatives hw hq hj
  have b := (minuscule pr he ez).resolve_left nj
  refine ⟨j,?_⟩
  intro i
  let w := scaleRow r j i
  let t := P.term (baseIndex r j)
  have dm : P.term i ≡ t*w [MOD r] := mj i
  obtain ⟨u,eu⟩ := P.representatives hw hq (show i.val ≤ P.n by omega)
  by_cases div : w % r=0
  · exact .inl div
  have ns : P.term i % r ≠ 0 := by
    intro z
    have dv : r ∣ t*w := Nat.dvd_of_mod_eq_zero (Eq.trans dm.symm z)
    rcases pr.dvd_mul.mp dv with hit|hit
    · exact nj (Nat.mod_eq_zero_of_dvd hit)
    · exact div (Nat.mod_eq_zero_of_dvd hit)
  have c := (minuscule pr he eu).resolve_left ns
  right
  change (basisCoef P.n q P.peak (baseIndex r j)*w)^m % r = _
  have eq := dm.pow m
  unfold Nat.ModEq at eq
  rw [←c,eq,mul_pow,mul_pow]
  exact Nat.ModEq.mul_right _ (show _ ≡ _ [MOD r] from b.symm)
end Next672
end

end
