import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Patterns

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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma scaled_by_partial {a b q : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ p : ℕ, p.Prime → b.factorization p = a.factorization p % q) :
    ∃ y : ℕ, a = b * y^q := by
  have le (p : ℕ) : b.factorization p ≤ a.factorization p := by
    by_cases pr : p.Prime
    · rw [h p pr];exact Nat.mod_le _ _
    · rw [(Nat.factorization_eq_zero_iff b p).mpr (.inl pr)];omega
  have dv := (Nat.factorization_le_iff_dvd hb.ne' ha.ne').mp le
  have hz := Nat.div_pos (Nat.le_of_dvd ha dv) hb
  have z (p : ℕ) (pr : p.Prime) : ((a/b).factorization p : ZMod q) = 0 := by
    rw [Nat.factorization_div dv,Finsupp.tsub_apply,Nat.cast_sub (le p),h p pr]
    exact sub_eq_zero.mpr ((ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod _ _).symm)
  obtain ⟨y,hy⟩ := power_by_valuations hz z
  exact ⟨y,by rw [←hy,Nat.mul_div_cancel' dv]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def basisCoef (n q : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∏ p ∈ (range (n+1)).filter Nat.Prime, p ^ (column n q p (f p) i).val

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma basisCoef_pos (n q : ℕ) (f : ℕ → ℕ) (i : ℕ) : 0 < basisCoef n q f i :=
  prod_pos fun _ hp => pow_pos (mem_filter.mp hp).2.pos _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma basisCoef_fac (n q : ℕ) (f : ℕ → ℕ) (i : ℕ) (hi : i ≤ n) {p : ℕ} (pr : p.Prime) :
    (basisCoef n q f i).factorization p = (column n q p (f p) i).val := by
  rw [basisCoef,Nat.factorization_prod_apply
    (fun j hj => (pow_pos (mem_filter.mp hj).2.pos _).ne')]
  rw [sum_eq_single p]
  · rw [pr.factorization_pow,Finsupp.single_eq_same]
  · intro b hb e
    rw [(mem_filter.mp hb).2.factorization_pow,Finsupp.single_eq_of_ne e.symm]
  · intro ha
    have hn : n < p := by
      by_contra! e
      exact ha (mem_filter.mpr ⟨mem_range.mpr (by omega),pr⟩)
    simp [column_large hi pr hn]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma minuscule {a c x q r m : ℕ} (hp : r.Prime) (e : q*m=r-1)
    (hc : a=c*x^q) : a % r = 0 ∨ a^m % r = c^m % r := by
  let _ : Fact r.Prime := ⟨hp⟩
  by_cases z : (a:ZMod r) = 0
  · exact .inl (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp z))
  have u : (x:ZMod r) ≠ 0 := by
    intro h
    have hn : q ≠ 0 := by
      intro f;rw [f,zero_mul] at e;have := hp.two_le;omega
    apply z
    rw [hc,Nat.cast_mul,Nat.cast_pow,h,zero_pow hn,mul_zero]
  right
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  rw [hc,mul_pow,←pow_mul,e,Nat.cast_mul,Nat.cast_pow x,ZMod.pow_card_sub_one_eq_one u,mul_one]

namespace AP
variable (P : AP)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem representatives {q : ℕ} (hw : P.IsPower q) (_hq : 0 < q)
    {i : ℕ} (hi : i ≤ P.n) :
    ∃ x : ℕ, P.term i = basisCoef P.n q P.peak i * x^q := by
  apply scaled_by_partial (P.term_pos _) (basisCoef_pos ..)
  intro p pr
  rw [basisCoef_fac _ _ _ _ hi pr,←P.column_peak hw p hi,ZMod.val_natCast]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma mod_pair {r : ℕ} (pr : r.Prime) : P.a % r ≠ 0 ∨ P.d % r ≠ 0 := by
  by_contra! h
  exact Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨r,pr,Nat.dvd_of_mod_eq_zero h.1,Nat.dvd_of_mod_eq_zero h.2⟩ P.cop

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma test_residue {q r m : ℕ} (hw : P.IsPower q) (hq : 0 < q) (pr : r.Prime)
    (h : q*m=r-1) {i : ℕ} (hi : i ≤ P.n) :
    (P.a % r+i*(P.d % r)) % r=0 ∨
    (P.a % r+i*(P.d % r))^m % r=(basisCoef P.n q P.peak i)^m % r := by
  obtain ⟨x,hx⟩ := P.representatives hw hq hi
  have e : P.a % r+i*(P.d % r) ≡ P.term i [MOD r] :=
    (Nat.mod_modEq _ _).add ((Nat.mod_modEq _ _).mul_left _)
  have e' := e.pow m
  unfold Nat.ModEq at e e'
  rw [e,e']
  exact minuscule pr h hx

end AP
end Next672
end

end

section

noncomputable section
namespace Next672.Gap
variable {x y r n s q a b d z w m : ℕ}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def bits (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => bits f n ||| (if f n then 2^n else 0)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma bits_sound (f : ℕ → Bool) (h : f x = true) (l : x<n) :
    (bits f n).testBit x = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [bits,Nat.testBit_or]
    rcases Nat.lt_succ_iff_lt_or_eq.mp l with lt|rfl
    · rw [ih lt];rfl
    · simp [h]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def tile (r m : ℕ) : ℕ → ℕ
  | 0 => m
  | s+1 => let b := tile r m s; b ||| (b <<< (r*2^s))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma tile_sound (h : m.testBit (x % r) = true) (l : x< r*2^s) :
    (tile r m s).testBit x = true := by
  induction s generalizing x with
  | zero =>
    rw [pow_zero,mul_one] at l
    rw [Nat.mod_eq_of_lt l] at h
    exact h
  | succ k ih =>
    rw [tile,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases t : x< r*2^k
    · rw [ih h t]; rfl
    · have g := le_of_not_gt t
      have h' : (x-r*2^k) % r=x % r := by
        simpa only [Nat.sub_add_cancel g] using
          (Nat.add_mul_mod_self_left (x-r*2^k) r (2^k)).symm
      rw [pow_succ,←mul_assoc] at l
      rw [decide_eq_true g,ih (x:=x-r*2^k) (by rw [h'];exact h) (by omega)]
      simp

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def keep (q a d r m t : ℕ) : Bool :=
  decide (((a*(t^q+(d+r-t)^q)) % r)^m % r < 2)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma keep_sound (pr : r.Prime) (eq : q*m=r-1)
    (e : (a:ℤ)*((x:ℤ)^q+((d:ℤ)-x)^q)=(z:ℤ)^q) :
    keep q a d r m (x % r) = true := by
  let _ : Fact r.Prime := ⟨pr⟩
  have t := Nat.mod_lt x pr.pos
  have c := congrArg (fun i : ℤ => (i:ZMod r)) e
  push_cast at c
  have hx : ((x % r:ℕ):ZMod r)=(x:ZMod r) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod x r)
  have g : (a*((x % r)^q+(d+r-x % r)^q)) % r = z^q % r := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,
      Nat.cast_sub (by omega : x % r ≤ d+r),Nat.cast_add,hx,ZMod.natCast_self,add_zero]
    exact c
  unfold keep
  rw [g,← Nat.pow_mod]
  apply decide_eq_true
  have h0 := minuscule (x:=z) (c:=1) (a:=z^q) pr eq (by simp)
  rcases h0 with h0|h0
  · have hm : m≠0 := by intro h;rw [h,mul_zero] at eq;have := pr.two_le;omega
    rw [Nat.pow_mod,h0,zero_pow hm,Nat.zero_mod];decide
  · rw [h0,one_pow,Nat.mod_eq_of_lt pr.one_lt];decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def sieve (q a d b : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => (2^b-1) ^^^ (2^(d/2+1)-1)
  | (r,m,s)::xs => (tile r (bits (keep q a d r m) r) s) &&& sieve q a d b xs

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def ok (q b : ℕ) (rs : List (ℕ × ℕ × ℕ)) : Bool :=
  rs.all fun (r,m,s) => decide (r.Prime ∧ q*m=r-1 ∧ b≤ r*2^s)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma sieve_sound (h : x<b) (l : d<2*x)
    (e : (a:ℤ)*((x:ℤ)^q+((d:ℤ)-x)^q)=(z:ℤ)^q)
    (rs : List (ℕ × ℕ × ℕ)) (valid : ok q b rs = true) :
    (sieve q a d b rs).testBit x = true := by
  induction rs with
  | nil =>
    rw [sieve,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
    simp [h,show ¬x<d/2+1 by omega]
  | cons u rs ih =>
    obtain ⟨r,m,s⟩ := u
    simp only [ok,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at valid
    obtain ⟨⟨pr,eq,sz⟩,rest⟩ := valid
    have a₀ := bits_sound _ (keep_sound pr eq e) (Nat.mod_lt x pr.pos)
    rw [sieve,Nat.testBit_and,tile_sound a₀ (h.trans_le sz),ih rest]
    rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def Check (q a b W : ℕ) (rs : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ i : Fin q, ∀ u : Fin W, let N := q^i.val*u.val^q
                           0<N → N<a*(2*b) → N % a=0 → sieve q a (N/a) b rs=0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
instance (q a b W : ℕ) (rs : List (ℕ × ℕ × ℕ)) : Decidable (Check q a b W rs) := by
  unfold Check;infer_instance

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def rs5 : List (ℕ × ℕ × ℕ) :=
  [(11,2,12),(31,6,11),(41,8,10),(61,12,10),(71,14,9),(101,20,9),
   (131,26,8),(151,30,8),(181,36,8),(191,38,8),(211,42,8)]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def rs7 : List (ℕ × ℕ × ℕ) :=
  [(29,4,4),(43,6,3),(71,10,2),(113,16,2),(127,18,2),(197,28,1)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ok5 : ok 5 32768 rs5 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ok7 : ok 7 256 rs7 = true := by decide +kernel

end Next672.Gap
end

end
