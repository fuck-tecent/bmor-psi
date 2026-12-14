import Mathlib
import Conjectures.Erdos.P52.Part014
import Conjectures.Erdos.P52.Part015
import Conjectures.Erdos.P52.Part016
import Conjectures.Erdos.P52.Part017
import Conjectures.Erdos.P52.Part019
import Conjectures.Erdos.P52.Part020
import Conjectures.Erdos.P52.Part021
import Conjectures.Erdos.P52.Part022

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Step

open CutDeck
variable {p : Params} {D I : Type} {b : I → ℕ}
    {L : ∀ i, CutDeck (b i) D p.rate p.K}
    (A : ∀ i, (L i).Catalog (Extended D)) {x : ∀ i, Fin (b i) → Bool}
variable {c : ∀ i, (L i).Cfg (x i)} (P : ∀ i, (L i).Exhibit (c i))
variable {w Z n N S : ℕ} {G : CostGate D} {j : ℤ} [Fintype I]
variable {A} (h : ∀ i, p.Correct w Z n G (A i))
include h

set_option maxHeartbeats 4000000 in
lemma bound_next (hw : 0 < w)
    (ht : 4*p.a*p.K * ∑ i, b i ≤ N) (z : Choices A P)
    (ha : (p.gate w N G).Accept j (bill (nextTuple A P z))) :
    p.a * volume p.q (nextTuple A P z) ≤ N ∧
      -(p.depth w N : ℤ) ≤ (p.gate w N G).exponent j (bill (nextTuple A P z)) := by
  obtain ⟨_,v,k⟩ := (accept_next P h z).mp ha
  rw [volume_next,bill_next P h,p.exponent_sum,sum_cost]
  exact p.joint_shrink (fun s => (desc P s).mass p.q)
    (fun s => (desc P s).k) (fun s => (desc P s).terms)
    (fun s => (alt A P s (z s)).mass p.q)
    (G.exponent j (bill c)) (fun s => (alt A P s (z s)).e)
    hw ((parts_le P).trans v) (by rwa [sum_mass]) ((arity P).trans v)
    (by rwa [sum_terms]) k (fun s => ((h s.1).alt _ (z s)).lower)
    (fun s => ((h s.1).alt _ (z s)).shrink)

set_option maxHeartbeats 4000000 in
lemma bounds (hw : 0 < w) (ht : 4*p.a*p.K * ∑ i, b i ≤ N)
    (u : Fiber A c) (ha : (p.gate w N G).Accept j (bill (fun i => (u i).1))) :
    p.a * volume p.q (fun i => (u i).1) ≤ N ∧
      -(p.depth w N : ℤ) ≤ (p.gate w N G).exponent j (bill (fun i => (u i).1)) := by
  let Q i := choice (exhibit (c i))
  obtain ⟨z,rfl⟩ := (equiv A Q).surjective u
  exact bound_next Q h hw ht z ha

set_option maxHeartbeats 4000000 in
lemma budgeted (hw : 0 < w) (ht : 4*p.a*p.K * ∑ i, b i ≤ N) {N' : ℕ}
    (hf : N ≤ p.a*N') (hd : p.depth w N ≤ S) :
    Budgeted (fun i => (A i).output.full) (p.gate w N G) x j p.q N'
      (fun e => -(S:ℤ) ≤ e) := by
  intro u
  let pr i := (A i).output.proj
  rw [← volume_proj pr,← bill_proj pr]
  intro ha
  let v i := (pr i).cfg (u i)
  let old i := (A i).back (v i)
  obtain ⟨a,m⟩ := bounds h hw ht (c:=old) (fun i => ⟨v i,rfl⟩) ha
  exact ⟨Nat.le_of_mul_le_mul_left (a.trans hf) p.apos,le_trans (by omega) m⟩

end SumProductProof.Grammar.Step

end
end

section
noncomputable section
open Classical
namespace SumProductProof

open Finset
variable {I : Type}

set_option maxHeartbeats 4000000 in
lemma prod_two_zpow (s : Finset I) (e : I → ℤ) : ∏ i ∈ s, (2:ℝ)^e i = 2^∑ i ∈ s, e i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih => rw [prod_insert h,sum_insert h,ih,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]

set_option maxHeartbeats 4000000 in
lemma abs_prod_le_two_zpow {s : Finset I} {f : I → ℝ} {e : I → ℤ}
    (h : ∀ i ∈ s, |f i| ≤ 2^e i) {m : ℤ} (a : ∑ i ∈ s, e i ≤ m) :
    |∏ i ∈ s, f i| ≤ 2^m := by
  rw [abs_prod]
  apply (prod_le_prod₀ (fun _ _ => abs_nonneg _) h).trans
  rw [prod_two_zpow]
  exact zpow_le_zpow_right₀ (by norm_num) a

set_option maxHeartbeats 4000000 in
lemma abs_sum_le_two_zpow {s : Finset I} {f : I → ℝ} {e : ℤ}
    (h : ∀ i ∈ s, |f i| ≤ 2^e) {b : ℕ} (hc : s.card ≤ 2^b) {m : ℤ} (a : b+e ≤ m) :
    |∑ i ∈ s, f i| ≤ 2^m := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum h).trans ?_)
  apply le_trans _ (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) a)
  rw [sum_const,nsmul_eq_mul,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

set_option maxHeartbeats 4000000 in
lemma abs_mul_le_two {x y : ℝ} {a b c : ℤ} (h : |x| ≤ 2^a) (g : |y| ≤ 2^b)
    (u : a+b ≤ c) : |x*y| ≤ 2^c := by
  rw [abs_mul]
  refine (mul_le_mul h g (abs_nonneg _) (by positivity)).trans ?_
  rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  exact zpow_le_zpow_right₀ (by norm_num) u
set_option maxHeartbeats 4000000 in
lemma abs_two_zpow_le (a : ℤ) : |(2:ℝ)^a| ≤ 2^a := (abs_of_pos (by positivity)).le

set_option maxHeartbeats 4000000 in
lemma Near.omit_pos {e : ℤ} (h : 0 < e) (a : ℤ) : Near 0 (2 ^ e * a) 0 := by
  let n := (e-1).toNat
  have eq : e = (n:ℤ)+1 := by dsimp [n]; omega
  refine ⟨2^n*a,?_⟩
  rw [sub_zero,abs_nonpos_iff,eq,zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast]
  push_cast
  ring

set_option maxHeartbeats 4000000 in
lemma Near.omit_pos_sum (s : Finset I) (e v : I → ℤ) :
    Near 0 (∑ i ∈ s, 2 ^ e i * (v i : ℝ)) (∑ i ∈ s with e i ≤ 0, 2 ^ e i * (v i : ℝ)) := by
  rw [sum_filter]
  have h (i) (_ : i ∈ s) : Near 0 (2 ^ e i * (v i : ℝ))
      (if e i ≤ 0 then 2 ^ e i * (v i : ℝ) else 0) := by
    split
    · exact Near.refl _
    exact Near.omit_pos (by omega) _
  simpa only [sum_const_zero] using Near.sum h

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

open Finset
variable {I : Type}

variable [Fintype I]
set_option maxHeartbeats 4000000 in
lemma factor_bounds (B C L u : ℕ) (hB : 0 < B) (hL : 8*B*(C+2) ≤ L)
    (e v : I → ℤ) (x : ℝ)
    (hx : |x| ≤ 2^(C*u)) (hv : ∀ j, |v j| ≤ 2^(C*u)) (hc : Fintype.card I ≤ 2^(C*u))
    (he : x = ∑ j, 2 ^ e j * (v j : ℝ)) :
    |∑ j with 2*e j ≤ -(L:ℤ)*u, (2:ℝ)^e j * (v j : ℝ)|
        ≤ 2^(((C:ℤ)*u+1) - 2*B*(C+2)*u) ∧
    |∑ j with ¬2*e j ≤ -(L:ℤ)*u, (2:ℝ)^e j * (v j : ℝ)|
        ≤ 2^((C:ℤ)*u+1) := by
  have a : 8*(B:ℤ)*(C+2)*u ≤ L*u := by exact_mod_cast Nat.mul_le_mul_right u hL
  have b : (C:ℤ)*u ≤ B*(C+2)*u := by
    exact_mod_cast Nat.mul_le_mul_right u ((Nat.le_add_right C 2).trans
      (Nat.le_mul_of_pos_left _ hB))
  have h0 : 0 ≤ (C:ℤ)*u := by positivity
  have low : |∑ j with 2*e j ≤ -(L:ℤ)*u, (2:ℝ)^e j * (v j : ℝ)| ≤
      2 ^ (-(2*(B:ℤ)*(C+2)*u)) := by
    refine abs_sum_le_two_zpow (e:=-(3*(B:ℤ)*(C+2)*u)) (b:=C*u) ?_
      ((card_filter_le ..).trans (by simpa using hc)) ?_
    · intro i hi
      apply abs_mul_le_two (abs_two_zpow_le _) (b:=((C*u:ℕ):ℤ))
      · rw [zpow_natCast]; exact_mod_cast hv i
      push_cast
      linarith [(mem_filter.mp hi).2]
    push_cast
    linarith
  refine ⟨low.trans (zpow_le_zpow_right₀ (by norm_num) (by linarith)),?_⟩
  rw [← sum_filter_add_sum_filter_not univ (fun j => 2*e j ≤ -(L:ℤ)*u)] at he
  rw [← sub_eq_of_eq_add' he,zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0),mul_two]
  apply (abs_sub ..).trans
  apply add_le_add
  · rwa [← Int.natCast_mul,zpow_natCast]
  exact low.trans (zpow_le_zpow_right₀ (by norm_num) (by linarith))

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

open Finset
variable {I : Type}
variable [Fintype I] [DecidableEq I] {J : I → Type} [∀ i, Fintype (J i)]
variable (f : (i : I) → J i → ℝ) (low : (i : I) → J i → Prop) [∀ i, DecidablePred (low i)]

def lowSet (j : ∀ i, J i) := univ.filter fun i => low i (j i)

set_option maxHeartbeats 4000000 in
lemma group_lowSet (S : Finset I) :
    (∑ j : ∀ i, J i with lowSet low j = S, ∏ i, f i (j i)) =
      ∏ i, ∑ j with (low i j ↔ i ∈ S), f i j := by
  simp only [sum_filter,Fintype.prod_sum,Fintype.prod_ite_zero]
  refine sum_congr rfl fun j _ => ?_
  simp [lowSet,Finset.ext_iff]

set_option maxHeartbeats 4000000 in
lemma tail_bound (bad : Finset I → Prop) [DecidablePred bad] (a cost b : ℤ)
    (lo : ∀ i, |∑ j with low i j, f i j| ≤ 2^(a-cost))
    (hi : ∀ i, |∑ j with ¬low i j, f i j| ≤ 2^a)
    (fee : ∀ S, bad S → (Fintype.card I:ℤ)*(a+1) - S.card * cost ≤ b) :
    |∑ j : ∀ i, J i with bad (lowSet low j), ∏ i, f i (j i)| ≤ 2^b := by
  let m := Fintype.card I
  let u := univ.filter fun j => bad (lowSet low j)
  have fiber (S) (h : bad S) :
      u.filter (fun j => lowSet low j = S) = univ.filter (fun j => lowSet low j = S) := by
    ext j
    simp [u]
    exact fun e => e.symm ▸ h
  have part (S) (h : bad S) :
      |∑ j ∈ u with lowSet low j = S, ∏ i, f i (j i)| ≤ 2^(b-m) := by
    rw [fiber S h,group_lowSet]
    apply abs_prod_le_two_zpow (e:=fun i => a - if i ∈ S then cost else 0)
    · intro i _
      by_cases e : i ∈ S
      · simpa [e] using lo i
      simpa [e] using hi i
    rw [sum_sub_distrib,← sum_filter]
    simpa using show (Fintype.card I : ℤ)*a - S.card * cost ≤ b - m by
      dsimp [m]; linarith [fee S h]
  rw [← sum_fiberwise_of_maps_to (t:=univ.filter bad) (g:=lowSet low)
    (fun j hj => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩)]
  refine abs_sum_le_two_zpow (b:=m) (fun S h => part S (mem_filter.mp h).2) ?_ (by omega)
  simpa [m] using card_le_card (filter_subset bad univ)

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

open Finset
variable {I : Type}

variable [Fintype I] {C L u N : ℕ} {d : ℤ}

set_option maxHeartbeats 4000000 in
lemma too_deep (x : I → ℝ) (h : Fintype.card I ≤ N) (size : ∀ i, |x i| ≤ 2^(C*u))
    (a : 2*C ≤ L) (deep : ¬ -(L:ℤ)*u*N ≤ d) :
    Near (err (C*u*N)) (2^d * ∏ i, x i) 0 := by
  apply Near.of_abs
  rw [sub_zero,err_eq_zpow]
  apply abs_mul_le_two (abs_two_zpow_le d) (b:=((C*u*N:ℕ):ℤ))
  · apply abs_prod_le_two_zpow (e:=fun _ => ((C*u:ℕ):ℤ))
    · intro i _
      rw [zpow_natCast]
      exact size i
    rw [sum_const,nsmul_eq_mul,card_univ,mul_comm]
    exact_mod_cast Nat.mul_le_mul_left _ h
  have hL : 2*(C:ℤ)*u*N ≤ L*u*N := by
    exact_mod_cast Nat.mul_le_mul_right N (Nat.mul_le_mul_right u a)
  push_cast
  linarith

set_option maxHeartbeats 4000000 in
lemma low_set_cost {B : ℕ} (h : Fintype.card I ≤ N) (hu : 0 < u)
    (S : Finset I) (e : ¬ B*S.card ≤ N) :
    (Fintype.card I:ℤ)*((C:ℤ)*u+1+1) - S.card*(2*(B:ℤ)*(C+2)*u) ≤ -((C*u*N:ℕ):ℤ) := by
  have a : (N:ℤ) ≤ B*S.card := by exact_mod_cast (lt_of_not_ge e).le
  have i : (Fintype.card I:ℤ) ≤ N := by exact_mod_cast h
  have h1 := mul_le_mul_of_nonneg_right a (show 0 ≤ ((C:ℤ)+2)*u by positivity)
  have h2 := mul_le_mul_of_nonneg_right i (show 0 ≤ (C:ℤ)*u+1+1 by positivity)
  have h3 := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ u by omega) (show (0:ℤ) ≤ N by positivity)
  push_cast
  linarith

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

open Finset
variable {I : Type}
variable [Fintype I] [DecidableEq I] {J : I → Type} [∀ i, Fintype (J i)]

set_option maxHeartbeats 4000000 in
theorem clip_prod (B C L u N : ℕ) (d : ℤ) (e v : (i : I) → J i → ℤ) (x : I → ℝ)
    (hB : 0 < B) (hu : 0 < u) (hL : 8*B*(C+2) ≤ L)
    (hd : d ≤ 0) (hI : Fintype.card I ≤ N)
    (hJ : ∀ i, Fintype.card (J i) ≤ 2^(C*u))
    (hx : ∀ i, |x i| ≤ 2^(C*u))
    (hv : ∀ i j, |v i j| ≤ 2^(C*u))
    (he : ∀ i, x i = ∑ j, 2 ^ e i j * (v i j : ℝ)) :
    Near (err (C*u*N)) (2 ^ d * ∏ i, x i)
      (∑ j : ∀ i, J i with Clip B L u N d (fun i => e i (j i)),
        2 ^ (d + ∑ i, e i (j i)) * ((∏ i, v i (j i) : ℤ) : ℝ)) := by
  by_cases depth : -(L:ℤ)*u*N ≤ d
  swap
  · simp only [Clip,depth,false_and,filter_false,sum_empty]
    exact too_deep x hI hx ((Nat.mul_le_mul (by omega) (by omega)).trans hL) depth
  let low (i) (j : J i) := 2*e i j ≤ -(L:ℤ)*u
  let good (j : ∀ i, J i) := B * (lowSet low j).card ≤ N
  let f (i) (j : J i) : ℝ := 2^e i j * (v i j : ℝ)
  let t (j : ∀ i, J i) : ℝ := 2^(d+∑ i, e i (j i)) * ((∏ i, v i (j i) : ℤ) : ℝ)
  have eval (j) : t j = 2^d * ∏ i, f i (j i) := by
    simp only [t,f,prod_mul_distrib,prod_two_zpow,Int.cast_prod,
      zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),mul_assoc]
  have full : 2^d * ∏ i, x i = ∑ j, t j := by
    simp_rw [eval,← mul_sum,he,Fintype.prod_sum]
    rfl
  have factors (i) := factor_bounds B C L u hB hL _ _ _ (hx i) (hv i) (hJ i) (he i)
  have tail : |∑ j with ¬good j, ∏ i, f i (j i)| ≤ 2^(-((C*u*N:ℕ):ℤ)) :=
    tail_bound f low (fun S => ¬B*S.card ≤ N) _ _ _
      (fun i => (factors i).1) (fun i => (factors i).2) (low_set_cost hI hu)
  have a : Near (err (C*u*N)) (2^d * ∏ i, x i) (∑ j with good j, t j) := by
    apply Near.of_abs
    rw [full,← sum_filter_add_sum_filter_not univ good,add_sub_cancel_left,err_eq_zpow]
    simp_rw [eval,← mul_sum]
    exact abs_mul_le_two (abs_two_zpow_le _) tail (add_le_of_nonpos_left hd)
  have b := Near.omit_pos_sum (univ.filter good) (fun j => d+∑ i, e i (j i)) (fun j => ∏ i, v i (j i))
  rw [filter_filter] at b
  simpa only [Clip,depth,true_and,add_zero,good,lowSet,low,t] using a.trans b

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params

open CutDeck
variable (p : Params)
variable {D I : Type} [Fintype I] {N S w : ℕ} {G : CostGate D} {j : ℤ}

set_option maxHeartbeats 4000000 in
lemma joint_value [DecidableEq I] {Y : Type} [Fintype Y]
    {J : I → Type} [∀ i, Fintype (J i)]
    (q : I → D → ℤ) (m : I → ℕ) (e : (i : I) → J i → ℤ)
    (x : Y → I → ℤ) (v : Y → (i : I) → J i → ℤ)
    (hw : 0 < w) (hg : GateOK G S) (ha : G.Accept j (∑ i, q i))
    (hm : ∑ i, m i ≤ N) (hc : Fintype.card I ≤ N)
    (hy : Fintype.card Y ≤ 2^(2 * p.bits w * N))
    (hj : ∀ i, Fintype.card (J i) ≤ 2^(p.C * patchBits w))
    (hx : ∀ y i, |x y i| ≤ 2^(p.C * patchBits w))
    (hv : ∀ y i z, |v y i z| ≤ 2^(p.C * patchBits w))
    (hex : ∀ y i, (x y i : ℝ) = ∑ z, (2:ℝ) ^ e i z * v y i z) :
    Near (err (4 * patchBits w * N))
      (G.coeff j (∑ i, q i) * ((∑ y, ∏ i, x y i : ℤ) : ℝ))
      (∑ z : ∀ i, J i, (p.gate w N G).coeff j (∑ i, p.tariff w G (q i) (m i) (e i (z i))) *
        ((∑ y, ∏ i, v y i (z i) : ℤ) : ℝ)) := by
  have budget : 2 * p.bits w * N + 4 * patchBits w * N ≤ p.C * patchBits w * N := by
    unfold C bits
    ring_nf
    omega
  simp_rw [Int.cast_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Near.sum_budget ?_ (by simpa using hy) budget
  intro y _
  have step := clip_prod p.B p.C p.L (patchBits w) N _ e (v y)
    (fun i => (x y i : ℝ)) p.bpos (Nat.mul_pos (by decide) hw) p.largeL (hg.nonpos ha)
    hc hj (fun i => by exact_mod_cast hx y i) (hv y) (hex y)
  rw [Finset.sum_filter] at step
  simp only [CostGate.coeff,accept_sum,exponent_sum,ha,hm,true_and,↓reduceIte,ite_mul,zero_mul]
  rw [Int.cast_prod]
  exact step

end SumProductProof.Grammar.Params

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params.Correct

open CutDeck
variable {p : Params} {D : Type} {b w Z n : ℕ} {U : CutDeck b D p.rate p.K}
variable {G : CostGate D} {A : U.Catalog (Extended D)} (h : p.Correct w Z n G A)
include h

omit h in
set_option maxHeartbeats 4000000 in
lemma factor_bound {s : ℕ} (W : Window b s) (r : W.V → LocalRule)
    (a : ∀ v, (r v).Small (p.bits w)) (n : Nat.card W.V ≤ 12*p.K) (y) :
    |W.part r y| ≤ 2^(p.C * patchBits w) := by
  apply (Map.abs_partition_le _ _ _ _ a).trans
  apply pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
  rw [bits,mul_right_comm]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ n).trans (by unfold C; omega))

set_option maxHeartbeats 4000000 in
lemma factor_old (d : U.Desc) (y) : |d.value y| ≤ 2^(p.C * patchBits w) :=
  factor_bound (p:=p) d.W d.rule (fun v => p.wide h.ready (d.row v))
    ((d.card.trans_le d.small).trans (by omega)) y

set_option maxHeartbeats 4000000 in
lemma factor_alt (d : U.Desc) (i : A.J d) (y) :
    |(A.alt d i).value y| ≤ 2^(p.C * patchBits w) :=
  factor_bound _ _ (h.alt d i).small ((h.alt d i).size.trans (Nat.mul_le_mul_left _ d.small)) y

set_option maxHeartbeats 4000000 in
lemma factor_count (d : U.Desc) : Fintype.card (A.J d) ≤ 2^(p.C * patchBits w) := by
  rw [Fintype.card_fin]
  exact (h.count d).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (by unfold C; omega)))

end SumProductProof.Grammar.Params.Correct

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Step

open CutDeck
variable {p : Params} {D I : Type} {b : I → ℕ}
    {L : ∀ i, CutDeck (b i) D p.rate p.K}
    (A : ∀ i, (L i).Catalog (Extended D)) {x : ∀ i, Fin (b i) → Bool}
variable {c : ∀ i, (L i).Cfg (x i)} (P : ∀ i, (L i).Exhibit (c i))
variable {w Z n N S : ℕ} {G : CostGate D} {j : ℤ} [Fintype I]
variable {A} (h : ∀ i, p.Correct w Z n G (A i))
include h

include P in
set_option maxHeartbeats 4000000 in
lemma fiber (hw : 0 < w) (hg : GateOK G S)
    (ha : G.Accept j (bill c)) (hv : volume p.q c ≤ N) :
    Near (err (4*patchBits w*N))
      (G.coeff j (bill c) * ((∏ i, (L i).weight (c i) : ℤ) : ℝ))
      (∑ u : Fiber A c, (p.gate w N G).coeff j (bill (fun i => (u i).1)) *
        ((∏ i, (A i).output.weight (u i).1 : ℤ) : ℝ)) := by
  rw [← (equiv A P).sum_comp]
  change Near _ _ (∑ z : Choices A P, (p.gate w N G).coeff j (bill (nextTuple A P z)) *
    ((∏ i, (A i).output.weight (nextTuple A P z i) : ℤ) : ℝ))
  simp_rw [bill_next P h,weight_next P h]
  rw [weight_old P h,← sum_cost P]
  exact p.joint_value (J:=J A P) (Y:=Data P w)
    (fun s => (desc P s).cost) (fun s => (desc P s).mass p.q)
    (fun s t => (alt A P s t).e)
    (fun y s => (desc P s).value ((y s.1).get s.2))
    (fun y s t => (alt A P s t).value ((y s.1).get s.2)) hw hg
    (by rwa [sum_cost]) (by rwa [sum_mass]) ((parts_le P).trans hv)
    (data_count P hv) (fun s => (h s.1).factor_count _)
    (fun _ s => (h s.1).factor_old ..) (fun _ s _ => (h s.1).factor_alt ..)
    (fun _ s => (h s.1).exact_expansion ..)

end SumProductProof.Grammar.Step

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar

variable {I D : Type} [Fintype I] {b : I → ℕ} {x : ∀ i, Fin (b i) → Bool}
variable {G : CostGate D} {j : ℤ} {q N : ℕ} {P : ℤ → Prop}

set_option maxHeartbeats 4000000 in
lemma Ready.count {rate K w Z n : ℕ} {L : ∀ i, CutDeck (b i) D rate K}
    (h : ∀ i, Ready (L i) w Z n) (hq : 0 < q) (hK : 0 < K) (hw : 0 < w)
    (hN : ∑ i, b i ≤ N) (A : Finset (∀ i, (L i).Cfg (x i)))
    (hA : ∀ c ∈ A, volume q c ≤ N) : A.card ≤ 2^(2*w*N) := by
  have lim (i) : Nat.card (L i).R ≤ 2^w - 2 :=
    Nat.le_sub_of_add_le ((Nat.le_self_pow hK.ne' _).trans (h i).vocabulary)
  let f (c : A) (i) := (c.val i).rows
  have inj : Function.Injective f :=
    fun _ _ e => Subtype.ext (funext fun i => Knit.Cfg.ext (congrFun e i))
  have bound := card_soups lim inj (n:=N)
    (fun c => (size_le_volume hq c.val).trans (hA _ c.property))
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,Nat.sub_add_cancel (Nat.le_self_pow hw.ne' _),
    ← pow_mul] at bound
  have ni := (card_le_terms fun i => (L i).pos).trans hN
  apply bound.trans
  rw [mul_comm 2 w,mul_assoc,two_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.add_le_add_left ni _))

end SumProductProof.Grammar

end
end

section
noncomputable section
open Classical
namespace SumProductProof

variable {I D : Type} [Fintype I] {b : I → ℕ} {x : ∀ i, Fin (b i) → Bool}
variable {G : CostGate D} {j : ℤ} {q N : ℕ} {P : ℤ → Prop}

set_option maxHeartbeats 4000000 in
lemma Grammar.sum_pi_fiber {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    {A : Type*} [AddCommMonoid A] (π : ∀ i, Y i → X i) (g : (∀ i, Y i) → A) :
    ∑ y, g y = ∑ x : ∀ i, X i, ∑ y : ∀ i, {y // π i y = x i}, g (fun i => (y i).1) := by
  let separate : ((x : ∀ i, X i) × (∀ i, {y // π i y = x i})) ≃
      ∀ i, (x : X i) × {y // π i y = x} :=
    ⟨fun u i => ⟨u.1 i,u.2 i⟩,fun p => ⟨fun i => (p i).1,fun i => (p i).2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [← (separate.trans (Equiv.piCongrRight fun i => Equiv.sigmaFiberEquiv (π i))).sum_comp,
    Fintype.sum_sigma]
  rfl

set_option maxHeartbeats 4000000 in
lemma Deck.bundle_eq (L : ∀ i, Deck (b i) D) (C : CostGate D)
    (x : ∀ i, Fin (b i) → Bool) (j : ℤ) :
    bundleValue (fun i => (L i).full) C x j =
      ∑ c : ∀ i, (L i).Cfg (x i),
        C.coeff j (∑ i, (L i).cost (c i).rows) * ((∏ i, (L i).weight (c i) : ℤ) : ℝ) := by
  unfold bundleValue
  rw [Grammar.sum_pi_fiber (π:=fun i => (L i).proj.cfg)]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [Deck.weight,finsum_eq_sum_of_fintype]
  rw [Fintype.prod_sum,Int.cast_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have eq := Grammar.bill_proj (fun i => (L i).proj) (fun i => (u i).val)
  rw [show (fun i => (L i).proj.cfg (u i).val) = c from funext fun i => (u i).property] at eq
  unfold Grammar.bill at eq
  simp only [eq,CostGate.coeff,ite_mul,zero_mul]

namespace Grammar
set_option maxHeartbeats 4000000 in
lemma Budgeted.on_deck {L : ∀ i, Deck (b i) D} (h : Budgeted (fun i => (L i).full) G x j q N P)
    (c : ∀ i, (L i).Cfg (x i)) (hc : G.Accept j (bill c))
    (hw : ∏ i, (L i).weight (c i) ≠ 0) : volume q c ≤ N := by
  choose u hu using fun i => (L i).lift_weight (Finset.prod_ne_zero_iff.mp hw i (Finset.mem_univ i))
  rw [← funext hu,bill_proj] at hc
  rw [← funext hu,volume_proj]
  exact (h u hc).1
end Grammar

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params.Correct

open CutDeck
variable {p : Params} {D : Type} {b w Z n : ℕ} {U : CutDeck b D p.rate p.K}
variable {G : CostGate D} {A : U.Catalog (Extended D)} (h : p.Correct w Z n G A)
include h

set_option maxHeartbeats 4000000 in
lemma desc_mass (d : U.Desc) : d.mass p.q ≤ p.K * p.q^p.K := by
  let _ := Fintype.ofFinite d.W.V
  rw [Desc.mass,Knit.mass,← d.tab_row,Multiset.map_tab,Multiset.sum_tab]
  apply (Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Nat.pow_le_pow_right p.qpos (h.ready.heat (d.row i))).trans
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_eq_nat_card,d.card]
  exact Nat.mul_le_mul_right _ d.small

set_option maxHeartbeats 4000000 in
lemma desc_cost (d : U.Desc) (i : D) : |d.cost i| ≤ (p.K:ℤ)*Z := by
  let _ := Fintype.ofFinite d.W.V
  rw [Desc.cost,Knit.cost,← d.tab_row,Multiset.map_tab,Multiset.sum_tab,Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun v _ =>
    h.ready.charge (d.row v) i).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_eq_nat_card,d.card]
  exact_mod_cast Nat.mul_le_mul_right Z d.small

set_option maxHeartbeats 4000000 in
lemma charge_bound (hz : p.buffer w ≤ Z) (d : U.Desc) (i : A.J d) (f : Extended D) :
    |A.charge d i f| ≤ ((p.K:ℤ)+2)*Z := by
  unfold buffer at hz
  have a : (p.H+p.M)*patchBits w ≤ Z := by omega
  have e : |(A.alt d i).e| ≤ Z := by
    apply abs_le.mpr
    refine ⟨le_trans ?_ (h.alt d i).lower,(h.alt d i).upper.trans (by exact_mod_cast a)⟩
    rw [neg_mul,neg_le_neg_iff]
    exact_mod_cast (Nat.mul_le_mul_right (patchBits w)
      (p.LH.trans (Nat.le_add_right _ p.M))).trans a
  have m := h.desc_mass d
  have low : (p.B:ℤ)*p.low w (A.alt d i).e ≤ p.B := by
    exact_mod_cast (Nat.mul_le_mul_left _ (p.low_le_one w (A.alt d i).e)).trans (Nat.mul_one _).le
  have nn : (0:ℤ) ≤ p.K*Z := by positivity
  rw [h.charge,tariff,add_mul]
  refine four_bound (fun l => (h.desc_cost d l).trans (by omega)) ?_ ?_ ?_ ?_ _
  · rw [abs_of_nonneg (by positivity)]; omega
  · rw [abs_neg]; exact (h.desc_cost ..).trans (by omega)
  · rw [abs_of_nonneg (by positivity)]; omega
  exact (abs_add_le ..).trans (add_le_add (h.desc_cost ..) (e.trans (by omega)))

end SumProductProof.Grammar.Params.Correct

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params.Correct

open CutDeck
variable {p : Params} {D : Type} {b w Z n : ℕ} {U : CutDeck b D p.rate p.K}
variable {G : CostGate D} {A : U.Catalog (Extended D)} (h : p.Correct w Z n G A)
include h

set_option maxHeartbeats 4000000 in
lemma size {x : Fin b → Bool} (c : A.output.Cfg x) : c.rows.card ≤ 12*n := by
  obtain ⟨P⟩ := exhibit (A.back c)
  obtain ⟨j,e⟩ := A.surj P c rfl
  rw [← e,A.size]
  have a := Finset.sum_le_sum (s:=Finset.univ) fun i _ => (h.alt (P.d i) (j i)).size
  rw [← Finset.mul_sum,P.size] at a
  exact a.trans (Nat.mul_le_mul_left _ (h.ready.size _))

set_option maxHeartbeats 4000000 in
lemma tiles (hw : 12*p.K ≤ w) : Nat.card A.output.R ≤ 2^(6*w) := by
  have d : Nat.card U.Desc ≤ 2^w :=
    (card_desc U).trans ((Nat.pow_le_pow_left (by omega) _).trans h.ready.vocabulary)
  have t : Nat.card A.Tag ≤ 2^w * 2^(2*patchBits w) :=
    card_semidirect d fun i => (Nat.card_fin _).trans_le (h.count i)
  have v (t : A.Tag) : Nat.card (A.win t).V ≤ 2^w := (h.alt t.1 t.2).size.trans
    ((Nat.mul_le_mul_left _ t.1.small).trans (hw.trans Nat.lt_two_pow_self.le))
  apply (card_semidirect t v).trans
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold patchBits; omega)

omit h in
set_option maxHeartbeats 4000000 in
lemma full_records {E : Type} {V : Deck b E} {t m k : ℕ} (a : Nat.card V.R ≤ m)
    (s : ∀ r, V.heat r ≤ t → Nat.card (V.rule r).state ≤ k) :
    Nat.card {r // V.full.heat r ≤ t} ≤ m*k := by
  let g : {r // V.full.heat r ≤ t} → ((r : {r // V.heat r ≤ t}) × (V.rule r.val).state) :=
    fun r => ⟨⟨r.1.1,r.2⟩,r.1.2⟩
  have i : Function.Injective g :=
    Function.LeftInverse.injective (g:=fun z => ⟨⟨z.1.1,z.2⟩,z.1.2⟩) (fun _ => rfl)
  refine (Nat.card_le_card_of_injective _ i).trans (card_semidirect ?_ ?_)
  · exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans a
  exact fun r => s _ r.property

set_option maxHeartbeats 4000000 in
lemma records (hw : 12*p.K ≤ w) (t : ℕ) :
    Nat.card {r // A.output.full.heat r ≤ t} ≤ 2^((t+1)*(2^20*w)) := by
  have s (r : A.output.R) (a : A.output.heat r ≤ t) :
      Nat.card (A.output.rule r).state ≤ 2^(1000*(t+1)*patchBits w) :=
    ((h.alt r.1.1 r.1.2).states r.2).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ a))))
  apply (full_records (h.tiles hw) s).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold patchBits
  ring_nf
  omega

end SumProductProof.Grammar.Params.Correct

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params.Correct

open CutDeck
variable {p : Params} {D : Type} {b w Z n : ℕ} {U : CutDeck b D p.rate p.K}
variable {G : CostGate D} {A : U.Catalog (Extended D)} (h : p.Correct w Z n G A)
include h

set_option maxHeartbeats 4000000 in
lemma well (hw : 12*p.K ≤ w) (hz : p.buffer w ≤ Z) :
    Well A.output.full p.K (2^20*w) ((p.K+2)*Z) (12*n) where
  size c := by simpa using h.size (A.output.proj.cfg c)
  heat r := (h.alt r.1.1.1 r.1.1.2).heat r.1.2
  charge r f := by
    change |A.output.charge ⟨r.1.1,r.1.2⟩ f| ≤ _
    rcases A.charge_cases r.1.1 r.1.2 with e|e
    · rw [e]; push_cast; exact h.charge_bound hz _ _ _
    rw [e,Pi.zero_apply,abs_zero]
    positivity
  records := h.records hw

end SumProductProof.Grammar.Params.Correct

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Step

open CutDeck
variable {p : Params} {D I : Type} {b : I → ℕ}
    {L : ∀ i, CutDeck (b i) D p.rate p.K}
    (A : ∀ i, (L i).Catalog (Extended D)) {x : ∀ i, Fin (b i) → Bool}
variable {c : ∀ i, (L i).Cfg (x i)} (P : ∀ i, (L i).Exhibit (c i))
variable {w Z n N S : ℕ} {G : CostGate D} {j : ℤ} [Fintype I]
variable {A} (h : ∀ i, p.Correct w Z n G (A i))
include h

omit h in
set_option maxHeartbeats 4000000 in
lemma sum_near {Y : Type} [Fintype Y] {f g : Y → ℝ} {n m k : ℕ} (B : Finset Y)
    (a : ∀ y, y ∉ B → f y = 0) (b : ∀ y, y ∉ B → g y = 0)
    (t : ∀ y ∈ B, Near (err n) (f y) (g y)) (card : B.card ≤ 2^k) (cost : k+m ≤ n) :
    Near (err m) (∑ y, f y) (∑ y, g y) := by
  rw [← Finset.sum_subset B.subset_univ (fun y _ => a y),
    ← Finset.sum_subset B.subset_univ (fun y _ => b y)]
  exact Near.sum_budget t card cost

set_option maxHeartbeats 4000000 in
theorem near {Q : ℤ → Prop} (hw : 0 < w) (ht : ∑ i, b i ≤ N) (hg : GateOK G S)
    (hb : Budgeted (fun i => (L i).full) G x j p.q N Q) :
    Near (err (2*N)) (bundleValue (fun i => (L i).full) G x j)
      (bundleValue (fun i => (A i).output.full) (p.gate w N G) x j) := by
  rw [Deck.bundle_eq,Deck.bundle_eq,sum_pi_fiber (fun i => (A i).back)]
  let B := Finset.univ.filter (fun u : ∀ i, (L i).Cfg (x i) =>
    G.Accept j (bill u) ∧ volume p.q u ≤ N)
  have mem (u) : u ∈ B ↔ G.Accept j (bill u) ∧ volume p.q u ≤ N := by simp [B]
  have count := Ready.count (fun i => (h i).ready) p.qpos p.kpos hw ht B
    (fun v e => ((mem v).mp e).2)
  have slack : 2*w*N + 2*N ≤ 4*patchBits w*N := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by unfold patchBits; omega)
  refine sum_near B ?_ ?_ ?_ count slack
  · intro v e
    unfold CostGate.coeff
    split
    next a =>
      have z : ∏ i, (L i).weight (v i) = 0 := by
        by_contra g
        exact e ((mem v).mpr ⟨a,hb.on_deck v a g⟩)
      rw [z,Int.cast_zero,mul_zero]
    exact zero_mul _
  · intro v e
    refine Finset.sum_eq_zero fun u _ => ?_
    unfold CostGate.coeff
    split
    next a => exact (e ((mem v).mpr (descend h u a))).elim
    exact zero_mul _
  intro v e
  obtain ⟨a,r⟩ := (mem v).mp e
  exact fiber (fun i => choice (exhibit (v i))) h hw hg a r

end SumProductProof.Grammar.Step

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params.Plan

variable (p : Params) (m z t : ℕ) (s : Scale)
variable {X : Type} {b : X → ℕ} (S : ∀ a, Slab (b a))
variable {S}
variable {p m z t s} {e : ℕ} (π : p.Plan m z t s e)
include π

set_option maxHeartbeats 4000000 in
lemma advance {r : ℕ} (hr : r < s.T) (u : p.Stage m z t s S r)
    (hb : ∀ a, b a ≤ area m s r) (sep : SepScheme (area m s r) p.rate p.K)
    (hsep : Nat.card sep.alphabet ≤ (area m s r+2)^e) :
    Nonempty (p.Stage m z t s S (r+1)) := by
  have hw := π.basic_width r
  have hw4 : 4 ≤ width t s r := by have := p.kpos; omega
  have pos : 0 < width t s r := by omega
  choose L maps ready using fun a =>
    reset (u.well a) hw4 (hb a) sep hsep (π.labels_ok hr.le u.dim_le)
  choose A h using fun a =>
    p.catalog (ready a) (π.patch _ (start_width t s r)) u.G
  let f a := choice (maps a)
  refine ⟨{
    D := Extended u.D
    dim_le := ?_
    G := p.gate (width t s r) (p.quota z s r) u.G
    ok := p.gate_ok u.ok pos (π.depth_ok hr.le)
    U := fun a => (A a).output.full
    well := ?_
    invariant := ?_ }⟩
  · rw [extended_card]
    exact (Nat.add_le_add_right u.dim_le 4).trans (by unfold dim; omega)
  · intro a
    unfold width cap area
    rw [pow_succ' (2^20:ℕ) r,pow_succ' (p.K+2) r,pow_succ' 12 r,
      mul_assoc (2^20:ℕ),mul_assoc (p.K+2),mul_assoc 12]
    exact (h a).well hw (π.buffer_le_cap hr.le)
  intro I _ a ha x j hj
  obtain ⟨value,budget⟩ := u.invariant a ha x j hj
  have bound := budget.of_proj (fun i => (f (a i)).toProj)
  have ht : 4*p.a*p.K*∑ i, b (a i) ≤ p.quota z s r :=
    (Nat.mul_le_mul_left _ ha).trans (π.terminals_le_quota r)
  have count : ∑ i, b (a i) ≤ p.quota z s r :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide) p.apos) p.kpos)).trans ht
  constructor
  · rw [← Kit.Refines.value (fun i => f (a i))] at value
    have drop := π.quota_drop hr
    exact value.trans_budget (Step.near (fun i => h (a i)) pos count u.ok bound) drop (by omega)
  rw [ite_eq_right (by omega)]
  exact Step.budgeted (fun i => h (a i)) pos ht (p.quota_step _ _ hr).le (π.depth_ok hr.le)

set_option maxHeartbeats 4000000 in
lemma iterate (sep : ∀ n, ∃ s : SepScheme n p.rate p.K, Nat.card s.alphabet ≤ (n+2)^e)
    (hb : ∀ a, 0 < b a) (hs : ∀ a, (S a).Small (s.B m) (s.B t))
    (r : ℕ) (hr : r ≤ s.T) : Nonempty (p.Stage m z t s S r) := by
  induction r with
  | zero => exact π.start hb hs
  | succ r ih =>
    obtain ⟨u⟩ := ih (by omega)
    obtain ⟨scheme,h⟩ := sep (area m s r)
    refine π.advance hr u ?_ scheme h
    intro a
    have bnd : b a ≤ Nat.card (S a).V := by
      simpa using Nat.card_le_card_of_injective _ (S a).panel.root_injective
    apply (bnd.trans (hs a).size).trans
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))

end SumProductProof.Grammar.Params.Plan

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params.Plan

variable (p : Params) (m z t : ℕ) (s : Scale)
variable {X : Type} {b : X → ℕ} (S : ∀ a, Slab (b a))
variable {S}
variable {p m z t s} {e : ℕ} (π : p.Plan m z t s e)
include π

set_option maxHeartbeats 4000000 in
lemma finish (u : p.Stage m z t s S s.T) :
    ∃ g : Compression s z t S, g.Sharp (p.K+2+(t+50)) := by
  have wide : (p.K+1)*width t s s.T+3 ≤ s.B (t+100) :=
    π.final_width.trans (s.B_mono (by omega))
  let g : Compression s z t S := {
    D := u.D
    dim := u.dim_le.trans π.dimensions
    costGate := u.G
    slope := u.ok.slope
    limit := u.ok.limit
    kit := fun a => (u.U a).trim
    tiny := fun a => (u.well a).tiny_trim wide π.final_cap
    near := by
      intro I _ a h x j hj
      rw [Kit.Refines.value (fun i => (u.U (a i)).trimRefines),← p.quota_end]
      exact (u.invariant a h x j hj).1
    bounds := by
      intro I _ a h x j hj c
      change u.G.Accept j (bill c) → _
      intro active
      have bound := (u.invariant a h x j hj).2
      rw [ite_eq_right s.T_pos.ne',quota_end] at bound
      obtain ⟨v,d⟩ := bound.of_proj (fun i => (u.U (a i)).untrim) c active
      exact ⟨(size_le_volume p.qpos c).trans v,d,u.ok.nonpos active⟩ }
  refine ⟨g,u.dim_le,fun a => ((u.well a).trim_counts π.final_width).1,
    fun a => ((u.well a).trim_counts π.final_width).2,?_,?_⟩
  · intro a r
    exact ((u.well a).heat r).trans (by omega)
  intro a r d
  exact ((u.well a).charge r d).trans (by exact_mod_cast p.cap_end t s)

end SumProductProof.Grammar.Params.Plan

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params

variable (p : Params) (m z t : ℕ) (s : Scale)
open Filter Scale

set_option maxHeartbeats 4000000 in
lemma dim_bound : ∀ᶠ s in large, dim s.T ≤ s.T^2 := by
  filter_upwards [large_T 5] with s a
  rw [pow_two]
  exact le_trans (show dim s.T ≤ 5*s.T by unfold dim; omega) (Nat.mul_le_mul_right _ a)

set_option maxHeartbeats 4000000 in
lemma width_slack (a b : ℕ) : ∀ᶠ s in large, a + b * width t s s.T ≤ s.B (t+22) := by
  filter_upwards [large_B (a+b)] with s h
  rw [width_end,show t+22 = 1+(t+21) by omega,s.B_add 1]
  apply le_trans _ (Nat.mul_le_mul_right _ h)
  rw [add_mul]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (s.B_pos _)) _

set_option maxHeartbeats 4000000 in
lemma initial_slack : ∀ᶠ s in large, s.B m * 2^(s.B t) ≤ 2^(s.B (t+1)) := by
  filter_upwards [large_T m,pow_small 2] with s a b
  rw [s.B_eq m,← pow_add,s.B_add]
  have h : m*s.T+1 ≤ s.B 1 :=
    Nat.succ_le_of_lt ((show m*s.T ≤ s.T^2 by rw [pow_two]; gcongr).trans_lt b)
  refine Nat.pow_le_pow_right (by decide) (le_trans ?_ (Nat.mul_le_mul_left _ h))
  rw [mul_add,mul_one]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (s.B_pos _)) _

set_option maxHeartbeats 4000000 in
lemma cap_short : Short (fun s => p.cap t s s.T) :=
  (Short.budget _).smaller fun s => p.cap_end t s

set_option maxHeartbeats 4000000 in
lemma label_slack (e : ℕ) : ∀ᶠ s in large,
    overhead p.K e (area m s s.T) (p.cap t s s.T) (dim s.T) ≤ 2^(s.B 1) := by
  have sz : Short (fun s => area m s s.T) := (Short.const 12).powT.mul (Short.budget m)
  have cert := (((sz.add sz).add (Short.const 2)).pow 1000).mul ((sz.add (Short.const 2)).pow e)
  have ints := (((Short.const 2).mul (p.cap_short t)).add (Short.const 1)).power dim_bound
  have prof := (sz.add (Short.const 1)).mul ((Short.const 2).mul ((Short.const (p.K+1)).mul ints))
  have l := prof.mul cert
  exact (((l.mul ((l.mul (Short.const 4)).pow 4)).add (Short.const 2)).pow p.K).tight

set_option maxHeartbeats 4000000 in
lemma depth_slack : ∀ᶠ s in large, p.depth (width t s s.T) (p.quota z s 0) ≤ s.D := by
  have x := (Short.const (2*p.L)).mul ((Short.const 2).mul (Short.budget (t+21)))
  have y := (Short.const p.a).powT.mul ((Short.budget z).mul (Short.budget 1))
  filter_upwards [(x.mul y).tight] with s h
  have a : 2^(s.B 1) ≤ s.N := Nat.pow_le_pow_right (by decide) (s.B_mono (by decide))
  rw [width_end,depth,patchBits,quota,terminals,Nat.sub_zero,Scale.D,pow_two]
  apply le_trans _ (Nat.mul_le_mul_left s.N (h.trans a))
  exact le_of_eq (by ac_rfl)

end SumProductProof.Grammar.Params

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params

variable (p : Params) (m z t : ℕ) (s : Scale)
open Filter Scale

set_option maxHeartbeats 4000000 in
theorem plan (e : ℕ) (a : p.a = 2^(m+20000))
    (patch : ∀ᶠ w in atTop, Patch.CanExpand p.K p.M p.L p.H w) :
    ∀ᶠ s in large, p.Plan m z t s e := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp patch
  filter_upwards [large_B (4*p.a*p.K),initial_slack m t,large_B (12*p.K),
    width_slack t (p.K*p.q^p.K+p.B) ((p.H+p.M)*2),depth_slack p z t,
    label_slack p m t e,large_B k,dim_bound,pow_small 2,width_slack t 3 (p.K+1),
    (cap_short p t).tight] with s reserve ini basic buf depth labels wk n small bits charges
  have h : s.B 1 ≤ s.B (t+1) := s.B_mono (by omega)
  refine ⟨a,reserve,ini,basic.trans h,?_,depth,labels.trans (Nat.pow_le_pow_right (by decide) h),
    ?_,n.trans small.le,by rwa [add_comm],charges⟩
  · rw [buffer,patchBits,← mul_assoc]
    exact buf.trans (s.B_mono (by omega))
  intro w hw
  exact hk _ (((wk.trans h).trans hw).trans (by unfold patchBits; omega))

end SumProductProof.Grammar.Params

end
end

section
noncomputable section
open Classical
namespace SumProductProof

open Grammar Filter
set_option maxHeartbeats 4000000 in
theorem sharp_compression (patch : PatchRule) (m z t : ℕ) :
    ∃ c : ℕ, ∀ᶠ s in Scale.large,
      ∀ {A : Type} {b : A → ℕ} (S : ∀ a, Slab (b a)), (∀ a, 0 < b a) →
        (∀ a, (S a).Small (s.B m) (s.B t)) →
          ∃ u : Compression s z t S, u.Sharp c := by
  let a := 2^(m+20000)
  obtain ⟨K,e,pos,sep⟩ := Separator.separator (100*a)
  obtain ⟨M,_,h⟩ := patch K
  let p : Params := ⟨a,K,M,Nat.pow_pos (by decide),pos⟩
  refine ⟨p.K+2+(t+50),?_⟩
  have π := p.plan m z t e rfl (h _ _ p.ML (p.ML.trans_le p.LH))
  filter_upwards [π] with s v
  intro A b S hb hs
  obtain ⟨u⟩ := v.iterate sep hb hs s.T le_rfl
  exact v.finish u

def HasCompression : Prop :=
  ∀ m z t : ℕ, 100 ≤ t →
    ∃ T, ∀ s : Scale, T ≤ s.T →
      ∀ {A : Type} {b : A → ℕ} (S : ∀ a, Slab (b a)), (∀ a, 0 < b a) →
        (∀ a, (S a).Small (s.B m) (s.B t)) →
          Nonempty (Compression s z t S)

set_option maxHeartbeats 4000000 in
theorem patch_compression (patch : PatchRule) : HasCompression := by
  intro m z t _
  obtain ⟨c,h⟩ := sharp_compression patch m z t
  obtain ⟨u,a⟩ := Scale.threshold h
  refine ⟨u,?_⟩
  intro s hs A b S hb small
  obtain ⟨r,_⟩ := a s hs S hb small
  exact ⟨r⟩

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First

open Grammar
variable {s : Scale} [s.Ample]

abbrev Packet (A : Slab s.ports) := Compression s z₁ 100 (fun _ : Unit => A)
variable {A : Slab s.ports}

def total (u : Packet A) (x : s.Input) : ℝ :=
  ∑ a : s.Setting, bundleValue (fun _ : s.pid => u.kit ()) u.costGate (s.words x a) (s.power a)

set_option maxHeartbeats 4000000 in
lemma joint_error (u : Packet A) {F : Host s} (h : Handles A F) (x : s.Input) :
    Near (1/4) (F.val x) (total u x) := by
  rw [s.evaluate_settings h x,total, show (1/4:ℝ) = err 2 by norm_num [err]]
  apply Near.sum_budget (fun a _ => u.near (fun _ : s.pid => ()) s.all_ports _ _ (s.power_nonpos a))
    (by rw [Finset.card_univ]; exact s.settings x)
  have h2 : 2 ≤ s.N*s.B z₁ :=
    (s.two_B.trans (s.B_mono (by decide : 1 ≤ z₁))).trans (Nat.le_mul_of_pos_left _ s.N_pos)
  exact (Nat.add_le_add_left h2 _).trans
    ((mul_two _).symm.le.trans (Nat.mul_le_mul_left _ s.two_B))

end SumProductProof.First

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First

variable {s : Scale} {A : Slab s.ports}
def library (u : Packet A) : Library s where
  D := u.D
  L := u.kit ()
  C := u.costGate

structure Narrow (B : Library s) : Prop where
  dim : Nat.card B.D ≤ s.B 1
  records : Nat.card B.L.R ≤ 2^(s.B 200)
  charge : ∀ r d, |B.L.charge r d| ≤ 2^(s.B 1)
  slope : ∀ d, |B.C.slope d| ≤ 1
  limit : ∀ d, |B.C.limit d| ≤ s.D

set_option maxHeartbeats 4000000 in
lemma narrow (u : Packet A) : Narrow (library u) :=
  ⟨u.dim,(u.tiny ()).records,(u.tiny ()).charge,u.slope,u.limit⟩

variable [s.Ample]
set_option maxHeartbeats 4000000 in
lemma feasible (u : Packet A) : (library u).Feasible := by
  intro x t a
  obtain ⟨le,lo,hi⟩ := u.bounds (fun _ : s.pid => ()) s.all_ports (s.words x t.1)
    _ (s.power_nonpos t.1) t.2 a
  refine ⟨le.trans ?_,lo,hi⟩
  rw [mul_assoc,← s.B_add]
  exact Nat.mul_le_mul_left _ (s.B_mono (by decide))

set_option maxHeartbeats 4000000 in
lemma approx {M R K : ℕ} (u : Packet A) (P : LabelData (library u) M R K)
    {F : Host s} (h : Handles A F) (x : s.Input) :
    Near (1/4) (F.val x) (P.soup.val x) := by
  rw [P.exact_sum (feasible u)]
  exact joint_error u h x

end SumProductProof.First

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.Library

open Separator Separator.Fast Codec
variable {s : Scale} (B : Library s)

abbrev code := s.headerCodec.prod (tiny B.L.R)
abbrev ar (s : Scale) := s.B 400

set_option maxHeartbeats 4000000 in
lemma short (h : Narrow B) : (tiny B.L.R).len ≤ s.B 200 := by
  rw [len_tiny,Nat.clog_le_iff_le_pow (by decide)]
  exact h.records

set_option maxHeartbeats 4000000 in
lemma code_len (h : Narrow B) : B.code.len ≤ 10*s.L := by
  rw [code,len_prod]
  have := (B.short h).trans (s.B_mono (show 200 ≤ 10000 by decide))
  have := s.header_len
  have := s.B_pos 10000
  unfold Scale.L at *
  omega

def number (h : Narrow B) : B.Row ↪ Fin (names s) :=
  B.code.encNat.trans (Fin.castLEEmb (Nat.pow_le_pow_right (by decide) (B.code_len h)))

def tag (h : Narrow B) : LabelData B (names s) (s.B shrinkBy) (s.B maxPart) :=
  ⟨scale_scheme s (names s),B.number h⟩

set_option maxHeartbeats 4000000 in
lemma name_easy (h : Narrow B) {σ : Type} {D : Signals σ} {w k : ℕ} {x : σ → B.Row}
    (u : B.code.Easy w D k x) :
    (fin (names s)).Easy w D k (fun t => (B.tag h).name (x t)) :=
  u.encNat.renumber (Nat.pow_le_pow_right (by decide) (B.code_len h))

variable [s.Ample]
set_option maxHeartbeats 4000000 in
lemma code_fast (h : Narrow B) : B.code.Fast (ar s) (s.B 10040) := by
  refine (s.fast_headerCodec.prod (fast_tiny _)).mono ?_
  have a := B.short h
  rw [len_tiny] at a
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

end SumProductProof.First.Library

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.Library

open Separator Separator.Fast Codec
variable {s : Scale} (B : Library s)

variable {σ : Type} {D : Signals σ} {r : σ → B.Row}

set_option maxHeartbeats 4000000 in
lemma table (h : Narrow B) (v : (tiny B.L.R).Easy (ar s) D 0 (fun t => (r t).2))
    (p : B.L.R → Prop) : Test (ar s) D 1 (fun t => p (r t).2) := by
  simpa only [Nat.mul_zero,Nat.zero_add] using
    v.tableTest ((B.short h).trans (s.B_mono (by decide : 200 ≤ 400))) p

set_option maxHeartbeats 4000000 in
lemma read_bit (h : Narrow B) (v : B.code.Easy (ar s) D 0 r) :
    Bit (ar s) D 1 (fun t => B.L.bit (r t).2) := by
  simpa only [Nat.mul_zero,Nat.zero_add] using
    v.snd.tableBit ((B.short h).trans (s.B_mono (by decide : 200 ≤ 400))) B.L.bit

variable [s.Ample]
set_option maxHeartbeats 4000000 in
lemma reads_easy (h : Narrow B) (v : B.code.Easy (ar s) D 0 r) :
    Test (ar s) D (s.B 10020) (fun t => B.Reads (r t)) := by
  have each (i : Fin s.headLen) :=
    (B.table h (r:=r) v.snd (fun u => B.L.terminal u = some (s.slotH i))).imp
      ((B.read_bit h v).eq (v.fst ((Finite.equivFin _).symm i)))
  refine (Test.all each).mono ?_
  rw [Nat.card_fin]
  have a : s.headLen ≤ s.B 10010 := s.header_len.trans (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

abbrev dartCode := (tiny B.L.R).prod Codec.port

set_option maxHeartbeats 4000000 in
lemma port_test (h : Narrow B) {d e : σ → Dart B.L.R}
    (a : B.dartCode.Easy (ar s) D 0 d) (b : B.dartCode.Easy (ar s) D 0 e)
    (p : Dart B.L.R → Dart B.L.R → Prop) : Test (ar s) D 1 (fun t => p (d t) (e t)) := by
  have sh : (B.dartCode.prod B.dartCode).len ≤ ar s := by
    rw [dartCode,len_prod,len_prod,len_port]
    have z := B.short h
    (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)
  simpa only [Nat.mul_zero,Nat.zero_add] using (a.prod b).tableTest sh (fun z => p z.1 z.2)

end SumProductProof.First.Library

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.Library

open Separator Separator.Fast Codec
variable {s : Scale} (B : Library s)

variable [s.Ample] {σ : Type} {D : Signals σ}
set_option maxHeartbeats 4000000 in
lemma link_easy (h : Narrow B) {d e : σ → Dart B.Row}
    (a : (B.code.prod Codec.port).Easy (ar s) D 0 d)
    (b : (B.code.prod Codec.port).Easy (ar s) D 0 e) :
    Test (ar s) D (s.B 20100) (fun t => B.Link (d t) (e t)) := by
  have small := B.port_test h (d:=fun t => B.strip (d t)) (e:=fun t => B.strip (e t))
    (a.fst.snd.prod a.snd) (b.fst.snd.prod b.snd)
  have same := (small B.inner).and (b.fst.fst.eq a.fst.fst)
  have across (i) := (small (fun v w => B.outer v w i)).and
    ((b.fst.fst.fst.eq (s.easy_neighbor a.fst.fst.fst i)).and
      (b.fst.fst.snd.snd.eq a.fst.fst.snd.snd))
  refine (same.or (Test.ex across)).mono ?_
  have x : s.headerCodec.len ≤ s.B 10010 := s.header_len.trans (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))
  have y : s.pinCodec.len ≤ s.B 10010 := s.pin_len.trans (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))
  rw [Nat.card_fin,s.pid_len]
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma check_easy (h : Narrow B) {e : σ → Env B.Row}
    (a : B.code.env.Easy (ar s) D 0 e) :
    Test (ar s) D (s.B 20200) (fun t => B.check (e t)) := by
  have t (i : Port) := B.link_easy h (d:=fun t => ((e t).self,i)) (a.self.prod (.const i)) (a.nbr i)
  refine ((B.reads_easy h a.self).and (Test.all t)).mono ?_
  rw [Nat.card_fin]
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

end SumProductProof.First.Library

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.Library

open Separator Separator.Fast Codec
variable {s : Scale} (B : Library s)

abbrev color := B.code.prod (stampCode s)
abbrev rowCode (h : Narrow B) : Codec (B.tag h).Row :=
  B.color.env.subtype (B.tag h).legal

set_option maxHeartbeats 4000000 in
lemma key_read (h : Narrow B) :
    (fin (names s)).Easy (ar s) (B.rowCode h).src 0 (B.tag h).key := by
  have data := (Easy.id (w:=ar s) (k:=0) (B.rowCode h)).val.self.snd
  have e := (stampKey s (k:=0) (w:=ar s)).comp data
  rw [Nat.mul_zero,Nat.zero_add] at e
  exact e

variable [s.Ample]
set_option maxHeartbeats 4000000 in
lemma color_len (h : Narrow B) : B.color.len ≤ s.B 10100 := by
  rw [color,len_prod]
  have a : B.code.len ≤ s.B 10020 := (B.code_len h).trans (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))
  have z := stampLen s
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma row_len (h : Narrow B) : (B.rowCode h).len ≤ s.B 10200 := by
  change B.color.env.len ≤ _
  rw [len_env]
  have := B.color_len h
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma license (h : Narrow B) :
    Test (ar s) B.color.env.src (s.B 951000) (B.tag h).legal := by
  have u := Easy.id (w:=ar s) (k:=0) B.color.env
  have g : B.code.env.Easy (ar s) B.color.env.src 0 (Env.map Prod.fst) :=
    easy_env_iff.mpr ⟨u.self.fst,fun i => (u.nbr i).fst.fst.prod (u.nbr i).snd⟩
  have f : ((fin (names s)).prod (stampCode s)).env.Easy (ar s) B.color.env.src 0
      (Env.map (B.tag h).label) :=
    easy_env_iff.mpr ⟨(B.name_easy h u.self.fst).prod u.self.snd,
      fun i => ((B.name_easy h (u.nbr i).fst.fst).prod (u.nbr i).fst.snd).prod (u.nbr i).snd⟩
  refine ((B.check_easy h g).and ((stampTest s).comp f)).mono ?_
  rw [Nat.mul_zero,Nat.zero_add]
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma row_fast (h : Narrow B) : (B.rowCode h).Fast (ar s) (s.B 952000) := by
  have raw := ((B.code_fast h).prod (stampFast s)).env
  refine (raw.restrict ((B.license h).congr ?_)).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))
  intro x
  exact ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩,by rintro ⟨r,rfl⟩; exact r.2⟩

end SumProductProof.First.Library

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.Library

open Separator Separator.Fast Codec
variable {s : Scale} (B : Library s)

variable [s.Ample]

set_option maxHeartbeats 4000000 in
lemma room_for_entries (s : Scale) [s.Ample] : 3*s.D ≤ 2^(s.B 10020) := by
  have e : s.D = 2^(2*s.L) := by rw [Scale.D,Scale.N,← pow_mul,mul_comm]
  rw [e]
  refine (Nat.mul_le_mul_right _ (by decide : 3 ≤ 2^2)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma raw_abs (h : Narrow B) (r : B.Row) (d : B.D) : (B.L.charge r.2 d).natAbs ≤ s.D := by
  have a : 2^(s.B 1) ≤ s.D :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (s.B_mono (show 1 ≤ 10000 by decide))).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) s.N)
  have c := h.charge r.2 d
  rw [← Int.natCast_natAbs] at c
  exact (Int.ofNat_le.mp c).trans a

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma scaled_abs (h : Narrow B) (i : s.Pin) (d : B.D) :
    (B.C.slope d * (-(i.val : ℤ))).natAbs ≤ s.D := by
  rw [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
  have e := h.slope d
  rw [← Int.natCast_natAbs] at e
  exact (Nat.mul_le_mul (show (B.C.slope d).natAbs ≤ 1 by omega)
    (Nat.le_of_lt_succ i.isLt)).trans (one_mul _).le

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma adjust_abs (h : Narrow B) (i : s.Pin) (d : B.D) :
    (B.adjust i d).natAbs ≤ 2*s.D := by
  have a := B.scaled_abs h i d
  have e := h.limit d
  rw [← Int.natCast_natAbs] at e
  unfold adjust
  omega

set_option maxHeartbeats 4000000 in
lemma power_abs (h : Narrow B) (r : B.Row) :
    (B.power r).natAbs ≤ 2^(s.B 10020) := by
  have a := B.raw_abs h r B.C.τ
  have b := r.1.2.2.isLt
  apply le_trans _ (room_for_entries s)
  unfold power
  split <;> omega

set_option maxHeartbeats 4000000 in
lemma delta_abs (h : Narrow B) (r : B.Row) (d : B.D) :
    (B.delta r d).natAbs ≤ 2^(s.B 10020) := by
  apply le_trans _ (room_for_entries s)
  have a := B.raw_abs h r d
  have b := B.adjust_abs h r.1.2.2 d
  rw [delta,Pi.add_apply]
  split
  · omega
  · rw [Pi.zero_apply]
    omega

end SumProductProof.First.Library

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.Library

open Separator Separator.Fast Codec
variable {s : Scale} (B : Library s)
variable {σ : Type} {D : Signals σ} {r : σ → B.Row}
variable (h : Narrow B) (v : B.code.Easy (ar s) D 0 r)
include h v

set_option maxHeartbeats 4000000 in
lemma digit_record (p : B.L.R → ℤ) : Digits (ar s) D 1 (fun t => p (r t).2) := by
  intro j
  have a := v.snd.tableBit ((B.short h).trans (s.B_mono (show 200 ≤ 400 by decide)))
    (fun x => (p x).testBit j)
  rw [Nat.mul_zero,Nat.zero_add] at a
  exact a

variable [s.Ample]
set_option maxHeartbeats 4000000 in
lemma anchor_test : Test (ar s) D (s.B 10010) (fun t => B.anchor (r t)) := by
  refine ((B.table h (r:=r) v.snd B.first).and (v.fst.fst.eq_const s.zeroID)).mono ?_
  rw [s.pid_len]
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

omit h in
set_option maxHeartbeats 4000000 in
lemma negative_pin :
    Digits (ar s) D (s.B 10100) (fun t => -((r t).1.2.2.val : ℤ)) := by
  have b (t) : ((0:ℤ) - (r t).1.2.2.val).natAbs ≤ 2^(s.B 10020) := by
    refine le_trans ?_ (room_for_entries s)
    have z := (r t).1.2.2.isLt
    omega
  have u := (Digits.const (k:=0) 0).sub v.fst.snd.snd.fin_val.cast _ b
  simp only [zero_sub] at u
  exact u.mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))

set_option maxHeartbeats 4000000 in
lemma power_bits : Digits (ar s) D (s.B 40000) (fun t => B.power (r t)) := by
  have z := Digits.ite (B.anchor_test h v) (B.negative_pin v) (.const (k:=0) 0)
  refine ((B.digit_record h v (fun u => B.L.charge u B.C.τ)).add z _
    (fun t => B.power_abs h (r t))).mono ?_
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

end SumProductProof.First.Library

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.Library

open Separator Separator.Fast Codec
variable {s : Scale} (B : Library s)
variable {σ : Type} {D : Signals σ} {r : σ → B.Row}
variable (h : Narrow B) (v : B.code.Easy (ar s) D 0 r)
include h v

variable [s.Ample]
set_option maxHeartbeats 4000000 in
lemma adjust_bits (d : B.D) :
    Digits (ar s) D (s.B 40000) (fun t => B.adjust (r t).1.2.2 d) := by
  have z := (Digits.const (k:=0) (B.C.slope d)).mul (B.negative_pin v) (s.B 10020)
    (fun t => (B.scaled_abs h (r t).1.2.2 d).trans (by
      apply le_trans _ (room_for_entries s)
      omega))
  refine (z.sub (.const (k:=0) (B.C.limit d)) (s.B 10020) (fun t =>
    (B.adjust_abs h (r t).1.2.2 d).trans (le_trans (by omega) (room_for_entries s)))).mono ?_
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma delta_bits (d : B.D) :
    Digits (ar s) D (s.B 60000) (fun t => B.delta (r t) d) := by
  have z := Digits.ite (B.anchor_test h v) (B.adjust_bits h v d) (.const (k:=0) 0)
  have eq (t) : B.L.charge (r t).2 d +
      (if B.anchor (r t) then B.adjust (r t).1.2.2 d else 0) = B.delta (r t) d := by
    rw [delta,Pi.add_apply]
    split <;> rfl
  exact (((B.digit_record h v (fun u => B.L.charge u d)).add z (s.B 10020)
    (by intro t; rw [eq]; exact B.delta_abs h _ d)).congr eq).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))

end SumProductProof.First.Library

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.Library

open Separator Separator.Fast Codec
variable {s : Scale} (B : Library s)
open LabelData
variable (h : Narrow B)

abbrev markCode (s : Scale) := bool.prod (Soup.inputCodec s)
abbrev pointCode := B.color.prod Codec.port
abbrev pairCode := B.pointCode.prod B.pointCode
abbrev addrCode := (markCode s).sum ((tiny B.D).sum B.pairCode)

set_option maxHeartbeats 4000000 in
lemma emit_outerPart (b : Bool) :
    B.addrCode.Easy (ar s) (Soup.inputCodec s).src 0 (fun a => (B.tag h).outerPart a b) :=
  ((Easy.const b).prod (.id _)).inl

set_option maxHeartbeats 4000000 in
lemma emit_wire (i : Port) :
    B.pairCode.Easy (ar s) (B.rowCode h).src 0 (fun r => (B.tag h).wire r i) := by
  have e := (Easy.id (w:=ar s) (k:=0) (B.rowCode h)).val
  exact (e.self.prod (.const i)).prod (e.nbr i)

set_option maxHeartbeats 4000000 in
lemma emit_dst (i : Entries B) :
    B.addrCode.Easy (ar s) (B.rowCode h).src 0 (fun r => (B.tag h).whereTo r i) := by
  rcases i with b | (d | ⟨j,b⟩)
  · have e := (Easy.id (w:=ar s) (k:=0) (B.rowCode h)).val.self.fst.fst
    exact ((Easy.const b).prod (e.fst.prod e.snd.fst)).inl
  · exact (Easy.const d).inl.inr
  · have u := B.emit_wire h j
    cases b
    · exact (u.snd.prod u.fst).inr.inr
    · exact u.inr.inr

variable [s.Ample]
include h
set_option maxHeartbeats 4000000 in
lemma addr_len : B.addrCode.len ≤ s.B 20000 := by
  have e : (tiny B.D).len ≤ s.B 2 := by
    rw [len_tiny]
    exact Scale.local_log h.dim (by decide)
  have c := stampLen s
  have t := B.short h
  have u : s.pinCodec.len ≤ s.B 10010 := s.pin_len.trans (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))
  simp only [addrCode,markCode,pairCode,pointCode,Soup.inputCodec,len_sum,len_prod,
    len_bool,len_port,s.pid_len]
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma entries_size : Nat.card (Entries B) ≤ s.B 20000 := by
  have := h.dim
  rw [Entries,Nat.card_sum,Nat.card_sum,Nat.card_prod,Nat.card_fin,show Nat.card Bool = 2 by simp]
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

end SumProductProof.First.Library

end
end
