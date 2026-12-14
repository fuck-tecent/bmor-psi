import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Packing
open Finset PrimePowerAP PrimePowerAP.WordOps PrimePowerAP.Period
namespace QuadAP.PowLong
/- Packed wheel verification follows the slab method for Taskcb0cf2fd017d6e1359261f2b
using the operations of Task0ad539d62a93ecfbfe274a9d. Each block of h lanes
translates the last prime sieve and restarts the cumulative sum at its boundary. -/
namespace Slab
open PrimePowerAP.Packing

private abbrev h := 4849845
private abbrev V := 111546435
private abbrev T := 36495360
private abbrev A := 1571783400
private abbrev B := 1608278760

private def block (u : ℕ) : ℕ :=
  let cut := (u % 23)
  let base := sieve 50 h [3,5,7,11,13,17,19]
  let last := sieve 50 4849872 [23]
  base &&& (last >>> (50*cut)) % (1 <<< (50*h))

private def valid (u c d : ℕ) : Bool :=
  let x := block u
  let a := A+V*c-T*u
  let b := B+T*u-V*c
  let one := ones 50 h
  let p := V * prefixW 50 h x
  let k := T * prefixW 50 h one
  let t := one * 2^49
  decide (h ∣ u ∧ T*u ≤ A+V*c ∧ V*c ≤ B+T*u ∧ a ≤ 2^32 ∧ b ≤ 2^32) &&
    Nat.mod x (2^50-1)+c == d &&
    ((t + (one*a + p) - k) &&& t == t) &&
    ((t + (one*b + k) - p) &&& t == t)

private theorem flag_le (v i : ℕ) : flag v i ≤ 1 := by unfold flag; split <;> decide

private theorem extract (s m n : ℕ) :
    (packed 50 (s+(m+n)) (flag 23) >>> (50*s)) % (1 <<< (50*m)) =
      packed 50 m (fun i => flag 23 (s+i)) := by
  have bound (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) :
      word (2^50) n f < (2^50)^n :=
    word_bound _ _ _ (by decide) (fun i _ => (hf i).trans_lt (by decide))
  have hu := bound s (flag 23) (flag_le 23)
  have hv := bound m (fun i => flag 23 (s+i)) (fun _ => flag_le _ _)
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,pow_mul,pow_mul]
  unfold packed
  rw [Packing.split,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hu,
    zero_add,Packing.split,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv]

private theorem translated (s : ℕ) (hs : s < 23) :
    (sieve 50 4849872 [23] >>> (50*s)) % (1 <<< (50*h)) =
      packed 50 h (fun i => flag 23 (s+i)) := by
  have he : sieve 50 4849872 [23] = packed 50 4849872 (flag 23) :=
    sieve_eq (by decide) [23] (by decide) (by decide)
  have hc : 4849872 = s + (h + (27-s)) := by unfold h; omega
  rw [he,hc]
  exact extract s h (27-s)

private theorem flag_and (p q : Prop) [Decidable p] [Decidable q] [Decidable (p ∧ q)] :
    (if p then 1 else 0 : ℕ) &&& (if q then 1 else 0 : ℕ) =
      (if p ∧ q then 1 else 0 : ℕ) := by
  by_cases a : p <;> by_cases b : q <;> simp [a,b]

private theorem block_eq {u : ℕ} (hu : h ∣ u) :
    block u = packed 50 h (fun i => flag V (u+i)) := by
  have he : sieve 50 h [3,5,7,11,13,17,19] = packed 50 h (flag h) :=
    sieve_eq (by decide) [3,5,7,11,13,17,19] (by decide) (by decide)
  simp only [block]
  rw [he,translated _ (Nat.mod_lt _ (by decide))]
  unfold packed
  rw [word_and (by decide) _ _ (fun i _ => (flag_le _ i).trans_lt (by decide))
    (fun i _ => (flag_le _ _).trans_lt (by decide))]
  apply pack_congr
  intro i _
  have eq₁ : u+i+1 ≡ i+1 [MOD h] := by
    rw [Nat.add_assoc]
    exact (Nat.modEq_zero_iff_dvd.mpr hu).add_right _ |>.trans (by rw [zero_add])
  have eq₂ : (u % 23)+i+1 ≡ u+i+1 [MOD 23] :=
    ((Nat.mod_modEq u 23).add_right _).add_right _
  have ifc : (u+i+1).Coprime V ↔ (i+1).Coprime h ∧ ((u % 23)+i+1).Coprime 23 := by
    rw [show V = h*23 by decide,Nat.coprime_mul_iff_right]
    simp only [Nat.Coprime,eq₁.gcd_eq,eq₂.gcd_eq]
  simp only [flag,ifc]
  exact flag_and _ _

private def Local (u v c d : ℕ) : Prop :=
  prefixCount V u = c → prefixCount V v = d ∧
    ∀ n, u < n → n ≤ v →
      T*n ≤ V*prefixCount V n + A ∧ V*prefixCount V n ≤ T*n + B

private theorem join {u v w c d e : ℕ} (h₁ : Local u v c d) (h₂ : Local v w d e) :
    Local u w c e := by
  intro hu
  obtain ⟨hv,l⟩ := h₁ hu
  obtain ⟨hw,r⟩ := h₂ hv
  exact ⟨hw,fun n hn hn' => if hnv : n ≤ v then l n hn hnv else r n (lt_of_not_ge hnv) hn'⟩

private theorem word_count (n : ℕ) (f : ℕ → ℕ) (sm : total f n < 2^50-1) :
    Nat.mod (packed 50 n f) (2^50-1) = total f n :=
  Eq.trans (word_mod 50 n f) (Nat.mod_eq_of_lt sm)

private theorem local_ok {u c d : ℕ} (ok : valid u c d = true) : Local u (u+h) c d := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨hu,hl,hr,ha,hb⟩,hd⟩,lo⟩,hi⟩ := ok
  let f i := flag V (u+i)
  let a := A+V*c-T*u
  let b := B+T*u-V*c
  have sx : block u = packed 50 h f := block_eq hu
  have bound (n : ℕ) : total f n ≤ n := by
    simpa using total_cap (n:=n) (f:=f) (L:=1) (fun i _ => flag_le _ _)
  have sm : total f h < 2^50-1 := (bound h).trans_lt (by decide)
  have hm : Nat.mod (block u) (2^50-1) = total f h := by
    rw [sx]
    exact word_count h f sm
  have hp : prefixW 50 h (block u) = packed 50 h (cumulative f) := by
    rw [sx,prefix_eq (by decide) _ _ sm]
  have hk : prefixW 50 h (ones 50 h) = packed 50 h (fun i => i+1) := by
    rw [ones_eq _ _ (by decide),prefix_eq (by decide)]
    · apply pack_congr; intro i _; simp [cumulative,total]
    · simp [total]; decide
  rw [hm,Nat.add_comm] at hd
  rw [hp,hk,constant_eq _ _ a (by decide),scale_pack,pack_add,scale_pack] at lo
  rw [hp,hk,constant_eq _ _ b (by decide),scale_pack,pack_add,scale_pack] at hi
  intro hc
  have sum (n : ℕ) : prefixCount V (u+n) = c + total f n := by
    rw [← hc]
    exact sum_range_add (flag V) u n
  refine ⟨by rw [sum,hd],?_⟩
  intro n hn hn'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show u+1 ≤ n from hn)
  rw [show u+1+i = u+(i+1) by omega,sum]
  have ih : i < h := by omega
  have hp' (j : ℕ) (hj : j < h) : V*cumulative f j ≤ V*h :=
    Nat.mul_le_mul_left _ ((bound (j+1)).trans hj)
  have hk' (j : ℕ) (hj : j < h) : T*(j+1) ≤ T*h := Nat.mul_le_mul_left _ hj
  have lh := tagged_le (w:=50) (n:=h) (by decide) (fun j => T*(j+1))
      (fun j => a + V*cumulative f j)
      (fun j hj => (hk' j hj).trans_lt (by decide))
      (fun j hj => (Nat.add_le_add ha (hp' j hj)).trans_lt (by decide)) lo ih
  have rh := tagged_le (w:=50) (n:=h) (by decide) (fun j => V*cumulative f j)
      (fun j => b + T*(j+1))
      (fun j hj => (hp' j hj).trans_lt (by decide))
      (fun j hj => (Nat.add_le_add hb (hk' j hj)).trans_lt (by decide)) hi ih
  simp only [a,b,cumulative] at lh rh
  rw [Nat.mul_add T u,Nat.mul_add V c]
  omega

set_option maxHeartbeats 0 in
private def slab0 : { c : ℕ // valid 0 c 1586755 = true } :=
  ⟨0, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def slab1 : { c : ℕ // valid 4849845 c 3173509 = true } :=
  ⟨1586755, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def slab2 : { c : ℕ // valid 9699690 c 4760265 = true } :=
  ⟨3173509, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def slab3 : { c : ℕ // valid 14549535 c 6347019 = true } :=
  ⟨4760265, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def slab4 : { c : ℕ // valid 19399380 c 7933775 = true } :=
  ⟨6347019, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def slab5 : { c : ℕ // valid 24249225 c 9520530 = true } :=
  ⟨7933775, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def slab6 : { c : ℕ // valid 29099070 c 11107283 = true } :=
  ⟨9520530, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def slab7 : { c : ℕ // valid 33948915 c 12694038 = true } :=
  ⟨11107283, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def slab8 : { c : ℕ // valid 38798760 c 14280792 = true } :=
  ⟨12694038, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def slab9 : { c : ℕ // valid 43648605 c 15867549 = true } :=
  ⟨14280792, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def slab10 : { c : ℕ // valid 48498450 c 17454301 = true } :=
  ⟨15867549, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def slab11 : { c : ℕ // valid 53348295 c 19041059 = true } :=
  ⟨17454301, by decide +kernel⟩

private theorem reflect {k n : ℕ} (e : k+n+1=V) :
    prefixCount V k + prefixCount V n = prefixCount V V := by
  have hl : flag V (k+n) = 0 := by
    rw [flag,e]
    decide
  have hu : ∑ i ∈ range n, flag V (k+i) = ∑ i ∈ range n, flag V i := by
    rw [← sum_range_reflect (flag V)]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    have he : k+i+1 = V-(n-1-i+1) := by omega
    simp only [flag,he,Nat.coprime_self_sub_left (show n-1-i+1 ≤ V by omega)]
  simp only [prefixCount,total]
  rw [show range V = range (k+n+1) by rw [e]]
  rw [sum_range_succ,hl,add_zero,sum_range_add,hu]

private theorem skip {n : ℕ} (hn : flag V n = 0) :
    prefixCount V (n+1) = prefixCount V n := by
  simp only [prefixCount,total,sum_range_succ,hn,add_zero]

private theorem all_of_half (start : Local 0 53348295 0 17454301)
    (middle : Local 53348295 58198140 17454301 19041059) : Bounds V T A B := by
  have hz : prefixCount V 0 = 0 := by simp [prefixCount,total]
  have h₁ := (start hz).1
  have h₂ := (middle h₁).1
  have full : prefixCount V V = T := by
    have h := reflect (k:=53348295) (n:=58198139) (by decide)
    have hlast : prefixCount V 58198140 = prefixCount V 58198139 := by
      have he : flag V 58198139 = 0 := by rw [flag]; decide
      exact skip he
    rw [← hlast,h₁,h₂] at h
    exact h.symm
  have small (n : ℕ) (hn : n ≤ 58198140) :
      T*n ≤ V*prefixCount V n+A ∧ V*prefixCount V n ≤ T*n+B := by
    by_cases hh : n=0
    · rw [hh,hz]; decide
    exact ((join start middle) hz).2 n (Nat.pos_of_ne_zero hh) hn
  have range_ok (n : ℕ) (hn : n < V) :
      T*n ≤ V*prefixCount V n+A ∧ V*prefixCount V n ≤ T*n+B := by
    by_cases hr : n ≤ 58198140
    · exact small n hr
    let k := V-1-n
    have e : k+n+1=V := by unfold k; omega
    have eq := reflect e
    rw [full] at eq
    have lo := small k (by unfold k V; omega)
    unfold V T A B at *
    omega
  have all (n : ℕ) : T*n ≤ V*prefixCount V n+A ∧ V*prefixCount V n ≤ T*n+B := by
    have hs := range_ok (n % V) (Nat.mod_lt _ (by decide))
    have he : prefixCount V n = n/V*T + prefixCount V (n % V) := by
      have hh := prefix_cycles V (n/V) (n % V)
      rw [Nat.mul_comm (n/V) V,Nat.div_add_mod,full] at hh
      exact hh
    rw [he]
    have hd := Nat.div_add_mod n V
    unfold V T A B at *
    omega
  exact ⟨full,fun n => (all n).1,fun n => (all n).2⟩

theorem profile : Bounds V T A B :=
  all_of_half
    (join
      (join (join (local_ok slab0.property) (local_ok slab1.property))
        (join (local_ok slab2.property) (local_ok slab3.property)))
      (join
        (join (join (local_ok slab4.property) (local_ok slab5.property))
          (join (local_ok slab6.property) (local_ok slab7.property)))
        (join (join (local_ok slab8.property) (local_ok slab9.property)) (local_ok slab10.property))))
    (local_ok slab11.property)

end Slab

end QuadAP.PowLong
