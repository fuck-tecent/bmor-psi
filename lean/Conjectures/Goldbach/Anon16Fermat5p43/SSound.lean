import Conjectures.Goldbach.Anon16Fermat5p43.SPack

namespace F543Real.Cert
open Finset
variable {E : Type*} [Field E] {u : E}

theorem pack_eq (d : ℤ) : (pack d : Z) = (d : Z) := by
  cases d with
  | ofNat n => simp [pack]
  | negSucc n =>
    have hm : 0 < modulus := by decide
    rw [pack,Nat.cast_sub (Nat.mod_lt _ hm).le,ZMod.natCast_mod,ZMod.natCast_self,
      zero_sub,Int.cast_negSucc]

def coord (u : E) (a : ℤ) : Terms → E
  | [] => a
  | (i,c)::xs => c * (u^i + (u^i)⁻¹) + coord u a xs

theorem enc_coord (ho : orderOf u = 43) (s : ℕ) (a : ℤ) (xs : Terms) :
    Enc u (coord (u^s) a xs) (code s a xs : Z) (mass a xs) := by
  have hu : u^43 = 1 := by rw [←ho,pow_orderOf_eq_one]
  have hn : u ≠ 0 := by intro hz; rw [hz,zero_pow (by decide : 43 ≠ 0)] at hu; exact zero_ne_one hu
  induction xs with
  | nil =>
    rw [coord,code,mass,pack_eq]
    simpa using (Enc.atom (b:=u) a 0 (by decide))
  | cons x xs ih =>
    obtain ⟨i,c⟩ := x
    let m := (s*i) % 43
    have hm : m < 43 := by unfold m; omega
    have he : (u^s)^i = u^m := by
      unfold m
      rw [←ho,pow_mod_orderOf,pow_mul]
    have he' : (u^m)⁻¹ = u^(43-m) := by
      apply mul_right_cancel₀ (pow_ne_zero m hn)
      rw [inv_mul_cancel₀ (pow_ne_zero m hn),←pow_add,Nat.sub_add_cancel hm.le,hu]
    have hc : Enc u ((c:E)*u^(43-m)) ((c:Z)*(base:Z)^(43-m)) c.natAbs := by
      by_cases hj : m = 0
      · rw [hj,Nat.sub_zero,hu,base_pow]
        simpa using (Enc.atom (b:=u) c 0 (by decide))
      · exact Enc.atom c _ (by omega)
    rw [coord,he,he',code,Nat.cast_add,Nat.cast_mul,pack_eq,Nat.cast_add,Nat.cast_pow,
      Nat.cast_pow,mass,mul_add,mul_add,two_mul]
    exact ((Enc.atom c m hm).add hc).add ih

theorem orbit_eval (ho : orderOf u = 43) (a : ℤ) (xs : Terms) (n : ℕ) :
    Enc u (∏ i ∈ range n, coord (u^(3^i)) a xs) (orbitProd a xs n : Z)
      (2^n * mass a xs ^ n) := by
  induction n with
  | zero => simpa [orbitProd] using Enc.num u 1
  | succ n ih =>
    rw [orbitProd,ZMod.natCast_mod,Nat.cast_mul,prod_range_succ,pow_succ,pow_succ]
    rw [show (2^n*2)*(mass a xs^n*mass a xs) = 2*(2^n*mass a xs^n)*mass a xs by ring]
    exact ih.mul (by rw [←ho,pow_orderOf_eq_one]) (enc_coord ho _ _ _)

theorem geometric (u : E) (c : ℤ) (n : ℕ) (hn : n ≤ 43) :
    Enc u ((c:E)*∑ i ∈ range n, u^i) ((c:Z)*∑ i ∈ range n, (base:Z)^i)
      (n*c.natAbs) := by
  induction n with
  | zero => simpa using Enc.num u 0
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,mul_add,mul_add,Nat.succ_mul]
    exact (ih (by omega)).add (Enc.atom c _ hn)

theorem cert_eval {q : ℕ} {a : ℤ} {xs : Terms} {d c : ℤ} (h : cert q a xs d c = true)
    (ho : orderOf u = 43) :
    d.natAbs = q ∧ (∏ i ∈ range 21, coord (u^(3^i)) a xs) = (d:E) := by
  simp only [cert,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have hpr : IsPrimitiveRoot u 43 := by
    rw [←ho,IsPrimitiveRoot.iff_def]
    exact ⟨pow_orderOf_eq_one _,fun _ => orderOf_dvd_of_pow_eq_one⟩
  have hg := geometric u c 43 le_rfl
  have hh : (modulus/(base-1) : ℕ) = ∑ i ∈ range 43, base^i := by
    apply Nat.div_eq_of_eq_mul_left (by decide)
    apply Nat.cast_injective (R := ℤ)
    rw [modulus,Nat.cast_sub (by decide : 1 ≤ base^43),Nat.cast_mul,Nat.cast_sub (by decide : 1 ≤ base),
      Nat.cast_sum,Nat.cast_pow,Nat.cast_one]
    simp only [Nat.cast_pow,geom_sum_mul]
  have he := congrArg (fun x : ℕ => (x:Z)) h.2
  rw [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,pack_eq,pack_eq,hh,Nat.cast_sum] at he
  simp only [Nat.cast_pow] at he
  have ed : Enc u (d:E) (d:Z) d.natAbs := by
    simpa using Enc.atom (b:=u) d 0 (by decide)
  have H := ((orbit_eval ho a xs 21).sub ed).sub hg
  rw [he,add_sub_cancel_left,sub_self,hpr.geom_sum_eq_zero (by decide),mul_zero,sub_zero] at H
  exact ⟨h.1.1,sub_eq_zero.mp (H.sound h.1.2)⟩

end F543Real.Cert
