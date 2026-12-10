import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Matrix1
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Matrix3
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Matrix4
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Matrix5
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared14
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared17
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared18
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared19
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared7
import Mathlib

section

namespace B33HighPrimeShiftFiber

open Finset
open scoped Classical
noncomputable section

def shiftAbs (a p m : ℕ) : ℕ := ((m:ℤ)*p-a).natAbs

theorem fiber_card (a p P t : ℕ) (hp : 0 < p) :
    ((Icc 1 P).filter (fun m => shiftAbs a p m=t)).card ≤ 2 := by
  let A := (a+t)/p
  let B := (a-t)/p
  have hsub : (Icc 1 P).filter (fun m => shiftAbs a p m=t) ⊆ ({A,B}:Finset ℕ) := by
    intro m hm
    have he := (mem_filter.mp hm).2
    have habs : |(m:ℤ)*p-a|=(t:ℤ) := by
      simpa only [shiftAbs,Int.natCast_natAbs] using congrArg (fun n : ℕ => (n:ℤ)) he
    by_cases hz : 0 ≤ (m:ℤ)*p-a
    · rw [abs_of_nonneg hz] at habs
      have hprod : m*p=a+t := by exact_mod_cast (show (m:ℤ)*p=a+t by linarith)
      have hmA : m=A := by dsimp only [A]; rw [←hprod,Nat.mul_comm m p,Nat.mul_div_cancel_left _ hp]
      exact mem_insert.mpr (Or.inl hmA)
    · rw [abs_of_neg (lt_of_not_ge hz)] at habs
      have hprod : m*p+t=a := by exact_mod_cast (show (m:ℤ)*p+t=a by linarith)
      have hprod' : m*p=a-t := by omega
      have hmB : m=B := by dsimp only [B]; rw [←hprod',Nat.mul_comm m p,Nat.mul_div_cancel_left _ hp]
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr hmB))
  have htwo : ({A,B}:Finset ℕ).card ≤ 2 := by
    simpa only [card_singleton] using card_insert_le A ({B}:Finset ℕ)
  exact (card_le_card hsub).trans htwo

theorem shift_bound (a p P m : ℕ) (hm : m ≤ P) : shiftAbs a p m ≤ a+P*p := by
  have hmp : (m:ℤ)*p ≤ (P:ℤ)*p := mul_le_mul_of_nonneg_right
    (by exact_mod_cast hm) (Int.natCast_nonneg p)
  have hpos : (0:ℤ) ≤ (m:ℤ)*p := by positivity
  have hh : |(m:ℤ)*p-a| ≤ (a:ℤ)+(P:ℤ)*p := abs_le.mpr ⟨by omega,by omega⟩
  rw [←Int.natCast_natAbs] at hh
  unfold shiftAbs
  exact_mod_cast hh

theorem cast_either {p : ℕ} (a m : ℕ) :
    (shiftAbs a p m:ZMod p)=(a:ZMod p) ∨
      (shiftAbs a p m:ZMod p)= -(a:ZMod p) := by
  by_cases hz : 0 ≤ (m:ℤ)*p-a
  · right
    have hh : ((shiftAbs a p m:ℕ):ℤ)=(m:ℤ)*p-a := by
      rw [shiftAbs,Int.natCast_natAbs,abs_of_nonneg hz]
    have hc := congrArg (fun x : ℤ => (x:ZMod p)) hh
    simpa only [Int.cast_natCast,Int.cast_sub,Int.cast_mul,ZMod.natCast_self,mul_zero,zero_sub] using hc
  · left
    have hh : ((shiftAbs a p m:ℕ):ℤ)= -((m:ℤ)*p-a) := by
      rw [shiftAbs,Int.natCast_natAbs,abs_of_neg (lt_of_not_ge hz)]
    have hc := congrArg (fun x : ℤ => (x:ZMod p)) hh
    simpa only [Int.cast_natCast,Int.cast_neg,Int.cast_sub,Int.cast_mul,ZMod.natCast_self,
      mul_zero,zero_sub,neg_neg] using hc

end
end B33HighPrimeShiftFiber

end

section

namespace B33HighPrimeDiagonalAP

open Finset B33HighPrimeShiftFiber
open scoped Classical
noncomputable section

def apSet (Z q : ℕ) (t : ZMod q) : Finset ℕ :=
  (Icc 1 Z).filter (fun n => (n:ZMod q)=t)

theorem zmod_ap_bound (Z q : ℕ) (hZ : 1 ≤ Z) (hq : 0 < q) (t : ZMod q) (ht : IsUnit t) :
    (∑ n ∈ apSet Z q t,(n.divisors.card:ℝ)^2) ≤
      4*((Z:ℝ)/q+(Z:ℝ)^(3/4:ℝ))*(1+Real.log Z)^3 := by
  letI : NeZero q := ⟨hq.ne'⟩
  have ha : t.val.Coprime q := (ZMod.isUnit_iff_coprime _ _).mp
    (by simpa only [ZMod.natCast_zmod_val] using ht)
  have hmod (n : ℕ) : (n:ZMod q)=t ↔ (n:ℤ) ≡ (t.val:ℤ) [ZMOD (q:ℤ)] := by
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using
      ZMod.intCast_eq_intCast_iff (n:ℤ) (t.val:ℤ) q
  simpa only [apSet,hmod] using B33DivisorAPLog.divisor_square_ap_log Z q t.val hZ hq ha

theorem shifted_line_bound (a p P Z : ℕ) (hp : p.Prime) (ha : p.Coprime a)
    (hZ : 1 ≤ Z) (hmax : a+P*p ≤ Z) :
    (∑ m ∈ Icc 1 P,((shiftAbs a p m).divisors.card:ℝ)^2) ≤
      16*((Z:ℝ)/p+(Z:ℝ)^(3/4:ℝ))*(1+Real.log Z)^3 := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  let target := apSet Z p (a:ZMod p) ∪ apSet Z p (-(a:ZMod p))
  let g := fun n : ℕ => (n.divisors.card:ℝ)^2
  have hmap (m : ℕ) (hm : m ∈ Icc 1 P) : shiftAbs a p m ∈ target := by
    have hpos : 1 ≤ shiftAbs a p m := Int.natAbs_pos.mpr
      (B33HighPrimeDiagonalPoint.prime_shift_nonzero hp ha m)
    have hle := (shift_bound a p P m (mem_Icc.mp hm).2).trans hmax
    rcases cast_either (p:=p) a m with hc|hc
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,hle⟩,hc⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,hle⟩,hc⟩))
  have hpush : (∑ m ∈ Icc 1 P,g (shiftAbs a p m)) ≤ 2*∑ t ∈ target,g t := by
    rw [←sum_fiberwise_of_maps_to hmap]
    rw [mul_sum]
    apply sum_le_sum
    intro t ht
    have he : (∑ m ∈ (Icc 1 P).filter (fun m => shiftAbs a p m=t),g (shiftAbs a p m))=
        (((Icc 1 P).filter (fun m => shiftAbs a p m=t)).card:ℝ)*g t := by
      calc
        _ = ∑ _m ∈ (Icc 1 P).filter (fun m => shiftAbs a p m=t),g t :=
          sum_congr rfl (fun m hm => congrArg g (mem_filter.mp hm).2)
        _ = _ := by simp
    rw [he]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast fiber_card a p P t hp.pos) (sq_nonneg _)
  have hu : IsUnit (a:ZMod p) := (ZMod.isUnit_iff_coprime a p).mpr ha.symm
  have hneg : IsUnit (-(a:ZMod p)) := hu.neg
  have hA := zmod_ap_bound Z p hZ hp.pos (a:ZMod p) hu
  have hB := zmod_ap_bound Z p hZ hp.pos (-(a:ZMod p)) hneg
  have hunion : (∑ t ∈ target,g t) ≤
      (∑ t ∈ apSet Z p (a:ZMod p),g t)+(∑ t ∈ apSet Z p (-(a:ZMod p)),g t) := by
    have he := sum_union_inter (s₁:=apSet Z p (a:ZMod p)) (s₂:=apSet Z p (-(a:ZMod p))) (f:=g)
    have hi : 0 ≤ ∑ t ∈ (apSet Z p (a:ZMod p)) ∩ (apSet Z p (-(a:ZMod p))),g t := by
      apply sum_nonneg
      intro t ht
      exact sq_nonneg _
    dsimp only [target]
    linarith
  exact (hpush.trans (mul_le_mul_of_nonneg_left hunion (by norm_num))).trans
    (by dsimp only [g] at hA hB ⊢; linarith)

end
end B33HighPrimeDiagonalAP

end

section

namespace B33HighPrimeLongScale

noncomputable section

theorem short_fourteen {X Y : ℝ} (hX : 0 < X) (hY : 0 ≤ Y)
    (hYX : Y ≤ X^(1/14:ℝ)) : Y^14 ≤ X := by
  have hh := pow_le_pow_left₀ hY hYX 14
  rw [←Real.rpow_mul_natCast hX.le] at hh
  norm_num at hh
  exact hh

theorem long_square {M Y : ℝ} (hM : 0 < M) (hY : 1 ≤ Y)
    (hYX : Y ≤ (M*Y)^(1/14:ℝ)) : Y^2 ≤ M := by
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hp := short_fourteen (mul_pos hM hY₀) hY₀.le hYX
  have h3 : Y^3 ≤ M*Y := (pow_le_pow_right₀ hY (by decide : 3 ≤ 14)).trans hp
  have hh : Y^2*Y ≤ M*Y := by convert h3 using 1 <;> ring
  exact le_of_mul_le_mul_right hh hY₀

theorem modulus_long_ratio {M Y C B : ℝ} (hM : 0 < M) (hY : 1 ≤ Y) (hB : 0 ≤ B)
    (hYX : Y ≤ (M*Y)^(1/14:ℝ)) (hC : C ≤ Real.sqrt (M*Y)*B) :
    C/M ≤ B/Y^2 := by
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hX : 0 < M*Y := mul_pos hM hY₀
  have hp := short_fourteen hX hY₀.le hYX
  have h6 : Y^6 ≤ M*Y := (pow_le_pow_right₀ hY (by decide : 6 ≤ 14)).trans hp
  have h3 : Y^3 ≤ Real.sqrt (M*Y) := by
    calc
      _ = Real.sqrt ((Y^3)^2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith only [h6])
  have hMroot : Y^2*Real.sqrt (M*Y) ≤ M := by
    have hh := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg (M*Y))
    have hh' : (Y^2*Real.sqrt (M*Y))*Y ≤ M*Y := by
      calc
        _ = Y^3*Real.sqrt (M*Y) := by ring
        _ ≤ Real.sqrt (M*Y)*Real.sqrt (M*Y) := hh
        _ = M*Y := by simpa only [pow_two] using Real.sq_sqrt hX.le
    exact le_of_mul_le_mul_right hh' hY₀
  apply (div_le_div_iff₀ hM (sq_pos_of_pos hY₀)).mpr
  calc
    _ ≤ (Real.sqrt (M*Y)*B)*Y^2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
    _ = (Y^2*Real.sqrt (M*Y))*B := by ring
    _ ≤ M*B := mul_le_mul_of_nonneg_right hMroot hB
    _ = _ := mul_comm _ _

theorem ceil_window {M : ℝ} (hM : 1 ≤ M) : (⌈4*M⌉₊:ℝ) ≤ 5*M := by
  have hh := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 4*M by linarith)
  linarith

end
end B33HighPrimeLongScale

end

section

namespace B33HighPrimeDiagonalScale

open B33HighPrimeLongScale
noncomputable section

def fixedCost : ℝ := 352*(1+Real.log 11)^3

theorem fixedCost_pos : 0 < fixedCost := by
  have hlog : 0 ≤ Real.log (11:ℝ) := Real.log_nonneg (by norm_num)
  unfold fixedCost
  positivity

theorem diagonal_scale {N a Y : ℕ} (ha : 0 < a) (haN : a ≤ N) (hY : 1 ≤ Y)
    {M B : ℝ} (hM : 1 ≤ M) (hB : 1 ≤ B)
    (hXN : M*Y ≤ (N:ℝ)) (haX : (a:ℝ)/(M*Y) ≤ B)
    (hYX : (Y:ℝ) ≤ (M*Y)^(1/14:ℝ)) :
    16*(((a+2*⌈4*M⌉₊*Y:ℕ):ℝ)+(Y:ℝ)*((a+2*⌈4*M⌉₊*Y:ℕ):ℝ)^(3/4:ℝ))*
      (1+Real.log (a+2*⌈4*M⌉₊*Y:ℕ))^3 ≤
        fixedCost*(M*Y)*B*(1+Real.log N)^3 := by
  let Z := a+2*⌈4*M⌉₊*Y
  have hY₁ : (1:ℝ) ≤ Y := by exact_mod_cast hY
  have hY₀ : (0:ℝ)<Y := zero_lt_one.trans_le hY₁
  have hX₁ : 1 ≤ M*Y := one_le_mul_of_one_le_of_one_le hM hY₁
  have hX₀ : 0 < M*Y := zero_lt_one.trans_le hX₁
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hN₀ : (0:ℝ)<N := by exact_mod_cast ha.trans_le haN
  have hZ₀ : (0:ℝ)<Z := by
    exact_mod_cast (show 0 < Z by dsimp only [Z]; omega)
  have hP := ceil_window hM
  have hbase : (Z:ℝ) ≤ (a:ℝ)+10*(M*Y) := by
    dsimp only [Z]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hP hY₀.le]
  have haB := (div_le_iff₀ hX₀).mp haX
  have hXB : M*Y ≤ B*(M*Y) := by nlinarith only [mul_le_mul_of_nonneg_right hB hX₀.le]
  have hZBX : (Z:ℝ) ≤ (11*B)*(M*Y) := hbase.trans (by nlinarith only [haB,hXB])
  have hZN : (Z:ℝ) ≤ 11*(N:ℝ) := hbase.trans (by have h := (show (a:ℝ) ≤ N by exact_mod_cast haN); linarith)
  have hlogZ := Real.log_le_log hZ₀ hZN
  rw [Real.log_mul (by norm_num : (11:ℝ) ≠ 0) hN₀.ne'] at hlogZ
  have hlogN := Real.log_natCast_nonneg N
  have hlog11 : 0 ≤ Real.log (11:ℝ) := Real.log_nonneg (by norm_num)
  have hlog : 1+Real.log Z ≤ (1+Real.log 11)*(1+Real.log N) := by
    nlinarith only [hlogZ,mul_nonneg hlogN hlog11]
  have hZlog : 0 ≤ 1+Real.log Z := by have := Real.log_natCast_nonneg Z; linarith
  have hYquarter : (Y:ℝ) ≤ (M*Y)^(1/4:ℝ) :=
    hYX.trans (Real.rpow_le_rpow_of_exponent_le hX₁ (by norm_num))
  have h11B : 1 ≤ 11*B := by linarith
  have hBPow : (11*B)^(3/4:ℝ) ≤ 11*B := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h11B (show (3/4:ℝ) ≤ 1 by norm_num)
  have hZPower : (Z:ℝ)^(3/4:ℝ) ≤ (11*B)*(M*Y)^(3/4:ℝ) := by
    calc
      _ ≤ ((11*B)*(M*Y))^(3/4:ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg Z) hZBX (by norm_num)
      _ = (11*B)^(3/4:ℝ)*(M*Y)^(3/4:ℝ) := Real.mul_rpow (by positivity) hX₀.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hBPow (by positivity)
  have hYZ : (Y:ℝ)*(Z:ℝ)^(3/4:ℝ) ≤ (11*B)*(M*Y) := by
    calc
      _ ≤ (M*Y)^(1/4:ℝ)*((11*B)*(M*Y)^(3/4:ℝ)) :=
        mul_le_mul hYquarter hZPower (by positivity) (by positivity)
      _ = (11*B)*((M*Y)^(1/4:ℝ)*(M*Y)^(3/4:ℝ)) := by ring
      _ = _ := by rw [←Real.rpow_add hX₀]; norm_num
  have hsum : (Z:ℝ)+(Y:ℝ)*(Z:ℝ)^(3/4:ℝ) ≤ 22*B*(M*Y) := by
    nlinarith only [hZBX,hYZ]
  change 16*((Z:ℝ)+(Y:ℝ)*(Z:ℝ)^(3/4:ℝ))*(1+Real.log Z)^3 ≤ _
  calc
    _ ≤ 16*(22*B*(M*Y))*((1+Real.log 11)*(1+Real.log N))^3 := by gcongr
    _ = _ := by unfold fixedCost; ring

end
end B33HighPrimeDiagonalScale

end

section

namespace B33HighPrimePhysicalDiagonal

open Finset B33HighPrimeDiagonalPoint B33HighPrimeShiftFiber B33HighPrimeDiagonalAP
open scoped Classical
noncomputable section

def diagonal (C I : Finset ℕ) (lam : ℕ → ℂ) (a P : ℕ) (ψ : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Icc 1 P,ψ m*∑ p ∈ I,‖lineHit C lam a m p‖^2

theorem diagonal_bound (C I : Finset ℕ) (lam : ℕ → ℂ) (a P Y : ℕ)
    (ha : 0 < a) (hY : 0 < Y) (ψ : ℕ → ℝ)
    (hψ : ∀ m ∈ Icc 1 P,ψ m ≤ 1) (hl : ∀ c ∈ C,‖lam c‖ ≤ 1)
    (hI : ∀ p ∈ I,p.Prime ∧ p.Coprime a ∧ Y < p ∧ p ≤ 2*Y) :
    diagonal C I lam a P ψ ≤
      16*(((a+2*P*Y:ℕ):ℝ)+(Y:ℝ)*((a+2*P*Y:ℕ):ℝ)^(3/4:ℝ))*
        (1+Real.log (a+2*P*Y:ℕ))^3 := by
  let Z := a+2*P*Y
  have hZ : 1 ≤ Z := by dsimp only [Z]; omega
  have hlogZ : 0 ≤ Real.log (Z:ℝ) := Real.log_natCast_nonneg Z
  have hYL : (0:ℝ)<Y := by exact_mod_cast hY
  have hcard : (I.card:ℝ) ≤ Y := by
    have hsub : I ⊆ Ioc Y (2*Y) := fun p hp => mem_Ioc.mpr ⟨(hI p hp).2.2.1,(hI p hp).2.2.2⟩
    have hc := card_le_card hsub
    have hlen : 2*Y-Y=Y := by omega
    simpa only [Nat.card_Ioc,hlen] using (show (I.card:ℝ) ≤ ((Ioc Y (2*Y)).card:ℝ) by exact_mod_cast hc)
  have hper (p : ℕ) (hp : p ∈ I) :
      (∑ m ∈ Icc 1 P,‖lineHit C lam a m p‖^2) ≤
        16*((Z:ℝ)/(Y:ℝ)+(Z:ℝ)^(3/4:ℝ))*(1+Real.log Z)^3 := by
    have hp' := hI p hp
    calc
      _ ≤ ∑ m ∈ Icc 1 P,((shiftAbs a p m).divisors.card:ℝ)^2 := by
        apply sum_le_sum
        intro m hm
        exact lineHit_square C lam a m p hl (prime_shift_nonzero hp'.1 hp'.2.1 m)
      _ ≤ 16*((Z:ℝ)/p+(Z:ℝ)^(3/4:ℝ))*(1+Real.log Z)^3 :=
        shifted_line_bound a p P Z hp'.1 hp'.2.1 hZ (by
          have hh := Nat.mul_le_mul_left P hp'.2.2.2
          dsimp only [Z]
          nlinarith)
      _ ≤ _ := by
        have hd := div_le_div_of_nonneg_left (Nat.cast_nonneg Z) hYL
          (show (Y:ℝ) ≤ p by exact_mod_cast hp'.2.2.1.le)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add hd le_rfl) (by norm_num : (0:ℝ)≤16)) (by positivity)
  unfold diagonal
  calc
    _ ≤ ∑ m ∈ Icc 1 P,∑ p ∈ I,‖lineHit C lam a m p‖^2 := by
      apply sum_le_sum
      intro m hm
      exact (mul_le_mul_of_nonneg_right (hψ m hm) (by positivity)).trans_eq (one_mul _)
    _ = ∑ p ∈ I,∑ m ∈ Icc 1 P,‖lineHit C lam a m p‖^2 := sum_comm
    _ ≤ ∑ _p ∈ I,16*((Z:ℝ)/(Y:ℝ)+(Z:ℝ)^(3/4:ℝ))*(1+Real.log Z)^3 := sum_le_sum hper
    _ = (I.card:ℝ)*(16*((Z:ℝ)/(Y:ℝ)+(Z:ℝ)^(3/4:ℝ))*(1+Real.log Z)^3) := by simp
    _ ≤ (Y:ℝ)*(16*((Z:ℝ)/(Y:ℝ)+(Z:ℝ)^(3/4:ℝ))*(1+Real.log Z)^3) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by
      dsimp only [Z]
      field_simp [hYL.ne']
      <;> ring

end
end B33HighPrimePhysicalDiagonal

end

section

namespace B33HighPrimeDiagonalWindow

open Finset B33HighPrimeHitExpansion B33HighPrimeDiagonalPoint
open B33HighPrimeVarianceBridge B33PositivePrimeWindow
open scoped Classical
noncomputable section

theorem positive_range (P : ℕ) (F : ℕ → ℝ) :
    (∑ j ∈ range P,F (j+1))=∑ m ∈ Icc 1 P,F m := by
  apply sum_nbij' (fun j : ℕ => j+1) (fun m => m-1)
  · intro j hj
    exact mem_Icc.mpr ⟨by omega,by have := mem_range.mp hj; omega⟩
  · intro m hm
    obtain ⟨hl,hu⟩ := mem_Icc.mp hm
    exact mem_range.mpr (by omega)
  · intro j hj
    omega
  · intro m hm
    have := (mem_Icc.mp hm).1
    omega
  · intro j hj
    rfl

theorem diagonal_norm (C I : Finset ℕ) (lam : ℕ → ℂ) (a Y : ℕ)
    (ha : 0 < a) (hY : 0 < Y) (hI : I ⊆ B33HighPrimeColoredRows.primes a Y)
    (hl : ∀ c ∈ C,‖lam c‖ ≤ 1) (M : ℝ) (hM : 0 < M) :
    ‖diagonal C I lam a M hM‖ ≤
      16*(((a+2*⌈4*M⌉₊*Y:ℕ):ℝ)+(Y:ℝ)*((a+2*⌈4*M⌉₊*Y:ℕ):ℝ)^(3/4:ℝ))*
        (1+Real.log (a+2*⌈4*M⌉₊*Y:ℕ))^3 := by
  unfold diagonal
  rw [window_reindex M hM (fun m => ∑ p ∈ I,lineHit C lam a m p*star (lineHit C lam a m p))]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ range ⌈4*M⌉₊,∑ p ∈ I,‖lineHit C lam a (j+1) p‖^2 := by
      apply sum_le_sum
      intro j hj
      rw [norm_mul]
      calc
        _ ≤ 1*(∑ p ∈ I,‖lineHit C lam a (j+1) p*star (lineHit C lam a (j+1) p)‖) :=
          mul_le_mul (primeWindow_norm_le _) (norm_sum_le _ _) (norm_nonneg _) zero_le_one
        _ = _ := by simp only [norm_mul,norm_star,pow_two,one_mul]
    _ = ∑ m ∈ Icc 1 ⌈4*M⌉₊,∑ p ∈ I,‖lineHit C lam a m p‖^2 :=
      positive_range ⌈4*M⌉₊ (fun m => ∑ p ∈ I,‖lineHit C lam a m p‖^2)
    _ ≤ _ := by
      have hprime (p : ℕ) (hp : p ∈ I) := B33HighPrimeColoredRows.mem_primes.mp (hI hp)
      simpa only [B33HighPrimePhysicalDiagonal.diagonal,one_mul] using
        B33HighPrimePhysicalDiagonal.diagonal_bound C I lam a ⌈4*M⌉₊ Y ha hY
          (fun _ => 1) (by intros; exact le_rfl) hl (fun p hp =>
            ⟨(hprime p hp).2.1,(hprime p hp).2.2,(mem_Ioc.mp (hprime p hp).1).1,
              (mem_Ioc.mp (hprime p hp).1).2⟩)

end
end B33HighPrimeDiagonalWindow

end

section

namespace B33HighPrimeRateAlgebra

noncomputable section

theorem window_sqrt_shape {M Y : ℝ} (hY : 0 < Y) :
    (M*Y)*Y^(1/2:ℝ)=M*Y^2*Y^(-1/2:ℝ) := by
  have hp : Y=(Y^(1/2:ℝ))^2 := by
    rw [←Real.rpow_mul_natCast hY.le]
    norm_num
  have hh : Y^2*Y^(-1/2:ℝ)=Y*Y^(1/2:ℝ) := by
    rw [show (-1/2:ℝ)=-(1/2:ℝ) by ring,Real.rpow_neg hY.le]
    calc
      _ = Y*(Y/Y^(1/2:ℝ)) := by ring
      _ = Y*Y^(1/2:ℝ) := by
        congr 1
        apply (div_eq_iff (Real.rpow_pos_of_pos hY (1/2)).ne').mpr
        simpa only [pow_two] using hp
  calc
    _ = M*(Y*Y^(1/2:ℝ)) := by ring
    _ = M*(Y^2*Y^(-1/2:ℝ)) := by rw [hh]
    _ = _ := by ring

theorem cost_window {M Y c : ℝ} (hM : 0 ≤ M) (hY : 0 < Y) (hc : c ≤ Y^(1/2:ℝ)) :
    (M*Y)*c ≤ M*Y^2*Y^(-1/2:ℝ) :=
  (mul_le_mul_of_nonneg_left hc (mul_nonneg hM hY.le)).trans_eq (window_sqrt_shape hY)

theorem two_roots {S B u v : ℝ} (hS : 0 ≤ S) (hB : 0 ≤ B) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : S^2 ≤ B^2*(u^2+v^2)) : S ≤ B*(u+v) := by
  apply (sq_le_sq₀ hS (mul_nonneg hB (add_nonneg hu hv))).mp
  calc
    _ ≤ B^2*(u^2+v^2) := hs
    _ ≤ B^2*(u+v)^2 := mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hu hv]) (sq_nonneg _)
    _ = _ := by ring

theorem hard_norm {z : ℂ} {B X Y : ℝ} (hB : 0 ≤ B) (hX : 0 < X) (hY : 0 < Y)
    (hs : ‖z‖^2 ≤ B^2*(Y^(-1/2:ℝ)+X^(-1/64:ℝ))) :
    ‖z‖ ≤ B*(Y^(-1/4:ℝ)+X^(-1/128:ℝ)) := by
  have hu : (Y^(-1/4:ℝ))^2=Y^(-1/2:ℝ) := by
    rw [←Real.rpow_mul_natCast hY.le]
    norm_num
  have hv : (X^(-1/128:ℝ))^2=X^(-1/64:ℝ) := by
    rw [←Real.rpow_mul_natCast hX.le]
    norm_num
  apply two_roots (norm_nonneg z) hB (by positivity) (by positivity)
  rwa [hu,hv]

theorem norm_seven (d z d₀ p n₁ n₂ t : ℂ) :
    ‖d+z-d₀-p+n₁+n₂+t‖ ≤ ‖d‖+‖z‖+‖d₀‖+‖p‖+‖n₁‖+‖n₂‖+‖t‖ := by
  have h₁ := norm_add_le d z
  have h₂ := norm_sub_le (d+z) d₀
  have h₃ := norm_sub_le (d+z-d₀) p
  have h₄ := norm_add_le (d+z-d₀-p) n₁
  have h₅ := norm_add_le (d+z-d₀-p+n₁) n₂
  have h₆ := norm_add_le (d+z-d₀-p+n₁+n₂) t
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

end
end B33HighPrimeRateAlgebra

end

section

namespace B33HighPrimeDiagonalUniform

open Filter Finset B33HighPrimeDiagonalScale B33HighPrimeDiagonalWindow
open B33HighPrimeAdmissibleRange B33HighPrimeLogProductCost B33HighPrimeRateAlgebra
noncomputable section

theorem eventually_diagonal (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ N : ℕ in atTop,∀ (a C Y : ℕ) (M : ℝ) (hM : 0 < M),
      0 < a → 0 < Y → a ≤ N → M*Y ≤ (N:ℝ) →
      (N:ℝ)^(1/2:ℝ) ≤ M*Y →
      (C:ℝ) ≤ Real.sqrt (M*Y)*(2+Real.log N)^K →
      Real.exp ((Real.log (2+Real.log N))^12) ≤ (Y:ℝ) →
      (Y:ℝ) ≤ (M*Y)^(1/15:ℝ)*(2+Real.log N)^K →
      (a:ℝ)/(M*Y) ≤ (2+Real.log N)^K →
      ∀ (I : Finset ℕ) (lam : ℕ → ℂ),I ⊆ B33HighPrimeColoredRows.primes a Y →
      (∀ c ∈ Ioc C (2*C),‖lam c‖ ≤ 1) →
      ‖B33HighPrimeHitExpansion.diagonal (Ioc C (2*C)) I lam a M hM‖ ≤
        M*(Y:ℝ)^2*(Y:ℝ)^(-1/2:ℝ) := by
  filter_upwards [eventually_admissible K hK,
    eventually_log_product fixedCost K (fixedCost_pos).le 3 1 (1/2) (by norm_num)] with N hN hcost
  intro a C Y M hM ha hY haN hXN hNX hCX hcut hYX haX I lam hI hl
  have had := hN a C Y M hM hY haN hXN hNX hCX hcut hYX
  have hYr : (0:ℝ)<Y := by exact_mod_cast hY
  have hY₁ : 1 ≤ Y := by have := had.Ylarge; omega
  have hX₀ : 0 < M*Y := mul_pos hM hYr
  have hc : fixedCost*(1+Real.log N)^3*((2+Real.log N)^K) ≤ (Y:ℝ)^(1/2:ℝ) := by
    simpa only [pow_one] using hcost (Y:ℝ) hcut
  calc
    _ ≤ 16*(((a+2*⌈4*M⌉₊*Y:ℕ):ℝ)+(Y:ℝ)*((a+2*⌈4*M⌉₊*Y:ℕ):ℝ)^(3/4:ℝ))*
        (1+Real.log (a+2*⌈4*M⌉₊*Y:ℕ))^3 :=
      diagonal_norm (Ioc C (2*C)) I lam a Y ha hY hI hl M hM
    _ ≤ fixedCost*(M*Y)*((2+Real.log N)^K)*(1+Real.log N)^3 :=
      diagonal_scale ha haN hY₁ had.Mlarge had.logFactor hXN haX had.Ysmall
    _ = (M*Y)*(fixedCost*(1+Real.log N)^3*((2+Real.log N)^K)) := by ring
    _ ≤ (M*Y)*(Y:ℝ)^(1/2:ℝ) := mul_le_mul_of_nonneg_left hc hX₀.le
    _ = _ := window_sqrt_shape hYr

end
end B33HighPrimeDiagonalUniform

end

section

namespace B33HighPrimeFirstCSWindow

open Finset B33HighPrimeDispersion B33HighPrimeVarianceBridge
open B33NatPairPoisson B33PositivePrimeWindow B33WindowDilation
open scoped Classical SchwartzMap
noncomputable section

theorem actual_first_cauchy (A C I : Finset ℕ) (alpha lam : ℕ → ℂ) (a : ℕ)
    (M : ℝ) (hM : 0 < M) (hA : ∀ m ∈ A,M ≤ (m:ℝ) ∧ (m:ℝ) ≤ 3*M)
    (principal : ℂ) :
    ‖∑ m ∈ A,alpha m*sourceRow C I lam (fun _ => 1) (a:ℤ) m‖^2 ≤
      (∑ m ∈ A,‖alpha m‖^2)*
        (‖B33HighPrimeHitExpansion.quadratic C I lam a M hM-principal‖+
          ‖B33HighPrimeMeanTotal.quadratic primeWindow M ⌈4*M⌉₊ C I lam (fun _ => 1)-principal‖+
          2*‖B33HighPrimeMeanRows.mixed primeWindow M ⌈4*M⌉₊ C I lam (fun _ => 1) a‖) := by
  let ψ : ℕ → ℝ := fun m => (primeWindow ((m:ℝ)/M)).re
  have hw (m : ℕ) : window primeWindow M hM (m:ℝ)=(ψ m:ℂ) := by
    simp only [window_apply,ψ,primeWindow_apply,Complex.ofReal_re]
  have hAB : A ⊆ primeRange M := by
    intro m hm
    refine mem_Icc.mpr ⟨Nat.zero_le _,?_⟩
    have hceil := Nat.le_ceil (4*M)
    have hmr : (m:ℝ) ≤ (⌈4*M⌉₊:ℝ) := (hA m hm).2.trans ((by linarith : 3*M ≤ 4*M).trans hceil)
    exact_mod_cast hmr
  have hψ : ∀ m ∈ primeRange M,0 ≤ ψ m := by
    intro m hm
    exact primeWindow_re_nonneg _
  have hψA : ∀ m ∈ A,1 ≤ ψ m := by
    intro m hm
    have hone := scaled_one hM (hA m hm).1 (hA m hm).2
    rw [hw] at hone
    have hh := congrArg Complex.re hone
    simpa only [Complex.ofReal_re,Complex.one_re] using hh.ge
  have hW : quad (primeRange M) ψ (hitRow C I lam (fun _ => 1) (a:ℤ))=
      B33HighPrimeHitExpansion.quadratic C I lam a M hM := by
    simp only [quad,B33HighPrimeHitExpansion.quadratic,hw]
  have hU : quad (primeRange M) ψ (meanRow C I lam (fun _ => 1))=
      B33HighPrimeMeanTotal.quadratic primeWindow M ⌈4*M⌉₊ C I lam (fun _ => 1) := by
    simp only [quad,←hw]
    rw [window_reindex M hM (fun m => meanRow C I lam (fun _ => 1) m*star (meanRow C I lam (fun _ => 1) m))]
    unfold B33HighPrimeMeanTotal.quadratic
    apply sum_congr rfl
    intro j hj
    ring
  have hMixed : mixed (primeRange M) ψ (hitRow C I lam (fun _ => 1) (a:ℤ))
      (meanRow C I lam (fun _ => 1))=
      B33HighPrimeMeanRows.mixed primeWindow M ⌈4*M⌉₊ C I lam (fun _ => 1) a := by
    simp only [mixed,←hw]
    rw [window_reindex M hM (fun m =>
      (hitRow C I lam (fun _ => 1) (a:ℤ) m-meanRow C I lam (fun _ => 1) m)*
        star (meanRow C I lam (fun _ => 1) m))]
    unfold B33HighPrimeMeanRows.mixed
    simp only [sourceRow_eq]
    apply sum_congr rfl
    intro j hj
    ring
  have hb := bound (primeRange M) ψ (hitRow C I lam (fun _ => 1) (a:ℤ))
    (meanRow C I lam (fun _ => 1)) principal
  rw [hW,hU,hMixed] at hb
  calc
    _ ≤ (∑ m ∈ A,‖alpha m‖^2)*
        (∑ m ∈ primeRange M,ψ m*‖sourceRow C I lam (fun _ => 1) (a:ℤ) m‖^2) :=
      B33FiniteCauchy.smooth_cauchy A (primeRange M) alpha
        (sourceRow C I lam (fun _ => 1) (a:ℤ)) ψ hAB hψ hψA
    _ ≤ _ := by
      simp only [sourceRow_eq]
      exact mul_le_mul_of_nonneg_left hb (sum_nonneg (fun _ _ => sq_nonneg _))

end
end B33HighPrimeFirstCSWindow

end

section

namespace B33HighPrimeFirstZeroMass

open Finset B33HighPrimePrimeFibers B33HighPrimePrimeCRT B33RHKernelMain
open scoped Classical
noncomputable section

theorem gcd_mass (T : ℕ) :
    (∑ n ∈ Ioc 0 T,∑ m ∈ Ioc 0 T,(n.gcd m:ℝ)) ≤ (T:ℝ)^2*(harmonic T:ℝ) := by
  have hset : Ioc 0 T=Icc 1 T := by ext j; simp only [mem_Ioc,mem_Icc]; omega
  calc
    _ ≤ ∑ n ∈ Ioc 0 T,(T:ℝ)*n.divisors.card := by
      apply sum_le_sum
      intro n hn
      simp_rw [Nat.gcd_comm n]
      rw [hset]
      exact_mod_cast B33GcdFrequency.gcd_sum_le T n (mem_Ioc.mp hn).1
    _ ≤ _ := by
      rw [←mul_sum,pow_two,mul_assoc]
      exact mul_le_mul_of_nonneg_left (B33DivisorHarmonicBudget.divisor_mass T) (by positivity)

theorem inverse_lcm_le {C n m : ℕ} (hC : 0 < C) (hn : C ≤ n) (hm : C ≤ m) :
    (1:ℝ)/(n.lcm m:ℝ) ≤ (n.gcd m:ℝ)/(C:ℝ)^2 := by
  have hn₀ : 0 < n := hC.trans_le hn
  have hm₀ : 0 < m := hC.trans_le hm
  have hg₀ : 0 < n.gcd m := Nat.gcd_pos_of_pos_left _ hn₀
  have hL₀ : 0 < n.lcm m := Nat.lcm_pos hn₀ hm₀
  have he : (n.gcd m:ℝ)*(n.lcm m:ℝ)=(n:ℝ)*m := by exact_mod_cast Nat.gcd_mul_lcm n m
  have hf : (1:ℝ)/(n.lcm m:ℝ)=(n.gcd m:ℝ)/((n:ℝ)*m) := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    nlinarith only [he]
  rw [hf]
  have hCn : (C:ℝ) ≤ n := by exact_mod_cast hn
  have hCm : (C:ℝ) ≤ m := by exact_mod_cast hm
  have hCC : (C:ℝ)^2 ≤ (n:ℝ)*m := by
    simpa only [pow_two] using mul_le_mul hCn hCm (Nat.cast_nonneg C) (Nat.cast_nonneg n)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    hCC

theorem lcm_mass (C T : ℕ) (hC : 0 < C) (J : Finset (ℕ×ℕ))
    (hJ : ∀ p ∈ J,C ≤ p.1 ∧ p.1 ≤ T ∧ C ≤ p.2 ∧ p.2 ≤ T) :
    (∑ p ∈ J,(1:ℝ)/(p.1.lcm p.2:ℝ)) ≤
      ((T:ℝ)^2/(C:ℝ)^2)*(harmonic T:ℝ) := by
  have hsub : J ⊆ (Ioc 0 T).product (Ioc 0 T) := by
    intro p hp
    obtain ⟨h₁,h₁T,h₂,h₂T⟩ := hJ p hp
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨hC.trans_le h₁,h₁T⟩,mem_Ioc.mpr ⟨hC.trans_le h₂,h₂T⟩⟩
  calc
    _ ≤ ∑ p ∈ J,(p.1.gcd p.2:ℝ)/(C:ℝ)^2 := by
      exact sum_le_sum (fun p hp => inverse_lcm_le hC (hJ p hp).1 (hJ p hp).2.2.1)
    _ ≤ ∑ p ∈ (Ioc 0 T).product (Ioc 0 T),(p.1.gcd p.2:ℝ)/(C:ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (∑ n ∈ Ioc 0 T,∑ m ∈ Ioc 0 T,(n.gcd m:ℝ))/(C:ℝ)^2 := by
      rw [product_eq_sprod,sum_product]
      simp only [sum_div]
    _ ≤ ((T:ℝ)^2*(harmonic T:ℝ))/(C:ℝ)^2 :=
      div_le_div_of_nonneg_right (gcd_mass T) (by positivity)
    _ = _ := by ring

def density (δ a c₁ c₂ lo hi : ℕ) : ℂ :=
  (compatibilityMass δ a c₁ c₂ lo hi-
    ((maskedPrimes a c₁ lo hi).card:ℂ)*(maskedPrimes a c₂ lo hi).card/(δ.totient:ℂ))/
      (c₁.lcm c₂:ℂ)

theorem actual_zero_mass (hGRH : TwistedGRH.GRHH) :
    ∃ K : ℝ,0 < K ∧ ∀ (N a lo hi C T : ℕ),
      1 ≤ a → a ≤ N → 16 ≤ lo → lo ≤ hi → hi ≤ a+1 → 0 < C → T ≤ N →
      ∀ (J : Finset (ℕ×ℕ)) (lam : ℕ → ℂ),
      (∀ p ∈ J,C ≤ p.1 ∧ p.1 ≤ T ∧ C ≤ p.2 ∧ p.2 ≤ T ∧ p.1.gcd p.2 ≤ lo) →
      (∀ p ∈ J,‖lam p.1‖ ≤ 1 ∧ ‖lam p.2‖ ≤ 1) →
      ‖∑ p ∈ J,lam p.1*star (lam p.2)*density (p.1.gcd p.2) a p.1 p.2 lo hi‖ ≤
        K^2*(L N)^4*(hi:ℝ)*((T:ℝ)^2/(C:ℝ)^2)*(harmonic T:ℝ) := by
  obtain ⟨K,hK,hb⟩ := actual_compatibility_bound hGRH
  refine ⟨K,hK,?_⟩
  intro N a lo hi C T ha haN hlo hlohi hhi hC hTN J lam hJ hlam
  let E := K^2*(L N)^4*(hi:ℝ)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hp (p : ℕ×ℕ) (hp : p ∈ J) :
      ‖lam p.1*star (lam p.2)*density (p.1.gcd p.2) a p.1 p.2 lo hi‖ ≤ E*((1:ℝ)/(p.1.lcm p.2:ℝ)) := by
    obtain ⟨h₁,h₁T,h₂,h₂T,hδ⟩ := hJ p hp
    have h₁₀ := hC.trans_le h₁
    have h₂₀ := hC.trans_le h₂
    letI : NeZero (p.1.gcd p.2) := ⟨(Nat.gcd_pos_of_pos_left _ h₁₀).ne'⟩
    have hh := hb N a p.1 p.2 lo hi (p.1.gcd p.2) ha h₁₀ h₂₀ haN (h₁T.trans hTN)
      (h₂T.trans hTN) hlo hδ hlohi hhi (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    rw [norm_mul,norm_mul,norm_star]
    have hden : ‖density (p.1.gcd p.2) a p.1 p.2 lo hi‖ ≤ E/(p.1.lcm p.2:ℝ) := by
      unfold density
      rw [norm_div,Complex.norm_natCast]
      exact div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)
    calc
      _ ≤ 1*1*(E/(p.1.lcm p.2:ℝ)) := by
        exact mul_le_mul (mul_le_mul (hlam p hp).1 (hlam p hp).2 (norm_nonneg _) zero_le_one)
          hden (norm_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ p ∈ J,‖lam p.1*star (lam p.2)*density (p.1.gcd p.2) a p.1 p.2 lo hi‖ := norm_sum_le _ _
    _ ≤ E*∑ p ∈ J,(1:ℝ)/(p.1.lcm p.2:ℝ) := by rw [mul_sum]; exact sum_le_sum hp
    _ ≤ E*(((T:ℝ)^2/(C:ℝ)^2)*(harmonic T:ℝ)) :=
      mul_le_mul_of_nonneg_left (lcm_mass C T hC J (fun p hp =>
        ⟨(hJ p hp).1,(hJ p hp).2.1,(hJ p hp).2.2.1,(hJ p hp).2.2.2.1⟩)) hE
    _ = _ := by dsimp only [E]; ring

end
end B33HighPrimeFirstZeroMass

end

section

namespace B33HighPrimeHardUniform

open Filter Finset B33HighPrimeAdmissibleRange B33HighPrimeCoefficientBounds
open B33HighPrimeTotalBudget B33HighPrimeGlobalPoisson B33HighPrimeCutoffScale
open B33HighPrimeModulusGeometry B33HighPrimeColoredRows
noncomputable section

theorem eventually_hard_squared (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ N : ℕ in atTop,∀ (a C Y : ℕ) (M : ℝ),
      0 < M → 0 < C → 0 < a → 0 < Y → a ≤ N → M*Y ≤ (N:ℝ) →
      (N:ℝ)^(1/2:ℝ) ≤ M*Y →
      (C:ℝ) ≤ Real.sqrt (M*Y)*(2+Real.log N)^K →
      Real.exp ((Real.log (2+Real.log N))^12) ≤ (Y:ℝ) →
      (Y:ℝ) ≤ (M*Y)^(1/15:ℝ)*(2+Real.log N)^K →
      (a:ℝ)/(M*Y) ≤ (2+Real.log N)^K →
      ∀ (I : Finset ℕ) (lam : ℕ → ℂ),I ⊆ primes a Y →
        (∀ c ∈ Ioc C (2*C),‖lam c‖ ≤ 1) → ∀ s : ℤ,s.natAbs=1 →
      ‖nonzeroTotal C a
        (fun δ => cutoff M ((Y:ℝ)^(1/4096:ℝ)) δ (upper C δ)) I lam M s‖^2 ≤
        (M*(Y:ℝ)^2)^2*((Y:ℝ)^(-1/2:ℝ)+(M*Y)^(-1/64:ℝ)) := by
  filter_upwards [eventually_admissible K hK,eventually_coefficients K] with N hN hCoeff
  intro a C Y M hM hC ha hY haN hXN hNX hCX hcut hYX haX I lam hI hl s hs
  have had := hN a C Y M hM hY haN hXN hNX hCX hcut hYX
  have hb := total_squared had.Nlarge hC ha hY haN had.modulus had.cap₂ had.cap₅ hM
    had.cutoff had.logFactor hCX hYX haX had.shortCutoff I hI lam hl s hs
  have hc := hCoeff Y (M*Y) hcut (by have := had.Ylarge; omega) had.Xlarge had.Nsquared had.Ysmall
  calc
    _ ≤ (M*(Y:ℝ)^2)^2*
        (B33HighPrimePointBudget.zeroCoefficient N Y ((Y:ℝ)^(1/4096:ℝ)) ((2+Real.log N)^K)+
          B33HighPrimePointBudget.nonzeroCoefficient N (M*Y) ((Y:ℝ)^(1/4096:ℝ)) ((2+Real.log N)^K))*
        (1+Real.log N)^2 := hb
    _ = (M*(Y:ℝ)^2)^2*
        ((1+Real.log N)^2*B33HighPrimePointBudget.zeroCoefficient N Y
          ((Y:ℝ)^(1/4096:ℝ)) ((2+Real.log N)^K)+
         (1+Real.log N)^2*B33HighPrimePointBudget.nonzeroCoefficient N (M*Y)
          ((Y:ℝ)^(1/4096:ℝ)) ((2+Real.log N)^K)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hc.1 hc.2) (sq_nonneg _)

end
end B33HighPrimeHardUniform

end

section

namespace B33HighPrimeTail

open Finset B33FirstPoissonTail
open scoped Classical SchwartzMap
noncomputable section

abbrev Label := (ℕ × ℕ) × (ℕ × ℕ)

def labelBox (R Y : ℕ) : Finset Label :=
  ((Ioc R (2*R)).product (Ioc R (2*R))).product
    ((Ioc Y (2*Y)).product (Ioc Y (2*Y)))

def period (δ : ℕ) (z : Label) : ℝ := (δ:ℝ)*z.1.1*z.1.2

theorem label_card (R Y : ℕ) (L : Finset Label) (hL : L ⊆ labelBox R Y) :
    L.card ≤ R^2*Y^2 := by
  apply (card_le_card hL).trans_eq
  simp only [labelBox,product_eq_sprod,card_product,Nat.card_Ioc]
  have hR : 2*R-R=R := by omega
  have hY : 2*Y-Y=Y := by omega
  rw [hR,hY]
  ring

theorem period_bounds {δ R Y : ℕ} (hδ : 0 < δ) (hR : 0 < R)
    {z : Label} (hz : z ∈ labelBox R Y) :
    0 < period δ z ∧ period δ z ≤ 4*(δ:ℝ)*(R:ℝ)^2 := by
  obtain ⟨hr,_⟩ := mem_product.mp hz
  obtain ⟨h₁,h₂⟩ := mem_product.mp hr
  obtain ⟨hr₁,hR₁⟩ := mem_Ioc.mp h₁
  obtain ⟨hr₂,hR₂⟩ := mem_Ioc.mp h₂
  have h₁₀ : (0:ℝ) < z.1.1 := by exact_mod_cast (hR.trans hr₁)
  have h₂₀ : (0:ℝ) < z.1.2 := by exact_mod_cast (hR.trans hr₂)
  have h₁R : (z.1.1:ℝ) ≤ 2*R := by exact_mod_cast hR₁
  have h₂R : (z.1.2:ℝ) ≤ 2*R := by exact_mod_cast hR₂
  constructor
  · unfold period
    positivity
  · unfold period
    calc
      _ ≤ (δ:ℝ)*(2*R)*(2*R) := by gcongr
      _ = _ := by ring

theorem full_tail (ψ : 𝓢(ℝ,ℂ)) (order : ℕ) :
    ∃ C : ℝ,0 < C ∧ ∀ (δ R Y : ℕ) (M Cut : ℝ) (hM : 0 < M)
      (L : Finset Label) (b : Label → ℂ) (r : Label → ℤ → ℂ),
      0 < δ → 0 < R → 0 < Cut → L ⊆ labelBox R Y →
      (∀ z ∈ L,‖b z‖ ≤ 1) → (∀ z ∈ L,∀ h,‖r z h‖ ≤ 1) →
      ‖∑ z ∈ L,b z*(∑' h : ℤ,tailTerm ψ M hM (period δ z)
        ⌊Cut*(4*(δ:ℝ)*(R:ℝ)^2)/M⌋₊ (r z) h)‖ ≤
          4*C*(δ:ℝ)*(R:ℝ)^4*(Y:ℝ)^2/(M*Cut^order) := by
  obtain ⟨C,hC,ht⟩ := finite_label_tail_bound (ι := Label) ψ order
  refine ⟨C,hC,?_⟩
  intro δ R Y M Cut hM L b r hδ hR hCut hL hb hr
  have hmax : 0 < 4*(δ:ℝ)*(R:ℝ)^2 := by positivity
  have hper (z : Label) (hz : z ∈ L) := period_bounds hδ hR (hL hz)
  have hh := ht L M (4*(δ:ℝ)*(R:ℝ)^2) Cut 1 hM (period δ) r b hmax hCut
    zero_le_one hper hr hb
  apply hh.trans
  have hc : (L.card:ℝ) ≤ (R:ℝ)^2*(Y:ℝ)^2 := by exact_mod_cast label_card R Y L hL
  calc
    _ ≤ ((R:ℝ)^2*(Y:ℝ)^2)*1*C*(4*(δ:ℝ)*(R:ℝ)^2)/(M*Cut^order) := by gcongr
    _ = _ := by ring

end
end B33HighPrimeTail

end

section

namespace B33HighPrimeIntervalTail

open Finset B33FirstPoissonTail B33HighPrimeTail B33HighPrimeCutoffScale
open scoped Classical SchwartzMap
noncomputable section

def intervalBox (A P Y : ℕ) : Finset Label :=
  ((Ico A (A+P)).product (Ico A (A+P))).product
    ((Ioc Y (2*Y)).product (Ioc Y (2*Y)))

theorem interval_card (A P Y : ℕ) (L : Finset Label) (hL : L ⊆ intervalBox A P Y) :
    L.card ≤ P^2*Y^2 := by
  apply (card_le_card hL).trans_eq
  simp only [intervalBox,product_eq_sprod,card_product,Nat.card_Ico,Nat.card_Ioc]
  have hP : A+P-A=P := by omega
  have hY : 2*Y-Y=Y := by omega
  rw [hP,hY]
  ring

theorem period_bounds {δ A P T Y : ℕ} (hδ : 0 < δ) (hA : 0 < A) (hT : A+P ≤ T+1)
    {z : Label} (hz : z ∈ intervalBox A P Y) :
    0 < period δ z ∧ period δ z ≤ (δ:ℝ)*(T:ℝ)^2 := by
  obtain ⟨hr,_⟩ := mem_product.mp hz
  obtain ⟨h₁,h₂⟩ := mem_product.mp hr
  have hr₁₀ : (0:ℝ)<z.1.1 := by exact_mod_cast hA.trans_le (mem_Ico.mp h₁).1
  have hr₂₀ : (0:ℝ)<z.1.2 := by exact_mod_cast hA.trans_le (mem_Ico.mp h₂).1
  have hr₁T : (z.1.1:ℝ) ≤ T := by exact_mod_cast (show z.1.1 ≤ T by have := mem_Ico.mp h₁; omega)
  have hr₂T : (z.1.2:ℝ) ≤ T := by exact_mod_cast (show z.1.2 ≤ T by have := mem_Ico.mp h₂; omega)
  constructor
  · unfold period
    positivity
  · unfold period
    calc
      _ ≤ (δ:ℝ)*(T:ℝ)*(T:ℝ) := by gcongr
      _ = _ := by ring

theorem actual_tail (ψ : 𝓢(ℝ,ℂ)) (order : ℕ) :
    ∃ C : ℝ,0 < C ∧ ∀ (δ A P T Y a : ℕ) (M Cut : ℝ) (hM : 0 < M)
      (L : Finset Label) (b : Label → ℂ),
      0 < δ → 0 < A → 0 < T → A+P ≤ T+1 → 0 < Cut → L ⊆ intervalBox A P Y →
      (∀ z ∈ L,‖b z‖ ≤ 1) →
      ‖∑ z ∈ L,b z*(∑' h : ℤ,tailTerm ψ M hM (period δ z) (cutoff M Cut δ T)
        (fun h => B33ActualRowPhase.rowPhase δ z.1.1 z.1.2 h (a:ℤ) (a:ℤ) z.2.1 z.2.2) h)‖ ≤
          C*(δ:ℝ)*(P:ℝ)^2*(T:ℝ)^2*(Y:ℝ)^2/(M*Cut^order) := by
  obtain ⟨C,hC,ht⟩ := finite_label_tail_bound (ι:=Label) ψ order
  refine ⟨C,hC,?_⟩
  intro δ A P T Y a M Cut hM L b hδ hA hT hAT hCut hL hb
  have hmax : (0:ℝ)<(δ:ℝ)*(T:ℝ)^2 := by positivity
  have hper (z : Label) (hz : z ∈ L) := period_bounds hδ hA hAT (hL hz)
  have hphase (z : Label) (hz : z ∈ L) (h : ℤ) :
      ‖B33ActualRowPhase.rowPhase δ z.1.1 z.1.2 h (a:ℤ) (a:ℤ) z.2.1 z.2.2‖ ≤ 1 :=
    B33SignedFirstFrequencies.rowPhase_norm_le _ _ _ _ _ _ _ _
  have h := ht L M ((δ:ℝ)*(T:ℝ)^2) Cut 1 hM (period δ)
    (fun z h => B33ActualRowPhase.rowPhase δ z.1.1 z.1.2 h (a:ℤ) (a:ℤ) z.2.1 z.2.2)
    b hmax hCut zero_le_one hper hphase hb
  have hcard : (L.card:ℝ) ≤ (P:ℝ)^2*(Y:ℝ)^2 := by exact_mod_cast interval_card A P Y L hL
  have hcut : cutoff M Cut δ T=⌊Cut*((δ:ℝ)*(T:ℝ)^2)/M⌋₊ := by
    unfold cutoff
    congr 1
    ring
  rw [hcut]
  apply h.trans
  change _ ≤ _
  calc
    _ ≤ ((P:ℝ)^2*(Y:ℝ)^2)*1*C*((δ:ℝ)*(T:ℝ)^2)/(M*Cut^order) := by gcongr
    _ = _ := by ring

end
end B33HighPrimeIntervalTail

end

section

namespace B33PrincipalTail
open Finset B33TripleDivisorMass
open scoped Classical
noncomputable section

theorem reciprocal_square_tail (K T d : ℕ) (hK : 0 < K) (hd : 0 < d) :
    (∑ m ∈ Ioo (K/d) (T+1), 1/((d*m : ℕ) : ℝ)^2) ≤ 2/((K : ℝ)*d) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hcut : (K : ℝ) ≤ (d : ℝ)*((K/d : ℕ)+1) := by
    have hr := Nat.mod_lt K hd
    have he := Nat.mod_add_div K d
    have hn : K ≤ d*(K/d+1) := by nlinarith
    exact_mod_cast hn
  have hden : (0 : ℝ) < ((K/d : ℕ) : ℝ)+1 := by positivity
  calc
    _ = (1/(d : ℝ)^2) * ∑ m ∈ Ioo (K/d) (T+1), ((m : ℝ)^2)⁻¹ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro m _
      simp only [Nat.cast_mul,mul_pow,one_div,mul_inv_rev]
      ring
    _ ≤ (1/(d : ℝ)^2) * (2/((K/d : ℕ)+1)) :=
      mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le (α := ℝ) (K/d) (T+1)) (by positivity)
    _ ≤ (1/(d : ℝ)^2) * (2*d/K) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (div_le_div_iff₀ hden hKr).mpr
      nlinarith
    _ = _ := by field_simp

theorem divisor_reciprocal_square_tail (K T : ℕ) (hK : 0 < K) :
    (∑ n ∈ Ioc K T, (n.divisors.card : ℝ)/(n : ℝ)^2) ≤ 2*H T/(K : ℝ) := by
  let source := (Ioc K T).sigma (fun n => n.divisors)
  let target := (Icc 1 T).sigma (fun d => Ioo (K/d) (T+1))
  let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun x => ⟨x.2,x.1/x.2⟩
  have he : (∑ n ∈ Ioc K T, (n.divisors.card : ℝ)/(n : ℝ)^2) =
      ∑ x ∈ source, 1/(x.1 : ℝ)^2 := by
    rw [sum_sigma]
    apply sum_congr rfl
    intro n _
    simp only [sum_const,nsmul_eq_mul,div_eq_mul_inv,one_mul]
  have hinj : Set.InjOn f source := by
    rintro ⟨n,d⟩ hx ⟨m,e⟩ hy h
    have hdx := Nat.dvd_of_mem_divisors (mem_sigma.mp hx).2
    have hey := Nat.dvd_of_mem_divisors (mem_sigma.mp hy).2
    have h1 := congrArg (fun z : (Σ _ : ℕ, ℕ) => z.1) h
    have h2 := congrArg (fun z : (Σ _ : ℕ, ℕ) => z.2) h
    dsimp [f] at h1 h2
    have hnm : n = m := by
      calc
        n = d*(n/d) := (Nat.mul_div_cancel' hdx).symm
        _ = d*(m/e) := congrArg (fun x => d*x) h2
        _ = e*(m/e) := by rw [h1]
        _ = m := Nat.mul_div_cancel' hey
    subst m
    subst e
    rfl
  have hmap : image f source ⊆ target := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hn,hd⟩ := mem_sigma.mp hx
    obtain ⟨hKn,hnT⟩ := mem_Ioc.mp hn
    have hn0 : 0 < x.1 := by omega
    have hdiv := Nat.dvd_of_mem_divisors hd
    have hd0 := Nat.pos_of_dvd_of_pos hdiv hn0
    have hdT : x.2 ≤ T := (Nat.le_of_dvd hn0 hdiv).trans hnT
    have hm : K/x.2 < x.1/x.2 := by
      apply (Nat.div_lt_iff_lt_mul hd0).mpr
      simpa only [Nat.div_mul_cancel hdiv] using hKn
    have hmT : x.1/x.2 < T+1 := by
      have hh := (Nat.div_le_self x.1 x.2).trans hnT
      omega
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd0,hdT⟩,mem_Ioo.mpr ⟨hm,hmT⟩⟩
  have hsum : (∑ x ∈ source, 1/(x.1 : ℝ)^2) ≤
      ∑ y ∈ target, 1/((y.1*y.2 : ℕ) : ℝ)^2 := by
    apply sum_le_sum_of_injOn f hinj hmap
    · intro x hx
      have hdiv := Nat.dvd_of_mem_divisors (mem_sigma.mp hx).2
      dsimp only [f]
      rw [Nat.mul_div_cancel' hdiv]
    · intro y _ _
      positivity
  calc
    _ = ∑ x ∈ source, 1/(x.1 : ℝ)^2 := he
    _ ≤ ∑ y ∈ target, 1/((y.1*y.2 : ℕ) : ℝ)^2 := hsum
    _ = ∑ d ∈ Icc 1 T, ∑ m ∈ Ioo (K/d) (T+1), 1/((d*m : ℕ) : ℝ)^2 := by
      rw [sum_sigma]
    _ ≤ ∑ d ∈ Icc 1 T, 2/((K : ℝ)*d) := by
      apply sum_le_sum
      intro d hd
      exact reciprocal_square_tail K T d hK (mem_Icc.mp hd).1
    _ = _ := by
      unfold H
      rw [mul_sum,sum_div]
      apply sum_congr rfl
      intro d _
      ring

theorem inverse_totient_point (n : ℕ) (hn : 0 < n) :
    1/((n : ℝ)*n.totient) ≤ (n.divisors.card : ℝ)/(n : ℝ)^2 := by
  have hφ : 0 < n.totient := Nat.totient_pos.mpr hn
  have hnat : n ≤ n.divisors.card*n.totient := by
    calc
      n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
      _ ≤ ∑ _d ∈ n.divisors, n.totient := by
        apply sum_le_sum
        intro d hd
        exact Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = _ := by simp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hφR : (0 : ℝ) < n.totient := by exact_mod_cast hφ
  have hc : (n : ℝ) ≤ (n.divisors.card : ℝ)*n.totient := by exact_mod_cast hnat
  apply (div_le_div_iff₀ (mul_pos hnR hφR) (sq_pos_of_pos hnR)).mpr
  nlinarith

theorem inverse_totient_tail (K T : ℕ) (hK : 0 < K) :
    (∑ n ∈ Ioc K T, 1/((n : ℝ)*n.totient)) ≤ 2*H T/(K : ℝ) := by
  apply (sum_le_sum (fun n hn => inverse_totient_point n
    (show 0 < n from lt_trans hK (mem_Ioc.mp hn).1))).trans
  exact divisor_reciprocal_square_tail K T hK

end
end B33PrincipalTail

end

section

namespace B33PrincipalGcdTail
open Finset B33TripleDivisorMass B33PrincipalTail
open scoped Classical
noncomputable section

theorem gcd_fiber_card (C T d : ℕ) (hC : 0 < C) (hd : 0 < d)
    (J : Finset (ℕ×ℕ))
    (hJ : ∀ p ∈ J, C ≤ p.1 ∧ p.1 ≤ T ∧ C ≤ p.2 ∧ p.2 ≤ T) :
    (J.filter (fun p => p.1.gcd p.2=d)).card ≤ (T/d)^2 := by
  have hcard : (J.filter (fun p => p.1.gcd p.2=d)).card ≤
      ((Icc 1 (T/d)) ×ˢ (Icc 1 (T/d))).card := by
    apply card_le_card_of_injOn (fun p : ℕ×ℕ => (p.1/d,p.2/d))
    · intro p hp
      obtain ⟨hp,hg⟩ := mem_filter.mp hp
      obtain ⟨h1,h1T,h2,h2T⟩ := hJ p hp
      have hd1 : d ∣ p.1 := hg ▸ Nat.gcd_dvd_left p.1 p.2
      have hd2 : d ∣ p.2 := hg ▸ Nat.gcd_dvd_right p.1 p.2
      have h1pos := hC.trans_le h1
      have h2pos := hC.trans_le h2
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1pos hd1) hd,
        Nat.div_le_div_right h1T⟩,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h2pos hd2) hd,
        Nat.div_le_div_right h2T⟩⟩
    · intro p hp r hr he
      obtain ⟨_,hpg⟩ := mem_filter.mp hp
      obtain ⟨_,hrg⟩ := mem_filter.mp hr
      have hd1 : d ∣ p.1 := hpg ▸ Nat.gcd_dvd_left p.1 p.2
      have hd2 : d ∣ p.2 := hpg ▸ Nat.gcd_dvd_right p.1 p.2
      have he1 : d ∣ r.1 := hrg ▸ Nat.gcd_dvd_left r.1 r.2
      have he2 : d ∣ r.2 := hrg ▸ Nat.gcd_dvd_right r.1 r.2
      have h1 := congrArg (fun z : ℕ×ℕ => d*z.1) he
      have h2 := congrArg (fun z : ℕ×ℕ => d*z.2) he
      dsimp only at h1 h2
      rw [Nat.mul_div_cancel' hd1,Nat.mul_div_cancel' he1] at h1
      rw [Nat.mul_div_cancel' hd2,Nat.mul_div_cancel' he2] at h2
      exact Prod.ext h1 h2
  simpa [pow_two] using hcard

theorem inverse_lcm_totient_le (C n m : ℕ) (hC : 0 < C) (hn : C ≤ n) (hm : C ≤ m) :
    1/((n.lcm m : ℝ)*(n.gcd m).totient) ≤
      (n.gcd m : ℝ)/((C : ℝ)^2*(n.gcd m).totient) := by
  have hn0 := hC.trans_le hn
  have hm0 := hC.trans_le hm
  have hg := Nat.gcd_pos_of_pos_left m hn0
  have hl := Nat.lcm_pos hn0 hm0
  have hφ := Nat.totient_pos.mpr hg
  have hprod : (n.gcd m : ℝ)*(n.lcm m : ℝ)=(n : ℝ)*m := by
    exact_mod_cast Nat.gcd_mul_lcm n m
  have hCprod : (C : ℝ)^2 ≤ (n : ℝ)*m := by
    exact_mod_cast (show C^2 ≤ n*m by simpa only [pow_two] using Nat.mul_le_mul hn hm)
  have heq : 1/((n.lcm m : ℝ)*(n.gcd m).totient)=
      (n.gcd m : ℝ)/((n : ℝ)*m*(n.gcd m).totient) := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    nlinarith
  rw [heq]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_right hCprod (Nat.cast_nonneg _))

theorem principal_gcd_tail (C T K : ℕ) (hC : 0 < C) (hK : 0 < K)
    (J : Finset (ℕ×ℕ))
    (hJ : ∀ p ∈ J, C ≤ p.1 ∧ p.1 ≤ T ∧ C ≤ p.2 ∧ p.2 ≤ T) :
    (∑ p ∈ J.filter (fun p => K < p.1.gcd p.2),
      1/((p.1.lcm p.2 : ℝ)*(p.1.gcd p.2).totient)) ≤
      ((T : ℝ)^2/(C : ℝ)^2)*(2*H T/(K : ℝ)) := by
  let F := J.filter (fun p => K < p.1.gcd p.2)
  have hF (p : ℕ×ℕ) (hp : p ∈ F) : p ∈ J := (mem_filter.mp hp).1
  have hmap (p : ℕ×ℕ) (hp : p ∈ F) : p.1.gcd p.2 ∈ Ioc K T := by
    have hn0 := hC.trans_le (hJ p (hF p hp)).1
    exact mem_Ioc.mpr ⟨(mem_filter.mp hp).2,
      (Nat.gcd_le_left p.2 hn0).trans (hJ p (hF p hp)).2.1⟩
  calc
    _ ≤ ∑ p ∈ F,(p.1.gcd p.2 : ℝ)/((C : ℝ)^2*(p.1.gcd p.2).totient) := by
      apply sum_le_sum
      intro p hp
      exact inverse_lcm_totient_le C p.1 p.2 hC (hJ p (hF p hp)).1 (hJ p (hF p hp)).2.2.1
    _ = ∑ d ∈ Ioc K T, ((F.filter (fun p => p.1.gcd p.2=d)).card : ℝ)*
        ((d : ℝ)/((C : ℝ)^2*d.totient)) := by
      rw [←sum_fiberwise_of_maps_to hmap]
      apply sum_congr rfl
      intro d hd
      have he (p : ℕ×ℕ) (hp : p ∈ F.filter (fun p => p.1.gcd p.2=d)) :
          (p.1.gcd p.2 : ℝ)/((C : ℝ)^2*(p.1.gcd p.2).totient)=
            (d : ℝ)/((C : ℝ)^2*d.totient) := by rw [(mem_filter.mp hp).2]
      rw [sum_congr rfl he]
      simp
    _ ≤ ∑ d ∈ Ioc K T, ((T : ℝ)^2/(C : ℝ)^2)*(1/((d : ℝ)*d.totient)) := by
      apply sum_le_sum
      intro d hd
      have hd0 : 0 < d := hK.trans (mem_Ioc.mp hd).1
      have hc := gcd_fiber_card C T d hC hd0 F (fun p hp => hJ p (hF p hp))
      have hcr : ((F.filter (fun p => p.1.gcd p.2=d)).card : ℝ) ≤ ((T : ℝ)/d)^2 := by
        apply (Nat.cast_le.mpr hc).trans
        push_cast
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_div_le (α := ℝ)) 2
      calc
        _ ≤ ((T : ℝ)/d)^2*((d : ℝ)/((C : ℝ)^2*d.totient)) :=
          mul_le_mul_of_nonneg_right hcr (by positivity)
        _ = _ := by field_simp
    _ = ((T : ℝ)^2/(C : ℝ)^2)*(∑ d ∈ Ioc K T,1/((d : ℝ)*d.totient)) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (inverse_totient_tail K T hK) (by positivity)

end
end B33PrincipalGcdTail

end

section

namespace B33HighPrimeLargePrincipal

open Finset B33HighPrimeMeanRows B33HighPrimeMeanTotal B33HighPrimeMeanPeriod
open scoped Classical
noncomputable section

theorem principal_tail (C T K : ℕ) (hC : 0 < C) (hK : 0 < K)
    (J : Finset (ℕ×ℕ))
    (hJ : ∀ p ∈ J,C ≤ p.1 ∧ p.1 ≤ T ∧ C ≤ p.2 ∧ p.2 ≤ T)
    (I : Finset ℕ) (lam beta : ℕ → ℂ)
    (hl : ∀ p ∈ J,‖lam p.1‖ ≤ 1 ∧ ‖lam p.2‖ ≤ 1)
    (hb : ∀ n ∈ I,‖beta n‖ ≤ 1) :
    ‖∑ p ∈ J.filter (fun p => K < p.1.gcd p.2),
      coefficient I lam beta p.1*star (coefficient I lam beta p.2)*pairDensity p.1 p.2‖ ≤
      (I.card:ℝ)^2*((T:ℝ)^2/(C:ℝ)^2)*(2*(harmonic T:ℝ)/(K:ℝ)) := by
  have hmass := B33PrincipalGcdTail.principal_gcd_tail C T K hC hK J hJ
  rw [B33DivisorAPLog.H_eq_harmonic] at hmass
  have hp (p : ℕ×ℕ) (hp : p ∈ J.filter (fun p => K < p.1.gcd p.2)) :
      ‖coefficient I lam beta p.1*star (coefficient I lam beta p.2)*pairDensity p.1 p.2‖ ≤
        (I.card:ℝ)^2*(1/((p.1.lcm p.2:ℝ)*(p.1.gcd p.2).totient)) := by
    have hpJ := (mem_filter.mp hp).1
    have hp₁ := hC.trans_le (hJ p hpJ).1
    have hp₂ := hC.trans_le (hJ p hpJ).2.2.1
    have h₁ : ‖coefficient I lam beta p.1‖ ≤ (I.card:ℝ) := by
      rw [coefficient,norm_mul]
      exact (mul_le_mul (hl p hpJ).1 (primeMass_norm I beta hb p.1) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    have h₂ : ‖coefficient I lam beta p.2‖ ≤ (I.card:ℝ) := by
      rw [coefficient,norm_mul]
      exact (mul_le_mul (hl p hpJ).2 (primeMass_norm I beta hb p.2) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    have hdensity : ‖pairDensity p.1 p.2‖=1/((p.1.lcm p.2:ℝ)*(p.1.gcd p.2).totient) := by
      rw [pairDensity_eq hp₁ hp₂,norm_div,norm_one,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
    rw [norm_mul,norm_mul,norm_star,hdensity]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa only [pow_two] using mul_le_mul h₁ h₂ (norm_nonneg _) (Nat.cast_nonneg I.card)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ (I.card:ℝ)^2*∑ p ∈ J.filter (fun p => K < p.1.gcd p.2),
        1/((p.1.lcm p.2:ℝ)*(p.1.gcd p.2).totient) := by rw [mul_sum]; exact sum_le_sum hp
    _ ≤ (I.card:ℝ)^2*(((T:ℝ)^2/(C:ℝ)^2)*(2*(harmonic T:ℝ)/(K:ℝ))) :=
      mul_le_mul_of_nonneg_left hmass (sq_nonneg _)
    _ = _ := by ring

end
end B33HighPrimeLargePrincipal

end

section

namespace B33HighPrimeZeroCounts

open Finset B33HighPrimeHitExpansion B33HighPrimePrimePairRows
open B33HighPrimeMeanRows B33HighPrimePrimeFibers
open scoped Classical
noncomputable section

def compatibility (I : Finset ℕ) (δ c d : ℕ) : ℂ :=
  ∑ z ∈ I.product I,
    if z.1.Coprime c ∧ z.2.Coprime d ∧ z.1 ≡ z.2 [MOD δ] then 1 else 0

def offCompatibility (I : Finset ℕ) (δ c d : ℕ) : ℂ :=
  ∑ z ∈ pairs I δ,if z.1.Coprime c ∧ z.2.Coprime d then 1 else 0

def diagonalCount (I : Finset ℕ) (c d : ℕ) : ℂ :=
  ((I.filter (fun n => n.Coprime c ∧ n.Coprime d)).card:ℂ)

theorem off_eq (I : Finset ℕ) (δ c d : ℕ) :
    offCompatibility I δ c d=compatibility I δ c d-diagonalCount I c d := by
  have hs := sum_diagonal_off I (fun z =>
    if z.1.Coprime c ∧ z.2.Coprime d ∧ z.1 ≡ z.2 [MOD δ] then (1:ℂ) else 0)
  have hdiag : (∑ n ∈ I,
      if n.Coprime c ∧ n.Coprime d ∧ n ≡ n [MOD δ] then (1:ℂ) else 0)=diagonalCount I c d := by
    simp only [Nat.ModEq.refl,and_true,diagonalCount]
    rw [←sum_filter]
    simp
  have hoff : (∑ z ∈ off I,
      if z.1.Coprime c ∧ z.2.Coprime d ∧ z.1 ≡ z.2 [MOD δ] then (1:ℂ) else 0)=
      offCompatibility I δ c d := by
    simp only [offCompatibility,pairs,off,sum_filter]
    apply sum_congr rfl
    intro z hz
    split_ifs <;> simp_all
  change compatibility I δ c d=_ at hs
  rw [hdiag,hoff] at hs
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hs.symm)

theorem primeMass_card (I : Finset ℕ) (c : ℕ) :
    primeMass I (fun _ => 1) c=((I.filter (fun p => p.Coprime c)).card:ℂ) := by
  unfold primeMass
  rw [←sum_filter]
  simp

theorem masked_set (a c lo hi : ℕ) :
    (B33PrimeWindowGRH.primeWindow a lo hi).filter (fun p => p.Coprime c)=
      maskedPrimes a c lo hi := by
  ext p
  simp only [B33PrimeWindowGRH.primeWindow,maskedPrimes,mem_filter,
    Nat.coprime_mul_iff_right]
  tauto

theorem actual_compatibility (a δ c d lo hi : ℕ) :
    compatibility (B33PrimeWindowGRH.primeWindow a lo hi) δ c d=
      B33HighPrimePrimeCRT.compatibilityMass δ a c d lo hi := by
  unfold compatibility B33HighPrimePrimeCRT.compatibilityMass
  rw [←masked_set a c lo hi,←masked_set a d lo hi]
  simp only [sum_filter,product_eq_sprod,sum_product]
  apply sum_congr rfl
  intro p hp
  by_cases hpc : p.Coprime c
  · rw [if_pos hpc]
    apply sum_congr rfl
    intro q hq
    by_cases hqd : q.Coprime d
    · rw [if_pos hqd]
      apply if_congr _ rfl rfl
      constructor
      · intro h
        exact (ZMod.natCast_eq_natCast_iff p q δ).mpr h.2.2
      · intro h
        exact ⟨hpc,hqd,(ZMod.natCast_eq_natCast_iff p q δ).mp h⟩
    · have hn : ¬(p.Coprime c ∧ q.Coprime d ∧ p ≡ q [MOD δ]) := fun h => hqd h.2.1
      rw [if_neg hqd,if_neg hn]
  · rw [if_neg hpc]
    apply sum_eq_zero
    intro q hq
    exact if_neg (fun h => hpc h.1)

end
end B33HighPrimeZeroCounts

end

section

namespace B33HighPrimeZeroDiagonal

open Finset B33NatPairPoisson B33PositivePrimeWindow B33WindowDilation
open scoped Classical SchwartzMap FourierTransform
noncomputable section

theorem row_zero {δ r₁ r₂ : ℕ} (hc : (δ*r₁).Coprime r₂) (a n n' : ℕ) :
    B33ActualRowPhase.rowPhase δ r₁ r₂ 0 (a:ℤ) (a:ℤ) n n'=
      if n.Coprime (δ*r₁) ∧ n'.Coprime (δ*r₂) then 1 else 0 := by
  unfold B33ActualRowPhase.rowPhase
  rw [dif_pos hc]
  simp only [Int.cast_natCast,ZMod.isUnit_iff_coprime]
  split_ifs <;> simp [B33ActualCRTPhase.e]

theorem frequency_zero {δ r₁ r₂ : ℕ} (hc : (δ*r₁).Coprime r₂) (a n n' : ℕ)
    (M : ℝ) (hM : 0 < M) :
    rowFrequency δ r₁ r₂ a a n n' M hM 0=
      ((M/((δ*r₁*r₂:ℕ):ℝ):ℝ):ℂ)*(𝓕 primeWindow) 0*
        (if n.Coprime (δ*r₁) ∧ n'.Coprime (δ*r₂) then (1:ℂ) else 0) := by
  rw [rowFrequency,frequency_window,row_zero hc]
  simp only [Int.cast_zero,mul_zero]

def density (I : Finset ℕ) (c d : ℕ) : ℂ :=
  (((I.filter (fun n => n.Coprime c ∧ n.Coprime d)).card:ℕ):ℂ)/(c.lcm d:ℂ)

theorem density_norm (I : Finset ℕ) (c d : ℕ) :
    ‖density I c d‖ ≤ (I.card:ℝ)/(c.lcm d:ℝ) := by
  rw [density,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_filter_le I _) (Nat.cast_nonneg _)

theorem sum_density_bound (I : Finset ℕ) (T : ℕ) (J : Finset (ℕ×ℕ))
    (hJ : J ⊆ (Ioc 0 T).product (Ioc 0 T)) (lam : ℕ → ℂ)
    (hl : ∀ p ∈ J,‖lam p.1‖ ≤ 1 ∧ ‖lam p.2‖ ≤ 1) :
    ‖∑ p ∈ J,lam p.1*star (lam p.2)*density I p.1 p.2‖ ≤
      (I.card:ℝ)*(harmonic T:ℝ)^3 := by
  have hmass : (∑ p ∈ J,1/(p.1.lcm p.2:ℝ)) ≤ (harmonic T:ℝ)^3 := by
    apply (sum_le_sum_of_subset_of_nonneg hJ (by intros; positivity)).trans
    simp only [product_eq_sprod,sum_product,one_div]
    exact B33DivisorHarmonicBudget.reciprocal_lcm T
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ J,(I.card:ℝ)/(p.1.lcm p.2:ℝ) := by
      apply sum_le_sum
      intro p hp
      rw [norm_mul,norm_mul,norm_star]
      exact (mul_le_mul (mul_le_mul (hl p hp).1 (hl p hp).2 (norm_nonneg _) zero_le_one)
        (density_norm I p.1 p.2) (norm_nonneg _) (by norm_num : (0:ℝ)≤1*1)).trans_eq (by ring)
    _ = (I.card:ℝ)*∑ p ∈ J,1/(p.1.lcm p.2:ℝ) := by rw [mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _)

end
end B33HighPrimeZeroDiagonal

end

section

namespace B33HighPrimeZeroLayers

open Finset B33HighPrimeZeroCounts B33HighPrimeZeroDiagonal
open B33HighPrimeModulusGeometry B33HighPrimeGcdRows B33HighPrimeLayerSource
open B33HighPrimeGlobalPoisson B33HighPrimePrimePairRows
open B33NatPairPoisson B33PositivePrimeWindow
open scoped Classical SchwartzMap FourierTransform
noncomputable section

def offDensity (I : Finset ℕ) (c d : ℕ) : ℂ :=
  offCompatibility I (c.gcd d) c d/(c.lcm d:ℂ)

def fullDensity (I : Finset ℕ) (c d : ℕ) : ℂ :=
  compatibility I (c.gcd d) c d/(c.lcm d:ℂ)

theorem density_split (I : Finset ℕ) (c d : ℕ) :
    offDensity I c d=fullDensity I c d-B33HighPrimeZeroDiagonal.density I c d := by
  simp only [offDensity,fullDensity,off_eq,diagonalCount,
    B33HighPrimeZeroDiagonal.density,sub_div]

theorem reduced_density (I : Finset ℕ) (δ r₁ r₂ : ℕ) (hc : r₁.Coprime r₂) :
    offDensity I (δ*r₁) (δ*r₂)=offCompatibility I δ (δ*r₁) (δ*r₂)/((δ*r₁*r₂:ℕ):ℂ) := by
  have hg : (δ*r₁).gcd (δ*r₂)=δ := by rw [Nat.gcd_mul_left,hc.gcd_eq_one,mul_one]
  have hL : (δ*r₁).lcm (δ*r₂)=δ*r₁*r₂ := by
    rw [Nat.lcm_mul_left,hc.lcm_eq_mul,mul_assoc]
  rw [offDensity,hg,hL]

theorem zero_layer (C δ a : ℕ) (hδ : 0 < δ) (I : Finset ℕ) (lam : ℕ → ℂ)
    (hsq : ∀ r ∈ Icc (lower C δ) (upper C δ),lam (δ*r) ≠ 0 → Squarefree (δ*r))
    (M : ℝ) (hM : 0 < M) :
    zeroLayer (pairs I δ) δ (lower C δ) (length C δ) a
      (Icc (lower C δ) (upper C δ)) (fun r => lam (δ*r))
        (fun r => star (lam (δ*r))) M hM=
      ((M:ℂ)*(𝓕 primeWindow) 0)*
        ∑ r ∈ reduced C δ,lam (δ*r.1)*star (lam (δ*r.2))*offDensity I (δ*r.1) (δ*r.2) := by
  unfold zeroLayer
  rw [sum_interval C δ (fun r₁ => ∑ r ∈ Icc (lower C δ) (upper C δ),
    ∑ z ∈ pairs I δ,lam (δ*r₁)*star (lam (δ*r))*rowFrequency δ r₁ r a a z.1 z.2 M hM 0)]
  simp only [reduced,sum_filter,product_eq_sprod,sum_product,mul_sum]
  apply sum_congr rfl
  intro r₁ hr₁
  apply sum_congr rfl
  intro r₂ hr₂
  by_cases hl₂ : lam (δ*r₂)=0
  · simp only [hl₂,star_zero,mul_zero,zero_mul,ite_self,sum_const_zero]
  have hδr₂ : δ.Coprime r₂ := Nat.coprime_of_squarefree_mul (hsq r₂ hr₂ hl₂)
  by_cases hc : r₁.Coprime r₂
  · simp only [if_pos hc]
    rw [reduced_density I δ r₁ r₂ hc]
    have hf (z : ℕ×ℕ) : rowFrequency δ r₁ r₂ a a z.1 z.2 M hM 0=
        ((M:ℂ)*(𝓕 primeWindow) 0)*
          (if z.1.Coprime (δ*r₁) ∧ z.2.Coprime (δ*r₂) then (1:ℂ) else 0)/
            ((δ*r₁*r₂:ℕ):ℂ) := by
      rw [frequency_zero (hδr₂.mul_left hc)]
      simp only [Complex.ofReal_div,Complex.ofReal_natCast]
      ring
    simp_rw [hf]
    simp only [offCompatibility,mul_div_assoc,mul_sum,sum_div]
    apply sum_congr rfl
    intro z hz
    ring
  · have hfull : ¬(δ*r₁).Coprime r₂ := fun hh => hc (Nat.coprime_mul_iff_left.mp hh).2
    simp only [if_neg hc,mul_zero,rowFrequency,B33ActualRowPhase.rowPhase,
      dif_neg hfull,mul_zero,sum_const_zero]

theorem zero_total (C a : ℕ) (hC : 0 < C) (I : Finset ℕ) (lam : ℕ → ℂ)
    (hsq : ∀ c ∈ Ioc C (2*C),lam c ≠ 0 → Squarefree c) (M : ℝ) (hM : 0 < M) :
    zeroTotal C a I lam M hM=((M:ℂ)*(𝓕 primeWindow) 0)*
      ∑ p ∈ pairBox C,lam p.1*star (lam p.2)*offDensity I p.1 p.2 := by
  have hs := sum_all_fibers C hC (fun p => lam p.1*star (lam p.2)*offDensity I p.1 p.2)
  rw [hs,mul_sum]
  unfold zeroTotal
  apply sum_congr rfl
  intro δ hδ
  exact zero_layer C δ a (mem_Icc.mp hδ).1 I lam (fun r hr =>
    hsq (δ*r) ((quotient_interval (mem_Icc.mp hδ).1 C r).mpr hr)) M hM

end
end B33HighPrimeZeroLayers

end

section

namespace B33HighPrimeZeroCenter

open Finset B33HighPrimeZeroLayers B33HighPrimeZeroCounts
open B33HighPrimeMeanRows B33HighPrimeMeanTotal B33HighPrimeMeanPeriod
open B33HighPrimeGcdRows B33HighPrimePrimePairRows
open scoped Classical
noncomputable section

def mainDensity (I : Finset ℕ) (c d : ℕ) : ℂ :=
  primeMass I (fun _ => 1) c*star (primeMass I (fun _ => 1) d)*pairDensity c d

def covarianceDensity (I : Finset ℕ) (c d : ℕ) : ℂ :=
  fullDensity I c d-mainDensity I c d

theorem principal_term (I : Finset ℕ) (lam : ℕ → ℂ) (c d : ℕ) :
    coefficient I lam (fun _ => 1) c*star (coefficient I lam (fun _ => 1) d)*pairDensity c d=
      lam c*star (lam d)*mainDensity I c d := by
  simp only [coefficient,star_mul,mainDensity]
  ring

theorem principal_expansion (C I : Finset ℕ) (lam : ℕ → ℂ) :
    principal C I lam (fun _ => 1)=
      ∑ p ∈ C.product C,lam p.1*star (lam p.2)*mainDensity I p.1 p.2 := by
  unfold principal
  rw [sum_comm]
  simp only [product_eq_sprod,sum_product,principal_term]

theorem offDensity_large {a Y c d : ℕ} (I : Finset ℕ)
    (hI : I ⊆ B33HighPrimeColoredRows.primes a Y) (hlarge : Y ≤ c.gcd d) :
    offDensity I c d=0 := by
  rw [offDensity,offCompatibility,pairs_empty I hI hlarge,sum_empty,zero_div]

theorem centered_identity (C a Y : ℕ) (I : Finset ℕ)
    (hI : I ⊆ B33HighPrimeColoredRows.primes a Y) (lam : ℕ → ℂ) :
    (∑ p ∈ pairBox C,lam p.1*star (lam p.2)*offDensity I p.1 p.2)-
      principal (Ioc C (2*C)) I lam (fun _ => 1)=
      (∑ p ∈ (pairBox C).filter (fun p => p.1.gcd p.2 ≤ Y),
        lam p.1*star (lam p.2)*covarianceDensity I p.1 p.2)-
      (∑ p ∈ (pairBox C).filter (fun p => p.1.gcd p.2 ≤ Y),
        lam p.1*star (lam p.2)*B33HighPrimeZeroDiagonal.density I p.1 p.2)-
      ∑ p ∈ (pairBox C).filter (fun p => Y < p.1.gcd p.2),
        coefficient I lam (fun _ => 1) p.1*star (coefficient I lam (fun _ => 1) p.2)*
          pairDensity p.1 p.2 := by
  rw [principal_expansion]
  change (∑ p ∈ pairBox C,_) - (∑ p ∈ pairBox C,_) = _
  rw [←sum_sub_distrib]
  have hp (p : ℕ×ℕ) :
      lam p.1*star (lam p.2)*offDensity I p.1 p.2-
        lam p.1*star (lam p.2)*mainDensity I p.1 p.2=
      if p.1.gcd p.2 ≤ Y then
        lam p.1*star (lam p.2)*covarianceDensity I p.1 p.2-
          lam p.1*star (lam p.2)*B33HighPrimeZeroDiagonal.density I p.1 p.2
      else -(coefficient I lam (fun _ => 1) p.1*star (coefficient I lam (fun _ => 1) p.2)*
        pairDensity p.1 p.2) := by
    by_cases hs : p.1.gcd p.2 ≤ Y
    · rw [if_pos hs,density_split]
      unfold covarianceDensity
      ring
    · rw [if_neg hs,offDensity_large I hI (by omega),principal_term]
      ring
  simp_rw [hp]
  rw [sum_ite]
  simp only [sum_sub_distrib,sum_neg_distrib,Nat.not_le]
  ring

theorem actual_covariance (a c d lo hi : ℕ) (hc : 0 < c) (hd : 0 < d) :
    covarianceDensity (B33PrimeWindowGRH.primeWindow a lo hi) c d=
      B33HighPrimeFirstZeroMass.density (c.gcd d) a c d lo hi := by
  simp only [covarianceDensity,fullDensity,actual_compatibility,mainDensity,
    actual_primeMass,star_natCast,pairDensity_eq hc hd,B33HighPrimeFirstZeroMass.density]
  ring

end
end B33HighPrimeZeroCenter

end

section

namespace B33HighPrimeWIdentity

open Finset B33HighPrimeHitExpansion B33HighPrimeGlobalPoisson B33HighPrimeZeroLayers
open B33HighPrimeZeroCenter B33HighPrimeGcdRows B33HighPrimeMeanTotal
open B33HighPrimeMeanPeriod B33PositivePrimeWindow
open scoped Classical SchwartzMap FourierTransform
noncomputable section

def covarianceSmall (C Y : ℕ) (I : Finset ℕ) (lam : ℕ → ℂ) : ℂ :=
  ∑ p ∈ (pairBox C).filter (fun p => p.1.gcd p.2 ≤ Y),
    lam p.1*star (lam p.2)*covarianceDensity I p.1 p.2

def zeroDiagonalSmall (C Y : ℕ) (I : Finset ℕ) (lam : ℕ → ℂ) : ℂ :=
  ∑ p ∈ (pairBox C).filter (fun p => p.1.gcd p.2 ≤ Y),
    lam p.1*star (lam p.2)*B33HighPrimeZeroDiagonal.density I p.1 p.2

def principalLarge (C Y : ℕ) (I : Finset ℕ) (lam : ℕ → ℂ) : ℂ :=
  ∑ p ∈ (pairBox C).filter (fun p => Y < p.1.gcd p.2),
    coefficient I lam (fun _ => 1) p.1*star (coefficient I lam (fun _ => 1) p.2)*pairDensity p.1 p.2

theorem actual_W_identity (C a Y : ℕ) (hC : 0 < C) (I : Finset ℕ)
    (hI : I ⊆ B33HighPrimeColoredRows.primes a Y) (lam : ℕ → ℂ)
    (hl : ∀ c ∈ Ioc C (2*C),lam c ≠ 0 → a.Coprime c ∧ Squarefree c)
    (H : ℕ → ℕ) (M : ℝ) (hM : 0 < M) :
    B33HighPrimeHitExpansion.quadratic (Ioc C (2*C)) I lam a M hM-
      ((M:ℂ)*(𝓕 primeWindow) 0)*principal (Ioc C (2*C)) I lam (fun _ => 1)=
      diagonal (Ioc C (2*C)) I lam a M hM+
        ((M:ℂ)*(𝓕 primeWindow) 0)*covarianceSmall C Y I lam-
        ((M:ℂ)*(𝓕 primeWindow) 0)*zeroDiagonalSmall C Y I lam-
        ((M:ℂ)*(𝓕 primeWindow) 0)*principalLarge C Y I lam+
        nonzeroTotal C a H I lam M 1+nonzeroTotal C a H I lam M (-1)+
        tailTotal C a H I lam M hM := by
  rw [B33HighPrimeGlobalPoisson.quadratic_split C a Y hC I hI lam hl H M hM,
    zero_total C a hC I lam (fun c hc h => (hl c hc h).2) M hM]
  have hz := centered_identity C a Y I hI lam
  change (∑ p ∈ pairBox C,_) - principal _ _ _ _ =
    covarianceSmall C Y I lam-zeroDiagonalSmall C Y I lam-principalLarge C Y I lam at hz
  calc
    _ = diagonal (Ioc C (2*C)) I lam a M hM+
        ((M:ℂ)*(𝓕 primeWindow) 0)*
          ((∑ p ∈ pairBox C,lam p.1*star (lam p.2)*offDensity I p.1 p.2)-
            principal (Ioc C (2*C)) I lam (fun _ => 1))+
        nonzeroTotal C a H I lam M 1+nonzeroTotal C a H I lam M (-1)+
        tailTotal C a H I lam M hM := by ring
    _ = _ := by rw [hz]; ring

end
end B33HighPrimeWIdentity

end

section

namespace B33HighPrimeWZeroBounds

open Finset B33HighPrimeWIdentity B33HighPrimeGcdRows B33HighPrimeZeroCenter
open B33HighPrimeFirstZeroMass B33HighPrimeMeanRows
open scoped Classical
noncomputable section

theorem box_metadata {C : ℕ} {p : ℕ×ℕ} (hp : p ∈ pairBox C) :
    C < p.1 ∧ p.1 ≤ 2*C ∧ C < p.2 ∧ p.2 ≤ 2*C := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  exact ⟨(mem_Ioc.mp h₁).1,(mem_Ioc.mp h₁).2,(mem_Ioc.mp h₂).1,(mem_Ioc.mp h₂).2⟩

theorem prime_card {a Y : ℕ} (I : Finset ℕ) (hI : I ⊆ B33HighPrimeColoredRows.primes a Y) :
    I.card ≤ Y := by
  have hsub : I ⊆ Ioc Y (2*Y) := fun p hp => (B33HighPrimeColoredRows.mem_primes.mp (hI hp)).1
  apply (card_le_card hsub).trans_eq
  rw [Nat.card_Ioc]
  omega

theorem covariance_small_bound (hGRH : TwistedGRH.GRHH) :
    ∃ K : ℝ,0 < K ∧ ∀ (N a C Y lo hi : ℕ),
      1 ≤ a → a ≤ N → 0 < C → 2*C ≤ N →
      16 ≤ lo → Y ≤ lo → lo ≤ hi → hi ≤ a+1 →
      ∀ (lam : ℕ → ℂ),(∀ c ∈ Ioc C (2*C),‖lam c‖ ≤ 1) →
      ‖covarianceSmall C Y (B33PrimeWindowGRH.primeWindow a lo hi) lam‖ ≤
        K^2*(B33RHKernelMain.L N)^4*(hi:ℝ)*(((2*C:ℕ):ℝ)^2/(C:ℝ)^2)*
          (harmonic (2*C):ℝ) := by
  obtain ⟨K,hK,hb⟩ := actual_zero_mass hGRH
  refine ⟨K,hK,?_⟩
  intro N a C Y lo hi ha haN hC hCN hlo hYlo hlohi hhi lam hl
  unfold covarianceSmall
  have he :
      (∑ p ∈ (pairBox C).filter (fun p => p.1.gcd p.2 ≤ Y),
        lam p.1*star (lam p.2)*covarianceDensity (B33PrimeWindowGRH.primeWindow a lo hi) p.1 p.2)=
      ∑ p ∈ (pairBox C).filter (fun p => p.1.gcd p.2 ≤ Y),
        lam p.1*star (lam p.2)*density (p.1.gcd p.2) a p.1 p.2 lo hi := by
    apply sum_congr rfl
    intro p hp
    have hh := box_metadata (mem_filter.mp hp).1
    rw [actual_covariance a p.1 p.2 lo hi (hC.trans hh.1) (hC.trans hh.2.2.1)]
  rw [he]
  apply hb N a lo hi C (2*C) ha haN hlo hlohi hhi hC hCN _ lam
  · intro p hp
    have hh := box_metadata (mem_filter.mp hp).1
    exact ⟨hh.1.le,hh.2.1,hh.2.2.1.le,hh.2.2.2,((mem_filter.mp hp).2).trans hYlo⟩
  · intro p hp
    have hh := mem_product.mp (mem_filter.mp hp).1
    exact ⟨hl p.1 hh.1,hl p.2 hh.2⟩

theorem zero_diagonal_bound (C Y : ℕ) (I : Finset ℕ) (lam : ℕ → ℂ)
    (hl : ∀ c ∈ Ioc C (2*C),‖lam c‖ ≤ 1) :
    ‖zeroDiagonalSmall C Y I lam‖ ≤ (I.card:ℝ)*(harmonic (2*C):ℝ)^3 := by
  let J := (pairBox C).filter (fun p => p.1.gcd p.2 ≤ Y)
  have hJ : J ⊆ (Ioc 0 (2*C)).product (Ioc 0 (2*C)) := by
    intro p hp
    have hh := box_metadata (mem_filter.mp hp).1
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨by omega,hh.2.1⟩,
      mem_Ioc.mpr ⟨by omega,hh.2.2.2⟩⟩
  have hlJ : ∀ p ∈ J,‖lam p.1‖ ≤ 1 ∧ ‖lam p.2‖ ≤ 1 := by
    intro p hp
    have hh := mem_product.mp (mem_filter.mp hp).1
    exact ⟨hl p.1 hh.1,hl p.2 hh.2⟩
  exact B33HighPrimeZeroDiagonal.sum_density_bound I (2*C) J hJ lam hlJ

theorem principal_large_bound (C Y : ℕ) (hC : 0 < C) (hY : 0 < Y)
    (I : Finset ℕ) (lam : ℕ → ℂ) (hl : ∀ c ∈ Ioc C (2*C),‖lam c‖ ≤ 1) :
    ‖principalLarge C Y I lam‖ ≤
      (I.card:ℝ)^2*(((2*C:ℕ):ℝ)^2/(C:ℝ)^2)*(2*(harmonic (2*C):ℝ)/(Y:ℝ)) := by
  have hJ : ∀ p ∈ pairBox C,C ≤ p.1 ∧ p.1 ≤ 2*C ∧ C ≤ p.2 ∧ p.2 ≤ 2*C := by
    intro p hp
    have hh := box_metadata hp
    exact ⟨hh.1.le,hh.2.1,hh.2.2.1.le,hh.2.2.2⟩
  have hlJ : ∀ p ∈ pairBox C,‖lam p.1‖ ≤ 1 ∧ ‖lam p.2‖ ≤ 1 := by
    intro p hp
    have hh := mem_product.mp hp
    exact ⟨hl p.1 hh.1,hl p.2 hh.2⟩
  exact B33HighPrimeLargePrincipal.principal_tail C (2*C) Y hC hY (pairBox C) hJ I lam
    (fun _ => 1) hlJ (by intros; norm_num)

end
end B33HighPrimeWZeroBounds

end

section

namespace B33HighPrimePrimeGeometry

open Finset
open scoped Classical
noncomputable section

theorem window_subset (a Y lo hi : ℕ) (hlo : Y+1 ≤ lo) (hhi : hi ≤ 2*Y+1) :
    B33PrimeWindowGRH.primeWindow a lo hi ⊆ B33HighPrimeColoredRows.primes a Y := by
  intro p hp
  obtain ⟨hpI,hprime,hcoprime⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ico.mp hpI
  exact B33HighPrimeColoredRows.mem_primes.mpr
    ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hprime,hcoprime⟩

theorem hi_le_three {Y hi : ℕ} (hY : 0 < Y) (hhi : hi ≤ 2*Y+1) : (hi:ℝ) ≤ 3*(Y:ℝ) := by
  exact_mod_cast (show hi ≤ 3*Y by omega)

theorem modulus_ratio {C : ℕ} (hC : 0 < C) :
    (((2*C:ℕ):ℝ)^2/(C:ℝ)^2)=(4:ℝ) := by
  have hCr : (C:ℝ) ≠ 0 := by exact_mod_cast hC.ne'
  push_cast
  field_simp [hCr]
  <;> ring

end
end B33HighPrimePrimeGeometry

end

section

namespace B33HighPrimeZeroUniform

open Filter Finset B33HighPrimeWZeroBounds B33HighPrimePrimeGeometry B33HighPrimeWIdentity
open B33HighPrimeAdmissibleRange B33HighPrimeWindowBounds B33HighPrimeLogProductCost
open B33HighPrimeRateAlgebra B33PositivePrimeWindow
open scoped SchwartzMap FourierTransform
noncomputable section

set_option maxHeartbeats 800000 in

theorem eventually_zero_terms (hGRH : TwistedGRH.GRHH) (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ N : ℕ in atTop,∀ (a C Y lo hi : ℕ) (M : ℝ),
      0 < M → 0 < C → 0 < a → 0 < Y → a ≤ N → M*Y ≤ (N:ℝ) →
      (N:ℝ)^(1/2:ℝ) ≤ M*Y →
      (C:ℝ) ≤ Real.sqrt (M*Y)*(2+Real.log N)^K →
      Real.exp ((Real.log (2+Real.log N))^12) ≤ (Y:ℝ) →
      (Y:ℝ) ≤ (M*Y)^(1/15:ℝ)*(2+Real.log N)^K →
      Y+1 ≤ lo → lo ≤ hi → hi ≤ 2*Y+1 → hi ≤ a+1 →
      ∀ (lam : ℕ → ℂ),(∀ c ∈ Ioc C (2*C),‖lam c‖ ≤ 1) →
      ‖((M:ℂ)*(𝓕 primeWindow) 0)*covarianceSmall C Y (B33PrimeWindowGRH.primeWindow a lo hi) lam‖+
      ‖((M:ℂ)*(𝓕 primeWindow) 0)*zeroDiagonalSmall C Y (B33PrimeWindowGRH.primeWindow a lo hi) lam‖+
      ‖((M:ℂ)*(𝓕 primeWindow) 0)*principalLarge C Y (B33PrimeWindowGRH.primeWindow a lo hi) lam‖ ≤
        3*(M*(Y:ℝ)^2*(Y:ℝ)^(-1/2:ℝ)) := by
  obtain ⟨G,hG,hcov⟩ := covariance_small_bound hGRH
  let F₀ : ℂ := (𝓕 primeWindow : 𝓢(ℝ,ℂ)) 0
  let ρ : ℝ := ‖F₀‖
  let cG : ℝ := 12*G^2*ρ
  let cP : ℝ := 8*ρ
  have hρ : 0 ≤ ρ := norm_nonneg _
  have hcG : 0 ≤ cG := by dsimp only [cG]; positivity
  have hcP : 0 ≤ cP := by dsimp only [cP]; positivity
  filter_upwards [eventually_admissible K hK,
    eventually_log_product cG K hcG 5 0 (1/2) (by norm_num),
    eventually_log_product ρ K hρ 3 0 (1/2) (by norm_num),
    eventually_log_product cP K hcP 1 0 (1/2) (by norm_num)] with N hN hcostG hcostD hcostP
  intro a C Y lo hi M hM hC ha hY haN hXN hNX hCX hcut hYX hlo hlohi hhi hhia lam hl
  let I := B33PrimeWindowGRH.primeWindow a lo hi
  let L := 1+Real.log N
  let F : ℂ := (M:ℂ)*F₀
  have had := hN a C Y M hM hY haN hXN hNX hCX hcut hYX
  have hYr : (0:ℝ)<Y := by exact_mod_cast hY
  have hL : 0 ≤ L := by dsimp only [L]; have := Real.log_natCast_nonneg N; linarith
  have hHI := window_subset a Y lo hi hlo hhi
  have hcard : (I.card:ℝ) ≤ Y := by exact_mod_cast prime_card I hHI
  have hHarm := harmonic_log had.modulus
  have hHarm₀ := B33DivisorMoment.real_harmonic_nonneg (2*C)
  have hF : ‖F‖=M*ρ := by
    dsimp only [F,ρ]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hM]
  have hcG₁ : cG*L^5 ≤ (Y:ℝ)^(1/2:ℝ) := by
    simpa only [pow_zero,mul_one] using hcostG (Y:ℝ) hcut
  have hcD₁ : ρ*L^3 ≤ (Y:ℝ)^(1/2:ℝ) := by
    simpa only [pow_zero,mul_one] using hcostD (Y:ℝ) hcut
  have hcP₁ : cP*L ≤ (Y:ℝ)^(1/2:ℝ) := by
    simpa only [pow_zero,pow_one,mul_one] using hcostP (Y:ℝ) hcut
  have hcov₀ := hcov N a C Y lo hi ha haN hC had.modulus
    (by have := had.Ylarge; omega) (by omega) hlohi hhia lam hl
  rw [modulus_ratio hC] at hcov₀
  have hcov₁ : ‖covarianceSmall C Y I lam‖ ≤ 12*G^2*L^5*(Y:ℝ) := by
    apply hcov₀.trans
    calc
      _ ≤ G^2*L^4*(3*(Y:ℝ))*4*L := by
        dsimp only [B33RHKernelMain.L]
        have hh := hi_le_three hY hhi
        gcongr
      _ = _ := by ring
  have hCG : ‖F*covarianceSmall C Y I lam‖ ≤
      M*(Y:ℝ)^2*(Y:ℝ)^(-1/2:ℝ) := by
    rw [norm_mul,hF]
    calc
      _ ≤ (M*ρ)*(12*G^2*L^5*(Y:ℝ)) := mul_le_mul_of_nonneg_left hcov₁ (by positivity)
      _ = (M*Y)*(cG*L^5) := by dsimp only [cG]; ring
      _ ≤ _ := cost_window hM.le hYr hcG₁
  have hdiag₁ : ‖zeroDiagonalSmall C Y I lam‖ ≤ (Y:ℝ)*L^3 := by
    apply (zero_diagonal_bound C Y I lam hl).trans
    gcongr
  have hDG : ‖F*zeroDiagonalSmall C Y I lam‖ ≤
      M*(Y:ℝ)^2*(Y:ℝ)^(-1/2:ℝ) := by
    rw [norm_mul,hF]
    calc
      _ ≤ (M*ρ)*((Y:ℝ)*L^3) := mul_le_mul_of_nonneg_left hdiag₁ (by positivity)
      _ = (M*Y)*(ρ*L^3) := by ring
      _ ≤ _ := cost_window hM.le hYr hcD₁
  have hprincipal₀ := principal_large_bound C Y hC hY I lam hl
  rw [modulus_ratio hC] at hprincipal₀
  have hprincipal₁ : ‖principalLarge C Y I lam‖ ≤ 8*(Y:ℝ)*L := by
    apply hprincipal₀.trans
    calc
      _ ≤ (Y:ℝ)^2*4*(2*L/(Y:ℝ)) := by gcongr
      _ = _ := by field_simp [hYr.ne'] <;> ring
  have hPG : ‖F*principalLarge C Y I lam‖ ≤
      M*(Y:ℝ)^2*(Y:ℝ)^(-1/2:ℝ) := by
    rw [norm_mul,hF]
    calc
      _ ≤ (M*ρ)*(8*(Y:ℝ)*L) := mul_le_mul_of_nonneg_left hprincipal₁ (by positivity)
      _ = (M*Y)*(cP*L) := by dsimp only [cP]; ring
      _ ≤ _ := cost_window hM.le hYr hcP₁
  change ‖F*covarianceSmall C Y I lam‖+
    ‖F*zeroDiagonalSmall C Y I lam‖+
    ‖F*principalLarge C Y I lam‖ ≤
      3*(M*(Y:ℝ)^2*(Y:ℝ)^(-1/2:ℝ))
  linarith only [hCG,hDG,hPG]

end
end B33HighPrimeZeroUniform

end

section

namespace B33HighPrimeUnitSupportedMean

open Finset B33HighPrimeDispersion B33HighPrimeMeanRows B33HighPrimeMeanMass
open B33HighPrimeMeanError
open scoped Classical SchwartzMap
noncomputable section

def unitSet (C : Finset ℕ) (a : ℕ) : Finset ℕ := C.filter (fun c => a.Coprime c)

theorem supported_sum (C : Finset ℕ) (a : ℕ) (lam F : ℕ → ℂ)
    (ha : ∀ c ∈ C,lam c ≠ 0 → a.Coprime c) :
    (∑ c ∈ unitSet C a,lam c*F c)=∑ c ∈ C,lam c*F c := by
  apply sum_subset (filter_subset _ _)
  intro c hc hnot
  have hl : lam c=0 := by
    by_contra hn
    exact hnot (mem_filter.mpr ⟨hc,ha c hc hn⟩)
  rw [hl,zero_mul]

theorem hit_filter (C I : Finset ℕ) (a m : ℕ) (lam beta : ℕ → ℂ)
    (ha : ∀ c ∈ C,lam c ≠ 0 → a.Coprime c) :
    hitRow (unitSet C a) I lam beta (a:ℤ) m=hitRow C I lam beta (a:ℤ) m := by
  exact supported_sum C a lam (fun c => ∑ n ∈ I,beta n*hit (a:ℤ) c m n) ha

theorem mean_filter (C I : Finset ℕ) (a m : ℕ) (lam beta : ℕ → ℂ)
    (ha : ∀ c ∈ C,lam c ≠ 0 → a.Coprime c) :
    meanRow (unitSet C a) I lam beta m=meanRow C I lam beta m := by
  exact supported_sum C a lam (fun c => ∑ n ∈ I,beta n*mean c m n) ha

theorem source_filter (C I : Finset ℕ) (a m : ℕ) (lam beta : ℕ → ℂ)
    (ha : ∀ c ∈ C,lam c ≠ 0 → a.Coprime c) :
    sourceRow (unitSet C a) I lam beta (a:ℤ) m=sourceRow C I lam beta (a:ℤ) m := by
  rw [sourceRow_eq,sourceRow_eq,hit_filter C I a m lam beta ha,mean_filter C I a m lam beta ha]

theorem mixed_filter (ψ : 𝓢(ℝ,ℂ)) (M : ℝ) (P : ℕ) (C I : Finset ℕ)
    (lam beta : ℕ → ℂ) (a : ℕ) (ha : ∀ c ∈ C,lam c ≠ 0 → a.Coprime c) :
    mixed ψ M P (unitSet C a) I lam beta a=mixed ψ M P C I lam beta a := by
  unfold mixed
  simp_rw [source_filter C I a _ lam beta ha,mean_filter C I a _ lam beta ha]

theorem mixed_support_bound (ψ : 𝓢(ℝ,ℂ)) (M : ℝ) (hM : 0 < M) (P T : ℕ)
    (C I : Finset ℕ) (lam beta : ℕ → ℂ) (a : ℕ)
    (hC : C ⊆ Ioc 0 T) (ha : ∀ c ∈ C,lam c ≠ 0 → a.Coprime c)
    (hl : ∀ c ∈ C,‖lam c‖ ≤ 1) (hb : ∀ n ∈ I,‖beta n‖ ≤ 1) :
    ‖mixed ψ M P C I lam beta a‖ ≤
      2*windowCost ψ M P*(I.card:ℝ)^2*(C.card:ℝ)*(harmonic T:ℝ)^16 := by
  rw [←mixed_filter ψ M P C I lam beta a ha]
  have hbound := mixed_log_bound ψ M hM P T (unitSet C a) I lam beta a
    (fun c hc => hC (mem_filter.mp hc).1) (fun c hc => (mem_filter.mp hc).2)
    (fun c hc => hl c (mem_filter.mp hc).1) hb
  have hcard : ((unitSet C a).card:ℝ) ≤ (C.card:ℝ) := by exact_mod_cast card_filter_le C _
  have hW : 0 ≤ windowCost ψ M P := by
    unfold windowCost B33HighPrimeSmooth.bound0 B33HighPrimeSmooth.bound1
    positivity
  apply hbound.trans
  gcongr

end
end B33HighPrimeUnitSupportedMean

end
