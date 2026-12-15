import Conjectures.Goldbach.PcSphericalMeanSquare.BaseFixedShiftApDistribution1
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseErhPrimeMobiusFourier
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseSingleStepFourierMoments4
import Mathlib

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open PCMom PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

variable {b X D H k L u : ℕ} {U C V : ℝ} {m : ℕ → ℕ} {a : ℤ}

theorem arc_sum (s : Scale b X D U) (he : X = b*b^H) (hm : lowValid b m H)
    (hL : rho b ^ L ≤ ((b:ℝ)^4)⁻¹) (hk : 0 < k) (hH : 5 * (L*k*k) ≤ H)
    (hv : 1 ≤ V) (hV : TauBound V)
    (c : Centers U (b^H)) (w : Finset ℕ) (hw : ∀ j ∈ w, j < b^H) :
    ∑ j ∈ w, A b m H (grid (b^H) j) * arc b X (b^H) j (c j).r (c j).t ≤
      480 * V * (b:ℝ)^2 * X * logs X ^ 5 * saving b k := by
  have hl := zero_le_one.trans (one_le_logs s.ten)
  have hv' := zero_le_one.trans hv
  have hs := save_pos s k
  have h1 := length_le s he
  have h2 := harm_logs s.ten (grid_le s he)
  have h3 : cost b H k V * harm (b^H) ≤
      logs X * (V * ((b:ℝ)^2 * saving b k)) * (2 * logs X) :=
    mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2
      (harm_nonneg _) (by positivity)
  calc
    _ = 120 * logs X ^ 3 * X * ∑ j ∈ w, major b (b^H) H m c j := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      unfold arc major tauWeight
      ring
    _ ≤ 120 * logs X ^ 3 * X *
        (2 * (logs X * (V * ((b:ℝ)^2 * saving b k)) * (2 * logs X))) := by
      exact mul_le_mul_of_nonneg_left
        ((major_sum s he hm hL hk hH hv hV c w hw).trans
          (mul_le_mul_of_nonneg_left h3 (by norm_num))) (by positivity)
    _ = _ := by ring

def totalC (b : ℕ) (C V : ℝ) := 2*(62+3*C) + 480 * V * (b:ℝ)^2

namespace Packet

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem total (P : Packet b D u a) (s : Scale b X D U)
    (hc : 0 < C) (h : Usable C) (he : X = b*b^H) (hm : lowValid b m H)
    (hL : rho b ^ L ≤ ((b:ℝ)^4)⁻¹) (hk : 0 < k) (hH : 5 * (L*k*k) ≤ H)
    (hkh : 350*k ≤ H+1) (hv : 1 ≤ V) (hV : TauBound V) :
    ‖four X P.f 0 - X * P.mean‖ +
      ∑ j ∈ (range (b^H)).erase 0,
        A b m H (grid (b^H) j) * ‖four X P.f ((j:ℝ)/X)‖ ≤
      totalC b C V * X * logs X ^ 5 * saving b k := by
  let w := (range (b^H)).erase 0
  let c : Centers U (b^H) := fun j => Classical.choice (center_exists s (grid (b^H) j))
  have hw (j : ℕ) (hj : j ∈ w) : j < b^H := mem_range.mp (mem_erase.mp hj).2
  have h0 := (P.zero s hc h).trans (err_rate s hc he hkh)
  have h1 := P.minor s hc he hkh hm w (erase_subset _ _)
  have h2 := arc_sum s he hm hL hk hH hv hV c w hw
  have h3 (j : ℕ) (hj : j ∈ w) :
      ‖four X P.f ((j:ℝ)/X)‖ ≤
        P.clip X U C j + arc b X (b^H) j (c j).r (c j).t := by
    have hp : 0 < j := Nat.pos_of_ne_zero (mem_erase.mp hj).1
    rw [clip,← min_add_add_right]
    apply le_min
    · refine le_add_of_nonneg_right ?_
      have hl := zero_le_one.trans (one_le_logs s.ten)
      have := arcWt_nn b (b^H) j (c j).r (c j).t
      unfold arc
      positivity
    · exact P.nonzero s hc h he hp (hw j hj) (c j)
  have hs := sum_le_sum (s := w) fun j hj =>
    mul_le_mul_of_nonneg_left (h3 j hj) (A_nn b m H (grid (b^H) j))
  simp only [mul_add,sum_add_distrib] at hs
  refine (add_le_add h0 (hs.trans (add_le_add h1 h2))).trans_eq ?_
  unfold totalC
  ring

end Packet
end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

variable {b X Y D u x n : ℕ} {a : ℤ}

theorem short_ortho (hb : 0 < b) (hy : 0 < Y) (he : X = b*Y)
    (hx : x < X) (hn : n < X) (hc : Nat.ModEq b x n) :
    ∑ j ∈ range Y, ee ((j:ℝ)/X*n) * conj (ee ((j:ℝ)/X*x)) =
      if n = x then (Y:ℂ) else 0 := by
  obtain ⟨k,hk⟩ := Nat.modEq_iff_dvd.mp hc
  have hi : (Y:ℤ) ∣ k ↔ n = x := by
    constructor
    · rintro ⟨l,rfl⟩
      have h : Nat.ModEq X x n :=
        Nat.modEq_iff_dvd.mpr ⟨l,by rw [hk,he,Nat.cast_mul,mul_assoc]⟩
      exact (h.eq_of_lt_of_lt hx hn).symm
    · rintro rfl
      have h : k = 0 := (mul_eq_zero.mp (hk.symm.trans (sub_self _))).resolve_left (by omega)
      rw [h]
      exact dvd_zero _
  have hh := geom_ortho hy k
  simp only [hi] at hh
  refine Eq.trans (sum_congr rfl ?_) hh
  intro j _
  rw [conj_ee,← ee_add]
  congr 1
  rw [he,Nat.cast_mul]
  have hk' : (n:ℝ)-x = b*(k:ℝ) := by exact_mod_cast hk
  field_simp
  linear_combination (j:ℝ)*hk'

namespace Packet
variable (P : Packet b D u a)

theorem support (hc : ¬ Nat.ModEq b n u) : P.f n = 0 := by
  refine sum_eq_zero fun d hd => ?_
  rw [ap,ite_eq_right (fun h => hc ((P.spec d hd n).mp h).1),mul_zero]

theorem inversion (hb : 0 < b) (hy : 0 < Y) (he : X = b*Y) (hx : x < X)
    (hu : Nat.ModEq b x u) :
    ∑ j ∈ range Y, four X P.f ((j:ℝ)/X) * conj (ee ((j:ℝ)/X*x)) = (Y:ℂ) * P.f x := by
  simp only [four,sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ n ∈ range X, (if n = x then (Y:ℂ) else 0) * P.f n := by
      apply sum_congr rfl
      intro n hn
      by_cases hc : Nat.ModEq b n u
      · rw [← short_ortho hb hy he hx (mem_range.mp hn) (hu.trans hc.symm),sum_mul]
        exact sum_congr rfl fun _ _ => by ring
      · simp [P.support hc]
    _ = _ := by simp [ite_mul,hx]

end Packet

variable {ι : Type} {B : Finset ι} {v : ι → ℕ}

def signal (B : Finset ι) (v : ι → ℕ) (X j : ℕ) :=
  ∑ x ∈ B, conj (ee ((j:ℝ)/X * v x))

theorem signal_zero (B : Finset ι) (v : ι → ℕ) (X : ℕ) : signal B v X 0 = B.card := by
  simp [signal,ee_zero]

namespace Packet
variable (P : Packet b D u a)

theorem on_box (hb : 0 < b) (hy : 0 < Y) (he : X = b*Y)
    (hx : ∀ x ∈ B, v x < X ∧ Nat.ModEq b (v x) u) :
    (Y:ℂ) * (∑ x ∈ B, P.f (v x)) =
      ∑ j ∈ range Y, signal B v X j * four X P.f ((j:ℝ)/X) := by
  rw [mul_sum]
  simp only [signal,sum_mul]
  conv => rhs; rw [sum_comm]
  refine sum_congr rfl fun x h => ?_
  rw [← P.inversion hb hy he (hx x h).1 (hx x h).2]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem box_eq (hb : 0 < b) (hy : 0 < Y) (he : X = b*Y)
    (hx : ∀ x ∈ B, v x < X ∧ Nat.ModEq b (v x) u) :
    (Y:ℂ) * ((∑ x ∈ B, P.f (v x)) - (b:ℂ) * B.card * P.mean) =
      (B.card:ℂ) * (four X P.f 0 - X * P.mean) +
        ∑ j ∈ (range Y).erase 0, signal B v X j * four X P.f ((j:ℝ)/X) := by
  rw [mul_sub,P.on_box hb hy he hx,← add_sum_erase _ _ (mem_range.mpr hy : 0 ∈ range Y),
    signal_zero,Nat.cast_zero,zero_div,
    show (X:ℂ) = b*(Y:ℂ) by exact_mod_cast he]
  ring

theorem box_norm {H k L : ℕ} {m : ℕ → ℕ} {U C V : ℝ}
    (s : Scale b X D U) (hc : 0 < C) (h : Usable C) (he : X = b*b^H) (hm : lowValid b m H)
    (hL : rho b ^ L ≤ ((b:ℝ)^4)⁻¹) (hk : 0 < k) (hH : 5 * (L*k*k) ≤ H)
    (hkh : 350*k ≤ H+1) (hv : 1 ≤ V) (hV : TauBound V)
    (hx : ∀ x ∈ B, v x < X ∧ Nat.ModEq b (v x) u)
    (hz : ∀ j, ‖signal B v X j‖ ≤ (B.card:ℝ) * A b m H (grid (b^H) j)) :
    ‖(∑ x ∈ B, P.f (v x)) - (b:ℂ) * B.card * P.mean‖ ≤
      b * totalC b C V * B.card * (logs X ^ 5 * saving b k) := by
  have hy := pow_pos s.bp H
  have ht := mul_le_mul_of_nonneg_left (P.total s hc h he hm hL hk hH hkh hv hV)
    (Nat.cast_nonneg (α := ℝ) B.card)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hy : (0:ℝ) < ↑(b^H : ℕ))
  rw [← Complex.norm_natCast,← norm_mul,P.box_eq s.bp hy he hx,Complex.norm_natCast]
  refine (norm_add_le _ _).trans (le_trans ?_ (ht.trans_eq ?_))
  · rw [norm_mul,Complex.norm_natCast,mul_add,mul_sum]
    refine add_le_add le_rfl ((norm_sum_le _ _).trans (sum_le_sum ?_))
    intro j _
    rw [norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hz j) (norm_nonneg _)
  · have he' : (X:ℝ) = b*↑(b^H : ℕ) := by exact_mod_cast he
    conv => lhs; arg 2; arg 1; arg 1; arg 2; rw [he']
    ring

end Packet
end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

variable {b d u D : ℕ} {a : ℤ}

def moduli (D b : ℕ) (a : ℤ) :=
  (Icc 1 D).filter (fun d => d.Coprime (a.natAbs*b))

theorem int_ap (a : ℤ) {d : ℕ} (hd : 0 < d) (n : ℕ) :
    Nat.ModEq d n (a : ZMod d).val ↔ (d:ℤ) ∣ (n:ℤ)-a := by
  have : NeZero d := ⟨hd.ne'⟩
  rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,sub_eq_zero]

theorem shifted_class (hb : 0 < b) (hu : u.Coprime b) (hd : 0 < d)
    (h : d.Coprime (a.natAbs*b)) :
    ∃ v < b*d, v.Coprime (b*d) ∧ ∀ n, Nat.ModEq (b*d) n v ↔
      Nat.ModEq b n u ∧ (d:ℤ) ∣ (n:ℤ)-a := by
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨ha,hb'⟩ := Nat.coprime_mul_iff_right.mp h
  let x := (a : ZMod d).val
  let v := Nat.chineseRemainder hb'.symm u x
  have hvc : Nat.Coprime x d := by
    rw [← ZMod.isUnit_iff_coprime]
    unfold x
    rw [ZMod.natCast_zmod_val,ZMod.isUnit_intCast_iff_isCoprime,Int.isCoprime_iff_nat_coprime]
    simpa using ha
  refine ⟨v,Nat.chineseRemainder_lt_mul hb'.symm u x hb.ne' hd.ne',?_,?_⟩
  · rw [Nat.coprime_mul_iff_right]
    exact ⟨v.property.1.gcd_eq.trans hu.gcd_eq_one,v.property.2.gcd_eq.trans hvc.gcd_eq_one⟩
  · intro n
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hb'.symm,← int_ap a hd]
    exact ⟨fun h => ⟨h.1.trans v.property.1,h.2.trans v.property.2⟩,
      fun h => ⟨h.1.trans v.property.1.symm,h.2.trans v.property.2.symm⟩⟩

theorem packet_exists (hb : 0 < b) (hu : u.Coprime b) (D : ℕ) (a : ℤ) (l : ℕ → ℂ)
    (hl : ∀ d, ‖l d‖ ≤ 1) :
    ∃ P : Packet b D u a, P.w = moduli D b a ∧ P.l = l := by
  have h (d : ℕ) : ∃ v : ℕ, d ∈ moduli D b a →
      v < b*d ∧ v.Coprime (b*d) ∧ ∀ n, Nat.ModEq (b*d) n v ↔
        Nat.ModEq b n u ∧ (d:ℤ) ∣ (n:ℤ)-a := by
    by_cases hd : d ∈ moduli D b a
    · obtain ⟨hi,hc⟩ := mem_filter.mp hd
      obtain ⟨v,hv⟩ := shifted_class hb hu (mem_Icc.mp hi).1 hc
      exact ⟨v,fun _ => hv⟩
    · exact ⟨0,fun hh => (hd hh).elim⟩
  choose v hv using h
  exact ⟨⟨moduli D b a,v,l,filter_subset _ _,
    fun _ hd => (Nat.coprime_mul_iff_right.mp (mem_filter.mp hd).2).2,
    fun d hd => (hv d hd).1,fun d hd => (hv d hd).2.1,fun d hd => (hv d hd).2.2,
    fun d _ => hl d⟩,rfl,rfl⟩

def prime (n : ℕ) := if n.Prime then Real.log n else 0
def sgn (x : ℝ) : ℂ := if 0 ≤ x then 1 else -1

theorem sgn_norm (x : ℝ) : ‖sgn x‖ ≤ 1 := by unfold sgn; split <;> simp

theorem sgn_mul (x : ℝ) : sgn x * (x:ℂ) = (↑|x|:ℂ) := by
  unfold sgn
  split
  · rename_i h
    rw [abs_of_nonneg h,one_mul]
  · rename_i h
    rw [abs_of_neg (not_le.mp h),Complex.ofReal_neg,neg_one_mul]

variable {ι : Type} (B : Finset ι) (v : ι → ℕ)

def discrepancy (b : ℕ) (a : ℤ) (d : ℕ) : ℝ :=
  ∑ x ∈ B.filter (fun x => (d:ℤ) ∣ (v x:ℤ)-a), prime (v x) -
    ((b:ℝ)/b.totient) * ((B.card:ℝ)/d.totient)

theorem sum_identity (P : Packet b D u a) (hx : ∀ x ∈ B, Nat.ModEq b (v x) u)
    (hl : P.l = fun d => sgn (discrepancy B v b a d)) :
    (∑ x ∈ B, P.f (v x)) - (b:ℂ) * B.card * P.mean =
      (↑(∑ d ∈ P.w, |discrepancy B v b a d|):ℂ) := by
  unfold Packet.f Packet.mean
  rw [sum_comm,mul_sum,← sum_sub_distrib,Complex.ofReal_sum]
  refine sum_congr rfl fun d hd => ?_
  have hv : ∑ x ∈ B, ap (b*d) (P.v d) pw (v x) =
      (↑(∑ x ∈ B.filter (fun x => (d:ℤ) ∣ (v x:ℤ)-a), prime (v x)):ℂ) := by
    rw [Complex.ofReal_sum,sum_filter]
    refine sum_congr rfl fun x hx' => ?_
    unfold ap
    simp only [P.spec d hd (v x),hx x hx',true_and]
    rfl
  rw [← mul_sum,hv,← sgn_mul,hl,Nat.totient_mul (P.cop d hd).symm,Nat.cast_mul]
  simp only [discrepancy,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_natCast]
  ring

theorem extract (hb : 0 < b) (hu : u.Coprime b) (D : ℕ) (a : ℤ)
    (hx : ∀ x ∈ B, Nat.ModEq b (v x) u) :
    ∃ P : Packet b D u a,
    ∑ d ∈ moduli D b a, |discrepancy B v b a d| =
      ‖(∑ x ∈ B, P.f (v x)) - (b:ℂ) * B.card * P.mean‖ := by
  obtain ⟨P,hw,hl⟩ := packet_exists hb hu D a
    (fun d => sgn (discrepancy B v b a d)) (fun _ => sgn_norm _)
  refine ⟨P,?_⟩
  rw [sum_identity B v P hx hl,hw,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)]

end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

variable {b h H u X : ℕ}

def value (b : ℕ) {h : ℕ} (x : Fin h → ℕ) := ∑ j : Fin h, x j * b ^ (j:ℕ)

theorem value_step (b : ℕ) (x : Fin (H+1) → ℕ) :
    value b x = x 0 + b * value b (fun i : Fin H => x i.succ) := by
  unfold value
  rw [Fin.sum_univ_succ,Fin.val_zero,pow_zero,mul_one,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.val_succ,pow_succ]
  ring

theorem value_lt (b : ℕ) (x : Fin h → ℕ) (hx : ∀ i, x i < b) : value b x < b^h := by
  induction h with
  | zero => simp [value]
  | succ H ih =>
    have h := ih (fun i : Fin H => x i.succ) (fun i => hx i.succ)
    have h' := Nat.mul_le_mul_left b h
    rw [Nat.mul_succ] at h'
    rw [value_step,pow_succ']
    linarith [hx 0]

def box (u : ℕ) (lo hi : Fin (H+1) → ℕ) :=
  Fintype.piFinset (fun i => if i = 0 then {u} else Icc (lo i) (hi i))

def lengths (lo hi : Fin (H+1) → ℕ) (i : ℕ) :=
  if h : i < H then (Icc (lo (Fin.succ ⟨i,h⟩)) (hi (Fin.succ ⟨i,h⟩))).card else 0

theorem length_succ (lo hi : Fin (H+1) → ℕ) (i : Fin H) :
    lengths lo hi i = (Icc (lo i.succ) (hi i.succ)).card := by
  rw [lengths,dite_eq_left i.isLt]

theorem box_spec (lo hi : Fin (H+1) → ℕ) (hh : ∀ i, hi i < b) (hu : u ≤ hi 0)
    (x : Fin (H+1) → ℕ) (hx : x ∈ box u lo hi) :
    value b x < b*b^H ∧ Nat.ModEq b (value b x) u := by
  have h := Fintype.mem_piFinset.mp hx
  have hx0 : x 0 = u := by simpa using h 0
  constructor
  · rw [← pow_succ']
    apply value_lt
    intro i
    by_cases hi0 : i = 0
    · rw [hi0,hx0]; exact hu.trans_lt (hh 0)
    have h1 := h i
    rw [ite_eq_right hi0,mem_Icc] at h1
    exact h1.2.trans_lt (hh i)
  · rw [value_step,hx0]
    exact Nat.add_modulus_mul_modEq_iff.mpr .rfl

theorem ee_sum {α : Type} (s : Finset α) (f : α → ℝ) :
    ee (∑ i ∈ s, f i) = ∏ i ∈ s, ee (f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,ee_zero,prod_empty]
  | insert a s ha ih => rw [sum_insert ha,prod_insert ha,ee_add,ih]

theorem ee_digit (lo hi : ℕ) (x : ℝ) :
    ‖∑ j ∈ Icc lo hi, ee ((j:ℝ)*x)‖ =
      ((Icc lo hi).card:ℝ) * PCMom.G (Icc lo hi).card x := by
  let s := Icc lo hi
  by_cases h : s.card = 0
  · have he : Icc lo hi = ∅ := card_eq_zero.mp h
    rw [he,sum_empty,norm_zero,card_empty,Nat.cast_zero,zero_mul]
  have hn : (s.card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
  have he : ∑ j ∈ s, ee ((j:ℝ)*x) =
      ee ((lo:ℝ)*x) * ∑ j ∈ range s.card, PCMom.e ((j:ℝ)*x) := by
    rw [mul_sum]
    symm
    refine sum_bij (fun i _ => lo+i) ?_ ?_ ?_ ?_
    · intro i hi'
      unfold s at *
      rw [mem_range,Nat.card_Icc] at hi'
      rw [mem_Icc]
      omega
    · intro i _ j _ hij
      omega
    · intro i hi'
      unfold s at *
      rw [mem_Icc] at hi'
      exact ⟨i-lo,mem_range.mpr (by rw [Nat.card_Icc]; omega),by omega⟩
    · intro i _
      rw [Nat.cast_add,add_mul,ee_add,PCMom.e,ee_spec]
  change ‖∑ j ∈ s, ee ((j:ℝ)*x)‖ = (s.card:ℝ) * PCMom.G s.card x
  rw [he,norm_mul,norm_ee,one_mul,PCMom.Geq,← mul_assoc,mul_inv_cancel₀ hn,one_mul]

theorem signal_prod (t : Fin h → Finset ℕ) (b X j : ℕ) :
    ‖signal (Fintype.piFinset t) (value b) X j‖ =
      ∏ i : Fin h, ‖∑ n ∈ t i, ee ((n:ℝ)*((b:ℝ)^(i:ℕ)*((j:ℝ)/X)))‖ := by
  let f := fun (i : Fin h) (n : ℕ) => ee ((n:ℝ)*((b:ℝ)^(i:ℕ)*((j:ℝ)/X)))
  have he : signal (Fintype.piFinset t) (value b) X j = conj (∏ i, ∑ n ∈ t i, f i n) := by
    rw [prod_univ_sum t f,map_sum,signal]
    refine sum_congr rfl fun x _ => ?_
    apply congrArg (conj : ℂ → ℂ)
    rw [value,Nat.cast_sum,mul_sum,ee_sum]
    refine prod_congr rfl fun i _ => ?_
    unfold f
    rw [Nat.cast_mul,Nat.cast_pow]
    congr 1
    ring
  rw [he,RCLike.norm_conj,norm_prod]

theorem box_signal (lo hi : Fin (H+1) → ℕ) (u : ℕ) (hb : 0 < b) (he : X = b*b^H) (j : ℕ) :
    ‖signal (box u lo hi) (value b) X j‖ =
      ((box u lo hi).card:ℝ) * A b (lengths lo hi) H (grid (b^H) j) := by
  unfold box
  rw [signal_prod,Fintype.card_piFinset,Nat.cast_prod,Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [ite_true,sum_singleton,norm_ee,one_mul,card_singleton,Nat.cast_one,Fin.succ_ne_zero,
    ite_false]
  unfold A grid
  rw [← Fin.prod_univ_eq_prod_range,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [length_succ,ee_digit,Fin.val_succ,pow_succ,mul_assoc,← grid_eq hb he]

end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open PCMom PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

variable {b H X D k L M : ℕ} {U : ℝ}

def level (X : ℕ) := ⌊(X:ℝ)^(33/125:ℝ)⌋₊

theorem scale_exists (hb : 100 ≤ b) (hh : 250 ≤ H+1) (he : X = b*b^H) :
    ∃ U : ℝ, Scale b X (level X) U := by
  let U := (X:ℝ)^(1/250:ℝ)
  have hp : (0:ℝ) < X := by rw [he]; positivity
  have hu : 0 < U := by unfold U; positivity
  have heq : (X:ℝ) = U^250 := by
    unfold U
    rw [← Real.rpow_mul_natCast hp.le,
      show (1/250:ℝ)*(250:ℕ) = 1 by norm_num,Real.rpow_one]
  refine ⟨U,hb,?_,heq,?_⟩
  · apply le_of_pow_le_pow_left₀ (by decide : (250:ℕ) ≠ 0) hu.le
    rw [← heq,he,← pow_succ',Nat.cast_pow]
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ b by omega)) hh
  · have h : (X:ℝ)^(33/125:ℝ) = U^66 := by
      unfold U
      rw [← Real.rpow_mul_natCast hp.le,
        show (1/250:ℝ)*(66:ℕ) = 33/125 by norm_num]
    exact (Nat.floor_le (by positivity)).trans_eq h

def rate (M : ℕ) : ℝ := 1 / (400 * M)
def loss (M : ℕ) := (3:ℝ)^5 * (Nat.factorial 10:ℝ) / (rate M)^10

theorem rate_pos (hm : 0 < M) : 0 < rate M := by unfold rate; positivity

theorem loss_pos (hm : 0 < M) : 0 < loss M := by
  have := rate_pos hm
  unfold loss
  positivity

theorem choose_k (hL : 1 ≤ L) (hH : 5*L*70^2 ≤ H) :
    ∃ k : ℕ, 0 < k ∧ 5*(L*k*k) ≤ H ∧ 350*k ≤ H+1 ∧ H+1 ≤ 4*(5*L)*k^2 := by
  let M := 5*L
  let k := Nat.sqrt (H/M)
  have hp : 0 < M := by unfold M; omega
  have hk : 70 ≤ k := Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le hp).mpr
    (by rw [mul_comm]; exact hH))
  have h1 : k^2*M ≤ H := (Nat.le_div_iff_mul_le hp).mp (Nat.sqrt_le' (H/M))
  have h2 : H < (k+1)^2*M :=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.sqrt_lt'.mp (Nat.lt_succ_self k))
  have hm : 5 ≤ M := by unfold M; omega
  refine ⟨k,by omega,?_,?_,?_⟩
  · unfold M at h1
    nlinarith only [h1]
  · have h3 : 70*k ≤ k^2 := by nlinarith
    nlinarith only [h3,h1,mul_le_mul_of_nonneg_right hm (Nat.zero_le (k^2))]
  · have h3 : (k+1)^2 ≤ 4*k^2 := by nlinarith
    change H+1 ≤ 4*M*k^2
    exact (show H+1 ≤ (k+1)^2*M from h2).trans
      ((Nat.mul_le_mul_right M h3).trans_eq (by ring))

theorem root_le (hb : 100 ≤ b) (hm : 0 < M) (he : X = b*b^H) (hk : H+1 ≤ 4*M*k^2) :
    Real.sqrt (Real.log X) ≤ 4 * M * (k:ℝ) * Real.log b := by
  have hh : 1 ≤ Real.log b := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9,show (100:ℝ) ≤ b by exact_mod_cast hb]
  have hl := zero_le_one.trans hh
  have hm' : 1 ≤ (M:ℝ) := by exact_mod_cast hm
  have hu : (H:ℝ) + 1 ≤ 4 * M * (k:ℝ)^2 := by exact_mod_cast hk
  have hv : (X:ℝ) = (b:ℝ)^(H+1) := by rw [he,Nat.cast_mul,Nat.cast_pow,pow_succ']
  rw [Real.sqrt_le_iff,hv,Real.log_pow,Nat.cast_add,Nat.cast_one]
  refine ⟨by positivity,(mul_le_mul_of_nonneg_right hu hl).trans ?_⟩
  have hw : 1 ≤ 4 * (M:ℝ) * Real.log b := by nlinarith
  calc
    _ ≤ (4 * M * (k:ℝ)^2 * Real.log b) * (4 * (M:ℝ) * Real.log b) :=
      le_mul_of_one_le_right (by positivity) hw
    _ = _ := by ring

theorem save_exp (hb : 100 ≤ b) (hm : 0 < M) (he : X = b*b^H)
    (hk : H+1 ≤ 4*M*k^2) :
    saving b k ≤ Real.exp (-(2 * rate M * Real.sqrt (Real.log X))) := by
  rw [saving,Real.rpow_def_of_pos (by positivity)]
  apply Real.exp_le_exp.mpr
  have h := root_le hb hm he hk
  unfold rate
  field_simp
  linarith

theorem log_exp (hm : 0 < M) (hx : 1 ≤ X) :
    logs X ^ 5 ≤ loss M * Real.exp (rate M * Real.sqrt (Real.log X)) := by
  have hp := rate_pos hm
  have hl := Real.log_nonneg (by exact_mod_cast hx : 1 ≤ (X:ℝ))
  let y := Real.sqrt (Real.log X)
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have h := Real.pow_div_factorial_le_exp _ (mul_nonneg hp.le hy) 10
  have h1 : y^10 = Real.log X ^ 5 := by
    rw [show 10 = 2*5 by decide,pow_mul,Real.sq_sqrt hl]
  rw [mul_pow,h1] at h
  have hf : 0 < (Nat.factorial 10:ℝ) := by positivity
  rw [div_le_iff₀ hf] at h
  unfold logs loss
  calc
    _ = ((3:ℝ)^5/(rate M)^10) * ((rate M)^10 * Real.log X ^ 5) := by
      rw [mul_pow]
      field_simp
    _ ≤ ((3:ℝ)^5/(rate M)^10) * (Real.exp (rate M * y) * (Nat.factorial 10:ℝ)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by unfold y; ring

theorem final_rate (hb : 100 ≤ b) (hm : 0 < M) (he : X = b*b^H)
    (hk : H+1 ≤ 4*M*k^2) :
    logs X ^ 5 * saving b k ≤ loss M * Real.exp (-rate M * Real.sqrt (Real.log X)) := by
  have hx : 1 ≤ X := by rw [he]; exact Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hs : 0 ≤ saving b k := by unfold saving; positivity
  refine (mul_le_mul (log_exp hm hx) (save_exp hb hm he hk) hs
    (mul_nonneg (loss_pos hm).le (Real.exp_pos _).le)).trans_eq ?_
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring

end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

theorem totalC_pos {b : ℕ} {C V : ℝ} (hc : 0 < C) (hv : 1 ≤ V) : 0 < totalC b C V := by
  have := zero_le_one.trans hv
  unfold totalC
  positivity

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem uniform_top (grh : SingleN2sSelberg.GRHProp) {b : ℕ} (hb : 100 ≤ b) :
    ∃ C c : ℝ, ∃ h₀ : ℕ, 0 < C ∧ 0 < c ∧ 2 ≤ h₀ ∧
      ∀ (H : ℕ) (lo hi : Fin (H+1) → ℕ) (u : ℕ) (a : ℤ),
      h₀ ≤ H+1 → (∀ i, hi i < b) → u ≤ hi 0 → u.Coprime b →
      (∀ i : Fin (H+1), i.val ≤ H-H/100000 → Allowed b (Icc (lo i) (hi i)).card) →
      let B := box u lo hi
      let X := b^(H+1)
      ∑ d ∈ moduli (PCDist.level X) b a, |discrepancy B (value b) b a d| ≤
        C * B.card * Real.exp (-c * Real.sqrt (Real.log X)) := by
  obtain ⟨C,hc,h⟩ := ap_estimate grh
  obtain ⟨V,hv,hV⟩ := tau_pow
  obtain ⟨L,hl,hL⟩ := contraction hb
  have hb' : 0 < b := by omega
  have hp : 0 < 5*L := by omega
  have hr := rate_pos hp
  have ht := totalC_pos (b := b) hc hv
  have hf := loss_pos hp
  refine ⟨b * totalC b C V * loss (5*L),rate (5*L),max 250 (5*L*70^2 + 1),
    by positivity,hr,by omega,?_⟩
  intro H lo hi u a hH hhi hu huc ha B X
  have he : X = b*b^H := pow_succ' _ _
  obtain ⟨U,s⟩ := scale_exists hb (by omega) he
  obtain ⟨k,hk,hk1,hk2,hk3⟩ := choose_k hl (show 5*L*70^2 ≤ H by omega)
  have hm : lowValid b (lengths lo hi) H := by
    intro i hi'
    have hi2 : i < H := by omega
    have h1 := length_succ lo hi (⟨i,hi2⟩ : Fin H)
    exact h1.symm ▸ ha (Fin.succ ⟨i,hi2⟩) hi'
  have hx (x : Fin (H+1) → ℕ) (hxb : x ∈ B) :
      value b x < X ∧ Nat.ModEq b (value b x) u := by
    rw [he]
    exact box_spec lo hi hhi hu x hxb
  obtain ⟨P,hP⟩ := extract B (value b) hb' huc (PCDist.level X) a (fun x hx' => (hx x hx').2)
  rw [hP]
  refine (P.box_norm s hc h he hm hL hk hk1 hk2 hv hV hx
    (fun j => (box_signal lo hi u hb' he j).le)).trans ?_
  exact (mul_le_mul_of_nonneg_left (final_rate hb hp he hk3)
    (show 0 ≤ (b:ℝ)*totalC b C V*B.card by positivity)).trans_eq (by ring)

theorem uniform (grh : SingleN2sSelberg.GRHProp) {b : ℕ} (hb : 100 ≤ b) :
    ∃ C c : ℝ, ∃ h₀ : ℕ, 0 < C ∧ 0 < c ∧ 2 ≤ h₀ ∧
      ∀ (H : ℕ) (lo hi : Fin (H+1) → ℕ) (u : ℕ) (a : ℤ),
      h₀ ≤ H+1 → (∀ i, hi i < b) → u ≤ hi 0 → u.Coprime b →
      (∀ i, Allowed b (Icc (lo i) (hi i)).card) →
      let B := box u lo hi
      let X := b^(H+1)
      ∑ d ∈ moduli (PCDist.level X) b a, |discrepancy B (value b) b a d| ≤
        C * B.card * Real.exp (-c * Real.sqrt (Real.log X)) := by
  obtain ⟨C,c,H,hC,hc,hH,ht⟩ := uniform_top grh hb
  exact ⟨C,c,H,hC,hc,hH,fun n l r u a h hl hu hd hh => ht n l r u a h hl hu hd (fun i _ => hh i)⟩

end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

def Cases (b e K : ℕ) : Prop :=
  (100 ≤ b ∧ e = 1 ∧ K = 1) ∨
    (101 ≤ b ∧ Odd b ∧ e = 2 ∧ K = 1) ∨
    (4001 ≤ b ∧ Odd b ∧ e = 2 ∧ 2 ≤ K ∧ K ≤ b / 50)

def Caps (b e K l : ℕ) : Prop :=
  (e = 1 ∧ K = 1 → l ≤ 1) ∧
  (101 ≤ b ∧ Odd b ∧ e = 2 ∧ K = 1 → l = 0) ∧
  (4001 ≤ b ∧ e = 2 ∧ 2 ≤ K → l + K ≤ b / 50)

variable {b e K l r : ℕ}

theorem base_large (h : Cases b e K) : 100 ≤ b := by unfold Cases at h; omega

theorem permitted (h : Cases b e K) (hr : r ≤ K) (hl : Caps b e K l) :
    e * (l+r) < b ∧ Allowed b (b-e*(l+r)) := by
  rcases h with ⟨hb,rfl,rfl⟩|⟨hb,ho,rfl,rfl⟩|⟨hb,ho,rfl,hk,_⟩
  · have h1 := hl.1 ⟨rfl,rfl⟩
    exact ⟨by omega,Or.inl ⟨hb,by omega⟩⟩
  · have h1 := hl.2.1 ⟨hb,ho,rfl,rfl⟩
    exact ⟨by omega,Or.inl ⟨by omega,by omega⟩⟩
  · have h1 := hl.2.2 ⟨hb,rfl,hk⟩
    refine ⟨by omega,Or.inr ⟨hb,ho,?_,by omega,by omega⟩⟩
    obtain ⟨k,hk'⟩ := ho
    exact ⟨k-(l+r),by omega⟩

theorem bounds {z : ℤ} (hz : z = 1 ∨ z = -1)
    (h : Cases b e K) (hr : r ≤ K) (hl : Caps b e K l) :
    let a := (b:ℤ) - 1 + z * (↑(e*(l+r) : ℕ):ℤ)
    let lo := Int.toNat (max 0 (a - b + 1))
    let hi := Int.toNat (min ((b:ℤ) - 1) a)
    hi < b ∧ Allowed b (Icc lo hi).card := by
  obtain ⟨hd,ha⟩ := permitted h hr hl
  intro a lo hi
  have he : (Icc lo hi).card = b-e*(l+r) := by
    rw [Nat.card_Icc]
    dsimp only [lo,hi,a]
    rcases hz with rfl|rfl <;> simp only [neg_one_mul,one_mul] <;> omega
  rw [he]
  exact ⟨by dsimp only [hi]; omega,ha⟩

end PCDist
end
end SphMS

namespace SphMS
theorem Conjectures.Goldbach.PcFixedShiftApDistribution : (by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    let P : ℕ → ℝ := fun x => if Nat.Prime x then Real.log (x : ℝ) else 0
    ∀ (b dstep K : ℕ), (100 ≤ b ∧ dstep = 1 ∧ K = 1) ∨
      (101 ≤ b ∧ Odd b ∧ dstep = 2 ∧ K = 1) ∨
      (4001 ≤ b ∧ Odd b ∧ dstep = 2 ∧ 2 ≤ K ∧ K ≤ b / 50) →
      ∃ C_b c_b : ℝ, ∃ h₀ : ℕ, 0 < C_b ∧ 0 < c_b ∧ 2 ≤ h₀ ∧
        ∀ (h : ℕ) (σ : Fin h → ℤ) (ℓ r : Fin h → ℕ) (u₀ : ℕ) (a : ℤ),
          (hh : h₀ ≤ h) → (hpos : 0 < h) → (∀ j : Fin h, σ j = 1 ∨ σ j = -1) →
          (∀ j : Fin h, r j ≤ K) →
          (∀ j : Fin h, (dstep = 1 ∧ K = 1 → ℓ j ≤ 1) ∧
            (101 ≤ b ∧ Odd b ∧ dstep = 2 ∧ K = 1 → ℓ j = 0) ∧
            (4001 ≤ b ∧ dstep = 2 ∧ 2 ≤ K → ℓ j + K ≤ b / 50)) →
          let j₀ : Fin h := ⟨0, hpos⟩
          let a_dig : Fin h → ℤ := fun j => (b : ℤ) - 1 + σ j * ((dstep * (ℓ j + r j) : ℕ) : ℤ)
          let I_lo : Fin h → ℕ := fun j => Int.toNat (max 0 (a_dig j - (b : ℤ) + 1))
          let I_hi : Fin h → ℕ := fun j => Int.toNat (min ((b : ℤ) - 1) (a_dig j))
          I_lo j₀ ≤ u₀ → u₀ ≤ I_hi j₀ → Nat.Coprime u₀ b →
          let box_u := Fintype.piFinset (fun j : Fin h =>
            if j = j₀ then {u₀} else Finset.Icc (I_lo j) (I_hi j))
          let val : (Fin h → ℕ) → ℕ := fun x => ∑ j : Fin h, x j * b ^ (j : ℕ)
          let X : ℕ := b ^ h
          let D_u : ℕ := box_u.card
          ∑ d ∈ (Finset.Icc 1 (Nat.floor ((X : ℝ) ^ ((33 / 125 : ℝ))))).filter
              (fun d => Nat.Coprime d (a.natAbs * b)),
            |∑ x ∈ box_u.filter (fun x => (d : ℤ) ∣ ((val x : ℤ) - a)), P (val x) -
              ((b : ℝ) / (Nat.totient b : ℝ)) * ((D_u : ℝ) / (Nat.totient d : ℝ))| ≤
            C_b * (D_u : ℝ) * Real.exp (-c_b * Real.sqrt (Real.log (X : ℝ)))) := by
  classical
  intro grh P b dstep K hb
  have hcase : PCDist.Cases b dstep K := hb
  obtain ⟨C,c,h₀,hC,hc,hh₀,h⟩ := PCDist.uniform grh (PCDist.base_large hcase)
  refine ⟨C,c,h₀,hC,hc,hh₀,?_⟩
  intro N σ ℓ r u a hh hp hs hr hl
  cases N with
  | zero => omega
  | succ H =>
    intro j₀ digit lo hi _ hu hcop B val X D
    have hdata (i : Fin (H+1)) :
        hi i < b ∧ PCDist.Allowed b (Finset.Icc (lo i) (hi i)).card :=
      PCDist.bounds (hs i) hcase (hr i) (hl i)
    exact h H lo hi u a hh (fun i => (hdata i).1) hu hcop (fun i => (hdata i).2)
end SphMS
