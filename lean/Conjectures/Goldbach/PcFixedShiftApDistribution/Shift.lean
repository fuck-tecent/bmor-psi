import Conjectures.Goldbach.PcFixedShiftApDistribution.Invert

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
