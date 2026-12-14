import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriOne
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriWeil
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriOneBase
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriOneApply
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriPComplete
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriBumpMass
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriPrimeGcd
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriPrime

/- TriCompleteRam -/
section

/-! The zero mode after the unit denominator has been removed. -/
open Goldbach.Dyadic2k.HighModulus
namespace Tri

theorem completeOne_ram (A : ℕ) {s s' t n j : ℕ} (h h' : ℤ)
    (hnt : 0 < n*t) (hj : j.Coprime (n*t))
    (hs : s.Coprime (n*t)) (hs' : s'.Coprime (n*t)) :
    ‖completeOne A s s' t n j h h' 0‖ ≤ ((n*t).gcd ((A:ℤ)*(h*s'-h'*s)).natAbs : ℝ) := by
  let : NeZero n := ⟨left_ne_zero_of_mul hnt.ne'⟩
  let : NeZero t := ⟨right_ne_zero_of_mul hnt.ne'⟩
  rw [complete_one_zero hj hs hs']
  simpa only [gcd_val_int] using ram_le (((A:ℤ)*(h*s'-h'*s) : ℤ) : ZMod (n*t))

theorem completeOne_ram_of_t (A : ℕ) {s s' t n j : ℕ} (h h' : ℤ)
    (hnt : 0 < n*t) (hj : j.Coprime t)
    (hs : s.Coprime (n*t)) (hs' : s'.Coprime (n*t)) :
    ‖completeOne A s s' t n j h h' 0‖ ≤ ((n*t).gcd ((A:ℤ)*(h*s'-h'*s)).natAbs : ℝ) := by
  by_cases hjn : j.Coprime n
  · exact completeOne_ram A h h' hnt (Nat.coprime_mul_iff_right.mpr ⟨hjn,hj⟩) hs hs'
  let : NeZero n := ⟨left_ne_zero_of_mul hnt.ne'⟩
  let : NeZero t := ⟨right_ne_zero_of_mul hnt.ne'⟩
  rw [complete_one_non hjn, norm_zero]
  exact Nat.cast_nonneg _

end Tri

end

/- TriZeroTerm -/
section

/-! The zero mode. Keep the dependence on the variable v as a single gcd
and bound the other factors of the modulus trivially. -/

namespace Tri.ZeroMode
open Finset
noncomputable section

variable {x D Q U E p t j v s s' : ℕ}

def modulus (x E s s' : ℕ) (a b : ℤ) : ℕ :=
  (((E*(2*x):ℕ):ℤ)*(a*s' - b*s)).natAbs

private theorem reduce_gcd (c : ℕ) (hp : 0 < p) (ht : 0 < t) (hv : 0 < v) :
    (p*(v*t)).gcd c ≤ p*t*(c.gcd v) := by
  have hh : (p*(v*t)).gcd c ∣ (p*t*v).gcd (p*t*c) := by
    apply Nat.dvd_gcd
    · rw [mul_assoc p t, mul_comm t v]
      exact Nat.gcd_dvd_left _ _
    · exact (Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ _)
  rw [Nat.gcd_mul_left, Nat.gcd_comm v c] at hh
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hp ht) (Nat.gcd_pos_of_pos_right c hv)) hh

private theorem ram (h : Cluster x D Q U E p t j)
    (hs : s ∈ (sset x D).erase t) (hs' : s' ∈ (sset x D).erase t)
    (hv : v ∈ (vs U p t j).filter (fun v => (s*s').Coprime (p*v))) (a b : ℤ) :
    ‖completeP (E*(2*x)) s s' t p v j a b 0‖ ≤
      (p:ℝ)*t*((modulus x E s s' a b).gcd v:ℝ) := by
  obtain ⟨hv',hss⟩ := mem_filter.mp hv
  obtain ⟨hv0,hv1⟩ := mem_filter.mp hv'
  have hvp : 0 < v := (mem_Icc.mp hv0).1
  have htp := (mem_filter.mp h.ht).2.1.pos
  have hvt := Nat.mul_pos hvp htp
  obtain ⟨hs0,hs1⟩ := Nat.coprime_mul_iff_left.mp hss
  have hcs : s.Coprime (p*(v*t)) := by
    rw [← Nat.mul_assoc]
    exact hs0.mul_right (h.s_coprime_t hs)
  have hcs' : s'.Coprime (p*(v*t)) := by
    rw [← Nat.mul_assoc]
    exact hs1.mul_right (h.s_coprime_t hs')
  refine le_trans (b := ((p*(v*t)).gcd (modulus x E s s' a b):ℝ)) ?_ ?_
  · rcases hv1 with rfl|⟨_,_,hc,hj⟩
    · rw [completeP_one, one_mul]
      rw [one_mul] at hcs hcs'
      exact completeOne_ram_of_t _ a b hvt (h.s_coprime_j h.ht).symm hcs hcs'
    · exact completeP_ram _ a b h.hp hvt hc hj hcs hcs'
  · exact_mod_cast reduce_gcd (modulus x E s s' a b) h.hp htp hvp

theorem term_bound (h : Cluster x D Q U E p t j)
    (hs : s ∈ (sset x D).erase t) (hs' : s' ∈ (sset x D).erase t)
    (hv : v ∈ (vs U p t j).filter (fun v => (s*s').Coprime (p*v))) (a b : ℤ) :
    ‖term x Q U E p t j v s s' a b 0‖ ≤
      4*(p:ℝ)/U*((modulus x E s s' a b).gcd v:ℝ) := by
  have hp := h.pp
  have ht := h.tp
  have hu := h.toScale.u_pos
  have hvp : 0 < (v:ℝ) := Nat.cast_pos.mpr
    (show 0 < v from (mem_Icc.mp (mem_filter.mp (mem_filter.mp hv).1).1).1)
  by_cases hw : Wc ((p:ℝ)*v/U) = 0
  · simp only [term, hw, zero_mul, zero_div, norm_zero]
    positivity
  have hw' := (Wc_support (show (p:ℝ)*v/U ∈ Function.support Wc from hw)).1
  have hvu : (U:ℝ) ≤ 2 * p * v := by
    linarith only [(le_div_iff₀ hu).mp hw']
  simp only [term, norm_div, norm_mul, Complex.norm_natCast]
  calc
    _ ≤ 1 * 2 * ((p:ℝ)*t*((modulus x E s s' a b).gcd v:ℝ)) / (p*v*t:ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul (Wc_norm_le _) (Wh_norm_le _) (norm_nonneg _) zero_le_one)
          (ram h hs hs' hv a b) (norm_nonneg _) (by norm_num)) (by positivity)
    _ = 2 / (v:ℝ) * ((modulus x E s s' a b).gcd v:ℝ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((div_le_div_iff₀ hvp hu).mpr (by linarith only [hvu])) (Nat.cast_nonneg _)

end
end Tri.ZeroMode

end

/- TriZeroSize -/
section

/-! The integer in the gcd is nonzero and has polynomial size.
Even after counting all pairs of frequencies, the power saved in U
absorbs the divisor and truncation factors. -/

namespace Tri.ZeroMode
open Finset
noncomputable section

variable {x D Q U E p t j s s' : ℕ} {A : Finset (ℤ × ℤ)}

private theorem mode_abs (h : Scale x D Q U) {a : ℤ} (ha : a ∈ modes x D Q U) :
    a.natAbs ≤ x^2 := by
  have hx : (1:ℝ) ≤ x := Nat.one_le_cast.mpr (by have := h.hx; omega)
  have hb := h.b_pos
  have hl : 0 < L x := Real.rpow_pos_of_pos h.x_pos _
  obtain ⟨ha₁,ha₂⟩ := mem_Icc.mp (mem_erase.mp ha).2
  have hi : a.natAbs ≤ ⌊L x * B x D Q U⌋₊ := by omega
  have hu : (a.natAbs:ℝ) ≤ (x:ℝ)^2 := by
    calc
      _ ≤ L x * B x D Q U := (Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity))
      _ ≤ L x * (x:ℝ)^(0.133:ℝ) := mul_le_mul_of_nonneg_left h.b_upper hl.le
      _ ≤ _ := by
        rw [L, ← Real.rpow_add h.x_pos, ← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  exact_mod_cast hu

theorem modulus_bounds (h : Cluster x D Q U E p t j)
    (hs : s ∈ (sset x D).erase t) (hs' : s' ∈ (sset x D).erase t)
    (ha : fiberOK x D Q U s s' A) {z : ℤ × ℤ} (hz : z ∈ A) :
    0 < modulus x E s s' z.1 z.2 ∧ (modulus x E s s' z.1 z.2 : ℝ) ≤ (x:ℝ)^10 := by
  have hx := h.hx
  have hx₁ : (1:ℝ) ≤ x := Nat.one_le_cast.mpr (by omega)
  have hd : D ≤ x := by
    have hc : (D:ℝ) ≤ x := by
      refine h.dhi.trans ?_
      exact (Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num : (0.151:ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _)
    exact_mod_cast hc
  have he : E ≤ D := by
    have hep : E ≤ E*p*j := (Nat.le_mul_of_pos_right E h.hp).trans
      (Nat.le_mul_of_pos_right _ h.hj)
    apply hep.trans
    exact_mod_cast h.size.trans h.f_lt_d.le
  have hs₂ : s ≤ 2*x :=
    (mem_Ico.mp (mem_filter.mp (mem_erase.mp hs).2).1).2.le.trans (Nat.mul_le_mul_left 2 hd)
  have hs₃ : s' ≤ 2*x :=
    (mem_Ico.mp (mem_filter.mp (mem_erase.mp hs').2).1).2.le.trans (Nat.mul_le_mul_left 2 hd)
  obtain ⟨ha₁,ha₂,hne⟩ := ha z hz
  rw [modulus, Int.natAbs_mul, Int.natAbs_natCast]
  constructor
  · exact Nat.mul_pos (Nat.mul_pos h.he (Nat.mul_pos (by decide) (by omega)))
      (Int.natAbs_pos.mpr hne)
  have hj₁ : (z.1*s' - z.2*s).natAbs ≤ (z.1*s').natAbs + (z.2*s).natAbs := by omega
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hj₁
  have hle : E*(2*x)*(z.1*s' - z.2*s).natAbs ≤ x^10 := by
    calc
      _ ≤ x*(2*x)*(x^2*(2*x) + x^2*(2*x)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (he.trans hd))
          (hj₁.trans (Nat.add_le_add (Nat.mul_le_mul (mode_abs h.toScale ha₁) hs₃)
            (Nat.mul_le_mul (mode_abs h.toScale ha₂) hs₂)))
      _ = 8*x^5 := by ring
      _ ≤ x^5*x^5 := Nat.mul_le_mul_right _ ((by decide : 8 ≤ 2^5).trans
        (Nat.pow_le_pow_left hx 5))
      _ = x^10 := by ring
  exact_mod_cast hle

private theorem card_le (h : Scale x D Q U) (ha : fiberOK x D Q U s s' A) :
    (A.card:ℝ) ≤ (2 * L x * (x:ℝ)^(0.133:ℝ))^2 := by
  have hb := h.b_pos
  have hl : 0 < L x := Real.rpow_pos_of_pos h.x_pos _
  have hi : A ⊆ modes x D Q U ×ˢ modes x D Q U :=
    fun z hz => mem_product.mpr ⟨(ha z hz).1, (ha z hz).2.1⟩
  have ht : ∀ R : ℕ, (Slope.freq R).card = 2*R := by
    intro R
    simpa using sum_freq_abs R (fun _ => 1)
  have hcard : ((modes x D Q U).card:ℝ) ≤ 2 * L x * (x:ℝ)^(0.133:ℝ) := by
    rw [modes, ht, Nat.cast_mul, Nat.cast_ofNat, mul_assoc (2:ℝ)]
    exact mul_le_mul_of_nonneg_left ((Nat.floor_le (by positivity)).trans
      (mul_le_mul_of_nonneg_left h.b_upper hl.le)) (by norm_num)
  refine (Nat.cast_le.mpr (card_le_card hi)).trans ?_
  rw [card_product, Nat.cast_mul, ← sq]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2

theorem allowance (h : Cluster x D Q U E p t j)
    (hl : 64 ≤ L x) (ha : fiberOK x D Q U s s' A) :
    (A.card:ℝ) * (16*p*L x) ≤ (if s = s' then (D:ℝ) else 1) * p * U / (L x)^400 := by
  have hx : (1:ℝ) ≤ x := Nat.one_le_cast.mpr (by have := h.hx; omega)
  have hl₀ : 0 < L x := lt_of_lt_of_le (by norm_num) hl
  have hp := h.pp
  have hsize : 64 * L x ^ 403 * ((x:ℝ)^(0.133:ℝ))^2 ≤ U := by
    calc
      _ ≤ L x * L x ^ 403 * ((x:ℝ)^(0.133:ℝ))^2 := by gcongr
      _ = (x:ℝ)^(0.266404:ℝ) := by
        rw [← pow_succ', l_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg x),
          ← Real.rpow_add h.toScale.x_pos]
        norm_num
      _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (0.266404:ℝ) ≤ 0.42448)).trans
        h.toScale.u_lower
  have hd : 1 ≤ (if s = s' then (D:ℝ) else 1) := by
    split
    · exact Nat.one_le_cast.mpr h.hd
    · exact le_rfl
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (2 * L x * (x:ℝ)^(0.133:ℝ))^2 * (16*p*L x) * L x^400 := by
      gcongr
      exact card_le h.toScale ha
    _ = 1 * (p:ℝ) * (64 * L x ^ 403 * ((x:ℝ)^(0.133:ℝ))^2) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hd hp.le) hsize
      (by positivity) (mul_nonneg (zero_le_one.trans hd) hp.le)

end
end Tri.ZeroMode

end

/- TriZero -/
section

/-! Sum the zero mode first over the cofactor v. Enlarging the interval to
all positive v up to 4U costs only the factor p already present in the budget. -/

namespace Tri
open Finset Filter
noncomputable section

namespace ZeroMode

private theorem fixed_pair {x D Q U E p t j s s' : ℕ}
    (htau : ∀ c : ℕ, 0 < c → (c:ℝ) ≤ (x:ℝ)^10 → (c.divisors.card:ℝ) ≤ L x)
    (h : Cluster x D Q U E p t j) (hs : s ∈ (sset x D).erase t)
    (hs' : s' ∈ (sset x D).erase t) {A : Finset (ℤ × ℤ)}
    (ha : fiberOK x D Q U s s' A) {z : ℤ × ℤ} (hz : z ∈ A)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖∑ v ∈ (vs U p t j).filter (fun v => (s*s').Coprime (p*v)),
      w * term x Q U E p t j v s s' z.1 z.2 0‖ ≤ 16*p*L x := by
  let c := modulus x E s s' z.1 z.2
  obtain ⟨hc, hc'⟩ := modulus_bounds h hs hs' ha hz
  have hcard := htau c hc hc'
  have hu := h.toScale.u_pos
  have hp := h.pp
  calc
    _ ≤ ∑ v ∈ (vs U p t j).filter (fun v => (s*s').Coprime (p*v)),
          4*(p:ℝ)/U*(c.gcd v:ℝ) := by
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro v hv
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans
        (term_bound h hs hs' hv z.1 z.2)
    _ ≤ ∑ v ∈ Icc 1 (4*U), 4*(p:ℝ)/U*(c.gcd v:ℝ) :=
      sum_le_sum_of_subset_of_nonneg
        (fun v hv => (mem_filter.mp (mem_filter.mp hv).1).1) (fun _ _ _ => by positivity)
    _ ≤ 4*(p:ℝ)/U * (4*U*(c.divisors.card:ℝ)) := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast sum_gcd c (4*U) hc
    _ = 16*p*(c.divisors.card:ℝ) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcard (by positivity)

end ZeroMode

theorem fiber_zero : ∀ᶠ x : ℕ in atTop, ∀ {D Q U E p t j : ℕ},
    Cluster x D Q U E p t j → FiberAt x D Q U E p t j {0} := by
  filter_upwards [tau_ten, l_big 64] with x htau hl
  intro D Q U E p t j h s s' hs hs' A ha a hw
  simp only [fiber, sum_singleton]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (16*p*L x) fun z hz =>
    ZeroMode.fixed_pair htau h hs hs' ha hz (hw z hz)).trans ?_
  rw [nsmul_eq_mul]
  exact ZeroMode.allowance h hl ha

end
end Tri

end
