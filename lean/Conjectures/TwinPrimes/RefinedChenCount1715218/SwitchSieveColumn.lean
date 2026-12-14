import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchCross
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedRows
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

section PartSieveColumn

open Filter Finset TwinSwitch.RChenDisp Dyadic2k.RI
open scoped Classical

namespace ChenTriangle

noncomputable section

/-- Restrict a modulus to factors coprime to the whole source rectangle.
The restriction factors separately in each column. -/
def boxAllowed (H : Finset ℕ) (d : ℕ) : Prop := ∀ m ∈ H, Nat.Coprime m d

theorem boxAllowed_mul (H : Finset ℕ) (a b : ℕ) :
    boxAllowed H (a*b) ↔ boxAllowed H a ∧ boxAllowed H b := by
  simp only [boxAllowed,Nat.coprime_mul_iff_right,forall_and]

def boxDisc (I J : Finset ℕ) (d : ℕ) : ℂ :=
  if boxAllowed (I ∪ J) d then (discPrimeRect I J d : ℂ) else 0

/-- The first column can include the small-prime sieve. Only the last
two columns require roughness. -/
def ColumnTest (E : ℕ → ℂ) (D₁ D₂ D₃ B : ℕ) (z err : ℝ) : Prop :=
  ∀ a b c : ℕ → ℂ,
    (∀ n ∈ oddModuli D₁, ‖a n‖ ≤ (n.divisors.card:ℝ)^B) →
    (∀ n ∈ oddModuli D₂, ‖b n‖ ≤ (n.divisors.card:ℝ)^B) →
    (∀ n ∈ oddModuli D₃, ‖c n‖ ≤ (n.divisors.card:ℝ)^B) →
    (∀ v ∈ oddModuli D₂, ∀ w ∈ oddModuli D₃, b v*c w ≠ 0 →
      ∀ p : ℕ, p.Prime → p ∣ v*w → z ≤ p) →
    ‖∑ p ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
      a p*b v*c w*E (p*v*w)‖ ≤ err

private def restrictTo (H : Finset ℕ) (a : ℕ → ℂ) (p : ℕ) :=
  if boxAllowed H p then a p else 0

private theorem norm_restrictTo_le (H : Finset ℕ) (a : ℕ → ℂ) (p : ℕ) :
    ‖restrictTo H a p‖ ≤ ‖a p‖ := by
  unfold restrictTo
  split <;> simp

private theorem allowed_of_restrictTo {H : Finset ℕ} {a : ℕ → ℂ} {p : ℕ}
    (h : restrictTo H a p ≠ 0) : boxAllowed H p ∧ a p ≠ 0 := by
  by_cases hp : boxAllowed H p
  · exact ⟨hp,by simpa only [restrictTo,ite_eq_left hp] using h⟩
  · exact False.elim (h (ite_eq_right hp))

theorem eventually_columnTest (A B : ℕ) {margin u : ℝ}
    (hm₀ : 1/10^8 ≤ margin) (hm₁ : margin ≤ 1) (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ {t q r s : ℝ} {N M V D₁ D₂ D₃ : ℕ} {J : Finset ℕ},
      28/100 ≤ t → t ≤ 44/100 → TripleShape margin t q r s →
      (X:ℝ)^t/2 ≤ N → (N:ℝ) ≤ 2*(X:ℝ)^t →
      (X:ℝ)/3 ≤ (N:ℝ)*M → (N:ℝ)*M ≤ 2*(X:ℝ) →
      N ≤ V → V ≤ 2*N → J ⊆ Icc M (2*M) →
      (D₁:ℝ) ≤ 2*(X:ℝ)^q → (D₂:ℝ) ≤ 2*(X:ℝ)^r → (D₃:ℝ) ≤ 2*(X:ℝ)^s →
      ColumnTest (boxDisc ((Ioc N V).filter Nat.Prime) J) D₁ D₂ D₃ B ((X:ℝ)^u)
        (C * X / (Real.log X)^A) := by
  obtain ⟨C,hC,h⟩ := triple_rect A B hm₀ hm₁ hu
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with X h
  intro t q r s N M V D₁ D₂ D₃ J ht ht' hs hn hn' hnm hnm' hv hv' hJ h₁ h₂ h₃ a b c ha hb hc hr
  let I := (Ioc N V).filter Nat.Prime
  let H := I ∪ J
  have hid (p v w : ℕ) :
      a p*b v*c w*boxDisc I J (p*v*w) =
        restrictTo H a p * restrictTo H b v * restrictTo H c w *
          (discPrimeRect I J (p*v*w) : ℂ) := by
    unfold boxDisc restrictTo
    rw [boxAllowed_mul,boxAllowed_mul]
    by_cases hp : boxAllowed H p <;> by_cases hv : boxAllowed H v <;>
      by_cases hw : boxAllowed H w <;> simp only [← show H = I ∪ J from rfl,hp,hv,hw,
        and_self,and_true,and_false,ite_true,ite_false,zero_mul,mul_zero]
  change ‖∑ p ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
      a p*b v*c w*boxDisc I J (p*v*w)‖ ≤ _
  simp_rw [hid]
  refine h ht ht' hs hn hn' hnm hnm' hv hv' hJ h₁ h₂ h₃
    (fun p hp => (norm_restrictTo_le _ _ _).trans (ha p hp))
    (fun v hv => (norm_restrictTo_le _ _ _).trans (hb v hv))
    (fun w hw => (norm_restrictTo_le _ _ _).trans (hc w hw)) ?_ ?_ ?_
  · intro v hv w hw hne
    obtain ⟨hvb,hwc⟩ := mul_ne_zero_iff.mp hne
    exact hr v hv w hw (mul_ne_zero (allowed_of_restrictTo hvb).2 (allowed_of_restrictTo hwc).2)
  · intro v _ w _ hne i hi
    obtain ⟨hvb,hwc⟩ := mul_ne_zero_iff.mp hne
    exact Nat.coprime_mul_iff_right.mpr
      ⟨(allowed_of_restrictTo hvb).1 i (mem_union_left _ hi),
        (allowed_of_restrictTo hwc).1 i (mem_union_left _ hi)⟩
  · intro p _ v _ w _ hne m hm
    obtain ⟨hpv,hwc⟩ := mul_ne_zero_iff.mp hne
    obtain ⟨hpa,hvb⟩ := mul_ne_zero_iff.mp hpv
    have hm' : m ∈ H := mem_union_right _ hm
    exact Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr
      ⟨(allowed_of_restrictTo hpa).1 m hm',(allowed_of_restrictTo hvb).1 m hm'⟩,
      (allowed_of_restrictTo hwc).1 m hm'⟩

end

end ChenTriangle

end PartSieveColumn

section PartSieveMasked

open Finset Dyadic2k.RI TwinSwitch.Sieve
open scoped Classical

namespace ChenTriangle

noncomputable section

private theorem odd_support {f : ArithmeticFunction ℂ} {D : ℕ}
    (hf : ∀ n, D < n → f n = 0) (n : ℕ) (hn : n ∉ oddModuli D) : rChen_oddPart f n = 0 := by
  change (if Odd n then f n else 0) = 0
  split
  · rename_i h
    have hn₀ : 1 ≤ n := Nat.pos_of_ne_zero (fun e => by simp [e] at h)
    exact hf n (lt_of_not_ge fun hD => hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨hn₀,hD⟩,h⟩))
  · rfl

private theorem odd_three (f g h : ArithmeticFunction ℂ) {n : ℕ} (hn : Odd n) :
    (rChen_oddPart f * rChen_oddPart g * rChen_oddPart h) n = (f*g*h) n := by
  have he (a : ArithmeticFunction ℂ) (d : ℕ) (hd : Odd d) : rChen_oddPart a d = a d := ite_eq_left hd
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine sum_congr rfl fun ab hab => ?_
  have hs : Odd ab.1 ∧ Odd ab.2 := Nat.odd_mul.mp ((Nat.mem_divisorsAntidiagonal.mp hab).1 ▸ hn)
  rw [he _ _ hs.2,ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
  congr 1
  refine sum_congr rfl fun cd hcd => ?_
  have ht : Odd cd.1 ∧ Odd cd.2 := Nat.odd_mul.mp ((Nat.mem_divisorsAntidiagonal.mp hcd).1 ▸ hs.1)
  rw [he _ _ ht.1,he _ _ ht.2]

theorem ColumnTest.convolution {E : ℕ → ℂ} {D₁ D₂ D₃ D B : ℕ} {z err : ℝ}
    (h : ColumnTest E D₁ D₂ D₃ B z err) (hD : D₁*D₂*D₃ ≤ D)
    (a b c : ArithmeticFunction ℂ)
    (ha : ∀ n, D₁ < n → a n = 0) (hb : ∀ n, D₂ < n → b n = 0)
    (hc : ∀ n, D₃ < n → c n = 0)
    (hn : ∀ n, ‖a n‖ ≤ (n.divisors.card:ℝ)^B ∧
      ‖b n‖ ≤ (n.divisors.card:ℝ)^B ∧ ‖c n‖ ≤ (n.divisors.card:ℝ)^B)
    (hr : ∀ n p, p.Prime → p ∣ n → (b n ≠ 0 ∨ c n ≠ 0) → z ≤ p) :
    ‖∑ d ∈ oddModuli D, (a*b*c) d * E d‖ ≤ err := by
  have hs : (∑ d ∈ oddModuli D, (a*b*c) d * E d) =
      ∑ p ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
        a p*b v*c w*E (p*v*w) := by
    have hsum := rChen_convolution_sum_three D₁ D₂ D₃ D (rChen_oddPart a) (rChen_oddPart b) (rChen_oddPart c) E
      (odd_support ha) (odd_support hb) (odd_support hc) hD
    have he (f : ArithmeticFunction ℂ) (d : ℕ) (hd : Odd d) : rChen_oddPart f d = f d := ite_eq_left hd
    refine Eq.trans ?_ (hsum.trans ?_)
    · exact sum_congr rfl fun d hd => by rw [odd_three _ _ _ (mem_filter.mp hd).2]
    · refine sum_congr rfl fun p hp => sum_congr rfl fun v hv => sum_congr rfl fun w hw => ?_
      rw [he _ _ (mem_filter.mp hp).2,he _ _ (mem_filter.mp hv).2,
        he _ _ (mem_filter.mp hw).2,← mul_assoc]
  rw [hs]
  refine h a b c (fun n _ => (hn n).1) (fun n _ => (hn n).2.1) (fun n _ => (hn n).2.2) ?_
  intro v _ w _ hne p hp hpd
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hne
  rcases hp.dvd_mul.mp hpd with hv|hw
  · exact hr v p hp hv (Or.inl h₁)
  · exact hr w p hp hw (Or.inr h₂)

set_option maxHeartbeats 800000 in
/-- Fourier masks on the sieve primes preserve three independent weights.
The small-prime convolution enters the first column alone. -/
theorem ColumnTest.masked {E : ℕ → ℂ} {D₁ D₂ D₃ D U r k : ℕ} {z err : ℝ} [NeZero k]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : ColumnTest E D₁ D₂ D₃ (r+1) z err) (herr : 0 ≤ err) (hD : D₁*D₂*D₃ ≤ D)
    (P : Fin r → Finset ℕ) (T : κ → ℕ) (v : κ → Fin r → ℕ → ℕ) (size : Fin r → ℕ)
    (seed : ArithmeticFunction ℂ) (L R S : Finset (Fin r))
    (hU : L ∪ (R ∪ S) = univ) (hLR : Disjoint L (R ∪ S)) (hRS : Disjoint R S)
    (hP : ∀ i p, p ∈ P i → p.Prime ∧ p ≤ size i ∧ z ≤ p)
    (hseed : ∀ n, U < n → seed n = 0) (hbound : ∀ n, ‖seed n‖ ≤ 1)
    (hl : U * (∏ i ∈ L, size i) ≤ D₁) (hr : (∏ i ∈ R, size i) ≤ D₂)
    (hs : (∏ i ∈ S, size i) ≤ D₃)
    (hT : ∀ j, T j + 1 < k)
    (hv : ∀ x ∈ Fintype.piFinset P, ∀ j, (∑ i, v j i (x i)) + 1 < k) :
    ‖∑ n ∈ oddModuli D, (∑ d ∈ n.divisors, seed d * maskedPrimeBox P T v (n / d)) * E n‖ ≤
      (3+2*Real.log k)^Fintype.card κ * err := by
  obtain ⟨W,a,b,c,hW,hn,hsup,hrough,he⟩ := masked_prime_box_trilinear
    (J := 0) P T v size seed L R S hU hLR hRS
    (fun i p h => ⟨(hP i p h).1,(hP i p h).2.1⟩)
    hseed (fun n => by simpa only [pow_zero] using hbound n) hl hr hs hT hv
  have hpiece (j : κ → ZMod k) : ‖∑ n ∈ oddModuli D, (a j*b j*c j) n * E n‖ ≤ err := by
    refine h.convolution hD (a j) (b j) (c j)
      (fun n => (hsup j n).1) (fun n => (hsup j n).2.1) (fun n => (hsup j n).2.2)
      (by simpa only [zero_add] using hn j) ?_
    intro n p hp hd hne
    obtain ⟨i,hi⟩ := hrough j n p hp hd hne
    exact (hP i p hi).2.2
  have hinner (n : ℕ) :
      (∑ d ∈ n.divisors, seed d * maskedPrimeBox P T v (n / d)) * E n =
      ∑ j, W j * ((a j*b j*c j) n * E n) := by
    rw [he,sum_mul]
    exact sum_congr rfl fun j _ => mul_assoc _ _ _
  simp_rw [hinner]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hW herr)
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [← mul_sum,norm_mul]
  exact mul_le_mul_of_nonneg_left (hpiece j) (norm_nonneg _)

end

end ChenTriangle

end PartSieveMasked

section PartSieveBoxSum

open Finset Dyadic2k.RI
open scoped Classical

namespace ChenTriangle

noncomputable section

/-- Convert a finite prime tuple into the corresponding squarefree or repeated product.
The identity allows repeated products, since every tuple keeps its full multiplicity. -/
theorem seeded_fibers {Ω : Type*} (S : Finset Ω) (m : Ω → ℕ) (w : Ω → ℂ)
    (seed : ArithmeticFunction ℂ) (E : ℕ → ℂ) (D U : ℕ)
    (hs : ∀ n, ¬ (Odd n ∧ n ≤ U) → seed n = 0)
    (hm : ∀ x ∈ S, Odd (m x) ∧ U * m x ≤ D) :
    (∑ n ∈ oddModuli D, (∑ d ∈ n.divisors, seed d *
      ∑ x ∈ S, w x * (if n / d = m x then (1:ℂ) else 0)) * E n) =
    ∑ d ∈ oddModuli U, ∑ x ∈ S, seed d * w x * E (d * m x) := by
  have hid (n : ℕ) (hn : n ∈ oddModuli D) :
      (∑ d ∈ n.divisors, seed d *
        ∑ x ∈ S, w x * (if n / d = m x then (1:ℂ) else 0)) * E n =
      ∑ d ∈ oddModuli U, ∑ x ∈ S, if n = d * m x then seed d * w x * E n else 0 := by
    have hn0 : n ≠ 0 := Nat.ne_zero_of_lt (mem_Icc.mp (mem_filter.mp hn).1).1
    have hn' : (oddModuli U).filter (· ∣ n) ⊆ n.divisors :=
      fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hn0⟩
    have haux (d : ℕ) (hd : d ∈ n.divisors) (hd' : d ∉ (oddModuli U).filter (· ∣ n)) :
        seed d * (∑ x ∈ S, w x * (if n / d = m x then (1:ℂ) else 0)) = 0 := by
      have he := Nat.mem_divisors.mp hd
      have hd0 := Nat.pos_of_dvd_of_pos he.1 (Nat.pos_of_ne_zero he.2)
      rw [hs d (fun h => hd' (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hd0,h.2⟩,h.1⟩,he.1⟩)),zero_mul]
    rw [← sum_subset hn' haux,sum_filter,sum_mul]
    refine sum_congr rfl fun d hd => ?_
    have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
    by_cases hd' : d ∣ n
    · rw [ite_eq_left hd',mul_sum,sum_mul]
      refine sum_congr rfl fun x _ => ?_
      have he : n / d = m x ↔ n = d * m x := by
        constructor
        · exact fun e => by rw [← e,Nat.mul_div_cancel' hd']
        · exact fun e => by rw [e,Nat.mul_div_cancel_left _ hd0]
      by_cases h : n = d*m x
      · rw [ite_eq_left (he.mpr h),ite_eq_left h,mul_one]
      · rw [ite_eq_right (mt he.mp h),ite_eq_right h,mul_zero,mul_zero,zero_mul]
    · rw [ite_eq_right hd',zero_mul]
      symm
      exact sum_eq_zero fun x _ => ite_eq_right (fun he => hd' ⟨m x,he⟩)
  rw [sum_congr rfl hid,sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have hodd := (mem_filter.mp hd).2.mul (hm x hx).1
  have hm₀ : 0 < m x := Nat.pos_of_ne_zero (fun e => by have := (hm x hx).1; simp [e] at this)
  have hmem : d * m x ∈ oddModuli D := mem_filter.mpr ⟨mem_Icc.mpr
    ⟨Nat.mul_pos (mem_Icc.mp (mem_filter.mp hd).1).1 hm₀,
      (Nat.mul_le_mul_right _ (mem_Icc.mp (mem_filter.mp hd).1).2).trans (hm x hx).2⟩,hodd⟩
  rw [sum_eq_single_of_mem _ hmem (fun n _ hn => ite_eq_right hn),ite_eq_left rfl]

theorem prod_three_cap {r U D₁ D₂ D₃ : ℕ}
    (size x : Fin r → ℕ) (L R S : Finset (Fin r))
    (hU : L ∪ (R ∪ S) = univ) (hLR : Disjoint L (R ∪ S)) (hRS : Disjoint R S)
    (hl : U * (∏ i ∈ L, size i) ≤ D₁) (hr : (∏ i ∈ R, size i) ≤ D₂)
    (hs : (∏ i ∈ S, size i) ≤ D₃) (hx : ∀ i, x i ≤ size i) :
    U * (∏ i, x i) ≤ D₁ * D₂ * D₃ := by
  refine (Nat.mul_le_mul_left U (prod_le_prod (fun i _ => hx i))).trans ?_
  rw [← hU,prod_union hLR,prod_union hRS,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul hl hr) hs

private theorem tuple_odd {r : ℕ} (x : Fin r → ℕ) (hx : ∀ i, Odd (x i)) :
    Odd (∏ i, x i) := by
  generalize (univ : Finset (Fin r)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (hx i).mul ih

set_option maxHeartbeats 500000 in
/-- A direct tuple form for comparison with the signed expansion.
Each finite family of row inequalities can be chosen independently. -/
theorem ColumnTest.tuples {E : ℕ → ℂ} {D₁ D₂ D₃ U r k : ℕ} {z err : ℝ} [NeZero k]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : ColumnTest E D₁ D₂ D₃ (r+1) z err) (herr : 0 ≤ err)
    (P : Fin r → Finset ℕ) (T : κ → ℕ) (v : κ → Fin r → ℕ → ℕ) (size : Fin r → ℕ)
    (seed : ArithmeticFunction ℂ) (L R S : Finset (Fin r))
    (hU : L ∪ (R ∪ S) = univ) (hLR : Disjoint L (R ∪ S)) (hRS : Disjoint R S)
    (hP : ∀ i p, p ∈ P i → p.Prime ∧ Odd p ∧ p ≤ size i ∧ z ≤ p)
    (hseed : ∀ n, ¬ (Odd n ∧ n ≤ U) → seed n = 0) (hbound : ∀ n, ‖seed n‖ ≤ 1)
    (hl : U * (∏ i ∈ L, size i) ≤ D₁) (hr : (∏ i ∈ R, size i) ≤ D₂)
    (hs : (∏ i ∈ S, size i) ≤ D₃)
    (hT : ∀ j, T j + 1 < k)
    (hv : ∀ x ∈ Fintype.piFinset P, ∀ j, (∑ i, v j i (x i)) + 1 < k) :
    ‖∑ d ∈ oddModuli U, ∑ x ∈ Fintype.piFinset P,
        if ∀ j, (∑ i, v j i (x i)) ≤ T j then seed d * E (d * ∏ i, x i) else 0‖ ≤
      (3+2*Real.log k)^Fintype.card κ * err := by
  have h₀ := h.masked herr (le_refl (D₁*D₂*D₃)) P T v size seed L R S hU hLR hRS
    (fun i p hp => ⟨(hP i p hp).1,(hP i p hp).2.2⟩)
    (fun n hn => hseed n (fun h => hn.not_ge h.2)) hbound hl hr hs hT hv
  let w (x : Fin r → ℕ) : ℂ := ∏ j, if (∑ i, v j i (x i)) ≤ T j then (1:ℂ) else 0
  have hprod (x : Fin r → ℕ) (hx : x ∈ Fintype.piFinset P) :
      Odd (∏ i, x i) ∧ U * (∏ i, x i) ≤ D₁ * D₂ * D₃ := by
    have h₁ (i : Fin r) := hP i (x i) (Fintype.mem_piFinset.mp hx i)
    exact ⟨tuple_odd x (fun i => (h₁ i).2.1),
      prod_three_cap size x L R S hU hLR hRS hl hr hs (fun i => (h₁ i).2.2.1)⟩
  have he := seeded_fibers (Fintype.piFinset P) (fun x => ∏ i, x i) w seed E
    (D₁*D₂*D₃) U hseed hprod
  refine le_trans (le_of_eq (congrArg norm ?_)) h₀
  refine Eq.trans ?_ he.symm
  refine sum_congr rfl fun d _ => sum_congr rfl fun x _ => ?_
  by_cases hcut : ∀ j, (∑ i, v j i (x i)) ≤ T j
  · have hw : w x = 1 := prod_eq_one (fun j _ => ite_eq_left (hcut j))
    rw [ite_eq_left hcut,hw,mul_one]
  · obtain ⟨j,hj⟩ := not_forall.mp hcut
    have hw : w x = 0 := prod_eq_zero (mem_univ j) (ite_eq_right hj)
    rw [ite_eq_right hcut,hw,mul_zero,zero_mul]

end

end ChenTriangle

end PartSieveBoxSum

section PartSieveDegree

open Finset Dyadic2k.RI
open scoped Classical

namespace ChenTriangle

noncomputable section

theorem ColumnTest.mono {E : ℕ → ℂ} {D₁ D₂ D₃ A B : ℕ} {z z' err err' : ℝ}
    (h : ColumnTest E D₁ D₂ D₃ B z err) (hB : A ≤ B) (hz : z ≤ z') (hε : err ≤ err') :
    ColumnTest E D₁ D₂ D₃ A z' err' := by
  intro a b c ha hb hc hr
  have aux {D n : ℕ} (hn : n ∈ oddModuli D) :
      (n.divisors.card:ℝ)^A ≤ (n.divisors.card:ℝ)^B := by
    have hn₀ : n ≠ 0 := Nat.ne_zero_of_lt (mem_Icc.mp (mem_filter.mp hn).1).1
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n.divisors.card from
      card_pos.mpr ⟨1, by simp [hn₀]⟩)) hB
  exact (h a b c (fun n hn => (ha n hn).trans (aux hn))
    (fun n hn => (hb n hn).trans (aux hn)) (fun n hn => (hc n hn).trans (aux hn))
    (fun v hv w hw hne p hp hd => hz.trans (hr v hv w hw hne p hp hd))).trans hε

/-- A single admissible tuple determines capacities for a whole dyadic box.
The factor of two per coordinate allows any other prime in the same box. -/
def TupleCapacity {r : ℕ} (E : ℕ → ℂ) (U B : ℕ) (z err : ℝ) (x : Fin r → ℕ) : Prop :=
  ∃ (L R S : Finset (Fin r)) (D₁ D₂ D₃ : ℕ),
    L ∪ (R ∪ S) = univ ∧ Disjoint L (R ∪ S) ∧ Disjoint R S ∧
    U * 2^r * (∏ i ∈ L, x i) ≤ D₁ ∧ 2^r * (∏ i ∈ R, x i) ≤ D₂ ∧
    2^r * (∏ i ∈ S, x i) ≤ D₃ ∧ ColumnTest E D₁ D₂ D₃ B z err

/-- A family of additive rows fitting the ordinary Rosser frequency grid. -/
def RowMask {r : ℕ} (X : ℕ) (accept : (Fin r → ℕ) → Prop) : Prop :=
  ∃ (T : RosserRow r → ℕ) (v : RosserRow r → Fin r → ℕ → ℕ),
    (∀ j, T j + 1 < rosserGridModulus X r) ∧
    (∀ x : Fin r → ℕ, (∀ i, 0 < x i ∧ x i ≤ X) → ∀ j,
      (∑ i, v j i (x i)) + 1 < rosserGridModulus X r) ∧
    ∀ x : Fin r → ℕ, (∀ i, 0 < x i ∧ x i ≤ X) →
      (accept x ↔ ∀ j, (∑ i, v j i (x i)) ≤ T j)

def rowSum {r : ℕ} (P : Fin r → Finset ℕ) (U : ℕ) (accept : (Fin r → ℕ) → Prop)
    (seed : ArithmeticFunction ℂ) (E : ℕ → ℂ) : ℂ :=
  ∑ d ∈ oddModuli U, ∑ x ∈ Fintype.piFinset P,
    if accept x then seed d * E (d * ∏ i, x i) else 0

theorem ColumnTest.rows {E : ℕ → ℂ} {D₁ D₂ D₃ U r X : ℕ} {z err : ℝ}
    (h : ColumnTest E D₁ D₂ D₃ (r+1) z err) (herr : 0 ≤ err)
    (accept : (Fin r → ℕ) → Prop) (P : Fin r → Finset ℕ) (size : Fin r → ℕ)
    (seed : ArithmeticFunction ℂ) (L R S : Finset (Fin r))
    (hU : L ∪ (R ∪ S) = univ) (hLR : Disjoint L (R ∪ S)) (hRS : Disjoint R S)
    (hP : ∀ i p, p ∈ P i → p.Prime ∧ Odd p ∧ p ≤ size i ∧ z ≤ p ∧ p ≤ X)
    (hseed : ∀ n, ¬ (Odd n ∧ n ≤ U) → seed n = 0) (hbound : ∀ n, ‖seed n‖ ≤ 1)
    (hl : U * (∏ i ∈ L, size i) ≤ D₁) (hr : (∏ i ∈ R, size i) ≤ D₂)
    (hs : (∏ i ∈ S, size i) ≤ D₃) (hm : RowMask X accept) :
    ‖rowSum P U accept seed E‖ ≤
      (3+2*Real.log (rosserGridModulus X r))^Fintype.card (RosserRow r) * err := by
  obtain ⟨T,v,hT,hv,he⟩ := hm
  have hpp (x : Fin r → ℕ) (hx : x ∈ Fintype.piFinset P) (i : Fin r) :
      0 < x i ∧ x i ≤ X :=
    let e := hP _ _ (Fintype.mem_piFinset.mp hx i)
    ⟨e.1.pos,e.2.2.2.2⟩
  have ht := h.tuples herr P T v size seed L R S
    hU hLR hRS (fun i p hp =>
      let e := hP i p hp
      ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1⟩)
    hseed hbound hl hr hs hT (fun x hx => hv x (hpp x hx))
  refine le_trans (le_of_eq (congrArg norm ?_)) ht
  refine sum_congr rfl fun d _ => sum_congr rfl fun x hx => ?_
  simp only [he x (hpp x hx)]

private theorem bin_end_bound {r : ℕ} {P : Fin r → Finset ℕ} {j x : Fin r → ℕ}
    (hx : x ∈ Fintype.piFinset (fun i => primeBin (P i) (j i)))
    (hx₀ : ∀ i, 0 < x i) (L : Finset (Fin r)) :
    (∏ i ∈ L, binEnd (j i)) ≤ 2^r * ∏ i ∈ L, x i := by
  have hu (i : Fin r) : binEnd (j i) ≤ 2*x i := by
    have he : Nat.log 2 (x i) = j i := (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).2
    rw [binEnd,← he,pow_succ',Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
    exact Nat.pow_log_le_self 2 (hx₀ i).ne'
  refine (prod_le_prod (s := L) fun i _ => hu i).trans ?_
  rw [prod_mul_distrib,prod_const]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by simpa using card_le_univ L))

private theorem degree_partition {r X : ℕ} (P : Fin r → Finset ℕ) (U : ℕ) (accept : (Fin r → ℕ) → Prop)
    (seed : ArithmeticFunction ℂ) (E : ℕ → ℂ) (hp : ∀ i p, p ∈ P i → p ≤ X) :
    rowSum P U accept seed E =
      ∑ j ∈ Fintype.piFinset (fun _ : Fin r => range (Nat.log 2 X + 1)),
        rowSum (fun i => primeBin (P i) (j i)) U accept seed E := by
  let J := Fintype.piFinset (fun _ : Fin r => range (Nat.log 2 X+1))
  let tag := fun (x : Fin r → ℕ) i => Nat.log 2 (x i)
  have hm (x : Fin r → ℕ) (hx : x ∈ Fintype.piFinset P) : tag x ∈ J :=
    Fintype.mem_piFinset.mpr fun i => mem_range.mpr
      (Nat.lt_succ_of_le (Nat.log_mono_right (hp _ _ (Fintype.mem_piFinset.mp hx i))))
  have hf (j : Fin r → ℕ) : (Fintype.piFinset P).filter (fun x => tag x = j) =
      Fintype.piFinset (fun i => primeBin (P i) (j i)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨h,hj⟩ := mem_filter.mp hx
      exact Fintype.mem_piFinset.mpr fun i => mem_filter.mpr
        ⟨Fintype.mem_piFinset.mp h i,congrFun hj i⟩
    · intro hx
      have h := Fintype.mem_piFinset.mp hx
      exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => (mem_filter.mp (h i)).1,
        funext fun i => (mem_filter.mp (h i)).2⟩
  unfold rowSum
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_fiberwise_of_maps_to hm]
  exact sum_congr rfl fun j _ => by rw [hf j]

theorem row_degree_test {r X U B : ℕ} {E : ℕ → ℂ} {z err : ℝ}
    (accept : (Fin r → ℕ) → Prop) (P : Fin r → Finset ℕ) (seed : ArithmeticFunction ℂ)
    (hm : RowMask X accept) (herr : 0 ≤ err) (hB : r+1 ≤ B)
    (hP : ∀ i p, p ∈ P i → p.Prime ∧ Odd p ∧ z ≤ p ∧ p ≤ X)
    (hseed : ∀ n, ¬ (Odd n ∧ n ≤ U) → seed n = 0) (hbound : ∀ n, ‖seed n‖ ≤ 1)
    (hpack : ∀ x ∈ Fintype.piFinset P, accept x → TupleCapacity E U B z err x) :
    ‖rowSum P U accept seed E‖ ≤ rosserExpansionCost X r * err := by
  let J := Fintype.piFinset (fun _ : Fin r => range (Nat.log 2 X+1))
  let F := (3+2*Real.log (rosserGridModulus X r))^Fintype.card (RosserRow r)
  have hF : 0 ≤ F := by
    have := Real.log_natCast_nonneg (rosserGridModulus X r)
    unfold F
    positivity
  rw [degree_partition P U accept seed E (fun i p h => (hP i p h).2.2.2)]
  refine (norm_sum_le _ _).trans ?_
  have piece (j : Fin r → ℕ) :
      ‖rowSum (fun i => primeBin (P i) (j i)) U accept seed E‖ ≤ F * err := by
    let Q (i : Fin r) := primeBin (P i) (j i)
    by_cases hv : ∃ x ∈ Fintype.piFinset Q, accept x
    · obtain ⟨x,hx,hcut⟩ := hv
      have hxp : x ∈ Fintype.piFinset P := Fintype.mem_piFinset.mpr fun i =>
        (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1
      obtain ⟨L,R,S,D₁,D₂,D₃,hU,hLR,hRS,hl,hr,hs,h⟩ := hpack x hxp hcut
      have hsize := bin_end_bound (P:=P) (j:=j) hx
        (fun i => (hP _ _ (Fintype.mem_piFinset.mp hxp i)).1.pos)
      refine (h.mono hB le_rfl le_rfl).rows herr accept Q (fun i => binEnd (j i))
        seed L R S hU hLR hRS ?_ hseed hbound ?_ ((hsize _).trans hr) ((hsize _).trans hs) hm
      · intro i p hp
        have e := hP i p (mem_filter.mp hp).1
        have hj : Nat.log 2 p = j i := (mem_filter.mp hp).2
        exact ⟨e.1,e.2.1,by rw [binEnd,← hj]; exact (Nat.lt_pow_succ_log_self (by decide) p).le,e.2.2⟩
      · rw [mul_assoc] at hl
        exact (Nat.mul_le_mul_left U (hsize L)).trans hl
    · have hzero : rowSum Q U accept seed E = 0 := by
        exact sum_eq_zero fun d _ => sum_eq_zero fun x hx =>
          ite_eq_right (fun he => hv ⟨x,hx,he⟩)
      change ‖rowSum Q U accept seed E‖ ≤ _
      rw [hzero,norm_zero]
      exact mul_nonneg hF herr
  refine le_trans (sum_le_sum (s:=J) fun j _ => piece j) ?_
  have hj : J.card = (Nat.log 2 X+1)^r := by simp [J,Fintype.card_piFinset]
  rw [sum_const,nsmul_eq_mul,hj,Nat.cast_pow,rosserExpansionCost]
  change _ ≤ _ * (4*F) * err
  rw [← mul_assoc]
  gcongr
  exact le_mul_of_one_le_left hF (by norm_num)

def degreeSum {r : ℕ} (P : Fin r → Finset ℕ) (U D : ℕ) (b : Bool)
    (seed : ArithmeticFunction ℂ) (E : ℕ → ℂ) : ℂ :=
  ∑ d ∈ oddModuli U, ∑ x ∈ Fintype.piFinset P,
    if tupleRosserCut D b x then seed d * E (d * ∏ i, x i) else 0

theorem rosser_degree_test {r X D U B : ℕ} {E : ℕ → ℂ} {z err : ℝ}
    (b : Bool) (P : Fin r → Finset ℕ) (seed : ArithmeticFunction ℂ)
    (hD : 2 ≤ D) (hX : D ≤ X) (herr : 0 ≤ err) (hB : r+1 ≤ B)
    (hP : ∀ i p, p ∈ P i → p.Prime ∧ Odd p ∧ z ≤ p ∧ p ≤ X)
    (hseed : ∀ n, ¬ (Odd n ∧ n ≤ U) → seed n = 0) (hbound : ∀ n, ‖seed n‖ ≤ 1)
    (hpack : ∀ x ∈ Fintype.piFinset P, tupleRosserCut D b x → TupleCapacity E U B z err x) :
    ‖degreeSum P U D b seed E‖ ≤ rosserExpansionCost X r * err := by
  have hgrid := rosser_grid_size (r:=r) (by omega : 1 < X) hD hX b
  let M := rosserGridScale X r
  have hsize : (r+4)*D ≤ M := Nat.mul_le_mul_left _ (hX.trans (Nat.le_succ _))
  have hm : RowMask (r:=r) X (tupleRosserCut D b) :=
    ⟨rowCutoff X D M,rowCoordinate X M b,hgrid.1,hgrid.2,
      fun x hx => rosser_rows_iff (by omega) hD hsize b x hx⟩
  exact row_degree_test (tupleRosserCut D b) P seed hm herr hB hP hseed hbound hpack

end

end ChenTriangle

end PartSieveDegree

section PartSievePath

open Finset Dyadic2k.RI
open scoped Classical

namespace ChenTriangle

noncomputable section

/-- A descending path with one optional global level per initial product.
A missing level imposes no guard on that initial product. -/
def PathCut {r : ℕ} (D : Fin r → Option ℕ) (x : Fin r → ℕ) : Prop :=
  StrictAnti x ∧ ∀ i n, D i = some n → (∏ j ∈ Iic i, x j) * x i^2 < n

namespace PathCut

private def active (k : ℕ) : Bool := decide (¬ Even (k+1))

private def cap {r : ℕ} (X : ℕ) (D : Fin r → Option ℕ) : RosserRow r → ℕ
  | .inl _ => 0
  | .inr (.inl i) => match D i with
    | none => 0
    | some n => ⌊(rosserGridScale X r : ℝ)*Real.log n⌋₊
  | .inr (.inr _) => X-1

private def coord {r : ℕ} (X : ℕ) (D : Fin r → Option ℕ) :
    RosserRow r → Fin r → ℕ → ℕ
  | .inl _ => fun _ _ => 0
  | .inr (.inl i) => match D i with
    | none => fun _ _ => 0
    | some _ => rowCoordinate X (rosserGridScale X r) (active i.val) (.inr (.inl i))
  | .inr (.inr ij) => rowCoordinate X (rosserGridScale X r) true (.inr (.inr ij))

private theorem active_eq {r : ℕ} (X : ℕ) (D : Fin r → Option ℕ)
    {i : Fin r} {n : ℕ} (hd : D i = some n) (j : Fin r) (p : ℕ) :
    coord X D (.inr (.inl i)) j p =
      (if j ≤ i then integerLog (rosserGridScale X r) p else 0) +
      (if j = i then 2*integerLog (rosserGridScale X r) p else 0) := by
  by_cases h : Even (i.val+1) <;> simp [coord,hd,rowCoordinate,active,h]

private theorem active_iff {r X : ℕ} {D : Fin r → Option ℕ} {x : Fin r → ℕ}
    {i : Fin r} {n : ℕ} (hd : D i = some n) (hn : 2 ≤ n) (hn' : n ≤ X)
    (hx : ∀ i, 0 < x i ∧ x i ≤ X) :
    (∑ j, coord X D (.inr (.inl i)) j (x j)) ≤ cap X D (.inr (.inl i)) ↔
      (∏ j ∈ Iic i, x j) * x i^2 < n := by
  have hs : (r+4)*n ≤ rosserGridScale X r := Nat.mul_le_mul_left _ (hn'.trans (Nat.le_succ _))
  have hI : univ.filter (fun j : Fin r => j ≤ i) = Iic i := by ext; simp
  rw [integer_log_rosser_cut i x (fun j => (hx j).1) hn hs]
  simp only [active_eq X D hd,cap,hd,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,
    ←sum_filter,hI]

private theorem pair_iff {r X : ℕ} {D : Fin r → Option ℕ} {x : Fin r → ℕ}
    (hX : 1 < X) (hx : ∀ i, 0 < x i ∧ x i ≤ X) (i j : Fin r) :
    (∑ k, coord X D (.inr (.inr (i,j))) k (x k)) ≤ cap X D (.inr (.inr (i,j))) ↔
      (i < j → x j < x i) := by
  by_cases hij : i < j
  · simp only [coord,cap,rowCoordinate,ite_eq_left hij,sum_add_distrib,
      sum_ite_eq',mem_univ,ite_true,imp_iff_right hij]
    have hi := hx i
    omega
  · simp [coord,cap,rowCoordinate,hij]

theorem mask {r X : ℕ} {D : Fin r → Option ℕ}
    (hX : 1 < X) (hD : ∀ i n, D i = some n → 2 ≤ n ∧ n ≤ X) :
    RowMask X (PathCut D) := by
  have hgrid (n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ X) (b : Bool) :=
    rosser_grid_size (r:=r) hX hn hn' b
  have hpos : 1 < rosserGridModulus X r := by unfold rosserGridModulus; omega
  refine ⟨cap X D,coord X D,?_,?_,?_⟩
  · rintro (j|i|⟨i,j⟩)
    · exact hpos
    · cases hd : D i with
      | none => simpa only [cap,hd,zero_add] using hpos
      | some n =>
        have hh := hD i n hd
        simpa only [cap,hd,rowCutoff] using
          (hgrid n hh.1 hh.2 true).1 (.inr (.inl i))
    · exact (hgrid 2 le_rfl hX true).1 (.inr (.inr (i,j)))
  · intro x hx
    rintro (j|i|⟨i,j⟩)
    · simpa only [coord,sum_const_zero,zero_add] using hpos
    · cases hd : D i with
      | none => simpa only [coord,hd,sum_const_zero,zero_add] using hpos
      | some n =>
        have hh := hD i n hd
        simpa only [coord,hd] using
          (hgrid n hh.1 hh.2 (active i.val)).2 x hx (.inr (.inl i))
    · exact (hgrid 2 le_rfl hX true).2 x hx (.inr (.inr (i,j)))
  · intro x hx
    constructor
    · rintro ⟨ho,ht⟩ (j|i|⟨i,j⟩)
      · simp [coord,cap]
      · cases hd : D i with
        | none => simp [coord,cap,hd]
        | some n =>
          have hh := hD i n hd
          exact (active_iff hd hh.1 hh.2 hx).mpr (ht i n hd)
      · exact (pair_iff hX hx i j).mpr (fun hij => ho hij)
    · intro h
      constructor
      · intro i j hij
        exact (pair_iff (D:=D) hX hx i j).mp (h _) hij
      · intro i n hd
        have hh := hD i n hd
        exact (active_iff hd hh.1 hh.2 hx).mp (h _)

end PathCut

theorem path_degree_test {r X U B : ℕ} {E : ℕ → ℂ} {z err : ℝ}
    (D : Fin r → Option ℕ) (P : Fin r → Finset ℕ) (seed : ArithmeticFunction ℂ)
    (hX : 1 < X) (hD : ∀ i n, D i = some n → 2 ≤ n ∧ n ≤ X)
    (herr : 0 ≤ err) (hB : r+1 ≤ B)
    (hP : ∀ i p, p ∈ P i → p.Prime ∧ Odd p ∧ z ≤ p ∧ p ≤ X)
    (hseed : ∀ n, ¬ (Odd n ∧ n ≤ U) → seed n = 0) (hbound : ∀ n, ‖seed n‖ ≤ 1)
    (hpack : ∀ x ∈ Fintype.piFinset P, PathCut D x → TupleCapacity E U B z err x) :
    ‖rowSum P U (PathCut D) seed E‖ ≤ rosserExpansionCost X r * err :=
  row_degree_test (PathCut D) P seed (PathCut.mask hX hD) herr hB hP hseed hbound hpack

end

end ChenTriangle

end PartSievePath
