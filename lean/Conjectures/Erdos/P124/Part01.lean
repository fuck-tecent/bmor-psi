import Mathlib
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
def Erdos124.sumsOfDistinctPowers (d k : ℕ) : Set ℕ :=
  {n | ∃ s : Finset ℕ, (∀ i ∈ s, k ≤ i) ∧ ∑ i ∈ s, d ^ i = n}

section EPFAPI
open Finset
open scoped Classical

def epfPlaces (B : Finset ℕ) (i u : ℕ) : Finset (ℕ × ℕ) :=
  (B ×ˢ range (u+1)).filter fun t => 2^i ≤ t.1^t.2 ∧ t.1^t.2 < 2^u

abbrev epfWord (E : Finset (ℕ × ℕ)) := (t : E) → Fin t.1.1

def epfValue {E : Finset (ℕ × ℕ)} (w : epfWord E) : ℕ :=
  ∑ t : E, (w t : ℕ) * t.1.1^t.1.2

noncomputable def epfProb (p : ℕ → ℕ → ℝ) {E : Finset (ℕ × ℕ)} (w : epfWord E) : ℝ :=
  ∏ t : E, p t.1.1 (w t)

def epfProfile (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (i : ℕ) (f : ℤ → ℝ) : Prop :=
  (∀ n, 0 ≤ f n) ∧ f 0 = 0 ∧ (∃ n, 0 < f n) ∧
  (∀ q : ℝ, 1 < q → ∃ C : ℝ, ∀ (m : ℕ) (s : ℤ), s.natAbs < 2^m → f s ≤ C * q^m) ∧
  ∀ u ≥ i, ∃ g : ℤ → ℝ, (∀ n, 0 ≤ g n) ∧
    ∀ n, f n = ∑ w : epfWord (epfPlaces B i u), epfProb p w * g (n - epfValue w)

structure epfModel (B : Finset ℕ) (p : ℕ → ℕ → ℝ) : Prop where
  radix : ∀ b ∈ B, 2 ≤ b
  independent : ∀ b ∈ B, ∀ d ∈ B, b ≠ d → ∀ i j : ℕ, 0 < i → 0 < j → b^i ≠ d^j
  gcd : B.gcd id = 1
  nonneg : ∀ b ∈ B, ∀ x, 0 ≤ p b x
  mass : ∀ b ∈ B, ∑ x ∈ range b, p b x = 1
  left : ∀ b ∈ B, 0 < p b 0
  next : ∀ b ∈ B, 0 < p b 1

noncomputable def epfRay (b : ℕ) (p : ℕ → ℝ) (x : ℝ) : ℂ :=
  ∑ j ∈ range b, (p j : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * j * x))

noncomputable def epfFloor (b : ℕ) (p : ℕ → ℝ) (τ x : ℝ) : ℝ :=
  max τ ‖epfRay b p x‖

def epfRate (b : ℕ) (w : ℝ → ℝ) (ζ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∃ Z : ℕ → ℝ,
    (∀ a < b^n, 0 ≤ Z a ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      ∏ k ∈ range n, w ((a+x)/(b:ℝ)^n * (b:ℝ)^k) ≤ Z a) ∧
    ∑ a ∈ range (b^n), Z a ≤ (b:ℝ)^((ζ+ε)*n)

def epfStrict (B : Finset ℕ) (p : ℕ → ℕ → ℝ) : Prop :=
  ∃ (τ : ℝ) (κ : ℕ → ℝ), 0 < τ ∧ τ < 1 ∧ 1 < ∑ b ∈ B, κ b ∧
    ∀ b ∈ B, 0 < κ b ∧ κ b ≤ 1 ∧ epfRate b (epfFloor b (p b) τ) (1-κ b)

noncomputable def epfCos (x : ℝ) := Real.cos (2 * Real.pi * x)
noncomputable def epfVM (b : ℕ) (x : ℝ) :=
  if b = 81 then ∏ i ∈ range 4, ((50+31 * epfCos ((3:ℝ)^i*x))/81)
  else (50+31 * epfCos x)/81
noncomputable def epfVA (b : ℕ) (x : ℝ) :=
  if b = 4 then (100+39 * epfCos x)/139 else 1

end EPFAPI

section EPFCert
open Finset
open scoped Classical

noncomputable def epfSel (b : ℕ) (u v w z : ℝ) :=
  if b = 81 then u else if b = 4 then v else if b = 6 then w else z

noncomputable def epfAtom (b : ℕ) := epfSel b 0.601 0.499 0.386 0.356
noncomputable def epfBeta (b : ℕ) := epfSel b 0.43912 0.34799 0.26924 0.24791
noncomputable def epfBetaA (b : ℕ) : ℝ := if b = 4 then 0.23753 else 0
noncomputable def epfTwelve (b : ℕ) := epfSel b 0.99982 0.98083 0.83000 0.76521
noncomputable def epfMasked (b : ℕ) := epfSel b 0.99992 0.98867 0.85914 0.79391
noncomputable def epfLow (b : ℕ) := epfSel b 0.423125 0.35228 0.268805 0.243885
noncomputable def epfLowA (b : ℕ) := epfSel b 0.43833 0.35615 0.27773 0.25223
noncomputable def epfHigh (b : ℕ) := epfSel b 0.99555 0.91747 0.92313 0.92292
def epfOrder (b : ℕ) : ℕ := if b = 6 then 18 else if b = 7 then 24 else 8
noncomputable def epfLowWt (F V : ℝ → ℝ) (x : ℝ) :=
  ((F x)^24 / V x) ^ ((1:ℝ)/21)

structure epfTriple (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (d : ℕ) (τ : ℝ) : Prop where
  last : d = 6 ∨ d = 7
  radices : B = {81,4,d}
  floor_pos : 0 < τ
  floor_lt : τ < 1
  atom : ∀ b ∈ B, ∀ i < b, p b i ≤ (b:ℝ)^(-epfAtom b)
  main : ∀ b ∈ B, epfRate b (epfLowWt (epfFloor b (p b) τ) (epfVM b)) (1-epfLow b)
  aux : ∀ b ∈ B, epfRate b (epfLowWt (epfFloor b (p b) τ) (epfVA b)) (1-epfLowA b)
  high : ∀ b ∈ B, epfRate b (fun x => epfFloor b (p b) τ x ^ epfOrder b) (1-epfHigh b)
  small : epfRate 81 (fun x => epfFloor 81 (p 81) τ x ^ 6) 0.024
  twelve : ∀ b ∈ B, epfRate b (fun x => ‖epfRay b (p b) x‖ ^ 12) (1-epfTwelve b)
  twelve4 : epfRate 4 (fun x => epfFloor 4 (p 4) τ x ^ 12) (1-epfTwelve 4)
  ordinary : ∀ b ∈ B,
    epfRate b (fun x => ‖epfRay b (p b) x‖ ^ 12 * epfVM b x) (1-epfMasked b)
  auxiliary : epfRate 4 (fun x => ‖epfRay 4 (p 4) x‖ ^ 12 * epfVA 4 x) (1-0.98663)
  dominated : d = 6 → ∀ b ∈ B, ∀ x : ℝ,
    epfFloor b (p b) τ x ^ 2 ≤ (if b = 81 then 3 else 1) * epfVM b x

end EPFCert

section
open Finset AddChar ZMod
open scoped Classical
variable {M : ℕ} [NeZero M]

lemma epf_char_orthog (x y : ZMod M) :
    ∑ k, stdAddChar (k*(x-y)) = if x=y then (M : ℂ) else 0 := by
  rw [sum_mulShift _ (isPrimitive_stdAddChar M)]
  simp only [sub_eq_zero,ZMod.card]
  split <;> simp

noncomputable def epfUnit (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))

lemma epf_unit_abs (x : ℝ) : ‖epfUnit x‖ = 1 := by
  simp [epfUnit,Complex.norm_exp]

lemma epf_unit_zero : epfUnit 0 = 1 := by simp [epfUnit]

lemma epf_unit_add (x y : ℝ) : epfUnit (x+y) = epfUnit x * epfUnit y := by
  simp only [epfUnit,mul_add,Complex.ofReal_add,Complex.exp_add]

lemma epf_unit_int (z : ℤ) : epfUnit z = 1 := by
  rw [epfUnit,← Complex.exp_int_mul_two_pi_mul_I z]
  congr 1
  push_cast
  ring

lemma epf_unit_mod (x : ℝ) (z : ℤ) : epfUnit (x-z) = epfUnit x := by
  rw [sub_eq_add_neg,← Int.cast_neg,epf_unit_add,epf_unit_int,mul_one]

lemma epf_ray_sum (b : ℕ) (p : ℕ → ℝ) (x : ℝ) :
    epfRay b p x = ∑ k ∈ range b, (p k : ℂ) * epfUnit (k*x) := by
  simp only [epfRay,epfUnit,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ofNat,
    mul_assoc]

lemma epf_ray_period (b : ℕ) (p : ℕ → ℝ) (x : ℝ) (z : ℤ) :
    epfRay b p (x-z) = epfRay b p x := by
  rw [epf_ray_sum,epf_ray_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sub,← Int.cast_natCast i,← Int.cast_mul,epf_unit_mod]

lemma epg_unit_grid (z : ℤ) (k : ZMod M) :
    epfUnit (z*((k.val:ℝ)/M)) = stdAddChar ((z:ZMod M)*k) := by
  rw [show (z:ZMod M)*k = ↑(z*k.val:ℤ) by rw [Int.cast_mul,Int.cast_natCast,natCast_zmod_val],
    stdAddChar_coe,epfUnit]
  congr 1
  push_cast
  ring

lemma epg_zmod_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    ∑ k : ZMod M, f k.val = ∑ i ∈ range M, f i := by
  rw [← Fin.sum_univ_eq_sum_range]
  symm
  apply Fintype.sum_equiv (ZMod.finEquiv M).toEquiv
  intro i
  cases M with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

def epgMultiplicity (aux : Bool) (b : ℕ) :=
  if aux then (if b = 4 then 1 else 0) else (if b = 81 then 4 else 1)

abbrev epgMaskDigit (aux : Bool) (b : ℕ) := Fin (epgMultiplicity aux b) → Fin 3

def epgMaskValue {aux : Bool} {b : ℕ} (z : epgMaskDigit aux b) : ℤ :=
  ∑ j, (3:ℤ)^j.val * ((z j).val-1:ℤ)

noncomputable def epgMaskAtom (aux : Bool) (z : Fin 3) : ℝ :=
  if aux then (if z.val = 1 then 100/139 else 39/278)
  else (if z.val = 1 then 50/81 else 31/162)

noncomputable def epgMaskProb {aux : Bool} {b : ℕ} (z : epgMaskDigit aux b) : ℝ :=
  ∏ j, epgMaskAtom aux (z j)

end

section EPGMaskCore
open Finset
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L : ℕ} {τ x y δ ε : ℝ} {aux : Bool}

noncomputable def epgMask (aux : Bool) : ℕ → ℝ → ℝ := if aux then epfVA else epfVM

noncomputable def epgSingle (aux : Bool) (x : ℝ) : ℝ :=
  if aux then (100+39*epfCos x)/139 else (50+31*epfCos x)/81

lemma epg_mask_prod (aux : Bool) (b : ℕ) (x : ℝ) :
    epgMask aux b x =
      ∏ j : Fin (epgMultiplicity aux b), epgSingle aux ((3:ℝ)^j.val*x) := by
  rw [Fin.prod_univ_eq_prod_range (fun j => epgSingle aux ((3:ℝ)^j*x))]
  cases aux
  · by_cases h : b = 81 <;> simp [epgMask,epfVM,epgSingle,epgMultiplicity,h]
  · by_cases h : b = 4 <;> simp [epgMask,epfVA,epgSingle,epgMultiplicity,h]

lemma epg_single_range (aux : Bool) (x : ℝ) :
    1/5 ≤ epgSingle aux x ∧ epgSingle aux x ≤ 1 := by
  have hh : -1 ≤ epfCos x ∧ epfCos x ≤ 1 := abs_le.mp (Real.abs_cos_le_one _)
  unfold epgSingle
  split <;> constructor <;> linarith only [hh]

lemma epg_single_pos (aux : Bool) (x : ℝ) : 0 < epgSingle aux x :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/5) (epg_single_range aux x).1

lemma epg_mask_pos (aux : Bool) (b : ℕ) (x : ℝ) : 0 < epgMask aux b x := by
  rw [epg_mask_prod]
  exact prod_pos fun _ _ => epg_single_pos _ _

lemma epg_mask_le (aux : Bool) (b : ℕ) (x : ℝ) : epgMask aux b x ≤ 1 := by
  rw [epg_mask_prod]
  exact prod_le_one₀ (fun _ _ => (epg_single_pos _ _).le) fun _ _ => (epg_single_range _ _).2

lemma epg_single_wave (aux : Bool) (x : ℝ) :
    (epgSingle aux x:ℂ) = ∑ z : Fin 3, (epgMaskAtom aux z:ℂ) *
      epfUnit (((z.val:ℝ)-1)*x) := by
  have hh : (epfCos x : ℂ) = (epfUnit x + epfUnit (-x)) / 2 := by
    rw [epfCos,Complex.ofReal_cos,Complex.cos,epfUnit,epfUnit]
    push_cast
    rw [show (2:ℂ) * ↑Real.pi * ↑x * Complex.I = Complex.I * (2 * ↑Real.pi * ↑x) by ring,
      show -((2:ℂ) * ↑Real.pi * ↑x)*Complex.I = Complex.I * (2 * ↑Real.pi * -↑x) by ring]
  cases aux <;>
    norm_num [Fin.sum_univ_succ,epgMaskAtom,epgSingle,epf_unit_zero,hh] <;> ring

lemma epg_unit_sum {α : Type*} [Fintype α] (f : α → ℝ) :
    epfUnit (∑ i, f i) = ∏ i, epfUnit (f i) := by
  simp only [epfUnit,mul_sum,Complex.ofReal_sum,Complex.exp_sum]

lemma epg_mask_wave (aux : Bool) (b : ℕ) (x : ℝ) :
    (epgMask aux b x:ℂ) = ∑ z : epgMaskDigit aux b, (epgMaskProb z:ℂ) *
      epfUnit ((epgMaskValue z:ℝ)*x) := by
  rw [epg_mask_prod,Complex.ofReal_prod]
  simp only [epg_single_wave]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro z _
  rw [epgMaskProb,Complex.ofReal_prod,epgMaskValue,Int.cast_sum,sum_mul,epg_unit_sum,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  push_cast
  ring_nf

lemma epg_mask_period (aux : Bool) (b : ℕ) (x : ℝ) (k : ℤ) :
    epgMask aux b (x-k) = epgMask aux b x := by
  rw [← Complex.ofReal_inj,epg_mask_wave,epg_mask_wave]
  apply sum_congr rfl
  intro z _
  rw [mul_sub,← Int.cast_mul,epf_unit_mod]

end EPGMaskCore

section EPGPressureAPI
open Finset
open scoped Classical

def epgSharp (b : ℕ) (F : ℝ → ℝ) (K : ℝ) : Prop :=
  ∃ κ τ : ℝ, K < κ ∧ 0 < τ ∧ τ < 1 ∧
    epfRate b (fun x => max τ (F x)) (1-κ)

noncomputable def epgFair (x : ℝ) := |Real.cos (Real.pi*x)|

noncomputable def epgFairRate (b : ℕ) :=
  Real.log (if 8 ≤ b then (78:ℝ)/50 else 77/50) / Real.log b

noncomputable def epgPairRate (b : ℕ) : ℝ := if b=2 then 3/5 else 2/3

noncomputable def epgRepeated (b k : ℕ) (x : ℝ) :=
  if k=0 then (1:ℝ) else if k=1 then epgFair x else
    |1-epgPairRate b+epgPairRate b*Real.cos (2*Real.pi*x)| * epgFair x^(k-2)

noncomputable def epgNine (x : ℝ) :=
  |(20*Real.cos (5*Real.pi*x)+34*Real.cos (3*Real.pi*x)+46*Real.cos (Real.pi*x))/100|

noncomputable def epgPattern (b : ℕ) (E : Finset ℕ) (P : ℕ) (x : ℝ) :=
  if b=3 ∧ E={1,2} then epgNine x else
    ∏ j ∈ range P, epgRepeated b (E.filter (fun e => e ∣ j)).card ((b:ℝ)^j*x)

def epgSelected : Finset (ℕ × Finset ℕ × ℕ × ℕ) :=
  {(2,{2},2,3341),
   (2,{2,3},6,5347),
   (2,{2,4},4,4298),
   (2,{2,5},10,4500),
   (2,{2,6},6,3900),
   (2,{2,7},14,4160),
   (2,{2,8},8,3740),
   (2,{2,3,4},12,6086),
   (2,{2,3,5},30,6300),
   (2,{2,3,6},6,5900),
   (2,{2,3,6,7},42,6500),
   (2,{2,3,6,8},24,6150),
   (2,{2,4,5},20,5340),
   (2,{2,4,6},12,4840),
   (2,{2,4,7},28,5040),
   (2,{3,4},12,3660),
   (2,{3,5},15,3440),
   (2,{4,5},20,2880),
   (3,{1},1,3941),
   (3,{1,2},2,6130),
   (3,{1,3},3,5050),
   (3,{1,4},4,4760),
   (3,{1,5},5,4590),
   (3,{1,2,3},6,6730),
   (5,{1},1,2761),
   (5,{1,2},2,3610),
   (6,{1},1,2545),
   (6,{1,2},2,3300),
   (5,{1,3},3,3020),
   (5,{1,4},4,2920)}

def epgTernaryMass (i : ℕ) : ℕ :=
  if i=0 ∨ i=40 then 1083 else if i=1 ∨ i=39 then 1002 else
  if i=3 ∨ i=37 then 975 else if i=4 ∨ i=36 then 1136 else
  if i=9 ∨ i=31 then 961 else if i=10 ∨ i=30 then 698 else
  if i=12 ∨ i=28 then 1095 else if i=13 ∨ i=27 then 1050 else 0

noncomputable def epgTripleDigit (b i : ℕ) : ℝ :=
  if b=81 then (epgTernaryMass i:ℝ)/16000 else if i<2 then 1/2 else 0

end EPGPressureAPI

section EPGPressureGroup
open Finset
open scoped Classical
variable {b n t : ℕ} {F G : ℝ → ℝ} {a s v K : ℝ}

lemma epg_pattern_nn (b : ℕ) (E : Finset ℕ) (P : ℕ) (x : ℝ) :
    0 ≤ epgPattern b E P x := by
  unfold epgPattern
  split
  · exact abs_nonneg _
  refine prod_nonneg ?_
  intro j _
  unfold epgRepeated epgFair
  split_ifs <;> positivity

lemma epg_product_group (F : ℝ → ℝ) (b t n : ℕ) (x : ℝ) :
    (∏ j ∈ range n, ∏ i ∈ range t, F ((b:ℝ)^i*(x*(↑(b^t:ℕ):ℝ)^j))) =
      ∏ k ∈ range (t*n), F (x*(b:ℝ)^k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,ih,Nat.mul_succ,prod_range_add]
    refine congrArg (_*·) (prod_congr rfl ?_)
    intro i _
    rw [Nat.cast_pow,pow_add,pow_mul]
    exact congrArg F (by ring)

lemma epg_rate_group (h : epfRate b F K) (ht : 0 < t)
    (hg : ∀ x, 0 ≤ G x) (hG : ∀ x, G x ≤ ∏ i ∈ range t, F ((b:ℝ)^i*x)) :
    epfRate (b^t) G K := by
  intro ε he
  obtain ⟨N,hN⟩ := h ε he
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨Z,hZ,hz⟩ := hN (t*n) (hn.trans (Nat.le_mul_of_pos_left n ht))
  refine ⟨Z,?_,?_⟩
  · intro j hj
    rw [← pow_mul] at hj
    refine ⟨(hZ j hj).1,?_⟩
    intro x hx hx'
    have hh := prod_le_prod₀ (s:=range n)
      (fun i _ => hg (((j:ℝ)+x)/(↑(b^t:ℕ):ℝ)^n*(↑(b^t:ℕ):ℝ)^i))
      (fun i _ => hG _)
    rw [epg_product_group,Nat.cast_pow,← pow_mul] at hh
    rw [Nat.cast_pow,← pow_mul]
    exact hh.trans ((hZ j hj).2 x hx hx')
  · rw [← pow_mul,Nat.cast_pow]
    refine hz.trans_eq ?_
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg (α:=ℝ) b)]
    push_cast
    exact congrArg ((b:ℝ)^·) (by ring)

lemma epg_sharp_group (h : epgSharp b F K) (ht : 0 < t) (hf : ∀ x, 0 ≤ F x)
    (hg : ∀ x, G x ≤ ∏ i ∈ range t, F ((b:ℝ)^i*x)) :
    epgSharp (b^t) G K := by
  obtain ⟨κ,τ,hκ,hτ,hτ',hr⟩ := h
  refine ⟨κ,τ^t,hκ,pow_pos hτ _,pow_lt_one₀ hτ.le hτ' ht.ne',?_⟩
  refine epg_rate_group hr ht
    (fun x => (pow_pos hτ t).le.trans (le_max_left _ _)) ?_
  intro x
  refine max_le ?_ ((hg x).trans (prod_le_prod₀ (fun _ _ => hf _) (fun _ _ => le_max_right _ _)))
  exact (le_of_eq (by simp : τ^t = ∏ _i ∈ range t, τ)).trans
    (prod_le_prod₀ (fun _ _ => hτ.le) (fun _ _ => le_max_left _ _))

end EPGPressureGroup

section EPGPressureStep
open Finset Filter Function
open scoped Classical
variable {b n t : ℕ} {F G h h' : ℝ → ℝ} {a s v K x : ℝ}

noncomputable def epgTr (b : ℕ) (F h : ℝ → ℝ) (x : ℝ) :=
  ∑ i ∈ range b, F ((i+x)/b) * h ((i+x)/b)

noncomputable def epgDilation (b : ℕ) (F : ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  ∏ j ∈ range n, F ((b:ℝ)^j*x)

structure epgPeriodic (F : ℝ → ℝ) : Prop where
  continuous : Continuous F
  period : Periodic F 1
  nonneg : ∀ x, 0 ≤ F x

def epgSuper (b : ℕ) (F : ℝ → ℝ) (q : ℝ) :=
  ∃ h : ℝ → ℝ, ∃ l u : ℝ, 0 < l ∧ 0 < u ∧
    ∀ x ∈ Set.Icc (0:ℝ) 1, l ≤ h x ∧ h x ≤ u ∧ epgTr b F h x ≤ q*h x

def epgPressure (b : ℕ) (F : ℝ → ℝ) (q : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ x ∈ Set.Icc (0:ℝ) 1,
    (epgTr b F)^[n] (fun _ => 1) x ≤ C*q^n

lemma epg_range_split (b t : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (t*b), f i = ∑ j ∈ range b, ∑ i ∈ range t, f (i*b+j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul,sum_range_add,ih,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => (sum_range_succ _ _).symm

lemma epg_branch_mem {i : ℕ} (hi : i ∈ range b) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ((i+x)/b:ℝ) ∈ Set.Icc (0:ℝ) 1 := by
  have hh : i+1 ≤ b := mem_range.mp hi
  have h : (i:ℝ)+1 ≤ b := by exact_mod_cast hh
  have hi : 0 < (b:ℝ) := by have := Nat.cast_nonneg (α:=ℝ) i; linarith
  exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hx.1) hi.le,
    (div_le_one hi).mpr ((add_le_add_right hx.2 _).trans h)⟩

lemma epg_tr_mono (hf : ∀ x, 0 ≤ F x) (hh : ∀ x ∈ Set.Icc (0:ℝ) 1, h x ≤ h' x)
    (hx : x ∈ Set.Icc (0:ℝ) 1) :
    epgTr b F h x ≤ epgTr b F h' x :=
  sum_le_sum (fun _ hi => mul_le_mul_of_nonneg_left (hh _ (epg_branch_mem hi hx)) (hf _))

lemma epg_tr_const (b : ℕ) (F h : ℝ → ℝ) (a x : ℝ) :
    epgTr b F (fun y => a*h y) x = a*epgTr b F h x := by
  unfold epgTr
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma epg_tr_comp (ht : 0 < t) (hb : 0 < b) (F : ℝ → ℝ) (hg : Periodic G 1)
    (h : ℝ → ℝ) :
    epgTr (t*b) (fun x => F x*G (t*x)) h = epgTr b G (epgTr t F h) := by
  funext x
  rw [epgTr,epg_range_split,epgTr]
  refine sum_congr rfl ?_
  intro j _
  rw [epgTr,mul_sum]
  refine sum_congr rfl ?_
  intro i _
  have he : (((i*b+j:ℕ):ℝ)+x)/(↑(t*b:ℕ):ℝ) = (i+(j+x)/b)/t := by
    push_cast
    field_simp
    ring
  have hh : (t:ℝ)*((i+(j+x)/b)/t) = (j+x)/b+i*1 := by
    rw [mul_div_cancel₀ _ (by positivity : (t:ℝ) ≠ 0)]
    ring
  rw [he,hh,hg.nat_mul i]
  ring

lemma epg_tr_iter (hb : 0 < b) (hf : Periodic F 1) (h : ℝ → ℝ) (n : ℕ) :
    (epgTr b F)^[n] h = epgTr (b^n) (epgDilation b F n) h := by
  induction n with
  | zero => funext x; simp [epgTr,epgDilation]
  | succ n ih =>
    rw [iterate_succ_apply',ih,pow_succ,← epg_tr_comp (pow_pos hb n) hb _ hf]
    have he : epgDilation b F (n+1) =
        fun x => epgDilation b F n x*F ((↑(b^n:ℕ):ℝ)*x) := by
      funext x
      simp only [epgDilation,prod_range_succ,Nat.cast_pow]
    rw [he]

end EPGPressureStep

section EPGPressureSuper
open Finset Filter Function
open scoped Classical
variable {b n t : ℕ} {F G h h' : ℝ → ℝ} {a s v K q Q x : ℝ}

lemma epg_absorb_pow (hq : 0 < q) (h : q < Q) (C : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, C*q^n ≤ Q^n := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt C ((one_lt_div hq).mpr h)
  refine ⟨N,?_⟩
  intro n hn
  rw [← le_div_iff₀ (pow_pos hq n),← div_pow]
  exact hN.le.trans (pow_le_pow_right₀ ((one_lt_div hq).mpr h).le hn)

lemma epg_tr_pressure (hf : ∀ x, 0 ≤ F x) (hq : 0 < q) (h : epgSuper b F q) :
    epgPressure b F q := by
  obtain ⟨h,l,u,hl,hu,hh⟩ := h
  have he (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      (epgTr b F)^[n] (fun _ => 1) x ≤ (q^n/l)*h x := by
    induction n generalizing x with
    | zero =>
      rw [iterate_zero_apply,pow_zero,one_div,inv_mul_eq_div]
      exact (one_le_div hl).mpr (hh x hx).1
    | succ n ih =>
      rw [iterate_succ_apply']
      refine (epg_tr_mono hf (h':=fun y => q^n/l*h y) ih hx).trans ?_
      rw [epg_tr_const]
      exact (mul_le_mul_of_nonneg_left (hh x hx).2.2 (by positivity)).trans_eq
        (by rw [pow_succ]; ring)
  refine ⟨u/l,by positivity,?_⟩
  intro n x hx
  exact (he _ _ hx).trans ((mul_le_mul_of_nonneg_left (hh x hx).2.1 (by positivity)).trans_eq
    (by ring))

lemma epg_tr_nonneg (b : ℕ) (hf : ∀ x, 0 ≤ F x) (n : ℕ) (x : ℝ) :
    0 ≤ (epgTr b F)^[n] (fun _ => 1) x := by
  induction n generalizing x with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [iterate_succ_apply']
    exact sum_nonneg fun _ _ => mul_nonneg (hf _) (ih _)

noncomputable def epgGreen (b : ℕ) (F : ℝ → ℝ) (Q : ℝ) (n : ℕ) (x : ℝ) :=
  ∑ j ∈ range n, (epgTr b F)^[j] (fun _ => 1) x / Q^j

lemma epg_green_id (b : ℕ) (F : ℝ → ℝ) (hQ : 0 < Q) (n : ℕ) (x : ℝ) :
    epgTr b F (epgGreen b F Q n) x + Q =
      Q*(epgGreen b F Q n x + (epgTr b F)^[n] (fun _ => 1) x/Q^n) := by
  let f (j : ℕ) := (epgTr b F)^[j] (fun _ => 1) x / Q^j
  have hh : epgTr b F (epgGreen b F Q n) x = Q * ∑ j ∈ range n, f (j+1) := by
    unfold epgTr epgGreen
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    unfold f
    rw [iterate_succ_apply',epgTr,Finset.sum_div,mul_sum]
    exact sum_congr rfl fun _ _ => by rw [pow_succ]; field_simp
  have h0 : f 0=1 := by simp [f]
  rw [hh]
  change _ = Q * ((∑ j ∈ range n, f j)+f n)
  rw [← sum_range_succ,sum_range_succ' f n,h0,mul_add,mul_one]

lemma epg_tr_super (hf : ∀ x, 0 ≤ F x) (hq : 0 < q) (hQ : q < Q)
    (h : epgPressure b F q) : epgSuper b F Q := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨N,hN⟩ := epg_absorb_pow hq hQ C
  let n := N+1
  let U := ∑ j ∈ range n, C*q^j/Q^j
  have hp := hq.trans hQ
  have hU : 0 < U := sum_pos (fun i _ => by positivity) ⟨0,mem_range.mpr (by unfold n;omega)⟩
  refine ⟨epgGreen b F Q n,1,U,zero_lt_one,hU,?_⟩
  intro x hx
  refine ⟨?_,?_,?_⟩
  · have hh := single_le_sum (s:=range n)
      (f:=fun i => (epgTr b F)^[i] (fun _ => 1) x/Q^i)
      (fun i _ => div_nonneg (epg_tr_nonneg _ hf i x) (by positivity))
      (mem_range.mpr (show 0<n by unfold n; omega))
    simpa [epgGreen] using hh
  · exact sum_le_sum (fun i _ => div_le_div_of_nonneg_right (h i x hx) (by positivity))
  · have he := (div_le_one (pow_pos hp n)).mpr
      ((h n x hx).trans (hN n (Nat.le_succ N)))
    linarith only [mul_le_mul_of_nonneg_left he hp.le,epg_green_id b F hp n x]

lemma epg_super_shift (hb : 0 < b) (hQ : q < Q) (h : epgSuper b F q) :
    ∃ δ : ℝ, 0 < δ ∧ epgSuper b (fun x => F x+δ) Q := by
  obtain ⟨h,l,u,hl,hu,hh⟩ := h
  let δ := (Q-q)*l/(b*u)
  have he : 0 < δ := div_pos (mul_pos (sub_pos.mpr hQ) hl) (by positivity)
  refine ⟨δ,he,h,l,u,hl,hu,?_⟩
  intro x hx
  obtain ⟨h1,h2,h3⟩ := hh x hx
  refine ⟨h1,h2,?_⟩
  have hm : ∑ i ∈ range b, δ*h ((i+x)/b) ≤ (Q-q)*l := by
    refine (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
      (hh _ (epg_branch_mem hi hx)).2.1 he.le)).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    unfold δ
    field_simp
  simp only [epgTr,add_mul,sum_add_distrib] at h3 ⊢
  linarith only [hm,h3,mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hQ.le)]

end EPGPressureSuper

section EPGPressureCylinder
open Finset Filter Function
open scoped Classical
variable {b n m i : ℕ} {F G : ℝ → ℝ} {a s v K q Q x y t δ : ℝ}

lemma epg_uniform_positive (hF : epgPeriodic F) (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 1 ≤ C ∧
    (∀ x y : ℝ, 0 ≤ y-x → y-x < r → F y + δ/2 ≤ F x + δ) ∧
    (∀ x y : ℝ, F y + δ/2 ≤ C*(F x + δ)) := by
  obtain ⟨z,hz,hz'⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) hF.continuous.continuousOn
  obtain ⟨r,hr,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc (a:=(0:ℝ)) (b:=2) |>.uniformContinuousOn_of_continuous
      hF.continuous.continuousOn) (δ/2) (half_pos hd)
  let C := max 1 ((F z+δ/2)/δ)
  refine ⟨min 1 r,by positivity,C,le_max_left _ _,?_,?_⟩
  · intro x y hxy hxy'
    have h1 : x-⌊x⌋*1 ∈ Set.Icc (0:ℝ) 2 := by
      rw [mul_one,Int.self_sub_floor]
      exact ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le.trans (by norm_num)⟩
    have h2 : y-⌊x⌋*1 ∈ Set.Icc (0:ℝ) 2 := by
      have hh := Int.fract_lt_one x
      rw [← Int.self_sub_floor] at hh
      constructor <;> linarith only [h1.1,hh,hxy,lt_min_iff.mp hxy']
    have hh := h _ h2 _ h1 (by
      rw [Real.dist_eq,sub_sub_sub_cancel_right,abs_of_nonneg hxy]
      exact (lt_min_iff.mp hxy').2)
    rw [hF.period.sub_int_mul_eq,hF.period.sub_int_mul_eq,Real.dist_eq] at hh
    linarith only [(abs_lt.mp hh).2]
  intro x y
  have hh : F y ≤ F z := by
    rw [← hF.period.sub_int_mul_eq (x:=y) ⌊y⌋,mul_one,Int.self_sub_floor]
    exact hz' ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have hc : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hc' : (F z+δ/2)/δ ≤ C := le_max_right _ _
  exact (add_le_add_left hh _).trans (((div_le_iff₀ hd).mp hc').trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hF.nonneg x)) hc))

lemma epg_cylinder_shift (hb : 1 < b) (hi : i+m ≤ n)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (a : ℝ) :
    0 ≤ (a+x)/(b:ℝ)^n*(b:ℝ)^i - a/(b:ℝ)^n*(b:ℝ)^i ∧
    (a+x)/(b:ℝ)^n*(b:ℝ)^i - a/(b:ℝ)^n*(b:ℝ)^i ≤ ((b:ℝ)^m)⁻¹ := by
  have hp : (1:ℝ)<b := by exact_mod_cast hb
  rw [← sub_mul,← sub_div,add_sub_cancel_left]
  refine ⟨mul_nonneg (div_nonneg hx.1 (by positivity)) (by positivity),?_⟩
  rw [div_mul_eq_mul_div,← one_div,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,mul_assoc,← pow_add]
  exact (mul_le_of_le_one_left (by positivity) hx.2).trans (pow_le_pow_right₀ hp.le hi)

lemma epg_cylinder_compare (hb : 1 < b) (hF : epgPeriodic F) (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ n ≥ m, ∀ a : ℝ, ∀ x ∈ Set.Icc (0:ℝ) 1,
      (∏ i ∈ range n, (F ((a+x)/(b:ℝ)^n*(b:ℝ)^i)+δ/2)) ≤
        C * ∏ i ∈ range n, (F (a/(b:ℝ)^n*(b:ℝ)^i)+δ) := by
  obtain ⟨r,hr,A,hA,hsmall,hall⟩ := epg_uniform_positive hF hd
  have hp : (1:ℝ)<b := by exact_mod_cast hb
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt r⁻¹ hp
  have hmr := inv_lt_comm₀ (by positivity : 0 < (b:ℝ)^m) hr |>.mpr hm
  refine ⟨A^m,by positivity,m,?_⟩
  intro n hn a x hx
  let f (i : ℕ) := F ((a+x)/(b:ℝ)^n*(b:ℝ)^i)+δ/2
  let g (i : ℕ) := F (a/(b:ℝ)^n*(b:ℝ)^i)+δ
  have hf (i : ℕ) : 0 ≤ f i := add_nonneg (hF.nonneg _) (half_pos hd).le
  have hg (i : ℕ) : 0 ≤ g i := add_nonneg (hF.nonneg _) hd.le
  have h1 : ∏ i ∈ range (n-m), f i ≤ ∏ i ∈ range (n-m), g i := by
    refine prod_le_prod₀ (fun i _ => hf i) ?_
    intro i hi
    have hc := epg_cylinder_shift hb (n:=n) (m:=m) (i:=i)
      (by have := mem_range.mp hi; omega) hx a
    exact hsmall _ _ hc.1 (hc.2.trans_lt hmr)
  have h2 : ∏ i ∈ range m, f (n-m+i) ≤ A^m * ∏ i ∈ range m, g (n-m+i) := by
    refine (prod_le_prod₀ (fun i _ => hf (n-m+i))
      (s:=range m) (g:=fun i => A*g (n-m+i)) (fun _ _ => hall _ _)).trans_eq ?_
    rw [prod_mul_distrib,prod_const,card_range]
  change ∏ i ∈ range n, f i ≤ A^m * ∏ i ∈ range n, g i
  have hh (f : ℕ → ℝ) : ∏ i ∈ range n, f i =
      (∏ i ∈ range (n-m), f i) * ∏ i ∈ range m, f (n-m+i) := by
    simpa only [Nat.sub_add_cancel hn] using prod_range_add f (n-m) m
  rw [hh f,hh g,mul_left_comm]
  exact mul_le_mul h1 h2 (prod_nonneg fun _ _ => hf _) (prod_nonneg fun _ _ => hg _)

end EPGPressureCylinder

section EPGPressureRate
open Finset Filter Function
open scoped Classical
variable {b n m i : ℕ} {F G : ℝ → ℝ} {a s v K q Q x y t δ : ℝ}

lemma epg_sampled_sum (hb : 0 < b) (hF : Periodic F 1) (n : ℕ) :
    (∑ a ∈ range (b^n), ∏ i ∈ range n, F (a/(b:ℝ)^n*(b:ℝ)^i)) =
      (epgTr b F)^[n] (fun _ => 1) 0 := by
  rw [epg_tr_iter hb hF]
  simp only [epgTr,epgDilation,add_zero,Nat.cast_pow,one_mul,mul_comm]

lemma epg_perturbed_rate (hb : 1 < b) (hF : epgPeriodic F)
    (hd : 0 < δ) (hq : 0 < q) (hs : q ≤ (b:ℝ)^s)
    (h : epgPressure b (fun x => F x+δ) q)
    (hg : ∀ x, 0 ≤ G x ∧ G x ≤ F x+δ/2) : epfRate b G s := by
  obtain ⟨C,hC,m,hm⟩ := epg_cylinder_compare hb hF hd
  obtain ⟨U,hU,h⟩ := h
  have hp : (1:ℝ)<b := by exact_mod_cast hb
  intro ε he
  obtain ⟨N,hN⟩ := epg_absorb_pow hq (hs.trans_lt
    (Real.rpow_lt_rpow_of_exponent_lt hp (lt_add_of_pos_right s he))) (C*U)
  refine ⟨max m N,?_⟩
  intro n hn
  let Z (a : ℕ) := C*∏ i ∈ range n, (F (a/(b:ℝ)^n*(b:ℝ)^i)+δ)
  refine ⟨Z,?_,?_⟩
  · intro a _
    refine ⟨mul_nonneg hC (prod_nonneg fun _ _ => add_nonneg (hF.nonneg _) hd.le),?_⟩
    intro x hx hx'
    exact (prod_le_prod₀ (fun _ _ => (hg _).1) (fun _ _ => (hg _).2)).trans
      (hm n ((le_max_left _ _).trans hn) a x ⟨hx,hx'⟩)
  unfold Z
  have hP : Periodic (fun x => F x+δ) 1 := fun x => congrArg (·+δ) (hF.period x)
  rw [← mul_sum,epg_sampled_sum (Nat.zero_lt_of_lt hb) hP,
    Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (h n 0 ⟨le_rfl,zero_le_one⟩) hC).trans ?_
  rw [← mul_assoc]
  exact hN n ((le_max_right _ _).trans hn)

lemma epg_super_robust (hb : 1 < b) (hF : epgPeriodic F) (hq : 0 < q)
    (hs : q < (b:ℝ)^s) (h : epgSuper b F q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ G : ℝ → ℝ, (∀ x, 0 ≤ G x ∧ G x ≤ F x+δ) → epfRate b G s := by
  obtain ⟨δ,hd,hδ⟩ := epg_super_shift (Nat.zero_lt_of_lt hb) hs h
  exact ⟨δ/2,half_pos hd,fun _ => epg_perturbed_rate hb hF hd
    (hq.trans hs) le_rfl (epg_tr_pressure (fun _ => add_nonneg (hF.nonneg _) hd.le)
      (hq.trans hs) hδ)⟩

lemma epg_pressure_robust (hb : 1 < b) (hF : epgPeriodic F) (hq : 0 < q)
    (hs : q < (b:ℝ)^s) (h : epgPressure b F q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ G : ℝ → ℝ, (∀ x, 0 ≤ G x ∧ G x ≤ F x+δ) → epfRate b G s := by
  obtain ⟨Q,hQ,hQ'⟩ := exists_between hs
  exact epg_super_robust hb hF (hq.trans hQ) hQ' (epg_tr_super hF.nonneg hq hQ h)

lemma epg_super_sharp (hb : 1 < b) (hF : epgPeriodic F) (hq : 0 < q)
    (hs : q < (b:ℝ)^(1-K)) (h : epgSuper b F q) : epgSharp b F K := by
  have hp : (1:ℝ)<b := by exact_mod_cast hb
  have hl := Real.log_pos hp
  have hq' := Real.log_lt_log hq hs
  rw [Real.log_rpow (by positivity)] at hq'
  have he : K < 1-Real.log q/Real.log b := by
    rw [lt_sub_comm,div_lt_iff₀ hl]
    exact hq'
  obtain ⟨κ,hκ,hκ'⟩ := exists_between he
  have hr : q < (b:ℝ)^(1-κ) := by
    rw [Real.rpow_def_of_pos (by positivity : 0 < (b:ℝ)),← Real.log_lt_iff_lt_exp hq,
      mul_comm]
    rw [lt_sub_comm,div_lt_iff₀ hl] at hκ'
    exact hκ'
  obtain ⟨δ,hd,hδ⟩ := epg_super_robust hb hF hq hr h
  refine ⟨κ,min δ (1/2),hκ,by positivity,(min_le_right _ _).trans_lt (by norm_num),hδ _ ?_⟩
  intro x
  exact ⟨(hF.nonneg _).trans (le_max_right _ _),max_le
    ((min_le_left _ _).trans (le_add_of_nonneg_left (hF.nonneg _))) (le_add_of_nonneg_right hd.le)⟩

end EPGPressureRate

section EPGPressureSine
open Finset Filter Function Real
open scoped Classical
variable {b n m i : ℕ} {a s v K q Q x y t δ T c : ℝ}

lemma epg_sine_small (ht : 0 ≤ t) (h : t ≤ T) (hT : T ≤ 1) :
    t*(1-T^2/6-T^4/100) ≤ sin t := by
  have hh := (abs_le.mp (sin_bound (by rw [abs_of_nonneg ht]; exact h.trans hT))).1
  rw [abs_of_nonneg ht] at hh
  have hp : t*(1-T^2/6-T^4/100) ≤ t*(1-t^2/6-t^4/100) := by
    gcongr
  exact hp.trans (by linarith only [hh])

lemma epg_sine_raw (hb : 0 < (b:ℝ)) (h : π/(2*b) ≤ T) (hT : T ≤ 1)
    (hc : 0 < c) (h' : c < 1.57075*(1-T^2/6-T^4/100)) :
    c < (b:ℝ)*sin (π/(2*b)) := by
  have he : (b:ℝ)*(π/(2*b)) = π/2 := by field_simp
  have ht := epg_sine_small (by positivity : 0 ≤ π/(2*b)) h hT
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left ht hb.le)
  rw [← mul_assoc,he]
  refine h'.trans_le (mul_le_mul_of_nonneg_right ?_ ?_)
  · linarith only [pi_gt_d4]
  · linarith only [h',hc]

lemma epg_sine_bound (hb : 5 ≤ b) :
    (if 8 ≤ b then (78:ℝ)/50 else 77/50) < (b:ℝ)*sin (π/(2*b)) := by
  have hb' : (5:ℝ) ≤ b := by exact_mod_cast hb
  split
  · rename_i h
    have hh : (8:ℝ) ≤ b := by exact_mod_cast h
    refine epg_sine_raw (T:=0.197) (by positivity) ?_ (by norm_num)
      (by norm_num) (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    linarith only [hh,pi_lt_d4]
  · refine epg_sine_raw (T:=0.315) (by positivity) ?_ (by norm_num)
      (by norm_num) (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    linarith only [hb',pi_lt_d4]

lemma epg_single_ge (_hb : 5 ≤ b) :
    0.6*Real.log 2/Real.log b ≤ epgFairRate b := by
  refine div_le_div_of_nonneg_right ?_ (Real.log_natCast_nonneg b)
  refine le_trans (b:=Real.log (77/50)) ?_
    (Real.log_le_log (by norm_num) (by split <;> norm_num))
  have hh := Real.log_lt_log (by norm_num : (0:ℝ)<2^3)
    (by norm_num : (2:ℝ)^3 < (77/50:ℝ)^5)
  rw [Real.log_pow,Real.log_pow] at hh
  push_cast at hh
  linarith only [hh]

lemma epg_single_q (hb : 5 ≤ b) :
    0 < (sin (π/(2*b)))⁻¹ ∧ (sin (π/(2*b)))⁻¹ < (b:ℝ)^(1-epgFairRate b) := by
  have hp : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  let c : ℝ := if 8 ≤ b then 78/50 else 77/50
  have hc : 0 < c := by unfold c; split <;> norm_num
  have hh : c < (b:ℝ)*sin (π/(2*b)) := epg_sine_bound hb
  have hsin : 0 < sin (π/(2*b)) := pos_of_mul_pos_right (hc.trans hh) (by positivity)
  have he : (b:ℝ)^epgFairRate b = c := by
    rw [Real.rpow_def_of_pos (by positivity : 0 < (b:ℝ)),epgFairRate,
      mul_div_cancel₀ _ (Real.log_pos hp).ne',Real.exp_log hc]
  refine ⟨inv_pos.mpr hsin,?_⟩
  rw [Real.rpow_sub (by positivity),Real.rpow_one,he,← one_div,
    div_lt_div_iff₀ hsin hc,one_mul]
  exact hh

end EPGPressureSine

section EPGPressureSingle
open Finset Filter Function Real
open scoped Classical
variable {b n m i : ℕ} {a s v K q Q x y t δ T c : ℝ}

lemma epg_abs_progression {f : ℕ → ℝ} (k b : ℕ) (hk : k ≤ b)
    (h₁ : ∀ i < k, f i ≤ f (i+1)) (h₂ : ∀ i < b, k ≤ i → f (i+1) ≤ f i) :
    ∑ i ∈ range b, |f (i+1)-f i| = 2*f k-f b-f 0 := by
  have he (g : ℕ → ℝ) : ∑ i ∈ range b, g i =
      (∑ i ∈ range k, g i) + ∑ i ∈ range (b-k), g (k+i) := by
    simpa only [Nat.add_sub_of_le hk] using sum_range_add g k (b-k)
  rw [he]
  have hh : ∑ i ∈ range k, |f (i+1)-f i| = f k-f 0 := by
    rw [← sum_range_sub f k]
    exact sum_congr rfl fun i hi => abs_of_nonneg (sub_nonneg.mpr (h₁ i (mem_range.mp hi)))
  have hh' : ∑ i ∈ range (b-k), |f (k+i+1)-f (k+i)| = -(f b-f k) := by
    have hu := sum_range_sub (fun j => f (k+j)) (b-k)
    simp only [Nat.add_sub_of_le hk,Nat.add_zero,← Nat.add_assoc] at hu
    rw [← hu,← sum_neg_distrib]
    refine sum_congr rfl ?_
    intro i hi
    have := mem_range.mp hi
    exact abs_of_nonpos (sub_nonpos.mpr (h₂ _ (by omega) (by omega)))
  rw [hh,hh']
  ring

noncomputable def epgSinSeq (b : ℕ) (x : ℝ) (i : ℕ) :=
  sin (π*((i+x)-1/2)/b)

lemma epg_sin_diff (b i : ℕ) (x : ℝ) :
    epgSinSeq b x (i+1)-epgSinSeq b x i =
      2*sin (π/(2*b))*cos (π*((i+x)/b)) := by
  unfold epgSinSeq
  rw [sin_sub_sin]
  push_cast
  ring_nf

lemma epg_cos_grid (hb : 5 ≤ b) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∑ i ∈ range b, epgFair ((i+x)/b) ≤ (sin (π/(2*b)))⁻¹ := by
  let k := ⌈(b:ℝ)/2-x⌉₊
  have h₀ : 0 < (b:ℝ) := by positivity
  have h₁ : 0 < sin (π/(2*b)) := inv_pos.mp (epg_single_q hb).1
  have hk : k ≤ b := Nat.ceil_le.mpr (by linarith only [hx.1,h₀])
  have h2 (i : ℕ) (hi : i<k) : epgSinSeq b x i ≤ epgSinSeq b x (i+1) := by
    rw [← sub_nonneg,epg_sin_diff]
    have h : (i:ℝ)<(b:ℝ)/2-x := Nat.lt_ceil.mp hi
    have h' : (i+x)/b ≤ (1:ℝ)/2 := (div_le_iff₀ h₀).mpr (by linarith only [h])
    refine mul_nonneg (by positivity) (cos_nonneg_of_mem_Icc ⟨?_,?_⟩)
    · exact le_trans (neg_nonpos.mpr (by positivity)) (mul_nonneg pi_pos.le
        (div_nonneg (add_nonneg (Nat.cast_nonneg _) hx.1) h₀.le))
    · exact (mul_le_mul_of_nonneg_left h' pi_pos.le).trans_eq (by ring)
  have h3 (i : ℕ) (hi : i<b) (hi' : k ≤ i) :
      epgSinSeq b x (i+1) ≤ epgSinSeq b x i := by
    rw [← sub_nonpos,epg_sin_diff]
    have h : (b:ℝ)/2-x ≤ i := Nat.ceil_le.mp hi'
    have h' : (1:ℝ)/2 ≤ (i+x)/b := (le_div_iff₀ h₀).mpr (by linarith only [h])
    have hi'' : (i:ℝ)+1 ≤ b := by exact_mod_cast (show i+1 ≤ b from hi)
    have h'' : (i+x)/b ≤ (1:ℝ) := (div_le_one h₀).mpr ((add_le_add_right hx.2 _).trans hi'')
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (cos_nonpos_of_pi_div_two_le_of_le ?_ ?_)
    · exact (le_of_eq (by ring : π/2=π*(1/2))).trans (mul_le_mul_of_nonneg_left h' pi_pos.le)
    · linarith only [pi_pos,mul_le_mul_of_nonneg_left h'' pi_pos.le]
  have he : epgSinSeq b x b = -epgSinSeq b x 0 := by
    unfold epgSinSeq
    rw [← sin_add_pi]
    congr 1
    push_cast
    field_simp
    ring
  have hh := epg_abs_progression k b hk h2 h3
  rw [he] at hh
  simp only [epg_sin_diff,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos h₁,← mul_sum] at hh
  have hh' : epgSinSeq b x k ≤ 1 := sin_le_one _
  rw [← one_div,le_div_iff₀ h₁]
  unfold epgFair
  linarith only [hh,hh']

lemma epg_single_periodic : epgPeriodic epgFair := by
  refine ⟨by unfold epgFair; fun_prop,?_,fun _ => abs_nonneg _⟩
  intro x
  simp [epgFair,mul_add,Real.cos_add_pi]

lemma epg_single_sharp (hb : 5 ≤ b) : epgSharp b epgFair (epgFairRate b) := by
  obtain ⟨hp,hq⟩ := epg_single_q hb
  refine epg_super_sharp (by omega) epg_single_periodic hp hq
    ⟨fun _ => 1,1,1,zero_lt_one,zero_lt_one,?_⟩
  intro x hx
  exact ⟨le_rfl,le_rfl,by simpa only [epgTr,mul_one] using epg_cos_grid hb hx⟩

end EPGPressureSingle

section EPGPressureNat
open Finset Polynomial
variable {b n m i : ℕ} {p : ℕ[X]}

def epgNatSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => epgNatSum f n + f n

def epgNatProd (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => epgNatProd f n * f n

def epgNatAll (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => epgNatAll f n && f n

lemma epg_nat_sum (f : ℕ → ℕ) (n : ℕ) : epgNatSum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [epgNatSum]
  | succ n ih => rw [epgNatSum,ih,sum_range_succ]

lemma epg_nat_prod (f : ℕ → ℕ) (n : ℕ) : epgNatProd f n = ∏ i ∈ range n, f i := by
  induction n with
  | zero => simp [epgNatProd]
  | succ n ih => rw [epgNatProd,ih,prod_range_succ]

lemma epg_nat_all (f : ℕ → Bool) (n : ℕ) :
    epgNatAll f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [epgNatAll]
  | succ n ih =>
    rw [epgNatAll,Bool.and_eq_true,ih]
    exact Nat.forall_lt_succ_right.symm

def epgDigitN (x i m : ℕ) := (x >>> (m*i)) % 2^m

lemma epg_eval_step (p : ℕ[X]) (b : ℕ) :
    p.eval b = p.coeff 0 + p.divX.eval b*b := by
  simpa only [eval_add,eval_mul,eval_C,eval_X,add_comm] using
    (congrArg (eval b) (divX_mul_X_add p)).symm

lemma epg_coeff_eval (hp : p.eval 1 < b) (i : ℕ) :
    p.eval b / b^i % b = p.coeff i := by
  have hb : 0 < b := Nat.zero_lt_of_lt hp
  induction i generalizing p with
  | zero =>
    rw [epg_eval_step p 1,mul_one] at hp
    rw [pow_zero,Nat.div_one,epg_eval_step,Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega)]
  | succ i ih =>
    rw [epg_eval_step p 1,mul_one] at hp
    rw [pow_succ',← Nat.div_div_eq_div_mul,epg_eval_step,
      Nat.add_mul_div_right _ _ hb,Nat.div_eq_of_lt (show p.coeff 0 < b by omega),zero_add,
      ih (p:=p.divX) (by omega),coeff_divX]

lemma epg_digit_coeff (hp : p.eval 1 < 2^m) (i : ℕ) :
    epgDigitN (p.eval (2^m)) i m = p.coeff i := by
  rw [epgDigitN,Nat.shiftRight_eq_div_pow,pow_mul,epg_coeff_eval hp]

lemma epg_packed_degree (hp : p.eval 1 < b) (h : p.eval b < b^(n+1)) :
    p.natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro i hi
  rw [← epg_coeff_eval hp,Nat.div_eq_of_lt (h.trans_le
    (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hp) hi)),Nat.zero_mod]

noncomputable def epgNatPoly (n : ℕ) (f : ℕ → ℕ) : ℕ[X] :=
  ∑ i ∈ range n, C (f i) * X^i

lemma epg_nat_poly_eval (n : ℕ) (f : ℕ → ℕ) (a : ℕ) :
    (epgNatPoly n f).eval a = epgNatSum (fun i => f i*a^i) n := by
  rw [epgNatPoly,eval_finsetSum,epg_nat_sum]
  simp only [eval_mul,eval_C,eval_pow,eval_X]

lemma epg_nat_poly_coeff (n : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (epgNatPoly n f).coeff i = if i<n then f i else 0 := by
  simp [epgNatPoly,finsetSum_coeff]

lemma epg_nat_poly_degree (m : ℕ) (f : ℕ → ℕ) :
    (epgNatPoly (m+1) f).natDegree ≤ m := by
  refine natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro i hi
  rw [epg_nat_poly_coeff,ite_eq_right (by omega)]

end EPGPressureNat

section EPGPressureCharacter
open Finset AddChar ZMod
open scoped Classical
variable {b n m i c a r : ℕ} {x : ℝ}

noncomputable def epgTone (j c : ℕ) (x : ℝ) := (epfUnit ((j-c:ℝ)*x)).re

lemma epg_tone_self (c : ℕ) (x : ℝ) : epgTone c c x = 1 := by
  simp [epgTone,epf_unit_zero]

lemma epg_tone_abs (j c : ℕ) (x : ℝ) : |epgTone j c x| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (epf_unit_abs _)

lemma epg_character_zero [NeZero b] (j c : ℕ) :
    ∑ i ∈ range b, epfUnit ((j-c:ℝ)*(i/(b:ℝ))) =
      if (j:ZMod b)=(c:ZMod b) then (b:ℂ) else 0 := by
  rw [← epg_zmod_sum (M:=b)]
  refine (sum_congr rfl ?_).trans (epf_char_orthog _ _)
  intro k _
  have hh := epg_unit_grid ((j:ℤ)-c) k
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,Int.cast_sub,Int.cast_natCast,
    Int.cast_natCast,mul_comm _ k] at hh
  exact hh

lemma epg_character_grid [NeZero b] (j c : ℕ) (x : ℝ) :
    ∑ i ∈ range b, epgTone j c ((i+x)/b) =
      if (j:ZMod b)=(c:ZMod b) then (b:ℝ)*(epfUnit (((j-c:ℝ)/b)*x)).re else 0 := by
  have he (i : ℕ) :
      epfUnit ((j-c:ℝ)*((i+x)/b)) =
        epfUnit ((j-c:ℝ)*(i/(b:ℝ)))*epfUnit (((j-c:ℝ)/b)*x) := by
    rw [← epf_unit_add]
    exact congrArg epfUnit (by ring)
  simp only [epgTone,he,← Complex.re_sum,← sum_mul,epg_character_zero]
  split <;> simp

lemma epg_character_index [NeZero b] (ha : a < b) (hc : c = a+b*r) (j : ℕ) :
    (j:ZMod b)=(c:ZMod b) ↔ j % b=a := by
  rw [← (ZMod.val_injective b).eq_iff,val_natCast,val_natCast,hc,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ha]

lemma epg_character_sum [NeZero b] (ha : a < b) (hc : c = a+b*r) (w : ℕ → ℝ)
    (x : ℝ) :
    (∑ i ∈ range b, ∑ j ∈ range (2*c+1), w j * epgTone j c ((i+x)/b)) =
      b*∑ k ∈ range (2*r+1), w (a+b*k) * epgTone k r x := by
  have hb : (b:ℝ) ≠ 0 := by have := NeZero.pos b; positivity
  rw [sum_comm]
  simp only [← mul_sum,epg_character_grid,epg_character_index ha hc,mul_ite,mul_zero,
    ← sum_filter]
  rw [mul_sum]
  symm
  refine sum_bij (fun k _ => a+b*k) ?_ ?_ ?_ ?_
  · intro k hk
    have hh : k ≤ 2*r := Nat.lt_succ_iff.mp (mem_range.mp hk)
    refine mem_filter.mpr ⟨mem_range.mpr ?_,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]⟩
    nlinarith only [hc,Nat.mul_le_mul_left b hh,Nat.zero_le a]
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left (NeZero.pos b) (Nat.add_left_cancel he)
  · intro j hj
    obtain ⟨h1,h2⟩ := mem_filter.mp hj
    have he : a+b*(j/b) = j := by rw [← h2,Nat.mod_add_div]
    refine ⟨j/b,mem_range.mpr ?_,he⟩
    by_contra! h
    nlinarith only [Nat.mul_le_mul_left b h,hc,he,ha,mem_range.mp h1]
  · intro k _
    have ht : (((a+b*k:ℕ):ℝ)-c)/b*x = (k-r:ℝ)*x := by
      rw [hc]
      push_cast
      field_simp
      ring
    rw [ht,epgTone,mul_left_comm]

end EPGPressureCharacter

section EPGPressurePolynomial
open Finset Polynomial
open scoped Classical
variable {b n m i c a r : ℕ} {x : ℝ} {p q : ℕ[X]}

noncomputable def epgPolyWave (p : ℕ[X]) (s x : ℝ) :=
  p.eval₂ (Nat.castRingHom ℂ) (epfUnit x) * epfUnit (-s*x)

lemma epg_wave_unit_pow (x : ℝ) (n : ℕ) :
    epfUnit x ^ n = epfUnit (n*x) := by
  induction n with
  | zero => simp [epf_unit_zero]
  | succ n ih =>
    rw [pow_succ,ih,← epf_unit_add,Nat.cast_succ,add_mul,one_mul]

lemma epg_wave_mul_eq (p q : ℕ[X]) (s t x : ℝ) :
    epgPolyWave (p*q) (s+t) x = epgPolyWave p s x * epgPolyWave q t x := by
  unfold epgPolyWave
  rw [eval₂_mul,neg_add,add_mul,epf_unit_add]
  ring

lemma epg_wave_pow_eq (p : ℕ[X]) (n : ℕ) (s x : ℝ) :
    epgPolyWave (p^n) (n*s) x = epgPolyWave p s x ^ n := by
  unfold epgPolyWave
  rw [eval₂_pow,mul_pow,epg_wave_unit_pow]
  exact congrArg (_*·) (congrArg epfUnit (by ring))

lemma epg_poly_tones (hp : p.natDegree < n) (c : ℕ) (x : ℝ) :
    (epgPolyWave p c x).re =
      ∑ j ∈ range n, (p.coeff j:ℝ) * epgTone j c x := by
  rw [epgPolyWave,eval₂_eq_sum_range' _ hp,sum_mul,Complex.re_sum]
  refine sum_congr rfl ?_
  intro j _
  rw [mul_assoc,epg_wave_unit_pow,← epf_unit_add,epgTone,
    show (j:ℝ)*x + -(c:ℝ)*x=(j-c:ℝ)*x by ring]
  simp

lemma epg_poly_simple (m : ℕ) (w : ℕ → ℕ) (c : ℕ) (x : ℝ) :
    (epgPolyWave (epgNatPoly (m+1) w) c x).re =
      ∑ j ∈ range (m+1), (w j:ℝ) * epgTone j c x := by
  rw [epg_poly_tones (Nat.lt_succ_of_le (epg_nat_poly_degree m w))]
  exact sum_congr rfl fun j hj => by rw [epg_nat_poly_coeff,ite_eq_left (mem_range.mp hj)]

lemma epg_tone_lower (r : ℕ) (w : ℕ → ℝ) (hw : ∀ j < 2*r+1, 0 ≤ w j) (x : ℝ) :
    2*w r-(∑ j ∈ range (2*r+1), w j) ≤
      ∑ j ∈ range (2*r+1), w j*epgTone j r x := by
  rw [sub_le_iff_le_add,← sum_add_distrib]
  have h (j : ℕ) (hj : j ∈ range (2*r+1)) :
      0 ≤ w j*epgTone j r x+w j := by
    have hh := mul_le_mul_of_nonneg_left (abs_le.mp (epg_tone_abs j r x)).1
      (hw _ (mem_range.mp hj))
    linarith only [hh]
  refine le_trans (le_of_eq ?_) (single_le_sum h (mem_range.mpr (show r < 2*r+1 by omega)))
  rw [epg_tone_self]
  ring

lemma epg_tone_upper (r : ℕ) (w : ℕ → ℝ) (hw : ∀ j < 2*r+1, 0 ≤ w j) (x : ℝ) :
    (∑ j ∈ range (2*r+1), w j*epgTone j r x) ≤ ∑ j ∈ range (2*r+1), w j :=
  sum_le_sum (fun j hj => mul_le_of_le_one_right (hw _ (mem_range.mp hj))
    (abs_le.mp (epg_tone_abs _ _ _)).2)

end EPGPressurePolynomial

section EPGPressureDiagonal
open Finset Polynomial
open scoped Classical
variable {b n m i c a r D R S : ℕ} {x : ℝ} {p q : ℕ[X]} {F : ℝ → ℝ}
    {w z : ℕ → ℕ}

noncomputable def epgCarrier (r : ℕ) (w : ℕ → ℕ) (x : ℝ) :=
  ∑ j ∈ range (2*r+1), (w j:ℝ) * epgTone j r x

lemma epg_carrier_bounds (hw : ∑ i ∈ range (2*r+1), w i < 2*w r) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ x : ℝ, l ≤ epgCarrier r w x ∧ epgCarrier r w x ≤ u := by
  let u := ∑ i ∈ range (2*r+1), (w i:ℝ)
  have he : u < 2*w r := by unfold u; exact_mod_cast hw
  have hh (x : ℝ) : 2*w r-u ≤ epgCarrier r w x :=
    epg_tone_lower r (fun i => (w i:ℝ)) (fun _ _ => Nat.cast_nonneg _) x
  have hh' (x : ℝ) : epgCarrier r w x ≤ u :=
    epg_tone_upper r (fun i => (w i:ℝ)) (fun _ _ => Nat.cast_nonneg _) x
  exact ⟨_,u,sub_pos.mpr he,(sub_pos.mpr he).trans_le ((hh 0).trans (hh' 0)),
    fun x => ⟨hh x,hh' x⟩⟩

lemma epg_carrier_step [NeZero b] (ha : a < b) (hc : m+r = a+b*r)
    (hp : (p * epgNatPoly (2*r+1) w).natDegree ≤ 2*(m+r))
    (hf : ∀ x, epgPolyWave p m x = (D:ℂ)*F x) (x : ℝ) :
    D*epgTr b F (epgCarrier r w) x =
      b*epgCarrier r (fun j => (p * epgNatPoly (2*r+1) w).coeff (a+b*j)) x := by
  let W := epgNatPoly (2*r+1) w
  have he (y : ℝ) :
      D * (F y*epgCarrier r w y) =
      ∑ j ∈ range (2*(m+r)+1), ((p*W).coeff j:ℝ) * epgTone j (m+r) y := by
    rw [← epg_poly_tones (Nat.lt_succ_of_le hp),Nat.cast_add,epg_wave_mul_eq,hf]
    rw [← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.re_ofReal_mul]
    rw [mul_assoc,epg_poly_simple (2*r) w r y]
    rfl
  rw [epgTr,mul_sum]
  simp only [he]
  exact epg_character_sum ha hc (fun j => ((p*W).coeff j:ℝ)) x

lemma epg_carrier_dom (hwz : ∀ i < 2*r+1, z i ≤ w i)
    (he : ∑ i ∈ range (2*r+1), (w i-z i) ≤ 2*(w r-z r)) (x : ℝ) :
    epgCarrier r z x ≤ epgCarrier r w x := by
  let f (i : ℕ) := (w i:ℝ)-z i
  have hf (i : ℕ) (hi : i<2*r+1) : 0 ≤ f i :=
    sub_nonneg.mpr (Nat.cast_le.mpr (hwz i hi))
  have hs : ∑ i ∈ range (2*r+1), f i ≤ 2*f r := by
    have hh : ∑ i ∈ range (2*r+1), f i = (↑(∑ i ∈ range (2*r+1), (w i-z i):ℕ):ℝ) := by
      rw [Nat.cast_sum]
      exact sum_congr rfl fun i hi => (Nat.cast_sub (hwz i (mem_range.mp hi))).symm
    rw [hh]
    have hr : f r = (↑(w r-z r:ℕ):ℝ) := (Nat.cast_sub (hwz r (by omega))).symm
    rw [hr]
    exact_mod_cast he
  have hh := (sub_nonneg.mpr hs).trans (epg_tone_lower r f hf x)
  simp only [f,sub_mul,sum_sub_distrib] at hh
  exact sub_nonneg.mp hh

lemma epg_carrier_scale (N r : ℕ) (w : ℕ → ℕ) (x : ℝ) :
    epgCarrier r (fun i => N*w i) x = N*epgCarrier r w x := by
  simp only [epgCarrier,Nat.cast_mul,mul_sum,mul_assoc]

end EPGPressureDiagonal

section EPGPressureHighCheck
open Finset Polynomial
open scoped Classical
variable {b n m i c a r D R S T W : ℕ} {x : ℝ} {p q : ℕ[X]} {F : ℝ → ℝ}
    {w z : ℕ → ℕ}

def epgHighZ (b a r S T : ℕ) (w : ℕ → ℕ) (j : ℕ) :=
  S*b*epgDigitN (T*epgNatSum (fun i => w i*(2^320)^i) (2*r+1)) (a+b*j) 320

def epgHighCheck (b m a r R S W D T : ℕ) : Bool :=
  let w := fun i => epgDigitN W i 48
  let z := epgHighZ b a r S T w
  let u := fun i => R*D*w i
  Nat.ble 1 S && Nat.ble 1 D && Nat.ble (a+1) b && Nat.beq (m+r) (a+b*r) &&
  Nat.ble (epgNatSum w (2*r+1)+1) (2*w r) &&
  Nat.ble (D*epgNatSum w (2*r+1)+1) (2^320) &&
  Nat.ble (T*epgNatSum (fun i => w i*(2^320)^i) (2*r+1)+1) ((2^320)^(2*(m+r)+1)) &&
  epgNatAll (fun i => Nat.ble (z i) (u i)) (2*r+1) &&
  Nat.ble (epgNatSum (fun i => u i-z i) (2*r+1)) (2*(u r-z r))

lemma epg_high_encoded (hw : ∑ i ∈ range (2*r+1), w i < 2*w r)
    (hD : 0 < D) (hS : 0 < S) (ha : a < b) (hc : m+r = a+b*r)
    (hp : (p * epgNatPoly (2*r+1) w).natDegree ≤ 2*(m+r))
    (hf : ∀ x, epgPolyWave p m x = (D:ℂ)*F x)
    (hz : z = fun i => S*b*(p*epgNatPoly (2*r+1) w).coeff (a+b*i))
    (h1 : ∀ j < 2*r+1, z j ≤ R*D*w j)
    (h2 : ∑ i ∈ range (2*r+1), (R*D*w i-z i) ≤ 2*(R*D*w r-z r)) :
    epgSuper b F (R/(S:ℝ)) := by
  obtain ⟨l,u,hl,hu,hh⟩ := epg_carrier_bounds hw
  refine ⟨epgCarrier r w,l,u,hl,hu,?_⟩
  intro x _
  refine ⟨(hh x).1,(hh x).2,?_⟩
  have hb : NeZero b := ⟨(Nat.zero_lt_of_lt ha).ne'⟩
  have he := epg_carrier_dom (w:=fun i => R*D*w i) h1 h2 x
  rw [hz,epg_carrier_scale (S*b) r (fun i => (p*epgNatPoly (2*r+1) w).coeff (a+b*i)),
    epg_carrier_scale (R*D) r w,Nat.cast_mul,Nat.cast_mul,mul_assoc (S:ℝ),
    ← epg_carrier_step ha hc hp hf] at he
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_left (by linarith only [he]) (by positivity : 0 < (D:ℝ))

lemma epg_high_super (hp : p.eval 1 = D) (hp' : p.eval (2^320) = T)
    (hf : ∀ x, epgPolyWave p m x = (D:ℂ)*F x)
    (hc : epgHighCheck b m a r R S W D T = true) :
    epgSuper b F (R/(S:ℝ)) := by
  simp only [epgHighCheck,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,epg_nat_all] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hS,hD⟩,ha⟩,he⟩,hw⟩,hl⟩,hu⟩,h1⟩,h2⟩ := hc
  let w := fun i => epgDigitN W i 48
  let U := epgNatPoly (2*r+1) w
  have hL : (p*U).eval 1 < 2^320 := by
    rw [eval_mul,hp,epg_nat_poly_eval]
    simp only [one_pow,mul_one]
    exact hl
  have hU : (p*U).eval (2^320) < (2^320)^(2*(m+r)+1) := by
    rw [eval_mul,hp',epg_nat_poly_eval]
    exact hu
  rw [epg_nat_sum] at hw h2
  refine epg_high_encoded (w:=w) (z:=epgHighZ b a r S T w) hw hD hS ha he
    (epg_packed_degree hL hU) hf ?_ h1 h2
  funext i
  rw [← epg_digit_coeff hL,eval_mul,hp',epg_nat_poly_eval]
  rfl

end EPGPressureHighCheck

section EPGPressureMix
open Finset Polynomial
open scoped Classical
variable {b n m i c a r D R S T W : ℕ} {x : ℝ} {p q : ℕ[X]} {F : ℝ → ℝ}

abbrev epgMix := List (ℕ × ℕ)

def epgMixTot : epgMix → ℕ
  | [] => 0
  | (_a,c)::L => c+epgMixTot L

def epgMixSq : epgMix → ℕ
  | [] => 0
  | (a,c)::L => c*a^2+epgMixSq L

def epgMixOK (m : ℕ) : epgMix → Bool
  | [] => true
  | (a,_c)::L => Nat.beq (2*((m-a)/2)+a) m && epgMixOK m L

noncomputable def epgMixVal : epgMix → ℝ → ℝ
  | [],_ => 0
  | (a,c)::L,x => c*Real.cos (a*Real.pi*x)+epgMixVal L x

noncomputable def epgCosLaw (L : epgMix) (x : ℝ) :=
  epgMixVal L x / epgMixTot L

noncomputable def epgMixPoly (m : ℕ) : epgMix → ℕ[X]
  | [] => 0
  | (a,c)::L => C c*(X^((m-a)/2)+X^((m-a)/2+a))+epgMixPoly m L

def epgMixCode (m : ℕ) : epgMix → ℕ → ℕ
  | [],_ => 0
  | (a,c)::L,z => c*(z^((m-a)/2)+z^((m-a)/2+a))+epgMixCode m L z

lemma epg_mix_eval (m : ℕ) (L : epgMix) (z : ℕ) :
    (epgMixPoly m L).eval z = epgMixCode m L z := by
  induction L with
  | nil => simp [epgMixPoly,epgMixCode]
  | cons p L ih =>
    obtain ⟨a,c⟩ := p
    rw [epgMixPoly,epgMixCode,eval_add,eval_mul,eval_C,eval_add,eval_pow,eval_pow,eval_X,ih]

lemma epg_mix_eval_one (m : ℕ) (L : epgMix) :
    (epgMixPoly m L).eval 1 = 2*epgMixTot L := by
  induction L with
  | nil => simp [epgMixPoly,epgMixTot]
  | cons p L ih =>
    obtain ⟨a,c⟩ := p
    rw [epgMixPoly,epgMixTot,eval_add,eval_mul,eval_C,eval_add,eval_pow,eval_pow,eval_X,
      one_pow,one_pow,ih]
    ring

lemma epg_unit_cos (x : ℝ) :
    epfUnit (-x)+epfUnit x = 2*(Real.cos (2*Real.pi*x):ℂ) := by
  rw [Complex.ofReal_cos,Complex.cos,epfUnit,epfUnit]
  push_cast
  rw [show (2:ℂ) * ↑Real.pi * ↑x * Complex.I = Complex.I * (2 * ↑Real.pi * ↑x) by ring,
    show -((2:ℂ) * ↑Real.pi * ↑x)*Complex.I = Complex.I * (2 * ↑Real.pi * -↑x) by ring]
  ring

lemma epg_pair_cosine (h : 2*i+a=m) (x : ℝ) :
    (epfUnit x ^ i + epfUnit x ^ (i+a)) * epfUnit (-(m/2:ℝ)*x) =
      2*(Real.cos (a*Real.pi*x):ℂ) := by
  rw [epg_wave_unit_pow,epg_wave_unit_pow,add_mul,← epf_unit_add,← epf_unit_add]
  push_cast
  rw [← h]
  push_cast
  rw [show (i:ℝ)*x + -((2*i+a)/2)*x = -(a/2*x:ℝ) by ring,
    show (i+a:ℝ)*x + -((2*i+a)/2)*x = (a/2*x:ℝ) by ring,epg_unit_cos,
    show 2*Real.pi*((a:ℝ)/2*x)=a*Real.pi*x by ring]
  push_cast
  rfl

lemma epg_mix_wave_raw {L : epgMix} (h : epgMixOK m L = true) (x : ℝ) :
    epgPolyWave (epgMixPoly m L) (m/2) x = 2*(epgMixVal L x:ℂ) := by
  induction L with
  | nil => simp [epgPolyWave,epgMixPoly,epgMixVal]
  | cons p L ih =>
    obtain ⟨a,c⟩ := p
    rw [epgMixOK,Bool.and_eq_true,Nat.beq_eq] at h
    specialize ih h.2
    unfold epgPolyWave at ih ⊢
    rw [epgMixPoly,epgMixVal,eval₂_add,eval₂_mul,eval₂_C,eval₂_add,eval₂_X_pow,
      eval₂_X_pow,add_mul,mul_assoc,epg_pair_cosine h.1,ih]
    simp only [show Nat.castRingHom ℂ c = (c:ℂ) from rfl,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast]
    ring

lemma epg_mix_wave {L : epgMix} (h : epgMixOK m L = true) (hp : 0 < epgMixTot L) (x : ℝ) :
    epgPolyWave (epgMixPoly m L) (m/2) x = (2*epgMixTot L:ℕ)*(epgCosLaw L x:ℂ) := by
  rw [epg_mix_wave_raw h,epgCosLaw]
  push_cast
  field_simp
  rw [mul_div_cancel_right₀ _ (by exact_mod_cast hp.ne' : (epgMixTot L:ℂ) ≠ 0)]

end EPGPressureMix

section EPGPressureCode
open Finset Polynomial
open scoped Classical
variable {b n m i c a r D R S T W D' T' : ℕ} {x s : ℝ} {F G : ℝ → ℝ} {L : epgMix}

def epgPackedLaw (m D T : ℕ) (F : ℝ → ℝ) :=
  ∃ p : ℕ[X], p.eval 1 = D ∧ p.eval (2^320) = T ∧
    ∀ x, epgPolyWave p (m/2) x = (D:ℂ)*F x

lemma epgPackedLaw.mul (h : epgPackedLaw m D T F) (h' : epgPackedLaw n D' T' G) :
    epgPackedLaw (m+n) (D*D') (T*T') (fun x => F x*G x) := by
  obtain ⟨p,h1,h2,h3⟩ := h
  obtain ⟨q,h1',h2',h3'⟩ := h'
  refine ⟨p*q,by rw [eval_mul,h1,h1'],by rw [eval_mul,h2,h2'],?_⟩
  intro x
  rw [Nat.cast_add,add_div,epg_wave_mul_eq,h3,h3']
  push_cast
  ring

lemma epgPackedLaw.pow (h : epgPackedLaw m D T F) (n : ℕ) :
    epgPackedLaw (n*m) (D^n) (T^n) (fun x => F x^n) := by
  obtain ⟨p,h1,h2,h3⟩ := h
  refine ⟨p^n,by rw [eval_pow,h1],by rw [eval_pow,h2],?_⟩
  intro x
  rw [Nat.cast_mul,mul_div_assoc,epg_wave_pow_eq,h3,mul_pow]
  push_cast
  rfl

lemma epgPackedLaw.abs_pow (h : epgPackedLaw m D T F) (n : ℕ) :
    epgPackedLaw (2*n*m) (D^(2*n)) (T^(2*n)) (fun x => |F x|^(2*n)) := by
  simpa only [Even.pow_abs (even_two_mul n)] using h.pow (2*n)

lemma epg_pack_one : epgPackedLaw 0 1 1 (fun _ => 1) := by
  exact ⟨1,by simp,by simp,fun x => by simp [epgPolyWave,epf_unit_zero]⟩

lemma epg_pack_mix (h : epgMixOK m L=true) (hp : 0 < epgMixTot L) :
    epgPackedLaw m (2*epgMixTot L) (epgMixCode m L (2^320)) (epgCosLaw L) :=
  ⟨epgMixPoly m L,epg_mix_eval_one _ _,epg_mix_eval _ _ _,epg_mix_wave h hp⟩

lemma epg_pack_high (h : epgPackedLaw (2*m) D T F)
    (hc : epgHighCheck b m a r R S W D T = true) :
    epgSuper b F (R/(S:ℝ)) := by
  obtain ⟨p,h1,h2,h3⟩ := h
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h3
  exact epg_high_super h1 h2 h3 hc

lemma epg_rational_lt (hb : 1 < b) (hs : 0 < S)
    (h : R^m < S^m*b^n) (he : (n:ℝ) ≤ s*m) : (R/(S:ℝ)) < (b:ℝ)^s := by
  have hp : (1:ℝ)<b := by exact_mod_cast hb
  by_contra! hle
  have hh := pow_le_pow_left₀ (by positivity) hle m
  rw [div_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _),le_div_iff₀' (by positivity)] at hh
  have hh' := Real.rpow_le_rpow_of_exponent_le hp.le he
  rw [Real.rpow_natCast] at hh'
  exact (not_le_of_gt h) (by exact_mod_cast
    ((mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ (S:ℝ)^m)).trans hh))

end EPGPressureCode

section EPGPressureActual
open Finset Polynomial
open scoped Classical
variable {b n m i c a r D R S T W D' T' : ℕ} {x s : ℝ} {F G : ℝ → ℝ} {L : epgMix}
    {p : ℕ → ℝ} {w : ℕ → ℕ}

def epgTernaryMix : epgMix :=
  [(40,1083),(38,1002),(34,975),(32,1136),(22,961),(20,698),(16,1095),(14,1050)]
def epgFairMix : epgMix := [(1,1)]
def epgRootMix (b : ℕ) := if b=81 then epgTernaryMix else epgFairMix
def epgRootCenter (b : ℕ) := if b=81 then 40 else 1
def epgRootWeight (b i : ℕ) : ℕ :=
  if b=81 then epgTernaryMass i else if i<2 then 1 else 0

def epgActualCheck (b m : ℕ) (L : epgMix) (w : ℕ → ℕ) : Bool :=
  epgMixOK m L && Nat.ble 1 (epgMixTot L) &&
  Nat.ble (2*epgMixTot L+1) (2^24) && Nat.ble (epgNatSum w b+1) (2^24) &&
  Nat.beq (epgNatSum (fun i => w i*(2^24)^i) b) (epgMixCode m L (2^24))

lemma epg_actual_eq (hc : epgActualCheck b m L w=true) :
    epgNatPoly b w = epgMixPoly m L := by
  simp only [epgActualCheck,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at hc
  obtain ⟨⟨⟨⟨_,_⟩,hL⟩,hw⟩,h⟩ := hc
  have he : (epgNatPoly b w).eval (2^24)=(epgMixPoly m L).eval (2^24) := by
    rw [epg_nat_poly_eval,epg_mix_eval,h]
  have h1 : (epgNatPoly b w).eval 1 < 2^24 := by
    rw [epg_nat_poly_eval]
    simp only [one_pow,mul_one]
    exact hw
  have h2 : (epgMixPoly m L).eval 1 < 2^24 := by rw [epg_mix_eval_one]; exact hL
  ext i
  rw [← epg_coeff_eval h1,← epg_coeff_eval h2,he]

lemma epg_nat_ray (b : ℕ) (w : ℕ → ℕ) (x : ℝ) :
    (epgNatPoly b w).eval₂ (Nat.castRingHom ℂ) (epfUnit x) =
      ∑ i ∈ range b, (w i:ℂ) * epfUnit (i*x) := by
  rw [epgNatPoly,eval₂_finsetSum]
  refine sum_congr rfl ?_
  intro i _
  rw [eval₂_mul,eval₂_C,eval₂_X_pow,epg_wave_unit_pow]
  rfl

lemma epg_actual_ray (hc : epgActualCheck b m L w=true)
    (hp : ∀ i < b, p i = (w i:ℝ)/(2*epgMixTot L)) (x : ℝ) :
    ‖epfRay b p x‖ = |epgCosLaw L x| := by
  have hh := epg_actual_eq hc
  simp only [epgActualCheck,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at hc
  obtain ⟨⟨⟨⟨h,hL⟩,_⟩,_⟩,_⟩ := hc
  have hL' : 0 < epgMixTot L := hL
  have he := epg_mix_wave h hL' x
  rw [← hh,epgPolyWave,epg_nat_ray] at he
  let D := 2*epgMixTot L
  have hD : 0 < D := by unfold D; positivity
  have he' : (D:ℂ)*epfRay b p x = ∑ i ∈ range b, (w i:ℂ) * epfUnit (i*x) := by
    rw [epf_ray_sum,mul_sum]
    refine sum_congr rfl ?_
    intro i hi
    rw [hp i (mem_range.mp hi),← mul_assoc]
    have hi' : (2:ℝ)*epgMixTot L = D := by simp [D]
    rw [hi',Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast,
      mul_div_cancel₀ _ (by exact_mod_cast hD.ne' : (D:ℂ) ≠ 0)]
  rw [← he'] at he
  have he'' := congrArg norm he
  simp only [norm_mul,epf_unit_abs,mul_one,Complex.norm_natCast,Complex.norm_real,
    Real.norm_eq_abs] at he''
  exact mul_left_cancel₀ (by exact_mod_cast hD.ne' : (D:ℝ) ≠ 0) he''

lemma epg_actual_root (hb : b=81 ∨ b=4 ∨ b=6 ∨ b=7) :
    epgActualCheck b (epgRootCenter b) (epgRootMix b) (epgRootWeight b) = true := by
  rcases hb with rfl|rfl|rfl|rfl <;> decide +kernel

lemma epg_root_norm (hb : b=81 ∨ b=4 ∨ b=6 ∨ b=7)
    (hp : ∀ i < b, p i = epgTripleDigit b i) (x : ℝ) :
    ‖epfRay b p x‖ = |epgCosLaw (epgRootMix b) x| := by
  refine epg_actual_ray (epg_actual_root hb) ?_ x
  intro i hi
  rw [hp _ hi]
  by_cases h : b=81
  · rw [epgTripleDigit,epgRootWeight,epgRootMix,ite_eq_left h,ite_eq_left h,ite_eq_left h]
    rw [show epgMixTot epgTernaryMix=8000 by decide]
    norm_num
  rw [epgTripleDigit,epgRootWeight,epgRootMix,ite_eq_right h,ite_eq_right h,ite_eq_right h]
  rw [show epgMixTot epgFairMix=1 by decide]
  split <;> norm_num

end EPGPressureActual

section EPGPressureMasks
open Finset
open scoped Classical
variable {b n m i c a r D R S T W D' T' : ℕ} {x s : ℝ} {F G : ℝ → ℝ} {L : epgMix}

structure epgPolyCode where
  width : ℕ
  mass : ℕ
  value : ℕ

def epgPolyCode.sound (c : epgPolyCode) (F : ℝ → ℝ) :=
  epgPackedLaw c.width c.mass c.value F

def epgPolyCode.mul (c d : epgPolyCode) :=
  epgPolyCode.mk (c.width+d.width) (c.mass*d.mass) (c.value*d.value)

def epgPolyCode.pow (c : epgPolyCode) (n : ℕ) :=
  epgPolyCode.mk (n*c.width) (c.mass^n) (c.value^n)

def epgPolyCode.mix (m : ℕ) (L : epgMix) :=
  epgPolyCode.mk m (2*epgMixTot L) (epgMixCode m L (2^320))

lemma epgPolyCode.sound.mul {c d : epgPolyCode} (h : c.sound F) (h' : d.sound G) :
    (c.mul d).sound (fun x => F x*G x) := epgPackedLaw.mul h h'

lemma epgPolyCode.sound.abs_pow {c : epgPolyCode} (h : c.sound F) (n : ℕ) :
    (c.pow (2*n)).sound (fun x => |F x|^(2*n)) := epgPackedLaw.abs_pow h n

lemma epg_code_root (b : ℕ) :
    (epgPolyCode.mix (epgRootCenter b) (epgRootMix b)).sound (epgCosLaw (epgRootMix b)) := by
  refine epg_pack_mix ?_ ?_ <;> simp only [epgPolyCode.mix,epgRootCenter,epgRootMix] <;>
    split_ifs <;> decide +kernel

def epgMaskMix (aux : Bool) (z : ℕ) : epgMix :=
  if aux then [(0,100),(2*z,39)] else [(0,50),(2*z,31)]

lemma epg_mask_mix_eq (aux : Bool) (z : ℕ) (x : ℝ) :
    epgCosLaw (epgMaskMix aux z) x = epgSingle aux ((z:ℝ)*x) := by
  cases aux <;>
    norm_num [epgCosLaw,epgMaskMix,epgMixVal,epgMixTot,epgSingle,epfCos] <;> ring_nf

def epgCodeMask (aux : Bool) (z : ℕ) :=
  epgPolyCode.mix (2*z) (epgMaskMix aux z)

lemma epg_code_mask (aux : Bool) (z : ℕ) :
    (epgCodeMask aux z).sound (fun x => epgSingle aux ((z:ℝ)*x)) := by
  rw [← funext (epg_mask_mix_eq aux z)]
  refine epg_pack_mix ?_ ?_ <;> cases aux <;>
    simp [epgCodeMask,epgPolyCode.mix,epgMaskMix,epgMixOK,epgMixTot] <;> omega

def epgHighMasks (b mode : ℕ) : epgPolyCode :=
  if mode=1 then
    if b=81 then (((epgCodeMask false 1).mul (epgCodeMask false 3)).mul
      (epgCodeMask false 9)).mul (epgCodeMask false 27)
    else epgCodeMask false 1
  else if mode=2 ∧ b=4 then epgCodeMask true 1
  else ⟨0,1,1⟩

noncomputable def epgHighV (b mode : ℕ) (x : ℝ) : ℝ :=
  if mode=1 then epfVM b x else if mode=2 then epfVA b x else 1

lemma epg_code_masks (b mode : ℕ) :
    (epgHighMasks b mode).sound (epgHighV b mode) := by
  have hh (aux : Bool) : (epgCodeMask aux 1).sound (epgSingle aux) := by
    simpa only [Nat.cast_one,one_mul] using epg_code_mask aux 1
  by_cases hm : mode=1
  · rw [epgHighMasks,ite_eq_left hm]
    by_cases h : b=81
    · rw [ite_eq_left h]
      have he := (((hh false).mul (epg_code_mask false 3)).mul
        (epg_code_mask false 9)).mul (epg_code_mask false 27)
      convert he using 1
      funext x
      norm_num [epgHighV,epfVM,epgSingle,hm,h,prod_range_succ]
      ring
    rw [ite_eq_right h]
    convert hh false using 1
    funext x
    simp [epgHighV,epfVM,epgSingle,h,hm]
  rw [epgHighMasks,ite_eq_right hm]
  split
  · rename_i h
    convert hh true using 1
    funext x
    simp [epgHighV,epfVA,epgSingle,h.1,h.2]
  rename_i h
  have he : epgHighV b mode = fun _ => 1 := by
    funext x
    unfold epgHighV epfVA
    split_ifs <;> tauto
  rw [he]
  exact epg_pack_one

def epgHighCode (b k mode : ℕ) :=
  ((epgPolyCode.mix (epgRootCenter b) (epgRootMix b)).pow (2*k)).mul (epgHighMasks b mode)

noncomputable def epgHighFactor (b k mode : ℕ) (x : ℝ) :=
  |epgCosLaw (epgRootMix b) x|^(2*k)*epgHighV b mode x

lemma epg_code_high (b k mode : ℕ) :
    (epgHighCode b k mode).sound (epgHighFactor b k mode) :=
  ((epg_code_root b).abs_pow k).mul (epg_code_masks b mode)

end EPGPressureMasks

section EPGPressureHigh
open Finset
open scoped Classical

def epgHighOK (b k mode m a r R S W u v : ℕ) : Bool :=
  let c := epgHighCode b k mode
  Nat.beq c.width (2*m) && Nat.ble 2 b && Nat.ble 1 R && Nat.ble 1 S &&
  Nat.ble (R^v+1) (S^v*b^u) &&
  epgHighCheck b m a r R S W c.mass c.value

def epgHighTarget (b k mode : ℕ) (s : ℝ) :=
  ∃ q : ℝ, 0 < q ∧ q < (b:ℝ)^s ∧ epgSuper b (epgHighFactor b k mode) q

lemma epg_high_ok (b k mode m a r R S W u v : ℕ) {s : ℝ}
    (hc : epgHighOK b k mode m a r R S W u v = true) (he : (u:ℝ) ≤ s*v) :
    epgHighTarget b k mode s := by
  simp only [epgHighOK,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at hc
  obtain ⟨⟨⟨⟨⟨hw,hb⟩,hR⟩,hS⟩,hr⟩,h⟩ := hc
  have hh := epg_code_high b k mode
  rw [epgPolyCode.sound,hw] at hh
  exact ⟨_,div_pos (Nat.cast_pos.mpr hR) (Nat.cast_pos.mpr hS),
    epg_rational_lt hb hS hr he,epg_pack_high hh h⟩

end EPGPressureHigh

section EPGPressureHighData

lemma epg_high_81_8_0 : epgHighTarget 81 4 0 (89/20000) :=
  epg_high_ok 81 4 0 160 0 2 101973412555 100000000000 32671755159194812626496760209128018473064703708771647488 4 899
    (by decide +kernel) (by norm_num)

lemma epg_high_81_12_0 : epgHighTarget 81 6 0 (9/50000) :=
  epg_high_ok 81 6 0 240 0 3 100077210231 100000000000 67529279857761146415425768819410298333956273023525726677340824405351229595322417152 1 5556
    (by decide +kernel) (by norm_num)

lemma epg_high_81_12_1 : epgHighTarget 81 6 1 (1/12500) :=
  epg_high_ok 81 6 1 280 40 3 100031463026 100000000000 7485958016202015736172044009473622897390841075944343998210848888948862256561008986249759141588 1 12500
    (by decide +kernel) (by norm_num)

lemma epg_high_4_8_0 : epgHighTarget 4 4 0 (8253/100000) :=
  epg_high_ok 4 4 0 4 1 1 112120540590 100000000000 12426645195303201337153737471451193462554 77 933
    (by decide +kernel) (by norm_num)

lemma epg_high_4_12_0 : epgHighTarget 4 6 0 (1917/100000) :=
  epg_high_ok 4 6 0 6 0 2 102692327594 100000000000 17958995393784091054625551317578322052405131781448138752 6 313
    (by decide +kernel) (by norm_num)

lemma epg_high_4_12_1 : epgHighTarget 4 6 1 (1133/100000) :=
  epg_high_ok 4 6 1 7 1 2 101582563765 100000000000 1269264250172207352610284660684059775583348636038542155779763169557 7 618
    (by decide +kernel) (by norm_num)

lemma epg_high_6_18_0 : epgHighTarget 6 9 0 (7687/100000) :=
  epg_high_ok 6 9 0 9 4 1 114766089100 100000000000 13776246434433212721802049042083401469325 105 1366
    (by decide +kernel) (by norm_num)

lemma epg_high_6_12_0 : epgHighTarget 6 6 0 (17/100) :=
  epg_high_ok 6 6 0 6 1 1 135606812735 100000000000 867081686755772434964197083892585454533 17 100
    (by decide +kernel) (by norm_num)

lemma epg_high_6_12_1 : epgHighTarget 6 6 1 (7043/50000) :=
  epg_high_ok 6 6 1 7 2 1 128708570845 100000000000 2689710136583283655980837032239925777490 141 1001
    (by decide +kernel) (by norm_num)

lemma epg_high_7_24_0 : epgHighTarget 7 12 0 (1927/25000) :=
  epg_high_ok 7 12 0 12 0 2 116181461392 100000000000 3591331095897843341772035144641897878794941707679956992 38 493
    (by decide +kernel) (by norm_num)

lemma epg_high_7_12_0 : epgHighTarget 7 6 0 (23479/100000) :=
  epg_high_ok 7 6 0 6 0 1 157912066190 100000000000 2814749767106560000000000000 301 1282
    (by decide +kernel) (by norm_num)

lemma epg_high_7_12_1 : epgHighTarget 7 6 1 (20609/100000) :=
  epg_high_ok 7 6 1 7 1 1 149335163801 100000000000 174083231870574187830522728396440942078 88 427
    (by decide +kernel) (by norm_num)

lemma epg_high_4_12_2 : epgHighTarget 4 6 2 (1337/100000) :=
  epg_high_ok 4 6 2 7 1 2 101869666951 100000000000 859265733803770913713992059908060813385506333648971214079927042657 5 374
    (by decide +kernel) (by norm_num)

lemma epg_high_81_6_0 : epgHighTarget 81 3 0 (3/125) :=
  epg_high_ok 81 3 0 120 40 1 110897701336 100000000000 51944751082761310408183215618783164180490 1 42
    (by decide +kernel) (by norm_num)

end EPGPressureHighData

section EPGPressureActualRate
open Finset Filter Function
open scoped Classical Topology
variable {b n m i c a r D R S T W D' T' : ℕ} {x s : ℝ} {F G : ℝ → ℝ} {L : epgMix}
    {p : ℕ → ℝ} {w : ℕ → ℕ} {k mode : ℕ}

lemma epg_norm_periodic (b : ℕ) (p : ℕ → ℝ) :
    epgPeriodic (fun x => ‖epfRay b p x‖) := by
  refine ⟨?_,?_,fun _ => norm_nonneg _⟩
  · unfold epfRay
    fun_prop
  · intro x
    simpa using congrArg norm (epf_ray_period b p x (-1))

lemma epg_mask_periodic (b : ℕ) (aux : Bool) : epgPeriodic (epgMask aux b) := by
  refine ⟨?_,?_,fun x => (epg_mask_pos aux b x).le⟩
  · cases aux <;> unfold epgMask <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · unfold epfVM epfCos
      split <;> fun_prop
    · unfold epfVA epfCos
      split <;> fun_prop
  · intro x
    simpa using epg_mask_period aux b x (-1)

lemma epg_high_v_periodic (b mode : ℕ) : epgPeriodic (epgHighV b mode) := by
  by_cases hm : mode=1
  · rw [show epgHighV b mode = epgMask false b by funext x; simp [epgHighV,epgMask,hm]]
    exact epg_mask_periodic b _
  by_cases hm' : mode=2
  · rw [show epgHighV b mode = epgMask true b by funext x; simp [epgHighV,epgMask,hm']]
    exact epg_mask_periodic b _
  rw [show epgHighV b mode = fun _ => 1 by funext x; simp [epgHighV,hm,hm']]
  exact ⟨continuous_const,fun _ => rfl,fun _ => zero_le_one⟩

lemma epg_high_v_le (b mode : ℕ) (x : ℝ) : epgHighV b mode x ≤ 1 := by
  unfold epgHighV
  split
  · exact epg_mask_le false b x
  split
  · exact epg_mask_le true b x
  exact le_rfl

lemma epg_even_robust (hb : b=81 ∨ b=4 ∨ b=6 ∨ b=7)
    (hp : ∀ i < b, p i = epgTripleDigit b i) (h : epgHighTarget b k mode s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ G : ℝ → ℝ,
      (∀ x, 0 ≤ G x ∧ G x ≤ ‖epfRay b p x‖^(2*k)*epgHighV b mode x+δ) →
      epfRate b G s := by
  obtain ⟨q,hq,hq',h⟩ := h
  have he : epgHighFactor b k mode = fun x => ‖epfRay b p x‖^(2*k)*epgHighV b mode x := by
    funext x
    simp only [epgHighFactor,epg_root_norm hb hp]
  rw [he] at h
  have ha := epg_norm_periodic b p
  have hv := epg_high_v_periodic b mode
  refine epg_super_robust (by omega) ⟨?_,?_,?_⟩ hq hq' h
  · exact (ha.continuous.pow _).mul hv.continuous
  · intro x
    exact congrArg₂ (·*·) (congrArg (·^(2*k)) (ha.period x)) (hv.period x)
  exact fun x => mul_nonneg (pow_nonneg (norm_nonneg _) _) (hv.nonneg x)

lemma epg_even_floor (hb : b=81 ∨ b=4 ∨ b=6 ∨ b=7)
    (hp : ∀ i < b, p i = epgTripleDigit b i) (hk : 0 < k)
    (h : epgHighTarget b k 0 s) :
    ∀ᶠ τ in 𝓝 (0:ℝ), epfRate b (fun x => epfFloor b p τ x^(2*k)) s := by
  obtain ⟨δ,hd,hδ⟩ := epg_even_robust hb hp h
  filter_upwards [gt_mem_nhds hd,gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with τ hδ' hτ
  refine hδ _ ?_
  intro x
  have he : 0 ≤ epfFloor b p τ x := (norm_nonneg _).trans (le_max_right _ _)
  refine ⟨pow_nonneg he _,?_⟩
  rw [show epgHighV b 0 x=1 from rfl,mul_one]
  rcases le_total τ ‖epfRay b p x‖ with h'|h'
  · rw [epfFloor,max_eq_right h']
    exact le_add_of_nonneg_right hd.le
  rw [epfFloor,max_eq_left h'] at he ⊢
  exact (pow_le_of_le_one he hτ.le (show 2*k ≠ 0 by omega)).trans
    (hδ'.le.trans (le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) _)))

lemma epg_even_raw (hb : b=81 ∨ b=4 ∨ b=6 ∨ b=7)
    (hp : ∀ i < b, p i = epgTripleDigit b i)
    (h : epgHighTarget b k mode s) :
    epfRate b (fun x => ‖epfRay b p x‖^(2*k)*epgHighV b mode x) s := by
  obtain ⟨δ,hd,hδ⟩ := epg_even_robust hb hp h
  exact hδ _ (fun x => ⟨mul_nonneg (pow_nonneg (norm_nonneg _) _)
    ((epg_high_v_periodic b mode).nonneg x),le_add_of_nonneg_right hd.le⟩)

end EPGPressureActualRate

section EPGPressureHighResult
open Finset Filter Function
open scoped Classical Topology
variable {b n m i c a r D R S T W D' T' : ℕ} {x s : ℝ} {F G : ℝ → ℝ} {L : epgMix}
    {p : ℕ → ℝ} {w : ℕ → ℕ} {k mode : ℕ}

lemma epg_high_order (hb : b=81 ∨ b=4 ∨ b=6 ∨ b=7)
    (hp : ∀ i < b, p i = epgTripleDigit b i) :
    ∀ᶠ τ in 𝓝 (0:ℝ), epfRate b (fun x => epfFloor b p τ x^epfOrder b) (1-epfHigh b) := by
  have hh : ∃ k : ℕ, 0 < k ∧ epfOrder b=2*k ∧ epgHighTarget b k 0 (1-epfHigh b) := by
    rcases hb with rfl|rfl|rfl|rfl
    · exact ⟨4,by decide,rfl,by norm_num [epfHigh,epfSel]; exact epg_high_81_8_0⟩
    · exact ⟨4,by decide,rfl,by norm_num [epfHigh,epfSel]; exact epg_high_4_8_0⟩
    · exact ⟨9,by decide,rfl,by norm_num [epfHigh,epfSel]; exact epg_high_6_18_0⟩
    · exact ⟨12,by decide,rfl,by norm_num [epfHigh,epfSel]; exact epg_high_7_24_0⟩
  obtain ⟨k,hk,hk',h'⟩ := hh
  rw [hk']
  exact epg_even_floor hb hp hk h'

lemma epg_high_small (hp : ∀ i < 81, p i = epgTripleDigit 81 i) :
    ∀ᶠ τ in 𝓝 (0:ℝ), epfRate 81 (fun x => epfFloor 81 p τ x^6) 0.024 := by
  have hh := epg_even_floor (by decide) hp (by decide) epg_high_81_6_0
  norm_num at hh ⊢
  exact hh

lemma epg_high_twelve (hb : b=81 ∨ b=4 ∨ b=6 ∨ b=7)
    (hp : ∀ i < b, p i = epgTripleDigit b i) :
    epfRate b (fun x => ‖epfRay b p x‖^12) (1-epfTwelve b) := by
  have hh : epgHighTarget b 6 0 (1-epfTwelve b) := by
    rcases hb with rfl|rfl|rfl|rfl <;> norm_num [epfTwelve,epfSel]
    · exact epg_high_81_12_0
    · exact epg_high_4_12_0
    · exact epg_high_6_12_0
    · exact epg_high_7_12_0
  simpa only [epgHighV,show 0 ≠ (1:ℕ) by decide,show 0 ≠ (2:ℕ) by decide,ite_false,
    mul_one] using epg_even_raw hb hp hh

lemma epg_high_four (hp : ∀ i < 4, p i = epgTripleDigit 4 i) :
    ∀ᶠ τ in 𝓝 (0:ℝ), epfRate 4 (fun x => epfFloor 4 p τ x^12) (1-epfTwelve 4) := by
  have hh : epgHighTarget 4 6 0 (1-epfTwelve 4) := by
    norm_num [epfTwelve,epfSel]
    exact epg_high_4_12_0
  have hrate := epg_even_floor (k:=6) (by decide) hp (by decide) hh
  simpa only [show (2:ℕ)*6 = 12 by decide] using hrate

lemma epg_high_masked (hb : b=81 ∨ b=4 ∨ b=6 ∨ b=7)
    (hp : ∀ i < b, p i = epgTripleDigit b i) :
    epfRate b (fun x => ‖epfRay b p x‖^12 * epfVM b x) (1-epfMasked b) := by
  have hh : epgHighTarget b 6 1 (1-epfMasked b) := by
    rcases hb with rfl|rfl|rfl|rfl <;> norm_num [epfMasked,epfSel]
    · exact epg_high_81_12_1
    · exact epg_high_4_12_1
    · exact epg_high_6_12_1
    · exact epg_high_7_12_1
  have hrate := epg_even_raw (k:=6) (mode:=1) hb hp hh
  simpa only [show (2:ℕ)*6 = 12 by decide, show epgHighV b 1 = epfVM b from rfl] using hrate

lemma epg_high_aux (hp : ∀ i < 4, p i = epgTripleDigit 4 i) :
    epfRate 4 (fun x => ‖epfRay 4 p x‖^12 * epfVA 4 x) (1-0.98663) := by
  have hh : epgHighTarget 4 6 2 (1-0.98663) := by
    norm_num
    exact epg_high_4_12_2
  have hrate := epg_even_raw (k:=6) (mode:=2) (by decide) hp hh
  simpa only [show (2:ℕ)*6 = 12 by decide, show epgHighV 4 2 = epfVA 4 from rfl] using hrate

end EPGPressureHighResult

section EPGPressureAtom
open Finset
open scoped Classical
variable {b n m i c a r D R S T W : ℕ} {x s : ℝ} {p : ℕ → ℝ}

lemma epg_rational_le_neg (hb : 1 < b) (hs : 0 < S) (hm : 0 < m)
    (h : R^m*b^n ≤ S^m) (he : s*m ≤ (n:ℝ)) : (R/(S:ℝ)) ≤ (b:ℝ)^(-s) := by
  have hp : (1:ℝ)<b := by exact_mod_cast hb
  have hp' : (0:ℝ)<b := by linarith
  by_contra! hle
  have hh := pow_lt_pow_left₀ hle (by positivity) hm.ne'
  rw [div_pow,← Real.rpow_mul_natCast hp'.le,neg_mul,Real.rpow_neg hp'.le,
    inv_eq_one_div,div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at hh
  have hh' := Real.rpow_le_rpow_of_exponent_le hp.le he
  rw [Real.rpow_natCast] at hh'
  exact (not_lt_of_ge h) (by exact_mod_cast
    (hh.trans_le (mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ (R:ℝ)^m))))

lemma epg_atom_cmp (hb : b=81 ∨ b=4 ∨ b=6 ∨ b=7) :
    (if b=81 then (1136:ℝ)/16000 else 1/2) ≤ (b:ℝ)^(-epfAtom b) := by
  rcases hb with rfl|rfl|rfl|rfl <;> simp only [epfAtom,epfSel] <;> norm_num
  · have h := epg_rational_le_neg (b:=81) (S:=16000) (R:=1136) (m:=1000) (n:=601) (s:=0.601)
      (by decide) (by decide) (by decide) (by decide +kernel) (by norm_num)
    norm_num at h
    exact h
  · have h := epg_rational_le_neg (b:=4) (S:=2) (R:=1) (m:=1000) (n:=499) (s:=0.499)
      (by decide) (by decide) (by decide) (by decide +kernel) (by norm_num)
    norm_num at h
    exact h
  · have h := epg_rational_le_neg (b:=6) (S:=2) (R:=1) (m:=1000) (n:=386) (s:=0.386)
      (by decide) (by decide) (by decide) (by decide +kernel) (by norm_num)
    norm_num at h
    exact h
  · have h := epg_rational_le_neg (b:=7) (S:=2) (R:=1) (m:=1000) (n:=356) (s:=0.356)
      (by decide) (by decide) (by decide) (by decide +kernel) (by norm_num)
    norm_num at h
    exact h

lemma epg_atom_bound (hb : b=81 ∨ b=4 ∨ b=6 ∨ b=7)
    (hp : ∀ i < b, p i = epgTripleDigit b i) (i : ℕ) (hi : i < b) :
    p i ≤ (b:ℝ)^(-epfAtom b) := by
  rw [hp i hi]
  apply le_trans _ (epg_atom_cmp hb)
  by_cases h : b=81
  · have h' : epgTernaryMass i ≤ 1136 := by unfold epgTernaryMass;split_ifs <;> decide
    simp only [epgTripleDigit,ite_eq_left h]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h') (by norm_num)
  · unfold epgTripleDigit
    split_ifs <;> norm_num

end EPGPressureAtom

section EPGPressureFair
open Finset
open scoped Classical
variable {x a b c d X Y : ℝ}

noncomputable def epgFreq (x a : ℝ) := Real.cos (a*Real.pi*x)

lemma epg_freq_add (x : ℝ) (h : a+b=2*c) (h' : a-b=2*d) :
    epgFreq x a + epgFreq x b = 2*epgFreq x c * epgFreq x d := by
  unfold epgFreq
  rw [Real.cos_add_cos,← add_mul,← sub_mul,← add_mul,← sub_mul,h,h']
  ring_nf

lemma epg_ternary_fair (x : ℝ) :
    (epgFreq x 40 + epgFreq x 38 + (epgFreq x 34 + epgFreq x 32) +
      (epgFreq x 22 + epgFreq x 20) + (epgFreq x 16 + epgFreq x 14))/8 =
      epgFreq x 1 * epgFreq x 3 * epgFreq x 9 * epgFreq x 27 := by
  have he (a b c d : ℝ) (h : a+b=2*c) (h' : a-b=2*d) := epg_freq_add x h h'
  rw [he 40 38 39 1 (by norm_num) (by norm_num),he 34 32 33 1 (by norm_num) (by norm_num),
    he 22 20 21 1 (by norm_num) (by norm_num),he 16 14 15 1 (by norm_num) (by norm_num)]
  rw [show 2*epgFreq x 39*epgFreq x 1 + 2*epgFreq x 33*epgFreq x 1 +
      2*epgFreq x 21*epgFreq x 1 + 2*epgFreq x 15*epgFreq x 1 =
      ((epgFreq x 39+epgFreq x 33)+(epgFreq x 21+epgFreq x 15))*(2*epgFreq x 1) by ring,
    he 39 33 36 3 (by norm_num) (by norm_num),he 21 15 18 3 (by norm_num) (by norm_num)]
  rw [show 2*epgFreq x 36*epgFreq x 3 + 2*epgFreq x 18*epgFreq x 3 =
      (epgFreq x 36+epgFreq x 18)*(2*epgFreq x 3) by ring,
    he 36 18 27 9 (by norm_num) (by norm_num)]
  ring

lemma epg_ternary_error (x : ℝ) :
    |epgCosLaw epgTernaryMix x| ≤
      |epgFreq x 1| * |epgFreq x 3| * |epgFreq x 9| * |epgFreq x 27| + 732/8000 := by
  let Z := epgFreq x 1 * epgFreq x 3 * epgFreq x 9 * epgFreq x 27
  have he : |epgCosLaw epgTernaryMix x - Z| ≤ 732/8000 := by
    unfold Z
    rw [← epg_ternary_fair]
    have hh (a : ℝ) : -1 ≤ epgFreq x a ∧ epgFreq x a ≤ 1 := abs_le.mp (Real.abs_cos_le_one _)
    have h := And.intro (hh 40) (And.intro (hh 38) (And.intro (hh 34) (And.intro (hh 32)
      (And.intro (hh 22) (And.intro (hh 20) (And.intro (hh 16) (hh 14)))))))
    norm_num [epgCosLaw,epgTernaryMix,epgMixVal,epgMixTot,epgFreq] at h ⊢
    rw [abs_le]
    constructor <;> linarith only [h]
  rw [← abs_mul,← abs_mul,← abs_mul]
  change _ ≤ |Z| + _
  linarith only [he,abs_sub_abs_le_abs_sub (epgCosLaw epgTernaryMix x) Z]

noncomputable def epgCmp (x : ℝ) := (19+62*x)/81

lemma epg_cmp_nn (hx : 0 ≤ x) : 0 ≤ epgCmp x := by unfold epgCmp; positivity

lemma epg_cmp_pair (a b : ℝ) : epgCmp (a*b)^2 ≤ epgCmp (a^2)*epgCmp (b^2) := by
  unfold epgCmp
  linarith [sq_nonneg (a-b)]

lemma epg_cmp_prod (ha : 0 ≤ a) (_ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    a*b + 732/8000 ≤ 1.7*(epgCmp a * epgCmp b) := by
  unfold epgCmp
  linarith [mul_nonneg ha hb,mul_nonneg ha (sub_nonneg.mpr hb')]

lemma epg_cmp_four (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    (a*b*c*d + 732/8000)^2 ≤ 3*(epgCmp (a^2)*epgCmp (b^2)*epgCmp (c^2)*epgCmp (d^2)) := by
  have he := epg_cmp_prod (mul_nonneg ha hb) ((mul_le_of_le_one_left hb ha').trans hb')
    (mul_nonneg hc hd) ((mul_le_of_le_one_left hd hc').trans hd')
  rw [← mul_assoc] at he
  apply (pow_le_pow_left₀ (by positivity) he 2).trans
  rw [mul_pow,mul_pow,show epgCmp (a^2)*epgCmp (b^2)*epgCmp (c^2)*epgCmp (d^2) =
    (epgCmp (a^2)*epgCmp (b^2))*(epgCmp (c^2)*epgCmp (d^2)) by ring]
  exact mul_le_mul (by norm_num) (mul_le_mul (epg_cmp_pair _ _) (epg_cmp_pair _ _)
    (by positivity) (mul_nonneg (epg_cmp_nn (sq_nonneg _)) (epg_cmp_nn (sq_nonneg _))))
    (by positivity) (by norm_num)

end EPGPressureFair

section EPGPressureDominated
open Finset Filter
open scoped Classical Topology
variable {b n m i c a r D R S T W : ℕ} {x s : ℝ} {p : ℕ → ℝ}

lemma epg_cmp_single (x a : ℝ) :
    epgCmp (|epgFreq x a|^2) = epgSingle false (a*x) := by
  unfold epgCmp epgFreq epgSingle epfCos
  rw [sq_abs,show 2*Real.pi*(a*x)=2*(a*Real.pi*x) by ring,Real.cos_two_mul]
  norm_num
  ring

lemma epg_ternary_mask (x : ℝ) : |epgCosLaw epgTernaryMix x|^2 ≤ 3*epfVM 81 x := by
  have hh (a : ℝ) : |epgFreq x a| ≤ 1 := Real.abs_cos_le_one _
  have hs := epg_cmp_four (abs_nonneg _) (hh 1) (abs_nonneg _) (hh 3)
    (abs_nonneg _) (hh 9) (abs_nonneg _) (hh 27)
  apply (pow_le_pow_left₀ (abs_nonneg _) (epg_ternary_error x) 2).trans
  apply hs.trans
  simp only [epg_cmp_single]
  norm_num [epfVM,prod_range_succ,epgSingle]
  apply le_of_eq;ring

lemma epg_fair_mask (x : ℝ) : |epgCosLaw epgFairMix x|^2 ≤ epgSingle false x := by
  have h : |epgFreq x 1|^2 ≤ 1 :=
    (pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one _) 2).trans (by norm_num)
  have he : |epgFreq x 1|^2 ≤ epgCmp (|epgFreq x 1|^2) := by
    unfold epgCmp
    linarith
  rw [epg_cmp_single,one_mul] at he
  simpa [epgFreq,epgCosLaw,epgFairMix,epgMixVal,epgMixTot] using he

lemma epg_mask_bound (hb : b=81 ∨ b=4 ∨ b=6 ∨ b=7)
    (hp : ∀ i < b, p i = epgTripleDigit b i) (x : ℝ) :
    ‖epfRay b p x‖^2 ≤ (if b = 81 then 3 else 1) * epfVM b x := by
  rw [epg_root_norm hb hp]
  by_cases h : b=81
  · subst b
    exact epg_ternary_mask x
  · simp only [epgRootMix,ite_eq_right h,one_mul]
    simpa [epgSingle,epfVM,h] using epg_fair_mask x

lemma epg_dominated (hb : b=81 ∨ b=4 ∨ b=6 ∨ b=7)
    (hp : ∀ i < b, p i = epgTripleDigit b i) :
    ∀ᶠ τ in 𝓝 (0:ℝ), ∀ x, epfFloor b p τ x^2 ≤ (if b = 81 then 3 else 1) * epfVM b x := by
  filter_upwards [gt_mem_nhds (show (0:ℝ) < 1/100 by norm_num)] with τ hτ
  intro x
  rw [epfFloor]
  rcases le_total τ ‖epfRay b p x‖ with h|h
  · rw [max_eq_right h]
    exact epg_mask_bound hb hp x
  rw [max_eq_left h]
  have h₀ : 0 ≤ τ := (norm_nonneg _).trans h
  have hs := pow_le_pow_left₀ h₀ (le_of_lt (show τ < 1/100 from hτ)) 2
  have hl : (1/5:ℝ)^4 ≤ epfVM b x := by
    change _ ≤ epgMask false b x
    rw [epg_mask_prod]
    have hn : epgMultiplicity false b ≤ 4 := by unfold epgMultiplicity;split_ifs <;> decide
    apply le_trans _ (prod_le_prod₀ (f := fun _ => (1/5:ℝ)) (fun _ _ => by norm_num)
      (fun _ _ => (epg_single_range _ _).1))
    rw [prod_const,card_univ,Fintype.card_fin]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  split <;> linarith

end EPGPressureDominated

section EPGChordNat

def epcD : ℕ := 1000000000
def epcU : ℕ := 1000000000000000
def epcS : ℕ := epcD*epcU
def epcA : ℕ := 314159265359
def epcB : ℕ := 100000000000

def epcDouble (x : ℕ) := 2*x*(2*epcS-x)/epcS

def epcIter (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 => epcDouble (epcIter x n)

def epcStart (N i : ℕ) :=
  epcS*(epcA*i)^2/(2*(2^20*epcB*N)^2)

def epcAngle (N i : ℕ) :=
  epcIter (epcStart N (i % (2*N))) 20

def epcSmall (N : ℕ) : epgMix → Bool
  | [] => true
  | (a,_)::L => Nat.ble (6*a) N && epcSmall N L

def epcErr (N : ℕ) (L : epgMix) :=
  12*epcD*epgMixSq L / (8*N^2*epgMixTot L) + 4

end EPGChordNat

section EPGChordDouble
open Finset
open scoped Classical
variable {n m x a b i j N : ℕ} {u t δ : ℝ}

lemma epc_d : (epcD:ℝ)=1000000000 := by norm_num [epcD]
lemma epc_s : (epcS:ℝ)=1000000000000000000000000 := by norm_num [epcS,epcU,epcD]

lemma epc_div (a : ℕ) (hb : 0 < b) :
    (↑(a/b):ℝ) ≤ a/(b:ℝ) ∧ a/(b:ℝ) ≤ (↑(a/b):ℝ)+1 := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hp,div_le_iff₀' hp]
  exact ⟨by exact_mod_cast Nat.div_mul_le_self a b,by exact_mod_cast (Nat.lt_mul_div_succ a hb).le⟩

lemma epc_real_div (a : ℕ) (hb : 0 < b) :
    |(↑(a/b):ℝ)/epcS - (a/(b:ℝ))/epcS| ≤ 1/(epcS:ℝ) := by
  have hp : (0:ℝ) < epcS := by rw [epc_s];norm_num
  rw [← sub_div,abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  exact abs_le.mpr ⟨by linarith [epc_div a hb],by linarith [epc_div a hb]⟩

noncomputable def epcNorm (x : ℕ) := (x:ℝ)/epcS

lemma epc_double_size (hx : x ≤ 2*epcS) : epcDouble x ≤ 2*epcS := by
  have hs : 0 < epcS := by decide
  apply (Nat.div_le_div_right (show 2*x*(2*epcS-x) ≤ 2*epcS*epcS from ?_)).trans
  · rw [Nat.mul_div_cancel _ hs]
  · have h : (x:ℝ) ≤ 2*epcS := by exact_mod_cast hx
    have e : (2:ℝ)*x*(↑(2*epcS-x):ℝ) ≤ 2*epcS*epcS := by
      rw [Nat.cast_sub hx,Nat.cast_mul,Nat.cast_ofNat]
      linarith [sq_nonneg ((x:ℝ)-epcS)]
    exact_mod_cast e

lemma epc_double_val (hx : x ≤ 2*epcS) :
    |epcNorm (epcDouble x)-2*epcNorm x*(2-epcNorm x)| ≤ 1/(epcS:ℝ) := by
  have hs : 0 < epcS := by decide
  have he := epc_real_div (2*x*(2*epcS-x)) hs
  have ht : (↑(2*x*(2*epcS-x):ℕ):ℝ)/epcS/epcS = 2*epcNorm x*(2-epcNorm x) := by
    unfold epcNorm
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hx,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  rw [ht] at he
  exact he

noncomputable def epcUcos (t : ℝ) := 1-Real.cos t

lemma epc_advance (hx : x ≤ 2*epcS) (t : ℝ) :
    |epcNorm (epcDouble x)-epcUcos (2*t)| ≤ 1/(epcS:ℝ)+4*|epcNorm x-epcUcos t| := by
  have hs : (0:ℝ) < epcS := by rw [epc_s];norm_num
  have h₀ : 0 ≤ epcNorm x := div_nonneg (Nat.cast_nonneg _) hs.le
  have h₁ : epcNorm x ≤ 2 := (div_le_iff₀ hs).mpr (by exact_mod_cast hx)
  obtain ⟨h₂,h₃⟩ : 0 ≤ epcUcos t ∧ epcUcos t ≤ 2 := by
    unfold epcUcos
    constructor <;> linarith [abs_le.mp (Real.abs_cos_le_one t)]
  have he : 2*epcNorm x*(2-epcNorm x)-epcUcos (2*t) =
      (4-2*epcNorm x-2*epcUcos t) * (epcNorm x-epcUcos t) := by
    unfold epcUcos
    rw [Real.cos_two_mul]
    ring
  apply (abs_sub_le _ (2*epcNorm x*(2-epcNorm x)) _).trans
  apply add_le_add (epc_double_val hx)
  rw [he,abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _)

lemma epc_iter_error (hx : x ≤ 2*epcS) (t : ℝ) (n : ℕ) :
    epcIter x n ≤ 2*epcS ∧
    |epcNorm (epcIter x n)-epcUcos (2^n*t)|+1/epcS ≤
      4^n*(|epcNorm x-epcUcos t|+1/epcS) := by
  induction n with
  | zero => simpa [epcIter] using hx
  | succ n ih =>
    rw [epcIter,pow_succ',mul_assoc,pow_succ']
    refine ⟨epc_double_size ih.1,?_⟩
    have hs : (0:ℝ) < 1/epcS := by rw [epc_s];norm_num
    linarith only [epc_advance ih.1 (2^n*t),ih.2,hs]

end EPGChordDouble

section EPGChordAngle
open Finset
open scoped Classical
variable {n m x a b i j N : ℕ} {u t δ : ℝ}

noncomputable def epcArg (N i : ℕ) := (epcA:ℝ)/epcB * ((i:ℝ)/N)

lemma epc_arg (hN : 0 < N) (hi : i < 2*N) :
    0 ≤ epcArg N i ∧ epcArg N i ≤ 7 ∧
    |epcArg N i - Real.pi * (i/(N:ℝ))| ≤ 1/10000000000 := by
  have ha : (i:ℝ)/N ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hi.le)
  unfold epcArg
  have hb : (0:ℝ) ≤ i/(N:ℝ) := by positivity
  have hc : (epcA:ℝ)/epcB ≤ 7/2 := by norm_num [epcA,epcB]
  have he : |(epcA:ℝ)/epcB - Real.pi| ≤ 1/20000000000 := by
    dsimp [epcA,epcB]
    rw [abs_le]
    constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]
  refine ⟨mul_nonneg (by positivity) hb, (mul_le_mul hc ha hb (by norm_num)).trans (by norm_num),?_⟩
  rw [← sub_mul,abs_mul,abs_of_nonneg hb]
  exact (mul_le_mul he ha hb (by norm_num)).trans (by norm_num)

lemma epc_start (hN : 0 < N) (i : ℕ) :
    |epcNorm (epcStart N i) - (epcArg N i / 2^20)^2/2| ≤ 1/(epcS:ℝ) := by
  have hb : 0 < epcB := by decide
  have hs : 0 < epcS := by decide
  let a := epcS*(epcA*i)^2
  let b := 2*(2^20*epcB*N)^2
  have he : (a:ℝ)/b/epcS = (epcArg N i/2^20)^2/2 := by
    unfold a b epcArg
    push_cast
    field_simp
    <;> ring
  rw [← he]
  exact epc_real_div a (show 0 < b by unfold b;positivity)

lemma epc_approx (ht : 0 ≤ t) (ht' : t ≤ 7)
    (hx : |epcNorm x - (t/2^20)^2/2| ≤ 1/(epcS:ℝ)) :
    |epcNorm (epcIter x 20) - epcUcos t| ≤ 1/2000000000 := by
  have ht'' : |t/(2:ℝ)^20| ≤ 7/2^20 := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right ht' (by norm_num)
  have hc := Real.cos_bound (ht''.trans (by norm_num : (7:ℝ)/2^20 ≤ 1))
  have hs : (0:ℝ) < epcS := by rw [epc_s];norm_num
  have hx' : x ≤ 2*epcS := by
    have hu := (abs_le.mp hx).2
    have h₀ : epcNorm x ≤ 2 := by
      rw [epc_s] at hu
      linarith [pow_le_pow_left₀ (by positivity : 0 ≤ t/(2:ℝ)^20)
        (le_trans (le_abs_self _) ht'') 2]
    exact_mod_cast (div_le_iff₀ hs).mp h₀
  have he := (epc_iter_error hx' (t/2^20) 20).2
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)^20 ≠ 0)] at he
  have h₁ : |epcNorm x - epcUcos (t/2^20)| ≤
      1/(epcS:ℝ)+(7/2^20)^4*(5/96) := by
    apply (abs_sub_le _ ((t/2^20)^2/2) _).trans
    apply add_le_add hx
    rw [epcUcos,show (t/2^20)^2/2-(1-Real.cos (t/2^20)) =
      Real.cos (t/2^20) - (1-(t/2^20)^2/2) by ring]
    exact hc.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht'' 4) (by norm_num))
  rw [epc_s] at he h₁
  linarith only [he,h₁]

lemma epc_angle_mod (hN : 0 < N) (i : ℕ) :
    Real.cos (Real.pi*(i/(N:ℝ))) =
      Real.cos (Real.pi*((↑(i % (2*N)):ℝ)/N)) := by
  have he : Real.pi*(i/(N:ℝ)) =
      Real.pi*((↑(i % (2*N)):ℝ)/N) + (↑(i/(2*N)):ℝ)*(2*Real.pi) := by
    have h : (↑(i % (2*N)):ℝ) + 2*N*(↑(i/(2*N)):ℝ) = i := by
      exact_mod_cast Nat.mod_add_div i (2*N)
    field_simp
    linarith [congrArg (fun x : ℝ => Real.pi*x) h]
  rw [he,Real.cos_periodic.nat_mul]

lemma epc_angle (hN : 0 < N) (i : ℕ) :
    |(1-epcNorm (epcAngle N i)) - Real.cos (Real.pi*(i/(N:ℝ)))| ≤ 1/(epcD:ℝ) := by
  let r := i % (2*N)
  obtain ⟨hl,hu,he⟩ := epc_arg hN (show r < 2*N from Nat.mod_lt _ (by positivity))
  have ha := epc_approx hl hu (epc_start hN r)
  have hc := (Real.abs_cos_sub_cos_le _ _).trans he
  rw [epc_angle_mod hN]
  apply (abs_sub_le _ (Real.cos (epcArg N r)) _).trans
  apply (add_le_add _ hc).trans (show (1:ℝ)/2000000000+1/10000000000 ≤ 1/(epcD:ℝ)
    by rw [epc_d];norm_num)
  unfold epcUcos at ha
  change |(1-epcNorm (epcIter (epcStart N r) 20)) - _| ≤ _
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ha]

end EPGChordAngle
