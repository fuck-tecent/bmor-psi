import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportDivisors

/- ShortAbsorb -/
namespace Chowla02
open Finset Polynomial

/-- Cancel all lengths in a power inequality before extracting a root. -/
theorem shortAbsorb {A B L Z U C E : ℝ} {p : ℕ}
    (ha : 0 < A) (hb : 0 < B) (hl : 0 < L) (hz : 0 ≤ Z) (hc : 0 ≤ C) (hp : 0 < p)
    (hs : Z ≤ B) (he : Z^p*E ≤ A*L)
    (h : L * (max 0 (B*U-A*C))^p ≤ A^(p-1) * B^p * E) :
    U*Z ≤ (C+1)*A := by
  have hx : max 0 (B*U-A*C)*Z ≤ A*B := by
    apply le_of_pow_le_pow_left₀ (by omega : p ≠ 0) (by positivity)
    apply (mul_le_mul_iff_right₀ hl).mp
    rw [mul_pow, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right h (pow_nonneg hz p)).trans ?_
    rw [mul_assoc, mul_comm E]
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ A^(p-1)*B^p)).trans_eq ?_
    rw [mul_pow, show A^p = A^(p-1)*A by rw [← pow_succ, Nat.sub_add_cancel hp]]
    ring
  apply (mul_le_mul_iff_right₀ hb).mp
  have h₁ := (mul_le_mul_of_nonneg_right (le_max_right 0 (B*U-A*C)) hz).trans hx
  have h₂ := mul_le_mul_of_nonneg_left hs (show 0 ≤ A*C by positivity)
  linarith only [h₁,h₂]

theorem shortSqrt {d a : ℕ} (h : d ≤ 2*a) :
    Real.sqrt ((3:ℝ)^d) ≤ 3^a := by
  apply (Real.sqrt_le_iff).mpr
  rw [← pow_mul, mul_comm a 2]
  exact ⟨by positivity,pow_le_pow_right₀ (by norm_num) h⟩

end Chowla02

/- ShortBudget -/
namespace Chowla02
open Finset Polynomial

variable {m t d r s : ℕ}

theorem shortDegreeBudget (hl : 6*t ≤ d) (hu : d+8*t ≤ 4*m) :
    t + (m+(m-t)-d) + (t/2+t/2) + (d+1)/2 ≤ m + (m-2*t) := by
  omega

theorem shortCost (hr : 0 < r) (hm : m ≤ r*t) (hl : 6*t ≤ d) (hu : d+8*t ≤ 4*m)
    {K : ℝ} (hk : 0 ≤ K) (hc : ((2:ℝ)^s+1)*K ≤ 3^(t/2)) :
    ((3:ℝ)^(t/(2*r)))^(2*r) *
      (3^(m+(m-t)-d) * (2^s+3^(m/(2*r))) * K * Real.sqrt (3^d)) ≤
      3^m * 3^(m-2*t) := by
  have he : m/(2*r) ≤ t/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    apply (Nat.mul_le_mul_right_iff hr).mp
    rw [Nat.mul_assoc]
    exact (Nat.div_mul_le_self m (2*r)).trans (hm.trans_eq (Nat.mul_comm _ _))
  have hd : ((2:ℝ)^s+3^(m/(2*r))) * K ≤ 3^(t/2+t/2) := by
    have hi : (1:ℝ) ≤ 3^(t/2) := one_le_pow₀ (by norm_num)
    calc
      _ ≤ ((2:ℝ)^s*3^(t/2)+3^(t/2)) * K := mul_le_mul_of_nonneg_right
        (add_le_add (le_mul_of_one_le_right (by positivity) hi)
          (pow_le_pow_right₀ (by norm_num) he)) hk
      _ = ((2:ℝ)^s+1)*K * 3^(t/2) := by ring
      _ ≤ _ := by rw [pow_add]; exact mul_le_mul_of_nonneg_right hc (by positivity)
  have h₁ : ((3:ℝ)^(t/(2*r)))^(2*r) ≤ 3^t := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self t (2*r))
  have h₂ := shortSqrt (d := d) (a := (d+1)/2) (by omega)
  rw [mul_assoc (3^(m+(m-t)-d) : ℝ) (2^s+3^(m/(2*r)))]
  refine (mul_le_mul h₁ (mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity))
    h₂ (by positivity) (by positivity)) (by positivity) (by positivity)).trans ?_
  simp only [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by have := shortDegreeBudget hl hu; omega)

end Chowla02

/- ShortMod -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {m t r : ℕ} {S : Finset R3} [Fintype (V3 m)]

theorem shortMod_collision (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hne : S.Nonempty) (hr : 0 < r) (hn : divThreshold 2 (2*r) ≤ m)
    (B₀ : Submodule (ZMod 3) (V3 (m-t))) [Fintype B₀] (c : R3) :
    ((shortCollisions (∏ P ∈ S,P) c (shortGoodPairs m t B₀ S)).card : ℝ) ≤
      (3:ℝ)^m * Fintype.card B₀ * (3^(m+(m-t)-(∏ P ∈ S,P).natDegree) *
        (2^S.card+3^(m/(2*r)))) := by
  have hD (U : R3) (hu : U ∈ basisBox (m+(m-t))) (hz : U ≠ 0) :
      (shortDivs (m-t) U).card ≤ 3^(m/(2*r)) := by
    have hd := (natDegree_lt_iff_degree_lt hz).mpr ((basisBox_mem _ _).mp hu)
    exact divUniform (by decide) (by omega) hn hz (by omega) (fun _ hb => (mem_filter.mp hb).2)
  have he := shortGood_collision m t B₀ hS hne c hD
  norm_cast
  refine he.trans ?_
  let d := (∏ P ∈ S,P).natDegree
  rw [mul_add (3^(m+(m-t)-d) : ℕ), mul_add ((3:ℕ)^m * Fintype.card B₀)]
  apply Nat.add_le_add
  · rw [pow_add]
    have hx : (3:ℕ)^(m-t-d) ≤ 3^(m+(m-t)-d) := Nat.pow_le_pow_right (by decide) (by omega)
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hx))).trans_eq ?_
    ring
  · exact le_of_eq (by ring)

end Chowla02

/- ShortPower -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  {m t r : ℕ} [Fintype (V3 m)] [Fintype (V3 t)]

theorem shortPower
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ 2*t ≤ P.natDegree)
    (hne : S.Nonempty) (c : R3) (χ : AddChar (V3 m) ℂ)
    (hr : 0 < r) (hn : divThreshold 2 (2*r) ≤ m)
    (hm : 2*m ≤ r*t) (hl : 6*t ≤ (∏ P ∈ S,P).natDegree)
    (hu : (∏ P ∈ S,P).natDegree + 8*t ≤ 4*m)
    (hc : ((2:ℝ)^S.card+1)*(S.card * (r:ℝ)^(2*r)+(33*(r:ℝ))^S.card) ≤ 3^(t/2)) :
    ‖∑ w : V3 m, χ w * shortSingle S c w‖ * 3^(t/(2*r)) ≤ (S.card+1:ℝ) * 3^m := by
  obtain ⟨B,_,hb,hB⟩ := shortTwist m t χ
  let _ := boxFintype (m-t)
  let _ : Fintype B := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hb
  let N := (3:ℝ)^m * Fintype.card B
  let T := shortGoodPairs m t B S
  let d := (∏ P ∈ S,P).natDegree
  let K := (S.card:ℝ) * (r:ℝ)^(2*r)+(33*(r:ℝ))^S.card
  let J := (3:ℝ)^(m+(m-t)-d) * (2^S.card+3^(m/(2*r)))
  let U := ‖∑ w : V3 m, χ w * shortSingle S c w‖
  have hn0 : 0 < N := by unfold N; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have hJ : 0 ≤ J := by unfold J; positivity
  have hT : (T.card:ℝ) ≤ N := by
    unfold T N
    exact_mod_cast shortGoodPairs_card m t B S
  have hf (P : R3) (hp : P ∈ S) : P.Monic ∧ Irreducible P :=
    ⟨(hS P hp).1,(hS P hp).2.1⟩
  have ha := shortCombine χ B hB (shortSingle S c) (shortSingle_bound S c)
    (show 2*t ≤ m by omega) (show t ≤ 2*t by omega) (by omega) hb
    (S := S) (fun P hp => ⟨(hf P hp).1.ne_zero,(hS P hp).2.2⟩)
    (shortResidue S c) (shortOne S t) (fun w b h =>
      (shortSingle_inner S c w b.val (fun P hp hv => h
        (mem_filter.mpr ⟨mem_univ _,P,hp,hv⟩))).le) r hr
  have hmo : (∑ x, |shortOne S t x|^(2*r)) ≤
      (3:ℝ)^(t*(2*r))*K*Real.sqrt (3^d) :=
    shortOneMoment S t r (fun P hp => (hf P hp).1)
      (fun P hp => by have := (hS P hp).2.2; omega) (by rw [mul_assoc]; omega)
  have hco : (((T ×ˢ T).filter fun z =>
      shortResidue S c z.1 = shortResidue S c z.2).card:ℝ) ≤ N * J := by
    rw [shortResidue_collisions (T := T) hf shortGood_unit c]
    exact shortMod_collision hf hne hr hn B c
  have hE : ((3:ℝ)^(t/(2*r)))^(2*r) * (J*K*Real.sqrt (3^d)) ≤ N*1 := by
    rw [mul_one]
    refine (shortCost hr (by omega : m ≤ r*t) hl hu hK hc).trans ?_
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (by positivity)
  have hpow : 1 * (max 0 ((3:ℝ)^t * (U * Fintype.card B) - N * S.card))^(2*r) ≤
      N^(2*r-1)*((3:ℝ)^t)^(2*r)*(J*K*Real.sqrt (3^d)) := by
    simp only [Nat.add_sub_cancel] at ha
    rw [one_mul, show (3:ℝ)^t * (U * Fintype.card B) = 3^t * Fintype.card B * U by ring,
      show N * S.card = (3:ℝ)^m * S.card * Fintype.card B by unfold N; ring]
    refine ha.trans ((mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hT _) hco
      (by positivity) (by positivity)) hmo (sum_nonneg fun _ _ => by positivity)
        (by positivity)).trans_eq ?_)
    rw [← mul_assoc (N^(2*r-2)), ← pow_succ, show 2*r-2+1 = 2*r-1 by omega, pow_mul]
    ring
  have hres := shortAbsorb hn0 (by positivity) (by norm_num) (by positivity) (by positivity)
    (by omega) (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self _ _)) hE hpow
  apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < Fintype.card B)).mp
  rw [mul_right_comm, mul_assoc ((S.card:ℝ)+1)]
  exact hres

end Chowla02

/- ShortFixed -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- Uniform upper bound for the moment cost when there are at most r factors. -/
def shortFixedCost (r : ℕ) : ℕ :=
  (2^r + 1) * (r * r^(2*r) + (33*r)^r)

noncomputable def shortFixedConst (r : ℕ) : ℝ :=
  (r : ℝ) + 1 + 3 ^ (max (divThreshold 2 (2*r)) (shortFixedCost r))

theorem shortFixedConst_pos (r : ℕ) : 0 < shortFixedConst r := by
  unfold shortFixedConst
  positivity

theorem shortFixedExponent {m t r : ℕ} (hr : 0 < r) (hm : 2*m ≤ r*t) :
    m/(r*r) ≤ t/(2*r) ∧ t/(2*r) ≤ t/2 := by
  constructor
  · apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2*r)).mpr
    apply (Nat.mul_le_mul_right_iff hr).mp
    calc
      _ = 2 * (m/(r*r) * (r*r)) := by ring
      _ ≤ 2*m := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
      _ ≤ t*r := hm.trans_eq (Nat.mul_comm _ _)
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    exact (Nat.mul_le_mul_left _ (show 2 ≤ 2*r by omega)).trans
      (Nat.div_mul_le_self _ _)

theorem shortFixedCard {S : Finset R3} {m t r : ℕ}
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ 2*t ≤ P.natDegree)
    (ht : 0 < t) (hm : 2*m ≤ r*t) (hu : (∏ P ∈ S,P).natDegree + 8*t ≤ 4*m) :
    S.card ≤ r := by
  apply (Nat.mul_le_mul_right_iff (by omega : 0 < 2*t)).mp
  calc
    _ = ∑ _P ∈ S, 2*t := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ P ∈ S, P.natDegree := sum_le_sum fun P hp => (hS P hp).2.2
    _ = (∏ P ∈ S, P).natDegree :=
      (natDegree_prod S (fun P => P) (fun P hp => (hS P hp).1.ne_zero)).symm
    _ ≤ 2*(r*t) := by omega
    _ = r*(2*t) := by ring

theorem shortFixedCost_le {r s t : ℕ} (hr : 0 < r) (hs : s ≤ r)
    (ht : shortFixedCost r ≤ t/2) :
    ((2:ℝ)^s+1)*(s * (r:ℝ)^(2*r)+(33*(r:ℝ))^s) ≤ 3^(t/2) := by
  have h : (2^s+1)*(s*r^(2*r)+(33*r)^s) ≤ (3:ℕ)^(t/2) := by
    refine le_trans ?_ (ht.trans (Nat.lt_pow_self (by decide : 1 < 3)).le)
    exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hs) _)
      (Nat.add_le_add (Nat.mul_le_mul_right _ hs) (Nat.pow_le_pow_right (by omega) hs))
  exact_mod_cast h

section
variable (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  {m t r : ℕ} [Fintype (V3 m)]

theorem shortFixedTrivial (c : R3) (χ : AddChar (V3 m) ℂ) :
    ‖∑ w : V3 m, χ w * shortSingle S c w‖ ≤ (3:ℝ)^m := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, χ.norm_apply, one_mul]
  refine (sum_le_sum (fun w _ => shortSingle_bound S c w)).trans ?_
  rw [sum_const, card_univ, degreeLT_card_three, nsmul_eq_mul, mul_one,
    Nat.cast_pow, Nat.cast_ofNat]

/-- A fixed moment order gives a uniform power saving, including the finite
initial range and the degenerate case t = 0. -/
theorem shortFixedBound
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ 2*t ≤ P.natDegree)
    (hne : S.Nonempty) (c : R3) (χ : AddChar (V3 m) ℂ)
    (hr : 0 < r) (hm : 2*m ≤ r*t) (hl : 6*t ≤ (∏ P ∈ S,P).natDegree)
    (hu : (∏ P ∈ S,P).natDegree + 8*t ≤ 4*m) :
    ‖∑ w : V3 m, χ w * shortSingle S c w‖ * 3^(m/(r*r)) ≤ shortFixedConst r * 3^m := by
  let n := max (divThreshold 2 (2*r)) (shortFixedCost r)
  by_cases h : m/(r*r) ≤ n
  · rw [mul_comm (shortFixedConst r)]
    refine mul_le_mul (shortFixedTrivial S c χ) ?_ (by positivity) (by positivity)
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) h).trans
      (le_add_of_nonneg_left (by positivity))
  obtain ⟨he,he'⟩ := shortFixedExponent hr hm
  have hn : divThreshold 2 (2*r) ≤ m :=
    (le_max_left _ _).trans ((le_of_not_ge h).trans (Nat.div_le_self _ _))
  have ht : shortFixedCost r < t/2 :=
    lt_of_le_of_lt (le_max_right _ _) ((lt_of_not_ge h).trans_le (he.trans he'))
  have hs := shortFixedCard hS (by omega) hm hu
  let _ := boxFintype t
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) he)
    (norm_nonneg _)).trans ?_
  refine (shortPower S hS hne c χ hr hn hm hl hu (shortFixedCost_le hr hs ht.le)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (add_le_add_left (show (S.card : ℝ) ≤ r by exact_mod_cast hs) 1).trans
    (le_add_of_nonneg_right (by positivity))

end

theorem shortFixed {r : ℕ} (hr : 0 < r) :
    ∃ Cr : ℝ, 0 < Cr ∧ ∀ {m t : ℕ} [Fintype (V3 m)] (S : Finset R3)
      [∀ P : S, Fact (Irreducible P.val)] [∀ P : S, Fintype (AdjoinRoot P.val)]
      [∀ P : S, DecidableEq (AdjoinRoot P.val)],
      (∀ P ∈ S, P.Monic ∧ Irreducible P ∧ 2*t ≤ P.natDegree) → S.Nonempty →
      ∀ (c : R3) (χ : AddChar (V3 m) ℂ), 2*m ≤ r*t →
        6*t ≤ (∏ P ∈ S,P).natDegree → (∏ P ∈ S,P).natDegree + 8*t ≤ 4*m →
        ‖∑ w : V3 m, χ w * shortSingle S c w‖ * 3^(m/(r*r)) ≤ Cr * 3^m := by
  refine ⟨shortFixedConst r, shortFixedConst_pos r, ?_⟩
  intro m t _ S _ _ _ hS hne c χ hm hl hu
  exact shortFixedBound S hS hne c χ hr hm hl hu

end Chowla02

/- Local source credit: Chowla02, Task02ShortPower.lean. The proof text is included here. -/
