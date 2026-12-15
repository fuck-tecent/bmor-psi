import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportShortPower
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportShifted

/- DiffCost -/
namespace Chowla02

variable {m t W d r s : ℕ}

/-- Both ends of the modulus window leave room for the rounded exponents,
including when the excess length m + (m - t) - d is truncated to zero. -/
theorem diffDegreeBudget (ht : t ≤ m) (hl : W ≤ d) (hu : d+2*t+W ≤ 4*m) :
    W/4 + (m+(m-t)-d) + (W/8+W/8) + (d+1)/2 ≤ m+(m-t) := by
  omega

theorem diffCost (hr : 0 < r) (hm : 2*m ≤ r*W) (ht : t ≤ m)
    (hl : W ≤ d) (hu : d+2*t+W ≤ 4*m)
    {K : ℝ} (hk : 0 ≤ K) (hc : ((2:ℝ)^s+1)*K ≤ 3^(W/8)) :
    ((3:ℝ)^(W/(8*r)))^(2*r) *
      (3^(m+(m-t)-d) * (2^s+3^(m/(4*r))) * K * Real.sqrt (3^d)) ≤
      3^m * 3^(m-t) := by
  have he : m/(4*r) ≤ W/8 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr
    apply (Nat.mul_le_mul_right_iff hr).mp
    calc
      _ = 2 * (m/(4*r) * (4*r)) := by ring
      _ ≤ 2*m := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
      _ ≤ W*r := hm.trans_eq (Nat.mul_comm _ _)
  have hd : ((2:ℝ)^s+3^(m/(4*r))) * K ≤ 3^(W/8+W/8) := by
    have hi : (1:ℝ) ≤ 3^(W/8) := one_le_pow₀ (by norm_num)
    calc
      _ ≤ ((2:ℝ)^s*3^(W/8)+3^(W/8)) * K := mul_le_mul_of_nonneg_right
        (add_le_add (le_mul_of_one_le_right (by positivity) hi)
          (pow_le_pow_right₀ (by norm_num) he)) hk
      _ = ((2:ℝ)^s+1)*K * 3^(W/8) := by ring
      _ ≤ _ := by rw [pow_add]; exact mul_le_mul_of_nonneg_right hc (by positivity)
  have h₁ : ((3:ℝ)^(W/(8*r)))^(2*r) ≤ 3^(W/4) := by
    rw [← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    rw [Nat.mul_assoc, show 2*r*4 = 8*r by ring]
    exact Nat.div_mul_le_self _ _
  have h₂ := shortSqrt (d := d) (a := (d+1)/2) (by omega)
  rw [mul_assoc (3^(m+(m-t)-d) : ℝ) (2^s+3^(m/(4*r)))]
  refine (mul_le_mul h₁ (mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity))
    h₂ (by positivity) (by positivity)) (by positivity) (by positivity)).trans ?_
  simp only [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by have := diffDegreeBudget ht hl hu; omega)

end Chowla02

/- DiffNormalize -/
namespace Chowla02

/-- Normalize the collision and complete moment estimate against the original
pair count. No division by the good pair count or the scaling factor is needed. -/
theorem diffNormalize {A Z U ρ C M E F N : ℝ} {p : ℕ}
    (ha : 0 < A) (hz : 0 ≤ Z) (hr : 0 ≤ ρ) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (hN : 0 ≤ N) (hna : N ≤ A) (hp : 2 ≤ p) (hF : 0 ≤ F) (hco : C ≤ A*F)
    (he : Z^p * (F*M) ≤ A) (he' : ρ*Z ≤ E)
    (h : (max 0 (U-ρ*N))^p ≤ N^(p-2)*C*M) : U*Z ≤ (E+1)*A := by
  have hx : max 0 (U-ρ*N)*Z ≤ A := by
    apply le_of_pow_le_pow_left₀ (by omega : p ≠ 0) ha.le
    rw [mul_pow]
    calc
      _ ≤ N^(p-2)*C*M*Z^p := mul_le_mul_of_nonneg_right h (pow_nonneg hz _)
      _ ≤ A^(p-2)*(A*F)*M*Z^p := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hz _)
        apply mul_le_mul_of_nonneg_right _ hm
        exact mul_le_mul (pow_le_pow_left₀ hN hna _) hco hc (by positivity)
      _ = A^(p-2)*A*(Z^p*(F*M)) := by ring
      _ ≤ A^(p-2)*A*A := mul_le_mul le_rfl he
        (mul_nonneg (pow_nonneg hz _) (mul_nonneg hF hm)) (by positivity)
      _ = A^p := by rw [← pow_succ, ← pow_succ, show p-2+1+1 = p by omega]
  have hu := (mul_le_mul_of_nonneg_right (le_max_right 0 (U-ρ*N)) hz).trans hx
  have hb : ρ*Z*N ≤ E*A := mul_le_mul he' hna hN ((mul_nonneg hr hz).trans he')
  linarith only [hu, hb]

end Chowla02

/- DiffTop -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

noncomputable def diffPairs (m t : ℕ) [Fintype (V3 m)] [Fintype (V3 (m-t))]
    (S : Finset R3) : Finset (R3 × R3) :=
  shortGoodPairs m t (⊤ : Submodule (ZMod 3) (V3 (m-t))) S

theorem diffTop_card (n : ℕ) [Fintype (V3 n)] :
    Fintype.card (⊤ : Submodule (ZMod 3) (V3 n)) = 3^n := by
  let e : (⊤ : Submodule (ZMod 3) (V3 n)) ≃ V3 n :=
    ⟨fun x => x.val, fun x => ⟨x,Submodule.mem_top⟩, fun _ => rfl, fun _ => rfl⟩
  exact (Fintype.card_congr e).trans (degreeLT_card_three n)

theorem diffPairs_card (m t : ℕ) [Fintype (V3 m)] [Fintype (V3 (m-t))] (S : Finset R3) :
    ((diffPairs m t S).card : ℝ) ≤ (3:ℝ)^m * 3^(m-t) := by
  have h := shortGoodPairs_card m t (⊤ : Submodule (ZMod 3) (V3 (m-t))) S
  rw [diffTop_card] at h
  unfold diffPairs
  exact_mod_cast h

/-- The full multiplier space permits the collision bound at divisor
parameter 4r, by applying the short estimate with parameter 2r. -/
theorem diffPairs_collision {S : Finset R3} {m r : ℕ} (t : ℕ)
    [Fintype (V3 m)] [Fintype (V3 (m-t))]
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hne : S.Nonempty) (hr : 0 < r)
    (hn : divThreshold 2 (4*r) ≤ m) (c : R3) :
    ((shortCollisions (∏ P ∈ S,P) c (diffPairs m t S)).card : ℝ) ≤
      (3:ℝ)^m * 3^(m-t) * (3^(m+(m-t)-(∏ P ∈ S,P).natDegree) *
        (2^S.card + 3^(m/(4*r)))) := by
  have he : 2*(2*r) = 4*r := by omega
  have h := shortMod_collision (m := m) (t := t) (r := 2*r) hS hne (by omega)
    (by rw [he]; exact hn) (⊤ : Submodule (ZMod 3) (V3 (m-t))) c
  rw [diffTop_card, he, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

end Chowla02

/- DiffBudget -/
namespace Chowla02
open Finset Polynomial
open scoped BigOperators Classical

variable {J : Type} [Fintype J] [DecidableEq J] {W t m r : ℕ}
  [Fintype (V3 W)] (S : Finset R3)

theorem diffBad_ratio (Q : J → R3)
    (hS : ∀ P ∈ S, Irreducible P) (hq : ∀ P ∈ S, ∀ j, IsCoprime P (Q j))
    (hWP : ∀ P ∈ S, W ≤ P.natDegree) (r : ℕ) :
    ((diffBad S W Q).card:ℝ)/Fintype.card (J → V3 W) * 3^(W/(8*r)) ≤
      (S.card:ℝ)*4^Fintype.card J := by
  have hh : ((diffBad S W Q).card:ℝ) * 3^W ≤
      (S.card:ℝ)*(4^Fintype.card J * Fintype.card (J → V3 W)) := by
    unfold diffBad
    exact_mod_cast diffCollision_union W hS Q hq le_rfl hWP
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card (J → V3 W)),
    mul_assoc]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
    (Nat.div_le_self _ _)) (Nat.cast_nonneg _)).trans hh

variable [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  [Nonempty J] [Fintype (V3 t)] [Fintype (V3 m)] [Fintype (V3 (m-t))]

theorem diffPower (Q : J → R3)
    (hQ : ∀ j, (Q j).natDegree + W ≤ t)
    (G : J → R3 → ℂ) (hG : ∀ j x, ‖G j x‖ ≤ 1)
    (hp : ∀ j x y, Q j ∣ x-y → G j x = G j y)
    (χ : (R3 × R3) → AddChar (V3 t) ℂ) (c : R3)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hne : S.Nonempty)
    (hq : ∀ P ∈ S, ∀ j, IsCoprime P (Q j))
    (hWt : W ≤ t) (hWP : ∀ P ∈ S, W ≤ P.natDegree)
    (hr : 0 < r) (hn : divThreshold 2 (4*r) ≤ m) (hm : 2*m ≤ r*W) (ht : t ≤ m)
    (hl : W ≤ (∏ P ∈ S,P).natDegree) (hu : (∏ P ∈ S,P).natDegree+2*t+W ≤ 4*m)
    (hc : ((2:ℝ)^S.card + 1) *
      ((S.card:ℝ)*((r:ℝ)*3^Fintype.card J)^(2*r)+(33*(r:ℝ)*2^Fintype.card J)^S.card) ≤
      3^(W/8)) :
    (∑ z ∈ diffPairs m t S, diffInner S t c G χ z^(2^Fintype.card J)) * 3^(W/(8*r)) ≤
      (S.card*4^Fintype.card J+1:ℝ) * (3^m * 3^(m-t)) := by
  let T := diffPairs m t S
  have hs (z) (hz : z ∈ T) := shortGood_unit z hz
  have hd : (∏ P ∈ S,P).natDegree ≤ 2*r*W := by rw [mul_assoc]; omega
  have h := diffPhysical S T Q hQ G hG hp χ c r hr hS hs hWt hWP hd
  have hc' := diffCost hr hm ht hl hu (by positivity) hc
  have hE := diffBad_ratio S Q (fun P hP => (hS P hP).2) hq hWP r
  refine diffNormalize (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (diffPairs_card m t S) (by omega) (by positivity)
    (diffPairs_collision t hS hne hr hn c) ?_ hE h
  simpa only [mul_assoc] using hc'

end Chowla02

/- DiffRoot -/
namespace Chowla02
open Finset

/-- Pass a power saving from a nonnegative moment to the first moment.
The estimate also holds when T is empty or the size bound N vanishes. -/
theorem diffRoot {X : Type} (T : Finset X) (U : X → ℝ) {N E : ℝ} {p k : ℕ}
    (hU : ∀ x ∈ T, 0 ≤ U x) (hp : 0 < p) (he : 1 ≤ E) (hn : (T.card:ℝ) ≤ N)
    (h : (∑ x ∈ T, U x^p)*(3:ℝ)^k ≤ E*N) :
    (∑ x ∈ T, U x)*(3:ℝ)^(k/p) ≤ E*N := by
  have hc : (T.card : ℝ) ≤ E*N :=
    hn.trans (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans hn) he)
  have hj := pow_sum_le_card_mul_sum_pow (s := T) (f := U) hU (p-1)
  rw [Nat.sub_add_cancel hp] at hj
  apply le_of_pow_le_pow_left₀ hp.ne' ((Nat.cast_nonneg _).trans hc)
  rw [mul_pow, ← pow_mul]
  have hz : (3:ℝ)^(k/p*p) ≤ 3^k :=
    pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self k p)
  refine (mul_le_mul_of_nonneg_left hz (pow_nonneg (sum_nonneg hU) p)).trans ?_
  refine (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ (3:ℝ)^k)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (T.card:ℝ)^(p-1))).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc _)
    ((Nat.cast_nonneg _).trans hc)).trans_eq ?_
  rw [← pow_succ, Nat.sub_add_cancel hp]

end Chowla02

/- DiffInput -/
namespace Chowla02
open Polynomial Finset
open scoped Classical BigOperators

variable {J : Type} [Fintype J] {m t : ℕ}

noncomputable def diffTwist (t : ℕ) (χ : AddChar (V3 m) ℂ) (z : R3 × R3) :
    AddChar (V3 t) ℂ :=
  if h : z.2 ∈ V3 (m-t) then χ.compAddMonoidHom (diffAdd m t ⟨z.2,h⟩) else 0

theorem diffTwist_apply (χ : AddChar (V3 m) ℂ) (w : V3 m) (b : V3 (m-t)) (a : V3 t) :
    diffTwist t χ (w.val,b.val) a = χ (shortMul m t a b) := by
  rw [diffTwist, dite_eq_left b.property]
  rfl

variable (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]

noncomputable def diffWeighted (c : R3) (G : J → R3 → ℂ)
    (χ : AddChar (V3 m) ℂ) (w : V3 m) : ℂ :=
  χ w * ((∏ j, G j w.val) * shortSingle S c w)

theorem diffWeighted_unit [Fintype (V3 m)] (c : R3) (G : J → R3 → ℂ)
    (χ : AddChar (V3 m) ℂ) (hG : ∀ j x, ‖G j x‖ ≤ 1) (w : V3 m) :
    ‖diffWeighted S c G χ w‖ ≤ 1 := by
  rw [diffWeighted, norm_mul, χ.norm_apply, one_mul, norm_mul, norm_prod]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (shortSingle_bound S c w)
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => hG j _

theorem diffWeighted_shift [Fintype (V3 m)] [Fintype (V3 t)] (c : R3) (G : J → R3 → ℂ)
    (χ : AddChar (V3 m) ℂ) (w : V3 m) (b : V3 (m-t)) (hb : ∀ P ∈ S, ¬P ∣ b.val) :
    ‖∑ a : V3 t, diffWeighted S c G χ (w + shortMul m t a b)‖ =
      (3:ℝ)^t * diffInner S t c G (diffTwist t χ) (w.val,b.val) := by
  have h (P : S) : AdjoinRoot.mk P.val b.val ≠ 0 :=
    fun he => hb P.val P.property (AdjoinRoot.mk_eq_zero.mp he)
  let K : ℝ := ∏ P : S, (quadraticChar (AdjoinRoot P.val) (AdjoinRoot.mk P.val b.val) : ℝ)
  have hk : |K| = 1 := by
    unfold K
    rw [Finset.abs_prod]
    exact prod_eq_one fun P _ => by simpa only [pow_one] using shortRatio_unit (h P) 1
  let F (a : V3 t) := diffTwist t χ (w.val,b.val) a *
    ((∏ j, G j (w.val+a.val*b.val)) * (diffRow S (shortResidue S c (w.val,b.val)) a : ℂ))
  have hh (a : V3 t) : diffWeighted S c G χ (w+shortMul m t a b) = χ w * K * F a := by
    simp only [F, diffTwist_apply, diffWeighted, χ.map_add_eq_mul,
      Submodule.coe_add, shortSingle, shortMul]
    simp_rw [fun P : S => shortRatio_term (h P) w.val a.val c, Int.cast_mul,
      prod_mul_distrib, Complex.ofReal_mul]
    unfold K diffRow shortResidue
    ac_rfl
  simp_rw [hh]
  rw [← mul_sum, norm_mul, norm_mul, χ.norm_apply, Complex.norm_real, Real.norm_eq_abs,
    hk, one_mul, one_mul]
  change ‖∑ a, F a‖ = (3:ℝ)^t * ‖𝔼 a, F a‖
  rw [expect_eq_sum_div_card, norm_div, Complex.norm_natCast, card_univ, degreeLT_card_three,
    Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity : (3:ℝ)^t ≠ 0)]

end Chowla02

/- DiffOuter -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- Remove the common amplification factors after estimating the good
and exceptional multiplier contributions separately. -/
theorem diffOuter_algebra {A B M Z F U D E S : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hm : 0 ≤ M) (hz : 0 ≤ Z)
    (ht : A*B*F ≤ A*U + M*A*D) (hs : U*Z ≤ E*(M*B)) (hd : D*Z ≤ S*B) :
    F*Z ≤ (E+S)*M := by
  apply (mul_le_mul_iff_right₀ (mul_pos ha hb)).mp
  calc
    A*B*(F*Z) = A*B*F*Z := (mul_assoc _ _ _).symm
    _ ≤ (A*U + M*A*D)*Z := mul_le_mul_of_nonneg_right ht hz
    _ = A*(U*Z) + M*A*(D*Z) := by rw [add_mul, mul_assoc, mul_assoc (M*A)]
    _ ≤ A*(E*(M*B)) + M*A*(S*B) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hs ha.le)
        (mul_le_mul_of_nonneg_left hd (mul_nonneg hm ha.le))
    _ = A*B*((E+S)*M) := by ring

/-- For the full multiplier box the exceptional set costs one factor
of the number of moduli, without any codimension loss. -/
theorem diffOuter {m t W k : ℕ} [Fintype (V3 m)] [Fintype (V3 t)] [Fintype (V3 (m-t))]
    (S : Finset R3) (hS : ∀ P ∈ S, P ≠ 0 ∧ W ≤ P.natDegree)
    (hw : W ≤ m-t) (hk : k ≤ W) (f : V3 m → ℂ) (hf : ∀ w, ‖f w‖ ≤ 1)
    (U : R3 × R3 → ℝ)
    (he : ∀ (w : V3 m) (b : V3 (m-t)), (∀ P ∈ S, ¬P ∣ b.val) →
      ‖∑ a : V3 t, f (w + shortMul m t a b)‖ = (3:ℝ)^t * U (w.val,b.val))
    {E : ℝ} (hs : (∑ z ∈ diffPairs m t S, U z)*(3:ℝ)^k ≤ E*(3^m*3^(m-t))) :
    ‖∑ w, f w‖*(3:ℝ)^k ≤ (E+S.card)*3^m := by
  let B := (⊤ : Submodule (ZMod 3) (V3 (m-t)))
  have hc : (Fintype.card B : ℝ) = 3^(m-t) := by
    exact_mod_cast diffTop_card (m-t)
  have hd : ((shortBad m t B S).card:ℝ) * 3^k ≤ (S.card:ℝ) * 3^(m-t) := by
    have hn : (shortBad m t B S).card * 3^k ≤ S.card * Fintype.card B :=
      shortBad_card (m := m-t) (t := 0) (j := k) (Nat.zero_le _) (Nat.zero_le _)
        (hk.trans hw) B (diffTop_card (m-t)).ge
        (fun P hp => ⟨(hS P hp).1, hk.trans (hS P hp).2⟩)
    rw [← hc]
    exact_mod_cast hn
  have hg : (∑ w : V3 m, ∑ b ∈ univ \ shortBad m t B S,
      ‖∑ a : V3 t, f (w + shortMul m t a b.val)‖) =
      (3:ℝ)^t * ∑ z ∈ diffPairs m t S, U z := by
    rw [diffPairs, shortGoodPairs_sum, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b hb => he w b.val ?_
    intro P hp hv
    exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨mem_univ _,P,hp,hv⟩)
  have ht := shortTriangle (t := t) (0 : AddChar (V3 m) ℂ) B
    (fun _ _ _ _ _ => rfl) f hf S
  simp only [AddChar.zero_apply, one_mul] at ht
  rw [hg, hc] at ht
  exact diffOuter_algebra (by positivity) (by positivity) (by positivity) (by positivity) ht hs hd

end Chowla02

/- DiffSave -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {W t m r : ℕ}
  (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  [Fintype (V3 m)]

/-- Periodic weights and any additive twist. The T-shifts are averaged on
the whole box and the moment saving is divided by the number of vertices. -/
theorem diffSave (Q : J → R3)
    (hQ : ∀ j, (Q j).natDegree + W ≤ t)
    (G : J → R3 → ℂ) (hG : ∀ j x, ‖G j x‖ ≤ 1)
    (hp : ∀ j x y, Q j ∣ x-y → G j x = G j y)
    (χ : AddChar (V3 m) ℂ) (c : R3)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hne : S.Nonempty)
    (hq : ∀ P ∈ S, ∀ j, IsCoprime P (Q j))
    (hWt : W ≤ t) (hWP : ∀ P ∈ S, W ≤ P.natDegree)
    (hr : 0 < r) (hn : divThreshold 2 (4*r) ≤ m) (hm : 2*m ≤ r*W) (hw : W ≤ m-t)
    (hl : W ≤ (∏ P ∈ S,P).natDegree) (hu : (∏ P ∈ S,P).natDegree+2*t+W ≤ 4*m)
    (hc : ((2:ℝ)^S.card + 1) *
      ((S.card:ℝ)*((r:ℝ)*3^Fintype.card J)^(2*r)+(33*(r:ℝ)*2^Fintype.card J)^S.card) ≤
      3^(W/8)) :
    ‖∑ w : V3 m, diffWeighted S c G χ w‖ * 3^(W/(8*r)/2^Fintype.card J) ≤
      (S.card*4^Fintype.card J+1+S.card:ℝ) * 3^m := by
  let _ := boxFintype t
  let _ := boxFintype W
  let _ := boxFintype (m-t)
  have ht : t ≤ m := by
    by_cases hz : W = 0
    · rw [hz, mul_zero] at hm
      omega
    omega
  have h := diffPower S Q hQ G hG hp (diffTwist t χ) c hS hne hq hWt hWP hr hn hm ht hl hu hc
  have h₁ := diffRoot (diffPairs m t S) (diffInner S t c G (diffTwist t χ))
    (fun _ _ => norm_nonneg _) (by positivity)
    (by exact le_add_of_nonneg_left (by positivity)) (diffPairs_card m t S) h
  exact diffOuter S (fun P hP => ⟨(hS P hP).1.ne_zero,hWP P hP⟩) hw
    ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)) (diffWeighted S c G χ)
    (diffWeighted_unit S c G χ hG) _ (diffWeighted_shift S c G χ) h₁

end Chowla02

/- DiffFixed -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

/-- Uniform in every family with at most j periodic factors. -/
def diffLimit (r j : ℕ) : ℕ := max (divThreshold 2 (4*r))
  ((2^(2*r)+1)*(2*r*(r*3^j)^(2*r)+(33*r*2^j)^(2*r)))

noncomputable def diffConstant (r j : ℕ) : ℝ :=
  (2*r:ℝ)*4^j + 1 + 2*r + 3^(diffLimit r j)

theorem diffConstant_pos (r j : ℕ) : 0 < diffConstant r j := by
  unfold diffConstant
  positivity

theorem diffLimit_cost {r j k s W : ℕ} (hr : 0 < r) (hk : k ≤ j) (hs : s ≤ 2*r)
    (h : diffLimit r j ≤ W/8) :
    ((2:ℝ)^s+1)*(s*((r:ℝ)*3^k)^(2*r)+(33*(r:ℝ)*2^k)^s) ≤ 3^(W/8) := by
  have hc : (2^s+1)*(s*(r*3^k)^(2*r)+(33*r*2^k)^s) ≤ (3:ℕ)^(W/8) := by
    have ht : (2^(2*r)+1)*(2*r*(r*3^j)^(2*r)+(33*r*2^j)^(2*r)) ≤ W/8 :=
      (le_max_right _ _).trans h
    refine le_trans ?_ (ht.trans (Nat.lt_pow_self (by decide : 1 < 3)).le)
    exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hs) _)
      (Nat.add_le_add (Nat.mul_le_mul hs (Nat.pow_le_pow_left
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)) _))
        ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)) _).trans
          (Nat.pow_le_pow_right (by positivity) hs)))
  exact_mod_cast hc


theorem diffFixedExponent {m W r : ℕ} (hr : 0 < r) (hm : 2*m ≤ r*W) :
    m/(4*r*r) ≤ W/(8*r) ∧ W/(8*r) ≤ W/8 := by
  constructor
  · apply (Nat.le_div_iff_mul_le (by positivity : 0 < 8*r)).mpr
    apply (Nat.mul_le_mul_right_iff hr).mp
    calc
      _ = 2*(m/(4*r*r)*(4*r*r)) := by ring
      _ ≤ 2*m := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
      _ ≤ W*r := hm.trans_eq (Nat.mul_comm _ _)
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr
    exact (Nat.mul_le_mul_left _ (show 8 ≤ 8*r by omega)).trans
      (Nat.div_mul_le_self _ _)

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {W t m r : ℕ}
  (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  [Fintype (V3 m)]

/-- The bound now depends just on the moment order and an upper bound on
the number of blocks. This also covers the entire finite initial range. -/
theorem diffFixedBound {j : ℕ} (hj : Fintype.card J ≤ j) (Q : J → R3)
    (hQ : ∀ j, (Q j).natDegree + W ≤ t)
    (G : J → R3 → ℂ) (hG : ∀ j x, ‖G j x‖ ≤ 1)
    (hp : ∀ j x y, Q j ∣ x-y → G j x = G j y)
    (χ : AddChar (V3 m) ℂ) (c : R3)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hne : S.Nonempty)
    (hq : ∀ P ∈ S, ∀ j, IsCoprime P (Q j))
    (hWt : W ≤ t) (hWP : ∀ P ∈ S, W ≤ P.natDegree)
    (hr : 0 < r) (hm : 2*m ≤ r*W) (hw : W ≤ m-t)
    (hl : W ≤ (∏ P ∈ S,P).natDegree) (hu : (∏ P ∈ S,P).natDegree+2*t+W ≤ 4*m) :
    ‖∑ w : V3 m, diffWeighted S c G χ w‖ * 3^(m/(4*r*r)/2^j) ≤
      diffConstant r j * 3^m := by
  by_cases h : m/(4*r*r) ≤ diffLimit r j
  · have hu' : ‖∑ w : V3 m, diffWeighted S c G χ w‖ ≤ (3:ℝ)^m := by
      refine (norm_sum_le _ _).trans ?_
      refine (sum_le_sum (fun w _ => diffWeighted_unit S c G χ hG w)).trans ?_
      rw [sum_const, card_univ, degreeLT_card_three, nsmul_eq_mul, mul_one,
        Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_comm (diffConstant r j)]
    refine mul_le_mul hu' ?_ (by positivity) (by positivity)
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) ((Nat.div_le_self _ _).trans h)).trans
      (le_add_of_nonneg_left (by positivity))
  obtain ⟨he,he'⟩ := diffFixedExponent hr hm
  have hn : divThreshold 2 (4*r) ≤ m :=
    (le_max_left _ _).trans ((le_of_not_ge h).trans (Nat.div_le_self _ _))
  have ht : diffLimit r j < W/8 := (lt_of_not_ge h).trans_le (he.trans he')
  have hs : S.card ≤ 2*r := by
    apply (Nat.mul_le_mul_right_iff (by omega : 0 < W)).mp
    calc
      _ = ∑ _P ∈ S, W := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ P ∈ S, P.natDegree := sum_le_sum fun P hP => hWP P hP
      _ = (∏ P ∈ S, P).natDegree :=
        (natDegree_prod S (fun P => P) (fun P hp' => (hS P hp').1.ne_zero)).symm
      _ ≤ 2*(r*W) := by omega
      _ = 2*r*W := by ring
  have hex : m/(4*r*r)/2^j ≤ W/(8*r)/2^Fintype.card J := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^Fintype.card J)).mpr
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hj)).trans
      ((Nat.div_mul_le_self _ _).trans he)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hex)
    (norm_nonneg _)).trans ?_
  refine (diffSave S Q hQ G hG hp χ c hS hne hq hWt hWP hr hn hm hw hl hu
    (diffLimit_cost hr hj hs ht.le)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hs' : (S.card:ℝ) ≤ 2*r := by exact_mod_cast hs
  have ha : (4:ℝ)^Fintype.card J ≤ 4^j := pow_le_pow_right₀ (by norm_num) hj
  exact (add_le_add (add_le_add_left (mul_le_mul hs' ha (by positivity) (by positivity)) 1)
    hs').trans (le_add_of_nonneg_right (by positivity))

end Chowla02

/- Local source credit: Chowla02, Task02Periodic.lean. The proof text is included here. -/
