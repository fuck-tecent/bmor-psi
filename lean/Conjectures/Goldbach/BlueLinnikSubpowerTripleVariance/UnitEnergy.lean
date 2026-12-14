import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.AliasReduction
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.AliasNodes
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.CycleCellsPrelim
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.AliasRemainder
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ShiftMoment
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.CutToGrid
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.CubicEnergy
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.AlignedSpectrum

/- AliasSchurBound -/
section

/-! A weighted Schur estimate for the stationary mixed moment and for the
contracted low moment. Shifting backwards on input gives a forward shift
in the adjoint. -/

noncomputable section
namespace GBLin.Alias
open Finset
open scoped BigOperators

namespace SchurBound
variable {G : Type*}

private def Triple (x y v : G → ℝ) : Prop :=
  ∀ (c : ℝ) (r : G), 2 * c * y r ≤ c^2 * x r + v r

variable [Fintype G]

private structure Pair (A B : (G → ℝ) → G → ℝ) : Prop where
  adj : ∀ f g, (𝔼 r, A f r * g r) = 𝔼 r, f r * B g r
  pos : ∀ {x y v}, Triple x y v → Triple (A x) (A y) (A v)
  rev : ∀ {x y v}, Triple x y v → Triple (B x) (B y) (B v)

private theorem Pair.comp {A A' B B' : (G → ℝ) → G → ℝ}
    (hA : Pair A A') (hB : Pair B B') :
    Pair (fun f => A (B f)) (fun f => B' (A' f)) where
  adj f g := (hA.adj (B f) g).trans (hB.adj f (A' g))
  pos d := hA.pos (hB.pos d)
  rev d := hB.rev (hA.rev d)

/-- Lift the elementary inequality 2ab ≤ a² + b² by two positive operators,
then move both operators to the opposite side in one summand. -/
private theorem mix {A A' B B' : (G → ℝ) → G → ℝ}
    (ha : Pair A A') (hb : Pair B B') (w g : G → ℝ) (hw : ∀ r, 0 ≤ w r) :
    (𝔼 r, A (fun x => w x * g x) r * B (fun x => w x * g x) r) ≤
      𝔼 r, w r * g r ^ 2 * ((B' (A w) r + A' (B w) r) / 2) := by
  let f := fun r => w r * g r
  let p := fun r => w r * g r ^ 2
  have hd : Triple w f p := by
    intro c r
    dsimp only [f,p]
    linarith only [mul_nonneg (hw r) (sq_nonneg (c - g r))]
  have hi : (𝔼 r, 2 * (f r * A' (B f) r)) ≤
      𝔼 r, (p r * A' (B w) r + w r * A' (B p) r) := by
    refine expect_le_expect fun r _ => ?_
    have hr := mul_le_mul_of_nonneg_left (ha.rev (hb.pos hd) (g r) r) (hw r)
    dsimp only [f,p] at hr ⊢
    linarith only [hr]
  have ht : (𝔼 r, w r * A' (B p) r) = 𝔼 r, p r * B' (A w) r := by
    rw [← ha.adj,← hb.adj]
    exact expect_congr rfl fun r _ => mul_comm _ _
  rw [← mul_expect, expect_add_distrib, ht] at hi
  change (𝔼 r, A f r * B f r) ≤ 𝔼 r, p r * ((B' (A w) r + A' (B w) r) / 2)
  rw [ha.adj]
  simp only [← mul_div_assoc, mul_add, ← expect_div, expect_add_distrib]
  linarith only [hi]

variable {H : Type*} [AddCommGroup G] [Fintype H]

omit [Fintype G] in
private theorem keeps (z : H → G) {u : H → ℝ} (hu : ∀ a, 0 ≤ u a)
    {x y v : G → ℝ} (hd : Triple x y v) :
    Triple (T z u x) (T z u y) (T z u v) := by
  intro c r
  simp only [T,mul_expect,← expect_add_distrib]
  refine expect_le_expect fun a _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (hd c (r + z a)) (hu a)]

private theorem shifts (z : H → G) {u : H → ℝ} (hu : ∀ a, 0 ≤ u a) :
    Pair (T (fun a => -z a) u) (T z u) where
  adj f g := by
    simp only [T,expect_mul,mul_expect]
    conv_lhs => rw [expect_comm]
    conv_rhs => rw [expect_comm]
    refine expect_congr rfl fun a _ => ?_
    rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
    congr 1
    refine Fintype.sum_equiv (Equiv.addRight (-z a)) _ _ fun r => ?_
    simp only [Equiv.coe_addRight,neg_add_cancel_right]
    ring
  pos hd := keeps _ hu hd
  rev hd := keeps _ hu hd

private theorem two (z : H → G) {u v : H → ℝ} (hu : ∀ a, 0 ≤ u a) (hv : ∀ a, 0 ≤ v a) :
    let e := fun a => -z a
    Pair (fun f => T e v (T e u f)) (fun f => T z v (T z u f)) := by
  have h := (shifts z hv).comp (shifts z hu)
  rw [show (fun f => T z u (T z v f)) = fun f => T z v (T z u f)
    from funext (T_comm z u v)] at h
  exact h

private theorem three (z : H → G) {u v : H → ℝ} (hu : ∀ a, 0 ≤ u a) (hv : ∀ a, 0 ≤ v a) :
    let e := fun a => -z a
    Pair (fun f => T e v (T e u (T e u f))) (fun f => T z v (T z u (T z u f))) := by
  have h := (two z hu hv).comp (shifts z hu)
  rw [show (fun f => T z u (T z v (T z u f))) = fun f => T z v (T z u (T z u f))
    from funext fun f => T_comm z u v (T z u f)] at h
  exact h

private theorem mean_pos {u : H → ℝ} (hn : ∀ a, 0 ≤ u a) (hu : (𝔼 a, u a ^ 2) = 1) :
    0 < 𝔼 a, u a := by
  by_contra! hm
  have he := le_antisymm hm (expect_nonneg fun a _ => hn a)
  have hz := (Fintype.expect_eq_zero_iff_of_nonneg (f := u) hn).mp he
  simp [hz] at hu

end SchurBound

open SchurBound

/-- For the triple negative translation, either pointwise branch at the
maximizing label vector gives a common bound by a diagonal form. -/
theorem alias_schur {Q d : ℕ} [NeZero Q] [NeZero d]
    (h : Fin d → ℝ) (_hn : ∀ a, 0 ≤ h a) (hu : (𝔼 a, h a ^ 2) = 1)
    (g D : ZMod Q → ℝ) (hg : ∀ r, 0 ≤ g r)
    (hb : ∀ u : Fin d → ℝ, (∀ a, 0 ≤ u a) → (𝔼 a, u a ^ 2) = 1 →
      ∀ r : ZMod Q, IsUnit r →
        let m := 𝔼 a, u a
        let t := Real.sqrt (1 - m ^ 2)
        (t / (1 + m) ≤ 33/125 → aliasHigh u r ≤ D r) ∧
        (33/125 ≤ t / (1 + m) → aliasLow u r ≤ D r)) :
    let z := aliasNeg Q d
    let f := fun r => baseWeight Q r * g r
    (𝔼 r, (T z h (T z h (T z h f)) r)^2) ≤
      𝔼 r, baseWeight Q r * g r ^ 2 * D r := by
  let z := aliasNeg Q d
  let w := baseWeight Q
  let f := fun r => w r * g r
  have hw : ∀ r, 0 ≤ w r := by
    intro r
    unfold w baseWeight
    split <;> positivity
  have hf : ∀ r, 0 ≤ f r := fun r => mul_nonneg (hw r) (hg r)
  obtain ⟨u, ho, hu', hmax, he⟩ := stationary z f hf
  refine (hmax h hu).trans ?_
  let m := 𝔼 a, u a
  have bound (R : ZMod Q → ℝ) (hR : ∀ r, IsUnit r → R r ≤ D r) :
      (𝔼 r, w r * g r ^ 2 * R r) ≤ 𝔼 r, w r * g r ^ 2 * D r := by
    refine expect_le_expect fun r _ => ?_
    by_cases hr : IsUnit r
    · exact mul_le_mul_of_nonneg_left (hR r hr) (mul_nonneg (hw r) (sq_nonneg _))
    · simp [w,baseWeight,hr]
  have hc : ∀ _ : Fin d, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  rcases le_total (Real.sqrt (1-m^2)/(1+m)) (33/125 : ℝ) with hh | hl
  · have hi := mix (three (aliasPos Q d) ho ho) (three (aliasPos Q d) ho hc) w g hw
    refine le_trans ?_ (bound (aliasHigh u) (fun r hr => (hb u ho hu' r hr).1 hh))
    simp only [aliasHigh, ← mul_div_assoc, ← expect_div]
    apply (le_div_iff₀ (mean_pos ho hu')).mpr
    rw [mul_comm, he]
    simp only [← mul_div_assoc, ← expect_div] at hi
    exact hi
  · refine (schur_low z u f ho hf hu').trans ?_
    refine le_trans ?_ (bound (aliasLow u) (fun r hr => (hb u ho hu' r hr).2 hl))
    have hi := mix (two (aliasPos Q d) ho hc) (two (aliasPos Q d) ho hc) w g hw
    simp only [← sq, add_self_div_two] at hi
    exact hi

end GBLin.Alias

end

end

/- CycleNonzero -/
section

/-! Normalize the absolute values of the shift multipliers on one frequency.
The zero vector is represented by a unit vector with scalar zero. -/

namespace GBLin.Fiber
open Finset
open scoped BigOperators

private theorem normalize_labels {d : ℕ} [NeZero d] (f : Fin d → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∃ h : Fin d → ℝ, (∀ a, 0 ≤ h a) ∧ (𝔼 a, h a ^ 2) = 1 ∧
      f = fun a => Real.sqrt (𝔼 b, f b ^ 2) * h a := by
  let x := 𝔼 b, f b ^ 2
  have hx : 0 ≤ x := expect_nonneg fun _ _ => sq_nonneg _
  rcases hx.eq_or_lt with hz | hp
  · refine ⟨fun _ => 1, fun _ => zero_le_one, by simp, ?_⟩
    funext a
    change f a = Real.sqrt x * 1
    rw [← hz, Real.sqrt_zero, zero_mul]
    have he := (Fintype.expect_eq_zero_iff_of_nonneg (f := fun b => f b ^ 2)
      (fun b => sq_nonneg (f b))).mp hz.symm
    exact sq_eq_zero_iff.mp (congrFun he a)
  refine ⟨fun a => f a / Real.sqrt x, fun a => div_nonneg (hf a) (Real.sqrt_nonneg _), ?_, ?_⟩
  · simp only [div_pow, ← expect_div, Real.sq_sqrt hx]
    exact div_self hp.ne'
  funext a
  exact (mul_div_cancel₀ _ (Real.sqrt_pos.mpr hp).ne').symm

theorem cycle_nonzero {Q T d m : ℕ} [NeZero Q] [NeZero T] [NeZero d] [NeZero m]
    (ho : Odd Q) (hs : Squarefree Q) (hB : 255*7*31*127 ∣ Q)
    (h2 : 2^d ≡ 1 [MOD Q]) (j : ZMod T) :
    cyclePower Q T d m j ≤ 𝔼 r : ZMod Q, Alias.baseWeight Q r * (cycleCoeff Q T j r)^2 *
      Alias.diagonal (Alias.aliasD Q d 3 r.val) (Alias.residual Q d r.val) *
      (CP.density phase (shifts T (2*Q) d m) j)^3 := by
  let D := fun r : ZMod Q => Alias.diagonal (Alias.aliasD Q d 3 r.val) (Alias.residual Q d r.val)
  let g := cycleCoeff Q T j
  let z := Alias.aliasNeg Q d
  let x := CP.density phase (shifts T (2*Q) d m) j
  have hx : 0 ≤ x := expect_nonneg fun _ _ => sq_nonneg _
  obtain ⟨h,hn,hu,he⟩ := normalize_labels (cycleFreq Q T d m j) (fun _ => norm_nonneg _)
  change cycleFreq Q T d m j = fun a => Real.sqrt x * h a at he
  have hb : Alias.tripleEnergy z (fun r => Alias.baseWeight Q r * g r) h ≤
      𝔼 r, Alias.baseWeight Q r * g r ^ 2 * D r := by
    refine Alias.alias_schur h hn hu g D (fun _ => norm_nonneg _) ?_
    intro u hu' hu'' r hr
    have hc : r.val.Coprime Q := by
      rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    have hpoint := Alias.alias_pointwise ho hs hB h2 u hu' hu'' r.val hc
    rw [ZMod.natCast_zmod_val] at hpoint
    exact hpoint
  change Alias.tripleEnergy z (fun r => Alias.baseWeight Q r * g r) (cycleFreq Q T d m j) ≤
    𝔼 r, Alias.baseWeight Q r * g r ^ 2 * D r * x^3
  rw [he, Alias.triple_scale, Real.sq_sqrt hx, ← expect_mul, mul_comm (x^3)]
  exact mul_le_mul_of_nonneg_right hb (pow_nonneg hx _)

end GBLin.Fiber

end

/- CycleZero -/
section

/-!
The zero-frequency multiplier is constant. After expanding the square,
translation by the first triple of labels gives a signed walk from the input.
-/
noncomputable section
namespace GBLin.Fiber
open Finset GoldbachLiLiuCanonicalPrefix
open scoped BigOperators

variable {Q T d m : ℕ} [NeZero Q] [NeZero T]

theorem cycleFreq_zero (Q T d m : ℕ) [NeZero Q] [NeZero T] [NeZero m] :
    cycleFreq Q T d m 0 = fun _ => 1 := by
  funext a
  simp [cycleFreq, CP.sym, phase, ph]

private def tripleEquiv (d : ℕ) : Fin d × Fin d × Fin d ≃ (Fin 3 → Fin d) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun f := (f 0, f 1, f 2)
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i <;> rfl

omit [NeZero Q] in
private theorem triple_mean (d : ℕ) (f : ZMod Q → ℝ) (r : ZMod Q) :
    let U := Alias.T (Alias.aliasNeg Q d) (fun _ => 1)
    U (U (U f)) r =
      𝔼 u : Fin 3 → Fin d, f (r - ∑ i, (2 : ZMod Q) ^ (u i).val) := by
  simp only [Alias.T, Alias.aliasNeg, Alias.aliasPos, one_mul]
  have triple (F : Fin d → Fin d → Fin d → ℝ) :
      (𝔼 a, 𝔼 b, 𝔼 c, F a b c) =
        𝔼 p : Fin d × Fin d × Fin d, F p.1 p.2.1 p.2.2 := by
    rw [← univ_product_univ, expect_product]
    refine expect_congr rfl fun a _ => ?_
    rw [← univ_product_univ, expect_product]
  rw [triple]
  refine Fintype.expect_equiv (tripleEquiv d) _ _ fun u => ?_
  rw [Fin.sum_univ_three]
  change f (r + -2^u.1.val + -2^u.2.1.val + -2^u.2.2.val) =
    f (r - (2^u.1.val + 2^u.2.1.val + 2^u.2.2.val))
  congr 1
  abel

private theorem triple_square (d : ℕ) (f : ZMod Q → ℝ) :
    let U := Alias.T (Alias.aliasNeg Q d) (fun _ => 1)
    (𝔼 r, (U (U (U f)) r)^2) = 𝔼 r, f r * Alias.walk d 3 3 f r := by
  dsimp only
  simp only [triple_mean, sq, expect_mul, Alias.walk, mul_expect]
  have swap (F : ZMod Q → (Fin 3 → Fin d) → (Fin 3 → Fin d) → ℝ) :
      (𝔼 r, 𝔼 u, 𝔼 v, F r u v) = 𝔼 u, 𝔼 v, 𝔼 r, F r u v := by
    rw [expect_comm]
    exact expect_congr rfl fun u _ => expect_comm _ _ _
  rw [swap, swap (fun r u v => f r *
    f (r + (∑ i, (2 : ZMod Q)^(u i).val) - ∑ i, (2 : ZMod Q)^(v i).val))]
  refine expect_congr rfl fun u _ => expect_congr rfl fun v _ => ?_
  refine Fintype.expect_equiv (Equiv.subRight (∑ i, (2 : ZMod Q) ^ (u i).val)) _ _ fun r => ?_
  simp [mul_comm]

theorem cycle_zero [NeZero d] [NeZero m] {ε : ℝ}
    (he : 0 ≤ ε) (hc : ∀ r, IsUnit r → cycleCoeff Q T 0 r ≤ 1+ε) :
    cyclePower Q T d m 0 ≤ (1+ε)^2 *
      ((∑ r ∈ openNumerators Q, Alias.aliasD Q d 3 r) / (Q.totient:ℝ)) := by
  let F := fun r => Alias.baseWeight Q r * cycleCoeff Q T 0 r
  have hpos (r : ZMod Q) : 0 ≤ F r := by
    unfold F Alias.baseWeight cycleCoeff
    split <;> positivity
  have hle (r : ZMod Q) : F r ≤ Alias.baseWeight Q r * (1+ε) := by
    unfold F Alias.baseWeight
    by_cases h : IsUnit r
    · rw [ite_eq_left h]
      exact mul_le_mul_of_nonneg_left (hc r h) (by positivity)
    · simp [h]
  have hmul (r s : ZMod Q) : F r * F s ≤ (1+ε)^2 * (Alias.baseWeight Q r * Alias.baseWeight Q s) := by
    rw [show (1+ε)^2 * (Alias.baseWeight Q r * Alias.baseWeight Q s) =
      (Alias.baseWeight Q r * (1+ε)) * (Alias.baseWeight Q s * (1+ε)) by ring]
    refine mul_le_mul (hle r) (hle s) (hpos s) ?_
    exact mul_nonneg (by unfold Alias.baseWeight; split <;> positivity) (add_nonneg zero_le_one he)
  rw [cyclePower, cycleFreq_zero, triple_square, ← Alias.baseWeight_mean (Q := Q) (Alias.aliasD Q d 3)]
  simp only [Alias.aliasD, ZMod.natCast_zmod_val, Alias.walk, mul_expect]
  exact expect_le_expect fun r _ => expect_le_expect fun _ _ =>
    expect_le_expect fun _ _ => hmul r _

end GBLin.Fiber

end

end

/- CycleCells -/
section

/-!
Residue and fibre coordinates enumerate the odd sites once. A single
power-of-two step combines a change of residue, the resulting integral
carry, and the remaining translation along the fibre.
-/

namespace GBLin.Fiber
open Finset
open scoped Classical

variable {Q T d m : ℕ} [NeZero Q] [NeZero T]

omit [NeZero Q] in
private theorem two_unit (ho : Odd Q) : IsUnit (2:ZMod Q) := by
  exact_mod_cast (ZMod.isUnit_iff_coprime 2 Q).mpr (Nat.coprime_two_left.mpr ho)

theorem cell_mem (ho : Odd Q) (r : ZMod Q) (t : ZMod T) :
    rep r + 2*Q*t.val ∈ (Ico 1 (2*Q*T)).filter Odd := by
  have hlt := Nat.mul_le_mul_left (2*Q) (Nat.succ_le_of_lt t.val_lt)
  rw [Nat.mul_succ] at hlt
  have hr := rep_lt r
  have hp := rep_pos ho r
  refine mem_filter.mpr ⟨mem_Ico.mpr (by omega), ?_⟩
  rw [mul_assoc]
  exact (rep_odd ho r).add_even (even_two_mul _)

theorem cell_bij {α : Type*} [AddCommMonoid α] (ho : Odd Q) (f : ℕ → α) :
    (∑ r : ZMod Q, ∑ t : ZMod T, f (rep r + 2*Q*t.val)) =
      ∑ n ∈ (Ico 1 (2*Q*T)).filter Odd, f n := by
  rw [← sum_product']
  refine sum_bij (fun x _ => rep x.1 + 2*Q*x.2.val)
    (fun x _ => cell_mem ho x.1 x.2) ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨r,t⟩ _ ⟨s,w⟩ _ eq
    change rep r + 2*Q*t.val = rep s + 2*Q*w.val at eq
    have he := congrArg (fun n => n % (2*Q)) eq
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (rep_lt _)] at he
    have hrs : r = s := by
      apply (two_unit ho).mul_right_inj.mp
      rw [← rep_cast, ← rep_cast, he]
    subst s
    have hQ := NeZero.pos Q
    have htw := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2*Q) (Nat.add_left_cancel eq)
    exact Prod.ext rfl (ZMod.val_injective T htw)
  intro n hn
  obtain ⟨hmem, hodd⟩ := mem_filter.mp hn
  let r : ZMod Q := (2:ZMod Q)⁻¹ * n
  have hmod : rep r ≡ n [MOD 2*Q] := by
    refine (Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_left.mpr ho)).mp ?_
    refine ⟨(Nat.odd_iff.mp (rep_odd ho r)).trans (Nat.odd_iff.mp hodd).symm, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff, rep_cast, show r = _ from rfl,
      ← mul_assoc, ZMod.mul_inv_of_unit _ (two_unit ho), one_mul]
  have he : rep r = n % (2*Q) := (Nat.mod_eq_of_lt (rep_lt r)).symm.trans hmod
  have hQ := NeZero.pos Q
  have ht : n / (2*Q) < T := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2*Q)).mpr
    (by rw [mul_comm]; exact (mem_Ico.mp hmem).2)
  refine ⟨(r, (n / (2*Q):ℕ)), mem_product.mpr ⟨mem_univ _, mem_univ _⟩, ?_⟩
  change rep r + 2*Q*((n / (2*Q):ℕ):ZMod T).val = n
  rw [ZMod.val_natCast_of_lt ht, he, Nat.mod_add_div]

private theorem carry_dvd (ho : Odd Q) (r : ZMod Q) (a : Fin d) :
    (2:ℤ)*Q ∣ (rep r:ℤ) - 2^(a.val+1) - rep (r + Alias.aliasNeg Q d a) := by
  let s := r + Alias.aliasNeg Q d a
  have hmod : rep s + 2^(a.val+1) ≡ rep r [MOD 2*Q] := by
    refine (Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_left.mpr ho)).mp ⟨?_, ?_⟩
    · have he : Odd (rep s + 2^(a.val+1)) :=
        (rep_odd ho s).add_even (Even.pow_of_ne_zero (by decide : Even (2:ℕ)) (Nat.succ_ne_zero _))
      exact (Nat.odd_iff.mp he).trans (Nat.odd_iff.mp (rep_odd ho r)).symm
    · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, rep_cast, rep_cast, Nat.cast_pow,
        Nat.cast_ofNat, pow_succ]
      unfold s Alias.aliasNeg Alias.aliasPos
      ring
  have h := Nat.modEq_iff_dvd.mp hmod
  push_cast at h
  rw [sub_sub, add_comm]
  exact h

theorem cell_shift (ho : Odd Q) (hd : shiftDiv d m (2*Q)) (r : ZMod Q) (t : ZMod T)
    (a : Fin d) (i : Fin m) :
    ((rep (r + Alias.aliasNeg Q d a) +
      2*Q*(t + carry r a - shifts T (2*Q) d m a i).val:ℕ):ZMod (2*Q*T)) =
      ((rep r + 2*Q*t.val:ℕ):ZMod (2*Q*T)) - 2^(a.val+1+d*i.val) := by
  let s := r + Alias.aliasNeg Q d a
  let j : ℤ := ((rep r:ℤ) - 2^(a.val+1) - rep s) / ((2:ℤ)*Q)
  let v := t + carry r a - shifts T (2*Q) d m a i
  have hj : ((2:ℤ)*Q)*j = (rep r:ℤ) - 2^(a.val+1) - rep s :=
    Int.mul_ediv_cancel' (carry_dvd ho r a)
  have ht : ((v.val:ℤ):ZMod T) = (((t.val:ℤ) + j - tupleH (2*Q) d a i:ℤ):ZMod T) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_sub, Int.cast_add,
      Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_natCast]
    rfl
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp ht
  have hs : (tupleH (2*Q) d a i:ℤ)*(2*Q) + 2^(a.val+1) = 2^(a.val+1+d*i.val) := by
    exact_mod_cast TuplePeriodic.H_eq a i (hd a i)
  apply eq_sub_iff_add_eq.mpr
  rw [show (2:ZMod (2*Q*T))^(a.val+1+d*i.val) = ((2^(a.val+1+d*i.val):ℕ):ZMod (2*Q*T)) by
    push_cast; rfl, ← Nat.cast_add]
  refine (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.modEq_iff_dvd.mpr ⟨k, ?_⟩)
  push_cast
  change (rep r:ℤ) + 2*Q*t.val - (rep s + 2*Q*v.val + 2^(a.val+1+d*i.val)) = 2*Q*T*k
  linear_combination (2*(Q:ℤ))*hk - hj + hs

end GBLin.Fiber

end

/- CycleTransferIndex -/
section

/-!
An exponent in [1,dm] consists of a residue column and a block.
On prime arguments above the cutoff, the local density and site
normalizations multiply to one half.
-/
namespace GBLin.Fiber.CycleTransfer
open Finset
open scoped BigOperators
noncomputable section

def roll (L : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 L, f (n-2^a)

theorem triple (L n : ℕ) : rr L n = roll L (roll L (roll L pw)) n := by
  simp only [rr, roll, Nat.sub_sub, add_assoc]

theorem exponent_le {d m : ℕ} (a : Fin d) (i : Fin m) :
    a.val+1+d*i.val ≤ d*m := by
  have h := Nat.mul_le_mul_left d (Nat.succ_le_of_lt i.isLt)
  rw [Nat.mul_succ] at h
  omega

theorem blocks (d m : ℕ) [NeZero d] [NeZero m] (f : ℕ → ℝ) :
    (∑ e ∈ Icc 1 (d*m), f e) =
      ((d*m:ℕ):ℝ) * (𝔼 a : Fin d, 𝔼 i : Fin m, f (a.val+1+d*i.val)) := by
  have hd := NeZero.pos d
  have hm := NeZero.pos m
  let j := fun x : Fin d × Fin m => x.1.val+1+d*x.2.val
  have hsum : (∑ x, f (j x)) = ∑ e ∈ Icc 1 (d*m), f e := by
    refine sum_bij (fun x _ => j x) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x _
      exact mem_Icc.mpr ⟨by unfold j; omega, exponent_le x.1 x.2⟩
    · intro x _ y _ he
      unfold j at he
      have he' : x.1.val + d*x.2.val = y.1.val + d*y.2.val := by omega
      have ha := congrArg (fun n => n % d) he'
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.1.isLt,
        Nat.mod_eq_of_lt y.1.isLt] at ha
      have hi := Nat.eq_of_mul_eq_mul_left hd (show d*x.2.val = d*y.2.val by omega)
      exact Prod.ext (Fin.ext ha) (Fin.ext hi)
    · intro e he
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp he
      have hi : (e-1)/d < m := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm]; omega)
      refine ⟨(⟨(e-1) % d, Nat.mod_lt _ hd⟩, ⟨(e-1)/d, hi⟩), mem_univ _, ?_⟩
      change (e-1) % d + 1 + d*((e-1)/d) = e
      have h := Nat.mod_add_div (e-1) d
      omega
  rw [← hsum, Fintype.sum_prod_type]
  simp only [j, Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← sum_div, Nat.cast_mul]
  field_simp

variable {Q T : ℕ} [NeZero Q] [NeZero T]

theorem cell_lt (r : ZMod Q) (t : ZMod T) : rep r + 2*Q*t.val < 2*Q*T := by
  have ht := Nat.mul_le_mul_left (2*Q) (Nat.succ_le_of_lt t.val_lt)
  rw [Nat.mul_succ] at ht
  have hr := rep_lt r
  omega

theorem above (ho : Odd Q) (hQ : 2*Q ≤ cutoffR (2*Q*T))
    (r : ZMod Q) (t : ZMod T) (h : cutoffR (2*Q*T) < rep r + 2*Q*t.val) :
    pw (rep r + 2*Q*t.val) = 2 * cycleInput Q T r t := by
  rw [cycleInput, primeSite, primeAt, ite_eq_left h]
  by_cases hp : (rep r + 2*Q*t.val).Prime
  · have hq := NeZero.pos Q
    have hc := hp.coprime_iff_not_dvd.mpr
      (show ¬ rep r + 2*Q*t.val ∣ 2*Q from
        fun hd => (not_le.mpr (hQ.trans_lt h)) (Nat.le_of_dvd (by positivity) hd))
    have hu := (rep_coprime ho r).mp ((Nat.coprime_add_mul_left_left _ _ _).mp hc)
    rw [Alias.baseWeight, ite_eq_left hu, normW, Nat.totient_mul (Nat.coprime_two_left.mpr ho),
      Nat.totient_two, one_mul]
    have hφ := Nat.totient_pos.mpr (NeZero.pos Q)
    push_cast
    field_simp
  · simp [pw, hp]

end
end GBLin.Fiber.CycleTransfer

end

/- CycleTransferRoll -/
section

/-! For each application of the cyclic walk, move the lower boundary
up by at most one maximal shift. Above this boundary the natural
subtraction never wraps and the omitting-primes cutoff is inactive. -/
namespace GBLin.Fiber.CycleTransfer
open Finset
open scoped BigOperators

variable {Q T d m : ℕ} [NeZero Q] [NeZero T]

private theorem shift_exact (ho : Odd Q) (hd : shiftDiv d m (2*Q))
    (r : ZMod Q) (t : ZMod T) (a : Fin d) (i : Fin m)
    (h : 2^(a.val+1+d*i.val) ≤ rep r + 2*Q*t.val) :
    rep r + 2*Q*t.val - 2^(a.val+1+d*i.val) =
      rep (r + Alias.aliasNeg Q d a) + 2*Q*(t + carry r a - shifts T (2*Q) d m a i).val := by
  have hl := (Nat.sub_le (rep r + 2*Q*t.val) (2^(a.val+1+d*i.val))).trans_lt (cell_lt r t)
  have he := cell_shift ho hd r t a i
  rw [show (2:ZMod (2*Q*T))^(a.val+1+d*i.val) =
        ((2^(a.val+1+d*i.val):ℕ):ZMod (2*Q*T)) by push_cast; rfl, ← Nat.cast_sub h] at he
  have hv := congrArg ZMod.val he
  rwa [ZMod.val_natCast_of_lt (cell_lt _ _), ZMod.val_natCast_of_lt hl, eq_comm] at hv

variable [NeZero d] [NeZero m]

private theorem roll_eq (ho : Odd Q) (hd : shiftDiv d m (2*Q))
    {B : ℕ} {K : ℝ} {f : ℕ → ℝ} {F : ZMod Q → ZMod T → ℝ}
    (hf : ∀ (r : ZMod Q) (t : ZMod T), B < rep r + 2*Q*t.val → f (rep r + 2*Q*t.val) = K * F r t)
    (r : ZMod Q) (t : ZMod T) (h : B + 2^(d*m) < rep r + 2*Q*t.val) :
    roll (d*m) f (rep r + 2*Q*t.val) = ((d*m:ℕ):ℝ) * K * cycleStep d m F r t := by
  rw [roll, blocks d m, mul_assoc _ K, cycleStep]
  apply congrArg (fun x : ℝ => ((d*m:ℕ):ℝ)*x)
  rw [mul_expect]
  refine expect_congr rfl fun a _ => ?_
  rw [mul_expect]
  refine expect_congr rfl fun i _ => ?_
  have hp := Nat.pow_le_pow_right (show 0 < 2 by decide) (exponent_le a i)
  have hs := shift_exact ho hd r t a i (by omega)
  rw [hs]
  exact hf _ _ (by omega)

theorem rr_eq (ho : Odd Q) (hd : shiftDiv d m (2*Q))
    (hQ : 2*Q ≤ cutoffR (2*Q*T)) (hp : 2^(d*m) ≤ cutoffR (2*Q*T))
    (r : ZMod Q) (t : ZMod T) (h : 4 * cutoffR (2*Q*T) < rep r + 2*Q*t.val) :
    let P := cycleStep (Q:=Q) (T:=T) d m
    rr (d*m) (rep r + 2*Q*t.val) =
      2 * ((d*m:ℕ):ℝ)^3 * P (P (P (cycleInput Q T))) r t := by
  have h₁ := roll_eq ho hd (above ho hQ)
  have h₂ := roll_eq ho hd h₁
  have h₃ := roll_eq ho hd h₂
  rw [triple, h₃ r t (by omega)]
  ring

end GBLin.Fiber.CycleTransfer

end

/- CycleTransferLow -/
section

/-! Bound the initial part of the physical second moment where one of
the three shifts might leave the represented window. -/
namespace GBLin.Fiber.CycleTransfer
open Finset Filter
open scoped BigOperators
noncomputable section

def low (N L n : ℕ) : ℝ :=
  if n ≤ 4*cutoffR N then rr L n ^ 2 else 0

theorem pow_le_cutoff {N L : ℕ} (hn : 1 ≤ N)
    (hp : (2:ℝ)^L ≤ (N:ℝ)^(0.2805:ℝ)) : 2^L ≤ cutoffR N := by
  refine Nat.le_floor ?_
  push_cast
  exact hp.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num))

theorem cutoff_grows : Tendsto cutoffR atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.2857)).comp tendsto_natCast_atTop_atTop)

private theorem rr_le {n N : ℕ} (hn : n < N) (L : ℕ) :
    rr L n ≤ (L:ℝ)^3 * Real.log N := by
  calc
    _ ≤ ∑ _a ∈ Icc 1 L, ∑ _b ∈ Icc 1 L, ∑ _c ∈ Icc 1 L, Real.log N := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => ?_
      unfold pw
      split
      · rename_i hp
        exact Real.log_le_log (by exact_mod_cast hp.pos)
          (by exact_mod_cast (Nat.sub_le n (2^a + 2^b + 2^c)).trans hn.le)
      · exact Real.log_natCast_nonneg _
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem low_bound {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ,
      (∑ n ∈ (Ico 1 N).filter Odd, low N L n) ≤
        ε * 2 * (N:ℝ) * (L:ℝ)^6 := by
  filter_upwards [eventually_ge_atTop 1, High.tail_eventually 1 zero_lt_one (ε*2) (by positivity)]
    with N hn ht L
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  rw [one_mul] at ht
  have hR : cutoffR N ≤ ⌊(N:ℝ)^(0.8:ℝ)⌋₊ :=
    Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (0.2857:ℝ) ≤ 0.8))
  have htail := (div_le_iff₀ (by positivity : 0 < (N:ℝ))).mp (ht _ hR)
  let S := ((Ico 1 N).filter Odd).filter fun n => n ≤ 4*cutoffR N
  have hcard : S.card ≤ 4*cutoffR N := by
    refine (card_le_card (t := Icc 1 (4*cutoffR N)) ?_).trans_eq (by simp)
    intro n h
    obtain ⟨hn,hl⟩ := mem_filter.mp h
    exact mem_Icc.mpr ⟨(mem_Ico.mp (mem_filter.mp hn).1).1, hl⟩
  unfold low
  rw [← sum_filter]
  calc
    _ ≤ ∑ _n ∈ S, ((L:ℝ)^3 * Real.log N)^2 := by
      refine sum_le_sum fun n h => pow_le_pow_left₀ (rr_nonneg L n) (rr_le ?_ _) _
      exact (mem_Ico.mp (mem_filter.mp (mem_filter.mp h).1).1).2
    _ ≤ (4*(cutoffR N:ℝ)) * ((L:ℝ)^3 * Real.log N)^2 := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
    _ = (cutoffR N:ℝ) * (2 * Real.log N)^2 * (L:ℝ)^6 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right htail (by positivity)

end
end GBLin.Fiber.CycleTransfer

end

/- CycleTransfer -/
section

/-!
Pass from the physical prime representation count to the cyclic third
iterate. Every odd integer in the interval corresponds to one cell.
The initial segment is bounded independently of the walk.
-/
namespace GBLin.Fiber
open Finset Filter
open scoped BigOperators

namespace CycleTransfer

private theorem odd_region {N : ℕ} (hn : Even N) :
    (range (N+1)).filter Odd = (Ico 1 N).filter Odd := by
  ext n
  simp only [mem_filter, mem_range, mem_Ico]
  constructor
  · rintro ⟨hlt,ho⟩
    have hne : n ≠ N := fun h => (Nat.not_odd_iff_even.mpr hn) (h ▸ ho)
    have h := Nat.odd_iff.mp ho
    exact ⟨by omega, ho⟩
  · exact fun ⟨h,ho⟩ => ⟨by omega, ho⟩

private theorem scaled {Q T : ℕ} [NeZero Q] [NeZero T]
    (f : ZMod Q → ZMod T → ℝ) (L : ℕ) :
    (∑ r, ∑ t, (2 * (L:ℝ)^3 * f r t)^2) =
      (𝔼 r, 𝔼 t, (f r t)^2) * 2 * ((2*Q*T:ℕ):ℝ) * (L:ℝ)^6 := by
  have hQ := NeZero.pos Q
  have hT := NeZero.pos T
  simp only [mul_pow, ← mul_sum, Fintype.expect_eq_sum_div_card, ZMod.card, ← sum_div]
  push_cast
  field_simp

theorem bounded {Q T d m : ℕ} [NeZero Q] [NeZero T] [NeZero d] [NeZero m]
    (ho : Odd Q) (hd : shiftDiv d m (2*Q)) (hQ : 2*Q ≤ cutoffR (2*Q*T))
    (hp : 2^(d*m) ≤ cutoffR (2*Q*T)) :
    mass (2*Q*T) (d*m) ≤
      (∑ n ∈ (Ico 1 (2*Q*T)).filter Odd, low (2*Q*T) (d*m) n) +
      cycleMass Q T d m * 2 * ((2*Q*T:ℕ):ℝ) * ((d*m:ℕ):ℝ)^6 := by
  let P := cycleStep (Q:=Q) (T:=T) d m
  let f := P (P (P (cycleInput Q T)))
  have hev : Even (2*Q*T) := by rw [mul_assoc]; exact even_two_mul _
  have hscaled : (∑ r, ∑ t, (2 * ((d*m:ℕ):ℝ)^3 * f r t)^2) =
      cycleMass Q T d m * 2 * ((2*Q*T:ℕ):ℝ) * ((d*m:ℕ):ℝ)^6 := scaled f _
  rw [mass, odd_region hev, ← cell_bij (T:=T) ho (fun n => rr (d*m) n ^ 2),
    ← cell_bij (T:=T) ho (low (2*Q*T) (d*m)), ← hscaled, ← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases h : rep r + 2*Q*t.val ≤ 4*cutoffR (2*Q*T)
  · rw [low, ite_eq_left h]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [low, ite_eq_right h, zero_add, rr_eq ho hd hQ hp r t (lt_of_not_ge h)]

end CycleTransfer

theorem mass_cycle {Q d : ℕ} [NeZero Q] [NeZero d] (ho : Odd Q) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ [NeZero T] (m : ℕ) [NeZero m],
      shiftDiv d m (2*Q) → aligned d m (2*Q) T →
      mass (2*Q*T) (d*m) ≤
        (cycleMass Q T d m + ε) * 2 * ((2*Q*T:ℕ):ℝ) * ((d*m:ℕ):ℝ)^6 := by
  have hq := NeZero.pos Q
  have hgo : Tendsto (fun T : ℕ => 2*Q*T) atTop atTop :=
    tendsto_atTop_mono (fun T => Nat.le_mul_of_pos_left T (by positivity : 0 < 2*Q))
      tendsto_id
  filter_upwards [hgo.eventually (CycleTransfer.low_bound he),
    hgo.eventually (CycleTransfer.cutoff_grows.eventually_ge_atTop (2*Q))]
    with T hlow hQ
  intro _ m _ hd hal
  have ht := NeZero.pos T
  have hp := CycleTransfer.pow_le_cutoff (show 1 ≤ 2*Q*T by
    exact Nat.mul_pos (by positivity) ht) hal.2
  refine (CycleTransfer.bounded ho hd hQ hp).trans ?_
  exact (add_le_add (hlow (d*m)) le_rfl).trans_eq (by ring)

end GBLin.Fiber

end

/- CycleBound -/
section

/-! Treat the constant coefficient exactly and charge every other coefficient to its cubic moment. -/

namespace GBLin.Fiber
open Finset Filter
open scoped BigOperators ComplexConjugate
noncomputable section

open GoldbachLiLiuCanonicalPrefix
variable {Q T d m : ℕ} [NeZero Q] [NeZero T]

private theorem coef_const {j : ZMod T} (hj : j ≠ 0) :
    coef (1 : ZMod T → ℂ) j = 0 := by
  have h := phase_orth 0 j
  have h₀ (t : ZMod T) : phase t 0 = 1 := by simp [phase_char]
  simp only [h₀, ite_eq_right (Ne.symm hj), one_mul] at h
  simp [coef, Fintype.expect_eq_sum_div_card, h]

private theorem cycle_centered (r : ZMod Q) {j : ZMod T} (hj : j ≠ 0) :
    cycleCoeff Q T j r = ‖coef (diffSite (2*Q) T (rep r)) j‖ := by
  let f := fun t => (primeSite (2*Q) T (rep r) t:ℂ)
  have h : diffSite (2*Q) T (rep r) = f - 1 := by
    funext t
    simp [diffSite, f]
  rw [h, coef_sub, coef_const hj, sub_zero]
  rfl

private theorem cycle_erase [NeZero d] [NeZero m] (r : ZMod Q) :
    (∑ j ∈ univ.erase (0:ZMod T), (cycleCoeff Q T j r)^2 *
      (CP.density phase (shifts T (2*Q) d m) j)^3) ≤
        spectralMass (shifts T (2*Q) d m) (diffSite (2*Q) T (rep r)) := by
  unfold spectralMass
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (erase_subset (0:ZMod T) univ) ?_)
  · refine le_of_eq (sum_congr rfl fun j hj => ?_)
    rw [cycle_centered r (mem_erase.mp hj).1]
  · intro j _ _
    have h := (CP.density_range phase (shifts T (2*Q) d m) phase_waves j).1
    positivity

variable [NeZero d] [NeZero m]

private theorem cycle_row (ho : Odd Q) (r : ZMod Q) {ε : ℝ}
    (hx : MassBound (2*Q) T d m ε) :
    let D := Alias.diagonal (Alias.aliasD Q d 3 r.val) (Alias.residual Q d r.val)
    (∑ j ∈ univ.erase (0:ZMod T), Alias.baseWeight Q r * (cycleCoeff Q T j r)^2 *
      D * (CP.density phase (shifts T (2*Q) d m) j)^3) ≤
      (0.920368+ε) * (Alias.baseWeight Q r * D) := by
  intro D
  by_cases h : IsUnit r
  · have h₁ := (cycle_erase (T:=T) (d:=d) (m:=m) r).trans
      (hx _ (rep_pos ho r) (rep_lt r) ((rep_coprime ho r).mpr h)).2
    have hD : 0 ≤ D := Alias.diag_nonneg (d:=d) r
    have hb : 0 ≤ Alias.baseWeight Q r := by unfold Alias.baseWeight; rw [ite_eq_left h]; positivity
    apply le_trans _ (mul_le_mul_of_nonneg_right h₁ (mul_nonneg hb hD))
    rw [sum_mul]
    exact le_of_eq (sum_congr rfl fun _ _ => by ring)
  · simp [Alias.baseWeight,h]

theorem cycle_bound (ho : Odd Q) (hs : Squarefree Q) (hB : 255*7*31*127 ∣ Q)
    (h₂ : 2^d ≡ 1 [MOD Q])
    (hD : (∑ r ∈ openNumerators Q, Alias.aliasD Q d 3 r) / (Q.totient:ℝ) ≤ 1.01606)
    (hR : (∑ r ∈ openNumerators Q, Alias.penalty (fun i => Alias.residual Q d r i ^ 2)) /
      (Q.totient:ℝ) ≤ 0.0521)
    (hx : MassBound (2*Q) T d m (1/100000)) :
    cycleMass Q T d m + 1/100000 ≤ 2 - 1/20000 := by
  have h0 : cyclePower Q T d m 0 ≤ (1+1/100000)^2 * 1.01606 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hD (by norm_num))
    refine cycle_zero (by norm_num) fun r hr => ?_
    exact (hx _ (rep_pos ho r) (rep_lt r) ((rep_coprime ho r).mpr hr)).1
  have h1 : (∑ j ∈ univ.erase (0:ZMod T), cyclePower Q T d m j) ≤
      (0.920368+1/100000) * 1.06896 := by
    apply le_trans (sum_le_sum (fun j _ => cycle_nonzero (m:=m) ho hs hB h₂ j)) _
    rw [← expect_sum_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left (Alias.diag_mean hD hR) (by norm_num))
    rw [mul_expect]
    exact expect_le_expect fun r _ => cycle_row ho r hx
  have hfull := cycle_parseval Q T d m
  rw [← add_sum_erase _ _ (mem_univ (0:ZMod T))] at hfull
  linarith only [h0,h1,hfull]


end
end GBLin.Fiber

end

/- CycleConclusion -/
section

/-! The cyclic comparison gives a strict saving on the full aligned short range. -/

namespace GBLin.Fiber
open Finset Filter
open scoped BigOperators ComplexConjugate
noncomputable section

open GoldbachLiLiuCanonicalPrefix
def OrbitBounds : Prop :=
  ∀ (Q d : ℕ) [NeZero Q] [NeZero d], Odd Q → Squarefree Q → 255*7*31*127 ∣ Q →
    2^d ≡ 1 [MOD Q] →
    (∑ r ∈ openNumerators Q, Alias.aliasD Q d 3 r) / (Q.totient:ℝ) ≤ 1.01606 ∧
    (∑ r ∈ openNumerators Q, Alias.penalty (fun i => Alias.residual Q d r i ^ 2)) /
      (Q.totient:ℝ) ≤ 0.0521

theorem conclusion (hw : HasRealWeight) (hb : OrbitBounds) : Target := by
  obtain ⟨d,Q,hd,hQ,ho,hs,hB,h₂,hdiv,hx⟩ := choose_fibers hw (1/100000) (by norm_num)
  have : NeZero d := ⟨hd.ne'⟩
  have : NeZero Q := ⟨hQ.ne'⟩
  obtain ⟨hD,hR⟩ := hb Q d ho hs hB h₂
  apply target_of_aligned (show (0:ℝ)<1/20000 by norm_num) d (2*Q)
  filter_upwards [hx, mass_cycle (d:=d) ho (show (0:ℝ) < 1/100000 by norm_num),
    eventually_gt_atTop 0, (Aligned.tendsto_mul (2*Q)).eventually
      (Aligned.eventually_length d (eventually_gt_atTop 0))] with T hT hm hn hlen
  intro m h₀ h₁
  have : NeZero T := ⟨hn.ne'⟩
  have : NeZero m := ⟨(hlen m h₀).ne'⟩
  have hal : aligned d m (2*Q) T := ⟨h₀,by convert h₁ using 2; norm_num⟩
  have hh := cycle_bound ho hs hB h₂ hD hR (hT m hal)
  refine (hm m (hdiv m) hal).trans ?_
  gcongr

end
end GBLin.Fiber

end
