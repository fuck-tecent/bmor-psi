import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.SmoothDefs

/-!
Positive translation of the last interval in a three-dimensional box.
Each extra Fourier multiplier averages over a single shift in [1,L].
The two interval inclusions below are proved by injections on the
original integers, hence are valid for any modulus and interval length.
We use the finite Fourier identities from Dwork.Tau and Dwork.Tau.Recip.
-/

noncomputable section

open Finset
namespace Dwork.Tau.Mean

namespace Shift

variable {q L : ℕ} [NeZero q]

private def transform (I : Finset ℕ) (L m : ℕ) (x : ZMod q) : ℂ :=
  (q : ℂ)⁻¹ * ∑ t : ZMod q, weight I L m t * phase (x * t)

private lemma transform_succ (I : Finset ℕ) (L m : ℕ) (x : ZMod q) :
    transform I L (m+1) x =
      (∑ j ∈ Icc 1 L, transform I L m (x + (j : ZMod q))) / L := by
  simp only [transform, mul_sum, sum_div]
  rw [sum_comm (s := Icc 1 L)]
  refine sum_congr rfl fun t _ => ?_
  have he : coef (Icc 1 L) (-t) = ∑ j ∈ Icc 1 L, phase ((j : ZMod q) * t) := by
    simp only [coef, neg_mul_neg]
  simp only [weight, pow_succ, he, add_mul, phase_add]
  simp only [sum_div, mul_sum, sum_mul]
  exact sum_congr rfl fun j _ => by ring

private lemma transform_zero (I : Finset ℕ) (L : ℕ) (x : ZMod q) :
    (transform I L 0 x).re = ((I.filter (fun n : ℕ => (n : ZMod q) = x)).card : ℝ) := by
  simp only [transform, weight, pow_zero, mul_one, ← inversion, Complex.natCast_re]

private lemma up_one (w W : ℕ) (x : ZMod q) {j : ℕ} (hj : j ≤ L) :
    (transform (Ioc w W) L 0 x).re ≤
      (transform (Ioc w (W+L)) L 0 (x + (j : ZMod q))).re := by
  rw [transform_zero, transform_zero, Nat.cast_le]
  refine card_le_card_of_injOn (fun n => n+j) ?_ ?_
  · intro n hn
    obtain ⟨hn,e⟩ := mem_filter.mp hn
    obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp only; omega,by dsimp only; omega⟩,by rw [Nat.cast_add,e]⟩
  · intro n _ n' _ hn
    exact Nat.add_right_cancel hn

private lemma down_one (w W : ℕ) (x : ZMod q) {j : ℕ} (hj : j ≤ L) :
    (transform (Ioc (w+L) W) L 0 (x + (j : ZMod q))).re ≤
      (transform (Ioc w W) L 0 x).re := by
  rw [transform_zero, transform_zero, Nat.cast_le]
  refine card_le_card_of_injOn (fun n => n-j) ?_ ?_
  · intro n hn
    obtain ⟨hn,e⟩ := mem_filter.mp hn
    obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp only; omega,by dsimp only; omega⟩,?_⟩
    dsimp only
    rw [← add_left_inj (j : ZMod q), ← Nat.cast_add, Nat.sub_add_cancel (by omega), e]
  · intro n hn n' hn' he
    have h := (mem_Ioc.mp (mem_filter.mp hn).1).1
    have h' := (mem_Ioc.mp (mem_filter.mp hn').1).1
    dsimp only at he
    omega

private lemma up_many (hL : 1 ≤ L) (w W m : ℕ) (x : ZMod q) :
    (transform (Ioc w W) L 0 x).re ≤
      (transform (Ioc w (W + m * L)) L m x).re := by
  induction m generalizing x W with
  | zero => simp
  | succ m ih =>
    have hl : (0 : ℝ) < L := by exact_mod_cast hL
    rw [show W + (m+1)*L = W+L + m*L by rw [Nat.succ_mul]; omega,
      transform_succ, Complex.div_natCast_re, Complex.re_sum, le_div_iff₀ hl]
    calc
      _ = ∑ _j ∈ Icc 1 L, (transform (Ioc w W) L 0 x).re := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_comm]
      _ ≤ _ := sum_le_sum fun j hj =>
        (up_one w W x (mem_Icc.mp hj).2).trans (ih (W+L) (x + (j : ZMod q)))

private lemma down_many (hL : 1 ≤ L) (w W m : ℕ) (x : ZMod q) :
    (transform (Ioc (w + m * L) W) L m x).re ≤
      (transform (Ioc w W) L 0 x).re := by
  induction m generalizing x w with
  | zero => simp
  | succ m ih =>
    have hl : (0 : ℝ) < L := by exact_mod_cast hL
    rw [show w + (m+1)*L = w+L + m*L by rw [Nat.succ_mul]; omega,
      transform_succ, Complex.div_natCast_re, Complex.re_sum, div_le_iff₀ hl]
    calc
      _ ≤ ∑ _j ∈ Icc 1 L, (transform (Ioc w W) L 0 x).re :=
        sum_le_sum fun j hj => (ih (w+L) (x + (j : ZMod q))).trans (down_one w W x (mem_Icc.mp hj).2)
      _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_comm]


private def count (a : ℤ) (q u U v V : ℕ) [NeZero q] (I : Finset ℕ) (L m : ℕ) : ℝ :=
  ∑ y ∈ Recip.units q v V, ∑ x ∈ Recip.units q u U,
    (transform I L m ((res a q : ZMod q) * (y : ZMod q)⁻¹ * (x : ZMod q)⁻¹)).re

private lemma count_eq (a : ℤ) (u U v V : ℕ) (I : Finset ℕ) (L m : ℕ) :
    count a q u U v V I L m =
      ((q : ℂ)⁻¹ * ∑ t : ZMod q, weight I L m t * Recip.block u U v V (res a q) t).re := by
  simp only [count, transform, ← Complex.re_sum, ← mul_sum]
  apply congrArg Complex.re
  apply congrArg (fun z : ℂ => (q : ℂ)⁻¹ * z)
  simp only [Recip.block, Recip.invK, mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun x _ => ?_
  apply congrArg (fun z : ZMod q => weight I L m t * phase z)
  unfold Recip.freq
  ring

private lemma count_zero {a : ℤ} (ha : a.natAbs.Coprime q) (u U v V : ℕ)
    (I : Finset ℕ) (L : ℕ) :
    count a q u U v V I L 0 = N q (res a q) (Ioc u U) (Ioc v V) I := by
  rw [count_eq]
  simp only [weight, pow_zero, mul_one, ← Recip.N_eq u U v V I
    (res_coprime (NeZero.pos q) ha), Complex.ofReal_re]

private lemma count_main (a : ℤ) (u U v V : ℕ) (I : Finset ℕ) (m : ℕ) (hL : 1 ≤ L) :
    count a q u U v V I L m =
      main q u U v V I + (full a q u U v V I L m).re := by
  have hl : (L : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hL)
  have h0 : weight I L m (0 : ZMod q) = (I.card : ℂ) := by
    rw [weight,neg_zero,coef_zero,coef_zero,Nat.card_Icc,Nat.add_sub_cancel,
      div_self hl,one_pow,mul_one]
  have he : (q : ℂ)⁻¹ * (weight I L m (0 : ZMod q) *
      Recip.block u U v V (res a q) (0 : ZMod q)) = (main q u U v V I : ℂ) := by
    rw [h0,Recip.block_zero,main]
    push_cast
    ring
  rw [count_eq, ← add_sum_erase _ _ (mem_univ (0 : ZMod q)), mul_add, he,
    Complex.add_re, Complex.ofReal_re, full]

omit [NeZero q] in
private lemma main_le {u U v V m : ℕ} {I J : Finset ℕ}
    (h : I.card ≤ J.card + m) :
    main q u U v V I ≤ main q u U v V J + (U : ℝ) * V * m / q := by
  have hU := Recip.units_card_le q u U
  have hV := Recip.units_card_le q v V
  rw [main, main, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have he := Nat.mul_le_mul_left
    ((Recip.units q u U).card * (Recip.units q v V).card) h
  rw [Nat.mul_add] at he
  exact_mod_cast he.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right m (Nat.mul_le_mul hU hV)) _)

theorem upper {a : ℤ} {u U v V w W m : ℕ} (ha : a.natAbs.Coprime q) (hL : 1 ≤ L) :
    N q (res a q) (Ioc u U) (Ioc v V) (Ioc w W) ≤
      main q u U v V (Ioc w W) + (U : ℝ) * V * (m*L : ℕ) / q +
        (full a q u U v V (Ioc w (W + m*L)) L m).re := by
  have hb : count a q u U v V (Ioc w W) L 0 ≤
      count a q u U v V (Ioc w (W+m*L)) L m :=
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => up_many hL w W m _
  rw [count_zero ha, count_main _ _ _ _ _ _ _ hL] at hb
  exact hb.trans <| add_le_add_left
    (main_le (by rw [Nat.card_Ioc,Nat.card_Ioc]; omega)) _

theorem lower {a : ℤ} {u U v V w W m : ℕ} (ha : a.natAbs.Coprime q) (hL : 1 ≤ L) :
    main q u U v V (Ioc w W) +
        (full a q u U v V (Ioc (w+m*L) W) L m).re ≤
      N q (res a q) (Ioc u U) (Ioc v V) (Ioc w W) +
        (U : ℝ) * V * (m*L : ℕ) / q := by
  have hb : count a q u U v V (Ioc (w+m*L) W) L m ≤
      count a q u U v V (Ioc w W) L 0 :=
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => down_many hL w W m _
  rw [count_zero ha, count_main _ _ _ _ _ _ _ hL] at hb
  have hmain : main q u U v V (Ioc w W) ≤
      main q u U v V (Ioc (w+m*L) W) + (U : ℝ) * V * (m*L : ℕ) / q :=
    main_le (by rw [Nat.card_Ioc,Nat.card_Ioc]; omega)
  exact (add_le_add_left hmain _).trans (by
    rw [add_right_comm]
    exact add_le_add_left hb _)

end Shift

theorem osc_le_full {a : ℤ} {q u U v V w W L m : ℕ} [NeZero q]
    (ha : a.natAbs.Coprime q) (hL : 1 ≤ L) :
    osc a q u U v V w W ≤
      ‖full a q u U v V (Ioc w (W + m * L)) L m‖ +
      ‖full a q u U v V (Ioc (w + m * L) W) L m‖ +
      (U : ℝ) * V * (m * L : ℕ) / q := by
  have h₁ := Shift.upper (u := u) (U := U) (v := v) (V := V) (w := w) (W := W)
    (m := m) ha hL
  have h₂ := Shift.lower (u := u) (U := U) (v := v) (V := V) (w := w) (W := W)
    (m := m) ha hL
  have hp := Complex.re_le_norm (full a q u U v V (Ioc w (W+m*L)) L m)
  have hn := (abs_le.mp (Complex.abs_re_le_norm
    (full a q u U v V (Ioc (w+m*L) W) L m))).1
  rw [osc, abs_le]
  constructor
  · linarith only [h₂,hn,norm_nonneg (full a q u U v V (Ioc w (W+m*L)) L m)]
  · linarith only [h₁,hp,norm_nonneg (full a q u U v V (Ioc (w+m*L) W) L m)]

end Dwork.Tau.Mean
