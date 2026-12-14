import Mathlib

namespace Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness

open Finset
open scoped ComplexConjugate BigOperators

noncomputable section

variable {N : ℕ} [NeZero N]

abbrev G (N : ℕ) := ZMod N

def E (f : G N → ℝ) : ℝ := (∑ x, f x) / (N : ℝ)

def C (f : G N → ℂ) : ℂ := (∑ x, f x) / (N : ℂ)

def ch (r x : G N) : ℂ := ZMod.stdAddChar (-(r * x))

def F (f : G N → ℝ) (r : G N) : ℂ := C (fun x => (f x : ℂ) * ch r x)

def P (a : G N → ℂ) (x : G N) : ℂ := ∑ r, a r * ch r x

lemma Enonneg {f : G N → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ E f :=
  div_nonneg (sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

lemma Emono {f g : G N → ℝ} (h : ∀ x, f x ≤ g x) : E f ≤ E g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

lemma Eadd (f g : G N → ℝ) : E (fun x => f x + g x) = E f + E g := by
  simp [E, sum_add_distrib, add_div]

lemma Esub (f g : G N → ℝ) : E (fun x => f x - g x) = E f - E g := by
  simp [E, sum_sub_distrib, sub_div]

lemma Emul (a : ℝ) (f : G N → ℝ) : E (fun x => a * f x) = a * E f := by
  simp [E, ← mul_sum]; ring

lemma Econst (a : ℝ) : E (fun _ : G N => a) = a := by
  simp [E, ZMod.card, NeZero.ne (N : ℝ)]

lemma Eshift (g : G N → ℝ) (n : G N) : E (fun x => g (n - x)) = E g := by
  unfold E
  congr 1
  exact Fintype.sum_equiv ((Equiv.neg (G N)).trans (Equiv.addLeft n)) _ _ (fun x => by simp [sub_eq_add_neg])

lemma Cof (f : G N → ℝ) : C (fun x => (f x : ℂ)) = (E f : ℂ) := by
  simp [C, E]

lemma Csum {ι : Type*} (s : Finset ι) (f : ι → G N → ℂ) :
    C (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, C (f i) := by
  simp only [C, ← sum_div]
  rw [sum_comm]

lemma Cmul (a : ℂ) (f : G N → ℂ) : C (fun x => a * f x) = a * C f := by
  simp [C, ← mul_sum]; ring

lemma Csub (f g : G N → ℂ) : C (fun x => f x - g x) = C f - C g := by
  simp [C, sum_sub_distrib, sub_div]

lemma cn (r x : G N) : ‖ch r x‖ = 1 := by
  simp [ch, ZMod.stdAddChar_apply]

lemma cconj (r x : G N) : conj (ch r x) = ch (-r) x := by
  unfold ch
  rw [show -(-r * x) = -(-(r * x)) by ring, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply,
    AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  simp

lemma csub (r s x : G N) : ch r x * conj (ch s x) = ch (r - s) x := by
  rw [cconj]
  unfold ch
  rw [← AddChar.map_add_eq_mul]
  congr 1
  ring

lemma cflip (r x : G N) : ch r (-x) = conj (ch r x) := by
  rw [cconj]
  simp [ch]

lemma Fzero (f : G N → ℝ) : F f 0 = (E f : ℂ) := by
  simp [F, ch, C, E]

lemma Fone (r : G N) : F (fun _ => 1) r = if r = 0 then 1 else 0 := by
  classical
  by_cases h : r = 0
  · subst r; simp [Fzero, Econst]
  · simp only [F, C, ch, Complex.ofReal_one, one_mul, ← neg_mul]
    have z := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N (neg_ne_zero.mpr h))
    simp only [AddChar.mulShift_apply] at z
    rw [z, zero_div]
    simp [h]

lemma inversion (f : G N → ℝ) (x : G N) : P (F f) (-x) = (f x : ℂ) := by
  have hf (r : G N) : F f r = ZMod.dft (fun j => (f j : ℂ)) r / (N : ℂ) := by
    simp only [F, C, ch, ZMod.dft_apply, smul_eq_mul]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [mul_comm r j, mul_comm]
  simp only [P, hf, div_mul_eq_mul_div, ← sum_div]
  have e := congrFun (ZMod.dft_dft (fun j => (f j : ℂ))) (-x)
  rw [ZMod.dft_apply] at e
  simpa only [smul_eq_mul, neg_neg] using
    (show (∑ r, ZMod.dft (fun j => (f j : ℂ)) r * ch r (-x)) / (N : ℂ) = (f x : ℂ) by
      apply (div_eq_iff (NeZero.ne (N : ℂ))).2
      simpa only [ch, smul_eq_mul, neg_neg, mul_comm] using e)

lemma parseP (a : G N → ℂ) : E (fun x => ‖P a x‖ ^ 2) = ∑ r, ‖a r‖ ^ 2 := by
  classical
  have hgram : (E (fun x => ‖P a x‖ ^ 2) : ℂ) = ∑ r, ∑ s, a r * conj (a s) * F (fun _ => 1) (r - s) := by
    rw [← Cof]
    simp only [Complex.ofReal_pow, ← Complex.mul_conj', P, map_sum, map_mul, Finset.sum_mul_sum]
    calc C (fun x => ∑ r, ∑ s, a r * ch r x * (conj (a s) * conj (ch s x)))
        = C (fun x => ∑ r, ∑ s, (a r * conj (a s)) * ((1 : ℂ) * ch (r - s) x)) := by
          congr 1; funext x; refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
          rw [← csub]; ring
      _ = ∑ r, ∑ s, a r * conj (a s) * F (fun _ => 1) (r - s) := by
          rw [Csum]
          refine sum_congr rfl fun r _ => ?_
          rw [Csum]
          simp only [Cmul, F, Complex.ofReal_one]
  simp only [Fone, sub_eq_zero, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true,
    Complex.mul_conj'] at hgram
  exact_mod_cast hgram

lemma parseF (f : G N → ℝ) : (∑ r, ‖F f r‖ ^ 2) = E (fun x => (f x) ^ 2) := by
  rw [← parseP]
  unfold E
  congr 1
  rw [← Equiv.sum_comp (Equiv.neg (G N)) (fun x => ‖P (F f) x‖ ^ 2)]
  simp [inversion, Real.norm_eq_abs]

lemma boundF (f : G N → ℝ) (hf : ∀ x, 0 ≤ f x) (r : G N) : ‖F f r‖ ≤ E f := by
  unfold F C E
  rw [norm_div]
  simp only [Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact (norm_sum_le _ _).trans (sum_le_sum fun x _ => by
    simp [cn, Real.norm_eq_abs, abs_of_nonneg (hf x)])

/-- Binary convolution on ZMod N. -/
def conv2 (f g : G N → ℝ) (n : G N) : ℝ :=
  E (fun x => f x * g (n - x))

/-- Ternary convolution on ZMod N. -/
def conv3 (f g h : G N → ℝ) (n : G N) : ℝ :=
  E (fun x => f x * conv2 g h (n - x))

lemma conv2_nonneg {f g : G N → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (n : G N) :
    0 ≤ conv2 f g n :=
  Enonneg fun x => mul_nonneg (hf x) (hg (n - x))

lemma conv2_mono_left {f₁ f₂ g : G N → ℝ} (hf : ∀ x, f₁ x ≤ f₂ x) (hg : ∀ x, 0 ≤ g x) (n : G N) :
    conv2 f₁ g n ≤ conv2 f₂ g n :=
  Emono fun x => mul_le_mul_of_nonneg_right (hf x) (hg (n - x))

lemma E_conv2 (f g : G N → ℝ) : E (conv2 f g) = E f * E g := by
  unfold conv2 E
  simp only [← sum_div]
  rw [sum_comm]
  simp only [← mul_sum]
  have hshift (x : G N) : (∑ n : G N, g (n - x)) = ∑ y : G N, g y :=
    Fintype.sum_equiv (Equiv.subRight x) _ _ fun _ => rfl
  simp only [hshift, ← sum_mul]
  ring

set_option maxHeartbeats 800000 in
lemma F_conv2 (f g : G N → ℝ) (r : G N) : F (conv2 f g) r = F f r * F g r := by
  unfold F conv2 C E
  have hch (x n : G N) : ch r n = ch r x * ch r (n - x) := by
    unfold ch
    rw [← AddChar.map_add_eq_mul]
    congr 1
    rw [mul_sub, neg_sub]
    abel
  have hshift (x : G N) :
      (∑ n : G N, (g (n - x) : ℂ) * ch r (n - x)) = ∑ y : G N, (g y : ℂ) * ch r y := by
    rw [← Equiv.sum_comp (Equiv.addRight x)]
    refine sum_congr rfl fun y _ => ?_
    simp
  have hnum : (∑ n : G N, (∑ x : G N, (f x : ℂ) * (g (n - x) : ℂ)) * ch r n) =
      (∑ x : G N, (f x : ℂ) * ch r x) * (∑ y : G N, (g y : ℂ) * ch r y) := by
    calc ∑ n : G N, (∑ x : G N, (f x : ℂ) * (g (n - x) : ℂ)) * ch r n
        = ∑ n : G N, ∑ x : G N, (f x : ℂ) * (g (n - x) : ℂ) * ch r n :=
          sum_congr rfl fun n _ => sum_mul _ _ _
      _ = ∑ x : G N, ∑ n : G N, (f x : ℂ) * (g (n - x) : ℂ) * ch r n := sum_comm
      _ = ∑ x : G N, ((f x : ℂ) * ch r x) * (∑ n : G N, (g (n - x) : ℂ) * ch r (n - x)) := by
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun n _ => ?_
          rw [hch x n]
          exact mul_mul_mul_comm (f x : ℂ) (g (n - x) : ℂ) (ch r x) (ch r (n - x))
      _ = ∑ x : G N, ((f x : ℂ) * ch r x) * (∑ y : G N, (g y : ℂ) * ch r y) := by
          refine sum_congr rfl fun x _ => by rw [hshift x]
      _ = (∑ x : G N, (f x : ℂ) * ch r x) * (∑ y : G N, (g y : ℂ) * ch r y) :=
          (sum_mul _ _ _).symm
  dsimp only
  calc (∑ n : G N, ((((∑ x : G N, f x * g (n - x)) / (N : ℝ) : ℝ) : ℂ)) * ch r n) / (N : ℂ)
      = ((∑ n : G N, (∑ x : G N, (f x : ℂ) * (g (n - x) : ℂ)) * ch r n) / (N : ℂ)) / (N : ℂ) := by
        congr 1
        rw [Finset.sum_div]
        refine sum_congr rfl fun n _ => ?_
        push_cast
        rw [div_mul_eq_mul_div]
    _ = ((∑ x : G N, (f x : ℂ) * ch r x) * (∑ y : G N, (g y : ℂ) * ch r y)) / ((N : ℂ) * (N : ℂ)) := by
        rw [hnum, div_div]
    _ = ((∑ x : G N, (f x : ℂ) * ch r x) / (N : ℂ)) * ((∑ y : G N, (g y : ℂ) * ch r y) / (N : ℂ)) := by
        rw [div_mul_div_comm]

lemma F_neg_eq_conj (f : G N → ℝ) (r : G N) :
    F (fun x => f (-x)) r = conj (F f r) := by
  unfold F C
  have hN : conj (N : ℂ) = (N : ℂ) := Complex.conj_natCast N
  rw [map_div₀, hN, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg (G N))
    (fun x : G N => (f (-x) : ℂ) * ch r x)
    (fun x : G N => (starRingEnd ℂ) ((f x : ℂ) * ch r x)) fun x => ?_
  simp only [Equiv.neg_apply, map_mul, Complex.conj_ofReal, cflip, starRingEnd_self_apply]

lemma conv2_eq_fourier (f g : G N → ℝ) (n : G N) :
    (conv2 f g n : ℂ) = ∑ r : G N, F f r * F g r * ch r (-n) := by
  have h := inversion (conv2 f g) n
  rw [← h]
  unfold P
  refine sum_congr rfl fun r _ => ?_
  rw [F_conv2]

lemma conv3_eq_fourier (f g h : G N → ℝ) (n : G N) :
    (conv3 f g h n : ℂ) = ∑ r : G N, F f r * F g r * F h r * ch r (-n) := by
  have h1 : conv3 f g h n = conv2 f (conv2 g h) n := rfl
  rw [h1, conv2_eq_fourier]
  refine sum_congr rfl fun r _ => ?_
  rw [F_conv2]
  ring

private lemma norm_exp_I_sub_one_le (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
  have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hcos_sin : (Real.cos t - 1) * (Real.cos t - 1) + Real.sin t * Real.sin t =
        4 * (Real.sin (t / 2)) ^ 2 := by
      have h1 : Real.cos t = 1 - 2 * (Real.sin (t / 2)) ^ 2 := by
        have := Real.cos_two_mul' (t / 2)
        have h2 : 2 * (t / 2) = t := by ring
        rw [h2] at this
        nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
      have h2 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
        have := Real.sin_two_mul (t / 2)
        have h3 : 2 * (t / 2) = t := by ring
        rwa [h3] at this
      rw [h1, h2]
      nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
    rw [hcos_sin]
    have hsin_le : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
    have hsq_le : (Real.sin (t / 2)) ^ 2 ≤ (t / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
    nlinarith
  have hle : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |t| ^ 2 := by
    rwa [sq_abs]
  exact le_of_sq_le_sq hle (abs_nonneg t)

private lemma norm_exp_I_sub_exp_I_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have h1 : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact norm_exp_I_sub_one_le (a - b)

private lemma norm_ch_sub_ch_le (r y y₀ : G N) :
    ‖ch r (y - y₀) - 1‖ ≤ 2 * Real.pi * |((r * y).val : ℝ) - ((r * y₀).val : ℝ)| / (N : ℝ) := by
  have hmul : ch r (y - y₀) = ch r y * conj (ch r y₀) := by
    rw [cconj]
    unfold ch
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  have h1 : ‖ch r (y - y₀) - 1‖ = ‖ch r y - ch r y₀‖ := by
    rw [hmul]
    have hunit : ‖ch r y₀‖ = 1 := cn r y₀
    have hprod : ch r y₀ * conj (ch r y₀) = 1 := by
      rw [Complex.mul_conj', hunit]
      norm_num
    calc ‖ch r y * conj (ch r y₀) - 1‖
        = ‖(ch r y - ch r y₀) * conj (ch r y₀)‖ := by rw [sub_mul, hprod]
      _ = ‖ch r y - ch r y₀‖ * ‖conj (ch r y₀)‖ := norm_mul _ _
      _ = ‖ch r y - ch r y₀‖ := by rw [Complex.norm_conj, hunit, mul_one]
  rw [h1]
  have hch_exp (z : G N) :
      ch r z = Complex.exp (((-2 * Real.pi * ((r * z).val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
    calc ch r z = ZMod.stdAddChar ((-((r * z).val : ℤ) : ℤ) : ZMod N) := by simp [ch]
      _ = Complex.exp (((-2 * Real.pi * ((r * z).val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
        rw [ZMod.stdAddChar_coe]
        push_cast
        congr 1
        ring
  rw [hch_exp y, hch_exp y₀]
  refine (norm_exp_I_sub_exp_I_le _ _).trans ?_
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hdiff : -2 * Real.pi * ((r * y).val : ℝ) / (N : ℝ) -
      -2 * Real.pi * ((r * y₀).val : ℝ) / (N : ℝ) =
      -(2 * Real.pi / (N : ℝ)) * (((r * y).val : ℝ) - ((r * y₀).val : ℝ)) := by ring
  rw [hdiff, abs_mul, abs_neg, abs_of_pos (div_pos (by positivity) hNpos)]
  linarith [show 2 * Real.pi / (N : ℝ) * |((r * y).val : ℝ) - ((r * y₀).val : ℝ)| =
      2 * Real.pi * |((r * y).val : ℝ) - ((r * y₀).val : ℝ)| / (N : ℝ) by ring]

/-- Pigeonhole construction of a Bohr set on ZMod N for a finite frequency set S. -/
lemma exists_bohr_set (S : Finset (G N)) (K_div : ℕ) (hK : 1 ≤ K_div) :
    ∃ B : Finset (G N), B.Nonempty ∧
      (N : ℝ) ≤ (B.card : ℝ) * (K_div : ℝ) ^ S.card ∧
      ∀ x ∈ B, ∀ r ∈ S, ‖ch r x - 1‖ ≤ 2 * Real.pi / (K_div : ℝ) := by
  classical
  have hNpos : 0 < N := NeZero.pos N
  let bucket : G N → (S → Fin K_div) := fun y r =>
    ⟨((r.1 * y).val * K_div) / N, by
      rw [Nat.div_lt_iff_lt_mul hNpos]
      have hlt : (r.1 * y).val < N := ZMod.val_lt _
      nlinarith⟩
  have hcard_cod : Fintype.card (S → Fin K_div) = K_div ^ S.card := by
    simp [Fintype.card_fin]
  have hcard_dom : Fintype.card (G N) = N := ZMod.card N
  -- Pigeonhole: sum of fiber sizes = N, so some fiber has size * K_div^S.card >= N.
  have hex : ∃ c : S → Fin K_div, N ≤ (univ.filter (fun y : G N => bucket y = c)).card * K_div ^ S.card := by
    by_contra hno
    push Not at hno
    have hsum : ∑ c : S → Fin K_div, (univ.filter (fun y : G N => bucket y = c)).card = N := by
      calc ∑ c : S → Fin K_div, (univ.filter (fun y : G N => bucket y = c)).card
          = (univ : Finset (G N)).card :=
            (Finset.card_eq_sum_card_fiberwise (f := bucket) (s := univ) (t := univ)
              (fun _ _ => mem_univ _)).symm
        _ = N := by simp [hcard_dom]
    have hlt_sum : (∑ c : S → Fin K_div, (univ.filter (fun y : G N => bucket y = c)).card) *
        K_div ^ S.card < (Fintype.card (S → Fin K_div)) * N := by
      rw [Finset.sum_mul]
      have hnonempty : (univ : Finset (S → Fin K_div)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨fun _ => ⟨0, by omega⟩⟩
      calc ∑ c : S → Fin K_div, (univ.filter (fun y : G N => bucket y = c)).card * K_div ^ S.card
          < ∑ _c : S → Fin K_div, N := Finset.sum_lt_sum_of_nonempty hnonempty (fun c _ => hno c)
        _ = (Fintype.card (S → Fin K_div)) * N := by simp
    rw [hsum, hcard_cod, mul_comm] at hlt_sum
    exact lt_irrefl _ hlt_sum
  obtain ⟨c, hc⟩ := hex
  let A := univ.filter (fun y : G N => bucket y = c)
  have hA_ne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    simp only [A, hemp, Finset.card_empty, zero_mul] at hc
    omega
  obtain ⟨y₀, hy₀⟩ := hA_ne
  let B := A.image (fun y => y - y₀)
  have hB_card : B.card = A.card := by
    refine Finset.card_image_of_injective A fun y₁ y₂ h => ?_
    exact sub_left_inj.mp h
  refine ⟨B, ⟨0, Finset.mem_image.mpr ⟨y₀, hy₀, sub_self y₀⟩⟩, ?_, ?_⟩
  · rw [hB_card]
    exact_mod_cast hc
  · intro x hx r hr
    obtain ⟨y, hyA, rfl⟩ := Finset.mem_image.mp hx
    have hby : bucket y ⟨r, hr⟩ = c ⟨r, hr⟩ := congrFun (Finset.mem_filter.mp hyA).2 ⟨r, hr⟩
    have hby0 : bucket y₀ ⟨r, hr⟩ = c ⟨r, hr⟩ := congrFun (Finset.mem_filter.mp hy₀).2 ⟨r, hr⟩
    have hq_eq : ((r * y).val * K_div) / N = ((r * y₀).val * K_div) / N := by
      have := congrArg Fin.val (hby.trans hby0.symm)
      simpa [bucket] using this
    have hdiff_nat : |(((r * y).val : ℝ) - ((r * y₀).val : ℝ))| * (K_div : ℝ) ≤ (N : ℝ) := by
      let a := (r * y).val * K_div
      let b := (r * y₀).val * K_div
      have ha : a = (a / N) * N + a % N := by
        have := Nat.div_add_mod a N
        linarith
      have hb : b = (b / N) * N + b % N := by
        have := Nat.div_add_mod b N
        linarith
      have hma : a % N < N := Nat.mod_lt a hNpos
      have hmb : b % N < N := Nat.mod_lt b hNpos
      have hdiv : a / N = b / N := hq_eq
      have hdiffR : |(a : ℝ) - (b : ℝ)| ≤ (N : ℝ) := by
        have haR : (a : ℝ) = ((a / N : ℕ) : ℝ) * (N : ℝ) + ((a % N : ℕ) : ℝ) := by exact_mod_cast ha
        have hbR : (b : ℝ) = ((b / N : ℕ) : ℝ) * (N : ℝ) + ((b % N : ℕ) : ℝ) := by exact_mod_cast hb
        rw [haR, hbR, hdiv]
        have hmaR : ((a % N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hma.le
        have hmbR : ((b % N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmb.le
        have hma0 : (0 : ℝ) ≤ ((a % N : ℕ) : ℝ) := Nat.cast_nonneg _
        have hmb0 : (0 : ℝ) ≤ ((b % N : ℕ) : ℝ) := Nat.cast_nonneg _
        rw [abs_le]
        constructor <;> linarith
      have hab : (a : ℝ) - (b : ℝ) = (((r * y).val : ℝ) - ((r * y₀).val : ℝ)) * (K_div : ℝ) := by
        simp only [a, b, Nat.cast_mul]
        ring
      rw [hab, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) K_div)] at hdiffR
      exact hdiffR
    have hKpos : (0 : ℝ) < (K_div : ℝ) := by exact_mod_cast hK
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hval_le : |((r * y).val : ℝ) - ((r * y₀).val : ℝ)| ≤ (N : ℝ) / (K_div : ℝ) :=
      (le_div_iff₀ hKpos).mpr hdiff_nat
    calc ‖ch r (y - y₀) - 1‖
        ≤ 2 * Real.pi * |((r * y).val : ℝ) - ((r * y₀).val : ℝ)| / (N : ℝ) :=
          norm_ch_sub_ch_le r y y₀
      _ ≤ 2 * Real.pi * ((N : ℝ) / (K_div : ℝ)) / (N : ℝ) := by
          gcongr
      _ = 2 * Real.pi / (K_div : ℝ) := by
          field_simp [hNposR.ne', hKpos.ne']

/-- Weighted 3-term Holder bound for ternary Fourier difference via weighted AM-GM. -/
private lemma triple_holder_tail {ι : Type*} [Fintype ι] (d a b : ι → ℝ)
    (hd : ∀ i, 0 ≤ d i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {p M D η : ℝ} (hp2 : 2 < p) (hp3 : p < 3) (hη : 0 ≤ η) (_hM : 0 ≤ M) (_hD : 0 ≤ D)
    (hsup : ∀ i, d i ≤ η)
    (h1 : ∑ i, (d i) ^ p ≤ D)
    (h2 : ∑ i, (a i) ^ p ≤ M)
    (h3 : ∑ i, (b i) ^ p ≤ M) :
    ∑ i, d i * a i * b i ≤ η ^ (3 - p) * (((p - 2) / p) * D + (2 / p) * M) := by
  have hp0 : 0 < p := by linarith
  have hw1 : 0 ≤ (p - 2) / p := div_nonneg (by linarith) hp0.le
  have hw2 : 0 ≤ 1 / p := div_nonneg zero_le_one hp0.le
  have hsumw : (p - 2) / p + 1 / p + 1 / p = 1 := by field_simp [hp0.ne']; ring
  have hpt (i : ι) : d i * a i * b i ≤
      η ^ (3 - p) * (((p - 2) / p) * (d i) ^ p + (1 / p) * (a i) ^ p + (1 / p) * (b i) ^ p) := by
    have hsplit : d i = (d i) ^ (3 - p) * (d i) ^ (p - 2) := by
      by_cases h0 : d i = 0
      · rw [h0, Real.zero_rpow (by linarith), zero_mul]
      · rw [← Real.rpow_add (lt_of_le_of_ne (hd i) (Ne.symm h0)),
          show (3 - p) + (p - 2) = 1 by ring, Real.rpow_one]
    have h1le : (d i) ^ (3 - p) ≤ η ^ (3 - p) :=
      Real.rpow_le_rpow (hd i) (hsup i) (by linarith)
    have hamgm : (d i) ^ (p - 2) * a i * b i ≤
        ((p - 2) / p) * (d i) ^ p + (1 / p) * (a i) ^ p + (1 / p) * (b i) ^ p := by
      have e1 : ((d i) ^ p) ^ ((p - 2) / p) = (d i) ^ (p - 2) := by
        rw [← Real.rpow_mul (hd i), mul_div_cancel₀ _ hp0.ne']
      have e2 : ((a i) ^ p) ^ (1 / p) = a i := by
        rw [← Real.rpow_mul (ha i), mul_div_cancel₀ _ hp0.ne', Real.rpow_one]
      have e3 : ((b i) ^ p) ^ (1 / p) = b i := by
        rw [← Real.rpow_mul (hb i), mul_div_cancel₀ _ hp0.ne', Real.rpow_one]
      have hgeom := Real.geom_mean_le_arith_mean3_weighted hw1 hw2 hw2
        (Real.rpow_nonneg (hd i) p) (Real.rpow_nonneg (ha i) p) (Real.rpow_nonneg (hb i) p) hsumw
      rw [e1, e2, e3] at hgeom
      exact hgeom
    calc d i * a i * b i
        = (d i) ^ (3 - p) * ((d i) ^ (p - 2) * a i * b i) := by
          conv_lhs => rw [hsplit]
          ring
      _ ≤ η ^ (3 - p) * (((p - 2) / p) * (d i) ^ p + (1 / p) * (a i) ^ p + (1 / p) * (b i) ^ p) := by
          refine mul_le_mul h1le hamgm
            (mul_nonneg (mul_nonneg (Real.rpow_nonneg (hd i) _) (ha i)) (hb i))
            (Real.rpow_nonneg hη _)
  calc ∑ i, d i * a i * b i
      ≤ ∑ i, η ^ (3 - p) * (((p - 2) / p) * (d i) ^ p + (1 / p) * (a i) ^ p + (1 / p) * (b i) ^ p) :=
        Finset.sum_le_sum fun i _ => hpt i
    _ = η ^ (3 - p) * (((p - 2) / p) * (∑ i, (d i) ^ p) + (1 / p) * (∑ i, (a i) ^ p) +
          (1 / p) * (∑ i, (b i) ^ p)) := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ η ^ (3 - p) * (((p - 2) / p) * D + (2 / p) * M) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hη _)
        have ha1 := mul_le_mul_of_nonneg_left h1 hw1
        have ha2 := mul_le_mul_of_nonneg_left h2 hw2
        have ha3 := mul_le_mul_of_nonneg_left h3 hw2
        have h2p : (1 / p) * M + (1 / p) * M = (2 / p) * M := by ring
        linarith

set_option maxHeartbeats 800000 in
/-- Three-variable Green transference theorem on ZMod N:
    if f1, f2, f3 are bounded by pseudorandom majorants u1, u2, u3 with L^p restriction
    bounds (2 < p < 3), and E f1 + E f2 >= 1 + delta, E f3 >= delta3,
    then conv3 f1 f2 f3 n >= (delta / 8) * delta3 for every n in ZMod N. -/
theorem ternary_transference
    {p K δ δ₃ : ℝ} (hp2 : 2 < p) (hp3 : p < 3) (hK : 1 ≤ K)
    (hδ : 0 < δ) (_hδ1 : δ ≤ 1) (hδ₃ : 0 < δ₃) (_hδ₃1 : δ₃ ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (N : ℕ) [NeZero N] (f₁ f₂ f₃ u₁ u₂ u₃ : G N → ℝ),
        (∀ x, 0 ≤ f₁ x ∧ f₁ x ≤ u₁ x ∧ 0 ≤ f₂ x ∧ f₂ x ≤ u₂ x ∧ 0 ≤ f₃ x ∧ f₃ x ≤ u₃ x) →
        1 + δ ≤ E f₁ + E f₂ →
        δ₃ ≤ E f₃ →
        (∑ r : G N, ‖F f₁ r‖ ^ p) ≤ K ^ p →
        (∑ r : G N, ‖F f₂ r‖ ^ p) ≤ K ^ p →
        (∑ r : G N, ‖F f₃ r‖ ^ p) ≤ K ^ p →
        (∀ r : G N, ‖F (fun x => u₁ x - 1) r‖ ≤ ε ∧
          ‖F (fun x => u₂ x - 1) r‖ ≤ ε ∧
          ‖F (fun x => u₃ x - 1) r‖ ≤ ε) →
        ∀ n : G N, (δ / 8) * δ₃ ≤ conv3 f₁ f₂ f₃ n := by
  classical
  have hp0 : 0 < p := by linarith
  have h3p : 0 < 3 - p := by linarith
  -- Choose η > 0 small enough that 3 * η^(3-p) * (3 * (2*K)^p) <= (δ/8) * δ₃.
  let C_tr : ℝ := 9 * (2 * K) ^ p
  have hCtr_pos : 0 < C_tr := by positivity
  let target : ℝ := (δ / 8) * δ₃
  have htarget_pos : 0 < target := by positivity
  let η : ℝ := min 1 ((target / C_tr) ^ (1 / (3 - p)))
  have hη_pos : 0 < η := lt_min one_pos (Real.rpow_pos_of_pos (div_pos htarget_pos hCtr_pos) _)
  have hη_pow : η ^ (3 - p) * C_tr ≤ target := by
    have hle : η ≤ (target / C_tr) ^ (1 / (3 - p)) := min_le_right _ _
    calc η ^ (3 - p) * C_tr
        ≤ ((target / C_tr) ^ (1 / (3 - p))) ^ (3 - p) * C_tr := by
          gcongr
      _ = (target / C_tr) * C_tr := by
          rw [← Real.rpow_mul (div_pos htarget_pos hCtr_pos).le, one_div_mul_cancel h3p.ne',
            Real.rpow_one]
      _ = target := div_mul_cancel₀ target hCtr_pos.ne'
  -- Choose K_div so that 2 * (4 * pi / K_div) <= η.
  let K_div : ℕ := max 1 ⌈8 * Real.pi / η⌉₊
  have hKdiv_pos : 1 ≤ K_div := le_max_left _ _
  have hKdiv_bound : 8 * Real.pi / (K_div : ℝ) ≤ η := by
    have hKdiv_ge : 8 * Real.pi / η ≤ (K_div : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈8 * Real.pi / η⌉₊)
    have hKdivR : (0 : ℝ) < (K_div : ℝ) := by exact_mod_cast hKdiv_pos
    rw [div_le_iff₀ hKdivR]
    have := (div_le_iff₀ hη_pos).mp hKdiv_ge
    linarith
  -- Upper bound on |S| where S = {r : |F f_i r| >= η for some i}: |S| <= 3 * (K / η)^p.
  let d_max : ℕ := ⌈3 * K ^ p / η ^ p⌉₊
  -- Choose ε so that ε * K_div ^ d_max <= δ / 4 and ε <= 1.
  let ε : ℝ := min (1 / 2) ((δ / 4) / ((K_div : ℝ) ^ d_max))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  refine ⟨ε, hε_pos, ?_⟩
  intro N inst f₁ f₂ f₃ u₁ u₂ u₃ hdom hsum12 hf3 hL1 hL2 hL3 hdec n
  -- Verify E f_i <= 2 for each i.
  have hE_le_two : ∀ (f u : G N → ℝ), (∀ x, f x ≤ u x) → ‖F (fun x => u x - 1) 0‖ ≤ ε → E f ≤ 2 := by
    intro f u hfu h0
    rw [Fzero, Complex.norm_real, Real.norm_eq_abs, Esub, Econst] at h0
    have hu1 : E u ≤ 1 + ε := by linarith [(abs_le.mp h0).2]
    have hε_half : ε ≤ 1 / 2 := min_le_left _ _
    linarith [Emono hfu]
  have hEf1_le2 : E f₁ ≤ 2 := hE_le_two f₁ u₁ (fun x => (hdom x).2.1) (hdec 0).1
  have hEf2_le2 : E f₂ ≤ 2 := hE_le_two f₂ u₂ (fun x => (hdom x).2.2.2.1) (hdec 0).2.1
  have hEf3_le2 : E f₃ ≤ 2 := hE_le_two f₃ u₃ (fun x => (hdom x).2.2.2.2.2) (hdec 0).2.2
  -- Define large spectrum S.
  let S : Finset (G N) :=
    univ.filter (fun r => η ≤ ‖F f₁ r‖ ∨ η ≤ ‖F f₂ r‖ ∨ η ≤ ‖F f₃ r‖)
  have hS_card : S.card ≤ d_max := by
    have hS_bound : (S.card : ℝ) * η ^ p ≤ 3 * K ^ p := by
      have hterm : ∀ r ∈ S, η ^ p ≤ ‖F f₁ r‖ ^ p + ‖F f₂ r‖ ^ p + ‖F f₃ r‖ ^ p := by
        intro r hr
        have hmem := (Finset.mem_filter.mp hr).2
        have h1nn : 0 ≤ ‖F f₁ r‖ ^ p := Real.rpow_nonneg (norm_nonneg _) p
        have h2nn : 0 ≤ ‖F f₂ r‖ ^ p := Real.rpow_nonneg (norm_nonneg _) p
        have h3nn : 0 ≤ ‖F f₃ r‖ ^ p := Real.rpow_nonneg (norm_nonneg _) p
        rcases hmem with h1 | h2 | h3
        · have := Real.rpow_le_rpow hη_pos.le h1 hp0.le; linarith
        · have := Real.rpow_le_rpow hη_pos.le h2 hp0.le; linarith
        · have := Real.rpow_le_rpow hη_pos.le h3 hp0.le; linarith
      calc (S.card : ℝ) * η ^ p
          = ∑ _r ∈ S, η ^ p := by simp
        _ ≤ ∑ r ∈ S, (‖F f₁ r‖ ^ p + ‖F f₂ r‖ ^ p + ‖F f₃ r‖ ^ p) := Finset.sum_le_sum hterm
        _ ≤ ∑ r : G N, (‖F f₁ r‖ ^ p + ‖F f₂ r‖ ^ p + ‖F f₃ r‖ ^ p) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun r _ _ => by positivity
        _ = (∑ r : G N, ‖F f₁ r‖ ^ p) + (∑ r : G N, ‖F f₂ r‖ ^ p) + (∑ r : G N, ‖F f₃ r‖ ^ p) := by
            simp only [Finset.sum_add_distrib]
        _ ≤ 3 * K ^ p := by linarith
    have hle : (S.card : ℝ) ≤ 3 * K ^ p / η ^ p := (le_div_iff₀ (Real.rpow_pos_of_pos hη_pos p)).mpr hS_bound
    exact_mod_cast (hle.trans (Nat.le_ceil _))
  -- Construct Bohr set B and Fejer kernel φ = β * β(-·).
  obtain ⟨B, hB_ne, hB_size, hB_ch⟩ := exists_bohr_set (N := N) S K_div hKdiv_pos
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB_ne.card_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  let β : G N → ℝ := fun x => if x ∈ B then (N : ℝ) / (B.card : ℝ) else 0
  let φ : G N → ℝ := conv2 β (fun x => β (-x))
  have hβ_nn : ∀ x, 0 ≤ β x := fun x => by
    dsimp only [β]; split_ifs <;> positivity
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x => conv2_nonneg hβ_nn (fun y => hβ_nn (-y)) x
  have hEβ : E β = 1 := by
    unfold E
    simp only [β, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp [hBpos.ne', hNpos.ne']
  have hEφ : E φ = 1 := by
    have hneg : E (fun x => β (-x)) = E β := by
      unfold E; congr 1; exact Fintype.sum_equiv (Equiv.neg (G N)) _ _ fun _ => rfl
    rw [show φ = conv2 β (fun x => β (-x)) from rfl, E_conv2, hneg, hEβ, mul_one]
  have hFφ_eq : ∀ r : G N, F φ r = ((‖F β r‖ ^ 2 : ℝ) : ℂ) := by
    intro r
    rw [show φ = conv2 β (fun x => β (-x)) from rfl, F_conv2, F_neg_eq_conj, Complex.mul_conj']
    push_cast
    rfl
  have hFβ_le1 : ∀ r : G N, ‖F β r‖ ≤ 1 := fun r => by
    have := boundF β hβ_nn r
    rwa [hEβ] at this
  have hFφ_norm : ∀ r : G N, ‖F φ r‖ = ‖F β r‖ ^ 2 := fun r => by
    rw [hFφ_eq r, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hFφ_le1 : ∀ r : G N, ‖F φ r‖ ≤ 1 := fun r => by
    rw [hFφ_norm r]
    nlinarith [norm_nonneg (F β r), hFβ_le1 r]
  have hFφ_l1 : ∑ r : G N, ‖F φ r‖ ≤ (K_div : ℝ) ^ d_max := by
    have hsum_eq : ∑ r : G N, ‖F φ r‖ = E (fun x => (β x) ^ 2) := by
      simp_rw [hFφ_norm]
      exact parseF β
    rw [hsum_eq]
    have hEβ2 : E (fun x => (β x) ^ 2) = (N : ℝ) / (B.card : ℝ) := by
      unfold E
      have hsq : ∀ x : G N, (β x) ^ 2 = if x ∈ B then ((N : ℝ) / (B.card : ℝ)) ^ 2 else 0 := by
        intro x; dsimp only [β]; split_ifs <;> simp
      simp_rw [hsq]
      simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      field_simp [hBpos.ne', hNpos.ne']
    rw [hEβ2]
    have h1 : (N : ℝ) / (B.card : ℝ) ≤ (K_div : ℝ) ^ S.card := (div_le_iff₀ hBpos).mpr (by linarith)
    refine h1.trans ?_
    exact pow_le_pow_right₀ (by exact_mod_cast hKdiv_pos) hS_card
  -- For r in S, ‖1 - F φ r‖ <= 4 * pi / K_div.
  have hFφ_near_one : ∀ r ∈ S, ‖1 - F φ r‖ ≤ 4 * Real.pi / (K_div : ℝ) := by
    intro r hr
    have hβ_near : ‖F β r - 1‖ ≤ 2 * Real.pi / (K_div : ℝ) := by
      have hsub : F β r - 1 = C (fun x => (β x : ℂ) * (ch r x - 1)) := by
        unfold F
        have h1 : (1 : ℂ) = C (fun x => (β x : ℂ)) := by rw [Cof, hEβ, Complex.ofReal_one]
        conv_lhs => rw [h1]
        rw [← Csub]
        congr 1; funext x; ring
      rw [hsub]
      unfold C
      rw [norm_div, Complex.norm_natCast]
      refine (div_le_div_of_nonneg_right (norm_sum_le _ _) hNpos.le).trans ?_
      have hterm : ∑ x : G N, ‖(β x : ℂ) * (ch r x - 1)‖ ≤
          ∑ x : G N, β x * (2 * Real.pi / (K_div : ℝ)) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hβ_nn x)]
        by_cases hx : x ∈ B
        · exact mul_le_mul_of_nonneg_left (hB_ch x hx r hr) (hβ_nn x)
        · simp [β, hx]
      calc (∑ x : G N, ‖(β x : ℂ) * (ch r x - 1)‖) / (N : ℝ)
          ≤ (∑ x : G N, β x * (2 * Real.pi / (K_div : ℝ))) / (N : ℝ) :=
            div_le_div_of_nonneg_right hterm hNpos.le
        _ = E β * (2 * Real.pi / (K_div : ℝ)) := by unfold E; rw [← Finset.sum_mul, mul_div_right_comm]
        _ = 2 * Real.pi / (K_div : ℝ) := by rw [hEβ, one_mul]
    have hnorm_ge : 1 - ‖F β r‖ ≤ 2 * Real.pi / (K_div : ℝ) := by
      have hrev : ‖(1 : ℂ)‖ - ‖F β r‖ ≤ ‖(1 : ℂ) - F β r‖ := norm_sub_norm_le _ _
      rw [norm_one, norm_sub_rev] at hrev
      exact hrev.trans hβ_near
    rw [hFφ_eq r]
    have hreal : (1 : ℂ) - ((‖F β r‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖F β r‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hreal, Complex.norm_real, Real.norm_eq_abs]
    have hnn : 0 ≤ 1 - ‖F β r‖ ^ 2 := by nlinarith [norm_nonneg (F β r), hFβ_le1 r]
    rw [abs_of_nonneg hnn]
    have hfac : 1 - ‖F β r‖ ^ 2 = (1 - ‖F β r‖) * (1 + ‖F β r‖) := by ring
    rw [hfac]
    have h1plus : 1 + ‖F β r‖ ≤ 2 := by linarith [hFβ_le1 r]
    have h1sub_nn : 0 ≤ 1 - ‖F β r‖ := by linarith [hFβ_le1 r]
    calc (1 - ‖F β r‖) * (1 + ‖F β r‖)
        ≤ (2 * Real.pi / (K_div : ℝ)) * 2 := mul_le_mul hnorm_ge h1plus (by positivity) (by positivity)
      _ = 4 * Real.pi / (K_div : ℝ) := by ring
  -- Define dense models g_i = conv2 f_i φ.
  let g₁ := conv2 f₁ φ
  let g₂ := conv2 f₂ φ
  let g₃ := conv2 f₃ φ
  have hEg1 : E g₁ = E f₁ := by rw [E_conv2, hEφ, mul_one]
  have hEg2 : E g₂ = E f₂ := by rw [E_conv2, hEφ, mul_one]
  have hEg3 : E g₃ = E f₃ := by rw [E_conv2, hEφ, mul_one]
  -- Pointwise upper bound g_i x <= 1 + δ / 4.
  have hg_le : ∀ (f u : G N → ℝ), (∀ x, f x ≤ u x) → (∀ r, ‖F (fun x => u x - 1) r‖ ≤ ε) →
      ∀ x, conv2 f φ x ≤ 1 + δ / 4 := by
    intro f u hfu hdu x
    have h1 : conv2 f φ x ≤ conv2 u φ x := conv2_mono_left hfu hφ_nn x
    have h2 : conv2 u φ x = 1 + conv2 (fun y => u y - 1) φ x := by
      unfold conv2
      have hsplit : (fun y => u y * φ (x - y)) =
          (fun y => φ (x - y) + (u y - 1) * φ (x - y)) := by funext y; ring
      rw [hsplit, Eadd, Eshift, hEφ]
    have h3 : conv2 (fun y => u y - 1) φ x ≤ ε * (K_div : ℝ) ^ d_max := by
      calc conv2 (fun y => u y - 1) φ x
          ≤ ‖(conv2 (fun y => u y - 1) φ x : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
        _ = ‖∑ r : G N, F (fun y => u y - 1) r * F φ r * ch r (-x)‖ := by
            rw [conv2_eq_fourier]
        _ ≤ ∑ r : G N, ‖F (fun y => u y - 1) r * F φ r * ch r (-x)‖ := norm_sum_le _ _
        _ ≤ ∑ r : G N, ε * ‖F φ r‖ := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [norm_mul, norm_mul, cn, mul_one]
            exact mul_le_mul_of_nonneg_right (hdu r) (norm_nonneg _)
        _ = ε * ∑ r : G N, ‖F φ r‖ := by rw [← Finset.mul_sum]
        _ ≤ ε * (K_div : ℝ) ^ d_max := mul_le_mul_of_nonneg_left hFφ_l1 hε_pos.le
    have hε_bound : ε * (K_div : ℝ) ^ d_max ≤ δ / 4 := by
      have hle : ε ≤ (δ / 4) / ((K_div : ℝ) ^ d_max) := min_le_right _ _
      exact (le_div_iff₀ (by positivity)).mp hle
    linarith
  have hg1_le : ∀ x, g₁ x ≤ 1 + δ / 4 := hg_le f₁ u₁ (fun x => (hdom x).2.1) (fun r => (hdec r).1)
  have hg2_le : ∀ x, g₂ x ≤ 1 + δ / 4 := hg_le f₂ u₂ (fun x => (hdom x).2.2.2.1) (fun r => (hdec r).2.1)
  have hg3_nn : ∀ x, 0 ≤ g₃ x := fun x => conv2_nonneg (fun y => (hdom y).2.2.2.2.1) hφ_nn x
  -- Lower bound on conv3 g₁ g₂ g₃ n via (1 + δ/4 - g₁)(1 + δ/4 - g₂) >= 0.
  have hconv2_g12 : ∀ y : G N, (δ / 4) ≤ conv2 g₁ g₂ y := by
    intro y
    have hpt : ∀ x : G N, (1 + δ / 4) * (g₁ x + g₂ (y - x)) - (1 + δ / 4) ^ 2 ≤ g₁ x * g₂ (y - x) := by
      intro x
      have hprod : 0 ≤ (1 + δ / 4 - g₁ x) * (1 + δ / 4 - g₂ (y - x)) :=
        mul_nonneg (sub_nonneg.mpr (hg1_le x)) (sub_nonneg.mpr (hg2_le (y - x)))
      linarith
    have hE := Emono hpt
    have hlhs : E (fun x => (1 + δ / 4) * (g₁ x + g₂ (y - x)) - (1 + δ / 4) ^ 2) =
        (1 + δ / 4) * (E g₁ + E g₂ - (1 + δ / 4)) := by
      rw [Esub, Emul, Eadd, Eshift, Econst]
      ring
    rw [hlhs] at hE
    change (1 + δ / 4) * (E g₁ + E g₂ - (1 + δ / 4)) ≤ conv2 g₁ g₂ y at hE
    have hdiff : 3 * δ / 4 ≤ E g₁ + E g₂ - (1 + δ / 4) := by linarith
    have h1le : 1 ≤ 1 + δ / 4 := by linarith
    nlinarith
  have hconv3_g : (δ / 4) * δ₃ ≤ conv3 g₁ g₂ g₃ n := by
    have hcomm : conv3 g₁ g₂ g₃ n = conv3 g₃ g₁ g₂ n := by
      apply Complex.ofReal_injective
      rw [conv3_eq_fourier, conv3_eq_fourier]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hcomm]
    unfold conv3
    calc (δ / 4) * δ₃
        ≤ (δ / 4) * E g₃ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = E (fun z => g₃ z * (δ / 4)) := by rw [← Emul]; congr 1; funext z; ring
      _ ≤ E (fun z => g₃ z * conv2 g₁ g₂ (n - z)) :=
          Emono fun z => mul_le_mul_of_nonneg_left (hconv2_g12 (n - z)) (hg3_nn z)
  -- Bound ‖F f_i r - F g_i r‖ <= η and L^p norms of F g_i and F f_i - F g_i.
  have hFg_le : ∀ (f : G N → ℝ) (r : G N), ‖F (conv2 f φ) r‖ ≤ ‖F f r‖ := by
    intro f r
    rw [F_conv2, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hFφ_le1 r)
  have hFg_Lp : ∀ (f : G N → ℝ), (∑ r : G N, ‖F f r‖ ^ p) ≤ K ^ p →
      (∑ r : G N, ‖F (conv2 f φ) r‖ ^ p) ≤ K ^ p := by
    intro f hLf
    refine (Finset.sum_le_sum fun r _ => Real.rpow_le_rpow (norm_nonneg _) (hFg_le f r) hp0.le).trans hLf
  have hdiff_Lp : ∀ (f : G N → ℝ), (∑ r : G N, ‖F f r‖ ^ p) ≤ K ^ p →
      (∑ r : G N, ‖F f r - F (conv2 f φ) r‖ ^ p) ≤ (2 * K) ^ p := by
    intro f hLf
    calc ∑ r : G N, ‖F f r - F (conv2 f φ) r‖ ^ p
        ≤ ∑ r : G N, (2 * ‖F f r‖) ^ p := by
          refine Finset.sum_le_sum fun r _ => Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
          calc ‖F f r - F (conv2 f φ) r‖
              ≤ ‖F f r‖ + ‖F (conv2 f φ) r‖ := norm_sub_le _ _
            _ ≤ ‖F f r‖ + ‖F f r‖ := by linarith [hFg_le f r]
            _ = 2 * ‖F f r‖ := by ring
      _ = 2 ^ p * ∑ r : G N, ‖F f r‖ ^ p := by
          simp_rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _), ← Finset.mul_sum]
      _ ≤ 2 ^ p * K ^ p := mul_le_mul_of_nonneg_left hLf (by positivity)
      _ = (2 * K) ^ p := (Real.mul_rpow (by norm_num) (by linarith)).symm
  have hdiff_sup : ∀ (f : G N → ℝ), (∀ x, 0 ≤ f x) → E f ≤ 2 →
      (∀ r : G N, η ≤ ‖F f r‖ → r ∈ S) →
      ∀ r : G N, ‖F f r - F (conv2 f φ) r‖ ≤ η := by
    intro f hfnn hf2 hmemS r
    have hfac : F f r - F (conv2 f φ) r = F f r * (1 - F φ r) := by
      rw [F_conv2]
      ring
    rw [hfac, norm_mul]
    by_cases hbig : η ≤ ‖F f r‖
    · have hrS : r ∈ S := hmemS r hbig
      have hFr : ‖F f r‖ ≤ 2 := (boundF f hfnn r).trans hf2
      calc ‖F f r‖ * ‖1 - F φ r‖
          ≤ 2 * (4 * Real.pi / (K_div : ℝ)) :=
            mul_le_mul hFr (hFφ_near_one r hrS) (norm_nonneg _) (by norm_num)
        _ = 8 * Real.pi / (K_div : ℝ) := by ring
        _ ≤ η := hKdiv_bound
    · push Not at hbig
      have h1sub : ‖1 - F φ r‖ ≤ 1 := by
        rw [hFφ_eq r]
        have hreal : (1 : ℂ) - ((‖F β r‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖F β r‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [norm_nonneg (F β r), hFβ_le1 r])]
        nlinarith [norm_nonneg (F β r)]
      calc ‖F f r‖ * ‖1 - F φ r‖ ≤ ‖F f r‖ * 1 := mul_le_mul_of_nonneg_left h1sub (norm_nonneg _)
        _ ≤ η := by linarith
  have hsup1 : ∀ r, ‖F f₁ r - F g₁ r‖ ≤ η :=
    hdiff_sup f₁ (fun x => (hdom x).1) hEf1_le2 (fun r hr => Finset.mem_filter.mpr ⟨mem_univ r, Or.inl hr⟩)
  have hsup2 : ∀ r, ‖F f₂ r - F g₂ r‖ ≤ η :=
    hdiff_sup f₂ (fun x => (hdom x).2.2.1) hEf2_le2 (fun r hr => Finset.mem_filter.mpr ⟨mem_univ r, Or.inr (Or.inl hr)⟩)
  have hsup3 : ∀ r, ‖F f₃ r - F g₃ r‖ ≤ η :=
    hdiff_sup f₃ (fun x => (hdom x).2.2.2.2.1) hEf3_le2 (fun r hr => Finset.mem_filter.mpr ⟨mem_univ r, Or.inr (Or.inr hr)⟩)
  -- Bound |conv3 f₁ f₂ f₃ n - conv3 g₁ g₂ g₃ n| by telescoping in Fourier space.
  have hdiff_conv : |conv3 f₁ f₂ f₃ n - conv3 g₁ g₂ g₃ n| ≤ target := by
    have hnorm_eq : |conv3 f₁ f₂ f₃ n - conv3 g₁ g₂ g₃ n| =
        ‖(conv3 f₁ f₂ f₃ n : ℂ) - (conv3 g₁ g₂ g₃ n : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, conv3_eq_fourier, conv3_eq_fourier, ← Finset.sum_sub_distrib]
    have hK2p : K ^ p ≤ (2 * K) ^ p := Real.rpow_le_rpow (by linarith) (by linarith) hp0.le
    have hM_nn : (0 : ℝ) ≤ (2 * K) ^ p := by positivity
    have hT1 := triple_holder_tail (fun r => ‖F f₁ r - F g₁ r‖) (fun r => ‖F f₂ r‖) (fun r => ‖F f₃ r‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      hp2 hp3 hη_pos.le hM_nn hM_nn hsup1 (hdiff_Lp f₁ hL1) (hL2.trans hK2p) (hL3.trans hK2p)
    have hT2 := triple_holder_tail (fun r => ‖F f₂ r - F g₂ r‖) (fun r => ‖F g₁ r‖) (fun r => ‖F f₃ r‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      hp2 hp3 hη_pos.le hM_nn hM_nn hsup2 (hdiff_Lp f₂ hL2) ((hFg_Lp f₁ hL1).trans hK2p) (hL3.trans hK2p)
    have hT3 := triple_holder_tail (fun r => ‖F f₃ r - F g₃ r‖) (fun r => ‖F g₁ r‖) (fun r => ‖F g₂ r‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      hp2 hp3 hη_pos.le hM_nn hM_nn hsup3 (hdiff_Lp f₃ hL3) ((hFg_Lp f₁ hL1).trans hK2p) ((hFg_Lp f₂ hL2).trans hK2p)
    have hcoeff : ((p - 2) / p) * (2 * K) ^ p + (2 / p) * (2 * K) ^ p = (2 * K) ^ p := by
      field_simp [hp0.ne']
      ring
    rw [hcoeff] at hT1 hT2 hT3
    have hstep : ‖∑ r : G N, (F f₁ r * F f₂ r * F f₃ r * ch r (-n) -
        F g₁ r * F g₂ r * F g₃ r * ch r (-n))‖ ≤
        (∑ r : G N, ‖F f₁ r - F g₁ r‖ * ‖F f₂ r‖ * ‖F f₃ r‖) +
        (∑ r : G N, ‖F f₂ r - F g₂ r‖ * ‖F g₁ r‖ * ‖F f₃ r‖) +
        (∑ r : G N, ‖F f₃ r - F g₃ r‖ * ‖F g₁ r‖ * ‖F g₂ r‖) := by
      calc ‖∑ r : G N, (F f₁ r * F f₂ r * F f₃ r * ch r (-n) -
              F g₁ r * F g₂ r * F g₃ r * ch r (-n))‖
          ≤ ∑ r : G N, ‖F f₁ r * F f₂ r * F f₃ r * ch r (-n) -
              F g₁ r * F g₂ r * F g₃ r * ch r (-n)‖ := norm_sum_le _ _
        _ ≤ ∑ r : G N, (‖F f₁ r - F g₁ r‖ * ‖F f₂ r‖ * ‖F f₃ r‖ +
              ‖F f₂ r - F g₂ r‖ * ‖F g₁ r‖ * ‖F f₃ r‖ +
              ‖F f₃ r - F g₃ r‖ * ‖F g₁ r‖ * ‖F g₂ r‖) := by
            refine Finset.sum_le_sum fun r _ => ?_
            have htel : F f₁ r * F f₂ r * F f₃ r * ch r (-n) -
                F g₁ r * F g₂ r * F g₃ r * ch r (-n) =
                ((F f₁ r - F g₁ r) * F f₂ r * F f₃ r +
                  F g₁ r * (F f₂ r - F g₂ r) * F f₃ r +
                  F g₁ r * F g₂ r * (F f₃ r - F g₃ r)) * ch r (-n) := by ring
            rw [htel, norm_mul, cn, mul_one]
            have h1 := norm_add_le ((F f₁ r - F g₁ r) * F f₂ r * F f₃ r +
              F g₁ r * (F f₂ r - F g₂ r) * F f₃ r) (F g₁ r * F g₂ r * (F f₃ r - F g₃ r))
            have h2 := norm_add_le ((F f₁ r - F g₁ r) * F f₂ r * F f₃ r)
              (F g₁ r * (F f₂ r - F g₂ r) * F f₃ r)
            simp only [norm_mul] at h1 h2
            linarith
        _ = _ := by simp only [Finset.sum_add_distrib]
    have h3le : 3 * (η ^ (3 - p) * (2 * K) ^ p) ≤ η ^ (3 - p) * C_tr := by
      dsimp only [C_tr]
      have hnn : 0 ≤ η ^ (3 - p) * (2 * K) ^ p := by positivity
      linarith
    linarith
  have hlow := (abs_le.mp hdiff_conv).1
  dsimp only [target] at hlow
  linarith

end

end Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness
