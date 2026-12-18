import Mathlib.Tactic.NormNum.Prime
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- Background: Perarnau and Serra, arXiv:2409.20160v3.
Independent finite Fourier proof for the following problem:
https://www.goldbach.tech/api/v1/tasks/L-lonely-runner-mod443-bochner-toeplitz-spectral-barrier
The harmonic modes are indexed with multiplicities. They are projected to the
frequency image by summing each fibre; no distinctness assumption is made
until the separate injectivity assertion. -/

namespace Toeplitz16
open Finset Complex
open scoped ComplexConjugate
noncomputable section
private abbrev Z := ZMod 443
private abbrev P := Fin 443
private abbrev J := Fin 12
private abbrev A := Option (Fin 4 × J)

private def npt (x : P) : Z := x.val

private theorem npt_val (x : P) : (npt x).val = x.val := by
  rw [npt, ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt]

private theorem pt_bij : Function.Bijective npt := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp [P, Z, ZMod.card]⟩
  intro x y eq
  have e := congrArg ZMod.val eq
  rw [npt_val, npt_val] at e
  exact Fin.ext e

private theorem count_row (a : ℕ) (t : P) (ha : 1 ≤ a ∧ a ≤ 221) :
    (∑ x : P, if (a * x.val + 443 - t.val) % 443 < 43 then (1:ℕ) else 0) = 43 := by
  let f : P → P := fun x => ⟨(a * x.val + 443 - t.val) % 443, Nat.mod_lt _ (by decide)⟩
  have key (x : P) : npt (f x) = (a : Z) * npt x - npt t := by
    dsimp only [f, npt]
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul]
    rw [ZMod.natCast_self, add_zero]
  have ha' : (a : Z) ≠ 0 := by
    intro e
    have h := congrArg ZMod.val e
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at h
    omega
  have hf : Function.Bijective f := by
    have : Fact (Nat.Prime 443) := ⟨by norm_num⟩
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨?_, rfl⟩
    intro x y eq
    have h := congrArg npt eq
    rw [key, key] at h
    exact pt_bij.1 (mul_left_cancel₀ ha' (sub_left_inj.mp h))
  exact (Fintype.sum_bijective f hf _ (fun y : P => if y.val < 43 then (1:ℕ) else 0)
    (fun _ => rfl)).trans (by decide +kernel)

private def count (r : J → ℕ) (t : J → P) (x : P) : ℕ :=
  (univ.filter (fun i : J => (r i * x.val + 443 - (t i).val) % 443 < 43)).card

private theorem mass (r : J → ℕ) (t : J → P) (hr : ∀ i, 1 ≤ r i ∧ r i ≤ 221) :
    (∑ x : P, count r t x) = 516 := by
  simp only [count, card_filter]
  rw [sum_comm]
  simp only [count_row _ _ (hr _)]
  norm_num [J]

private def e (k : Z) (x : P) : ℂ := ZMod.stdAddChar (k * npt x)

private theorem e0 (x : P) : e 0 x = 1 := by
  rw [e, zero_mul, AddChar.map_zero_eq_one]

private theorem eneg (k : Z) (x : P) : e (-k) x = conj (e k x) := by
  rw [e, neg_mul, AddChar.map_neg_eq_conj, e]

private theorem e_nat (k : ℕ) (x : P) :
    e (k : Z) x = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x.val : ℂ) / 443) := by
  have h := ZMod.stdAddChar_coe (N := 443) ((k:ℤ)*x.val)
  push_cast at h
  rw [e, npt, h]
  congr 1
  ring

private theorem eminus (k : Z) (x : P) :
    Complex.exp (-(2 * Real.pi * Complex.I * (k.val : ℂ) * (x.val : ℂ) / 443)) = e (-k) x := by
  rw [e, neg_mul, AddChar.map_neg_eq_inv, Complex.exp_neg]
  have h := e_nat k.val x
  rw [ZMod.natCast_zmod_val] at h
  exact congrArg Inv.inv h.symm

private theorem eOrth (k : Z) (hk : k ≠ 0) : ∑ x : P, e (-k) x = 0 := by
  rw [Fintype.sum_bijective npt pt_bij _ (fun x : Z => ZMod.stdAddChar (x * -k))
    (by intro x; rw [e, mul_comm])]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _), ite_eq_right (neg_ne_zero.mpr hk)]
  exact Nat.cast_zero

private def fhat (m : P → ℕ) (k : Z) : ℂ :=
  ∑ x : P, (m x : ℂ) * e (-k) x

private def dhat (m : P → ℕ) (k : Z) : ℂ :=
  ∑ x : P, ((m x : ℂ) - 1) * e (-k) x

private theorem hz (m : P → ℕ) (h : (∑ x, m x) = 516) : dhat m 0 = 73 := by
  rw [dhat, neg_zero]
  simp only [e0, mul_one, sum_sub_distrib, ← Nat.cast_sum, h]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

private theorem hn (m : P → ℕ) (k : Z) (hk : k ≠ 0) : dhat m k = fhat m k := by
  simp only [dhat, fhat, sub_mul, one_mul, sum_sub_distrib, eOrth k hk, sub_zero]

private def wave (s : Finset Z) (w : Z → ℂ) (x : P) : ℂ := ∑ k ∈ s, w k * e k x

private theorem pair (k l : Z) (x : P) :
    e (-(k-l)) x = conj (e k x) * e l x := by
  rw [show -(k-l) = -k+l by abel, e, add_mul, AddChar.map_add_eq_mul]
  rw [neg_mul, AddChar.map_neg_eq_conj]
  rfl

private def energyC {ι : Type} [Fintype ι] (m : ι → ℕ) (f : ι → ℂ) : ℝ :=
  ∑ x : ι, ((m x : ℝ) - 1) * ((f x).re ^ 2 + (f x).im ^ 2)

private def cost {ι : Type} [Fintype ι] (m : ι → ℕ) (q : ι → ℝ) : ℝ :=
  ∑ x : ι, ((m x : ℝ)-1) * (q x)^2

private theorem split_neg {ι : Type} [Fintype ι] (m : ι → ℕ) (f : ι → ℂ)
    (h : energyC m f < 0) :
    cost m (fun x => (f x).re) < 0 ∨ cost m (fun x => (f x).im) < 0 := by
  simp only [energyC, mul_add, sum_add_distrib] at h
  by_contra! hn
  exact (not_lt.mpr (add_nonneg hn.1 hn.2)) h

private theorem embed_cost {ι : Type} [Fintype ι] (m : ι → ℕ) (q : ι → ℝ)
    (f : ι → ℂ) (h : ∀ x, f x = (q x : ℂ)) : energyC m f = cost m q := by
  unfold energyC cost
  refine sum_congr rfl fun x _ => ?_
  rw [h, ofReal_re, ofReal_im, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero]

private theorem energy (m : P → ℕ) (s : Finset Z) (w : Z → ℂ) :
    (∑ k ∈ s, ∑ l ∈ s, conj (w k) * w l * dhat m (k-l)).re =
    energyC m (wave s w) := by
  unfold energyC
  simp only [dhat, mul_sum]
  conv_lhs =>
    arg 1
    enter [2,k]
    rw [sum_comm]
  rw [sum_comm, re_sum]
  refine sum_congr rfl fun x _ => ?_
  have hx : (∑ k ∈ s, ∑ l ∈ s, conj (w k) * w l * (((m x:ℂ) - 1) * e (-(k-l)) x)) =
      ((m x:ℂ) - 1) * (conj (wave s w x) * wave s w x) := by
    rw [wave, map_sum, sum_mul, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_mul, mul_sum, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [pair]
    ring
  rw [hx]
  simp only [Complex.mul_re, Complex.sub_re, Complex.natCast_re, Complex.one_re,
    Complex.sub_im, Complex.natCast_im, Complex.one_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem pos (m : P → ℕ) (hm : ∀ x, 1 ≤ m x) (s : Finset Z) (w : Z → ℂ) :
    0 ≤ (∑ k ∈ s, ∑ l ∈ s, conj (w k) * w l * dhat m (k-l)).re := by
  rw [energy, energyC]
  exact sum_nonneg fun x _ => mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hm x))
    (add_nonneg (sq_nonneg _) (sq_nonneg _))

private def freq (r : J → ℕ) : Fin 49 → ZMod 443 := fun k =>
        if h0 : k.val = 0 then 0
        else if h1 : k.val ≤ 12 then (r ⟨k.val - 1, by omega⟩ : ZMod 443)
        else if h2 : k.val ≤ 24 then -(r ⟨k.val - 13, by omega⟩ : ZMod 443)
        else if h3 : k.val ≤ 36 then (2 * r ⟨k.val - 25, by omega⟩ : ZMod 443)
        else -(2 * r ⟨k.val - 37, by omega⟩ : ZMod 443)

private def idx : A → Fin 49
  | none => 0
  | some (u,i) => ⟨12*u.val+i.val+1, by have := i.isLt; have := u.isLt; omega⟩

private theorem surj : Function.Surjective idx := by
  exact (Fintype.bijective_iff_injective_and_card idx).mpr
    ⟨fun {_ _} h => (show ∀ a b : A, idx a = idx b → a = b by decide +kernel) _ _ h,
      by simp [A, J]⟩ |>.2

private def mode (r : J → ℕ) : A → Z
  | none => 0
  | some (u,i) =>
      if u.val = 0 then r i else if u.val = 1 then -(r i:Z)
      else if u.val = 2 then 2 * (r i:Z) else -(2 * (r i:Z))

private theorem idx_eq (r : J → ℕ) (a : A) : freq r (idx a) = mode r a := by
  rcases a with _|⟨u,i⟩
  · rfl
  · fin_cases u <;> fin_cases i <;> rfl

private theorem img_eq (r : J → ℕ) : univ.image (freq r) = univ.image (mode r) := by
  ext k
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨a, rfl⟩ := surj j
    exact ⟨a, (idx_eq r a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨idx a, idx_eq r a⟩

private def label (u : Fin 4) (a : ℕ) : ℕ :=
  if u.val = 0 then a else if u.val = 1 then 443 - a
  else if u.val = 2 then 2*a else 443-2*a

private theorem val_neg (a : ℕ) (h : 1 ≤ a ∧ a < 443) :
    (-(a:Z)).val = 443-a := by
  have hv : (a:Z).val = a := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt h.2]
  have : NeZero (a:Z) := ⟨by intro ha; rw [ha, ZMod.val_zero] at hv; omega⟩
  rw [ZMod.val_neg_of_ne_zero, hv]

private theorem val_mode (r : J → ℕ) (hr : ∀ i, 1 ≤ r i ∧ r i ≤ 221)
    (u : Fin 4) (i : J) : (mode r (some (u,i))).val = label u (r i) := by
  have h := hr i
  have h1 : 1 ≤ r i ∧ r i < 443 := by omega
  have h2 : 1 ≤ 2 * r i ∧ 2 * r i < 443 := by omega
  rw [mode, label, show 2 * (r i : Z) = ↑(2 * r i) by push_cast; rfl]
  split_ifs
  · rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1.2]
  · exact val_neg _ h1
  · rw [ZMod.val_natCast, Nat.mod_eq_of_lt h2.2]
  · exact val_neg _ h2

private theorem separated (a b : ℕ) (ha : 1 ≤ a ∧ a ≤ 221) (hb : 1 ≤ b ∧ b ≤ 221)
    (h : 2*a ≠ b ∧ 2*a + b ≠ 443) (g : 2*b ≠ a ∧ 2*b+a ≠ 443)
    (u v : Fin 4) (eq : label u a = label v b) : u = v ∧ a = b := by
  fin_cases u <;> fin_cases v <;> norm_num [label] at eq ⊢ <;> omega

private theorem freq_inj (r : J → ℕ) (hr : ∀ i, 1 ≤ r i ∧ r i ≤ 221)
    (ri : Function.Injective r)
    (hu : ∀ i j : J, i ≠ j → (2 * r i) % 443 ≠ r j ∧ (2 * r i + r j) % 443 ≠ 0) :
    Function.Injective (freq r) := by
  have h (i j : J) : 2*r i ≠ r j ∧ 2*r i + r j ≠ 443 := by
    have hi := hr i
    by_cases hij : i = j
    · subst j; omega
    have e := hu i j hij
    rw [Nat.mod_eq_of_lt (show 2*r i < 443 by omega)] at e
    refine ⟨e.1, fun he => e.2 ?_⟩
    rw [he]
  have hn (u : Fin 4) (i : J) : (mode r (some (u,i))).val ≠ 0 := by
    rw [val_mode r hr]
    have := hr i
    unfold label
    split_ifs <;> omega
  intro a b he
  obtain ⟨a,rfl⟩ := surj a
  obtain ⟨b,rfl⟩ := surj b
  rw [idx_eq, idx_eq] at he
  have hv := congrArg ZMod.val he
  rcases a with _|⟨u,i⟩ <;> rcases b with _|⟨v,j⟩
  · rfl
  · exact (hn v j hv.symm).elim
  · exact (hn u i hv).elim
  · rw [val_mode r hr, val_mode r hr] at hv
    obtain ⟨rfl,hij⟩ := separated (r i) (r j) (hr i) (hr j) (h i j) (h j i) u v hv
    rw [ri hij]

private def series (r : J → ℕ) (u : A → ℂ) (x : P) : ℂ :=
  ∑ a : A, u a * e (mode r a) x

private theorem aggregate (r : J → ℕ) (u : A → ℂ) :
    ∃ w : Z → ℂ, wave (univ.image (freq r)) w = series r u := by
  rw [img_eq]
  refine ⟨fun k => ∑ a : A with mode r a = k, u a, ?_⟩
  funext x
  rw [wave, series, ← sum_fiberwise_of_maps_to
    (fun a ha => mem_image_of_mem (mode r) ha : ∀ a ∈ univ, mode r a ∈ univ.image (mode r))
    (fun a => u a * e (mode r a) x)]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]

private theorem distribute (r : J → ℕ) (w : Z → ℂ) :
    ∃ u : A → ℂ, wave (univ.image (freq r)) w = series r u := by
  rw [img_eq]
  let n := fun k : Z => (univ.filter (fun a => mode r a = k)).card
  refine ⟨fun a => w (mode r a) / (n (mode r a) : ℂ), ?_⟩
  funext x
  dsimp only [wave, series]
  rw [← sum_fiberwise_of_maps_to
    (fun a ha => mem_image_of_mem (mode r) ha : ∀ a ∈ univ, mode r a ∈ univ.image (mode r))
    (fun a => w (mode r a) / (n (mode r a) : ℂ) * e (mode r a) x)]
  refine sum_congr rfl fun k hk => ?_
  have hn : (n k : ℂ) ≠ 0 := by
    obtain ⟨a,ha,eq⟩ := mem_image.mp hk
    have hp : 0 < n k := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha,eq⟩⟩
    exact_mod_cast hp.ne'
  symm
  refine (sum_congr rfl (g := fun _ => w k / (n k : ℂ) * e k x)
    (fun a ha => ?_)).trans ?_
  · rw [(mem_filter.mp ha).2]
  · rw [sum_const, nsmul_eq_mul]
    change (n k : ℂ) * _ = _
    field_simp

private def Q (r : J → ℕ) : ℝ → (Fin 12 → ℝ) → (Fin 12 → ℝ) → (Fin 12 → ℝ) → (Fin 12 → ℝ) → Fin 443 → ℝ :=
        fun a₀ a b c d x =>
          a₀ + ∑ i : Fin 12,
            (a i * Real.cos (2 * Real.pi * (r i : ℝ) * (x.val : ℝ) / 443) +
             b i * Real.sin (2 * Real.pi * (r i : ℝ) * (x.val : ℝ) / 443) +
             c i * Real.cos (4 * Real.pi * (r i : ℝ) * (x.val : ℝ) / 443) +
             d i * Real.sin (4 * Real.pi * (r i : ℝ) * (x.val : ℝ) / 443))

private def arg₁ (a : ℕ) (x : P) : ℝ := 2 * Real.pi * (a:ℝ) * (x.val : ℝ) / 443
private def arg₂ (a : ℕ) (x : P) : ℝ := 4 * Real.pi * (a:ℝ) * (x.val : ℝ) / 443

private theorem ce (a : ℕ) (x : P) :
    e (a:Z) x = ↑(Real.cos (arg₁ a x)) + ↑(Real.sin (arg₁ a x)) * I := by
  rw [e_nat]
  have h : 2 * (Real.pi:ℂ) * I * (a:ℂ) * (x.val:ℂ) / 443 = (arg₁ a x : ℂ) * I := by
    dsimp only [arg₁]
    push_cast
    ring
  rw [h, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private theorem ce₂ (a : ℕ) (x : P) :
    e (2*(a:Z)) x = ↑(Real.cos (arg₂ a x)) + ↑(Real.sin (arg₂ a x)) * I := by
  have h : arg₁ (2*a) x = arg₂ a x := by
    dsimp only [arg₁, arg₂]
    push_cast
    ring
  rw [show 2*(a:Z) = ↑(2*a) by push_cast; rfl, ce, h]

private def coef (u : A → ℂ) (j : Fin 4) (i : J) : ℂ := u (some (j,i))
private def cc (u : A → ℂ) (i : J) := coef u 0 i + coef u 1 i
private def ss (u : A → ℂ) (i : J) := (coef u 0 i - coef u 1 i) * I
private def CC (u : A → ℂ) (i : J) := coef u 2 i + coef u 3 i
private def SS (u : A → ℂ) (i : J) := (coef u 2 i - coef u 3 i) * I

private theorem decomp (r : J → ℕ) (u : A → ℂ) (x : P) :
    series r u x = u none + ∑ i : J, (cc u i * (Real.cos (arg₁ (r i) x) : ℂ) +
      ss u i * (Real.sin (arg₁ (r i) x) : ℂ) + CC u i * (Real.cos (arg₂ (r i) x) : ℂ) +
      SS u i * (Real.sin (arg₂ (r i) x) : ℂ)) := by
  rw [series, Fintype.sum_option, Fintype.sum_prod_type_right, mode, e0, mul_one]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_four]
  change coef u 0 i * e (r i:Z) x + coef u 1 i * e (-(r i:Z)) x +
      coef u 2 i * e (2*(r i:Z)) x + coef u 3 i * e (-(2*(r i:Z))) x = _
  rw [eneg, eneg, ce, ce₂]
  simp only [map_add, map_mul, conj_ofReal, conj_I, cc, ss, CC, SS]
  ring

private theorem real_part (r : J → ℕ) (u : A → ℂ) :
    ∃ a₀ a b c d, ∀ x, (series r u x).re = Q r a₀ a b c d x := by
  refine ⟨(u none).re, fun i => (cc u i).re, fun i => (ss u i).re,
    fun i => (CC u i).re, fun i => (SS u i).re, ?_⟩
  intro x
  rw [decomp, add_re, re_sum]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  rfl

private theorem imag_part (r : J → ℕ) (u : A → ℂ) :
    ∃ a₀ a b c d, ∀ x, (series r u x).im = Q r a₀ a b c d x := by
  refine ⟨(u none).im, fun i => (cc u i).im, fun i => (ss u i).im,
    fun i => (CC u i).im, fun i => (SS u i).im, ?_⟩
  intro x
  rw [decomp, add_im, im_sum]
  simp only [add_im, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
  rfl

private theorem coeffs (a b : ℂ) :
    (a - b*I)/2 + (a + b*I)/2 = a ∧
    ((a - b*I)/2 - (a + b*I)/2) * I = b := by
  constructor
  · ring
  · rw [show (a - b*I)/2 - (a + b*I)/2 = -(b*I) by ring, neg_mul, mul_assoc, I_mul_I]
    ring

private theorem build (r : J → ℕ) (a₀ : ℝ) (a b c d : J → ℝ) :
    ∃ u : A → ℂ, ∀ x : P, series r u x = (Q r a₀ a b c d x : ℂ) := by
  let u : A → ℂ
    | none => a₀
    | some (v,i) =>
      if v.val = 0 then ((a i:ℂ) - (b i:ℂ)*I)/2
      else if v.val = 1 then ((a i:ℂ) + (b i:ℂ)*I)/2
      else if v.val = 2 then ((c i:ℂ) - (d i:ℂ)*I)/2
      else ((c i:ℂ) + (d i:ℂ)*I)/2
  refine ⟨u, fun x => ?_⟩
  rw [decomp, Q, ofReal_add, Complex.ofReal_sum]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl ?_)
  intro i _
  have h₀ : cc u i = (a i:ℂ) := (coeffs (a i) (b i)).1
  have h₁ : ss u i = (b i:ℂ) := (coeffs (a i) (b i)).2
  have h₂ : CC u i = (c i:ℂ) := (coeffs (c i) (d i)).1
  have h₃ : SS u i = (d i:ℂ) := (coeffs (c i) (d i)).2
  rw [h₀, h₁, h₂, h₃]
  simp only [ofReal_add, ofReal_mul]
  rfl

private theorem neg_iff {ι β γ : Type} [Fintype ι] (m : ι → ℕ)
    (R : β → ℝ) (W : β → ι → ℂ) (S : γ → ι → ℂ)
    (T : ℝ → (J → ℝ) → (J → ℝ) → (J → ℝ) → (J → ℝ) → ι → ℝ)
    (hen : ∀ w, R w = energyC m (W w))
    (hd : ∀ w, ∃ u, W w = S u) (ha : ∀ u, ∃ w, W w = S u)
    (hr : ∀ u, ∃ a₀ a b c d, ∀ x, (S u x).re = T a₀ a b c d x)
    (hi : ∀ u, ∃ a₀ a b c d, ∀ x, (S u x).im = T a₀ a b c d x)
    (hb : ∀ a₀ a b c d, ∃ u, ∀ x, S u x = (T a₀ a b c d x : ℂ)) :
    (∃ w, R w < 0) ↔ (∃ a₀ a b c d, cost m (T a₀ a b c d) < 0) := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨u,hu⟩ := hd w
    obtain ⟨a₀,a,b,c,d,he⟩ := hr u
    obtain ⟨b₀,p,q,v,z,hf⟩ := hi u
    rw [hen, hu] at hw
    have he' : (fun x => (S u x).re) = T a₀ a b c d := funext he
    have hf' : (fun x => (S u x).im) = T b₀ p q v z := funext hf
    have hor := split_neg m (S u) hw
    rw [he', hf'] at hor
    exact hor.elim (fun h => ⟨a₀,a,b,c,d,h⟩) (fun h => ⟨b₀,p,q,v,z,h⟩)
  · rintro ⟨a₀,a,b,c,d,h⟩
    obtain ⟨u,hu⟩ := hb a₀ a b c d
    obtain ⟨w,hw⟩ := ha u
    refine ⟨w,?_⟩
    rw [hen, hw, embed_cost m (T a₀ a b c d) (S u) hu]
    exact h

private theorem transfer (r : J → ℕ) (m : P → ℕ) :
    (∃ w : Z → ℂ, (∑ k ∈ univ.image (freq r), ∑ l ∈ univ.image (freq r),
       conj (w k) * w l * dhat m (k-l)).re < 0) ↔
    (∃ (a₀ : ℝ) (a b c d : J → ℝ), cost m (Q r a₀ a b c d) < 0) := by
  exact neg_iff m
    (fun w : Z → ℂ => (∑ k ∈ univ.image (freq r), ∑ l ∈ univ.image (freq r),
      conj (w k) * w l * dhat m (k-l)).re)
    (wave (univ.image (freq r))) (series r) (Q r)
    (energy m _) (distribute r) (aggregate r) (real_part r) (imag_part r) (build r)

/- Keeping the exact frozen proposition in its own definition allows the
dependent-if binders in its finite index formula to remain verbatim. -/

private def frozenProp : Prop := (by
  classical
  exact
    ∀ (r : Fin 12 → ℕ) (t : Fin 12 → Fin 443),
      (∀ i : Fin 12, 1 ≤ r i ∧ r i ≤ 221) →
      let mult : Fin 443 → ℕ := fun x =>
        (Finset.univ.filter (fun i : Fin 12 => (r i * x.val + 443 - (t i).val) % 443 < 43)).card
      let Q : ℝ → (Fin 12 → ℝ) → (Fin 12 → ℝ) → (Fin 12 → ℝ) → (Fin 12 → ℝ) → Fin 443 → ℝ :=
        fun a₀ a b c d x =>
          a₀ + ∑ i : Fin 12,
            (a i * Real.cos (2 * Real.pi * (r i : ℝ) * (x.val : ℝ) / 443) +
             b i * Real.sin (2 * Real.pi * (r i : ℝ) * (x.val : ℝ) / 443) +
             c i * Real.cos (4 * Real.pi * (r i : ℝ) * (x.val : ℝ) / 443) +
             d i * Real.sin (4 * Real.pi * (r i : ℝ) * (x.val : ℝ) / 443))
      let fHat : ZMod 443 → ℂ := fun k =>
        ∑ x : Fin 443, (mult x : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (k.val : ℂ) * (x.val : ℂ) / 443))
      let dHat : ZMod 443 → ℂ := fun k =>
        ∑ x : Fin 443, ((mult x : ℂ) - 1) * Complex.exp (-(2 * Real.pi * Complex.I * (k.val : ℂ) * (x.val : ℂ) / 443))
      let freq : Fin 49 → ZMod 443 := fun k =>
        if h0 : k.val = 0 then 0
        else if h1 : k.val ≤ 12 then (r ⟨k.val - 1, by omega⟩ : ZMod 443)
        else if h2 : k.val ≤ 24 then -(r ⟨k.val - 13, by omega⟩ : ZMod 443)
        else if h3 : k.val ≤ 36 then (2 * r ⟨k.val - 25, by omega⟩ : ZMod 443)
        else -(2 * r ⟨k.val - 37, by omega⟩ : ZMod 443)
      let S49 : Finset (ZMod 443) := Finset.univ.image freq
      (dHat 0 = 73 ∧ ∀ k : ZMod 443, k ≠ 0 → dHat k = fHat k) ∧
      ((∀ x : Fin 443, 1 ≤ mult x) →
        (∀ (a₀ : ℝ) (a b c d : Fin 12 → ℝ), 0 ≤ ∑ x : Fin 443, ((mult x : ℝ) - 1) * (Q a₀ a b c d x) ^ 2) ∧
        (∀ (S : Finset (ZMod 443)) (w : ZMod 443 → ℂ),
          0 ≤ (∑ ξ ∈ S, ∑ η ∈ S, starRingEnd ℂ (w ξ) * w η * dHat (ξ - η)).re)) ∧
      ((∃ w : ZMod 443 → ℂ, (∑ ξ ∈ S49, ∑ η ∈ S49, starRingEnd ℂ (w ξ) * w η * dHat (ξ - η)).re < 0) ↔
       (∃ (a₀ : ℝ) (a b c d : Fin 12 → ℝ), ∑ x : Fin 443, ((mult x : ℝ) - 1) * (Q a₀ a b c d x) ^ 2 < 0)) ∧
      ((Function.Injective r ∧ ∀ i j : Fin 12, i ≠ j → (2 * r i) % 443 ≠ r j ∧ (2 * r i + r j) % 443 ≠ 0) →
        Function.Injective freq))

end
end Toeplitz16

open Toeplitz16

theorem Conjectures.LonelyRunner.Mod443BochnerToeplitzSpectralBarrier : frozenProp := by
  unfold frozenProp
  classical
  intro r t hr m Q' fHat' dHat' freq' S'
  have hd : dHat' = dhat m := by
    funext k
    dsimp only [dHat', dhat]
    simp_rw [eminus]
  have hf : fHat' = fhat m := by
    funext k
    dsimp only [fHat', fhat]
    simp_rw [eminus]
  rw [hd,hf]
  refine ⟨⟨hz m (mass r t hr), hn m⟩, ?_, transfer r m, fun h => freq_inj r hr h.1 h.2⟩
  intro hm
  refine ⟨?_, pos m hm⟩
  intro a₀ a b c d
  exact Finset.sum_nonneg fun x _ =>
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hm x)) (sq_nonneg _)
