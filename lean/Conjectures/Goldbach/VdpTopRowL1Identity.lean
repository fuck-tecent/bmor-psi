import Mathlib
open Finset Complex ZMod
noncomputable section
namespace Row

lemma toRange (N : ℕ) [NeZero N] (f : ZMod N → ℂ) :
    (∑ x : ZMod N, f x) = ∑ x ∈ range N, f x := by
  refine sum_bij' (fun x _ => x.val) (fun x _ => ↑x) (fun x _ => mem_range.mpr x.val_lt)
    (fun _ _ => mem_univ _) (fun x _ => natCast_zmod_val x)
    (fun _ hx => val_natCast_of_lt (mem_range.mp hx)) ?_
  intro x _
  rw [natCast_zmod_val]

def z (N : ℕ) [NeZero N] (y : ℕ) := stdAddChar (-(y : ZMod N))

lemma zExp (N : ℕ) [NeZero N] (y : ℕ) :
    z N y = exp (-2 * (Real.pi : ℂ) * I * (y / (N : ℂ))) := by
  have h := stdAddChar_coe (N := N) (-(y : ℤ))
  push_cast at h
  unfold z
  rw [h]
  congr 1
  ring

lemma zNe {N : ℕ} [NeZero N] {y : ℕ} (h : ¬N ∣ y) : z N y ≠ 1 := by
  unfold z
  rw [ne_eq, ← (stdAddChar (N := N)).map_zero_eq_one, injective_stdAddChar.eq_iff,
    neg_eq_zero, natCast_eq_zero_iff]
  exact h

lemma posExp (N : ℕ) [NeZero N] (y : ℕ) :
    exp (2 * (Real.pi : ℂ) * I * (y / (N : ℂ))) = stdAddChar (y : ZMod N) := by
  have h := stdAddChar_coe (N := N) (y : ℤ)
  push_cast at h
  rw [h]
  congr 1
  ring

lemma inversion {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hp : χ.IsPrimitive)
    (x : ℕ) :
    χ⁻¹ (x : ZMod N) = (N : ℂ)⁻¹ * gaussSum χ⁻¹ stdAddChar *
      ∑ y ∈ range N, χ (y : ZMod N) * z N y ^ x := by
  have h := (dft (N := N) (E := ℂ)).symm_apply_apply (⇑χ⁻¹)
  have hh := congrFun h (x : ZMod N)
  rw [invDFT_apply] at hh
  rw [← hh, smul_eq_mul, mul_assoc, mul_sum _ _ (gaussSum χ⁻¹ stdAddChar)]
  congr 1
  unfold z
  rw [← toRange N (fun y => gaussSum χ⁻¹ stdAddChar *
    (χ y * stdAddChar (-y) ^ x))]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ ?_
  intro y
  rw [hp.inv.fourierTransform_eq_inv_mul_gaussSum, inv_inv, Equiv.neg_apply,
    neg_neg, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm (x : ZMod N),
    smul_eq_mul]
  ring

lemma blocks (f : ℕ → ℂ) (b t : ℕ) :
    ∑ x ∈ range (b * t), f x =
      ∑ j ∈ range b, ∑ r ∈ range t, f (j * t + r) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ (n := b)]

lemma orth {b : ℕ} [NeZero b] (l y : ℕ) (hl : l < b) :
    (∑ j ∈ range b, stdAddChar ((l : ZMod b) * (j : ZMod b)) * z b y ^ j) =
      if l = y % b then (b : ℂ) else 0 := by
  have h : (∑ j ∈ range b, stdAddChar ((l : ZMod b) * (j : ZMod b)) * z b y ^ j) =
      ∑ j : ZMod b, stdAddChar (((l : ZMod b) - (y : ZMod b)) * j) := by
    rw [toRange]
    refine sum_congr rfl fun j _ => ?_
    unfold z
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [h]
  have he : (l : ZMod b) - (y : ZMod b) = 0 ↔ l = y % b := by
    rw [sub_eq_zero, ← (val_injective b).eq_iff, val_natCast_of_lt hl, val_natCast]
  split_ifs with e
  · simp [he.mpr e, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar b (mt he.mp e))

lemma zScale {N b t : ℕ} [NeZero N] [NeZero b] (ht : 0 < t) (he : N = b * t)
    (y : ℕ) : z N y ^ t = z b y := by
  rw [zExp, zExp, ← exp_nat_mul]
  congr 1
  rw [he, Nat.cast_mul]
  have hb : (b : ℂ) ≠ 0 := NeZero.ne _
  have ht0 : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  field_simp

def row (b t l x : ℕ) [NeZero b] :=
  stdAddChar ((l : ZMod b) * ((x / t : ℕ) : ZMod b))

lemma kernel {N b t : ℕ} [NeZero N] [NeZero b] (ht : 0 < t) (he : N = b * t)
    (l y : ℕ) (hl : l < b) (hy : ¬N ∣ y) :
    (∑ x ∈ range N, row b t l x * z N y ^ x) =
    (if l = y % b then (b : ℂ) else 0) * ((z b y - 1) / (z N y - 1)) := by
  rw [← zScale ht he y, ← geom_sum_eq (zNe hy), ← orth l y hl, sum_mul]
  conv_lhs => enter [1]; rw [he]
  rw [blocks]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun r hr => ?_
  unfold row
  rw [Nat.mul_comm j t, Nat.mul_add_div ht, Nat.div_eq_of_lt (mem_range.mp hr),
    Nat.add_zero, pow_add, pow_mul, zScale ht he]
  ring

lemma cotAux {u : ℂ} (hu : exp (-2 * u * I) ≠ 1) :
    1 / (1 - exp (-2 * u * I)) = 1 / 2 + (cos u / sin u) / (2 * I) := by
  have hz : exp (-2 * u * I) = exp (-u * I) / exp (u * I) := by
    rw [← exp_sub]
    congr 1
    ring
  rw [hz] at hu ⊢
  have hne : exp (u * I) ≠ 0 := exp_ne_zero _
  have h : exp (-u * I) ≠ exp (u * I) := fun e => hu (by rw [e, div_self hne])
  rw [cos, sin, one_sub_div hne]
  have hi := I_ne_zero
  have hn := sub_ne_zero.mpr h
  rw [show exp (u * I) - exp (-u * I) = -(exp (-u * I) - exp (u * I)) by ring]
  generalize exp (-u * I) = a, exp (u * I) = c at hn ⊢
  field_simp
  rw [I_sq]
  ring

def S (N b : ℕ) := (range N).filter (fun x => Nat.Coprime x b)

lemma restrict {N b : ℕ} [NeZero N] (hc : ∀ x, Nat.Coprime x N ↔ Nat.Coprime x b)
    (χ : DirichletCharacter ℂ N) (f : ℕ → ℂ) :
    (∑ x ∈ S N b, χ (x : ZMod N) * f x) =
    ∑ x ∈ range N, χ (x : ZMod N) * f x := by
  apply sum_subset (filter_subset _ _)
  intro x hx h
  have hu : ¬ IsUnit (x : ZMod N) := by
    rw [isUnit_iff_coprime, hc]
    exact fun hh => h (mem_filter.mpr ⟨hx, hh⟩)
  rw [χ.map_nonunit hu, zero_mul]

lemma unitMod {b y : ℕ} (hb : 2 ≤ b) (hy : Nat.Coprime y b) :
    y % b ∈ S b b ∧ ¬ b ∣ y := by
  have h : Nat.Coprime (y % b) b := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
    exact hy.symm
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)), h⟩, fun e => ?_⟩
  rw [Nat.mod_eq_zero_of_dvd e, Nat.coprime_zero_left] at h
  omega

lemma aggregate {N b t : ℕ} [NeZero N] [NeZero b] (hb : 2 ≤ b) (ht : 0 < t)
    (he : N = b * t) (y : ℕ) (hy : Nat.Coprime y b) :
    (∑ l ∈ S b b, (∑ x ∈ range N, row b t l x * z N y ^ x) / (1 - z b l)) =
    (b : ℂ) * (1 / (1 - z N y)) := by
  obtain ⟨hm, hd⟩ := unitMod hb hy
  have hn : ¬ N ∣ y := fun e => hd (dvd_trans (by rw [he]; exact dvd_mul_right _ _) e)
  rw [sum_eq_single_of_mem (y % b) hm]
  · rw [kernel ht he _ _ (Nat.mod_lt _ (by omega)) hn, if_pos rfl]
    have hz : z b (y % b) = z b y := by unfold z; rw [ZMod.natCast_mod]
    rw [hz, ← neg_sub (z b y) 1, ← neg_sub (z N y) 1]
    have h1 := sub_ne_zero.mpr (zNe hd)
    have h2 := sub_ne_zero.mpr (zNe hn)
    field_simp
  · intro l hl hne
    rw [kernel ht he _ _ (mem_range.mp (mem_filter.mp hl).1) hn, if_neg hne, zero_mul, zero_div]

lemma rowEq {N b : ℕ} [NeZero N] [NeZero b] (hc : ∀ x, Nat.Coprime x N ↔ Nat.Coprime x b)
    {χ : DirichletCharacter ℂ N} (hp : χ.IsPrimitive) (t l : ℕ) :
    (∑ x ∈ S N b, row b t l x * χ⁻¹ (x : ZMod N)) =
      ∑ y ∈ S N b, χ (y : ZMod N) *
        ((N : ℂ)⁻¹ * gaussSum χ⁻¹ stdAddChar * ∑ x ∈ range N, row b t l x * z N y ^ x) := by
  simp_rw [mul_comm (row b t l _) (χ⁻¹ _)]
  rw [restrict hc χ⁻¹ (fun x => row b t l x), restrict hc χ]
  simp_rw [inversion hp, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def cot (N y : ℕ) : ℂ :=
  (Real.cos (Real.pi * (y : ℝ) / (N : ℝ)) : ℂ) /
    (Real.sin (Real.pi * (y : ℝ) / (N : ℝ)) : ℂ)

lemma cotEq {N y : ℕ} [NeZero N] (hn : ¬ N ∣ y) :
    1 / (1 - z N y) = 1 / 2 + cot N y / (2 * I) := by
  have hz : z N y = exp (-2 * ((Real.pi : ℂ) * y / N) * I) := by
    rw [zExp]
    congr 1
    ring
  have hu := zNe hn
  rw [hz] at hu ⊢
  unfold cot
  push_cast
  exact cotAux hu

lemma total {N b t : ℕ} [NeZero N] [NeZero b] (hb : 2 ≤ b) (ht : 0 < t)
    (he : N = b * t) (hc : ∀ x, Nat.Coprime x N ↔ Nat.Coprime x b)
    {χ : DirichletCharacter ℂ N} (hp : χ.IsPrimitive) (ho : χ.Odd) (P : ℂ) :
    (∑ l ∈ S b b, P⁻¹ * (∑ x ∈ S N b, row b t l x * χ⁻¹ (x : ZMod N)) /
      (1 - z b l)) =
    ((b : ℂ) * gaussSum χ⁻¹ stdAddChar / (2 * (Real.pi : ℂ) * I * P)) *
      (((Real.pi : ℂ) / N) * ∑ y ∈ S N b, χ (y : ZMod N) * cot N y) := by
  have hχ : χ ≠ 1 := by
    intro e
    rw [e] at ho
    have hz : (1 : ℂ) = -1 := (show (1 : DirichletCharacter ℂ N) (-1) = 1 from MulChar.one_apply (by simp)).symm.trans ho
    norm_num at hz
  have hzero : (∑ y ∈ S N b, χ (y : ZMod N)) = 0 := by
    have h := restrict hc χ (fun _ => 1)
    simp only [mul_one] at h
    rw [h, ← toRange N χ, MulChar.sum_eq_zero_of_ne_one hχ]
  conv_lhs => simp only [rowEq hc hp t, mul_sum, sum_div]
  rw [sum_comm]
  let A := P⁻¹ * (N : ℂ)⁻¹ * gaussSum χ⁻¹ stdAddChar * b
  calc
    _ = ∑ y ∈ S N b, (A / 2 * χ (y : ZMod N) +
        A / (2 * I) * (χ (y : ZMod N) * cot N y)) := by
      refine sum_congr rfl fun y hy => ?_
      have cy := (mem_filter.mp hy).2
      have hn : ¬N ∣ y := fun e => (unitMod hb cy).2 (dvd_trans
        (by rw [he]; exact dvd_mul_right _ _) e)
      have ha := aggregate hb ht he y cy
      rw [cotEq hn] at ha
      have h := congrArg (fun q => P⁻¹ * χ (y : ZMod N) * ((N : ℂ)⁻¹ *
        gaussSum χ⁻¹ stdAddChar) * q) ha
      rw [mul_sum] at h
      refine Eq.trans ?_ (h.trans ?_)
      · refine sum_congr rfl fun l _ => ?_
        simp only [mul_sum, sum_div]
        exact sum_congr rfl fun x _ => by ring
      · unfold A
        ring
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hzero, mul_zero, zero_add]
      unfold A
      have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      simp only [div_eq_mul_inv, mul_inv_rev]
      generalize (∑ y ∈ S N b, χ (y : ZMod N) * cot N y) = q
      ring_nf
      <;> field_simp
      <;> ring

lemma gauss {N b : ℕ} [NeZero N] (hc : ∀ x, Nat.Coprime x N ↔ Nat.Coprime x b)
    (χ : DirichletCharacter ℂ N) :
    (∑ x ∈ S N b, χ⁻¹ (x : ZMod N) * stdAddChar (x : ZMod N)) =
      gaussSum χ⁻¹ stdAddChar := by
  rw [restrict hc χ⁻¹, gaussSum, toRange]
end Row
end
open Row
theorem Conjectures.Goldbach.VdpTopRowL1Identity : (∀ (b k : ℕ) (hb : 2 ≤ b) (hk : 2 ≤ k) (χ : DirichletCharacter ℂ (b ^ k)), DirichletCharacter.IsPrimitive χ → DirichletCharacter.Odd χ → let H := b ^ k; let unitsH := (Finset.range H).filter (fun x => Nat.Coprime x b); let unitsB := (Finset.range b).filter (fun l => Nat.Coprime l b); let U : ℕ → ℂ := fun l => ((Nat.totient H : ℂ)⁻¹) * ∑ x ∈ unitsH, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((l * (x / b ^ (k - 1)) : ℕ) : ℂ) / (b : ℂ))) * starRingEnd ℂ (χ (x : ZMod H)); let τ : ℂ := ∑ x ∈ unitsH, starRingEnd ℂ (χ (x : ZMod H)) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) / (H : ℂ))); let Scot : ℂ := ((Real.pi : ℂ) / (H : ℂ)) * ∑ x ∈ unitsH, χ (x : ZMod H) * (((Real.cos (Real.pi * (x : ℝ) / (H : ℝ)) : ℝ) : ℂ) / ((Real.sin (Real.pi * (x : ℝ) / (H : ℝ)) : ℝ) : ℂ)); (∑ l ∈ unitsB, U l / (1 - Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((l : ℂ) / (b : ℂ))))) = ((b : ℂ) * τ / (2 * (Real.pi : ℂ) * Complex.I * (Nat.totient H : ℂ))) * Scot) := by
  intro b k hb hk χ hp ho
  have hbp : 0 < b := by omega
  let _ : NeZero b := ⟨by omega⟩
  let _ : NeZero (b ^ k) := ⟨(pow_pos hbp _).ne'⟩
  have he : b ^ k = b * b ^ (k - 1) := by
    conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ']
  have hc : ∀ x, Nat.Coprime x (b ^ k) ↔ Nat.Coprime x b :=
    fun x => Nat.coprime_pow_right_iff (by omega) x b
  dsimp only
  simp only [starRingEnd_apply, MulChar.star_apply', posExp, ← zExp]
  have h := total hb (pow_pos hbp _) he hc hp ho (Nat.totient (b ^ k) : ℂ)
  rw [← gauss hc χ] at h
  unfold row Row.cot S at h
  simpa only [Nat.cast_mul] using h
