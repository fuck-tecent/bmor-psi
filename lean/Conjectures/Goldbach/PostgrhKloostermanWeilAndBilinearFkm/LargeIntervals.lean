import Mathlib
import Conjectures.Goldbach.PostgrhKloostermanWeilAndBilinearFkm.TraceFoundation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.PostgrhKloostermanWeilAndBilinearFkm.WindowEstimates
import Conjectures.SieveParity.KloostermanGeneralWeilBound
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.Field.ZMod

section

open Finset

namespace KloostermanWindow

variable {q : ℕ} [NeZero q]

def posRep (x : ZMod q) : ℕ := if x = 0 then q else x.val

theorem posRep_pos (x : ZMod q) : 0 < posRep x := by
  by_cases hx : x = 0
  · simpa [posRep, hx] using Nat.pos_of_ne_zero (NeZero.ne q)
  · simp only [posRep, ite_eq_right hx]
    exact Nat.pos_of_ne_zero (fun e => hx (by simpa using e))

theorem posRep_le (x : ZMod q) : posRep x ≤ q := by
  by_cases hx : x = 0
  · simp [posRep, hx]
  · simpa [posRep, hx] using (ZMod.val_lt x).le

theorem cast_posRep (x : ZMod q) : ((posRep x : ℕ) : ZMod q) = x := by
  by_cases hx : x = 0 <;> simp [posRep, hx]

theorem posRep_cast {m : ℕ} (hpos : 1 ≤ m) (hbound : m ≤ q) :
    posRep (m : ZMod q) = m := by
  rcases lt_or_eq_of_le hbound with hlt | rfl
  · have hm : (m : ZMod q) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hpos hlt
    rw [posRep, ite_eq_right hm, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  · simp [posRep]

theorem sum_lift {T : Type*} [AddCommMonoid T] (M : ℕ) (hM : M ≤ q) (f : ℕ → T) :
    ∑ m ∈ Icc 1 M, f m =
      ∑ x : ZMod q, if posRep x ≤ M then f (posRep x) else 0 := by
  classical
  rw [← sum_filter]
  refine sum_bij (fun m _ => (m : ZMod q)) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨h1,h2⟩ := mem_Icc.mp hm
    simp [posRep_cast h1 (h2.trans hM), h2]
  · intro m hm n hn he
    simpa only [posRep_cast (mem_Icc.mp hm).1 ((mem_Icc.mp hm).2.trans hM),
      posRep_cast (mem_Icc.mp hn).1 ((mem_Icc.mp hn).2.trans hM)] using congrArg posRep he
  · intro x hx
    refine ⟨posRep x, mem_Icc.mpr ⟨posRep_pos x,(mem_filter.mp hx).2⟩,cast_posRep x⟩
  · intro m hm
    rw [posRep_cast (mem_Icc.mp hm).1 ((mem_Icc.mp hm).2.trans hM)]

def padded (M : ℕ) (α : ℕ → ℂ) (x : ZMod q) : ℂ :=
  if posRep x ≤ M then α (posRep x) else 0

theorem padded_energy (M : ℕ) (hM : M ≤ q) (α : ℕ → ℂ)
    (hα : ∀ m ∈ Icc 1 M, ‖α m‖ ≤ 1) :
    (∑ x : ZMod q, ‖padded M α x‖ ^ 2) ≤ M := by
  classical
  have he : (∑ x : ZMod q, ‖padded M α x‖ ^ 2) =
      ∑ m ∈ Icc 1 M, ‖α m‖ ^ 2 := by
    rw [sum_lift M hM]
    apply sum_congr rfl
    intro x _
    by_cases hx : posRep x ≤ M <;> simp [padded, hx]
  rw [he]
  calc
    (∑ m ∈ Icc 1 M, ‖α m‖ ^ 2) ≤ ∑ m ∈ Icc 1 M, (1 : ℝ) := by
      apply sum_le_sum
      intro m hm
      simpa using pow_le_pow_left₀ (norm_nonneg (α m)) (hα m hm) 2
    _ = (M : ℝ) := by simp

theorem bilinear_lift (M N : ℕ) (hM : M ≤ q) (hN : N ≤ q)
    (α β : ℕ → ℂ) (K : ZMod q → ZMod q → ℂ) :
    (∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, α m * β n * K (m : ZMod q) (n : ZMod q)) =
      ∑ s : ZMod q, ∑ t : ZMod q, padded M α s * padded N β t * K s t := by
  classical
  rw [sum_lift M hM]
  apply sum_congr rfl
  intro s _
  by_cases hs : posRep s ≤ M
  · rw [ite_eq_left hs, sum_lift N hN]
    apply sum_congr rfl
    intro t _
    by_cases ht : posRep t ≤ N <;> simp [padded, hs, ht, cast_posRep]
  · simp [padded, hs]

end KloostermanWindow

end

section

namespace KloostermanProof

open scoped ComplexConjugate

private theorem parsevalCharStar {q : ℕ} [NeZero q] (x : ZMod q) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  change conj (ZMod.toCircle x : ℂ) = (ZMod.toCircle (-x) : ℂ)
  rw [(ZMod.toCircle (N := q)).map_neg_eq_inv, Circle.coe_inv_eq_conj]

private theorem parsevalCharPhase {q : ℕ} [NeZero q] (x : ZMod q) :
    ZMod.stdAddChar (-x) =
      Complex.exp ((↑(-(2 * Real.pi * (x.val : ℝ) / (q : ℝ))) : ℂ) * Complex.I) := by
  have hx : ((-(x.val : ℤ) : ℤ) : ZMod q) = -x := by
    simp only [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← hx, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

private theorem parsevalDFTStar {q : ℕ} [NeZero q]
    (f : ZMod q → ℂ) (b : ZMod q) :
    ZMod.dft (fun c => star (f c)) b = star (ZMod.dft f (-b)) := by
  simp only [ZMod.dft_apply, smul_eq_mul, star_sum, star_mul, parsevalCharStar,
    mul_neg, neg_neg]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

/-- Parseval for Mathlib's counting-measure DFT on `ZMod q`. -/
theorem parsevalDFTEnergy {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ c : ZMod q, ‖ZMod.dft f c‖ ^ 2 = (q : ℝ) * ∑ b : ZMod q, ‖f b‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', ← Complex.star_def]
  calc
    (∑ c : ZMod q, ZMod.dft f c * star (ZMod.dft f c)) =
        ∑ c : ZMod q, ∑ b : ZMod q,
          (ZMod.stdAddChar (-(b * c)) * f b) * star (ZMod.dft f c) := by
      simp only [ZMod.dft_apply, smul_eq_mul, Finset.sum_mul]
    _ = ∑ b : ZMod q, f b * ZMod.dft (fun c => star (ZMod.dft f c)) b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [ZMod.dft_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [mul_comm c b, smul_eq_mul]
      ring
    _ = (q : ℂ) * ∑ b : ZMod q, f b * star (f b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [parsevalDFTStar, ZMod.dft_dft]
      simp only [neg_neg, smul_eq_mul, star_mul, star_natCast]
      ring

/-- Parseval for the normalized negative-phase transform of the zero-extended correlation. -/
theorem parsevalPart (q : ℕ) [NeZero q] [Fact (Nat.Prime q)] (F : ZMod q → ℂ)
    (m₂ m₂' : ZMod q) :
    let E : ZMod q → ℂ := fun c => ((q : ℂ)⁻¹) *
      Finset.sum (Finset.univ.filter (fun b : ZMod q => b ≠ 0)) (fun b =>
        F (b * m₂) * star (F (b * m₂')) *
          Complex.exp ((((-(2 * Real.pi * (((b * c).val : ℕ) : ℝ) /
            (q : ℝ)) : ℝ) : ℂ) * Complex.I)))
    ((q : ℝ)⁻¹) * Finset.sum Finset.univ (fun c : ZMod q => ‖E c‖ ^ 2) =
      ((q : ℝ) ^ 2)⁻¹ * Finset.sum (Finset.univ.filter (fun b : ZMod q => b ≠ 0))
        (fun b => ‖F (b * m₂)‖ ^ 2 * ‖F (b * m₂')‖ ^ 2) := by
  classical
  intro E
  let f : ZMod q → ℂ := fun b => if b ≠ 0 then F (b * m₂) * star (F (b * m₂')) else 0
  have hE (c : ZMod q) : E c = (q : ℂ)⁻¹ * ZMod.dft f c := by
    dsimp [E]
    congr 1
    rw [ZMod.dft_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_eq_mul, parsevalCharPhase]
    by_cases hb : b ≠ 0 <;> simp [f, hb, mul_comm]
  have henergy : (∑ b : ZMod q, ‖f b‖ ^ 2) =
      ∑ b ∈ Finset.univ.filter (fun b : ZMod q => b ≠ 0),
        ‖F (b * m₂)‖ ^ 2 * ‖F (b * m₂')‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b ≠ 0 <;> simp [f, hb, mul_pow]
  simp_rw [hE, norm_mul, mul_pow, norm_inv, Complex.norm_natCast]
  rw [← Finset.mul_sum, parsevalDFTEnergy, ← henergy]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  field_simp

end KloostermanProof

end

section

namespace KloostermanProof

/-- The complete two-frequency Kloosterman kernel with the standard positive phase. -/
noncomputable def twoFrequency {q : ℕ} [NeZero q] (s t : ZMod q) : ℂ :=
  ∑ y ∈ Finset.univ.filter (fun y : ZMod q => y ≠ 0),
    ZMod.stdAddChar (s * y + t * y⁻¹)

theorem twoFrequency_eq_exp {q : ℕ} [NeZero q] (s t : ZMod q) :
    twoFrequency s t =
      ∑ y ∈ Finset.univ.filter (fun y : ZMod q => y ≠ 0),
        Complex.exp (((2 * Real.pi * ((s * y + t * y⁻¹).val : ℝ) /
          (q : ℝ) : ℝ) : ℂ) * Complex.I) := by
  unfold twoFrequency
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  congr 1
  push_cast
  ring

/-- Exchange the two complete sums with the kernel sum and factor the summands. -/
theorem twoFrequency_bilinear_dft {q : ℕ} [NeZero q] (a : ZMod q)
    (A B : ZMod q → ℂ) :
    (∑ m : ZMod q, ∑ n : ZMod q, A m * B n * twoFrequency (a * m) n) =
      ∑ y ∈ Finset.univ.filter (fun y : ZMod q => y ≠ 0),
        ZMod.dft A (-(a * y)) * ZMod.dft B (-(y⁻¹)) := by
  let Y := Finset.univ.filter (fun y : ZMod q => y ≠ 0)
  let U := fun (m y : ZMod q) => A m * ZMod.stdAddChar (m * (a * y))
  let V := fun (n y : ZMod q) => B n * ZMod.stdAddChar (n * y⁻¹)
  change (∑ m : ZMod q, ∑ n : ZMod q, A m * B n * twoFrequency (a * m) n) =
    ∑ y ∈ Y, ZMod.dft A (-(a * y)) * ZMod.dft B (-(y⁻¹))
  calc
    _ = ∑ m : ZMod q, ∑ n : ZMod q, ∑ y ∈ Y, U m y * V n y := by
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      rw [twoFrequency, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [AddChar.map_add_eq_mul, show a * m * y = m * (a * y) by ring]
      dsimp only [U, V]
      ring
    _ = ∑ m : ZMod q, ∑ y ∈ Y, ∑ n : ZMod q, U m y * V n y :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ y ∈ Y, ∑ m : ZMod q, ∑ n : ZMod q, U m y * V n y :=
      Finset.sum_comm
    _ = ∑ y ∈ Y, (∑ m : ZMod q, U m y) * (∑ n : ZMod q, V n y) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
    _ = _ := by
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [U, V, ZMod.dft_apply, smul_eq_mul, mul_neg, neg_neg, mul_comm]

/-- The complete bilinear operator bound, with no support restrictions on either weight. -/
theorem twoFrequency_bilinear_bound {q : ℕ} [NeZero q] [Fact (Nat.Prime q)]
    {a : ZMod q} (ha : a ≠ 0) (A B : ZMod q → ℂ) :
    ‖∑ m : ZMod q, ∑ n : ZMod q, A m * B n * twoFrequency (a * m) n‖ ≤
      (q : ℝ) * Real.sqrt ((∑ m : ZMod q, ‖A m‖ ^ 2) * ∑ n : ZMod q, ‖B n‖ ^ 2) := by
  let Y := Finset.univ.filter (fun y : ZMod q => y ≠ 0)
  let U := fun y : ZMod q => ‖ZMod.dft A (-(a * y))‖
  let V := fun y : ZMod q => ‖ZMod.dft B (-(y⁻¹))‖
  have hU : (∑ y ∈ Y, U y ^ 2) ≤ (q : ℝ) * ∑ m : ZMod q, ‖A m‖ ^ 2 := by
    calc
      _ ≤ ∑ y : ZMod q, U y ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Y)
          (fun y _ _ => sq_nonneg (U y))
      _ = ∑ c : ZMod q, ‖ZMod.dft A c‖ ^ 2 :=
        Fintype.sum_equiv ((Equiv.mulLeft₀ a ha).trans (Equiv.neg (ZMod q))) _ _
          (fun _ => rfl)
      _ = _ := parsevalDFTEnergy A
  have hV : (∑ y ∈ Y, V y ^ 2) ≤ (q : ℝ) * ∑ n : ZMod q, ‖B n‖ ^ 2 := by
    calc
      _ ≤ ∑ y : ZMod q, V y ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Y)
          (fun y _ _ => sq_nonneg (V y))
      _ = ∑ c : ZMod q, ‖ZMod.dft B c‖ ^ 2 :=
        Fintype.sum_equiv ((Equiv.inv (ZMod q)).trans (Equiv.neg (ZMod q))) _ _
          (fun _ => rfl)
      _ = _ := parsevalDFTEnergy B
  rw [twoFrequency_bilinear_dft]
  have htri : ‖∑ y ∈ Y, ZMod.dft A (-(a * y)) * ZMod.dft B (-(y⁻¹))‖ ≤
      ∑ y ∈ Y, U y * V y := by
    simpa only [U, V, norm_mul] using
      (norm_sum_le Y (fun y => ZMod.dft A (-(a * y)) * ZMod.dft B (-(y⁻¹))))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    _ ≤ (∑ y ∈ Y, U y * V y) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri
    _ ≤ (∑ y ∈ Y, U y ^ 2) * ∑ y ∈ Y, V y ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Y U V
    _ ≤ ((q : ℝ) * ∑ m : ZMod q, ‖A m‖ ^ 2) *
        ((q : ℝ) * ∑ n : ZMod q, ‖B n‖ ^ 2) :=
      mul_le_mul hU hV (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring

end KloostermanProof

end

section

open Finset

namespace KloostermanWindow

variable {q : ℕ} [NeZero q] [Fact q.Prime]

omit [Fact q.Prime] in
theorem padded_norm_le_one {M : ℕ} {α : ℕ → ℂ}
    (hα : ∀ m ∈ Icc 1 M, ‖α m‖ ≤ 1) (x : ZMod q) :
    ‖padded M α x‖ ≤ 1 := by
  by_cases hx : posRep x ≤ M
  · simpa [padded, hx] using hα (posRep x) (mem_Icc.mpr ⟨posRep_pos x, hx⟩)
  · simp [padded, hx]

theorem interval_bound (a : ZMod q) (ha : a ≠ 0) (M N : ℕ)
    (hM : M ≤ q) (hN : N ≤ q) (α β : ℕ → ℂ)
    (hα : ∀ m ∈ Icc 1 M, ‖α m‖ ≤ 1) (hβ : ∀ n ∈ Icc 1 N, ‖β n‖ ≤ 1) :
    ‖∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, α m * β n * kernel (a*(m:ZMod q)*(n:ZMod q)) 1‖ ≤
      (q : ℝ) * Real.sqrt ((M:ℝ)*N) + q := by
  let A : ZMod q → ℂ := padded M α
  let B : ZMod q → ℂ := padded N β
  have matrix := KloostermanProof.twoFrequency_bilinear_bound ha A B
  change ‖∑ s : ZMod q, ∑ t : ZMod q, A s * B t * kernel (a*s) t‖ ≤ _ at matrix
  have hL₂ : Real.sqrt ((∑ s : ZMod q, ‖A s‖ ^ 2) * (∑ t : ZMod q, ‖B t‖ ^ 2)) ≤
      Real.sqrt ((M:ℝ)*N) :=
    Real.sqrt_le_sqrt (mul_le_mul (padded_energy M hM α hα) (padded_energy N hN β hβ)
      (by positivity) (by positivity))
  have he := bilinear_lift M N hM hN α β (fun s t => kernel (a*s*t) 1)
  rw [he]
  change ‖∑ s : ZMod q, ∑ t : ZMod q, A s * B t * kernel (a*s*t) 1‖ ≤ _
  rw [bilinear_correction a ha A B]
  refine (norm_sub_le _ _).trans (add_le_add (matrix.trans (by gcongr)) ?_)
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  calc
    (q : ℝ) * (‖A 0‖ * ‖B 0‖) ≤ (q : ℝ) * (1 * 1) := by
      gcongr
      · exact padded_norm_le_one hα 0
      · exact padded_norm_le_one hβ 0
    _ = _ := by ring

theorem long_interval_bound (a : ZMod q) (ha : a ≠ 0) (M N : ℕ)
    (hM₁ : 1 ≤ M) (hN₁ : 1 ≤ N)
    (hM : M ≤ q) (hN : N ≤ q) (α β : ℕ → ℂ)
    (hα : ∀ m ∈ Icc 1 M, ‖α m‖ ≤ 1) (hβ : ∀ n ∈ Icc 1 N, ‖β n‖ ≤ 1) :
    ‖∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, α m * β n * kernel (a*(m:ZMod q)*(n:ZMod q)) 1‖ ≤
      2 * (q : ℝ) * Real.sqrt ((M:ℝ)*N) := by
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM₁
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN₁
  have hmn : (1 : ℝ) ≤ (M:ℝ)*N := one_le_mul_of_one_le_of_one_le hm hn
  have hrad : 1 ≤ Real.sqrt ((M:ℝ)*N) := by simpa using Real.sqrt_le_sqrt hmn
  have hq : (q : ℝ) * 1 ≤ (q : ℝ) * Real.sqrt ((M:ℝ)*N) := by gcongr
  exact (interval_bound a ha M N hM hN α β hα hβ).trans (by linarith)

end KloostermanWindow

end

section

namespace KloostermanProof

theorem kms_large_rectangle_power_saving (q M N b δ : ℝ) (l : ℕ)
    (hq : 2 ≤ q) (hδmax : δ ≤ 1 / 4) (hl : 2 ≤ l)
    (hwindow : q ^ (1 / 2 + 3 / (8 * (l : ℝ))) < min M N)
    (hfourier : b ≤ 2 * q * Real.sqrt (M * N)) :
    b ≤ 2 * M * N * q ^ (1 / 2 - δ / (8 * (l : ℝ))) := by
  have hqpos : 0 < q := by linarith
  have hqone : 1 ≤ q := by linarith
  have hlreal : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  let s : ℝ := 1 / 2 + 3 / (8 * (l : ℝ))
  let t : ℝ := 1 / 2 - δ / (8 * (l : ℝ))
  have hspos : 0 ≤ q ^ s := Real.rpow_nonneg hqpos.le _
  have hM : q ^ s ≤ M := hwindow.le.trans (min_le_left _ _)
  have hN : q ^ s ≤ N := hwindow.le.trans (min_le_right _ _)
  have hproduct : 0 ≤ M * N := mul_nonneg (hspos.trans hM) (hspos.trans hN)
  have hroot : q ^ s ≤ Real.sqrt (M * N) := by
    apply Real.le_sqrt_of_sq_le
    rw [pow_two]
    exact mul_le_mul hM hN hspos (hspos.trans hM)
  have hsum : 1 ≤ s + t := by
    have hbudget : δ / (8 * (l : ℝ)) ≤ 3 / (8 * (l : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    dsimp only [s, t]
    linarith
  have hqbound : q ≤ Real.sqrt (M * N) * q ^ t := by
    calc
      q = q ^ (1 : ℝ) := (Real.rpow_one q).symm
      _ ≤ q ^ (s + t) := Real.rpow_le_rpow_of_exponent_le hqone hsum
      _ = q ^ s * q ^ t := Real.rpow_add hqpos s t
      _ ≤ _ := mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hqpos.le _)
  change b ≤ 2 * M * N * q ^ t
  calc
    b ≤ 2 * q * Real.sqrt (M * N) := hfourier
    _ ≤ (2 * (Real.sqrt (M * N) * q ^ t)) * Real.sqrt (M * N) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqbound (by norm_num))
        (Real.sqrt_nonneg _)
    _ = 2 * (Real.sqrt (M * N)) ^ 2 * q ^ t := by ring
    _ = _ := by rw [Real.sq_sqrt hproduct]; ring

theorem kms_choose_moment (δ : ℝ) (hδ : 0 < δ) :
    ∃ l : ℕ, 2 ≤ l ∧ 3 / (4 * (l : ℝ)) ≤ δ / 2 := by
  let l := max 2 (Nat.ceil (3 / (2 * δ)))
  have hl : 2 ≤ l := le_max_left _ _
  have hceilNat : Nat.ceil (3 / (2 * δ)) ≤ l := le_max_right _ _
  have hceil : 3 / (2 * δ) ≤ (l : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceilNat)
  have hlreal : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hbound := (div_le_iff₀ (show 0 < 2 * δ by linarith)).mp hceil
  refine ⟨l, hl, (div_le_iff₀ (show 0 < 4 * (l : ℝ) by linarith)).mpr ?_⟩
  nlinarith

theorem kms_short_window_upper (q N : ℝ) (l : ℕ) (hq : 2 ≤ q) (hl : 2 ≤ l)
    (hthreshold : 4 < q ^ (3 / (8 * (l : ℝ))))
    (hN : N ≤ q ^ (1 / 2 + 3 / (8 * (l : ℝ)))) :
    N + 1 < 1 / 2 * q ^ (1 / 2 + 3 / (4 * (l : ℝ))) := by
  have hqpos : 0 < q := by linarith
  have hqone : 1 ≤ q := by linarith
  have hlreal : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  let s : ℝ := 3 / (8 * (l : ℝ))
  have hs : 0 ≤ s := div_nonneg (by norm_num) (by linarith)
  have hpone : 1 ≤ q ^ (1 / 2 + s) := by
    simpa only [Real.rpow_zero] using
      (Real.rpow_le_rpow_of_exponent_le hqone (show (0 : ℝ) ≤ 1 / 2 + s by linarith))
  have hpower : 1 / 2 + 3 / (4 * (l : ℝ)) = (1 / 2 + s) + s := by
    dsimp only [s]
    ring
  have hlt : 4 * q ^ (1 / 2 + s) < q ^ (1 / 2 + s) * q ^ s := by
    simpa only [mul_comm (4 : ℝ)] using
      mul_lt_mul_of_pos_left hthreshold (Real.rpow_pos_of_pos hqpos (1 / 2 + s))
  rw [hpower, Real.rpow_add hqpos]
  change N ≤ q ^ (1 / 2 + s) at hN
  linarith

theorem kms_large_modulus_threshold (δ : ℝ) (l : ℕ) (hδ : 0 < δ)
    (hδmax : δ ≤ 1 / 4) (hl : 2 ≤ l) (hbudget : 3 / (4 * (l : ℝ)) ≤ δ / 2) :
    ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧ ∀ q : ℕ, Q₀ ≤ q →
      4 < (q : ℝ) ^ (3 / (8 * (l : ℝ))) ∧
      4 < (q : ℝ) ^ (δ / 2) ∧
      (q : ℝ) ^ (3 / (2 * (l : ℝ))) ≤ (q : ℝ) ^ (1 / 4 + δ / 2) ∧
      (∀ N : ℝ, N ≤ (q : ℝ) ^ (1 / 2 + 3 / (8 * (l : ℝ))) →
        N + 1 < 1 / 2 * (q : ℝ) ^ (1 / 2 + 3 / (4 * (l : ℝ)))) := by
  have hlreal : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  let s : ℝ := 3 / (8 * (l : ℝ))
  let t : ℝ := δ / 2
  have hs : 0 < s := div_pos (by norm_num) (by linarith)
  have ht : 0 < t := div_pos hδ (by norm_num)
  let cutoff : ℝ := max 2 (max ((4 : ℝ) ^ s⁻¹) ((4 : ℝ) ^ t⁻¹))
  let Q₀ : ℕ := Nat.ceil cutoff + 1
  have hQ₀ : cutoff < (Q₀ : ℝ) := by
    have hceil := Nat.le_ceil cutoff
    simp only [Q₀, Nat.cast_add, Nat.cast_one]
    linarith
  have hQ₀ge : 2 ≤ Q₀ := by
    have hQ₀real := (le_max_left (2 : ℝ) _).trans hQ₀.le
    exact_mod_cast hQ₀real
  refine ⟨Q₀, hQ₀ge, ?_⟩
  intro q hq
  have hq₂ : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hQ₀ge.trans hq
  have hq₀ : 0 ≤ (q : ℝ) := by linarith
  have hq₁ : 1 ≤ (q : ℝ) := by linarith
  have hqc : (Q₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hmax := hQ₀.trans_le hqc
  have hs4 : 4 < (q : ℝ) ^ s :=
    (Real.rpow_inv_lt_iff_of_pos (by norm_num : (0 : ℝ) ≤ 4) hq₀ hs).mp
      (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hmax)
  have ht4 : 4 < (q : ℝ) ^ t :=
    (Real.rpow_inv_lt_iff_of_pos (by norm_num : (0 : ℝ) ≤ 4) hq₀ ht).mp
      (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hmax)
  refine ⟨hs4, ht4, Real.rpow_le_rpow_of_exponent_le hq₁ ?_, ?_⟩
  · have hdouble : 3 / (2 * (l : ℝ)) = 2 * (3 / (4 * (l : ℝ))) := by ring
    rw [hdouble]
    linarith
  · intro N hN
    exact kms_short_window_upper (q : ℝ) N l hq₂ hl hs4 hN

end KloostermanProof

end

section

open Finset

namespace KloostermanWindow

noncomputable def rawSum {q : ℕ} [NeZero q] [Fact q.Prime] (a : ZMod q)
    (M N : ℕ) (α β : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, α m * β n * kernel (a*(m:ZMod q)*(n:ZMod q)) 1

theorem kernel_norm_le_modulus {q : ℕ} [NeZero q] [Fact q.Prime] (s t : ZMod q) :
    ‖kernel s t‖ ≤ q := by
  let Y := univ.filter (fun x : ZMod q => x ≠ 0)
  have hcount : Y.card ≤ q := by simpa only [card_univ, ZMod.card] using card_le_card (subset_univ Y)
  calc
    ‖kernel s t‖ ≤ ∑ x ∈ Y, ‖ZMod.stdAddChar (s*x+t*x⁻¹)‖ := norm_sum_le _ _
    _ = (Y.card : ℝ) := by
      simp only [ZMod.stdAddChar_apply, Circle.norm_coe, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ q := by exact_mod_cast hcount

theorem raw_bound {q : ℕ} [NeZero q] [Fact q.Prime] (a : ZMod q)
    (M N : ℕ) (α β : ℕ → ℂ)
    (hα : ∀ m ∈ Icc 1 M, ‖α m‖ ≤ 1) (hβ : ∀ n ∈ Icc 1 N, ‖β n‖ ≤ 1) :
    ‖rawSum a M N α β‖ ≤ ((M:ℝ)*N)*q := by
  unfold rawSum
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, (q:ℝ) := by
      refine sum_le_sum fun m hm => (norm_sum_le _ _).trans ?_
      refine sum_le_sum fun n hn => ?_
      simp only [norm_mul]
      have hab := mul_le_mul (hα m hm) (hβ n hn) (norm_nonneg _) (by norm_num)
      simpa using mul_le_mul hab (kernel_norm_le_modulus (a*(m:ZMod q)*(n:ZMod q)) 1)
        (norm_nonneg _) (by norm_num)
    _ = _ := by simp; ring

def ShortBoxCriterion : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1/4 →
  ∀ l : ℕ, 2 ≤ l → 3 / (4*(l:ℝ)) ≤ δ/2 →
  ∃ C : ℝ, 0 < C ∧ ∃ Q : ℕ,
  ∀ (q : ℕ) [NeZero q] [Fact q.Prime], Q ≤ q →
  ∀ (a : ZMod q) (M N : ℕ) (α β : ℕ → ℂ), a ≠ 0 →
    (q:ℝ)^(1/4+δ) ≤ M → (q:ℝ)^(1/4+δ) ≤ N → M ≤ q → N ≤ q →
    (q:ℝ)^(3/4+δ) ≤ (M:ℝ)*N →
    min (M:ℝ) (N:ℝ) ≤ (q:ℝ)^(1/2+3/(8*(l:ℝ))) →
    (∀ m ∈ Icc 1 M, ‖α m‖ ≤ 1) → (∀ n ∈ Icc 1 N, ‖β n‖ ≤ 1) →
    ‖rawSum a M N α β‖ ≤ C * M * N * (q:ℝ)^(1/2-δ/(8*(l:ℝ)))

theorem power_saving_of_short (h : ShortBoxCriterion) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/4) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
    ∀ (q : ℕ) [NeZero q] [Fact q.Prime] (a : ZMod q) (M N : ℕ) (α β : ℕ → ℂ),
      a ≠ 0 → (q:ℝ)^(1/4+δ) ≤ M → (q:ℝ)^(1/4+δ) ≤ N → M ≤ q → N ≤ q →
      (q:ℝ)^(3/4+δ) ≤ (M:ℝ)*N →
      (∀ m ∈ Icc 1 M, ‖α m‖ ≤ 1) → (∀ n ∈ Icc 1 N, ‖β n‖ ≤ 1) →
      ‖rawSum a M N α β‖ ≤ C * M * N * (q:ℝ)^(1/2-η) := by
  obtain ⟨l,hl,hlδ⟩ := KloostermanProof.kms_choose_moment δ hδ
  obtain ⟨D,hD,Q,hshort⟩ := h δ hδ hδ' l hl hlδ
  let C := max (max D 2) (Q:ℝ)
  let η := δ / (8*(l:ℝ))
  have hlr : (2:ℝ) ≤ l := by exact_mod_cast hl
  have hη : 0 < η := div_pos hδ (by positivity)
  have hη' : η ≤ 1/2 := (div_le_iff₀ (show 0 < 8*(l:ℝ) by positivity)).mpr (by linarith)
  have hD' : D ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have htwo : (2:ℝ) ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hQ : (Q:ℝ) ≤ C := le_max_right _ _
  refine ⟨η,C,hη,hD.trans_le hD',?_⟩
  intro q _ _ a M N α β ha hMδ hNδ hM hN hprod hα hβ
  have hq : (2:ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).two_le
  have hq1 : (1:ℝ) ≤ q := by linarith
  have hbase : 1 ≤ (q:ℝ)^(1/4+δ) := Real.one_le_rpow hq1 (by linarith)
  have hM1 : 1 ≤ M := by exact_mod_cast hbase.trans hMδ
  have hN1 : 1 ≤ N := by exact_mod_cast hbase.trans hNδ
  by_cases hlarge : Q ≤ q
  · by_cases hsmall : min (M:ℝ) (N:ℝ) ≤ (q:ℝ)^(1/2+3/(8*(l:ℝ)))
    · exact (hshort q hlarge a M N α β ha hMδ hNδ hM hN hprod hsmall hα hβ).trans (by gcongr)
    · have step := KloostermanProof.kms_large_rectangle_power_saving
          (q:ℝ) M N ‖rawSum a M N α β‖ δ l hq hδ' hl (lt_of_not_ge hsmall)
          (long_interval_bound a ha M N hM1 hN1 hM hN α β hα hβ)
      exact step.trans (by gcongr)
  · have hqC : (q:ℝ) ≤ C := (show (q:ℝ) ≤ Q by exact_mod_cast (le_of_not_ge hlarge)).trans hQ
    have hpow : 1 ≤ (q:ℝ)^(1/2-η) := Real.one_le_rpow hq1 (by linarith)
    calc
      _ ≤ ((M:ℝ)*N)*q := raw_bound a M N α β hα hβ
      _ ≤ ((M:ℝ)*N)*C := by gcongr
      _ = C*M*N*1 := by ring
      _ ≤ _ := by gcongr

end KloostermanWindow

end

section

namespace KloostermanProof

/-- The image of the natural interval `[1,N]` in `ZMod q`. -/
def windowE (q N : ℕ) : Finset (ZMod q) :=
  (Finset.Icc 1 N).image (fun n : ℕ => (n : ZMod q))

/-- The image of the doubled interval `[1,2N]` in `ZMod q`. -/
def windowT (q N : ℕ) : Finset (ZMod q) :=
  windowE q (2 * N)

/-- The natural cast is injective on the positive interval, including when N = q. -/
theorem windowE_natCast_injOn {q N : ℕ} (hN : N ≤ q) :
    Set.InjOn (fun n : ℕ => (n : ZMod q)) (Finset.Icc 1 N) := by
  intro i hi j hj hij
  change (i : ZMod q) = (j : ZMod q) at hij
  obtain ⟨hi1, hiN⟩ := Finset.mem_Icc.mp hi
  obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj
  have hiq : i - 1 < q := by omega
  have hjq : j - 1 < q := by omega
  have hs : ((i - 1 : ℕ) : ZMod q) = ((j - 1 : ℕ) : ZMod q) := by
    rw [Nat.cast_sub hi1, Nat.cast_sub hj1, hij]
  have hv := congrArg ZMod.val hs
  rw [ZMod.val_natCast_of_lt hiq, ZMod.val_natCast_of_lt hjq] at hv
  omega

theorem card_windowE {q N : ℕ} (hN : N ≤ q) : (windowE q N).card = N := by
  rw [windowE, Finset.card_image_of_injOn (windowE_natCast_injOn hN)]
  simp

theorem card_windowT_le (q N : ℕ) : (windowT q N).card ≤ 2 * N := by
  calc
    _ ≤ (Finset.Icc 1 (2 * N)).card := Finset.card_image_le
    _ = _ := by simp

theorem add_mem_windowT {q N : ℕ} {x d : ZMod q}
    (hx : x ∈ windowE q N) (hd : d ∈ windowE q N) : x + d ∈ windowT q N := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hi1, hiN⟩ := Finset.mem_Icc.mp hi
  obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj
  exact Finset.mem_image.mpr ⟨i + j, Finset.mem_Icc.mpr (by omega), Nat.cast_add i j⟩

theorem sum_interval_eq_windowE {q N : ℕ} (hN : N ≤ q) (F : ZMod q → ℂ) :
    (∑ n ∈ Finset.Icc 1 N, F (n : ZMod q)) = ∑ x ∈ windowE q N, F x := by
  symm
  exact Finset.sum_image (windowE_natCast_injOn hN)

end KloostermanProof

end

section

open Finset KloostermanProof

namespace KloostermanMoment

open KloostermanWindow

variable {p : ℕ} [NeZero p] [Fact (Nat.Prime p)]

/-- The column window after absorbing the multiplier into its indices. -/
def rawColumnWindow (a : ZMod p) (N : ℕ) : Finset (ZMod p) :=
  (windowE p N).image (fun j => a * j)

omit [NeZero p] in
theorem rawColumnWindow_card {a : ZMod p} (ha : a ≠ 0) {N : ℕ} (hN : N ≤ p) :
    (rawColumnWindow a N).card = N := by
  rw [rawColumnWindow, card_image_of_injOn (mul_right_injective₀ ha).injOn, card_windowE hN]

omit [Fact (Nat.Prime p)] in
private theorem windowE_posRep_mem {M : ℕ} (hM : M ≤ p) {i : ZMod p}
    (hi : i ∈ windowE p M) : posRep i ∈ Icc 1 M := by
  obtain ⟨m, hm, rfl⟩ := mem_image.mp hi
  obtain ⟨hm₁, hmM⟩ := mem_Icc.mp hm
  simpa only [posRep_cast hm₁ (hmM.trans hM)] using hm

private theorem windowE_ne_zero {N : ℕ} (hN : N < p) {j : ZMod p} (hj : j ∈ windowE p N) :
    j ≠ 0 := by
  intro hz
  have h := (mem_Icc.mp (windowE_posRep_mem hN.le hj)).2
  exact hN.not_ge (by simpa [hz, posRep] using h)

omit [NeZero p] in
theorem rawColumnWindow_zero_not_mem {a : ZMod p} (ha : a ≠ 0) {N : ℕ} (hN : N < p) :
    0 ∉ rawColumnWindow a N := by
  intro hz
  obtain ⟨j, hj, hjz⟩ := mem_image.mp hz
  exact (mul_ne_zero ha (windowE_ne_zero hN hj)) hjz

omit [Fact (Nat.Prime p)] in
theorem rawRowWeight_norm_le_one {M : ℕ} (hM : M ≤ p) {α : ℕ → ℂ}
    (hα : ∀ m ∈ Icc 1 M, ‖α m‖ ≤ 1) {i : ZMod p} (hi : i ∈ windowE p M) :
    ‖α (posRep i)‖ ≤ 1 :=
  hα _ (windowE_posRep_mem hM hi)

theorem rawColumnWeight_norm_le_one {a : ZMod p} (ha : a ≠ 0) {N : ℕ} (hN : N ≤ p)
    {β : ℕ → ℂ} (hβ : ∀ n ∈ Icc 1 N, ‖β n‖ ≤ 1)
    {j : ZMod p} (hj : j ∈ rawColumnWindow a N) :
    ‖β (posRep (a⁻¹ * j))‖ ≤ 1 := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
  rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  exact hβ _ (windowE_posRep_mem hN hx)

/-- Rewrite the frozen bilinear sum in the two frequency windows. -/
theorem rawSum_eq_dilated_windowE {a : ZMod p} (ha : a ≠ 0) (M N : ℕ)
    (hM : M ≤ p) (hN : N < p) (α β : ℕ → ℂ) :
    rawSum a M N α β =
      ∑ i ∈ windowE p M, ∑ j ∈ rawColumnWindow a N,
        α (posRep i) * β (posRep (a⁻¹ * j)) * kernel i j := by
  let F (i j : ZMod p) := α (posRep i) * β (posRep (a⁻¹ * j)) * kernel i j
  calc
    _ = ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, F (m : ZMod p) (a * (n : ZMod p)) := by
      unfold rawSum
      refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
      have hm₁ := (mem_Icc.mp hm).1
      have hmM := (mem_Icc.mp hm).2
      have hn₁ := (mem_Icc.mp hn).1
      have hnN := (mem_Icc.mp hn).2
      have hnz : (n : ZMod p) ≠ 0 := windowE_ne_zero hN (mem_image_of_mem _ hn)
      have hanz : a * (n : ZMod p) ≠ 0 := mul_ne_zero ha hnz
      dsimp only [F]
      rw [← mul_assoc a⁻¹ a, inv_mul_cancel₀ ha, one_mul,
        posRep_cast hm₁ (hmM.trans hM), posRep_cast hn₁ (hnN.trans hN.le)]
      simp only [mul_comm a (m : ZMod p), mul_assoc,
        kernel_scale (m : ZMod p) 1 (a * (n : ZMod p)) hanz, one_mul]
    _ = ∑ i ∈ windowE p M, ∑ j ∈ rawColumnWindow a N, F i j := by
      rw [sum_interval_eq_windowE hM (fun i => ∑ n ∈ Icc 1 N, F i (a * (n : ZMod p)))]
      refine sum_congr rfl fun i _ => ?_
      rw [rawColumnWindow, sum_image (mul_right_injective₀ ha).injOn]
      exact sum_interval_eq_windowE hN.le (fun n => F i (a * n))

theorem rawRowProfile_lower {M : ℕ} {i : ZMod p}
    (hM : 0 < M) (hi : i ∈ windowE p M) :
    (smoothingLength p M : ℝ) / 2 ≤
      ‖windowProfile (fourStepWindow p (smoothingLength p M)) i‖ := by
  obtain ⟨m, hm, rfl⟩ := mem_image.mp hi
  have hL := smoothingLength_le_modulus p M (Fact.out : Nat.Prime p).two_le hM
  unfold windowProfile
  rw [← intervalAmplitude_eq_sum_fourStepWindow hL]
  exact cutoff_amplitude p M m (mem_Icc.mp hm).2

theorem rawColumnProfile_lower {a : ZMod p} (ha : a ≠ 0) {N : ℕ} {j : ZMod p}
    (hN : 0 < N) (hj : j ∈ rawColumnWindow a N) :
    (smoothingLength p N : ℝ) / 2 ≤
      ‖windowProfile (fourStepScaledWindow p (smoothingLength p N) a⁻¹) j‖ := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
  have hL := smoothingLength_le_modulus p N (Fact.out : Nat.Prime p).two_le hN
  unfold windowProfile
  rw [← intervalAmplitude_eq_sum_fourStepScaledWindow hL _ (inv_ne_zero ha),
    mul_comm a (n : ZMod p), mul_assoc, mul_inv_cancel₀ ha, mul_one]
  exact cutoff_amplitude p N n (mem_Icc.mp hn).2

/-- When the column interval includes every residue, the full bilinear bound gives a saving. -/
theorem raw_full_column_saving {a : ZMod p} (ha : a ≠ 0) (M : ℕ) (δ : ℝ)
    (hδ : 1 / 5 ≤ δ) (hMsize : (p : ℝ) ^ (1 / 4 + δ) ≤ (M : ℝ)) (hM : M ≤ p)
    (α β : ℕ → ℂ) (hα : ∀ m ∈ Icc 1 M, ‖α m‖ ≤ 1)
    (hβ : ∀ n ∈ Icc 1 p, ‖β n‖ ≤ 1) :
    ‖rawSum a M p α β‖ ≤ 2 * (M : ℝ) * p * (p : ℝ) ^ (1 / 2 - 1 / 200 : ℝ) := by
  have hp₁ : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_le
  have hp₀ : 0 < (p : ℝ) := zero_lt_one.trans_le hp₁
  have hM₁ : 1 ≤ M := by
    exact_mod_cast (Real.one_le_rpow hp₁ (by linarith : 0 ≤ 1 / 4 + δ)).trans hMsize
  have hslack : (p : ℝ) ^ (1 / 100 : ℝ) ≤ (M : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hp₁ (by linarith : (1 / 100 : ℝ) ≤ 1 / 4 + δ)).trans hMsize
  have hroot : (p : ℝ) ^ (1 / 200 : ℝ) ≤ Real.sqrt M := by
    calc
      _ = Real.sqrt ((p : ℝ) ^ (1 / 100 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp₀.le]
        congr 1
        norm_num
      _ ≤ _ := Real.sqrt_le_sqrt hslack
  have hscale : Real.sqrt p ≤ Real.sqrt M * (p : ℝ) ^ (1 / 2 - 1 / 200 : ℝ) := by
    calc
      _ = (p : ℝ) ^ (1 / 200 : ℝ) * (p : ℝ) ^ (1 / 2 - 1 / 200 : ℝ) := by
        rw [← Real.rpow_add hp₀, Real.sqrt_eq_rpow]
        congr 1
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hroot (by positivity)
  calc
    _ ≤ 2 * (p : ℝ) * Real.sqrt ((M : ℝ) * p) :=
      long_interval_bound a ha M p hM₁ (Fact.out : Nat.Prime p).one_le hM le_rfl α β hα hβ
    _ = 2 * (p : ℝ) * (Real.sqrt M * Real.sqrt p) := by rw [Real.sqrt_mul (by positivity)]
    _ ≤ 2 * (p : ℝ) * (Real.sqrt M * (Real.sqrt M * (p : ℝ) ^ (1 / 2 - 1 / 200 : ℝ))) := by
      gcongr
    _ = _ := by
      rw [← mul_assoc (Real.sqrt M), Real.mul_self_sqrt (by positivity)]
      ring

end KloostermanMoment

end

section

namespace KloostermanProof

private theorem weilPhase {q : ℕ} [NeZero q] (z : ZMod q) :
    ZMod.stdAddChar z =
      Complex.exp ((((2 * Real.pi * (z.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I) := by
  have hcast : ((z.val : ℤ) : ZMod q) = z := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.stdAddChar_coe, hcast]
  push_cast
  congr 1
  ring

private theorem weilGcd {q : ℕ} [NeZero q] [Fact (Nat.Prime q)]
    (m n : ZMod q) (hmn : m ≠ 0 ∨ n ≠ 0) : (m.val.gcd n.val).gcd q = 1 := by
  have hprime : q.Prime := Fact.out
  rcases (Nat.dvd_prime hprime).mp (Nat.gcd_dvd_right (m.val.gcd n.val) q) with h | h
  · exact h
  · have hdiv : q ∣ m.val.gcd n.val := by
      simpa only [h] using Nat.gcd_dvd_left (m.val.gcd n.val) q
    have hm : q ∣ m.val := hdiv.trans (Nat.gcd_dvd_left _ _)
    have hn : q ∣ n.val := hdiv.trans (Nat.gcd_dvd_right _ _)
    have hzero : ∀ x : ZMod q, q ∣ x.val → x = 0 := by
      intro x hx
      have hv : x.val = 0 := by
        by_contra hv
        exact (not_le_of_gt (ZMod.val_lt x)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hv) hx)
      exact (ZMod.val_eq_zero x).mp hv
    exact hmn.elim (fun hm0 => (hm0 (hzero m hm)).elim) (fun hn0 => (hn0 (hzero n hn)).elim)

theorem weilPart : (by
  classical
  exact (∀ (q : ℕ) [NeZero q] [Fact (Nat.Prime q)] (m n : ZMod q), (m ≠ 0 ∨ n ≠ 0) → let Kl : ZMod q → ZMod q → ℂ := fun u v => Finset.sum (Finset.univ.filter (fun x : ZMod q => x ≠ 0)) (fun x => Complex.exp ((((2 * Real.pi * (((u * x + v * x⁻¹).val : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I)); ‖Kl m n‖ ≤ 2 * Real.sqrt (q : ℝ))) := by
  intro q _ _ m n hmn Kl
  classical
  have hweil := Conjectures.SieveParity.KloostermanGeneralWeilBound
    q m.val n.val (Nat.succ_le_of_lt (NeZero.pos q))
  simp only [dite_eq_right (NeZero.ne q)] at hweil
  rw [weilGcd m n hmn, (Fact.out : q.Prime).divisors, Finset.card_pair
    (Fact.out : q.Prime).ne_one.symm, Nat.cast_ofNat, Nat.cast_one, one_mul] at hweil
  rw [show Kl m n = _ from ?_]
  · exact hweil
  dsimp only [Kl]
  rw [Finset.sum_filter]
  symm
  apply Fintype.sum_of_injective Units.val Units.val_injective
  · intro x hx
    have hx0 : x = 0 := by
      by_contra h
      obtain ⟨u, hu⟩ := isUnit_iff_ne_zero.mpr h
      exact hx ⟨u, hu⟩
    simp [hx0]
  · intro u
    rw [ite_eq_left u.ne_zero, ← weilPhase]
    have hcast :
        (((m.val * (u : ZMod q).val + n.val * ((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℤ) : ZMod q) =
          m * (u : ZMod q) + n * ((u : ZMod q)⁻¹) := by
      push_cast
      simp only [ZMod.natCast_zmod_val, ZMod.inv_coe_unit]
    rw [← hcast, ZMod.stdAddChar_coe]
    push_cast
    rw [mul_div_assoc]

end KloostermanProof

end

section

namespace KloostermanProof

open scoped ComplexConjugate

private def twistedNonzero (q : ℕ) [NeZero q] : Finset (ZMod q) :=
  Finset.univ.filter (fun y : ZMod q => y ≠ 0)

private theorem twistedCharStar {q : ℕ} [NeZero q] (x : ZMod q) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  change conj (ZMod.toCircle x : ℂ) = (ZMod.toCircle (-x) : ℂ)
  rw [(ZMod.toCircle (N := q)).map_neg_eq_inv, Circle.coe_inv_eq_conj]

private theorem twistedCharOrthogonality {q : ℕ} [NeZero q] (c : ZMod q) :
    (∑ n : ZMod q, ZMod.stdAddChar (c * n)) = if c = 0 then (q : ℂ) else 0 := by
  by_cases hc : c = 0
  · simp [hc, ZMod.card]
  · simpa [hc] using
      (AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hc))

private theorem twistedTimeSum {q : ℕ} [NeZero q] (s u t : ZMod q) :
    (∑ n : ZMod q, twoFrequency s n * star (twoFrequency u n) * ZMod.stdAddChar (t * n)) =
      (q : ℂ) * ∑ y ∈ twistedNonzero q, ∑ z ∈ twistedNonzero q,
        if y⁻¹ - z⁻¹ + t = 0 then ZMod.stdAddChar (s * y - u * z) else 0 := by
  let phase := fun (y z : ZMod q) => ZMod.stdAddChar (s * y - u * z)
  let freq := fun (y z : ZMod q) => y⁻¹ - z⁻¹ + t
  let term := fun (y z n : ZMod q) => phase y z * ZMod.stdAddChar (freq y z * n)
  calc
    _ = ∑ n : ZMod q, ∑ y ∈ twistedNonzero q, ∑ z ∈ twistedNonzero q, term y z n := by
      refine Finset.sum_congr rfl fun n _ => ?_
      unfold twoFrequency
      rw [star_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [twistedCharStar, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      dsimp only [term, phase, freq]
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    _ = ∑ y ∈ twistedNonzero q, ∑ n : ZMod q, ∑ z ∈ twistedNonzero q, term y z n :=
      Finset.sum_comm
    _ = ∑ y ∈ twistedNonzero q, ∑ z ∈ twistedNonzero q, ∑ n : ZMod q, term y z n :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      simp only [term, ← Finset.mul_sum, twistedCharOrthogonality]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only [freq, phase]
      split_ifs <;> ring

private theorem twistedInverseRelation {q : ℕ} [NeZero q] [Fact (Nat.Prime q)]
    {y z t : ZMod q} (hy : y ≠ 0) (hz : z ≠ 0) :
    y⁻¹ - z⁻¹ + t = 0 ↔ z = y / (1 + t * y) := by
  constructor
  · intro h
    have hyz : z * (1 + t * y) = y := by
      field_simp [hy, hz] at h
      linear_combination h
    have hw : 1 + t * y ≠ 0 := by
      intro hw
      exact hy (by simpa [hw] using hyz.symm)
    exact (eq_div_iff hw).2 hyz
  · intro h
    have hw : 1 + t * y ≠ 0 := by
      intro hw
      exact hz (by simpa [hw] using h)
    have hyz := (eq_div_iff hw).1 h
    field_simp [hy, hz]
    linear_combination hyz

private theorem twistedSolveInner {q : ℕ} [NeZero q] [Fact (Nat.Prime q)]
    (s u t : ZMod q) :
    (∑ y ∈ twistedNonzero q, ∑ z ∈ twistedNonzero q,
        if y⁻¹ - z⁻¹ + t = 0 then ZMod.stdAddChar (s * y - u * z) else 0) =
      ∑ y ∈ (twistedNonzero q).filter (fun y => 1 + t * y ≠ 0),
          ZMod.stdAddChar (s * y - u * (y / (1 + t * y))) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hy0 : y ≠ 0 := (Finset.mem_filter.mp hy).2
  calc
    _ = ∑ z ∈ twistedNonzero q,
        if z = y / (1 + t * y) then ZMod.stdAddChar (s * y - u * z) else 0 := by
      refine Finset.sum_congr rfl fun z hz => ?_
      simp only [twistedInverseRelation hy0 (Finset.mem_filter.mp hz).2]
    _ = _ := by
      rw [Finset.sum_ite_eq']
      by_cases hw : 1 + t * y = 0
      · simp [twistedNonzero, hw]
      · simp [twistedNonzero, hw, div_ne_zero hy0 hw]

private theorem twistedChangeVariable {q : ℕ} [NeZero q] [Fact (Nat.Prime q)]
    (s u t : ZMod q) (ht : t ≠ 0) :
    (∑ y ∈ (twistedNonzero q).filter (fun y => 1 + t * y ≠ 0),
        ZMod.stdAddChar (s * y - u * (y / (1 + t * y)))) =
      ∑ w ∈ (twistedNonzero q).erase 1,
        ZMod.stdAddChar (-(s + u) / t + (s / t * w + u / t * w⁻¹)) := by
  classical
  refine Finset.sum_bij (fun y _ => 1 + t * y) ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨hy, hw⟩ := Finset.mem_filter.mp hy
    have hy0 : y ≠ 0 := (Finset.mem_filter.mp hy).2
    simp [twistedNonzero, hw, mul_ne_zero ht hy0]
  · intro y _ z _ hyz
    exact mul_left_cancel₀ ht (add_left_cancel hyz)
  · intro w hw
    have hw' : w ≠ 1 ∧ w ≠ 0 := by simpa [twistedNonzero] using hw
    have hmap : 1 + t * ((w - 1) / t) = w := by
      field_simp [ht]
      ring
    refine ⟨(w - 1) / t, ?_, hmap⟩
    simp [twistedNonzero, hmap, hw'.2, div_ne_zero (sub_ne_zero.mpr hw'.1) ht]
  · intro y hy
    have hw := (Finset.mem_filter.mp hy).2
    congr 1
    have hphase (w : ZMod q) (hw0 : w ≠ 0) (hwEq : w = 1 + t * y) :
        s * y - u * (y / w) = -(s + u) / t + (s / t * w + u / t * w⁻¹) := by
      field_simp [ht, hw0]
      rw [hwEq]
      ring
    exact hphase _ hw rfl

/-- The exact nonzero twist of the complete two-frequency Kloosterman correlation. -/
theorem twoFrequency_twisted_correlation {q : ℕ} [NeZero q] [Fact (Nat.Prime q)]
    (s u t : ZMod q) (ht : t ≠ 0) :
    (∑ n : ZMod q, twoFrequency s n * star (twoFrequency u n) * ZMod.stdAddChar (t * n)) =
      (q : ℂ) * (ZMod.stdAddChar (-(s + u) / t) * twoFrequency (s / t) (u / t) - 1) := by
  rw [twistedTimeSum, twistedSolveInner, twistedChangeVariable s u t ht]
  congr 1
  have hfactor :
      (∑ w ∈ (twistedNonzero q).erase 1,
        ZMod.stdAddChar (-(s + u) / t + (s / t * w + u / t * w⁻¹))) =
      ZMod.stdAddChar (-(s + u) / t) *
        (∑ w ∈ (twistedNonzero q).erase 1, ZMod.stdAddChar (s / t * w + u / t * w⁻¹)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => AddChar.map_add_eq_mul _ _ _
  rw [hfactor]
  change ZMod.stdAddChar (-(s + u) / t) *
      (∑ w ∈ (twistedNonzero q).erase 1, ZMod.stdAddChar (s / t * w + u / t * w⁻¹)) =
    ZMod.stdAddChar (-(s + u) / t) *
      (∑ w ∈ twistedNonzero q, ZMod.stdAddChar (s / t * w + u / t * w⁻¹)) - 1
  have hone : (1 : ZMod q) ∈ twistedNonzero q := by simp [twistedNonzero]
  have hterm : ZMod.stdAddChar (-(s + u) / t) *
      ZMod.stdAddChar (s / t * 1 + u / t * (1 : ZMod q)⁻¹) = 1 := by
    rw [← AddChar.map_add_eq_mul]
    convert (ZMod.stdAddChar (N := q)).map_zero_eq_one using 2
    field_simp [ht]
    ring
  rw [← Finset.sum_erase_add _ _ hone, mul_add, hterm]
  ring

end KloostermanProof

end

section

namespace KloostermanProof

open scoped ComplexConjugate

theorem twoFrequency_weil {q : ℕ} [NeZero q] [Fact (Nat.Prime q)]
    (s u : ZMod q) (hnonzero : s ≠ 0 ∨ u ≠ 0) :
    ‖twoFrequency s u‖ ≤ 2 * Real.sqrt (q : ℝ) := by
  rw [twoFrequency_eq_exp]
  exact weilPart q s u hnonzero

private theorem correlationCharStar {q : ℕ} [NeZero q] (c : ZMod q) :
    star (ZMod.stdAddChar c) = ZMod.stdAddChar (-c) := by
  change conj (ZMod.toCircle c : ℂ) = (ZMod.toCircle (-c) : ℂ)
  rw [(ZMod.toCircle (N := q)).map_neg_eq_inv, Circle.coe_inv_eq_conj]

theorem twoFrequency_zero_twist_correlation {q : ℕ} [NeZero q] [Fact (Nat.Prime q)]
    (s u : ZMod q) (hsu : s ≠ u) :
    (∑ n : ZMod q, twoFrequency s n * star (twoFrequency u n) * ZMod.stdAddChar (0 * n)) =
      -(q : ℂ) := by
  let Y := Finset.univ.filter (fun y : ZMod q => y ≠ 0)
  let phase := fun (y z : ZMod q) => ZMod.stdAddChar (s * y - u * z)
  let oscillation := fun (y z n : ZMod q) => ZMod.stdAddChar ((y⁻¹ - z⁻¹) * n)
  have horth (y z : ZMod q) : (∑ n : ZMod q, oscillation y z n) =
      if y = z then (q : ℂ) else 0 := by
    by_cases hyz : y = z
    · subst z
      simp [oscillation, ZMod.card]
    · have hfreq : y⁻¹ - z⁻¹ ≠ 0 :=
        sub_ne_zero.mpr (fun h => hyz (inv_injective h))
      simpa [hyz, oscillation] using
        AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hfreq)
  have hnonzero :
      (∑ y ∈ Y, ZMod.stdAddChar ((s - u) * y)) = -1 := by
    have hfull : (∑ y : ZMod q, ZMod.stdAddChar ((s - u) * y)) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q (sub_ne_zero.mpr hsu))
    have hY : Y = Finset.univ.erase 0 := by ext y; simp [Y]
    have hsplit := Finset.sum_erase_add
      (s := Finset.univ) (f := fun y : ZMod q => ZMod.stdAddChar ((s - u) * y))
      (Finset.mem_univ (0 : ZMod q))
    rw [mul_zero, AddChar.map_zero_eq_one, hfull, ← hY] at hsplit
    simpa only [zero_sub] using eq_sub_of_add_eq hsplit
  simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
  calc
    _ = ∑ n : ZMod q, ∑ y ∈ Y, ∑ z ∈ Y, phase y z * oscillation y z n := by
      refine Finset.sum_congr rfl fun n _ => ?_
      unfold twoFrequency
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [correlationCharStar, ← AddChar.map_add_eq_mul]
      dsimp only [phase, oscillation]
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    _ = ∑ y ∈ Y, ∑ n : ZMod q, ∑ z ∈ Y, phase y z * oscillation y z n := Finset.sum_comm
    _ = ∑ y ∈ Y, ∑ z ∈ Y, ∑ n : ZMod q, phase y z * oscillation y z n :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = (q : ℂ) * ∑ y ∈ Y, ZMod.stdAddChar ((s - u) * y) := by
      simp only [← Finset.mul_sum, horth, mul_ite, mul_zero]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [Finset.sum_ite_eq, ite_eq_left hy]
      dsimp only [phase]
      rw [sub_mul, mul_comm]
    _ = -(q : ℂ) := by rw [hnonzero, mul_neg_one]

/-- A uniform complete correlation bound for distinct nonzero rows and any twist. -/
theorem twoFrequency_twisted_correlation_bound {q : ℕ} [NeZero q] [Fact (Nat.Prime q)]
    (s u : ZMod q) (hs : s ≠ 0) (_hu : u ≠ 0) (hsu : s ≠ u) (t : ZMod q) :
    ‖∑ n : ZMod q, twoFrequency s n * star (twoFrequency u n) * ZMod.stdAddChar (t * n)‖ ≤
      (q : ℝ) * (2 * Real.sqrt (q : ℝ) + 1) := by
  by_cases ht : t = 0
  · subst t
    rw [twoFrequency_zero_twist_correlation s u hsu, norm_neg, Complex.norm_natCast]
    exact le_mul_of_one_le_right (Nat.cast_nonneg q) (by linarith [Real.sqrt_nonneg (q : ℝ)])
  · rw [twoFrequency_twisted_correlation s u t ht, norm_mul, Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
    calc
      _ ≤ ‖ZMod.stdAddChar (-(s + u) / t) * twoFrequency (s / t) (u / t)‖ + ‖(1 : ℂ)‖ :=
        norm_sub_le _ _
      _ = ‖twoFrequency (s / t) (u / t)‖ + 1 := by
        rw [norm_mul, norm_one, show ‖ZMod.stdAddChar (-(s + u) / t)‖ = 1 from
          Circle.norm_coe (ZMod.toCircle (-(s + u) / t)), one_mul]
      _ ≤ _ := add_le_add_left (twoFrequency_weil _ _ (Or.inl (div_ne_zero hs ht))) 1

end KloostermanProof

end

section

open Finset
open KloostermanProof KloostermanMoment KloostermanWindow

namespace KloostermanMoment

/-- All nonzero multipliers, arbitrary bounded weights, and every prime in the
subrange δ ≥ 1/5 of the frozen size conditions. -/
theorem raw_uniform_high_delta :
    ∃ C : ℝ, 0<C ∧ ∀ (δ : ℝ), (1/5:ℝ)≤δ →
      ∀ (p : ℕ) [NeZero p] [Fact p.Prime] (a : ZMod p) (M N : ℕ) (α β : ℕ → ℂ),
      a≠0 → (p:ℝ)^(1/4+δ)≤M → (p:ℝ)^(1/4+δ)≤N → M≤p → N≤p →
      (p:ℝ)^(3/4+δ)≤(M:ℝ)*N →
      (∀ m∈Icc 1 M, ‖α m‖≤1) → (∀ n∈Icc 1 N, ‖β n‖≤1) →
      ‖rawSum a M N α β‖≤ C*M*N*(p:ℝ)^(1/2-1/200:ℝ) := by
  obtain ⟨D,hD,htrace⟩ := uniform_four_step_trace
  let A := (256:ℝ)*8^4*D
  let C := max (A^(1/4:ℝ)) 2
  have hA : 0<A := by dsimp [A]; positivity
  have h2 : 2≤C := le_max_right _ _
  have hAc : A^(1/4:ℝ)≤C := le_max_left _ _
  refine ⟨C,by linarith,?_⟩
  intro δ hδ p _ _ a M N α β ha hMδ hNδ hMp hNp hprod hα hβ
  have hp2 : 2≤p := (Fact.out : p.Prime).two_le
  have hp1 : (1:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hcommon : (1:ℝ)≤(p:ℝ)^(1/4+δ) := Real.one_le_rpow hp1 (by linarith)
  have hM : 1≤M := by exact_mod_cast hcommon.trans hMδ
  have hN : 1≤N := by exact_mod_cast hcommon.trans hNδ
  by_cases hp : p=2
  · have hpow : (1:ℝ)≤(p:ℝ)^(1/2-1/200:ℝ) := Real.one_le_rpow hp1 (by norm_num)
    calc
      _ ≤ ((M:ℝ)*N)*p := raw_bound a M N α β hα hβ
      _ = 2*(M:ℝ)*N*1 := by rw [hp]; push_cast; ring
      _ ≤ _ := by gcongr
  by_cases hfull : N=p
  · subst N
    exact (raw_full_column_saving ha M δ hδ hMδ hMp α β hα hβ).trans (by gcongr)
  have hlt : N<p := lt_of_le_of_ne hNp hfull
  let L := smoothingLength p M
  let L' := smoothingLength p N
  let U := fourStepWindow p L
  let V := fourStepScaledWindow p L' a⁻¹
  let I := windowE p M
  let J := rawColumnWindow a N
  let w := fun i : ZMod p => α (posRep i)
  let z := fun j : ZMod p => β (posRep (a⁻¹*j))
  have hLp : 0<(L:ℝ) := by exact_mod_cast smoothingLength_pos p M
  have hL'p : 0<(L':ℝ) := by exact_mod_cast smoothingLength_pos p N
  let Z := D*(p:ℝ)^(99/50:ℝ)
  have hZ : 0≤Z := by dsimp [Z]; positivity
  have hT : KloostermanProof.fourStepWeightedDifferenceTrace U V ≤ (L:ℝ)^2*(L':ℝ)^2*Z :=
    (le_abs_self _).trans (htrace p hp δ M N a⁻¹ (inv_ne_zero ha) hδ hM hN hMp hNp hMδ hNδ hprod)
  have H := smoothing_remove_profiles I J U V w z (rawColumnWindow_zero_not_mem ha hlt)
    (fun _ hi => rawRowWeight_norm_le_one hMp hα hi)
    (fun _ hj => rawColumnWeight_norm_le_one ha hNp hβ hj)
    ((L:ℝ)/2) ((L':ℝ)/2) ((L:ℝ)^2*(L':ℝ)^2*Z)
    (by positivity) (by positivity) (by positivity)
    (fun _ hi => rawRowProfile_lower hM hi) (fun _ hj => rawColumnProfile_lower ha hN hj) hT
  have hci : I.card=M := card_windowE hMp
  have hcj : J.card=N := rawColumnWindow_card ha hNp
  have hraw : rawSum a M N α β = ∑ m∈I, ∑ n∈J, w m*z n*kernel m n :=
    rawSum_eq_dilated_windowE ha M N hMp hlt α β
  rw [←hraw,hci,hcj] at H
  have hsize := fourStep_smoothing_normalization p M N hM hN
  have hscale := smoothing_recover_primal_scale p M N L L' Z hLp hL'p hZ hsize
  have hpower : ‖rawSum a M N α β‖^4 ≤ A*((M:ℝ)*N)^4*(p:ℝ)^(99/50:ℝ) := by
    refine (H.trans hscale).trans_eq ?_
    dsimp only [A,Z]
    ring
  exact (fourStep_norm_saving p M N A (rawSum a M N α β) (by positivity) (by positivity)
    (by positivity) hA.le hpower).trans (by gcongr)

/-- The project's literal exponential convention, restricted only by the additional
lower bound 1/5 ≤ δ. -/
theorem frozen_fourth_high_delta :
    ∃ C : ℝ, 0<C ∧ ∀ (δ : ℝ), (1/5:ℝ)≤δ →
      ∀ (q : ℕ) [NeZero q] [Fact q.Prime] (a : ZMod q) (M N : ℕ) (α β : ℕ → ℂ),
      a≠0 → (q:ℝ)^(1/4+δ)≤M → (q:ℝ)^(1/4+δ)≤N → M≤q → N≤q →
      (q:ℝ)^(3/4+δ)≤(M:ℝ)*N →
      (∀ m∈Icc 1 M, ‖α m‖≤1) → (∀ n∈Icc 1 N, ‖β n‖≤1) →
      let Kl : ZMod q → ZMod q → ℂ := fun u v =>
        ∑ x ∈ univ.filter (fun x : ZMod q => x≠0),
          Complex.exp (((2*Real.pi*((u*x+v*x⁻¹).val:ℝ)/(q:ℝ):ℝ):ℂ)*Complex.I)
      ‖∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, α m*β n*Kl (a*(m:ZMod q)*(n:ZMod q)) 1‖ ≤
        C*M*N*(q:ℝ)^(1/2-1/200:ℝ) := by
  obtain ⟨C,hC,H⟩ := raw_uniform_high_delta
  refine ⟨C,hC,?_⟩
  intro δ hδ q _ _ a M N α β ha hM hN hMp hNp hprod hα hβ
  dsimp only
  simp_rw [← KloostermanProof.twoFrequency_eq_exp]
  exact H δ hδ q a M N α β ha hM hN hMp hNp hprod hα hβ

end KloostermanMoment

end

section

open Finset KloostermanWindow KloostermanProof

namespace KloostermanMoment

theorem rawSum_exchange {p : ℕ} [NeZero p] [Fact p.Prime]
    (a : ZMod p) (M N : ℕ) (α β : ℕ → ℂ) :
    rawSum a M N α β=rawSum a N M β α := by
  unfold rawSum
  rw [sum_comm]
  refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
  rw [mul_comm (α m) (β n),mul_right_comm a (m:ZMod p) (n:ZMod p)]

private theorem sharp_fourth_root (p D v A s : ℝ)
    (hp : 0≤p) (hD : 0≤D) (hv : 0≤v) (hA : 0≤A)
    (h : v^4 ≤ D*A^4*p^(2-s)) :
    v ≤ D^(1/4:ℝ)*A*p^(1/2-s/4) := by
  have hD4 : (D^(1/4:ℝ))^4 = D := by
    rw [←Real.rpow_mul_natCast hD]
    norm_num
  have hp4 : (p^(1/2-s/4))^4=p^(2-s) := by
    rw [←Real.rpow_mul_natCast hp]
    congr 1
    push_cast
    ring
  apply (pow_le_pow_iff_left₀ hv (by positivity) (by decide : (4:ℕ)≠0)).mp
  rw [mul_pow,mul_pow,hD4,hp4]
  exact h

/-- A rate for the signed four-step trace transfers to the ordered primal box
with the full frozen weight quantifiers. -/
theorem sharp_primal_of_trace {p : ℕ} [NeZero p] [Fact p.Prime]
    (a : ZMod p) (ha : a≠0) (M N : ℕ) (hM : 1≤M) (hN : 1≤N)
    (hMp : M≤p) (hNp : N<p) (α β : ℕ → ℂ)
    (hα : ∀ m∈Icc 1 M, ‖α m‖≤1) (hβ : ∀ n∈Icc 1 N, ‖β n‖≤1)
    (D s : ℝ) (hD : 0≤D)
    (htrace : let L := smoothingLength p M; let L' := smoothingLength p N
      |fourStepWeightedDifferenceTrace (fourStepWindow p L) (fourStepScaledWindow p L' a⁻¹)| ≤
        ((L:ℝ)^2*(L':ℝ)^2)*(D*(p:ℝ)^(2-s))) :
    ‖rawSum a M N α β‖ ≤ ((256:ℝ)*8^4*D)^(1/4:ℝ)*M*N*(p:ℝ)^(1/2-s/4) := by
  let L := smoothingLength p M
  let L' := smoothingLength p N
  let U := fourStepWindow p L
  let V := fourStepScaledWindow p L' a⁻¹
  let I := windowE p M
  let J := rawColumnWindow a N
  let w := fun i : ZMod p => α (posRep i)
  let z := fun j : ZMod p => β (posRep (a⁻¹*j))
  let Z := D*(p:ℝ)^(2-s)
  have hZ : 0≤Z := by dsimp [Z]; positivity
  have hLp : 0<(L:ℝ) := by exact_mod_cast smoothingLength_pos p M
  have hL'p : 0<(L':ℝ) := by exact_mod_cast smoothingLength_pos p N
  have hT : fourStepWeightedDifferenceTrace U V ≤ (L:ℝ)^2*(L':ℝ)^2*Z :=
    (le_abs_self _).trans htrace
  have H := smoothing_remove_profiles I J U V w z (rawColumnWindow_zero_not_mem ha hNp)
    (fun _ hi => rawRowWeight_norm_le_one hMp hα hi)
    (fun _ hj => rawColumnWeight_norm_le_one ha hNp.le hβ hj)
    ((L:ℝ)/2) ((L':ℝ)/2) ((L:ℝ)^2*(L':ℝ)^2*Z)
    (by positivity) (by positivity) (by positivity)
    (fun _ hi => rawRowProfile_lower hM hi) (fun _ hj => rawColumnProfile_lower ha hN hj) hT
  have hi : I.card=M := card_windowE hMp
  have hj : J.card=N := rawColumnWindow_card ha hNp.le
  have hr : rawSum a M N α β = ∑ m∈I, ∑ n∈J, w m*z n*kernel m n :=
    rawSum_eq_dilated_windowE ha M N hMp hNp α β
  rw [←hr,hi,hj] at H
  have hscale := smoothing_recover_primal_scale p M N L L' Z hLp hL'p hZ
    (fourStep_smoothing_normalization p M N hM hN)
  have hpow : ‖rawSum a M N α β‖^4 ≤ ((256:ℝ)*8^4*D)*((M:ℝ)*N)^4*(p:ℝ)^(2-s) :=
    (H.trans hscale).trans_eq (by dsimp only [Z];ring)
  simpa only [mul_assoc] using sharp_fourth_root p _ _ ((M:ℝ)*N) s
    (Nat.cast_nonneg _) (by positivity) (norm_nonneg _) (by positivity) hpow

/-- When the smaller ordered side equals the prime, the two sides are full. -/
theorem raw_both_full_sharp {p : ℕ} [NeZero p] [Fact p.Prime] (a : ZMod p) (ha : a≠0)
    (α β : ℕ → ℂ) (hα : ∀ m∈Icc 1 p, ‖α m‖≤1) (hβ : ∀ n∈Icc 1 p, ‖β n‖≤1)
    (s : ℝ) (hs : s≤2) :
    ‖rawSum a p p α β‖ ≤ 2*(p:ℝ)*p*(p:ℝ)^(1/2-s/4) := by
  have hp : (1:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hP := Real.one_le_rpow hp (show (0:ℝ)≤1/2-s/4 by linarith)
  have h := long_interval_bound a ha p p (Fact.out : p.Prime).one_le (Fact.out : p.Prime).one_le
    le_rfl le_rfl α β hα hβ
  have hr : Real.sqrt ((p:ℝ)*p)=p := Real.sqrt_mul_self (by positivity)
  rw [hr] at h
  change ‖rawSum a p p α β‖≤2*(p:ℝ)*p at h
  exact h.trans (le_mul_of_one_le_right (by positivity) hP)

end KloostermanMoment

end

section

namespace KloostermanMoment

open Finset KloostermanProof
open scoped Pointwise

private theorem fourStepSharp_rpow_div_le (P A a b : ℝ) (hP : 0 < P) (hA : 0 < A)
    (h : P^a ≤ A) :
    P^(a+b)/A ≤ P^b := by
  apply (div_le_iff₀ hA).mpr
  rw [Real.rpow_add hP, mul_comm (P^a)]
  exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hP.le _)

/-- Exact exponents for the two smoothing lengths when the first input window is longer. -/
theorem fourStep_sharp_smoothing_length_bounds (p M N : ℕ) (δ : ℝ)
    (hp : 0 < p) (hM : 0 < M) (hN : 0 < N) (hMp : M ≤ p) (hNp : N ≤ p) (hNM : N ≤ M)
    (hMδ : (p : ℝ)^(1/4+δ) ≤ (M : ℝ)) (hNδ : (p : ℝ)^(1/4+δ) ≤ (N : ℝ))
    (hMNδ : (p : ℝ)^(3/4+δ) ≤ (M : ℝ)*(N : ℝ)) :
    let L := smoothingLength p M
    let L' := smoothingLength p N
    (L : ℝ) ≤ 2*(p : ℝ)^(3/4-δ) ∧ (L' : ℝ) ≤ 2*(p : ℝ)^(3/4-δ) ∧
      (L : ℝ)*(L' : ℝ) ≤ 4*(p : ℝ)^(5/4-δ) ∧ (L : ℝ)^2 ≤ 4*(p : ℝ)^(5/4-δ) := by
  let P := (p : ℝ)
  let L := (smoothingLength p M : ℝ)
  let L' := (smoothingLength p N : ℝ)
  have hp0 : 0 < P := Nat.cast_pos.mpr hp
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hMdiv : P/(M : ℝ) ≤ P^(3/4-δ) := by
    simpa only [show (1/4:ℝ)+δ+(3/4-δ)=1 by ring, Real.rpow_one] using
      fourStepSharp_rpow_div_le P M (1/4+δ) (3/4-δ) hp0 hM0 hMδ
  have hNdiv : P/(N : ℝ) ≤ P^(3/4-δ) := by
    simpa only [show (1/4:ℝ)+δ+(3/4-δ)=1 by ring, Real.rpow_one] using
      fourStepSharp_rpow_div_le P N (1/4+δ) (3/4-δ) hp0 hN0 hNδ
  have hMNdiv : P^2/((M : ℝ)*(N : ℝ)) ≤ P^(5/4-δ) := by
    simpa only [show (3/4:ℝ)+δ+(5/4-δ)=2 by ring, Real.rpow_two] using
      fourStepSharp_rpow_div_le P ((M : ℝ)*(N : ℝ)) (3/4+δ) (5/4-δ)
        hp0 (mul_pos hM0 hN0) hMNδ
  have hMsquare : P^(3/4+δ) ≤ (M : ℝ)^2 := by
    rw [pow_two]
    exact hMNδ.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hNM) hM0.le)
  have hMMdiv : P^2/(M : ℝ)^2 ≤ P^(5/4-δ) := by
    simpa only [show (3/4:ℝ)+δ+(5/4-δ)=2 by ring, Real.rpow_two] using
      fourStepSharp_rpow_div_le P ((M : ℝ)^2) (3/4+δ) (5/4-δ) hp0 (sq_pos_of_pos hM0) hMsquare
  have hL : L ≤ 2*(P/(M : ℝ)) := smoothingLength_le_two_div p M hM hMp
  have hL' : L' ≤ 2*(P/(N : ℝ)) := smoothingLength_le_two_div p N hN hNp
  refine ⟨hL.trans (mul_le_mul_of_nonneg_left hMdiv (by norm_num)),
    hL'.trans (mul_le_mul_of_nonneg_left hNdiv (by norm_num)), ?_, ?_⟩
  · calc
      L*L' ≤ (2*(P/(M : ℝ)))*(2*(P/(N : ℝ))) :=
        mul_le_mul hL hL' (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (div_nonneg hp0.le hM0.le))
      _ = 4*(P^2/((M : ℝ)*(N : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hMNdiv (by norm_num)
  · calc
      L^2 ≤ (2*(P/(M : ℝ)))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hL 2
      _ = 4*(P^2/(M : ℝ)^2) := by rw [mul_pow, div_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hMMdiv (by norm_num)

/-- Bounds for the actual difference sets of the two smoothed windows. -/
theorem fourStep_sharp_window_sizes (p M N : ℕ) [Fact p.Prime] (δ : ℝ)
    (hM : 0 < M) (hN : 0 < N) (hMp : M ≤ p) (hNp : N ≤ p) (hNM : N ≤ M)
    (hMδ : (p : ℝ)^(1/4+δ) ≤ (M : ℝ)) (hNδ : (p : ℝ)^(1/4+δ) ≤ (N : ℝ))
    (hMNδ : (p : ℝ)^(3/4+δ) ≤ (M : ℝ)*(N : ℝ))
    (t : ZMod p) (ht : t ≠ 0) :
    let L := smoothingLength p M
    let L' := smoothingLength p N
    let U := fourStepWindow p L
    let V := fourStepScaledWindow p L' t
    let X := V-V
    let Y := U-U
    U.card = L ∧ V.card = L' ∧ U.Nonempty ∧ V.Nonempty ∧
      (X.card : ℝ) ≤ 4*(p : ℝ)^(3/4-δ) ∧ (Y.card : ℝ) ≤ 4*(p : ℝ)^(3/4-δ) ∧
      (X.card : ℝ)*(Y.card : ℝ) ≤ 16*(p : ℝ)^(5/4-δ) ∧
      (Y.card : ℝ)^2 ≤ 16*(p : ℝ)^(5/4-δ) := by
  let L := smoothingLength p M
  let L' := smoothingLength p N
  let U := fourStepWindow p L
  let V := fourStepScaledWindow p L' t
  let X := V-V
  let Y := U-U
  have hp := (Fact.out : p.Prime)
  have hU : U.card = L := fourStepWindow_card (smoothingLength_le_modulus p M hp.two_le hM)
  have hV : V.card = L' := fourStepScaledWindow_card (smoothingLength_le_modulus p N hp.two_le hN) ht
  have hx : (X.card : ℝ) ≤ 2*(L' : ℝ) := by exact_mod_cast fourStepScaledWindow_diff_card_le p L' t
  have hy : (Y.card : ℝ) ≤ 2*(L : ℝ) := by exact_mod_cast fourStepWindow_diff_card_le p L
  obtain ⟨hL,hL',hLL',hLL⟩ :=
    fourStep_sharp_smoothing_length_bounds p M N δ hp.pos hM hN hMp hNp hNM hMδ hNδ hMNδ
  refine ⟨hU,hV,card_pos.mp (hU.symm ▸ smoothingLength_pos p M),
    card_pos.mp (hV.symm ▸ smoothingLength_pos p N), ?_, ?_, ?_, ?_⟩
  · exact hx.trans ((mul_le_mul_of_nonneg_left hL' (by norm_num)).trans_eq (by ring))
  · exact hy.trans ((mul_le_mul_of_nonneg_left hL (by norm_num)).trans_eq (by ring))
  · calc
      _ ≤ (2*(L' : ℝ))*(2*(L : ℝ)) :=
        mul_le_mul hx hy (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      _ = 4*((L : ℝ)*L') := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hLL' (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)
  · calc
      _ ≤ (2*(L : ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hy 2
      _ = 4*(L : ℝ)^2 := by rw [mul_pow]; norm_num
      _ ≤ _ := (mul_le_mul_of_nonneg_left hLL (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)

/-- The divisor loss for the actual product of smoothing lengths. -/
private theorem fourStep_sharp_fibre_budget (P L L' D δ ε K : ℝ)
    (hP : 1 ≤ P) (hD : 0 ≤ D) (hδ : δ ≤ 1/4)
    (hLL' : L*L' ≤ 4*P^(5/4-δ)) (hK : K ≤ D*P^ε*(1+L*L'/P)) :
    K ≤ (5*D)*P^(1/4-δ+ε) := by
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hdiv : L*L'/P ≤ 4*P^(1/4-δ) := by
    apply (div_le_iff₀ hP0).mpr
    calc
      _ ≤ 4*P^(5/4-δ) := hLL'
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_add_one hP0.ne']
        congr 1
        ring
  have h1 : (1 : ℝ) ≤ P^(1/4-δ) := Real.one_le_rpow hP (sub_nonneg.mpr hδ)
  have hfactor : 1+L*L'/P ≤ 5*P^(1/4-δ) := by linarith only [hdiv,h1]
  calc
    _ ≤ D*P^ε*(1+L*L'/P) := hK
    _ ≤ D*P^ε*(5*P^(1/4-δ)) :=
      mul_le_mul_of_nonneg_left hfactor (mul_nonneg hD (Real.rpow_nonneg hP0.le _))
    _ = (5*D)*(P^(1/4-δ)*P^ε) := by ring
    _ = _ := by rw [← Real.rpow_add hP0]

/-- One uniform constant for the actual ordered, smoothed difference-window sizes
and both nonzero product fibers in the sharp range. -/
theorem fourStep_sharp_windows (δ : ℝ) (hδ : (11/60 : ℝ) < δ) (hδmax : δ ≤ 1/4) :
    ∃ c : ℝ, 16 ≤ c ∧ ∀ (p M N : ℕ) [Fact p.Prime],
      0 < M → 0 < N → M ≤ p → N ≤ p → N ≤ M →
      (p : ℝ)^(1/4+δ) ≤ (M : ℝ) → (p : ℝ)^(1/4+δ) ≤ (N : ℝ) →
      (p : ℝ)^(3/4+δ) ≤ (M : ℝ)*(N : ℝ) →
      ∀ (t : ZMod p), t ≠ 0 →
      let L := smoothingLength p M
      let L' := smoothingLength p N
      let U := fourStepWindow p L
      let V := fourStepScaledWindow p L' t
      let X := V-V
      let Y := U-U
      U.card = L ∧ V.card = L' ∧ U.Nonempty ∧ V.Nonempty ∧
      (X.card : ℝ) ≤ 4*(p : ℝ)^(3/4-δ) ∧ (Y.card : ℝ) ≤ 4*(p : ℝ)^(3/4-δ) ∧
      (X.card : ℝ)*(Y.card : ℝ) ≤ 16*(p : ℝ)^(5/4-δ) ∧
      (Y.card : ℝ)^2 ≤ 16*(p : ℝ)^(5/4-δ) ∧
      ∃ K : ℕ, 1 ≤ K ∧ (K : ℝ) ≤ c*(p : ℝ)^(1/4-δ+(δ-11/60)/2) ∧
        ∀ k : ZMod p, k ≠ 0 →
          (threeStepProductFiber X Y k).card ≤ K ∧ (fourStepMiddleProductFiber X Y k).card ≤ K := by
  let ε := (δ-11/60)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr hδ)
  obtain ⟨D,hD,hfibres⟩ := fourStepSmoothing_product_fibres ε hε
  let c := max 16 (5*D)
  refine ⟨c, le_max_left _ _, ?_⟩
  intro p M N _ hM hN hMp hNp hNM hMδ hNδ hMNδ t ht
  have hp := (Fact.out : p.Prime)
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  obtain ⟨hCU,hCV,hU,hV,hX,hY,hXY,hYY⟩ :=
    fourStep_sharp_window_sizes p M N δ hM hN hMp hNp hNM hMδ hNδ hMNδ t ht
  obtain ⟨_,_,hLL',_⟩ :=
    fourStep_sharp_smoothing_length_bounds p M N δ hp.pos hM hN hMp hNp hNM hMδ hNδ hMNδ
  obtain ⟨K,hK₁,hKpow,hK⟩ := hfibres p M N hM hN t ht
  refine ⟨hCU,hCV,hU,hV,hX,hY,hXY,hYY,K,hK₁,?_,?_⟩
  · exact (fourStep_sharp_fibre_budget _ _ _ D δ ε K hp1 hD.le hδmax hLL' hKpow).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · intro k hk
    exact ⟨(hK k hk).2, (hK k hk).1⟩

end KloostermanMoment

end

section

namespace KloostermanMoment

private theorem sharp_rpow_nat (p a : ℝ) (hp : 0 ≤ p) (n : ℕ) :
    (p ^ a) ^ n = p ^ (a * (n : ℝ)) := by
  rw [Real.rpow_mul hp, Real.rpow_natCast]

noncomputable def fourStepSharpConstant (c : ℝ) : ℝ :=
  1 + (2052 * (c ^ 7 + c ^ 8)) ^ (1 / 4 : ℝ) + 2 * c ^ 2 + 3 * c

theorem fourStepSharpConstant_pos (c : ℝ) (hc : 0 ≤ c) : 0 < fourStepSharpConstant c := by
  unfold fourStepSharpConstant
  positivity

/-- The four-step error budget at every `δ > 11/60`. The extra bound on `Y²`
controls the second term of the regular fourth moment. -/
theorem fourStep_sharp_rate_budget (p c X Y K R δ : ℝ)
    (hp : 1 ≤ p) (hc : 4 ≤ c) (hδ : δ ≤ 1 / 4) (hlo : 11 / 60 < δ)
    (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hK0 : 0 ≤ K) (hR0 : 0 ≤ R)
    (hX : X ≤ c * p ^ (3 / 4 - δ)) (hY : Y ≤ c * p ^ (3 / 4 - δ))
    (hXY : X * Y ≤ c * p ^ (5 / 4 - δ)) (hYY : Y ^ 2 ≤ c * p ^ (5 / 4 - δ))
    (hK : K ≤ c * p ^ (1 / 4 - δ + (δ - 11 / 60) / 2))
    (hR : R ^ 4 ≤ 2052 * K * (X ^ 2 * Y) ^ 3 * (p ^ 2 * Y ^ 2 + p * Y ^ 4)) :
    R + (X ^ 2 + X * Y) * Y + p * (X + Y + K) ≤
      fourStepSharpConstant c * p ^ (2 - (δ - 11 / 60)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hc0 : 0 ≤ c := by linarith
  let s := δ - 11 / 60
  let a := 3 / 4 - δ
  let b := 5 / 4 - δ
  let k := 1 / 4 - δ + s / 2
  let r := 2 - s
  let L := X * Y
  have hL0 : 0 ≤ L := mul_nonneg hX0 hY0
  have has : s ≤ 1 / 15 := by
    dsimp only [s]
    linarith
  have hYhalf : Y ≤ c * p ^ (b / 2) := by
    apply (pow_le_pow_iff_left₀ hY0 (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
    calc
      Y ^ 2 ≤ c * p ^ b := hYY
      _ ≤ c ^ 2 * p ^ b :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (c - 1)]) (by positivity)
      _ = (c * p ^ (b / 2)) ^ 2 := by
        rw [mul_pow, sharp_rpow_nat p (b / 2) hp0.le 2]
        have he : b / 2 * ((2 : ℕ) : ℝ) = b := by push_cast; ring
        rw [he]
  have hterm₁ : K * (L ^ 5 * X * p ^ 2) ≤ c ^ 7 * p ^ (4 * r) := by
    have hu : L ^ 5 * X * p ^ 2 ≤ (c * p ^ b) ^ 5 * (c * p ^ a) * p ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ hL0 hXY 5) hX hX0 (by positivity)) (sq_nonneg _)
    calc
      _ ≤ K * ((c * p ^ b) ^ 5 * (c * p ^ a) * p ^ 2) := mul_le_mul_of_nonneg_left hu hK0
      _ ≤ (c * p ^ k) * ((c * p ^ b) ^ 5 * (c * p ^ a) * p ^ 2) :=
        mul_le_mul_of_nonneg_right hK (by positivity)
      _ = c ^ 7 * (p ^ k * p ^ (b * (5 : ℕ)) * p ^ a * p ^ 2) := by
        rw [mul_pow, sharp_rpow_nat p b hp0.le 5]
        ring
      _ = c ^ 7 * p ^ (k + b * (5 : ℕ) + a + 2) := by
        rw [← Real.rpow_natCast p 2, ← Real.rpow_add hp0, ← Real.rpow_add hp0, ← Real.rpow_add hp0]
        norm_num
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc0 _)
        apply Real.rpow_le_rpow_of_exponent_le hp
        dsimp only [a, b, k, r, s]
        push_cast
        linarith
  have hterm₂ : K * (L ^ 6 * Y * p) ≤ c ^ 8 * p ^ (4 * r) := by
    have hu : L ^ 6 * Y * p ≤ (c * p ^ b) ^ 6 * (c * p ^ (b / 2)) * p :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ hL0 hXY 6) hYhalf hY0 (by positivity)) hp0.le
    calc
      _ ≤ K * ((c * p ^ b) ^ 6 * (c * p ^ (b / 2)) * p) := mul_le_mul_of_nonneg_left hu hK0
      _ ≤ (c * p ^ k) * ((c * p ^ b) ^ 6 * (c * p ^ (b / 2)) * p) :=
        mul_le_mul_of_nonneg_right hK (by positivity)
      _ = c ^ 8 * (p ^ k * p ^ (b * (6 : ℕ)) * p ^ (b / 2) * p ^ (1 : ℝ)) := by
        rw [mul_pow, sharp_rpow_nat p b hp0.le 6, Real.rpow_one]
        ring
      _ = c ^ 8 * p ^ (k + b * (6 : ℕ) + b / 2 + 1) := by
        rw [← Real.rpow_add hp0, ← Real.rpow_add hp0, ← Real.rpow_add hp0]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc0 _)
        apply Real.rpow_le_rpow_of_exponent_le hp
        dsimp only [b, k, r, s]
        push_cast
        linarith
  let C := 2052 * (c ^ 7 + c ^ 8)
  have hR4 : R ^ 4 ≤ C * p ^ (4 * r) := by
    calc
      _ ≤ 2052 * K * (X ^ 2 * Y) ^ 3 * (p ^ 2 * Y ^ 2 + p * Y ^ 4) := hR
      _ = 2052 * (K * (L ^ 5 * X * p ^ 2) + K * (L ^ 6 * Y * p)) := by dsimp [L]; ring
      _ ≤ 2052 * (c ^ 7 * p ^ (4 * r) + c ^ 8 * p ^ (4 * r)) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm₁ hterm₂) (by norm_num)
      _ = _ := by dsimp [C]; ring
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  have hRoot : R ≤ C ^ (1 / 4 : ℝ) * p ^ r := by
    have hC4 : (C ^ (1 / 4 : ℝ)) ^ 4 = C := by
      rw [sharp_rpow_nat C (1 / 4 : ℝ) hC0 4]
      norm_num
    have hp4 : (p ^ r) ^ 4 = p ^ (4 * r) := by
      rw [sharp_rpow_nat p r hp0.le 4, Nat.cast_ofNat, mul_comm r (4 : ℝ)]
    apply (pow_le_pow_iff_left₀ hR0 (by positivity) (by decide : (4 : ℕ) ≠ 0)).mp
    rw [mul_pow, hC4, hp4]
    exact hR4
  have hsum : X + Y ≤ (2 * c) * p ^ a := by linarith
  have hquad : (X ^ 2 + X * Y) * Y ≤ (2 * c ^ 2) * p ^ r := by
    calc
      _ = L * (X + Y) := by dsimp [L]; ring
      _ ≤ (c * p ^ b) * ((2 * c) * p ^ a) :=
        mul_le_mul hXY hsum (add_nonneg hX0 hY0) (by positivity)
      _ = (2 * c ^ 2) * p ^ (b + a) := by rw [Real.rpow_add hp0]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le hp
        dsimp only [a, b, r, s]
        linarith
  have hKa : K ≤ c * p ^ a := by
    refine hK.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp ?_) hc0)
    dsimp only [k, a]
    linarith
  have hlinear : p * (X + Y + K) ≤ (3 * c) * p ^ r := by
    calc
      _ ≤ p * ((3 * c) * p ^ a) := mul_le_mul_of_nonneg_left (by linarith) hp0.le
      _ = (3 * c) * p ^ (1 + a) := by rw [Real.rpow_add hp0, Real.rpow_one]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le hp
        dsimp only [a, r, s]
        linarith
  calc
    _ ≤ C ^ (1 / 4 : ℝ) * p ^ r + (2 * c ^ 2) * p ^ r + (3 * c) * p ^ r := by
      exact add_le_add (add_le_add hRoot hquad) hlinear
    _ = (C ^ (1 / 4 : ℝ) + 2 * c ^ 2 + 3 * c) * p ^ r := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      dsimp only [fourStepSharpConstant, C]
      linarith

end KloostermanMoment

end

section

open Finset KloostermanWindow KloostermanProof
open scoped Pointwise

namespace KloostermanMoment

private theorem sharp_uniform_trace (δ : ℝ) (hlo : 11/60<δ) (hhi : δ≤1/4) :
    ∃ D : ℝ, 0<D ∧ ∀ (p : ℕ) [NeZero p] [Fact p.Prime], p≠2 →
      ∀ (M N : ℕ), 1≤M → 1≤N → M≤p → N≤p → N≤M →
      (p:ℝ)^(1/4+δ)≤M → (p:ℝ)^(1/4+δ)≤N → (p:ℝ)^(3/4+δ)≤(M:ℝ)*N →
      ∀ t : ZMod p, t≠0 →
      let L := smoothingLength p M
      let L' := smoothingLength p N
      let U := fourStepWindow p L
      let V := fourStepScaledWindow p L' t
      |fourStepWeightedDifferenceTrace U V| ≤ ((L:ℝ)^2*(L':ℝ)^2)*(D*(p:ℝ)^(2-(δ-11/60))) := by
  obtain ⟨c,hc,hw⟩ := fourStep_sharp_windows δ hlo hhi
  let D := max (fourStepSharpConstant c) 1
  have hD : 0<D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨D,hD,?_⟩
  intro p _ _ hp M N hM hN hMp hNp hNM hMs hNs hMN t ht
  let L := smoothingLength p M
  let L' := smoothingLength p N
  let U := fourStepWindow p L
  let V := fourStepScaledWindow p L' t
  let X : ℝ := (V-V).card
  let Y : ℝ := (U-U).card
  obtain ⟨hCU,hCV,hU,hV,hX,hY,hXY,hYY,K,_,hKpow,hK⟩ :=
    hw p M N hM hN hMp hNp hNM hMs hNs hMN t ht
  obtain ⟨R,hR0,hR,hW⟩ := fourStepWeightedDifferenceTrace_abs_le hp U V hU hV K K
    (fun k hk => (hK k hk).1) (fun k hk => (hK k hk).2)
  have hp1 : (1:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hc4 : (4:ℝ)≤c := by linarith only [hc]
  have hR' : R^4≤2052*(K:ℝ)*(X^2*Y)^3*((p:ℝ)^2*Y^2+(p:ℝ)*Y^4) := by
    convert hR using 1
    ring
  have hr := fourStep_sharp_rate_budget (p:ℝ) c X Y (K:ℝ) R δ hp1 hc4 hhi hlo
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hR0
    (hX.trans (mul_le_mul_of_nonneg_right hc4 (by positivity)))
    (hY.trans (mul_le_mul_of_nonneg_right hc4 (by positivity)))
    (hXY.trans (mul_le_mul_of_nonneg_right hc (by positivity)))
    (hYY.trans (mul_le_mul_of_nonneg_right hc (by positivity))) hKpow hR'
  have hr' := hr.trans (mul_le_mul_of_nonneg_right (le_max_left (fourStepSharpConstant c) 1)
    (by positivity))
  have hz := hW.trans (mul_le_mul_of_nonneg_left hr' (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hcu' : U.card=L := hCU
  have hcv' : V.card=L' := hCV
  rw [hcu',hcv'] at hz
  exact hz

theorem raw_uniform_sharp_delta (δ : ℝ) (hlo : 11/60<δ) (hhi : δ≤1/4) :
    ∃ C : ℝ, 0<C ∧ ∀ (p : ℕ) [NeZero p] [Fact p.Prime] (a : ZMod p) (M N : ℕ)
      (α β : ℕ → ℂ), a≠0 → (p:ℝ)^(1/4+δ)≤M → (p:ℝ)^(1/4+δ)≤N → M≤p → N≤p →
      (p:ℝ)^(3/4+δ)≤(M:ℝ)*N → (∀ m∈Icc 1 M, ‖α m‖≤1) → (∀ n∈Icc 1 N, ‖β n‖≤1) →
      ‖rawSum a M N α β‖≤C*M*N*(p:ℝ)^(1/2-(δ-11/60)/4) := by
  obtain ⟨D,hD,HT⟩ := sharp_uniform_trace δ hlo hhi
  let A := ((256:ℝ)*8^4*D)^(1/4:ℝ)
  let C := max A 2
  have h2 : 2≤C := le_max_right _ _
  have hA : A≤C := le_max_left _ _
  refine ⟨C,by linarith,?_⟩
  intro p _ _ a M N α β ha hMs hNs hMp hNp hMN hα hβ
  have hp1 : (1:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hone : (1:ℝ)≤(p:ℝ)^(1/4+δ) := Real.one_le_rpow hp1 (by linarith)
  have hM : 1≤M := by exact_mod_cast hone.trans hMs
  have hN : 1≤N := by exact_mod_cast hone.trans hNs
  by_cases hp : p=2
  · have hpow : (1:ℝ)≤(p:ℝ)^(1/2-(δ-11/60)/4) := Real.one_le_rpow hp1 (by linarith)
    calc
      _ ≤ ((M:ℝ)*N)*p := raw_bound a M N α β hα hβ
      _ = 2*(M:ℝ)*N*1 := by rw [hp]; push_cast; ring
      _ ≤ _ := by gcongr
  have ordered (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hmp : m ≤ p) (hnp : n ≤ p) (hnm : n ≤ m)
      (hms : (p:ℝ)^(1/4+δ) ≤ m) (hns : (p:ℝ)^(1/4+δ) ≤ n)
      (hprod : (p:ℝ)^(3/4+δ)≤(m:ℝ)*n) (w z : ℕ → ℂ)
      (hw : ∀ i∈Icc 1 m, ‖w i‖≤1) (hz : ∀ j∈Icc 1 n, ‖z j‖≤1) :
      ‖rawSum a m n w z‖≤C*m*n*(p:ℝ)^(1/2-(δ-11/60)/4) := by
    by_cases hnfull : n=p
    · have hmfull : m=p := le_antisymm hmp (hnfull ▸ hnm)
      subst m
      subst n
      exact (raw_both_full_sharp a ha w z hw hz (δ-11/60) (by linarith)).trans (by gcongr)
    have htr := HT p hp m n hm hn hmp hnp hnm hms hns hprod a⁻¹ (inv_ne_zero ha)
    exact (sharp_primal_of_trace a ha m n hm hn hmp (lt_of_le_of_ne hnp hnfull) w z
      hw hz D (δ-11/60) hD.le htr).trans (by gcongr)
  rcases le_total N M with ho|ho
  · exact ordered M N hM hN hMp hNp ho hMs hNs hMN α β hα hβ
  · rw [rawSum_exchange]
    have hprod : (p:ℝ)^(3/4+δ)≤(N:ℝ)*M := by rwa [mul_comm (N:ℝ) M]
    simpa only [mul_right_comm C (N:ℝ) (M:ℝ)] using
      ordered N M hN hM hNp hMp ho hNs hMs hprod β α hβ hα

/-- The exact frozen character convention for each δ strictly above 11/60. -/
theorem frozen_fourth_sharp_delta (δ : ℝ) (hlo : 11/60<δ) (hhi : δ≤1/4) :
    ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q] [Fact q.Prime] (a : ZMod q) (M N : ℕ)
      (α β : ℕ → ℂ), a≠0 → (q:ℝ)^(1/4+δ)≤M → (q:ℝ)^(1/4+δ)≤N → M≤q → N≤q →
      (q:ℝ)^(3/4+δ)≤(M:ℝ)*N → (∀ m∈Icc 1 M, ‖α m‖≤1) → (∀ n∈Icc 1 N, ‖β n‖≤1) →
      let Kl : ZMod q → ZMod q → ℂ := fun u v =>
        ∑ x∈univ.filter (fun x : ZMod q => x≠0),
          Complex.exp (((2*Real.pi*((u*x+v*x⁻¹).val:ℝ)/(q:ℝ):ℝ):ℂ)*Complex.I)
      ‖∑ m∈Icc 1 M, ∑ n∈Icc 1 N, α m*β n*Kl (a*(m:ZMod q)*(n:ZMod q)) 1‖ ≤
        C*M*N*(q:ℝ)^(1/2-(δ-11/60)/4) := by
  obtain ⟨C,hC,H⟩ := raw_uniform_sharp_delta δ hlo hhi
  refine ⟨C,hC,?_⟩
  intro q _ _ a M N α β ha hMs hNs hMp hNp hprod hα hβ
  dsimp only
  simp_rw [←KloostermanProof.twoFrequency_eq_exp]
  exact H q a M N α β ha hMs hNs hMp hNp hprod hα hβ

end KloostermanMoment

end

section

open scoped BigOperators

namespace KloostermanProof

private theorem exp_eq_stdAddChar {q : ℕ} [NeZero q] (r : ZMod q) :
    Complex.exp ((((2 * Real.pi * ((r.val : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) *
      Complex.I) = ZMod.stdAddChar r := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  congr 1
  push_cast
  ring

private theorem sum_stdAddChar_mul {q : ℕ} [NeZero q] (b : ZMod q) :
    (∑ x : ZMod q, ZMod.stdAddChar (x * b)) = if b = 0 then (q : ℂ) else 0 := by
  simpa only [ZMod.card, Nat.cast_ite, Nat.cast_zero] using
    AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar q)

theorem collapsePart :
    (by
      classical
      exact ∀ (q : ℕ) [NeZero q] [Fact (Nat.Prime q)] (a u h₁ h₂ h₃ : ZMod q),
        a ≠ 0 → u ≠ 0 →
        let Kl : ZMod q → ZMod q → ℂ := fun m n =>
          Finset.sum (Finset.univ.filter (fun x : ZMod q => x ≠ 0)) (fun x =>
            Complex.exp ((((2 * Real.pi * (((m * x + n * x⁻¹).val : ℕ) : ℝ) /
              (q : ℝ)) : ℝ) : ℂ) * Complex.I))
        Finset.sum Finset.univ (fun r₁ : ZMod q =>
          Finset.sum Finset.univ (fun r₂ : ZMod q =>
            Finset.sum Finset.univ (fun r₃ : ZMod q =>
              Complex.exp ((((2 * Real.pi *
                (((a * u * r₁ * r₂ * r₃ + h₁ * r₁ + h₂ * r₂ + h₃ * r₃).val : ℕ) : ℝ) /
                (q : ℝ)) : ℝ) : ℂ) * Complex.I)))) =
          (q : ℂ) * Kl h₁ (-(a * u)⁻¹ * h₂ * h₃) +
            (if h₂ = 0 ∧ h₃ = 0 then (q : ℂ) ^ 2 else 0)) := by
  classical
  intro q _ _ a u h₁ h₂ h₃ ha hu
  dsimp only
  simp_rw [exp_eq_stdAddChar]
  have hinner (r₁ r₂ : ZMod q) :
      (∑ r₃ : ZMod q, ZMod.stdAddChar (a * u * r₁ * r₂ * r₃ + h₁ * r₁ +
        h₂ * r₂ + h₃ * r₃)) =
      ZMod.stdAddChar (h₁ * r₁ + h₂ * r₂) *
        (if a * u * r₁ * r₂ + h₃ = 0 then (q : ℂ) else 0) := by
    have hterm (r₃ : ZMod q) :
        a * u * r₁ * r₂ * r₃ + h₁ * r₁ + h₂ * r₂ + h₃ * r₃ =
          (h₁ * r₁ + h₂ * r₂) + r₃ * (a * u * r₁ * r₂ + h₃) := by ring
    simp_rw [hterm, ZMod.stdAddChar.map_add_eq_mul (h₁ * r₁ + h₂ * r₂)]
    rw [← Finset.mul_sum, sum_stdAddChar_mul]
  simp_rw [hinner]
  let g (r₁ : ZMod q) : ℂ :=
    ∑ r₂ : ZMod q, ZMod.stdAddChar (h₁ * r₁ + h₂ * r₂) *
      (if a * u * r₁ * r₂ + h₃ = 0 then (q : ℂ) else 0)
  change (∑ r₁ : ZMod q, g r₁) = _
  have gzero : g 0 = if h₂ = 0 ∧ h₃ = 0 then (q : ℂ) ^ 2 else 0 := by
    by_cases h₃zero : h₃ = 0
    · simp only [g, mul_zero, zero_mul, zero_add, h₃zero, ite_true, and_true]
      simp_rw [mul_comm h₂]
      rw [← Finset.sum_mul, sum_stdAddChar_mul]
      split_ifs <;> ring
    · simp [g, h₃zero]
  have gnonzero (r₁ : ZMod q) (hr₁ : r₁ ≠ 0) :
      g r₁ = (q : ℂ) * ZMod.stdAddChar (h₁ * r₁ + (-(a * u)⁻¹ * h₂ * h₃) * r₁⁻¹) := by
    let b : ZMod q := (a * u * r₁)⁻¹ * (-h₃)
    have hcoeff : a * u * r₁ ≠ 0 := mul_ne_zero (mul_ne_zero ha hu) hr₁
    have hb : (a * u * r₁) * b = -h₃ := mul_inv_cancel_left₀ hcoeff _
    have hcond (r₂ : ZMod q) : a * u * r₁ * r₂ + h₃ = 0 ↔ r₂ = b := by
      rw [add_eq_zero_iff_eq_neg, ← hb]
      exact mul_right_inj' hcoeff
    have hrewrite : h₂ * b = (-(a * u)⁻¹ * h₂ * h₃) * r₁⁻¹ := by
      dsimp [b]
      rw [mul_inv_rev]
      ring
    calc
      g r₁ = ZMod.stdAddChar (h₁ * r₁ + h₂ * b) * (q : ℂ) := by
        simp only [g, hcond, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      _ = _ := by rw [hrewrite, mul_comm]
  have hsplit :
      (∑ r₁ : ZMod q, g r₁) = (∑ r₁ ∈ Finset.univ.erase 0, g r₁) + g 0 :=
    (Finset.sum_erase_add Finset.univ g (Finset.mem_univ 0)).symm
  have hfilter :
      Finset.univ.erase (0 : ZMod q) = Finset.univ.filter (fun x : ZMod q => x ≠ 0) := by
    ext x
    simp
  rw [hsplit, gzero, hfilter, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro r₁ hr₁
  exact gnonzero r₁ (Finset.mem_filter.mp hr₁).2

end KloostermanProof

end
