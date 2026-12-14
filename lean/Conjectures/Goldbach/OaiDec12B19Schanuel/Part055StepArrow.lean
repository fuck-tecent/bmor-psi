import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part024RectField
import Mathlib.NumberTheory.Padics.RingHoms
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part039Decoding
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part052Basic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part053NormalRegister

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Register.MatrixAction
section

/-!
# Exact matrix actions on complex digit labels

Act on columns, on the left. For the wire map given by M,
reduce to our band `b` bits; the induced label map is therefore
`act Mᵀ` after reduction (pullback).
For invertible M this gives a forward label permutation via
inverse transpose, called `dual`.

Use `iAct b`, `pAct b` over ℤ and ℤ_[2], similarly
`iDual b`, `pDual b`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ComplexDigits

open Matrix Groups

variable {b : ℕ} {ι κ ρ : Type}

section

variable [Fintype κ]

/-- Act on label columns. -/
def act (M : Matrix ι κ (Bits b)) : ComplexDigits b κ →+ ComplexDigits b ι where
  toFun x i := (M.mulVec (fun k => (x k).1) i, M.mulVec (fun k => (x k).2) i)
  map_zero' := by ext <;> exact congrFun (mulVec_zero M) _
  map_add' _ _ := by ext <;> exact congrFun (mulVec_add M _ _) _

lemma act_fst (M : Matrix ι κ (Bits b)) (x : ComplexDigits b κ) (i : ι) :
    (act M x i).1 = (M *ᵥ (fun k => (x k).1)) i := rfl

lemma act_snd (M : Matrix ι κ (Bits b)) (x : ComplexDigits b κ) (i : ι) :
    (act M x i).2 = (M *ᵥ (fun k => (x k).2)) i := rfl

lemma act_apply (M : Matrix ι κ (Bits b)) (x : ComplexDigits b κ) (i : ι) :
    act M x i = ∑ k, M i k • x k := by
  ext
  · rw [act_fst, Prod.fst_sum]; rfl
  · rw [act_snd, Prod.snd_sum]; rfl

lemma act_mul [Fintype ρ] (M : Matrix ι κ (Bits b)) (N : Matrix κ ρ (Bits b)) (x : ComplexDigits b ρ) :
    act (M*N) x = act M (act N x) := by
  ext <;> simp [act_fst, act_snd, mulVec_mulVec]

lemma act_add (M N : Matrix ι κ (Bits b)) (x : ComplexDigits b κ) :
    act (M + N) x = act M x + act N x := by
  ext <;> simp [act_fst, act_snd, add_mulVec]

lemma act_neg (M : Matrix ι κ (Bits b)) (x : ComplexDigits b κ) :
    act (-M) x = -act M x := by
  ext <;> simp [act_fst, act_snd, neg_mulVec]

lemma act_zero (x : ComplexDigits b κ) : act (0 : Matrix ι κ _) x = 0 := by
  ext <;> simp [act_fst, act_snd]

variable [DecidableEq κ]

lemma act_one (x : ComplexDigits b κ) : act (1 : Matrix κ κ _) x = x := by
  ext <;> simp [act_fst, act_snd]

def perm : GL κ (Bits b) →* Equiv.Perm (ComplexDigits b κ) where
  toFun M :=
    { toFun := act M.val
      invFun := act M⁻¹.val
      left_inv x := by simp [← act_mul, act_one]
      right_inv x := by simp [← act_mul, act_one] }
  map_one' := Equiv.ext act_one
  map_mul' M N := Equiv.ext (act_mul M.val N.val)

def dual : GL κ (Bits b) →* Equiv.Perm (ComplexDigits b κ) :=
  perm.comp glDual

lemma perm_apply (M : GL κ (Bits b)) (x : ComplexDigits b κ) :
    perm M x = act M.val x := rfl

lemma dual_apply (M : GL κ (Bits b)) (x : ComplexDigits b κ) :
    dual M x = act M⁻¹.valᵀ x := rfl

lemma dual_inv_apply (M : GL κ (Bits b)) (x : ComplexDigits b κ) :
    (dual M)⁻¹ x = act M.valᵀ x := rfl

end

section

variable (b) [Fintype κ]

def iAct (M : Matrix ι κ ℤ) : ComplexDigits b κ →+ ComplexDigits b ι :=
  act (M.map (Int.castRingHom _))

variable {b}

lemma iAct_mul [Fintype ρ] (M : Matrix ι κ ℤ) (N : Matrix κ ρ ℤ) (x : ComplexDigits b ρ) :
    iAct b (M*N) x = iAct b M (iAct b N x) := by
  unfold iAct
  rw [Matrix.map_mul, act_mul]

lemma iAct_add (M N : Matrix ι κ ℤ) (x : ComplexDigits b κ) :
    iAct b (M + N) x = iAct b M x + iAct b N x := by
  unfold iAct
  rw [Matrix.map_add, act_add]
  simp

lemma iAct_neg (M : Matrix ι κ ℤ) (x : ComplexDigits b κ) :
    iAct b (-M) x = -iAct b M x := by
  unfold iAct
  rw [Matrix.map_neg, act_neg]
  simp

lemma iAct_zero (x : ComplexDigits b κ) : iAct b (0 : Matrix ι κ _) x = 0 := by
  unfold iAct
  rw [Matrix.map_zero, act_zero]
  simp

variable [DecidableEq κ]

lemma iAct_one (x : ComplexDigits b κ) : iAct b (1 : Matrix κ κ _) x = x := by
  unfold iAct
  rw [Matrix.map_one, act_one] <;> simp

variable (b)

def iPerm : GL κ ℤ →* Equiv.Perm (ComplexDigits b κ) :=
  perm.comp (GeneralLinearGroup.map (Int.castRingHom _))

def iDual : GL κ ℤ →* Equiv.Perm (ComplexDigits b κ) :=
  dual.comp (GeneralLinearGroup.map (Int.castRingHom _))

variable {b}

lemma iPerm_apply (M : GL κ ℤ) (x : ComplexDigits b κ) :
    iPerm b M x = iAct b M.val x := rfl

lemma iDual_apply (M : GL κ ℤ) (x : ComplexDigits b κ) :
    iDual b M x = iAct b M⁻¹.valᵀ x := rfl

lemma iDual_inv_apply (M : GL κ ℤ) (x : ComplexDigits b κ) :
    (iDual b M)⁻¹ x = iAct b M.valᵀ x := rfl

end

section

variable (b) [Fintype κ]

def pAct (M : Matrix ι κ ℤ_[2]) : ComplexDigits b κ →+ ComplexDigits b ι :=
  act (M.map (PadicInt.toZModPow b))

variable {b}

lemma pAct_mul [Fintype ρ] (M : Matrix ι κ ℤ_[2]) (N : Matrix κ ρ ℤ_[2]) (x : ComplexDigits b ρ) :
    pAct b (M*N) x = pAct b M (pAct b N x) := by
  unfold pAct
  rw [Matrix.map_mul, act_mul]

lemma pAct_add (M N : Matrix ι κ ℤ_[2]) (x : ComplexDigits b κ) :
    pAct b (M + N) x = pAct b M x + pAct b N x := by
  unfold pAct
  rw [Matrix.map_add, act_add]
  simp

lemma pAct_neg (M : Matrix ι κ ℤ_[2]) (x : ComplexDigits b κ) :
    pAct b (-M) x = -pAct b M x := by
  unfold pAct
  rw [Matrix.map_neg, act_neg]
  simp

lemma pAct_zero (x : ComplexDigits b κ) : pAct b (0 : Matrix ι κ _) x = 0 := by
  unfold pAct
  rw [Matrix.map_zero, act_zero]
  simp

variable [DecidableEq κ]

lemma pAct_one (x : ComplexDigits b κ) : pAct b (1 : Matrix κ κ _) x = x := by
  unfold pAct
  rw [Matrix.map_one, act_one] <;> simp

variable (b)

def pPerm : GL κ ℤ_[2] →* Equiv.Perm (ComplexDigits b κ) :=
  perm.comp (GeneralLinearGroup.map (PadicInt.toZModPow b))

def pDual : GL κ ℤ_[2] →* Equiv.Perm (ComplexDigits b κ) :=
  dual.comp (GeneralLinearGroup.map (PadicInt.toZModPow b))

variable {b}

lemma pPerm_apply (M : GL κ ℤ_[2]) (x : ComplexDigits b κ) :
    pPerm b M x = pAct b M.val x := rfl

lemma pDual_apply (M : GL κ ℤ_[2]) (x : ComplexDigits b κ) :
    pDual b M x = pAct b M⁻¹.valᵀ x := rfl

lemma pDual_inv_apply (M : GL κ ℤ_[2]) (x : ComplexDigits b κ) :
    (pDual b M)⁻¹ x = pAct b M.valᵀ x := rfl

end

lemma iAct_apply [Fintype κ] (M : Matrix ι κ ℤ) (x : ComplexDigits b κ) (i : ι) :
    iAct b M x i = ∑ k, M i k • x k := by
  rw [iAct, act_apply]
  simp only [map_apply, Int.coe_castRingHom, Int.cast_smul_eq_zsmul]

lemma pAct_apply [Fintype κ] (M : Matrix ι κ ℤ_[2]) (x : ComplexDigits b κ) (i : ι) :
    pAct b M x i = ∑ k, PadicInt.toZModPow b (M i k) • x k :=
  act_apply _ x i

section

variable (b) [Fintype κ]

lemma pAct_cast (M : Matrix ι κ ℤ) :
    pAct b (M.map (Int.castRingHom _)) = iAct b M := by
  unfold pAct iAct
  congr 1
  ext
  simp

lemma pAct_cast' (M : Matrix ι κ ℤ) :
    pAct b (M.map Int.cast) = iAct b M :=
  pAct_cast b M

variable [DecidableEq κ]

lemma pPerm_cast (M : GL κ ℤ) :
    pPerm b (GeneralLinearGroup.map (Int.castRingHom _) M) = iPerm b M :=
  Equiv.ext fun x => DFunLike.congr_fun (pAct_cast b M.val) x

lemma pDual_cast (M : GL κ ℤ) :
    pDual b (GeneralLinearGroup.map (Int.castRingHom _) M) = iDual b M :=
  pPerm_cast b (glDual M)

end

end OAI.NumberTheory.Transcendence.Schanuel.ComplexDigits

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Register.Windows
section

/-!
# Exact digit-window identities
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth MovingFlags Filter
open scoped Alphabet Matrix

variable {ι α β γ : Type}

namespace Bits

variable {n a b : ℕ}

private lemma ediv_mod {r s x y : ℤ} (hr : r ≠ 0) (h : x ≡ y [ZMOD r * s]) :
    x / r ≡ y / r [ZMOD s] := by
  obtain ⟨t,rfl⟩ := Int.modEq_iff_add_fac.mp h
  exact Int.modEq_iff_add_fac.mpr ⟨t, by rw [mul_assoc, Int.add_mul_ediv_left _ _ hr]⟩

lemma cut_intCast (h : a + b ≤ n) (z : ℤ) :
    cut a b (z : Bits n) = ↑(z / 2^a) := by
  rw [cut, ← Int.cast_natCast, Int.natCast_ediv, ZMod.intCast_eq_intCast_iff]
  push_cast
  apply ediv_mod (by positivity)
  rw [← pow_add]
  apply Int.ModEq.of_dvd (pow_dvd_pow 2 h)
  rw [ZMod.val_intCast, Int.ModEq]
  simp

lemma cut_rd (h : a + b ≤ n) (x : ℝ) : cut a b (rd n x) = rd b (x / 2^a) := by
  have : ⌊x / 2^a⌋ = ⌊x⌋ / 2^a := by simpa using Int.floor_div_natCast x (2^a)
  rw [rd, rd, cut_intCast h, this]

end Bits

variable {n a b : ℕ}

namespace Line

lemma cut_rd (h : a + b ≤ n) (x : ℂ) :
    cut a b (rd n x) = rd b (x / 2^a) := by
  rw [show (2:ℂ)^a = ((2^a : ℝ) : ℂ) by push_cast; rfl]
  simp only [cut, rd, Bits.cut_rd h, Complex.div_ofReal_re, Complex.div_ofReal_im]

lemma value_place (h : a + b ≤ n) (x : Line b) :
    value (place a n x) = 2^a * value x := by
  rw [show (2:ℂ)^a = ((2^a : ℝ) : ℂ) by push_cast; rfl]
  apply Complex.ext <;>
    simp only [value_re, value_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero,
      place, Bits.place_val h] <;> push_cast <;> rfl

end Line

namespace ComplexDigits

variable [Fintype β] {s : α → ℕ} {t : β → ℕ} {g h : Matrix α β ℂ}

lemma slice_round (hs : ∀ i, s i + b ≤ n) (g : Matrix α β ℂ) (x : ComplexDigits n β) (i : α) :
    slice s b (round g x) i =
      Line.rd b (∑ j, g i j * (x j).value / 2^(s i)) := by
  rw [slice_apply, round_apply, Line.cut_rd (hs i), Finset.sum_div]

lemma slice_round_injectAt (hs : ∀ i, s i + b ≤ n) (ht : ∀ j, t j + b ≤ n)
    (eq : ∀ i j, 2^(t j) * g i j = 2^(s i) * h i j) (x : ComplexDigits b β) :
    slice s b (round g (injectAt t n x)) = round h x := by
  funext i
  rw [slice_round hs, round_apply]
  congr 1; refine Finset.sum_congr rfl fun j _ => ?_
  rw [injectAt_apply, Line.value_place (ht j), ← mul_assoc, mul_comm _ (2 ^ t j), eq]
  rw [mul_assoc, mul_div_cancel_left₀ _ (show (2:ℂ) ^ s i ≠ 0 by simp)]

lemma cut_round_place (h : a + b ≤ n) (g : Matrix α β ℂ) (x : ComplexDigits b β) :
    cut a b (round g (place a n x)) = round g x :=
  slice_round_injectAt (s := fun _ => a) (t := fun _ => a) (fun _ => h) (fun _ => h)
    (fun _ _ => rfl) x

end ComplexDigits

namespace Register

lemma q_cut_place {u : Ultrafilter ι} [Finite β] (g : Matrix β α (UltraGerm u ℂ))
    {n b : ι → ℕ} (i : ι) (h : a + b i ≤ n i) (x : ComplexDigits (b i) β) :
    ComplexDigits.cut a (b i) (q n g i (ComplexDigits.place a (n i) x)) = q b g i x := by
  unfold q
  let := Fintype.ofFinite β
  exact ComplexDigits.cut_round_place h _ _

end Register

namespace Line

private lemma rd_sum_affine_bits [Fintype β] (b : ℕ) (m y : β → ℤ) (w : ℝ) :
    Bits.rd b (w + ∑ j, (m j : ℝ) * y j) =
      Bits.rd b w + ∑ j, m j • (y j : Bits b) := by
  rw [show ∑ j, (m j : ℝ) * y j = ((∑ j, m j * y j : ℤ) : ℝ) by push_cast; rfl]
  rw [Bits.rd, Int.floor_add_intCast]
  simp [Bits.rd, zsmul_eq_mul]

lemma rd_sum_affine [Fintype β] (b : ℕ) (m : β → ℤ) (y : β → ℤ × ℤ) (w : ℂ) :
    rd b (w + ∑ j, (m j : ℂ) * Complex.mk (y j).1 (y j).2) =
      rd b w + ∑ j, m j • (((y j).1, (y j).2) : Line b) := by
  apply Prod.ext <;> simp [rd, rd_sum_affine_bits, Prod.fst_sum, Prod.snd_sum]

lemma rd_sum_nat [Fintype β] (b : ℕ) (m : β → ℤ) (y : β → ℕ × ℕ) (w : ℂ) :
    rd b (w + ∑ j, (m j : ℂ) * Complex.mk (y j).1 (y j).2) =
      rd b w + ∑ j, m j • (((y j).1, (y j).2) : Line b) := by
  simpa only [Int.cast_natCast] using rd_sum_affine b m (fun j => ((y j).1,(y j).2)) w

end Line

lemma ComplexDigits.round_int [Fintype β] (m : Matrix α β ℤ) (x : ComplexDigits n β) :
    round (m.map (Int.castRingHom ℂ)) x = iAct n m x := by
  funext i
  rw [round_apply, iAct_apply]
  simpa only [zero_add, Line.rd_zero, ZMod.natCast_zmod_val] using!
    Line.rd_sum_nat n (m i) (fun j => ((x j).1.val,(x j).2.val)) 0

lemma Register.q_glow [Finite α] [Fintype β] (u : Ultrafilter ι) (n : ι → ℕ)
    (m : ι → Matrix β α ℤ) :
    ∀ᶠ i in u, q n ((matrixGerm u m).map (glow u)) i = ComplexDigits.iAct (n i) (m i)ᵀ := by
  filter_upwards [q_flicker u n (fun i => (m i).map (Int.castRingHom ℂ))] with i hi
  exact hi.trans (funext fun x => ComplexDigits.round_int _ _)

namespace Bits

lemma retain_val (x : Bits n) (a) :
    (x - place a n (cut a n x)).val = x.val % 2^a := by
  have h : x = ↑(x.val % 2^a) + place a n (cut a n x) := by
    rw [place, cut_top_val (by omega), ← Nat.cast_add, Nat.mod_add_div,
      ZMod.natCast_zmod_val]
  rw [sub_eq_iff_eq_add.mpr h]
  exact ZMod.val_natCast_of_lt ((Nat.mod_le ..).trans_lt (ZMod.val_lt x))

end Bits

namespace ComplexDigits

/-- Retain digits strictly below t. -/
def retain (t : β → ℕ) (x : ComplexDigits n β) : ComplexDigits n β :=
  x - injectAt t n (slice t n x)

lemma retain_val_re (t : β → ℕ) (x : ComplexDigits n β) (j : β) :
    (retain t x j).1.val = (x j).1.val % 2 ^ t j := Bits.retain_val ..

lemma retain_val_im (t : β → ℕ) (x : ComplexDigits n β) (j : β) :
    (retain t x j).2.val = (x j).2.val % 2 ^ t j := Bits.retain_val ..

lemma retain_value (t : β → ℕ) (x : ComplexDigits n β) (j : β) :
    (retain t x j).value + 2^t j * Complex.mk (↑((x j).1.val / 2^t j)) (↑((x j).2.val / 2^t j))
      = (x j).value := by
  rw [show (2:ℂ)^t j = ((2^t j : ℝ) : ℂ) by push_cast; rfl]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Line.value_re, retain_val_re]
    exact_mod_cast Nat.mod_add_div (x j).1.val (2^t j)
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Line.value_im, retain_val_im]

    exact_mod_cast Nat.mod_add_div (x j).2.val (2^t j)

lemma slice_round_int [Fintype β] {s : α → ℕ} {t : β → ℕ}
    {g : Matrix α β ℂ} {m : Matrix α β ℤ}
    (hs : ∀ i, s i + b ≤ n)
    (eq : ∀ i j, 2 ^ t j * g i j = 2 ^ s i * m i j)
    (x : ComplexDigits n β) :
    slice s b (round g x) = slice s b (round g (retain t x)) + iAct b m (slice t b x) := by
  funext i
  rw [Pi.add_apply, slice_round hs, slice_round hs, iAct_apply]
  refine Eq.trans ?_ (Line.rd_sum_nat b (m i)
    (fun j => ((x j).1.val / 2^t j,(x j).2.val / 2^t j)) _)
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← retain_value t, mul_add, add_div, ← mul_assoc _ (2 ^ t j), mul_comm _ (2 ^ t j),
    eq, mul_assoc, mul_div_cancel_left₀ _ (show (2:ℂ) ^ s i ≠ 0 by simp)]

end ComplexDigits

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.Blocks
section

/-!
# Map across a split interval

To compare above (or below) two-step states, test just one diagonal block.
Temperatures here use [0,1], enough for digital Register and FullRegister.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Growth.LimitState
open scoped Alphabet

namespace DigitPhase.Blocks

variable {ι : Type*} {B : ScaledFamily ι} [StateSpace.Facts]
  {X Y X₁ X₂ Y₁ Y₂ : ι → Type}
  [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
  [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
  [∀ i, AddCommGroup (X₁ i)] [∀ i, Alphabet (X₁ i)]
  [∀ i, AddCommGroup (X₂ i)] [∀ i, Alphabet (X₂ i)]
  [∀ i, AddCommGroup (Y₁ i)] [∀ i, Alphabet (Y₁ i)]
  [∀ i, AddCommGroup (Y₂ i)] [∀ i, Alphabet (Y₂ i)]

section pack

variable {f : ∀ i, X₁ i × X₂ i → Y₁ i × Y₂ i}

theorem map_above_iff
    (hf : Map f (pack (anchor B _ 0) (anchor B _ 1)) (pack (anchor B _ 0) (anchor B _ 1)))
    {x : LimitState B X₁} {y : LimitState B Y₁}
    (hx : (anchor B _ 0) ≤ x) (hy : y ≤ (anchor B _ 1)) :
    Map f (pack x (anchor B _ 1)) (pack y (anchor B _ 1)) ↔ Map (fun i p => (f i (p,0)).1) x y := by
  rw [map_from_pack hf.quasi, map_to_pack, map_to_pack]
  rcases (map_from_pack hf.quasi).mp hf with ⟨h,k⟩
  rcases map_to_pack.mp h with ⟨_,h⟩
  rcases map_to_pack.mp k with ⟨k,l⟩
  exact ⟨fun a => a.1.1, fun a =>
    ⟨⟨a,h.mono_left hx⟩, map_of_bounds k.quasi le_rfl hy, l⟩⟩

theorem map_below_iff
    (hf : Map f (pack (anchor B _ 0) (anchor B _ 1)) (pack (anchor B _ 0) (anchor B _ 1)))
    {x : LimitState B X₂} {y : LimitState B Y₂}
    (hx : (anchor B _ 0) ≤ x) (hy : y ≤ (anchor B _ 1)) :
    Map f (pack (anchor B _ 0) x) (pack (anchor B _ 0) y) ↔ Map (fun i p => (f i (0,p)).2) x y := by
  rw [map_from_pack hf.quasi, map_to_pack, map_to_pack]
  rcases (map_from_pack hf.quasi).mp hf with ⟨h,k⟩
  rcases map_to_pack.mp h with ⟨l,h⟩
  rcases map_to_pack.mp k with ⟨k,_⟩
  exact ⟨fun a => a.2.2, fun a =>
    ⟨⟨l,h.anti_right hy⟩, map_of_bounds k.quasi hx le_rfl,a⟩⟩

end pack

theorem map_in_coordinates
    {e : ∀ i, X i ≃ X₁ i} {d : ∀ i, Y i ≃ Y₁ i}
    (he : B.QuasiAdditiveEquiv e) (hd : B.QuasiAdditiveEquiv d)
    (f : ∀ i, X i → Y i) (x : LimitState B X) (y : LimitState B Y) :
    Map f x y ↔
      Map (fun i p => d i (f i ((e i).symm p))) (relabel e x) (relabel d y) := by
  rw [map_from_relabel he, map_to_relabel hd]
  simp only [Equiv.symm_apply_apply]

end DigitPhase.Blocks

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.ExactIntervals
section

/-!
# Contractions that are exact on order intervals

An `IntervalContraction` preserves directed defect on each interval where
it preserves the difference in length between the endpoints.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth
open scoped Alphabet

namespace Growth

open Set

variable {ι : Type*} {B : ScaledFamily ι} [StateSpace.Facts]
variable {X Y Z : ι → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
variable [∀ i, AddCommGroup (Z i)] [∀ i, Alphabet (Z i)]

structure IntervalContraction (F : LimitState B X → LimitState B Y) : Prop where
  D_le (x y) : (F x).D (F y) ≤ x.D y
  D_eq {a b x y} (h : (F b).length - (F a).length = b.length - a.length)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (F x).D (F y) = x.D y

namespace IntervalContraction

variable {F : LimitState B X → LimitState B Y} {a b x y : LimitState B X}

lemma mono_of_nonexp (ne : ∀ x y, (F x).D (F y) ≤ x.D y) : Monotone F := by
  intro x y h
  rw [LimitState.le_def]
  exact le_antisymm ((ne x y).trans_eq (LimitState.le_def.mp h)) (LimitState.D_nonneg ..)

lemma length_sub_le_of_nonexp (ne : ∀ x y, (F x).D (F y) ≤ x.D y) (h : a ≤ b) :
    (F b).length - (F a).length ≤ b.length - a.length := by
  rw [← LimitState.D_of_le h, ← LimitState.D_of_le (mono_of_nonexp ne h)]
  exact ne ..

lemma length_eq_of_nonexp (ne : ∀ x y, (F x).D (F y) ≤ x.D y)
    (h : (F b).length - (F a).length = b.length - a.length)
    (hx : x ∈ Icc a b) :
    (F x).length - (F a).length = x.length - a.length := by
  linarith [length_sub_le_of_nonexp ne hx.1,length_sub_le_of_nonexp ne hx.2]

lemma of_inf (ne : ∀ x y, (F x).D (F y) ≤ x.D y)
    (hF : ∀ x y, F (x ⊓ y) = F x ⊓ F y) : IntervalContraction F where
  D_le := ne
  D_eq {a b x y} h hx hy := by
    have hm : x ⊓ y ∈ Icc a b := ⟨le_inf hx.1 hy.1,inf_le_left.trans hx.2⟩
    rw [LimitState.D_via_inf,LimitState.D_via_inf, ← hF]
    linarith [length_eq_of_nonexp ne h hx,length_eq_of_nonexp ne h hm]

lemma of_sup (ne : ∀ x y, (F x).D (F y) ≤ x.D y)
    (hF : ∀ x y, F (x ⊔ y) = F x ⊔ F y) : IntervalContraction F where
  D_le := ne
  D_eq {a b x y} h hx hy := by
    have hm : x ⊔ y ∈ Icc a b := ⟨hx.1.trans le_sup_left,sup_le hx.2 hy.2⟩
    rw [LimitState.D_via_sup,LimitState.D_via_sup, ← hF]
    linarith [length_eq_of_nonexp ne h hy,length_eq_of_nonexp ne h hm]

lemma mono (hF : IntervalContraction F) : Monotone F :=
  mono_of_nonexp hF.D_le

lemma length_sub_le (hF : IntervalContraction F) (h : a ≤ b) :
    (F b).length - (F a).length ≤ b.length - a.length :=
  length_sub_le_of_nonexp hF.D_le h

lemma length_eq (hF : IntervalContraction F) (h : (F b).length - (F a).length = b.length - a.length)
    (hx : x ∈ Icc a b) : (F x).length - (F a).length = x.length - a.length :=
  length_eq_of_nonexp hF.D_le h hx

lemma length_sub (hF : IntervalContraction F) (h : (F b).length - (F a).length = b.length - a.length)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (F x).length - (F y).length = x.length - y.length := by
  linarith [hF.length_eq h hx,hF.length_eq h hy]

lemma length_iff (hF : IntervalContraction F) (h : (F b).length - (F a).length = b.length - a.length)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (F x).length = (F y).length ↔ x.length = y.length := by
  rw [← sub_eq_zero,hF.length_sub h hx hy,sub_eq_zero]

lemma le_iff (hF : IntervalContraction F) (h : (F b).length - (F a).length = b.length - a.length)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    F x ≤ F y ↔ x ≤ y := by
  rw [LimitState.le_def,hF.D_eq h hx hy, ← LimitState.le_def]

lemma injOn (hF : IntervalContraction F) (h : (F b).length - (F a).length = b.length - a.length) :
    InjOn F (Icc a b) :=
  fun _ hx _ hy e =>
    le_antisymm ((hF.le_iff h hx hy).mp e.le) ((hF.le_iff h hy hx).mp e.ge)

lemma inf (hF : IntervalContraction F) (h : (F b).length - (F a).length = b.length - a.length)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    F (x ⊓ y) = F x ⊓ F y := by
  refine LimitState.eq_of_length_le (le_inf (hF.mono inf_le_left) (hF.mono inf_le_right)) ?_
  have hm : x ⊓ y ∈ Icc a b := ⟨le_inf hx.1 hy.1,inf_le_left.trans hx.2⟩
  rw [LimitState.length_inf,hF.D_eq h hx hy,LimitState.D_via_inf]
  linarith [hF.length_sub h hx hm]

lemma sup (hF : IntervalContraction F) (h : (F b).length - (F a).length = b.length - a.length)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    F (x ⊔ y) = F x ⊔ F y := by
  symm
  refine LimitState.eq_of_length_le (sup_le (hF.mono le_sup_left) (hF.mono le_sup_right)) ?_
  have hm : x ⊔ y ∈ Icc a b := ⟨hx.1.trans le_sup_left,sup_le hx.2 hy.2⟩
  rw [LimitState.length_sup,hF.D_eq h hx hy,LimitState.D_via_sup]
  linarith [hF.length_sub h hy hm]

variable {G : LimitState B Y → LimitState B Z}

lemma length_eq_comp_iff (hG : IntervalContraction G) (hF : IntervalContraction F) (h : a ≤ b) :
    (G (F b)).length - (G (F a)).length = b.length - a.length ↔
    (F b).length - (F a).length = b.length - a.length ∧
      (G (F b)).length - (G (F a)).length = (F b).length - (F a).length := by
  have := hF.length_sub_le h
  have := hG.length_sub_le (hF.mono h)
  constructor
  · intro e
    constructor <;> linarith
  · exact fun ⟨p,q⟩ => q.trans p

lemma comp (hG : IntervalContraction G) (hF : IntervalContraction F) : IntervalContraction (G ∘ F) where
  D_le x y := (hG.D_le ..).trans (hF.D_le x y)
  D_eq h hx hy := by
    obtain ⟨h₁,h₂⟩ := (hG.length_eq_comp_iff hF (hx.1.trans hx.2)).mp h
    exact (hG.D_eq h₂ ⟨hF.mono hx.1,hF.mono hx.2⟩ ⟨hF.mono hy.1,hF.mono hy.2⟩).trans
      (hF.D_eq h₁ hx hy)

end IntervalContraction

namespace LimitState

lemma intervalContraction_inf (x : LimitState B X) : IntervalContraction (· ⊓ x) :=
  IntervalContraction.of_inf (fun a b => D_inf_right _ _ _) (fun a b => by
    rw [inf_inf_inf_comm a x b x, inf_idem])

lemma intervalContraction_sup (x : LimitState B X) : IntervalContraction (· ⊔ x) :=
  IntervalContraction.of_sup (fun a b => D_sup_right _ _ _) (fun a b => by
    rw [sup_sup_sup_comm a x b x, sup_idem])

variable {e : ∀ i, X i ≃ Y i × Z i}

lemma intervalContraction_gradeQuotient (he : Tile e) : IntervalContraction (gradeQuotient (B := B) e) :=
  IntervalContraction.of_inf (D_gradeQuotient he) (gradeQuotient_inf he)

lemma intervalContraction_gradeKernel (he : Tile e) : IntervalContraction (gradeKernel (B := B) e) :=
  IntervalContraction.of_sup (D_gradeKernel he) (gradeKernel_sup he)

lemma length_sub_gradeQuotient_iff (he : Tile e) {x y : LimitState B X} (h : x ≤ y) :
    (gradeQuotient e y).length - (gradeQuotient e x).length = y.length - x.length ↔
      gradeKernel e y = gradeKernel e x := by
  have := length_grade he x
  have := length_grade he y
  constructor
  · intro h'
    exact (eq_of_length_le (gradeKernel_mono he h) (by linarith)).symm
  · intro h'
    linarith [congrArg length h']

lemma length_sub_gradeKernel_iff (he : Tile e) {x y : LimitState B X} (h : x ≤ y) :
    (gradeKernel e y).length - (gradeKernel e x).length = y.length - x.length ↔
      gradeQuotient e y = gradeQuotient e x := by
  have := length_grade he x
  have := length_grade he y
  constructor
  · intro h'
    exact (eq_of_length_le (gradeQuotient_mono he h) (by linarith)).symm
  · intro h'
    linarith [congrArg length h']

variable {f : ∀ i, X i → Y i}

lemma intervalContraction_forward (hf : B.QuasiAdditive f) (u : ℝ) : IntervalContraction (forward (B := B) f u) :=
  IntervalContraction.of_inf (D_forward hf u) (fun _ _ => by simp only [forward_def, ← graphQuotient_inf hf, inf_idem])

lemma intervalContraction_back (hf : B.QuasiAdditive f) (l : ℝ) : IntervalContraction (back (B := B) f l) :=
  IntervalContraction.of_sup (D_back hf l) (fun _ _ => by simp only [back_def, ← graphKernel_sup hf, sup_idem])

end LimitState
end Growth
end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Register.RoundingLaws
section

/-!
# Rounding estimates on digital registers

Assembly interface (`[DigitScale.Facts]`) isolating our asymptotic estimates,
in order to decouple downstream users from the digit proofs.
-/

section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth MovingFlags Filter
open scoped Alphabet Matrix

variable {ι α β γ : Type}

namespace DigitScale

open Register
variable (M : DigitScale ι)

/-- SystemExistence of two varying along the ultrafilter. -/
def dy (n : ι → ℕ) : UltraGerm M.U ℂ :=
  seqGerm M.U (fun i => 2 ^ n i)

lemma dy_add (n m : ι → ℕ) : M.dy (n+m) = M.dy n * M.dy m :=
  Germ.coe_eq.mpr (.of_forall fun i => pow_add _ (n i) (m i))

@[simp] lemma dy_zero : M.dy 0 = 1 :=
  Germ.coe_eq.mpr (.of_forall fun _ => pow_zero _)

@[simp] lemma dy_ne_zero (n : ι → ℕ) : M.dy n ≠ 0 := by
  change seqGerm M.U _ ≠ seqGerm M.U (fun _ => 0)
  rw [Ne, Germ.coe_eq]
  intro h
  obtain ⟨i,hi⟩ := h.exists
  exact pow_ne_zero _ (by norm_num) hi

end DigitScale

namespace MovingFlags

variable {u : Ultrafilter ι}

/-- Complex conjugation on motes. -/
def germConj (u : Ultrafilter ι) : UltraGerm u ℂ →+* UltraGerm u ℂ :=
  germMap u (starRingEnd ℂ)

lemma germConj_mk (f : ι → ℂ) :
    germConj u (seqGerm u f) = seqGerm u (fun i => starRingEnd ℂ (f i)) := rfl

lemma germConj_int (x : UltraGerm u ℤ) :
    germConj u (glow u x) = glow u x := by
  induction x using Germ.inductionOn with
  | _ x =>
    change seqGerm u (fun i => starRingEnd ℂ (x i)) = seqGerm u (fun i => (x i : ℂ))
    simp

@[simp] lemma germConj_involutive (x : UltraGerm u ℂ) : germConj u (germConj u x) = x := by
  induction x using Germ.inductionOn with
  | _ x => exact Germ.coe_eq.mpr (.of_forall fun i => star_star (x i))

lemma LogScale.Good.germConj {r : LogScale u} {p} {x : UltraGerm u ℂ} (h : r.Good p x) :
    r.Good p (germConj u x) :=
  h.map (starRingEnd ℂ) fun _ => by simp

lemma LogScale.All.germConj {r : LogScale u} {p} {g : Matrix α β (UltraGerm u ℂ)} (h : r.All p g) :
    r.All p (g.map (germConj u)) :=
  fun i j => (h i j).germConj

lemma matrix_germConj (f : ι → Matrix α β ℂ) :
    matrixGerm u (fun i => (f i).map (starRingEnd ℂ)) =
      (matrixGerm u f).map (germConj u) := rfl

lemma map_germConj_involutive (g : Matrix α β (UltraGerm u ℂ)) :
    (g.map (germConj u)).map (germConj u) = g :=
  Matrix.ext fun _ _ => germConj_involutive _

lemma LogScale.TwoWay.germConj [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {r : LogScale u} {p} {g : Matrix α β (UltraGerm u ℂ)} {h : Matrix β α (UltraGerm u ℂ)}
    (e : r.TwoWay p g h) : r.TwoWay p (g.map (germConj u)) (h.map (germConj u)) :=
  ⟨e.toInversePair.map _, e.fwd.germConj, e.bwd.germConj⟩

end MovingFlags

namespace DigitScale

open Register
variable (M : DigitScale ι)

/-- On the indicated low input bits, the indicated high output bits are thin. -/
def BlockThin {n : ι → ℕ} (s t : ι → ℕ)
    (f : ∀ i, ComplexDigits (n i) β → ComplexDigits (n i) α) : Prop :=
  M.Thin (fun i (x : ComplexDigits (t i) β) =>
    ComplexDigits.cut (s i) (n i - s i) (f i (ComplexDigits.place 0 (n i) x)))

/-- Contract for asymptotic digital calculations. -/
class Facts : Prop where
  quasi_slice {ι α : Type} [Finite α] (M : DigitScale ι) (n : ι → ℕ)
      (s : α → ι → ℕ) (b : ι → ℕ) :
    M.QuasiAdditive (fun i (x : ComplexDigits (n i) α) => ComplexDigits.slice (fun j => s j i) (b i) x)
  quasi_injectAt {ι α : Type} [Finite α] (M : DigitScale ι) (n : ι → ℕ)
      (s : α → ι → ℕ) (b : ι → ℕ) :
    M.QuasiAdditive (fun i (x : ComplexDigits (n i) α) => ComplexDigits.injectAt (fun j => s j i) (b i) x)
  quasi_q {ι α β : Type} [Finite α] [Finite β] (M : DigitScale ι) (n : ι → ℕ)
      (g : Matrix β α (UltraGerm M.U ℂ)) :
    M.QuasiAdditive (q n g)
  q_add {ι α β : Type} [Finite α] [Finite β] (M : DigitScale ι) (n : ι → ℕ)
      (g h : Matrix β α (UltraGerm M.U ℂ)) :
    M.Near (q n (g + h)) (fun i x => q n g i x + q n h i x)
  q_germConj {ι α β : Type} [Finite α] [Finite β] (M : DigitScale ι) (n : ι → ℕ)
      (g : Matrix β α (UltraGerm M.U ℂ)) :
    M.Near
      (fun i x => q n (g.map (germConj M.U)) i (ComplexDigits.bar _ _ x))
      (fun i x => ComplexDigits.bar _ _ (q n g i x))
  blockThin_q {ι α β : Type} [Finite α] [Finite β] (M : DigitScale ι) (n : ι → ℕ)
      {s t : ι → ℕ} {g : Matrix β α (UltraGerm M.U ℂ)} :
    M.Small ((M.dy t / M.dy s) • g) → M.BlockThin s t (q n g)
  /-- For multiplication (wire composition hg; label composition qg after qh),
  control the two effects respectively: multiplication by g of rounding errors;
  wraps from applying h to low bits. -/
  blockThin_error {ι α β γ : Type} [Finite α] [Fintype β] [Finite γ] (M : DigitScale ι)
      {n s t : ι → ℕ} {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix γ β (UltraGerm M.U ℂ)} :
    M.Small ((M.dy s)⁻¹ • g) →
    M.Small ((M.dy t / M.dy n) • h) →
    M.BlockThin s t (fun i x => q n (h * g) i x - q n g i (q n h i x))

export Facts (quasi_slice quasi_injectAt quasi_q q_add q_germConj blockThin_q blockThin_error)

/-! ### Immediate consequences -/

lemma blockThin_zero_full {n : ι → ℕ} (f : ∀ i, ComplexDigits (n i) β → ComplexDigits (n i) α) :
    M.BlockThin 0 n f ↔ M.Thin f := by
  have h (i : ι) (x : ComplexDigits (n i) β) : ComplexDigits.place 0 (n i) x = x :=
    funext fun _ => Prod.ext (Bits.place_self _) (Bits.place_self _)
  have k (i : ι) (x : ComplexDigits (n i) α) : ComplexDigits.cut 0 (n i) x = x :=
    funext fun _ => Prod.ext (Bits.cut_self _) (Bits.cut_self _)
  change M.Thin (fun i x => ComplexDigits.cut 0 (n i) (f i (ComplexDigits.place 0 (n i) x))) ↔ _
  simp_rw [h, k]

variable [Facts] [Finite α]

lemma quasi_cut (n a m : ι → ℕ) (α : Type) [Finite α] :
    M.QuasiAdditive (fun i (x : ComplexDigits (n i) α) => ComplexDigits.cut (a i) (m i) x) :=
  M.quasi_slice n (fun _ => a) m

lemma quasi_place (n a m : ι → ℕ) (α : Type) [Finite α] :
    M.QuasiAdditive (fun i (x : ComplexDigits (n i) α) => ComplexDigits.place (a i) (m i) x) :=
  M.quasi_injectAt n (fun _ => a) m

lemma qiso_chart (n a b : ι → ℕ) (e : ∀ i, n i = a i + b i) (α : Type) [Finite α] :
    M.QuasiAdditiveEquiv (fun i => ComplexDigits.chart _ _ (e i) α) := by
  have lo : M.QuasiAdditive (fun i x => (ComplexDigits.chart _ _ (e i) α x).1) :=
    .of_additive fun i => (ComplexDigits.goodChart _ _ (e i) α).add
  exact lo.pair (M.quasi_cut n a b α)

section
variable [Finite β]

omit [Facts] in
lemma q_zero_near (n : ι → ℕ) :
    M.Near (q n (0 : Matrix β α (UltraGerm M.U ℂ))) (fun _ _ => 0) :=
  .of_eventually ((q_zero ..).mono fun _ h => congrFun h)

omit [Facts] in
lemma q_one_near [DecidableEq α] (n : ι → ℕ) :
    M.Near (q n (1 : Matrix α α (UltraGerm M.U ℂ))) (fun _ => id) :=
  .of_eventually ((q_one ..).mono fun _ h => congrFun h)

lemma q_neg (n : ι → ℕ) (g : Matrix β α (UltraGerm M.U ℂ)) :
    M.Near (q n (-g)) (fun i x => -q n g i x) := by
  have h := M.q_add n (-g) g
  rw [neg_add_cancel] at h
  have h := ((h.symm.trans (M.q_zero_near n)).sub (.refl (q n g)))
  simpa only [add_sub_cancel_right, zero_sub] using h

lemma q_sub (n : ι → ℕ) (g h : Matrix β α (UltraGerm M.U ℂ)) :
    M.Near (q n (g - h)) (fun i x => q n g i x - q n h i x) := by
  simp only [sub_eq_add_neg]
  exact (M.q_add ..).trans (.add (.refl _) (M.q_neg n h))

lemma q_near {n : ι → ℕ} {g h : Matrix β α (UltraGerm M.U ℂ)}
    (hd : M.Small (M.dy n • (g - h))) :
    M.Near (q n g) (q n h) := by
  apply (M.q_sub n g h).thin
  rw [← M.blockThin_zero_full]
  exact M.blockThin_q _ (by simpa only [dy_zero, div_one] using hd)

end

lemma q_mul (n : ι → ℕ) [Fintype β] [Finite γ]
    {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix γ β (UltraGerm M.U ℂ)}
    (hh : M.Small h) (hg : M.Small g) :
    M.Near (q n (h * g)) (fun i x => q n g i (q n h i x)) := by
  rw [Scale.Near, ← M.blockThin_zero_full]
  apply M.blockThin_error
  · simpa only [dy_zero, inv_one, one_smul]
  · simpa only [div_self (M.dy_ne_zero n), one_smul]

lemma slice_bar (n : ι → ℕ) (s : α → ι → ℕ) (b : ι → ℕ) :
    M.Near
      (fun i (x : ComplexDigits (n i) α) => ComplexDigits.bar _ _ (ComplexDigits.slice (fun j => s j i) (b i) x))
      (fun i (x : ComplexDigits (n i) α) => ComplexDigits.slice (fun j => s j i) (b i) (ComplexDigits.bar _ _ x)) := by
  apply Scale.Near.symm
  have h := ((M.quasi_slice n s b).map_neg (fun _ => id)).thin_sub.comp_left
    (fun i d => (fun j => (0, (d j).2) : ComplexDigits (b i) α))
  exact h.congr fun _ x => funext fun _ => Prod.ext (sub_self _).symm rfl

lemma place_bar (n a m : ι → ℕ) (α : Type) [Finite α] :
    M.Near
      (fun i (x : ComplexDigits (n i) α) => ComplexDigits.bar _ _ (ComplexDigits.place (a i) (m i) x))
      (fun i (x : ComplexDigits (n i) α) => ComplexDigits.place (a i) (m i) (ComplexDigits.bar _ _ x)) := by
  apply Scale.Near.symm
  have h := ((M.quasi_place n a m α).map_neg (fun _ => id)).thin_sub.comp_left
    (fun i d => (fun j => (0, (d j).2) : ComplexDigits (m i) α))
  exact h.congr fun _ x => funext fun _ => Prod.ext (sub_self _).symm rfl

end DigitScale

/-! ## Arrow calculus -/

namespace Register

open Growth.LimitState

variable [StateSpace.Facts] [DigitScale.Facts]
variable {M : DigitScale ι} {n : ι → ℕ}

variable [Finite α]

section
variable [Finite β]
variable {g h : Matrix β α (UltraGerm M.U ℂ)}
variable {x : Register M.toScaledFamily n α} {y : Register M.toScaledFamily n β}

lemma Arrow.add (a : Arrow g x y) (b : Arrow h x y) : Arrow (g + h) x y :=
  (a.map.add b.map).of_near (M.q_add ..).symm

lemma Arrow.neg (a : Arrow g x y) : Arrow (-g) x y :=
  a.map.neg.of_near (M.q_neg ..).symm

lemma Arrow.sub (a : Arrow g x y) (b : Arrow h x y) : Arrow (g - h) x y :=
  (a.map.sub b.map).of_near (M.q_sub ..).symm

@[simp] lemma arrow_neg_iff : Arrow (-g) x y ↔ Arrow g x y :=
  ⟨fun a => neg_neg g ▸ a.neg, fun a => a.neg⟩

lemma Arrow.conj (a : Arrow g x y) :
    Arrow (g.map (germConj M.U)) (conj x) (conj y) := by
  apply (map_from_relabel (.addEquiv _)).mpr
  exact ((map_conj x).comp a.map).of_near (M.q_germConj ..).symm

lemma arrow_conj_iff :
    Arrow (g.map (germConj M.U)) (conj x) (conj y) ↔ Arrow g x y :=
  ⟨fun a => by simpa only [conj_conj, map_germConj_involutive] using a.conj, Arrow.conj⟩

lemma arrow_of_bounds (g : Matrix β α (UltraGerm M.U ℂ)) {t : ℝ}
    (hx : x ≤ anchor _ _ t) (hy : anchor _ _ t ≤ y) :
    Arrow g x y :=
  map_of_bounds (M.quasi_q ..) hy hx

lemma arrow_anchor (M : DigitScale ι) (n : ι → ℕ) (g : Matrix β α (UltraGerm M.U ℂ)) (t : ℝ) :
    Arrow (B := M.toScaledFamily) (n := n) g (anchor _ _ t) (anchor _ _ t) :=
  arrow_of_bounds _ le_rfl le_rfl

end

lemma Arrow.mul [Fintype β] [Finite γ]
    {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix γ β (UltraGerm M.U ℂ)}
    {x : Register M.toScaledFamily n α} {y : Register M.toScaledFamily n β} {z : Register M.toScaledFamily n γ}
    (b : Arrow h y z) (a : Arrow g x y)
    (hh : M.Small h) (hg : M.Small g) : Arrow (h * g) x z :=
  (a.map.comp b.map).of_near (M.q_mul n hh hg).symm

lemma maxwell_anchor (M : DigitScale ι) (n : ι → ℕ) (α : Type) [Finite α] (t : ℝ) :
    Maxwell (n := n) (α := α) M (anchor _ _ t) :=
  fun _ _ _ => arrow_anchor ..

lemma Maxwell.conj {x : Register M.toScaledFamily n α} (h : Maxwell M x) :
    Maxwell M (conj x) := by
  intro z hz d
  have a := (h _ hz.germConj).conj
  rw [Matrix.map_smulₛₗ _ (germConj M.U) _ (fun _ => map_mul _ _ _),
    Matrix.map_one _ (map_zero _) (map_one _), germConj_involutive] at a
  exact a

@[simp] lemma maxwell_conj_iff {x : Register M.toScaledFamily n α} :
    Maxwell M (conj x) ↔ Maxwell M x :=
  ⟨fun h => conj_conj x ▸ h.conj, Maxwell.conj⟩

end Register

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Register.GradeLaws
section

/-!
# Bit grades: pair, shifts and joints

-/

noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth
open scoped Alphabet

namespace Register

open Growth.LimitState

variable {ι α β : Type} {B : ScaledFamily ι} {n m : ι → ℕ}
variable [StateSpace.Facts] [Finite α] [Finite β]

lemma length_sub_lowBits_iff {a b : ι → ℕ} (e : n = a + b) {x y : Register B n α} (h : x ≤ y) :
    (lowBits a y).length - (lowBits a x).length = y.length - x.length ↔
      highBits b y = highBits b x := by
  simp only [lowBits_eq_gradeQuotient e,highBits_eq_gradeKernel e]
  exact length_sub_gradeQuotient_iff (tile_bitsChart _) h

lemma length_sub_highBits_iff {a b : ι → ℕ} (e : n = a + b) {x y : Register B n α} (h : x ≤ y) :
    (highBits b y).length - (highBits b x).length = y.length - x.length ↔
      lowBits a y = lowBits a x := by
  simp only [lowBits_eq_gradeQuotient e,highBits_eq_gradeKernel e]
  exact length_sub_gradeKernel_iff (tile_bitsChart _) h

variable (h : m ≤ n)
include h

lemma intervalContraction_lowBits : IntervalContraction (lowBits m : Register B n α → _) :=
  IntervalContraction.of_inf (D_lowBits h) (lowBits_inf h)

lemma intervalContraction_highBits : IntervalContraction (highBits m : Register B n α → _) :=
  IntervalContraction.of_sup (D_highBits h) (highBits_sup h)

lemma lowBits_shift (x : Register B n α) (t : ℝ) :
    lowBits m (x.shift t) = (lowBits m x).shift t := by
  simp only [lowBits_grade h]
  exact gradeQuotient_shift (tile_bitsChart _) _ _

lemma highBits_shift (x : Register B n α) (t : ℝ) :
    highBits m (x.shift t) = (highBits m x).shift t := by
  simp only [highBits_grade h]
  exact gradeKernel_shift (tile_bitsChart _) _ _

lemma lowBits_eq_forward {x : Register B n α} {t} (hx : x ≤ anchor B _ t) :
    lowBits m x = forward (fun i => ComplexDigits.low (h i)) t x := by
  have hy := lowBits_mono h hx
  rw [lowBits_anchor h] at hy
  exact le_antisymm ((map_low h x).le_forward hy)
    ((le_lowBits h).mpr (map_forward (map_low h x).quasi ..))

lemma highBits_eq_back {x : Register B n α} {t} (hx : anchor B _ t ≤ x) :
    highBits m x = back (fun i => ComplexDigits.high (h i)) t x := by
  have hy := highBits_mono h hx
  rw [highBits_anchor h] at hy
  exact le_antisymm ((highBits_le h).mpr (map_back (map_high h x).quasi ..))
    ((map_high h x).back_le hy)

lemma strip_zero {x : Register B n α} (hx : x ≤ anchor B _ 1) :
    strip (fun _ => 0) m x = lowBits m x := by
  rw [strip,lowBits_eq_forward h hx]
  exact congrArg (fun f => forward f 1 x) (funext fun i => funext (ComplexDigits.cut_zero_eq_low (h i)))

lemma lowBits_conj (x : Register B n α) :
    lowBits m (conj x) = conj (lowBits m x) := by
  refine eq_of_forall_le_iff fun z => ?_
  rw [conj,conj,le_lowBits h,map_from_relabel (.addEquiv _),le_relabel (.addEquiv _),
    map_lowBits h]
  apply iff_of_eq; congr 1
  exact funext fun i => funext (ComplexDigits.low_bar (h i))

lemma highBits_conj (x : Register B n α) :
    highBits m (conj x) = conj (highBits m x) := by
  refine eq_of_forall_ge_iff fun z => ?_
  rw [conj,conj,highBits_le h,map_to_relabel (.addEquiv _),relabel_le (.addEquiv _),
    map_highBits h]
  apply iff_of_eq; congr 1
  exact funext fun i => funext fun t => (ComplexDigits.high_bar (h i) t).symm

lemma lowBits_pair (x : Register B n α) (y : Register B n β) :
    lowBits m (pair x y) = pair (lowBits m x) (lowBits m y) := by
  refine eq_of_forall_le_iff fun z => ?_
  rw [pair,pair,le_lowBits h,map_from_relabel (.addEquiv _),
    le_relabel (.addEquiv _),map_from_pack,map_from_pack,map_lowBits h,map_lowBits h]
  · congr! 4
    all_goals ext i <;> cases i <;> simp [ComplexDigits.low_apply]
  · exact (Scale.QuasiAdditiveEquiv.addEquiv _).quasi
  · exact Scale.QuasiAdditive.comp (.of_additive fun i => map_add (ComplexDigits.low (h i)))
      (Scale.QuasiAdditiveEquiv.addEquiv _).quasi

lemma highBits_pair (x : Register B n α) (y : Register B n β) :
    highBits m (pair x y) = pair (highBits m x) (highBits m y) := by
  refine eq_of_forall_ge_iff fun z => ?_
  rw [pair,pair,highBits_le h,map_to_relabel (.addEquiv _),
    relabel_le (.addEquiv _),map_to_pack,map_to_pack,map_highBits h,map_highBits h]
  rfl

end Register
end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Register.Step
section

/-!
# Steps on registers
-/

section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth MovingFlags Filter
open scoped Alphabet Matrix

variable {ι α β γ : Type}

lemma MovingFlags.LogScale.Good.smul_one {ι α : Type*} [DecidableEq α]
    {F : Type*} [SeminormedRing F]
    {u : Ultrafilter ι} {r : LogScale u} {p} {z : UltraGerm u F} (hz : r.Good p z) :
    r.All p (z • (1 : Matrix α α (UltraGerm u F))) := by
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split
  · simpa
  · rw [mul_zero]
    exact r.good_zero

namespace Bits

variable {n : ℕ}

lemma stitch (s : ℕ) (x : Bits n) :
    place 0 n (cut 0 s x) + place s n (cut s (n-s) x) = x := by
  rw [place, place, cut_val, cut_top_val (by omega), pow_zero, one_mul, Nat.div_one,
    ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]

lemma cut_place_disjoint {p n s t b : ℕ} (h : t + p ≤ s) (x : Bits p) :
    cut s b (place t n x) = 0 := by
  have : (place t n x).val < 2^s := by
    rcases le_total n s with hns | hsn
    · exact (ZMod.val_lt _).trans_le (Nat.pow_le_pow_right (by decide) hns)
    rw [place_val (h.trans hsn)]
    calc
      _ < 2^t * 2^p := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) h
  rw [cut, Nat.div_eq_of_lt this, Nat.cast_zero]

end Bits

namespace ComplexDigits

lemma stitch {n} (s : ℕ) (x : ComplexDigits n α) :
    place 0 n (cut 0 s x) + place s n (cut s (n-s) x) = x :=
  funext fun _ => Prod.ext (Bits.stitch _ _) (Bits.stitch _ _)

lemma cut_place_disjoint {p n s t b} (h : t + p ≤ s) (x : ComplexDigits p α) :
    cut s b (place t n x) = 0 :=
  funext fun _ => Prod.ext (Bits.cut_place_disjoint h _) (Bits.cut_place_disjoint h _)

lemma chart_symm_low_place {n a b} (e : n = a + b) (x : ComplexDigits a α) :
    (chart a b e α).symm (x, 0) = place 0 n x := by
  have key (z : Bits a) : (Bits.chart a b e).symm (z, 0) = Bits.place 0 n z := by
    simp [Bits.chart_symm_apply]
  exact funext fun _ => Prod.ext (key _) (key _)

end ComplexDigits

/-! ## Universal description -/

namespace Register

open Growth.LimitState

variable [StateSpace.Facts] [DigitScale.Facts]
variable {M : DigitScale ι} {n : ι → ℕ}

section

variable (M n) (α : Type) [Finite α] (s : ι → ℕ)

lemma band_step : Band 0 1 (step M.toScaledFamily n α s) :=
  (band_anchor _ _ le_rfl zero_le_one).forward (M.quasi_place s 0 n α)

lemma map_step_place :
    Map (fun i => ComplexDigits.place 0 (n i)) (anchor _ (fun i => ComplexDigits (s i) α) 0)
      (step M.toScaledFamily n α s) :=
  map_forward (M.quasi_place s 0 n α) _ _

lemma map_step_cut :
    Map (fun i => ComplexDigits.cut (s i) (n i - s i)) (step M.toScaledFamily n α s) (anchor _ _ 1) :=
  (map_from_forward (M.quasi_place s 0 n α)).mpr
    ⟨(Map.zero ..).congr (fun _ _ => (ComplexDigits.cut_place_disjoint (by simp) _).symm),
      map_anchor (M.quasi_cut n s (n-s) α) _⟩

lemma step_eq_back :
    step M.toScaledFamily n α s =
      back (fun i => ComplexDigits.cut (s i) (n i - s i)) 0 (anchor _ _ 1) := by
  refine le_antisymm ?_ ((map_step_cut ..).back_le (band_step ..).lower)
  apply le_of_map_id
  let q := M.quasi_cut n s (n-s) α
  exact (((map_step_place M n α s).comp
    ((map_anchor (M.quasi_cut n 0 s α) 0).mono_left (le_back q 0 _))).add
    (((map_anchor (M.quasi_place (n-s) s n α) 1).anti_right (band_step ..).upper).comp
       (map_back q 0 _))).congr (fun _ _ => ComplexDigits.stitch ..)

end

variable [Finite α]

lemma le_step {x : Register M.toScaledFamily n α} {s} :
    x ≤ step M.toScaledFamily n α s ↔
      Map (fun i => ComplexDigits.place 0 (n i)) (anchor _ (fun i => ComplexDigits (s i) α) 0) x ∧
      x ≤ anchor _ _ 1 :=
  le_forward (M.quasi_place s 0 n α)

lemma step_le {x : Register M.toScaledFamily n α} {s} :
    step M.toScaledFamily n α s ≤ x ↔
      anchor _ _ 0 ≤ x ∧
      Map (fun i => ComplexDigits.cut (s i) (n i - s i)) x (anchor _ _ 1) := by
  rw [step_eq_back]
  exact back_le (M.quasi_cut n s (n-s) α)

/-- If the low-to-high block is thin. -/
lemma map_steps [Finite β] {m s t : ι → ℕ}
    {f : ∀ i, ComplexDigits (m i) β → ComplexDigits (n i) α} (q : M.QuasiAdditive f)
    (h : M.Thin (fun i (x : ComplexDigits (t i) β) =>
       ComplexDigits.cut (s i) (n i - s i) (f i (ComplexDigits.place 0 (m i) x)))) :
    Map f (step M.toScaledFamily m β t) (step M.toScaledFamily n α s) := by
  rw [step_eq_back M n]
  refine (map_to_back (M.quasi_cut n s (n-s) α)).mpr
    ⟨(map_anchor q 0).mono_left (band_step ..).lower,
      (map_from_forward (M.quasi_place t 0 m β)).mpr
        ⟨map_thin h _ _, map_anchor ((M.quasi_cut n s (n-s) α).comp q) _⟩⟩

lemma arrow_step [Finite β] (M : DigitScale ι) (n : ι → ℕ) {s t : ι → ℕ}
    {g : Matrix β α (UltraGerm M.U ℂ)} (h : M.Small ((M.dy t / M.dy s) • g)) :
    Arrow g (step M.toScaledFamily n α s) (step M.toScaledFamily n β t) :=
  map_steps (M.quasi_q ..) (M.blockThin_q _ h)

lemma arrow_step_self [Finite β] (M : DigitScale ι) (n s : ι → ℕ)
    {g : Matrix β α (UltraGerm M.U ℂ)} (h : M.Small g) :
    Arrow g (step M.toScaledFamily n α s) (step M.toScaledFamily n β s) :=
  arrow_step M n (by rwa [div_self (M.dy_ne_zero _), one_smul])

lemma maxwell_step (M : DigitScale ι) (n : ι → ℕ) (α : Type) [Finite α] (s) :
    Maxwell M (step M.toScaledFamily n α s) :=
  fun _ hz _ => arrow_step_self M n s hz.smul_one

lemma step_anti (M : DigitScale ι) (n : ι → ℕ) (α : Type) [Finite α]
    {s t : ι → ℕ} (h : ∀ᶠ i in M.U, s i ≤ t i) :
    step M.toScaledFamily n α t ≤ step M.toScaledFamily n α s := by
  apply le_of_map_id
  apply map_steps .id
  exact Scale.Thin.zero.congr_eventually (h.mono fun _ hi x =>
    (ComplexDigits.cut_place_disjoint (by simpa using hi) x).symm)

lemma step_congr (M : DigitScale ι) (n : ι → ℕ) (α : Type) [Finite α]
    {s t : ι → ℕ} (h : s =ᶠ[M.U] t) :
    step M.toScaledFamily n α s = step M.toScaledFamily n α t :=
  le_antisymm (step_anti M n α h.ge) (step_anti M n α h.le)

@[simp] lemma step_full (M : DigitScale ι) (n : ι → ℕ) (α : Type) [Finite α] :
    step M.toScaledFamily n α n = anchor _ _ 0 := by
  refine le_antisymm (le_of_map_id ?_) (band_step ..).lower
  exact (map_step_place M n α n).congr fun _ _ =>
    funext fun _ => Prod.ext (Bits.place_self _) (Bits.place_self _)

@[simp] lemma step_zero (M : DigitScale ι) (n : ι → ℕ) (α : Type) [Finite α] :
    step M.toScaledFamily n α 0 = anchor _ _ 1 := by
  refine le_antisymm (band_step ..).upper (le_of_map_id ?_)
  exact (map_step_cut M n α 0).congr fun _ _ =>
    funext fun _ => Prod.ext (Bits.cut_self _) (Bits.cut_self _)

lemma step_min (M : DigitScale ι) (n : ι → ℕ) (α : Type) [Finite α] (s : ι → ℕ) :
    step M.toScaledFamily n α (fun i => min (s i) (n i)) = step M.toScaledFamily n α s := by
  rcases M.U.eventually_or.mp (Eventually.of_forall fun i => le_total (s i) (n i)) with h | h
  · exact step_congr _ _ _ (h.mono fun _ hi => min_eq_left hi)
  · rw [step_congr _ _ _ (t := n) (h.mono fun _ hi => min_eq_right hi)]
    apply le_antisymm _ (step_anti M n α h)
    rw [step_full]
    exact (band_step ..).lower

@[simp] lemma conj_step (M : DigitScale ι) (n : ι → ℕ) (α : Type) [Finite α] (s) :
    conj (step M.toScaledFamily n α s) = step M.toScaledFamily n α s := by
  suffices Map (fun _ x => ComplexDigits.bar _ _ x) (step M.toScaledFamily n α s) (step M.toScaledFamily n α s)
    from (relabel_eq_iff (.addEquiv _)).mpr ⟨this,this⟩
  refine (map_from_forward (M.quasi_place s 0 n α)).mpr ⟨?_,
    (map_anchor (.addEquiv _) 1).anti_right (band_step ..).upper⟩
  exact ((map_step_place M n α s).comp (map_anchor (.addEquiv _) 0)).of_near
    (M.place_bar s 0 n α).symm

lemma step_split (M : DigitScale ι) {n a b : ι → ℕ} (α : Type) [Finite α]
    (e : ∀ i, n i = a i + b i) :
    relabel (fun i => ComplexDigits.chart _ _ (e i) α) (step M.toScaledFamily n α a) =
      pack (anchor _ _ 0) (anchor _ _ 1) := by
  have : b = n - a := funext fun i => by simp [e]
  subst b
  have q := M.qiso_chart n a (n-a) e α
  rw [relabel_eq_iff q]
  constructor
  · exact map_to_pack.mpr
      ⟨(map_anchor (.comp .fst q.quasi) 0).mono_left (band_step ..).lower,
        map_step_cut ..⟩
  · exact (map_from_pack q.symm.quasi).mpr
      ⟨(map_step_place ..).congr (fun _ _ => (ComplexDigits.chart_symm_low_place ..).symm),
        (map_anchor (q.symm.quasi.comp .inr) 1).anti_right (band_step ..).upper⟩

lemma length_step (M : DigitScale ι) (n : ι → ℕ) (α : Type) [Finite α] (s) :
    (step M.toScaledFamily n α s).length = M.mass (fun i => ComplexDigits (n i - s i) α) := by
  have e : ∀ i, n i = min (s i) (n i) + (n i - s i) := by intro; omega
  rw [← step_min, ← length_relabel (M.qiso_chart n (fun i => min (s i) (n i)) (n-s) e α),
    step_split, length_pack, length_anchor, length_anchor]
  simp

omit [StateSpace.Facts] [DigitScale.Facts] in
lemma bus_mass (B : ScaledFamily ι) (n : ι → ℕ) (α : Type) [Finite α] :
    B.mass (fun i => ComplexDigits (n i) α) =
      algebraMap ℝ _ (Nat.card α * (2 * Real.log 2)) * B.eval (fun i => n i) := by
  rw [← Scale.eval_const_mul]
  unfold ScaledFamily.mass
  congr 1; ext; rw [ComplexDigits.width_eq]; ring

end Register

namespace FullRegister

open Register Growth.LimitState

variable [StateSpace.Facts] [DigitScale.Facts]

section

variable (M : DigitScale ι) (α : Type) [Finite α]

lemma band_marker : Band 0 1 (marker M α) := band_step ..

@[simp] lemma conj_marker : conj (marker M α) = marker M α := conj_step ..

lemma maxwell_marker : Maxwell M (marker M α) := maxwell_step M _ _ _

variable {α} in
lemma arrow_marker [Finite β] {g : Matrix β α (UltraGerm M.U ℂ)} (h : M.Small g) :
    Arrow g (marker M α) (marker M β) :=
  arrow_step_self M _ _ h

lemma marker_split :
    relabel (fun i => ComplexDigits.chart (M.N i) (M.N i) rfl α) (marker M α) =
      pack (anchor _ _ 0) (anchor _ _ 1) :=
  step_split M α (a := M.N) (b := M.N) (n := M.width) (fun _ => rfl)

lemma length_marker :
    (marker M α).length = M.mass (fun i => ComplexDigits (M.N i) α) := by
  rw [marker, length_step]
  simp [DigitScale.width]

end

/-! ### Box bounds -/

variable {M : DigitScale ι} [Finite α] {x y z : FullRegister M α} {d e : ι → ℕ}

lemma Boxed.band (h : Boxed d x) : Band 0 1 x :=
  ⟨zero_le_one, (band_step ..).lower.trans h.1, h.2.trans (band_step ..).upper⟩

lemma Boxed.enlarge (h : Boxed d x) (he : ∀ᶠ i in M.U, d i ≤ e i) : Boxed e x :=
  ⟨(step_anti _ _ _ (he.mono fun _ hi => Nat.add_le_add_left hi _)).trans h.1,
    h.2.trans (step_anti _ _ _ (he.mono fun _ hi => Nat.sub_le_sub_left hi _))⟩

lemma boxed_step {s : ι → ℕ}
    (hl : ∀ᶠ i in M.U, M.N i - d i ≤ s i) (hu : ∀ᶠ i in M.U, s i ≤ M.N i + d i) :
    Boxed (M := M) d (step M.toScaledFamily M.width α s) :=
  ⟨step_anti _ _ _ hu, step_anti _ _ _ hl⟩

lemma boxed_marker (M : DigitScale ι) (α : Type) [Finite α] (d) : Boxed d (marker M α) :=
  boxed_step (.of_forall fun _ => Nat.sub_le ..) (.of_forall fun _ => Nat.le_add_right ..)

lemma tight_marker (M : DigitScale ι) (α : Type) [Finite α] : Tight (marker M α) :=
  ⟨0, M.slack_zero, boxed_marker ..⟩

section
omit [DigitScale.Facts]
lemma Boxed.between (hx : Boxed d x) (hy : Boxed d y) (hl : x ≤ z) (hu : z ≤ y) :
    Boxed d z :=
  ⟨hx.1.trans hl, hu.trans hy.2⟩

lemma Boxed.inf (hx : Boxed d x) (hy : Boxed d y) : Boxed d (x ⊓ y) :=
  ⟨le_inf hx.1 hy.1, inf_le_left.trans hx.2⟩

lemma Boxed.sup (hx : Boxed d x) (hy : Boxed d y) : Boxed d (x ⊔ y) :=
  ⟨hx.1.trans le_sup_left, sup_le hx.2 hy.2⟩

lemma Boxed.geo (hx : Boxed d x) (hy : Boxed d y) (t) : Boxed d (x.geo y t) :=
  ⟨(geo_self _ t).symm.le.trans (geo_mono hx.1 hy.1 _),
    (geo_mono hx.2 hy.2 _).trans (geo_self _ _).le⟩
end

lemma Boxed.conj (h : Boxed d x) : Boxed d (conj x) :=
  ⟨(conj_step ..).symm.le.trans (conj_mono h.1), (conj_mono h.2).trans (conj_step ..).le⟩

lemma Tight.band (h : Tight x) : Band 0 1 x :=
  let ⟨_,_,hx⟩ := h
  hx.band

lemma Tight.common [Finite β] {y : FullRegister M β} (hx : Tight x) (hy : Tight y) :
    ∃ d, M.Slack d ∧ Boxed d x ∧ Boxed d y := by
  obtain ⟨d,hd,hx⟩ := hx
  obtain ⟨e,he,hy⟩ := hy
  exact ⟨d+e, hd.add he, hx.enlarge (.of_forall fun _ => Nat.le_add_right ..),
    hy.enlarge (.of_forall fun _ => Nat.le_add_left ..)⟩

lemma Tight.uniform {J : Type} [Finite J] {β : J → Type} [∀ j, Finite (β j)]
    {x : ∀ j, FullRegister M (β j)} (h : ∀ j, Tight (x j)) :
    ∃ d, M.Slack d ∧ ∀ j, Boxed d (x j) := by
  classical
  let := Fintype.ofFinite J
  choose d hd hx using h
  refine ⟨∑ j, d j, Finset.sum_induction d M.Slack (fun _ _ => DigitScale.Slack.add) M.slack_zero
    (fun j _ => hd j), fun j => (hx j).enlarge (.of_forall fun i => ?_)⟩
  rw [Finset.sum_apply]
  exact Finset.single_le_sum (f := fun j => d j i) (by intros; exact Nat.zero_le _) (Finset.mem_univ j)

lemma Tight.conj (h : Tight x) : Tight (conj x) :=
  let ⟨d,hd,hx⟩ := h
  ⟨d,hd,hx.conj⟩

lemma Tight.between (hx : Tight x) (hy : Tight y) (hl : x ≤ z) (hu : z ≤ y) :
    Tight z :=
  let ⟨d,hd,b,c⟩ := hx.common hy
  ⟨d,hd,b.between c hl hu⟩

lemma Tight.inf (hx : Tight x) (hy : Tight y) : Tight (x ⊓ y) :=
  let ⟨d,hd,b,c⟩ := hx.common hy
  ⟨d,hd,b.inf c⟩

lemma Tight.sup (hx : Tight x) (hy : Tight y) : Tight (x ⊔ y) :=
  let ⟨d,hd,b,c⟩ := hx.common hy
  ⟨d,hd,b.sup c⟩

lemma Tight.geo (hx : Tight x) (hy : Tight y) (t) : Tight (x.geo y t) :=
  let ⟨d,hd,b,c⟩ := hx.common hy
  ⟨d,hd,b.geo c _⟩

lemma Padded.band (h : Padded x) : Band 0 1 x :=
  let ⟨_,_,hx⟩ := h
  hx.band

lemma Padded.common [Finite β] {y : FullRegister M β} (hx : Padded x) (hy : Padded y) :
    ∃ d, M.Fringe d ∧ Boxed d x ∧ Boxed d y := by
  obtain ⟨d,hd,hx⟩ := hx
  obtain ⟨e,he,hy⟩ := hy
  exact ⟨d+e, hd.add he, hx.enlarge (.of_forall fun _ => Nat.le_add_right ..),
    hy.enlarge (.of_forall fun _ => Nat.le_add_left ..)⟩

lemma Padded.uniform {J : Type} [Finite J] {β : J → Type} [∀ j, Finite (β j)]
    {x : ∀ j, FullRegister M (β j)} (h : ∀ j, Padded (x j)) :
    ∃ d, M.Fringe d ∧ ∀ j, Boxed d (x j) := by
  classical
  let := Fintype.ofFinite J
  choose d hd hx using h
  refine ⟨∑ j, d j, Finset.sum_induction d M.Fringe (fun _ _ => DigitScale.Fringe.add) M.fringe_zero
    (fun j _ => hd j), fun j => (hx j).enlarge (.of_forall fun i => ?_)⟩
  rw [Finset.sum_apply]
  exact Finset.single_le_sum (f := fun j => d j i) (by intros; exact Nat.zero_le _) (Finset.mem_univ j)

lemma Padded.conj (h : Padded x) : Padded (conj x) :=
  let ⟨d,hd,hx⟩ := h
  ⟨d,hd,hx.conj⟩

lemma Padded.between (hx : Padded x) (hy : Padded y) (hl : x ≤ z) (hu : z ≤ y) :
    Padded z :=
  let ⟨d,hd,b,c⟩ := hx.common hy
  ⟨d,hd,b.between c hl hu⟩

lemma Padded.inf (hx : Padded x) (hy : Padded y) : Padded (x ⊓ y) :=
  let ⟨d,hd,b,c⟩ := hx.common hy
  ⟨d,hd,b.inf c⟩

lemma Padded.sup (hx : Padded x) (hy : Padded y) : Padded (x ⊔ y) :=
  let ⟨d,hd,b,c⟩ := hx.common hy
  ⟨d,hd,b.sup c⟩

lemma Padded.geo (hx : Padded x) (hy : Padded y) (t) : Padded (x.geo y t) :=
  let ⟨d,hd,b,c⟩ := hx.common hy
  ⟨d,hd,b.geo c _⟩

lemma padded_marker (M : DigitScale ι) (α : Type) [Finite α] : Padded (marker M α) :=
  (tight_marker ..).padded

lemma Padded.half (hx : Padded x) : Boxed M.half x :=
  let ⟨_,hd,b⟩ := hx
  b.enlarge hd.le_half

end FullRegister

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Register.PushPull
section

/-!
# PP rules for pushes, pulls, strips
-/

section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth MovingFlags Filter
open scoped Alphabet Matrix

variable {ι α β γ : Type}

open Growth.LimitState

variable [StateSpace.Facts] [DigitScale.Facts]
variable {M : DigitScale ι} {n : ι → ℕ}

namespace Register

variable [Finite α]

/-! ## Push and pull -/

section
variable [Finite β]
variable (g : Matrix β α (UltraGerm M.U ℂ))
variable (x : Register M.toScaledFamily n α) (y : Register M.toScaledFamily n β)

lemma arrow_push : Arrow g x (push g x) := map_back (M.quasi_q ..) _ _

lemma arrow_pull : Arrow g (pull g y) y := map_forward (M.quasi_q ..) _ _

lemma push_lower : anchor _ _ 0 ≤ push g x := le_back (M.quasi_q ..) _ _

lemma pull_upper : pull g y ≤ anchor _ _ 1 := forward_le (M.quasi_q ..) _ _

lemma D_push (x x' : Register M.toScaledFamily n α) : D (push g x) (push g x') ≤ D x x' :=
  D_back (M.quasi_q ..) _ _ _

lemma D_pull (y y' : Register M.toScaledFamily n β) : D (pull g y) (pull g y') ≤ D y y' :=
  D_forward (M.quasi_q ..) _ _ _

variable {x y}

lemma band_push {u} (hx : Band 0 u x) : Band 0 u (push g x) :=
  hx.back (M.quasi_q ..)

lemma band_pull {l} (hy : Band l 1 y) : Band l 1 (pull g y) :=
  hy.forward (M.quasi_q ..)

lemma push_mono {x' : Register M.toScaledFamily n α} (hx : x ≤ x') : push g x ≤ push g x' :=
  back_mono (M.quasi_q ..) hx _

lemma pull_mono {y' : Register M.toScaledFamily n β} (hy : y ≤ y') : pull g y ≤ pull g y' :=
  forward_mono (M.quasi_q ..) hy _

variable {g}

lemma push_le_iff : push g x ≤ y ↔ anchor _ _ 0 ≤ y ∧ Arrow g x y :=
  back_le (M.quasi_q ..)

lemma le_pull_iff : x ≤ pull g y ↔ Arrow g x y ∧ x ≤ anchor _ _ 1 :=
  le_forward (M.quasi_q ..)

lemma push_le (hy : anchor _ _ 0 ≤ y) : push g x ≤ y ↔ Arrow g x y :=
  push_le_iff.trans (and_iff_right hy)

lemma le_pull (hx : x ≤ anchor _ _ 1) : x ≤ pull g y ↔ Arrow g x y :=
  le_pull_iff.trans (and_iff_left hx)

lemma Arrow.push_le (a : Arrow g x y) (hy : anchor _ _ 0 ≤ y) : push g x ≤ y :=
  (Register.push_le hy).mpr a

lemma Arrow.le_pull (a : Arrow g x y) (hx : x ≤ anchor _ _ 1) : x ≤ pull g y :=
  (Register.le_pull hx).mpr a

end

lemma push_one [DecidableEq α] {x : Register M.toScaledFamily n α} (hx : anchor _ _ 0 ≤ x) :
    push 1 x = x :=
  le_antisymm ((Arrow.one x).push_le hx) (arrow_one.mp (arrow_push ..))

lemma pull_one [DecidableEq α] {x : Register M.toScaledFamily n α} (hx : x ≤ anchor _ _ 1) :
    pull 1 x = x :=
  le_antisymm (arrow_one.mp (arrow_pull ..)) ((Arrow.one x).le_pull hx)

section
variable [Fintype β] [Finite γ]
variable {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix γ β (UltraGerm M.U ℂ)}
variable {x : Register M.toScaledFamily n α} {z : Register M.toScaledFamily n γ}

lemma arrow_from_push (hg : M.Small g) (hh : M.Small h) (hz : anchor _ _ 0 ≤ z) :
    Arrow h (push g x) z ↔ Arrow (h * g) x z := by
  refine ⟨fun a => a.mul (arrow_push ..) hh hg, fun a => ?_⟩
  exact (map_to_back (M.quasi_q ..)).mpr
    ⟨(map_anchor (M.quasi_q ..) _).mono_left hz, a.map.of_near (M.q_mul n hh hg)⟩

lemma arrow_to_pull (hh : M.Small h) (hg : M.Small g) (hx : x ≤ anchor _ _ 1) :
    Arrow g x (pull h z) ↔ Arrow (h * g) x z := by
  refine ⟨fun a => (arrow_pull ..).mul a hh hg, fun a => ?_⟩
  exact (map_from_forward (M.quasi_q ..)).mpr
    ⟨a.map.of_near (M.q_mul n hh hg), (map_anchor (M.quasi_q ..) _).anti_right hx⟩

lemma push_mul (hh : M.Small h) (hg : M.Small g) (x : Register M.toScaledFamily n α) :
    push (h * g) x = push h (push g x) := by
  apply le_antisymm
  · rw [push_le (push_lower ..), ← arrow_from_push hg hh (push_lower ..)]
    exact arrow_push ..
  · rw [push_le (push_lower ..), arrow_from_push hg hh (push_lower ..)]
    exact arrow_push ..

lemma pull_mul (hh : M.Small h) (hg : M.Small g) (z : Register M.toScaledFamily n γ) :
    pull (h * g) z = pull g (pull h z) := by
  apply le_antisymm
  · rw [le_pull (pull_upper ..), arrow_to_pull hh hg (pull_upper ..)]
    exact arrow_pull ..
  · rw [le_pull (pull_upper ..), ← arrow_to_pull hh hg (pull_upper ..)]
    exact arrow_pull ..

end

section
variable [Finite β]
variable (g : Matrix β α (UltraGerm M.U ℂ))
variable (x : Register M.toScaledFamily n α) (y : Register M.toScaledFamily n β)

lemma conj_push :
    conj (push g x) = push (g.map (germConj M.U)) (conj x) := by
  apply le_antisymm
  · rw [conj_le_iff]
    rw [push_le (by rw [← conj_le_iff, conj_anchor]; exact push_lower ..), ← arrow_conj_iff, conj_conj]
    exact arrow_push ..
  · exact (arrow_push ..).conj.push_le (by rw [← conj_le_iff, conj_anchor]; exact push_lower ..)

lemma conj_pull :
    conj (pull g y) = pull (g.map (germConj M.U)) (conj y) := by
  apply le_antisymm
  · exact (arrow_pull ..).conj.le_pull (by rw [conj_le_iff, conj_anchor]; exact pull_upper ..)
  · rw [← conj_le_iff, le_pull (by rw [conj_le_iff, conj_anchor]; exact pull_upper ..),
      ← arrow_conj_iff, conj_conj]
    exact arrow_pull ..

end

/-! ## Strips -/

section
variable (s : α → ι → ℕ) (b : ι → ℕ) (x : Register M.toScaledFamily n α)

lemma map_strip :
    Map (fun i => ComplexDigits.slice (fun j => s j i) (b i)) x (strip s b x) :=
  map_forward (M.quasi_slice ..) _ _

lemma strip_upper : strip s b x ≤ anchor _ _ 1 :=
  forward_le (M.quasi_slice ..) _ _

lemma D_strip (x y : Register M.toScaledFamily n α) : D (strip s b x) (strip s b y) ≤ D x y :=
  D_forward (M.quasi_slice ..) _ _ _

variable {x}

lemma band_strip {l} (hx : Band l 1 x) : Band l 1 (strip s b x) :=
  hx.forward (M.quasi_slice ..)

lemma strip_mono {y : Register M.toScaledFamily n α} (hx : x ≤ y) : strip s b x ≤ strip s b y :=
  forward_mono (M.quasi_slice ..) hx _

variable {s b}

lemma le_strip {y : Register M.toScaledFamily b α} :
    y ≤ strip s b x ↔
      Map (fun i => ComplexDigits.slice (fun j => s j i) (b i)) x y ∧ y ≤ anchor _ _ 1 :=
  le_forward (M.quasi_slice ..)

lemma strip_anchor {u : ℝ} (hu : u ≤ 1) (hf : ∀ᶠ i in M.U, ∀ j, s j i + b i ≤ n i) :
    strip (B := M.toScaledFamily) (n := n) s b (anchor _ _ u) = anchor _ _ u := by
  refine le_antisymm (le_of_map_id ?_) (band_strip s b (band_anchor _ _ le_rfl hu)).lower
  exact ((map_strip ..).comp (map_anchor (M.quasi_injectAt b s n) u)).congr_eventually
    (hf.mono fun _ hi _ => ComplexDigits.slice_injectAt hi _)

lemma strip_own (hx : x ≤ anchor _ _ 1) : strip 0 n x = x := by
  have e (i) (z : ComplexDigits (n i) α) : ComplexDigits.slice (fun _ => 0) (n i) z = z :=
    funext fun _ => Prod.ext (Bits.cut_self _) (Bits.cut_self _)
  exact le_antisymm
    (le_of_map_id ((map_strip ..).congr e))
    (le_strip.mpr ⟨(map_self _).congr (fun i z => (e i z).symm), hx⟩)

variable (s b x)

lemma conj_strip : conj (strip s b x) = strip s b (conj x) := by
  have h (x : Register M.toScaledFamily n α) : conj (strip s b x) ≤ strip s b (conj x) := by
    rw [le_strip, conj_le_iff, conj_anchor]
    refine ⟨(map_from_relabel (.addEquiv _)).mpr ?_, strip_upper ..⟩
    exact ((map_conj _).comp (map_strip ..)).of_near (M.slice_bar ..)
  exact le_antisymm (h x) (conj_le_iff.mp (by simpa using h (conj x)))

lemma strip_strip (t : α → ι → ℕ) (c : ι → ℕ)
    (hf : ∀ᶠ i in M.U, ∀ j, t j i + c i ≤ b i) :
    strip t c (strip s b x) = strip (s + t) c x := by
  refine le_antisymm ?_ ?_
  · exact le_strip.mpr
      ⟨((map_strip ..).comp (map_strip ..)).congr_eventually
        (hf.mono fun _ hi _ => ComplexDigits.slice_slice _ _ _ hi), strip_upper ..⟩
  · refine le_strip.mpr ⟨(map_from_forward (M.quasi_slice ..)).mpr
      ⟨?_, (map_anchor (M.quasi_slice ..) 1).anti_right (strip_upper ..)⟩, strip_upper ..⟩
    exact (map_strip ..).congr_eventually (hf.mono fun _ hi _ => (ComplexDigits.slice_slice _ _ _ hi).symm)

end

end Register

/-! ### Digits supported below a cutoff -/

section
omit [StateSpace.Facts] [DigitScale.Facts]

namespace Bits

variable {n s : ℕ}

def Below (s : ℕ) (x : Bits n) : Prop := x.val < 2^s

lemma below (x : Bits n) : Below n x := ZMod.val_lt _

variable {x : Bits n}

lemma Below.cut_zero (h : Below s x) (b) : cut s b x = 0 := by
  rw [cut, Nat.div_eq_of_lt h, Nat.cast_zero]

lemma Below.cut (h : Below s x) (a b) : Below (s-a) (cut a b x) := by
  rw [Below, cut_val]
  apply (Nat.mod_le ..).trans_lt
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))

lemma Below.place {a} (h : Below (s-a) x) (b) : Below s (place a b x) := by
  rw [Below, Bits.place, ZMod.val_natCast]
  apply (Nat.mod_le ..).trans_lt
  rcases le_total a s with ha|ha
  · exact (Nat.mul_lt_mul_of_pos_left h (by positivity : 0 < 2^a)).trans_eq
      (by rw [← pow_add, Nat.add_sub_of_le ha])
  · rw [Below, Nat.sub_eq_zero_of_le ha, pow_zero, Nat.lt_one_iff] at h
    rw [h, mul_zero]
    positivity

end Bits

namespace ComplexDigits

variable {n s : ℕ}

def Below (s : ℕ) (x : ComplexDigits n α) : Prop :=
  ∀ i, Bits.Below s (x i).1 ∧ Bits.Below s (x i).2

lemma below (x : ComplexDigits n α) : Below n x :=
  fun _ => ⟨Bits.below _, Bits.below _⟩

variable {x : ComplexDigits n α}

lemma Below.cut_zero (h : Below s x) (b) : cut s b x = 0 :=
  funext fun i => Prod.ext ((h i).1.cut_zero _) ((h i).2.cut_zero _)

lemma Below.cut (h : Below s x) (a b) : Below (s-a) (cut a b x) :=
  fun i => ⟨(h i).1.cut .., (h i).2.cut ..⟩

lemma Below.place {a} (h : Below (s-a) x) (b) : Below s (place a b x) :=
  fun i => ⟨(h i).1.place _, (h i).2.place _⟩

lemma below_place (x : ComplexDigits n α) (b) : Below n (place 0 b x) :=
  Below.place (a := 0) (s := n) (below x) _

end ComplexDigits

end

namespace Register

section
variable (M n) (α : Type) [Finite α] (s a b : ι → ℕ)

lemma map_steps_cut :
    Map (fun i => ComplexDigits.cut (a i) (b i))
      (step M.toScaledFamily n α s) (step M.toScaledFamily b α (s-a)) :=
  map_steps (M.quasi_cut n a b α)
    (Scale.Thin.zero.congr fun _ _ =>
      ((ComplexDigits.below_place _ _).cut _ _ |>.cut_zero _).symm)

lemma map_steps_place :
    Map (fun i => ComplexDigits.place (a i) (n i))
      (step M.toScaledFamily b α (s-a)) (step M.toScaledFamily n α s) :=
  map_steps (M.quasi_place b a n α)
    (Scale.Thin.zero.congr fun i _ =>
      ((ComplexDigits.below_place _ _).place (a := a i) (s := s i) _ |>.cut_zero _).symm)

lemma strip_const_step (hf : ∀ᶠ i in M.U, a i + b i ≤ n i) :
    strip (fun _ => a) b (step M.toScaledFamily n α s) = step M.toScaledFamily b α (s-a) := by
  refine le_antisymm (le_of_map_id ?_) (le_strip.mpr ⟨map_steps_cut .., (band_step ..).upper⟩)
  exact ((map_strip ..).comp (map_steps_place ..)).congr_eventually
    (hf.mono fun _ h => ComplexDigits.cut_place h)

end

end Register

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Register.Radius
section

/-!
# Radii for matrices

A bit radius d suffices for g if dividing by 2^d makes g small;
see `DigitScale.Reach`. We translate growth bounds for entries
to radii and to step arrows.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth MovingFlags Filter
open scoped Alphabet Matrix

variable {ι α β γ : Type}

namespace DigitScale

variable (M : DigitScale ι)

lemma dy_congr {a b : ι → ℕ} (h : a =ᶠ[M.U] b) : M.dy a = M.dy b :=
  Germ.coe_eq.mpr (h.mono fun _ hi => congrArg _ hi)

lemma dy_sub {a b : ι → ℕ} (h : ∀ᶠ i in M.U, b i ≤ a i) :
    M.dy (a-b) = M.dy a / M.dy b := by
  rw [eq_div_iff (M.dy_ne_zero b), ← dy_add]
  exact M.dy_congr (h.mono fun _ hi => Nat.sub_add_cancel hi)

lemma sub_inv_dy (r : LogScale M.U) (a) : r.Sub ((M.dy a)⁻¹) :=
  r.sub_of_bounded (x := fun i => ((2:ℂ)^a i)⁻¹) 1 (.of_forall fun i => by
    rw [norm_inv, norm_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))

lemma sub_dy_div (r : LogScale M.U) {a b : ι → ℕ} (h : ∀ᶠ i in M.U, a i ≤ b i) :
    r.Sub (M.dy a / M.dy b) := by
  simpa only [dy_sub M h, inv_div] using M.sub_inv_dy r (b-a)

lemma bound_dy (r : LogScale M.U) (a) (c : ℝ) :
    r.Bound (M.dy a) (c * Real.log 2) ↔
      ∀ᶠ i in M.U, a i ≤ c * r.height i := by
  rw [dy, LogScale.bound_seqGerm]
  apply eventually_congr
  refine .of_forall fun i => ?_
  rw [norm_pow, Complex.norm_ofNat, ← Real.log_le_iff_le_exp (by positivity), Real.log_pow,
    mul_right_comm c, mul_le_mul_iff_left₀ (Real.log_pos (by norm_num))]

lemma mild_dy (r : LogScale M.U) (a) :
    r.Mild (M.dy a) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in M.U, a i ≤ c * r.height i := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rintro ⟨c,hc,h⟩
    exact ⟨c / Real.log 2, by positivity, by rwa [← bound_dy, div_mul_cancel₀ _ hl.ne']⟩
  · rintro ⟨c,hc,h⟩
    exact ⟨_, mul_pos hc hl, (M.bound_dy ..).mpr h⟩

lemma sub_dy (r : LogScale M.U) (a) :
    r.Sub (M.dy a) ↔ ∀ c : ℝ, ∀ᶠ i in M.U, c * a i ≤ r.height i := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro h c
    let b := max 1 c
    have hb : 0 < b := lt_of_lt_of_le one_pos (le_max_left ..)
    filter_upwards [(M.bound_dy r a b⁻¹).mp (h _ (by positivity))] with i hi
    rw [le_inv_mul_iff₀ hb] at hi
    exact (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)).trans hi
  · intro h c hc
    rw [← div_mul_cancel₀ c hl.ne', bound_dy]
    exact (h _).mono fun _ hi => (inv_mul_le_iff₀ (div_pos hc hl)).mp hi

lemma slack_iff (d) : M.Slack d ↔ M.K.Mild (M.dy d) := (M.mild_dy ..).symm

lemma fringe_iff (d) : M.Fringe d ↔ M.abyss.Sub (M.dy d) := (M.sub_dy M.abyss d).symm

lemma Slack.dy {M : DigitScale ι} {d} (h : M.Slack d) : M.K.Mild (M.dy d) :=
  (M.slack_iff d).mp h

lemma Fringe.dy {M : DigitScale ι} {d} (h : M.Fringe d) : M.abyss.Sub (M.dy d) :=
  (M.fringe_iff d).mp h

/-- A radius for g relative to small entries. -/
def Reach (d : ι → ℕ) (g : Matrix α β (UltraGerm M.U ℂ)) : Prop :=
  M.Small ((M.dy d)⁻¹ • g)

variable {M} {d e : ι → ℕ} {g : Matrix α β (UltraGerm M.U ℂ)}

lemma reach_zero : M.Reach 0 g ↔ M.Small g := by rw [Reach, dy_zero, inv_one, one_smul]

lemma Reach.mono (h : M.Reach d g) (he : ∀ᶠ i in M.U, d i ≤ e i) : M.Reach e g := by
  intro i j
  have hd := h i j
  rw [Matrix.smul_apply, smul_eq_mul] at hd ⊢
  rw [show (M.dy e)⁻¹ = M.dy d / M.dy e * (M.dy d)⁻¹ by
    rw [div_eq_inv_mul, mul_assoc, mul_inv_cancel₀ (M.dy_ne_zero d), mul_one], mul_assoc]
  exact (M.sub_dy_div _ he).mul hd

lemma Reach.ratio (h : M.Reach d g) {s t : ι → ℕ} (h' : ∀ᶠ i in M.U, t i + d i ≤ s i) :
    M.Small ((M.dy t / M.dy s) • g) := by
  rw [← inv_div, ← dy_sub M (h'.mono fun _ hi => (Nat.le_add_right ..).trans hi)]
  exact h.mono (h'.mono fun _ hi => by rw [Pi.sub_apply]; omega)

lemma Reach.arrow_step [StateSpace.Facts] [Facts] [Finite α] [Finite β]
    (h : M.Reach d g) (n : ι → ℕ) {s t : ι → ℕ} (h' : ∀ᶠ i in M.U, t i + d i ≤ s i) :
    Register.Arrow g (Register.step M.toScaledFamily n β s) (Register.step M.toScaledFamily n α t) :=
  Register.arrow_step M n (h.ratio h')

variable [Finite α] [Finite β]

lemma exists_reach {r : LogScale M.U} {q} (h : r.All q g) (one : r.Good q (1 : UltraGerm M.U ℂ)) :
    ∃ d, r.Good q (M.dy d) ∧ M.Reach d g := by
  obtain ⟨f,rfl⟩ := matrixGerm_surjective M.U g
  let F : Option (α × β) → ι → ℂ
    | none, _ => 1
    | some (a,b), i => f i a b
  have good : ∀ j, r.Good q (seqGerm M.U (F j))
    | none => one
    | some (a,b) => h a b
  obtain ⟨j,hj⟩ := Finite.exists_max fun j => seqGerm M.U (fun i => ‖F j i‖)
  choose d hd bd using fun i =>
    exists_nat_pow_near (le_max_left 1 ‖F j i‖) (show (1:ℝ) < 2 by norm_num)
  refine ⟨d, (good j).mono ?_, fun a b => ?_⟩
  · apply Germ.coe_le.mpr
    filter_upwards [Germ.coe_le.mp (hj none)] with i hi
    change ‖(1:ℂ)‖ ≤ _ at hi
    rw [norm_one] at hi
    rw [Function.comp_apply, norm_pow, Complex.norm_ofNat]
    exact (hd i).trans (max_le hi le_rfl)
  · refine M.K.log.sub_of_bounded (x := fun i => (2 ^ d i)⁻¹ * f i a b) 2 ?_
    filter_upwards [Germ.coe_le.mp (hj (some (a,b)))] with i hi
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, inv_mul_le_iff₀ (by positivity),
      ← pow_succ]
    exact hi.trans ((le_max_right ..).trans (bd i).le)

lemma Wide.reach (h : M.Wide g) : ∃ d, M.Fringe d ∧ M.Reach d g :=
  let ⟨d,hd,r⟩ := exists_reach h M.abyss.sub_one
  ⟨d,(M.fringe_iff d).mpr hd,r⟩

lemma Slim.reach (h : M.Slim g) : ∃ d, M.Slack d ∧ M.Reach d g :=
  let ⟨d,hd,r⟩ := exists_reach h M.K.mild_one
  ⟨d,(M.slack_iff d).mpr hd,r⟩

lemma Wide.reach_half (h : M.Wide g) : M.Reach M.half g :=
  let ⟨_,hd,r⟩ := h.reach
  r.mono hd.le_half

end DigitScale

variable [StateSpace.Facts] [DigitScale.Facts]
variable {M : DigitScale ι}

namespace FullRegister

open Register Growth.LimitState

variable [Finite α] [Finite β] {x : FullRegister M α} {y : FullRegister M β}
variable {g : Matrix β α (UltraGerm M.U ℂ)} {d e : ι → ℕ}

/-! ### Suppression -/

lemma arrow_boxed (hx : Boxed d x) (hy : Boxed e y) (hd : ∀ᶠ i in M.U, d i ≤ M.N i)
    (hg : M.Small (M.dy (d+e) • g)) :
    Arrow g x y := by
  refine Arrow.weaken (arrow_step M M.width ?_) hx.2 hy.1
  rw [M.dy_sub hd, M.dy_add, div_div_eq_mul_div, mul_assoc,
    mul_div_cancel_left₀ _ (M.dy_ne_zero _), mul_comm, ← M.dy_add]
  exact hg

lemma arrow_tiny (hx : Tight x) (hy : Tight y) (hg : M.K.All .tiny g) :
    Arrow g x y := by
  obtain ⟨d,hd,hx⟩ := hx
  obtain ⟨e,he,hy⟩ := hy
  exact arrow_boxed hx hy hd.fringe.le_N (fun i j =>
    (((hd.add he).dy.mul_tiny (hg i j)).toLow.stepDn M.sep).ofTiny)

lemma arrow_abyss (hx : Padded x) (hy : Padded y) (hg : M.abyss.All .low g) :
    Arrow g x y := by
  obtain ⟨d,hd,hx⟩ := hx
  obtain ⟨e,he,hy⟩ := hy
  exact arrow_boxed hx hy hd.le_N (fun i j =>
    (((hd.add he).dy.mul_low (hg i j)).stepDn M.deep_log).ofTiny)

end FullRegister

namespace Register

open Growth.LimitState

variable [Finite α]

lemma arrow_iff_of_sub [Finite β] {n} {x : Register M.toScaledFamily n α} {y : Register M.toScaledFamily n β}
    {g h : Matrix β α (UltraGerm M.U ℂ)} (hd : Arrow (g - h) x y) :
    Arrow g x y ↔ Arrow h x y :=
  ⟨fun a => by simpa only [sub_sub_cancel] using a.sub hd,
    fun a => by simpa only [sub_add_cancel] using hd.add a⟩

/-! ### Composition between step bounds -/

variable [Fintype β] [Finite γ]
variable {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix γ β (UltraGerm M.U ℂ)}

lemma arrow_mul_iff {n s t : ι → ℕ}
    {x : Register M.toScaledFamily n α} {z : Register M.toScaledFamily n γ}
    (hh : M.Small ((M.dy t / M.dy n) • h)) (hg : M.Reach s g)
    (hx : x ≤ step M.toScaledFamily n α s) (hz : step M.toScaledFamily n γ t ≤ z) :
    Arrow (h * g) x z ↔ Map (fun i w => q n g i (q n h i w)) z x := by
  have err := (map_steps ((M.quasi_q ..).sub ((M.quasi_q ..).comp (M.quasi_q ..)))
    (M.blockThin_error hg hh)).weaken hz hx
  exact ⟨fun a => (a.map.sub err).congr (fun _ _ => sub_sub_cancel ..),
    fun a => (err.add a).congr (fun _ _ => sub_add_cancel ..)⟩

lemma Arrow.mul_steps {n s t : ι → ℕ}
    {x : Register M.toScaledFamily n α} {y : Register M.toScaledFamily n β} {z : Register M.toScaledFamily n γ}
    (b : Arrow h y z) (a : Arrow g x y)
    (hh : M.Small ((M.dy t / M.dy n) • h)) (hg : M.Reach s g)
    (hx : x ≤ step M.toScaledFamily n α s) (hz : step M.toScaledFamily n γ t ≤ z) :
    Arrow (h * g) x z :=
  (arrow_mul_iff hh hg hx hz).mpr (a.map.comp b.map)

variable {x : FullRegister M α} {y : FullRegister M β} {z : FullRegister M γ}

lemma arrow_mul_wide_iff (hh : M.Wide h) (hg : M.Wide g)
    (hx : x ≤ step M.toScaledFamily M.width α (M.N - M.half))
    (hz : step M.toScaledFamily M.width γ (M.N + M.half) ≤ z) :
    Arrow (h * g) x z ↔ Map (fun i w => q M.width g i (q M.width h i w)) z x := by
  refine arrow_mul_iff (hh.reach_half.ratio (.of_forall fun i => ?_))
    (hg.reach_half.mono (.of_forall fun i => ?_)) hx hz
  · rw [Pi.add_apply, DigitScale.width, DigitScale.half]; omega
  · rw [Pi.sub_apply, DigitScale.half]; omega

lemma Arrow.mul_wide (b : Arrow h y z) (a : Arrow g x y)
    (hh : M.Wide h) (hg : M.Wide g)
    (hx : x.Padded) (hz : z.Padded) : Arrow (h * g) x z :=
  (arrow_mul_wide_iff hh hg hx.half.2 hz.half.1).mpr (a.map.comp b.map)

end Register

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Register.StepGrading
section

/-!
# Bit grades at and around steps

The step on a register is cold on low bits and hot on high bits.
Using the step strip calculation we deduce both grades.
In the ambient band, for registers comparable to the step one grade determines the full register (split).

-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth
open scoped Alphabet

variable {ι α : Type}

lemma ComplexDigits.place_eq_high {a b n} (e : n = a+b) (x : ComplexDigits b α) :
    place a n x = high (by omega) x :=
  funext fun _ => Prod.ext (Bits.place_eq_high e _) (Bits.place_eq_high e _)

lemma ComplexDigits.cut_high {a b n} (e : n = a+b) (x : ComplexDigits b α) :
    cut a b (high (by omega) x : ComplexDigits n α) = x := by
  rw [← place_eq_high e, cut_place e.ge]

namespace Register

open Growth.LimitState Filter

variable [StateSpace.Facts] [DigitScale.Facts]
variable {M : DigitScale ι} [Finite α]
variable {n m a b : ι → ℕ}

omit [StateSpace.Facts] in
lemma qIso_bitsChart (M : DigitScale ι) (α : Type) [Finite α] (e : n = a+b) :
    M.QuasiAdditiveEquiv (bitsChart α e) :=
  M.qiso_chart _ _ _ (congrFun e) α

lemma lowBits_step (h : m ≤ n) (s : ι → ℕ) :
    lowBits m (step M.toScaledFamily n α s) = step _ _ _ s := by
  rw [← strip_zero h (band_step ..).upper, strip_const_step, show s - 0 = s by ext; simp]
  exact .of_forall fun i => by simpa using h i

lemma strip_tail_le_highBits (e : n = a+b) (x : Register M.toScaledFamily n α) :
    strip (fun _ => a) b x ≤ highBits b x :=
  le_of_map_id (((map_strip ..).comp (map_high (by rw [e]; exact le_add_self) x)).congr
    (fun i => ComplexDigits.cut_high (congrFun e i)))

lemma highBits_step (h : m ≤ n) (s : ι → ℕ) :
    highBits m (step M.toScaledFamily n α s) = step _ _ _ (s - (n - m)) := by
  have e := eq_sub_add_bits h
  apply le_antisymm
  · exact (highBits_le h).mpr ((map_steps_place ..).congr (fun i => ComplexDigits.place_eq_high (congrFun e i)))
  · simpa only [strip_const_step _ _ _ _ _ _ (.of_forall (congrFun e · |>.ge))] using
      strip_tail_le_highBits e (step M.toScaledFamily n α s)

variable {x : Register M.toScaledFamily n α}

lemma lowBits_below (h : a ≤ n) (hx : x.Band 0 1) (h' : x ≤ step _ _ _ a) :
    lowBits a x = anchor _ _ 0 :=
  le_antisymm ((lowBits_mono h h').trans_eq ((lowBits_step h _).trans (step_full ..)))
    (hx.lowBits h).lower

lemma highBits_above (e : n = a+b) (hx : x.Band 0 1) (h' : step _ _ _ a ≤ x) :
    highBits b x = anchor _ _ 1 := by
  have h : b ≤ n := by rw [e]; exact le_add_self
  refine le_antisymm (hx.highBits h).upper (le_trans ?_ (highBits_mono h h'))
  rw [highBits_step h,show a - (n-b) = 0 by rw [e]; ext; simp,step_zero]

lemma split_below (e : n = a+b) (hx : x.Band 0 1) (h : x ≤ step _ _ _ a) :
    relabel (bitsChart α e) x = pack (anchor _ _ 0) (highBits b x) := by
  have q := qIso_bitsChart M α e
  refine eq_of_length_le ((relabel_le q).mpr ?_) ?_
  · rw [map_from_pack q.symm.quasi]
    exact ⟨(le_step.mp h).1.congr (fun _ _ => (ComplexDigits.chart_symm_low_place ..).symm),
      (map_high (by rw [e]; exact le_add_self) x).congr (fun _ _ => (ComplexDigits.chart_incl ..).symm)⟩
  · rw [length_pack,length_relabel q,
      ← lowBits_below (by rw [e]; exact le_self_add) hx h,length_bits e]

lemma split_above (e : n = a+b) (hx : x.Band 0 1) (h : step _ _ _ a ≤ x) :
    relabel (bitsChart α e) x = pack (lowBits a x) (anchor _ _ 1) := by
  refine relabel_eq_of_length (qIso_bitsChart M α e) ?_ ?_
  · have : b = n-a := by rw [e]; ext; simp
    subst b
    rw [map_to_pack]
    exact ⟨map_low (by exact le_self_add.trans e.ge) x, (step_le.mp h).2⟩
  · rw [length_pack, ← highBits_above e hx h,length_bits e]

lemma strip_tail_below (e : n = a+b) (hx : x.Band 0 1) (h : x ≤ step _ _ _ a) :
    strip (fun _ => a) b x = highBits b x := by
  apply le_antisymm (strip_tail_le_highBits e _)
  refine le_strip.mpr ⟨?_, (hx.highBits (by rw [e]; exact le_add_self)).upper⟩
  have hm := map_relabel (qIso_bitsChart M α e) x
  rw [split_below e hx h, map_to_pack] at hm
  exact hm.2

end Register
end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Register.BasisChange
section

/-!
# Change of basis for registers

For matrix g and inverse h, both small, pushing by g acts by lattice
isometry on the 0-1 band. (Even without an upper cap, if desired.)
This step does not require padding or full plate width.

For padded x and wide GL g (inverse h), we characterize transport y = turn g x
by mutual arrows: g from x to y, h from y to x. This gives an isometric
action respecting length differences.

One-way operations (non-GL) still use push and pull. Turn is push truncating
from below by a step; in general for non-GL it need not be padded.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

open OAI.Analysis.MatrixNorm

open Growth MovingFlags Filter
open scoped Alphabet Matrix

variable {ι α β γ : Type}

open Growth.LimitState

variable [StateSpace.Facts] [DigitScale.Facts]
variable {M : DigitScale ι} {n : ι → ℕ}

/-! ## Small GL -/

namespace Register

/-! ### General push and pull -/

section
variable [Finite α] [Finite β]
variable (g : Matrix β α (UltraGerm M.U ℂ))

lemma push_anchor_zero (n : ι → ℕ) :
    push (B := M.toScaledFamily) (n := n) g (anchor _ _ 0) = anchor _ _ 0 :=
  le_antisymm ((arrow_anchor ..).push_le le_rfl) (push_lower ..)

lemma pull_anchor_one (n : ι → ℕ) :
    pull (B := M.toScaledFamily) (n := n) g (anchor _ _ 1) = anchor _ _ 1 :=
  le_antisymm (pull_upper ..) ((arrow_anchor ..).le_pull le_rfl)

lemma length_push_le {x : Register M.toScaledFamily n α} (hx : anchor _ _ 0 ≤ x) :
    (push g x).length ≤ x.length := by
  have := D_push g x (anchor _ _ 0)
  rw [push_anchor_zero, D_of_le hx, D_of_le (push_lower ..), length_anchor, length_anchor] at this
  simpa using this

lemma push_sup (x x' : Register M.toScaledFamily n α) :
    push g (x ⊔ x') = push g x ⊔ push g x' :=
  le_antisymm
    (((arrow_push ..).sup (arrow_push ..)).push_le ((push_lower ..).trans le_sup_left))
    (sup_le (push_mono _ le_sup_left) (push_mono _ le_sup_right))

lemma pull_inf (y y' : Register M.toScaledFamily n β) :
    pull g (y ⊓ y') = pull g y ⊓ pull g y' :=
  le_antisymm
    (le_inf (pull_mono _ inf_le_left) (pull_mono _ inf_le_right))
    (((arrow_pull ..).inf (arrow_pull ..)).le_pull (inf_le_left.trans (pull_upper ..)))

lemma push_neg (x : Register M.toScaledFamily n α) : push (-g) x = push g x :=
  le_antisymm
    ((arrow_push ..).neg.push_le (push_lower ..))
    ((arrow_neg_iff.mp (arrow_push ..)).push_le (push_lower ..))

lemma pull_neg (y : Register M.toScaledFamily n β) : pull (-g) y = pull g y :=
  le_antisymm
    ((arrow_neg_iff.mp (arrow_pull ..)).le_pull (pull_upper ..))
    ((arrow_pull ..).neg.le_pull (pull_upper ..))

lemma Maxwell.push {x : Register M.toScaledFamily n α} {g : Matrix β α (UltraGerm M.U ℂ)}
    (hx : Maxwell M x) (hg : M.Small g) :
    Maxwell M (push g x) := by
  intro z hz d
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  classical
  rw [arrow_from_push hg hz.smul_one (push_lower ..)]
  simpa only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] using
    (arrow_push ..).mul (hx z hz) hg hz.smul_one

lemma Maxwell.pull {y : Register M.toScaledFamily n β} {g : Matrix β α (UltraGerm M.U ℂ)}
    (hy : Maxwell M y) (hg : M.Small g) :
    Maxwell M (pull g y) := by
  intro z hz d
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  classical
  rw [arrow_to_pull hg hz.smul_one (pull_upper ..)]
  simpa only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] using
    (hy z hz).mul (arrow_pull ..) hz.smul_one hg

end

/-! ### Small GL -/

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix α β (UltraGerm M.U ℂ)}
variable (e : M.SmallGL g h)
include e
variable {x x' : Register M.toScaledFamily n α} {y : Register M.toScaledFamily n β}

lemma push_push (hx : anchor _ _ 0 ≤ x) : push h (push g x) = x := by
  rw [← push_mul e.bwd e.fwd, e.left, push_one hx]

lemma arrow_push_inv (hx : anchor _ _ 0 ≤ x) : Arrow h (push g x) x := by
  simpa only [push_push e hx] using arrow_push h (push g x)

lemma le_push (hx : anchor _ _ 0 ≤ x) :
    y ≤ push g x ↔ Arrow h y x :=
  ⟨fun h => (arrow_push_inv e hx).weaken h le_rfl,
    fun a => by simpa only [e.right, arrow_one] using (arrow_push ..).mul a e.fwd e.bwd⟩

lemma push_eq_iff (hx : anchor _ _ 0 ≤ x) (hy : anchor _ _ 0 ≤ y) :
    push g x = y ↔ Arrow g x y ∧ Arrow h y x :=
  le_antisymm_iff.trans (and_congr (push_le hy) (le_push e hx))

lemma push_le_push (hx' : anchor _ _ 0 ≤ x') :
    push g x ≤ push g x' ↔ x ≤ x' := by
  rw [le_push e hx', arrow_from_push e.fwd e.bwd hx', e.left, arrow_one]

lemma push_inj (hx : anchor _ _ 0 ≤ x) (hx' : anchor _ _ 0 ≤ x') :
    push g x = push g x' ↔ x = x' :=
  ⟨fun E => by rw [← push_push e hx, ← push_push e hx', E], congrArg _⟩

lemma push_eq_pull (hx : Band 0 1 x) : push g x = pull h x :=
  le_antisymm
    ((arrow_push_inv e hx.lower).le_pull (band_push g hx).upper)
    ((le_push e hx.lower).mpr (arrow_pull ..))

lemma pull_pull (hx : x ≤ anchor _ _ 1) : pull g (pull h x) = x := by
  rw [← pull_mul e.bwd e.fwd, e.left, pull_one hx]

lemma D_push_eq (hx : anchor _ _ 0 ≤ x) (hx' : anchor _ _ 0 ≤ x') :
    D (push g x) (push g x') = D x x' := by
  refine le_antisymm (D_push ..) ?_
  simpa only [push_push e hx, push_push e hx'] using D_push h (push g x) (push g x')

lemma length_push (hx : anchor _ _ 0 ≤ x) : (push g x).length = x.length :=
  le_antisymm (length_push_le g hx) (by
    simpa only [push_push e hx] using length_push_le h (push_lower g x))

lemma push_inf (hx : anchor _ _ 0 ≤ x) (hx' : anchor _ _ 0 ≤ x') :
    push g (x ⊓ x') = push g x ⊓ push g x' :=
  (push_eq_iff e (le_inf hx hx') (le_inf (push_lower ..) (push_lower ..))).mpr
    ⟨(arrow_push ..).inf (arrow_push ..),
      (arrow_push_inv e hx).inf (arrow_push_inv e hx')⟩

lemma push_geo (hx : anchor _ _ 0 ≤ x) (hx' : anchor _ _ 0 ≤ x') (t) :
    push g (x.geo x' t) = (push g x).geo (push g x') t := by
  rw [push_eq_iff e
    ((geo_self _ t).symm.le.trans (geo_mono hx hx' t))
    ((geo_self _ t).symm.le.trans (geo_mono (push_lower ..) (push_lower ..) t))]
  exact ⟨(arrow_push ..).geo (arrow_push ..) _,
    (arrow_push_inv e hx).geo (arrow_push_inv e hx') _⟩

lemma push_anchor (n : ι → ℕ) {t : ℝ} (ht : 0 ≤ t) :
    push (B := M.toScaledFamily) (n := n) g (anchor _ _ t) = anchor _ _ t :=
  (push_eq_iff e (anchor_mono ht) (anchor_mono ht)).mpr
    ⟨arrow_anchor .., arrow_anchor ..⟩

lemma push_step (n s : ι → ℕ) :
    push g (step M.toScaledFamily n α s) = step M.toScaledFamily n β s :=
  (push_eq_iff e (band_step ..).lower (band_step ..).lower).mpr
    ⟨arrow_step_self M n s e.fwd, arrow_step_self M n s e.bwd⟩

lemma maxwell_push_iff (hx : anchor _ _ 0 ≤ x) :
    Maxwell M (push g x) ↔ Maxwell M x :=
  ⟨fun h => push_push e hx ▸ h.push e.bwd, fun h => h.push e.fwd⟩

lemma arrow_from_push_gl [Finite γ] {z : Register M.toScaledFamily n γ} {p : Matrix γ β (UltraGerm M.U ℂ)}
    (hx : anchor _ _ 0 ≤ x) (hp : M.Small p) :
    Arrow p (push g x) z ↔ Arrow (p * g) x z :=
  ⟨fun a => a.mul (arrow_push ..) hp e.fwd,
    fun a => by simpa only [Matrix.mul_assoc, e.right, Matrix.mul_one]
      using a.mul (arrow_push_inv e hx) (hp.mul e.fwd) e.bwd⟩

lemma arrow_to_push [Finite γ] {z : Register M.toScaledFamily n γ} {p : Matrix β γ (UltraGerm M.U ℂ)}
    (hx : anchor _ _ 0 ≤ x) (hp : M.Small p) :
    Arrow p z (push g x) ↔ Arrow (h * p) z x :=
  ⟨fun a => (arrow_push_inv e hx).mul a e.bwd hp,
    fun a => by simpa only [← Matrix.mul_assoc, e.right, Matrix.one_mul]
      using (arrow_push ..).mul a e.fwd (e.bwd.mul hp)⟩

end Register

namespace FullRegister

open Register

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix α β (UltraGerm M.U ℂ)}

variable {x : FullRegister M α}

lemma push_marker (e : M.SmallGL g h) :
    push g (marker M α) = marker M β :=
  push_step e _ _

lemma Boxed.push {d} (hx : Boxed d x) (e : M.SmallGL g h) :
    Boxed d (push g x) :=
  ⟨(push_step e _ _).symm.le.trans (push_mono g hx.1),
    (push_mono g hx.2).trans (push_step e _ _).le⟩

lemma Tight.push (hx : Tight x) (e : M.SmallGL g h) :
    Tight (push g x) :=
  let ⟨d,hd,h⟩ := hx
  ⟨d,hd,h.push e⟩

lemma Padded.push (hx : Padded x) (e : M.SmallGL g h) :
    Padded (push g x) :=
  let ⟨d,hd,h⟩ := hx
  ⟨d,hd,h.push e⟩

lemma turn_eq_push (e : M.SmallGL g h) (hx : Padded x) :
    turn g x = push g x :=
  sup_eq_left.mpr (hx.push e).half.1

end FullRegister
/-! ## Wide GL -/

namespace FullRegister

open Register Growth.LimitState

section

variable [Finite α] [Finite β]
variable {g : Matrix β α (UltraGerm M.U ℂ)}
variable {x x' : FullRegister M α} {y : FullRegister M β}

omit [DigitScale.Facts] in
lemma step_le_turn (g : Matrix β α (UltraGerm M.U ℂ)) (x : FullRegister M α) :
    step M.toScaledFamily M.width β (M.N + M.half) ≤ turn g x := le_sup_right

lemma arrow_turn (g : Matrix β α (UltraGerm M.U ℂ)) (x : FullRegister M α) :
    Arrow g x (turn g x) :=
  (arrow_push ..).weaken le_rfl le_sup_left

lemma turn_le (hy : Padded y) : turn g x ≤ y ↔ Arrow g x y := by
  rw [turn, sup_le_iff, and_iff_left hy.half.1, push_le hy.band.lower]

lemma turn_one [DecidableEq α] (hx : Padded x) : turn 1 x = x :=
  le_antisymm ((turn_le hx).mpr (.one _)) (arrow_one.mp (arrow_turn ..))

variable (g)

lemma turn_mono (hx : x ≤ x') : turn g x ≤ turn g x' :=
  sup_le_sup (push_mono _ hx) le_rfl

lemma D_turn_le (x x' : FullRegister M α) : D (turn g x) (turn g x') ≤ D x x' :=
  (D_sup_right ..).trans (D_push ..)

lemma band_turn (hx : Band 0 1 x) : Band 0 1 (turn g x) :=
  (band_push g hx).sup (band_step ..)

lemma conj_turn (x : FullRegister M α) :
    conj (turn g x) = turn (g.map (germConj M.U)) (conj x) := by
  rw [turn, turn, conj_sup, conj_push, conj_step]

lemma turn_sup (x x' : FullRegister M α) :
    turn g (x ⊔ x') = turn g x ⊔ turn g x' := by
  rw [turn, push_sup, turn, turn, sup_sup_sup_comm (push _ _)
    (step ..) (push _ _) (step ..), sup_idem]

lemma turn_neg (x : FullRegister M α) : turn (-g) x = turn g x := by
  rw [turn, push_neg, turn]

variable {g}
variable {d c : ι → ℕ}

lemma boxed_add (M : DigitScale ι) (α : Type) [Finite α] (d) :
    Boxed (M := M) d (step M.toScaledFamily M.width α (M.N + d)) :=
  boxed_step (.of_forall fun _ => (Nat.sub_le ..).trans (Nat.le_add_right ..))
    (.of_forall fun _ => le_rfl)

lemma boxed_sub (M : DigitScale ι) (α : Type) [Finite α] (d) :
    Boxed (M := M) d (step M.toScaledFamily M.width α (M.N - d)) :=
  boxed_step (.of_forall fun _ => le_rfl)
    (.of_forall fun _ => (Nat.sub_le ..).trans (Nat.le_add_right ..))

lemma padded_add (α : Type) [Finite α] (hd : M.Fringe d) :
    Padded (M := M) (step M.toScaledFamily M.width α (M.N + d)) :=
  ⟨d,hd,boxed_add ..⟩

lemma padded_sub (α : Type) [Finite α] (hd : M.Fringe d) :
    Padded (M := M) (step M.toScaledFamily M.width α (M.N - d)) :=
  ⟨d,hd,boxed_sub ..⟩

lemma step_arrow_in (hy : Boxed d y) (hg : M.Reach c g) :
    Arrow g (step M.toScaledFamily M.width α (M.N + (d+c))) y :=
  Arrow.weaken (hg.arrow_step _ (.of_forall fun _ => (Nat.add_assoc ..).le)) le_rfl hy.1

lemma step_arrow_out (hx : Boxed d x) (hg : M.Reach c g) (hdc : M.Fringe (d+c)) :
    Arrow g x (step M.toScaledFamily M.width β (M.N - (d+c))) := by
  refine Arrow.weaken (hg.arrow_step _ (hdc.le_N.mono fun i hi => ?_)) hx.2 le_rfl
  simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
  omega

lemma arrow_lower (hg : M.Wide g) (hy : Padded y) :
    Arrow g (step M.toScaledFamily M.width α (M.N + M.half)) y :=
  let ⟨_,hd,hy⟩ := hy
  let ⟨_,hc,r⟩ := hg.reach
  (step_arrow_in hy r).weaken (padded_add α (hd.add hc)).half.1 le_rfl

lemma arrow_upper (hg : M.Wide g) (hx : Padded x) :
    Arrow g x (step M.toScaledFamily M.width β (M.N - M.half)) :=
  let ⟨_,hd,hx⟩ := hx
  let ⟨_,hc,r⟩ := hg.reach
  (step_arrow_out hx r (hd.add hc)).weaken le_rfl (padded_sub β (hd.add hc)).half.2

end

section
variable [Finite α] [Fintype β] [Finite γ]
variable {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix γ β (UltraGerm M.U ℂ)}
variable {x : FullRegister M α} {z : FullRegister M γ}

lemma arrow_from_turn (hg : M.Wide g) (hh : M.Wide h)
    (hx : Padded x) (hz : Padded z) :
    Arrow h (turn g x) z ↔ Arrow (h * g) x z := by
  refine ⟨fun a => a.mul_wide (arrow_turn ..) hh hg hx hz, fun a => ?_⟩
  exact map_to_sup.mpr
    ⟨(map_to_back (M.quasi_q ..)).mpr
      ⟨(map_anchor (M.quasi_q ..) 0).mono_left hz.band.lower,
        (arrow_mul_wide_iff hh hg hx.half.2 hz.half.1).mp a⟩,
      (arrow_lower hh hz).map⟩

end

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix α β (UltraGerm M.U ℂ)}
variable (e : M.WideGL g h)
include e
variable {x x' : FullRegister M α} {y : FullRegister M β}

lemma arrow_turn_inv (hx : Padded x) : Arrow h (turn g x) x := by
  rw [arrow_from_turn e.fwd e.bwd hx hx, e.left, arrow_one]

lemma le_turn (hx : Padded x) (hy : Padded y) :
    y ≤ turn g x ↔ Arrow h y x := by
  refine ⟨fun h => (arrow_turn_inv e hx).weaken h le_rfl, fun a => ?_⟩
  rw [← arrow_one, ← e.right,
    arrow_mul_wide_iff e.fwd e.bwd hy.half.2 (step_le_turn ..)]
  exact a.map.comp (arrow_turn ..).map

/-- Characterization by mutual arrows. -/
lemma turn_eq_iff (hx : Padded x) (hy : Padded y) :
    turn g x = y ↔ Arrow g x y ∧ Arrow h y x :=
  le_antisymm_iff.trans (and_congr (turn_le hy) (le_turn e hx hy))

omit e in
lemma Boxed.turn {d c} (hx : Boxed d x) (hd : M.Fringe d)
    (e : M.WideGL g h) (hc : M.Fringe c)
    (rg : M.Reach c g) (rh : M.Reach c h) :
    Boxed (d+c) (turn g x) :=
  ⟨(le_turn e ⟨d,hd,hx⟩ (padded_add β (hd.add hc))).mpr (step_arrow_in hx rh),
    (turn_le (padded_sub β (hd.add hc))).mpr (step_arrow_out hx rg (hd.add hc))⟩

omit e in
lemma Padded.turn (hx : Padded x) (e : M.WideGL g h) : Padded (turn g x) :=
  let ⟨d,hd,hx⟩ := hx
  let ⟨a,ha,rg⟩ := DigitScale.Wide.reach e.fwd
  let ⟨b,hb,rh⟩ := DigitScale.Wide.reach e.bwd
  ⟨d+(a+b), hd.add (ha.add hb), hx.turn hd e (ha.add hb)
    (rg.mono (.of_forall fun _ => Nat.le_add_right ..))
    (rh.mono (.of_forall fun _ => Nat.le_add_left ..))⟩

omit e in
lemma Tight.turn (hx : Tight x) (e : M.SlimGL g h) : Tight (turn g x) :=
  let ⟨d,hd,hx⟩ := hx
  let ⟨a,ha,rg⟩ := DigitScale.Slim.reach e.fwd
  let ⟨b,hb,rh⟩ := DigitScale.Slim.reach e.bwd
  ⟨d+(a+b), hd.add (ha.add hb), hx.turn hd.fringe e.wide (ha.add hb).fringe
    (rg.mono (.of_forall fun _ => Nat.le_add_right ..))
    (rh.mono (.of_forall fun _ => Nat.le_add_left ..))⟩

/-! ### Action -/

lemma turn_turn (hx : Padded x) : turn h (turn g x) = x :=
  (turn_eq_iff e.symm (hx.turn e) hx).mpr ⟨arrow_turn_inv e hx, arrow_turn ..⟩

lemma turn_inj (hx : Padded x) (hx' : Padded x') :
    turn g x = turn g x' ↔ x = x' :=
  ⟨fun E => by rw [← turn_turn e hx, ← turn_turn e hx', E], congrArg _⟩

lemma turn_mul [Fintype γ] [DecidableEq γ]
    {p : Matrix α γ (UltraGerm M.U ℂ)} {q : Matrix γ α (UltraGerm M.U ℂ)}
    (e' : M.WideGL p q) {z : FullRegister M γ} (hz : Padded z) :
    turn (g * p) z = turn g (turn p z) :=
  let hp := hz.turn e'
  let hg := hp.turn e
  (turn_eq_iff (e.mul e') hz hg).mpr
    ⟨(arrow_turn ..).mul_wide (arrow_turn ..) e.fwd e'.fwd hz hg,
      (arrow_turn_inv e' hz).mul_wide (arrow_turn_inv e hp) e'.bwd e.bwd hg hz⟩

lemma arrow_to_turn [Finite γ]
    {p : Matrix β γ (UltraGerm M.U ℂ)} (hp : M.Wide p)
    {z : FullRegister M γ} (hz : Padded z) (hx : Padded x) :
    Arrow p z (turn g x) ↔ Arrow (h * p) z x :=
  ⟨fun a => (arrow_turn_inv e hx).mul_wide a e.bwd hp hz hx,
    fun a => by
      simpa only [← Matrix.mul_assoc, e.right, Matrix.one_mul] using
        (arrow_turn ..).mul_wide a e.fwd (e.bwd.mul hp) hz (hx.turn e)⟩

lemma turn_le_turn (hx : Padded x) (hx' : Padded x') :
    turn g x ≤ turn g x' ↔ x ≤ x' := by
  rw [turn_le (hx'.turn e), arrow_to_turn e e.fwd hx hx', e.left, arrow_one]

lemma turn_inf (hx : Padded x) (hx' : Padded x') :
    turn g (x ⊓ x') = turn g x ⊓ turn g x' :=
  (turn_eq_iff e (hx.inf hx') ((hx.turn e).inf (hx'.turn e))).mpr
    ⟨(arrow_turn ..).inf (arrow_turn ..),
      (arrow_turn_inv e hx).inf (arrow_turn_inv e hx')⟩

lemma turn_geo (hx : Padded x) (hx' : Padded x') (t) :
    turn g (x.geo x' t) = (turn g x).geo (turn g x') t :=
  (turn_eq_iff e (hx.geo hx' t) ((hx.turn e).geo (hx'.turn e) t)).mpr
    ⟨(arrow_turn ..).geo (arrow_turn ..) _,
      (arrow_turn_inv e hx).geo (arrow_turn_inv e hx') _⟩

lemma D_turn (hx : Padded x) (hx' : Padded x') :
    D (turn g x) (turn g x') = D x x' :=
  le_antisymm (D_turn_le ..)
    (by simpa only [turn_turn e hx, turn_turn e hx'] using D_turn_le h (turn g x) (turn g x'))

lemma length_turn_sub (hx : Padded x) (hx' : Padded x') :
    (turn g x).length - (turn g x').length = x.length - x'.length := by
  rw [← D_sub, D_turn e hx hx', D_turn e hx' hx, D_sub]

end FullRegister

lemma Register.Maxwell.turn
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix α β (UltraGerm M.U ℂ)}
    {x : FullRegister M α} (hm : Maxwell M x) (hx : x.Padded)
    (e : M.WideGL g h) : Maxwell M (FullRegister.turn g x) := by
  rw [maxwell_iff]
  intro z hz
  rw [FullRegister.arrow_from_turn e.fwd (DigitScale.Small.wide hz.smul_one) hx (hx.turn e)]
  simpa only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] using
    (FullRegister.arrow_turn ..).mul_wide (hm z hz) e.fwd (DigitScale.Small.wide hz.smul_one) hx (hx.turn e)

/-! ### Scalar bounds -/

namespace DigitScale

omit [StateSpace.Facts] [Facts]

lemma Slack.dyGL (α : Type) [Fintype α] [DecidableEq α] {d} (h : M.Slack d) :
    M.SlimGL (M.dy d • (1 : Matrix α α (UltraGerm M.U ℂ))) ((M.dy d)⁻¹ • 1) :=
  ⟨InversePair.one.smul (mul_inv_cancel₀ (M.dy_ne_zero d)),
    h.dy.smul_one, (M.sub_inv_dy _ d).toMild.smul_one⟩

lemma Fringe.dyGL (α : Type) [Fintype α] [DecidableEq α] {d} (h : M.Fringe d) :
    M.WideGL (M.dy d • (1 : Matrix α α (UltraGerm M.U ℂ))) ((M.dy d)⁻¹ • 1) :=
  ⟨InversePair.one.smul (mul_inv_cancel₀ (M.dy_ne_zero d)),
    h.dy.smul_one, (M.sub_inv_dy _ d).smul_one⟩

end DigitScale

namespace FullRegister

open Register

variable [Fintype α] [DecidableEq α]
variable {x y : FullRegister M α}

lemma boxed_frame {d} (hd : M.Fringe d) (hx : Boxed d x) (hy : Boxed d y) :
    turn ((M.dy (d+d))⁻¹ • 1) x ≤ y ∧ y ≤ turn (M.dy (d+d) • 1) x := by
  have px : Padded x := ⟨d,hd,hx⟩
  have py : Padded y := ⟨d,hd,hy⟩
  rw [turn_le py, le_turn ((hd.add hd).dyGL _) px py]
  refine ⟨arrow_boxed hx hy hd.le_N ?_, arrow_boxed hy hx hd.le_N ?_⟩ <;>
    rw [smul_smul, mul_inv_cancel₀ (M.dy_ne_zero _), one_smul] <;>
    exact .sub_one

lemma frame (hx : Tight x) (hy : Tight y) :
    ∃ z w : UltraGerm M.U ℂ, M.SlimGL (z • (1 : Matrix α α (UltraGerm M.U ℂ))) (w • 1) ∧
      turn (z • 1) x ≤ y ∧ y ≤ turn (w • 1) x ∧
      turn (z • 1) x ≤ x ∧ x ≤ turn (w • 1) x :=
  let ⟨_,hd,hx,hy⟩ := hx.common hy
  let ⟨a,b⟩ := boxed_frame hd.fringe hx hy
  ⟨_,_, ((hd.add hd).dyGL α).symm, a, b, boxed_frame hd.fringe hx hx⟩

end FullRegister

/-! ## Squared distances -/

namespace Register

section
variable [Finite α] [Finite β]

lemma sq_strip (s : α → ι → ℕ) (b : ι → ℕ) (x x' : Register M.toScaledFamily n α) :
    sq (strip s b x) (strip s b x') ≤ sq x x' :=
  sq_forward (M.quasi_slice ..) _ _ _

lemma sq_push (g : Matrix β α (UltraGerm M.U ℂ)) (x x' : Register M.toScaledFamily n α) :
    sq (push g x) (push g x') ≤ sq x x' :=
  sq_back (M.quasi_q ..) _ _ _

lemma sq_pull (g : Matrix β α (UltraGerm M.U ℂ)) (y y' : Register M.toScaledFamily n β) :
    sq (pull g y) (pull g y') ≤ sq y y' :=
  sq_forward (M.quasi_q ..) _ _ _

end

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix α β (UltraGerm M.U ℂ)}
variable (e : M.SmallGL g h)
include e
variable {x x' : Register M.toScaledFamily n α}

lemma sq_push_eq (hx : anchor _ _ 0 ≤ x) (hx' : anchor _ _ 0 ≤ x') :
    sq (push g x) (push g x') = sq x x' :=
  le_antisymm (sq_push ..) (by
    simpa only [push_push e hx, push_push e hx'] using sq_push h (push g x) (push g x'))

end Register

namespace FullRegister

open Register

lemma sq_turn_le [Finite α] [Finite β] (g : Matrix β α (UltraGerm M.U ℂ)) (x x' : FullRegister M α) :
    sq (turn g x) (turn g x') ≤ sq x x' :=
  (sq_sup_left ..).trans (sq_push ..)

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix α β (UltraGerm M.U ℂ)}
variable (e : M.WideGL g h)
include e
variable {x x' : FullRegister M α}

lemma sq_turn (hx : Padded x) (hx' : Padded x') :
    sq (turn g x) (turn g x') = sq x x' :=
  le_antisymm (sq_turn_le ..) (by
    simpa only [turn_turn e hx, turn_turn e hx'] using sq_turn_le h (turn g x) (turn g x'))

end FullRegister

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Register.StepArrow
section

/-!
# Arrows above or below a step
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter LimitState
open scoped Alphabet

namespace Register

variable {ι α β : Type} {M : DigitScale ι} {n a b : ι → ℕ}
  [Finite α] [Finite β] [StateSpace.Facts] [DigitScale.Facts]

variable {x : Register M.toScaledFamily n α} {y : Register M.toScaledFamily n β}
  {g : Matrix β α (MovingFlags.UltraGerm M.U ℂ)}

lemma split_step (M : DigitScale ι) (α : Type) [Finite α] (e : n = a+b) :
    relabel (bitsChart α e) (step M.toScaledFamily n α a) = pack (anchor _ _ 0) (anchor _ _ 1) :=
  step_split M α (congrFun e)

open DigitPhase.Blocks

private lemma map_block_step (e : n = a+b) (hg : M.Small g) :
    Map (B := M.toScaledFamily)
      (fun i p => bitsChart α e i (q n g i ((bitsChart β e i).symm p)))
      (pack (anchor _ _ 0) (anchor _ _ 1)) (pack (anchor _ _ 0) (anchor _ _ 1)) := by
  rw [← split_step M α e, ← split_step M β e,
    ← map_in_coordinates (qIso_bitsChart ..) (qIso_bitsChart ..)]
  exact arrow_step_self M n a hg

lemma arrow_low_iff (ha : a ≤ n) (hg : M.Small g)
    (hx : x.Band 0 1) (hy : y.Band 0 1)
    (hx' : step _ _ _ a ≤ x) (hy' : step _ _ _ a ≤ y) :
    Arrow g x y ↔ Arrow g (lowBits a x) (lowBits a y) := by
  have e := eq_add_sub_bits ha
  rw [Arrow, map_in_coordinates (qIso_bitsChart M β e) (qIso_bitsChart M α e),
    split_above e hx hx', split_above e hy hy', map_above_iff (map_block_step e hg)
      (hy.lowBits ha).lower (hx.lowBits ha).upper, Arrow]
  apply map_near (.of_eventually (.of_forall ?_))
  intro i p
  rw [bitsChart, bitsChart, ComplexDigits.chart_symm_low_place, ComplexDigits.chart_fst, ← ComplexDigits.cut_zero_eq_low (ha i),
    q_cut_place _ _ (by simpa using ha i)]

lemma arrow_high_iff (e : n = a+b) (hg : M.Small g)
    (hx : x.Band 0 1) (hy : y.Band 0 1)
    (hx' : x ≤ step _ _ _ a) (hy' : y ≤ step _ _ _ a) :
    Arrow g x y ↔ Arrow g (highBits b x) (highBits b y) := by
  have hb : b ≤ n := by rw [e]; exact le_add_self
  rw [Arrow, map_in_coordinates (qIso_bitsChart M β e) (qIso_bitsChart M α e),
    split_below e hx hx', split_below e hy hy', map_below_iff (map_block_step e hg)
      (hy.highBits hb).lower (hx.highBits hb).upper, Arrow]
  apply map_near (.of_eventually (.of_forall ?_))
  intro i p
  rw [bitsChart, bitsChart, ComplexDigits.chart_incl, ← ComplexDigits.place_eq_high (congrFun e i)]
  exact q_cut_place _ _ (congrFun e i).ge _

lemma length_above_step (ha : a ≤ n) (hx : x.Band 0 1) (hx' : step _ _ _ a ≤ x) :
    (lowBits a x).length = x.length - (step M.toScaledFamily n α a).length := by
  have e := eq_add_sub_bits ha
  rw [← length_bits e x, highBits_above e hx hx', length_step, length_anchor, map_one, one_mul]
  exact (add_sub_cancel_right ..).symm

end Register

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end
