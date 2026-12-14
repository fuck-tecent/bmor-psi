import Conjectures.Goldbach.PolynomialTripleCollisions.AbcDecoder
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationAffine
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationMatrix
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.GCongr

/- Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
SPDX-License-Identifier: Apache-2.0
Original paths and changes follow. See LICENSE for the full license. -/

/- OpenAI, lean/OAI/NumberTheory/ABC/Transport/BoxArithmetic.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.BoxAux

open Real

theorem one_plus_exp_le {x : ℝ} (hx : 0 ≤ x) : 1 + exp x ≤ exp (1 + x) :=
  calc
    _ ≤ (1 + 1) * exp x := by linarith only [one_le_exp hx]
    _ ≤ _ := by rw [exp_add]; gcongr; exact add_one_le_exp 1

theorem ceil_exp_le {x : ℝ} (hx : 0 ≤ x) : (⌈exp x⌉₊ : ℝ) ≤ exp (1 + x) :=
  calc
    _ ≤ 1 + exp x := by rw [add_comm]; exact (Nat.ceil_lt_add_one (exp_pos x).le).le
    _ ≤ _ := one_plus_exp_le hx

theorem budget_length {s : ℕ} (hs : (1000 : ℝ) ≤ s) :
    ((s : ℝ) + 1) ^ 2 * 8 ^ s ≤ exp ((s : ℝ) ^ 2) := by
  calc
    _ ≤ (exp s) ^ 2 * (exp 7) ^ s := by
      gcongr
      · exact add_one_le_exp s
      · simpa only [show (7 : ℝ) + 1 = 8 from by norm_num] using add_one_le_exp 7
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
      gcongr
      push_cast
      nlinarith

theorem budget_card {s L : ℝ} (hs : 1000 ≤ s) (hL : 1 ≤ L) :
    (s + 1) ^ 2 * (1 + s * L) ≤ 4 * s ^ 3 * L := by
  obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le hs
  obtain ⟨y, hy, rfl⟩ := exists_nonneg_add_of_le hL
  rw [← sub_nonneg]
  ring_nf
  positivity

structure Scales (s : ℕ) (L d : ℝ) : Prop where
  s_ge : (1000 : ℝ) ≤ s
  L_eq : L = 8 * s * d
  d_ge : 100 * (s : ℝ) ^ 2 ≤ d

namespace Scales
variable {s : ℕ} {L d : ℝ}

theorem of_ge (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L) :
    Scales s L (L / (8 * s)) := by
  have h : (1000 : ℝ) ≤ s := by exact_mod_cast hs
  have hs' : (0 : ℝ) < s := by linarith only [h]
  refine ⟨h, by field_simp, ?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = 800 * (s : ℝ) ^ 3 := by ring
    _ ≤ s * (s : ℝ) ^ 3 := by gcongr; linarith only [h]
    _ = (s : ℝ) ^ 4 := by ring
    _ ≤ L := hL

variable (h : Scales s L d)
include h

theorem d_ge' : 100 * (s : ℝ) ≤ d :=
  le_trans (by nlinarith only [h.s_ge]) h.d_ge

theorem d_nonneg : 0 ≤ d :=
  le_trans (by positivity) h.d_ge'

theorem large_gap : 8000 * d ≤ L := by
  rw [h.L_eq]
  exact mul_le_mul_of_nonneg_right (by linarith only [h.s_ge]) h.d_nonneg

theorem L_one : 1 ≤ L := by
  linarith only [h.large_gap, h.d_ge', h.s_ge]

theorem L_nonneg : 0 ≤ L := zero_le_one.trans h.L_one

theorem gap_size : 1 + (L + d) ≤ 2 * L := by
  linarith only [h.large_gap, h.d_ge', h.s_ge]

theorem conj_budget :
    (s : ℝ) + ((s : ℝ) + L / 4 + (-L + L / 4)) + L / 4 ≤ -d := by
  linarith only [h.large_gap, h.d_ge', h.s_ge]

theorem boundary_budget (w : ℝ) :
    (⌈exp (d / 2)⌉₊ : ℝ) * ((s : ℝ) + 1) ^ 2 * 2 *
      exp ((s : ℝ) - d + w) ≤ exp w := by
  calc
    _ ≤ exp (1 + d / 2) * exp s ^ 2 * exp 1 * exp ((s : ℝ) - d + w) := by
      gcongr
      · exact ceil_exp_le (by linarith only [h.d_nonneg])
      · exact add_one_le_exp s
      · linarith only [add_one_le_exp 1]
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add]
      gcongr
      push_cast
      linarith only [h.d_ge', h.s_ge]

theorem prefix_budget {n : ℕ} (hn : (n : ℝ) ≤ exp ((s : ℝ) ^ 2)) :
    (1 + n * (((s : ℝ) + 1) * exp (1 + d))) ^ (s + 1) ≤ exp (L / 4) := by
  calc
    _ ≤ (1 + exp ((s : ℝ) ^ 2) * (exp s * exp (1 + d))) ^ (s + 1) := by
      gcongr
      exact add_one_le_exp s
    _ ≤ exp (1 + ((s : ℝ) ^ 2 + ((s : ℝ) + (1 + d)))) ^ (s + 1) := by
      rw [← exp_add, ← exp_add]
      gcongr
      have := h.d_nonneg
      apply one_plus_exp_le
      positivity
    _ ≤ _ := by
      rw [← exp_nat_mul]
      gcongr
      rw [h.L_eq]
      push_cast

      obtain ⟨y, hy, rfl⟩ := exists_nonneg_add_of_le h.d_ge
      obtain ⟨x, hx, he⟩ := exists_nonneg_add_of_le h.s_ge
      rw [← he, ← sub_nonneg]
      ring_nf
      positivity

end Scales
end OAI.NumberTheory.ABC.Transport.BoxAux
end
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Transport/Core.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Transport

variable {ι κ τ G V B K : Type}

def discrepancy [Ring K] (x y : ι → Matrix V B K) (R : Matrix ι ι K) :
    Matrix (ι × V) (ι × B) K :=
  Matrix.of fun (i, v) (j, b) => R i j * (x j v b - y i v b)

def red (p : ℕ) (R : Matrix ι κ ℤ) : Matrix ι κ (ZMod p) :=
  R.map (Int.castRingHom (ZMod p))

def RowCost [Fintype κ] (R : Matrix ι κ ℤ) (h : ℝ) : Prop :=
  ∀ i, ∑ j, |(R i j : ℝ)| ≤ Real.exp h

def Match [Fintype ι] (x y : ι → G) (ℓ : ℝ) : Prop :=
  ∃ e : Equiv.Perm ι, (Nat.card {i // x i ≠ y (e i)} : ℝ) ≤ ℓ * Fintype.card ι

def EvenFibers (f : κ → ι) : Prop :=
  ∀ a b, Nat.card {j // f j = a} = Nat.card {j // f j = b}

end OAI.NumberTheory.ABC.Transport
end
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Transport/BoxDilation.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.BoxAux

open Matrix (BlockUnitriangular entry_norm_prod_le)

open Decoder OAI.LinearAlgebra Real

abbrev RM (s : ℕ) := Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ

variable {s : ℕ}

def dilUT (L : ℝ) : G s ℤ →* G s ℝ :=
  (Unitriangular.scale (exp (-L))).comp (Unitriangular.map (Int.castRingHom ℝ))

def dil (L : ℝ) : G s ℤ →* RM s where
  toFun g := (dilUT L g).toMatrix
  map_one' := by rw [map_one, Unitriangular.toMatrix_one]
  map_mul' _ _ := by rw [map_mul, Unitriangular.toMatrix_mul]

theorem dil_root (g : G s ℤ) (r : Root s) (L : ℝ) :
    dil L g r.i r.j = exp (-(r.step * L)) * ((Decoder.entry g r : ℤ) : ℝ) := by
  rw [← mul_neg, exp_nat_mul]
  rfl

private theorem dil_tri (g : G s ℤ) (L : ℝ) :
    BlockUnitriangular (dil L g) id := by
  intro i j h
  have h' : j ≤ i := le_of_not_gt h
  rcases h'.eq_or_lt with rfl | hlt
  · rw [Matrix.one_apply_eq]
    exact (dilUT L g).diag_one _
  · rw [Matrix.one_apply_ne hlt.ne']
    exact (dilUT L g).below_diag_zero hlt

def Bound (A : RM s) (E : ℝ) : Prop :=
  ∀ i j, |A i j| ≤ exp E

variable {A B : RM s} {E F : ℝ}

theorem Bound.mono (h : Bound A E) (hef : E ≤ F) : Bound A F :=
  fun i j => (h i j).trans (exp_le_exp.mpr hef)

theorem Bound.mul (h : Bound A E) (h' : Bound B F) :
    Bound (A * B) (s + E + F) := by
  intro i j
  calc
    _ ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin (s + 1), exp E * exp F :=
      Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (h _ _) (h' _ _) (abs_nonneg _) (exp_pos _).le
    _ ≤ exp _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        Nat.cast_add, Nat.cast_one, add_assoc, exp_add, exp_add]
      exact mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity)

variable {g : G s ℤ} {L : ℝ}

theorem bound_dil_sub
    (h : ∀ r : Root s, |((Decoder.entry g r : ℤ) : ℝ)| ≤ exp (E + r.step * L)) :
    Bound (dil L g - 1) E := by
  intro i j
  rw [Matrix.sub_apply]
  by_cases hij : i < j
  · rw [Matrix.one_apply_ne hij.ne, sub_zero]
    let r : Root s := ⟨i, j, hij⟩
    change |dil L g r.i r.j| ≤ _
    rw [dil_root, abs_mul, abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (h r) (exp_pos _).le).trans ?_
    rw [← exp_add, neg_add_eq_sub, add_sub_cancel_right]
  · rw [dil_tri g L hij, sub_self, abs_zero]
    exact (exp_pos _).le

theorem Bound.of_sub (h : Bound (dil L g - 1) E) (hE : 0 ≤ E) :
    Bound (dil L g) E := by
  intro i j
  rcases eq_or_ne i j with rfl | hij
  · have hd : dil L g i i = 1 := (dilUT L g).diag_one _
    rw [hd, abs_one]
    exact one_le_exp hE
  · simpa only [Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero] using h i j

theorem Bound.root_sub {g' : G s ℤ}
    (h : Bound (dil L g - dil L g') E) (r : Root s) :
    |((Decoder.entry g r - Decoder.entry g' r : ℤ) : ℝ)| ≤ exp (E + r.step * L) := by
  rw [Int.cast_sub]
  apply le_of_mul_le_mul_left _ (exp_pos (-(r.step * L)))
  rw [← exp_add, neg_add_eq_sub, add_sub_cancel_right]
  specialize h r.i r.j
  rwa [Matrix.sub_apply, dil_root, dil_root, ← mul_sub, abs_mul, abs_of_pos (exp_pos _)] at h

theorem bound_conj {d : ℝ} (sc : Scales s L d) {z : G s ℤ}
    (hz : Bound (dil L z - 1) (-L + L / 4))
    (hg : Bound (dil L g) (L / 4)) (hi : Bound (dil L g⁻¹) (L / 4)) :
    Bound (dil L (g * z * g⁻¹) - 1) (-d) := by
  have h := ((hg.mul hz).mul hi).mono sc.conj_budget
  rwa [mul_sub, mul_one, sub_mul, ← map_mul, ← map_mul, ← map_mul,
    mul_inv_cancel, map_one] at h

theorem bound_prod {d : ℝ} (sc : Scales s L d)
    (l : List (G s ℤ))
    (hlen : (l.length : ℝ) ≤ exp ((s : ℝ) ^ 2))
    (hh : ∀ x ∈ l, Bound (dil L x) (1 + d)) :
    Bound (dil L l.prod) (L / 4) := by
  let l' := l.map (dil L)
  have tri : ∀ A ∈ l', BlockUnitriangular A id := by
    intro A hA
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hA
    exact dil_tri x L
  have small : ∀ A ∈ l', ∀ i j, ‖A i j‖ ≤ exp (1 + d) := by
    intro A hA
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hA
    exact hh x hx
  rw [map_list_prod]
  intro i j
  refine (entry_norm_prod_le l' (exp_pos _).le tri small i j).trans ?_
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  apply sc.prefix_budget
  simpa only [l', List.length_map] using hlen

open scoped Pointwise

theorem bound_pow {d : ℝ} (sc : Scales s L d)
    {S : Set (G s ℤ)} (hh : ∀ x ∈ S, Bound (dil L x) (1 + d))
    {n : ℕ} (hn : (n : ℝ) ≤ exp ((s : ℝ) ^ 2))
    (hg : g ∈ S ^ n) : Bound (dil L g) (L / 4) := by
  obtain ⟨f, rfl⟩ := Set.mem_pow.mp hg
  apply bound_prod sc _ (by simpa using hn)
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact hh _ (f i).property

end OAI.NumberTheory.ABC.Transport.BoxAux
end
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Transport/BoxSpec.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Transport

open Decoder Real

def boxWidth (L : ℝ) {s : ℕ} (r : Root s) : ℕ :=
  ⌈exp (r.step * L)⌉₊

structure Box (s : ℕ) (L : ℝ) where
  coord : (r : Root s) → Fin (boxWidth L r)

namespace Box

variable {s : ℕ} {L : ℝ}

def equivCoord : Box s L ≃ ((r : Root s) → Fin (boxWidth L r)) :=
  ⟨coord, Box.mk, fun _ => rfl, fun _ => rfl⟩

instance : Fintype (Box s L) :=
  Fintype.ofEquiv _ equivCoord.symm

instance : Nonempty (Box s L) :=
  ⟨⟨fun _ => ⟨0, Nat.ceil_pos.mpr (exp_pos _)⟩⟩⟩

def val (g : Box s L) : G s ℤ :=
  G.ofEntry fun r => (g.coord r).val

end Box

def wordLength (s : ℕ) : ℕ := (s + 1) ^ 2 * 8 ^ s

structure BoxTheorems : Prop where
  wordLength_le {s : ℕ} (hs : 1000 ≤ s) :
    (wordLength s : ℝ) ≤ exp ((s : ℝ) ^ 2)
  log_card {s : ℕ} {L : ℝ} (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L) :
    Real.log (Fintype.card (Box s L)) ≤ 4 * (s : ℝ) ^ 3 * L
  match_central {s : ℕ} [NeZero s] {L : ℝ}
      (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L) (y : ℤ) (hy : |(y : ℝ)| ≤ exp (L / 2)) :
    Match (fun g : Box s L => g.val) (fun g => central s y * g.val)
      (exp (-L / (16 * s)))
  match_mul {s : ℕ} {L L' : ℝ}
      (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L)
      (hL' : L' = (1 + 1 / (8 * (s : ℝ))) * L) (g : Box s L) :
    Match (fun u : Box s L' => g.val * u.val) (fun u => u.val)
      (exp (-L / (16 * s)))

  exists_word {s : ℕ} {L L' : ℝ}
      (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L)
      (hL' : L' = (1 + 1 / (8 * (s : ℝ))) * L) (u : Box s L') :
    ∃ F : ℕ → G s ℤ, F 0 = 1 ∧ F (wordLength s) = u.val ∧
      (∀ k, ∃ (i : Fin s) (t : ℤ), |(t : ℝ)| ≤ exp (2 * L) ∧
        F (k + 1) = F k * simple i t) ∧
      ∀ k (i : Fin s) (j : ℤ), |(j : ℝ)| ≤ exp (L / 4) →
        Match (fun g : Box s L => g.val * F k)
          (fun g => g.val * F k * simple i j)
          (exp (-L / (16 * s)))

end OAI.NumberTheory.ABC.Transport
end
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Transport/Defs.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Transport

open Decoder OAI.NumberTheory.Transcendence.MatrixApprox Filter

variable {G ι κ : Type} [Mul G] [Fintype ι] [Fintype κ]

def Leaks {p : ℕ} [Fact p.Prime] (P : Packet G p) (x y : ι → G)
    (R : Matrix ι ι ℤ) (ℓ : ℝ) : Prop :=
  LowRank (ℓ * Fintype.card ι * Fintype.card P.B)
    (discrepancy (P.F ∘ x) (P.F ∘ y) (red p R))

structure Good (P : PacketSys G) (x y : ι → G)
    (R : Matrix ι ι ℤ) (h ℓ : ℝ) : Prop where
  det_ne [DecidableEq ι] : R.det ≠ 0
  row : RowCost R h
  leaks : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (g : G), Leaks (P p) (g * x ·) (g * y ·) R ℓ

def Trip (P : PacketSys G) (x y : ι → G) (h ℓ : ℝ) : Prop :=
  ∃ R, Good P x y R h ℓ

structure Ride (P : PacketSys G) (x y : ι → G) (h ℓ : ℝ) : Prop where
  forward : Trip P x y h ℓ
  backward : Trip P y x h ℓ

structure Shuttle (P : PacketSys G) (x : ι → G) (y : κ → G) (h ℓ : ℝ) (D : ℕ) : Prop where
  pos : 0 < D
  left : Fintype.card ι ∣ D
  right : Fintype.card κ ∣ D
  ride {τ : Type} [Fintype τ] {f : τ → ι} {g : τ → κ} :
    D ∣ Fintype.card τ → EvenFibers f → EvenFibers g →
      Ride P (x ∘ f) (y ∘ g) h ℓ

end OAI.NumberTheory.ABC.Transport
end
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Transport/EvenFibers.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

namespace OAI.NumberTheory.ABC.Transport

open Fintype

namespace EvenFibers

variable {ι κ τ : Type}

theorem of_prod {f : κ → ι} (e : κ ≃ ι × τ) (hef : ∀ j, (e j).1 = f j) :
    EvenFibers f := by
  have h (i : ι) : Nat.card {j // f j = i} = Nat.card τ := by
    let e' : {j // f j = i} ≃ {x : ι × τ // x.1 = i} :=
      e.subtypeEquiv (by intro j; simp only [hef])
    exact Nat.card_congr <| e'.trans <|
      (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun a => a = i)).trans <|
        Equiv.uniqueProd _ _
  exact fun a b => (h a).trans (h b).symm

theorem equiv (e : κ ≃ ι) : EvenFibers (e : κ → ι) :=
  of_prod (e.trans (Equiv.prodUnique ι Unit).symm) fun _ => rfl

theorem id : EvenFibers (id : ι → ι) := equiv (Equiv.refl _)

theorem fst : EvenFibers (Prod.fst : ι × κ → ι) :=
  of_prod (Equiv.refl _) fun _ => rfl

theorem snd : EvenFibers (Prod.snd : ι × κ → κ) :=
  of_prod (Equiv.prodComm _ _) fun _ => rfl

variable [Fintype ι] [Fintype κ] {f : κ → ι}

theorem card_mul (hf : EvenFibers f) (i : ι) :
    card ι * Nat.card {j // f j = i} = card κ := by
  classical
  rw [← card_congr (Equiv.sigmaFiberEquiv f), card_sigma]
  have h (a : ι) : card {j // f j = a} = Nat.card {j // f j = i} := by
    rw [← Nat.card_eq_fintype_card]
    exact hf a i
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem card_fiber (hf : EvenFibers f) (i : ι) :
    Nat.card {j // f j = i} = card κ / card ι := by
  have : Nonempty ι := ⟨i⟩
  exact Nat.eq_div_of_mul_eq_right card_ne_zero (hf.card_mul i)

theorem exists_prod (hf : EvenFibers f) :
    ∃ e : κ ≃ ι × Fin (card κ / card ι), ∀ j, (e j).1 = f j := by
  classical
  let e (i : ι) : {j // f j = i} ≃ Fin (card κ / card ι) :=
    equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hf.card_fiber])
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans (.sigmaEquivProdOfEquiv e), fun _ => rfl⟩

theorem dvd (hf : EvenFibers f) : card ι ∣ card κ := by
  obtain ⟨e, -⟩ := hf.exists_prod
  rw [card_congr e, card_prod]
  exact dvd_mul_right _ _

theorem exists_of_dvd (h : card ι ∣ card κ) :
    ∃ f : κ → ι, EvenFibers f := by
  obtain ⟨d, hd⟩ := h
  let e : κ ≃ ι × Fin d := equivOfCardEq (by simpa only [card_prod, card_fin] using hd)
  exact ⟨fun j => (e j).1, of_prod e fun _ => rfl⟩

theorem comp [Fintype τ] {g : τ → κ} (hf : EvenFibers f) (hg : EvenFibers g) :
    EvenFibers (f ∘ g) := by
  obtain ⟨e, he⟩ := hf.exists_prod
  obtain ⟨d, hd⟩ := hg.exists_prod
  apply of_prod (d.trans ((e.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))
  intro t
  change (e (d t).1).1 = f (g t)
  rw [he, hd]

theorem exists_perm {g : κ → ι} (hf : EvenFibers f) (hg : EvenFibers g) :
    ∃ e : Equiv.Perm κ, ∀ j, f j = g (e j) := by
  obtain ⟨e, he⟩ := hf.exists_prod
  obtain ⟨d, hd⟩ := hg.exists_prod
  refine ⟨e.trans d.symm, fun j => ?_⟩
  rw [← he, ← hd, Equiv.trans_apply, Equiv.apply_symm_apply]

end EvenFibers

end OAI.NumberTheory.ABC.Transport
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Transport/Match.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

namespace OAI.NumberTheory.ABC.Transport

variable {ι α β : Type} [Fintype ι]

namespace Match

open Function

variable {x y : ι → α} {a : ℝ}

theorem symm (h : Match x y a) : Match y x a := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, ?_⟩
  let E : {i // y i ≠ x (e.symm i)} ≃ {i // x i ≠ y (e i)} :=
    e.symm.subtypeEquiv fun _ => by rw [e.apply_symm_apply]; exact ne_comm
  simpa only [Nat.card_congr E] using he

theorem map (h : Match x y a) (f : α → β) :
    Match (fun i => f (x i)) (fun i => f (y i)) a := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, le_trans (Nat.cast_le.mpr ?_) he⟩
  exact Nat.card_le_card_of_injective _
    (Subtype.impEmbedding _ _ (fun _ => mt (congrArg f))).injective

theorem of_partial (hx : Injective x) (bad : ι → Prop)
    (hbad : (Nat.card {i // bad i} : ℝ) ≤ a * Fintype.card ι)
    (h : ∀ i, ¬ bad i → ∃ j, y j = x i) : Match x y a := by
  choose f hf using fun i : {i // ¬ bad i} => h i.val i.property
  have inj : Injective f := by
    intro i j he
    apply Subtype.ext
    apply hx
    rw [← hf i, ← hf j, he]
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair _ _ Subtype.val_injective inj
  refine ⟨e, le_trans (Nat.cast_le.mpr ?_) hbad⟩
  refine Nat.card_le_card_of_injective _ (Subtype.impEmbedding _ _ ?_).injective
  intro i hne
  by_contra hb
  let j : {i // ¬ bad i} := ⟨i, hb⟩
  apply hne
  change x j.val = y (e j.val)
  rw [he, hf]

end Match

end OAI.NumberTheory.ABC.Transport
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Transport/Matrix.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

namespace OAI.NumberTheory.ABC.Transport

open Matrix
open scoped Kronecker

variable {ι κ τ V B K : Type}

section Discrepancy

variable [CommRing K]

theorem discrepancy_apply (x y : ι → Matrix V B K) (R : Matrix ι ι K)
    (i : ι × V) (j : ι × B) :
    discrepancy x y R i j =
      R i.1 j.1 * (x j.1 i.2 j.2 - y i.1 i.2 j.2) := rfl

theorem discrepancy_mul [Fintype ι] [Fintype V] [Fintype B]
    [DecidableEq V] [DecidableEq B]
    (x y z : ι → Matrix V B K) (R S : Matrix ι ι K) :
    discrepancy x z (S * R) =
      (S ⊗ₖ (1 : Matrix V V K)) * discrepancy x y R +
      discrepancy y z S * (R ⊗ₖ (1 : Matrix B B K)) := by
  ext ⟨i, v⟩ ⟨j, b⟩
  simp only [discrepancy_apply, Matrix.mul_apply, Matrix.add_apply, Fintype.sum_prod_type,
    Finset.sum_mul, kroneckerMap_apply, Matrix.one_apply, mul_ite, ite_mul, zero_mul,
    mul_zero, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem discrepancy_blockDiagonal [DecidableEq κ]
    (x y : ι × κ → Matrix V B K) (R : κ → Matrix ι ι K) :
    discrepancy x y (blockDiagonal R) =
      (blockDiagonal fun k =>
        discrepancy (fun i => x (i, k)) (fun i => y (i, k)) (R k)).submatrix
          (fun u => ((u.1.1, u.2), u.1.2)) (fun u => ((u.1.1, u.2), u.1.2)) := by
  ext ⟨⟨i, k⟩, v⟩ ⟨⟨j, l⟩, b⟩
  simp only [submatrix_apply, blockDiagonal_apply, discrepancy_apply]
  by_cases h : k = l
  · subst l
    simp only [ite_true]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]

end Discrepancy

section Reduction

variable (p : ℕ)

theorem red_apply (R : Matrix ι κ ℤ) (i : ι) (k : κ) :
    red p R i k = R i k := rfl

theorem red_one [DecidableEq ι] : red p (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem red_mul [Fintype κ] (R : Matrix ι κ ℤ) (S : Matrix κ τ ℤ) :
    red p (R * S) = red p R * red p S :=
  Matrix.map_mul

theorem red_blockDiagonal [DecidableEq κ] (R : κ → Matrix ι τ ℤ) :
    red p (blockDiagonal R) = blockDiagonal (fun k => red p (R k)) :=
  blockDiagonal_map _ _ (map_zero _)

end Reduction

namespace RowCost

variable [Fintype κ] {R : Matrix ι κ ℤ} {h k : ℝ}

theorem mono (hR : RowCost R h) (hh : h ≤ k) : RowCost R k :=
  fun i => (hR i).trans (Real.exp_le_exp.mpr hh)

theorem entry_le (hR : RowCost R h) (i : ι) (j : κ) :
    |(R i j : ℝ)| ≤ Real.exp h :=
  (Finset.single_le_sum (fun x _ => abs_nonneg (R i x : ℝ)) (Finset.mem_univ j)).trans (hR i)

theorem one [DecidableEq κ] : RowCost (1 : Matrix κ κ ℤ) 0 := by
  intro i
  simp [Matrix.one_apply, apply_ite]

theorem submatrix {σ : Type} [Fintype σ] (hR : RowCost R h)
    (f : τ → ι) (g : σ ≃ κ) : RowCost (R.submatrix f g) h := by
  intro t
  exact le_trans (g.sum_comp (fun j => |(R (f t) j : ℝ)|)).le (hR (f t))

theorem blockDiagonal [Fintype τ] [DecidableEq τ] {Q : τ → Matrix ι κ ℤ}
    (hQ : ∀ t, RowCost (Q t) h) : RowCost (blockDiagonal Q) h := by
  rintro ⟨i, t⟩
  simpa [Fintype.sum_prod_type, blockDiagonal_apply, apply_ite] using hQ t i

theorem mul [Fintype τ] {S : Matrix κ τ ℤ}
    (hR : RowCost R h) (hS : RowCost S k) : RowCost (R * S) (h + k) := by
  intro i
  calc
    _ ≤ ∑ t, ∑ j, |(R i j : ℝ)| * |(S j t : ℝ)| := by
      simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, ← abs_mul]
      exact Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |(R i j : ℝ)| * Real.exp k := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hS j) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (hR i) (Real.exp_pos _).le

end RowCost

end OAI.NumberTheory.ABC.Transport
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Transport/Good.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

namespace OAI.NumberTheory.ABC.Transport

open Decoder Matrix OAI.NumberTheory.Transcendence.MatrixApprox Filter

variable {G ι κ : Type} [Fintype ι] [Fintype κ]

namespace Good

section

variable [Mul G] {P : PacketSys G} {x y z : ι → G}
  {R S : Matrix ι ι ℤ} {h h' ℓ ℓ' : ℝ}

theorem mk' [i : DecidableEq ι]
    (hd : R.det ≠ 0) (hr : RowCost R h)
    (hl : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (g : G),
      Leaks (P p) (g * x ·) (g * y ·) R ℓ) :
    Good P x y R h ℓ := by
  refine ⟨?_, hr, hl⟩
  intro i'
  obtain rfl : i' = i := Subsingleton.elim _ _
  exact hd

theorem mono (t : Good P x y R h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Good P x y R h' ℓ' := by
  refine ⟨t.det_ne, t.row.mono hh, ?_⟩
  filter_upwards [t.leaks] with p hp
  intro _ g
  apply LowRank.mono (hp g)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem trans (t : Good P x y R h ℓ) (u : Good P y z S h' ℓ') :
    Good P x z (S * R) (h + h') (ℓ + ℓ') := by
  constructor
  · intro _
    rw [det_mul]
    exact mul_ne_zero u.det_ne t.det_ne
  · rw [add_comm]; exact u.row.mul t.row
  filter_upwards [t.leaks, u.leaks] with p ht hu
  intro _ g
  unfold Leaks
  rw [red_mul, discrepancy_mul _ ((P p).F ∘ (g * y ·)), add_mul, add_mul]
  exact (LowRank.mul_left (ht g) _).add (LowRank.mul_right (hu g) _)

theorem reindex (t : Good P x y R h ℓ) (e f : κ ≃ ι) :
    Good P (x ∘ e) (y ∘ f) (R.submatrix f e) h ℓ := by
  classical
  apply mk'
  · rw [← abs_ne_zero, abs_det_submatrix_equiv_equiv, abs_ne_zero]
    exact t.det_ne
  · exact t.row.submatrix f e
  filter_upwards [t.leaks] with p ht
  intro _ g
  unfold Leaks
  rw [Fintype.card_congr e]
  have eq :
      discrepancy ((P p).F ∘ (g * (x ∘ e) ·)) ((P p).F ∘ (g * (y ∘ f) ·))
          (red p (R.submatrix f e)) =
        (discrepancy ((P p).F ∘ (g * x ·)) ((P p).F ∘ (g * y ·)) (red p R)).submatrix
          (fun i => (f i.1, i.2)) (fun j => (e j.1, j.2)) := by
    ext
    rfl
  rw [eq]
  exact LowRank.submatrix (ht g) _ _

theorem blockDiagonal [DecidableEq κ] {A : κ → Matrix ι ι ℤ}
    {x y : ι × κ → G}
    (t : ∀ k, Good P (fun i => x (i, k)) (fun i => y (i, k)) (A k) h ℓ) :
    Good P x y (blockDiagonal A) h ℓ := by
  classical
  apply mk'
  · rw [det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => (t k).det_ne
  · exact RowCost.blockDiagonal (fun k => (t k).row)
  filter_upwards [eventually_all.mpr fun k => (t k).leaks] with p ht
  intro _ g
  unfold Leaks
  rw [red_blockDiagonal, discrepancy_blockDiagonal]
  refine ((LowRank.blockDiagonal (fun k => ht k g)).submatrix _ _).mono ?_
  rw [Fintype.card_prod, Nat.cast_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem one [DecidableEq ι] (P : PacketSys G)
    (hxy : (Nat.card {i // x i ≠ y i} : ℝ) ≤ ℓ * Fintype.card ι) :
    Good P x y 1 0 ℓ := by
  classical
  refine mk' (by rw [det_one]; exact one_ne_zero) RowCost.one ?_
  apply Eventually.of_forall
  intro p _ g
  unfold Leaks
  rw [red_one]
  refine (LowRank.of_cols (fun j => x j.1 ≠ y j.1) ?_).mono ?_
  · rintro ⟨i, v⟩ ⟨j, b⟩ h
    have hj : x j = y j := not_not.mp h
    by_cases hij : i = j
    · subst j
      simp only [discrepancy_apply, Function.comp_apply, hj, sub_self, mul_zero]
    · simp only [discrepancy_apply, one_apply_ne hij, zero_mul]
  · rw [Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
          (p := fun i => x i ≠ y i)), Fintype.card_prod, Nat.cast_mul,
          ← Nat.card_eq_fintype_card]
    exact mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg _)

end

theorem leftTranslate [Semigroup G] {P : PacketSys G} {x y : ι → G}
    {R : Matrix ι ι ℤ} {h ℓ : ℝ} (t : Good P x y R h ℓ) (g : G) :
    Good P (g * x ·) (g * y ·) R h ℓ := by
  refine ⟨t.det_ne, t.row, ?_⟩
  filter_upwards [t.leaks] with p ht
  intro _ a
  simpa only [mul_assoc] using ht (a * g)

theorem eventually_leaks [Monoid G] {P : PacketSys G} {x y : ι → G}
    {R : Matrix ι ι ℤ} {h ℓ : ℝ} (t : Good P x y R h ℓ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Leaks (P p) x y R ℓ := by
  filter_upwards [t.leaks] with p ht
  intro _
  simpa only [one_mul] using ht 1

end Good

end OAI.NumberTheory.ABC.Transport
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Transport/BoxBoundary.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Transport.Box

open Real Decoder BoxAux

variable {s : ℕ} {L d B : ℝ}

theorem root_card_aux (s : ℕ) :
    Fintype.card (Root s) ≤ (s + 1) ^ 2 :=
  (Root.card_le s).trans (by gcongr; omega)

private theorem width_le (hB : 0 ≤ B) (r : Root s) :
    (boxWidth B r : ℝ) ≤ exp (1 + s * B) :=
  (ceil_exp_le (mul_nonneg (Nat.cast_nonneg _) hB)).trans (by
    gcongr
    exact r.step_le)

theorem card_bound (sc : Scales s L d) :
    Real.log (Fintype.card (Box s L)) ≤ 4 * (s : ℝ) ^ 3 * L := by
  have hc : 0 < (Fintype.card (Box s L) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (Real.log_le_iff_le_exp hc).mpr
  rw [Fintype.card_congr equivCoord, Fintype.card_pi, Nat.cast_prod]
  simp only [Fintype.card_fin]
  have hL := sc.L_nonneg
  calc
    _ ≤ ∏ _r : Root s, exp (1 + s * L) :=
      Finset.prod_le_prod₀ (by intros; positivity) (fun r _ => width_le hL r)
    _ ≤ _ := by
      rw [Finset.prod_const, Finset.card_univ, ← exp_nat_mul, exp_le_exp]
      exact le_trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast root_card_aux s) (by positivity))
        (budget_card sc.s_ge sc.L_one)

theorem entry_val (g : Box s B) (r : Root s) :
    Decoder.entry g.val r = (g.coord r).val := by
  rw [val, entry_ofEntry]

private theorem val_injective : Function.Injective (val : Box s B → _) := by
  intro x y h
  apply equivCoord.injective
  change x.coord = y.coord
  funext r
  apply Fin.ext
  have he := congrArg (fun g : G s ℤ => Decoder.entry g r) h
  simpa [entry_val] using he

theorem coord_lt (g : Box s B) (r : Root s) :
    ((g.coord r).val : ℝ) < exp (r.step * B) :=
  Nat.lt_ceil.mp (g.coord r).isLt

private theorem val_exists (g : G s ℤ)
    (h : ∀ r, 0 ≤ Decoder.entry g r ∧ Decoder.entry g r < boxWidth B r) :
    ∃ x : Box s B, x.val = g := by
  let x : Box s B := ⟨fun r => ⟨(Decoder.entry g r).toNat, by have := h r; omega⟩⟩
  refine ⟨x, entry_ext ?_⟩
  intro r
  rw [entry_val]
  exact Int.toNat_of_nonneg (h r).1

theorem bound_box_sub (x : Box s L) (h : L ≤ B) :
    Bound (dil B x.val - 1) (L - B) := by
  apply bound_dil_sub
  intro r
  rw [entry_val, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  apply (coord_lt x r).le.trans
  have hr : (1 : ℝ) ≤ r.step := by exact_mod_cast r.step_pos
  apply exp_le_exp.mpr
  nlinarith only [hr, h]

private theorem bound_box (x : Box s B) :
    Bound (dil B x.val) 0 := by
  have h := bound_box_sub x le_rfl
  rw [sub_self] at h
  exact h.of_sub le_rfl

private def margin (B d : ℝ) (r : Root s) : ℕ :=
  ⌊exp (s - d + r.step * B)⌋₊

private def boundary (d : ℝ) (x : Box s B) : Prop :=
  ∃ r, (x.coord r).val < margin B d r ∨
    boxWidth B r ≤ (x.coord r).val + margin B d r

open OAI.NumberTheory.Transcendence in
private theorem rare_boundary (sc : Scales s L d) :
    Rare ⌈exp (d / 2)⌉₊ (fun x : Box s B => boundary d x) := by
  let A := ⌈exp (d / 2)⌉₊
  have h (r : Root s) :
      A * Fintype.card (Root s) * 2 * margin B d r ≤ boxWidth B r := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ ≤ A * ((s : ℝ) + 1) ^ 2 * 2 * exp (s - d + r.step * B) := by
        gcongr
        · exact_mod_cast root_card_aux s
        · exact Nat.floor_le (exp_pos _).le
      _ ≤ _ := le_trans (sc.boundary_budget _) (Nat.le_ceil _)
  have hall : Rare A (fun f : (r : Root s) → Fin (boxWidth B r) =>
      ∃ r, (f r).val < margin B d r ∨ boxWidth B r ≤ (f r).val + margin B d r) :=
    Rare.exists fun r => Rare.eval (Z := fun r => Fin (boxWidth B r)) (y := r)
      (Rare.fin_boundary (h r))
  exact hall.equiv equivCoord

private theorem boundary_card (sc : Scales s L d) :
    (Nat.card {x : Box s B // boundary d x} : ℝ) ≤
      exp (-(d / 2)) * Fintype.card (Box s B) := by
  apply le_of_mul_le_mul_left _ (exp_pos (d / 2))
  rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul,
    ← Nat.card_eq_fintype_card]
  exact le_trans
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
    (by rw [← Nat.cast_mul, Nat.cast_le]; exact rare_boundary sc)

private theorem match_of_displacement (sc : Scales s L d)
    {f : Box s B → G s ℤ}
    (hi : Function.Injective f)
    (hf : ∀ x, Bound (dil B (f x) - dil B x.val) (s - d)) :
    Match f val (exp (-(d / 2))) := by
  apply Match.of_partial hi _ (boundary_card sc)
  intro x hx
  apply val_exists
  intro r
  have near : (Decoder.entry (f x) r - Decoder.entry x.val r).natAbs ≤ margin B d r := by
    apply Nat.le_floor
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact (hf x).root_sub r
  rw [entry_val] at near
  unfold boundary at hx
  push Not at hx
  specialize hx r
  omega

theorem match_left (sc : Scales s L d) {z : G s ℤ}
    (hz : Bound (dil B z - 1) (-d)) :
    Match (fun x : Box s B => z * x.val) val (exp (-(d / 2))) := by
  apply match_of_displacement sc
  · exact (mul_right_injective z).comp val_injective
  intro x
  rw [map_mul, ← sub_one_mul, sub_eq_add_neg (s : ℝ)]
  simpa only [add_zero] using hz.mul (bound_box x)

theorem match_right (sc : Scales s L d) {z : G s ℤ}
    (hz : Bound (dil B z - 1) (-d)) :
    Match (fun x : Box s B => x.val * z) val (exp (-(d / 2))) := by
  apply match_of_displacement sc
  · exact (mul_left_injective z).comp val_injective
  intro x
  rw [map_mul, ← mul_sub_one, sub_eq_add_neg (s : ℝ)]
  simpa only [add_zero] using (bound_box x).mul hz

end OAI.NumberTheory.ABC.Transport.Box
end
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Transport/BoxWord.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.BoxAux

open scoped Pointwise
open Decoder OAI.LinearAlgebra

variable {s : ℕ}

section
variable {R : Type*} [CommRing R]

theorem elem_commutator (r : Root s) (k : r.Mid) (x y : R) :
    (r.left k).elem x * (r.right k).elem y *
      ((r.left k).elem x)⁻¹ * ((r.right k).elem y)⁻¹ =
    r.elem (x * y) := by
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply Unitriangular.toMatrix_injective
  simp only [Unitriangular.toMatrix_mul, Root.mat_elem, Matrix.transvection,
    Root.left_i, Root.left_j,
    Root.right_i, Root.right_j, mul_add, mul_one, add_mul, one_mul,
    Matrix.single_mul_single_same, ne_eq, k.property.2.ne', not_false_eq_true,
    Matrix.single_mul_single_of_ne, add_zero, r.lt.ne']
  ac_rfl

theorem mem_pow_card_root (S : Set (G s R)) (g : G s R)
    (h : ∀ r : Root s, r.elem (Decoder.entry g r) ∈ S) :
    g ∈ S ^ Fintype.card (Root s) := by

  let part (t : Finset (Root s)) : G s R :=
    G.ofEntry fun r => if r ∈ t then Decoder.entry g r else 0
  suffices hall : ∀ t, part t ∈ S ^ t.card by
    simpa [part] using hall Finset.univ
  intro t
  induction t using Finset.induction_on_max_value Root.i with
  | empty =>
    simp only [Finset.card_empty, pow_zero, Set.mem_one]
    apply entry_ext
    intro r
    simp [part]
  | insert r t hr hmax ih =>
    rw [Finset.card_insert_of_notMem hr, pow_succ']
    refine ⟨_, h r, _, ih, entry_ext ?_⟩
    intro q
    rw [entry_mul, Finset.sum_eq_zero, add_zero]
    · by_cases he : r = q
      · subst q; simp [part, Root.entry_elem, hr]
      · simp [part, Root.entry_elem, he, Ne.symm he]
    · intro k _
      rw [Root.entry_elem]
      split
      · subst r
        have hn : q.right k ∉ t := fun ht => k.property.1.not_ge (hmax _ ht)
        simp [part, hn]
      · exact zero_mul _
end

private theorem simple_of_step_one (r : Root s) (h : r.step = 1) :
    ∃ i, r = Root.simple i := by
  unfold Root.step at h
  refine ⟨⟨r.i.val, by omega⟩, Root.ext (Fin.ext rfl) (Fin.ext ?_)⟩
  change _ = r.i.val + 1
  omega

private theorem split_right (r : Root s) (h : 1 < r.step) :
    ∃ k : r.Mid, (r.right k).step = 1 := by
  unfold Root.step at h
  refine ⟨⟨⟨r.j.val - 1, by omega⟩, ?_, ?_⟩, ?_⟩
  · change r.i.val < r.j.val - 1
    omega
  · change r.j.val - 1 < r.j.val
    omega
  · change r.j.val - (r.j.val - 1) = 1
    omega

def letters (s M : ℕ) : Set (G s ℤ) :=
  {z | ∃ (i : Fin s) (t : ℤ), t.natAbs ≤ M ∧ z = simple i t}

theorem one_letters (s M : ℕ) [NeZero s] : 1 ∈ letters s M :=
  ⟨0, 0, Nat.zero_le _, (simple_zero _).symm⟩

theorem inv_letters_pow {M n : ℕ} {z : G s ℤ} (h : z ∈ letters s M ^ n) :
    z⁻¹ ∈ letters s M ^ n := by
  have hs : (letters s M)⁻¹ ⊆ letters s M := by
    rintro x ⟨i, t, ht, hz⟩
    exact ⟨i, -t, by simpa using ht, by rw [simple_neg, ← hz, inv_inv]⟩
  refine Set.pow_subset_pow_left hs ?_
  simpa only [inv_pow, Set.inv_mem_inv] using h

private theorem comm_cost (r : Root s) (k : r.Mid) {M m : ℕ} {x y : ℤ}
    (hx : (r.left k).elem x ∈ letters s M ^ m)
    (hy : (r.right k).elem y ∈ letters s M ^ m) :
    r.elem (x * y) ∈ letters s M ^ (4 * m) := by
  rw [← elem_commutator r k, show 4 * m = m + m + m + m by omega,
    pow_add, pow_add, pow_add]
  exact Set.mul_mem_mul
    (Set.mul_mem_mul (Set.mul_mem_mul hx hy) (inv_letters_pow hx)) (inv_letters_pow hy)

theorem elem_cost [NeZero s] {M : ℕ} (hM : 0 < M)
    (w : ℕ) (r : Root s) (hw : r.step ≤ w) (n : ℕ) (hn : n ≤ M ^ r.step) :
    r.elem (n : ℤ) ∈ letters s M ^ (8 ^ w : ℕ) := by
  induction w generalizing r n with
  | zero => have := r.step_pos; omega
  | succ w ih =>
    rcases (Nat.succ_le_of_lt r.step_pos).eq_or_lt with he | he
    · obtain ⟨i, rfl⟩ := simple_of_step_one r he.symm
      apply Set.subset_pow (one_letters ..) (pow_ne_zero _ (by decide))
      exact ⟨i, n, by simpa using hn, rfl⟩

    obtain ⟨k, hright⟩ := split_right r he
    have hpair (x y : ℕ) (hx : x ≤ M ^ (r.left k).step) (hy : y ≤ M) :
        r.elem ((x * y : ℕ) : ℤ) ∈ letters s M ^ (4 * 8 ^ w : ℕ) := by
      rw [Nat.cast_mul]
      exact comm_cost r k
        (ih _ (by have := r.step_left_lt k; omega) _ hx)
        (ih _ (by omega) _ (by simpa only [hright, pow_one] using hy))
    have hq : n / M ≤ M ^ (r.left k).step := Nat.div_le_of_le_mul (by
      rw [← pow_succ', ← hright, r.step_add]
      exact hn)
    rw [show n = n / M * M + 1 * (n % M) by rw [one_mul, Nat.div_add_mod'],
      Nat.cast_add, Root.elem_add,
      show (8 : ℕ) ^ (w + 1) = 4 * 8 ^ w + 4 * 8 ^ w by rw [pow_succ]; omega,
      pow_add]
    exact Set.mul_mem_mul (hpair _ _ hq le_rfl)
      (hpair 1 _ (Nat.one_le_pow _ _ hM) (Nat.mod_lt _ hM).le)

theorem prefixes {α : Type*} [Monoid α] (S : Set α) (hone : 1 ∈ S)
    {x : α} {n : ℕ} (h : x ∈ S ^ n) :
    ∃ F : ℕ → α, F 0 = 1 ∧ F n = x ∧
      (∀ k, F k ∈ S ^ n) ∧ ∀ k, ∃ z ∈ S, F (k + 1) = F k * z := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, Set.mem_one] at h
    refine ⟨fun _ => 1, rfl, h.symm, fun _ => Set.one_mem_pow hone, fun _ => ?_⟩
    exact ⟨1, hone, (one_mul _).symm⟩
  | succ n ih =>
    rw [pow_succ'] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨F, h0, hn, he, hs⟩ := ih hb
    let F' : ℕ → α
      | 0 => 1
      | k + 1 => a * F k
    refine ⟨F', rfl, congrArg (a * ·) hn, ?_, ?_⟩
    · rintro (_ | k)
      · exact Set.one_mem_pow hone
      rw [pow_succ']
      exact Set.mul_mem_mul ha (he k)
    · rintro (_ | k)
      · exact ⟨a, ha, by simp [F', h0]⟩
      obtain ⟨z, hz, hF⟩ := hs k
      exact ⟨z, hz, by simp [F', hF, mul_assoc]⟩

end OAI.NumberTheory.ABC.Transport.BoxAux
end
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Transport/Ride.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

namespace OAI.NumberTheory.ABC.Transport

open Decoder

variable {G ι κ : Type} [Fintype ι] [Fintype κ] {x y z : ι → G} {h h' ℓ ℓ' : ℝ}

section

variable [Mul G] {P : PacketSys G}

namespace Trip

theorem mono (t : Trip P x y h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Trip P x y h' ℓ' := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.mono hh hl⟩

theorem trans (t : Trip P x y h ℓ) (u : Trip P y z h' ℓ') :
    Trip P x z (h + h') (ℓ + ℓ') := by
  obtain ⟨_, t⟩ := t
  obtain ⟨_, u⟩ := u
  exact ⟨_, t.trans u⟩

theorem reindex (t : Trip P x y h ℓ) (e f : κ ≃ ι) :
    Trip P (x ∘ e) (y ∘ f) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.reindex e f⟩

theorem of_match (P : PacketSys G) (hm : Match x y ℓ) :
    Trip P x y 0 ℓ := by
  classical
  obtain ⟨e, he⟩ := hm
  have t : Trip P x (y ∘ e) 0 ℓ := ⟨_, Good.one P he⟩
  simpa [Function.comp_assoc] using t.reindex (.refl _) e.symm

theorem batch {x y : ι × κ → G}
    (t : ∀ i, Trip P (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) :
    Trip P x y h ℓ := by
  classical
  choose R ht using t
  have u : Trip P (x ∘ Prod.swap) (y ∘ Prod.swap) h ℓ :=
    ⟨_, Good.blockDiagonal ht⟩
  exact u.reindex (.prodComm ι κ) (.prodComm ι κ)

end Trip

namespace Ride

theorem mono (t : Ride P x y h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Ride P x y h' ℓ' :=
  ⟨t.forward.mono hh hl, t.backward.mono hh hl⟩

theorem symm (t : Ride P x y h ℓ) : Ride P y x h ℓ :=
  ⟨t.backward, t.forward⟩

theorem trans (t : Ride P x y h ℓ) (u : Ride P y z h' ℓ') :
    Ride P x z (h + h') (ℓ + ℓ') := by
  refine ⟨t.forward.trans u.forward, ?_⟩
  rw [add_comm h, add_comm ℓ]
  exact u.backward.trans t.backward

theorem reindex₂ (t : Ride P x y h ℓ) (e f : κ ≃ ι) :
    Ride P (x ∘ e) (y ∘ f) h ℓ :=
  ⟨t.forward.reindex e f, t.backward.reindex f e⟩

theorem reindex (t : Ride P x y h ℓ) (e : κ ≃ ι) :
    Ride P (x ∘ e) (y ∘ e) h ℓ :=
  t.reindex₂ e e

theorem of_match (P : PacketSys G) (hm : Match x y ℓ) :
    Ride P x y 0 ℓ :=
  ⟨Trip.of_match P hm, Trip.of_match P hm.symm⟩

theorem refl (P : PacketSys G) (x : ι → G) : Ride P x x 0 0 := by
  apply of_match
  exact ⟨.refl _, by simp⟩

theorem batch {x y : ι × κ → G}
    (t : ∀ i, Ride P (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) :
    Ride P x y h ℓ :=
  ⟨Trip.batch fun i => (t i).forward, Trip.batch fun i => (t i).backward⟩

end Ride

end

section Translation

variable [Semigroup G] {P : PacketSys G}

theorem Trip.leftTranslate (t : Trip P x y h ℓ) (g : G) :
    Trip P (g * x ·) (g * y ·) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.leftTranslate g⟩

theorem Ride.leftTranslate (t : Ride P x y h ℓ) (g : G) :
    Ride P (g * x ·) (g * y ·) h ℓ :=
  ⟨t.forward.leftTranslate g, t.backward.leftTranslate g⟩

end Translation

end OAI.NumberTheory.ABC.Transport
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Transport/BoxMain.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport

open scoped Pointwise
open Real Decoder BoxAux

variable {s : ℕ} {L d : ℝ}

private theorem length_bound (hs : (1000 : ℝ) ≤ s) :
    (wordLength s : ℝ) ≤ exp ((s : ℝ) ^ 2) := by
  simpa [wordLength] using budget_length hs

private theorem mask_cost [NeZero s] (u : Box s L) :
    u.val ∈ letters s ⌈exp L⌉₊ ^ wordLength s := by
  have hm : 0 < ⌈exp L⌉₊ := Nat.ceil_pos.mpr (exp_pos _)
  unfold wordLength
  rw [mul_comm, pow_mul]
  apply Set.pow_subset_pow_right (Set.one_mem_pow (one_letters ..)) (Box.root_card_aux s)
  apply mem_pow_card_root
  intro r
  rw [Box.entry_val]
  apply elem_cost hm s r r.step_le
  rw [← Nat.cast_le (α := ℝ), Nat.cast_pow]
  apply (u.coord_lt r).le.trans
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (Nat.le_ceil _) _

private theorem bound_elem (hL : 0 ≤ L) {t : ℤ} {E : ℝ}
    (h : |(t : ℝ)| ≤ exp (E + L)) (r : Root s) :
    Bound (dil L (r.elem t) - 1) E := by
  apply bound_dil_sub
  intro q
  rw [Root.entry_elem]
  split
  · apply h.trans
    have : (1 : ℝ) ≤ q.step := by exact_mod_cast q.step_pos
    gcongr
    exact le_mul_of_one_le_left hL this
  · simp only [Int.cast_zero, abs_zero]
    positivity

private theorem size_letter (sc : Scales s L d) {t : ℤ}
    (h : t.natAbs ≤ ⌈exp (L + d)⌉₊) :
    |(t : ℝ)| ≤ exp (1 + (L + d)) :=
  le_trans (by rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact Nat.cast_le.mpr h)
    (ceil_exp_le (add_nonneg sc.L_nonneg sc.d_nonneg))

private theorem bound_prefix (sc : Scales s L d) {g : G s ℤ}
    (h : g ∈ letters s ⌈exp (L + d)⌉₊ ^ wordLength s) :
    Bound (dil L g) (L / 4) := by
  apply bound_pow sc _ (length_bound sc.s_ge) h
  rintro _ ⟨i, t, ht, rfl⟩
  apply Bound.of_sub _ (add_nonneg zero_le_one sc.d_nonneg)
  apply bound_elem sc.L_nonneg
  rw [add_assoc, add_comm d]
  exact size_letter sc ht

private theorem node_match (sc : Scales s L d) {g : G s ℤ}
    (h : g ∈ letters s ⌈exp (L + d)⌉₊ ^ wordLength s)
    (i : Fin s) (j : ℤ) (hj : |(j : ℝ)| ≤ exp (L / 4)) :
    Match (fun x : Box s L => x.val * g) (fun x => x.val * g * simple i j)
      (exp (-(d / 2))) := by

  have hb : Bound (dil L (g * simple i j * g⁻¹) - 1) (-d) := by
    apply bound_conj sc _ (bound_prefix sc h)
      (bound_prefix sc (inv_letters_pow h))
    apply bound_elem sc.L_nonneg
    rwa [show -L + L / 4 + L = L / 4 by ring]
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using
    ((Box.match_right sc hb).symm.map (· * g))

private theorem leak_eq : -L / (16 * s) = -(L / (8 * s) / 2) := by
  ring

private theorem step_eq :
    (1 + 1 / (8 * (s : ℝ))) * L = L + L / (8 * s) := by ring

theorem boxTheorems : BoxTheorems where
  wordLength_le hs := length_bound (by exact_mod_cast hs)
  log_card hs hL := Box.card_bound (Scales.of_ge hs hL)
  match_central hs hL y hy := by
    rw [leak_eq]
    have sc := Scales.of_ge hs hL
    apply Match.symm
    apply Box.match_left sc
    apply bound_elem sc.L_nonneg
    exact hy.trans (exp_le_exp.mpr (by linarith only [sc.large_gap, sc.d_nonneg]))
  match_mul {s L L'} hs hL hL' g := by
    rw [leak_eq]
    have sc := Scales.of_ge hs hL
    apply Box.match_left sc
    rw [hL', step_eq]
    simpa only [sub_add_eq_sub_sub, sub_self, zero_sub] using
      g.bound_box_sub (le_add_of_nonneg_right sc.d_nonneg)
  exists_word {s L L'} hs hL hL' u := by
    have : NeZero s := ⟨by omega⟩
    have sc := Scales.of_ge hs hL
    rw [step_eq] at hL'
    subst L'
    obtain ⟨F, h0, hend, hmem, hstep⟩ :=
      prefixes _ (one_letters ..) (mask_cost u)
    refine ⟨F, h0, hend, ?_, ?_⟩
    · intro k
      obtain ⟨_, ⟨i, t, ht, rfl⟩, he⟩ := hstep k
      exact ⟨i, t, (size_letter sc ht).trans (exp_le_exp.mpr sc.gap_size), he⟩
    · intro k i j hj
      rw [leak_eq]
      exact node_match sc (hmem k) i j hj

end OAI.NumberTheory.ABC.Transport
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Transport/Shuttle.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

namespace OAI.NumberTheory.ABC.Transport

open Decoder

structure Routing (G H : Type) [Mul G] [AddCommMonoid H] [Preorder H] where
  ride {ι : Type} [Fintype ι] (x y : ι → G) (h : H) (ℓ : ℝ) : Prop
  mono {ι : Type} [Fintype ι] {x y : ι → G} {h h' : H} {ℓ ℓ' : ℝ} :
    ride x y h ℓ → h ≤ h' → ℓ ≤ ℓ' → ride x y h' ℓ'
  symm {ι : Type} [Fintype ι] {x y : ι → G} {h : H} {ℓ : ℝ} :
    ride x y h ℓ → ride y x h ℓ
  trans {ι : Type} [Fintype ι] {x y z : ι → G} {h h' : H} {ℓ ℓ' : ℝ} :
    ride x y h ℓ → ride y z h' ℓ' → ride x z (h + h') (ℓ + ℓ')
  reindex {ι κ : Type} [Fintype ι] [Fintype κ] {x y : ι → G} {h : H} {ℓ : ℝ} :
    ride x y h ℓ → ∀ e f : κ ≃ ι, ride (x ∘ e) (y ∘ f) h ℓ
  of_match {ι : Type} [Fintype ι] {x y : ι → G} {ℓ : ℝ} :
    Match x y ℓ → ride x y 0 ℓ
  batch {ι κ : Type} [Fintype ι] [Fintype κ] {x y : ι × κ → G} {h : H} {ℓ : ℝ} :
    (∀ i, ride (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) → ride x y h ℓ
  leftTranslate {ι : Type} [Fintype ι] {x y : ι → G} {h : H} {ℓ : ℝ} :
    (∀ a b c : G, a * b * c = a * (b * c)) → ride x y h ℓ →
      ∀ g : G, ride (g * x ·) (g * y ·) h ℓ

def Routing.plain {G : Type} [Mul G] (P : PacketSys G) : Routing G ℝ where
  ride := Ride P
  mono := Ride.mono
  symm := Ride.symm
  trans := Ride.trans
  reindex := Ride.reindex₂
  of_match := Ride.of_match P
  batch := Ride.batch
  leftTranslate assoc := by
    let : Semigroup G := { mul := (· * ·), mul_assoc := assoc }
    exact Ride.leftTranslate

section General

variable {G H ι κ τ : Type} [Mul G] [AddCommMonoid H] [Preorder H]
    [Fintype ι] [Fintype κ] [Fintype τ] {h h' : H} {ℓ ℓ' : ℝ} {D E : ℕ}

structure Routing.Shuttle (R : Routing G H) (x : ι → G) (y : κ → G) (h : H) (ℓ : ℝ) (D : ℕ) :
    Prop where
  pos : 0 < D
  left : Fintype.card ι ∣ D
  right : Fintype.card κ ∣ D
  ride {τ : Type} [Fintype τ] {f : τ → ι} {g : τ → κ} :
    D ∣ Fintype.card τ → EvenFibers f → EvenFibers g →
      R.ride (x ∘ f) (y ∘ g) h ℓ

variable {R : Routing G H}

theorem Routing.refl (R : Routing G H) (x : ι → G) : R.ride x x 0 0 :=
  R.of_match ⟨.refl _, by simp⟩

theorem Routing.pullback (R : Routing G H) {x y : ι → G} (t : R.ride x y h ℓ)
    {f : κ → ι} (hf : EvenFibers f) :
    R.ride (x ∘ f) (y ∘ f) h ℓ := by
  obtain ⟨e, he⟩ := hf.exists_prod
  let d := Fintype.card κ / Fintype.card ι
  have u : R.ride (fun i : Fin d × ι => x i.2) (fun i => y i.2) h ℓ :=
    R.batch fun _ => t
  have : f = fun j => (e j).1 := funext fun j => (he j).symm
  rw [this]
  exact R.reindex u (e.trans (.prodComm _ _)) (e.trans (.prodComm _ _))

namespace Routing.Shuttle

variable {x : ι → G} {y : κ → G}

theorem of_ride [Nonempty τ] {f : τ → ι} {g : τ → κ}
    (hf : EvenFibers f) (hg : EvenFibers g) (t : R.ride (x ∘ f) (y ∘ g) h ℓ) :
    Routing.Shuttle R x y h ℓ (Fintype.card τ) := by
  refine ⟨Fintype.card_pos, hf.dvd, hg.dvd, ?_⟩
  intro σ _ f' g' hd hf' hg'
  obtain ⟨a, ha⟩ := EvenFibers.exists_of_dvd hd
  obtain ⟨e, he⟩ := hf'.exists_perm (hf.comp ha)
  obtain ⟨d, hd⟩ := hg'.exists_perm (hg.comp ha)
  rw [funext he, funext hd]
  exact R.reindex (R.pullback t ha) e d

theorem of_ride_self [Nonempty ι] {w : ι → G} (t : R.ride x w h ℓ) :
    Routing.Shuttle R x w h ℓ (Fintype.card ι) :=
  of_ride EvenFibers.id EvenFibers.id t

theorem of_match [Nonempty ι] (R : Routing G H) {w : ι → G}
    (hm : Match x w ℓ) :
    Routing.Shuttle R x w 0 ℓ (Fintype.card ι) :=
  of_ride_self (R.of_match hm)

theorem refl [Nonempty ι] (R : Routing G H) (x : ι → G) :
    Routing.Shuttle R x x 0 0 (Fintype.card ι) :=
  of_ride_self (R.refl x)

theorem symm (t : Routing.Shuttle R x y h ℓ D) : Routing.Shuttle R y x h ℓ D :=
  ⟨t.pos, t.right, t.left, fun hd hf hg => R.symm (t.ride hd hg hf)⟩

theorem mono (t : Routing.Shuttle R x y h ℓ D) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Routing.Shuttle R x y h' ℓ' D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => R.mono (t.ride hd hf hg) hh hl⟩

theorem enlarge (t : Routing.Shuttle R x y h ℓ D) (hE : 0 < E) (hd : D ∣ E) :
    Routing.Shuttle R x y h ℓ E :=
  ⟨hE, t.left.trans hd, t.right.trans hd, fun he => t.ride (hd.trans he)⟩

theorem trans_same {z : τ → G} (t : Routing.Shuttle R x y h ℓ D)
    (u : Routing.Shuttle R y z h' ℓ' D) :
    Routing.Shuttle R x z (h + h') (ℓ + ℓ') D := by
  refine ⟨t.pos, t.left, u.right, ?_⟩
  intro σ _ f g hd hf hg
  obtain ⟨a, ha⟩ := EvenFibers.exists_of_dvd (t.right.trans hd)
  exact R.trans (t.ride hd hf ha) (u.ride hd ha hg)

theorem trans {z : τ → G} (t : Routing.Shuttle R x y h ℓ D)
    (u : Routing.Shuttle R y z h' ℓ' E) :
    Routing.Shuttle R x z (h + h') (ℓ + ℓ') (D * E) := by
  have hDE := Nat.mul_pos t.pos u.pos
  exact (t.enlarge hDE (dvd_mul_right _ _)).trans_same (u.enlarge hDE (dvd_mul_left _ _))

end Routing.Shuttle

end General

theorem Routing.Shuttle.leftTranslate {G H ι κ : Type} [Semigroup G]
    [AddCommMonoid H] [Preorder H] [Fintype ι] [Fintype κ]
    {R : Routing G H} {x : ι → G} {y : κ → G} {h : H} {ℓ : ℝ} {D : ℕ}
    (t : Routing.Shuttle R x y h ℓ D) (a : G) :
    Routing.Shuttle R (a * x ·) (a * y ·) h ℓ D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => R.leftTranslate mul_assoc (t.ride hd hf hg) a⟩

variable {G ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    {h h' ℓ ℓ' : ℝ} {D E : ℕ}

section

variable [Mul G] {P : PacketSys G}

theorem Shuttle.toRouting {x : ι → G} {y : κ → G} (t : Shuttle P x y h ℓ D) :
    Routing.Shuttle (Routing.plain P) x y h ℓ D :=
  ⟨t.pos, t.left, t.right, t.ride⟩

theorem Routing.Shuttle.toShuttle {x : ι → G} {y : κ → G}
    (t : Routing.Shuttle (Routing.plain P) x y h ℓ D) :
    Transport.Shuttle P x y h ℓ D :=
  ⟨t.pos, t.left, t.right, t.ride⟩

theorem Ride.pullback {x y : ι → G} (t : Ride P x y h ℓ)
    {f : κ → ι} (hf : EvenFibers f) :
    Ride P (x ∘ f) (y ∘ f) h ℓ :=
  (Routing.plain P).pullback t hf

namespace Shuttle

variable {x : ι → G} {y : κ → G}

theorem of_ride [Nonempty τ] {f : τ → ι} {g : τ → κ}
    (hf : EvenFibers f) (hg : EvenFibers g) (t : Ride P (x ∘ f) (y ∘ g) h ℓ) :
    Shuttle P x y h ℓ (Fintype.card τ) :=
  (Routing.Shuttle.of_ride (R := Routing.plain P) hf hg t).toShuttle

theorem of_ride_self [Nonempty ι] {w : ι → G} (t : Ride P x w h ℓ) :
    Shuttle P x w h ℓ (Fintype.card ι) :=
  of_ride EvenFibers.id EvenFibers.id t

theorem of_match [Nonempty ι] (P : PacketSys G) {w : ι → G}
    (hm : Match x w ℓ) :
    Shuttle P x w 0 ℓ (Fintype.card ι) :=
  of_ride_self (Ride.of_match P hm)

theorem refl [Nonempty ι] (P : PacketSys G) (x : ι → G) :
    Shuttle P x x 0 0 (Fintype.card ι) :=
  of_ride_self (Ride.refl P x)

theorem symm (t : Shuttle P x y h ℓ D) : Shuttle P y x h ℓ D :=
  t.toRouting.symm.toShuttle

theorem mono (t : Shuttle P x y h ℓ D) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Shuttle P x y h' ℓ' D :=
  (t.toRouting.mono hh hl).toShuttle

theorem enlarge (t : Shuttle P x y h ℓ D) (hE : 0 < E) (hd : D ∣ E) :
    Shuttle P x y h ℓ E :=
  (t.toRouting.enlarge hE hd).toShuttle

theorem trans_same {z : τ → G} (t : Shuttle P x y h ℓ D)
    (u : Shuttle P y z h' ℓ' D) :
    Shuttle P x z (h + h') (ℓ + ℓ') D :=
  (t.toRouting.trans_same u.toRouting).toShuttle

theorem trans {z : τ → G} (t : Shuttle P x y h ℓ D)
    (u : Shuttle P y z h' ℓ' E) :
    Shuttle P x z (h + h') (ℓ + ℓ') (D * E) :=
  (t.toRouting.trans u.toRouting).toShuttle

end Shuttle

end

theorem Shuttle.leftTranslate [Semigroup G] {P : PacketSys G} {x : ι → G} {y : κ → G}
    (t : Shuttle P x y h ℓ D) (a : G) :
    Shuttle P (a * x ·) (a * y ·) h ℓ D :=
  (t.toRouting.leftTranslate a).toShuttle

end OAI.NumberTheory.ABC.Transport
end
end
