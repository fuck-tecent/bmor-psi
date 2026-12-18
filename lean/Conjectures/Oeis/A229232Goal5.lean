import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdjoinRoot

/-
A multiplicative tour for the shifted primitive-element problem.
For odd fields use either a bipartite two-colour tour or a three-colour
block construction, selected by normalized Jacobi-sum sieves. For even fields
the sieve excludes three lines for each prime factor; its local normalized
Fourier mass is six. Exceptional field sizes use finite algebra certificates.
-/

namespace PrimitiveTour

def zig (n i : ℕ) : ℕ := if i % 2 = 0 then i / 2 else n - (i / 2 + 1)

lemma zig_lt {n i : ℕ} (hi : i < n) : zig n i < n := by
  unfold zig
  split <;> omega

lemma zig_inj {n i j : ℕ} (hi : i < n) (hj : j < n) (h : zig n i = zig n j) : i = j := by
  unfold zig at h
  split at h <;> split at h <;> omega

lemma zig_edge {n i : ℕ} (hi : i + 1 < n) :
    zig n i + zig n (i+1) = n ∨ zig n i + zig n (i+1) + 1 = n := by
  unfold zig
  split <;> split <;> omega

lemma zig_last {n : ℕ} (hn : 0 < n) : zig n (n-1) = n / 2 := by
  unfold zig
  split <;> omega

def next {n : ℕ} (i : Fin n) : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩

section Walk
variable {A : Type} [CommGroup A] [Finite A] {n : ℕ} {g : A}

lemma zig_surj (hcard : n = Nat.card A) (hg : IsPrimitiveRoot g n)
    (c : A) : Function.Bijective (fun i : Fin n => c * g ^ zig n i.val) := by
  classical
  let _ := Fintype.ofFinite A
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by rw [Fintype.card_fin, hcard, Nat.card_eq_fintype_card]⟩
  intro i j h
  exact Fin.ext (zig_inj i.isLt j.isLt (hg.pow_inj (zig_lt i.isLt)
    (zig_lt j.isLt) (mul_left_cancel h)))

noncomputable def walk (hcard : n = Nat.card A) (hg : IsPrimitiveRoot g n)
    (c : A) : Fin n ≃ A :=
  Equiv.ofBijective _ (zig_surj hcard hg c)

lemma walk_step (hcard : n = Nat.card A) (hg : IsPrimitiveRoot g n)
    (c : A) (i : Fin n) (hi : i.val + 1 < n) :
    walk hcard hg c i * walk hcard hg c (next i) = c^2 ∨
    walk hcard hg c i * walk hcard hg c (next i) = c^2 * g⁻¹ := by
  change (c * g ^ zig n i.val) * (c * g ^ zig n ((i.val + 1) % n)) = _ ∨
    (c * g ^ zig n i.val) * (c * g ^ zig n ((i.val + 1) % n)) = _
  rw [Nat.mod_eq_of_lt hi, mul_mul_mul_comm, ← pow_add, ← pow_two]
  rcases zig_edge hi with h|h
  · left
    rw [h, hg.pow_eq_one, mul_one]
  · right
    have hh : g ^ (zig n i.val + zig n (i.val + 1)) = g⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, h, hg.pow_eq_one]
    rw [hh]

lemma walk_close (hcard : n = Nat.card A) (hg : IsPrimitiveRoot g n)
    (c : A) (i : Fin n) (hi : ¬ i.val + 1 < n) :
    walk hcard hg c i * walk hcard hg c (next i) = c^2 * g^(n/2) := by
  change (c * g ^ zig n i.val) * (c * g ^ zig n ((i.val + 1) % n)) = _
  rw [show i.val + 1 = n by omega, Nat.mod_self, show i.val = n - 1 by omega,
    zig_last i.pos, show zig n 0 = 0 by simp [zig], pow_zero, mul_one]
  rw [mul_right_comm, ← pow_two]

lemma cycle_criterion (hcard : n = Nat.card A) (hg : IsPrimitiveRoot g n)
    (c : A) (P : A → Prop) (h0 : P (c^2)) (h1 : P (c^2 * g⁻¹))
    (h2 : P (c^2 * g^(n/2))) :
    ∃ a : Fin n ≃ A, ∀ i : Fin n, P (a i * a (next i)) := by
  refine ⟨walk hcard hg c, fun i => ?_⟩
  by_cases hi : i.val + 1 < n
  · rcases walk_step hcard hg c i hi with he|he
    · rwa [he]
    · rwa [he]
  · rwa [walk_close hcard hg c i hi]

end Walk

section Field
variable {F : Type} [Field F] [Fintype F] {n : ℕ} {g : Fˣ}

lemma generator (hc : n = Fintype.card F - 1) :
    ∃ g : Fˣ, IsPrimitiveRoot g n := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  exact ⟨g, IsPrimitiveRoot.iff_orderOf.mpr (by
    rw [hg, Nat.card_units, Nat.card_eq_fintype_card, hc])⟩

lemma select_square (hc : n = Fintype.card F - 1) (hn : 2 < n) :
    ∃ g c : Fˣ, IsPrimitiveRoot g n ∧ (c : F)^2 = (g : F) + 1 := by
  obtain ⟨g, hg⟩ := generator hc
  have hm : (g : F) + 1 ≠ 0 := by
    intro h
    have he : g ^ 2 = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, eq_neg_of_add_eq_zero_left h]
      simp
    have := (hg.pow_eq_one_iff_dvd 2).mp he
    exact (not_lt_of_ge (Nat.le_of_dvd (by decide : 0 < 2) this)) hn
  have hc' : n = Nat.card Fˣ := by rw [Nat.card_units, Nat.card_eq_fintype_card, hc]
  obtain ⟨i, hi⟩ := (zig_surj hc' hg 1).2 (Units.mk0 _ hm)
  simp only [one_mul] at hi
  have h := congrArg Units.val hi
  rw [Units.val_pow_eq_pow_val, Units.val_mk0] at h
  let j := zig n i.val / 2
  rcases show zig n i.val = j * 2 ∨ zig n i.val = j * 2 + 1 by unfold j; omega with hk|hk
  · refine ⟨g, g ^ j, hg, ?_⟩
    rw [Units.val_pow_eq_pow_val, ← pow_mul, ← hk, h]
  · refine ⟨g⁻¹, g ^ j, hg.inv, ?_⟩
    rw [Units.val_pow_eq_pow_val, ← pow_mul, Units.val_inv_eq_inv_val]
    rw [hk, pow_succ] at h
    apply mul_right_cancel₀ g.ne_zero
    rw [h, add_mul, inv_mul_cancel₀ g.ne_zero, one_mul, add_comm]

omit [Fintype F] in
lemma consecutive (hg : IsPrimitiveRoot g n) (c : Fˣ)
    (hc : (c : F)^2 = (g : F) + 1) :
    IsPrimitiveRoot (((c ^ 2 : Fˣ) : F) - 1) n ∧
    IsPrimitiveRoot (((c ^ 2 * g⁻¹ : Fˣ) : F) - 1) n := by
  constructor
  · rw [Units.val_pow_eq_pow_val, hc, add_sub_cancel_right, IsPrimitiveRoot.coe_units_iff]
    exact hg
  · rw [Units.val_mul, Units.val_pow_eq_pow_val, hc, add_mul, one_mul,
      Units.mul_inv, add_comm, add_sub_cancel_right, IsPrimitiveRoot.coe_units_iff]
    exact hg.inv

end Field
end PrimitiveTour

namespace PrimitiveTour
variable {A : Type} [CommGroup A] {b k j n L : ℕ} {g y x : A}

def block (g y x : A) (b k : ℕ) : A :=
  if k < 2*b then
    if k % 2 = 0 then x / y^(k/2) else y^(k/2+1)/x
  else
    if k % 2 = 0 then g*x / y^(2*b-k/2) else y^(2*b-k/2)/(g*x)

def slot (b k : ℕ) : ℕ :=
  if k < 2*b then
    if k % 2 = 0 then 2*b-1-2*(k/2) else 2*b-1+2*(k/2+1)
  else
    if k % 2 = 0 then 2*b-2*(2*b-k/2) else 2*b-2+2*(2*b-k/2)

lemma slot_lt (hk : k < 4*b) : slot b k < 4*b := by
  unfold slot
  split <;> split <;> omega

lemma slot_inj (hk : k < 4*b) (hj : j < 4*b) (h : slot b k = slot b j) : k = j := by
  unfold slot at h
  split at h <;> split at h <;> split at h <;> split at h <;> omega

lemma block_inj (g y : A) (b k : ℕ) : Function.Injective (fun x => block g y x b k) := by
  intro x z h
  change block g y x b k = block g y z b k at h
  unfold block at h
  split at h <;> split at h <;> simpa using h

lemma block_project (hk : k < 4*b) (hx : x^L = 1) (hy : y^L = (g^L)^2) :
    (block g y x b k)^L * (g^L)^(2*b-1) = (g^L)^(slot b k) := by
  have hp : ∀ i : ℕ, (y^i)^L = (g^L)^(2*i) := by
    intro i
    rw [← pow_mul, Nat.mul_comm i, pow_mul, hy, ← pow_mul]
  unfold block slot
  split <;> split
  · rw [div_pow, hx, hp, one_div, mul_comm, pow_sub _ (by omega : 2*(k/2) ≤ 2*b-1)]
  · rw [div_pow, hx, hp, div_one, mul_comm, pow_add]
  · rw [div_pow, mul_pow, hx, mul_one, hp, div_mul_eq_mul_div, ← pow_succ',
      show 2*b-1+1 = 2*b by omega, pow_sub _ (by omega : 2*(2*b-k/2) ≤ 2*b)]
    rw [div_eq_mul_inv]
  · rw [div_pow, mul_pow, hx, mul_one, hp, mul_comm, ← mul_div_assoc, ← pow_add,
      show 2*b-1 + 2*(2*b-k/2) = (2*b-2 + 2*(2*b-k/2))+1 by omega,
      pow_succ, mul_div_cancel_right]

lemma block_step (g y x : A) (hk : k+1 < 4*b) :
    block g y x b k * block g y x b (k+1) = 1 ∨
    block g y x b k * block g y x b (k+1) = g ∨
    block g y x b k * block g y x b (k+1) = y := by
  by_cases h : k < 2*b
  · by_cases he : k % 2=0
    · right; right
      rw [block, ite_eq_left h, ite_eq_left he, block, ite_eq_left (by omega : k+1 < 2*b),
        ite_eq_right (by omega : ¬(k+1) % 2=0), show (k+1)/2=k/2 by omega, pow_succ,
        div_mul_div_comm]
      rw [mul_comm (y^(k/2)), ← mul_assoc, mul_comm (y^(k/2)), mul_comm x y, mul_assoc,
        mul_div_cancel_right]
    · by_cases hs : k+1 < 2*b
      · left
        rw [block, ite_eq_left h, ite_eq_right he, block, ite_eq_left hs,
          ite_eq_left (by omega : (k+1) % 2=0), show (k+1)/2=k/2+1 by omega]
        simp
      · right; left
        rw [block, ite_eq_left h, ite_eq_right he, block, ite_eq_right hs,
          ite_eq_left (by omega : (k+1) % 2=0), show 2*b-(k+1)/2=k/2+1 by omega,
          div_mul_div_comm, mul_comm x, ← mul_assoc, mul_comm (y^(k/2+1)) g,
          mul_assoc, mul_div_cancel_right]
  · by_cases he : k % 2=0
    · left
      rw [block, ite_eq_right h, ite_eq_left he, block, ite_eq_right (by omega : ¬k+1 < 2*b),
        ite_eq_right (by omega : ¬(k+1) % 2=0), show (k+1)/2=k/2 by omega]
      simp
    · right; right
      rw [block, ite_eq_right h, ite_eq_right he, block, ite_eq_right (by omega : ¬k+1 < 2*b),
        ite_eq_left (by omega : (k+1) % 2=0), show 2*b-k/2=(2*b-(k+1)/2)+1 by omega,
        pow_succ', div_mul_div_comm, mul_assoc, mul_comm (g*x), mul_div_cancel_right]

lemma block_next (g y x : A) (hk : k+1 = 4*b) :
    block g y x b k * block g y (x * (g^2/y)) b 0 = g := by
  rw [block, ite_eq_right (by omega : ¬k < 2*b), ite_eq_right (by omega : ¬k % 2=0),
    show 2*b-k/2=1 by omega, pow_one, block, ite_eq_left (by omega : 0 < 2*b),
    ite_eq_left (by decide : 0 % 2=0), Nat.zero_div, pow_zero, div_one,
    ← mul_div_assoc, div_mul_div_comm, pow_two]
  rw [show y*(x*(g*g)) = g*(g*x*y) by ac_rfl, mul_div_cancel_right]

def snake (g y : A) (b i : ℕ) : A :=
  block g y ((g^2/y)^(i/(4*b))) b (i % (4*b))

lemma snake_bij [Finite A] (hcard : n = Nat.card A) (hg : IsPrimitiveRoot g n)
    (ht : IsPrimitiveRoot (g^2/y) L) (hn : n = L*(4*b)) (hb : 0 < b) :
    Function.Bijective (fun i : Fin n => snake g y b i.val) := by
  classical
  let _ := Fintype.ofFinite A
  have hy : y^L = (g^L)^2 := by
    have he := ht.pow_eq_one
    rw [div_pow, div_eq_one, ← pow_mul, Nat.mul_comm, pow_mul] at he
    exact he.symm
  have hx : ∀ j : ℕ, ((g^2/y)^j)^L = 1 := by
    intro j
    rw [← pow_mul, Nat.mul_comm, pow_mul, ht.pow_eq_one, one_pow]
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by rw [Fintype.card_fin, hcard, Nat.card_eq_fintype_card]⟩
  intro i j hij
  change snake g y b i.val = snake g y b j.val at hij
  unfold snake at hij
  have hi := Nat.mod_lt i.val (show 0 < 4*b by omega)
  have hj := Nat.mod_lt j.val (show 0 < 4*b by omega)
  have hm := congrArg (fun a => a^L * (g^L)^(2*b-1)) hij
  simp only [block_project hi (hx _) hy, block_project hj (hx _) hy] at hm
  have hslot := (hg.pow i.pos hn).pow_inj (slot_lt hi) (slot_lt hj) hm
  have hr := slot_inj hi hj hslot
  rw [hr] at hij
  have hd : ∀ k : Fin n, k.val/(4*b) < L := fun k =>
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 4*b)).mpr (hn ▸ k.isLt)
  have hq := ht.pow_inj (hd i) (hd j) (block_inj g y b _ hij)
  apply Fin.ext
  calc
    i.val = 4*b*(i.val/(4*b)) + i.val % (4*b) := (Nat.div_add_mod _ _).symm
    _ = 4*b*(j.val/(4*b)) + j.val % (4*b) := by rw [hq, hr]
    _ = j.val := Nat.div_add_mod _ _

lemma snake_step (ht : IsPrimitiveRoot (g^2/y) L) (hn : n = L*(4*b)) (hb : 0 < b)
    (i : Fin n) :
    snake g y b i.val * snake g y b (next i).val = 1 ∨
    snake g y b i.val * snake g y b (next i).val = g ∨
    snake g y b i.val * snake g y b (next i).val = y := by
  have hpos : 0 < 4*b := by omega
  have hd := Nat.mod_lt i.val hpos
  have he := Nat.div_add_mod i.val (4*b)
  by_cases h : i.val+1 < n
  · have hnext : (next i).val = i.val+1 := Nat.mod_eq_of_lt h
    unfold snake
    rw [hnext]
    by_cases hs : i.val % (4*b)+1 < 4*b
    · have hq : (i.val+1)/(4*b) = i.val/(4*b) := by
        rw [show i.val+1 = (i.val % (4*b)+1) + (i.val/(4*b))*(4*b) by
          rw [Nat.mul_comm (i.val/(4*b))]; omega, Nat.add_mul_div_right _ _ hpos,
          Nat.div_eq_of_lt hs, zero_add]
      have hr : (i.val+1) % (4*b) = i.val % (4*b)+1 := by
        rw [show i.val+1 = (i.val % (4*b)+1) + (i.val/(4*b))*(4*b) by
          rw [Nat.mul_comm (i.val/(4*b))]; omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
      rw [hq,hr]
      exact block_step _ _ _ hs
    · right; left
      have hs' : i.val % (4*b)+1 = 4*b := by omega
      have hg : i.val+1 = (i.val/(4*b)+1)*(4*b) := by
        rw [Nat.add_mul, one_mul, Nat.mul_comm (i.val/(4*b))]
        omega
      rw [hg, Nat.mul_div_cancel _ hpos, Nat.mul_mod_left, pow_succ (g^2/y) (i.val/(4*b))]
      exact block_next g y ((g^2/y)^(i.val/(4*b))) hs'
  · right; left
    have hn' : i.val+1=n := by omega
    have hn0 : (next i).val = 0 := by
      change (i.val+1) % n = 0
      rw [hn', Nat.mod_self]
    have hr : i.val % (4*b)+1 = 4*b := by
      have hh : (i.val % (4*b)+1) % (4*b) = 0 := by
        rw [Nat.mod_add_mod, hn', hn, Nat.mul_mod_left]
      by_contra hh'
      rw [Nat.mod_eq_of_lt (by omega : i.val % (4*b)+1 < 4*b)] at hh
      omega
    have hq : i.val/(4*b)+1 = L := by
      apply Nat.eq_of_mul_eq_mul_right hpos
      rw [Nat.add_mul, one_mul, Nat.mul_comm (i.val/(4*b))]
      omega
    have hpow : (g^2/y)^(i.val/(4*b)) * (g^2/y) = 1 := by rw [← pow_succ, hq, ht.pow_eq_one]
    unfold snake
    rw [hn0, Nat.zero_div, Nat.zero_mod, pow_zero, ← hpow]
    exact block_next g y ((g^2/y)^(i.val/(4*b))) hr

theorem snake_cycle [Finite A] (hcard : n = Nat.card A) (hg : IsPrimitiveRoot g n)
    (c y : A) {p : ℕ} (hpy : (g^2/y)^p = 1) (hn : n = 4*p) (hp : 0 < p)
    (P : A → Prop) (h0 : P (c^2)) (h1 : P (c^2*g)) (h2 : P (c^2*y)) :
    ∃ a : Fin n ≃ A, ∀ i : Fin n, P (a i * a (next i)) := by
  let L := orderOf (g^2/y)
  have ht : IsPrimitiveRoot (g^2/y) L := IsPrimitiveRoot.iff_orderOf.mpr rfl
  obtain ⟨b,hb⟩ := orderOf_dvd_of_pow_eq_one hpy
  have hb' : 0 < b := Nat.pos_of_ne_zero (fun he => by rw [he, mul_zero] at hb; omega)
  have hm : n = L*(4*b) := by rw [hn,hb]; unfold L; ring
  let a : Fin n ≃ A := Equiv.ofBijective _ (snake_bij hcard hg ht hm hb')
  refine ⟨a.trans (Equiv.mulLeft c), fun i => ?_⟩
  change P ((c * snake g y b i.val) * (c * snake g y b (next i).val))
  rw [mul_mul_mul_comm, ← pow_two]
  rcases snake_step ht hm hb' i with he|he|he
  · rwa [he,mul_one]
  · rwa [he]
  · rwa [he]

end PrimitiveTour

namespace PrimitiveTour
open Finset
noncomputable section
variable {F : Type} [Field F] [Fintype F]

lemma mc_norm (χ : MulChar F ℂ) {a : F} (ha : a ≠ 0) :
    ‖χ a‖ = 1 := by
  have h : χ a * star (χ a) = 1 := by
    rw [MulChar.star_apply', ← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply
      (isUnit_iff_ne_zero.mpr ha)]
  have h' : ‖χ a‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.ofReal_one]
    exact h
  exact (sq_eq_one_iff.mp h').resolve_right (by have := norm_nonneg (χ a); linarith)

lemma j_conj (χ ψ : MulChar F ℂ) :
    star (jacobiSum χ ψ) = jacobiSum χ⁻¹ ψ⁻¹ := by
  unfold jacobiSum
  rw [star_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [star_mul, MulChar.star_apply', MulChar.star_apply', mul_comm]

lemma j_bound {χ : MulChar F ℂ} (hc : χ ≠ 1) (ψ : MulChar F ℂ) :
    ‖jacobiSum ψ χ‖ ≤ Real.sqrt (Fintype.card F) := by
  have hs : 1 ≤ Real.sqrt (Fintype.card F) := by
    apply Real.one_le_sqrt.mpr
    exact_mod_cast (show 1 ≤ Fintype.card F from Fintype.card_pos)
  by_cases hp : ψ = 1
  · rw [hp, jacobiSum_one_nontrivial hc, norm_neg, norm_one]
    exact hs
  by_cases ht : ψ * χ = 1
  · have he : χ = ψ⁻¹ := eq_inv_of_mul_eq_one_right ht
    rw [he, jacobiSum_nontrivial_inv hp, norm_neg, mc_norm ψ (neg_ne_zero.mpr one_ne_zero)]
    exact hs
  have hz : ringChar ℂ ≠ ringChar F := by
    rw [ringChar.eq_zero]
    exact (CharP.ringChar_ne_zero_of_finite F).symm
  have he : ‖jacobiSum ψ χ‖ ^ 2 = Fintype.card F := by
    apply Complex.ofReal_injective
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.ofReal_natCast]
    change jacobiSum ψ χ * star (jacobiSum ψ χ) = _
    rw [j_conj, jacobiSum_mul_jacobiSum_inv hz hp hc ht]
  exact le_of_eq (by rw [← he, Real.sqrt_sq (norm_nonneg _)])

def twisted (f : F → ℂ) (ψ : MulChar F ℂ) : ℂ := ∑ x : F, ψ x * f x

lemma shift_eq (χ ψ : MulChar F ℂ) :
    twisted (fun x => χ (1+x)) ψ = ψ (-1) * jacobiSum ψ χ := by
  unfold twisted jacobiSum
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.neg F) _ _ fun x => ?_
  change ψ x * χ (1+x) = ψ (-1) * (ψ (-x) * χ (1 - -x))
  rw [← mul_assoc, ← map_mul, neg_mul_neg, one_mul, sub_neg_eq_add]

lemma diff_eq (χ ψ : MulChar F ℂ) :
    twisted (fun x => χ (x-1)) ψ = χ (-1) * jacobiSum ψ χ := by
  unfold twisted jacobiSum
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_left_comm, ← map_mul, neg_one_mul, neg_sub]

lemma j_ready {χ : MulChar F ℂ} (hc : χ ≠ 1) {f : F → ℂ}
    (hf : (f = fun x => χ (1+x)) ∨ (f = fun x => χ (x-1))) :
    (∀ ψ, ‖twisted f ψ‖ ≤ Real.sqrt (Fintype.card F)) ∧ ‖twisted f 1‖ = 1 := by
  constructor
  · intro ψ
    rcases hf with rfl|rfl
    · rw [shift_eq, norm_mul, mc_norm ψ (neg_ne_zero.mpr one_ne_zero), one_mul]
      exact j_bound hc ψ
    · rw [diff_eq, norm_mul, mc_norm χ (neg_ne_zero.mpr one_ne_zero), one_mul]
      exact j_bound hc ψ
  · rcases hf with rfl|rfl
    · rw [shift_eq, norm_mul, mc_norm _ (neg_ne_zero.mpr one_ne_zero),
        jacobiSum_one_nontrivial hc, norm_neg, norm_one, one_mul]
    · rw [diff_eq, norm_mul, mc_norm _ (neg_ne_zero.mpr one_ne_zero),
        jacobiSum_one_nontrivial hc, norm_neg, norm_one, one_mul]

end
end PrimitiveTour

namespace PrimitiveTour
open Finset
noncomputable section
variable {F : Type} [Field F] [Fintype F] {n p : ℕ} {θ : MulChar F ℂ}

def screen (θ : MulChar F ℂ) (n p : ℕ) (x : F) : ℂ :=
  1 - (∑ i ∈ range (p-1), ((θ ^ (n/p)) ^ (i+1)) x) / ((p-1 : ℕ) : ℂ)

def sift (θ : MulChar F ℂ) (n : ℕ) (S : Finset ℕ) (f : F → ℂ) (x : F) : ℂ :=
  (∏ p ∈ S, screen θ n p x) * f x

omit [Fintype F] in
lemma sift_empty (θ : MulChar F ℂ) (n : ℕ) (f : F → ℂ) : sift θ n ∅ f = f := by
  funext x
  simp [sift]

lemma sift_step (θ : MulChar F ℂ) (n : ℕ) {S : Finset ℕ} (hp : p ∉ S)
    (f : F → ℂ) (ψ : MulChar F ℂ) :
    twisted (sift θ n (insert p S) f) ψ =
    twisted (sift θ n S f) ψ -
      (∑ i ∈ range (p-1), twisted (sift θ n S f) (ψ * (θ ^ (n/p)) ^ (i+1))) /
        ((p-1 : ℕ) : ℂ) := by
  unfold twisted sift screen
  rw [sum_comm (s := range (p-1)), Finset.sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_insert hp]
  simp only [MulChar.mul_apply, ← sum_mul, ← mul_sum]
  ring

lemma norm_average {d : ℕ} (hd : 0 < d) (f : ℕ → ℂ) {B : ℝ} (h : ∀ i, ‖f i‖ ≤ B) :
    ‖(∑ i ∈ range d, f i) / (d : ℂ)‖ ≤ B := by
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity : 0 < (d : ℝ))]
  calc
    _ ≤ ∑ i ∈ range d, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range d, B := sum_le_sum fun i _ => h i
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

lemma sift_norm (θ : MulChar F ℂ) (n : ℕ) {S : Finset ℕ} (hs : S ⊆ n.primeFactors)
    {f : F → ℂ} {B : ℝ} (hf : ∀ ψ, ‖twisted f ψ‖ ≤ B) :
    ∀ ψ, ‖twisted (sift θ n S f) ψ‖ ≤ 2^S.card * B := by
  induction S using Finset.induction_on with
  | empty =>
    simpa [sift_empty] using hf
  | @insert p S hp ih =>
    have hm := (Nat.mem_primeFactors.mp (hs (mem_insert_self p S))).1.two_le
    have hh := ih (fun _ hx => hs (mem_insert_of_mem hx))
    intro ψ
    rw [sift_step θ n hp, card_insert_of_notMem hp, pow_succ]
    refine (norm_sub_le _ _).trans ((add_le_add (hh ψ)
      (norm_average (by omega : 0 < p-1) _ (fun _ => hh _))).trans ?_)
    apply le_of_eq
    ring

lemma sift_norm_one (θ : MulChar F ℂ) (n : ℕ) {S : Finset ℕ} (hs : S ⊆ n.primeFactors)
    {f : F → ℂ} {B : ℝ} (hf : ∀ ψ, ‖twisted f ψ‖ ≤ B) :
    ‖twisted (sift θ n S f) 1‖ ≤ ‖twisted f 1‖ + (2^S.card - 1)*B := by
  induction S using Finset.induction_on with
  | empty =>
    simp [sift_empty]
  | @insert p S hp ih =>
    have hm := (Nat.mem_primeFactors.mp (hs (mem_insert_self p S))).1.two_le
    have hs' : S ⊆ n.primeFactors := fun _ hx => hs (mem_insert_of_mem hx)
    have hh := sift_norm θ n hs' hf
    rw [sift_step θ n hp, card_insert_of_notMem hp, pow_succ]
    refine (norm_sub_le _ _).trans ((add_le_add (ih hs')
      (norm_average (by omega : 0 < p-1) _ (fun _ => hh _))).trans ?_)
    apply le_of_eq
    ring

omit [Fintype F] in
lemma screen_root (ht : IsPrimitiveRoot θ n) (hp : p ∈ n.primeFactors) :
    IsPrimitiveRoot (θ^(n/p)) p := by
  obtain ⟨_,hdiv,hn⟩ := Nat.mem_primeFactors.mp hp
  exact ht.pow (Nat.pos_of_ne_zero hn) (Nat.div_mul_cancel hdiv).symm

lemma sift_const (ht : IsPrimitiveRoot θ n)
    {S : Finset ℕ} (hs : S ⊆ n.primeFactors)
    {ψ : MulChar F ℂ} {d : ℕ} (hd : ψ^d = 1)
    (hp : ∀ p ∈ S, ¬ p ∣ d) :
    twisted (sift θ n S (fun _ => 1)) ψ = twisted (fun _ => 1) ψ := by
  induction S using Finset.induction_on generalizing ψ d with
  | empty => simp [sift_empty]
  | @insert p S hps ih =>
    have hin := hs (mem_insert_self p S)
    have hpr := (Nat.mem_primeFactors.mp hin).1
    have hs' : S ⊆ n.primeFactors := fun _ hx => hs (mem_insert_of_mem hx)
    have hh : ∀ q ∈ S, ¬ q ∣ d := fun q hq => hp q (mem_insert_of_mem hq)
    rw [sift_step θ n hps, ih hs' hd hh]
    suffices he : (∑ i ∈ range (p-1), twisted (sift θ n S (fun _ => 1))
        (ψ * (θ ^ (n/p)) ^ (i+1))) = 0 by rw [he, zero_div, sub_zero]
    apply sum_eq_zero
    intro i hi
    have hroot := screen_root ht hin
    have hor : (ψ * (θ ^ (n/p)) ^ (i+1)) ^ (d*p) = 1 := by
      rw [mul_pow, pow_mul, hd, one_pow, one_mul, ← pow_mul,
        show (i+1)*(d*p) = p*((i+1)*d) by ring, pow_mul, hroot.pow_eq_one, one_pow]
    have hcp : ∀ q ∈ S, ¬ q ∣ d*p := by
      intro q hq hdq
      have hq' := (Nat.mem_primeFactors.mp (hs' hq)).1
      have he := ((Nat.dvd_prime hpr).mp ((hq'.dvd_mul.mp hdq).resolve_left
        (hh q hq))).resolve_left hq'.ne_one
      exact hps (he ▸ hq)
    rw [ih hs' hor hcp]
    have hnt : ψ * (θ ^ (n/p)) ^ (i+1) ≠ 1 := by
      intro he
      have hr := congrArg (· ^ d) he
      rw [mul_pow, hd, one_mul, one_pow, ← pow_mul] at hr
      have hdv := (hpr.dvd_mul.mp ((hroot.pow_eq_one_iff_dvd _).mp hr)).resolve_right
        (hp p (mem_insert_self p S))
      have := Nat.le_of_dvd (by omega : 0 < i+1) hdv
      rw [mem_range] at hi
      omega
    simpa [twisted] using MulChar.sum_eq_zero_of_ne_one hnt

end
end PrimitiveTour

namespace PrimitiveTour
open Finset
noncomputable section
variable {F : Type} [Field F] [Fintype F] {n p : ℕ} {θ : MulChar F ℂ}

lemma eval_generator {g : Fˣ} (hc : n = Fintype.card F - 1)
    (hg : IsPrimitiveRoot g n) (ht : IsPrimitiveRoot θ p) :
    IsPrimitiveRoot (θ (g : F)) p := by
  have hcard : n = Nat.card Fˣ := by rw [Nat.card_units, Nat.card_eq_fintype_card, hc]
  constructor
  · rw [← MulChar.pow_apply_coe, ht.pow_eq_one, MulChar.one_apply_coe]
  · intro k hk
    apply ht.dvd_of_pow_eq_one
    apply MulChar.ext
    intro u
    obtain ⟨i, hi⟩ := (zig_surj hcard hg 1).2 u
    simp only [one_mul] at hi
    rw [MulChar.one_apply_coe, ← hi, Units.val_pow_eq_pow_val, map_pow, MulChar.pow_apply_coe,
      hk, one_pow]

lemma full_character (hc : n = Fintype.card F - 1) :
    ∃ θ : MulChar F ℂ, IsPrimitiveRoot θ n := by
  have hn : n ≠ 0 := by have := Fintype.one_lt_card (α := F); omega
  obtain ⟨χ,hχ⟩ := MulChar.exists_mulChar_orderOf F (dvd_of_eq hc)
    (Complex.isPrimitiveRoot_exp n hn)
  exact ⟨χ,IsPrimitiveRoot.iff_orderOf.mpr hχ⟩

def mass (θ : MulChar F ℂ) (n : ℕ) (x : F) : ℂ :=
  (1 : MulChar F ℂ) x * (∏ p ∈ n.primeFactors, screen θ n p x)

omit [Fintype F] in
lemma mass_zero (θ : MulChar F ℂ) (n : ℕ) : mass θ n 0 = 0 := by
  rw [mass, MulChar.map_zero, zero_mul]

lemma mass_sum (hc : n = Fintype.card F - 1) (ht : IsPrimitiveRoot θ n) :
    (∑ x : F, mass θ n x) = n := by
  classical
  have he := sift_const ht (Finset.Subset.refl n.primeFactors)
    (one_pow 1 : (1 : MulChar F ℂ)^1 = 1)
    (fun p hp => (Nat.mem_primeFactors.mp hp).1.not_dvd_one)
  simp only [twisted, sift, mul_one] at he
  unfold mass
  rw [he, MulChar.sum_one_eq_card_units, Fintype.card_units, hc]

omit [Fintype F] in
lemma screen_zero {u : Fˣ} (hp : p ∈ n.primeFactors) (hu : u^(n/p) = 1)
    (θ : MulChar F ℂ) : screen θ n p u = 0 := by
  have hh := (Nat.mem_primeFactors.mp hp).1.two_le
  have hn : ((p-1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show p-1 ≠ 0 by omega)
  have he : (θ^(n/p)) (u : F) = 1 := by
    rw [MulChar.pow_apply_coe, ← map_pow, ← Units.val_pow_eq_pow_val, hu, Units.val_one, map_one]
  simp only [screen, MulChar.pow_apply_coe (θ^(n/p)), he, one_pow, sum_const, card_range,
    nsmul_eq_mul, mul_one, div_self hn, sub_self]

lemma mass_support (hc : n = Fintype.card F - 1) {x : F} (hm : mass θ n x ≠ 0) :
    ∃ u : Fˣ, (u : F) = x ∧ IsPrimitiveRoot u n := by
  have hx : x ≠ 0 := fun h => hm (h ▸ mass_zero θ n)
  let u : Fˣ := Units.mk0 x hx
  have hcard : n = Nat.card Fˣ := by rw [Nat.card_units, Nat.card_eq_fintype_card, hc]
  have hd : orderOf u ∣ n := by rw [hcard]; exact orderOf_dvd_natCard u
  refine ⟨u,rfl,IsPrimitiveRoot.iff_orderOf.mpr ?_⟩
  by_contra he
  have hn : n ≠ 0 := by have := Fintype.one_lt_card (α := F); omega
  obtain ⟨k,hk⟩ := hd
  obtain ⟨p,hpr,hpk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by
    intro h
    rw [h, mul_one] at hk
    exact he hk.symm)
  have hp : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hpr, hk ▸ dvd_mul_of_dvd_right hpk _, hn⟩
  have hd' : orderOf u ∣ n/p := Nat.dvd_div_of_mul_dvd (by
    rw [Nat.mul_comm p, hk]
    exact Nat.mul_dvd_mul_left _ hpk)
  have hu : u^(n/p) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd'
  have hz : screen θ n p x = 0 := screen_zero hp hu θ
  apply hm
  rw [mass, prod_eq_zero hp hz, mul_zero]

lemma mass_value (hc : n = Fintype.card F - 1) (ht : IsPrimitiveRoot θ n)
    {u : Fˣ} (hu : IsPrimitiveRoot u n) :
    mass θ n u = ∏ p ∈ n.primeFactors, (1 - (-1 : ℂ) / ((p-1 : ℕ) : ℂ)) := by
  rw [mass, MulChar.one_apply_coe, one_mul]
  apply prod_congr rfl
  intro p hp
  have hroot := eval_generator hc hu (screen_root ht hp)
  have hp' := (Nat.mem_primeFactors.mp hp).1.one_lt
  have hs : (∑ i ∈ range (p-1), ((θ ^ (n/p)) ^ (i+1)) (u : F)) = -1 := by
    have hh := geom_sum_eq (hroot.ne_one hp') p
    rw [hroot.pow_eq_one, sub_self, zero_div] at hh
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ p), Finset.sum_range_succ', pow_zero] at hh
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at hh
    simp only [MulChar.pow_apply_coe (θ^(n/p))]
    exact eq_neg_of_add_eq_zero_left hh
  rw [screen, hs]

lemma mass_bound (θ : MulChar F ℂ) (n : ℕ) {χ : MulChar F ℂ} (hc : χ ≠ 1)
    {f : F → ℂ} (hf : (f = fun x => χ (1+x)) ∨ (f = fun x => χ (x-1))) :
    ‖∑ x : F, mass θ n x * f x‖ ≤ 1 + (2^n.primeFactors.card - 1)*Real.sqrt (Fintype.card F) := by
  have h := sift_norm_one θ n (Finset.Subset.refl n.primeFactors) (j_ready hc hf).1
  rw [(j_ready hc hf).2] at h
  simp only [twisted,sift,mass,mul_assoc] at h ⊢
  exact h

end
end PrimitiveTour

namespace PrimitiveTour
section Pair
variable {A : Type} [CommGroup A] [Finite A] {n m : ℕ} {u v : A}

def alt (u v : A) (i : ℕ) : A :=
  if i % 2 = 0 then v ^ (i / 2) else u * (v ^ (i / 2))⁻¹

omit [Finite A] in
lemma alt_pow (hv : IsPrimitiveRoot v m) (u : A) (i : ℕ) :
    (alt u v i) ^ m = if i % 2 = 0 then 1 else u ^ m := by
  have he : (v ^ (i / 2)) ^ m = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hv.pow_eq_one, one_pow]
  unfold alt
  split
  · exact he
  · rw [mul_pow, inv_pow, he, inv_one, mul_one]

lemma alt_bij (hc : n = Nat.card A) (hm : n = 2 * m) (hv : IsPrimitiveRoot v m)
    (hu : u^m ≠ 1) : Function.Bijective (fun i : Fin n => alt u v i.val) := by
  classical
  let _ := Fintype.ofFinite A
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by rw [Fintype.card_fin, hc, Nat.card_eq_fintype_card]⟩
  intro i j hij
  have he := congrArg (· ^ m) hij
  simp only [alt_pow hv] at he
  change alt u v i.val = alt u v j.val at hij
  apply Fin.ext
  have hi : i.val / 2 < m := by omega
  have hj : j.val / 2 < m := by omega
  unfold alt at hij
  split at hij <;> split at hij
  · have := hv.pow_inj hi hj hij
    omega
  · rename_i h1 h2
    rw [ite_eq_left h1, ite_eq_right h2] at he
    exact (hu he.symm).elim
  · rename_i h1 h2
    rw [ite_eq_right h1, ite_eq_left h2] at he
    exact (hu he).elim
  · have := hv.pow_inj hi hj (inv_injective (mul_left_cancel hij))
    omega

omit [Finite A] in
lemma alt_step (hm : n = 2 * m) (hv : IsPrimitiveRoot v m) (u : A)
    (i : Fin n) : alt u v i.val * alt u v (next i).val = u ∨
      alt u v i.val * alt u v (next i).val = u * v := by
  by_cases hi : i.val + 1 < n
  · have hn : (next i).val = i.val + 1 := Nat.mod_eq_of_lt hi
    rw [hn]
    by_cases h : i.val % 2 = 0
    · left
      rw [alt, alt, ite_eq_left h, ite_eq_right (by omega : ¬ (i.val + 1) % 2 = 0),
        show (i.val + 1) / 2 = i.val / 2 by omega]
      rw [mul_comm, mul_assoc, inv_mul_cancel, mul_one]
    · right
      rw [alt, alt, ite_eq_right h, ite_eq_left (by omega : (i.val + 1) % 2 = 0),
        show (i.val + 1) / 2 = i.val / 2 + 1 by omega, pow_succ]
      rw [mul_assoc, inv_mul_cancel_left]
  · have hn : (next i).val = 0 := by
      change (i.val + 1) % n = 0
      rw [show i.val + 1 = n by omega, Nat.mod_self]
    right
    have hv' : (v ^ (i.val / 2))⁻¹ = v := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ, show i.val / 2 + 1 = m by omega, hv.pow_eq_one]
    rw [hn, alt, ite_eq_right (by omega : ¬ i.val % 2 = 0), hv',
      show alt u v 0 = 1 by simp [alt], mul_one]

lemma two_color (hc : n = Nat.card A) (hm : n = 2 * m) (hv : IsPrimitiveRoot v m)
    (hu : u^m ≠ 1) (P : A → Prop) (ha : P u) (hb : P (u * v)) :
    ∃ a : Fin n ≃ A, ∀ i : Fin n, P (a i * a (next i)) := by
  refine ⟨Equiv.ofBijective _ (alt_bij hc hm hv hu), fun i => ?_⟩
  change P (alt u v i.val * alt u v (next i).val)
  rcases alt_step hm hv u i with he|he
  · rwa [he]
  · rwa [he]
end Pair

section Field
variable {F : Type} [Field F] [Fintype F] {n m : ℕ} {u v : Fˣ}

lemma two_field (hc : n = Fintype.card F - 1) (hm : n = 2 * m)
    (hv : IsPrimitiveRoot (v / u) m) (hu : u^m ≠ 1)
    (f : F → F) (ha : IsPrimitiveRoot (f u) n) (hb : IsPrimitiveRoot (f v) n) :
    ∃ a : Fin n ≃ Fˣ, ∀ i : Fin n, IsPrimitiveRoot (f ((a i : F) * (a (next i) : F))) n := by
  have hcard : n = Nat.card Fˣ := by rw [Nat.card_units, Nat.card_eq_fintype_card, hc]
  apply two_color hcard hm hv hu (fun t => IsPrimitiveRoot (f t) n) ha
  rwa [mul_div_cancel]

end Field
end PrimitiveTour

namespace PrimitiveTour
section Group
variable {G : Type} [CommGroup G] {m : ℕ} {u : G}

lemma half_not_one (h : 0 < m) (hu : IsPrimitiveRoot u (2*m)) : u^m ≠ 1 := by
  intro he
  have := Nat.le_of_dvd h ((hu.pow_eq_one_iff_dvd _).mp he)
  omega
end Group

section Field
variable {F : Type} [Field F] {m : ℕ} {x : Fˣ}

lemma shifted_unit (hx : IsPrimitiveRoot x (2*m)) (hm : 1 < m) :
    ∃ u : Fˣ, (u : F) = (x : F) + 1 := by
  have hn : (x : F) + 1 ≠ 0 := by
    intro h
    have he : x^2 = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, eq_neg_of_add_eq_zero_left h]
      simp
    have := Nat.le_of_dvd (by decide : 0 < 2) ((hx.pow_eq_one_iff_dvd 2).mp he)
    omega
  exact ⟨Units.mk0 _ hn, rfl⟩

lemma pow_sign [Fintype F] (hc : 2*m = Fintype.card F - 1) (u : Fˣ)
    (hu : u^m ≠ 1) :
    (u : F)^m = -1 := by
  have h : ((u : F)^m)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, hc, FiniteField.pow_card_sub_one_eq_one _ u.ne_zero]
  apply (sq_eq_one_iff.mp h).resolve_left
  intro e
  exact hu (Units.ext (by rw [Units.val_pow_eq_pow_val, e, Units.val_one]))

end Field
end PrimitiveTour

namespace PrimitiveTour
open Finset
noncomputable section
variable {F : Type} [Field F] [Fintype F] {n p : ℕ} {θ : MulChar F ℂ}

lemma mass_inv (hc : n = Fintype.card F - 1) (ht : IsPrimitiveRoot θ n) (x : F) :
    mass θ n x = mass θ n x⁻¹ := by
  have aux : ∀ y : F, mass θ n y ≠ 0 → mass θ n y = mass θ n y⁻¹ := by
    intro y hy
    obtain ⟨u,rfl,hu⟩ := mass_support hc hy
    rw [← Units.val_inv_eq_inv_val, mass_value hc ht hu, mass_value hc ht hu.inv]
  by_cases h : mass θ n x = 0
  · by_cases h' : mass θ n x⁻¹ = 0
    · rw [h,h']
    · simpa using (aux _ h').symm
  · exact aux x h

lemma full_detect (hc : n = Fintype.card F - 1) (ht : IsPrimitiveRoot θ n) (u : Fˣ) :
    θ u = 1 ↔ u = 1 := by
  obtain ⟨g,hg⟩ := generator hc
  have hcard : n = Nat.card Fˣ := by rw [Nat.card_units, Nat.card_eq_fintype_card, hc]
  obtain ⟨i,hi⟩ := (zig_surj hcard hg 1).2 u
  simp only [one_mul] at hi
  rw [← hi, Units.val_pow_eq_pow_val, map_pow, (eval_generator hc hg ht).pow_eq_one_iff_dvd,
    hg.pow_eq_one_iff_dvd]

lemma diff_shift (hc : 2*p = Fintype.card F - 1) (hp : 3 < p)
    (hi : 1 + (2^((2*p).primeFactors.card) - 1)*Real.sqrt (Fintype.card F) < (2*p : ℕ)) :
    ∃ x u : Fˣ, IsPrimitiveRoot x (2*p) ∧ (u : F) = (x : F)-1 ∧ u^p ≠ 1 := by
  obtain ⟨θ,ht⟩ := full_character hc
  let χ : MulChar F ℂ := θ^p
  have hr : IsPrimitiveRoot χ 2 := ht.pow (by omega) (Nat.mul_comm 2 p)
  have hb := mass_bound θ (2*p) (hr.ne_one (by decide))
    (f := fun x => χ (x-1)) (Or.inr rfl)
  by_contra hnone
  have he : ∑ x : F, mass θ (2*p) x * χ (x-1) = ↑(2*p : ℕ) := by
    refine Eq.trans ?_ (mass_sum hc ht)
    apply sum_congr rfl
    intro x _
    by_cases h : mass θ (2*p) x = 0
    · rw [h, zero_mul]
    obtain ⟨g,rfl,hg⟩ := mass_support hc h
    have hn : (g : F) - 1 ≠ 0 := sub_ne_zero.mpr
      (fun e => hg.ne_one (by omega) (Units.ext e))
    let u := Units.mk0 _ hn
    have hu : u^p = 1 := by
      by_contra hh
      exact hnone ⟨g,u,hg,rfl,hh⟩
    change _ * (θ^p) (u : F) = _
    rw [MulChar.pow_apply_coe, ← map_pow, ← Units.val_pow_eq_pow_val, hu, Units.val_one,
      map_one, mul_one]
  rw [he, Complex.norm_natCast] at hb
  exact hi.not_ge hb

omit [Fintype F] in
lemma value_four {χ : MulChar F ℂ} (ht : IsPrimitiveRoot χ 4)
    {x : F} (hx : x ≠ 0) {b : ℂ} (hb : χ x ^ 2 = 1 → χ x = b) :
    χ x + χ⁻¹ x = b * (1 + χ x ^ 2) := by
  have hf : (χ x ^ 2)^2 = 1 := by
    rw [← pow_mul, ← MulChar.pow_apply' χ (by decide : (2:ℕ)*2 ≠ 0),
      show (2:ℕ)*2 = 4 by decide, ht.pow_eq_one, MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]
  have hn : χ x ≠ 0 := MulChar.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr hx)
  rw [MulChar.inv_apply_eq_inv']
  rcases sq_eq_one_iff.mp hf with h|h
  · rw [h, ← hb h]
    field_simp
    linear_combination -h
  · rw [h]
    field_simp
    linear_combination h

def doubleShift (χ : MulChar F ℂ) (x : F) : ℂ := χ (1+x) + χ⁻¹ (1+x)

lemma doubleShift_inv {χ : MulChar F ℂ} (ht : IsPrimitiveRoot χ 4)
    (hc : n = Fintype.card F - 1) (hn : 2 < n) {b : ℂ}
    (hb : ∀ u : Fˣ, IsPrimitiveRoot u n → χ (1+(u : F))^2 = 1 → χ (1+(u : F)) = b)
    {u : Fˣ} (hu : IsPrimitiveRoot u n) :
    doubleShift χ (u : F) + doubleShift χ (↑u⁻¹ : F) = 2*b := by
  have hne : ∀ v : Fˣ, IsPrimitiveRoot v n → 1 + (v : F) ≠ 0 := by
    intro v hv hh
    have he : v^2 = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, eq_neg_of_add_eq_zero_right hh]
      simp
    exact (not_lt_of_ge (Nat.le_of_dvd (by decide : 0 < 2)
      ((hv.pow_eq_one_iff_dvd 2).mp he))) hn
  have hr := eval_generator hc hu ht
  have hx : χ (u : F)^2 = -1 := by
    apply (sq_eq_one_iff.mp (show (χ (u : F)^2)^2 = 1 by
      rw [← pow_mul]; exact hr.pow_eq_one)).resolve_left
    intro h
    exact (by decide : ¬ (4:ℕ) ∣ 2) ((hr.pow_eq_one_iff_dvd 2).mp h)
  have he : χ (1+(u : F))^2 = -(χ (1+(↑u⁻¹ : F))^2) := by
    have heq : (1+(↑u⁻¹ : F)) * (u : F) = 1 + (u : F) := by
      rw [add_mul, one_mul, Units.inv_mul, add_comm]
    rw [← heq, map_mul, mul_pow, hx, mul_neg_one]
  unfold doubleShift
  rw [value_four ht (hne u hu) (hb u hu),
    value_four ht (hne u⁻¹ hu.inv) (hb u⁻¹ hu.inv), he]
  ring

lemma doubleShift_bound {χ : MulChar F ℂ} (ht : IsPrimitiveRoot χ 4)
    (hc : n = Fintype.card F - 1) (hn : 2 < n) {b : ℂ} (hb' : ‖b‖ = 1)
    (hb : ∀ u : Fˣ, IsPrimitiveRoot u n → χ (1+(u : F))^2 = 1 → χ (1+(u : F)) = b) :
    (n : ℝ) ≤ 2 * (1 + (2^n.primeFactors.card - 1)*Real.sqrt (Fintype.card F)) := by
  obtain ⟨θ,hθ⟩ := full_character hc
  have he : (∑ x : F, mass θ n x * doubleShift χ x) = (n : ℂ) * b := by
    let f := fun x : F => mass θ n x * doubleShift χ x
    have hv : ∑ x, f x⁻¹ = ∑ x, f x := Equiv.sum_comp (Equiv.inv F) f
    change ∑ x, f x = _
    apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
    rw [two_mul]
    conv_lhs => rhs; rw [← hv]
    rw [← sum_add_distrib]
    rw [← mul_assoc, mul_comm (2:ℂ), mul_assoc]
    refine Eq.trans ?_ (congrArg (· * (2*b)) (mass_sum hc hθ))
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    unfold f
    rw [← mass_inv hc hθ x, ← mul_add]
    by_cases h : mass θ n x = 0
    · rw [h, zero_mul, zero_mul]
    obtain ⟨u,rfl,hu⟩ := mass_support hc h
    rw [← Units.val_inv_eq_inv_val, doubleShift_inv ht hc hn hb hu]
  rw [show (n : ℝ) = ‖(n : ℂ)*b‖ by rw [norm_mul, hb', mul_one, Complex.norm_natCast],
    ← he]
  conv_lhs => simp only [doubleShift, mul_add, sum_add_distrib]
  rw [two_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (mass_bound θ n (ht.ne_one (by decide)) (Or.inl rfl))
    (mass_bound θ n (ht.inv.ne_one (by decide)) (Or.inl rfl)))

end
end PrimitiveTour

namespace PrimitiveTour
noncomputable section
variable {F : Type} [Field F] [Fintype F] {n p : ℕ} {θ : MulChar F ℂ}

lemma diff_cycle (hc : 2*p = Fintype.card F - 1) (hp : 3 < p) (ho : Odd p)
    (hi : 1 + (2^((2*p).primeFactors.card) - 1)*Real.sqrt (Fintype.card F) < (2*p : ℕ)) :
    ∃ a : Fin (2*p) ≃ Fˣ, ∀ i : Fin (2*p),
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) + 1) (2*p) := by
  obtain ⟨x,u,hx,hu,hou⟩ := diff_shift hc hp hi
  let r : Fˣ := -x⁻¹
  have hr : (r : F) = -(↑x⁻¹ : F) := rfl
  have hr' : IsPrimitiveRoot r p := by
    constructor
    · apply Units.ext
      rw [Units.val_pow_eq_pow_val, hr, ho.neg_pow, pow_sign hc _ (half_not_one (by omega) hx.inv),
        neg_neg, Units.val_one]
    · intro l hl
      have he : r^2 = (x⁻¹)^2 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, hr, neg_sq, ← Units.val_pow_eq_pow_val]
      apply (hx.inv.pow (by omega) rfl).dvd_of_pow_eq_one l
      rw [← he, ← pow_mul, Nat.mul_comm, pow_mul, hl, one_pow]
  have hcard : 2*p = Nat.card Fˣ := by rw [Nat.card_units, Nat.card_eq_fintype_card, hc]
  apply two_color hcard rfl hr' hou (fun t => IsPrimitiveRoot ((t : F) + 1) (2*p))
  · rw [hu, sub_add_cancel, IsPrimitiveRoot.coe_units_iff]
    exact hx
  · rw [Units.val_mul, hu, hr, mul_neg, sub_mul, Units.mul_inv, one_mul, neg_sub, sub_add_cancel,
      IsPrimitiveRoot.coe_units_iff]
    exact hx.inv

lemma quartic_find (hc : 4*p = Fintype.card F - 1) (hp : 0 < p)
    (hi : 2*(1 + (2^((4*p).primeFactors.card) - 1)*Real.sqrt (Fintype.card F)) < (4*p : ℕ))
    (c : Fˣ) :
    ∃ u v : Fˣ, IsPrimitiveRoot u (4*p) ∧ (v : F) = 1 + (u : F) ∧
        (v / c^2)^p ≠ 1 ∧ (v / c^2)^(2*p) = 1 := by
  obtain ⟨θ, ht⟩ := full_character hc
  let χ := θ^p
  have hχ : IsPrimitiveRoot χ 4 := ht.pow (by omega) (Nat.mul_comm 4 p)
  have h : ∃ u : Fˣ, IsPrimitiveRoot u (4*p) ∧ χ (1+(u : F))^2 = 1 ∧
      χ (1+(u : F)) ≠ χ ((c^2 : Fˣ) : F) := by
    by_contra! hne
    exact hi.not_ge (doubleShift_bound hχ hc (by omega) (mc_norm χ (c^2).ne_zero) hne)
  obtain ⟨u,hu,he,hn⟩ := h
  obtain ⟨v,hv⟩ := shifted_unit (m := 2*p) (x := u) (by convert hu using 1; omega) (by omega)
  rw [add_comm] at hv
  rw [← hv] at he hn
  refine ⟨u,v,hu,hv,?_,?_⟩
  · intro h
    rw [div_pow, div_eq_one] at h
    apply hn
    unfold χ
    rw [MulChar.pow_apply_coe, MulChar.pow_apply_coe, ← map_pow, ← map_pow,
      ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, h]
  · have hv' : v^(2*p) = 1 := by
      apply (full_detect hc ht _).mp
      rw [Units.val_pow_eq_pow_val, map_pow, Nat.mul_comm, pow_mul,
        ← MulChar.pow_apply_coe]
      exact he
    have hc' : c^(4*p) = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, hc, FiniteField.pow_card_sub_one_eq_one _ c.ne_zero,
        Units.val_one]
    rw [div_pow, hv', ← pow_mul, show 2*(2*p) = 4*p by omega, hc', div_one]

lemma quartic_colors (hc : 4*p = Fintype.card F - 1) (hp : 0 < p)
    (hi : 2*(1 + (2^((4*p).primeFactors.card) - 1)*Real.sqrt (Fintype.card F)) < (4*p : ℕ)) :
    ∃ g c y : Fˣ, IsPrimitiveRoot g (4*p) ∧ (g^2/y)^p = 1 ∧
      IsPrimitiveRoot (((c^2 : Fˣ) : F)-1) (4*p) ∧
      IsPrimitiveRoot (((c^2*g : Fˣ) : F)-1) (4*p) ∧
      IsPrimitiveRoot (((c^2*y : Fˣ) : F)-1) (4*p) := by
  obtain ⟨x,c,hx,hc'⟩ := select_square hc (by omega)
  obtain ⟨u,v,hu,hv,hn,he⟩ := quartic_find hc hp hi c
  have hs := consecutive hx c hc'
  refine ⟨x⁻¹,c,v/c^2,hx.inv,?_,hs.1,hs.2,?_⟩
  · have hc2 : 2*(2*p) = Fintype.card F - 1 := by omega
    rw [div_pow, div_eq_one, ← pow_mul]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    have hg : IsPrimitiveRoot x⁻¹ (2*(2*p)) := by
      rw [show 2*(2*p) = 4*p by omega]; exact hx.inv
    rw [pow_sign hc2 _ (half_not_one (by omega) hg)]
    have h2 : ((↑(v/c^2) : F)^p)^2 = 1 := by
      rw [← pow_mul, Nat.mul_comm, ← Units.val_pow_eq_pow_val, he, Units.val_one]
    exact ((sq_eq_one_iff.mp h2).resolve_left
      (fun e => hn (Units.ext (by rw [Units.val_pow_eq_pow_val, e, Units.val_one])))).symm
  · rw [mul_div_cancel, hv, add_comm, add_sub_cancel_right, IsPrimitiveRoot.coe_units_iff]
    exact hu

end
end PrimitiveTour

namespace PrimitiveTour
noncomputable section
variable {F : Type} [Field F] [Fintype F] {n p : ℕ}

lemma boundary {q d k : ℕ} (hq : n+1=q)
    (hd : d^2*(2^k-1)^2 + 2*(d+1) ≤ q) :
    (d : ℝ)*(1 + (2^k - 1)*Real.sqrt q) < n := by
  have hn : 1 ≤ (2:ℕ)^k := Nat.one_le_pow _ _ (by decide)
  have he : (n : ℝ)+1=q := by exact_mod_cast hq
  have hd' : (d : ℝ)^2 * ((2:ℝ)^k-1)^2 + 2*((d:ℝ)+1) ≤ q := by
    exact_mod_cast (show ((d:ℝ))^2 * (((2^k-1 : ℕ) : ℝ))^2 + 2*((d:ℝ)+1) ≤ q by
      exact_mod_cast hd)
  have hq' : (0:ℝ) ≤ q := by positivity
  have hk : (d : ℝ)^2 * ((2:ℝ)^k-1)^2 ≥ 0 := by positivity
  have hd0 : (0:ℝ) ≤ d := by positivity
  have hpos : 0 < (n:ℝ)-d := by linarith
  have hs : ((d:ℝ) * ((2:ℝ)^k-1) * Real.sqrt q)^2 < ((n:ℝ)-d)^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hq', show (n:ℝ) = q-1 by linarith]
    have hm := mul_nonneg hq' (sub_nonneg.mpr hd')
    nlinarith [show 0 < ((d:ℝ)+1)^2 by positivity]
  have hlt : (d:ℝ)*((2:ℝ)^k-1)*Real.sqrt q < (n:ℝ)-d := by
    by_contra! hu
    exact hs.not_ge (pow_le_pow_left₀ hpos.le hu 2)
  linarith

lemma quartic_minus (hc : 4*p = Fintype.card F - 1) (hp : 0 < p)
    (hi : 2*(1 + (2^((4*p).primeFactors.card) - 1)*Real.sqrt (Fintype.card F)) < (4*p : ℕ)) :
    ∃ a : Fin (4*p) ≃ Fˣ, ∀ i : Fin (4*p),
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) - 1) (4*p) := by
  obtain ⟨g,c,y,hg,hy,h0,h1,h2⟩ := quartic_colors hc hp hi
  have hcard : 4*p = Nat.card Fˣ := by rw [Nat.card_units, Nat.card_eq_fintype_card, hc]
  exact snake_cycle hcard hg c y hy rfl hp (fun t => IsPrimitiveRoot ((t : F)-1) (4*p))
    h0 h1 h2

omit [Fintype F] in
lemma quartic_power {z : F} (hp : 0 < p) (hz : IsPrimitiveRoot z (4*p)) :
    z^(2*p) = -1 := by
  apply (sq_eq_one_iff.mp (show (z^(2*p))^2 = 1 by
    rw [← pow_mul, show 2*p*2 = 4*p by omega, hz.pow_eq_one])).resolve_left
  intro h
  have := Nat.le_of_dvd (show 0 < 2*p by omega) ((hz.pow_eq_one_iff_dvd _).mp h)
  omega

omit [Fintype F] in
lemma quartic_neg {z : F} (hp : 0 < p) (hz : IsPrimitiveRoot z (4*p)) :
    IsPrimitiveRoot (-z) (4*p) := by
  have hd : Nat.Coprime (2*p+1) (4*p) := by
    rw [show 4*p = 2*(2*p) by omega]
    apply Nat.Coprime.mul_right
    · exact Nat.coprime_two_right.mpr ⟨p,rfl⟩
    · rw [Nat.coprime_self_add_left]
      exact Nat.coprime_one_left _
  have hx := hz.pow_of_coprime _ hd
  rw [pow_succ, quartic_power hp hz, neg_one_mul] at hx
  exact hx

lemma quartic_plus (hc : 4*p = Fintype.card F - 1) (hp : 0 < p)
    (hi : 2*(1 + (2^((4*p).primeFactors.card) - 1)*Real.sqrt (Fintype.card F)) < (4*p : ℕ)) :
    ∃ a : Fin (4*p) ≃ Fˣ, ∀ i : Fin (4*p),
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) + 1) (4*p) := by
  obtain ⟨a,ha⟩ := quartic_minus hc hp hi
  obtain ⟨g,hg⟩ := generator hc
  have hs : ((↑(g^p) : F))^2 = -1 := by
    rw [Units.val_pow_eq_pow_val, ← pow_mul, Nat.mul_comm]
    exact quartic_power hp (IsPrimitiveRoot.coe_units_iff.mpr hg)
  refine ⟨a.trans (Equiv.mulLeft (g^p)),fun i => ?_⟩
  change IsPrimitiveRoot ((↑(g^p * a i) : F) * (↑(g^p * a (next i)) : F) + 1) (4*p)
  rw [Units.val_mul,Units.val_mul,mul_mul_mul_comm,← pow_two,hs,neg_one_mul,add_comm,← sub_eq_add_neg,
    ← neg_sub]
  exact quartic_neg hp (ha i)

end
end PrimitiveTour

namespace PrimitiveTour
namespace SmallCert

/- A pair (a,b) denotes a + b s with s² = d in characteristic p.
For prime fields use d = s = 0. The norm test is only used to
*imply* nonvanishing, so no choice of a distinguished root is needed. -/
abbrev Pt := ℕ × ℕ

def prodP (p d : ℕ) (x y : Pt) : Pt :=
  ((x.1*y.1 + d*x.2*y.2) % p, (x.1*y.2 + x.2*y.1) % p)

def shiftP (t : ℕ) (x : Pt) : Pt := (x.1 + t, x.2)

def testNZ (p d : ℕ) (x : Pt) : Bool :=
  ((x.1^2 + (p-1)*d*x.2^2) % p != 0)

def binaryP (p d : ℕ) : ℕ → ℕ → Pt → Pt
  | 0, _, _ => (1,0)
  | k+1, n, x =>
      let y := binaryP p d k (n/2) (prodP p d x x)
      if n % 2 = 0 then y else prodP p d y x

def ordTest (p d n : ℕ) (x : Pt) : Bool :=
  (n != 0) && (n < 1024) && binaryP p d 10 n x == (1,0) &&
    n.primeFactorsList.all fun r => testNZ p d (shiftP (p-1) (binaryP p d 10 (n/r) x))

variable {F : Type} [Field F] {p d n t : ℕ} {s : F}

def val (s : F) (x : Pt) : F := (x.1 : F) + (x.2 : F) * s

lemma shift_val (s : F) (t : ℕ) (x : Pt) :
    val s (shiftP t x) = val s x + (t : F) := by
  simp only [val, shiftP, Nat.cast_add]
  ring

lemma prod_val {p : ℕ} [CharP F p] (hs : s^2 = (d : F)) (x y : Pt) :
    val s (prodP p d x y) = val s x * val s y := by
  simp only [val, prodP, ← CharP.cast_eq_mod F p, Nat.cast_add, Nat.cast_mul]
  rw [← hs]
  ring

lemma pow_val {p : ℕ} [CharP F p] (hs : s^2 = (d : F)) (k n : ℕ) (x : Pt)
    (hn : n < 2^k) : val s (binaryP p d k n x) = (val s x)^n := by
  induction k generalizing n x with
  | zero =>
    rw [pow_zero] at hn
    have hn0 : n = 0 := by omega
    simp [binaryP, val, hn0]
  | succ k ih =>
    rw [pow_succ] at hn
    have h := ih (n/2) (prodP p d x x) (by omega)
    rw [prod_val hs, ← pow_two, ← pow_mul] at h
    rw [binaryP]
    split
    · rw [h, show 2 * (n/2) = n by omega]
    · rw [prod_val hs, h, ← pow_succ, show 2 * (n/2) + 1 = n by omega]

lemma neg_one {p : ℕ} [CharP F p] (hp : 0 < p) : ((p-1 : ℕ) : F) = -1 := by
  rw [Nat.cast_sub hp, CharP.cast_eq_zero F p, Nat.cast_one, zero_sub]

lemma nz_val {p : ℕ} [CharP F p] (hp : 0 < p) (hs : s^2 = (d : F)) (x : Pt)
    (h : testNZ p d x = true) : val s x ≠ 0 := by
  intro hz
  have he : ((x.1^2 + (p-1)*d*x.2^2 : ℕ) : F) = 0 := by
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, neg_one hp, Nat.cast_pow, ← hs]
    calc
      _ = val s x * ((x.1 : F) - (x.2 : F) * s) := by unfold val; ring
      _ = 0 := by rw [hz, zero_mul]
  have hd := Nat.mod_eq_zero_of_dvd ((CharP.cast_eq_zero_iff F p _).mp he)
  simp [testNZ, hd] at h

lemma ord_val {p : ℕ} [CharP F p] (hp : 0 < p) (hs : s^2 = (d : F)) (x : Pt)
    (h : ordTest p d n x = true) : IsPrimitiveRoot (val s x) n := by
  simp only [ordTest, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨hn,hl⟩,he⟩,hd⟩ := h
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_of_pow_and_pow_div_prime
  · rw [← pow_val (p := p) hs 10 n x (by norm_num; omega), he]
    simp [val]
  · intro r hr hrn
    have hh := nz_val hp hs _ (hd r ((Nat.mem_primeFactorsList hn).mpr ⟨hr,hrn⟩))
    rw [shift_val, neg_one hp, pow_val hs 10 _ _ (by
      have := Nat.div_le_self n r
      norm_num
      omega), ← sub_eq_add_neg] at hh
    exact sub_ne_zero.mp hh

end SmallCert
end PrimitiveTour

namespace PrimitiveTour
namespace SmallCert

def Tour {F : Type} [Field F] (n : ℕ) (t : F) : Prop :=
  ∃ a : Fin n ≃ Fˣ, ∀ i, IsPrimitiveRoot ((a i : F) * (a (next i) : F) + t) n

def pairTest (p d n t : ℕ) (x y : Pt) : Bool :=
  (n < 1024) && (n == 2 * (n/2)) &&
    testNZ p d x && testNZ p d (shiftP (p-1) (binaryP p d 10 (n/2) x)) &&
    ordTest p d (n/2) y && ordTest p d n (shiftP t x) &&
    ordTest p d n (shiftP t (prodP p d x y))

variable {F : Type} [Field F] [Fintype F] {p d n t : ℕ} {s : F}

lemma pair_sound {p : ℕ} [CharP F p] (hp : 0 < p) (hs : s^2 = (d : F))
    (hn : n = Fintype.card F - 1) (x y : Pt)
    (h : pairTest p d n t x y = true) : Tour n (t : F) := by
  simp only [pairTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hl,he⟩,hx⟩,hx'⟩,hy⟩,ha⟩,hb⟩ := h
  have hpm : 0 < n/2 := by
    have := Fintype.one_lt_card (α := F)
    omega
  let u : Fˣ := Units.mk0 _ (nz_val hp hs x hx)
  have ho := ord_val hp hs y hy
  let v : Fˣ := Units.mk0 _ (ho.ne_zero hpm.ne')
  have hov : IsPrimitiveRoot v (n/2) := IsPrimitiveRoot.coe_units_iff.mp ho
  have hou : u^(n/2) ≠ 1 := by
    have hw := nz_val hp hs _ hx'
    rw [shift_val, neg_one hp, pow_val hs 10 _ _ (by norm_num; omega), ← sub_eq_add_neg] at hw
    intro hh
    have hw' := congrArg Units.val hh
    rw [Units.val_pow_eq_pow_val, Units.val_one] at hw'
    exact hw (sub_eq_zero.mpr hw')
  have hc : n = Nat.card Fˣ := by rw [Nat.card_units, Nat.card_eq_fintype_card, hn]
  apply two_color hc he hov hou (fun a => IsPrimitiveRoot ((a : F) + (t : F)) n)
  · have h := ord_val hp hs _ ha
    rw [shift_val] at h
    exact h
  · have h := ord_val hp hs _ hb
    rw [shift_val, prod_val hs] at h
    exact h

lemma root_of_card (p d q f : ℕ) (hc : Fintype.card F = q)
    (hp : p.Prime) (h2 : p ≠ 2) (he : q = p^f) (hd : d = 0 ∨ d^(q/2) % p = 1) :
    CharP F p ∧ ∃ s : F, s^2 = (d : F) := by
  have hz := Nat.cast_card_eq_zero F
  rw [hc, he, Nat.cast_pow] at hz
  let _ : CharP F p := (CharP.charP_iff_prime_eq_zero hp).mpr (eq_zero_of_pow_eq_zero hz)
  refine ⟨inferInstance, ?_⟩
  by_cases h : (d : F) = 0
  · exact ⟨0, by simp [h]⟩
  have hneq : ringChar F ≠ 2 := by rw [ringChar.eq F p]; exact h2
  have hd' := hd.resolve_left (fun hz => h (by simp [hz]))
  have hsq : IsSquare (d : F) := by
    apply (FiniteField.isSquare_iff hneq h).mpr
    rw [hc, ← Nat.cast_pow, CharP.cast_eq_mod F p, hd', Nat.cast_one]
  obtain ⟨s,hs⟩ := hsq
  exact ⟨s, by rw [pow_two]; exact hs.symm⟩

theorem pair_both (p d q f : ℕ) (hc : Fintype.card F = q)
    (hp : p.Prime) (h2 : p ≠ 2) (he : q = p^f) (hd : d = 0 ∨ d^(q/2) % p = 1)
    (x y a b : Pt) (h : pairTest p d (q-1) 1 x y = true)
    (h' : pairTest p d (q-1) (p-1) a b = true) :
    Tour (Fintype.card F - 1) (1 : F) ∧ Tour (Fintype.card F - 1) (-1 : F) := by
  obtain ⟨hchar,s,hs⟩ := root_of_card p d q f hc hp h2 he hd
  have e : q-1 = Fintype.card F - 1 := by rw [hc]
  have A := pair_sound hp.pos hs e x y h
  have B := pair_sound hp.pos hs e a b h'
  rw [e, Nat.cast_one] at A
  rw [e, neg_one hp.pos] at B
  exact ⟨A,B⟩

end SmallCert
end PrimitiveTour

namespace PrimitiveTour
namespace SmallCert

/- In orders 13 and 25 the alternating two-product pattern is unavailable.
Use a short list in the same coordinate system and verify its wraparound. -/
def diffP (p : ℕ) (x y : Pt) : Pt :=
  (x.1 + (p-1)*y.1, x.2 + (p-1)*y.2)

def row (A : List Pt) (i : ℕ) : Pt := A.getD i (0,0)

def cycleTest (p d n t : ℕ) (A : List Pt) : Bool :=
  (List.range n).all fun i =>
    testNZ p d (row A i) &&
    ((List.range i).all fun j => testNZ p d (diffP p (row A i) (row A j))) &&
    ordTest p d n (shiftP t (prodP p d (row A i) (row A ((i+1) % n))))

variable {F : Type} [Field F] {p d n t : ℕ} {s : F}

lemma diff_val {p : ℕ} [CharP F p] (hp : 0 < p) (s : F) (x y : Pt) :
    val s (diffP p x y) = val s x - val s y := by
  simp only [diffP, val, Nat.cast_add, Nat.cast_mul, neg_one hp]
  ring

variable [Fintype F]

lemma cycle_sound {p : ℕ} [CharP F p] (hp : 0 < p) (hs : s^2 = (d : F))
    (hn : n = Fintype.card F - 1) (A : List Pt)
    (h : cycleTest p d n t A = true) : Tour n (t : F) := by
  classical
  simp only [cycleTest, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  let a : Fin n → Fˣ := fun i => Units.mk0 _ (nz_val hp hs (row A i.val) (h i.val i.isLt).1.1)
  have neq : ∀ i j : Fin n, j.val < i.val → a i ≠ a j := by
    intro i j hj he
    have hw := nz_val hp hs _ ((h i.val i.isLt).1.2 j.val hj)
    rw [diff_val hp] at hw
    exact hw (sub_eq_zero.mpr (congrArg Units.val he))
  have hi : Function.Injective a := by
    intro i j he
    apply Fin.ext
    exact le_antisymm (le_of_not_gt fun h => neq i j h he)
      (le_of_not_gt fun h => neq j i h he.symm)
  have hc : Fintype.card (Fin n) = Fintype.card Fˣ := by
    rw [Fintype.card_fin, Fintype.card_units, hn]
  have hb := (Fintype.bijective_iff_injective_and_card a).mpr ⟨hi,hc⟩
  refine ⟨Equiv.ofBijective a hb, fun i => ?_⟩
  have hw := ord_val hp hs _ (h i.val i.isLt).2
  rw [shift_val, prod_val hs] at hw
  exact hw

theorem cycle_both (p d q f : ℕ) (hc : Fintype.card F = q)
    (hp : p.Prime) (h2 : p ≠ 2) (he : q = p^f) (hd : d = 0 ∨ d^(q/2) % p = 1)
    (a b : List Pt) (h : cycleTest p d (q-1) 1 a = true)
    (h' : cycleTest p d (q-1) (p-1) b = true) :
    Tour (Fintype.card F - 1) (1 : F) ∧ Tour (Fintype.card F - 1) (-1 : F) := by
  obtain ⟨hchar,s,hs⟩ := root_of_card p d q f hc hp h2 he hd
  have e : q-1 = Fintype.card F - 1 := by rw [hc]
  have A := cycle_sound hp.pos hs e a h
  have B := cycle_sound hp.pos hs e b h'
  rw [e, Nat.cast_one] at A
  rw [e, neg_one hp.pos] at B
  exact ⟨A,B⟩

end SmallCert
end PrimitiveTour

namespace PrimitiveTour
namespace SmallCert

variable {F : Type} [Field F] [Fintype F]

/- Each short certificate lists, for each sign, a starting colour u and
a square-subgroup generator v. The two edge products are u and uv.
Only the two exceptional field orders use full cyclic lists. -/
lemma case9 (hq : Fintype.card F = 9) :
    Tour (Fintype.card F - 1) (1 : F) ∧ Tour (Fintype.card F - 1) (-1 : F) :=
  pair_both 3 2 9 2 hq (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (1,1) (0,2)
    (2,2) (0,2) (by decide +kernel) (by decide +kernel)

lemma case11 (hq : Fintype.card F = 11) :
    Tour (Fintype.card F - 1) (1 : F) ∧ Tour (Fintype.card F - 1) (-1 : F) :=
  pair_both 11 0 11 1 hq (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (7,0) (4,0)
    (8,0) (5,0) (by decide +kernel) (by decide +kernel)

lemma case13 (hq : Fintype.card F = 13) :
    Tour (Fintype.card F - 1) (1 : F) ∧ Tour (Fintype.card F - 1) (-1 : F) :=
  cycle_both 13 0 13 1 hq (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    [(1,0), (6,0), (3,0), (12,0), (7,0), (2,0), (9,0), (5,0), (8,0), (11,0),
      (4,0), (10,0)]
    [(1,0), (8,0), (9,0), (10,0), (2,0), (4,0), (3,0), (11,0), (5,0), (12,0),
      (6,0), (7,0)] (by decide +kernel) (by decide +kernel)

lemma case25 (hq : Fintype.card F = 25) :
    Tour (Fintype.card F - 1) (1 : F) ∧ Tour (Fintype.card F - 1) (-1 : F) :=
  cycle_both 5 2 25 2 hq (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    [(1,0), (1,1), (3,0), (1,4), (1,2), (4,3), (0,1), (2,4), (0,2), (4,2),
      (4,1), (1,3), (2,0), (4,4), (0,4), (2,1), (3,3), (3,1), (2,3), (3,2),
      (3,4), (4,0), (2,2), (0,3)]
    [(1,0), (2,2), (3,1), (0,2), (3,2), (2,1), (4,0), (3,3), (2,4), (2,3),
      (3,4), (0,3), (1,2), (3,0), (0,1), (4,4), (1,3), (0,4), (4,3), (1,1),
      (2,0), (1,4), (4,2), (4,1)] (by decide +kernel) (by decide +kernel)

lemma case29 (hq : Fintype.card F = 29) :
    Tour (Fintype.card F - 1) (1 : F) ∧ Tour (Fintype.card F - 1) (-1 : F) :=
  pair_both 29 0 29 1 hq (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (2,0) (9,0)
    (3,0) (4,0) (by decide +kernel) (by decide +kernel)

lemma case31 (hq : Fintype.card F = 31) :
    Tour (Fintype.card F - 1) (1 : F) ∧ Tour (Fintype.card F - 1) (-1 : F) :=
  pair_both 31 0 31 1 hq (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (12,0) (19,0)
    (13,0) (20,0) (by decide +kernel) (by decide +kernel)

lemma case37 (hq : Fintype.card F = 37) :
    Tour (Fintype.card F - 1) (1 : F) ∧ Tour (Fintype.card F - 1) (-1 : F) :=
  pair_both 37 0 37 1 hq (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (17,0) (4,0)
    (23,0) (4,0) (by decide +kernel) (by decide +kernel)

lemma case41 (hq : Fintype.card F = 41) :
    Tour (Fintype.card F - 1) (1 : F) ∧ Tour (Fintype.card F - 1) (-1 : F) :=
  pair_both 41 0 41 1 hq (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (6,0) (36,0)
    (27,0) (36,0) (by decide +kernel) (by decide +kernel)

lemma case43 (hq : Fintype.card F = 43) :
    Tour (Fintype.card F - 1) (1 : F) ∧ Tour (Fintype.card F - 1) (-1 : F) :=
  pair_both 43 0 43 1 hq (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (27,0) (9,0)
    (27,0) (25,0) (by decide +kernel) (by decide +kernel)

lemma case61 (hq : Fintype.card F = 61) :
    Tour (Fintype.card F - 1) (1 : F) ∧ Tour (Fintype.card F - 1) (-1 : F) :=
  pair_both 61 0 61 1 hq (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (6,0) (5,0)
    (8,0) (4,0) (by decide +kernel) (by decide +kernel)

lemma case121 (hq : Fintype.card F = 121) :
    Tour (Fintype.card F - 1) (1 : F) ∧ Tour (Fintype.card F - 1) (-1 : F) :=
  pair_both 11 2 121 2 hq (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (1,10) (1,3)
    (9,3) (6,7) (by decide +kernel) (by decide +kernel)

lemma case157 (hq : Fintype.card F = 157) :
    Tour (Fintype.card F - 1) (1 : F) ∧ Tour (Fintype.card F - 1) (-1 : F) :=
  pair_both 157 0 157 1 hq (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (5,0) (110,0)
    (96,0) (117,0) (by decide +kernel) (by decide +kernel)

lemma case169 (hq : Fintype.card F = 169) :
    Tour (Fintype.card F - 1) (1 : F) ∧ Tour (Fintype.card F - 1) (-1 : F) :=
  pair_both 13 2 169 2 hq (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (2,1) (11,7)
    (11,8) (8,2) (by decide +kernel) (by decide +kernel)

lemma case181 (hq : Fintype.card F = 181) :
    Tour (Fintype.card F - 1) (1 : F) ∧ Tour (Fintype.card F - 1) (-1 : F) :=
  pair_both 181 0 181 1 hq (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (57,0) (60,0)
    (128,0) (94,0) (by decide +kernel) (by decide +kernel)

lemma case211 (hq : Fintype.card F = 211) :
    Tour (Fintype.card F - 1) (1 : F) ∧ Tour (Fintype.card F - 1) (-1 : F) :=
  pair_both 211 0 211 1 hq (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (2,0) (45,0)
    (8,0) (16,0) (by decide +kernel) (by decide +kernel)

lemma case421 (hq : Fintype.card F = 421) :
    Tour (Fintype.card F - 1) (1 : F) ∧ Tour (Fintype.card F - 1) (-1 : F) :=
  pair_both 421 0 421 1 hq (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (193,0) (94,0)
    (91,0) (302,0) (by decide +kernel) (by decide +kernel)

lemma case661 (hq : Fintype.card F = 661) :
    Tour (Fintype.card F - 1) (1 : F) ∧ Tour (Fintype.card F - 1) (-1 : F) :=
  pair_both 661 0 661 1 hq (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (379,0) (4,0)
    (512,0) (446,0) (by decide +kernel) (by decide +kernel)

lemma case841 (hq : Fintype.card F = 841) :
    Tour (Fintype.card F - 1) (1 : F) ∧ Tour (Fintype.card F - 1) (-1 : F) :=
  pair_both 29 2 841 2 hq (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (1,21) (18,8)
    (6,9) (18,21) (by decide +kernel) (by decide +kernel)

lemma both
    (hq : Fintype.card F ∈ ([9,11,13,25,29,31,37,41,43,61,121,157,169,181,211,421,661,841] : List ℕ)) :
    Tour (Fintype.card F - 1) (1 : F) ∧ Tour (Fintype.card F - 1) (-1 : F) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact case9 h
  · exact case11 h
  · exact case13 h
  · exact case25 h
  · exact case29 h
  · exact case31 h
  · exact case37 h
  · exact case41 h
  · exact case43 h
  · exact case61 h
  · exact case121 h
  · exact case157 h
  · exact case169 h
  · exact case181 h
  · exact case211 h
  · exact case421 h
  · exact case661 h
  · exact case841 h

end SmallCert

theorem smallPlus {F : Type} [Field F] [Fintype F]
    (hq : Fintype.card F ∈ ([9,11,13,25,29,31,37,41,43,61,121,157,169,181,211,421,661,841] : List ℕ)) :
    ∃ a : Fin (Fintype.card F - 1) ≃ Fˣ, ∀ i,
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) + 1) (Fintype.card F - 1) :=
  (SmallCert.both hq).1

theorem smallMinus {F : Type} [Field F] [Fintype F]
    (hq : Fintype.card F ∈ ([9,11,13,25,29,31,37,41,43,61,121,157,169,181,211,421,661,841] : List ℕ)) :
    ∃ a : Fin (Fintype.card F - 1) ≃ Fˣ, ∀ i,
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) - 1) (Fintype.card F - 1) := by
  simp only [sub_eq_add_neg]
  exact (SmallCert.both hq).2

end PrimitiveTour

namespace PrimitiveTour
namespace SmallCert
open Finset

/- Comparing with 2, 3, 5, 7 and bounding each additional prime below
by eleven avoids all analytic estimates for the number of prime factors. -/
lemma primeProd (A : Finset ℕ) (ha : ∀ x ∈ A, x.Prime) (hk : 5 ≤ A.card) :
    210 * 11^(A.card-4) ≤ ∏ x ∈ A, x := by
  let B : Finset ℕ := {2,3,5,7}
  have hb : B.card = 4 := by decide
  have hb' : ∏ x ∈ B, x = 210 := by decide
  have hc : (A \ B).card = A.card-4+(B \ A).card := by
    have h := card_sdiff_add_card A B
    have h' := card_sdiff_add_card B A
    rw [union_comm] at h'
    omega
  have hp : (11:ℕ)^(A \ B).card ≤ ∏ x ∈ A \ B, x := by
    rw [← prod_const]
    apply prod_le_prod
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    have lt : ∀ i : Fin 11, i.val.Prime → i.val ∈ B := by decide
    exact le_of_not_gt fun h => hx' (lt ⟨x,h⟩ (ha x hx))
  have hr : (∏ x ∈ B \ A, x) ≤ (11:ℕ)^(B \ A).card := by
    rw [← prod_const]
    apply prod_le_prod
    intro x hx
    have h := (mem_sdiff.mp hx).1
    simp only [B, mem_insert, mem_singleton] at h
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (11:ℕ)^(B \ A).card by positivity)
  calc
    _ = 11^(A \ B).card * ∏ x ∈ B, x := by rw [hc, pow_add, hb']; ring
    _ ≤ (∏ x ∈ A \ B, x) * ∏ x ∈ B, x := Nat.mul_le_mul_right _ hp
    _ = (∏ x ∈ B \ A, x) * ∏ x ∈ A, x := by
      rw [← prod_union sdiff_disjoint, ← prod_union sdiff_disjoint,
        sdiff_union_self_eq_union, sdiff_union_self_eq_union, union_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ hr

lemma prod_bound {n : ℕ} (hn : 0 < n) (hk : 5 ≤ n.primeFactors.card) :
    2 * 4^n.primeFactors.card ≤ n := by
  have h := primeProd n.primeFactors (fun _ hx => Nat.prime_of_mem_primeFactors hx) hk
  refine le_trans ?_ (h.trans (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)))
  generalize n.primeFactors.card = k at *
  rw [show k = (k-5)+5 by omega, show k-5+5-4 = (k-5)+1 by omega, pow_add, pow_succ]
  have h4 : 4^(k-5) ≤ (11:ℕ)^(k-5) := Nat.pow_le_pow_left (by decide) _
  norm_num
  omega

lemma half_factors {n : ℕ} (hn : 0 < n) (hd : 4 ∣ n) :
    (n/2).primeFactors = n.primeFactors := by
  have ht : 2 ∣ n := (by decide : 2 ∣ 4).trans hd
  have he := Nat.mul_div_cancel' ht
  apply Finset.Subset.antisymm (Nat.primeFactors_mono (Nat.div_dvd_of_dvd ht) hn.ne')
  intro p hp
  obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
  apply hpr.mem_primeFactors _ (by omega)
  rw [← he] at hdiv
  rcases hpr.dvd_mul.mp hdiv with h|h
  · have := ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp h).resolve_left hpr.ne_one
    rw [this, Nat.dvd_div_iff_mul_dvd ht]
    exact hd
  · exact h

lemma many_bound {q : ℕ} (hq : 7 < q)
    (hk : 5 ≤ (q-1).primeFactors.card) {d : ℕ}
    (hd : d=1 ∧ q % 4 = 3 ∨ d=2 ∧ q % 4 = 1) :
    d^2 * (2^((q-1).primeFactors.card) - 1)^2 + 2*(d+1) ≤ q := by
  let k := (q-1).primeFactors.card
  have h2 : 2 ≤ (2:ℕ)^k := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k by unfold k; omega)
    exact this
  have hpow : (4:ℕ)^k = (2^k)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl
  have hprev : 2^k - 1 + 1 = (2:ℕ)^k := by omega
  have ha : 1 ≤ (2:ℕ)^k - 1 := by omega
  change d^2 * (2^k - 1)^2 + 2*(d+1) ≤ q
  rcases hd with ⟨rfl,_⟩ | ⟨rfl,hq4⟩
  · have h := prod_bound (n := q-1) (by omega) hk
    change 2 * 4^k ≤ q-1 at h
    rw [hpow, ← hprev] at h
    have hq' : 2 * (2^k - 1 + 1)^2 + 1 ≤ q := by omega
    nlinarith only [ha,hq']
  · have hfac := half_factors (n := q-1) (by omega) (by omega)
    have h := prod_bound (n := (q-1)/2) (by omega) (by rwa [hfac])
    rw [hfac] at h
    change 2 * 4^k ≤ (q-1)/2 at h
    rw [hpow, ← hprev] at h
    have hq' : 4 * (2^k - 1 + 1)^2 + 1 ≤ q := by omega
    nlinarith only [ha,hq']

end SmallCert
end PrimitiveTour

namespace PrimitiveTour
namespace SmallCert

def cutoff (q d : ℕ) : ℕ := d^2 * (2^((q-1).primeFactors.card) - 1)^2 + 2*(d+1)

def smallQs : List ℕ := [9,11,13,25,29,31,37,41,43,61,121,157,169,181,211,421,661,841]

def goodQ (q : ℕ) : Bool :=
  decide (7 < q) && (q % 2 == 1) &&
  decide (q < cutoff q (if q % 4 = 3 then 1 else 2)) &&
  !(smallQs.contains q) && (q.primeFactors.card == 1)

lemma goodQ_clear : (List.range 906).all (fun q => !(goodQ q)) = true := by
  decide +kernel

end SmallCert
end PrimitiveTour

namespace PrimitiveTour
namespace SmallCert

lemma threshold {q d : ℕ} (hq : 7 < q) (hpow : IsPrimePow q)
    (hs : q ∉ smallQs) (hd : d=1 ∧ q % 4 = 3 ∨ d=2 ∧ q % 4 = 1) :
    cutoff q d ≤ q := by
  by_cases hk : 5 ≤ (q-1).primeFactors.card
  · exact many_bound hq hk hd
  by_cases hbig : 906 ≤ q
  · have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (show (q-1).primeFactors.card ≤ 4 by omega)
    have h3 := Nat.pow_le_pow_left (show 2^(q-1).primeFactors.card - 1 ≤ (15:ℕ) by omega) 2
    unfold cutoff
    rcases hd with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> norm_num at * <;> omega
  by_contra! hlt
  have ha := List.all_eq_true.mp goodQ_clear q (List.mem_range.mpr (by omega))
  have hd' : (if q % 4 = 3 then 1 else 2) = d := by split <;> omega
  have hb : goodQ q = true := by
    simp only [goodQ, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      hd']
    exact ⟨⟨⟨⟨hq,by omega⟩,hlt⟩,by simpa using hs⟩,isPrimePow_iff_card_primeFactors_eq_one.mp hpow⟩
  simp [hb] at ha

end SmallCert

theorem q_bound_odd {F : Type} [Field F] [Fintype F]
    (hq : 7 < Fintype.card F)
    (hs : Fintype.card F ∉ ([9,11,13,25,29,31,37,41,43,61,121,157,169,181,211,421,661,841] : List ℕ))
    {d : ℕ} (hd : d=1 ∧ Fintype.card F % 4 = 3 ∨ d=2 ∧ Fintype.card F % 4 = 1) :
    d^2 * (2^((Fintype.card F - 1).primeFactors.card) - 1)^2 + 2*(d+1) ≤ Fintype.card F :=
  SmallCert.threshold hq (FiniteField.isPrimePow_card F) hs hd

end PrimitiveTour

namespace PrimitiveTour
variable {F : Type} [Field F] [Fintype F]

theorem oddPlus (hF : 7 < Fintype.card F) (ho : Odd (Fintype.card F)) :
    ∃ a : Fin (Fintype.card F - 1) ≃ Fˣ, ∀ i,
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) + 1) (Fintype.card F - 1) := by
  by_cases hs : Fintype.card F ∈ ([9,11,13,25,29,31,37,41,43,61,121,157,169,181,211,421,661,841] : List ℕ)
  · exact smallPlus hs
  rw [Nat.odd_iff] at ho
  by_cases h : Fintype.card F % 4 = 3
  · have hd := q_bound_odd (d := 1) hF hs (Or.inl ⟨rfl,h⟩)
    let p := (Fintype.card F - 1)/2
    have hp : 2*p = Fintype.card F - 1 := by unfold p; omega
    rw [← hp]
    apply diff_cycle hp (by omega) (Nat.odd_iff.mpr (by unfold p; omega))
    rw [← hp] at hd
    simpa only [Nat.cast_one,one_mul] using boundary (n := 2*p) (by omega) hd
  · have hd := q_bound_odd (d := 2) hF hs (Or.inr ⟨rfl,by omega⟩)
    let p := (Fintype.card F - 1)/4
    have hp : 4*p = Fintype.card F - 1 := by unfold p; omega
    rw [← hp]
    apply quartic_plus hp (by omega)
    rw [← hp] at hd
    simpa only [Nat.cast_ofNat] using boundary (n := 4*p) (by omega) hd

end PrimitiveTour

namespace PrimitiveTour
variable {F : Type} [Field F] [Fintype F] [CharP F 2] {x : F}

omit [Fintype F] in
lemma char_two : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2

omit [Fintype F] in
lemma char_two_add (y : F) : y+1+1 = y := by rw [add_assoc, one_add_one_eq_two, char_two, add_zero]

lemma even_card_odd : Odd (Fintype.card F - 1) := by
  obtain ⟨n,_,hn⟩ := FiniteField.card F 2
  have hn' := Fintype.one_lt_card (α := F)
  have he : 2 ∣ Fintype.card F := by
    rw [hn]
    apply dvd_pow_self
    intro h
    rw [h,pow_zero] at hn
    omega
  rw [Nat.odd_iff]
  omega

lemma char2_criterion {n : ℕ} (hc : n = Fintype.card F - 1) (hn : 2 < n)
    (g u : Fˣ) (hg : IsPrimitiveRoot g n)
    (h1 : IsPrimitiveRoot ((u : F)+1) n)
    (h2 : IsPrimitiveRoot ((u : F)/(g : F)+1) n)
    (h3 : IsPrimitiveRoot ((u : F)^2/(g : F)+1) n) :
    ∃ a : Fin n ≃ Fˣ, ∀ i, IsPrimitiveRoot ((a i : F) * (a (next i) : F) + 1) n := by
  have hcard : n = Nat.card Fˣ := by rw [Nat.card_units, Nat.card_eq_fintype_card, hc]
  have ho : n % 2 = 1 := hc ▸ Nat.odd_iff.mp (even_card_odd (F := F))
  let c := u^(n/2+1)
  have hs : c^2 = u := by
    unfold c
    rw [← pow_mul, show (n/2+1)*2 = n+1 by omega, pow_succ, hc]
    have he : u^(Fintype.card F - 1) = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, FiniteField.pow_card_sub_one_eq_one _ u.ne_zero,Units.val_one]
    rw [he, one_mul]
  apply cycle_criterion hcard hg c (fun t => IsPrimitiveRoot ((t : F)+1) n)
  · rwa [hs]
  · rwa [hs,Units.val_mul,Units.val_inv_eq_inv_val,← div_eq_mul_inv]
  · rw [hs]
    let w := ((↑(u*g^(n/2)) : F) + 1)
    have hw : w^2 = (u : F)^2/(g : F)+1 := by
      have hginv : (g^(n/2))^2 = g⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← pow_mul, ← pow_succ, show n/2*2+1=n by omega,hg.pow_eq_one]
      unfold w
      rw [add_sq, char_two, zero_mul, zero_mul, add_zero, one_pow, Units.val_mul,
        mul_pow, ← Units.val_pow_eq_pow_val (g^(n/2)), hginv, Units.val_inv_eq_inv_val, div_eq_mul_inv]
    have hw' : IsPrimitiveRoot (w^2) n := hw ▸ h3
    have hne : w ≠ 0 := by
      intro h
      have he := hw'.pow_eq_one
      rw [h, zero_pow (by decide : (2:ℕ) ≠ 0),zero_pow (by omega : n ≠ 0)] at he
      exact zero_ne_one he
    change IsPrimitiveRoot w n
    constructor
    · rw [hc,FiniteField.pow_card_sub_one_eq_one _ hne]
    · intro l hl
      apply hw'.dvd_of_pow_eq_one
      rw [← pow_mul, Nat.mul_comm, pow_mul, hl, one_pow]

lemma even_triple (hq : 7 < Fintype.card F) (hx : IsPrimitiveRoot x (Fintype.card F-1))
    (hy : IsPrimitiveRoot (1+x) (Fintype.card F-1))
    (hz : IsPrimitiveRoot (x^2/(1+x)) (Fintype.card F-1)) :
    ∃ a : Fin (Fintype.card F - 1) ≃ Fˣ, ∀ i,
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) + 1) (Fintype.card F - 1) := by
  have hn : Fintype.card F - 1 ≠ 0 := by omega
  have hxn := hx.ne_zero hn
  have hyn := hy.ne_zero hn
  let g := Units.mk0 _ (hz.ne_zero hn)
  let u := Units.mk0 _ hxn
  apply char2_criterion rfl (by omega) g u (IsPrimitiveRoot.coe_units_iff.mp hz)
  · change IsPrimitiveRoot (x+1) _
    rwa [add_comm]
  · change IsPrimitiveRoot (x/(x^2/(1+x))+1) _
    have he : x/(x^2/(1+x))+1 = x⁻¹ := by
      field_simp
      linear_combination x * (char_two (F := F))
    rw [he]
    exact hx.inv
  · change IsPrimitiveRoot (x^2/(x^2/(1+x))+1) _
    rw [div_div_cancel₀ (pow_ne_zero 2 hxn), add_comm (1:F) x, char_two_add]
    exact hx

lemma even_double (hq : 7 < Fintype.card F) (hx : IsPrimitiveRoot x (Fintype.card F-1))
    (hw : IsPrimitiveRoot (x+1+x⁻¹) (Fintype.card F-1)) :
    ∃ a : Fin (Fintype.card F - 1) ≃ Fˣ, ∀ i,
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) + 1) (Fintype.card F - 1) := by
  have hn : Fintype.card F - 1 ≠ 0 := by omega
  have hxn := hx.ne_zero hn
  have hu : x+1 ≠ 0 := by
    intro he
    apply hx.ne_one (by omega)
    rw [← char_two_add x, he, zero_add]
  let g := Units.mk0 _ hxn
  let u := Units.mk0 _ hu
  apply char2_criterion rfl (by omega) g u (IsPrimitiveRoot.coe_units_iff.mp hx)
  · change IsPrimitiveRoot (x+1+1) _
    rwa [char_two_add]
  · change IsPrimitiveRoot ((x+1)/x+1) _
    rw [add_div, div_self hxn, one_div, add_comm (1:F), char_two_add]
    exact hx.inv
  · change IsPrimitiveRoot ((x+1)^2/x+1) _
    rw [add_sq, char_two, zero_mul, zero_mul,add_zero,one_pow,add_div,one_div,pow_two,
      mul_div_cancel_right₀ _ hxn, add_right_comm]
    exact hw

end PrimitiveTour

namespace PrimitiveTour
open Finset
noncomputable section
variable {F : Type} [Field F] [Fintype F]

def bil (χ ψ : MulChar F ℂ) : F → ℂ := fun x => χ x * ψ (1+x)

def bilSum (χ ψ : MulChar F ℂ) (f : F → ℂ) : ℂ := ∑ x, bil χ ψ x * f x

def bilMap (χ ψ : MulChar F ℂ) (f : F → ℂ) : (F → ℂ) →ₗ[ℂ] ℂ where
  toFun g := bilSum χ ψ (g * f)
  map_add' g h := by
    simp only [bilSum, Pi.mul_apply, Pi.add_apply, add_mul, mul_add, sum_add_distrib]
  map_smul' z g := by
    change bilSum χ ψ ((z • g)*f) = z * bilSum χ ψ (g*f)
    unfold bilSum
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring

lemma bilMap_bil (χ ψ α β : MulChar F ℂ) (f : F → ℂ) :
    bilMap χ ψ f (bil α β) = bilSum (χ * α) (ψ * β) f := by
  change bilSum χ ψ (bil α β * f) = _
  unfold bilSum
  refine sum_congr rfl fun x _ => ?_
  simp only [bil,Pi.mul_apply,MulChar.mul_apply]
  ring

lemma bilMap_one (χ ψ : MulChar F ℂ) (f : F → ℂ) :
    bilMap χ ψ f 1 = bilSum χ ψ f := by
  change bilSum χ ψ (1*f) = _
  rw [one_mul]

lemma bilSum_one (χ ψ : MulChar F ℂ) :
    bilSum χ ψ 1 = χ (-1) * jacobiSum χ ψ := by
  simpa only [bilSum, twisted, bil, Pi.one_apply, mul_one] using shift_eq ψ χ

lemma bilSum_bound {χ ψ : MulChar F ℂ} (hnt : ¬ (χ = 1 ∧ ψ = 1)) :
    ‖bilSum χ ψ 1‖ ≤ Real.sqrt (Fintype.card F) := by
  rw [bilSum_one, norm_mul, mc_norm χ (neg_ne_zero.mpr one_ne_zero), one_mul]
  by_cases h : ψ = 1
  · rw [jacobiSum_comm]
    exact j_bound (fun e => hnt ⟨e,h⟩) _
  · exact j_bound h _

lemma bilSum_start :
    bilSum (1 : MulChar F ℂ) 1 1 = Fintype.card F - (2:ℂ) := by
  rw [bilSum_one, jacobiSum_one_one, MulChar.one_apply
    (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)), one_mul]

def tri (α β : MulChar F ℂ) (p : ℕ) : F → ℂ :=
  1 - (((p-1 : ℕ) : ℂ)⁻¹) • (∑ i ∈ range (p-1),
    (bil (α^(i+1)) 1 + bil 1 (β^(i+1)) + bil (α^(i+1)) (β^(i+1)))) +
    ((2:ℂ) / (((p-1 : ℕ) : ℂ) * ((p-2 : ℕ) : ℂ))) •
      (∑ i ∈ range (p-1), ∑ j ∈ (range (p-1)).erase i, bil (α^(i+1)) (β^(j+1)))

lemma triform (χ ψ α β : MulChar F ℂ) (p : ℕ) (f : F → ℂ) :
    bilSum χ ψ (tri α β p * f) = bilSum χ ψ f -
    (((p-1 : ℕ) : ℂ)⁻¹) * (∑ i ∈ range (p-1),
      (bilSum (χ * α^(i+1)) ψ f + bilSum χ (ψ * β^(i+1)) f +
      bilSum (χ * α^(i+1)) (ψ * β^(i+1)) f)) +
    ((2:ℂ) / (((p-1 : ℕ) : ℂ) * ((p-2 : ℕ) : ℂ))) *
      (∑ i ∈ range (p-1), ∑ j ∈ (range (p-1)).erase i,
        bilSum (χ * α^(i+1)) (ψ * β^(j+1)) f) := by
  change bilMap χ ψ f (tri α β p) = _
  simp only [tri,map_add,map_sub,map_smul,map_sum,smul_eq_mul,bilMap_bil,bilMap_one,mul_one]

lemma tri_norm {χ ψ α β : MulChar F ℂ} {p : ℕ} (hp : 2 < p) (f : F → ℂ)
    {B : ℝ} (h1 : ∀ i < p-1, ‖bilSum (χ * α^(i+1)) ψ f‖ ≤ B)
    (h2 : ∀ i < p-1, ‖bilSum χ (ψ * β^(i+1)) f‖ ≤ B)
    (h3 : ∀ i < p-1, ∀ j < p-1, ‖bilSum (χ * α^(i+1)) (ψ * β^(j+1)) f‖ ≤ B) :
    ‖bilSum χ ψ (tri α β p * f) - bilSum χ ψ f‖ ≤ 5 * B := by
  rw [triform, show ∀ a b c : ℂ, a-b+c-a=c-b by intros; ring]
  have hp1 : (0:ℝ) < ((p-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p-1 by omega)
  have hp2 : (0:ℝ) < ((p-2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p-2 by omega)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_div, norm_inv, Complex.norm_natCast, norm_mul,
    Complex.norm_natCast, Complex.norm_natCast, show ‖(2:ℂ)‖ = 2 by simp]
  have hfirst : ‖∑ i ∈ range (p-1),
      (bilSum (χ * α^(i+1)) ψ f + bilSum χ (ψ * β^(i+1)) f +
      bilSum (χ * α^(i+1)) (ψ * β^(i+1)) f)‖ ≤ ((p-1 : ℕ) : ℝ) * (3 * B) := by
    refine (norm_sum_le _ _).trans ?_
    convert sum_le_sum (s := range (p-1)) (g := fun _ => 3*B) (fun i hi => ?_) using 1
    · rw [sum_const,card_range,nsmul_eq_mul]
    · rw [mem_range] at hi
      refine (norm_add_le _ _).trans ((add_le_add
        ((norm_add_le _ _).trans (add_le_add (h1 i hi) (h2 i hi))) (h3 i hi i hi)).trans ?_)
      exact le_of_eq (by ring)
  have hsecond : ‖∑ i ∈ range (p-1), ∑ j ∈ (range (p-1)).erase i,
        bilSum (χ * α^(i+1)) (ψ * β^(j+1)) f‖ ≤
          ((p-1 : ℕ) : ℝ) * (((p-2 : ℕ) : ℝ) * B) := by
    refine (norm_sum_le _ _).trans ?_
    convert sum_le_sum (s := range (p-1)) (g := fun _ => ((p-2 : ℕ) : ℝ) * B)
      (fun i hi => ?_) using 1
    · rw [sum_const,card_range,nsmul_eq_mul]
    · refine (norm_sum_le _ _).trans ?_
      have hj := sum_le_sum (s := (range (p-1)).erase i)
        (fun j hj => h3 i (mem_range.mp hi) j (mem_range.mp (mem_of_mem_erase hj)))
      rw [sum_const,card_erase_of_mem hi,card_range,nsmul_eq_mul] at hj
      exact hj
  refine (add_le_add (mul_le_mul_of_nonneg_left hsecond (by positivity))
    (mul_le_mul_of_nonneg_left hfirst (by positivity))).trans ?_
  apply le_of_eq
  field_simp
  ring

end
end PrimitiveTour

namespace PrimitiveTour
open Finset
noncomputable section
variable {F : Type} [Field F] [Fintype F] {n p d : ℕ} {S : Finset ℕ} {θ : MulChar F ℂ}

def sift3 (θ : MulChar F ℂ) (n : ℕ) (S : Finset ℕ) : F → ℂ :=
  ∏ p ∈ S, tri ((θ^(n/p))^2) (θ^(n/p))⁻¹ p

lemma character_shift {A : Type} [CommGroup A] {χ α : A} (hpr : p.Prime)
    (ht : IsPrimitiveRoot α p) (hd : χ^d = 1) (hpd : ¬ p ∣ d)
    {i : ℕ} (hi : i < p-1) : (χ*α^(i+1))^(d*p) = 1 ∧ χ*α^(i+1) ≠ 1 := by
  constructor
  · rw [mul_pow, pow_mul, hd, one_pow, one_mul, ← pow_mul,
      show (i+1)*(d*p) = p*((i+1)*d) by ring, pow_mul, ht.pow_eq_one, one_pow]
  · intro he
    have hr := congrArg (· ^ d) he
    rw [mul_pow, hd, one_mul, one_pow, ← pow_mul] at hr
    have hdv := (hpr.dvd_mul.mp ((ht.pow_eq_one_iff_dvd _).mp hr)).resolve_right hpd
    have := Nat.le_of_dvd (by omega : 0 < i+1) hdv
    omega

def uniform3 (f : F → ℂ) (S : Finset ℕ) (B : ℝ) : Prop :=
  ∀ (χ ψ : MulChar F ℂ) (d : ℕ), χ^d = 1 → ψ^d = 1 → (∀ q ∈ S, ¬ q ∣ d) →
    ¬ (χ = 1 ∧ ψ = 1) → ‖bilSum χ ψ f‖ ≤ B

lemma two_lt_mem (hn : Odd n) (hin : p ∈ n.primeFactors) : 2 < p := by
  have hp := (Nat.mem_primeFactors.mp hin).1.two_le
  have hne : p ≠ 2 := fun e =>
    (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr (e ▸ (Nat.mem_primeFactors.mp hin).2.1))
  omega

lemma tri_difference (ht : IsPrimitiveRoot θ n) (hn : Odd n) (hs : S ⊆ n.primeFactors)
    (hp : p ∉ S) (hin : p ∈ n.primeFactors) {B : ℝ} (h : uniform3 (sift3 θ n S) S B)
    (χ ψ : MulChar F ℂ) (hd : χ^d = 1) (he : ψ^d = 1) (hd' : ∀ q ∈ insert p S, ¬ q ∣ d) :
    ‖bilSum χ ψ (sift3 θ n (insert p S)) - bilSum χ ψ (sift3 θ n S)‖ ≤ 5 * B := by
  have hpr := (Nat.mem_primeFactors.mp hin).1
  have h2 := two_lt_mem hn hin
  have hroot := screen_root ht hin
  have ha := hroot.pow_of_coprime 2 ((Nat.coprime_primes Nat.prime_two hpr).mpr (by omega))
  have hpd := hd' p (mem_insert_self p S)
  have hcp : ∀ q ∈ S, ¬ q ∣ d*p := by
    intro q hq hdq
    have hq' := (Nat.mem_primeFactors.mp (hs hq)).1
    have heq := ((Nat.dvd_prime hpr).mp ((hq'.dvd_mul.mp hdq).resolve_left
      (hd' q (mem_insert_of_mem hq)))).resolve_left hq'.ne_one
    exact hp (heq ▸ hq)
  rw [show sift3 θ n (insert p S) =
      tri ((θ^(n/p))^2) (θ^(n/p))⁻¹ p * sift3 θ n S by unfold sift3; rw [prod_insert hp]]
  apply tri_norm h2
  · intro i hi
    have ha' := character_shift hpr ha hd hpd hi
    exact h _ _ _ ha'.1 (by rw [pow_mul, he, one_pow]) hcp (fun hh => ha'.2 hh.1)
  · intro i hi
    have hb' := character_shift hpr hroot.inv he hpd hi
    exact h _ _ _ (by rw [pow_mul, hd, one_pow]) hb'.1 hcp (fun hh => hb'.2 hh.2)
  · intro i hi j hj
    have ha' := character_shift hpr ha hd hpd hi
    have hb' := character_shift hpr hroot.inv he hpd hj
    exact h _ _ _ ha'.1 hb'.1 hcp (fun hh => ha'.2 hh.1)

lemma tri_uniform (ht : IsPrimitiveRoot θ n) (hn : Odd n) (hs : S ⊆ n.primeFactors) :
    uniform3 (sift3 θ n S) S (6^S.card * Real.sqrt (Fintype.card F)) := by
  induction S using Finset.induction_on with
  | empty =>
    intro χ ψ d _ _ _ hnt
    simpa [sift3] using bilSum_bound hnt
  | @insert p S hp ih =>
    intro χ ψ d hd he hd' hnt
    have hs' : S ⊆ n.primeFactors := fun _ hx => hs (mem_insert_of_mem hx)
    have hh := ih hs'
    have hb := tri_difference ht hn hs' hp (hs (mem_insert_self p S)) hh χ ψ hd he hd'
    have hu := hh χ ψ d hd he (fun q hq => hd' q (mem_insert_of_mem hq)) hnt
    rw [card_insert_of_notMem hp, pow_succ]
    refine (norm_le_norm_sub_add _ _).trans ((add_le_add hb hu).trans ?_)
    exact le_of_eq (by ring)

lemma tri_total (ht : IsPrimitiveRoot θ n) (hn : Odd n) (hs : S ⊆ n.primeFactors) :
    ‖bilSum 1 1 (sift3 θ n S) - (Fintype.card F - (2:ℂ))‖ ≤
      (6^S.card - 1) * Real.sqrt (Fintype.card F) := by
  induction S using Finset.induction_on with
  | empty =>
    simp [sift3, bilSum_start]
  | @insert p S hp ih =>
    have hs' : S ⊆ n.primeFactors := fun _ hx => hs (mem_insert_of_mem hx)
    have hh := tri_uniform ht hn hs'
    have hb := tri_difference ht hn hs' hp (hs (mem_insert_self p S)) hh 1 1
      (one_pow 1) (one_pow 1) (fun q hq => (Nat.mem_primeFactors.mp (hs hq)).1.not_dvd_one)
    rw [card_insert_of_notMem hp, pow_succ]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hb (ih hs')).trans ?_)
    exact le_of_eq (by ring)

end
end PrimitiveTour

namespace PrimitiveTour
open Finset
noncomputable section
variable {F : Type} [Field F] [Fintype F] {n p : ℕ} {θ : MulChar F ℂ}

def strip (p : ℕ) (z : ℂ) := ∑ i ∈ range (p-1), z^(i+1)

lemma strip_one (p : ℕ) : strip p 1 = ((p-1 : ℕ) : ℂ) := by simp [strip]

lemma strip_not_one (hp : 2 < p) {z : ℂ} (hz : z^p = 1) (hne : z ≠ 1) :
    strip p z = -1 := by
  have h := geom_sum_eq hne p
  rw [hz,sub_self,zero_div,← Nat.sub_add_cancel (by omega : 1 ≤ p), sum_range_succ',
    pow_zero] at h
  exact eq_neg_of_add_eq_zero_left h

lemma cross_strip (p : ℕ) (a b : ℂ) :
    (∑ i ∈ range (p-1), ∑ j ∈ (range (p-1)).erase i, (a^(i+1)*b^(j+1))) =
    strip p a * strip p b - strip p (a*b) := by
  unfold strip
  rw [sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum, mul_pow]
  exact eq_sub_of_add_eq (sum_erase_add _ _ hi)

def triVal (p : ℕ) (a b : ℂ) : ℂ :=
  1 - (((p-1 : ℕ) : ℂ)⁻¹) * (strip p a + strip p b + strip p (a*b)) +
    (2 / (((p-1 : ℕ) : ℂ) * ((p-2 : ℕ) : ℂ))) * (strip p a * strip p b - strip p (a*b))

omit [Fintype F] in
lemma tri_eval (α β : MulChar F ℂ) (p : ℕ) {x : F} (hx : x ≠ 0) (hy : 1+x ≠ 0) :
    tri α β p x = triVal p (α x) (β (1+x)) := by
  simp only [tri, Pi.add_apply, Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, bil, MulChar.one_apply (isUnit_iff_ne_zero.mpr hx),
    MulChar.one_apply (isUnit_iff_ne_zero.mpr hy), MulChar.pow_apply' _ (Nat.succ_ne_zero _),
    one_mul, mul_one, sum_add_distrib]
  rw [cross_strip]
  simp only [triVal, strip, mul_pow]

lemma tri_zero (hp : 2 < p) {a b : ℂ} (ha : a^p = 1) (hb : b^p = 1)
    (hf : a = 1 ∨ b = 1 ∨ a*b = 1) :
    triVal p a b = 0 := by
  have ha1 : ((p-1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show p-1 ≠ 0 by omega)
  have ha2 : ((p-2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show p-2 ≠ 0 by omega)
  have ht : ((p-1 : ℕ) : ℂ) = ((p-2 : ℕ) : ℂ) + 1 := by
    exact_mod_cast (show p-1 = p-2+1 by omega)
  unfold triVal
  by_cases h : a = 1
  · rw [h,one_mul,strip_one]
    field_simp
    rw [ht]
    ring
  by_cases h' : b = 1
  · rw [h',mul_one,strip_one]
    field_simp
    rw [ht]
    ring
  rw [strip_not_one hp ha h, strip_not_one hp hb h', ((hf.resolve_left h).resolve_left h'),
    strip_one]
  field_simp
  rw [ht]
  ring

omit [Fintype F] in
lemma point_power {x : F} (hx : x ≠ 0) {α : MulChar F ℂ} (hα : α^p = 1) :
    (α x)^p = 1 := by
  let u := Units.mk0 x hx
  change (α (u : F))^p = 1
  rw [← MulChar.pow_apply_coe, hα, MulChar.one_apply_coe]

omit [Fintype F] in
lemma bad_line (ht : IsPrimitiveRoot θ n) (hp : p ∈ n.primeFactors) (hp' : 2 < p)
    {x : F} (hx : x ≠ 0) (hy : 1+x ≠ 0)
    (hf : x^(n/p) = 1 ∨ (1+x)^(n/p) = 1 ∨ (x^2/(1+x))^(n/p) = 1) :
    tri ((θ^(n/p))^2) (θ^(n/p))⁻¹ p x = 0 := by
  have hr := screen_root ht hp
  have hα := hr.pow_of_coprime 2
    ((Nat.coprime_primes Nat.prime_two (Nat.mem_primeFactors.mp hp).1).mpr (by omega))
  rw [tri_eval _ _ _ hx hy]
  apply tri_zero hp' (point_power hx hα.pow_eq_one) (point_power hy hr.inv.pow_eq_one)
  have hlo : ∀ y : F, y ≠ 0 → y^(n/p) = 1 → (θ^(n/p)) y = 1 := by
    intro y hn he
    let u := Units.mk0 y hn
    change (θ^(n/p)) (u : F) = 1
    rw [MulChar.pow_apply_coe,← map_pow]
    exact (congrArg θ he).trans (map_one θ)
  rcases hf with h|h|h
  · left
    rw [MulChar.pow_apply' _ (by decide : (2:ℕ) ≠ 0), hlo x hx h, one_pow]
  · right; left
    rw [MulChar.inv_apply_eq_inv',hlo (1+x) hy h,inv_one]
  · right; right
    have hh := hlo _ (div_ne_zero (pow_ne_zero 2 hx) hy) h
    rw [div_eq_mul_inv,map_mul,map_pow,← MulChar.inv_apply'] at hh
    rw [MulChar.pow_apply' _ (by decide : (2:ℕ) ≠ 0)]
    exact hh

lemma primitive_by_tests (hc : n = Fintype.card F-1) (x : F) (hx : x ≠ 0)
    (ht : ∀ p ∈ n.primeFactors, x^(n/p) ≠ 1) : IsPrimitiveRoot x n := by
  have hd : orderOf x ∣ n := orderOf_dvd_of_pow_eq_one (by
    rw [hc,FiniteField.pow_card_sub_one_eq_one _ hx])
  apply IsPrimitiveRoot.iff_orderOf.mpr
  by_contra he
  have hn : n ≠ 0 := by have := Fintype.one_lt_card (α := F); omega
  obtain ⟨k,hk⟩ := hd
  obtain ⟨p,hpr,hpk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by
    intro h
    rw [h,mul_one] at hk
    exact he hk.symm)
  have hp : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hpr, hk ▸ dvd_mul_of_dvd_right hpk _, hn⟩
  apply ht p hp
  apply orderOf_dvd_iff_pow_eq_one.mp
  apply Nat.dvd_div_of_mul_dvd
  rw [Nat.mul_comm p, hk]
  exact Nat.mul_dvd_mul_left _ hpk

end
end PrimitiveTour

namespace PrimitiveTour
namespace EvenSieve
open Finset

def tiny : Finset ℕ :=
  {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,
    97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191}

lemma tiny_complete : ∀ a : Fin 193, 2 < a.val → a.val.Prime → a.val ∈ tiny := by
  decide +kernel

lemma tiny_range : ∀ x ∈ tiny, x ≤ 193 := by
  decide +kernel

def exceptions : List ℕ := [3,4,6,8,9,10,12,14,15,16,18,20,24,28,30,36,40]

def sieve (k : ℕ) : Finset ℕ := tiny.filter (fun p => (2^k-1) % p = 0)

def upper (k : ℕ) := max 1 (k*29/150)

def screened (k : ℕ) : Bool :=
  let n := 2^k - 1
  let S := sieve k
  (k < 3) || exceptions.contains k ||
    (decide ((6^(upper k) - 1)^2 + 4 ≤ 2^k) &&
     decide (n * 193^S.card < (∏ x ∈ S, x) * 193^(upper k + 1)))

lemma screen_all : (List.range 150).all screened = true := by
  decide +kernel

lemma large_start : (36:ℕ)^30 * 193^tiny.card ≤ (∏ x ∈ tiny, x) * 193^30 := by
  decide +kernel

end EvenSieve
end PrimitiveTour

namespace PrimitiveTour
namespace EvenSieve
open Finset

/- A weighted product comparison. Every prime factor not in S costs
at least 193; members of S absent from the factorization cost at most
193. The comparison does not need S to be a subset of the factors. -/
lemma weighted {n : ℕ} (hn : 0 < n) (S : Finset ℕ) (hs : S ⊆ tiny)
    (ha : ∀ x ∈ n.primeFactors, x < 193 → x ∈ S) :
    (∏ x ∈ S, x) * 193^n.primeFactors.card ≤ n * 193^S.card := by
  let A := n.primeFactors
  have hc : A.card + (S \ A).card = (A \ S).card + S.card := by
    have hh := card_sdiff_add_card A S
    have h' := card_sdiff_add_card S A
    rw [union_comm] at h'
    omega
  have hm : (193:ℕ)^(A \ S).card ≤ ∏ x ∈ A \ S, x := by
    rw [← prod_const]
    apply prod_le_prod
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    exact le_of_not_gt fun h => hx' (ha x hx h)
  have hr : (∏ x ∈ S \ A, x) ≤ (193:ℕ)^(S \ A).card := by
    rw [← prod_const]
    exact prod_le_prod (fun x hx => tiny_range x (hs (mem_sdiff.mp hx).1))
  have hp : (∏ x ∈ A, x) ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (193:ℕ)^(S \ A).card by positivity)
  calc
    _ = (∏ x ∈ S, x) * 193^(A.card + (S \ A).card) := by rw [pow_add, mul_assoc]
    _ = ((193:ℕ)^(A \ S).card * ∏ x ∈ S, x) * 193^S.card := by rw [hc, pow_add]; ring
    _ ≤ ((∏ x ∈ A \ S, x) * ∏ x ∈ S, x) * 193^S.card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)
    _ = ((∏ x ∈ S \ A, x) * ∏ x ∈ A, x) * 193^S.card := by
      rw [← prod_union sdiff_disjoint, ← prod_union sdiff_disjoint,
        sdiff_union_self_eq_union, sdiff_union_self_eq_union, union_comm]
    _ ≤ (193^(S \ A).card * n) * 193^S.card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hr hp)
    _ = _ := by ring

lemma mersenne_tiny {k x : ℕ} (hk : 3 ≤ k) (hx : x ∈ (2^k-1).primeFactors)
    (hl : x < 193) : x ∈ tiny := by
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hx
  have h2 := hp.two_le
  have hne : x ≠ 2 := by
    intro h
    rw [h] at hd
    have hp' : 2 ∣ 2^k := dvd_pow_self _ (by omega)
    have hl' : 2 ≤ (2:ℕ)^k :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k by omega)
    omega
  exact tiny_complete ⟨x,hl⟩ (show 2 < x by omega) hp

lemma small {k : ℕ} (hk : 3 ≤ k) (hs : k ∉ exceptions) (hl : k < 150) :
    (6^((2^k-1).primeFactors.card) - 1)^2 + 4 ≤ 2^k := by
  have ht := List.all_eq_true.mp screen_all k (List.mem_range.mpr hl)
  have hn : 0 < (2:ℕ)^k-1 := by
    have : 2 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k by omega)
    omega
  simp only [screened, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    Bool.and_eq_true] at ht
  obtain ⟨ha,hb⟩ := ht.resolve_left (not_or.mpr ⟨not_lt.mpr hk,hs⟩)
  have hw := weighted hn (sieve k) (filter_subset _ _) (by
    intro x hx hx'
    exact mem_filter.mpr ⟨mersenne_tiny hk hx hx',
      Nat.mod_eq_zero_of_dvd (Nat.mem_primeFactors.mp hx).2.1⟩)
  have hu : (2^k - 1).primeFactors.card ≤ upper k := by
    by_contra! hf
    exact hb.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 193)
      (show upper k+1 ≤ (2^k-1).primeFactors.card from hf))).trans hw)
  exact le_trans (Nat.add_le_add_right (Nat.pow_le_pow_left
    (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 6) hu) 1) 2) 4) ha

lemma large_product (w : ℕ) (hw : 30 ≤ w) :
    (36:ℕ)^w * 193^tiny.card ≤ (∏ x ∈ tiny, x) * 193^w := by
  induction w, hw using Nat.le_induction with
  | base => exact large_start
  | succ k _ ih =>
    rw [pow_succ, pow_succ]
    calc
      _ = (36^k * 193^tiny.card) * 36 := by ring
      _ ≤ ((∏ x ∈ tiny, x) * 193^k) * 193 := Nat.mul_le_mul ih (by decide)
      _ = _ := by ring

lemma large {k : ℕ} (hk : 150 ≤ k) :
    (6^((2^k-1).primeFactors.card) - 1)^2 + 4 ≤ 2^k := by
  have hq : 2^150 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) hk
  by_cases hw : 30 ≤ (2^k-1).primeFactors.card
  · have hn : 0 < (2:ℕ)^k-1 := by omega
    have ht := weighted hn tiny (Finset.Subset.refl _)
      (fun _ hx h => mersenne_tiny (by omega) hx h)
    have hu := Nat.le_of_mul_le_mul_right ((large_product _ hw).trans ht)
      (show 0 < (193:ℕ)^tiny.card by positivity)
    let w := (2^k-1).primeFactors.card
    have he : (6^w)^2 = (36:ℕ)^w := by rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl
    have hz : 6 ≤ (6:ℕ)^w := Nat.pow_le_pow_right (by decide : 0 < 6) (show 1 ≤ w by unfold w; omega)
    change 36^w ≤ _ at hu
    rw [← he] at hu
    have hh : (6^w - 1 + 1)^2 ≤ (2:ℕ)^k := by rw [Nat.sub_add_cancel (by omega)]; omega
    change (6^w - 1)^2 + 4 ≤ _
    have hc : 5 ≤ (6:ℕ)^w - 1 := by omega
    nlinarith only [hc,hh]
  · have hb := Nat.pow_le_pow_right (by decide : 0 < 6)
      (show (2^k-1).primeFactors.card ≤ 29 by omega)
    exact (Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.sub_le_sub_right hb 1) 2) 4).trans
      ((by decide : (6^29-1)^2+4 ≤ (2:ℕ)^150).trans hq)

end EvenSieve

theorem q_bound_even {k : ℕ} (hk : 3 ≤ k)
    (hs : k ∉ ([3,4,6,8,9,10,12,14,15,16,18,20,24,28,30,36,40] : List ℕ)) :
    (6^((2^k-1).primeFactors.card) - 1)^2 + 4 ≤ 2^k := by
  rcases lt_or_ge k 150 with h|h
  · exact EvenSieve.small hk hs h
  · exact EvenSieve.large h

end PrimitiveTour

namespace PrimitiveTour
open Finset
noncomputable section
variable {F : Type} [Field F] [Fintype F] {n p : ℕ} {θ : MulChar F ℂ}

lemma even_gap {q k : ℕ} (hq : 7 < q) (h : (6^k-1)^2+4 ≤ q) :
    ((6:ℝ)^k-1) * Real.sqrt q < (q : ℝ) - 2 := by
  have hn : 1 ≤ (6:ℕ)^k := Nat.one_le_pow _ _ (by decide)
  have h' : ((6:ℝ)^k-1)^2+4 ≤ q := by
    exact_mod_cast (show (((6^k-1 : ℕ) : ℝ))^2 + 4 ≤ q by exact_mod_cast h)
  have hq' : (0:ℝ) ≤ q := by positivity
  have hp : (7 : ℝ) < q := by exact_mod_cast hq
  by_contra! hh
  have hs := pow_le_pow_left₀ (show 0 ≤ (q:ℝ)-2 by linarith) hh 2
  rw [mul_pow,Real.sq_sqrt hq'] at hs
  nlinarith [mul_nonneg hq' (sub_nonneg.mpr h')]

lemma tri_point (hc : n = Fintype.card F - 1) (ho : Odd n)
    (ht : IsPrimitiveRoot θ n) {x : F}
    (hh : bil 1 1 x * sift3 θ n n.primeFactors x ≠ 0) :
    IsPrimitiveRoot x n ∧ IsPrimitiveRoot (1+x) n ∧ IsPrimitiveRoot (x^2/(1+x)) n := by
  have hx : x ≠ 0 := by
    intro e
    apply hh
    rw [bil,e,MulChar.map_zero,zero_mul,zero_mul]
  have hy : 1+x ≠ 0 := by
    intro e
    apply hh
    rw [bil,e,MulChar.map_zero,mul_zero,zero_mul]
  have htest : ∀ p ∈ n.primeFactors, ¬ (x^(n/p) = 1 ∨ (1+x)^(n/p) = 1 ∨
      (x^2/(1+x))^(n/p) = 1) := by
    intro p hp hf
    apply hh
    rw [sift3, Finset.prod_apply, prod_eq_zero hp (bad_line ht hp (two_lt_mem ho hp) hx hy hf),
      mul_zero]
  exact ⟨primitive_by_tests hc x hx (fun p hp h => htest p hp (Or.inl h)),
    primitive_by_tests hc (1+x) hy (fun p hp h => htest p hp (Or.inr (Or.inl h))),
    primitive_by_tests hc _ (div_ne_zero (pow_ne_zero 2 hx) hy)
      (fun p hp h => htest p hp (Or.inr (Or.inr h)))⟩

lemma even_large [CharP F 2] (hF : 7 < Fintype.card F)
    (hc : (6^((Fintype.card F-1).primeFactors.card)-1)^2+4 ≤ Fintype.card F) :
    ∃ a : Fin (Fintype.card F - 1) ≃ Fˣ, ∀ i,
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) + 1) (Fintype.card F-1) := by
  let n := Fintype.card F - 1
  obtain ⟨θ,ht⟩ := full_character (F := F) (n := n) rfl
  have ho : Odd n := even_card_odd
  have hh := tri_total ht ho (Finset.Subset.refl n.primeFactors)
  have hgap := even_gap hF hc
  have hne : bilSum 1 1 (sift3 θ n n.primeFactors) ≠ 0 := by
    intro he
    rw [he,zero_sub,norm_neg] at hh
    have hp : (7:ℝ) < Fintype.card F := by exact_mod_cast hF
    rw [show (Fintype.card F : ℂ)-2 = ((↑(Fintype.card F) - 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)] at hh
    exact hgap.not_ge hh
  obtain ⟨x,_,hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨h1,h2,h3⟩ := tri_point rfl ho ht hx
  exact even_triple hF h1 h2 h3

lemma even_except [CharP F 2] (hF : 7 < Fintype.card F) :
    (∃ k : ℕ, Fintype.card F = 2^k ∧
      k ∈ ([3,4,6,8,9,10,12,14,15,16,18,20,24,28,30,36,40] : List ℕ)) ∨
    (∃ a : Fin (Fintype.card F - 1) ≃ Fˣ, ∀ i,
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) + 1) (Fintype.card F-1)) := by
  obtain ⟨k,_,hk⟩ := FiniteField.card F 2
  have hk' : 3 ≤ (k:ℕ) := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show (k:ℕ) ≤ 2 by omega)
    omega
  by_cases hs : (k:ℕ) ∈ ([3,4,6,8,9,10,12,14,15,16,18,20,24,28,30,36,40] : List ℕ)
  · exact Or.inl ⟨k,hk,hs⟩
  · right
    apply even_large hF
    rw [hk]
    exact q_bound_even hk' hs

end
end PrimitiveTour

namespace PrimitiveTour.EvenCert
open Polynomial

/-- Interpret a bit string as polynomial coefficients over any commutative ring. -/
def bits {A : Type} [CommRing A] (x : A) (m : ℕ) : A :=
  if _h : m = 0 then 0 else bits x (m/2) * x + ↑(m % 2)
termination_by m
decreasing_by omega

section Ring
variable {A B : Type} [CommRing A] [CommRing B] (x : A)

@[simp] lemma bits_zero : bits x 0 = 0 := by rw [bits]; simp

lemma bits_step (m : ℕ) : bits x m = bits x (m/2) * x + ↑(m % 2) := by
  by_cases h : m = 0
  · simp [h]
  · rw [bits, dite_eq_right h]

@[simp] lemma bits_one : bits x 1 = 1 := by
  rw [bits_step]; simp

@[simp] lemma bits_two : bits x 2 = x := by
  rw [bits_step]; norm_num

lemma bits_shift (m : ℕ) : bits x (m*2) = bits x m * x := by
  rw [bits_step, Nat.mul_div_cancel _ (by decide : 0 < 2), Nat.mul_mod_left]
  simp

lemma bits_map (u : A →+* B) (m : ℕ) : u (bits x m) = bits (u x) m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m = 0
    · simp [hm]
    rw [bits_step x m, map_add, map_mul, map_natCast, ih (m/2) (by omega),
      ← bits_step]

lemma bits_xor (ht : (↑(2 : ℕ) : A) = 0) (a b : ℕ) :
    bits x (a ^^^ b) = bits x a + bits x b := by
  have cast (m : ℕ) : (↑(m % 2) : A) = ↑m := by
    calc
      _ = (↑(m % 2 + 2*(m/2)) : A) := by rw [Nat.cast_add, Nat.cast_mul, ht, zero_mul, add_zero]
      _ = _ := by rw [Nat.mod_add_div]
  generalize hn : a+b = n
  induction n using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    by_cases h : a+b = 0
    · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
      simp
    rw [bits_step x (a ^^^ b), Nat.xor_div_two, Nat.xor_mod_two_eq,
      bits_step x a, bits_step x b, ih (a/2+b/2) (by omega) _ _ rfl, cast, cast, cast, Nat.cast_add]
    ring

end Ring

section Poly
variable {F : Type} [Field F]
lemma bits_degree {m : ℕ} (hm : 1 < m) : 0 < (bits (X : F[X]) m).natDegree := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hn : bits (X : F[X]) (m/2) ≠ 0 := by
      by_cases he : m/2 = 1
      · rw [he, bits_one]; exact one_ne_zero
      · exact ne_zero_of_natDegree_gt (ih _ (by omega) (by omega))
    rw [bits_step X m, natDegree_add_eq_left_of_natDegree_lt, natDegree_mul_X hn]
    · omega
    · rw [natDegree_natCast, natDegree_mul_X hn]
      omega

end Poly
end PrimitiveTour.EvenCert

namespace PrimitiveTour.EvenCert

/-- Multiplication by X, followed by reduction modulo the fixed monic polynomial. -/
def step (q f a : ℕ) : ℕ :=
  if q ≤ a*2 then (a*2) ^^^ f else a*2

/-- Horner evaluation of the bottom i bits of b, with a as multiplier. -/
def mulCore (q f a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1, b => step q f (mulCore q f a i (b/2)) ^^^ (if b % 2 = 0 then 0 else a)

def mult (k f a b : ℕ) : ℕ := mulCore (2^k) f a k b

def powCore (k f a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | i+1, m =>
    let t := powCore k f a i (m/2)
    let u := mult k f t t
    if m % 2 = 0 then u else mult k f u a

def powr (k f a e : ℕ) : ℕ := powCore k f a k e

def Sized (k f : ℕ) : Prop := 2^k ≤ f ∧ f < 2 * 2^k

instance (k f : ℕ) : Decidable (Sized k f) := inferInstanceAs (Decidable (_ ∧ _))

section Bounds
variable {k f a : ℕ}

lemma step_lt (hf : Sized k f) (ha : a < 2^k) :
    step (2^k) f a < 2^k := by
  unfold step
  split
  · have hq := Nat.pow_pos (by decide : 0 < 2) (n := k)
    have ha' : (a*2) / 2^k = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hf' : f / 2^k = 1 := Nat.div_eq_of_lt_le (by simpa using hf.1) hf.2
    have h : ((a*2) ^^^ f) / 2^k < 1 := by rw [Nat.xor_div_two_pow, ha', hf']; decide
    simpa using (Nat.div_lt_iff_lt_mul hq).mp h
  · omega

lemma mulCore_lt (hf : Sized k f) (ha : a < 2^k) (i b : ℕ) :
    mulCore (2^k) f a i b < 2^k := by
  induction i generalizing b with
  | zero => exact Nat.pow_pos (by decide : 0 < 2)
  | succ i ih =>
    rw [mulCore]
    apply Nat.xor_lt_two_pow (step_lt hf (ih _))
    split
    · exact Nat.pow_pos (by decide : 0 < 2)
    · exact ha

lemma mult_lt (hf : Sized k f) (ha : a < 2^k) (b : ℕ) :
    mult k f a b < 2^k := mulCore_lt hf ha k b

lemma powCore_lt (hq : 1 < 2^k) (hf : Sized k f) (i m : ℕ) :
    powCore k f a i m < 2^k := by
  induction i generalizing m with
  | zero => exact hq
  | succ i ih =>
    rw [powCore]
    split
    · exact mult_lt hf (ih _) _
    · exact mult_lt hf (mult_lt hf (ih _) _) _

end Bounds

section Eval
variable {A : Type} [CommRing A] {x : A} {f k : ℕ}
    (ht : (↑(2 : ℕ) : A) = 0) (hx : bits x f = 0)
include ht hx

lemma eval_step (q a : ℕ) : bits x (step q f a) = bits x a * x := by
  unfold step
  split
  · rw [bits_xor x ht, hx, add_zero, bits_shift]
  · rw [bits_shift]

lemma eval_mulCore (q a i b : ℕ) (hb : b < 2^i) :
    bits x (mulCore q f a i b) = bits x a * bits x b := by
  induction i generalizing b with
  | zero =>
    rw [pow_zero] at hb
    simp [show b = 0 by omega, mulCore]
  | succ i ih =>
    rw [pow_succ] at hb
    rw [mulCore, bits_xor x ht, eval_step ht hx, ih _ (by omega), bits_step x b]
    rcases Nat.mod_two_eq_zero_or_one b with h|h <;> simp [h, mul_add, mul_assoc]

lemma eval_mult (a b : ℕ) (hb : b < 2^k) :
    bits x (mult k f a b) = bits x a * bits x b := eval_mulCore ht hx _ _ _ _ hb

lemma eval_powCore (hq : 1 < 2^k) (hf : Sized k f) (a i m : ℕ)
    (ha : a < 2^k) (hm : m < 2^i) :
    bits x (powCore k f a i m) = bits x a ^ m := by
  induction i generalizing m with
  | zero =>
    rw [pow_zero] at hm
    simp [show m = 0 by omega, powCore]
  | succ i ih =>
    rw [pow_succ] at hm
    rw [powCore]
    have h : m/2 < 2^i := by omega
    rcases Nat.mod_two_eq_zero_or_one m with he|he
    · simp only [he, ite_true]
      rw [eval_mult ht hx _ _ (powCore_lt hq hf _ _), ih _ h, ← pow_add]
      congr 1
      omega
    · simp only [he, one_ne_zero, ite_false]
      rw [eval_mult ht hx _ _ ha, eval_mult ht hx _ _ (powCore_lt hq hf _ _),
        ih _ h, ← pow_add, ← pow_succ]
      congr 1
      omega

lemma eval_powr (hq : 1 < 2^k) (hf : Sized k f) {a m : ℕ}
    (ha : a < 2^k) (hm : m < 2^k) :
    bits x (powr k f a m) = bits x a ^ m := eval_powCore ht hx hq hf _ _ _ ha hm

end Eval
end PrimitiveTour.EvenCert

namespace PrimitiveTour.EvenCert
open Polynomial

section Root
variable {F : Type} [Field F] [Fintype F] [CharP F 2] {k f : ℕ}

/-- A short power check in the universal quotient implies that the encoded
polynomial divides X^q-X, hence has a root in every field of size q. -/
lemma root (hc : Fintype.card F = 2^k) (hq : 2 < 2^k)
    (hf : Sized k f) (h : powr k f 2 (2^k - 1) = 1) : ∃ x : F, bits x f = 0 := by
  let P := bits (X : F[X]) f
  let u := AdjoinRoot.mk P
  have hx : bits (u X) f = 0 := by
    rw [← bits_map]
    exact AdjoinRoot.mk_self
  have ht : (↑(2 : ℕ) : AdjoinRoot P) = 0 := by
    rw [← map_natCast (u.comp (C : F →+* F[X])), CharP.cast_eq_zero F 2, map_zero]
  have hpow : (u X) ^ (2^k - 1) = 1 := by
    have e := eval_powr ht hx (by omega : 1 < 2^k) hf hq (show 2^k - 1 < 2^k by omega)
    rw [h, bits_one, bits_two] at e
    exact e.symm
  have hd : P ∣ (X ^ (2^k) - X : F[X]) := by
    apply AdjoinRoot.mk_eq_zero.mp
    change u _ = 0
    rw [map_sub, map_pow, sub_eq_zero]
    calc
      u X ^ (2 ^ k) = u X ^ (2^k - 1 + 1) := by rw [Nat.sub_add_cancel (by omega)]
      _ = u X := by rw [pow_succ, hpow, one_mul]
  have hs : (X ^ (2^k) - X : F[X]).Splits := by
    rw [← hc, ← Nat.card_eq_fintype_card]
    exact Polynomial.splits_X_pow_nat_card_sub_X
  have hn : 1 < f := lt_of_lt_of_le (by omega) hf.1
  obtain ⟨x, hex⟩ := (hs.of_dvd (X_pow_sub_X_ne_zero (by omega)) hd).exists_eval_eq_zero
    (natDegree_pos_iff_degree_pos.mp (bits_degree hn)).ne'
  refine ⟨x, ?_⟩
  change evalRingHom x (bits X f) = 0 at hex
  rw [bits_map] at hex
  simpa using hex

end Root
end PrimitiveTour.EvenCert

namespace PrimitiveTour.EvenCert

/-- A certificate provides inverses of all (a^((q-1)/p)+1).
Giving the inverses avoids any additional modular exponentiations. -/
def tests (k f a : ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | _::_, [] => false
  | p::ps, b::bs =>
      decide (b < 2^k) &&
      (mult k f ((powr k f a ((2^k-1)/p)) ^^^ 1) b == 1) &&
      tests k f a ps bs

def certified (k f a : ℕ) (ps bs : List ℕ) : Bool :=
  decide (a < 2^k) && (powr k f a (2^k - 1) == 1) && tests k f a ps bs

section Verify
variable {F : Type} [Field F] [CharP F 2] {x : F} {k f a : ℕ}

lemma tests_ok (hx : bits x f = 0) (hq : 1 < 2^k) (hf : Sized k f)
    (ha : a < 2^k) {ps bs : List ℕ} (ht : tests k f a ps bs = true)
    (p : ℕ) (hp : p ∈ ps) : bits x a ^ ((2^k - 1)/p) ≠ 1 := by
  induction ps generalizing bs with
  | nil => simp at hp
  | cons r rs ih =>
    cases bs with
    | nil => simp [tests] at ht
    | cons b bs =>
      simp only [tests, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
      rcases List.mem_cons.mp hp with h|h
      · subst r
        have hd : (2^k - 1) / p < 2^k :=
          lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
        have ht₂ := CharP.cast_eq_zero F 2
        have he := congrArg (bits x) ht.1.2
        rw [eval_mult ht₂ hx _ _ ht.1.1, bits_xor _ ht₂, bits_one, eval_powr ht₂ hx hq hf ha hd] at he
        intro hpw
        have ht' : (1 : F) + 1 = 0 := by simpa [one_add_one_eq_two] using ht₂
        rw [hpw, ht', zero_mul] at he
        exact zero_ne_one he
      · exact ih ht.2 h

lemma certified_ok (hx : bits x f = 0) (hq : 1 < 2^k) (hf : Sized k f)
    {ps bs : List ℕ} (hp : ∀ p : ℕ, Nat.Prime p → p ∣ 2^k-1 → p ∈ ps)
    (hc : certified k f a ps bs = true) : IsPrimitiveRoot (bits x a) (2^k - 1) := by
  simp only [certified, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_of_pow_and_pow_div_prime
  · rw [← eval_powr (CharP.cast_eq_zero F 2) hx hq hf hc.1.1 (by omega), hc.1.2, bits_one]
  · exact fun p h₁ h₂ => tests_ok hx hq hf hc.1.1 hc.2 p (hp p h₁ h₂)

lemma certified_pow {ps bs : List ℕ} (hc : certified k f a ps bs = true) :
    powr k f a (2^k - 1) = 1 := by
  simp only [certified, Bool.and_eq_true, beq_iff_eq] at hc
  exact hc.1.2

lemma companion (hx : bits x f = 0) (hf : f % 2 = 1) :
    bits x (3 ^^^ (f/2)) = x+1+x⁻¹ := by
  have ht := CharP.cast_eq_zero F 2
  have ht' : (1 : F) + 1 = 0 := by simpa [one_add_one_eq_two] using ht
  have hi : bits x (f/2) = x⁻¹ := by
    rw [bits_step x f, hf, Nat.cast_one] at hx
    apply eq_inv_of_mul_eq_one_left
    exact add_right_cancel (hx.trans ht'.symm)
  rw [bits_xor _ ht, hi, bits_step x 3]
  norm_num

end Verify
end PrimitiveTour.EvenCert

namespace PrimitiveTour.EvenCert

def primes : ℕ → List ℕ
  | 3 => [7]
  | 4 => [3, 5]
  | 6 => [3, 7]
  | 8 => [3, 5, 17]
  | 9 => [7, 73]
  | 10 => [3, 11, 31]
  | 12 => [3, 5, 7, 13]
  | 14 => [3, 43, 127]
  | 15 => [7, 31, 151]
  | 16 => [3, 5, 17, 257]
  | 18 => [3, 7, 19, 73]
  | 20 => [3, 5, 11, 31, 41]
  | 24 => [3, 5, 7, 13, 17, 241]
  | 28 => [3, 5, 29, 43, 113, 127]
  | 30 => [3, 7, 11, 31, 151, 331]
  | 36 => [3, 5, 7, 13, 19, 37, 73, 109]
  | 40 => [3, 5, 11, 17, 31, 41, 61681]
  | _ => []

lemma factor_records : ([3,4,6,8,9,10,12,14,15,16,18,20,24,28,30,36,40] : List ℕ).all
    (fun k => (2^k - 1).primeFactorsList.dedup == primes k) = true := by
  decide +kernel

lemma factors {k : ℕ} (hk : k ∈ ([3,4,6,8,9,10,12,14,15,16,18,20,24,28,30,36,40] : List ℕ))
    (p : ℕ) (hp : Nat.Prime p) (hd : p ∣ 2^k - 1) : p ∈ primes k := by
  have h := List.all_eq_true.mp factor_records k hk
  simp only [beq_iff_eq] at h
  rw [← h, List.mem_dedup]
  have hk' : 3 ≤ k := by
    have hw : ([3,4,6,8,9,10,12,14,15,16,18,20,24,28,30,36,40] : List ℕ).all (fun x => decide (3 ≤ x)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hw k hk)
  have hl : 2 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k by omega)
  exact (Nat.mem_primeFactorsList (by omega)).mpr ⟨hp,hd⟩

end PrimitiveTour.EvenCert

namespace PrimitiveTour.EvenCert
variable {F : Type} [Field F] [Fintype F] [CharP F 2]

lemma pair {k : ℕ} (hc : Fintype.card F = 2^k)
    (hk : k ∈ ([3,4,6,8,9,10,12,14,15,16,18,20,24,28,30,36,40] : List ℕ))
    (f : ℕ) (bs cs : List ℕ)
    (h : 7 < 2^k ∧ Sized k f ∧ f % 2 = 1 ∧
      certified k f 2 (primes k) bs = true ∧
      certified k f (3 ^^^ (f/2)) (primes k) cs = true) :
    ∃ a : Fin (Fintype.card F - 1) ≃ Fˣ, ∀ i,
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) + 1) (Fintype.card F - 1) := by
  obtain ⟨hq,hf,ho,hb,hd⟩ := h
  obtain ⟨x,hx⟩ := root hc (by omega) hf (certified_pow hb)
  have hu := certified_ok hx (by omega) hf (factors hk) hb
  have hv := certified_ok hx (by omega) hf (factors hk) hd
  rw [bits_two, ← hc] at hu
  rw [companion hx ho, ← hc] at hv
  exact even_double (by omega) hu hv

/-- At q=16 we use the three-generator criterion instead. -/
lemma four (hc : Fintype.card F = 2^4) :
    ∃ a : Fin (Fintype.card F - 1) ≃ Fˣ, ∀ i,
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) + 1) (Fintype.card F - 1) := by
  have hf : Sized 4 19 := by decide
  have hb : certified 4 19 2 (primes 4) [6,2] = true := by decide +kernel
  have hd : certified 4 19 3 (primes 4) [6,3] = true := by decide +kernel
  have he : certified 4 19 13 (primes 4) [6,5] = true := by decide +kernel
  have hp := factors (k := 4) (by decide)
  obtain ⟨x,hx⟩ := root hc (by decide) hf (certified_pow hb)
  have hu := certified_ok hx (by decide) hf hp hb
  have hv := certified_ok hx (by decide) hf hp hd
  have hw := certified_ok hx (by decide) hf hp he
  have h3 : bits x 3 = 1 + x := by rw [bits_step]; norm_num [add_comm]
  have h4 : bits x 4 = x^2 := by
    rw [show 4 = (2:ℕ)*2 by decide, bits_shift, bits_two, pow_two]
  have hz : bits x 13 * (1 + x) = x^2 := by
    rw [← h3, ← eval_mult (CharP.cast_eq_zero F 2) hx (k := 4) _ _ (by decide),
      show mult 4 19 13 3 = 4 by decide +kernel, h4]
  rw [bits_two, ← hc] at hu
  rw [h3, ← hc] at hv
  rw [← hc] at hw
  apply even_triple (by omega) hu hv
  rw [← (eq_div_iff (hv.ne_zero (by omega))).mpr hz]
  exact hw

end PrimitiveTour.EvenCert

namespace PrimitiveTour
namespace EvenCert

/- For each degree, the first integer is the coefficient bit mask of the
modulus. The two lists supply inverses in increasing prime-divisor order.
All arithmetic here reduces in the kernel. -/

set_option maxHeartbeats 3000000 in
lemma case3 {F : Type} [Field F] [Fintype F] [CharP F 2]
    (hc : Fintype.card F = 2^3) :
    ∃ a : Fin (Fintype.card F - 1) ≃ Fˣ, ∀ i,
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) + 1) (Fintype.card F - 1) :=
  pair hc (by decide) 11
    [6]
    [4] (by decide +kernel)

set_option maxHeartbeats 3000000 in
lemma case6 {F : Type} [Field F] [Fintype F] [CharP F 2]
    (hc : Fintype.card F = 2^6) :
    ∃ a : Fin (Fintype.card F - 1) ≃ Fˣ, ∀ i,
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) + 1) (Fintype.card F - 1) :=
  pair hc (by decide) 67
    [59, 15]
    [59, 24] (by decide +kernel)

set_option maxHeartbeats 3000000 in
lemma case8 {F : Type} [Field F] [Fintype F] [CharP F 2]
    (hc : Fintype.card F = 2^8) :
    ∃ a : Fin (Fintype.card F - 1) ≃ Fˣ, ∀ i,
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) + 1) (Fintype.card F - 1) :=
  pair hc (by decide) 285
    [214, 152, 138]
    [215, 78, 129] (by decide +kernel)

set_option maxHeartbeats 3000000 in
lemma case9 {F : Type} [Field F] [Fintype F] [CharP F 2]
    (hc : Fintype.card F = 2^9) :
    ∃ a : Fin (Fintype.card F - 1) ≃ Fˣ, ∀ i,
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) + 1) (Fintype.card F - 1) :=
  pair hc (by decide) 529
    [28, 488]
    [336, 438] (by decide +kernel)

set_option maxHeartbeats 3000000 in
lemma case10 {F : Type} [Field F] [Fintype F] [CharP F 2]
    (hc : Fintype.card F = 2^10) :
    ∃ a : Fin (Fintype.card F - 1) ≃ Fˣ, ∀ i,
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) + 1) (Fintype.card F - 1) :=
  pair hc (by decide) 1033
    [237, 654, 855]
    [237, 471, 353] (by decide +kernel)

set_option maxHeartbeats 3000000 in
lemma case12 {F : Type} [Field F] [Fintype F] [CharP F 2]
    (hc : Fintype.card F = 2^12) :
    ∃ a : Fin (Fintype.card F - 1) ≃ Fˣ, ∀ i,
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) + 1) (Fintype.card F - 1) :=
  pair hc (by decide) 4179
    [70, 1971, 1799, 1177]
    [70, 2037, 936, 1431] (by decide +kernel)

set_option maxHeartbeats 3000000 in
lemma case14 {F : Type} [Field F] [Fintype F] [CharP F 2]
    (hc : Fintype.card F = 2^14) :
    ∃ a : Fin (Fintype.card F - 1) ≃ Fˣ, ∀ i,
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) + 1) (Fintype.card F - 1) :=
  pair hc (by decide) 16427
    [8648, 11854, 4380]
    [8648, 6109, 14428] (by decide +kernel)

set_option maxHeartbeats 3000000 in
lemma case15 {F : Type} [Field F] [Fintype F] [CharP F 2]
    (hc : Fintype.card F = 2^15) :
    ∃ a : Fin (Fintype.card F - 1) ≃ Fˣ, ∀ i,
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) + 1) (Fintype.card F - 1) :=
  pair hc (by decide) 32771
    [5454, 317, 25749]
    [5454, 5400, 24801] (by decide +kernel)

set_option maxHeartbeats 3000000 in
lemma case16 {F : Type} [Field F] [Fintype F] [CharP F 2]
    (hc : Fintype.card F = 2^16) :
    ∃ a : Fin (Fintype.card F - 1) ≃ Fˣ, ∀ i,
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) + 1) (Fintype.card F - 1) :=
  pair hc (by decide) 65593
    [50785, 10272, 26674, 32986]
    [50785, 60992, 22318, 43275] (by decide +kernel)

set_option maxHeartbeats 3000000 in
lemma case18 {F : Type} [Field F] [Fintype F] [CharP F 2]
    (hc : Fintype.card F = 2^18) :
    ∃ a : Fin (Fintype.card F - 1) ≃ Fˣ, ∀ i,
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) + 1) (Fintype.card F - 1) :=
  pair hc (by decide) 262183
    [95781, 2978, 247120, 226777]
    [95781, 83539, 27713, 4027] (by decide +kernel)

set_option maxHeartbeats 3000000 in
lemma case20 {F : Type} [Field F] [Fintype F] [CharP F 2]
    (hc : Fintype.card F = 2^20) :
    ∃ a : Fin (Fintype.card F - 1) ≃ Fˣ, ∀ i,
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) + 1) (Fintype.card F - 1) :=
  pair hc (by decide) 1048585
    [810475, 544808, 97118, 324094, 21386]
    [810474, 265666, 97119, 629949, 75085] (by decide +kernel)

set_option maxHeartbeats 3000000 in
lemma case24 {F : Type} [Field F] [Fintype F] [CharP F 2]
    (hc : Fintype.card F = 2^24) :
    ∃ a : Fin (Fintype.card F - 1) ≃ Fˣ, ∀ i,
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) + 1) (Fintype.card F - 1) :=
  pair hc (by decide) 16777243
    [4174, 12030347, 279373, 11011515, 6156466, 6028929]
    [4174, 12030346, 58029, 12530865, 6156467, 5940384] (by decide +kernel)

set_option maxHeartbeats 3000000 in
lemma case28 {F : Type} [Field F] [Fintype F] [CharP F 2]
    (hc : Fintype.card F = 2^28) :
    ∃ a : Fin (Fintype.card F - 1) ≃ Fˣ, ∀ i,
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) + 1) (Fintype.card F - 1) :=
  pair hc (by decide) 268435575
    [88553701, 232700571, 213868328, 160974044, 101328992, 199185329]
    [88553700, 144278142, 70354478, 125663149, 251616376, 162311963] (by decide +kernel)

set_option maxHeartbeats 3000000 in
lemma case30 {F : Type} [Field F] [Fintype F] [CharP F 2]
    (hc : Fintype.card F = 2^30) :
    ∃ a : Fin (Fintype.card F - 1) ≃ Fˣ, ∀ i,
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) + 1) (Fintype.card F - 1) :=
  pair hc (by decide) 1073741907
    [558745527, 5603396, 537710646, 22315278, 420747051, 1067532644]
    [558745527, 1411534, 542694973, 5773251, 401336426, 927628306] (by decide +kernel)

set_option maxHeartbeats 3000000 in
lemma case36 {F : Type} [Field F] [Fintype F] [CharP F 2]
    (hc : Fintype.card F = 2^36) :
    ∃ a : Fin (Fintype.card F - 1) ≃ Fˣ, ∀ i,
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) + 1) (Fintype.card F - 1) :=
  pair hc (by decide) 68719476859
    [37177785913, 59380523635, 22073485404, 33661139185, 818038512, 29670331091, 62136779068, 55644024146]
    [37177785913, 59380523634, 59210349371, 15719892067, 17337532929, 29670331090, 4759355986, 43968165045] (by decide +kernel)

set_option maxHeartbeats 3000000 in
lemma case40 {F : Type} [Field F] [Fintype F] [CharP F 2]
    (hc : Fintype.card F = 2^40) :
    ∃ a : Fin (Fintype.card F - 1) ≃ Fˣ, ∀ i,
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) + 1) (Fintype.card F - 1) :=
  pair hc (by decide) 1099511627991
    [331614509975, 193580927752, 108553778902, 1046526737196, 748819924658, 334694199948, 632119726374]
    [331614509974, 412980695199, 8303424607, 1046526737196, 748819924658, 771860186422, 110291574275] (by decide +kernel)

end EvenCert

theorem smallEven {F : Type} [Field F] [Fintype F] [CharP F 2] {k : ℕ}
    (hq : Fintype.card F = 2^k)
    (hk : k ∈ ([3,4,6,8,9,10,12,14,15,16,18,20,24,28,30,36,40] : List ℕ)) :
    ∃ a : Fin (Fintype.card F - 1) ≃ Fˣ, ∀ i,
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) + 1) (Fintype.card F - 1) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact EvenCert.case3 hq
  · exact EvenCert.four hq
  · exact EvenCert.case6 hq
  · exact EvenCert.case8 hq
  · exact EvenCert.case9 hq
  · exact EvenCert.case10 hq
  · exact EvenCert.case12 hq
  · exact EvenCert.case14 hq
  · exact EvenCert.case15 hq
  · exact EvenCert.case16 hq
  · exact EvenCert.case18 hq
  · exact EvenCert.case20 hq
  · exact EvenCert.case24 hq
  · exact EvenCert.case28 hq
  · exact EvenCert.case30 hq
  · exact EvenCert.case36 hq
  · exact EvenCert.case40 hq

end PrimitiveTour

namespace PrimitiveTour
theorem allEven {F : Type} [Field F] [Fintype F] (hF : Fintype.card F > 7)
    (he : ¬ Odd (Fintype.card F)) :
    ∃ a : Fin (Fintype.card F - 1) ≃ Fˣ, ∀ i,
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) + 1) (Fintype.card F-1) := by
  obtain ⟨k,hp,hq⟩ := FiniteField.card F (ringChar F)
  have h2 : 2 ∣ Fintype.card F := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp he)
  rw [hq] at h2
  have hp2 := ((Nat.dvd_prime hp).mp (Nat.prime_two.dvd_of_dvd_pow h2)).resolve_left (by decide)
  let _ : CharP F 2 := by rw [hp2]; infer_instance
  rcases even_except hF with ⟨j,hj,h⟩|h
  · exact smallEven hj h
  · exact h
end PrimitiveTour

theorem Conjectures.Oeis.A229232Goal5 : (
by
  classical
  exact
    ∀ (F : Type) [Field F] [Fintype F] (hF : Fintype.card F > 7), let m := Fintype.card F - 1
        ∃ b : Fin m ≃ Fˣ,
          ∀ i : Fin m, IsPrimitiveRoot
            ((b i : F) * (b ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : F) + 1) m
) := by
  intro F _ _ hF
  by_cases ho : Odd (Fintype.card F)
  · exact PrimitiveTour.oddPlus hF ho
  · exact PrimitiveTour.allEven hF ho
