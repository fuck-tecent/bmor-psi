import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part004Sums
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part016Extraction
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part042MatSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part060FourthMoment
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part064Shear
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.MixedTate.Obstruction.RelaySpec
section

/-!
# One-station midpoint relay for the chain obstruction

A station index ranges over `I`. Its placement is one of two endpoints,
and we want it at the midpoint.

An integral identity that transfers this index to the midpoint:
adding up the branches gives identity times a wire. The wire can be
enormous. Frobenius norm and price bounds for branches are *relative*
to this wire. The price bound is averaged over the two input placements,
so that many stations can be relayed and then a placement chosen.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Relay

open Tensor

structure Device (U : ℕ) (I : Type) [Fintype I] where
  C : Type
  [finC : Fintype C]
  [addC : AddCommGroup C]
  binary : ∀ x : C, x + x = 0
  Branch : Type
  [fin : Fintype Branch]
  [ne : Nonempty Branch]
  size : bits Branch ≤ (U : ℝ) ^ 2
  T : Branch → (I × I) × (C × C) → ℤ
  sum : ∑ i, T i = tmul (wire I ℤ) (wire C ℤ)
  energy (i) : ∑ x, ‖(T i x : ℂ)‖ ^ 2 ≤
    (2 : ℝ) ^ ((U : ℝ) ^ 100) * Fintype.card C
  price (i) (u : Bool → Plane) (y : Plane)
    (mid : ∀ b, dist (u b) y = dist (u false) (u true) / 2)
    (diam : dist (u false) (u true) ≤ 10) :
    ∃ w : Bool → ℝ,
      (w false + w true) / 2 ≤ dist (u false) (u true) * bits C + (U : ℝ) ^ 2 ∧
      ∀ b, TP ((Layout.wire (u b) y I).prod (Layout.wire (u false) (u true) C))
        (fun x => (T i x : ℂ)) (w b)

instance fieldsch1953p0 : OAI.schProjectionType (@Device.finC) := @Device.finC
instance fieldsch1953p1 : OAI.schProjectionType (@Device.addC) := @Device.addC
instance fieldsch1953p2 : OAI.schProjectionType (@Device.fin) := @Device.fin
instance fieldsch1953p3 : OAI.schProjectionType (@Device.ne) := @Device.ne

def Principle : Prop :=
  ∀ U : ℕ, 10^8 ≤ (U : ℝ) → ∀ (I : Type) [Fintype I],
    Fintype.card I = 2^(U^30) → Nonempty (Device U I)

end OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Relay

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Obstruction.RelayStep
section

namespace OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Relay

open Tensor

noncomputable section

namespace Single

section

abbrev Gate (I A : Type) := ((I × I) × (A × A)) → ℤ

variable {I A : Type}

def idGate (I A : Type) : Gate I A :=
  tmul (wire I ℤ) (wire A ℤ)

def Gap (u : Bool → Plane) := dist (u false) (u true)

def Price (T : Gate I A) (u : Bool → Plane) (x y : Plane) (w : ℝ) : Prop :=
  TP ((Layout.wire x y I).prod (Layout.wire (u false) (u true) A))
    (fun z => (T z : ℂ)) (Gap u * bits A + w)

def signed : Bool → ℝ → ℝ
  | false => (-·)
  | true => id

def Mass [Fintype A] (T : Gate I A) (r : ℝ) : Prop :=
  ∀ i j a, ∑ b, ‖(T ((i, j), (b, a)) : ℂ)‖ ≤ r

structure Split (I A : Type) [Fintype A] (c : ℝ) where
  T : Bool → Gate I A
  sum : ∑ e, T e = idGate I A
  mass : ∀ e, Mass (T e) 1
  price : ∀ e (u : Bool → Plane) (z : Plane),
    dist (u e) z + dist (u (!e)) z = Gap u →
    Price (T e) u (u e) z (dist (u e) z * (signed e c + 1))

end

/-! ## Routing rule

A summand factors through an alphabet R depending on transfer direction e.
From the endpoint opposite e to the output site, use the full wire alphabet A.
From e to the output use R. Thus we pay the excess bits(R) - bits(A)
times the distance from e to the output.
-/

variable {I A : Type}

def slot (e : Bool) (pair : A × A) : A := if e then pair.2 else pair.1

theorem route [Finite I] [Finite A] (T : Gate I A) (e : Bool) (R : Type)
    [Fintype R] (F G : I → A → R → ℤ)
    (fac : ∀ i j pair, T ((i, j), pair) = ∑ r, F i (slot e pair) r * G j (slot (!e) pair) r)
    {t : ℝ} (h : bits R ≤ bits A + t)
    (u : Bool → Plane) (z : Plane)
    (hz : dist (u e) z + dist (u (!e)) z = Gap u) :
    Price T u (u e) z (dist (u e) z * t) := by
  let L := (Layout.wire (u e) z I).prod (Layout.wire (u false) (u true) A)
  let M := L.prod (Layout.wire (u e) z R)
  have left : M.At (u e) (fun x => (F x.1.1.1 (slot e x.1.2) x.2.1 : ℂ)) := by
    intro x y h; dsimp
    rw [h.1.1.1 rfl, h.2.1 rfl]
    congr 2
    cases e
    · exact h.1.2.1 rfl
    · exact h.1.2.2 rfl
  have right : (M.prod (Layout.atom z A)).At z
      (fun x => (G x.1.1.1.2 x.2 x.1.2.2 : ℂ)) := by
    intro x y h; dsimp
    rw [h.1.1.1.2 rfl, h.2 rfl, h.1.2.2 rfl]
  have getSlot : M.At (u (!e)) (fun x => slot (!e) x.1.2) := by
    intro x y h
    cases e
    · exact h.1.2.2 rfl
    · exact h.1.2.1 rfl
  refine ((left.tp.mul (right.tp.send getSlot)).trace.mono ?_).congr ?_
  · rw [← hz]
    linarith only [mul_le_mul_of_nonneg_left h (dist_nonneg (x := u e) (y := z))]
  · rintro ⟨⟨i, j⟩, p⟩
    simp [fac]

/-! ## The occupancy slice

For N modes (including the relay alphabet as modes), catalyst states encode
m-subsets plus some padding. Split into creation then annihilation, and
annihilation then creation; build the two kernels as Gram products of
rows. They price in opposite directions.
-/

open Shared.SpectralBooks.Fermion

variable {N m : ℕ}

abbrev Level (N m : ℕ) := {s : FockState N // s.val.card = m}

def jump (m : ℕ) : Bool → ℕ
  | true => m + 1
  | false => m - 1

def orb : Bool → Fin N → Matrix (FockState N) (FockState N) ℤ
  | true => annihilation ℤ
  | false => creation ℤ

theorem orb_support (e : Bool) (i : Fin N) (s : Level N m) (r : FockState N)
    (h : orb e i s.val r ≠ 0) :
    r.val.card = jump m e := by
  cases e
  · rw [orb, creation_apply] at h
    split_ifs at h with hi he <;> try contradiction
    subst r
    conv_rhs => rw [jump, ← s.property]
    exact Finset.card_erase_of_mem hi
  · rw [orb, annihilation_apply] at h
    split_ifs at h with hi he <;> try contradiction
    subst r
    conv_rhs => rw [jump, ← s.property]
    exact Finset.card_insert_of_notMem hi

theorem row (e : Bool) (i : Fin N) (s : FockState N) :
    ∑ r, ‖(orb e i s r : ℂ)‖ ≤ 1 := by
  cases e <;> by_cases h : i.val ∈ s.val <;>
    simp [orb, creation_apply, annihilation_apply, h, wedgeSign, apply_ite (‖·‖)]

-- Order: output state at endpoint true, input state at false.
def action : Bool → Fin N → Fin N → Matrix (FockState N) (FockState N) ℤ
  | true, i, j => annihilation ℤ i * creation ℤ j
  | false, i, j => creation ℤ j * annihilation ℤ i

theorem action_row (e : Bool) (i j : Fin N) (s : FockState N) :
    ∑ t, ‖(action e i j s t : ℂ)‖ ≤ 1 := by
  suffices ∀ a b : Bool, ∀ i j : Fin N,
      ∑ t, ‖((orb a i * orb b j) s t : ℂ)‖ ≤ 1 from
    match e with
    | true => this true false i j
    | false => this false true j i
  intro a b i j
  simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
  apply (Finset.sum_le_sum fun _ _ => norm_sum_le ..).trans
  simp only [norm_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  refine le_trans ?_ (row a i s)
  exact Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right (norm_nonneg _) (row b j _)

section Cartridge
variable {k : ℕ} (emb : I ↪ Fin N) (code : A ↪ Level N m × Fin k)

def cartridge (e : Bool) : Gate I A :=
  fun ⟨⟨i, j⟩, a, b⟩ =>
    if (code a).2 = (code b).2 then
      action e (emb i) (emb j) (code b).1.val (code a).1.val
    else 0

theorem cartridge_sum :
    ∑ e, cartridge emb code e = idGate I A := by
  classical
  funext ⟨⟨i, j⟩, a, b⟩
  simp only [Fintype.sum_bool, Pi.add_apply, cartridge, idGate, tmul_apply, wire]
  split
  next h =>
    rw [← Matrix.add_apply, action, action, annihilation_mul_creation]
    have eq : (code b).1.val = (code a).1.val ↔ a = b :=
      ⟨fun e => code.injective (Prod.ext (Subtype.ext e.symm) h), by rintro rfl; rfl⟩
    by_cases hi : i = j <;> simp [hi, Matrix.one_apply]
    exact if_congr eq rfl rfl
  next h =>
    have ne : a ≠ b := mt (congrArg fun x => (code x).2) h
    simp [ne]

theorem cartridge_mass [Fintype A] (e : Bool) : Mass (cartridge emb code e) 1 := by
  intro i j b
  simp only [cartridge, Int.cast_ite, apply_ite (‖·‖), Int.cast_zero, norm_zero,
    ← Finset.sum_filter]
  apply le_trans _ (action_row e (emb i) (emb j) (code b).1.val)
  let X : Finset A := Finset.univ.filter fun a => (code a).2 = (code b).2
  have inj : Set.InjOn (fun a => (code a).1.val) ↑X := by
    intro a ha d hd eq
    have ha' := (Finset.mem_filter.mp (show a ∈ X from ha)).2
    have hd' := (Finset.mem_filter.mp (show d ∈ X from hd)).2
    exact code.injective (Prod.ext (Subtype.ext eq) (ha'.trans hd'.symm))
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (X.image fun a => (code a).1.val)) fun _ _ _ => norm_nonneg _)
  rw [Finset.sum_image inj]

def port (e : Bool) (i : I) (a : A) (r : Level N (jump m e) × Fin k) : ℤ :=
  if (code a).2 = r.2 then orb e (emb i) (code a).1.val r.1.val else 0

theorem action_fac (e : Bool) (i j : I) (pair : A × A) :
    action e (emb i) (emb j) (code pair.2).1.val (code pair.1).1.val =
      ∑ r : Level N (jump m e),
        orb e (emb i) (code (slot e pair)).1.val r.val *
        orb e (emb j) (code (slot (!e) pair)).1.val r.val := by
  let f (r : FockState N) :=
    orb e (emb i) (code (slot e pair)).1.val r *
      orb e (emb j) (code (slot (!e) pair)).1.val r
  trans ∑ r, f r
  · cases e <;> rw [action, Matrix.mul_apply]
    · exact Finset.sum_congr rfl fun _ _ => mul_comm ..
    · rfl
  rw [← Fintype.sum_subtype_add_sum_subtype (fun r => r.val.card = jump m e)]
  rw [show (∑ r : {r : FockState N // ¬ r.val.card = jump m e}, f r.val) = 0 from ?_, add_zero]
  apply Finset.sum_eq_zero
  intro r _
  exact mul_eq_zero_of_left (by
    by_contra h
    exact r.property (orb_support _ _ _ _ h)) _

theorem cartridge_fac (e : Bool) (i j : I) (pair : A × A) :
    cartridge emb code e ((i, j), pair) =
      ∑ r, port emb code e i (slot e pair) r * port emb code e j (slot (!e) pair) r := by
  simp only [cartridge, Fintype.sum_prod_type, port, ite_mul, mul_ite, mul_zero,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have eq : (code (slot (!e) pair)).2 = (code (slot e pair)).2 ↔
      (code pair.1).2 = (code pair.2).2 := by
    cases e
    · exact eq_comm
    · rfl
  split
  next h =>
    simpa only [ite_eq_left (eq.mpr h).symm] using action_fac emb code e i j pair
  next h =>
    simp only [ite_eq_right (Ne.symm (mt eq.mp h)), Finset.sum_const_zero]

include emb code in
theorem split_core [Fintype A] [Finite I] {c : ℝ}
    (budget : ∀ e, bits (Level N (jump m e) × Fin k) ≤ bits A + (signed e c + 1)) :
    Nonempty (Split I A c) := by
  refine ⟨⟨cartridge emb code, cartridge_sum .., cartridge_mass emb code, fun e => ?_⟩⟩
  exact route _ e _ _ _ (cartridge_fac emb code e) (budget e)

end Cartridge

/-! ## Tuning occupancy by maximizing bits - bid × occupancy -/

open Finset in
theorem level_card (N m : ℕ) : Fintype.card (Level N m) = N.choose m := by
  let e : Level N m ≃ ↥((range N).powersetCard m) :=
    { toFun := fun s => ⟨s.val.val, mem_powersetCard.mpr
        ⟨mem_powerset.mp s.val.property, s.property⟩⟩
      invFun := fun t => ⟨⟨t.val, mem_powerset.mpr (mem_powersetCard.mp t.property).1⟩,
        (mem_powersetCard.mp t.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, card_powersetCard, card_range]

theorem level_max (hp : 0 < N) {c : ℝ} (hc : |c| < Real.logb 2 N) :
    ∃ m ≤ N, ∀ e, jump m e ≤ N ∧
      bits (Level N (jump m e)) ≤ bits (Level N m) + signed e c := by
  obtain ⟨m, hm, max⟩ := Finset.exists_max_image (Finset.range (N + 1))
    (fun i => bits (Level N i) - i * c) (by simp)
  simp only [Finset.mem_range, Nat.lt_succ_iff] at hm max
  obtain ⟨cmin, cmax⟩ := abs_lt.mp hc
  have pos : 0 < m := by
    by_contra! h
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h
    have := max 1 hp
    simp [bits_eq, level_card] at this
    linarith only [this, cmax]
  have small : m < N := by
    by_contra! h
    have := max (N - 1) (by omega)
    rw [le_antisymm hm h] at this
    simp [bits_eq, level_card, Nat.choose_symm (show 1 ≤ N from hp),
      Nat.cast_sub (show 1 ≤ N from hp)] at this
    linarith only [this, cmin]
  refine ⟨m, hm, fun e => ?_⟩
  have ok : jump m e ≤ N := by cases e <;> simp [jump] <;> omega
  refine ⟨ok, ?_⟩
  have h := max _ ok
  cases e <;> simp only [jump, signed, id_eq, Nat.cast_add,
    Nat.cast_sub (show 1 ≤ m from pos), Nat.cast_one] at h ⊢ <;> linarith only [h]

theorem level_ne (h : m ≤ N) : Nonempty (Level N m) :=
  Fintype.card_pos_iff.mp (level_card N m ▸ Nat.choose_pos h)

theorem split_max [Fintype A] [Finite I] (emb : I ↪ Fin N)
    (ha : Fintype.card A = 2 ^ N) (hp : 0 < N)
    {c : ℝ} (hc : |c| < Real.logb 2 N) :
    Nonempty (Split I A c) := by
  have : Nonempty A := Fintype.card_pos_iff.mp (by rw [ha]; positivity)
  obtain ⟨m, hm, h⟩ := level_max hp hc
  -- Use enough copies of the level to encode a catalyst symbol.
  let k := (2 ^ N)/(N.choose m) + 1
  have : Nonempty (Level N m) := level_ne hm
  have : Nonempty (Fin k) := ⟨⟨0, Nat.succ_pos _⟩⟩
  have ⟨le, ge⟩ :
      Fintype.card A ≤ Fintype.card (Level N m × Fin k) ∧
      Fintype.card (Level N m × Fin k) ≤ Fintype.card A * 2 := by
    rw [ha, Fintype.card_prod, level_card, Fintype.card_fin]
    dsimp [k]
    rw [mul_add, mul_one]
    have := Nat.choose_le_two_pow N m
    have := Nat.div_add_mod (2 ^ N) (N.choose m)
    have := Nat.mod_lt (2 ^ N) (Nat.choose_pos hm)
    omega
  have ge' : bits (Level N m × Fin k) ≤ bits A + 1 := by
    rw [bits_le_iff, Real.rpow_add (by norm_num), rpow_bits, Real.rpow_one]
    exact_mod_cast ge
  rw [bits_prod] at ge'

  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le le
  refine split_core emb code fun e => ?_
  have : Nonempty (Level N (jump m e)) := level_ne (h e).1
  rw [bits_prod]
  linarith only [ge', (h e).2]

/-- One split, with catalyst alphabet chosen before the bid. -/
theorem exists_split (I : Type) [Fintype I] (p : ℕ) (hp : Fintype.card I = 2 ^ p) :
    ∃ (A : Type) (_ : Fintype A) (_ : AddCommGroup A), (∀ a : A, a + a = 0) ∧
      ∀ c : ℝ, |c| ≤ p → Nonempty (Split I A c) := by
  let N := 2 ^ (p + 1)
  obtain ⟨emb⟩ : Nonempty (I ↪ Fin N) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [hp, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_succ p)
  refine ⟨Fin N → ZMod 2, inferInstance, inferInstance, fun a => ?_, fun c hc => ?_⟩
  · funext i
    exact (show ∀ z : ZMod 2, z + z = 0 by decide) _
  · apply split_max emb
    · simp
    · dsimp [N]; positivity
    · apply hc.trans_lt
      norm_num [N, Real.logb_pow]

end Single
end
end OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Relay

end

-- OAI.NumberTheory.Transcendence.MixedTate.Obstruction.RelayFinal
section

/-!
# Adaptive midpoint relay

Final ingredient for `Relay.Principle`, for P2 prop:obstruction.
Implements the price bisection in P2, tracking an ℓ¹ mass estimate
per row as well.
-/

namespace OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Relay

open Tensor

noncomputable section

namespace Single

variable {I A B : Type} [Fintype I]

/-! ## Serial composition of transfers -/

def serial (T : Gate I A) (U : Gate I B) : Gate I (A × B) :=
  fun ⟨⟨i, k⟩, ⟨a, b⟩, ⟨a', b'⟩⟩ =>
    ∑ j, T ((i, j), a, a') * U ((j, k), b, b')

theorem serial_expand {S : Type} [Fintype S] {T : S → Gate I A} {U : S → Bool → Gate I B}
    (hT : ∑ s, T s = idGate I A)
    (hU : ∀ s, ∑ e, U s e = idGate I B) :
    ∑ p : S × Bool, serial (T p.1) (U p.1 p.2) = idGate I (A × B) := by
  classical
  have step (s : S) :
      ∑ e, serial (T s) (U s e) = serial (T s) (idGate I B) := by
    rw [← hU s]
    funext ⟨⟨i, k⟩, ⟨a, b⟩, ⟨a', b'⟩⟩
    simp only [Finset.sum_apply, serial, Finset.mul_sum]
    exact Finset.sum_comm
  rw [Fintype.sum_prod_type]
  simp only [step]
  trans serial (idGate I A) (idGate I B)
  · rw [← hT]
    funext ⟨⟨i, k⟩, ⟨a, b⟩, ⟨a', b'⟩⟩
    simp only [Finset.sum_apply, serial, Finset.sum_mul]
    exact Finset.sum_comm
  funext ⟨⟨i, k⟩, ⟨a, b⟩, ⟨a', b'⟩⟩
  by_cases ha : a = a' <;> by_cases hb : b = b' <;>
    simp [serial, idGate, wire, ha, hb]

theorem mass_serial [Fintype A] [Fintype B] {T : Gate I A} {U : Gate I B} {r : ℝ}
    (hT : Mass T r) (hU : Mass U 1) :
    Mass (serial T U) (r * Fintype.card I) := by
  rintro i k ⟨a, b⟩
  simp only [serial, Int.cast_sum, Int.cast_mul]
  refine (Finset.sum_le_sum fun _ _ => norm_sum_le ..).trans ?_
  rw [Finset.sum_comm]
  trans ∑ _j : I, r
  · refine Finset.sum_le_sum fun j _ => ?_
    rw [Fintype.sum_prod_type]
    simp_rw [norm_mul, ← Finset.mul_sum]
    apply le_trans _ (hT i j a)
    exact Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right (norm_nonneg _) (hU j k b)
  · simp [mul_comm]

variable {u : Bool → Plane}

theorem price_serial [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    {T : Gate I A} {U : Gate I B} {x y z : Plane} {a b w : ℝ}
    (hT : Price T u x y a) (hU : Price U u y z b) (h : a + b ≤ w) :
    Price (serial T U) u x z w := by
  let M := ((Layout.wire x z I).prod (Layout.wire (u false) (u true) (A × B))).prod
    (Layout.atom y I)
  have hf : M.Local ((Layout.wire x y I).prod (Layout.wire (u false) (u true) A))
      (fun p => ((p.1.1.1, p.2), p.1.2.1.1, p.1.2.2.1)) :=
    fun _ _ _ e => ⟨⟨e.1.1.1, e.2⟩, fun h => by dsimp; exact congrArg Prod.fst (e.1.2.1 h),
      fun h => by dsimp; exact congrArg Prod.fst (e.1.2.2 h)⟩
  have hg : M.Local ((Layout.wire y z I).prod (Layout.wire (u false) (u true) B))
      (fun p => ((p.2, p.1.1.2), p.1.2.1.2, p.1.2.2.2)) :=
    fun _ _ _ e => ⟨⟨e.2, e.1.1.2⟩, fun h => by dsimp; exact congrArg Prod.snd (e.1.2.1 h),
      fun h => by dsimp; exact congrArg Prod.snd (e.1.2.2 h)⟩
  unfold Price at *
  refine (((hT.pull hf).mul (hU.pull hg)).contract.mono ?_).congr ?_
  · rw [bits_prod]; linarith only [h]
  · intro p; simp [serial]

/-- No excess charge for endpoint colocations, whatever the gate. -/
theorem same [Finite A] (T : Gate I A) (b : Bool) :
    Price T u (u b) (u b) 0 := by
  let L := (Layout.wire (u b) (u b) I).prod (Layout.wire (u false) (u true) A)
  cases b
  · have f : (L.prod (Layout.atom (u false) A)).At (u false)
        (fun p => (T (p.1.1, p.1.2.1, p.2) : ℂ)) := by
      intro x y e; dsimp
      have he : x.1.1 = y.1.1 := Prod.ext (e.1.1.1 rfl) (e.1.1.2 rfl)
      rw [he, e.1.2.1 rfl, e.2 rfl]
    have g : L.At (u true) (fun p => p.2.2) := fun _ _ e => e.2.2 rfl
    exact (f.tp.send g).mono (by rw [dist_comm, Gap, zero_add, add_zero])
  · have f : (L.prod (Layout.atom (u true) A)).At (u true)
        (fun p => (T (p.1.1, p.2, p.1.2.2) : ℂ)) := by
      intro x y e; dsimp
      have he : x.1.1 = y.1.1 := Prod.ext (e.1.1.1 rfl) (e.1.1.2 rfl)
      rw [he, e.1.2.2 rfl, e.2 rfl]
    have g : L.At (u false) (fun p => p.2.1) := fun _ _ e => e.2.1 rfl
    exact (f.tp.send g).mono (by rw [Gap, zero_add, add_zero])

/-! ## Price bisection

If we can transfer in either direction at a price interval, splitting
bisects that interval. Both sub-branches can keep the old bounds;
each gets a better bound in one direction, via the corresponding
factorization cut. With each such improvement all earlier work can
be priced at same-site positions, so even padding losses do not
accumulate.
-/

def Span (T : Gate I A) (c r : ℝ) : Prop :=
  ∀ (u : Bool → Plane) (b : Bool),
    Price T u (u b) (u (!b)) (Gap u * (signed b c + r + 1))

theorem across (u : Bool → Plane) (e : Bool) :
    dist (u e) (u (!e)) = Gap u := by
  cases e
  · rfl
  · exact dist_comm ..

section Prices
variable [Finite A] [Fintype B] [Nonempty A] [Nonempty B] {T : Gate I A} {c r : ℝ}

theorem bisect (h : Span T c r) (S : Split I B c) (e : Bool) :
    Span (serial T (S.T e)) (c - signed e (r / 2)) (r / 2) := by
  intro u b
  by_cases he : e = b
  · subst b
    refine price_serial (same T e)
      (S.price e u (u (!e)) (by rw [across, dist_self, add_zero])) ?_
    rw [across]
    cases e <;> dsimp [signed] <;> apply le_of_eq <;> ring
  · refine price_serial (h u b) (same _ (!b)) ?_
    have : e = (!b) := by cases e <;> cases b <;> (first | rfl | contradiction)
    rw [this]
    cases b <;> dsimp [signed, Bool.not] <;> apply le_of_eq <;> ring

/-- For the last split, move the output to a midpoint. -/
theorem bisect_last (h : Span T c r) (S : Split I B c) (e : Bool)
    (u : Bool → Plane) (y : Plane) (hy : ∀ b, dist (u b) y = Gap u / 2) :
    ∃ w : Bool → ℝ, w false + w true = Gap u * (r + 2) ∧
      ∀ b, Price (serial T (S.T e)) u (u b) y (w b) := by
  refine ⟨fun b => (if e = b then 0 else Gap u * (signed b c + r + 1)) +
    dist (u e) y * (signed e c + 1), ?_, fun b => ?_⟩
  · cases e <;> simp [signed, hy] <;> ring
  · dsimp only
    refine price_serial ?_ (S.price e u y (by rw [hy, hy]; ring)) le_rfl
    split
    next he =>
      subst b
      exact same T e
    next he =>
      have : e = (!b) := by cases e <;> cases b <;> (first | rfl | contradiction)
      rw [this]
      exact h u b

end Prices

/-! ## Iterating -/

structure Bundle (I : Type) [Fintype I] (t : ℕ) where
  C : Type
  [finC : Fintype C]
  [addC : AddCommGroup C]
  binary : ∀ x : C, x + x = 0
  J : Type
  [fin : Fintype J]
  [ne : Nonempty J]
  size : bits J = t
  T : J → Gate I C
  sum : ∑ j, T j = idGate I C
  mass : ∀ j, Mass (T j) ((Fintype.card I : ℝ) ^ t)

instance fieldsch19208p0 : OAI.schProjectionType (@Bundle.finC) := @Bundle.finC
instance fieldsch19208p1 : OAI.schProjectionType (@Bundle.addC) := @Bundle.addC
instance fieldsch19208p2 : OAI.schProjectionType (@Bundle.fin) := @Bundle.fin
instance fieldsch19208p3 : OAI.schProjectionType (@Bundle.ne) := @Bundle.ne

def base (I : Type) [Fintype I] : Bundle I 0 where
  C := Unit
  binary _ := rfl
  J := Unit
  size := by rw [bits_subsingleton, Nat.cast_zero]
  T _ := idGate I _
  sum := by simp
  mass _ := by
    intro i j _
    simp [idGate, wire]
    split <;> simp

variable {t p : ℕ}

def Bundle.step (d : Bundle I t) [Fintype B] [AddCommGroup B]
    (bin : ∀ b : B, b + b = 0) {c : d.J → ℝ}
    (S : ∀ j, Split I B (c j)) : Bundle I (t + 1) where
  C := d.C × B
  binary x := Prod.ext (d.binary _) (bin _)
  J := d.J × Bool
  size := by rw [bits_prod, d.size, bits_bool, Nat.cast_add, Nat.cast_one]
  T q := serial (d.T q.1) ((S q.1).T q.2)
  sum := serial_expand d.sum fun j => (S j).sum
  mass q := by
    rw [pow_succ]
    exact mass_serial (d.mass _) ((S q.1).mass _)

def radius (p t : ℕ) := (p : ℝ) / 2 ^ t

theorem width (p t : ℕ) : 0 ≤ radius p t := by unfold radius; positivity

theorem middle (hp : Fintype.card I = 2 ^ p) (t : ℕ) :
    ∃ (d : Bundle I t) (c : d.J → ℝ), ∀ j,
      |c j| + radius p t ≤ p ∧ Span (d.T j) (c j) (radius p t) := by
  induction t with
  | zero =>
      refine ⟨base I, fun _ => 0, fun j => ⟨by simp [radius], ?_⟩⟩
      change Span (idGate I Unit) 0 (radius p 0)
      intro u b
      refine (((tp_wire (u b) (u (!b)) I).tmul
        (tp_wire (u false) (u true) Unit)).mono ?_).congr ?_
      · have bitsI : bits I = p := by
          rw [bits_eq, hp]; norm_num [Real.logb_pow]
        have zg : signed b 0 = 0 := by cases b <;> simp [signed]
        rw [across, bitsI, zg, radius, pow_zero, div_one, ← Gap]
        linarith only [show 0 ≤ Gap u from dist_nonneg]
      · intro x
        simp [idGate, wire]
  | succ t ih =>
      obtain ⟨d, c, h⟩ := ih
      obtain ⟨B, _, _, bin, avail⟩ := exists_split I p hp
      let S (j) := (avail (c j) (by linarith only [(h j).1, width p t])).some
      refine ⟨d.step bin S, fun q => c q.1 - signed q.2 (radius p t / 2), ?_⟩
      rintro ⟨j, e⟩
      dsimp only
      rw [show radius p (t + 1) = radius p t / 2 from by
        unfold radius; rw [pow_succ]; ring]
      refine ⟨?_, bisect (h j).2 (S j) e⟩
      apply le_trans _ (h j).1
      have absE : |signed e (radius p t / 2)| = radius p t / 2 := by
        cases e <;> simp [signed, abs_of_nonneg (show 0 ≤ radius p t / 2 from by
          linarith only [width p t])]
      linarith only [abs_sub (c j) (signed e (radius p t / 2)), absE]

/-- Mean excess price loss is bounded per distance once 2 ^ t ≥ p; depth
(i.e., log split count) can be taken logarithmic in 2 + p. -/
theorem last (hp : Fintype.card I = 2 ^ p) (t : ℕ) :
    ∃ d : Bundle I (t + 1), ∀ j (u : Bool → Plane) (y : Plane),
      (∀ b, dist (u b) y = Gap u / 2) →
      ∃ w : Bool → ℝ, w false + w true = Gap u * (radius p t + 2) ∧
        ∀ b, Price (d.T j) u (u b) y (w b) := by
  obtain ⟨d, c, h⟩ := middle hp t
  obtain ⟨B, _, _, bin, avail⟩ := exists_split I p hp
  let S (j) := (avail (c j) (by linarith only [(h j).1, width p t])).some
  exact ⟨d.step bin S, fun ⟨j, e⟩ => bisect_last (h j).2 (S j) e⟩

/-- Frobenius bound. -/
theorem Bundle.energy (d : Bundle I t) (j) :
    ∑ x, ‖(d.T j x : ℂ)‖ ^ 2 ≤
      (Fintype.card I : ℝ) ^ (2 + 2 * t) * Fintype.card d.C := by
  rw [Fintype.sum_prod_type]
  trans ∑ _p : I × I, ∑ _a : d.C, ((Fintype.card I : ℝ) ^ t) ^ 2
  · refine Finset.sum_le_sum fun p _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_le_sum fun a _ => ?_
    refine (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _).trans ?_
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (d.mass j p.1 p.2 a) 2
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul,
      Nat.cast_mul, pow_add, pow_mul']
    exact le_of_eq (by ring)

end Single

open Single

theorem assemblyStep : Principle := by
  intro U hu I _ hI
  let t := Nat.clog 2 (U ^ 30)
  have short : (t : ℝ) ≤ U * 30 := by
    have : t ≤ U * 30 := by
      apply (Nat.clog_le_iff_le_pow (by decide)).mpr
      rw [pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    exact_mod_cast this
  have small : radius (U ^ 30) t ≤ 1 := by
    rw [radius, div_le_one (by positivity)]
    exact_mod_cast (Nat.le_pow_clog (show 1 < 2 by decide) (U ^ 30))
  have rooms : 2 + 2 * ((t : ℝ) + 1) ≤ (U : ℝ) ^ 2 := by
    nlinarith only [short, hu]
  obtain ⟨d, hd⟩ := last hI t
  refine ⟨{
    C := d.C
    binary := d.binary
    Branch := d.J
    size := by rw [d.size, Nat.cast_add, Nat.cast_one]; linarith only [rooms]
    T := d.T
    sum := d.sum
    energy := ?_
    price := ?_
  }⟩
  · intro j
    refine (d.energy j).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [hI, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    apply (mul_le_mul_of_nonneg_left rooms (by positivity)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ (by linarith only [hu]) (by decide)
  · intro j u y hy diam
    obtain ⟨w, e, h⟩ := hd j u y hy
    refine ⟨fun b => Gap u * bits d.C + w b, ?_, h⟩
    change Gap u ≤ 10 at diam
    dsimp
    rw [← Gap]
    nlinarith only [e, hu, diam, mul_le_mul_of_nonneg_left small (show 0 ≤ Gap u from dist_nonneg)]

end
end OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Relay

end

-- OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Entrywise
section

/-!
# Displacement bounds from a thermal transvection estimate

Fix switchable label state x at l, hot ququart at u and cold bit
at l. By switchability we may conjugate by a cold diagonal depending
on the labels for free. Thus the thermal estimate on one real elementary
joint gate gives complex label-dependent gates (sum two phases). Route
through a third hot basis state and the other cold basis state to obtain
the gate on any two hot states and one cold state, then replicate across
spectators. Finally use constant hot diagonal conjugations (free) to
synthesize independently-weighted blocks.

For a gate parameter of size exp(−a k) we can always start the
commutator from parameters of size exp(−a k / 2), and only need
boundedly many factors; hence a bound exp(−a/(2 C)) times a constant,
uniform in number of labels and blocks.

Cf. §F2, §F3 MH.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Entrywise

open ComplexGL Circuit Filter Topology

private abbrev Bit := Fin 2

variable {Q : Type} [Fintype Q] [DecidableEq Q]

private def rot (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

/-- Any coefficient in the disk of radius two as a sum of two phases. -/
private lemma split_phase (z : ℂ) (hz : ‖z‖ ≤ 2) :
    ∃ a b, z = rot a + rot b := by
  let t := Real.arccos (‖z‖ / 2)
  refine ⟨t + z.arg, -t + z.arg, ?_⟩
  have ht : Real.cos t = ‖z‖ / 2 :=
    Real.cos_arccos (by linarith [norm_nonneg z]) (by linarith)
  have hc : rot t + rot (-t) = ‖z‖ := by
    rw [rot, rot, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
      Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ht]
    push_cast
    ring
  simp only [rot, Complex.ofReal_add, add_mul, Complex.exp_add]
  unfold rot at hc
  rw [← add_mul, hc, Complex.norm_mul_exp_arg_mul_I]

private def tick (i : Bit) (t : ℝ) (j : Bit) : ℂˣ :=
  Units.mk0 (rot (if j = i then t/2 else -(t/2))) (Complex.exp_ne_zero _)

private lemma tick_det (i : Bit) (t : ℝ) : tick i t 0 * tick i t 1 = 1 := by
  fin_cases i <;> ext <;> simp [tick, rot, ← Complex.exp_add]

private lemma tick_unit (i : Bit) (t : ℝ) (j : Bit) :
    ‖(tick i t j : ℂ)‖ = 1 := by simp [tick, rot, Complex.norm_exp]

private lemma tick_ratio {i j : Bit} (h : i ≠ j) (t : ℝ) :
    (tick i t i : ℂ) / tick i t j = rot t := by
  simp only [tick, ite_true, Units.val_mk0, ite_eq_right h.symm, rot, ← Complex.exp_sub]
  push_cast
  ring_nf

lemma via {i j k : Q} (h : i ≠ j) (p : i ≠ k) (q : k ≠ j) (a b : ℂ) :
    additive h (a * b) =
      additive p a * additive q b * (additive p a)⁻¹ * (additive q b)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]
  apply Units.ext
  simp only [Units.val_mul, additive_val, Matrix.transvection]
  simp [add_mul, mul_add,
    Matrix.single_mul_single_of_ne _ _ _ _ q.symm,
    Matrix.single_mul_single_of_ne _ _ _ _ h.symm]
  abel

section block

variable {R : Type} [Fintype R] [DecidableEq R]

omit [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] in
private lemma front {p q : Q} (h : p ≠ q) (i j : R) :
    (p,i) ≠ (q,j) := fun e => h (congrArg Prod.fst e)

omit [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] in
private lemma back {i j : R} (h : i ≠ j) (p : Q) :
    (p,i) ≠ (p,j) := fun e => h (congrArg Prod.snd e)

private lemma isolate {i j : R} (h : i ≠ j) (p : Q) (w : ℂ) :
    block (fun q => additive h (if q = p then w else 0)) =
      additive (back h p) w := by
  ext ⟨a,c⟩ ⟨b,d⟩
  by_cases hab : a = b
  · subst b
    by_cases ha : a = p
    · subst a
      simp [Matrix.transvection, Matrix.single, Matrix.one_apply]
    · simp [Matrix.transvection, Matrix.single, Matrix.one_apply, ha, Ne.symm ha]
  · by_cases ha : a = p
    · subst a
      simp [Matrix.transvection, Matrix.single, hab]
    · simp [Matrix.transvection, Matrix.single, hab, Ne.symm ha]

private lemma dup {i j : R} (h : i ≠ j) (w : ℂ) :
    (1 : ComplexGL Bit).kronecker (additive h w) =
      additive (back h (0:Bit)) w * additive (back h (1:Bit)) w := by
  rw [← block_const, ← isolate h, ← isolate h, ← map_mul]
  congr 1
  funext i
  fin_cases i <;> simp

private lemma dup' {p q : Q} (h : p ≠ q) (w : ℂ) :
    (additive h w).kronecker (1 : ComplexGL Bit) =
      additive (front h (0:Bit) 0) w * additive (front h (1:Bit) 1) w := by
  have e : (additive h w).kronecker (1 : ComplexGL Bit) =
      wire (Equiv.prodComm ..) ((1 : ComplexGL Bit).kronecker (additive h w)) := by
    ext
    rw [wire_apply, kron_apply, kron_apply, mul_comm]
    rfl
  rw [e, dup, map_mul, wire_additive, wire_additive]
  rfl

end block

variable {A : StateSpace} {k C : ℝ} (T : MatrixAction A k C)
  {X : Type} [Alphabet X] {x : A X} {l u : ℝ}
  (hl : |l| ≤ 2) (hu : |u| ≤ 2) (hx : Switchable x l id)

private abbrev booth (x : A X) (l u : ℝ) :=
  T.pad Bit (T.screen Quart x u) l

include hl hu hx

private lemma both_phase {a : ℝ} (ha : 0 ≤ a) {p q : Quart} (hp : p ≠ q)
    {i j : Bit} (hi : i ≠ j) (t : X → ℝ) :
    T.cost (booth T x l u)
      (fun z => additive (front hp i j) (rot (t z) * Real.exp (-a * k))) ≤
      C * Real.exp (-a / C) := by
  let D := fun z => (1 : ComplexGL Quart).kronecker (diag (tick i (t z)))
  have hD : T.cost (booth T x l u) D = 0 := by
    unfold D booth
    rw [T.cost_pad_right]
    exact bill_diag_bit T hx _ (fun _ => tick_det ..) (fun _ _ => tick_unit ..)
  have hc := T.cost_conj (booth T x l u) D
    (fun _ => additive (front hp i j) (Real.exp (-a * k))) hD
  refine le_trans (le_of_eq (Eq.trans ?_ hc)) (T.thermal x hu hl ha hp hi)
  congr 1
  funext z
  simp only [D, Pi.mul_apply, Pi.inv_apply]
  rw [← diag.map_one, diag_kron, diag_additive]
  simp only [Pi.one_apply, one_mul, tick_ratio hi]

private lemma both {a : ℝ} (ha : 0 ≤ a) {p q : Quart} (hp : p ≠ q)
    {i j : Bit} (hi : i ≠ j) (w : X → ℂ) (hw : ∀ z, ‖w z‖ ≤ 2) :
    T.cost (booth T x l u)
      (fun z => additive (front hp i j) (w z * Real.exp (-a * k))) ≤
      2 * C * Real.exp (-a / C) := by
  choose t v he using fun z => split_phase _ (hw z)
  have h₁ := both_phase T hl hu hx ha hp hi
  have h₂ := (T.cost_mul ..).trans (add_le_add (h₁ t) (h₁ v))
  refine le_trans (le_of_eq ?_) (h₂.trans_eq (by ring))
  congr 1
  funext z
  rw [he, add_mul, additive_add, Pi.mul_apply]

set_option maxHeartbeats 1500000 in
private lemma half {a : ℝ} (ha : 0 ≤ a) {p q : Quart} (hp : p ≠ q)
    (i : Bit) (w : X → ℂ) (hw : ∀ z, ‖w z‖ ≤ 2) :
    T.cost (booth T x l u)
      (fun z => additive (front hp i i) (w z * Real.exp (-a * k))) ≤
      8 * C * Real.exp (-a / (2*C)) := by
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨r, hpr, hrq⟩ := (show ∀ p q : Quart, ∃ r, p ≠ r ∧ r ≠ q by decide) p q
  have h₁ := both T hl hu hx (show 0 ≤ a / 2 by positivity) hpr hj.symm w hw
  have h₂ := both T hl hu hx (show 0 ≤ a / 2 by positivity) hrq hj (fun _ => 1) (by simp)
  have inv (g : X → ComplexGL (Quart × Bit)) {R} (h : T.cost (booth T x l u) g ≤ R) :
      T.cost (booth T x l u) g⁻¹ ≤ R := by rwa [cost_inv]
  have ha' := (T.cost_mul ..).trans (add_le_add h₁ h₂)
  have hb' := (T.cost_mul ..).trans (add_le_add ha' (inv _ h₁))
  have hc' := (T.cost_mul ..).trans (add_le_add hb' (inv _ h₂))
  refine le_trans (le_of_eq ?_) (hc'.trans_eq ?_)
  · congr 1
    funext z
    simp only [Pi.mul_apply, Pi.inv_apply]
    rw [← via (front hp i i), one_mul, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    ring_nf
  · ring_nf

private lemma quart {a : ℝ} (ha : 0 ≤ a) {p q : Quart} (hp : p ≠ q)
    (w : X → ℂ) (hw : ∀ z, ‖w z‖ ≤ 2) :
    T.bill x u (fun z => additive hp (w z * Real.exp (-a * k))) ≤
      16 * C * Real.exp (-a / (2*C)) := by
  have h (i) := half T hl hu hx ha hp i w hw
  rw [← cost_screen, ← T.cost_pad_left Bit _ l]
  have hd := (T.cost_mul ..).trans (add_le_add (h 0) (h 1))
  refine le_trans (le_of_eq ?_) (hd.trans_eq (by ring))
  unfold booth
  congr 1
  funext z
  rw [dup', Pi.mul_apply]

private lemma bit {a : ℝ} (ha : 0 ≤ a) {i j : Bit} (h : i ≠ j)
    (w : X → ℂ) (hw : ∀ z, ‖w z‖ ≤ 2) :
    T.bill x u (fun z => additive h (w z * Real.exp (-a * k))) ≤
      32 * C * Real.exp (-a / (2*C)) := by
  have hq (i) := quart T hl hu hx ha (back h i) w hw
  rw [← T.bill_right Bit]
  have hd := (T.bill_mul ..).trans (add_le_add (hq 0) (hq 1))
  refine le_trans (le_of_eq ?_) (hd.trans_eq (by ring))
  congr 1
  funext z
  rw [dup, Pi.mul_apply]

variable [Alphabet Q]

private lemma bit_phase {a : ℝ} (ha : 0 ≤ a) {i j : Bit} (h : i ≠ j)
    (δ : X → ℂ) (hδ : ∀ z, ‖δ z‖ ≤ Real.exp (-a * k)) (t : Q → ℝ) :
    T.bill x u (fun z => block (fun q => additive h (rot (t q) * δ z))) ≤
      32 * C * Real.exp (-a / (2*C)) := by
  let D := fun q => diag (tick i (t q))
  have hD : Uni (block D) := Uni.block (fun _ => Uni.diag (tick_unit _ _))
  let w := fun z => δ z / Real.exp (-a * k)
  have hw (z) : ‖w z‖ ≤ 2 := by
    unfold w
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact le_trans ((div_le_one (Real.exp_pos _)).mpr (hδ z)) (by norm_num)
  have hc := bit T hl hu hx ha h w hw
  rw [← T.bill_right Q, ← T.bill_const_conj _ _ _ hD] at hc
  refine le_trans (le_of_eq ?_) hc
  congr 1
  funext z
  rw [← block_const, ← block.map_mul, ← block.map_inv, ← block.map_mul]
  congr 1
  funext q
  simp only [D, Pi.mul_apply, Pi.inv_apply, diag_additive, tick_ratio h, w]
  rw [div_mul_cancel₀ _ (by exact_mod_cast (Real.exp_pos _).ne')]

/-- Block phases with independent coefficients times a common weight. -/
theorem block_bill {a : ℝ} (ha : 0 ≤ a) {i j : Fin 2} (h : i ≠ j)
    (δ : X → ℂ) (hδ : ∀ z, ‖δ z‖ ≤ Real.exp (-a * k))
    (w : Q → ℂ) (hw : ∀ q, ‖w q‖ ≤ 2) :
    T.bill x u (fun z => block (fun q => additive h (w q * δ z))) ≤
      64 * C * Real.exp (-a / (2*C)) := by
  choose t v he using fun q => split_phase _ (hw q)
  have hb := bit_phase (Q := Q) T hl hu hx ha h δ hδ
  have hd := (T.bill_mul ..).trans (add_le_add (hb t) (hb v))
  refine le_trans (le_of_eq ?_) (hd.trans_eq (by ring))
  congr 1
  funext z
  rw [Pi.mul_apply, ← block.map_mul]
  congr 1
  funext q
  rw [he, add_mul, additive_add, Pi.mul_apply]

theorem entry_bill {a : ℝ} (ha : 0 ≤ a) {i j : Q} (h : i ≠ j)
    (δ : X → ℂ) (hδ : ∀ z, ‖δ z‖ ≤ Real.exp (-a * k)) :
    T.bill x u (fun z => additive h (δ z)) ≤ 64 * C * Real.exp (-a / (2*C)) := by
  obtain ⟨_ | n, hn⟩ := Alphabet.card (X := Q)
  · rw [Nat.card_eq_fintype_card, pow_zero] at hn
    exact (h ((Fintype.card_le_one_iff_subsingleton.mp hn.le).allEq i j)).elim
  rw [Nat.card_eq_fintype_card, pow_succ] at hn
  let e : Q ≃ Fin (2^n) × Fin 2 := Fintype.equivOfCardEq (by simp [hn])
  obtain ⟨⟨p,c⟩,he⟩ : ∃ v, e i = v := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ := exists_ne c
  let f := e.trans (Equiv.swap (e j) (p,d))
  have hi : f i = (p,c) :=
    (Equiv.swap_apply_of_ne_of_ne (e.injective.ne h)
      (by rw [he]; exact back hd.symm p)).trans he
  have hj : f j = (p,d) := Equiv.swap_apply_left ..
  rw [← T.bill_wire f]
  refine le_trans (le_of_eq ?_) (block_bill T hl hu hx ha hd.symm δ hδ
    (fun q => if q = p then 1 else 0) (by intro q; split <;> norm_num))
  congr 1
  funext z
  rw [wire_additive]
  simp only [hi, hj, ite_mul, one_mul, zero_mul]
  exact (isolate hd.symm p _).symm

theorem soft : Soft (Q := Q) (T.bill x u) := by
  intro r i j h
  refine tendsto_order.mpr
    ⟨fun b hb => .of_forall fun _ => hb.trans_le (bill_nonneg ..), ?_⟩
  intro b hb
  have ht : Tendsto (fun a => 64 * C * Real.exp (-a / (2*C))) atTop (𝓝 0) := by
    have hc : 0 < C := zero_lt_one.trans_le T.one_le_C
    simpa [Function.comp_def] using
      (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.atBot_div_const (show 0 < 2*C by positivity))).const_mul (64*C)
  obtain ⟨a, ha, he⟩ := ((eventually_ge_atTop 0).and (ht.eventually (gt_mem_nhds hb))).exists
  have : ∀ᶠ c in 𝓝 (0:ℂ), ∀ z, ‖c * r z‖ ≤ Real.exp (-a * k) := by
    have : Finite X := Alphabet.finite
    refine eventually_all.mpr (fun z => ?_)
    have hn : Tendsto (fun c => ‖c * r z‖) (𝓝 (0:ℂ)) (𝓝 0) := by
      simpa using ((tendsto_id (α := ℂ) (x := 𝓝 0)).mul_const (r z)).norm
    exact hn.eventually (ge_mem_nhds (Real.exp_pos _))
  filter_upwards [this] with c hc
  exact (entry_bill T hl hu hx ha h _ hc).trans_lt he

end OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Entrywise

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Projection
section

/-!
# Tensoring metric projection (§D6)
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof

open CAT Circuit Filter
open scoped unitInterval NNReal Topology

open Equiv

section

variable {A : StateSpace} {Q K : Type}

lemma left_le (x x' : A Q) (y y' : A K) : dist x x' ≤ dist ((Wiring.pack x y)) ((Wiring.pack x' y')) := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, sq_pack]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma right_le (x x' : A Q) (y y' : A K) : dist y y' ≤ dist ((Wiring.pack x y)) ((Wiring.pack x' y')) := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, sq_pack]
  exact le_add_of_nonneg_left (sq_nonneg _)

def products : Set (A (Q × K)) := {x | ∃ (q : A Q) (k : A K), x = (Wiring.pack q k)}

lemma product (q : A Q) (k : A K) : (Wiring.pack q k) ∈ products := ⟨q,k,rfl⟩

lemma split_product (x : A (Q × K)) : splitState x ∈ products :=
  product ..

lemma closed_products : IsClosed (products : Set (A (Q × K))) := by
  let f (p : A Q × A K) := (Wiring.pack p.1 p.2)
  have eq : products = Set.range f := by
    ext x
    constructor
    · rintro ⟨q,k,rfl⟩; exact ⟨(q,k), rfl⟩
    · rintro ⟨p,rfl⟩; exact product ..
  have anti : AntilipschitzWith 1 f := by
    apply AntilipschitzWith.of_le_mul_dist
    intro p q
    rw [Prod.dist_eq, NNReal.coe_one, one_mul]
    exact max_le (left_le ..) (right_le ..)
  have lip : LipschitzWith 2 f := by
    refine LipschitzWith.of_dist_le_mul fun p q => (dist_pack_le ..).trans ?_
    rw [Prod.dist_eq, NNReal.coe_ofNat, two_mul]
    exact add_le_add (le_max_left ..) (le_max_right ..)
  rw [eq]
  exact anti.isClosed_range lip.uniformContinuous

lemma convex_products : Geoconvex (products : Set (A (Q × K))) := by
  rintro _ ⟨q,k,rfl⟩ _ ⟨r,l,rfl⟩ t
  rw [chord_pack q r k l]
  exact product ..

lemma projection (x : A (Q × K)) : Projects products x (splitState x) := by
  have ne : (products : Set (A (Q × K))).Nonempty :=
    ⟨_, split_product x⟩
  have h := convex_products.projects closed_products.isComplete ne x
  obtain ⟨q,k,he⟩ := h.mem
  have hex : ∃ p : A Q × A K, ∀ (r : A Q) (l : A K),
      dist x ((Wiring.pack p.1 p.2)) ≤ dist x ((Wiring.pack r l)) := by
    refine ⟨(q,k), fun r l => ?_⟩
    simpa [he] using h.dist_le (product r l)
  have eq : splitState x = project products x := by
    apply h.unique (split_product x)
    unfold splitState splitQ splitK
    have hC : splitPair x = hex.choose := by
      unfold splitPair
      exact dite_eq_left hex
    rw [hC, he]
    exact hex.choose_spec q k
  rwa [eq]

lemma split_map {R L : Type} (f : A (Q × K) → A (R × L)) (hf : Isometry f)
    (ff : Set.MapsTo f products products) (fb : Set.SurjOn f products products)
    (x : A (Q × K)) :
    splitState (f x) = f (splitState x) := by
  symm
  apply (projection (f x)).unique (ff (split_product x))
  obtain ⟨y,hy,he⟩ := fb (split_product (f x))
  rw [← he, hf.dist_eq, hf.dist_eq]
  exact (projection x).dist_le hy

lemma tendsto_flip (x : A (Q × K)) :
    Tendsto (fun n => A.flipPair n x) atTop (𝓝 x) ↔ x ∈ products :=
  A.tendsto_flipPair_iff x

end

lemma ok_split_proj {A : StateSpace} {Q K : Type} (x : A (Q × K)) (q : A Q) (k : A K) :
    dist x (splitState x) ^ 2 + dist (splitState x) ((Wiring.pack q k)) ^ 2 ≤ dist x ((Wiring.pack q k)) ^ 2 :=
  (projection x).sq_le (product q k)

lemma ok_dist_split {A : StateSpace} {Q K : Type} (x y : A (Q × K)) :
    dist (splitState x) (splitState y) ≤ dist x y :=
  (projection x).contract (projection y)

lemma ok_split_pack {A : StateSpace} {Q K : Type} (q : A Q) (k : A K) :
    splitState ((Wiring.pack q k)) = (Wiring.pack q k) :=
  ((projection _).unique (product q k) (by simp)).symm

lemma ok_split_run {A : StateSpace} {Q K R L : Type} (x : A (Q × K)) (e : Q ≃ R) (d : K ≃ L) :
    splitState (run (e.prodCongr d) x) = run (e.prodCongr d) (splitState x) := by
  apply split_map _ (isometry_run _)
  · rintro _ ⟨q,k,rfl⟩
    rw [run_prod]
    exact product ..
  · rintro _ ⟨r,l,rfl⟩
    exact ⟨_, product (run e.symm r) (run d.symm l), by rw [run_prod, undo', undo']⟩

lemma swap_run {A : StateSpace} {X Y : Type} (x : A X) (y : A Y) :
    run (prodComm ..) ((Wiring.pack x y)) = (Wiring.pack y x) := run_swap x y

lemma ok_split_swap {A : StateSpace} {Q K : Type} (x : A (Q × K)) :
    splitState (run (Equiv.prodComm ..) x) = run (Equiv.prodComm ..) (splitState x) := by
  apply split_map _ (isometry_run _)
  · rintro _ ⟨q,k,rfl⟩
    rw [swap_run]
    exact product ..
  · rintro _ ⟨k,q,rfl⟩
    exact ⟨_, product q k, swap_run ..⟩

lemma shift_products {A : StateSpace} {Q K : Type} (s : ℝ) :
    Set.MapsTo (fun x : A (Q × K) => A.shift x s) products products := by
  rintro _ ⟨q,k,rfl⟩
  dsimp only
  rw [A.shift_pack q k]
  exact product ..

lemma ok_split_shift {A : StateSpace} {Q K : Type} (x : A (Q × K)) (t : ℝ) :
    splitState (A.shift x t) = A.shift (splitState x) t := by
  refine split_map _ (A.isometry_shift t) (shift_products t) ?_ x
  intro y hy
  exact ⟨_, shift_products (-t) hy, by simp⟩

lemma ok_split_length {A : StateSpace} {Q K : Type} (x : A (Q × K)) :
    A.length (splitState x) = A.length x := by
  have ht (t : ℝ) := (projection x).sq_le (shift_products t (split_product x))
  simp only [dist_comm _ (A.shift _ _), dist_shift_sq, dist_self] at ht
  rw [dist_comm x (splitState x)] at ht
  linarith [ht 1, ht (-1)]

lemma ok_split_preserves {A : StateSpace} {Q K : Type}
    {s : Set (A (Q × K))} (hc : IsClosed s) (hg : Geoconvex s)
    (hf : ∀ n, Set.MapsTo (A.flipPair n) s s) :
    Set.MapsTo splitState s s := by
  intro x hx
  let p := splitState x
  let q := project s p
  have hq : Projects s p q := hg.projects hc.isComplete ⟨_, hx⟩ p
  have plim := (tendsto_flip p).mpr (split_product x)
  have qprod : q ∈ products := by
    apply (tendsto_flip q).mp
    have bd (n : ℕ) :
        dist (A.flipPair n q) q ≤
        √((dist (A.flipPair n p) p + dist p q)^2 - dist p q ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      have h := hq.sq_le (hf n hq.mem)
      rw [dist_comm _ q]
      refine (le_sub_iff_add_le'.mpr (h.trans (pow_le_pow_left₀ dist_nonneg ?_ 2)))
      rw [dist_comm (A.flipPair n p), ← (A.isometry_flipPair n).dist_eq p q]
      exact dist_triangle ..
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero (fun _ => dist_nonneg) bd
    have last := ((((plim.dist (tendsto_const_nhds (x := p))).add_const (dist p q)).pow 2).sub_const
      (dist p q ^ 2)).sqrt
    rw [dist_self, zero_add, sub_self, Real.sqrt_zero] at last
    exact last
  have h₁ : dist x p ^ 2 + dist p q ^ 2 ≤ dist x q ^ 2 :=
    (projection x).sq_le qprod
  have h₂ := hq.sq_le hx
  rw [dist_comm _ x, dist_comm _ x] at h₂
  have he : p = q := by
    rw [← dist_eq_zero, ← sq_eq_zero_iff]
    linarith [sq_nonneg (dist p q)]
  change p ∈ s
  exact he.symm ▸ hq.mem

/-! ## Projection of products -/

section

variable {A : StateSpace} {Q K R L : Type}

lemma cross_products (x : A (Q × K)) (y : A (R × L)) :
    run (prodProdProdComm ..) ((Wiring.pack x y)) ∈ products ↔ x ∈ products ∧ y ∈ products := by
  constructor
  · rw [← tendsto_flip, ← tendsto_flip, ← tendsto_flip]
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [A.flipPair_pack, dist_run]
    intro h
    constructor
    · rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) ?_ h
      exact fun _ => left_le ..
    · rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) ?_ h
      exact fun _ => right_le ..
  · rintro ⟨⟨q,k,rfl⟩,⟨r,l,rfl⟩⟩
    rw [shuffle]
    exact product ..

lemma split_is_cross (x : A (Q × K)) (y : A (R × L)) :
    let d := prodProdProdComm Q K R L
    ∃ x' y', splitState (run d ((Wiring.pack x y))) = run d ((Wiring.pack x' y')) := by
  intro d
  let s : Set (A _) := (run d.symm) ⁻¹' products
  have inc (p : A (Q × K)) (q : A (R × L)) : run d ((Wiring.pack p q)) ∈ s := by
    change run d.symm _ ∈ products
    rw [undo]
    exact product ..
  have out (z : A _) (hz : z ∈ s) : ∃ p q, z = run d ((Wiring.pack p q)) := by
    obtain ⟨p,q,h⟩ := hz
    exact ⟨p,q,by rw [← h, undo']⟩
  have closed : IsClosed s := closed_products.preimage (continuous_run _)
  have convex : Geoconvex s := by
    intro z hz w hw t
    change run d.symm (chord z w t) ∈ products
    rw [run_chord]
    exact convex_products hz hw t
  have flips n : Set.MapsTo (A.flipPair n) s s := by
    intro z hz
    obtain ⟨p,q,rfl⟩ := out z hz
    rw [A.flipPair_pack]
    exact inc ..
  exact out _ (ok_split_preserves closed convex flips (inc x y))

end

lemma ok_split_tensor {A : StateSpace} {Q K R L : Type} (x : A (Q × K)) (y : A (R × L)) :
    splitState (run (Equiv.prodProdProdComm ..) ((Wiring.pack x y))) =
    run (Equiv.prodProdProdComm ..) ((Wiring.pack (splitState x) (splitState y))) := by
  symm
  apply (projection _).unique
  · rw [cross_products]
    exact ⟨split_product x, split_product y⟩
  · obtain ⟨x',y',h⟩ := split_is_cross x y
    have hp := split_product (run (prodProdProdComm ..) ((Wiring.pack x y)))
    rw [h, cross_products] at hp
    rw [h, dist_run, dist_run, ← sq_le_sq₀ dist_nonneg dist_nonneg, sq_pack, sq_pack]
    exact add_le_add
      (pow_le_pow_left₀ dist_nonneg ((projection x).dist_le hp.1) 2)
      (pow_le_pow_left₀ dist_nonneg ((projection y).dist_le hp.2) 2)

theorem proveSplitLaw : SplitLaw where
  split_proj := @ok_split_proj
  dist_split := @ok_dist_split
  split_pack := @ok_split_pack
  split_length := @ok_split_length
  split_shift := @ok_split_shift
  split_run := @ok_split_run
  split_tensor := @ok_split_tensor
  split_swap := @ok_split_swap
  split_preserves := @ok_split_preserves

end OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Holomorphic
section

/-!
# Holomorphic families near the identity

Close the LocalBound node (§F3 of MH). On a disk of matrices close to
identity, factor by fixed-axis shears with holomorphic coefficients,
expand the coefficients in Taylor series, and implement each degree
with a shared controlled gate payment and free *constant* block
unitaries, using Entrywise. At degree n we can use its estimate with
a=n (disk parameter is exponentially small), so the bills are
summable geometrically, independently of the number of blocks.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Holomorphic

open Circuit ComplexGL Filter Topology Metric

abbrev Bit := Fin 2
abbrev D := closedBall (0:ℂ) 1
abbrev Hol (f : ℂ → ℂ) := DiffContOnCl ℂ f (ball 0 1)

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma det_block (g : Q → ComplexGL Bit) :
    (block g).val.det = ∏ q, (g q).val.det :=
  (Matrix.det_reindex_self (Equiv.prodComm ..)
    (Matrix.blockDiagonal (fun q => (g q).val))).trans (Matrix.det_blockDiagonal _)

variable [Alphabet Q] {A : StateSpace} {k C : ℝ} (T : MatrixAction A k C)
  {X : Type} [Alphabet X] {l u : ℝ} {x : A X}
  (hl : |l| ≤ 2) (hu : |u| ≤ 2) (hx : Switchable x l id)
  (δ : X → ℂ) (hδ : ∀ a, ‖δ a‖ ≤ Real.exp (-k))

section shear

variable {i j : Bit} (h : i ≠ j)

def charge (x : A X) (u : ℝ) (w : X → Q → ℂ) : ℝ :=
  T.bill x u (fun a => block (fun q => additive h (w a q)))

lemma charge_zero :
    charge T h x u (0 : X → Q → ℂ) = 0 := by
  simp [charge, show (fun _ : Q => (1 : ComplexGL Bit)) = 1 from rfl,
    show (fun _ : X => (1 : ComplexGL (Q × Bit))) = 1 from rfl]

lemma charge_add (f g : X → Q → ℂ) :
    charge T h x u (f + g) ≤ charge T h x u f + charge T h x u g := by
  unfold charge
  refine le_trans (le_of_eq ?_) (T.bill_mul ..)
  congr 1
  funext a
  rw [Pi.mul_apply, ← block.map_mul]
  congr 1
  funext q
  exact additive_add ..

include hl hu hx

lemma charge_cts : Continuous (charge (Q := Q) T h x u) := by
  have : Finite X := Alphabet.finite
  rw [← continuousOn_univ]
  apply T.bill_continuousOn _ _ (Entrywise.soft T hl hu hx)
  · intro a p r
    simp only [block_apply, additive_val, Matrix.transvection, Matrix.add_apply,
      Matrix.single, Matrix.of_apply]
    split_ifs <;> fun_prop
  · intro z _ a
    simp [det_block, Matrix.det_transvection_of_ne _ _ h]

lemma charge_series {F : X → Q → ℂ} {G : ℝ}
    (f : ℕ → X → Q → ℂ) (g : ℕ → ℝ)
    (hf : ∀ a q, HasSum (fun n => f n a q) (F a q)) (hg : HasSum g G)
    (hb : ∀ n, charge T h x u (f n) ≤ g n) :
    charge T h x u F ≤ G := by
  have he : Tendsto (fun n => ∑ j ∈ Finset.range n, f j) atTop (𝓝 F) := by
    refine tendsto_pi_nhds.mpr (fun a => tendsto_pi_nhds.mpr (fun q => ?_))
    simp only [Finset.sum_apply]
    exact (hf a q).tendsto_sum_nat
  apply le_of_tendsto_of_tendsto' ((charge_cts T hl hu hx h).continuousAt.tendsto.comp he)
    hg.tendsto_sum_nat
  intro n
  simp only [Function.comp_apply]
  induction n with
  | zero => simp [charge_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (charge_add ..).trans (add_le_add ih (hb n))

include hδ

lemma charge_bound (f : Q → ℂ → ℂ) (hf : ∀ q, Hol (f q))
    (hb : ∀ q z, z ∈ D → ‖f q z‖ ≤ 2) :
    charge T h x u (fun a q => f q (δ a)) ≤ diskBound C / 4 := by
  apply charge_series T hl hu hx h
    (fun n a q => tcoeff (f q) 0 n * δ a ^ n)
    (fun n => 64 * C * Real.exp (-(n:ℝ) / (2*C)))
  · intro a q
    have ha : δ a ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.mpr
      ((hδ a).trans_lt (Real.exp_lt_one_iff.mpr (by linarith [T.one_le_k])))
    simpa [tcoeff, mul_comm] using hasSum_tcoeff_shift (hf q).1 ha 0
  · have hc : 0 < C := zero_lt_one.trans_le T.one_le_C
    have hlt : Real.exp (-1/(2*C)) < 1 := Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (by norm_num) (by positivity))
    convert! (hasSum_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left (64 * C) using 1
    · ext n
      rw [← Real.exp_nat_mul]
      ring_nf
    · unfold diskBound
      ring
  · intro n
    apply Entrywise.block_bill T hl hu hx (Nat.cast_nonneg n) h
    · intro a
      rw [neg_mul, ← mul_neg, Real.exp_nat_mul, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hδ a) n
    · intro q
      simpa using norm_tcoeff_le zero_lt_one (hf q)
        (fun z hz => hb q z (sphere_subset_closedBall hz)) n

end shear

/-- Four shear chart obtained by fixing an upper shift on the right. -/
def mid (M : Matrix Bit Bit ℂ) := M 0 0 + M 0 1
def west (M : Matrix Bit Bit ℂ) := (M 1 0 + (M 1 1 - 1)) / mid M
def east (M : Matrix Bit Bit ℂ) := (M 0 0 - 1) / mid M

lemma up : (0:Bit) ≠ 1 := by decide
lemma down : (1:Bit) ≠ 0 := by decide

lemma factor (g : ComplexGL Bit) (hd : g.val.det = 1) (hn : mid g.val ≠ 0) :
    g = additive down (west g.val) * additive up (mid g.val) *
      additive down (east g.val) * additive up (-1) := by
  rw [additive_neg, eq_mul_inv_iff_mul_eq]
  rw [Matrix.det_fin_two] at hd
  ext i j
  unfold west east mid
  unfold mid at hn
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring_nf
  linear_combination -hd

lemma estimates (M : Matrix Bit Bit ℂ) (h : ∀ i j, ‖(M - 1) i j‖ ≤ 1/10) :
    mid M ≠ 0 ∧ ‖west M‖ ≤ 2 ∧ ‖mid M‖ ≤ 2 ∧ ‖east M‖ ≤ 2 := by
  have h00 : ‖M 0 0 - 1‖ ≤ 1/10 := by simpa using h 0 0
  have h11 : ‖M 1 1 - 1‖ ≤ 1/10 := by simpa using h 1 1
  have h01 : ‖M 0 1‖ ≤ 1/10 := by simpa using h 0 1
  have h10 : ‖M 1 0‖ ≤ 1/10 := by simpa using h 1 0
  have he : ‖mid M - 1‖ ≤ 1/10 + 1/10 := by
    rw [mid, add_sub_right_comm]
    exact (norm_add_le ..).trans (add_le_add h00 h01)
  have hm := (abs_norm_sub_norm_le ..).trans he
  rw [norm_one, abs_le] at hm
  have hp : 0 < ‖mid M‖ := by linarith
  rw [west, east, norm_div, norm_div, div_le_iff₀ hp, div_le_iff₀ hp]
  refine ⟨norm_pos_iff.mp hp, ?_, by linarith, by linarith⟩
  exact (norm_add_le ..).trans (by linarith)

lemma hol_mul {f g : ℂ → ℂ} (hf : Hol f) (hg : Hol g) : Hol (f*g) :=
  ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩

include hl hu hx hδ

theorem reel {g : ℂ → Q → ComplexGL Bit} (hg : HolomorphicDisk g)
    (hsmall : ∀ z ∈ D, ∀ q i j, ‖((g z q).val - 1) i j‖ ≤ 1/10) :
    T.bill x u (fun a => block (g (δ a))) ≤ diskBound C := by
  have est (q z) (hz : z ∈ D) := estimates _ (hsmall z hz q)
  have holo (q i j) : Hol (fun z => (g z q).val i j) :=
    ⟨hg.differentiableOn q i j,
      (hg.continuousOn q i j).mono closure_ball_subset_closedBall⟩
  have hm (q) : Hol (fun z => mid (g z q).val) :=
    DiffContOnCl.add (holo q 0 0) (holo q 0 1)
  have hi (q) : Hol (fun z => (mid (g z q).val)⁻¹) :=
    DiffContOnCl.inv (hm q)
      (fun z hz => (est q z (closure_ball_subset_closedBall hz)).1)
  have hconst : Hol (fun _ => (1:ℂ)) := diffContOnCl_const
  have hw (q) : Hol (fun z => west (g z q).val) := by
    simp only [west, div_eq_mul_inv]
    exact hol_mul (DiffContOnCl.add (holo q 1 0)
      (DiffContOnCl.sub (holo q 1 1) hconst)) (hi q)
  have he (q) : Hol (fun z => east (g z q).val) := by
    simp only [east, div_eq_mul_inv]
    exact hol_mul (DiffContOnCl.sub (holo q 0 0) hconst) (hi q)
  have h1 := charge_bound T hl hu hx δ hδ down _ hw
    (fun q z hz => (est q z hz).2.1)
  have h2 := charge_bound T hl hu hx δ hδ up _ hm
    (fun q z hz => (est q z hz).2.2.1)
  have h3 := charge_bound T hl hu hx δ hδ down _ he
    (fun q z hz => (est q z hz).2.2.2)
  have h4 := charge_bound T hl hu hx δ hδ up
    (fun (_:Q) _ => -1) (fun _ => diffContOnCl_const)
    (by intros; norm_num)
  unfold charge at h1 h2 h3 h4
  have h12 := (T.bill_mul ..).trans (add_le_add h1 h2)
  have h123 := (T.bill_mul ..).trans (add_le_add h12 h3)
  have hall := (T.bill_mul ..).trans (add_le_add h123 h4)
  refine le_trans (le_of_eq ?_) (hall.trans_eq (by ring))
  congr 1
  funext a
  simp only [Pi.mul_apply, ← block.map_mul]
  congr 1
  funext q
  have ha : δ a ∈ D := mem_closedBall_zero_iff.mpr
    ((hδ a).trans (Real.exp_le_one_iff.mpr (by linarith [T.one_le_k])))
  exact factor _ (hg.det _ ha q) (est q _ ha).1

omit hl hu hx hδ

lemma shrink {k : ℝ} (hk : 1 ≤ k) {z : ℂ}
    (hz : ‖z‖ ≤ Real.exp (-4 * k)) :
    ‖(20:ℂ) * k * z‖ ≤ Real.exp (-k) := by
  have h0 : 0 ≤ k := by linarith
  norm_num [norm_mul, abs_of_nonneg h0]
  have h1 : 20 ≤ Real.exp 3 := by
    calc
      (20:ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := by gcongr; exact Real.exp_one_gt_d9.le
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : k ≤ Real.exp (3*k - 3) := by linarith [Real.add_one_le_exp (3*k - 3)]
  refine le_trans (mul_le_mul (mul_le_mul h1 h2 h0 (by positivity)) hz
    (by positivity) (by positivity)) ?_
  rw [← Real.exp_add, ← Real.exp_add]
  apply le_of_eq
  congr 1
  ring

include hl hu hx

theorem fee_tiny {w : Q → ℂ} (hw : ∀ q, ‖w q‖ ≤ 1)
    {z : X → ℂ} (hz : ∀ a, ‖z a‖ ≤ Real.exp (-4 * k)) :
    T.fee x u w z ≤ diskBound C := by
  let f (ζ : ℂ) (q : Q) (i : Bit) := pairFreq w (q,i) * ζ / 20
  let g (ζ : ℂ) (q : Q) := wave (f ζ q)
  have hd (q : Q) (i j : Bit) : Differentiable ℂ (fun ζ => (g ζ q).val i j) := by
    simp only [g, f, wave_val, Matrix.diagonal_apply]
    split <;> fun_prop
  have hg : HolomorphicDisk g := {
    continuousOn q i j := (hd q i j).continuous.continuousOn
    differentiableOn q i j := (hd q i j).differentiableOn
    det ζ _ q := by
      simp [g, f, Matrix.det_diagonal, Fin.prod_univ_two,
        pairFreq, ← Complex.exp_add, neg_div] }
  have hs : ∀ ζ ∈ D, ∀ q i j, ‖((g ζ q).val - 1) i j‖ ≤ 1/10 := by
    intro ζ hζ q i j
    have hf : ‖f ζ q i‖ ≤ 1/20 := by
      have hw' : ‖pairFreq w (q,i)‖ ≤ 1 := by
        unfold pairFreq; split; exact hw _; simpa using hw q
      have hζ' := mem_closedBall_zero_iff.mp hζ
      norm_num [f]
      grw [hw', hζ']
      norm_num
    simp only [g, wave_val, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply]
    split
    · exact (Complex.norm_exp_sub_one_le (hf.trans (by norm_num))).trans (by linarith)
    · norm_num
  have hb := reel T hl hu hx (fun a => 20 * k * z a)
    (fun a => shrink T.one_le_k (hz a)) hg hs
  unfold fee
  refine le_trans (le_of_eq ?_) hb
  congr 1
  funext a
  unfold g ticket
  rw [block_wave]
  congr 1
  funext ⟨q,i⟩
  simp only [Function.uncurry, f]
  ring

end OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Holomorphic

namespace OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.LocalBound

theorem of_estimates : LocalBound where
  soft T := fun hl hu _ hx => Entrywise.soft T hl hu hx
  tiny_reel T := fun hl hu _ hx _ hg hs _ hδ => Holomorphic.reel T hl hu hx _ hδ hg hs
  tiny_fee T := fun hl hu _ hx _ hw _ hz => Holomorphic.fee_tiny T hl hu hx hw hz

end OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.LocalBound

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Grading
section

/-!
# Metric and entropic laws for grading (§D6)
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof

open CAT Circuit Filter
open scoped unitInterval NNReal Topology

open Equiv

local instance fieldsch19671p0 : OAI.schProjectionType (@proveReading) := @proveReading
local instance fieldsch19671p1 : OAI.schProjectionType (@proveSplitLaw) := @proveSplitLaw

lemma ok_raise_pack {A : StateSpace} {Q K : Type} (q : A Q) (k : A K) (s : ℝ≥0) :
    raise s ((Wiring.pack q k)) = (Wiring.pack (A.shift q s) k) :=
  wave_fst s q k

section

variable {A : StateSpace} {Q K : Type}

lemma raise_wave (s : ℝ≥0) (x : A (Q × K)) : raise s x = wave Prod.fst s x := rfl

lemma raise_add (s t : ℝ≥0) (x : A (Q × K)) :
    raise (s+t) x = raise t (raise s x) := by
  have := A.alphabet x
  exact (A.readRay Prod.fst).flow_add s t x

lemma raise_contract (s : ℝ≥0) (x y : A (Q × K)) :
    dist (raise s x) (raise s y) ≤ dist x y := wave_contract Prod.fst s x y

lemma raise_continuous (s : ℝ≥0) : Continuous (raise s : A (Q × K) → _) :=
  (LipschitzWith.of_dist_le_mul (K := 1)
    (by simpa using raise_contract (A := A) (Q := Q) (K := K) s)).continuous

lemma raise_products (s : ℝ≥0) :
    Set.MapsTo (raise s : A (Q × K) → _) products products := by
  rintro _ ⟨q,k,rfl⟩
  rw [ok_raise_pack]
  exact product ..

lemma raise_isometry (s : ℝ≥0) {x y : A (Q × K)} (hx : x ∈ products) (hy : y ∈ products) :
    dist (raise s x) (raise s y) = dist x y := by
  obtain ⟨q,k,rfl⟩ := hx
  obtain ⟨r,l,rfl⟩ := hy
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [ok_raise_pack, ok_raise_pack, sq_pack, sq_pack, dist_shift_shift]

lemma step_product (s : ℝ≥0) (x : A (Q × K)) : gradeStep s x ∈ products := product ..

lemma raise_step (s : ℝ≥0) (x : A (Q × K)) :
    raise s (gradeStep s x) = splitState (raise s x) := by
  rw [gradeStep, ok_raise_pack, shift_shift, neg_add_cancel, shift_zero]
  rfl

lemma step_eq (s : ℝ≥0) (x : A (Q × K)) {p : A (Q × K)}
    (hp : p ∈ products) (h : raise s p = splitState (raise s x)) :
    gradeStep s x = p := by
  apply dist_eq_zero.mp
  rw [← raise_isometry s (step_product ..) hp, h, raise_step, dist_self]

def loss (s : ℝ≥0) (x : A (Q × K)) : ℝ :=
  dist (raise s x) (splitState (raise s x)) ^ 2

lemma step_sq {s t : ℝ≥0} (h : s ≤ t) (x : A (Q × K)) :
    loss t x + dist (gradeStep t x) (gradeStep s x) ^ 2 ≤ loss s x := by
  rw [← raise_isometry t (step_product ..) (step_product ..), raise_step]
  refine ((projection _).sq_le (raise_products t (step_product ..))).trans ?_
  obtain ⟨u,rfl⟩ := exists_add_of_le h
  rw [raise_add, raise_add, raise_step]
  exact pow_le_pow_left₀ dist_nonneg (raise_contract ..) 2

end

lemma ok_tendsto_grade {A : StateSpace} {Q K : Type} (x : A (Q × K)) :
    Tendsto (fun s => gradeStep s x) atTop (𝓝 (grade x)) := by
  have hc : CauchySeq (fun s => gradeStep s x) := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    let m := ⨅ s, loss s x
    obtain ⟨s,hs⟩ := exists_lt_of_ciInf_lt
      (show m < m + ε^2 from lt_add_of_pos_right m (by positivity))
    refine ⟨s, fun t ht => ?_⟩
    have hlo : m ≤ loss t x := by
      refine ciInf_le ⟨0, ?_⟩ t
      rintro _ ⟨_,rfl⟩
      exact sq_nonneg _
    apply (sq_lt_sq₀ dist_nonneg hε.le).mp
    linarith [step_sq ht x]
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete hc
  have e : grade x = p := hp.limUnder_eq
  rwa [e]

section

variable {A : StateSpace} {Q K : Type}

lemma grade_product (x : A (Q × K)) : grade x ∈ products :=
  closed_products.mem_of_tendsto (ok_tendsto_grade x) (Eventually.of_forall fun _ => step_product ..)

lemma grade_fixed (x : A (Q × K)) (hx : x ∈ products) : grade x = x := by
  refine tendsto_nhds_unique (ok_tendsto_grade x) (tendsto_const_nhds.congr' ?_)
  refine Eventually.of_forall fun s => Eq.symm (step_eq s x hx ?_)
  obtain ⟨q,k,h⟩ := raise_products s hx
  rw [h, split_pack]

lemma grade_contract (x y : A (Q × K)) : dist (grade x) (grade y) ≤ dist x y := by
  refine le_of_tendsto ((ok_tendsto_grade x).dist (ok_tendsto_grade y))
    (Eventually.of_forall fun s => ?_)
  rw [← raise_isometry s (step_product ..) (step_product ..), raise_step, raise_step]
  exact (dist_split ..).trans (raise_contract ..)

lemma grade_raise (x : A (Q × K)) (s : ℝ≥0) :
    grade (raise s x) = raise s (grade x) := by
  have ht : Tendsto (fun t => s + t) atTop atTop :=
    tendsto_atTop_mono (fun t => le_add_of_nonneg_left (by positivity)) tendsto_id
  refine tendsto_nhds_unique (ok_tendsto_grade _) (((raise_continuous s).continuousAt.tendsto.comp
    ((ok_tendsto_grade x).comp ht)).congr' ?_)
  refine Eventually.of_forall fun t => ?_
  change raise s (gradeStep (s+t) x) = _
  symm
  apply step_eq _ _ (raise_products _ (step_product ..))
  rw [← raise_add, raise_step, ← raise_add]

lemma grade_bus (x : A (Q × K)) (r : Ray (A (Q × K))) (h : ∀ t, r t ∈ products) :
    r.bus (grade x) ≤ r.bus x := by
  apply le_of_tendsto_of_tendsto' (r.tendsto_bus _) (r.tendsto_bus _)
  intro t
  apply mul_le_mul_of_nonneg_left _ r.speed_nonneg
  have := grade_contract x (r t)
  rw [grade_fixed _ (h t)] at this
  exact sub_le_sub_right this _

lemma grade_len (x : A (Q × K)) : A.length (grade x) = A.length x := by
  obtain ⟨_,_⟩ := alphabets x
  have h t : A.anchor (Q × K) t ∈ products := by
    rw [anchor_prod]
    exact product ..
  apply le_antisymm
  · rw [length_neg, length_neg]
    exact grade_bus x _ (fun t => h _)
  · rw [length_def, length_def, neg_le_neg_iff]
    exact grade_bus x _ (fun t => h _)

lemma grade_shift (x : A (Q × K)) (s : ℝ) :
    grade (A.shift x s) = A.shift (grade x) s := by
  have h := pow_le_pow_left₀ dist_nonneg (grade_contract x (A.shift x s)) 2
  rw [dist_comm x, dist_shift_sq, dist_self] at h
  symm
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  rw [dist_shift_sq, grade_len, grade_len, length_shift]
  linear_combination h

lemma grade_fst (x : A (Q × K)) : entropy (grade x) Prod.fst = entropy x Prod.fst := by
  obtain ⟨_,_⟩ := alphabets x
  let r := A.readRay (Prod.fst : Q × K → Q)
  apply le_antisymm
  · apply grade_bus
    intro t
    rw [ray_fst]
    exact product ..
  · apply compare (dist x (grade x) ^ 2)
    intro s
    have h := pow_le_pow_left₀ dist_nonneg (grade_contract (raise s x) (grade x)) 2
    rw [grade_raise, grade_fixed _ (grade_product x), dist_comm _ (grade x)] at h
    change dist (grade x) (r.flow s (grade x)) ^ 2 ≤ dist (r.flow s x) (grade x) ^ 2 at h
    rw [r.dist_flow] at h
    change 2 * s * r.bus x ≤ 2 * s * r.bus (grade x) + _
    linear_combination h + r.evi s x (grade x)

variable {R L : Type}

lemma grade_run (x : A (Q × K)) (e : Q ≃ R) (d : K ≃ L) :
    grade (run (prodCongr e d) x) = run (prodCongr e d) (grade x) := by
  refine tendsto_nhds_unique (ok_tendsto_grade _) (((continuous_run _).continuousAt.tendsto.comp
    (ok_tendsto_grade x)).congr' ?_)
  refine Eventually.of_forall fun s => ?_
  change run _ (gradeStep s x) = _
  have natural (y : A (Q × K)) :
      run (prodCongr e d) (raise s y) = raise s (run (prodCongr e d) y) :=
    run_wave s y e (fun _ => rfl)
  symm
  apply step_eq
  · rw [gradeStep, run_prod]
    exact product ..
  · rw [← natural, raise_step, ← natural, split_run]

lemma grade_tensor (x : A (Q × K)) (y : A (R × L)) :
    grade (run (prodProdProdComm ..) ((Wiring.pack x y))) =
      run (prodProdProdComm ..) ((Wiring.pack (grade x) (grade y))) := by
  refine tendsto_nhds_unique (ok_tendsto_grade _) (((continuous_run _).continuousAt.tendsto.comp
    (continuous_pack.continuousAt.tendsto.comp
      ((ok_tendsto_grade x).prodMk_nhds (ok_tendsto_grade y)))).congr' ?_)
  refine Eventually.of_forall fun s => ?_
  change run _ ((Wiring.pack (gradeStep s x) (gradeStep s y))) = _
  have nat (x : A (Q × K)) (y : A (R × L)) :
      run (prodProdProdComm ..) ((Wiring.pack (raise s x) (raise s y))) =
        raise s (run (prodProdProdComm ..) ((Wiring.pack x y))) := by
    rw [raise_wave, raise_wave, ← wave_prod, raise_wave]
    exact run_wave s _ (Equiv.refl _) (fun _ => rfl)
  symm
  apply step_eq
  · rw [cross_products]
    exact ⟨step_product .., step_product ..⟩
  · rw [← nat, raise_step, raise_step, ← nat, split_tensor]

lemma grade_read (x : A (Q × K)) (f : Q → R) (g : K → L) :
    entropy (grade x) (Prod.map f g) ≤ entropy x (Prod.map f g) := by
  obtain ⟨_,_⟩ := alphabets x
  rw [entropy_eq_bus, entropy_eq_bus]
  refine grade_bus x _ (fun t => ?_)
  rw [ray_prod, Ray.pack_apply]
  exact product ..

end

lemma ok_grade_pack {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x : A X) :
    grade (run e x) = (Wiring.pack (gradeQuotient e x) (gradeKernel e x)) := by
  change _ = splitState (grade (run e x))
  obtain ⟨q,k,h⟩ := grade_product (run e x)
  rw [h, split_pack]

lemma ok_grade_length {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x : A X) :
    A.length (gradeQuotient e x) + A.length (gradeKernel e x) = A.length x := by
  rw [← length_pack, ← ok_grade_pack, grade_len, length_run]

lemma ok_gradeQuotient_length {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x : A X) :
    A.length (gradeQuotient e x) = - entropy x (fun p => (e p).1) := by
  have h := grade_fst (run e x)
  rw [ok_grade_pack, total_left, entropy_run] at h
  rw [← h, neg_neg]

lemma contract_pair {A : StateSpace} {X Q K : Type}
    (e : X ≃ Q × K) (x y : A X) :
    dist ((Wiring.pack (gradeQuotient e x) (gradeKernel e x))) ((Wiring.pack (gradeQuotient e y) (gradeKernel e y))) ≤ dist x y := by
  rw [← ok_grade_pack, ← ok_grade_pack]
  simpa only [dist_run] using grade_contract (run e x) (run e y)

lemma ok_dist_grade {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x y : A X) :
    dist (gradeQuotient e x) (gradeQuotient e y) ^ 2 + dist (gradeKernel e x) (gradeKernel e y) ^ 2 ≤ dist x y ^ 2 := by
  rw [← sq_pack]
  exact pow_le_pow_left₀ dist_nonneg (contract_pair e x y) 2

lemma ok_dist_gradeQuotient {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x y : A X) :
    dist (gradeQuotient e x) (gradeQuotient e y) ≤ dist x y :=
  (left_le ..).trans (contract_pair e x y)

lemma ok_dist_gradeKernel {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x y : A X) :
    dist (gradeKernel e x) (gradeKernel e y) ≤ dist x y :=
  (right_le ..).trans (contract_pair e x y)

lemma grade_agrees {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x : A X) (q : A Q) (k : A K)
    (h : grade (run e x) = (Wiring.pack q k)) :
    gradeQuotient e x = q ∧ gradeKernel e x = k := by
  rwa [ok_grade_pack, pack_eq] at h

section
variable {A : StateSpace} {X Q K Y R L : Type}

lemma agrees_product (e : X ≃ Q × K) (x : A X) {q : A Q} {k : A K}
    (h : run e x = (Wiring.pack q k)) : gradeQuotient e x = q ∧ gradeKernel e x = k := by
  apply grade_agrees
  rw [h]
  exact grade_fixed _ (product ..)

lemma pair_shift (e : X ≃ Q × K) (x : A X) (s : ℝ) :
    gradeQuotient e (A.shift x s) = A.shift (gradeQuotient e x) s ∧
    gradeKernel e (A.shift x s) = A.shift (gradeKernel e x) s := by
  apply grade_agrees
  rw [A.run_shift, grade_shift, ok_grade_pack, shift_pack]

lemma pair_zip (e : X ≃ Q × K) (d : Y ≃ R × L) (x : A X) (y : A Y) :
    gradeQuotient (zipChart e d) ((Wiring.pack x y)) = (Wiring.pack (gradeQuotient e x) (gradeQuotient d y)) ∧
    gradeKernel (zipChart e d) ((Wiring.pack x y)) = (Wiring.pack (gradeKernel e x) (gradeKernel d y)) := by
  apply grade_agrees
  rw [zipChart, run_trans, run_prod, grade_tensor, ok_grade_pack, ok_grade_pack, shuffle]

lemma pair_run (e : X ≃ Q × K) (d : Y ≃ R × L)
    (f : X ≃ Y) (g : Q ≃ R) (h : K ≃ L)
    (H : ∀ q k, d (f (e.symm (q,k))) = (g q,h k)) (x : A X) :
    gradeQuotient d (run f x) = run g (gradeQuotient e x) ∧
    gradeKernel d (run f x) = run h (gradeKernel e x) := by
  apply grade_agrees
  have hs : f.trans d = e.trans (prodCongr g h) := by
    apply Equiv.ext
    intro p
    obtain ⟨⟨q,k⟩,rfl⟩ := e.symm.surjective p
    simp [H]
  rw [← run_trans, hs, run_trans, grade_run, ok_grade_pack, run_prod]

end

lemma ok_gradeQuotient_pack {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (q : A Q) (k : A K) :
    gradeQuotient e (run e.symm ((Wiring.pack q k))) = q :=
  (agrees_product e _ (undo' e ((Wiring.pack q k)))).1

lemma ok_gradeQuotient_allQ {A : StateSpace} {X : Type} (x : A X) :
    gradeQuotient (allQ X) x = x := by
  have h : run (allQ X) x = (Wiring.pack x vac) := by
    refine Checks.finished_state _ _ _ _ _ _ _ rfl (Checks.ev_par (run_id _) (run_id _)) ?_ (Checks.ev_inv (run_right _))
    exact Equiv.ext fun _ => rfl
  exact (agrees_product _ _ h).1

lemma ok_gradeQuotient_shift {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x : A X) (s : ℝ) :
    gradeQuotient e (A.shift x s) = A.shift (gradeQuotient e x) s :=
  (pair_shift e x s).1

lemma ok_gradeQuotient_zip {A : StateSpace} {X Q K Y R L : Type}
    (e : X ≃ Q × K) (d : Y ≃ R × L) (x : A X) (y : A Y) :
    gradeQuotient (zipChart e d) ((Wiring.pack x y)) = (Wiring.pack (gradeQuotient e x) (gradeQuotient d y)) :=
  (pair_zip e d x y).1

lemma ok_gradeQuotient_run {A : StateSpace} {X Q K Y R L : Type} (e : X ≃ Q × K) (d : Y ≃ R × L)
    (f : X ≃ Y) (g : Q ≃ R) (h : K ≃ L)
    (H : ∀ q k, d (f (e.symm (q,k))) = (g q,h k)) (x : A X) :
    gradeQuotient d (run f x) = run g (gradeQuotient e x) :=
  (pair_run e d f g h H x).1

lemma ok_gradeQuotient_anchor (A : StateSpace) {X Q K : Type} [Alphabet X] [Alphabet Q] (e : X ≃ Q × K) (s : ℝ) :
    gradeQuotient e (A.anchor X s) = A.anchor Q s := by
  have := (alphabets (run e (A.anchor X s))).2
  have h : run e (A.anchor X s) = (Wiring.pack (A.anchor Q s) (A.anchor K s)) := by
    rw [run_anchor, anchor_prod]
  exact (agrees_product _ _ h).1

lemma ok_gradeKernel_pack {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (q : A Q) (k : A K) :
    gradeKernel e (run e.symm ((Wiring.pack q k))) = k :=
  (agrees_product e _ (undo' e ((Wiring.pack q k)))).2

lemma ok_gradeKernel_allK {A : StateSpace} {X : Type} (x : A X) :
    gradeKernel (allK X) x = x := by
  have h : run (allK X) x = (Wiring.pack vac x) := by
    refine Checks.finished_state _ _ _ _ _ _ _ rfl (Checks.ev_par (run_id _) (run_id _)) ?_ (Checks.ev_inv (run_left _))
    exact Equiv.ext fun _ => rfl
  exact (agrees_product _ _ h).2

lemma ok_gradeKernel_shift {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x : A X) (s : ℝ) :
    gradeKernel e (A.shift x s) = A.shift (gradeKernel e x) s :=
  (pair_shift e x s).2

lemma ok_gradeKernel_zip {A : StateSpace} {X Q K Y R L : Type}
    (e : X ≃ Q × K) (d : Y ≃ R × L) (x : A X) (y : A Y) :
    gradeKernel (zipChart e d) ((Wiring.pack x y)) = (Wiring.pack (gradeKernel e x) (gradeKernel d y)) :=
  (pair_zip e d x y).2

lemma ok_gradeKernel_run {A : StateSpace} {X Q K Y R L : Type} (e : X ≃ Q × K) (d : Y ≃ R × L)
    (f : X ≃ Y) (g : Q ≃ R) (h : K ≃ L)
    (H : ∀ q k, d (f (e.symm (q,k))) = (g q,h k)) (x : A X) :
    gradeKernel d (run f x) = run h (gradeKernel e x) :=
  (pair_run e d f g h H x).2

lemma ok_gradeKernel_anchor (A : StateSpace) {X Q K : Type} [Alphabet X] [Alphabet K] (e : X ≃ Q × K) (s : ℝ) :
    gradeKernel e (A.anchor X s) = A.anchor K s := by
  have := (alphabets (run e (A.anchor X s))).1
  have h : run e (A.anchor X s) = (Wiring.pack (A.anchor Q s) (A.anchor K s)) := by
    rw [run_anchor, anchor_prod]
  exact (agrees_product _ _ h).2

lemma ok_entropy_grade {A : StateSpace} {X Q K R L : Type} (e : X ≃ Q × K) (x : A X) (f : Q → R) (g : K → L) :
    entropy (gradeQuotient e x) f + entropy (gradeKernel e x) g ≤
    entropy x (fun p => (f (e p).1, g (e p).2)) := by
  rw [← entropy_pack, ← ok_grade_pack]
  exact (grade_read (run e x) f g).trans_eq (entropy_run ..)

lemma ok_entropy_gradeQuotient {A : StateSpace} {X Q K R : Type} (e : X ≃ Q × K) (x : A X) (f : Q → R) :
    entropy (gradeQuotient e x) f ≤ entropy x (fun p => f (e p).1) := by
  have h := ok_entropy_grade e x f (fun _ => ())
  rw [entropy_const, add_zero] at h
  refine h.trans_eq (entropy_congr _ .fst ?_)
  exact fun _ _ hp => Prod.ext hp rfl

lemma ok_entropy_gradeKernel {A : StateSpace} {X Q K R : Type} (e : X ≃ Q × K) (x : A X) (f : K → R) :
    entropy (gradeKernel e x) f ≤ entropy x (fun p => f (e p).2) := by
  have h := ok_entropy_grade e x (fun _ => ()) f
  rw [entropy_const, zero_add] at h
  refine h.trans_eq (entropy_congr _ .snd ?_)
  exact fun _ _ hp => Prod.ext rfl hp

theorem proveGradeLaw : GradeLaw where
  tendsto_grade := @ok_tendsto_grade
  grade_pack := @ok_grade_pack
  grade_length := @ok_grade_length
  gradeQuotient_length := @ok_gradeQuotient_length
  dist_grade := @ok_dist_grade
  gradeQuotient_allQ := @ok_gradeQuotient_allQ
  gradeKernel_allK := @ok_gradeKernel_allK
  dist_gradeQuotient := @ok_dist_gradeQuotient
  gradeQuotient_shift := @ok_gradeQuotient_shift
  gradeQuotient_pack := @ok_gradeQuotient_pack
  gradeQuotient_anchor := @ok_gradeQuotient_anchor
  gradeQuotient_zip := @ok_gradeQuotient_zip
  dist_gradeKernel := @ok_dist_gradeKernel
  gradeKernel_shift := @ok_gradeKernel_shift
  gradeKernel_pack := @ok_gradeKernel_pack
  gradeKernel_anchor := @ok_gradeKernel_anchor
  gradeKernel_zip := @ok_gradeKernel_zip
  gradeQuotient_run := @ok_gradeQuotient_run
  gradeKernel_run := @ok_gradeKernel_run
  raise_pack := @ok_raise_pack
  entropy_grade := @ok_entropy_grade
  entropy_gradeQuotient := @ok_entropy_gradeQuotient
  entropy_gradeKernel := @ok_entropy_gradeKernel

end OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Flag
section

/-!
# Grading and triangular gates (§D)
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof

open CAT Circuit Filter
open scoped unitInterval NNReal Topology

open Equiv

local instance fieldsch19728p0 : OAI.schProjectionType (@proveReading) := @proveReading
local instance fieldsch19728p1 : OAI.schProjectionType (@proveDefectLaw) := @proveDefectLaw
local instance fieldsch19728p2 : OAI.schProjectionType (@proveControlLaw) := @proveControlLaw
local instance fieldsch19728p3 : OAI.schProjectionType (@proveSplitLaw) := @proveSplitLaw
local instance fieldsch19728p4 : OAI.schProjectionType (@proveGradeLaw) := @proveGradeLaw

/-!
When grading after two different gates whose discrepancy respects the first coordinate,
we can forget the discrepancy provided it is free after raising.
-/

section
variable {A : StateSpace} {X Q K Y R L T : Type}

lemma grade_eq_of_raise (x y : A (Q × K)) (s : ℝ≥0) (h : raise s x = raise s y) :
    grade x = grade y := by
  apply dist_eq_zero.mp
  rw [← raise_isometry s (grade_product x) (grade_product y), ← grade_raise, ← grade_raise, h, dist_self]

/-- Flow to a statistic makes the statistic hotter (for control purposes). -/
lemma send_wave [Alphabet T] {l : ℝ} {x : A X} (hx : Lower l x) (π : X → Q)
    (s : ℝ≥0) (g : Q → Perm T) :
    Free ((Wiring.pack (wave π s x) (A.anchor T (l+s)))) (byKey (g ∘ π)) := by
  have h := (free (hx (g ∘ π))).wave (Prod.map π id) s (byKey g) fun _ => rfl
  rwa [wave_prod, wave_id, shift_anchor] at h

def Responds (e : X ≃ Q × K) (d : Y ≃ R × L) (x : A X)
    (f : X ≃ Y) (g : Q ≃ R) (h : K ≃ L) : Prop :=
  gradeQuotient d (run f x) = run g (gradeQuotient e x) ∧ gradeKernel d (run f x) = run h (gradeKernel e x)

lemma correct [Alphabet T] [AddCommGroup T]
    (e : X ≃ Q × K) (d : Y ≃ R × L)
    (f : X ≃ Y) (g : Q ≃ R) (h : K ≃ L)
    {l u : ℝ} {x : A X} (hx : Lower l x) (lu : l ≤ u)
    (b : T → Perm X) (add : ∀ r t p, b (r+t) p = b r (b t p))
    (stable : ∀ t p, (e (b t p)).1 = (e p).1)
    (upper : Free ((Wiring.pack (A.anchor T u) x)) (byKey b))
    (α : Q → T)
    (k : ∀ q k, d (f (b (α q) (e.symm (q,k)))) = (g q, h k)) :
    Responds e d x f g h := by
  let π p := (e p).1
  let a := f.trans d
  let c := e.trans (prodCongr g h)
  let m := c.trans a.symm
  have am p : a (m p) = c p := a.apply_symm_apply _
  have m_eq p : m p = b (α (π p)) p := by
    obtain ⟨⟨q,r⟩,rfl⟩ := e.symm.surjective p
    apply a.injective
    rw [am]
    simp [π, c, a, k]
  have cp p : (c p).1 = g (π p) := rfl
  have ap p : (a p).1 = g (π p) := by
    obtain ⟨p,rfl⟩ := m.surjective p
    rw [am, cp, m_eq]
    exact congrArg g (stable _ _).symm
  let s : ℝ≥0 := ⟨u-l, sub_nonneg.mpr lu⟩
  have free_m : Free (wave π s x) m := by
    apply echo (A.anchor T u) (fun p => α (π p)) b _ _ add
      (fun t p => congrArg α (stable t p)) m_eq
    · have hs : l+s = u := add_sub_cancel l u
      have send := send_wave hx π s (fun q => Equiv.subRight (α q))
      rw [hs] at send
      exact send
    · rw [← wave_right]
      apply upper.wave _ _ (Equiv.refl Q) fun p => stable p.1 p.2
  have eq : grade (run a x) = grade (run c x) := by
    apply grade_eq_of_raise _ _ s
    have ac := run_target free_m.eq c a fun p => (am p).symm
    rw [run_wave _ _ _ cp, run_wave _ _ _ ap] at ac
    exact ac.symm
  rw [run_trans f d, run_trans e (prodCongr g h),
      grade_run, grade_pack e, run_prod] at eq
  exact grade_agrees _ _ _ _ eq

variable [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
  {e : X ≃ Q × K} (he : GoodChart e)

def slide (he : GoodChart e) (k : K) : Perm X :=
  Equiv.addRight (he.incl k)

lemma slide_add (r t : K) (p : X) :
    slide he (r+t) p = slide he r (slide he t p) := by
  simp [slide, add_assoc, add_comm (he.incl r)]

lemma slide_stable (t : K) (p : X) :
    (e (slide he t p)).1 = (e p).1 := by
  simp [slide, he.add]

lemma slide_symm (t : K) (q : Q) (k : K) :
    slide he t (e.symm (q,k)) = e.symm (q,k+t) :=
  he.add_symm q k t

lemma slide_upper [Alphabet K] {u : ℝ} {x : A X} (hx : Upper u x) :
    Free ((Wiring.pack (A.anchor K u) x)) (byKey (slide he)) := by
  apply (free (hx he.incl)).inv.same
  intro; rfl

include he in
lemma sections (d : Y ≃ R × L) (f : X ≃ Y) (g : Q ≃ R) (h : K ≃ L)
    (H : Triangular d e f.symm g.symm h.symm)
    {x : A X} {l u : ℝ} (hx : Caps l u x) :
    Responds e d x f g h := by
  obtain ⟨α,k⟩ := H
  have := (alphabets (run e x)).2
  apply correct e d f g h hx.lower hx.ordered (slide he)
    (slide_add he) (slide_stable he) (slide_upper he hx.upper)
    (fun q => α (g q))
  intro q r
  rw [slide_symm]
  apply d.symm.injective
  apply f.symm.injective
  apply e.injective
  simp [k]

end

lemma ok_gradeQuotient_section {A : StateSpace} {X Q K Y R L : Type}
    [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
    {e : X ≃ Q × K} (he : GoodChart e)
    (d : Y ≃ R × L) (f : X ≃ Y) (g : Q ≃ R) (h : K ≃ L)
    (H : Triangular d e f.symm g.symm h.symm)
    {x : A X} {l u : ℝ} (hx : Caps l u x) :
    gradeQuotient d (run f x) = run g (gradeQuotient e x) :=
  (sections he d f g h H hx).1

lemma ok_gradeKernel_section {A : StateSpace} {X Q K Y R L : Type}
    [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
    {e : X ≃ Q × K} (he : GoodChart e)
    (d : Y ≃ R × L) (f : X ≃ Y) (g : Q ≃ R) (h : K ≃ L)
    (H : Triangular d e f.symm g.symm h.symm)
    {x : A X} {l u : ℝ} (hx : Caps l u x) :
    gradeKernel d (run f x) = run h (gradeKernel e x) :=
  (sections he d f g h H hx).2

section

variable {A : StateSpace} {X Q K Y R L : Type}
  [AddCommGroup Y] [AddCommGroup R] [AddCommGroup L]

def Accepted (e : X ≃ Q × K) (d : Y ≃ R × L)
    (x : A X) (y : A Y) (f : X → Y) (g : Q → R) (h : K → L) : Prop :=
  Responds (zipChart e d) (zipChart e d) ((Wiring.pack x y)) (shear f) (shear g) (shear h)

variable {e : X ≃ Q × K} {d : Y ≃ R × L} {x : A X} {y : A Y}
  {f : X → Y} {g : Q → R} {h : K → L}

lemma accept_exact (k : ∀ q t r s,
    d (d.symm (r,s) - f (e.symm (q,t))) = (r - g q, s - h t)) :
    Accepted e d x y f g h := by
  apply pair_run
  intro qr ts
  simp [k]

lemma accept (hd : GoodChart d) (H : Triangular e d f g h)
    {l u : ℝ} (hx : Lower l x) (hy : Caps l u y) :
    Accepted e d x y f g h := by
  obtain ⟨a,k⟩ := H
  obtain ⟨c,sub⟩ := hd.sub
  have := (alphabets (run d y)).2
  let b (t : L) := (Equiv.refl X).prodCongr (slide hd t)
  let α (p : Q × R) := a p.1 - c p.2 (g p.1)
  refine correct _ _ _ _ _ (hx.pack hy.lower) hy.ordered b ?_ ?_ ?_ α ?_
  · intro r t p; exact Prod.ext rfl (slide_add hd r t p.2)
  · intro t p; simp [b, slide_stable]
  · apply ((slide_upper hd hy.upper).pad x).via
    · exact Checks.finished_state _ _ _ _ _ _ _ (Checks.ev_compile _ (Checks.ev_par (run_id _) (Checks.ev_par
        (run_id _) (run_id _)))) (Checks.ev_par (Checks.ev_par (run_id _) (run_id _)) (run_id _))
        (self_seq_inv_cancel _ _) (Checks.ev_seq (Checks.ev_par (run_id _) (run_swap _ _)) (Checks.ev_inv
        (run_assoc _ _ _)))
    · intro; rfl
  · rintro ⟨q,r⟩ ⟨t,s⟩
    have k' : f (e.symm (q,t)) = d.symm (g q, h t + a q) := by
      apply d.injective
      simp [k]
    simp [b, α, slide_symm, k', sub]
    abel

lemma Accepted.disp (H : Accepted e d x y f g h) :
    displacement g (gradeQuotient e x) (gradeQuotient d y) ^ 2 +
    displacement h (gradeKernel e x) (gradeKernel d y) ^ 2 ≤ displacement f x y ^ 2 := by
  have hh := dist_grade (zipChart e d) (run (shear f) ((Wiring.pack x y))) ((Wiring.pack x y))
  rw [H.1, H.2, gradeQuotient_zip, gradeKernel_zip] at hh
  exact hh

lemma Accepted.zero (H : Accepted e d x y f g h) (hz : Free ((Wiring.pack x y)) (shear f)) :
    Free ((Wiring.pack (gradeQuotient e x) (gradeQuotient d y))) (shear g) ∧
    Free ((Wiring.pack (gradeKernel e x) (gradeKernel d y))) (shear h) := by
  obtain ⟨q,k⟩ := H
  rw [hz.eq, gradeQuotient_zip] at q
  rw [hz.eq, gradeKernel_zip] at k
  exact ⟨q.symm, k.symm⟩

lemma Accepted.cost (H : Accepted e d x y f g h) :
    defect g (gradeQuotient e x) (gradeQuotient d y) +
    defect h (gradeKernel e x) (gradeKernel d y) ≤ defect f x y := by
  have hg := entropy_grade (zipChart e d) (run (shear f) ((Wiring.pack x y))) Prod.snd Prod.snd
  rw [H.1, H.2, gradeQuotient_zip, gradeKernel_zip, entropy_run, entropy_run, entropy_run] at hg
  unfold defect
  rw [add_add_add_comm, grade_length]
  refine add_le_add (hg.trans_eq ?_) le_rfl
  exact entropy_congr _ (fun _ _ hz => d.injective hz) (fun _ _ hz => congrArg d hz)

lemma accept_outQ (e : X ≃ Q × K) (x : A X) (y : A Y) (g : Q → Y) :
    Accepted e (allQ Y) x y (fun p => g (e p).1) g (fun _ => 0) := by
  apply accept_exact
  intros; simp

lemma accept_inK (hd : GoodChart d) (x : A X) (y : A Y) (h : X → L) :
    Accepted (allK X) d x y (fun p => d.symm (0,h p)) (fun _ => 0) h := by
  apply accept_exact
  intro _ t r s
  rw [allK_symm_apply, sub_zero, sub_eq_add_neg, ← hd.incl_apply, ← map_neg hd.incl,
    hd.incl_apply, hd.add_symm, d.apply_symm_apply, sub_eq_add_neg]

lemma accept_inQ (hd : GoodChart d) {l u : ℝ} (hx : Lower l x) (hy : Caps l u y)
    (f : X → Y) (g : X → R) (k : ∀ p, (d (f p)).1 = g p) :
    Accepted (allQ X) d x y f g (fun _ => 0) := by
  refine accept hd ⟨fun p => (d (f p)).2, fun p _ => ?_⟩ hx hy
  rw [allQ_symm_apply, zero_add]
  exact Prod.ext (k p) rfl

lemma accept_outK (e : X ≃ Q × K) {l u : ℝ} (hx : Lower l x) (hy : Caps l u y)
    (f : X → Y) (h : K → Y) (a : Q → Y) (k : ∀ q t, f (e.symm (q,t)) = h t + a q) :
    Accepted e (allK Y) x y f (fun _ => 0) h :=
  accept GoodChart.allK ⟨a, fun q t => Prod.ext rfl (k q t)⟩ hx hy

end

lemma ok_defect_grade {A : StateSpace} {X Q K Y R L : Type} [AddCommGroup Y] [AddCommGroup R] [AddCommGroup L]
    {e : X ≃ Q × K} {d : Y ≃ R × L}
    {f : X → Y} {g : Q → R} {h : K → L} (hd : GoodChart d)
    (H : Triangular e d f g h) {x : A X} {y : A Y}
    {l u : ℝ} (hx : Lower l x) (hy : Caps l u y) :
    defect g (gradeQuotient e x) (gradeQuotient d y) +
    defect h (gradeKernel e x) (gradeKernel d y) ≤ defect f x y :=
  (accept hd H hx hy).cost

lemma ok_displacement_grade {A : StateSpace} {X Q K Y R L : Type}
    [AddCommGroup Y] [AddCommGroup R] [AddCommGroup L]
    {e : X ≃ Q × K} {d : Y ≃ R × L}
    {f : X → Y} {g : Q → R} {h : K → L} (hd : GoodChart d)
    (H : Triangular e d f g h) {x : A X} {y : A Y}
    {l u : ℝ} (hx : Lower l x) (hy : Caps l u y) :
    displacement g (gradeQuotient e x) (gradeQuotient d y) ^ 2 +
    displacement h (gradeKernel e x) (gradeKernel d y) ^ 2 ≤ displacement f x y ^ 2 :=
  (accept hd H hx hy).disp

lemma ok_defect_gradeQuotient_out {A : StateSpace} {X Q K Y : Type} [AddCommGroup Y]
    (e : X ≃ Q × K) (x : A X) (y : A Y) (f : Q → Y) :
    defect f (gradeQuotient e x) y ≤ defect (fun p => f (e p).1) x y := by
  simpa only [defect_zero, add_zero, gradeQuotient_allQ] using (accept_outQ e x y f).cost

lemma ok_defect_gradeKernel_in {A : StateSpace} {X Q K Y : Type} [AddCommGroup Q] [AddCommGroup K] [AddCommGroup Y]
    {e : Y ≃ Q × K} (he : GoodChart e)
    (x : A X) (y : A Y) (f : X → K) :
    defect f x (gradeKernel e y) ≤ defect (fun p => e.symm (0, f p)) x y := by
  simpa only [defect_zero, zero_add, gradeKernel_allK] using (accept_inK he x y f).cost

lemma ok_defect_gradeQuotient_in {A : StateSpace} {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
    {e : X ≃ Q × K} (he : GoodChart e)
    {l u : ℝ} {x : A X} (hx : Caps l u x) :
    defect (fun p => (e p).1) x (gradeQuotient e x) ≤ D x x := by
  have H := (accept_inQ he hx.lower hx id (fun p => (e p).1) (fun _ => rfl)).cost
  rw [defect_zero, add_zero, gradeQuotient_allQ] at H
  exact H

lemma ok_defect_gradeKernel_out {A : StateSpace} {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
    {e : X ≃ Q × K} (he : GoodChart e)
    {l u : ℝ} {x : A X} (hx : Caps l u x) :
    defect (fun k => e.symm (0, k)) (gradeKernel e x) x ≤ D x x := by
  have H := (accept_outK e hx.lower hx id (fun k => e.symm (0,k)) (fun q => e.symm (q,0))
    (fun q k => (he.split q k).trans (add_comm ..))).cost
  rw [defect_zero, zero_add, gradeKernel_allK] at H
  exact H

/-! ## Caps and grading -/

lemma ok_Lower_gradeQuotient {A : StateSpace} {X Q K : Type} {l : ℝ} {x : A X} (hx : Lower l x) (e : X ≃ Q × K) :
    Lower l (gradeQuotient e x) := by
  have := (alphabets (run e x)).1
  let := groupFor Q
  rw [lower_iff]
  have H := ((accept_outQ e x (A.anchor Q l) id).zero (from_lower hx _)).1
  rw [gradeQuotient_allQ] at H
  exact H

section

variable {A : StateSpace} {X Q K : Type} [AddCommGroup K]

lemma lowerK_from [Alphabet K] (e : X ≃ Q × K) {l t : ℝ} {x : A X}
    (hx : Lower l x) (ht : l ≤ t)
    (f : X → K) (a : Q → K) (k : ∀ q r, f (e.symm (q,r)) = r + a q)
    (hf : Free ((Wiring.pack x (A.anchor K t))) (shear f)) :
    Lower t (gradeKernel e x) := by
  have H := ((accept_outK e hx (caps_anchor A ht le_rfl) f id a k).zero hf).2
  rw [gradeKernel_allK] at H
  rw [lower_iff]; exact H

variable [AddCommGroup X] [AddCommGroup Q]

lemma upperQ_from [Alphabet Q] {e : X ≃ Q × K} (he : GoodChart e) {l u t : ℝ} {x : A X}
    (hx : Caps l u x) (ht : l ≤ t)
    (f : Q → X) (k : ∀ q, (e (f q)).1 = q)
    (hf : Free ((Wiring.pack (A.anchor Q t) x)) (shear f)) :
    Upper t (gradeQuotient e x) := by
  have H := ((accept_inQ he (Lower.mono (lower_anchor A t) ht) hx f id k).zero hf).1
  rw [gradeQuotient_allQ] at H
  rw [upper_iff]; exact H

end

lemma ok_Lower_gradeKernel {A : StateSpace} {X Q K : Type} {l : ℝ} {x : A X} (hx : Lower l x) (e : X ≃ Q × K) :
    Lower l (gradeKernel e x) := by
  have := (alphabets (run e x)).2
  let := groupFor K
  apply lowerK_from e hx le_rfl (fun p => (e p).2) (fun _ => 0)
  · intros; simp
  · exact from_lower hx _

lemma ok_Caps_gradeQuotient {A : StateSpace} {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
    {l u : ℝ} {x : A X} (hx : Caps l u x)
    {e : X ≃ Q × K} (he : GoodChart e) :
    Caps l u (gradeQuotient e x) := by
  have := (alphabets (run e x)).1
  refine ⟨hx.ordered, ok_Lower_gradeQuotient hx.lower e, ?_⟩
  apply upperQ_from he hx hx.ordered (fun q => e.symm (q,0))
  · intro; simp
  · exact hx.upper _

lemma ok_Caps_gradeKernel {A : StateSpace} {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
    {l u : ℝ} {x : A X} (hx : Caps l u x)
    {e : X ≃ Q × K} (he : GoodChart e) :
    Caps l u (gradeKernel e x) := by
  refine ⟨hx.ordered, ok_Lower_gradeKernel hx.lower e, ?_⟩
  intro T _ f
  have H := ((accept_inK he (A.anchor T u) x f).zero (free (hx.upper _))).2
  rwa [gradeKernel_allK] at H

lemma ok_upper_gradeQuotient_mix {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X)
    {u : ℝ} {y : A Y} (hy : Upper u y) :
    Upper u (gradeQuotient (mixQuot f) ((Wiring.pack x y))) := by
  intro T _ g
  let a := A.anchor T u
  let b (t : T) := (Equiv.refl X).prodCongr (Equiv.subRight (g t))
  have hb : Free ((Wiring.pack a (Wiring.pack x y))) (byKey b) := by
    apply ((free (hy g)).pad x).via
    · change run _ ((Wiring.pack (A.anchor T u) (Wiring.pack x y))) = _
      exact Checks.finished_state _ _ _ _ _ _ _ rfl (Checks.ev_par (Checks.ev_par (run_id _) (run_id _))
          (run_id _)) rfl (Checks.ev_seq (Checks.ev_par (run_id _) (run_swap _ _)) (Checks.ev_inv (run_assoc _ _
          _)))
    · intro; rfl
  let c := zipChart (allQ T) (mixQuot f)
  have h : ∀ q k, c (byKey b (c.symm (q,k))) = (shear g q, Equiv.refl _ k) := by
    rintro ⟨t,r⟩ ⟨_,s⟩
    simp [c, b, ← add_sub_assoc]
  have H := gradeQuotient_run c c _ _ _ h ((Wiring.pack a (Wiring.pack x y)))
  unfold c at H
  rw [hb.eq, gradeQuotient_zip, gradeQuotient_allQ] at H
  exact H.symm

/-! ## Comparator -/

lemma ok_length_lowOut {A : StateSpace} {X : Type} [AddCommGroup X] (x y : A X) :
    A.length (lowOut x y) = A.length x - D x y := by
  have h := entropy_run (prodComm X X) ((Wiring.pack y x)) (fun p => p.1 - p.2)
  have swap : run (prodComm X X) ((Wiring.pack y x)) = (Wiring.pack x y) := run_swap y x
  rw [swap] at h
  rw [lowOut, gradeQuotient_length, D, defect, sub_add_eq_sub_sub_swap, sub_self, zero_sub]
  exact congrArg Neg.neg h

lemma ok_length_highOut {A : StateSpace} {X : Type} [AddCommGroup X] (x y : A X) :
    A.length (highOut x y) = A.length y + D x y := by
  have h := grade_length (diffChart X) ((Wiring.pack x y))
  rw [length_pack] at h
  change A.length (lowOut x y) + A.length (highOut x y) = _ at h
  rw [ok_length_lowOut] at h
  linarith

lemma common_caps {A : StateSpace} {X : Type} [AddCommGroup X]
    {l u l' u' : ℝ} {x y : A X} (hx : Caps l u x) (hy : Caps l' u' y) :
    Caps (min l l') (max u u') (show A (X × X) from Wiring.pack x y) :=
  (hx.mono (min_le_left ..) (le_max_left ..)).pack (hy.mono (min_le_right ..) (le_max_right ..))

lemma ok_Caps_lowOut {A : StateSpace} {X : Type} [AddCommGroup X] {l u l' u' : ℝ} {x y : A X}
    (hx : Caps l u x) (hy : Caps l' u' y) :
    Caps (min l l') (min u u') (lowOut x y) := by
  have := A.alphabet x
  have h := common_caps hx hy
  refine ⟨min_le_min hx.ordered hy.ordered, ok_Lower_gradeQuotient h.lower _, ?_⟩
  rcases min_choice u u' with h1|h2
  · rw [h1]
    apply upperQ_from GoodChart.diff h ((min_le_left ..).trans hx.ordered) (fun p => (p,0))
    · intro; simp
    · apply ((free (hx.upper id)).pad y).via
      · exact Checks.finished_state _ _ _ _ _ _ _ (Checks.ev_compile _ (Checks.ev_par (run_id _)
          (Checks.ev_par (run_id _) (run_id _)))) (Checks.ev_par (Checks.ev_par (run_id _) (run_id _)) (run_id
          _)) (self_seq_inv_cancel _ _) (Checks.ev_inv (run_assoc _ _ _))
      · intro p
        exact Prod.ext rfl (sub_zero _)

  · rw [h2]
    apply upperQ_from GoodChart.diff h ((min_le_right ..).trans hy.ordered) (fun p => (0,-p))
    · intro; simp
    · apply ((free (hy.upper (fun p : X => -p))).pad x).via
      · exact Checks.finished_state _ _ _ _ _ _ _ (Checks.ev_compile _ (Checks.ev_par (run_id _)
          (Checks.ev_par (run_id _) (run_id _)))) (Checks.ev_par (Checks.ev_par (run_id _) (run_id _)) (run_id
          _)) (self_seq_inv_cancel _ _) (Checks.ev_seq (Checks.ev_par (run_id _) (run_swap _ _)) (Checks.ev_inv
          (run_assoc _ _ _)))
      · intro p
        exact Prod.ext rfl (sub_zero _)


lemma ok_Caps_highOut {A : StateSpace} {X : Type} [AddCommGroup X] {l u l' u' : ℝ} {x y : A X}
    (hx : Caps l u x) (hy : Caps l' u' y) :
    Caps (max l l') (max u u') (highOut x y) := by
  have := A.alphabet x
  have h := common_caps hx hy
  refine ⟨max_le_max hx.ordered hy.ordered, ?_, (ok_Caps_gradeKernel h GoodChart.diff).upper⟩
  rcases max_choice l l' with h1|h2
  · rw [h1]
    apply lowerK_from (diffChart X) h.lower (min_le_left ..) Prod.fst id
    · intros; exact add_comm _ _
    · apply ((from_lower hx.lower id).pad y).via
      · exact Checks.finished_state _ _ _ _ _ _ _ (Checks.ev_compile _ (Checks.ev_par (Checks.ev_par (run_id
          _) (run_id _)) (run_id _))) (Checks.ev_par (Checks.ev_par (run_id _) (run_id _)) (run_id _))
          (self_seq_inv_cancel _ _) (Checks.ev_seq (Checks.ev_seq (run_assoc _ _ _) (Checks.ev_par (run_id _)
          (run_swap _ _))) (Checks.ev_inv (run_assoc _ _ _)))
      · intro; rfl
  · rw [h2]
    apply lowerK_from (diffChart X) h.lower (min_le_right ..) Prod.snd (fun _ => 0)
    · intros; simp
    · apply ((from_lower hy.lower id).pad x).via
      · exact Checks.finished_state _ _ _ _ _ _ _ (Checks.ev_compile _ (Checks.ev_par (Checks.ev_par (run_id
          _) (run_id _)) (run_id _))) (Checks.ev_par (Checks.ev_par (run_id _) (run_id _)) (run_id _))
          (self_seq_inv_cancel _ _) (Checks.ev_seq (Checks.ev_seq (Checks.ev_seq (Checks.ev_par (run_swap _ _)
          (run_id _)) (run_assoc _ _ _)) (Checks.ev_par (run_id _) (run_swap _ _))) (Checks.ev_inv (run_assoc _
          _ _)))
      · intro; rfl

end OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Separation
section

/-!
# Quantitative splitting after raising
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof

open CAT Circuit Filter
open scoped unitInterval NNReal Topology

open Equiv

local instance fieldsch19789p0 : OAI.schProjectionType (@proveReading) := @proveReading
local instance fieldsch19789p1 : OAI.schProjectionType (@proveDefectLaw) := @proveDefectLaw
local instance fieldsch19789p2 : OAI.schProjectionType (@proveControlLaw) := @proveControlLaw
local instance fieldsch19789p3 : OAI.schProjectionType (@proveSplitLaw) := @proveSplitLaw
local instance fieldsch19789p4 : OAI.schProjectionType (@proveGradeLaw) := @proveGradeLaw

/-- Grading a keyed product state with an anchor.
The key becomes perfectly usable after flowing the first register. -/
lemma grade_key {A : StateSpace} {Q K : Type} [Alphabet K] {l : ℝ} {q : A Q}
    (hq : Lower l q) (g : Q → Perm K) (t : ℝ) :
    grade (run (byKey g) ((Wiring.pack q (A.anchor K t)))) = (Wiring.pack q (A.anchor K t)) := by
  let s := (t-l).toNNReal
  have hot : Lower t (A.shift q s) := by
    apply Lower.mono (hq.shift s)
    have : t-l ≤ s := by simp [s]
    linarith
  refine (grade_eq_of_raise _ ((Wiring.pack q (A.anchor K t))) s ?_).trans (grade_fixed _ ?_)
  · rw [raise_wave, ← run_wave _ _ (f := Prod.fst) (Equiv.refl Q) (fun _ => rfl),
      ← raise_wave, raise_pack]
    exact hot g
  · exact ⟨_,_,rfl⟩

lemma ok_dist_capUpper {A : StateSpace} {X Y : Type} [AddCommGroup Y] [Alphabet Y]
    (e : X ≃ Y) {l : ℝ} {x : A X} (hx : Lower l x) (t : ℝ) :
    dist (gradeQuotient (mixQuot e) ((Wiring.pack x (A.anchor Y t)))) (run e x) ≤
    displacement id (A.anchor Y t) (run e x) := by
  have := A.alphabet x
  let b := (Wiring.pack (A.anchor Y t) (run e x))
  let swap := (prodComm Y Y).trans (e.symm.prodCongr (Equiv.refl Y))
  have actual : run swap b = (Wiring.pack x (A.anchor Y t)) := by
    unfold b
    refine Checks.finished_state _ _ _ _ _ _ _ (Checks.ev_compile _ (Checks.ev_par (run_id _) rfl))
        (Checks.ev_par (run_id _) (run_id _)) ?_ (run_swap _ _)
    apply Equiv.ext; rintro ⟨a,b⟩
    change (e.symm (e b), a) = (b,a)
    rw [e.symm_apply_apply]
  let z := run swap (run (shear id) b)
  let g (q : Y) := e.trans ((Equiv.subLeft q).trans e.symm)
  have ideal : run (mixQuot e) z = run (byKey g) ((Wiring.pack (run e x) (A.anchor X t))) := by
    rw [← A.run_anchor e.symm]
    unfold z b
    refine Checks.finished_state _ _ _ _ _ _ _ (Checks.ev_compile _ (Checks.ev_compile _ (Checks.ev_compile
        _ (Checks.ev_par (run_id _) rfl)))) (Checks.ev_compile _ (Checks.ev_par rfl rfl)) ?_ (run_swap _ _)
    apply Equiv.ext; rintro ⟨a,b⟩
    change (e (e.symm (e b - a)) + a, e.symm (e b - a)) = (e b, e.symm (e b - e (e.symm a)))
    simp
  have agree : gradeQuotient (mixQuot e) z = run e x :=
    (grade_agrees _ _ _ _ ((congrArg grade ideal).trans (grade_key (hx.run e) g t))).1
  conv_lhs => arg 2; rw [← agree]
  refine (dist_gradeQuotient _ _ _).trans_eq ?_
  rw [dist_comm, ← actual]
  exact dist_run swap (run (shear id) b) b

lemma ok_dist_gradeQuotient_mix {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X]
    {l : ℝ} {x : A X} (hx : Lower l x) (t : ℝ) :
    dist (gradeQuotient (mixQuot id) ((Wiring.pack x (A.anchor X t)))) x ≤ displacement id (A.anchor X t) x := by
  have h := ok_dist_capUpper (Equiv.refl X) hx t
  rw [show run (Equiv.refl X) x = x from run_id x] at h
  exact h

/-! ## Pure kernel shear -/

section

variable {A : StateSpace} {X Q K : Type}
  [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K] {e : X ≃ Q × K}

lemma pure_cost (he : GoodChart e) {l u : ℝ} {x : A X} (hx : Caps l u x)
    (s : ℝ≥0) (hs : u-l ≤ s) :
    let π p := (e p).1
    let y := wave π s x
    toll ((Wiring.pack y y)) (shear (fun p => he.incl (e p).2)) ≤ displacement id x x := by
  intro π y
  have := A.alphabet x
  let f (q : Q) := e.symm (q,0)
  let g := shear (f ∘ π)
  have key : Free ((Wiring.pack y x)) g := by
    apply relay (A.anchor X (l+s))
    · exact send_wave hx.lower π s (fun q => Equiv.subRight (f q))
    · exact Upper.mono hx.upper (by linarith : u ≤ l + s) id
  let k := shear (fun p => he.incl (e p).2)
  have k_eq : k = g.symm.trans (shear id) := by
    apply Equiv.ext
    rintro ⟨p,r⟩
    obtain ⟨⟨q,t⟩,rfl⟩ := e.symm.surjective p
    simp [k,g,π,f,he.incl_apply]
    rw [he.split q t]
    abel
  calc
    toll ((Wiring.pack y y)) k ≤ toll ((Wiring.pack y x)) k := by
      rw [show (Wiring.pack y y) = wave (fun p => π p.2) s ((Wiring.pack y x)) from (wave_right π s x y).symm]
      apply toll_wave _ _ _ _ (Equiv.refl Q)
      intro p
      change he.proj (p.2 - he.incl (e p.1).2) = he.proj p.2
      rw [map_sub]; simp [he.incl_apply, he.proj_apply]
    _ = toll ((Wiring.pack y x)) (shear id) := by rw [k_eq, toll, run_trans, key.inv.eq]; rfl
    _ ≤ toll ((Wiring.pack x x)) (shear id) := by
      unfold y
      rw [← wave_left]
      exact toll_wave _ _ _ _ (Equiv.refl Q) (fun _ => rfl)

end

section

variable {A : StateSpace} {Q K : Type} [AddCommGroup K]

def wash (Q K : Type) [AddCommGroup K] : Perm ((Q × K) × (Q × K)) :=
  byKey (fun p => (Equiv.refl Q).prodCongr (Equiv.subRight p.2))

lemma weave_wash (x y : A (Q × K)) :
    run (weave (wash Q K)) ((Wiring.pack x y)) =
     run ((Equiv.refl (Q × K)).prodCongr (prodComm K Q))
      (run (prodProdProdComm ..)
        ((Wiring.pack (run ((Equiv.refl Q).prodCongr (Equiv.neg K)) x) (run (prodComm Q K) y)))) := by
  refine Checks.finished_state _ _ _ _ _ _ _ rfl (Checks.ev_compile _ (Checks.ev_compile _ (Checks.ev_par rfl rfl))) ?_ (run_id _)
  apply Equiv.ext
  rintro ⟨⟨_,_⟩,_,_⟩
  simp [weave, wash] <;> rfl

lemma weave_splits (x y : A (Q × K)) :
    ∃ p ∈ products, ∃ v : A (Q × K),
      splitState (run (weave (wash Q K)) ((Wiring.pack x y))) = (Wiring.pack p v) := by
  rw [weave_wash, split_run, split_tensor]
  unfold splitState
  rw [shuffle, run_prod]
  exact ⟨_, ⟨_,_, run_id _⟩, _, rfl⟩

lemma wash_bound (x : A (Q × K)) :
    dist x (grade x) ≤ 6 * toll ((Wiring.pack x x)) (wash Q K) := by
  let d := toll ((Wiring.pack x x)) (wash Q K)
  obtain ⟨p,hp,v,h⟩ := weave_splits x x
  have hxp : dist x p ≤ 3*d := calc
    _ ≤ dist ((Wiring.pack x x)) ((Wiring.pack p v)) := by
      refine le_of_sq_le_sq ?_ dist_nonneg
      rw [sq_pack]
      exact le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ toll ((Wiring.pack x x)) (weave (wash Q K)) := by
      have hs := dist_split (run (weave (wash Q K)) ((Wiring.pack x x))) ((Wiring.pack x x))
      rw [h, split_pack, dist_comm] at hs
      exact hs
    _ ≤ 2*d + d := toll_weave _ _ _
    _ = _ := by ring
  have c := grade_contract x p
  rw [grade_fixed p hp] at c
  change _ ≤ 6*d
  linarith [dist_triangle_right x (grade x) p]

end

lemma ok_separation {A : StateSpace} {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
    {l u : ℝ} {e : X ≃ Q × K} (he : GoodChart e)
    {x : A X} (hx : Caps l u x) {s : ℝ≥0} (hs : u-l ≤ s) :
    dist (raise s (run e x)) ((Wiring.pack (A.shift (gradeQuotient e x) s) (gradeKernel e x))) ≤ 6 * displacement id x x := by
  rw [← raise_pack, ← grade_pack, ← grade_raise]
  refine (wash_bound _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  let y := wave (fun p => (e p).1) s x
  have eq : raise s (run e x) = run e y :=
    (run_wave s x (g := Prod.fst) (e := e) (f := fun p => (e p).1) (Equiv.refl Q) (fun _ => rfl)).symm
  rw [eq]
  refine Eq.trans_le ?_ (pure_cost he hx s hs)
  symm
  apply toll_via (run_prod e e y y)
  rintro ⟨p,r⟩
  obtain ⟨⟨q,k⟩,rfl⟩ := e.symm.surjective r
  change (e p, e (e.symm (q,k) - he.incl (e p).2)) =
    (e p, ( (e (e.symm (q,k))).1, (e (e.symm (q,k))).2 - (e p).2))
  simp [sub_eq_add_neg]
  rw [← map_neg, he.incl_apply, he.add_symm, e.apply_symm_apply]

theorem proveFlagLaw : FlagLaw where
  defect_grade := @ok_defect_grade
  displacement_grade := @ok_displacement_grade
  Lower_gradeQuotient := @ok_Lower_gradeQuotient
  Lower_gradeKernel := @ok_Lower_gradeKernel
  upper_gradeQuotient_mix := @ok_upper_gradeQuotient_mix
  Caps_gradeQuotient := @ok_Caps_gradeQuotient
  gradeQuotient_section := @ok_gradeQuotient_section
  Caps_gradeKernel := @ok_Caps_gradeKernel
  gradeKernel_section := @ok_gradeKernel_section
  length_lowOut := @ok_length_lowOut
  length_highOut := @ok_length_highOut
  Caps_lowOut := @ok_Caps_lowOut
  Caps_highOut := @ok_Caps_highOut
  dist_gradeQuotient_mix := @ok_dist_gradeQuotient_mix
  separation := @ok_separation
  defect_gradeQuotient_out := @ok_defect_gradeQuotient_out
  defect_gradeKernel_in := @ok_defect_gradeKernel_in
  defect_gradeQuotient_in := @ok_defect_gradeQuotient_in
  defect_gradeKernel_out := @ok_defect_gradeKernel_out
  dist_capUpper := @ok_dist_capUpper

/-- Wire calculus on any StateSpace. -/
theorem proveCalculus : Facts :=
  @Facts.mk proveReading proveDefectLaw proveControlLaw proveSplitLaw proveGradeLaw proveFlagLaw

end OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof

end
end
end
