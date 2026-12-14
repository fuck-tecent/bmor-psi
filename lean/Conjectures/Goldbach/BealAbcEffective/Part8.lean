import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
import Conjectures.Goldbach.BealAbcEffective.Part0
import Conjectures.Goldbach.BealAbcEffective.Part3

-- Adapted for version 4.36 from OpenAI/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Apache License 2.0. Modules combined and local abbreviations expanded.

-- OAI.NumberTheory.ABC.Effective.Statement
section


section

namespace OAI.NumberTheory.ABC.Effective

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
noncomputable def eta (δ : ℝ) : ℝ := δ / (1 + 2 * δ)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
noncomputable def wittLength (η : ℝ) : ℕ := 2 ^ ⌈64000 / η⌉₊

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
noncomputable def digitCount (η : ℝ) : ℕ := 2 ^ ((wittLength η) ^ 50)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
noncomputable def heightThreshold (η : ℝ) : ℕ := 2 ^ ((digitCount η) ^ 3)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
noncomputable def cutoff (δ : ℝ) : ℕ := 3 ^ heightThreshold (eta δ)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def LogRadicalBound : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (heightThreshold η : ℝ) ≤ Real.log c →
    (1 - η) * Real.log c < Real.log (radical (a * b * c))

abbrev RawTriple := ℕ × ℕ × ℕ

abbrev Admissible (t : RawTriple) : Prop :=
  0 < t.1 ∧ 0 < t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def cut (δ : ℝ) : Set RawTriple := {t | Admissible t ∧ t.2.2 < cutoff δ}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
noncomputable def ratio (δ : ℝ) (t : RawTriple) : ℝ :=
  (t.2.2 : ℝ) / (radical (t.1 * t.2.1 * t.2.2) : ℝ) ^ (1 + δ)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
noncomputable def optimum (δ : ℝ) : ℝ := sSup (ratio δ '' cut δ)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def multipliers (δ : ℝ) : Set ℝ :=
  {C | ∀ a b c : ℕ, Admissible (a, b, c) →
    (c : ℝ) ≤ C * (radical (a * b * c) : ℝ) ^ (1 + δ)}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def threshold (p q : ℕ) : ℕ :=
  let e := (64000 * (q + 2 * p) + p - 1) / p
  let s0 := 2 ^ e
  let k0 := 2 ^ (s0 ^ 50)
  let h0 := 2 ^ (k0 ^ 3)
  3 ^ h0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def candidates (n : ℕ) : List RawTriple :=
  let r := List.range n
  let ts := r.flatMap (fun a => r.map (fun b => (a, b, a + b)))
  ts.filter (fun t => decide (Admissible t ∧ t.2.2 < n))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def powerCode (p q : ℕ) (t : RawTriple) : ℕ × ℕ :=
  (t.2.2 ^ q, radical (t.1 * t.2.1 * t.2.2) ^ (p + q))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def compareLE (p q : ℕ) (t u : RawTriple) : Bool :=
  let x := powerCode p q t
  let y := powerCode p q u
  decide (x.1 * y.2 ≤ y.1 * x.2)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def winners (p q : ℕ) : List RawTriple :=
  let cs := candidates (threshold p q)
  cs.filter (fun t => cs.all (fun u => compareLE p q u t))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def maximumPower (p q : ℕ) : ℕ × ℕ :=
  powerCode p q ((winners p q).headD (1, 1, 2))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def dyadic (q : ℕ) (v : ℕ × ℕ) (n : ℕ) : ℕ :=
  Nat.nthRoot q (v.1 * (2 ^ n) ^ q / v.2)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
structure EffectiveBound : Prop where

  bound : ∀ δ : ℝ, 0 < δ → ∀ a b c : ℕ, 0 < a → 0 < b →
      a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ (cutoff δ : ℝ) * (radical (a * b * c) : ℝ) ^ (1 + δ)

  strict : ∀ δ : ℝ, 0 < δ → ∀ a b c : ℕ, Admissible (a, b, c) →
      cutoff δ ≤ c → ratio δ (a, b, c) < ratio δ (1, 1, 2)

  optimal : ∀ δ : ℝ, 0 < δ →
      (cut δ).Finite ∧ 0 < optimum δ ∧
      IsLeast (multipliers δ) (optimum δ) ∧
      IsGreatest (ratio δ '' cut δ) (optimum δ)

  inputs : ∀ δ : ℚ, 0 < δ →
      0 < δ.num.natAbs ∧ 0 < δ.den ∧
      (δ : ℝ) = (δ.num.natAbs : ℝ) / δ.den

  threshold_eq : ∀ p q : ℕ, 0 < p → 0 < q →
      threshold p q = cutoff ((p : ℝ) / q)

  comparison : ∀ p q : ℕ, 0 < p → 0 < q →
      let δ := (p : ℝ) / q
      ∀ t u : RawTriple, Admissible t → Admissible u →
        (compareLE p q t u = true ↔ ratio δ t ≤ ratio δ u)

  enumeration : ∀ p q : ℕ, 0 < p → 0 < q →
      let δ := (p : ℝ) / q
      winners p q ≠ [] ∧
      ∀ t, t ∈ winners p q ↔ Admissible t ∧ ratio δ t = optimum δ

  value : ∀ p q : ℕ, 0 < p → 0 < q →
      let δ := (p : ℝ) / q
      let v := maximumPower p q
      0 < v.2 ∧
      optimum δ ^ q = (v.1 : ℝ) / v.2 ∧
      optimum δ = ((v.1 : ℝ) / v.2) ^ ((q : ℝ)⁻¹) ∧
      ∀ n : ℕ, dyadic q v n = ⌊optimum δ * 2 ^ n⌋₊

  effective :
      Primrec₂ threshold ∧
      Primrec₂ winners ∧
      Primrec₂ maximumPower ∧
      Primrec (fun x : ℕ × (ℕ × ℕ) × ℕ => dyadic x.1 x.2.1 x.2.2)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def AllowedPair (t : ℕ × ℕ) : Prop :=
  0 < t.1 ∧ 0 < t.2 ∧ Nat.Coprime t.1 t.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
noncomputable def pairRatio (δ : ℝ) (t : ℕ × ℕ) : ℝ :=
  ratio δ (t.1, t.2, t.1 + t.2)

end OAI.NumberTheory.ABC.Effective
end
end

-- OAI.NumberTheory.ABC.Effective.Rational.Replacement
section


noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Rational

open ABC.Rational Probes MvPolynomial Real

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def IsLabel {σ : Type} {E : ℕ} (F : Form σ E) (y : σ → ℤ) : Prop :=
  (eval y (F.a 0) + eval y (F.a 1) = eval y (F.a 2)) ∧
    ∀ i, eval y (F.a i) ≠ 0

variable {M : ℕ} {P : Param}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma lift_pos [NeZero M] (x : ZMod M) :
    ∃ a : ℤ, 0 < a ∧ ‖a‖ ≤ M ∧ (a : ZMod M) = x := by
  refine ⟨(↑((x - 1).val + 1) : ℤ), by positivity, ?_, ?_⟩
  · rw [Int.norm_natCast]
    exact Nat.cast_le.mpr (ZMod.val_lt (x - 1))
  · rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val,
      sub_add_cancel]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma lift_sum [NeZero M] {A : Fin 3 → ℤ} {B : ℝ}
    (hsize : ∀ i, ‖A i‖ ≤ B)
    (hsum : (A 0 : ZMod M) + A 1 = A 2)
    (hcop : IsCoprime (A 0 : ZMod M) (A 1)) :
    ∃ u : Fin 3 → ℤ,
      u 0 * A 0 + u 1 * A 1 = u 2 * A 2 ∧
      (∀ i, (u i : ZMod M) = 1) ∧
      ∀ i, ‖u i‖ ≤ 5 * (M : ℝ) * B := by
  obtain ⟨a', b', hab⟩ := hcop
  obtain ⟨a, -, ha, ha'⟩ := lift_pos a'
  obtain ⟨b, -, hb, hb'⟩ := lift_pos b'
  let v : Fin 3 → ℤ := ![a, b, 0]
  have hv (i) : ‖v i‖ ≤ M := by
    fin_cases i
    · exact ha
    · exact hb
    · exact (norm_zero (E := ℤ)).trans_le (by positivity)
  refine ⟨fun i => (a * A 0 + b * A 1) - v i * (A 0 + A 1 - A 2), ?_, ?_, ?_⟩
  · simp only [show v 0 = a from rfl, show v 1 = b from rfl, show v 2 = 0 from rfl]
    ring
  · intro i
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, hsum, sub_self, mul_zero,
      sub_zero, ha', hb', hab]
  · intro i
    refine (norm_sub_le_of_le
      (norm_add_le_of_le (norm_mul_le_of_le ha (hsize _)) (norm_mul_le_of_le hb (hsize _)))
      (norm_mul_le_of_le (hv i) (norm_sub_le_of_le
        (norm_add_le_of_le (hsize _) (hsize _)) (hsize _)))).trans ?_
    exact le_of_eq (by ring)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private def coeffScale (u : Fin 3 → ℤ) : P.Axis → ℤ
  | none => 1
  | some (i, x, _) => if x.val = 0 then u i else 1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma coeffScale_cases (u : Fin 3 → ℤ) (j : P.Axis) :
    coeffScale u j = 1 ∨ ∃ i, coeffScale u j = u i := by
  rcases j with _ | ⟨i, x, j⟩
  · exact .inl rfl
  rw [coeffScale]
  split
  · exact .inr ⟨i, rfl⟩
  · exact .inl rfl

section
variable (c : P.Code)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma eval_g (y : P.Axis → ℤ) (i : Fin 3) (x : Fin P.E) :
    eval y ((digitForm c).g i x) =
      ∑ j, y (coord c i x j) * y none ^ j.val := by
  change eval y (Digits.poly none (coord c i x)) = _
  simp only [Digits.poly, map_sum, map_mul, map_pow, eval_X]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma scale_entry (y : P.Axis → ℤ) (u : Fin 3 → ℤ) (i : Fin 3) :
    eval (fun j => coeffScale u j * y j) ((digitForm c).a i) =
      u i * eval y ((digitForm c).a i) := by
  have aux (x : Fin P.E) :
      eval (fun j => coeffScale u j * y j) ((digitForm c).g i x) =
        (if x.val = 0 then u i else 1) * eval y ((digitForm c).g i x) := by
    simp only [eval_g, coord, coeffScale, one_mul, Finset.mul_sum, mul_assoc]
  simp only [Form.a, map_prod, map_pow, aux, mul_pow, Finset.prod_mul_distrib]
  refine congrArg (· * _) ?_
  let x₀ : Fin P.E := ⟨0, E_pos P⟩
  rw [Finset.prod_eq_single_of_mem x₀ (Finset.mem_univ _)]
  · rw [ite_eq_left (show x₀.val = 0 from rfl), show powIdx x₀ = 1 from rfl, pow_one]
  · intro x _ h
    rw [ite_eq_right (show x.val ≠ 0 from fun hx => h (Fin.ext hx)), one_pow]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma entry_positive {y : P.Axis → ℤ} (hy : ∀ j, 0 < y j) (i : Fin 3) :
    0 < eval y ((digitForm c).a i) := by
  simp only [Form.a, map_prod, map_pow, eval_g]
  refine Finset.prod_pos ?_
  intro x _
  exact pow_pos (Finset.sum_pos (fun _ _ => mul_pos (hy _) (pow_pos (hy _) _))
    ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩) _

open scoped Transcendence.MvPolynomialNorm in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma entry_bound {y : P.Axis → ℤ} {L : ℝ}
    (hL : 1 ≤ L) (hy : ∀ j, ‖y j‖ ≤ exp (L - 1)) (i : Fin 3) :
    ‖eval y ((digitForm c).a i)‖ ≤ exp ((P.k : ℝ) ^ 2 * L) := by
  have he : 1 ≤ exp (L - 1) := one_le_exp (sub_nonneg.mpr hL)
  have hg (x : Fin P.E) :
      ‖eval y ((digitForm c).g i x)‖ ≤ exp ((digitForm c).n i x * L) := by
    have :=
      mul_le_mul (norm_g c i x) (pow_le_pow_right₀ he ((digitForm c).deg i x))
        (by positivity) (by positivity)
    refine (norm_eval_le_pow he hy _).trans (this.trans ?_)
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    exact le_of_eq (by ring)
  have hk : (digitForm c).k i ≤ (P.k : ℝ) ^ 2 := by
    exact_mod_cast ((digitForm c).k_le i).trans ((Nat.le_add_right _ 3).trans (K_rough c))
  refine le_trans ?_ (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk (zero_le_one.trans hL)))
  simp only [Form.a, map_prod, map_pow, Form.k, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul,
    mul_assoc, exp_sum]
  refine (Finset.norm_prod_le ..).trans (Finset.prod_le_prod₀ (by intros; positivity) ?_)
  intro x _
  rw [exp_nat_mul]
  exact (norm_pow_le ..).trans (pow_le_pow_left₀ (by positivity) (hg x) _)

end

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma eval_mod {σ : Type} {y z : σ → ℤ} (P : MvPolynomial σ ℤ)
    (h : ∀ j, (y j : ZMod M) = z j) :
    (eval y P : ZMod M) = eval z P := by
  let φ := Int.castRingHom (ZMod M)
  change φ _ = φ _
  rw [eval₂_comp, eval₂_comp, show φ ∘ y = φ ∘ z from funext h]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma size_slack {k L : ℝ} (hk : 10 ≤ k) (hL : 1 ≤ L)
    (hM : M ≤ exp (L - 1)) :
    (5 * (M : ℝ) * exp (k ^ 2 * L)) * M ≤ exp (k ^ 3 * L) := by
  have hm : M ≤ exp L := hM.trans (exp_le_exp.mpr (by linarith))
  have h5 : 5 ≤ exp (4 * L) := by linarith only [add_one_le_exp (4 * L), hL]
  calc
    _ ≤ exp (4 * L) * exp L * exp (k ^ 2 * L) * exp L := by gcongr
    _ = exp ((k ^ 2 + 6) * L) := by
      rw [← exp_add, ← exp_add, ← exp_add]
      congr 1
      ring
    _ ≤ _ := by
      have : 1 ≤ k ^ 2 := one_le_pow₀ (by linarith only [hk])
      rw [pow_succ k 2]
      apply exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hL)
      linarith only [mul_le_mul_of_nonneg_left hk (sq_nonneg k), this]

variable {t : Triple}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma target_label (r : Record P t) : IsLabel (digitForm r.c) r.z := by
  constructor
  · rw [r.eval_entry, r.eval_entry, r.eval_entry, ← Nat.cast_add]
    exact congrArg Nat.cast t.add
  · intro i
    rw [r.eval_entry]
    exact_mod_cast (entry_pos t i).ne'

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma replace_label (r : Record P t) (hM : 1 < M) {L : ℝ}
    (hL : 1 ≤ L) (hsize : M ≤ exp (L - 1)) :
    ∃ y, IsLabel (digitForm r.c) y ∧
      (∀ j, (y j : ZMod M) = r.z j) ∧
      ∀ j, |(y j : ℝ)| ≤ exp ((P.k : ℝ) ^ 3 * L) := by
  let : Fact (1 < M) := ⟨hM⟩
  choose y ypos ysize ymod using fun j => lift_pos (r.z j : ZMod M)
  let A i := eval y ((digitForm r.c).a i)
  let B := exp ((P.k : ℝ) ^ 2 * L)
  have Asize (i) : ‖A i‖ ≤ B :=
    entry_bound r.c hL (fun j => (ysize j).trans hsize) i
  have Amod (i) : (A i : ZMod M) = t.val i := by
    unfold A
    rw [eval_mod _ ymod, r.eval_entry, Int.cast_natCast]
  have Asum : (A 0 : ZMod M) + A 1 = A 2 := by
    rw [Amod, Amod, Amod, ← Nat.cast_add]
    exact congrArg Nat.cast t.add
  have Acop : IsCoprime (A 0 : ZMod M) (A 1) := by
    rw [Amod, Amod]
    exact t.cop.cast
  obtain ⟨u, usum, umod, usize⟩ := lift_sum Asize Asum Acop
  refine ⟨fun j => coeffScale u j * y j, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [scale_entry, scale_entry, scale_entry]
    exact usum
  · intro i
    rw [scale_entry]
    have hu : u i ≠ 0 := by
      intro h
      exact one_ne_zero ((umod i).symm.trans (by rw [h, Int.cast_zero]))
    exact mul_ne_zero hu (entry_positive _ ypos i).ne'
  · intro j
    rcases coeffScale_cases u j with h | ⟨i, h⟩
    · simp only [h, one_mul, ymod]
    · simp only [h, Int.cast_mul, umod, one_mul, ymod]
  · intro j
    rw [← Int.norm_eq_abs]
    apply le_trans _ (size_slack (ten_le_k P) hL hsize)
    refine norm_mul_le_of_le ?_ (ysize j)
    rcases coeffScale_cases u j with h | ⟨i, h⟩
    · have : 0 ≤ L := zero_le_one.trans hL
      rw [h, norm_one]
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (Nat.one_le_cast.mpr hM.le))
        (one_le_exp (by positivity))
    · exact h ▸ usize i

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma probe_mod {σ : Type} {E : ℕ} {y z : σ → ℤ} (F : Form σ E)
    (h : ∀ j, (y j : ZMod M) = z j)
    (ε : ℝ) (T J : ℕ) (i : Fin 3) (r c) :
    (F.S ε T J y i r c : ZMod M) = F.S ε T J z i r c := by
  rw [Form.S_apply, Form.S_apply, coeff_translate, coeff_translate]
  split
  · exact eval_mod _ h
  · rfl

end OAI.NumberTheory.ABC.Effective.Rational
end
end

-- OAI.NumberTheory.ABC.Effective.Rational.Certificates
section


namespace OAI.NumberTheory.ABC.Effective.Rational

open ABC ABC.Rational ABC.Witt Filter MvPolynomial

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma eventual_nonzero {x : ℤ} (hx : x ≠ 0) :
    ∀ᶠ p : ℕ in atTop, (x : ZMod p) ≠ 0 := by
  filter_upwards [eventually_gt_atTop x.natAbs] with p hp h
  have := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  rw [Int.natAbs_natCast] at this
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hx) this)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma direction_ne {p s : ℕ} [Fact p.Prime] [NeZero s] (v : Fin 3 → ℤ)
    (h : v 0 + v 1 = v 2) (hne : ∀ i, (v i : ZMod p) ≠ 0) (i : Fin 3) :
    let c := fromDir (R := W p s (ZMod p)) i
    W.base (c 0 1) -
      W.base (v 0 : W p s (ZMod p)) / W.base (v 1 : W p s (ZMod p)) * W.base (c 1 1) ≠ 0 := by
  dsimp only
  rw [map_intCast, map_intCast]
  have h3 : (v 0 : ZMod p) / v 1 ≠ -1 := by
    intro he
    rw [div_eq_iff (hne 1), neg_one_mul] at he
    apply hne 2
    rw [← h, Int.cast_add, he, neg_add_cancel]
  fin_cases i <;> simp [fromDir, hne, sub_eq_zero, Ne.symm h3]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma certificates (line : Line.Nonvanishing) (P : Param)
    {σ ι : Type} [Fintype σ] [DecidableEq σ] [Finite ι]
    (F : Form σ P.E) (z : ι → σ → ℤ) (hz : ∀ i, IsLabel F (z i))
    (T : ℕ) (hT : P.s ^ 6 + 2 ≤ T) (haxis : Fintype.card σ ≤ T) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (target : ι),
      HasCert
        (fun i j => (z i j : W p P.s (ZMod p)))
        (fun i ℓ => (F.S P.eps T (P.J T) (z i) ℓ).map Int.cast)
        0 target ((P.s : ℝ) ^ 2 * (T * (p : ℝ) ^ (P.s - 1)))
        (P.rho * (T * (p : ℝ) ^ (P.s - 1))) := by
  have hs : 3 ≤ P.s := by
    exact_mod_cast ((by norm_num : (3 : ℝ) ≤ 10 ^ 10).trans P.s_lower)
  let : NeZero P.s := ⟨by omega⟩
  have hn := line P.epos P.ele P.sbig (by omega) hT
  let v i ℓ := eval (z i) (F.a ℓ)
  have hu : ∀ᶠ p : ℕ in atTop, ∀ i ℓ, (v i ℓ : ZMod p) ≠ 0 :=
    eventually_all.mpr fun i =>
      eventually_all.mpr fun ℓ => eventual_nonzero ((hz i).2 ℓ)
  filter_upwards [eventually_gt_atTop P.E, hn, hu] with p hp haux hne
  intro inst i
  obtain ⟨f, hf, hhit⟩ := haux fromDir fromDir_rightInverse
    (v i 0 : W p P.s (ZMod p)) (v i 1)
    (by rw [map_intCast]; exact hne i 1)
    (direction_ne (v i) (hz i).1 (hne i))

  have hres : HasResidual p P.s F P.eps P.rho T z i := by
    refine residual_of_stability Vanishing.stability ?_ F hp (fun j => (hz j).1) hf hhit
    exact P.rho_small.trans (by linarith only [P.epos])
  exact splitLemma hres hs P.rho_pos.le (P.rho_le.trans (by linarith only [P.ele])) haxis

end OAI.NumberTheory.ABC.Effective.Rational
end

-- OAI.NumberTheory.ABC.Effective.Rational.Case
section


section
noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Rational

open ABC.Rational

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
structure Case extends Params where
  ε : ℝ
  t : Triple
  εpos : 0 < ε
  εle : ε ≤ 1 / 100
  init : 40 ≤ ε * Real.log s
  H_target : H = t.H
  deficit : t.R ≤ (1 - 100 * ε) * t.H

namespace Case
variable (C : Case)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def param : Param where
  eps := C.ε
  s := C.s
  k := C.k
  epos := C.εpos
  ele := C.εle
  sbig := C.init
  klim := by exact (pow_le_pow_right₀ C.one_le_s (by decide : 10 ≤ 300)).trans C.s_pow

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma bad : C.param.Bad C.t := by
  refine ⟨?_, C.deficit⟩
  rw [← C.H_target]
  refine le_trans ?_ (C.k_pow_le.trans C.X_le_H)
  exact pow_le_pow_right₀ C.one_le_k (by decide)

end Case
end OAI.NumberTheory.ABC.Effective.Rational
end
end
end

-- OAI.NumberTheory.ABC.Effective.Rational.Estimates
section


namespace OAI.NumberTheory.ABC.Effective.Rational.Case

open Real ABC.Rational Probes

variable (C : Case)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma power {j : ℕ} (hj : j ≤ 10000) : (C.k : ℝ) ^ j ≤ C.X :=
  (pow_le_pow_right₀ C.one_le_k hj).trans C.k_pow_le

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma X_big : 101 ≤ C.X :=
  ((by norm_num : (101 : ℝ) ≤ 10 ^ 10).trans C.s_lo).trans
    (C.s_le_k.trans C.k_le_X)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma digit_square_le_degree : C.k ^ 2 ≤ C.T := by
  have h : C.X ≤ C.T :=
    ((C.X_le_H.trans (le_self_pow₀ C.one_le_H (by decide : 3 ≠ 0))).trans C.q_lo).trans C.T_lo
  exact_mod_cast (C.power (by decide : 2 ≤ 10000)).trans h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma length_bound_le_degree : C.s ^ 6 + 2 ≤ C.T := by
  refine le_trans ?_ C.digit_square_le_degree
  have h : C.s ^ 6 ≤ C.k := by
    exact_mod_cast (pow_le_pow_right₀ C.one_le_s (by decide : 6 ≤ 300)).trans C.s_pow
  have k2 : 2 ≤ C.k := by
    exact_mod_cast ((by norm_num : (2 : ℝ) ≤ 10 ^ 10).trans C.s_lo).trans C.s_le_k
  exact (add_le_add h k2).trans (by rw [← two_mul, sq]; exact Nat.mul_le_mul_right _ k2)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma log_dimension_bound {n : ℕ} (hn : 0 < n)
    (h : n ≤ C.T ^ (C.k ^ 5)) : log n ≤ C.X ^ 5 := by
  have est : log C.T ≤ C.X ^ 2 := by
    refine (log_le_log C.T_pos C.T_hi).trans ?_
    rw [log_pow, Nat.cast_ofNat, sq]
    exact mul_le_mul_of_nonneg (by linarith only [C.X_big]) C.log_H (by norm_num) C.X_pos.le
  refine (log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr h)).trans ?_
  rw [Nat.cast_pow, log_pow, Nat.cast_pow]
  refine le_trans ?_ (pow_le_pow_right₀ C.one_le_X (by decide : 3 ≤ 5))
  rw [pow_succ' C.X 2]
  exact mul_le_mul_of_nonneg (C.power (by decide)) est (by positivity) (sq_nonneg _)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma modulus_bound (ℓ : C.primes) :
    ((ℓ.val ^ C.s : ℕ) : ℝ) ≤ exp (C.X ^ 4 - 1) := by
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (C.prime_hi ℓ) _).trans ?_
  apply (log_le_iff_le_exp (pow_pos (pow_pos C.H_pos _) _)).mp
  rw [log_pow, log_pow, Nat.cast_ofNat]
  have step := mul_le_mul_of_nonneg
    ((by norm_num : (100 : ℝ) ≤ 101).trans C.X_big) C.log_H (by norm_num) C.X_pos.le
  have x2 : 2 ≤ C.X := by linarith only [C.X_big]
  calc
    _ ≤ C.X * (C.X * C.X) :=
      mul_le_mul_of_nonneg (C.s_le_k.trans C.k_le_X) step (Nat.cast_nonneg _)
        (mul_nonneg C.X_pos.le C.X_pos.le)
    _ ≤ _ := by
      rw [pow_succ C.X 3]
      linarith only [one_le_pow₀ (n := 3) C.one_le_X,
        mul_le_mul_of_nonneg_left x2 (pow_nonneg C.X_pos.le 3)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma labels (r : Record C.param C.t) :
    ∃ z : C.Label → C.param.Axis → ℤ, z none = r.z ∧
      (∀ i, IsLabel (digitForm r.c) (z i)) ∧
      (∀ ℓ : C.primes, ∀ j, (z (some ℓ) j : ZMod (ℓ.val ^ C.s)) = z none j) ∧
      ∀ ℓ : C.primes, ∀ j, |(z (some ℓ) j : ℝ)| ≤ exp (C.X ^ 5) := by
  have hm (ℓ : C.primes) : 1 < ℓ.val ^ C.s :=
    one_lt_pow₀ (C.prime ℓ).one_lt (NeZero.ne _)
  choose y label cong cost using fun ℓ : C.primes =>
    replace_label r (hm ℓ) (one_le_pow₀ C.one_le_X) (C.modulus_bound ℓ)
  refine ⟨fun i => i.elim r.z y, rfl, ?_, cong, ?_⟩
  · rintro (_ | ℓ)
    · exact target_label r
    · exact label ℓ
  · intro ℓ j
    refine (cost ℓ j).trans (exp_le_exp.mpr ?_)
    rw [pow_succ' C.X 4]
    exact mul_le_mul_of_nonneg_right (C.power (by decide)) (pow_nonneg C.X_pos.le _)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma cheap_probe (c : C.param.Code) (y : C.param.Axis → ℤ)
    (hy : ∀ j, |(y j : ℝ)| ≤ exp (C.X ^ 5))
    (i : Fin 3) (r j) :
    |((digitForm c).S C.ε C.T (C.param.J C.T) y i r j : ℝ)| ≤
      exp (3 * (C.T * C.X ^ 995)) := by
  have hx : 0 ≤ C.X ^ 5 := pow_nonneg C.X_pos.le _
  refine (abs_S_le (digitForm c) C.εpos.le (NeZero.pos _) hx
    (fun b => (hy b).trans (le_add_of_nonneg_right zero_le_one)) i
    (norm_g c i) r j).trans (exp_le_exp.mpr ?_)
  have tiny : 3 ≤ C.X ^ 5 :=
    (by linarith only [C.X_big] : 3 ≤ C.X).trans (le_self_pow₀ C.one_le_X (by decide))
  have hμ : (digitForm c).mu C.ε i + 2 ≤ C.X := by
    have hu : (digitForm c).K + (3 : ℝ) ≤ C.X := by
      refine le_trans ?_ (C.power (by decide : 2 ≤ 10000))
      exact_mod_cast K_rough c
    exact (add_le_add (mu_le (digitForm c) (eps_le_half C.param) i)
      (by norm_num : (2 : ℝ) ≤ 3)).trans hu
  rw [mul_comm (C.T : ℝ), ← mul_assoc 3]
  apply mul_le_mul_of_nonneg_right _ C.T_pos.le
  calc
    _ ≤ (3 * C.X ^ 5) * C.X :=
      mul_le_mul_of_nonneg (by linarith only [tiny]) hμ (by positivity) C.X_pos.le
    _ ≤ _ := by
      rw [mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ C.one_le_X (by decide))
        (by norm_num)

end OAI.NumberTheory.ABC.Effective.Rational.Case
end

-- OAI.NumberTheory.ABC.Effective.Rational.ParameterChoice
section


noncomputable section
namespace OAI.NumberTheory.ABC.Effective.Rational

open Real ABC.Rational

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma half_log : 1 / 2 ≤ log 2 := by
  linarith only [one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma log_pow2 (n : ℕ) : (n : ℝ) / 2 ≤ log ((2 ^ n : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left half_log (Nat.cast_nonneg n)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma length {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ s : ℕ, 10 ^ 10 ≤ s ∧ 40 ≤ η / 100 * log s ∧ s ^ 7 ≤ wittLength η := by
  let e := ⌈8000 / η⌉₊
  have elo : 8000 / η ≤ e := Nat.le_ceil _
  have ehi : (e : ℝ) ≤ 8000 / η + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  refine ⟨2 ^ e, ?_, ?_, ?_⟩
  · have h : 34 ≤ e := by
      have h' : (34 : ℝ) ≤ 8000 / η := (le_div_iff₀ hη).mpr (by linarith only [hη'])
      exact_mod_cast h'.trans elo
    exact (by decide : 10 ^ 10 ≤ 2 ^ 34).trans (pow_le_pow_right₀ (by decide) h)
  · calc
      _ ≤ η / 100 * (e / 2) := by linarith only [(div_le_iff₀ hη).mp elo]
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_pow2 _) (by positivity)
  · have h : (e : ℝ) * 7 ≤ 64000 / η := by
      apply (le_div_iff₀ hη).mpr
      have := mul_le_mul_of_nonneg_right ehi hη.le
      rw [add_mul, div_mul_cancel₀ _ hη.ne'] at this
      linarith only [this, hη']
    rw [← pow_mul]
    unfold wittLength
    apply pow_le_pow_right₀ (by decide)
    exact_mod_cast h.trans (Nat.le_ceil _)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma digit {s : ℕ} {η : ℝ} (hs : 10 ^ 10 ≤ s) (hfit : s ^ 7 ≤ wittLength η) :
    ∃ k : ℕ, (∃ l : ℕ, k = 2 ^ l) ∧ exp ((s : ℝ) ^ 300) ≤ k ∧
      k ^ 10001 ≤ digitCount η := by
  refine ⟨2 ^ (s ^ 301), ⟨_, rfl⟩, ?_, ?_⟩
  · apply (le_log_iff_exp_le (by positivity)).mp
    refine le_trans ?_ (log_pow2 _)
    rw [Nat.cast_pow, pow_succ (s : ℝ) 300, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast (by decide : 2 ≤ 10 ^ 10).trans hs
  · rw [← pow_mul]
    unfold digitCount
    apply pow_le_pow_right₀ (by decide)
    calc
      _ ≤ s ^ 301 * s :=
        Nat.mul_le_mul_left _ ((by decide : 10001 ≤ 10 ^ 10).trans hs)
      _ = s ^ (301 + 1) := (pow_succ s 301).symm
      _ ≤ (s ^ 7) ^ 50 := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ ((by decide : 1 ≤ 10 ^ 10).trans hs) (by decide)
      _ ≤ _ := Nat.pow_le_pow_left hfit _

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma height_root {η H : ℝ} {k : ℕ} (hk : 2000 ≤ (k : ℝ))
    (hfit : k ^ 10001 ≤ digitCount η) (hH : (heightThreshold η : ℝ) ≤ H) :
    ∃ X : ℝ, exp ((k : ℝ) ^ 10000) ≤ X ∧ H = X ^ 1000 := by
  have hstar : (0 : ℝ) < heightThreshold η := by unfold heightThreshold; positivity
  have fit3 : k ^ 10001 ≤ digitCount η ^ 3 :=
    hfit.trans (Nat.le_self_pow (by decide) _)
  have bound : (k : ℝ) ^ 10001 / 2 ≤ log H := by
    refine le_trans ?_ (log_le_log hstar hH)
    refine le_trans ?_ (log_pow2 _)
    rw [← Nat.cast_pow]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr fit3) (by norm_num)
  refine ⟨exp (log H / 1000), exp_le_exp.mpr ?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000)]
    refine le_trans ?_ bound
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_assoc, pow_succ (k : ℝ) 10000]
    exact mul_le_mul_of_nonneg_left ((by norm_num : (1000 : ℝ) * 2 ≤ 2000).trans hk)
      (by positivity)
  · rw [← exp_nat_mul, Nat.cast_ofNat,
      show (1000 : ℝ) * (log H / 1000) = log H by ring, exp_log (hstar.trans_le hH)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma degree {s : ℕ} (k : ℕ) {H : ℝ}
    (hs : 2 ≤ (s : ℝ)) (h : (s : ℝ) ^ 4 ≤ H) :
    ∃ q T : ℕ, H ^ 3 ≤ q ∧ (q : ℝ) ≤ H ^ 4 ∧
      (T : ℝ) = 1 / (s : ℝ) ^ 3 * (k : ℝ) ^ 6 * q := by
  let n := ⌈H ^ 3⌉₊
  have s1 : 1 ≤ (s : ℝ) := by linarith only [hs]
  have H1 : 1 ≤ H := (one_le_pow₀ s1).trans h
  have H3 := one_le_pow₀ (n := 3) H1
  have hn : (n : ℝ) ≤ 2 * H ^ 3 :=
    (Nat.ceil_lt_add_one (zero_le_one.trans H3)).le.trans (by linarith only [H3])
  refine ⟨s ^ 3 * n, k ^ 6 * n, ?_, ?_, ?_⟩
  · rw [Nat.cast_mul, Nat.cast_pow]
    exact (Nat.le_ceil _).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ s1))
  · rw [Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ (s : ℝ) ^ 3 * (s * H ^ 3) :=
        mul_le_mul_of_nonneg_left
          (hn.trans (mul_le_mul_of_nonneg_right hs (zero_le_one.trans H3)))
          (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc, ← pow_succ, pow_succ' H 3]
        exact mul_le_mul_of_nonneg_right h (zero_le_one.trans H3)
  · have : (s : ℝ) ≠ 0 := (zero_lt_one.trans_le s1).ne'
    push_cast
    field_simp

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma log_radical_bound_of_no_exception (h : Case → False) : LogRadicalBound := by
  intro η hη hi a b c ha hb hadd cop
  obtain ⟨t, rfl, ab⟩ := reorder ha hb hadd cop
  rw [← ab]
  change (heightThreshold η : ℝ) ≤ t.H → (1 - η) * t.H < t.R
  intro Hstar
  by_contra! low
  obtain ⟨s, hs₀, init, hsFit⟩ := length hη (by linarith only [hi])
  obtain ⟨k, ki, hk, hkFit⟩ := digit hs₀ hsFit

  have hs : 10 ^ 10 ≤ (s : ℝ) := by exact_mod_cast hs₀
  have hs' : 1 ≤ (s : ℝ) := by linarith only [hs]
  have he (x : ℝ) : x ≤ exp x :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp x)
  have s4 : (s : ℝ) ^ 4 ≤ k :=
    (pow_le_pow_right₀ hs' (by decide : 4 ≤ 300)).trans ((he _).trans hk)
  have kbig : 2000 ≤ (k : ℝ) :=
    (by linarith only [hs] : 2000 ≤ (s : ℝ)).trans
      ((le_self_pow₀ hs' (by decide : 4 ≠ 0)).trans s4)

  obtain ⟨X, hX, hH⟩ := height_root kbig hkFit Hstar
  have k1 : 1 ≤ (k : ℝ) := by linarith only [kbig]
  have kX : (k : ℝ) ≤ X :=
    (le_self_pow₀ k1 (by decide : 10000 ≠ 0)).trans ((he _).trans hX)
  have XH : X ≤ t.H := hH.symm ▸ le_self_pow₀ (k1.trans kX) (by decide)
  obtain ⟨q, T, qlo, qhi, teq⟩ :=
    degree k (by linarith only [hs]) (s4.trans (kX.trans XH))
  exact h
    { toParams := ⟨s, k, t.H, X, q, T, hs, ki, hk, hX, hH, qlo, qhi, teq⟩
      ε := η / 100
      t := t
      εpos := by positivity
      εle := by linarith only [hi]
      init := init
      H_target := rfl
      deficit := by rwa [show 100 * (η / 100) = η by ring] }

end OAI.NumberTheory.ABC.Effective.Rational
end
end

-- OAI.NumberTheory.ABC.Effective.Rational.Deduction
section


namespace OAI.NumberTheory.ABC.Effective.Rational

open ABC ABC.Rational Probes NumberField Filter
open ABC.Witt (W)
open Real (exp log)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma congr_dvd {p s : ℕ} {x y : ℤ}
    (h : (y : ZMod (p ^ s)) = x) : (p : ℤ) ^ s ∣ x - y := by
  rw [← Int.natCast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h, sub_self]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma congr_probe {p s : ℕ} [NeZero s] {x y : ℤ}
    (h : (y : ZMod (p ^ s)) = x) : (p : 𝓞 ℚ) ∣ x - (y : 𝓞 ℚ) := by
  obtain ⟨k, hk⟩ := (dvd_pow_self _ (NeZero.ne s)).trans (congr_dvd h)
  exact ⟨k, by rw [← Int.cast_sub, hk, Int.cast_mul, Int.cast_natCast]⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma from_integers (P : Params)
    {Axis Row Col : Type} [Fintype Axis] [Fintype Row] [Fintype Col]
    [Nonempty Axis] [Nonempty Row] [Nonempty Col] [DecidableEq Axis] [DecidableEq Col]
    (z : P.Label → Axis → ℤ)
    (M : P.Label → Fin 3 → Matrix Row Col ℤ)
    (axis : Fintype.card Axis ≤ P.Q)
    (row : log (Fintype.card Row) ≤ P.X ^ 5)
    (col : log (Fintype.card Col) ≤ P.X ^ 5)
    (aspect : log (Fintype.card Row) ≤ P.σ.n + log (Fintype.card Col))
    (z_none : ∀ j, |(z none j : ℝ)| ≤ exp (2 * P.H / P.k))
    (z_some : ∀ ℓ j, |(z (some ℓ) j : ℝ)| ≤ exp (P.X ^ 5))
    (z_congr : ∀ ℓ j, (z (some ℓ) j : ZMod (ℓ.val ^ P.s)) = z none j)
    (cong : ∀ ℓ l r c, (M (some ℓ) l r c : ZMod (ℓ.val ^ P.s)) = M none l r c)
    (disjoint : ∀ i l, l ≠ 0 → ∀ r c c', M i 0 r c * M i l r c' = 0)
    (upper : ∀ i l r c, |(M i l r c : ℝ)| ≤ exp (3 * P.height i))
    (saving : Saving (P.σ.zeta * P.height none) (M none))
    (cert : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (target : P.Label),
      HasCert
        (fun i j => (z i j : W p P.s (ZMod p)))
        (fun i l => (M i l).map Int.cast)
        0 target (P.σ.Cstar * (P.T * (p : ℝ) ^ (P.s - 1)))
        (P.σ.rho * (P.T * (p : ℝ) ^ (P.s - 1)))) :
    Nonempty (Example P ℚ) := by
  let d : LooseProbeData ℚ P.σ P.Label :=
    { Row := Row, Col := Col, Alt := Fin 3
      rowDec := Classical.typeDecidableEq Row
      first := 0
      another := ⟨1, by decide⟩
      halt := le_trans (by norm_num) P.σ.hS
      h := P.height
      h_pos := P.height_pos
      probe i l := (M i l).map Int.cast
      upper i l v r c := by
        simpa only [Matrix.map_apply, map_intCast] using place_upper (upper i l r c) v
      disjoint i l hl r c h c' := by
        apply (mul_eq_zero.mp ?_).resolve_left h
        rw [Matrix.map_apply, Matrix.map_apply, ← Int.cast_mul,
          disjoint i l hl r c c', Int.cast_zero]
      aspect := aspect }
  have ctl : Controlled P d := by
    refine ⟨rfl, row, col, ?_, fun ℓ l r c => congr_probe (cong ℓ l r c)⟩
    obtain ⟨f, hf, h⟩ := saving.place (K := ℚ)
    refine ⟨f, hf.light, ?_, ?_⟩
    · rw [hf.eq, neg_mul]
    · simpa only [d, Matrix.map_apply, map_intCast] using h
  refine ⟨
    { toLooseProbeData := d
      controlled := ctl
      Axis := Axis
      axis_bound := axis
      z := z
      z_none := z_none
      z_some := z_some
      z_congr ℓ x := congr_dvd (z_congr ℓ x)
      cert := ?_ }⟩
  have freq : ∃ᶠ p : ℕ in atTop, p.Prime :=
    frequently_atTop.mpr fun _ => Nat.exists_infinite_primes _
  refine (freq.and_eventually cert).mono ?_
  rintro p ⟨hp, hc⟩
  let : Fact p.Prime := ⟨hp⟩
  let red : 𝓞 ℚ →+* ZMod p :=
    (Int.castRingHom _).comp Rat.ringOfIntegersEquiv.toRingHom
  refine ⟨inferInstance, red, fun target => ?_⟩
  have he : (fun i l => (d.probe i l).map red) =
      fun i l => (M i l).map Int.cast := by
    funext i l r c
    exact map_intCast red _
  rw [he, mul_assoc, mul_assoc]
  exact hc target

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma build (line : Line.Nonvanishing) (C : Case) :
    Nonempty (Example C.toParams ℚ) := by
  obtain ⟨R⟩ := exists_record C.param C.t
  let F := digitForm R.c
  obtain ⟨z, target, label, cong, cheap⟩ := C.labels R
  let M (i : C.Label) := F.S C.ε C.T (C.param.J C.T) (z i)
  have good : GoodProbe (C.σ.zeta * C.height none) (C.height none) (M none) := by
    have h : C.height none = C.T * C.t.H := by rw [← C.H_target]; rfl
    unfold M
    rw [h, target]
    exact R.good C.bad C.digit_square_le_degree
  have fits := Probes.fits R.c C.digit_square_le_degree
  refine from_integers C.toParams z M ?_
    (C.log_dimension_bound Fintype.card_pos fits.row)
    (C.log_dimension_bound Fintype.card_pos fits.col) ?_ ?_
    cheap cong (fun ℓ => probe_mod F (cong ℓ) C.ε C.T (C.param.J C.T))
    ?_ ?_ good.2.1
    (certificates line C.param F z label C.T C.length_bound_le_degree
      ((axis_le C.param).trans C.digit_square_le_degree))
  · refine (axis_le C.param).trans ?_
    change C.k ^ 2 ≤ C.k ^ 3
    exact pow_le_pow_right₀ (NeZero.pos C.k) (by decide)
  · refine fits.aspect.trans (add_le_add ?_ le_rfl)
    change (C.k : ℝ) ^ 5 ≤ (C.k ^ 6 : ℕ)
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ C.one_le_k (by decide)
  · intro j
    rw [target, C.H_target]
    exact R.small C.bad j
  · intro i l h r c c'
    unfold M
    rw [Form.S_apply, Form.S_apply]
    split
    · next hr => rw [ite_eq_right (hr.symm ▸ Ne.symm h), mul_zero]
    · rw [zero_mul]
  · rintro (_ | ℓ)
    · exact good.1
    · exact C.cheap_probe _ _ (cheap ℓ)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem log_radical_bound_of_nonvanishing (line : Line.Nonvanishing) (crit : Criterion) : LogRadicalBound := by
  apply log_radical_bound_of_no_exception
  intro C
  obtain ⟨data⟩ := build line C
  exact crit _ _ data

end OAI.NumberTheory.ABC.Effective.Rational
end
