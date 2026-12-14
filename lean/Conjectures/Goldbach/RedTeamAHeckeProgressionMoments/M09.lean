import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M08

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- RamanujanPetersson.Modular.Deuring.IsoClass
section
noncomputable section
namespace RamanujanPetersson
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
def scaleAB (u : Fˣ) (x : F × F) : F × F := ((u : F) ^ 4 * x.1, (u : F) ^ 6 * x.2)
def autCard (x : F × F) : ℕ := #{u : Fˣ | scaleAB u x = x}
abbrev scaleAction : MulAction Fˣ (F × F) where
  smul := scaleAB
  one_smul x := by simp [HSMul.hSMul, SMul.smul, scaleAB]
  mul_smul u v x := by
    simp only [HSMul.hSMul, SMul.smul, scaleAB, Units.val_mul]
    ext <;> simp <;> ring
omit [Fintype F] [DecidableEq F] in
lemma nonsing_scale (u : Fˣ) (x : F × F) :
    4 * (scaleAB u x).1 ^ 3 + 27 * (scaleAB u x).2 ^ 2 ≠ 0 ↔ 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 := by
  have hu : (u : F) ≠ 0 := u.ne_zero
  have : 4 * (scaleAB u x).1 ^ 3 + 27 * (scaleAB u x).2 ^ 2 =
      (u : F) ^ 12 * (4 * x.1 ^ 3 + 27 * x.2 ^ 2) := by
    simp only [scaleAB]; ring
  rw [this]
  simp [hu]
omit [DecidableEq F] in
lemma traceFrob_scale (_h2 : (2 : F) ≠ 0) (u : Fˣ) (x : F × F)
    (_h : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0) :
    traceFrob (shortW (scaleAB u x).1 (scaleAB u x).2) = traceFrob (shortW x.1 x.2) := by
  have e : (⟨u⁻¹, 0, 0, 0⟩ : WeierstrassCurve.VariableChange F) • shortW x.1 x.2 =
      shortW (scaleAB u x).1 (scaleAB u x).2 := by
    ext <;> simp [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, shortW, scaleAB]
  rw [← e]
  exact traceFrob_variableChange' _ _
theorem exists_reps_traceCount_complete (h2 : (2 : F) ≠ 0) (t : ℤ) :
    ∃ X : Finset (F × F),
      (∀ x ∈ X, 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = t) ∧
      (∀ x ∈ X, ∀ y ∈ X, ∀ u : Fˣ, scaleAB u x = y → x = y) ∧
      (∀ y : F × F, 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 → traceFrob (shortW y.1 y.2) = t →
        ∃ x ∈ X, ∃ u : Fˣ, scaleAB u x = y) ∧
      (traceCount F t : ℚ) = ((Fintype.card F : ℚ) - 1) * ∑ x ∈ X, 1 / (autCard x : ℚ) := by
  classical
  let : SMul Fˣ (F × F) := ⟨scaleAB⟩
  let : MulAction Fˣ (F × F) := scaleAction
  set S : Finset (F × F) :=
    {x | 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = t} with hS
  have hSmem : ∀ x, x ∈ S ↔ 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = t := by
    intro x; simp [hS]
  have hsm : ∀ (u : Fˣ) (x : F × F), u • x = scaleAB u x := fun _ _ => rfl
  have hSinv : ∀ (u : Fˣ) x, x ∈ S → u • x ∈ S := by
    intro u x hx
    rw [hSmem] at hx ⊢
    rw [hsm]
    exact ⟨(nonsing_scale u x).2 hx.1, by
      have := traceFrob_scale h2 u x hx.1
      exact this.trans hx.2⟩
  let r : F × F → F × F := fun x => Quotient.out (Quotient.mk (MulAction.orbitRel Fˣ (F × F)) x)
  have hr1 : ∀ x, ∃ u : Fˣ, u • x = r x := by
    intro x
    have := Quotient.exact (s := MulAction.orbitRel Fˣ (F × F))
      (Quotient.out_eq (Quotient.mk (MulAction.orbitRel Fˣ (F × F)) x))
    have h := MulAction.orbitRel_apply.1 this
    rw [MulAction.mem_orbit_iff] at h
    exact h
  have hr2 : ∀ (u : Fˣ) x, r (u • x) = r x := by
    intro u x
    have : (Quotient.mk (MulAction.orbitRel Fˣ (F × F)) (u • x)) =
        Quotient.mk (MulAction.orbitRel Fˣ (F × F)) x := by
      apply Quotient.sound
      exact MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨u, rfl⟩)
    simp only [r, this]
  have hrr : ∀ x, r (r x) = r x := by
    intro x
    obtain ⟨u, hu⟩ := hr1 x
    calc r (r x) = r (u • x) := by rw [hu]
      _ = r x := hr2 u x
  have hrS : ∀ x ∈ S, r x ∈ S := by
    intro x hx
    obtain ⟨u, hu⟩ := hr1 x
    rw [← hu]; exact hSinv u x hx
  refine ⟨S.image r, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact (hSmem _).1 (hrS y hy)
  · intro x hx y hy u hu
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hy
    have hu' : u • r a = r b := hu
    have := hr2 u (r a)
    rw [hu', hrr, hrr] at this
    exact this.symm
  · intro y hy ht
    have yS : y ∈ S := (hSmem y).2 ⟨hy, ht⟩
    obtain ⟨u, hu⟩ := hr1 y
    refine ⟨r y, Finset.mem_image_of_mem r yS, u⁻¹, ?_⟩
    rw [← hu]
    exact inv_smul_smul u y
  · have hq : (Fintype.card F : ℚ) - 1 = ((Fintype.card F - 1 : ℕ) : ℚ) := by
      have : 1 ≤ Fintype.card F := Fintype.card_pos
      push_cast [this]; ring
    have hfib : ∀ x ∈ S.image r,
        ((S.filter (fun y => r y = x)).card) * autCard x = Fintype.card F - 1 := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      set x := r z with hxdef
      have hxS : x ∈ S := hrS z hz
      have hxx : r x = x := hrr z
      have hset : (MulAction.orbit Fˣ x : Set (F × F)) = ↑(S.filter (fun y => r y = x)) := by
        ext y
        simp only [MulAction.mem_orbit_iff, Finset.coe_filter, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨u, rfl⟩
          exact ⟨hSinv u x hxS, by rw [hr2, hxx]⟩
        · rintro ⟨hyS, hy⟩
          obtain ⟨u, hu⟩ := hr1 y
          refine ⟨u⁻¹, ?_⟩
          rw [← hy, ← hu]; exact inv_smul_smul u y
      have h1 := MulAction.card_orbit_mul_card_stabilizer_eq_card_group Fˣ x
      have hc1 : Nat.card (MulAction.orbit Fˣ x) = (S.filter (fun y => r y = x)).card := by
        rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      have hc2 : Nat.card (MulAction.stabilizer Fˣ x) = autCard x := by
        rw [Nat.card_eq_fintype_card, autCard]
        rw [← Fintype.card_subtype]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun u => MulAction.mem_stabilizer_iff)
      simp only [← Nat.card_eq_fintype_card] at h1
      have h1' : (S.filter (fun y => r y = x)).card * autCard x = Nat.card Fˣ := by
        rw [← hc1, ← hc2]; exact h1
      rw [Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units] at h1'
      exact h1'
    have hcard :
        (traceCount F t : ℚ) = ∑ x ∈ S.image r, ((S.filter (fun y => r y = x)).card : ℚ) := by
      have : traceCount F t = S.card := rfl
      rw [this, Finset.card_eq_sum_card_image r S]
      push_cast; rfl
    rw [hcard, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have h := hfib x hx
    have hpos : (autCard x : ℚ) ≠ 0 := by
      intro h0
      have h0' : autCard x = 0 := by exact_mod_cast h0
      rw [h0'] at h
      have : 2 ≤ Fintype.card F := Fintype.one_lt_card
      simp at h; omega
    have h' : ((S.filter (fun y => r y = x)).card : ℚ) * autCard x =
        ((Fintype.card F - 1 : ℕ) : ℚ) := by
      exact_mod_cast h
    rw [hq, ← h']
    field_simp
theorem exists_reps_traceCount (h2 : (2 : F) ≠ 0) (_h3 : (3 : F) ≠ 0) (t : ℤ) :
    ∃ X : Finset (F × F),
      (∀ x ∈ X, 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = t) ∧
      (∀ x ∈ X, ∀ y ∈ X, ∀ u : Fˣ, scaleAB u x = y → x = y) ∧
      (traceCount F t : ℚ) = ((Fintype.card F : ℚ) - 1) * ∑ x ∈ X, 1 / (autCard x : ℚ) := by
  obtain ⟨X, h1, h2', -, h4⟩ := exists_reps_traceCount_complete h2 t
  exact ⟨X, h1, h2', h4⟩
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.CM.JKron
section
noncomputable section
namespace RamanujanPetersson.CM
theorem exists_nonsquare_norm {t : ℤ} {q : ℕ} (ht : t ^ 2 < 4 * (q : ℤ)) :
    ∃ (c : ℤ) (N : ℕ), (N : ℤ) = c ^ 2 + t * c + q ∧ 2 ≤ N ∧ ¬ IsSquare N := by
  set D : ℤ := 4 * q - t ^ 2 with hD
  have hDpos : 0 < D := by omega
  have habs : -|t| ≤ t := neg_abs_le t
  have habs0 : 0 ≤ |t| := abs_nonneg t
  have hq : (0:ℤ) ≤ q := by positivity
  have hN : 2 ≤ (D + |t| + 1) ^ 2 + t * (D + |t| + 1) + q := by
    have h1 : 0 ≤ (t + |t|) * (D + |t| + 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  refine ⟨D + |t| + 1, ((D + |t| + 1) ^ 2 + t * (D + |t| + 1) + q).toNat, ?_, ?_, ?_⟩
  · exact Int.toNat_of_nonneg (by linarith)
  · omega
  · rintro ⟨s, hs⟩
    have hs' : (((D + |t| + 1) ^ 2 + t * (D + |t| + 1) + q).toNat : ℤ) = (s : ℤ) * s := by
      exact_mod_cast hs
    rw [Int.toNat_of_nonneg (by linarith)] at hs'
    set m : ℤ := 2 * (D + |t| + 1) + t with hm
    have h4 : (2 * (s:ℤ)) ^ 2 = m ^ 2 + D := by rw [hm, hD]; nlinarith
    have hmD : D < m := by rw [hm]; nlinarith
    have hs0 : (0:ℤ) ≤ s := by positivity
    have : m < 2 * s := by nlinarith
    nlinarith
end RamanujanPetersson.CM
end
end

-- RamanujanPetersson.ModularForms.Kronecker.JFunction
section
noncomputable section
open UpperHalfPlane ModularForm
open scoped Manifold MatrixGroups
namespace RamanujanPetersson.Kronecker
def jFun (τ : ℍ) : ℂ := E₄ τ ^ 3 / discriminant τ
theorem jFun_smul (γ : SL(2, ℤ)) (τ : ℍ) : jFun (γ • τ) = jFun τ := by
  have hγ : (Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
  have e : γ • τ = Matrix.SpecialLinearGroup.mapGL ℝ γ • τ := rfl
  have h4 : E₄ (γ • τ) = (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ) ^ (4 : ℤ) * E₄ τ := by
    rw [e]; exact_mod_cast SlashInvariantForm.slash_action_eqn'' E₄ hγ τ
  have h12 : discriminant (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ) ^ (12 : ℤ) * discriminant τ := by
    rw [e]; exact_mod_cast SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant hγ τ
  have hd := denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ
  have hΔ := discriminant_ne_zero τ
  unfold jFun
  rw [h4, h12]
  field_simp
theorem mdifferentiable_jFun : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) jFun := by
  have h4 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (E₄ : ℍ → ℂ) := ModularFormClass.holo E₄
  have h12 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (discriminant : ℍ → ℂ) :=
    CuspFormClass.holo CuspForm.discriminant
  exact (h4.pow 3).div h12 discriminant_ne_zero
end RamanujanPetersson.Kronecker
end
end

-- RamanujanPetersson.ModularForms.Kronecker.QExp
section
noncomputable section
open UpperHalfPlane Filter Topology Function
namespace RamanujanPetersson.Kronecker
def HasQExp (A : Subring ℂ) (N : ℕ) (M : ℕ) (a : ℕ → ℂ) (f : ℍ → ℂ) : Prop :=
  (∀ n, a n ∈ A) ∧ ∃ T : ℝ, ∀ τ : ℍ, T < τ.im →
    Summable (fun n ↦ ‖a n‖ * ‖Periodic.qParam N τ‖ ^ n) ∧
      HasSum (fun n ↦ a n * Periodic.qParam N τ ^ n) (Periodic.qParam N τ ^ M * f τ)
def cauchy (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (n + 1), a i * b (n - i)
def shiftCoeff (k : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n < k then 0 else a (n - k)
def spreadCoeff (k : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  if k ∣ n then a (n / k) else 0
variable {A : Subring ℂ} {N M M' : ℕ} {a b : ℕ → ℂ} {f g : ℍ → ℂ}
lemma cauchy_hasSum {q x y : ℂ} (ha : Summable fun n ↦ ‖a n‖ * ‖q‖ ^ n)
    (hb : Summable fun n ↦ ‖b n‖ * ‖q‖ ^ n)
    (hx : HasSum (fun n ↦ a n * q ^ n) x) (hy : HasSum (fun n ↦ b n * q ^ n) y) :
    Summable (fun n ↦ ‖cauchy a b n‖ * ‖q‖ ^ n) ∧
      HasSum (fun n ↦ cauchy a b n * q ^ n) (x * y) := by
  have ha' : Summable fun n ↦ ‖a n * q ^ n‖ := by simpa [norm_mul, norm_pow] using ha
  have hb' : Summable fun n ↦ ‖b n * q ^ n‖ := by simpa [norm_mul, norm_pow] using hb
  have key : ∀ n, cauchy a b n * q ^ n =
      ∑ i ∈ Finset.range (n + 1), (a i * q ^ i) * (b (n - i) * q ^ (n - i)) := by
    intro n
    unfold cauchy
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have : q ^ n = q ^ i * q ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
    rw [this]; ring
  have hs := summable_norm_sum_mul_range_of_summable_norm ha' hb'
  have hH := hasSum_sum_range_mul_of_summable_norm ha' hb'
  rw [hx.tsum_eq, hy.tsum_eq] at hH
  refine ⟨?_, ?_⟩
  · refine hs.congr fun n ↦ ?_
    rw [← key, norm_mul, norm_pow]
  · simpa only [key] using hH
theorem HasQExp.const {c : ℂ} (hc : c ∈ A) : HasQExp A N 0 (Pi.single 0 c) (fun _ ↦ c) := by
  refine ⟨fun n ↦ ?_, 0, fun τ _ ↦ ?_⟩
  · by_cases h : n = 0
    · subst h; simpa using hc
    · simp [Pi.single_eq_of_ne h]
  · have h : HasSum (fun n ↦ (Pi.single 0 c : ℕ → ℂ) n * Periodic.qParam N τ ^ n)
        (Periodic.qParam N τ ^ 0 * c) := by
      have := hasSum_single (f := fun n ↦ (Pi.single 0 c : ℕ → ℂ) n * Periodic.qParam N τ ^ n) 0
        (fun n hn ↦ by simp [Pi.single_eq_of_ne hn])
      simpa using this
    refine ⟨?_, h⟩
    refine (hasSum_single (f := fun n ↦ ‖(Pi.single 0 c : ℕ → ℂ) n‖ * ‖Periodic.qParam N τ‖ ^ n) 0
      (fun n hn ↦ by simp [Pi.single_eq_of_ne hn])).summable
theorem HasQExp.mul (hf : HasQExp A N M a f) (hg : HasQExp A N M' b g) :
    HasQExp A N (M + M') (cauchy a b) (f * g) := by
  obtain ⟨hA, T, hT⟩ := hf
  obtain ⟨hB, T', hT'⟩ := hg
  refine ⟨fun n ↦ Subring.sum_mem _ fun i _ ↦ A.mul_mem (hA i) (hB _), max T T', fun τ hτ ↦ ?_⟩
  obtain ⟨s1, h1⟩ := hT τ (lt_of_le_of_lt (le_max_left _ _) hτ)
  obtain ⟨s2, h2⟩ := hT' τ (lt_of_le_of_lt (le_max_right _ _) hτ)
  obtain ⟨hs, hh⟩ := cauchy_hasSum s1 s2 h1 h2
  refine ⟨hs, ?_⟩
  convert hh using 1
  simp only [Pi.mul_apply]; ring
theorem HasQExp.shift (hf : HasQExp A N M a f) (k : ℕ) :
    HasQExp A N (M + k) (shiftCoeff k a) f := by
  obtain ⟨hA, T, hT⟩ := hf
  refine ⟨fun n ↦ ?_, T, fun τ hτ ↦ ?_⟩
  · unfold shiftCoeff; split_ifs
    · exact A.zero_mem
    · exact hA _
  obtain ⟨s, h⟩ := hT τ hτ
  set q := Periodic.qParam N τ
  refine ⟨?_, ?_⟩
  · rw [← summable_nat_add_iff k]
    refine (s.mul_right (‖q‖ ^ k)).congr fun n ↦ ?_
    simp [shiftCoeff, pow_add]; ring
  · rw [← hasSum_nat_add_iff' k]
    have := h.mul_right (q ^ k)
    have e : ∑ i ∈ Finset.range k, shiftCoeff k a i * q ^ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [shiftCoeff, Finset.mem_range.1 hi]
    have hfun : (fun n ↦ shiftCoeff k a (n + k) * q ^ (n + k)) = fun n ↦ a n * q ^ n * q ^ k := by
      ext n; simp only [shiftCoeff, Nat.not_lt.2 (Nat.le_add_left k n), ite_false,
        Nat.add_sub_cancel, pow_add]; ring
    rw [e, sub_zero, hfun, show q ^ (M + k) * f τ = q ^ M * f τ * q ^ k by ring]
    exact this
theorem HasQExp.add (hf : HasQExp A N M a f) (hg : HasQExp A N M b g) :
    HasQExp A N M (a + b) (f + g) := by
  obtain ⟨hA, T, hT⟩ := hf
  obtain ⟨hB, T', hT'⟩ := hg
  refine ⟨fun n ↦ A.add_mem (hA n) (hB n), max T T', fun τ hτ ↦ ?_⟩
  obtain ⟨s1, h1⟩ := hT τ (lt_of_le_of_lt (le_max_left _ _) hτ)
  obtain ⟨s2, h2⟩ := hT' τ (lt_of_le_of_lt (le_max_right _ _) hτ)
  refine ⟨?_, ?_⟩
  · refine (s1.add s2).of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
    simp only [Pi.add_apply]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
  · convert h1.add h2 using 1
    · ext n; simp [add_mul]
    · simp [mul_add]
theorem HasQExp.neg (hf : HasQExp A N M a f) : HasQExp A N M (-a) (-f) := by
  obtain ⟨hA, T, hT⟩ := hf
  refine ⟨fun n ↦ A.neg_mem (hA n), T, fun τ hτ ↦ ?_⟩
  obtain ⟨s, h⟩ := hT τ hτ
  refine ⟨by simpa using s, ?_⟩
  simpa [neg_mul, mul_neg] using h.neg
theorem HasQExp.sub (hf : HasQExp A N M a f) (hg : HasQExp A N M b g) :
    HasQExp A N M (a - b) (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg
theorem HasQExp.const_mul {c : ℂ} (hc : c ∈ A) (hf : HasQExp A N M a f) :
    HasQExp A N M (c • a) (fun τ ↦ c * f τ) := by
  obtain ⟨hA, T, hT⟩ := hf
  refine ⟨fun n ↦ A.mul_mem hc (hA n), T, fun τ hτ ↦ ?_⟩
  obtain ⟨s, h⟩ := hT τ hτ
  refine ⟨?_, ?_⟩
  · refine (s.mul_left ‖c‖).congr fun n ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul]; ring
  · have e : (fun n ↦ (c • a) n * Periodic.qParam N τ ^ n) =
        fun n ↦ c * (a n * Periodic.qParam N τ ^ n) := by
      ext n; simp [mul_assoc]
    rw [e]
    have h2 := h.mul_left c
    rw [show c * (Periodic.qParam N τ ^ M * f τ) =
      Periodic.qParam N τ ^ M * (fun τ ↦ c * f τ) τ by ring] at h2
    exact h2
theorem HasQExp.prod {ι : Type*} (s : Finset ι) {M : ι → ℕ} {a : ι → ℕ → ℂ} {f : ι → ℍ → ℂ}
    (h : ∀ i ∈ s, HasQExp A N (M i) (a i) (f i)) :
    ∃ c : ℕ → ℂ, HasQExp A N (∑ i ∈ s, M i) c (fun τ ↦ ∏ i ∈ s, f i τ) ∧
      c 0 = ∏ i ∈ s, a i 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Pi.single 0 1, ?_, by simp⟩
    simpa using HasQExp.const (N := N) (A.one_mem)
  | insert j s hj ih =>
    obtain ⟨c, hc, hc0⟩ := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    refine ⟨cauchy (a j) c, ?_, ?_⟩
    · have := (h j (Finset.mem_insert_self _ _)).mul hc
      have e : (fun τ ↦ ∏ i ∈ insert j s, f i τ) = f j * fun τ ↦ ∏ i ∈ s, f i τ := by
        ext τ; simp [Finset.prod_insert hj]
      rw [Finset.sum_insert hj, e]
      exact this
    · rw [Finset.prod_insert hj, ← hc0]; simp [cauchy]
theorem HasQExp.pow (hf : HasQExp A N M a f) (k : ℕ) :
    ∃ c : ℕ → ℂ, HasQExp A N (M * k) c (f ^ k) ∧ c 0 = a 0 ^ k := by
  obtain ⟨c, hc, hc0⟩ := HasQExp.prod (A := A) (N := N) (Finset.range k)
    (M := fun _ ↦ M) (a := fun _ ↦ a) (f := fun _ ↦ f) fun _ _ ↦ hf
  refine ⟨c, ?_, by simpa using hc0⟩
  convert hc using 1
  · simp [mul_comm]
  · ext τ; simp
theorem HasQExp.mono {B : Subring ℂ} (hAB : A ≤ B) (hf : HasQExp A N M a f) :
    HasQExp B N M a f :=
  ⟨fun n ↦ hAB (hf.1 n), hf.2⟩
theorem HasQExp.spread (hf : HasQExp A N M a f) {k : ℕ} (hk : 0 < k) :
    HasQExp A (k * N) (k * M) (spreadCoeff k a) f := by
  obtain ⟨hA, T, hT⟩ := hf
  refine ⟨fun n ↦ ?_, T, fun τ hτ ↦ ?_⟩
  · unfold spreadCoeff; split_ifs
    · exact hA _
    · exact A.zero_mem
  obtain ⟨s, h⟩ := hT τ hτ
  set q' := Periodic.qParam ((k * N : ℕ) : ℝ) τ with hq'
  have hq : q' ^ k = Periodic.qParam N τ := by
    rw [hq']; unfold Periodic.qParam
    rw [← Complex.exp_nat_mul]
    congr 1
    by_cases hN : N = 0
    · simp [hN]
    · have : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      have : (N : ℂ) ≠ 0 := by exact_mod_cast hN
      push_cast
      field_simp
  have hinj : Injective (fun m : ℕ ↦ k * m) := fun x y hxy ↦ Nat.eq_of_mul_eq_mul_left hk hxy
  have hz : ∀ n ∉ Set.range (fun m : ℕ ↦ k * m), spreadCoeff k a n = 0 := by
    intro n hn
    unfold spreadCoeff
    rw [ite_eq_right]
    rintro ⟨m, rfl⟩
    exact hn ⟨m, rfl⟩
  have hcomp : ∀ m, spreadCoeff k a (k * m) = a m := by
    intro m; simp [spreadCoeff, Nat.mul_div_cancel_left _ hk]
  have hnorm : ‖q'‖ ^ k = ‖Periodic.qParam N τ‖ := by rw [← hq, norm_pow]
  refine ⟨?_, ?_⟩
  · rw [← hinj.summable_iff (f := fun n ↦ ‖spreadCoeff k a n‖ * ‖q'‖ ^ n)
      (fun n hn ↦ by simp [hz n hn])]
    refine s.congr fun m ↦ ?_
    simp only [Function.comp, hcomp, pow_mul, hnorm]
  · rw [← hinj.hasSum_iff (f := fun n ↦ spreadCoeff k a n * q' ^ n)
      (fun n hn ↦ by simp [hz n hn])]
    have e : q' ^ (k * M) = Periodic.qParam N τ ^ M := by rw [pow_mul, hq]
    rw [e]
    convert h using 2 with m
    simp only [Function.comp, hcomp, pow_mul, hq]
theorem HasQExp.tendsto (hf : HasQExp A N M a f) (hN : 0 < N) :
    Tendsto (fun τ : ℍ ↦ Periodic.qParam N τ ^ M * f τ) atImInfty (𝓝 (a 0)) := by
  obtain ⟨-, T, hT⟩ := hf
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set s : ℝ := max T 0 + 1 with hs_def
  have hs0 : 0 < s := by have := le_max_right T 0; linarith
  have hsT : T < s := by have := le_max_left T 0; linarith
  let τ1 : ℍ := ⟨Complex.I * s, by simpa using hs0⟩
  have hτ1 : τ1.im = s := by simp [τ1]
  have hτ1' : (τ1 : ℂ).im = s := hτ1
  obtain ⟨s1, -⟩ := hT τ1 (by rw [hτ1]; exact hsT)
  set R := ‖Periodic.qParam N τ1‖
  have hmono : ∀ τ : ℍ, s ≤ τ.im → ‖Periodic.qParam N τ‖ ≤ R := by
    intro τ hτ
    simp only [R]
    rw [Function.Periodic.norm_qParam, Function.Periodic.norm_qParam, hτ1']
    apply Real.exp_le_exp.2
    have : -2 * Real.pi * τ.im ≤ -2 * Real.pi * s := by nlinarith [Real.pi_pos]
    exact div_le_div_of_nonneg_right this hNr.le
  have hev : ∀ᶠ τ : ℍ in atImInfty, s ≤ τ.im := (atImInfty_mem _).2 ⟨s, fun z hz ↦ hz⟩
  have hlim : Tendsto (fun τ : ℍ ↦ ∑' n, a n * Periodic.qParam N τ ^ n) atImInfty
      (𝓝 (∑' n, (Pi.single 0 (a 0) : ℕ → ℂ) n)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun n ↦ ‖a n‖ * R ^ n) s1 ?_ ?_
    · intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have := ((UpperHalfPlane.qParam_tendsto_atImInfty (h := N) hNr).pow n).const_mul (a n)
        rw [zero_pow hn.ne', mul_zero] at this
        simpa [Pi.single_eq_of_ne hn.ne'] using this
    · filter_upwards [hev] with τ hτ n
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hmono τ hτ) n)
        (norm_nonneg _)
  have hv : ∑' n, (Pi.single 0 (a 0) : ℕ → ℂ) n = a 0 := by
    rw [tsum_eq_single 0 fun n hn ↦ Pi.single_eq_of_ne hn _]; simp
  rw [hv] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev] with τ hτ
  exact (hT τ (lt_of_lt_of_le hsT hτ)).2.tsum_eq
end RamanujanPetersson.Kronecker
end
end

-- RamanujanPetersson.ModularForms.Kronecker.JQExp
section
noncomputable section
namespace RamanujanPetersson.Kronecker
open Filter Topology Metric
open Polynomial hiding bernoulli
def IntTaylor (f : ℂ → ℂ) : Prop :=
  ∀ n : ℕ, ∃ m : ℤ, ((n.factorial : ℂ))⁻¹ * iteratedDeriv n f 0 = m
theorem tendsto_iteratedDeriv_of_tendstoLocallyUniformlyOn {ι : Type*} {l : Filter ι}
    {F : ι → ℂ → ℂ} {g : ℂ → ℂ} (hF : ∀ i, DifferentiableOn ℂ (F i) (ball 0 1))
    (h : TendstoLocallyUniformlyOn F g l (ball 0 1)) (n : ℕ) :
    Tendsto (fun i ↦ iteratedDeriv n (F i) 0) l (𝓝 (iteratedDeriv n g 0)) := by
  induction n generalizing F g with
  | zero => simpa using h.tendsto_at (mem_ball_self one_pos)
  | succ n ih =>
    simp_rw [iteratedDeriv_succ']
    exact ih (F := fun i ↦ deriv (F i)) (g := deriv g)
      (fun i ↦ (hF i).deriv isOpen_ball) (h.deriv (.of_forall hF) isOpen_ball)
theorem IntTaylor.of_tendstoLocallyUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℂ} {g : ℂ → ℂ} (hF : ∀ i, DifferentiableOn ℂ (F i) (ball 0 1))
    (hint : ∀ i, IntTaylor (F i)) (h : TendstoLocallyUniformlyOn F g l (ball 0 1)) :
    IntTaylor g := by
  intro n
  have ht := (tendsto_iteratedDeriv_of_tendstoLocallyUniformlyOn hF h n).const_mul
    ((n.factorial : ℂ))⁻¹
  have hc : IsClosed (Set.range ((↑) : ℤ → ℂ)) := Complex.isClosed_range_intCast
  obtain ⟨m, hm⟩ := hc.mem_of_tendsto ht
    (.of_forall fun i ↦ by obtain ⟨m, hm⟩ := hint i n; exact ⟨m, hm.symm⟩)
  exact ⟨m, hm.symm⟩
theorem intTaylor_polynomial (p : ℤ[X]) :
    IntTaylor (fun q ↦ (p.map (Int.castRingHom ℂ)).eval q) := by
  intro n
  set p' := p.map (Int.castRingHom ℂ)
  have key : ∀ n : ℕ, iteratedDeriv n (fun q ↦ p'.eval q) =
      fun q ↦ (derivative^[n] p').eval q := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      ext q
      simp [Function.iterate_succ_apply', Polynomial.deriv]
  refine ⟨p.coeff n, ?_⟩
  rw [key]
  change _ * (eval 0 _) = _
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp [p', Nat.descFactorial_self, Nat.factorial_ne_zero]
theorem tendstoLocallyUniformlyOn_prod_one_sub_pow_pow (k : ℕ) :
    TendstoLocallyUniformlyOn (fun (I : Finset ℕ) (q : ℂ) ↦ ∏ i ∈ I, (1 - q ^ (i + 1)) ^ k)
      (fun q ↦ ∏' i : ℕ, (1 - q ^ (i + 1)) ^ k) atTop (ball 0 1) := by
  have h1 := ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
  have hc : ContinuousOn (fun q : ℂ ↦ ∏' i : ℕ, (1 - q ^ (i + 1))) (ball 0 1) :=
    ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn
  have h2 : ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun (I : Finset ℕ) (q : ℂ) ↦ (∏ i ∈ I, (1 - q ^ (i + 1))) ^ k)
      (fun q ↦ (∏' i : ℕ, (1 - q ^ (i + 1))) ^ k) atTop (ball 0 1) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero]
      rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
      exact fun _ _ ↦ tendsto_const_uniformity
    | succ k ih =>
      simp_rw [pow_succ]
      exact ih.mul₀ h1 (hc.pow k) hc
  have h3 := h2 k
  simp only [← Finset.prod_pow] at h3
  refine h3.congr_right fun q hq ↦ ?_
  exact ((ModularForm.multipliable_one_sub_pow (by simpa using hq)).tprod_pow k).symm
def etaProd (q : ℂ) : ℂ := ∏' i : ℕ, (1 - q ^ (i + 1)) ^ 24
theorem etaProd_zero : etaProd 0 = 1 := by simp [etaProd]
theorem differentiableOn_etaProd : DifferentiableOn ℂ etaProd (ball 0 1) :=
  ModularForm.differentiableOn_tprod_one_sub_pow_pow 24
theorem intTaylor_etaProd : IntTaylor etaProd := by
  have hpoly : ∀ I : Finset ℕ, (fun q : ℂ ↦ ∏ i ∈ I, (1 - q ^ (i + 1)) ^ 24) =
      fun q ↦ ((∏ i ∈ I, (1 - (X : ℤ[X]) ^ (i + 1)) ^ 24).map (Int.castRingHom ℂ)).eval q := by
    intro I; ext q; simp [Polynomial.map_prod, Polynomial.eval_prod]
  refine IntTaylor.of_tendstoLocallyUniformlyOn (l := atTop)
    (F := fun (I : Finset ℕ) (q : ℂ) ↦ ∏ i ∈ I, (1 - q ^ (i + 1)) ^ 24) (fun I ↦ ?_) (fun I ↦ ?_)
    (tendstoLocallyUniformlyOn_prod_one_sub_pow_pow 24)
  · rw [hpoly I]; exact (Polynomial.differentiable _).differentiableOn
  · have := intTaylor_polynomial (∏ i ∈ I, (1 - (X : ℤ[X]) ^ (i + 1)) ^ 24)
    rwa [← hpoly I] at this
open UpperHalfPlane ModularForm EisensteinSeries Function
open scoped Manifold
open scoped MatrixGroups
def uF (τ : ℍ) : ℂ := etaProd (Periodic.qParam 1 τ)
theorem discriminant_eq_qParam_mul (τ : ℍ) :
    ModularForm.discriminant τ = Periodic.qParam 1 τ * uF τ := by
  rw [ModularForm.discriminant_eq_q_prod]; rfl
theorem uF_ne_zero (τ : ℍ) : uF τ ≠ 0 := fun h ↦
  ModularForm.discriminant_ne_zero τ (by rw [discriminant_eq_qParam_mul, h, mul_zero])
theorem periodic_uF : Function.Periodic (uF ∘ ofComplex) 1 := by
  refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
  simp only [uF]
  congr 1
  simp [Periodic.qParam, mul_add, Complex.exp_add]
theorem mdifferentiable_uF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) uF := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have : DifferentiableOn ℂ (fun z : ℂ ↦ etaProd (Periodic.qParam 1 z)) {z | 0 < z.im} :=
    differentiableOn_etaProd.comp Periodic.differentiable_qParam.differentiableOn
      fun z hz ↦ by simpa using Periodic.norm_qParam_lt_one one_pos hz
  refine this.congr fun z hz ↦ ?_
  simp [uF, ofComplex_apply_of_im_pos hz]
theorem tendsto_uF : Tendsto uF atImInfty (𝓝 1) :=
  ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow
theorem isBoundedAtImInfty_uF : IsBoundedAtImInfty uF :=
  tendsto_uF.isBigO_one ℝ
theorem cuspFunction_uF_eqOn : Set.EqOn (cuspFunction 1 uF) etaProd (ball 0 1) := by
  have hA := analyticAt_cuspFunction_zero one_pos periodic_uF mdifferentiable_uF
    isBoundedAtImInfty_uF
  have hne : ∀ q ∈ ball (0 : ℂ) 1, q ≠ 0 → cuspFunction 1 uF q = etaProd q := by
    intro q hq hq0
    have him := Periodic.im_invQParam_pos_of_norm_lt_one one_pos
      (by simpa [dist_zero_right] using hq) hq0
    simp [cuspFunction, Periodic.cuspFunction_eq_of_ne_zero 1 _ hq0,
      ofComplex_apply_of_im_pos him, uF, Periodic.qParam_right_inv one_ne_zero hq0]
  intro q hq
  by_cases hq0 : q = 0
  · subst hq0
    have hP : ContinuousAt etaProd 0 :=
      differentiableOn_etaProd.continuousOn.continuousAt (ball_mem_nhds 0 one_pos)
    have h1 : Tendsto (cuspFunction 1 uF) (𝓝[≠] 0) (𝓝 (etaProd 0)) :=
      (hP.tendsto.mono_left nhdsWithin_le_nhds).congr' (by
        filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds (0 : ℂ) one_pos),
          self_mem_nhdsWithin] with x hx hx0
        exact (hne x hx.2 hx0).symm)
    exact tendsto_nhds_unique (hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h1
  · exact hne q hq hq0
theorem exists_intCast_coeff_qExpansion_uF (n : ℕ) :
    ∃ m : ℤ, (qExpansion 1 uF).coeff n = m := by
  have h : cuspFunction 1 uF =ᶠ[𝓝 0] etaProd :=
    Filter.eventuallyEq_of_mem (ball_mem_nhds 0 one_pos) cuspFunction_uF_eqOn
  rw [qExpansion_coeff, h.iteratedDeriv_eq]
  exact intTaylor_etaProd n
theorem qExpansion_uF_coeff_zero : (qExpansion 1 uF).coeff 0 = 1 := by
  have h : cuspFunction 1 uF =ᶠ[𝓝 0] etaProd :=
    Filter.eventuallyEq_of_mem (ball_mem_nhds 0 one_pos) cuspFunction_uF_eqOn
  simp [qExpansion_coeff, h.iteratedDeriv_eq, etaProd_zero]
def wF (τ : ℍ) : ℂ := E₄ τ ^ 3 / uF τ
theorem wF_eq (τ : ℍ) : wF τ = Periodic.qParam 1 τ * jFun τ := by
  have := Periodic.qParam_ne_zero (h := 1) (τ : ℂ)
  simp only [wF, jFun, discriminant_eq_qParam_mul]
  field_simp [uF_ne_zero τ]
theorem periodic_wF : Function.Periodic (wF ∘ ofComplex) 1 := by
  have hE := SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL
  intro z
  have h1 := hE z
  have h2 := periodic_uF z
  simp only [comp_apply, Complex.ofReal_one] at h1 h2 ⊢
  simp only [wF, h1, h2]
theorem mdifferentiable_wF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) wF := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hE := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)
  have hU := UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_uF
  exact (hE.pow 3).div hU fun z hz ↦ uF_ne_zero (ofComplex z)
theorem tendsto_wF : Tendsto wF atImInfty (𝓝 1) := by
  have := ((tendsto_E_atImInfty (k := 4)).pow 3).div tendsto_uF one_ne_zero
  rw [one_pow, div_one] at this
  exact this.congr fun τ ↦ by simp [wF]
theorem isBoundedAtImInfty_wF : IsBoundedAtImInfty wF :=
  tendsto_wF.isBigO_one ℝ
theorem coe_E₄_pow_three : ((E₄ : ℍ → ℂ) ^ 3) = wF * uF := by
  ext τ
  simp [wF, uF_ne_zero τ]
theorem bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four,
    div_eq_mul_inv, neg_one_mul]
theorem exists_intCast_coeff_qExpansion_E₄ (n : ℕ) :
    ∃ m : ℤ, (qExpansion 1 E₄).coeff n = m := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨1, by simp [E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩]⟩
  · refine ⟨240 * ArithmeticFunction.sigma 3 n, ?_⟩
    have := E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ n
    simp only [hn, ite_false, bernoulli_four_eq] at this
    rw [E₄, this]
    push_cast
    norm_num
theorem exists_map_of_intCast_coeff (p : PowerSeries ℂ) (h : ∀ n, ∃ m : ℤ, p.coeff n = m) :
    ∃ p' : PowerSeries ℤ, p'.map (Int.castRingHom ℂ) = p := by
  choose f hf using h
  refine ⟨PowerSeries.mk f, ?_⟩
  ext n
  simp [hf]
theorem qExpansion_E₄_pow_three :
    (qExpansion 1 E₄) ^ 3 = qExpansion 1 wF * qExpansion 1 uF := by
  have hw := analyticAt_cuspFunction_zero one_pos periodic_wF mdifferentiable_wF
    isBoundedAtImInfty_wF
  have hu := analyticAt_cuspFunction_zero one_pos periodic_uF mdifferentiable_uF
    isBoundedAtImInfty_uF
  have h3 := ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL E₄ 3
  rw [ModularForm.coe_pow] at h3
  rw [← h3, coe_E₄_pow_three, UpperHalfPlane.qExpansion_mul hw hu]
theorem exists_intCast_coeff_qExpansion_wF (n : ℕ) :
    ∃ m : ℤ, (qExpansion 1 wF).coeff n = m := by
  obtain ⟨e, he⟩ := exists_map_of_intCast_coeff _ exists_intCast_coeff_qExpansion_E₄
  obtain ⟨u, hu⟩ := exists_map_of_intCast_coeff _ exists_intCast_coeff_qExpansion_uF
  have hu0 : PowerSeries.constantCoeff u = 1 := by
    have := qExpansion_uF_coeff_zero
    rw [← hu, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
    simpa using this
  have hu1 : u * PowerSeries.invOfUnit u 1 = 1 :=
    PowerSeries.mul_invOfUnit u 1 (by simpa using hu0)
  have hne : qExpansion 1 uF ≠ 0 := fun h ↦ by
    have := qExpansion_uF_coeff_zero
    simp [h] at this
  have key : (e ^ 3 * PowerSeries.invOfUnit u 1).map (Int.castRingHom ℂ) = qExpansion 1 wF := by
    refine mul_right_cancel₀ hne ?_
    rw [← qExpansion_E₄_pow_three, ← he, ← hu, ← map_pow, ← map_mul, mul_assoc, mul_comm _ u,
      hu1, mul_one]
  refine ⟨(e ^ 3 * PowerSeries.invOfUnit u 1).coeff n, ?_⟩
  rw [← key, PowerSeries.coeff_map]
  simp
theorem qExpansion_wF_coeff_zero : (qExpansion 1 wF).coeff 0 = 1 := by
  have h := congrArg (PowerSeries.constantCoeff) qExpansion_E₄_pow_three
  simp only [map_pow, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩] at h
  rw [qExpansion_uF_coeff_zero] at h
  simpa using h.symm
theorem exists_hasQExp_jFun :
    ∃ c : ℕ → ℂ, HasQExp (⊥ : Subring ℂ) 1 1 c jFun ∧ c 0 = 1 := by
  refine ⟨fun n ↦ (qExpansion 1 wF).coeff n, ⟨fun n ↦ ?_, 0, fun τ _ ↦ ?_⟩,
    qExpansion_wF_coeff_zero⟩
  · obtain ⟨m, hm⟩ := exists_intCast_coeff_qExpansion_wF n
    exact Subring.mem_bot.2 ⟨m, hm.symm⟩
  · have hs := UpperHalfPlane.hasSum_qExpansion one_pos periodic_wF mdifferentiable_wF
      isBoundedAtImInfty_wF τ
    constructor
    · simpa [norm_smul] using hs.summable.norm
    · rw [wF_eq] at hs
      simpa [smul_eq_mul] using hs
end RamanujanPetersson.Kronecker
end
end

-- RamanujanPetersson.ModularForms.Kronecker.Cosets
section
noncomputable section
open UpperHalfPlane
open Matrix hiding mul_inv_rev
open scoped MatrixGroups
namespace RamanujanPetersson.Kronecker
def primCosetReps (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1))).filter
    fun x ↦ x.1 * x.2.2 = N ∧ x.2.1 < x.2.2 ∧ Nat.gcd (Nat.gcd x.1 x.2.1) x.2.2 = 1
def cosetMatrix (x : ℕ × ℕ × ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(x.1 : ℝ), x.2.1; 0, x.2.2]
def cosetMap (x : ℕ × ℕ × ℕ) (τ : ℍ) : ℍ :=
  if h : (cosetMatrix x).det ≠ 0 then GeneralLinearGroup.mkOfDetNeZero (cosetMatrix x) h • τ
  else τ
def hermInt (x : ℕ × ℕ × ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(x.1 : ℤ), x.2.1; 0, x.2.2]
def IsPrimMat (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∀ k : ℤ, (∀ i j, k ∣ M i j) → IsUnit k
theorem cosetMatrix_eq (x : ℕ × ℕ × ℕ) : cosetMatrix x = (hermInt x).map (Int.cast : ℤ → ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cosetMatrix, hermInt]
theorem det_cosetMatrix (x : ℕ × ℕ × ℕ) : (cosetMatrix x).det = (x.1 : ℝ) * x.2.2 := by
  simp [cosetMatrix, Matrix.det_fin_two_of]
theorem cosetMap_eq {x : ℕ × ℕ × ℕ} (h : (cosetMatrix x).det ≠ 0) (τ : ℍ) :
    cosetMap x τ = GeneralLinearGroup.mkOfDetNeZero (cosetMatrix x) h • τ := by
  simp [cosetMap, h]
theorem coe_cosetMap {x : ℕ × ℕ × ℕ} (ha : 0 < x.1) (hd : 0 < x.2.2) (τ : ℍ) :
    (cosetMap x τ : ℂ) = ((x.1 : ℂ) * τ + x.2.1) / x.2.2 := by
  have h : (cosetMatrix x).det ≠ 0 := by
    rw [det_cosetMatrix]; positivity
  rw [cosetMap_eq h, coe_smul_of_det_pos]
  · simp [num, denom, cosetMatrix]
  · simp only [GeneralLinearGroup.det, coe_units_inv, det_nonsing_inv, Ring.inverse_eq_inv',
      MonoidHom.coe_mk, OneHom.coe_mk, GeneralLinearGroup.val_mkOfDetNeZero, det_cosetMatrix,
      mul_inv_rev]
    positivity
theorem mem_primCosetReps_iff {N : ℕ} [NeZero N] {x : ℕ × ℕ × ℕ} :
    x ∈ primCosetReps N ↔
      x.1 * x.2.2 = N ∧ x.2.1 < x.2.2 ∧ Nat.gcd (Nat.gcd x.1 x.2.1) x.2.2 = 1 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  simp only [primCosetReps, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro ⟨h1, h2, h3⟩
    have ha : x.1 ≤ N := Nat.le_of_dvd hN ⟨_, h1.symm⟩
    have hd : x.2.2 ≤ N := Nat.le_of_dvd hN ⟨x.1, by rw [← h1, mul_comm]⟩
    exact ⟨⟨by omega, by omega, by omega⟩, h1, h2, h3⟩
theorem pos_of_mem_primCosetReps {N : ℕ} [NeZero N] {x : ℕ × ℕ × ℕ} (hx : x ∈ primCosetReps N) :
    0 < x.1 ∧ 0 < x.2.2 := by
  rw [mem_primCosetReps_iff] at hx
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  constructor <;> (apply Nat.pos_of_ne_zero; rintro h; rw [h] at hx; simp at hx)
  omega
theorem det_hermInt (x : ℕ × ℕ × ℕ) : (hermInt x).det = (x.1 : ℤ) * x.2.2 := by
  simp [hermInt, Matrix.det_fin_two_of]
theorem isPrimMat_hermInt {N : ℕ} [NeZero N] {x : ℕ × ℕ × ℕ} (hx : x ∈ primCosetReps N) :
    IsPrimMat (hermInt x) := by
  rw [mem_primCosetReps_iff] at hx
  intro k hk
  have h1 := hk 0 0
  have h2 := hk 0 1
  have h3 := hk 1 1
  simp only [hermInt, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
    cons_val_one] at h1 h2 h3
  rw [Int.isUnit_iff_natAbs_eq]
  have : k.natAbs ∣ 1 := by
    rw [← hx.2.2]
    exact Nat.dvd_gcd (Nat.dvd_gcd (by simpa using Int.natAbs_dvd_natAbs.2 h1)
      (by simpa using Int.natAbs_dvd_natAbs.2 h2)) (by simpa using Int.natAbs_dvd_natAbs.2 h3)
  exact Nat.dvd_one.1 this
theorem dvd_entries_mul_left {k : ℤ} (A B : Matrix (Fin 2) (Fin 2) ℤ) (h : ∀ i j, k ∣ B i j) :
    ∀ i j, k ∣ (A * B) i j := by
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact dvd_add (Dvd.dvd.mul_left (h _ _) _) (Dvd.dvd.mul_left (h _ _) _)
theorem dvd_entries_mul_right {k : ℤ} (A B : Matrix (Fin 2) (Fin 2) ℤ) (h : ∀ i j, k ∣ A i j) :
    ∀ i j, k ∣ (A * B) i j := by
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact dvd_add (Dvd.dvd.mul_right (h _ _) _) (Dvd.dvd.mul_right (h _ _) _)
theorem coe_inv_mul (γ : SL(2, ℤ)) :
    ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * γ = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
theorem coe_mul_inv (γ : SL(2, ℤ)) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ) * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
theorem IsPrimMat.mul_left {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsPrimMat M) (γ : SL(2, ℤ)) :
    IsPrimMat ((γ : Matrix (Fin 2) (Fin 2) ℤ) * M) := by
  intro k hk
  apply hM k
  have hM' : M =
      ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * ((γ : Matrix (Fin 2) (Fin 2) ℤ) * M) := by
    rw [← Matrix.mul_assoc, coe_inv_mul, Matrix.one_mul]
  rw [hM']
  exact dvd_entries_mul_left _ _ hk
theorem IsPrimMat.mul_right {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsPrimMat M) (γ : SL(2, ℤ)) :
    IsPrimMat (M * (γ : Matrix (Fin 2) (Fin 2) ℤ)) := by
  intro k hk
  apply hM k
  have hM' : M =
      (M * (γ : Matrix (Fin 2) (Fin 2) ℤ)) * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [Matrix.mul_assoc, coe_mul_inv, Matrix.mul_one]
  rw [hM']
  exact dvd_entries_mul_right _ _ hk
theorem eq_of_mul_hermInt_eq {N : ℕ} [NeZero N] {x y : ℕ × ℕ × ℕ} (hx : x ∈ primCosetReps N)
    (hy : y ∈ primCosetReps N) {γ δ : SL(2, ℤ)}
    (h : (γ : Matrix (Fin 2) (Fin 2) ℤ) * hermInt x = (δ : Matrix (Fin 2) (Fin 2) ℤ) * hermInt y) :
    x = y := by
  have hx' := pos_of_mem_primCosetReps hx
  have hy' := pos_of_mem_primCosetReps hy
  rw [mem_primCosetReps_iff] at hx hy
  set ε : SL(2, ℤ) := δ⁻¹ * γ with hε
  have h2 : (ε : Matrix (Fin 2) (Fin 2) ℤ) * hermInt x = hermInt y := by
    have := congrArg (fun A => ((δ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * A) h
    simp only [← Matrix.mul_assoc, coe_inv_mul, Matrix.one_mul] at this
    rw [hε, Matrix.SpecialLinearGroup.coe_mul]
    exact this
  have hdet := ε.2
  rw [Matrix.det_fin_two] at hdet
  have e00 : ε 0 0 * x.1 = y.1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hermInt] using congrFun (congrFun h2 0) 0
  have e01 : ε 0 0 * x.2.1 + ε 0 1 * x.2.2 = y.2.1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hermInt] using congrFun (congrFun h2 0) 1
  have e10 : ε 1 0 = 0 ∨ x.1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hermInt] using congrFun (congrFun h2 1) 0
  have e11 : ε 1 0 * x.2.1 + ε 1 1 * x.2.2 = y.2.2 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hermInt] using congrFun (congrFun h2 1) 1
  have ha : (0 : ℤ) < x.1 := by exact_mod_cast hx'.1
  have hd : (0 : ℤ) < x.2.2 := by exact_mod_cast hx'.2
  have ha' : (0 : ℤ) < y.1 := by exact_mod_cast hy'.1
  have hr : ε 1 0 = 0 := by
    rcases e10 with h | h
    · exact h
    · omega
  rw [hr] at hdet
  have hp : ε 0 0 = 1 := by
    have h1 : ε 0 0 * ε 1 1 = 1 := by linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h
    · exact h
    · rw [h] at e00; omega
  have hs : ε 1 1 = 1 := by
    have h1 : ε 0 0 * ε 1 1 = 1 := by linarith
    rw [hp] at h1; linarith
  rw [hr, hs] at e11
  rw [hp] at e00 e01
  have hb : (y.2.1 : ℤ) = x.2.1 + ε 0 1 * x.2.2 := by linarith
  have hdd : (y.2.2 : ℤ) = x.2.2 := by linarith
  have hxb : (x.2.1 : ℤ) < x.2.2 := by exact_mod_cast hx.2.1
  have hyb : (y.2.1 : ℤ) < y.2.2 := by exact_mod_cast hy.2.1
  have hyb0 : (0 : ℤ) ≤ y.2.1 := by positivity
  have hxb0 : (0 : ℤ) ≤ x.2.1 := by positivity
  have hq : ε 0 1 = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · nlinarith
    · nlinarith
  rw [hq] at hb
  have h1 : x.1 = y.1 := by omega
  have h2 : x.2.1 = y.2.1 := by omega
  have h3 : x.2.2 = y.2.2 := by omega
  exact Prod.ext h1 (Prod.ext h2 h3)
theorem gcd_eq_one_of_isPrimMat_hermInt {x : ℕ × ℕ × ℕ} (h : IsPrimMat (hermInt x)) :
    Nat.gcd (Nat.gcd x.1 x.2.1) x.2.2 = 1 := by
  have := h ((Nat.gcd (Nat.gcd x.1 x.2.1) x.2.2 : ℕ) : ℤ) (by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [hermInt, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, dvd_zero]
    · exact_mod_cast (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    · exact_mod_cast (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    · exact_mod_cast Nat.gcd_dvd_right _ _)
  simpa [Int.isUnit_iff_natAbs_eq] using this
theorem exists_hermInt (N : ℕ) [NeZero N] (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = N)
    (hprim : IsPrimMat M) :
    ∃ x ∈ primCosetReps N, ∃ γ : SL(2, ℤ), M = (γ : Matrix (Fin 2) (Fin 2) ℤ) * hermInt x := by
  have hN : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨c', hc⟩ : ((Int.gcd (M 0 0) (M 1 0) : ℕ) : ℤ) ∣ M 0 0 := Int.gcd_dvd_left _ _
  obtain ⟨e', he⟩ : ((Int.gcd (M 0 0) (M 1 0) : ℕ) : ℤ) ∣ M 1 0 := Int.gcd_dvd_right _ _
  have hbez := Int.gcd_eq_gcd_ab (M 0 0) (M 1 0)
  set g : ℕ := Int.gcd (M 0 0) (M 1 0) with hg
  set u := Int.gcdA (M 0 0) (M 1 0)
  set v := Int.gcdB (M 0 0) (M 1 0)
  have hgpos : (0 : ℤ) < g := by
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · exfalso
      rw [h0] at hc he
      simp only [Nat.cast_zero, zero_mul] at hc he
      rw [Matrix.det_fin_two, hc, he] at hdet
      simp at hdet
      omega
    · exact_mod_cast h0
  have hu : u * c' + v * e' = 1 := by
    apply mul_left_cancel₀ hgpos.ne'
    calc (g : ℤ) * (u * c' + v * e') = u * (g * c') + v * (g * e') := by ring
      _ = u * M 0 0 + v * M 1 0 := by rw [← hc, ← he]
      _ = g * 1 := by linarith
  set b0 := u * M 0 1 + v * M 1 1 with hb0
  set d0 := -e' * M 0 1 + c' * M 1 1 with hd0
  set k := b0 / d0 with hk
  let A : SL(2, ℤ) := ⟨!![u + k * e', v - k * c'; -e', c'], by
    rw [Matrix.det_fin_two_of]; linear_combination hu⟩
  have hAM : (A : Matrix (Fin 2) (Fin 2) ℤ) * M = !![(g : ℤ), b0 - d0 * k; 0, d0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_zero, Fin.sum_univ_two,
      cons_val_one, hb0, hd0, neg_mul, A]
    all_goals (try rw [hc, he])
    all_goals first | ring1 | linear_combination (g : ℤ) * hu
  have hdetH : (g : ℤ) * d0 = N := by
    have := congrArg Matrix.det hAM
    rw [Matrix.det_mul, A.2, one_mul, hdet, Matrix.det_fin_two_of] at this
    linarith
  have hd0pos : 0 < d0 := by
    by_contra hneg
    push Not at hneg
    nlinarith
  have hbnn : 0 ≤ b0 - d0 * k := by
    rw [hk, ← Int.emod_def]; exact Int.emod_nonneg _ hd0pos.ne'
  have hblt : b0 - d0 * k < d0 := by
    rw [hk, ← Int.emod_def]; exact Int.emod_lt_of_pos _ hd0pos
  have hH : hermInt (g, (b0 - d0 * k).toNat, d0.toNat) = !![(g : ℤ), b0 - d0 * k; 0, d0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hermInt, Int.toNat_of_nonneg hbnn,
      Int.toNat_of_nonneg hd0pos.le]
  have hprimH : IsPrimMat (hermInt (g, (b0 - d0 * k).toNat, d0.toNat)) := by
    rw [hH, ← hAM]; exact hprim.mul_left A
  refine ⟨(g, (b0 - d0 * k).toNat, d0.toNat), ?_, A⁻¹, ?_⟩
  · rw [mem_primCosetReps_iff]
    refine ⟨?_, ?_, gcd_eq_one_of_isPrimMat_hermInt hprimH⟩
    · have : ((g * d0.toNat : ℕ) : ℤ) = N := by
        push_cast; rw [Int.toNat_of_nonneg hd0pos.le]; exact hdetH
      exact_mod_cast this
    · simp only; omega
  · rw [hH, ← hAM, ← Matrix.mul_assoc, coe_inv_mul, Matrix.one_mul]
theorem det_cosetMatrix_ne_zero {N : ℕ} [NeZero N] {x : ℕ × ℕ × ℕ} (hx : x ∈ primCosetReps N) :
    (cosetMatrix x).det ≠ 0 := by
  have := pos_of_mem_primCosetReps hx
  rw [det_cosetMatrix]; have : (0 : ℝ) < x.1 := by exact_mod_cast this.1
  have : (0 : ℝ) < x.2.2 := by exact_mod_cast (pos_of_mem_primCosetReps hx).2
  positivity
theorem coe_toGL_map (γ : SL(2, ℤ)) :
    (((γ : GL (Fin 2) ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp
theorem coe_mkOfDetNeZero {A : Matrix (Fin 2) (Fin 2) ℝ} (h : A.det ≠ 0) :
    ((GeneralLinearGroup.mkOfDetNeZero A h : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = A := rfl
theorem coe_mul_cosetGL {N : ℕ} [NeZero N] {x : ℕ × ℕ × ℕ} (hx : x ∈ primCosetReps N)
    (γ : SL(2, ℤ)) :
    (((γ : GL (Fin 2) ℝ) * GeneralLinearGroup.mkOfDetNeZero (cosetMatrix x)
        (det_cosetMatrix_ne_zero hx) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) * hermInt x).map (Int.cast : ℤ → ℝ) := by
  rw [Units.val_mul, coe_toGL_map, coe_mkOfDetNeZero, cosetMatrix_eq]
  exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm
theorem coe_cosetGL_mul {N : ℕ} [NeZero N] {x : ℕ × ℕ × ℕ} (hx : x ∈ primCosetReps N)
    (γ : SL(2, ℤ)) :
    ((GeneralLinearGroup.mkOfDetNeZero (cosetMatrix x) (det_cosetMatrix_ne_zero hx) *
        (γ : GL (Fin 2) ℝ) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (hermInt x * (γ : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.cast : ℤ → ℝ) := by
  rw [Units.val_mul, coe_toGL_map, coe_mkOfDetNeZero, cosetMatrix_eq]
  exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm
theorem cosetMap_smul_eq {N : ℕ} [NeZero N] {x y : ℕ × ℕ × ℕ} (hx : x ∈ primCosetReps N)
    (hy : y ∈ primCosetReps N) {γ γ' : SL(2, ℤ)}
    (h : hermInt x * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (γ' : Matrix (Fin 2) (Fin 2) ℤ) * hermInt y)
    (τ : ℍ) : cosetMap x (γ • τ) = γ' • cosetMap y τ := by
  rw [cosetMap_eq (det_cosetMatrix_ne_zero hx), cosetMap_eq (det_cosetMatrix_ne_zero hy),
    ModularGroup.sl_moeb, ModularGroup.sl_moeb, ← mul_smul, ← mul_smul]
  congr 1
  apply Units.ext
  rw [coe_cosetGL_mul hx, coe_mul_cosetGL hy, h]
theorem exists_step {N : ℕ} [NeZero N] {x : ℕ × ℕ × ℕ} (hx : x ∈ primCosetReps N)
    (γ : SL(2, ℤ)) :
    ∃ y ∈ primCosetReps N, ∃ γ' : SL(2, ℤ),
      hermInt x * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
        (γ' : Matrix (Fin 2) (Fin 2) ℤ) * hermInt y := by
  have hdet : (hermInt x * (γ : Matrix (Fin 2) (Fin 2) ℤ)).det = N := by
    rw [Matrix.det_mul, det_hermInt, γ.2, mul_one]
    exact_mod_cast (mem_primCosetReps_iff.1 hx).1
  obtain ⟨y, hy, γ', h⟩ := exists_hermInt N _ hdet ((isPrimMat_hermInt hx).mul_right γ)
  exact ⟨y, hy, γ', h⟩
theorem exists_equiv_cosetMap_smul (N : ℕ) [NeZero N] (γ : SL(2, ℤ)) :
    ∃ σ : primCosetReps N ≃ primCosetReps N, ∀ (x : primCosetReps N) (τ : ℍ),
      ∃ γ' : SL(2, ℤ), cosetMap x (γ • τ) = γ' • cosetMap (σ x) τ := by
  choose y hy γ' h using fun x : primCosetReps N => exists_step x.2 γ
  let f : primCosetReps N → primCosetReps N := fun x => ⟨y x, hy x⟩
  have hinj : Function.Injective f := by
    intro x1 x2 hf
    have hy12 : y x1 = y x2 := congrArg Subtype.val hf
    have h1 := h x1
    have h2 := h x2
    rw [hy12] at h1
    have h3 : ((γ' x1 * (γ' x2)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * hermInt x2.1 *
        (γ : Matrix (Fin 2) (Fin 2) ℤ) = hermInt x1.1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [h1, Matrix.mul_assoc, h2, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc ((γ' x2)⁻¹ : SL(2, ℤ)).1, coe_inv_mul, Matrix.one_mul]
    have h4 := congrArg (· * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) h3
    simp only [Matrix.mul_assoc, coe_mul_inv, Matrix.mul_one] at h4
    have h5 : ((γ' x1 * (γ' x2)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * hermInt x2.1 =
        ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * hermInt x1.1 := by
      rw [h4, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
    exact (Subtype.ext (eq_of_mul_hermInt_eq x2.2 x1.2 h5)).symm
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), fun x τ => ?_⟩
  exact ⟨γ' x, cosetMap_smul_eq x.2 (hy x) (h x) τ⟩
theorem exists_cosetMap_eq_smul_of_fixed {N : ℕ} [NeZero N] (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : M.det = N) (hprim : ∀ k : ℤ, (∀ i j, k ∣ M i j) → IsUnit k) (τ : ℍ)
    (hfix : (M 0 0 : ℂ) * τ + M 0 1 = τ * ((M 1 0 : ℂ) * τ + M 1 1)) :
    ∃ x ∈ primCosetReps N, ∃ γ : SL(2, ℤ), cosetMap x τ = γ • τ := by
  obtain ⟨x, hx, γ, hM⟩ := exists_hermInt N M hdet hprim
  refine ⟨x, hx, γ⁻¹, ?_⟩
  rw [eq_inv_smul_iff, cosetMap_eq (det_cosetMatrix_ne_zero hx), ModularGroup.sl_moeb, ← mul_smul]
  set P : GL (Fin 2) ℝ := (γ : GL (Fin 2) ℝ) * GeneralLinearGroup.mkOfDetNeZero (cosetMatrix x)
      (det_cosetMatrix_ne_zero hx) with hPdef
  have hP : (P : Matrix (Fin 2) (Fin 2) ℝ) = M.map (Int.cast : ℤ → ℝ) := by
    rw [hPdef, coe_mul_cosetGL hx, ← hM]
  have hpos : 0 < P.det.val := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hP]
    have : (M.map (Int.cast : ℤ → ℝ)).det = (N : ℝ) := by
      have := RingHom.map_det (Int.castRingHom ℝ) M
      simp only [eq_intCast, RingHom.mapMatrix_apply, Int.coe_castRingHom, hdet] at this
      rw [← this]; simp
    rw [this]
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  ext
  rw [coe_smul_of_det_pos hpos, num, denom, hP, div_eq_iff]
  · simpa [mul_comm] using hfix
  · have := denom_ne_zero P τ
    simpa [denom, hP] using this
end RamanujanPetersson.Kronecker
end
end

-- RamanujanPetersson.ModularForms.Kronecker.CosetQExp
section
noncomputable section
open UpperHalfPlane
namespace RamanujanPetersson.Kronecker
abbrev algInt : Subring ℂ := (integralClosure ℤ ℂ).toSubring
theorem mem_algInt_iff {z : ℂ} : z ∈ algInt ↔ IsIntegral ℤ z := Iff.rfl
def zeta (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
theorem zeta_pow_mem_algInt {d : ℕ} (hd : 0 < d) (m : ℕ) : zeta d ^ m ∈ algInt := by
  rw [mem_algInt_iff]
  exact ((Complex.isPrimitiveRoot_exp d hd.ne').isIntegral hd).pow m
theorem zeta_pow_self {d : ℕ} (hd : 0 < d) : zeta d ^ d = 1 :=
  (Complex.isPrimitiveRoot_exp d hd.ne').pow_eq_one
theorem norm_zeta (d : ℕ) : ‖zeta d‖ = 1 := by
  unfold zeta
  rw [Complex.norm_exp]
  simp [Complex.div_re, Complex.normSq]
theorem inv_zeta_pow {d : ℕ} (hd : 0 < d) (b : ℕ) (hb : b ≤ b * d) :
    (zeta d ^ b)⁻¹ = zeta d ^ (b * d - b) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add, Nat.add_sub_cancel' hb, pow_mul', zeta_pow_self hd, one_pow]
theorem qParam_one_cosetMap {N : ℕ} {x : ℕ × ℕ × ℕ} (ha : 0 < x.1) (hd : 0 < x.2.2)
    (hN : x.1 * x.2.2 = N) (τ : ℍ) :
    Function.Periodic.qParam 1 (cosetMap x τ : ℂ) =
      zeta x.2.2 ^ x.2.1 * Function.Periodic.qParam N τ ^ (x.1 * x.1) := by
  unfold Function.Periodic.qParam zeta
  rw [coe_cosetMap ha hd, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  have : (N : ℂ) = x.1 * x.2.2 := by rw [← hN]; push_cast; ring
  have ha' : (x.1 : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hd' : (x.2.2 : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  rw [this]
  field_simp
  ring
theorem im_cosetMap {x : ℕ × ℕ × ℕ} (ha : 0 < x.1) (hd : 0 < x.2.2) (τ : ℍ) :
    (cosetMap x τ).im = x.1 * τ.im / x.2.2 := by
  have := congrArg Complex.im (coe_cosetMap ha hd τ)
  simpa [Complex.div_natCast_im] using this
theorem hasSum_spreadCoeff_mul {k : ℕ} (hk : 0 < k) (g : ℕ → ℂ) (y s : ℂ) :
    HasSum (fun m ↦ spreadCoeff k g m * y ^ m) s ↔ HasSum (fun n ↦ g n * (y ^ k) ^ n) s := by
  have inj : Function.Injective (fun n : ℕ ↦ k * n) := mul_right_injective₀ hk.ne'
  rw [← inj.hasSum_iff]
  · simp only [Function.comp_def, spreadCoeff, dvd_mul_right, ite_true,
      Nat.mul_div_cancel_left _ hk, pow_mul]
  · intro m hm
    have : ¬ k ∣ m := by
      rintro ⟨n, rfl⟩; exact hm ⟨n, rfl⟩
    simp [spreadCoeff, this]
theorem summable_norm_spreadCoeff_mul {k : ℕ} (hk : 0 < k) (g : ℕ → ℂ) (y : ℝ) :
    Summable (fun m ↦ ‖spreadCoeff k g m‖ * y ^ m) ↔ Summable (fun n ↦ ‖g n‖ * (y ^ k) ^ n) := by
  have inj : Function.Injective (fun n : ℕ ↦ k * n) := mul_right_injective₀ hk.ne'
  rw [← inj.summable_iff]
  · simp only [Function.comp_def, spreadCoeff, dvd_mul_right, ite_true,
      Nat.mul_div_cancel_left _ hk, pow_mul]
  · intro m hm
    have : ¬ k ∣ m := by
      rintro ⟨n, rfl⟩; exact hm ⟨n, rfl⟩
    simp [spreadCoeff, this]
theorem hasQExp_jFun_cosetMap {N : ℕ} {x : ℕ × ℕ × ℕ} (ha : 0 < x.1) (hd : 0 < x.2.2)
    (hN : x.1 * x.2.2 = N) {c : ℕ → ℂ} (hc : HasQExp algInt 1 1 c jFun) :
    HasQExp algInt N (x.1 * x.1)
      ((zeta x.2.2 ^ x.2.1)⁻¹ • spreadCoeff (x.1 * x.1) (fun n ↦ c n * (zeta x.2.2 ^ x.2.1) ^ n))
      (fun τ ↦ jFun (cosetMap x τ)) := by
  set ζ' := zeta x.2.2 ^ x.2.1 with hζ'
  have hk : 0 < x.1 * x.1 := Nat.mul_pos ha ha
  have hinv : ζ'⁻¹ ∈ algInt := by
    rw [hζ', inv_zeta_pow hd x.2.1 (Nat.le_mul_of_pos_right _ hd)]
    exact zeta_pow_mem_algInt hd _
  have hζmem : ∀ n, ζ' ^ n ∈ algInt := fun n ↦ by
    rw [hζ', ← pow_mul]; exact zeta_pow_mem_algInt hd _
  have hζn : ‖ζ'‖ = 1 := by rw [hζ', norm_pow, norm_zeta, one_pow]
  obtain ⟨hcm, T, hT⟩ := hc
  refine ⟨fun m ↦ ?_, T * x.2.2 / x.1, fun τ hτ ↦ ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, spreadCoeff]
    refine algInt.mul_mem hinv ?_
    split_ifs
    · exact algInt.mul_mem (hcm _) (hζmem _)
    · exact algInt.zero_mem
  · have him : T < (cosetMap x τ).im := by
      rw [im_cosetMap ha hd]
      have ha' : (0 : ℝ) < x.1 := by exact_mod_cast ha
      have hd' : (0 : ℝ) < x.2.2 := by exact_mod_cast hd
      rw [lt_div_iff₀ hd']
      rw [div_lt_iff₀ ha'] at hτ
      linarith
    obtain ⟨hs, hh⟩ := hT _ him
    have hq := qParam_one_cosetMap ha hd hN τ
    simp only [Nat.cast_one] at hs hh
    rw [hq] at hs hh
    set q := Function.Periodic.qParam N τ
    have hqn : ‖ζ' * q ^ (x.1 * x.1)‖ = ‖q‖ ^ (x.1 * x.1) := by
      rw [norm_mul, hζn, one_mul, norm_pow]
    constructor
    · have : Summable (fun n ↦ ‖c n * ζ' ^ n‖ * (‖q‖ ^ (x.1 * x.1)) ^ n) := by
        refine hs.congr fun n ↦ ?_
        simp [hζ', norm_pow, norm_zeta]
      have h2 := (summable_norm_spreadCoeff_mul hk (fun n ↦ c n * ζ' ^ n) ‖q‖).2 this
      refine h2.congr fun m ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, hζn, inv_one, one_mul]
    · have h1 : HasSum (fun n ↦ c n * ζ' ^ n * (q ^ (x.1 * x.1)) ^ n)
          (ζ' * q ^ (x.1 * x.1) * jFun (cosetMap x τ)) := by
        convert hh using 1
        · ext n; rw [mul_pow]; ring
        · simp [hζ']
      have h2 := ((hasSum_spreadCoeff_mul hk (fun n ↦ c n * ζ' ^ n) q _).2 h1).mul_left ζ'⁻¹
      have hζ0 : ζ' ≠ 0 := by
        intro h; rw [h, norm_zero] at hζn; exact zero_ne_one hζn
      have e2 : ζ'⁻¹ * (ζ' * q ^ (x.1 * x.1) * jFun (cosetMap x τ)) =
          q ^ (x.1 * x.1) * jFun (cosetMap x τ) := by field_simp
      rw [e2] at h2
      convert h2 using 2 with m
      (change ζ'⁻¹ * spreadCoeff _ _ m * q ^ m = ζ'⁻¹ * (spreadCoeff _ _ m * q ^ m)
       ring)
theorem exists_unit_inv_zeta_pow {d : ℕ} (hd : 0 < d) (b : ℕ) :
    ∃ u : algIntˣ, ((u : algInt) : ℂ) = (zeta d ^ b)⁻¹ := by
  have hb : b ≤ b * d := Nat.le_mul_of_pos_right _ hd
  have h1 : (zeta d ^ b)⁻¹ ∈ algInt := by
    rw [inv_zeta_pow hd b hb]; exact zeta_pow_mem_algInt hd _
  have h2 : zeta d ^ b ≠ 0 := pow_ne_zero _ (by
    intro h; have := norm_zeta d; rw [h, norm_zero] at this; exact zero_ne_one this)
  refine ⟨⟨⟨(zeta d ^ b)⁻¹, h1⟩, ⟨zeta d ^ b, by simpa using zeta_pow_mem_algInt hd b⟩, ?_, ?_⟩,
    rfl⟩
  · apply Subtype.ext; simp [h2]
  · apply Subtype.ext; simp [h2]
theorem exists_hasQExp_jFun_sub_cosetMap {N : ℕ} [NeZero N] {x : ℕ × ℕ × ℕ}
    (hx : x ∈ primCosetReps N) (had : x.1 ≠ x.2.2) :
    ∃ (M : ℕ) (e : ℕ → ℂ) (u : algIntˣ),
      HasQExp algInt N M e (fun τ ↦ jFun τ - jFun (cosetMap x τ)) ∧ e 0 = ((u : algInt) : ℂ) := by
  obtain ⟨ha, hd⟩ := pos_of_mem_primCosetReps hx
  have hN : x.1 * x.2.2 = N := by
    simp only [primCosetReps, Finset.mem_filter] at hx; exact hx.2.1
  obtain ⟨c, hc, hc0⟩ := exists_hasQExp_jFun
  have hc' := hc.mono (bot_le : (⊥ : Subring ℂ) ≤ algInt)
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h1 : HasQExp algInt N N (spreadCoeff N c) jFun := by
    simpa using hc'.spread hNpos
  have h2 := hasQExp_jFun_cosetMap ha hd hN hc'
  obtain ⟨u, hu⟩ := exists_unit_inv_zeta_pow hd x.2.1
  rcases lt_or_gt_of_ne had with h | h
  · obtain ⟨k, hk⟩ : ∃ k, N = x.1 * x.1 + k :=
      ⟨N - x.1 * x.1, by have := Nat.mul_le_mul_left x.1 h.le; omega⟩
    have h2' := h2.shift k
    rw [← hk] at h2'
    refine ⟨N, spreadCoeff N c - shiftCoeff k _, 1, h1.sub h2', ?_⟩
    have hk0 : 0 < k := by
      have := Nat.mul_lt_mul_of_pos_left h ha; omega
    simp [spreadCoeff, shiftCoeff, hk0, hc0]
  · obtain ⟨k, hk⟩ : ∃ k, x.1 * x.1 = N + k :=
      ⟨x.1 * x.1 - N, by have := Nat.mul_le_mul_left x.1 h.le; omega⟩
    have h1' := h1.shift k
    rw [← hk] at h1'
    refine ⟨x.1 * x.1, _, -u, h1'.sub h2, ?_⟩
    have hk0 : 0 < k := by
      have := Nat.mul_lt_mul_of_pos_left h ha; omega
    simp [spreadCoeff, shiftCoeff, hk0, hu, hc0]
end RamanujanPetersson.Kronecker
end
end

-- RamanujanPetersson.ModularForms.Kronecker.Polynomial
section
noncomputable section
open UpperHalfPlane Polynomial
open scoped Manifold MatrixGroups ModularForm
namespace RamanujanPetersson.Kronecker
variable {A : Subring ℂ}
lemma qParam_vadd_nat (N : ℕ) [NeZero N] (k : ℕ) (τ : ℍ) :
    Function.Periodic.qParam N (((k : ℝ) +ᵥ τ : ℍ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I / N) ^ k * Function.Periodic.qParam N τ := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [Function.Periodic.qParam, UpperHalfPlane.coe_vadd, ← Complex.exp_nat_mul,
    ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
lemma im_vadd_nat (k : ℕ) (τ : ℍ) : (((k : ℝ) +ᵥ τ : ℍ)).im = τ.im := by
  simp [UpperHalfPlane.vadd_im]
lemma periodic_nat {f : ℍ → ℂ} (hper : ∀ τ : ℍ, f ((1 : ℝ) +ᵥ τ) = f τ) (k : ℕ) (τ : ℍ) :
    f ((k : ℝ) +ᵥ τ) = f τ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : (((k + 1 : ℕ) : ℝ) +ᵥ τ : ℍ) = (1 : ℝ) +ᵥ ((k : ℝ) +ᵥ τ) := by
      ext; simp; ring
    rw [this, hper, ih]
theorem HasQExp.dvd_of_periodic {N M : ℕ} [NeZero N] {a : ℕ → ℂ} {f : ℍ → ℂ}
    (h : HasQExp A N M a f) (hper : ∀ τ : ℍ, f ((1 : ℝ) +ᵥ τ) = f τ) (ha : a 0 ≠ 0) : N ∣ M := by
  have h1 := h.tendsto (Nat.pos_of_ne_zero (NeZero.ne N))
  have hshift : Filter.Tendsto (fun τ : ℍ ↦ (1 : ℝ) +ᵥ τ) atImInfty atImInfty := by
    rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff]
    simpa [Function.comp_def, UpperHalfPlane.vadd_im] using Filter.tendsto_comap
  have h2 := h1.comp hshift
  have h3 : Filter.Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam N (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) ^ M *
      f ((1 : ℝ) +ᵥ τ)) atImInfty
      (nhds (Complex.exp (2 * Real.pi * Complex.I / N) ^ M * a 0)) := by
    have := h1.const_mul (Complex.exp (2 * Real.pi * Complex.I / N) ^ M)
    refine this.congr fun τ ↦ ?_
    have := qParam_vadd_nat N 1 τ
    simp only [Nat.cast_one, pow_one] at this
    rw [this, hper]; ring
  have h4 := tendsto_nhds_unique h3 h2
  have h5 : Complex.exp (2 * Real.pi * Complex.I / N) ^ M = 1 := by
    have : (Complex.exp (2 * Real.pi * Complex.I / N) ^ M - 1) * a 0 = 0 := by
      rw [sub_mul, h4]; ring
    rcases mul_eq_zero.mp this with h | h
    · exact sub_eq_zero.mp h
    · exact (ha h).elim
  exact (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).pow_eq_one_iff_dvd M |>.mp h5
lemma sum_zeta_pow (N : ℕ) [NeZero N] (n : ℕ) :
    ∑ k ∈ Finset.range N, (Complex.exp (2 * Real.pi * Complex.I / N) ^ k) ^ n =
      if N ∣ n then (N : ℂ) else 0 := by
  have hz := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  have : ∀ k, (Complex.exp (2 * Real.pi * Complex.I / N) ^ k) ^ n =
      (Complex.exp (2 * Real.pi * Complex.I / N) ^ n) ^ k := fun k ↦ by
    rw [← pow_mul, ← pow_mul, mul_comm k n]
  simp_rw [this]
  split_ifs with hd
  · rw [(hz.pow_eq_one_iff_dvd n).mpr hd]; simp
  · have hne : Complex.exp (2 * Real.pi * Complex.I / N) ^ n ≠ 1 := fun h ↦
      hd ((hz.pow_eq_one_iff_dvd n).mp h)
    rw [geom_sum_eq hne, ← pow_mul, mul_comm n N, pow_mul, hz.pow_eq_one]
    simp
theorem HasQExp.of_periodic {N m : ℕ} [NeZero N] {a : ℕ → ℂ} {f : ℍ → ℂ}
    (h : HasQExp A N (N * m) a f) (hper : ∀ τ : ℍ, f ((1 : ℝ) +ᵥ τ) = f τ) :
    HasQExp A 1 m (fun n ↦ a (N * n)) f := by
  obtain ⟨hA, T, hT⟩ := h
  refine ⟨fun n ↦ hA _, T, fun τ hτ ↦ ?_⟩
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  set q := Function.Periodic.qParam N τ with hq
  set ζ := Complex.exp (2 * Real.pi * Complex.I / N) with hζ
  have hq1 : Function.Periodic.qParam (1 : ℝ) (τ : ℂ) = q ^ N := by
    simp only [hq, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1; push_cast; field_simp
  have hinj : Function.Injective (fun n : ℕ ↦ N * n) := fun x y hxy ↦
    Nat.eq_of_mul_eq_mul_left hNpos hxy
  obtain ⟨hs, -⟩ := hT τ hτ
  simp only [Nat.cast_one]
  refine ⟨?_, ?_⟩
  · have := hs.comp_injective hinj
    simpa [hq1, Function.comp_def, ← pow_mul, norm_pow] using this
  · have hk : ∀ k ∈ Finset.range N, HasSum (fun n ↦ a n * ζ ^ (k * n) * q ^ n)
        (q ^ (N * m) * f τ) := by
      intro k _
      have hτk := (hT ((k : ℝ) +ᵥ τ) (by rw [im_vadd_nat]; exact hτ)).2
      rw [qParam_vadd_nat, periodic_nat hper] at hτk
      have hz : (ζ ^ k * q) ^ (N * m) = q ^ (N * m) := by
        rw [mul_pow, ← pow_mul, show k * (N * m) = N * (k * m) by ring, pow_mul,
          (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).pow_eq_one, one_pow, one_mul]
      rw [hz] at hτk
      have e : (fun n ↦ a n * ζ ^ (k * n) * q ^ n) = fun n ↦ a n * (ζ ^ k * q) ^ n := by
        funext n; rw [mul_pow, ← pow_mul]; ring
      rw [e]; exact hτk
    have hsum := hasSum_sum hk
    have e1 : ∀ n, ∑ k ∈ Finset.range N, a n * ζ ^ (k * n) * q ^ n =
        a n * q ^ n * (if N ∣ n then (N : ℂ) else 0) := by
      intro n
      rw [← sum_zeta_pow N n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_mul]; ring
    simp_rw [e1, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hsupp : ∀ x ∉ Set.range (fun n : ℕ ↦ N * n),
        a x * q ^ x * (if N ∣ x then (N : ℂ) else 0) = 0 := by
      intro x hx
      have : ¬ N ∣ x := fun ⟨c, hc⟩ ↦ hx ⟨c, hc.symm⟩
      simp [this]
    have hs2 := (hinj.hasSum_iff hsupp).mpr hsum
    have hs3 := hs2.mul_left (N : ℂ)⁻¹
    rw [hq1]
    have hs4 := hs3
    have e2 : (fun n : ℕ ↦ (N : ℂ)⁻¹ * ((fun x ↦ a x * q ^ x * if N ∣ x then (N : ℂ) else 0) ∘
        (fun n : ℕ ↦ N * n)) n) = fun n ↦ a (N * n) * (q ^ N) ^ n := by
      funext n
      simp only [Function.comp_def, dvd_mul_right, ite_true, ← pow_mul]
      field_simp
    have e3 : (N : ℂ)⁻¹ * ((N : ℂ) * (q ^ (N * m) * f τ)) = (q ^ N) ^ m * f τ := by
      rw [← pow_mul]; field_simp
    rw [e2, e3] at hs4
    exact hs4
theorem HasQExp.of_coeff_zero {N M : ℕ} {a : ℕ → ℂ} {f : ℍ → ℂ}
    (h : HasQExp A N (M + 1) a f) (ha : a 0 = 0) : HasQExp A N M (fun n ↦ a (n + 1)) f := by
  obtain ⟨hA, T, hT⟩ := h
  refine ⟨fun n ↦ hA _, T, fun τ hτ ↦ ?_⟩
  obtain ⟨hs, hsum⟩ := hT τ hτ
  set q := Function.Periodic.qParam N τ with hq
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  refine ⟨?_, ?_⟩
  · have := ((summable_nat_add_iff 1).mpr hs).mul_right ‖q‖⁻¹
    refine this.congr fun n ↦ ?_
    simp only [pow_succ]
    field_simp
  · have := (hasSum_nat_add_iff' 1 |>.mpr hsum)
    simp only [Finset.range_one, Finset.sum_singleton, ha, zero_mul, sub_zero] at this
    have := this.mul_left q⁻¹
    have e1 : (fun n ↦ a (n + 1) * q ^ n) = fun i ↦ q⁻¹ * (a (i + 1) * q ^ (i + 1)) := by
      funext i; rw [pow_succ]; field_simp
    have e2 : q ^ M * f τ = q⁻¹ * (q ^ (M + 1) * f τ) := by rw [pow_succ]; field_simp
    change HasSum (fun n ↦ a (n + 1) * q ^ n) (q ^ M * f τ)
    rw [e1, e2]; exact this
theorem exists_const_of_hasQExp_zero {a : ℕ → ℂ} {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ)
    (h : HasQExp A 1 0 a f) : ∃ c, ∀ τ, f τ = c := by
  have hb : IsBoundedAtImInfty f := by
    exact ((h.tendsto one_pos).isBigO_one ℝ).congr_left fun τ ↦ by simp
  have hslash : ∀ γ : SL(2, ℤ), f ∣[(0 : ℤ)] γ = f := fun γ ↦ by
    ext τ
    simpa [ModularForm.SL_slash_apply] using hinv γ τ
  let F : ModularForm 𝒮ℒ 0 :=
    { toFun := f
      slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ hslash γ
      holo' := hf
      bdd_at_cusps' := fun {c} hc ↦ by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [hslash]; exact hb }
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const F
  exact ⟨c, fun τ ↦ congrFun hc τ⟩
theorem exists_polynomial_jFun {m : ℕ} {a : ℕ → ℂ} {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ)
    (h : HasQExp A 1 m a f) :
    ∃ P : A[X], P.natDegree ≤ m ∧ (P.coeff m : ℂ) = a 0 ∧
      ∀ τ, f τ = (P.map A.subtype).eval (jFun τ) := by
  induction m generalizing a f with
  | zero =>
    obtain ⟨c, hc⟩ := exists_const_of_hasQExp_zero hf hinv h
    have ha : a 0 = c := by
      have h1 := h.tendsto one_pos
      have h2 : Filter.Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam ((1 : ℕ) : ℝ) τ ^ 0 * f τ)
          atImInfty (nhds c) := by
        simp only [pow_zero, one_mul, hc]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique h1 h2
    refine ⟨Polynomial.C ⟨a 0, h.1 0⟩, by simp, by simp, fun τ ↦ ?_⟩
    simp [hc, ha]
  | succ m ih =>
    obtain ⟨c, hc, hc0⟩ := exists_hasQExp_jFun
    obtain ⟨d, hd, hd0⟩ := hc.pow (m + 1)
    have hd' := (hd.mono (bot_le : (⊥ : Subring ℂ) ≤ A)).const_mul (h.1 0)
    rw [one_mul] at hd'
    have hg := h.sub hd'
    have hg0 : (a - a 0 • d) 0 = 0 := by simp [hd0, hc0]
    have hg' := hg.of_coeff_zero hg0
    have hjm : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ ↦ a 0 * (jFun ^ (m + 1)) τ) := by
      exact (mdifferentiable_jFun.pow (m + 1)).const_smul (a 0)
    obtain ⟨P, hP1, hP2, hP3⟩ := ih (hf.sub hjm)
      (fun γ τ ↦ by simp only [Pi.sub_apply, Pi.pow_apply, hinv, jFun_smul]) hg'
    refine ⟨P + Polynomial.C ⟨a 0, h.1 0⟩ * X ^ (m + 1), ?_, ?_, fun τ ↦ ?_⟩
    · refine (natDegree_add_le _ _).trans (max_le (hP1.trans (by omega)) ?_)
      exact (natDegree_C_mul_X_pow_le _ _)
    · have : P.coeff (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [this]
    · have := hP3 τ
      simp only [Pi.sub_apply] at this
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        map_X, eval_add, eval_mul, eval_C, eval_pow, eval_X, ← this]
      simp
end RamanujanPetersson.Kronecker
end
end

-- RamanujanPetersson.ModularForms.Kronecker.Integral
section
noncomputable section
open UpperHalfPlane Polynomial
open scoped Manifold MatrixGroups
namespace RamanujanPetersson.Kronecker
instance : Algebra.IsIntegral ℤ algInt where
  isIntegral x := by
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ algInt ℂ)
      (Subtype.val_injective (p := (· ∈ algInt)))).mp x.2
theorem isIntegral_of_aeval_algInt {z : ℂ} {m : ℕ} (P : Polynomial algInt) (hdeg : P.natDegree ≤ m)
    (hu : IsUnit (P.coeff m)) (hz : (P.map algInt.subtype).eval z = 0) : IsIntegral ℤ z := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hu
  have hlead : P.leadingCoeff = P.coeff m := by
    have : P.natDegree = m := by
      by_contra hne
      have : P.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hdeg hne)
      rw [this] at hu
      exact not_isUnit_zero hu
    rw [Polynomial.leadingCoeff, this]
  obtain ⟨v, hv⟩ := hu
  have hmon : (Polynomial.C (↑v⁻¹ : algInt) * P).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul' ]
    · rw [Polynomial.leadingCoeff_C, hlead, ← hv]; simp
    · rw [Polynomial.leadingCoeff_C, hlead, ← hv]; simp
  have hint : IsIntegral algInt z := by
    refine ⟨_, hmon, ?_⟩
    have h0 : Polynomial.eval₂ (algebraMap algInt ℂ) z P = 0 := by
      rw [Polynomial.eval₂_eq_eval_map]; exact hz
    rw [Polynomial.eval₂_mul, h0, mul_zero]
  exact isIntegral_trans (R := ℤ) (A := algInt) z hint
lemma mdifferentiable_cosetMap {x : ℕ × ℕ × ℕ} (ha : 0 < x.1) (hd : 0 < x.2.2) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (cosetMap x) := by
  have hdet : (cosetMatrix x).det = x.1 * x.2.2 := by
    simp [cosetMatrix, Matrix.det_fin_two]
  have h0 : (cosetMatrix x).det ≠ 0 := by
    rw [hdet]; positivity
  have : cosetMap x = fun τ ↦ Matrix.GeneralLinearGroup.mkOfDetNeZero (cosetMatrix x) h0 • τ := by
    funext τ; simp [cosetMap, h0]
  rw [this]
  refine mdifferentiable_smul ?_
  simp only [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  change 0 < (cosetMatrix x).det
  rw [hdet]; positivity
theorem isIntegral_jFun_of_fixed {N : ℕ} [NeZero N] (hN : ¬ IsSquare N)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = N)
    (hprim : ∀ k : ℤ, (∀ i j, k ∣ M i j) → IsUnit k) (τ : ℍ)
    (hfix : (M 0 0 : ℂ) * τ + M 0 1 = τ * ((M 1 0 : ℂ) * τ + M 1 1)) :
    IsIntegral ℤ (jFun τ) := by
  classical
  set s := primCosetReps N with hs
  have hmem : ∀ x : s, x.1.1 * x.1.2.2 = N := fun x ↦ (Finset.mem_filter.mp x.2).2.1
  have had : ∀ x : s, x.1.1 ≠ x.1.2.2 := fun x h ↦ hN ⟨x.1.1, by
    rw [← hmem x]; exact congrArg _ h.symm⟩
  choose M' e u hM he using fun x : s ↦ exists_hasQExp_jFun_sub_cosetMap x.2 (had x)
  obtain ⟨c, hc, hc0⟩ := HasQExp.prod (A := algInt) (N := N) (Finset.univ : Finset s)
    (M := M') (a := e) (f := fun x τ ↦ jFun τ - jFun (cosetMap x.1 τ)) fun x _ ↦ hM x
  set g : ℍ → ℂ := fun τ ↦ ∏ x : s, (jFun τ - jFun (cosetMap x.1 τ)) with hg
  have hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), g (γ • τ) = g τ := by
    intro γ τ
    obtain ⟨σ, hσ⟩ := exists_equiv_cosetMap_smul N γ
    calc g (γ • τ) = ∏ x : s, (jFun τ - jFun (cosetMap (σ x).1 τ)) := by
          refine Finset.prod_congr rfl fun x _ ↦ ?_
          obtain ⟨γ', h⟩ := hσ x τ
          rw [jFun_smul, h, jFun_smul]
      _ = g τ := Equiv.prod_comp σ (fun y : s ↦ jFun τ - jFun (cosetMap y.1 τ))
  have hper : ∀ τ : ℍ, g ((1 : ℝ) +ᵥ τ) = g τ := fun τ ↦ by
    rw [← modular_T_smul]; exact hinv _ _
  have hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := by
    have := MDifferentiable.prod (I := 𝓘(ℂ)) (t := (Finset.univ : Finset s))
      (f := fun (x : s) ↦ fun τ : ℍ ↦ jFun τ - jFun (cosetMap x.1 τ)) fun x _ ↦
      mdifferentiable_jFun.sub (mdifferentiable_jFun.comp
        (mdifferentiable_cosetMap (pos_of_mem_primCosetReps x.2).1
          (pos_of_mem_primCosetReps x.2).2))
    have e : g = ∏ x ∈ (Finset.univ : Finset s), fun τ : ℍ ↦ jFun τ - jFun (cosetMap x.1 τ) := by
      funext τ; simp [hg, Finset.prod_apply]
    rw [e]; exact this
  have hu : (c 0) ≠ 0 := by
    rw [hc0]
    refine Finset.prod_ne_zero_iff.mpr fun x _ ↦ ?_
    rw [he x]; exact fun h ↦ (u x).ne_zero (Subtype.ext h)
  obtain ⟨x0, hx0, γ0, hγ⟩ := exists_cosetMap_eq_smul_of_fixed M hdet hprim τ hfix
  have hg0 : g τ = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (⟨x0, hx0⟩ : s))
      (by change jFun τ - jFun (cosetMap x0 τ) = 0; rw [hγ, jFun_smul, sub_self])
  obtain ⟨m, hm⟩ := HasQExp.dvd_of_periodic hc hper hu
  rw [hm] at hc
  have hc1 := HasQExp.of_periodic hc hper
  obtain ⟨P, hdeg, hcoef, hP⟩ := exists_polynomial_jFun hhol hinv hc1
  have hPc : P.coeff m = ((∏ x, u x : algIntˣ) : algInt) := by
    apply Subtype.ext
    rw [hcoef]
    simp [hc0, he]
  exact isIntegral_of_aeval_algInt P hdeg (hPc ▸ Units.isUnit _) (by rw [← hP τ]; exact hg0)
end RamanujanPetersson.Kronecker
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.CM.Valuation
section
noncomputable section
namespace RamanujanPetersson.CM
theorem exists_valuationSubring_mem_charP (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [CharZero K] (x : K) (hx : IsIntegral ℤ x) :
    ∃ B : ValuationSubring K, x ∈ B ∧ CharP (IsLocalRing.ResidueField B) p := by
  set S : Subalgebra ℤ K := Algebra.adjoin ℤ {x}
  have : Algebra.IsIntegral ℤ S := Algebra.IsIntegral.adjoin (by simpa using hx)
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    (Ideal.span_singleton_prime hpp.ne_zero |>.2 hpp).isMaximal (by
      simpa using hpp.ne_zero)
  obtain ⟨Q, hQ, hQp⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := S)
    (Ideal.span {(p : ℤ)}) (by
      intro a ha
      have h : ((a : K)) = 0 := by simpa using ha
      have : a = 0 := by exact_mod_cast h
      simp [this])
  obtain ⟨B, hAB, hI⟩ := Ideal.image_subset_nonunits_valuationSubring (A := S.toSubring) Q hQ.ne_top
  have hxS : x ∈ S := Algebra.subset_adjoin rfl
  refine ⟨B, hAB hxS, ?_⟩
  have hpQ : ((p : ℕ) : S) ∈ Q := by
    have : (p : ℤ) ∈ Ideal.comap (algebraMap ℤ S) Q := by
      rw [← Ideal.under_def, hQp]; exact Ideal.mem_span_singleton_self _
    simpa using this
  have hpn : ((p : ℕ) : K) ∈ B.nonunits := hI ⟨_, hpQ, by simp⟩
  have h0 : (IsLocalRing.residue B) ((p : ℕ) : B) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff]
    obtain ⟨ha, hm⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.1 hpn
    have : ((p : ℕ) : B) = ⟨((p : ℕ) : K), ha⟩ := Subtype.ext (by simp)
    rwa [this]
  exact (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using h0)
end RamanujanPetersson.CM
end
end
