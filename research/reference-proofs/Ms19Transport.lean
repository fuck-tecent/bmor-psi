import Conjectures.Erdos.Ms19MinimumFrame
import Conjectures.Erdos.Ms19CanonicalLimit

/-! Change of rational frame for the small-point bound, §3 before Lemma 2.
The hypotheses on the two limits are precisely the limit clauses of
Conjectures.Erdos.Ms19CanonicalLimit. No uniform bound in the matrix is needed. -/
open Height Filter
namespace Ms19Transport
noncomputable section
variable {K : Type} [Field K]
def lift (x : Option K) : Fin 2 → K := Option.elim x ![1,0] (fun z => ![z,1])
open Classical in
def proj (v : Fin 2 → K) : Option K := if v 1 = 0 then none else some (v 0 / v 1)
abbrev Mat (K : Type) [Field K] := Matrix (Fin 2) (Fin 2) K
def changeFrame (M : Mat K) (x : Option K) := proj (M.mulVec (lift x))

lemma proj_scale (v : Fin 2 → K) {c : K} (hc : c ≠ 0) :
    proj (c • v) = proj v := by
  classical
  simp [proj, hc, mul_div_mul_left _ _ hc]

lemma normalized (v : Fin 2 → K) (hv : v ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ lift (proj v) = c • v := by
  classical
  by_cases h : v 1 = 0
  · have h0 : v 0 ≠ 0 := by
      intro hz
      apply hv
      funext i
      fin_cases i <;> simp [hz,h]
    refine ⟨_, inv_ne_zero h0, ?_⟩
    funext i
    fin_cases i <;> simp [lift, proj, h, h0]
  · refine ⟨_, inv_ne_zero h, ?_⟩
    funext i
    fin_cases i <;> simp [lift, proj, h, div_eq_mul_inv, mul_comm]

lemma undo (M : Mat K) (hM : M.det ≠ 0) :
    Function.LeftInverse (changeFrame M⁻¹) (changeFrame M) := by
  intro x
  have back : (M⁻¹).mulVec (M.mulVec (lift x)) = lift x := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM),
      Matrix.one_mulVec]
  have hn : M.mulVec (lift x) ≠ 0 := by
    intro hz
    rw [hz, Matrix.mulVec_zero] at back
    cases x with
    | none => simpa [lift] using congrFun back 0
    | some z => simpa [lift] using congrFun back 1
  obtain ⟨c,hc,he⟩ := normalized _ hn
  unfold changeFrame
  rw [he, Matrix.mulVec_smul, proj_scale _ hc, back]
  cases x <;> simp [lift, proj]

variable [NumberField K]
def height (x : Option K) := logHeight (lift x) / (Module.finrank ℚ K : ℝ)

lemma distortion (M : Mat K) :
    ∃ C : ℝ, ∀ x, height (changeFrame M x) ≤ height x + C := by
  classical
  let A : Fin 2 × Fin 2 → K := fun ij => M ij.1 ij.2
  let n := (Module.finrank ℚ K : ℝ)
  refine ⟨(n * Real.log 2 + logHeight A) / n, ?_⟩
  intro x
  let w := M.mulVec (lift x)
  have hn : logHeight (lift (proj w)) ≤ logHeight w := by
    by_cases h : w = 0
    · simp [h, lift, proj, logHeight_eq_zero_of_subsingleton]
    obtain ⟨c,hc,he⟩ := normalized w h
    rw [he, logHeight_smul_eq_logHeight _ hc]
  have hu := logHeight_linearMap_apply_le A (lift x)
  rw [NumberField.totalWeight_eq_finrank, Nat.card_eq_fintype_card, Fintype.card_fin,
    Nat.cast_ofNat] at hu
  unfold height
  rw [← add_div, add_comm (logHeight (lift x))]
  exact div_le_div_of_nonneg_right (hn.trans hu) (Nat.cast_nonneg _)


theorem transport (M : Mat K) (hM : M.det ≠ 0) {f g : Option K → Option K}
    (conj : ∀ x, g (changeFrame M x) = changeFrame M (f x))
    {d : ℕ} (hd : 2 ≤ d) {u : Option K → ℝ}
    (lim : ∀ y, Tendsto (fun j : ℕ => height (g^[j] y) / (d : ℝ)^j) atTop (nhds (u y))) :
    (∀ x, Tendsto (fun j : ℕ => height (f^[j] x) / (d : ℝ)^j)
      atTop (nhds (u (changeFrame M x)))) ∧
    (∀ a : ℝ, {x | u (changeFrame M x) ≤ a}.encard ≤ {y | u y ≤ a}.encard) := by
  have inv := undo M hM
  refine ⟨?_, fun a => Set.encard_le_encard_of_injOn
    (f := changeFrame M) (fun _ hx => hx) inv.injective.injOn⟩
  intro x
  have hsem : Function.Semiconj (changeFrame M) f g := fun y => (conj y).symm
  have he (j : ℕ) : changeFrame M (f^[j] x) = g^[j] (changeFrame M x) :=
    hsem.iterate_right j x
  obtain ⟨C,hC⟩ := distortion M
  obtain ⟨D,hD⟩ := distortion M⁻¹
  have hz (c : ℝ) : Tendsto (fun j : ℕ => c / (d : ℝ)^j) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
      (by exact_mod_cast show 1 < d from hd))
  have low := (lim (changeFrame M x)).sub (hz C)
  have high := (lim (changeFrame M x)).add (hz D)
  rw [sub_zero] at low
  rw [add_zero] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low high ?_ ?_
  · intro j
    simp only [← he, ← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (hC _)) (by positivity)
  · intro j
    simp only [← he, ← add_div]
    have h := hD (changeFrame M (f^[j] x))
    rw [inv _] at h
    exact div_le_div_of_nonneg_right h (by positivity)


end
end Ms19Transport

/-- The minimizing map exists and its small-point counts control the original ones
at every real threshold. The existence of a uniform bound is a separate problem. -/
theorem Ms19Transport.minimum_count : (
by
  classical
  exact
  ∀ d : ℕ, 2 ≤ d →
  ∀ (K : Type) [Field K] [NumberField K],
  let C := Fin 2 × Fin (d+1) → K
  let lift : Option K → Fin 2 → K := fun x => Option.elim x ![1,0] (fun z => ![z,1])
  let proj := fun v : Fin 2 → K => if v 1 = 0 then (none : Option K) else some (v 0 / v 1)
  let eval := fun (A : C) (v : Fin 2 → K) (i : Fin 2) =>
    ∑ j : Fin (d+1), A (i,j) * v 0 ^ j.val * v 1 ^ (d-j.val)
  let good := fun A : C => ∀ x y : AlgebraicClosure K, x ≠ 0 ∨ y ≠ 0 →
    ∃ i : Fin 2, (∑ j : Fin (d+1), algebraMap K (AlgebraicClosure K) (A (i,j)) *
      x ^ j.val * y ^ (d-j.val)) ≠ 0
  let act := fun (A : C) (x : Option K) => proj (eval A (lift x))
  let h := fun x : Option K => Height.logHeight (lift x) / (Module.finrank ℚ K : ℝ)
  let ht := fun A : C => Height.logHeight A / (Module.finrank ℚ K : ℝ)
  ∀ F : C, good F →
  let f := act F
  let H := 1 + sInf {r : ℝ | ∃ G : C, good G ∧ ht G = r ∧
    ∃ M : Matrix (Fin 2) (Fin 2) K, M.det ≠ 0 ∧
    ∀ x : Option K, act G (proj (M.mulVec (lift x))) = proj (M.mulVec (lift (f x)))}
  ∃ G : C, good G ∧ H = 1 + ht G ∧
    ∃ (M : Matrix (Fin 2) (Fin 2) K) (u v : Option K → ℝ), M.det ≠ 0 ∧
    (∀ x, act G (proj (M.mulVec (lift x))) = proj (M.mulVec (lift (f x)))) ∧
    (∀ x, Filter.Tendsto (fun j : ℕ => h (f^[j] x) / (d : ℝ)^j) atTop (nhds (u x))) ∧
    (∀ y, Filter.Tendsto (fun j : ℕ => h ((act G)^[j] y) / (d : ℝ)^j) atTop (nhds (v y))) ∧
    (∀ x, u x = v (proj (M.mulVec (lift x)))) ∧
    (∀ a : ℝ, {x | u x ≤ a}.encard ≤ {y | v y ≤ a}.encard)
) := by
  classical
  intro d hd K _ _ C lift proj eval good act h ht F hF f H
  obtain ⟨G,hG,mn,M,hM,conj⟩ := Conjectures.Erdos.Ms19MinimumFrame d hd K F hF
  obtain ⟨v,hv⟩ := Conjectures.Erdos.Ms19CanonicalLimit d hd K G hG
  obtain ⟨lim,count⟩ := Ms19Transport.transport M hM (f := f) (g := act G) conj hd
    (u := v) (fun y => (hv y).1)
  exact ⟨G,hG,mn,M,fun x => v (Ms19Transport.changeFrame M x),v,hM,conj,lim,
    fun y => (hv y).1,fun _ => rfl,count⟩

#print axioms Ms19Transport.transport
#print axioms Ms19Transport.minimum_count
