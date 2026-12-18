import Mathlib
import Conjectures.TwinPrimes.ReflectionAgreementWithDifferentPairCounts.Averages
import Conjectures.TwinPrimes.ReflectionAgreementWithDifferentPairCounts.Balancing
import Conjectures.TwinPrimes.ReflectionAgreementWithDifferentPairCounts.Consequences

namespace R06Model
open Filter
noncomputable section

namespace FinishProof

theorem error_chain {x y z w d b : ℝ} (h₁ : |x - y| ≤ d) (h₂ : |y - z| ≤ d)
    (h₃ : |z - w| ≤ d) (hd : 3 * d ≤ b) : |x - w| ≤ b := by
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

theorem room {X : ℕ} (C : ℝ) (hl : 3 ≤ Real.log X) :
    3 * ((X : ℝ) / Real.log X ^ (C + 1)) ≤ (X : ℝ) / Real.log X ^ C := by
  have hp : 0 < Real.log X := by linarith
  rw [Real.rpow_add hp, Real.rpow_one, ← div_div, ← mul_div_assoc, div_le_iff₀ hp,
    mul_comm (3 : ℝ)]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

theorem base_of_labels (a : Family) (ha : GoodLabels a) : Base a := by
  intro C hC
  have hC' : 0 < C + 1 := by linarith
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ha, mean_close (C+1) hC', ideal_close (C+1) hC',
    TwinR06Terminal.absorb (C+1), eventually_ge_atTop (1 : ℕ), hlog.eventually_ge_atTop 3]
    with X hl hm hi hp hx hlogX
  have hpow : (X : ℝ) ^ (0.999 : ℝ) ≤ TwinR06Terminal.power X :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) (by norm_num : (0.999 : ℝ) ≤ 0.99999)
  have hd := room C hlogX
  exact ⟨error_chain (hl.1.trans (hpow.trans hp)) hm.1 hi.1 hd,
    fun t ht => error_chain ((hl.2 t ht).trans (hpow.trans hp)) (hm.2 t ht) (hi.2 t ht) hd⟩

abbrev UnitSigns (a : Family) (k : ℕ) := {s : Signs a k // R06Model.Unit s}

def ones (a : Family) (k : ℕ) : UnitSigns a k := ⟨fun _ => 1, fun _ => abs_one⟩

theorem select_signs (a : Family) (H : ℝ)
    (h : ∀ᶠ k : ℕ in atTop, ∀ p : Signs a (k - 1), R06Model.Unit p →
      ∃ s : Signs a k, R06Model.Unit s ∧ Step a k s p H) :
    ∃ s : Signing a, Steps a s H := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have ht : ∀ k (p : UnitSigns a k), ∃ b : UnitSigns a (k+1),
      N ≤ k+1 → Step a (k+1) b.val p.val H := by
    intro k p
    by_cases hk : N ≤ k+1
    · obtain ⟨b, hu, hs⟩ := hN (k+1) hk p.val p.property
      exact ⟨⟨b, hu⟩, fun _ => hs⟩
    · exact ⟨ones a (k+1), fun hn => (hk hn).elim⟩
  choose pick hp using ht
  let chosen : ∀ k, UnitSigns a k := Nat.rec (motive := UnitSigns a) (ones a 0) pick
  refine ⟨fun k => (chosen k).val, fun k => (chosen k).property, eventually_atTop.mpr ⟨N+1, ?_⟩⟩
  rintro (_ | k) hk
  · omega
  · exact hp k (chosen k) (by omega)

set_option maxHeartbeats 1000000 in
theorem build (hApprox : ∀ a : Family, ∀ᶠ k : ℕ in atTop, Approx a k) :
    ∃ a : Family, Base a ∧ ∃ H : ℝ, 0 < H ∧ ∃ s : Signing a, Steps a s H := by
  obtain ⟨a, ha⟩ := global_labels local_labels
  have hb := base_of_labels a ha
  obtain ⟨C, hC, hc⟩ := sparse_of_base a hb
  obtain ⟨H, hH, h⟩ := step_sign a C hC hc (hApprox a) budget_sign
  exact ⟨a, hb, H, hH, select_signs a H h⟩

end FinishProof

set_option maxHeartbeats 1200000 in
theorem finish (hApprox : ∀ a : Family, ∀ᶠ k : ℕ in atTop, Approx a k) : (by
  classical
  exact
    let S := 2 * ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else (1 : ℝ)
    let big := fun (y : ℝ) (n : ℕ) => ∀ p ∈ n.primeFactors, y < (p : ℝ)
    let sing := fun t : ℕ => if Even t then S*∏ p ∈ t.primeFactors.filter (2 < ·), ((p:ℝ)-1)/(p-2:ℝ) else 0
    ∃ A B : Set ℕ, 0 ∉ A ∧ 0 ∉ B ∧ (∀ n ∈ A, n+2 ∉ A) ∧ ∃ K : ℝ, 0 < K ∧
    ∀ C : ℝ, 0 < C → ∃ M : ℝ, 0 < M ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    let I := Finset.Ioc X (2*X)
    let L := Real.log (X : ℝ)
    let Y := (X:ℝ)^(Real.sqrt (Real.log (Real.log L))/Real.log L)
    let f := fun (U : Set ℕ) (n : ℕ) => if n ∈ I ∧ n ∈ U then Real.log n else 0
    let J := Finset.Ioc (2*X) (4*X)
    let R := fun (U : Set ℕ) (t : ℕ) => ∑ n ∈ I, f U n*f U (t-n)
    (∀ n ∈ I, n ∈ A ∪ B → big Y n) ∧
    ((I.filter (fun n => ¬(n ∈ A ↔ n ∈ B))).card:ℝ) ≤ K*X/L^2 ∧
    |(∑ n ∈ I, f B n*f B (n+2))/(S*X)-1| ≤ ε ∧
    (∑ t ∈ J, (R A t-R B t)^2) ≤ K*(X:ℝ)^2 ∧
    ∀ t ∈ J, ∀ U ∈ ({A,B}:Finset (Set ℕ)), |R U t-sing t*(I.filter (fun n => t-n ∈ I)).card| ≤ M*X/L^C) := by
  obtain ⟨a, hb, H, hH, s, hs⟩ := FinishProof.build hApprox
  have hR : Ref06Edges.Mask mask := fun _ hn => ⟨hn.1, hn.2.1⟩
  have hW : Ref06Edges.Active mask (activeSet a) := Ref06Edges.active_ok mask (tag a)
  have hE : Ref06Edges.Background mask (activeSet a) (bgSet a) :=
    Ref06Edges.background_ok mask (tag a)
  obtain ⟨hA, hB⟩ := Ref06Edges.zero_not_mem hR hW hE (sig s)
  have hgap := Ref06Edges.A_gap_free hR hW hE (sig s)
  have hsig := sig_signed a s H hs
  obtain ⟨K₁, hK₁, hsup⟩ := support_count a s hb
  obtain ⟨K₂, hK₂, he⟩ := final_energy a s H hH hs
  have hk₁ : K₁ ≤ K₁ + K₂ := le_add_of_nonneg_right hK₂.le
  have hk₂ : K₂ ≤ K₁ + K₂ := le_add_of_nonneg_left hK₁.le
  refine TwinR06Terminal.assemble (Ref06Edges.A (activeSet a) (bgSet a) (sig s))
    (Ref06Edges.B (activeSet a) (bgSet a) (sig s)) (K₁ + K₂) (G a) (dX s 2) (dX s 0)
    hA hB hgap (add_pos hK₁ hK₂) ?_ ?_ (final_pairs a s H hs hb) ?_ ?_ ?_ ?_ ?_
  · exact hsup.mono fun _ hx => hx.1
  · filter_upwards [hsup] with X hx
    exact hx.2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk₁
      (Nat.cast_nonneg X)) (sq_nonneg _))
  · intro C hC
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [hb C hC] with X hx
    intro t ht
    rw [one_mul]
    exact hx.2 t ht
  · exact Filter.Eventually.of_forall fun X =>
      R06Coarse.splitX mask id (tag a) (s := sig s) hsig X
  · exact he.mono fun _ hx => hx.1
  · filter_upwards [he] with X hx
    exact hx.2.1.trans (mul_le_mul_of_nonneg_right hk₂ (sq_nonneg _))
  · filter_upwards [he] with X hx
    exact hx.2.2.trans (mul_le_mul_of_nonneg_right hk₂ (sq_nonneg _))

end
end R06Model

theorem Conjectures.TwinPrimes.ReflectionAgreementWithDifferentPairCounts : (by
  classical
  exact
    let S := 2 * ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else (1 : ℝ)
    let big := fun (y : ℝ) (n : ℕ) => ∀ p ∈ n.primeFactors, y < (p : ℝ)
    let sing := fun t : ℕ => if Even t then S*∏ p ∈ t.primeFactors.filter (2 < ·), ((p:ℝ)-1)/(p-2:ℝ) else 0
    ∃ A B : Set ℕ, 0 ∉ A ∧ 0 ∉ B ∧ (∀ n ∈ A, n+2 ∉ A) ∧ ∃ K : ℝ, 0 < K ∧
    ∀ C : ℝ, 0 < C → ∃ M : ℝ, 0 < M ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    let I := Finset.Ioc X (2*X)
    let L := Real.log (X : ℝ)
    let Y := (X:ℝ)^(Real.sqrt (Real.log (Real.log L))/Real.log L)
    let f := fun (U : Set ℕ) (n : ℕ) => if n ∈ I ∧ n ∈ U then Real.log n else 0
    let J := Finset.Ioc (2*X) (4*X)
    let R := fun (U : Set ℕ) (t : ℕ) => ∑ n ∈ I, f U n*f U (t-n)
    (∀ n ∈ I, n ∈ A ∪ B → big Y n) ∧
    ((I.filter (fun n => ¬(n ∈ A ↔ n ∈ B))).card:ℝ) ≤ K*X/L^2 ∧
    |(∑ n ∈ I, f B n*f B (n+2))/(S*X)-1| ≤ ε ∧
    (∑ t ∈ J, (R A t-R B t)^2) ≤ K*(X:ℝ)^2 ∧
    ∀ t ∈ J, ∀ U ∈ ({A,B}:Finset (Set ℕ)), |R U t-sing t*(I.filter (fun n => t-n ∈ I)).card| ≤ M*X/L^C) := by
  exact R06Model.finish R06Model.all_approx
