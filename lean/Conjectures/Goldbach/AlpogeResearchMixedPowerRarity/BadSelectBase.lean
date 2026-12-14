import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.DenseBasisGround
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.MinorPrimitiveClear

/- BadSelectBase -/
section

/-! A density bound excludes every nonzero polynomial relation in the limit.
The bounded representatives refine BLLarge.exists_rep from Goldbach-Proofs,
PolynomialTripleCollisions.RowFields, Apache-2.0. -/

open Filter MvPolynomial BLLarge
open scoped Classical
noncomputable section

namespace MixPow.BadSelect

variable {l : Ultrafilter ℕ} {X : ℕ → ℕ} {δ : ℝ} {T : ℕ → Finset (Index → ℚ)}
    {σ : Type}

private theorem bounded_rep (p : MvPolynomial σ (K l)) :
    ∃ (q : ℕ → MvPolynomial σ ℚ) (D : ℕ), Represents l p q ∧ ∀ k, (q k).totalDegree ≤ D := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨f,rfl⟩ : ∃ f : ℕ → ℚ, Germ.ofFun f = a :=
      Germ.inductionOn a (fun f => ⟨f,rfl⟩)
    exact ⟨fun k => C (f k), 0, fun x => by simp only [eval_C], fun k => (totalDegree_C _).le⟩
  | add p r hp hr =>
    obtain ⟨q,d,hq,hd⟩ := hp
    obtain ⟨u,e,hu,he⟩ := hr
    refine ⟨fun k => q k + u k, max d e, fun x => ?_,
      fun k => (totalDegree_add _ _).trans (max_le_max (hd k) (he k))⟩
    simp only [map_add,hq x,hu x]
    rfl
  | mul_X p j hp =>
    obtain ⟨q,d,hq,hd⟩ := hp
    refine ⟨fun k => q k * MvPolynomial.X j, d+1, fun x => ?_,
      fun k => (totalDegree_mul _ _).trans (Nat.add_le_add (hd k) (totalDegree_X j).le)⟩
    simp only [map_mul,eval_X,hq x]
    rfl

private theorem rep_ne {p : MvPolynomial σ (K l)} {q : ℕ → MvPolynomial σ ℚ}
    (h : Represents l p q) (hp : p ≠ 0) :
    ∀ᶠ k in (l : Filter ℕ), q k ≠ 0 := by
  apply Ultrafilter.eventually_not.mpr
  intro he
  apply hp
  apply MvPolynomial.funext
  intro z
  obtain ⟨x,rfl⟩ := BLGerm.representatives l z
  rw [map_zero]
  apply (h.eval_eq_zero x).mpr
  filter_upwards [he] with k hk
  rw [hk,map_zero]

private theorem rad_cube {m : ℕ} (hm : 1 ≤ m) :
    ((rad m:ℝ) + 1)^3 ≤ 125 * (m:ℝ)^(1/2:ℝ) := by
  have h : 1 ≤ (m:ℝ)^(1/6:ℝ) := Real.one_le_rpow (by exact_mod_cast hm) (by norm_num)
  have ht : (rad m:ℝ) < 3*(m:ℝ)^(1/6:ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  calc
    _ ≤ (5 * (m:ℝ)^(1/6:ℝ))^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = _ := by rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]; norm_num

theorem too_many (hδ : 0 < δ) (hX : Tendsto X (l : Filter ℕ) atTop)
    (hT : DenseSize l X δ T) (c : ℕ) :
    ∀ᶠ k in (l : Filter ℕ), c * (rad (X k) + 1)^3 < (T k).card := by
  obtain ⟨a,ha,ht⟩ := hT
  have hx : Tendsto (fun k => (X k:ℝ)^δ) (l : Filter ℕ) atTop :=
    (tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop.comp hX)
  filter_upwards [ht,hX.eventually_ge_atTop 1,hx.eventually (eventually_gt_atTop (c*125/a))]
    with k hk h1 h2
  have hp : (0:ℝ) < X k := by exact_mod_cast (Nat.succ_le_iff.mp h1)
  have h : (c:ℝ) * ((rad (X k):ℝ) + 1)^3 < ((T k).card:ℝ) := by
    refine lt_of_lt_of_le ?_ hk
    rw [Real.rpow_add hp, mul_left_comm a, mul_comm ((X k:ℝ)^(1/2:ℝ))]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (rad_cube h1) (Nat.cast_nonneg c)) ?_
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right ((div_lt_iff₀' ha).mp h2) (by positivity)
  exact_mod_cast h

theorem dense_image [DecidableEq (σ → ℚ)] (hδ : 0 < δ) (hX : Tendsto X (l : Filter ℕ) atTop)
    (hT : DenseSize l X δ T) (z : ℕ → (Index → ℚ) → σ → ℚ)
    (bound : ∀ D : ℕ, ∃ c : ℕ, ∀ᶠ k in (l : Filter ℕ), ∀ p : MvPolynomial σ ℚ,
      p ≠ 0 → p.totalDegree ≤ D → (∀ x ∈ T k, eval (z k x) p = 0) →
        (T k).card ≤ c * (rad (X k) + 1)^3) :
    ∀ P : MvPolynomial σ (K l), (∀ y ∈ points l (fun k => (T k).image (z k)),
      eval (y ∘ id) P = 0) → P = 0 := by
  intro p hp
  by_contra hn
  obtain ⟨q,D,hq,hD⟩ := bounded_rep p
  obtain ⟨c,hc⟩ := bound D
  have hm : p ∈ ideal l (fun k => (T k).image (z k)) := mem_vanishingIdeal_iff.mpr hp
  obtain ⟨k,h1,h2,h3,h4⟩ :=
    (hc.and ((too_many hδ hX hT c).and ((rep_ne hq hn).and (hq.mem_ideal_iff.mp hm)))).exists
  exact h2.not_ge (h1 _ h3 (hD k) fun x hx => h4 _ (Finset.mem_image_of_mem _ hx))

theorem image_lift [DecidableEq (σ → ℚ)] (z : ℕ → (Index → ℚ) → σ → ℚ)
    {y : σ → K l} (hy : y ∈ points l (fun k => (T k).image (z k))) :
    ∃ x : ℕ → Index → ℚ, (∀ᶠ k in (l : Filter ℕ), x k ∈ T k) ∧
      point l (fun k => z k (x k)) = y := by
  obtain ⟨w,hw,rfl⟩ := hy
  have hm : ∀ᶠ k in (l : Filter ℕ), ∃ x ∈ T k, z k x = w k :=
    hw.mono fun _ hk => Finset.mem_image.mp hk
  let x := fun k => if h : ∃ x ∈ T k, z k x = w k then h.choose else 0
  have hx : ∀ᶠ k in (l : Filter ℕ), x k ∈ T k ∧ z k (x k) = w k := by
    filter_upwards [hm] with k hk
    simpa only [x, dite_eq_left hk] using hk.choose_spec
  refine ⟨x,hx.mono fun _ hk => hk.1, ?_⟩
  funext j
  exact Germ.coe_eq.mpr (hx.mono fun _ hk => congrFun hk.2 j)

end MixPow.BadSelect
end

end
