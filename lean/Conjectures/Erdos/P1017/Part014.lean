import Conjectures.Erdos.P1017.Part013
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Algebra.Module.FiniteDimension

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- CountableHeadCount
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
open scoped BigOperators
theorem anchored_head_pair_dust_test {D : Coefficients} (hD : D ∈ feasible)
    (i j : ℕ) (hij : i ≠ j) (k : ℕ) :
    head D i + head D j + MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) +
      (k : ℝ) * (linear D - incident D i - incident D j) -
      penalty D * k * ((k : ℝ) - 1) / 2 ≤ 1 := by
  let n := max i j + 1
  have hi : i < n := by dsimp [n]; omega
  have hj : j < n := by dsimp [n]; omega
  let X : Selector.Selection n := fun l => decide (l = ⟨j, hj⟩)
  have habsent : X ⟨i, hi⟩ = false := by simp [X, Fin.ext_iff, hij]
  let S : RepeatContext i := ⟨n, hi, X, habsent, k⟩
  have hrow : S.row D = head D i +
      MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) - (k : ℝ) * incident D i := by
    have hk : (DustCellRestriction.headDual (restrict n D)).beta ⟨i, hi⟩ ⟨j, hj⟩ =
        MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) :=
      (MultipartiteCountableMeasure.kernel_embed D n
        (.inl (some ⟨i, hi⟩)) (.inl (some ⟨j, hj⟩))).symm
    simp [RepeatContext.row, S, X, Selector.bit, hk, MultipartiteDust.head,
      MultipartiteDust.incident, restrict]
  have hcharge : S.charge D = head D j + (k : ℝ) * (linear D - incident D j) -
      penalty D * k * ((k : ℝ) - 1) / 2 := by
    simp [RepeatContext.charge, S, X, MultipartiteDust.charge, Selector.bit,
      MultipartiteDust.head, MultipartiteDust.incident, MultipartiteDust.linear,
      MultipartiteDust.penalty, restrict, head, incident, linear, penalty]
  have h := S.one_test hD
  rw [hrow, hcharge] at h
  nlinarith
theorem dustThreshold_le_row {D : Coefficients} (hD : D ∈ feasible) (i k : ℕ) :
    dustThreshold D i k ≤ head D i - (k : ℝ) * incident D i := by
  have h := (dustContext i k).one_test hD
  simp only [RepeatContext.row, RepeatContext.charge, dustContext, MultipartiteDust.charge,
    Selector.bit, Bool.false_eq_true, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero,
    sub_zero, MultipartiteDust.head, MultipartiteDust.incident, MultipartiteDust.linear,
    MultipartiteDust.penalty, restrict] at h
  unfold dustThreshold
  simp only [zero_add] at h
  change head D i - (k : ℝ) * incident D i +
    ((k : ℝ) * linear D - penalty D * k * ((k : ℝ) - 1) / 2) ≤ 1 at h
  nlinarith
theorem dust_witness_bound {D : Coefficients} (hD : D ∈ feasible)
    (ℓ g : ℝ) (hg : 0 < g) (i k : ℕ) (hti : head D i < 1) (hci : g ≤ incident D i)
    (hK : ℓ ≤ twoRepeatPenalty D i) (hwitness : twoRepeatPenalty D i = dustThreshold D i k) :
    (k : ℝ) < (1 - ℓ) / g := by
  have hrow := dustThreshold_le_row hD i k
  rw [← hwitness] at hrow
  have hinc := mul_le_mul_of_nonneg_left hci (Nat.cast_nonneg k)
  apply (lt_div_iff₀ hg).mpr
  nlinarith
theorem dust_witness_injective {D : Coefficients} (hD : D ∈ feasible)
    (p : ℕ → ℝ) (ℓ : ℝ)
    (hK : ∀ i, 0 < p i → ℓ ≤ twoRepeatPenalty D i)
    (hpair : ∀ i j, i ≠ j → 0 < p i → 0 < p j →
      -MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) ≤ ℓ)
    (hstrict : ∀ i j, i ≠ j → 0 < p i → 0 < p j →
      -MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) <
        min (twoRepeatPenalty D i) (twoRepeatPenalty D j))
    (f : {i // 0 < p i} → ℕ) (hf : ∀ i, twoRepeatPenalty D i.val = dustThreshold D i.val (f i)) :
    Function.Injective f := by
  intro i j hijcount
  apply Subtype.ext
  by_contra hij
  have htest := anchored_head_pair_dust_test hD i.val j.val hij (f i)
  have hKi := hK i.val i.property
  have hKj := hK j.val j.property
  have hc := hpair i.val j.val hij i.property j.property
  have hstricti := (hstrict i.val j.val hij i.property j.property).trans_le (min_le_left _ _)
  have hwi := hf i
  have hwj := hf j
  rw [← hijcount] at hwj
  unfold dustThreshold at hwi hwj
  nlinarith
theorem positive_head_count_le {D : Coefficients} (hD : D ∈ feasible)
    (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hzero : ∀ i, p i = 0 → head D i = 0 ∧ incident D i = 0 ∧
      ∀ j, pair D i j = 0 ∧ pair D j i = 0)
    (ℓ g : ℝ) (hℓ : 1 / 2 < ℓ) (hg : 0 < g)
    (ht : ∀ i, 0 < p i → head D i < 1)
    (hK : ∀ i, 0 < p i → ℓ ≤ twoRepeatPenalty D i)
    (hpair : ∀ i j, i ≠ j → 0 < p i → 0 < p j →
      -MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) ≤ ℓ)
    (hstrict : ∀ i j, i ≠ j → 0 < p i → 0 < p j →
      -MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) <
        min (twoRepeatPenalty D i) (twoRepeatPenalty D j))
    (hci : ∀ i, 0 < p i → g ≤ incident D i) (hpen : g ≤ penalty D) :
    Finite {i // 0 < p i} ∧ Nat.card {i // 0 < p i} ≤ ⌈(1 - ℓ) / g⌉₊ := by
  have hhead (i : ℕ) (hi : 0 < p i) : ℓ ≤ head D i := (hK i hi).trans (twoRepeatPenalty_le_head hD i)
  have hex (i : {i // 0 < p i}) : ∃ k, twoRepeatPenalty D i.val = dustThreshold D i.val k := by
    obtain ⟨k, hk, _⟩ := exists_dust_witness hD p hp hzero ℓ hℓ hhead (hg.trans_le hpen)
      i.val (ht i.val i.property) (hK i.val i.property)
    exact ⟨k, hk⟩
  choose f hf using hex
  have hfinj := dust_witness_injective hD p ℓ hK hpair hstrict f hf
  have hbound (i : {i // 0 < p i}) : (f i : ℝ) < (1 - ℓ) / g :=
    dust_witness_bound hD ℓ g hg i.val (f i) (ht i.val i.property) (hci i.val i.property)
      (hK i.val i.property) (hf i)
  let F : {i // 0 < p i} → Fin ⌈(1 - ℓ) / g⌉₊ := fun i => ⟨f i, Nat.lt_ceil.mpr (hbound i)⟩
  have hF : Function.Injective F := fun i j hij => hfinj (congrArg Fin.val hij)
  have hfinite : Finite {i // 0 < p i} := Finite.of_injective F hF
  refine ⟨hfinite, ?_⟩
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective F hF
theorem positive_heads_unique_of_zero_dust {D : Coefficients} (hD : D ∈ feasible)
    (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hzero : ∀ i, p i = 0 → head D i = 0 ∧ incident D i = 0 ∧
      ∀ j, pair D i j = 0 ∧ pair D j i = 0)
    (ℓ : ℝ) (hℓ : 1 / 2 < ℓ)
    (ht : ∀ i, 0 < p i → head D i < 1) (hK : ∀ i, 0 < p i → ℓ ≤ twoRepeatPenalty D i)
    (hpair : ∀ i j, i ≠ j → 0 < p i → 0 < p j →
      -MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) ≤ ℓ)
    (hstrict : ∀ i j, i ≠ j → 0 < p i → 0 < p j →
      -MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) <
        min (twoRepeatPenalty D i) (twoRepeatPenalty D j))
    (hv : linear D = 0) (hc : ∀ j, incident D j = 0) (hpD : penalty D = 0)
    (i j : ℕ) (hi : 0 < p i) (hj : 0 < p j) : i = j := by
  have hhead (k : ℕ) (hk : 0 < p k) : ℓ ≤ head D k := (hK k hk).trans (twoRepeatPenalty_le_head hD k)
  have hwitness (k : {k // 0 < p k}) : twoRepeatPenalty D k.val = dustThreshold D k.val 0 :=
    twoRepeatPenalty_eq_zero_dust_threshold hD p hp hzero ℓ hℓ hhead hv hc hpD
      k.val (ht k.val k.property) (hK k.val k.property)
  have hinj := dust_witness_injective hD p ℓ hK hpair hstrict (fun _ => 0) hwitness
  have h := hinj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) rfl
  exact congrArg Subtype.val h
end Erdos1017.MultipartiteCountableDual
end
end
-- CountableSupportedRows
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
open scoped BigOperators
theorem anchorRow_maskHeads (D : Coefficients) (keep : ℕ → Bool) (p : ℕ → ℝ) (s : ℝ)
    (hpzero : ∀ j, keep j = false → p j = 0) : anchorRow p s (maskHeads D keep) = anchorRow p s D := by
  have hterm (j : ℕ) : head (maskHeads D keep) j * p j = head D j * p j := by
    cases hj : keep j
    · simp [head, maskHeads, hj, hpzero j hj]
    · simp [head, maskHeads, hj]
  simp only [anchorRow, hterm, linear, maskHeads]
theorem headRow_maskHeads {D : Coefficients} (hD : D ∈ feasible) (keep : ℕ → Bool)
    (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : Summable p) (s : ℝ)
    (hpzero : ∀ j, keep j = false → p j = 0) (i : ℕ) (hi : keep i = true) :
    headRow p s (maskHeads D keep) i = headRow p s D i := by
  have hmask := maskHeads_feasible hD keep
  have hpupdate : ∀ j, keep j = false → Function.update p i (p i + 1) j = 0 := by
    intro j hj
    by_cases hji : j = i
    · subst j
      rw [hi] at hj
      contradiction
    · rw [Function.update_of_ne hji]
      exact hpzero j hj
  have hold := objective_update hD p hp hsum s i (p i + 1) (by linarith [hp i])
  have hnew := objective_update hmask p hp hsum s i (p i + 1) (by linarith [hp i])
  rw [objective_maskHeads D keep _ s hpupdate, objective_maskHeads D keep p s hpzero] at hnew
  nlinarith
theorem exists_supported_rows_optimal {L : ℝ} {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.space L) {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x) :
    ∃ E ∈ feasible,
      objective x.2 (MultipartiteProfiles.dust x) E = MultipartiteProfiles.limitValue x ∧
      anchorRow x.2 (MultipartiteProfiles.dust x) E = anchorRow x.2 (MultipartiteProfiles.dust x) D ∧
      (∀ i, 0 < x.2 i → headRow x.2 (MultipartiteProfiles.dust x) E i =
        headRow x.2 (MultipartiteProfiles.dust x) D i) ∧
      ∀ i, x.2 i = 0 → head E i = 0 ∧ incident E i = 0 ∧
        ∀ j, pair E i j = 0 ∧ pair E j i = 0 := by
  classical
  let keep : ℕ → Bool := fun i => decide (x.2 i ≠ 0)
  have hpzero (i : ℕ) (hi : keep i = false) : x.2 i = 0 := by simpa [keep] using hi
  refine ⟨maskHeads D keep, maskHeads_feasible hD keep, ?_, ?_, ?_, ?_⟩
  · rw [objective_maskHeads D keep x.2 _ hpzero]
    exact hopt
  · exact anchorRow_maskHeads D keep x.2 _ hpzero
  · intro i hi
    exact headRow_maskHeads hD keep x.2 hx.1.1.2 (MultipartiteProfiles.atoms_summable hx)
      (MultipartiteProfiles.dust x) hpzero i (by simp [keep, ne_of_gt hi])
  · intro i hi
    simp [head, incident, pair, maskHeads, keep, hi]
end Erdos1017.MultipartiteCountableDual
end
end
-- CountableDustMask
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
def maskDust (D : Coefficients) : Coefficients
  | .inl i => head D i
  | .inr (.inl (i, j)) => pair D i j
  | .inr (.inr _) => 0
theorem maskDust_feasible {D : Coefficients} (hD : D ∈ feasible) : maskDust D ∈ feasible := by
  have hb (c : Coordinate) : 0 ≤ maskDust D c ∧ maskDust D c ≤ 1 := by
    rcases c with i | (⟨i, j⟩ | b)
    · exact ⟨hD.1.1 _, hD.1.2 _⟩
    · exact ⟨hD.1.1 _, hD.1.2 _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  refine ⟨⟨fun c => (hb c).1, fun c => (hb c).2⟩, ?_⟩
  intro n X k
  have h := hD.2 n X 0
  simpa only [MultipartiteDust.charge, MultipartiteDust.head, MultipartiteDust.pair,
    MultipartiteDust.linear, MultipartiteDust.incident, MultipartiteDust.penalty,
    restrict, head, pair, linear, incident, penalty, maskDust, zero_mul, mul_zero,
    sub_zero, add_zero, Nat.cast_zero, Finset.sum_const_zero, zero_div] using h
theorem objective_maskDust (D : Coefficients) (p : ℕ → ℝ) :
    objective p 0 (maskDust D) = objective p 0 D := by
  simp only [objective, head, pair, incident, linear, penalty, maskDust, zero_mul, mul_zero, add_zero, sub_zero, tsum_zero, zero_pow (by decide : 2 ≠ 0), zero_div]
theorem anchorRow_maskDust (D : Coefficients) (p : ℕ → ℝ) :
    anchorRow p 0 (maskDust D) = anchorRow p 0 D := by
  simp only [anchorRow, head, linear, maskDust, mul_zero, add_zero]
theorem headRow_maskDust (D : Coefficients) (p : ℕ → ℝ) (i : ℕ) :
    headRow p 0 (maskDust D) i = headRow p 0 D i := by
  simp only [headRow, head, incident, MultipartiteCountableMeasure.kernel, pair,
    maskDust, zero_mul, mul_zero, sub_zero]
end Erdos1017.MultipartiteCountableDual
end
end
-- MultipartiteHeadCount
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
open scoped BigOperators
theorem positive_dust_head_count {ε : ℝ} (hε : 0 < ε) {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε)
    (hmax : ∀ y ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε,
      MultipartiteProfiles.normalizedValue y ≤ MultipartiteProfiles.normalizedValue x)
    (hdust : ∀ y ∈ MultipartiteProfiles.momentFiber (1 / Real.sqrt ε - 1) x.1 (∑' k, (x.2 k) ^ 2),
      MultipartiteProfiles.limitValue y = MultipartiteProfiles.limitValue x →
        MultipartiteProfiles.dust y ≤ MultipartiteProfiles.dust x)
    (hxvalue : ε < MultipartiteProfiles.normalizedValue x)
    {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (ℓ : ℝ) (hℓ : 1 / 2 < ℓ)
    (hrows : ∀ k, 0 < x.2 k → headRow x.2 (MultipartiteProfiles.dust x) D k -
      anchorRow x.2 (MultipartiteProfiles.dust x) D = ℓ * (x.2 k - 1))
    (i j : ℕ) (hij : i ≠ j) (hi : 0 < x.2 i) (hj : 0 < x.2 j)
    (hs : 0 < MultipartiteProfiles.dust x) :
    Finite {k // 0 < x.2 k} ∧ Nat.card {k // 0 < x.2 k} ≤
      ⌈(1 / (1 + x.1)) * (1 - ℓ) / (2 * (MultipartiteProfiles.normalizedValue x - ℓ * ε))⌉₊ := by
  have hp : ∀ k, 0 ≤ x.2 k := hx.1.1.1.2
  have hden : 0 < 1 + x.1 := by linarith [hx.1.1.1.1]
  have hmaxMoment : ∀ y ∈ MultipartiteProfiles.momentFiber (1 / Real.sqrt ε - 1) x.1 (∑' k, (x.2 k) ^ 2),
      MultipartiteProfiles.limitValue y ≤ MultipartiteProfiles.limitValue x := by
    intro y hy
    have hyDensity : y ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε := by
      refine ⟨hy.1, ?_⟩
      change 1 + (∑' k, (y.2 k) ^ 2) = 2 * ε * (1 + y.1) ^ 2
      rw [hy.2.1, hy.2.2]
      exact hx.2
    have h := hmax y hyDensity
    change MultipartiteProfiles.limitValue y / (1 + y.1) ^ 2 ≤
      MultipartiteProfiles.limitValue x / (1 + x.1) ^ 2 at h
    rw [hy.2.1] at h
    exact (div_le_div_iff_of_pos_right (sq_pos_of_pos hden)).mp h
  obtain ⟨E, hE, hEopt, hanchor, hheads, hzero⟩ := exists_supported_rows_optimal hx.1 hD hopt
  have hrowsE (k : ℕ) (hk : 0 < x.2 k) : headRow x.2 (MultipartiteProfiles.dust x) E k -
      anchorRow x.2 (MultipartiteProfiles.dust x) E = ℓ * (x.2 k - 1) := by
    rw [hheads k hk, hanchor]
    exact hrows k hk
  have ht (k : ℕ) (hk : 0 < x.2 k) : head E k < 1 := by
    by_cases hki : k = i
    · subst k
      exact head_lt_one_at_greatest_dust hx.1 hmaxMoment hdust hE hEopt i j hij hi hj
    · exact head_lt_one_at_greatest_dust hx.1 hmaxMoment hdust hE hEopt k i hki hk hi
  have hb (k : ℕ) (hk : 0 < x.2 k) :
      ℓ ≤ twoRepeatPenalty E k ∧ repeatPenalty E k = twoRepeatPenalty E k ∧ ℓ < 1 :=
    twoRepeat_bounds_of_half_lt_multiplier hε hx hmax hxvalue hE hEopt ℓ hℓ k hk (ht k hk) (hrowsE k hk)
  have hK (k : ℕ) (hk : 0 < x.2 k) : ℓ ≤ twoRepeatPenalty E k := (hb k hk).1
  have hpair : ∀ k l, k ≠ l → 0 < x.2 k → 0 < x.2 l →
      -MultipartiteCountableMeasure.kernel E (.inl (some k)) (.inl (some l)) ≤ ℓ := by
    obtain ⟨m, _, hpairm, hunique⟩ := exists_unique_head_multiplier hε hx hmax hxvalue hE hEopt i hi
    have hm : ℓ = m := hunique ℓ hrowsE
    rwa [← hm] at hpairm
  have hstrict : ∀ k l, k ≠ l → 0 < x.2 k → 0 < x.2 l →
      -MultipartiteCountableMeasure.kernel E (.inl (some k)) (.inl (some l)) <
        min (twoRepeatPenalty E k) (twoRepeatPenalty E l) := by
    intro k l hkl hk hl
    have h := pair_lt_min_repeatPenalty_at_greatest_dust hx.1 hmaxMoment hdust hE hEopt k l hkl hk hl
    rwa [(hb k hk).2.1, (hb l hl).2.1] at h
  let g := anchorRow x.2 (MultipartiteProfiles.dust x) E - ℓ
  have hgamma := positive_gamma_of_half_lt_multiplier hε hx hmax hxvalue hE hEopt ℓ hℓ hrowsE i hi (ht i hi)
  have hg : 0 < g := by
    have hdiv : 0 < g / (1 + x.1) := by rw [hgamma.2.2]; exact hgamma.2.1
    have h := mul_pos hdiv hden
    rwa [div_mul_cancel₀ _ hden.ne'] at h
  have hci (k : ℕ) (hk : 0 < x.2 k) : g ≤ incident E k :=
    (incident_floor_of_head_multiplier hε hx hmax hxvalue hE hEopt ℓ hrowsE k hk hs).2
  have hpen : g ≤ penalty E := penalty_floor_of_head_multiplier hε hx hmax hxvalue hE hEopt ℓ hrowsE i hi hs
  obtain ⟨hfinite, hcard⟩ := positive_head_count_le hE x.2 hp hzero ℓ g hℓ hg ht hK hpair hstrict hci hpen
  have hgeq : g = (2 * (MultipartiteProfiles.normalizedValue x - ℓ * ε)) * (1 + x.1) :=
    (div_eq_iff hden.ne').mp hgamma.2.2
  have hratio : (1 - ℓ) / g =
      (1 / (1 + x.1)) * (1 - ℓ) / (2 * (MultipartiteProfiles.normalizedValue x - ℓ * ε)) := by
    rw [hgeq]
    field_simp [hden.ne', hgamma.2.1.ne']
  rw [hratio] at hcard
  exact ⟨hfinite, hcard⟩
theorem dust_free_impossible_of_half_lt_multiplier {ε : ℝ} (hε : 0 < ε) {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε)
    (hmax : ∀ y ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε,
      MultipartiteProfiles.normalizedValue y ≤ MultipartiteProfiles.normalizedValue x)
    (hdust : ∀ y ∈ MultipartiteProfiles.momentFiber (1 / Real.sqrt ε - 1) x.1 (∑' k, (x.2 k) ^ 2),
      MultipartiteProfiles.limitValue y = MultipartiteProfiles.limitValue x →
        MultipartiteProfiles.dust y ≤ MultipartiteProfiles.dust x)
    (hxvalue : ε < MultipartiteProfiles.normalizedValue x)
    {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (ℓ : ℝ) (hℓ : 1 / 2 < ℓ)
    (hrows : ∀ k, 0 < x.2 k → headRow x.2 (MultipartiteProfiles.dust x) D k -
      anchorRow x.2 (MultipartiteProfiles.dust x) D = ℓ * (x.2 k - 1))
    (i j : ℕ) (hij : i ≠ j) (hi : 0 < x.2 i) (hj : 0 < x.2 j)
    (hs : MultipartiteProfiles.dust x = 0) : False := by
  have hp : ∀ k, 0 ≤ x.2 k := hx.1.1.1.2
  have hden : 0 < 1 + x.1 := by linarith [hx.1.1.1.1]
  have hmaxMoment : ∀ y ∈ MultipartiteProfiles.momentFiber (1 / Real.sqrt ε - 1) x.1 (∑' k, (x.2 k) ^ 2),
      MultipartiteProfiles.limitValue y ≤ MultipartiteProfiles.limitValue x := by
    intro y hy
    have hyDensity : y ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε := by
      refine ⟨hy.1, ?_⟩
      change 1 + (∑' k, (y.2 k) ^ 2) = 2 * ε * (1 + y.1) ^ 2
      rw [hy.2.1, hy.2.2]
      exact hx.2
    have h := hmax y hyDensity
    change MultipartiteProfiles.limitValue y / (1 + y.1) ^ 2 ≤
      MultipartiteProfiles.limitValue x / (1 + x.1) ^ 2 at h
    rw [hy.2.1] at h
    exact (div_le_div_iff_of_pos_right (sq_pos_of_pos hden)).mp h
  obtain ⟨F, hF, hFopt, hanchor, hheads, hzeroF⟩ := exists_supported_rows_optimal hx.1 hD hopt
  let E := maskDust F
  have hE : E ∈ feasible := maskDust_feasible hF
  have hEopt : objective x.2 (MultipartiteProfiles.dust x) E = MultipartiteProfiles.limitValue x := by
    rw [hs, show E = maskDust F from rfl, objective_maskDust]
    simpa only [hs] using hFopt
  have hrowsE (k : ℕ) (hk : 0 < x.2 k) : headRow x.2 (MultipartiteProfiles.dust x) E k -
      anchorRow x.2 (MultipartiteProfiles.dust x) E = ℓ * (x.2 k - 1) := by
    have hheads0 : headRow x.2 0 F k = headRow x.2 0 D k := by simpa only [hs] using hheads k hk
    have hanchor0 : anchorRow x.2 0 F = anchorRow x.2 0 D := by simpa only [hs] using hanchor
    simp only [hs, E, headRow_maskDust, anchorRow_maskDust]
    rw [hheads0, hanchor0]
    simpa only [hs] using hrows k hk
  have hzero (k : ℕ) (hk : x.2 k = 0) : head E k = 0 ∧ incident E k = 0 ∧
      ∀ l, pair E k l = 0 ∧ pair E l k = 0 := by
    have hz := hzeroF k hk
    exact ⟨hz.1, rfl, hz.2.2⟩
  have ht (k : ℕ) (hk : 0 < x.2 k) : head E k < 1 := by
    by_cases hki : k = i
    · subst k
      exact head_lt_one_at_greatest_dust hx.1 hmaxMoment hdust hE hEopt i j hij hi hj
    · exact head_lt_one_at_greatest_dust hx.1 hmaxMoment hdust hE hEopt k i hki hk hi
  have hb (k : ℕ) (hk : 0 < x.2 k) :
      ℓ ≤ twoRepeatPenalty E k ∧ repeatPenalty E k = twoRepeatPenalty E k ∧ ℓ < 1 :=
    twoRepeat_bounds_of_half_lt_multiplier hε hx hmax hxvalue hE hEopt ℓ hℓ k hk (ht k hk) (hrowsE k hk)
  have hK (k : ℕ) (hk : 0 < x.2 k) : ℓ ≤ twoRepeatPenalty E k := (hb k hk).1
  have hpair : ∀ k l, k ≠ l → 0 < x.2 k → 0 < x.2 l →
      -MultipartiteCountableMeasure.kernel E (.inl (some k)) (.inl (some l)) ≤ ℓ := by
    obtain ⟨m, _, hpairm, hunique⟩ := exists_unique_head_multiplier hε hx hmax hxvalue hE hEopt i hi
    have hm : ℓ = m := hunique ℓ hrowsE
    rwa [← hm] at hpairm
  have hstrict : ∀ k l, k ≠ l → 0 < x.2 k → 0 < x.2 l →
      -MultipartiteCountableMeasure.kernel E (.inl (some k)) (.inl (some l)) <
        min (twoRepeatPenalty E k) (twoRepeatPenalty E l) := by
    intro k l hkl hk hl
    have h := pair_lt_min_repeatPenalty_at_greatest_dust hx.1 hmaxMoment hdust hE hEopt k l hkl hk hl
    rwa [(hb k hk).2.1, (hb l hl).2.1] at h
  exact hij (positive_heads_unique_of_zero_dust hE x.2 hp hzero ℓ hℓ ht hK hpair hstrict
    rfl (fun _ => rfl) rfl i j hi hj)
theorem head_count_of_half_lt_multiplier {ε : ℝ} (hε : 0 < ε) {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε)
    (hmax : ∀ y ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε,
      MultipartiteProfiles.normalizedValue y ≤ MultipartiteProfiles.normalizedValue x)
    (hdust : ∀ y ∈ MultipartiteProfiles.momentFiber (1 / Real.sqrt ε - 1) x.1 (∑' k, (x.2 k) ^ 2),
      MultipartiteProfiles.limitValue y = MultipartiteProfiles.limitValue x →
        MultipartiteProfiles.dust y ≤ MultipartiteProfiles.dust x)
    (hxvalue : ε < MultipartiteProfiles.normalizedValue x)
    {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (ℓ : ℝ) (hℓ : 1 / 2 < ℓ)
    (hrows : ∀ k, 0 < x.2 k → headRow x.2 (MultipartiteProfiles.dust x) D k -
      anchorRow x.2 (MultipartiteProfiles.dust x) D = ℓ * (x.2 k - 1))
    (i j : ℕ) (hij : i ≠ j) (hi : 0 < x.2 i) (hj : 0 < x.2 j) :
    0 < MultipartiteProfiles.dust x ∧ Finite {k // 0 < x.2 k} ∧ Nat.card {k // 0 < x.2 k} ≤
      ⌈(1 / (1 + x.1)) * (1 - ℓ) / (2 * (MultipartiteProfiles.normalizedValue x - ℓ * ε))⌉₊ := by
  have hs : 0 < MultipartiteProfiles.dust x := by
    apply lt_of_le_of_ne (MultipartiteProfiles.dust_nonneg hx.1)
    intro hzero
    exact dust_free_impossible_of_half_lt_multiplier hε hx hmax hdust hxvalue hD hopt ℓ hℓ hrows
      i j hij hi hj hzero.symm
  exact ⟨hs, positive_dust_head_count hε hx hmax hdust hxvalue hD hopt ℓ hℓ hrows i j hij hi hj hs⟩
theorem exists_head_count_multiplier {ε : ℝ} (hε : 0 < ε) {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε)
    (hmax : ∀ y ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε,
      MultipartiteProfiles.normalizedValue y ≤ MultipartiteProfiles.normalizedValue x)
    (hdust : ∀ y ∈ MultipartiteProfiles.momentFiber (1 / Real.sqrt ε - 1) x.1 (∑' k, (x.2 k) ^ 2),
      MultipartiteProfiles.limitValue y = MultipartiteProfiles.limitValue x →
        MultipartiteProfiles.dust y ≤ MultipartiteProfiles.dust x)
    (hxvalue : ε < MultipartiteProfiles.normalizedValue x)
    (i j : ℕ) (hij : i ≠ j) (hi : 0 < x.2 i) (hj : 0 < x.2 j) :
    ∃ D ∈ feasible,
      objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x ∧
      ∃ ℓ : ℝ,
        (∀ k, 0 < x.2 k → headRow x.2 (MultipartiteProfiles.dust x) D k -
          anchorRow x.2 (MultipartiteProfiles.dust x) D = ℓ * (x.2 k - 1)) ∧
        (∀ k l, k ≠ l → 0 < x.2 k → 0 < x.2 l →
          -MultipartiteCountableMeasure.kernel D (.inl (some k)) (.inl (some l)) ≤ ℓ) ∧
        (1 / 2 < ℓ → 0 < MultipartiteProfiles.dust x ∧ Finite {k // 0 < x.2 k} ∧
          Nat.card {k // 0 < x.2 k} ≤
            ⌈(1 / (1 + x.1)) * (1 - ℓ) / (2 * (MultipartiteProfiles.normalizedValue x - ℓ * ε))⌉₊) := by
  obtain ⟨D, hD, hopt⟩ := exists_profile_optimal hx.1
  obtain ⟨ℓ, hrows, hpair, _⟩ := exists_unique_head_multiplier hε hx hmax hxvalue hD hopt.symm i hi
  exact ⟨D, hD, hopt.symm, ℓ, hrows, hpair, fun hℓ =>
    head_count_of_half_lt_multiplier hε hx hmax hdust hxvalue hD hopt.symm ℓ hℓ hrows i j hij hi hj⟩
end Erdos1017.MultipartiteCountableDual
end
end
-- MultipartiteExcessSelection
section
noncomputable section
namespace Erdos1017.MultipartiteProfiles
open scoped BigOperators
def missingDensity (x : Profile) : ℝ :=
  (1 + (∑' i, (x.2 i) ^ 2)) / (2 * (1 + x.1) ^ 2)
def density (x : Profile) : ℝ := 1 / 2 - missingDensity x
def benchmarkExcess (x : Profile) : ℝ := normalizedValue x - benchmark (density x)
def densityWindow (L lo hi : ℝ) : Set Profile := space L ∩ {x | density x ∈ Set.Icc lo hi}
theorem space_mono {L R : ℝ} (hLR : L ≤ R) : space L ⊆ space R := by
  intro x hx
  exact ⟨⟨hx.1.1, ⟨hx.1.2.1.trans hLR, hx.1.2.2⟩⟩, hx.2⟩
theorem missingDensity_continuousOn (L : ℝ) : ContinuousOn missingDensity (space L) := by
  apply (continuousOn_const.add (squareMoment_continuousOn L)).div (by fun_prop)
  intro x hx
  have hx0 : 0 ≤ x.1 := hx.1.1.1
  positivity
theorem density_continuousOn (L : ℝ) : ContinuousOn density (space L) :=
  continuousOn_const.sub (missingDensity_continuousOn L)
theorem density_mem_Icc {L : ℝ} {x : Profile} (hx : x ∈ space L) : density x ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  have hp : ∀ i, 0 ≤ x.2 i := hx.1.1.2
  have hsum := atoms_summable hx
  have hsqsum := squares_summable hx
  have hQsum : (∑' i, (x.2 i) ^ 2) ≤ ∑' i, x.2 i :=
    hsqsum.tsum_le_tsum (fun i => by
      simpa only [pow_two] using mul_le_of_le_one_right (hp i) (hx.1.2.2 i)) hsum
  have hsumT : (∑' i, x.2 i) ≤ x.1 := by
    have hs := dust_nonneg hx
    rw [dust_eq_sub_tsum hx] at hs
    linarith
  have hT : 0 ≤ x.1 := hx.1.1.1
  have hden : 0 < 2 * (1 + x.1) ^ 2 := by positivity
  have hmissing0 : 0 ≤ missingDensity x := by
    unfold missingDensity
    exact div_nonneg (by positivity) hden.le
  have hmissingHalf : missingDensity x ≤ 1 / 2 := by
    unfold missingDensity
    apply (div_le_iff₀ hden).mpr
    nlinarith [hQsum.trans hsumT, sq_nonneg x.1]
  constructor <;> unfold density <;> linarith
theorem benchmarkExcess_continuousOn (L : ℝ) : ContinuousOn benchmarkExcess (space L) := by
  exact (normalizedValue_continuousOn L).sub
    (benchmark_continuousOn.comp (density_continuousOn L) (fun _ hx => density_mem_Icc hx))
theorem density_eq_of_mem_densityFiber {L ε : ℝ} {x : Profile} (hx : x ∈ densityFiber L ε) :
    density x = 1 / 2 - ε := by
  have hden : 0 < 2 * (1 + x.1) ^ 2 := by
    have hT : 0 ≤ x.1 := hx.1.1.1.1
    positivity
  have hmoment : 1 + (∑' i, (x.2 i) ^ 2) = 2 * ε * (1 + x.1) ^ 2 := hx.2
  have hmissing : missingDensity x = ε := by
    unfold missingDensity
    apply (div_eq_iff hden.ne').mpr
    nlinarith [hmoment]
  unfold density
  rw [hmissing]
theorem mem_densityFiber_missingDensity {L : ℝ} {x : Profile} (hx : x ∈ space L) :
    x ∈ densityFiber L (missingDensity x) := by
  refine ⟨hx, ?_⟩
  change 1 + (∑' i, (x.2 i) ^ 2) = 2 * missingDensity x * (1 + x.1) ^ 2
  have hden : 1 + x.1 ≠ 0 := by
    have hT : 0 ≤ x.1 := hx.1.1.1
    linarith
  unfold missingDensity
  field_simp
theorem densityWindow_isCompact (L lo hi : ℝ) : IsCompact (densityWindow L lo hi) := by
  have hclosed := (density_continuousOn L).preimage_isClosed_of_isClosed
    (space_isCompact L).isClosed (isClosed_Icc : IsClosed (Set.Icc lo hi))
  exact (space_isCompact L).of_isClosed_subset hclosed Set.inter_subset_left
theorem exists_excess_maximum (L lo hi : ℝ) (hne : (densityWindow L lo hi).Nonempty) :
    ∃ x ∈ densityWindow L lo hi, ∀ y ∈ densityWindow L lo hi, benchmarkExcess y ≤ benchmarkExcess x := by
  exact (densityWindow_isCompact L lo hi).exists_isMaxOn hne
    ((benchmarkExcess_continuousOn L).mono Set.inter_subset_left)
theorem exists_greatest_dust_excess_maximum (L lo hi : ℝ)
    (hne : (densityWindow L lo hi).Nonempty) :
    ∃ x ∈ densityWindow L lo hi,
      (∀ y ∈ densityWindow L lo hi, benchmarkExcess y ≤ benchmarkExcess x) ∧
      ∀ y ∈ densityWindow L lo hi, benchmarkExcess y = benchmarkExcess x → dust y ≤ dust x := by
  obtain ⟨z, hz, hmax⟩ := exists_excess_maximum L lo hi hne
  let K := densityWindow L lo hi ∩ {x | benchmarkExcess x = benchmarkExcess z}
  have hK : IsCompact K := by
    apply (densityWindow_isCompact L lo hi).of_isClosed_subset
    · exact ((benchmarkExcess_continuousOn L).mono Set.inter_subset_left).preimage_isClosed_of_isClosed
        (densityWindow_isCompact L lo hi).isClosed (isClosed_singleton (x := benchmarkExcess z))
    · exact Set.inter_subset_left
  obtain ⟨x, hx, hdust⟩ := exists_greatest_dust hK ⟨z, hz, rfl⟩ (fun _ hy => hy.1.1)
  refine ⟨x, hx.1, ?_, ?_⟩
  · intro y hy
    rw [hx.2]
    exact hmax y hy
  · intro y hy heq
    exact hdust y ⟨hy, heq.trans hx.2⟩
theorem density_maximum_of_excess_maximum {L R lo hi ε : ℝ} {x : Profile}
    (hx : x ∈ densityWindow L lo hi) (hxε : x ∈ densityFiber R ε) (hRL : R ≤ L)
    (hmax : ∀ y ∈ densityWindow L lo hi, benchmarkExcess y ≤ benchmarkExcess x) :
    ∀ y ∈ densityFiber R ε, normalizedValue y ≤ normalizedValue x := by
  intro y hy
  have hyd : density y = density x :=
    (density_eq_of_mem_densityFiber hy).trans (density_eq_of_mem_densityFiber hxε).symm
  have h := hmax y ⟨space_mono hRL hy.1, by change density y ∈ Set.Icc lo hi; rw [hyd]; exact hx.2⟩
  unfold benchmarkExcess at h
  rw [hyd] at h
  linarith
theorem greatest_dust_moment_of_excess_maximum {L R lo hi : ℝ} {x : Profile}
    (hx : x ∈ densityWindow L lo hi) (hRL : R ≤ L)
    (hdust : ∀ y ∈ densityWindow L lo hi, benchmarkExcess y = benchmarkExcess x → dust y ≤ dust x) :
    ∀ y ∈ momentFiber R x.1 (∑' k, (x.2 k) ^ 2),
      limitValue y = limitValue x → dust y ≤ dust x := by
  intro y hy hvalue
  have hyd : density y = density x := by
    unfold density missingDensity
    rw [hy.2.1, hy.2.2]
  apply hdust y ⟨space_mono hRL hy.1, by change density y ∈ Set.Icc lo hi; rw [hyd]; exact hx.2⟩
  unfold benchmarkExcess normalizedValue
  rw [hyd, hy.2.1, hvalue]
theorem total_lt_cutoff_of_above_missing {L ε : ℝ} {x : Profile}
    (hx : x ∈ densityFiber L ε) (hε : 0 < ε) (hvalue : ε < normalizedValue x) :
    x.1 < 1 / Real.sqrt ε - 1 := by
  have h := (above_missing_density_bounds hx hε hvalue).2
  have hM : 0 < 1 + x.1 := by linarith [hx.1.1.1.1]
  have hsqrt := Real.sqrt_pos.mpr hε
  have hprod := (lt_div_iff₀ hM).mp h
  apply (lt_sub_iff_add_lt).mpr
  apply (lt_div_iff₀ hsqrt).mpr
  nlinarith
theorem mem_canonical_densityFiber_of_above_missing {L ε : ℝ} {x : Profile}
    (hx : x ∈ densityFiber L ε) (hε : 0 < ε) (hvalue : ε < normalizedValue x) :
    x ∈ densityFiber (1 / Real.sqrt ε - 1) ε ∧ x.1 < 1 / Real.sqrt ε - 1 := by
  have hT := total_lt_cutoff_of_above_missing hx hε hvalue
  refine ⟨⟨?_, hx.2⟩, hT⟩
  exact ⟨⟨hx.1.1.1, ⟨hT.le, hx.1.1.2.2⟩⟩, hx.1.2⟩
theorem canonical_cutoff_antitone {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε) :
    1 / Real.sqrt ε - 1 ≤ 1 / Real.sqrt δ - 1 := by
  have h := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hδ) (Real.sqrt_le_sqrt hδε)
  linarith
theorem exists_interior_positive_excess_maximum {L lo hi : ℝ}
    {z : Profile} (hz : z ∈ densityWindow L lo hi) (hzvalue : 0 < benchmarkExcess z)
    (hlo : ∀ y ∈ densityWindow L lo hi, density y = lo → benchmarkExcess y ≤ 0)
    (hhi : ∀ y ∈ densityWindow L lo hi, density y = hi → benchmarkExcess y ≤ 0) :
    ∃ x ∈ densityWindow L lo hi, density x ∈ Set.Ioo lo hi ∧ 0 < benchmarkExcess x ∧
      (∀ y ∈ densityWindow L lo hi, benchmarkExcess y ≤ benchmarkExcess x) ∧
      ∀ y ∈ densityWindow L lo hi, benchmarkExcess y = benchmarkExcess x → dust y ≤ dust x := by
  obtain ⟨x, hx, hmax, hdust⟩ := exists_greatest_dust_excess_maximum L lo hi ⟨z, hz⟩
  have hpositive := hzvalue.trans_le (hmax z hz)
  have hlow : lo < density x := by
    apply lt_of_le_of_ne hx.2.1
    intro heq
    exact (not_lt_of_ge (hlo x hx heq.symm)) hpositive
  have hhigh : density x < hi := by
    apply lt_of_le_of_ne hx.2.2
    intro heq
    exact (not_lt_of_ge (hhi x hx heq)) hpositive
  exact ⟨x, hx, ⟨hlow, hhigh⟩, hpositive, hmax, hdust⟩
theorem middle_excess_density_data {x : Profile}
    (hx : x ∈ space (1 / Real.sqrt (2 / 25 : ℝ) - 1))
    (hd : density x ∈ Set.Ioo (3 / 8 : ℝ) (21 / 50))
    (hvalue : benchmark (density x) < normalizedValue x) :
    0 < missingDensity x ∧
      x ∈ densityFiber (1 / Real.sqrt (missingDensity x) - 1) (missingDensity x) ∧
      1 / Real.sqrt (missingDensity x) - 1 ≤ 1 / Real.sqrt (2 / 25 : ℝ) - 1 ∧
      missingDensity x < normalizedValue x := by
  obtain ⟨_, _, _, _, hbaseline, _⟩ := Benchmark.benchmark_head_count_guards hd
  have heq : 1 / 2 - density x = missingDensity x := by unfold density; ring
  rw [heq] at hbaseline
  have hεlower : (2 / 25 : ℝ) < missingDensity x := by
    unfold density at hd
    linarith [hd.2]
  have hε : 0 < missingDensity x := by linarith
  have hεvalue := hbaseline.trans hvalue
  exact ⟨hε, (mem_canonical_densityFiber_of_above_missing (mem_densityFiber_missingDensity hx)
    hε hεvalue).1, canonical_cutoff_antitone (by norm_num) hεlower.le, hεvalue⟩
end Erdos1017.MultipartiteProfiles
end
end
-- MultipartiteExcessVariation
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
open scoped BigOperators
theorem physical_excess_le_maximum {L lo hi : ℝ} {x : MultipartiteProfiles.Profile}
    (hmax : ∀ y ∈ MultipartiteProfiles.densityWindow L lo hi,
      MultipartiteProfiles.benchmarkExcess y ≤ MultipartiteProfiles.benchmarkExcess x)
    (a : ℝ) (ha : 0 < a) (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ a) (hsum : Summable p) (s : ℝ) (hs : 0 ≤ s)
    (hL : (s + ∑' i, p i) / a ≤ L)
    (hQ : (∑' i, (p i) ^ 2) / a ^ 2 ≤ 1)
    (hd : 1 / 2 - (a ^ 2 + ∑' i, (p i) ^ 2) /
      (2 * (a + s + ∑' i, p i) ^ 2) ∈ Set.Icc lo hi)
    {D : Coefficients} (hD : D ∈ feasible) :
    physicalObjective a p s D / (a + s + ∑' i, p i) ^ 2 -
      benchmark (1 / 2 - (a ^ 2 + ∑' i, (p i) ^ 2) /
        (2 * (a + s + ∑' i, p i) ^ 2)) ≤ MultipartiteProfiles.benchmarkExcess x := by
  have hM : 0 < a + s + ∑' i, p i := by
    have hpSum : 0 ≤ ∑' i, p i := tsum_nonneg hp
    linarith
  have hp' : ∀ i, 0 ≤ p i / a := fun i => div_nonneg (hp i) ha.le
  have hsum' := hsum.div_const a
  have hQ' : (∑' i, (p i / a) ^ 2) ≤ 1 := by
    simpa only [div_pow, tsum_div_const] using hQ
  have hp1' (i : ℕ) : p i / a ≤ 1 := (div_le_one ha).mpr (hp1 i)
  obtain ⟨y, hy, hyT, _, hyQ, hyvalue⟩ := MultipartiteProfiles.exists_sorted_representative
    (fun i => p i / a) hp' hp1' hsum' (s / a) (div_nonneg hs ha.le) L
    (by simpa only [tsum_div_const, ← add_div] using hL) hQ'
  have hden : 1 + y.1 = (a + s + ∑' i, p i) / a := by
    rw [hyT, tsum_div_const]
    field_simp
    ring
  have hyd : MultipartiteProfiles.density y =
      1 / 2 - (a ^ 2 + ∑' i, (p i) ^ 2) / (2 * (a + s + ∑' i, p i) ^ 2) := by
    unfold MultipartiteProfiles.density MultipartiteProfiles.missingDensity
    rw [hyQ, hden]
    simp_rw [div_pow, tsum_div_const]
    field_simp
  have hcompare := hmax y ⟨hy, by change MultipartiteProfiles.density y ∈ Set.Icc lo hi; rwa [hyd]⟩
  have hobj := objective_le_value (fun i => p i / a) hp' hsum' (s / a) hD
  have hvalue : physicalObjective a p s D / (a + s + ∑' i, p i) ^ 2 ≤
      MultipartiteProfiles.normalizedValue y := by
    rw [← normalized_physicalObjective a ha p s hM D]
    unfold MultipartiteProfiles.normalizedValue
    rw [← hyvalue, hyT]
    exact div_le_div_of_nonneg_right hobj (sq_nonneg _)
  unfold MultipartiteProfiles.benchmarkExcess at hcompare
  rw [hyd] at hcompare
  change _ ≤ MultipartiteProfiles.normalizedValue x - benchmark (MultipartiteProfiles.density x)
  linarith
theorem physicalObjective_one_transfer {D : Coefficients} (hD : D ∈ feasible)
    (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : Summable p) (s : ℝ)
    (i : ℕ) (t : ℝ) (ht : 0 ≤ p i + t) :
    physicalObjective (1 - t) (Function.update p i (p i + t)) s D =
      objective p s D + t * (headRow p s D i - anchorRow p s D) - head D i * t ^ 2 := by
  rw [physicalObjective_eq_objective, objective_update hD p hp hsum s i _ ht,
    anchorRow_update hD p hp hsum s i]
  ring
theorem one_transfer_excess_local_max {L lo hi : ℝ} {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.space L) (hT : x.1 < L)
    (hQ : (∑' k, (x.2 k) ^ 2) < 1)
    (hd : MultipartiteProfiles.density x ∈ Set.Ioo lo hi)
    (hmax : ∀ y ∈ MultipartiteProfiles.densityWindow L lo hi,
      MultipartiteProfiles.benchmarkExcess y ≤ MultipartiteProfiles.benchmarkExcess x)
    {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (i : ℕ) :
    ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ici 0),
      (MultipartiteProfiles.limitValue x +
        t * (headRow x.2 (MultipartiteProfiles.dust x) D i -
          anchorRow x.2 (MultipartiteProfiles.dust x) D) - head D i * t ^ 2) / (1 + x.1) ^ 2 -
        benchmark (MultipartiteProfiles.density x + ((1 - x.2 i) * t - t ^ 2) / (1 + x.1) ^ 2) ≤
          MultipartiteProfiles.benchmarkExcess x := by
  have hp : ∀ k, 0 ≤ x.2 k := hx.1.1.2
  have hsum := MultipartiteProfiles.atoms_summable hx
  have hsqsum := MultipartiteProfiles.squares_summable hx
  have hs := MultipartiteProfiles.dust_nonneg hx
  have hM : 0 < 1 + x.1 := by linarith [hx.1.1.1]
  let b := Real.sqrt (∑' k, (x.2 k) ^ 2)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b ^ 2 = ∑' k, (x.2 k) ^ 2 := Real.sq_sqrt (tsum_nonneg fun k => sq_nonneg _)
  have hb1 : b < 1 := by nlinarith
  have hpb (k : ℕ) : x.2 k ≤ b := by
    have hk := hsqsum.le_tsum k (fun _ _ => sq_nonneg _)
    nlinarith [hp k]
  have ha : ∀ᶠ t : ℝ in nhds 0, t < (1 - b) / 2 :=
    eventually_lt_nhds (by linarith : (0 : ℝ) < (1 - b) / 2)
  have hct : ContinuousAt (fun t : ℝ => (x.1 + t) / (1 - t)) 0 := by fun_prop (disch := norm_num)
  have hlt : ∀ᶠ t : ℝ in nhds 0, (x.1 + t) / (1 - t) < L :=
    hct.eventually (eventually_lt_nhds (by simpa using hT))
  have hcq : ContinuousAt (fun t : ℝ =>
      ((∑' k, (x.2 k) ^ 2) + 2 * x.2 i * t + t ^ 2) / (1 - t) ^ 2) 0 := by fun_prop (disch := norm_num)
  have hlq : ∀ᶠ t : ℝ in nhds 0,
      ((∑' k, (x.2 k) ^ 2) + 2 * x.2 i * t + t ^ 2) / (1 - t) ^ 2 < 1 :=
    hcq.eventually (eventually_lt_nhds (by simpa using hQ))
  have hcd : ContinuousAt (fun t : ℝ => MultipartiteProfiles.density x +
      ((1 - x.2 i) * t - t ^ 2) / (1 + x.1) ^ 2) 0 := by fun_prop
  have hld : ∀ᶠ t : ℝ in nhds 0, MultipartiteProfiles.density x +
      ((1 - x.2 i) * t - t ^ 2) / (1 + x.1) ^ 2 ∈ Set.Ioo lo hi :=
    hcd.eventually (isOpen_Ioo.mem_nhds (by simpa using hd))
  filter_upwards [ha.filter_mono nhdsWithin_le_nhds, hlt.filter_mono nhdsWithin_le_nhds,
    hlq.filter_mono nhdsWithin_le_nhds, hld.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t hta htl htq htd ht0
  have ht0 : 0 ≤ t := ht0
  have ha0 : 0 < 1 - t := by linarith
  let p := Function.update x.2 i (x.2 i + t)
  have hp' (k : ℕ) : 0 ≤ p k := by
    by_cases hk : k = i
    · subst k; simp only [p, Function.update_self]; linarith [hp i]
    · simpa only [p, Function.update_of_ne hk] using hp k
  have hp1' (k : ℕ) : p k ≤ 1 - t := by
    by_cases hk : k = i
    · subst k; simp only [p, Function.update_self]; linarith [hpb i]
    · simpa only [p, Function.update_of_ne hk] using (by linarith [hpb k] : x.2 k ≤ 1 - t)
  have hpsum : (∑' k, p k) = (∑' k, x.2 k) + t := by
    have h := (hsum.hasSum.update i (x.2 i + t)).tsum_eq
    dsimp [p]
    linarith
  have hpQ : (∑' k, (p k) ^ 2) = (∑' k, (x.2 k) ^ 2) + 2 * x.2 i * t + t ^ 2 := by
    have heq : (fun k => (p k) ^ 2) = Function.update (fun k => (x.2 k) ^ 2) i ((x.2 i + t) ^ 2) := by
      funext k
      by_cases hk : k = i <;> simp [p, hk, Function.update_of_ne]
    rw [heq, (hsqsum.hasSum.update i _).tsum_eq]
    ring
  have htotal : 1 - t + MultipartiteProfiles.dust x + (∑' k, p k) = 1 + x.1 := by
    rw [hpsum, MultipartiteProfiles.dust_eq_sub_tsum hx]
    ring
  have htotal' : (MultipartiteProfiles.dust x + ∑' k, p k) / (1 - t) ≤ L := by
    rw [hpsum, MultipartiteProfiles.dust_eq_sub_tsum hx]
    convert htl.le using 1
    ring
  have hdensity : 1 / 2 - ((1 - t) ^ 2 + ∑' k, (p k) ^ 2) /
      (2 * (1 - t + MultipartiteProfiles.dust x + ∑' k, p k) ^ 2) =
      MultipartiteProfiles.density x + ((1 - x.2 i) * t - t ^ 2) / (1 + x.1) ^ 2 := by
    rw [htotal, hpQ]
    unfold MultipartiteProfiles.density MultipartiteProfiles.missingDensity
    field_simp
    ring
  have hraw := physical_excess_le_maximum hmax (1 - t) ha0 p hp' hp1' (hsum.update i _)
    (MultipartiteProfiles.dust x) hs htotal' (by rw [hpQ]; exact htq.le)
    (by rw [hdensity]; exact ⟨htd.1.le, htd.2.le⟩) hD
  rw [hdensity, htotal, show p = Function.update x.2 i (x.2 i + t) from rfl,
    physicalObjective_one_transfer hD x.2 hp hsum _ i t (by linarith [hp i]), hopt] at hraw
  exact hraw
theorem right_derivative_nonpos_of_local_max {f : ℝ → ℝ} {v : ℝ}
    (hf : HasDerivWithinAt f v (Set.Ici 0) 0)
    (hmax : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ici 0), f t ≤ f 0) : v ≤ 0 := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Set.Ioi 0)).mp
    hf.Ioi_of_Ici
  apply le_of_tendsto ht
  filter_upwards [hmax.filter_mono (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self),
    self_mem_nhdsWithin] with t hft ht0
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hft) (by simpa using le_of_lt ht0)
theorem benchmark_slope_le_multiplier {L lo hi : ℝ} {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.space L) (hT : x.1 < L)
    (hQ : (∑' k, (x.2 k) ^ 2) < 1)
    (hd : MultipartiteProfiles.density x ∈ Set.Ioo lo hi)
    (hmax : ∀ y ∈ MultipartiteProfiles.densityWindow L lo hi,
      MultipartiteProfiles.benchmarkExcess y ≤ MultipartiteProfiles.benchmarkExcess x)
    {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (i : ℕ) (ℓ B : ℝ)
    (hrow : headRow x.2 (MultipartiteProfiles.dust x) D i -
      anchorRow x.2 (MultipartiteProfiles.dust x) D = ℓ * (x.2 i - 1))
    (hB : HasDerivWithinAt benchmark (-B) (Set.Ici (MultipartiteProfiles.density x))
      (MultipartiteProfiles.density x)) : B ≤ ℓ := by
  let M := 1 + x.1
  have hM : 0 < M := by dsimp [M]; linarith [hx.1.1.1]
  have hpi : x.2 i < 1 := by
    have hk := (MultipartiteProfiles.squares_summable hx).le_tsum i (fun _ _ => sq_nonneg _)
    nlinarith [hx.1.1.2 i]
  let f := fun t : ℝ => (MultipartiteProfiles.limitValue x +
    t * (headRow x.2 (MultipartiteProfiles.dust x) D i -
      anchorRow x.2 (MultipartiteProfiles.dust x) D) - head D i * t ^ 2) / M ^ 2
  let g := fun t : ℝ => MultipartiteProfiles.density x + ((1 - x.2 i) * t - t ^ 2) / M ^ 2
  have hf : HasDerivAt f ((headRow x.2 (MultipartiteProfiles.dust x) D i -
      anchorRow x.2 (MultipartiteProfiles.dust x) D) / M ^ 2) 0 := by
    convert (((hasDerivAt_const (0 : ℝ) (MultipartiteProfiles.limitValue x)).add
      ((hasDerivAt_id 0).const_mul (headRow x.2 (MultipartiteProfiles.dust x) D i -
        anchorRow x.2 (MultipartiteProfiles.dust x) D))).sub
      (((hasDerivAt_id 0).pow 2).const_mul (head D i))).div_const (M ^ 2) using 1 <;>
      simp [f, mul_comm]
  have hg : HasDerivAt g ((1 - x.2 i) / M ^ 2) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (MultipartiteProfiles.density x)).add
      ((((hasDerivAt_id 0).const_mul (1 - x.2 i)).sub
        ((hasDerivAt_id 0).pow 2)).div_const (M ^ 2)) using 1 <;> simp [g]
    rfl
  have hmaps : Set.MapsTo g (Set.Icc 0 (1 - x.2 i))
      (Set.Ici (MultipartiteProfiles.density x)) := by
    intro t ht
    change MultipartiteProfiles.density x ≤ g t
    dsimp [g]
    have hnum : 0 ≤ (1 - x.2 i) * t - t ^ 2 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    exact le_add_of_nonneg_right (div_nonneg hnum (sq_nonneg _))
  have hcomp := hB.comp_of_eq 0 (hg.hasDerivWithinAt (s := Set.Icc 0 (1 - x.2 i))) hmaps
    (by simp [g])
  have hcomp' : HasDerivWithinAt (benchmark ∘ g) (-B * ((1 - x.2 i) / M ^ 2)) (Set.Ici 0) 0 :=
    hcomp.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by linarith))
  have hlocal := one_transfer_excess_local_max hx hT hQ hd hmax hD hopt i
  have hlocal' : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ici 0),
      (f t - benchmark (g t)) ≤ f 0 - benchmark (g 0) := by
    simpa only [f, g, M, zero_mul, mul_zero, zero_pow (by omega : 2 ≠ 0), add_zero,
      sub_zero, zero_div, MultipartiteProfiles.benchmarkExcess, MultipartiteProfiles.normalizedValue] using hlocal
  have hnonpos := right_derivative_nonpos_of_local_max (hf.hasDerivWithinAt.sub hcomp') hlocal'
  rw [hrow] at hnonpos
  have hscaled := mul_nonpos_of_nonpos_of_nonneg hnonpos (sq_nonneg M)
  field_simp [hM.ne'] at hscaled
  nlinarith
end Erdos1017.MultipartiteCountableDual
end
end
-- MultipartiteExcessHeadCount
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
open scoped BigOperators
theorem exists_high_multiplier_at_excess_maximum {L ε : ℝ} (hε : 0 < ε)
    {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.densityWindow L (3 / 8) (21 / 50))
    (hxε : x ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε)
    (hRL : 1 / Real.sqrt ε - 1 ≤ L)
    (hd : MultipartiteProfiles.density x ∈ Set.Ioo (3 / 8 : ℝ) (21 / 50))
    (hmax : ∀ y ∈ MultipartiteProfiles.densityWindow L (3 / 8) (21 / 50),
      MultipartiteProfiles.benchmarkExcess y ≤ MultipartiteProfiles.benchmarkExcess x)
    (hvalue : benchmark (MultipartiteProfiles.density x) < MultipartiteProfiles.normalizedValue x)
    {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (i : ℕ) (hi : 0 < x.2 i) :
    ∃ ℓ : ℝ, 1 / 2 < ℓ ∧
      (∀ k, 0 < x.2 k → headRow x.2 (MultipartiteProfiles.dust x) D k -
        anchorRow x.2 (MultipartiteProfiles.dust x) D = ℓ * (x.2 k - 1)) ∧
      ∀ j k, j ≠ k → 0 < x.2 j → 0 < x.2 k →
        -MultipartiteCountableMeasure.kernel D (.inl (some j)) (.inl (some k)) ≤ ℓ := by
  obtain ⟨B, hB, hBhalf, _, hBvalue, _⟩ := Benchmark.benchmark_head_count_guards hd
  have hεvalue : ε < MultipartiteProfiles.normalizedValue x := by
    rw [MultipartiteProfiles.density_eq_of_mem_densityFiber hxε] at hBvalue hvalue
    linarith
  have hmaxDensity := MultipartiteProfiles.density_maximum_of_excess_maximum hx hxε hRL hmax
  obtain ⟨ℓ, hrows, hpair, _⟩ := exists_unique_head_multiplier hε hxε hmaxDensity hεvalue hD hopt i hi
  have hT : x.1 < L := (MultipartiteProfiles.total_lt_cutoff_of_above_missing hxε hε hεvalue).trans_le hRL
  have hQ := (MultipartiteProfiles.above_missing_density_bounds hxε hε hεvalue).1
  have hBℓ := benchmark_slope_le_multiplier hx.1 hT hQ hd hmax hD hopt i ℓ B (hrows i hi) hB
  exact ⟨ℓ, hBhalf.trans_le hBℓ, hrows, hpair⟩
theorem atom_cutoff_lt_benchmark_cutoff {a r c b ε ℓ B : ℝ}
    (har : a ≤ r) (hr : 0 < r) (hε : 0 < ε)
    (hb : ε < b) (hbc : b < c) (hB : B < 1) (hBℓ : B ≤ ℓ) (hℓ : ℓ < 1) :
    a * (1 - ℓ) / (2 * (c - ℓ * ε)) < r * (1 - B) / (2 * (b - B * ε)) := by
  have hden : 0 < c - ℓ * ε := by nlinarith
  have hdenB : 0 < b - B * ε := by nlinarith
  have hratio : (1 - ℓ) * (b - B * ε) < (1 - B) * (c - ℓ * ε) := by
    have hpositive := add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr hB) (sub_pos.mpr hbc))
      (mul_nonneg (sub_nonneg.mpr hBℓ) (sub_nonneg.mpr hb.le))
    nlinarith
  apply (div_lt_div_iff₀ (by positivity : 0 < 2 * (c - ℓ * ε))
    (by positivity : 0 < 2 * (b - B * ε))).mpr
  have hnum := mul_le_mul_of_nonneg_right har (by positivity : 0 ≤ 1 - ℓ)
  have hleft := mul_le_mul_of_nonneg_right hnum hdenB.le
  have hright := mul_lt_mul_of_pos_left hratio hr
  nlinarith
theorem anchor_le_sqrt_missing {L ε : ℝ} {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.densityFiber L ε) (hε : 0 < ε) :
    1 / (1 + x.1) ≤ Real.sqrt (2 * ε) := by
  have hM : 0 < 1 + x.1 := by linarith [hx.1.1.1.1]
  have hQ : 0 ≤ ∑' k, (x.2 k) ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hmoment : 1 + (∑' k, (x.2 k) ^ 2) = 2 * ε * (1 + x.1) ^ 2 := hx.2
  have hsqrt := Real.sq_sqrt (by positivity : 0 ≤ 2 * ε)
  have hsqrt0 := Real.sqrt_nonneg (2 * ε)
  have ha : 0 ≤ 1 / (1 + x.1) := by positivity
  have ha2 : (1 / (1 + x.1)) ^ 2 ≤ 2 * ε := by
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hM)).mpr
    nlinarith
  nlinarith
theorem head_count_le_two_at_excess_maximum {L ε : ℝ} (hε : 0 < ε)
    {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.densityWindow L (3 / 8) (21 / 50))
    (hxε : x ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε)
    (hRL : 1 / Real.sqrt ε - 1 ≤ L)
    (hd : MultipartiteProfiles.density x ∈ Set.Ioo (3 / 8 : ℝ) (21 / 50))
    (hmax : ∀ y ∈ MultipartiteProfiles.densityWindow L (3 / 8) (21 / 50),
      MultipartiteProfiles.benchmarkExcess y ≤ MultipartiteProfiles.benchmarkExcess x)
    (hdust : ∀ y ∈ MultipartiteProfiles.densityWindow L (3 / 8) (21 / 50),
      MultipartiteProfiles.benchmarkExcess y = MultipartiteProfiles.benchmarkExcess x →
        MultipartiteProfiles.dust y ≤ MultipartiteProfiles.dust x)
    (hvalue : benchmark (MultipartiteProfiles.density x) < MultipartiteProfiles.normalizedValue x)
    {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (i j : ℕ) (hij : i ≠ j) (hi : 0 < x.2 i) (hj : 0 < x.2 j) :
    0 < MultipartiteProfiles.dust x ∧ Finite {k // 0 < x.2 k} ∧ Nat.card {k // 0 < x.2 k} ≤ 2 := by
  obtain ⟨ℓ, hℓ, hrows, _⟩ := exists_high_multiplier_at_excess_maximum hε hx hxε hRL hd hmax hvalue hD hopt i hi
  obtain ⟨B, hB, _, hB1, hBvalue, hphi⟩ := Benchmark.benchmark_head_count_guards hd
  have heq : 1 / 2 - MultipartiteProfiles.density x = ε := by
    rw [MultipartiteProfiles.density_eq_of_mem_densityFiber hxε]
    ring
  have hroot : 1 - 2 * MultipartiteProfiles.density x = 2 * ε := by
    linarith
  rw [heq] at hBvalue
  rw [hroot, heq] at hphi
  have hεvalue : ε < MultipartiteProfiles.normalizedValue x := hBvalue.trans hvalue
  have hmaxDensity := MultipartiteProfiles.density_maximum_of_excess_maximum hx hxε hRL hmax
  have hdustMoment := MultipartiteProfiles.greatest_dust_moment_of_excess_maximum hx hRL hdust
  have hmaxMoment : ∀ y ∈ MultipartiteProfiles.momentFiber (1 / Real.sqrt ε - 1) x.1 (∑' k, (x.2 k) ^ 2),
      MultipartiteProfiles.limitValue y ≤ MultipartiteProfiles.limitValue x := by
    intro y hy
    have hyε : y ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε := by
      refine ⟨hy.1, ?_⟩
      change 1 + (∑' k, (y.2 k) ^ 2) = 2 * ε * (1 + y.1) ^ 2
      rw [hy.2.1, hy.2.2]
      exact hxε.2
    have h := hmaxDensity y hyε
    change MultipartiteProfiles.limitValue y / (1 + y.1) ^ 2 ≤
      MultipartiteProfiles.limitValue x / (1 + x.1) ^ 2 at h
    rw [hy.2.1] at h
    exact (div_le_div_iff_of_pos_right (by have := hxε.1.1.1.1; positivity)).mp h
  have hti := head_lt_one_at_greatest_dust hxε.1 hmaxMoment hdustMoment hD hopt i j hij hi hj
  have hℓ1 := (twoRepeat_bounds_of_half_lt_multiplier hε hxε hmaxDensity hεvalue hD hopt
    ℓ hℓ i hi hti (hrows i hi)).2.2
  have hT : x.1 < L := (MultipartiteProfiles.total_lt_cutoff_of_above_missing hxε hε hεvalue).trans_le hRL
  have hQ := (MultipartiteProfiles.above_missing_density_bounds hxε hε hεvalue).1
  have hBℓ := benchmark_slope_le_multiplier hx.1 hT hQ hd hmax hD hopt i ℓ B (hrows i hi) hB
  have hcutoff := atom_cutoff_lt_benchmark_cutoff (anchor_le_sqrt_missing hxε hε)
    (Real.sqrt_pos.mpr (by positivity : 0 < 2 * ε)) hε hBvalue hvalue hB1 hBℓ hℓ1
  have hcutoff2 : (1 / (1 + x.1)) * (1 - ℓ) /
      (2 * (MultipartiteProfiles.normalizedValue x - ℓ * ε)) < 2 := hcutoff.trans hphi
  obtain ⟨hs, hfinite, hcard⟩ := head_count_of_half_lt_multiplier hε hxε hmaxDensity hdustMoment
    hεvalue hD hopt ℓ hℓ hrows i j hij hi hj
  refine ⟨hs, hfinite, hcard.trans ?_⟩
  exact Nat.ceil_le.mpr (by exact hcutoff2.le)
end Erdos1017.MultipartiteCountableDual
end
end
-- TightCounts
section
noncomputable section
namespace Erdos1017.TightCounts
def value (C s p : ℝ) (n : ℕ) : ℝ :=
  C + (n : ℝ) * s - p * (n : ℝ) * ((n : ℝ) - 1) / 2
theorem slope_of_adjacent_tight (C s p : ℝ) (k : ℕ)
    (hk : value C s p k = 1) (hk₁ : value C s p (k + 1) = 1) :
    s = p * (k : ℝ) := by
  simp only [value, Nat.cast_add, Nat.cast_one] at hk hk₁
  nlinarith
theorem slope_le_of_tight (C s p : ℝ) (k : ℕ)
    (h : ∀ n, value C s p n ≤ 1) (hk : value C s p k = 1) :
    s ≤ p * (k : ℝ) := by
  have hk₁ := h (k + 1)
  simp only [value, Nat.cast_add, Nat.cast_one] at hk hk₁
  nlinarith
theorem tight_counts_adjacent (C s p : ℝ) (hp : 0 < p)
    (h : ∀ n, value C s p n ≤ 1) (m n : ℕ)
    (hmn : m < n) (hm : value C s p m = 1) (hn : value C s p n = 1) :
    n = m + 1 := by
  have hs := slope_le_of_tight C s p m h hm
  by_contra hne
  have hgap : m + 2 ≤ n := by omega
  have hgap' : (m : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hgap
  have hprod := mul_nonneg (show 0 ≤ (n : ℝ) - (m : ℝ) by linarith)
    (sub_nonneg.mpr hs)
  have hpos := mul_pos hp
    (show 0 < ((n : ℝ) - (m : ℝ)) * ((n : ℝ) - (m : ℝ) - 1) by
      apply mul_pos <;> linarith)
  simp only [value] at hm hn
  nlinarith
theorem no_three_tight (C s p : ℝ) (hp : 0 < p)
    (h : ∀ n, value C s p n ≤ 1) (a b c : ℕ) (hab : a < b) (hbc : b < c) :
    ¬ (value C s p a = 1 ∧ value C s p b = 1 ∧ value C s p c = 1) := by
  rintro ⟨ha, hb, hc⟩
  have hab' := tight_counts_adjacent C s p hp h a b hab ha hb
  have hac' := tight_counts_adjacent C s p hp h a c (hab.trans hbc) ha hc
  omega
theorem gap_nonneg (k n : ℕ) :
    0 ≤ ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) := by
  rcases le_or_gt n k with h | h
  · have h' : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
    apply mul_nonneg_of_nonpos_of_nonpos <;> linarith
  · have h' : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    apply mul_nonneg <;> linarith
theorem integer_slope_maximizers (C s p : ℝ) (hp : 0 < p) (k : ℕ)
    (hs : s = p * (k : ℝ)) :
    value C s p (k + 1) = value C s p k ∧
      ∀ n, value C s p n ≤ value C s p k := by
  constructor
  · simp only [value, hs, Nat.cast_add, Nat.cast_one]
    ring
  · intro n
    have hprod := mul_nonneg hp.le (gap_nonneg k n)
    simp only [value, hs]
    nlinarith
theorem integer_slope_maximum_iff (C s p : ℝ) (hp : 0 < p) (k n : ℕ)
    (hs : s = p * (k : ℝ)) :
    value C s p n = value C s p k ↔ n = k ∨ n = k + 1 := by
  constructor
  · intro h
    have hgap : ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) = 0 := by
      have hzero : p * (((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1)) = 0 := by
        simp only [value, hs] at h
        nlinarith
      exact (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hp)
    rcases mul_eq_zero.mp hgap with h | h
    · left
      exact_mod_cast (sub_eq_zero.mp h)
    · right
      have h' : (n : ℝ) = (k : ℝ) + 1 := by linarith
      exact_mod_cast h'
  · rintro (rfl | rfl)
    · rfl
    · exact (integer_slope_maximizers C s p hp k hs).1
theorem maximizers_of_integer_ratio (C s p : ℝ) (hp : 0 < p) (k : ℕ)
    (hs : s / p = (k : ℝ)) :
    value C s p (k + 1) = value C s p k ∧
      ∀ n, value C s p n ≤ value C s p k := by
  apply integer_slope_maximizers C s p hp k
  have h := (div_eq_iff (ne_of_gt hp)).mp hs
  nlinarith
theorem adjacent_tight_of_integer_slope (C s p : ℝ) (hp : 0 < p) (k : ℕ)
    (hs : s = p * (k : ℝ)) (h : ∀ n, value C s p n ≤ 1)
    (htight : ∃ n, value C s p n = 1) :
    value C s p k = 1 ∧ value C s p (k + 1) = 1 := by
  obtain ⟨heq, hmax⟩ := integer_slope_maximizers C s p hp k hs
  obtain ⟨n, hn⟩ := htight
  have hk : value C s p k = 1 := le_antisymm (h k) (hn ▸ hmax n)
  exact ⟨hk, heq.trans hk⟩
end Erdos1017.TightCounts
end
end
-- PolyhedralVertex
section
open Filter Set
open scoped Topology
namespace Erdos1017.PolyhedralVertex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]
theorem active_direction_eq_zero
    (S : Set E) (x : E) (L : ι → E →L[ℝ] ℝ)
    (hx : x ∈ S.extremePoints ℝ)
    (hfeas : ∀ i, L i x ≤ 1)
    (hlocal : ∃ U ∈ 𝓝 x, ∀ y ∈ U, (∀ i, L i y ≤ 1) → y ∈ S)
    (v : E) (hactive : ∀ i, L i x = 1 → L i v = 0) : v = 0 := by
  obtain ⟨U, hU, hlocal⟩ := hlocal
  have hmove : ContinuousAt (fun t : ℝ => x + t • v) 0 := by fun_prop
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ U := by
    have hlim : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
      simpa using hmove.tendsto
    exact hlim.eventually hU
  have htest (i : ι) : ∀ᶠ t : ℝ in 𝓝 0, L i (x + t • v) ≤ 1 := by
    by_cases hi : L i x = 1
    · filter_upwards [] with t
      simp [map_add, map_smul, hi, hactive i hi]
    · have hi' : L i x < 1 := lt_of_le_of_ne (hfeas i) hi
      have hcont : ContinuousAt (fun t : ℝ => L i (x + t • v)) 0 := by fun_prop
      have hlim : Tendsto (fun t : ℝ => L i (x + t • v)) (𝓝 0) (𝓝 (L i x)) := by
        simpa using hcont.tendsto
      filter_upwards [hlim.eventually_lt_const hi'] with t ht
      exact ht.le
  have hall : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, L i (x + t • v) ≤ 1 :=
    Filter.eventually_all.mpr htest
  have hS : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ S := by
    filter_upwards [hnear, hall] with t ht htests
    exact hlocal _ ht htests
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hS
  have hhalf : 0 < δ / 2 := by linarith
  have hplus : x + (δ / 2) • v ∈ S := by
    apply hball
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hhalf]
    linarith
  have hminus : x - (δ / 2) • v ∈ S := by
    have ht : -(δ / 2) ∈ Metric.ball (0 : ℝ) δ := by
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hhalf]
      linarith
    simpa [neg_smul, sub_eq_add_neg] using hball ht
  have heq := hx.2 hplus hminus (mem_openSegment_add_sub (𝕜 := ℝ) x ((δ / 2) • v))
  have hzero : (δ / 2) • v = 0 := by
    apply add_left_cancel (a := x)
    simpa using heq
  exact (smul_eq_zero.mp hzero).resolve_left (ne_of_gt hhalf)
theorem active_evaluation_injective
    (S : Set E) (x : E) (L : ι → E →L[ℝ] ℝ)
    (hx : x ∈ S.extremePoints ℝ)
    (hfeas : ∀ i, L i x ≤ 1)
    (hlocal : ∃ U ∈ 𝓝 x, ∀ y ∈ U, (∀ i, L i y ≤ 1) → y ∈ S) :
    Function.Injective (fun v : E => fun i : {i : ι // L i x = 1} => L i.val v) := by
  intro v w h
  apply sub_eq_zero.mp
  apply active_direction_eq_zero S x L hx hfeas hlocal (v - w)
  intro i hi
  have heq := congrFun h (⟨i, hi⟩ : {i : ι // L i x = 1})
  simpa only [map_sub, sub_eq_zero] using heq
theorem finrank_le_active_card [FiniteDimensional ℝ E]
    (S : Set E) (x : E) (L : ι → E →L[ℝ] ℝ)
    (hx : x ∈ S.extremePoints ℝ)
    (hfeas : ∀ i, L i x ≤ 1)
    (hlocal : ∃ U ∈ 𝓝 x, ∀ y ∈ U, (∀ i, L i y ≤ 1) → y ∈ S) :
    Module.finrank ℝ E ≤ Nat.card {i : ι // L i x = 1} := by
  classical
  let A := {i : ι // L i x = 1}
  let T : E →ₗ[ℝ] (A → ℝ) := LinearMap.pi fun i => (L i.val).toLinearMap
  have hT : Function.Injective T :=
    active_evaluation_injective S x L hx hfeas hlocal
  have hr := LinearMap.finrank_le_finrank_of_injective hT
  simpa [Module.finrank_pi_fintype, Nat.card_eq_fintype_card, A] using hr
end Erdos1017.PolyhedralVertex
end
-- VertexClassification
section
noncomputable section
namespace Erdos1017.VertexClassification
open Filter Set
open scoped Topology
abbrev Coefficients := Fin 7 → ℝ
abbrev State := Bool × Bool
abbrev Test := State × ℕ
def constant (state : State) : Coefficients →ₗ[ℝ] ℝ :=
  (if state.1 then (LinearMap.proj 0 : Coefficients →ₗ[ℝ] ℝ) else 0) +
    (if state.2 then (LinearMap.proj 1 : Coefficients →ₗ[ℝ] ℝ) else 0) -
    (if state.1 && state.2 then (LinearMap.proj 3 : Coefficients →ₗ[ℝ] ℝ) else 0)
def slope (state : State) : Coefficients →ₗ[ℝ] ℝ :=
  (LinearMap.proj 2 : Coefficients →ₗ[ℝ] ℝ) - (if state.1 then (LinearMap.proj 4 : Coefficients →ₗ[ℝ] ℝ) else 0) -
    (if state.2 then (LinearMap.proj 5 : Coefficients →ₗ[ℝ] ℝ) else 0)
def test (i : Test) : Coefficients →ₗ[ℝ] ℝ :=
  constant i.1 + (i.2 : ℝ) • slope i.1 -
    ((i.2 : ℝ) * ((i.2 : ℝ) - 1) / 2) • (LinearMap.proj 6 : Coefficients →ₗ[ℝ] ℝ)
def feasible : Set Coefficients :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ i, test i x ≤ 1}
theorem test_eq_value (x : Coefficients) (state : State) (n : ℕ) :
    test (state, n) x = TightCounts.value (constant state x) (slope state x) (x 6) n := by
  simp only [test, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, TightCounts.value]
  ring
theorem uniform_tail (M a : ℝ) (hM : 0 < M) (ha : 0 < a) :
    ∃ N : ℕ, ∀ (C s p : ℝ), C ≤ M → s ≤ M → a ≤ p →
      ∀ n : ℕ, N ≤ n → TightCounts.value C s p n < 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * M / a + 2)
  refine ⟨N, ?_⟩
  intro C s p hC hs hp n hn
  have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hratio : 0 < 4 * M / a := div_pos (by positivity) ha
  have hn₂ : 2 < (n : ℝ) := by linarith
  have hlarge : 4 * M < a * ((n : ℝ) - 1) := by
    have h := (div_lt_iff₀ ha).mp (show 4 * M / a < (n : ℝ) - 1 by linarith)
    nlinarith
  have hlinear := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ n by positivity)
  have hpen := mul_nonneg (sub_nonneg.mpr hp)
    (show 0 ≤ (n : ℝ) * ((n : ℝ) - 1) by apply mul_nonneg <;> linarith)
  have hdecay := mul_pos (show 0 < (n : ℝ) by positivity)
    (show 0 < a * ((n : ℝ) - 1) - 4 * M by linarith)
  have hMscale := mul_pos hM (show 0 < (n : ℝ) - 1 by linarith)
  unfold TightCounts.value
  nlinarith
theorem state_tail_neighborhood (x : Coefficients) (hp : 0 < x 6) (state : State) :
    ∃ N : ℕ, ∀ᶠ y in 𝓝 x, ∀ n : ℕ, N ≤ n → test (state, n) y < 1 := by
  let M := |constant state x| + |slope state x| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨N, hN⟩ := uniform_tail M (x 6 / 2) hM (half_pos hp)
  have hC : ∀ᶠ y in 𝓝 x, constant state y < M :=
    (constant state).continuous_of_finiteDimensional.continuousAt.eventually_lt_const
      (by dsimp [M]; have := le_abs_self (constant state x); have := abs_nonneg (slope state x); linarith)
  have hS : ∀ᶠ y in 𝓝 x, slope state y < M :=
    (slope state).continuous_of_finiteDimensional.continuousAt.eventually_lt_const
      (by dsimp [M]; have := le_abs_self (slope state x); have := abs_nonneg (constant state x); linarith)
  have hP : ∀ᶠ y in 𝓝 x, x 6 / 2 < y 6 :=
    (continuous_apply 6).continuousAt.eventually_const_lt (by linarith)
  refine ⟨N, ?_⟩
  filter_upwards [hC, hS, hP] with y hC hS hP
  intro n hn
  rw [test_eq_value]
  exact hN _ _ _ hC.le hS.le hP.le n hn
theorem local_finiteness (x : Coefficients) (hx : ∀ i, 0 < x i) :
    ∃ N : ℕ, ∀ᶠ y in 𝓝 x,
      (∀ i, 0 < y i) ∧ ∀ state n, N ≤ n → test (state, n) y < 1 := by
  choose N hN using state_tail_neighborhood x (hx 6)
  have htail := Filter.eventually_all.mpr hN
  have hpos : ∀ᶠ y in 𝓝 x, ∀ i, 0 < y i := by
    apply Filter.eventually_all.mpr
    intro i
    exact (continuous_apply i).continuousAt.eventually_const_lt (hx i)
  refine ⟨Finset.univ.sup N, ?_⟩
  filter_upwards [htail, hpos] with y hy hpos
  refine ⟨hpos, ?_⟩
  intro state n hn
  exact hy state n ((Finset.le_sup (Finset.mem_univ state)).trans hn)
theorem seven_active_tests (x : Coefficients)
    (hvertex : x ∈ feasible.extremePoints ℝ) (hx : ∀ i, 0 < x i) :
    ∃ N : ℕ, 7 ≤ Nat.card {i : State × Fin N // test (i.1, i.2.val) x = 1} := by
  obtain ⟨N, hN⟩ := local_finiteness x hx
  let L : State × Fin N → Coefficients →L[ℝ] ℝ :=
    fun i => (test (i.1, i.2.val)).toContinuousLinearMap
  have hlocal : ∃ U ∈ 𝓝 x, ∀ y ∈ U, (∀ i, L i y ≤ 1) → y ∈ feasible := by
    refine ⟨{y | (∀ i, 0 < y i) ∧ ∀ state n, N ≤ n → test (state, n) y < 1}, hN, ?_⟩
    intro y hy htests
    refine ⟨fun i => (hy.1 i).le, ?_⟩
    rintro ⟨state, n⟩
    by_cases hn : n < N
    · exact htests (state, ⟨n, hn⟩)
    · exact (hy.2 state n (Nat.le_of_not_gt hn)).le
  have hcard := PolyhedralVertex.finrank_le_active_card feasible x L hvertex
    (fun i => hvertex.1.2 (i.1, i.2.val)) hlocal
  refine ⟨N, ?_⟩
  simpa [L, Module.finrank_pi_fintype] using hcard
def tightCounts (x : Coefficients) (N : ℕ) (state : State) : Finset ℕ :=
  (Finset.range N).filter fun n => test (state, n) x = 1
theorem tightCounts_card_le_two (x : Coefficients) (hx : x ∈ feasible)
    (hp : 0 < x 6) (N : ℕ) (state : State) :
    (tightCounts x N state).card ≤ 2 := by
  classical
  let T := tightCounts x N state
  by_cases hT : T.Nonempty
  · let k := T.min' hT
    have hk : k ∈ T := Finset.min'_mem T hT
    have hsub : T ⊆ {k, k + 1} := by
      intro n hn
      have hkn : k ≤ n := Finset.min'_le T n hn
      by_cases heq : k = n
      · simp [← heq]
      · have hlt : k < n := lt_of_le_of_ne hkn heq
        have hkt : test (state, k) x = 1 := (Finset.mem_filter.mp hk).2
        have hnt : test (state, n) x = 1 := (Finset.mem_filter.mp hn).2
        have hadj := TightCounts.tight_counts_adjacent (constant state x) (slope state x)
          (x 6) hp (fun m => by rw [← test_eq_value]; exact hx.2 (state, m))
          k n hlt (by rwa [← test_eq_value]) (by rwa [← test_eq_value])
        simp [hadj]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · have : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    simp_all [T]
theorem active_card_eq_sum (x : Coefficients) (N : ℕ) :
    Nat.card {i : State × Fin N // test (i.1, i.2.val) x = 1} =
      ∑ state : State, (tightCounts x N state).card := by
  classical
  rw [Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      (fun state (n : Fin N) => test (state, n.val) x = 1)), Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro state _
  let e : {n : Fin N // test (state, n.val) x = 1} ≃
      {n : ℕ // n ∈ tightCounts x N state} :=
    { toFun := fun n => ⟨n.val.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr n.val.isLt, n.property⟩⟩
      invFun := fun n => ⟨⟨n.val, Finset.mem_range.mp (Finset.mem_filter.mp n.property).1⟩,
        (Finset.mem_filter.mp n.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa using Fintype.card_congr e
theorem every_state_tight (x : Coefficients)
    (hvertex : x ∈ feasible.extremePoints ℝ) (hx : ∀ i, 0 < x i) :
    ∀ state, ∃ n, test (state, n) x = 1 := by
  obtain ⟨N, hN⟩ := seven_active_tests x hvertex hx
  rw [active_card_eq_sum] at hN
  have hbound := tightCounts_card_le_two x hvertex.1 (hx 6) N
  intro state
  have hcard : 0 < (tightCounts x N state).card := by
    have h00 := hbound (false, false)
    have h10 := hbound (true, false)
    have h01 := hbound (false, true)
    have h11 := hbound (true, true)
    simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hN
    rcases state with ⟨a, b⟩
    cases a <;> cases b <;> omega
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hcard
  exact ⟨n, (Finset.mem_filter.mp hn).2⟩
def DoubleTight (x : Coefficients) (state : State) : Prop :=
  ∃ k : ℕ, test (state, k) x = 1 ∧ test (state, k + 1) x = 1
theorem doubleTight_of_card_two (x : Coefficients) (hx : x ∈ feasible)
    (hp : 0 < x 6) (N : ℕ) (state : State)
    (hcard : (tightCounts x N state).card = 2) : DoubleTight x state := by
  obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard
  have ha : test (state, a) x = 1 := by
    have : a ∈ tightCounts x N state := by rw [hset]; simp
    exact (Finset.mem_filter.mp this).2
  have hb : test (state, b) x = 1 := by
    have : b ∈ tightCounts x N state := by rw [hset]; simp
    exact (Finset.mem_filter.mp this).2
  have hadj : ∀ m n, m < n → test (state, m) x = 1 → test (state, n) x = 1 → n = m + 1 := by
    intro m n hmn hm hn
    exact TightCounts.tight_counts_adjacent _ _ _ hp
      (fun k => by rw [← test_eq_value]; exact hx.2 (state, k)) m n hmn
      (by rwa [← test_eq_value]) (by rwa [← test_eq_value])
  rcases lt_or_gt_of_ne hab with hab | hba
  · exact ⟨a, ha, by simpa [hadj a b hab ha hb] using hb⟩
  · exact ⟨b, hb, by simpa [hadj b a hba hb ha] using ha⟩
theorem at_most_one_not_doubleTight (x : Coefficients)
    (hvertex : x ∈ feasible.extremePoints ℝ) (hx : ∀ i, 0 < x i)
    (state other : State) (hne : state ≠ other) :
    DoubleTight x state ∨ DoubleTight x other := by
  obtain ⟨N, hN⟩ := seven_active_tests x hvertex hx
  rw [active_card_eq_sum] at hN
  have hbound := tightCounts_card_le_two x hvertex.1 (hx 6) N
  by_contra h
  have hs : (tightCounts x N state).card ≤ 1 := by
    have hb := hbound state
    have hn : (tightCounts x N state).card ≠ 2 :=
      fun hc => h (Or.inl (doubleTight_of_card_two x hvertex.1 (hx 6) N state hc))
    omega
  have ho : (tightCounts x N other).card ≤ 1 := by
    have hb := hbound other
    have hn : (tightCounts x N other).card ≠ 2 :=
      fun hc => h (Or.inr (doubleTight_of_card_two x hvertex.1 (hx 6) N other hc))
    omega
  have h00 := hbound (false, false)
  have h10 := hbound (true, false)
  have h01 := hbound (false, true)
  have h11 := hbound (true, true)
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hN
  rcases state with ⟨a, b⟩
  rcases other with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all <;> omega
theorem slope_of_doubleTight (x : Coefficients) (state : State)
    (h : DoubleTight x state) : ∃ k : ℕ, slope state x = x 6 * (k : ℝ) := by
  obtain ⟨k, hk, hk₁⟩ := h
  refine ⟨k, ?_⟩
  exact TightCounts.slope_of_adjacent_tight _ _ _ k
    (by rwa [← test_eq_value]) (by rwa [← test_eq_value])
theorem slope_relation (x : Coefficients) :
    slope (false, false) x + slope (true, true) x =
      slope (true, false) x + slope (false, true) x := by
  simp [slope]
  ring
theorem integer_slopes (x : Coefficients)
    (hvertex : x ∈ feasible.extremePoints ℝ) (hx : ∀ i, 0 < x i) :
    ∀ state, ∃ z : ℤ, slope state x = x 6 * (z : ℝ) := by
  intro state
  by_cases hd : DoubleTight x state
  · obtain ⟨k, hk⟩ := slope_of_doubleTight x state hd
    exact ⟨(k : ℤ), by simpa using hk⟩
  have hothers : ∀ other, other ≠ state → ∃ k : ℕ, slope other x = x 6 * (k : ℝ) := by
    intro other hne
    exact slope_of_doubleTight x other
      ((at_most_one_not_doubleTight x hvertex hx state other hne.symm).resolve_left hd)
  have hrel := slope_relation x
  rcases state with ⟨a, b⟩
  cases a <;> cases b
  · obtain ⟨k, hk⟩ := hothers (true, false) (by decide)
    obtain ⟨l, hl⟩ := hothers (false, true) (by decide)
    obtain ⟨m, hm⟩ := hothers (true, true) (by decide)
    refine ⟨(k : ℤ) + (l : ℤ) - (m : ℤ), ?_⟩
    push_cast
    nlinarith
  · obtain ⟨j, hj⟩ := hothers (false, false) (by decide)
    obtain ⟨k, hk⟩ := hothers (true, false) (by decide)
    obtain ⟨m, hm⟩ := hothers (true, true) (by decide)
    refine ⟨(j : ℤ) + (m : ℤ) - (k : ℤ), ?_⟩
    push_cast
    nlinarith
  · obtain ⟨j, hj⟩ := hothers (false, false) (by decide)
    obtain ⟨l, hl⟩ := hothers (false, true) (by decide)
    obtain ⟨m, hm⟩ := hothers (true, true) (by decide)
    refine ⟨(j : ℤ) + (m : ℤ) - (l : ℤ), ?_⟩
    push_cast
    nlinarith
  · obtain ⟨j, hj⟩ := hothers (false, false) (by decide)
    obtain ⟨k, hk⟩ := hothers (true, false) (by decide)
    obtain ⟨l, hl⟩ := hothers (false, true) (by decide)
    refine ⟨(k : ℤ) + (l : ℤ) - (j : ℤ), ?_⟩
    push_cast
    nlinarith
theorem doubleTight_of_nonneg_slope (x : Coefficients)
    (hvertex : x ∈ feasible.extremePoints ℝ) (hx : ∀ i, 0 < x i)
    (state : State) (hs : 0 ≤ slope state x) : DoubleTight x state := by
  obtain ⟨z, hz⟩ := integer_slopes x hvertex hx state
  have hz₀ : (0 : ℝ) ≤ (z : ℝ) := by nlinarith [hx 6]
  have hz₀' : 0 ≤ z := by exact_mod_cast hz₀
  have hk : slope state x = x 6 * (z.toNat : ℝ) := by
    have hcast : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz₀'
    rwa [hcast]
  have h := TightCounts.adjacent_tight_of_integer_slope
    (constant state x) (slope state x) (x 6) (hx 6) z.toNat hk
    (fun n => by rw [← test_eq_value]; exact hvertex.1.2 (state, n))
    (by simpa only [test_eq_value] using every_state_tight x hvertex hx state)
  exact ⟨z.toNat, by simpa only [test_eq_value] using h⟩
theorem first_three_doubleTight (x : Coefficients)
    (hvertex : x ∈ feasible.extremePoints ℝ) (hx : ∀ i, 0 < x i) :
    DoubleTight x (false, false) ∧ DoubleTight x (true, false) ∧
      DoubleTight x (false, true) := by
  have h00 : DoubleTight x (false, false) :=
    doubleTight_of_nonneg_slope x hvertex hx _ (by simpa [slope] using (hx 2).le)
  have h10 : DoubleTight x (true, false) := by
    by_contra h
    have h11 := (at_most_one_not_doubleTight x hvertex hx
      (true, false) (true, true) (by decide)).resolve_left h
    obtain ⟨k, hk⟩ := slope_of_doubleTight x (true, true) h11
    have hs : 0 ≤ slope (true, false) x := by
      have hk₀ : (0 : ℝ) ≤ k := by positivity
      simp [slope] at hk ⊢
      nlinarith [hx 6, hx 5]
    exact h (doubleTight_of_nonneg_slope x hvertex hx _ hs)
  have h01 : DoubleTight x (false, true) := by
    by_contra h
    have h11 := (at_most_one_not_doubleTight x hvertex hx
      (false, true) (true, true) (by decide)).resolve_left h
    obtain ⟨k, hk⟩ := slope_of_doubleTight x (true, true) h11
    have hs : 0 ≤ slope (false, true) x := by
      have hk₀ : (0 : ℝ) ≤ k := by positivity
      simp [slope] at hk ⊢
      nlinarith [hx 6, hx 4]
    exact h (doubleTight_of_nonneg_slope x hvertex hx _ hs)
  exact ⟨h00, h10, h01⟩
theorem test_lt_zero_of_negative_slope (x : Coefficients) (state : State)
    (hp : 0 < x 6) (hs : slope state x < 0) (n : ℕ) (hn : 0 < n) :
    test (state, n) x < test (state, 0) x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlinear := mul_neg_of_pos_of_neg hn' hs
  have hpen := mul_nonneg hp.le
    (mul_nonneg hn'.le (show 0 ≤ (n : ℝ) - 1 by linarith))
  simp only [test_eq_value, TightCounts.value, Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero, sub_zero]
  nlinarith
theorem vertex_patterns (x : Coefficients)
    (hvertex : x ∈ feasible.extremePoints ℝ) (hx : ∀ i, 0 < x i) :
    DoubleTight x (false, false) ∧ DoubleTight x (true, false) ∧
      DoubleTight x (false, true) ∧
      (DoubleTight x (true, true) ∨
        (slope (true, true) x < 0 ∧ test ((true, true), 0) x = 1 ∧
          ∀ n : ℕ, 0 < n → test ((true, true), n) x < 1)) := by
  obtain ⟨h00, h10, h01⟩ := first_three_doubleTight x hvertex hx
  refine ⟨h00, h10, h01, ?_⟩
  by_cases hs : 0 ≤ slope (true, true) x
  · exact Or.inl (doubleTight_of_nonneg_slope x hvertex hx _ hs)
  · have hs' := lt_of_not_ge hs
    obtain ⟨n, hn⟩ := every_state_tight x hvertex hx (true, true)
    have hn₀ : n = 0 := by
      by_contra hne
      have hlt := test_lt_zero_of_negative_slope x (true, true) (hx 6) hs' n (Nat.pos_of_ne_zero hne)
      have hzero := hvertex.1.2 ((true, true), 0)
      linarith
    subst n
    refine Or.inr ⟨hs', hn, ?_⟩
    intro n hn'
    simpa only [hn] using test_lt_zero_of_negative_slope x (true, true) (hx 6) hs' n hn'
end Erdos1017.VertexClassification
end
end
-- ZeroPattern
section
noncomputable section
namespace Erdos1017.Repeat
def zeroStar (j k : ℕ) : ℝ :=
  1 - (k : ℝ) * ((k : ℝ) + 1) / denominator j
def zeroCross (j k l : ℕ) : ℝ := zeroStar j k + zeroStar j l - 1
theorem denominator_pos (j : ℕ) (hj : 0 < j) : 0 < denominator j := by
  have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  unfold denominator
  positivity
theorem zeroStar_le_one (j k : ℕ) : zeroStar j k ≤ 1 := by
  have h : 0 ≤ (k : ℝ) * ((k : ℝ) + 1) / denominator j := by
    unfold denominator
    positivity
  unfold zeroStar
  linarith
theorem zeroStar_antitone (j k l : ℕ) (hlk : l ≤ k) :
    zeroStar j k ≤ zeroStar j l := by
  have hlk' : (l : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlk
  have hk : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hl : (0 : ℝ) ≤ (l : ℝ) := by positivity
  have hprod : (l : ℝ) * ((l : ℝ) + 1) ≤ (k : ℝ) * ((k : ℝ) + 1) := by
    nlinarith
  have hdiv := div_le_div_of_nonneg_right hprod
    (show 0 ≤ denominator j by unfold denominator; positivity)
  unfold zeroStar
  linarith
theorem zeroStar_ge_two_thirds (j k : ℕ) (hj : 0 < j) (hhalf : 2 * k ≤ j) :
    (2 : ℝ) / 3 ≤ zeroStar j k := by
  have hpoly : 3 * k * (k + 1) ≤ j * (j + 1) := by
    by_cases hk : k = 0
    · subst k
      omega
    · have hk' : 1 ≤ k := by omega
      nlinarith
  have hpoly' : 3 * (k : ℝ) * ((k : ℝ) + 1) ≤ denominator j := by
    unfold denominator
    exact_mod_cast hpoly
  have hdiv : (k : ℝ) * ((k : ℝ) + 1) / denominator j ≤ 1 / 3 := by
    apply (div_le_iff₀ (denominator_pos j hj)).2
    linarith
  unfold zeroStar
  linarith
theorem zeroStar_eq_star (j k : ℕ) (hj : 0 < j) (hk : k ≤ j) :
    zeroStar j k = star j (j - k) := by
  have hJ : denominator j ≠ 0 := ne_of_gt (denominator_pos j hj)
  unfold zeroStar star
  rw [Nat.cast_sub hk]
  field_simp
  unfold denominator
  ring
theorem high_range_payments (j k l : ℕ) (hj : 0 < j) (hk : k < j)
    (hsum : k + l < j) (hhalf : j < 2 * k) :
    selfPenalty j (j - k) ≤ zeroCross j k l ∧
      1 - zeroStar j l ≤ zeroCross j k l := by
  let d := j - k
  have hd : 0 < d := by dsimp [d]; omega
  have hkd : k + d = j := by dsimp [d]; omega
  have hld : l + 1 ≤ d := by omega
  have hhigh : 2 * d < j := by omega
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hkd' : (k : ℝ) + (d : ℝ) = (j : ℝ) := by exact_mod_cast hkd
  have hld' : (l : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hld
  have hhigh' : 2 * (d : ℝ) < (j : ℝ) := by exact_mod_cast hhigh
  have hl' : (0 : ℝ) ≤ (l : ℝ) := by positivity
  have hbound' : (l : ℝ) * ((l : ℝ) + 1) ≤ (d : ℝ) * ((d : ℝ) - 1) := by
    nlinarith
  have hJ := denominator_pos j hj
  have hfirst : 2 * (d : ℝ) ^ 2 ≤ denominator j
      - (k : ℝ) * ((k : ℝ) + 1) - (l : ℝ) * ((l : ℝ) + 1) := by
    unfold denominator
    nlinarith [mul_nonneg (show 0 ≤ (d : ℝ) by linarith)
      (show 0 ≤ (j : ℝ) - 2 * (d : ℝ) + 1 by linarith)]
  have hsecond : 2 * (l : ℝ) * ((l : ℝ) + 1) ≤
      denominator j - (k : ℝ) * ((k : ℝ) + 1) := by
    unfold denominator
    nlinarith [mul_nonneg (show 0 ≤ (d : ℝ) by linarith)
      (show 0 ≤ 2 * (j : ℝ) - 3 * (d : ℝ) + 3 by linarith)]
  constructor
  · change 2 * (d : ℝ) ^ 2 / denominator j ≤ zeroCross j k l
    unfold zeroCross zeroStar
    apply (div_le_iff₀ hJ).2
    field_simp
    nlinarith
  · unfold zeroCross zeroStar
    have h := (div_le_div_iff_of_pos_right hJ).2 hsecond
    field_simp at h ⊢
    nlinarith
theorem zero_pattern_repeat (j k l : ℕ) (hj : 0 < j) (hk : k < j)
    (hlk : l ≤ k) (hsum : k + l < j)
    (hold : ∀ (a b n : ℕ), a ≤ 1 → b ≤ 1 →
      oneSidedCharge (zeroStar j k) (zeroStar j l)
        (2 * (j : ℝ) / denominator j) (zeroCross j k l)
        (2 * ((j - k : ℕ) : ℝ) / denominator j)
        (2 * ((j - l : ℕ) : ℝ) / denominator j)
        (2 / denominator j) 0 a b n ≤ 1) :
    ∃ D : ℝ, 0 ≤ D ∧ D ≤ zeroCross j k l ∧
      ∀ (r b n : ℕ), b ≤ 1 →
        oneSidedCharge (zeroStar j k) (zeroStar j l)
          (2 * (j : ℝ) / denominator j) (zeroCross j k l)
          (2 * ((j - k : ℕ) : ℝ) / denominator j)
          (2 * ((j - l : ℕ) : ℝ) / denominator j)
          (2 / denominator j) D r b n ≤ 1 := by
  have hJ := denominator_pos j hj
  have ht := zeroStar_antitone j k l hlk
  have ht₂ := zeroStar_le_one j l
  have hc : zeroCross j k l = zeroStar j k + zeroStar j l - 1 := rfl
  have hc₁ : 0 ≤ 2 * ((j - k : ℕ) : ℝ) / denominator j := by positivity
  have hc₂ : 0 ≤ 2 * ((j - l : ℕ) : ℝ) / denominator j := by positivity
  have hp : 0 ≤ (2 : ℝ) / denominator j := by positivity
  by_cases hhalf : 2 * k ≤ j
  · have ht₁ := zeroStar_ge_two_thirds j k hj hhalf
    have hc₀ : 0 ≤ zeroCross j k l := by linarith
    have hnum : 2 * (j : ℝ) ≤ 4 * ((j - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk.le]
      have hhalf' : 2 * (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hhalf
      linarith
    have hv : 2 * (j : ℝ) / denominator j ≤
        2 * (2 * ((j - k : ℕ) : ℝ) / denominator j) := by
      convert div_le_div_of_nonneg_right hnum hJ.le using 1
      ring
    refine ⟨zeroCross j k l, hc₀, le_rfl, ?_⟩
    exact low_slope_repeat _ _ _ _ _ _ _ ht₁ ht ht₂ hc hc₁ hc₂ hp hv hold
  · have hhalf' : j < 2 * k := by omega
    obtain ⟨hself, hpay⟩ := high_range_payments j k l hj hk hsum hhalf'
    have hc₀ : 0 ≤ zeroCross j k l := le_trans (selfPenalty_nonneg j (j - k)) hself
    have hl : l ≤ j := by omega
    have hnum : 2 * (j : ℝ) - 4 * ((j - k : ℕ) : ℝ)
        - 2 * ((j - l : ℕ) : ℝ) ≤ 0 := by
      rw [Nat.cast_sub hk.le, Nat.cast_sub hl]
      have hsum' : (k : ℝ) + (l : ℝ) < (j : ℝ) := by exact_mod_cast hsum
      have hk' : (k : ℝ) < (j : ℝ) := by exact_mod_cast hk
      linarith
    have hv : 2 * (j : ℝ) / denominator j
        - 2 * (2 * ((j - k : ℕ) : ℝ) / denominator j)
        - 2 * ((j - l : ℕ) : ℝ) / denominator j ≤ 0 := by
      convert div_nonpos_of_nonpos_of_nonneg hnum hJ.le using 1
      ring
    have hone : ∀ (r n : ℕ),
        oneSidedCharge (zeroStar j k) (zeroStar j l)
          (2 * (j : ℝ) / denominator j) (zeroCross j k l)
          (2 * ((j - k : ℕ) : ℝ) / denominator j)
          (2 * ((j - l : ℕ) : ℝ) / denominator j)
          (2 / denominator j) (selfPenalty j (j - k)) r 0 n ≤ 1 := by
      intro r n
      rw [zeroStar_eq_star j k hj hk.le]
      exact one_type_repeat j (j - k) hj _ _ _ r n
    refine ⟨zeroCross j k l, hc₀, le_rfl, ?_⟩
    exact paid_self_repeat _ _ _ _ _ _ _ _ ht₂ hc hpay hc₁ hp hv hself hone hold
end Erdos1017.Repeat
end
end
-- PatternExtraction
section
noncomputable section
namespace Erdos1017.PatternExtraction
open VertexClassification Repeat
theorem constant_of_adjacent_tight (C s p : ℝ) (k : ℕ)
    (hk : TightCounts.value C s p k = 1)
    (hk₁ : TightCounts.value C s p (k + 1) = 1) :
    C = 1 - p * (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  have hs := TightCounts.slope_of_adjacent_tight C s p k hk hk₁
  unfold TightCounts.value at hk
  nlinarith
theorem three_double_tight_coefficients (x : Coefficients) (j k l : ℕ)
    (hp : 0 < x 6) (hc₁ : 0 < x 4) (hc₂ : 0 < x 5)
    (h00 : test ((false, false), j) x = 1 ∧
      test ((false, false), j + 1) x = 1)
    (h10 : test ((true, false), k) x = 1 ∧
      test ((true, false), k + 1) x = 1)
    (h01 : test ((false, true), l) x = 1 ∧
      test ((false, true), l + 1) x = 1) :
    0 < j ∧ k < j ∧ l < j ∧
      x 6 = 2 / denominator j ∧
      x 2 = 2 * (j : ℝ) / denominator j ∧
      x 0 = zeroStar j k ∧ x 1 = zeroStar j l ∧
      x 4 = 2 * ((j - k : ℕ) : ℝ) / denominator j ∧
      x 5 = 2 * ((j - l : ℕ) : ℝ) / denominator j := by
  simp [test_eq_value, constant, VertexClassification.slope] at h00 h10 h01
  have hs00 := TightCounts.slope_of_adjacent_tight _ _ _ _ h00.1 h00.2
  have hs10 := TightCounts.slope_of_adjacent_tight _ _ _ _ h10.1 h10.2
  have hs01 := TightCounts.slope_of_adjacent_tight _ _ _ _ h01.1 h01.2
  have hC00 := constant_of_adjacent_tight _ _ _ _ h00.1 h00.2
  have hC10 := constant_of_adjacent_tight _ _ _ _ h10.1 h10.2
  have hC01 := constant_of_adjacent_tight _ _ _ _ h01.1 h01.2
  have hj : 0 < j := by
    by_contra hj
    have hj₀ : j = 0 := by omega
    subst j
    norm_num at hC00
  have hkj : (k : ℝ) < (j : ℝ) := by nlinarith
  have hlj : (l : ℝ) < (j : ℝ) := by nlinarith
  have hk : k < j := by exact_mod_cast hkj
  have hl : l < j := by exact_mod_cast hlj
  have hJ := denominator_pos j hj
  have hp' : x 6 = 2 / denominator j := by
    apply (eq_div_iff (ne_of_gt hJ)).2
    unfold denominator
    nlinarith
  have hv : x 2 = 2 * (j : ℝ) / denominator j := by rw [hs00, hp']; ring
  have ht₁ : x 0 = zeroStar j k := by rw [hC10, hp']; unfold zeroStar; ring
  have ht₂ : x 1 = zeroStar j l := by rw [hC01, hp']; unfold zeroStar; ring
  have hc₁' : x 4 = 2 * ((j - k : ℕ) : ℝ) / denominator j := by
    rw [Nat.cast_sub hk.le]
    rw [hp', hv] at hs10
    ring_nf at hs10 ⊢
    linarith
  have hc₂' : x 5 = 2 * ((j - l : ℕ) : ℝ) / denominator j := by
    rw [Nat.cast_sub hl.le]
    rw [hp', hv] at hs01
    ring_nf at hs01 ⊢
    linarith
  exact ⟨hj, hk, hl, hp', hv, ht₁, ht₂, hc₁', hc₂'⟩
theorem zero_tight_cross (x : Coefficients) (j k l : ℕ)
    (ht₁ : x 0 = zeroStar j k) (ht₂ : x 1 = zeroStar j l)
    (h11 : test ((true, true), 0) x = 1) : x 3 = zeroCross j k l := by
  simp [test_eq_value, TightCounts.value, constant] at h11
  unfold zeroCross
  rw [← ht₁, ← ht₂]
  linarith
theorem four_slope_indices (x : Coefficients) (j k l m : ℕ) (hp : 0 < x 6)
    (h00 : test ((false, false), j) x = 1 ∧ test ((false, false), j + 1) x = 1)
    (h10 : test ((true, false), k) x = 1 ∧ test ((true, false), k + 1) x = 1)
    (h01 : test ((false, true), l) x = 1 ∧ test ((false, true), l + 1) x = 1)
    (h11 : test ((true, true), m) x = 1 ∧ test ((true, true), m + 1) x = 1) :
    j + m = k + l := by
  simp [test_eq_value, constant, VertexClassification.slope] at h00 h10 h01 h11
  have hs00 := TightCounts.slope_of_adjacent_tight _ _ _ _ h00.1 h00.2
  have hs10 := TightCounts.slope_of_adjacent_tight _ _ _ _ h10.1 h10.2
  have hs01 := TightCounts.slope_of_adjacent_tight _ _ _ _ h01.1 h01.2
  have hs11 := TightCounts.slope_of_adjacent_tight _ _ _ _ h11.1 h11.2
  have hmul : x 6 * ((j : ℝ) + (m : ℝ) - (k : ℝ) - (l : ℝ)) = 0 := by
    nlinarith
  have heq := (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hp)
  have heq' : (j : ℝ) + (m : ℝ) = (k : ℝ) + (l : ℝ) := by linarith
  exact_mod_cast heq'
theorem negative_fourth_index (x : Coefficients) (j k l : ℕ) (hp : 0 < x 6)
    (h00 : test ((false, false), j) x = 1 ∧ test ((false, false), j + 1) x = 1)
    (h10 : test ((true, false), k) x = 1 ∧ test ((true, false), k + 1) x = 1)
    (h01 : test ((false, true), l) x = 1 ∧ test ((false, true), l + 1) x = 1)
    (hneg : VertexClassification.slope (true, true) x < 0) : k + l < j := by
  simp [test_eq_value, constant, VertexClassification.slope] at h00 h10 h01
  simp [VertexClassification.slope] at hneg
  have hs00 := TightCounts.slope_of_adjacent_tight _ _ _ _ h00.1 h00.2
  have hs10 := TightCounts.slope_of_adjacent_tight _ _ _ _ h10.1 h10.2
  have hs01 := TightCounts.slope_of_adjacent_tight _ _ _ _ h01.1 h01.2
  have h : (k : ℝ) + (l : ℝ) < (j : ℝ) := by nlinarith
  exact_mod_cast h
theorem double_tight_cross (x : Coefficients) (j k l m : ℕ)
    (hj : 0 < j) (hk : k ≤ j) (hl : l ≤ j) (hm : j + m = k + l)
    (hp : x 6 = 2 / denominator j)
    (ht₁ : x 0 = zeroStar j k) (ht₂ : x 1 = zeroStar j l)
    (h11 : test ((true, true), m) x = 1 ∧ test ((true, true), m + 1) x = 1) :
    x 3 = crossPenalty j (j - k) (j - l) := by
  simp [test_eq_value, constant, VertexClassification.slope] at h11
  have hC := constant_of_adjacent_tight _ _ _ _ h11.1 h11.2
  have hm' : (m : ℝ) = (k : ℝ) + (l : ℝ) - (j : ℝ) := by
    have h : (j : ℝ) + (m : ℝ) = (k : ℝ) + (l : ℝ) := by exact_mod_cast hm
    linarith
  rw [ht₁, ht₂, hp, hm'] at hC
  unfold zeroStar at hC
  have hJ : denominator j ≠ 0 := ne_of_gt (denominator_pos j hj)
  field_simp at hC
  unfold crossPenalty
  rw [Nat.cast_sub hk, Nat.cast_sub hl]
  apply (eq_div_iff hJ).2
  unfold denominator at hC ⊢
  nlinarith
end Erdos1017.PatternExtraction
end
end
-- VertexRepeat
section
noncomputable section
namespace Erdos1017.VertexRepeat
open VertexClassification Repeat PatternExtraction
def HasRepeat (x : Coefficients) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ D ≤ x 3 ∧ ∀ (r b n : ℕ), b ≤ 1 →
    oneSidedCharge (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) D r b n ≤ 1
def swap (x : Coefficients) : Coefficients := ![x 1, x 0, x 2, x 3, x 5, x 4, x 6]
theorem test_swap (x : Coefficients) (state : State) (n : ℕ) :
    test (state, n) (swap x) = test (state.swap, n) x := by
  rcases state with ⟨a, b⟩
  cases a <;> cases b <;>
    simp [test, constant, VertexClassification.slope, swap, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
theorem swap_feasible (x : Coefficients) (hx : x ∈ feasible) : swap x ∈ feasible := by
  constructor
  · intro i
    fin_cases i <;> simpa [swap] using hx.1 _
  · rintro ⟨state, n⟩
    rw [test_swap]
    exact hx.2 _
theorem swap_positive (x : Coefficients) (hx : ∀ i, 0 < x i) :
    ∀ i, 0 < swap x i := by
  intro i
  fin_cases i <;> simpa [swap] using hx _
theorem original_boolean_feasibility (x : Coefficients) (hx : x ∈ feasible) :
    ∀ (a b n : ℕ), a ≤ 1 → b ≤ 1 →
      oneSidedCharge (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) 0 a b n ≤ 1 := by
  intro a b n ha hb
  interval_cases a <;> interval_cases b
  · simpa [test, constant, VertexClassification.slope, oneSidedCharge, pairs, mul_comm] using hx.2 ((false, false), n)
  · simpa [test, constant, VertexClassification.slope, oneSidedCharge, pairs, mul_comm] using hx.2 ((false, true), n)
  · simpa [test, constant, VertexClassification.slope, oneSidedCharge, pairs, mul_comm] using hx.2 ((true, false), n)
  · simpa [test, constant, VertexClassification.slope, oneSidedCharge, pairs, mul_comm] using hx.2 ((true, true), n)
theorem hasRepeat_of_ordered_patterns (x : Coefficients) (hx : x ∈ feasible)
    (hpos : ∀ i, 0 < x i) (j k l : ℕ) (hlk : l ≤ k)
    (h00 : test ((false, false), j) x = 1 ∧ test ((false, false), j + 1) x = 1)
    (h10 : test ((true, false), k) x = 1 ∧ test ((true, false), k + 1) x = 1)
    (h01 : test ((false, true), l) x = 1 ∧ test ((false, true), l + 1) x = 1)
    (h11 : (∃ m, test ((true, true), m) x = 1 ∧ test ((true, true), m + 1) x = 1) ∨
      (test ((true, true), 0) x = 1 ∧ VertexClassification.slope (true, true) x < 0)) : HasRepeat x := by
  obtain ⟨hj, hk, hl, hp, hv, ht₁, ht₂, hc₁, hc₂⟩ :=
    three_double_tight_coefficients x j k l (hpos 6) (hpos 4) (hpos 5) h00 h10 h01
  rcases h11 with ⟨m, hm⟩ | ⟨hzero, hnegative⟩
  · have hm' := four_slope_indices x j k l m (hpos 6) h00 h10 h01 hm
    have hc := double_tight_cross x j k l m hj hk.le hl.le hm' hp ht₁ ht₂ hm
    have ht₁' := ht₁.trans (zeroStar_eq_star j k hj hk.le)
    have ht₂' := ht₂.trans (zeroStar_eq_star j l hj hl.le)
    have hde : j - k ≤ j - l := Nat.sub_le_sub_left hlk j
    simpa only [HasRepeat, ht₁', ht₂', hv, hc, hc₁, hc₂, hp, oneSidedCharge] using
      four_double_tight_repeat j (j - k) (j - l) hj hde
  · have hsum := negative_fourth_index x j k l (hpos 6) h00 h10 h01 hnegative
    have hc := zero_tight_cross x j k l ht₁ ht₂ hzero
    have hold := original_boolean_feasibility x hx
    rw [ht₁, ht₂, hv, hc, hc₁, hc₂, hp] at hold
    simpa only [HasRepeat, ht₁, ht₂, hv, hc, hc₁, hc₂, hp] using
      zero_pattern_repeat j k l hj hk hlk hsum hold
theorem vertex_has_repeat (x : Coefficients) (hvertex : x ∈ feasible.extremePoints ℝ)
    (hpos : ∀ i, 0 < x i) : HasRepeat x ∨ HasRepeat (swap x) := by
  obtain ⟨⟨j, h00⟩, ⟨k, h10⟩, ⟨l, h01⟩, h11⟩ := vertex_patterns x hvertex hpos
  have h11' : (∃ m, test ((true, true), m) x = 1 ∧
      test ((true, true), m + 1) x = 1) ∨
      (test ((true, true), 0) x = 1 ∧ VertexClassification.slope (true, true) x < 0) := by
    rcases h11 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.2.1, h.1⟩
  by_cases hlk : l ≤ k
  · exact Or.inl (hasRepeat_of_ordered_patterns x hvertex.1 hpos j k l hlk h00 h10 h01 h11')
  · right
    apply hasRepeat_of_ordered_patterns (swap x) (swap_feasible x hvertex.1)
      (swap_positive x hpos) j l k (by omega)
    · simpa [test_swap] using h00
    · simpa [test_swap] using h01
    · simpa [test_swap] using h10
    · rcases h11' with h | ⟨hzero, hnegative⟩
      · left
        simpa [test_swap] using h
      · right
        refine ⟨by simpa [test_swap] using hzero, ?_⟩
        simpa [VertexClassification.slope, swap, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hnegative
theorem hasRepeat_with_rootless (x : Coefficients) (hpos : ∀ i, 0 < x i)
    (h : HasRepeat x) :
    ∃ D : ℝ, 0 ≤ D ∧ D ≤ x 3 ∧ ∀ (r b n : ℕ), b ≤ 1 →
      oneSidedCharge (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) D r b n ≤ 1 ∧
      -(r : ℝ) * (b : ℝ) * x 3
        - (n : ℝ) * ((r : ℝ) * x 4 + (b : ℝ) * x 5)
        - x 6 * pairs n - D * pairs r ≤ 0 := by
  obtain ⟨D, hD, hc, hcounts⟩ := h
  refine ⟨D, hD, hc, ?_⟩
  intro r b n hb
  exact ⟨hcounts r b n hb,
    rootlessCharge_nonpos _ _ _ _ _ (hpos 3).le (hpos 4).le (hpos 5).le (hpos 6).le hD r b n⟩
end Erdos1017.VertexRepeat
end
end
-- TwoHeadVertexComparison
section
noncomputable section
namespace Erdos1017.TwoHeadVertexComparison
open VertexClassification
def objective (a u₁ u₂ h : ℝ) : Coefficients →ₗ[ℝ] ℝ :=
  a • (u₁ • (LinearMap.proj 0 : Coefficients →ₗ[ℝ] ℝ) +
    u₂ • (LinearMap.proj 1 : Coefficients →ₗ[ℝ] ℝ) +
    h • (LinearMap.proj 2 : Coefficients →ₗ[ℝ] ℝ)) -
    (u₁ * u₂) • (LinearMap.proj 3 : Coefficients →ₗ[ℝ] ℝ) -
    (h * u₁) • (LinearMap.proj 4 : Coefficients →ₗ[ℝ] ℝ) -
    (h * u₂) • (LinearMap.proj 5 : Coefficients →ₗ[ℝ] ℝ) -
    (h ^ 2 / 2) • (LinearMap.proj 6 : Coefficients →ₗ[ℝ] ℝ)
theorem objective_apply (a u₁ u₂ h : ℝ) (x : Coefficients) :
    objective a u₁ u₂ h x =
      a * (u₁ * x 0 + u₂ * x 1 + h * x 2) - u₁ * u₂ * x 3 -
        h * u₁ * x 4 - h * u₂ * x 5 - h ^ 2 * x 6 / 2 := by
  simp only [objective, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.proj_apply, smul_eq_mul]
  ring
def optimalFace (a u₁ u₂ h V : ℝ) : Set Coefficients :=
  {x ∈ feasible | objective a u₁ u₂ h x = V}
theorem feasible_isClosed : IsClosed feasible := by
  have heq : feasible = Set.Ici (0 : Coefficients) ∩
      ⋂ i : Test, {x : Coefficients | test i x ≤ 1} := by
    ext x
    simp only [feasible, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici,
      Set.mem_iInter, Pi.le_def, Pi.zero_apply]
  rw [heq]
  exact isClosed_Ici.inter (isClosed_iInter fun i =>
    isClosed_le (test i).continuous_of_finiteDimensional continuous_const)
theorem optimalFace_isClosed (a u₁ u₂ h V : ℝ) :
    IsClosed (optimalFace a u₁ u₂ h V) :=
  feasible_isClosed.inter (isClosed_eq (objective a u₁ u₂ h).continuous_of_finiteDimensional
    continuous_const)
theorem star_bounds {x : Coefficients} (hx : x ∈ feasible) :
    x 0 ≤ 1 ∧ x 1 ≤ 1 ∧ x 2 ≤ 1 := by
  have h₁ := hx.2 ((true, false), 0)
  have h₂ := hx.2 ((false, true), 0)
  have hv := hx.2 ((false, false), 1)
  norm_num [test, constant, VertexClassification.slope] at h₁ h₂ hv
  exact ⟨h₁, h₂, hv⟩
theorem penalty_sum_le {a u₁ u₂ h V : ℝ}
    (ha : 0 ≤ a) (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hh : 0 ≤ h)
    {x : Coefficients} (hx : x ∈ optimalFace a u₁ u₂ h V) :
    u₁ * u₂ * x 3 + h * u₁ * x 4 + h * u₂ * x 5 + h ^ 2 * x 6 / 2 ≤
      a * (u₁ + u₂ + h) - V := by
  have hb := star_bounds hx.1
  have hstar : a * (u₁ * x 0 + u₂ * x 1 + h * x 2) ≤ a * (u₁ + u₂ + h) := by
    gcongr
    · simpa using mul_le_mul_of_nonneg_left hb.1 hu₁
    · simpa using mul_le_mul_of_nonneg_left hb.2.1 hu₂
    · simpa using mul_le_mul_of_nonneg_left hb.2.2 hh
  have heq := hx.2
  rw [objective_apply] at heq
  linarith
theorem optimalFace_isCompact {a u₁ u₂ h V : ℝ}
    (ha : 0 < a) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hh : 0 < h) :
    IsCompact (optimalFace a u₁ u₂ h V) := by
  let B := a * (u₁ + u₂ + h) - V
  let U : Coefficients := ![1, 1, 1, B / (u₁ * u₂), B / (h * u₁),
    B / (h * u₂), 2 * B / h ^ 2]
  apply (isCompact_Icc : IsCompact (Set.Icc (0 : Coefficients) U)).of_isClosed_subset
    (optimalFace_isClosed a u₁ u₂ h V)
  intro x hx
  refine ⟨hx.1.1, ?_⟩
  have hb := star_bounds hx.1
  have hp := penalty_sum_le ha.le hu₁.le hu₂.le hh.le hx
  have hp₃ := mul_nonneg (mul_nonneg hu₁.le hu₂.le) (hx.1.1 3)
  have hp₄ := mul_nonneg (mul_nonneg hh.le hu₁.le) (hx.1.1 4)
  have hp₅ := mul_nonneg (mul_nonneg hh.le hu₂.le) (hx.1.1 5)
  have hp₆ := div_nonneg (mul_nonneg (sq_nonneg h) (hx.1.1 6)) (by norm_num : (0 : ℝ) ≤ 2)
  intro i
  dsimp only [U]
  fin_cases i
  · exact hb.1
  · exact hb.2.1
  · exact hb.2.2
  · apply (le_div_iff₀ (mul_pos hu₁ hu₂)).mpr
    dsimp [B] at ⊢
    nlinarith
  · apply (le_div_iff₀ (mul_pos hh hu₁)).mpr
    dsimp [B] at ⊢
    nlinarith
  · apply (le_div_iff₀ (mul_pos hh hu₂)).mpr
    dsimp [B] at ⊢
    nlinarith
  · apply (le_div_iff₀ (pow_pos hh 2)).mpr
    dsimp [B] at ⊢
    nlinarith
theorem optimalFace_isExposed (a u₁ u₂ h V : ℝ)
    (hmax : ∀ x ∈ feasible, objective a u₁ u₂ h x ≤ V) :
    IsExposed ℝ feasible (optimalFace a u₁ u₂ h V) := by
  rintro ⟨x, hx⟩
  refine ⟨(objective a u₁ u₂ h).toContinuousLinearMap, ?_⟩
  ext y
  constructor
  · intro hy
    exact ⟨hy.1, fun z hz => (hmax z hz).trans_eq hy.2.symm⟩
  · intro hy
    refine ⟨hy.1, le_antisymm (hmax y hy.1) ?_⟩
    exact hx.2 ▸ hy.2 x hx.1
theorem exists_optimal_vertex {a u₁ u₂ h V : ℝ}
    (ha : 0 < a) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hh : 0 < h)
    (hne : (optimalFace a u₁ u₂ h V).Nonempty)
    (hmax : ∀ x ∈ feasible, objective a u₁ u₂ h x ≤ V) :
    ∃ x ∈ feasible.extremePoints ℝ, objective a u₁ u₂ h x = V := by
  obtain ⟨x, hx⟩ := (optimalFace_isCompact ha hu₁ hu₂ hh).extremePoints_nonempty hne
  have hface := optimalFace_isExposed a u₁ u₂ h V hmax
  exact ⟨x, hface.isExtreme.extremePoints_subset_extremePoints hx, hx.1.2⟩
theorem coefficients_pos_of_own_floors {a u₁ u₂ h ℓ γ : ℝ}
    (ha : 0 < a) (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hh : 0 ≤ h)
    {x : Coefficients} (hx : x ∈ feasible) (hℓ : 1 / 2 < ℓ) (hγ : 0 < γ)
    (ht₁ : ℓ ≤ x 0) (ht₂ : ℓ ≤ x 1)
    (hc₁ : γ ≤ (a - u₁) * x 4) (hc₂ : γ ≤ (a - u₂) * x 5)
    (hp : γ ≤ a * x 6) (hrow : γ = a * x 2 - u₁ * x 4 - u₂ * x 5 - h * x 6) :
    ∀ i, 0 < x i := by
  have hc := hx.2 ((true, true), 0)
  norm_num [test, constant, VertexClassification.slope] at hc
  have h₄ : 0 < x 4 := by
    by_contra hn
    have hz : x 4 = 0 := le_antisymm (le_of_not_gt hn) (hx.1 4)
    rw [hz, mul_zero] at hc₁
    linarith
  have h₅ : 0 < x 5 := by
    by_contra hn
    have hz : x 5 = 0 := le_antisymm (le_of_not_gt hn) (hx.1 5)
    rw [hz, mul_zero] at hc₂
    linarith
  have h₆ : 0 < x 6 := by
    by_contra hn
    have hz : x 6 = 0 := le_antisymm (le_of_not_gt hn) (hx.1 6)
    rw [hz, mul_zero] at hp
    linarith
  have hv : 0 < x 2 := by
    have hu₁ := mul_nonneg hu₁ (hx.1 4)
    have hu₂ := mul_nonneg hu₂ (hx.1 5)
    have hh := mul_nonneg hh (hx.1 6)
    nlinarith
  intro i
  fin_cases i
  · change 0 < x 0
    linarith
  · change 0 < x 1
    linarith
  · exact hv
  · change 0 < x 3
    linarith
  · exact h₄
  · exact h₅
  · exact h₆
theorem exists_optimal_vertex_repeat {a u₁ u₂ h V : ℝ}
    (ha : 0 < a) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hh : 0 < h)
    (hne : (optimalFace a u₁ u₂ h V).Nonempty)
    (hmax : ∀ x ∈ feasible, objective a u₁ u₂ h x ≤ V)
    (hown : ∀ x ∈ optimalFace a u₁ u₂ h V, ∃ ℓ γ : ℝ,
      1 / 2 < ℓ ∧ 0 < γ ∧ ℓ ≤ x 0 ∧ ℓ ≤ x 1 ∧
        γ ≤ (a - u₁) * x 4 ∧ γ ≤ (a - u₂) * x 5 ∧ γ ≤ a * x 6 ∧
        γ = a * x 2 - u₁ * x 4 - u₂ * x 5 - h * x 6) :
    ∃ x ∈ feasible.extremePoints ℝ, objective a u₁ u₂ h x = V ∧
      (∀ i, 0 < x i) ∧
      (VertexRepeat.HasRepeat x ∨ VertexRepeat.HasRepeat (VertexRepeat.swap x)) := by
  obtain ⟨x, hx, hvalue⟩ := exists_optimal_vertex ha hu₁ hu₂ hh hne hmax
  obtain ⟨ℓ, γ, hℓ, hγ, ht₁, ht₂, hc₁, hc₂, hp, hrow⟩ := hown x ⟨hx.1, hvalue⟩
  have hpos := coefficients_pos_of_own_floors ha hu₁.le hu₂.le hh.le hx.1
    hℓ hγ ht₁ ht₂ hc₁ hc₂ hp hrow
  exact ⟨x, hx, hvalue, hpos, VertexRepeat.vertex_has_repeat x hx hpos⟩
theorem no_optimal_face_with_strict_repeat {a u₁ u₂ h V : ℝ}
    (ha : 0 < a) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hh : 0 < h)
    (hne : (optimalFace a u₁ u₂ h V).Nonempty)
    (hmax : ∀ x ∈ feasible, objective a u₁ u₂ h x ≤ V)
    (hown : ∀ x ∈ optimalFace a u₁ u₂ h V, ∃ ℓ γ : ℝ,
      1 / 2 < ℓ ∧ 0 < γ ∧ ℓ ≤ x 0 ∧ ℓ ≤ x 1 ∧
        γ ≤ (a - u₁) * x 4 ∧ γ ≤ (a - u₂) * x 5 ∧ γ ≤ a * x 6 ∧
        γ = a * x 2 - u₁ * x 4 - u₂ * x 5 - h * x 6)
    (hstrict : ∀ x ∈ optimalFace a u₁ u₂ h V, ∀ y : Coefficients,
      (y = x ∨ y = VertexRepeat.swap x) → ∀ D : ℝ, 0 ≤ D →
        (∀ r b n : ℕ, b ≤ 1 →
          Repeat.oneSidedCharge (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) D r b n ≤ 1) →
        x 3 < D) : False := by
  obtain ⟨x, hx, hvalue, _, hrepeat⟩ := exists_optimal_vertex_repeat ha hu₁ hu₂ hh hne hmax hown
  rcases hrepeat with ⟨D, hD, hc, htests⟩ | ⟨D, hD, hc, htests⟩
  · exact (not_lt_of_ge hc) (hstrict x ⟨hx.1, hvalue⟩ x (Or.inl rfl) D hD htests)
  · have hc' : D ≤ x 3 := by simpa [VertexRepeat.swap] using hc
    exact (not_lt_of_ge hc')
      (hstrict x ⟨hx.1, hvalue⟩ (VertexRepeat.swap x) (Or.inr rfl) D hD htests)
end Erdos1017.TwoHeadVertexComparison
end
end
-- TwoHeadProfileBridge
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.TwoHeadProfileBridge
open VertexClassification
theorem update_cross_feasible {x : Coefficients} (hx : x ∈ feasible) :
    Function.update x 3 (x 0) ∈ feasible := by
  constructor
  · intro i
    by_cases hi : i = 3
    · simp [hi, hx.1 0]
    · simpa [Function.update_of_ne, hi] using hx.1 i
  · rintro ⟨⟨a, b⟩, n⟩
    have h00 := hx.2 ((false, false), n)
    have h10 := hx.2 ((true, false), n)
    have h01 := hx.2 ((false, true), n)
    have hn := mul_nonneg (Nat.cast_nonneg n) (hx.1 4)
    cases a <;> cases b <;>
      norm_num [test, constant, VertexClassification.slope, Function.update] at * <;> linarith
theorem update_first_incident_feasible {x : Coefficients} (hx : x ∈ feasible) :
    Function.update x 4 (x 0) ∈ feasible := by
  constructor
  · intro i
    by_cases hi : i = 4
    · simp [hi, hx.1 0]
    · simpa [Function.update_of_ne, hi] using hx.1 i
  · rintro ⟨⟨a, b⟩, n⟩
    by_cases hn0 : n = 0
    · subst n
      have ht := hx.2 ((a, b), 0)
      cases a <;> cases b <;>
        norm_num [test, constant, VertexClassification.slope, Function.update] at ht ⊢ <;> exact ht
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have h00 := hx.2 ((false, false), n)
    have h01 := hx.2 ((false, true), n)
    have hstar := mul_nonneg (sub_nonneg.mpr hn1) (hx.1 0)
    have hc := hx.1 3
    cases a <;> cases b <;>
      norm_num [test, constant, VertexClassification.slope, Function.update] at * <;> nlinarith
theorem update_second_incident_feasible {x : Coefficients} (hx : x ∈ feasible) :
    Function.update x 5 (x 1) ∈ feasible := by
  constructor
  · intro i
    by_cases hi : i = 5
    · simp [hi, hx.1 1]
    · simpa [Function.update_of_ne, hi] using hx.1 i
  · rintro ⟨⟨a, b⟩, n⟩
    by_cases hn0 : n = 0
    · subst n
      have ht := hx.2 ((a, b), 0)
      cases a <;> cases b <;>
        norm_num [test, constant, VertexClassification.slope, Function.update] at ht ⊢ <;> exact ht
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have h00 := hx.2 ((false, false), n)
    have h10 := hx.2 ((true, false), n)
    have hstar := mul_nonneg (sub_nonneg.mpr hn1) (hx.1 1)
    have hc := hx.1 3
    cases a <;> cases b <;>
      norm_num [test, constant, VertexClassification.slope, Function.update] at * <;> nlinarith
theorem update_dust_penalty_feasible {x : Coefficients} (hx : x ∈ feasible) :
    Function.update x 6 (x 2) ∈ feasible := by
  constructor
  · intro i
    by_cases hi : i = 6
    · simp [hi, hx.1 2]
    · simpa [Function.update_of_ne, hi] using hx.1 i
  · rintro ⟨⟨a, b⟩, n⟩
    by_cases hn : n ≤ 1
    · have ht := hx.2 ((a, b), n)
      interval_cases n <;> cases a <;> cases b <;>
        norm_num [test, constant, VertexClassification.slope, Function.update] at ht ⊢ <;> exact ht
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hv := mul_nonneg (hx.1 2)
      (mul_nonneg (show 0 ≤ (n : ℝ) - 1 by linarith) (show 0 ≤ (n : ℝ) - 2 by linarith))
    have hc₁ := mul_nonneg (show 0 ≤ (n : ℝ) - 1 by linarith) (hx.1 4)
    have hc₂ := mul_nonneg (show 0 ≤ (n : ℝ) - 1 by linarith) (hx.1 5)
    have ht := hx.2 ((a, b), 1)
    cases a <;> cases b <;>
      norm_num [test, constant, VertexClassification.slope, Function.update] at * <;> nlinarith
theorem optimal_mem_unit_box {u₁ u₂ h V : ℝ}
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hh : 0 < h)
    {x : Coefficients} (hx : x ∈ TwoHeadVertexComparison.optimalFace 1 u₁ u₂ h V)
    (hmax : ∀ y ∈ feasible, TwoHeadVertexComparison.objective 1 u₁ u₂ h y ≤ V) :
    x ∈ Set.Icc 0 1 := by
  have hcross := hmax _ (update_cross_feasible hx.1)
  have hfirst := hmax _ (update_first_incident_feasible hx.1)
  have hsecond := hmax _ (update_second_incident_feasible hx.1)
  have hdust := hmax _ (update_dust_penalty_feasible hx.1)
  have hvalue := hx.2
  simp only [TwoHeadVertexComparison.objective_apply, one_mul] at hcross hfirst hsecond hdust hvalue
  norm_num [Function.update] at hcross hfirst hsecond hdust
  have hc : x 3 ≤ x 0 := by nlinarith [mul_pos hu₁ hu₂]
  have hc₁ : x 4 ≤ x 0 := by nlinarith [mul_pos hh hu₁]
  have hc₂ : x 5 ≤ x 1 := by nlinarith [mul_pos hh hu₂]
  have hp : x 6 ≤ x 2 := by nlinarith [sq_pos_of_pos hh]
  have hb := TwoHeadVertexComparison.star_bounds hx.1
  refine ⟨hx.1.1, ?_⟩
  intro i
  fin_cases i
  · exact hb.1
  · exact hb.2.1
  · exact hb.2.2
  · exact hc.trans hb.1
  · exact hc₁.trans hb.1
  · exact hc₂.trans hb.2.1
  · exact hp.trans hb.2.2
def toFinite (x : Coefficients) : MultipartiteDust.Coefficients 2
  | .inl i => ![x 0, x 1] i
  | .inr (.inl (i, j)) => if i = 0 ∧ j = 1 then x 3 else 0
  | .inr (.inr (.inl i)) => ![x 4, x 5] i
  | .inr (.inr (.inr false)) => x 2
  | .inr (.inr (.inr true)) => x 6
def toCountable (x : Coefficients) : MultipartiteCountableDual.Coefficients :=
  MultipartiteCountableDual.extendZero (toFinite x)
def ofCountable (D : MultipartiteCountableDual.Coefficients) : Coefficients :=
  ![MultipartiteCountableDual.head D 0, MultipartiteCountableDual.head D 1,
    MultipartiteCountableDual.linear D, MultipartiteCountableDual.pair D 0 1,
    MultipartiteCountableDual.incident D 0, MultipartiteCountableDual.incident D 1,
    MultipartiteCountableDual.penalty D]
theorem charge_toFinite (x : Coefficients) (X : Selector.Selection 2) (n : ℕ) :
    MultipartiteDust.charge (toFinite x) X n = test ((X 0, X 1), n) x := by
  cases h₀ : X 0 <;> cases h₁ : X 1 <;>
    simp [MultipartiteDust.charge, MultipartiteDust.head, MultipartiteDust.pair,
      MultipartiteDust.incident, MultipartiteDust.linear, MultipartiteDust.penalty,
      toFinite, Fin.sum_univ_two, Selector.bit, h₀, h₁, test, constant, VertexClassification.slope] <;> ring
theorem toFinite_feasible {x : Coefficients} (hx : x ∈ feasible)
    (hbox : x ∈ Set.Icc 0 1) : toFinite x ∈ MultipartiteDust.feasible 2 := by
  have hb (c : MultipartiteDust.Coordinate 2) : 0 ≤ toFinite x c ∧ toFinite x c ≤ 1 := by
    rcases c with i | (⟨i, j⟩ | (i | b))
    · fin_cases i
      · exact ⟨hbox.1 0, hbox.2 0⟩
      · exact ⟨hbox.1 1, hbox.2 1⟩
    · fin_cases i <;> fin_cases j <;> simp [toFinite]
      exact ⟨hbox.1 _, hbox.2 _⟩
    · fin_cases i
      · exact ⟨hbox.1 4, hbox.2 4⟩
      · exact ⟨hbox.1 5, hbox.2 5⟩
    · cases b <;> exact ⟨hbox.1 _, hbox.2 _⟩
  refine ⟨⟨fun c => (hb c).1, fun c => (hb c).2⟩, ?_⟩
  intro X n
  rw [charge_toFinite]
  exact hx.2 _
theorem ofCountable_feasible {D : MultipartiteCountableDual.Coefficients}
    (hD : D ∈ MultipartiteCountableDual.feasible) : ofCountable D ∈ feasible := by
  constructor
  · intro i
    fin_cases i <;> exact hD.1.1 _
  · rintro ⟨⟨a, b⟩, n⟩
    let X : Selector.Selection 2 := ![a, b]
    have ht := hD.2 2 X n
    cases a <;> cases b <;>
      simp [ofCountable, test, constant, VertexClassification.slope, MultipartiteDust.charge,
        MultipartiteDust.head, MultipartiteDust.pair, MultipartiteDust.incident,
        MultipartiteDust.linear, MultipartiteDust.penalty, MultipartiteCountableDual.restrict,
        MultipartiteCountableDual.head, MultipartiteCountableDual.pair,
        MultipartiteCountableDual.incident, MultipartiteCountableDual.linear,
        MultipartiteCountableDual.penalty, Fin.sum_univ_two, Selector.bit, X,
        mul_left_comm, mul_comm] at ht ⊢ <;> nlinarith
theorem objective_toFinite (x : Coefficients) (u₁ u₂ h : ℝ) :
    MultipartiteDust.objective ![u₁, u₂] h (toFinite x) =
      TwoHeadVertexComparison.objective 1 u₁ u₂ h x := by
  simp [MultipartiteDust.objective, MultipartiteDust.head, MultipartiteDust.pair,
    MultipartiteDust.incident, MultipartiteDust.linear, MultipartiteDust.penalty,
    toFinite, Fin.sum_univ_two, TwoHeadVertexComparison.objective_apply]
  ring
theorem objective_two_support (D : MultipartiteCountableDual.Coefficients)
    (p : ℕ → ℝ) (h : ℝ) (hzero : ∀ k, 2 ≤ k → p k = 0) :
    MultipartiteCountableDual.objective p h D =
      TwoHeadVertexComparison.objective 1 (p 0) (p 1) h (ofCountable D) := by
  have hh : (∑' i, MultipartiteCountableDual.head D i * p i) =
      MultipartiteCountableDual.head D 0 * p 0 + MultipartiteCountableDual.head D 1 * p 1 := by
    rw [tsum_eq_sum (s := {0, 1}) (by
      intro i hi
      have hi' : 2 ≤ i := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        omega
      rw [hzero i hi', mul_zero])]
    norm_num
  have hi : (∑' i, MultipartiteCountableDual.incident D i * p i * h) =
      MultipartiteCountableDual.incident D 0 * p 0 * h +
        MultipartiteCountableDual.incident D 1 * p 1 * h := by
    rw [tsum_eq_sum (s := {0, 1}) (by
      intro i hi
      have hi' : 2 ≤ i := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        omega
      rw [hzero i hi', mul_zero, zero_mul])]
    norm_num
  have hp : (∑' z : ℕ × ℕ, if z.1 < z.2 then
      MultipartiteCountableDual.pair D z.1 z.2 * p z.1 * p z.2 else 0) =
      MultipartiteCountableDual.pair D 0 1 * p 0 * p 1 := by
    rw [tsum_eq_sum (s := {(0, 1)}) (by
      intro z hz
      by_cases hlt : z.1 < z.2
      · simp only [hlt, ↓reduceIte]
        by_cases hi : 2 ≤ z.1
        · rw [hzero z.1 hi, mul_zero, zero_mul]
        · have hj : 2 ≤ z.2 := by
            have hz' : z ≠ (0, 1) := by simpa using hz
            by_contra hj
            apply hz'
            apply Prod.ext <;> omega
          rw [hzero z.2 hj, mul_zero]
      · simp [hlt])]
    simp
  rw [MultipartiteCountableDual.objective, hh, hp, hi]
  simp [TwoHeadVertexComparison.objective_apply, ofCountable]
  ring
theorem head_toCountable (x : Coefficients) (i : ℕ) :
    MultipartiteCountableDual.head (toCountable x) i =
      if i = 0 then x 0 else if i = 1 then x 1 else 0 := by
  rcases i with _ | (_ | i) <;>
    simp [MultipartiteCountableDual.head, toCountable,
      MultipartiteCountableDual.extendZero, MultipartiteDust.head, toFinite]
theorem incident_toCountable (x : Coefficients) (i : ℕ) :
    MultipartiteCountableDual.incident (toCountable x) i =
      if i = 0 then x 4 else if i = 1 then x 5 else 0 := by
  rcases i with _ | (_ | i) <;>
    simp [MultipartiteCountableDual.incident, toCountable,
      MultipartiteCountableDual.extendZero, MultipartiteDust.incident, toFinite]
theorem pair_toCountable (x : Coefficients) (i j : ℕ) :
    MultipartiteCountableDual.pair (toCountable x) i j =
      if i = 0 ∧ j = 1 then x 3 else 0 := by
  rcases i with _ | (_ | i) <;> rcases j with _ | (_ | j) <;>
    simp [MultipartiteCountableDual.pair, toCountable,
      MultipartiteCountableDual.extendZero, MultipartiteDust.pair, toFinite]
theorem linear_toCountable (x : Coefficients) :
    MultipartiteCountableDual.linear (toCountable x) = x 2 := rfl
theorem penalty_toCountable (x : Coefficients) :
    MultipartiteCountableDual.penalty (toCountable x) = x 6 := rfl
theorem toCountable_feasible {x : Coefficients} (hx : x ∈ feasible)
    (hbox : x ∈ Set.Icc 0 1) : toCountable x ∈ MultipartiteCountableDual.feasible :=
  MultipartiteCountableDual.extendZero_feasible (toFinite_feasible hx hbox)
theorem objective_toCountable (x : Coefficients) (p : ℕ → ℝ) (h : ℝ) :
    MultipartiteCountableDual.objective p h (toCountable x) =
      TwoHeadVertexComparison.objective 1 (p 0) (p 1) h x := by
  rw [toCountable, MultipartiteCountableDual.objective_extendZero]
  have heq : (fun i : Fin 2 => p i.val) = ![p 0, p 1] := by
    funext i
    fin_cases i <;> rfl
  rw [heq, objective_toFinite]
theorem finite_objective_le_profile {L : ℝ} {z : MultipartiteProfiles.Profile}
    (hz : z ∈ MultipartiteProfiles.space L) {x : Coefficients} (hx : x ∈ feasible) :
    TwoHeadVertexComparison.objective 1 (z.2 0) (z.2 1) (MultipartiteProfiles.dust z) x ≤
      MultipartiteProfiles.limitValue z := by
  have hp (i : Fin 2) : 0 ≤ (![z.2 0, z.2 1] : Fin 2 → ℝ) i ∧
      (![z.2 0, z.2 1] : Fin 2 → ℝ) i ≤ 1 := by
    fin_cases i <;> exact ⟨hz.1.1.2 _, hz.1.2.2 _⟩
  have htest : ∀ X n, MultipartiteDust.charge (toFinite x) X n ≤ 1 := by
    intro X n
    rw [charge_toFinite]
    exact hx.2 _
  have h := MultipartiteDust.objective_le_value_of_tests (toFinite x) htest (hx.1 6)
    ![z.2 0, z.2 1] hp (MultipartiteProfiles.dust z) (MultipartiteProfiles.dust_nonneg hz)
  rw [objective_toFinite] at h
  have heq : (fun i : Fin 2 => z.2 i.val) = ![z.2 0, z.2 1] := by
    funext i
    fin_cases i <;> rfl
  have hbound := MultipartiteCountableDual.finite_value_le_value z.2 hz.1.1.2
    (MultipartiteProfiles.atoms_summable hz) (MultipartiteProfiles.dust z) 2
  rw [heq, MultipartiteCountableDual.value_eq_profile_limit hz] at hbound
  exact h.trans hbound
theorem optimalFace_nonempty {L : ℝ} {z : MultipartiteProfiles.Profile}
    (hz : z ∈ MultipartiteProfiles.space L) (hzero : ∀ k, 2 ≤ k → z.2 k = 0) :
    (TwoHeadVertexComparison.optimalFace 1 (z.2 0) (z.2 1)
      (MultipartiteProfiles.dust z) (MultipartiteProfiles.limitValue z)).Nonempty := by
  obtain ⟨D, hD, hvalue⟩ := MultipartiteCountableDual.exists_profile_optimal hz
  refine ⟨ofCountable D, ofCountable_feasible hD, ?_⟩
  rw [← objective_two_support D z.2 (MultipartiteProfiles.dust z) hzero]
  exact hvalue.symm
private theorem objective_prefix (x : Coefficients) (N : ℕ) (hN : 2 ≤ N)
    (p : Fin N → ℝ) (s : ℝ) :
    MultipartiteDust.objective p s (MultipartiteCountableDual.restrict N (toCountable x)) =
      TwoHeadVertexComparison.objective 1 (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) s x := by
  let q : ℕ → ℝ := fun k => if hk : k < N then p ⟨k, hk⟩ else 0
  have hp : (fun i : Fin N => q i.val) = p := by
    funext i
    simp [q]
  have h := MultipartiteCountableDual.objective_restrict_extendZero_of_le (toFinite x) q s N hN
  rw [hp] at h
  have hq : (fun i : Fin 2 => q i.val) = ![p ⟨0, by omega⟩, p ⟨1, by omega⟩] := by
    funext i
    fin_cases i <;> simp [q, show 0 < N by omega, show 1 < N by omega]
  rw [hq, objective_toFinite] at h
  exact h
private theorem repeat_expression (x : Coefficients) (D : ℝ) {i : ℕ}
    (S : MultipartiteCountableDual.RepeatContext i) (r : ℕ) :
    (r : ℝ) * S.row (toCountable x) + S.charge (toCountable x) -
        D * r * ((r : ℝ) - 1) / 2 =
      MultipartiteDust.objective
        (Function.update (fun j => Selector.bit (S.selection j)) ⟨i, S.head_lt⟩ (r : ℝ))
        S.dustCount (MultipartiteCountableDual.restrict S.size (toCountable x)) +
          x 6 * S.dustCount / 2 - D * Repeat.pairs r := by
  have hu := MultipartiteDust.objective_update
    (MultipartiteCountableDual.restrict S.size (toCountable x))
    (fun j => Selector.bit (S.selection j)) S.dustCount ⟨i, S.head_lt⟩ (r : ℝ)
  have hz : Selector.bit (S.selection ⟨i, S.head_lt⟩) = 0 := by
    rw [S.head_absent]
    rfl
  rw [hz, sub_zero] at hu
  have hc := DustCellBridge.charge_eq_objective
    (MultipartiteCountableDual.restrict S.size (toCountable x)) S.selection S.dustCount
  change S.charge (toCountable x) = _ + x 6 * S.dustCount / 2 at hc
  change _ = _ + (r : ℝ) * S.row (toCountable x) at hu
  rw [Repeat.pairs]
  linarith
theorem repeatPenalty_first_le {x : Coefficients} {D : ℝ} (hD : 0 ≤ D)
    (htest : ∀ r b n : ℕ, b ≤ 1 →
      Repeat.oneSidedCharge (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) D r b n ≤ 1) :
    MultipartiteCountableDual.repeatPenalty (toCountable x) 0 ≤ D := by
  apply MultipartiteCountableDual.repeatPenalty_le_of_tests _ _ _ hD
  intro S r
  rw [repeat_expression]
  by_cases hN : 2 ≤ S.size
  · rw [objective_prefix x S.size hN]
    cases hb : S.selection ⟨1, by omega⟩
    · have ht := htest r 0 S.dustCount (by omega)
      simp [Function.update, Fin.ext_iff, hb, Selector.bit,
        TwoHeadVertexComparison.objective_apply, Repeat.oneSidedCharge, Repeat.pairs] at ⊢ ht
      nlinarith
    · have ht := htest r 1 S.dustCount (by omega)
      simp [Function.update, Fin.ext_iff, hb, Selector.bit,
        TwoHeadVertexComparison.objective_apply, Repeat.oneSidedCharge, Repeat.pairs] at ⊢ ht
      nlinarith
  · have hsize : S.size = 1 := by
      have := S.head_lt
      omega
    rcases S with ⟨N, hi, X, hX, n⟩
    dsimp only at hsize
    subst N
    have ht := htest r 0 n (by omega)
    simp [MultipartiteDust.objective, MultipartiteDust.head, MultipartiteDust.pair,
      MultipartiteDust.incident, MultipartiteDust.linear, MultipartiteDust.penalty,
      MultipartiteCountableDual.restrict, MultipartiteCountableDual.head,
      MultipartiteCountableDual.pair, MultipartiteCountableDual.incident,
      toCountable, MultipartiteCountableDual.extendZero, toFinite,
      Repeat.oneSidedCharge, Repeat.pairs] at ⊢ ht
    nlinarith
theorem repeatPenalty_second_le {x : Coefficients} {D : ℝ} (hD : 0 ≤ D)
    (htest : ∀ r b n : ℕ, b ≤ 1 →
      Repeat.oneSidedCharge (x 1) (x 0) (x 2) (x 3) (x 5) (x 4) (x 6) D r b n ≤ 1) :
    MultipartiteCountableDual.repeatPenalty (toCountable x) 1 ≤ D := by
  apply MultipartiteCountableDual.repeatPenalty_le_of_tests _ _ _ hD
  intro S r
  rw [repeat_expression]
  have hN : 2 ≤ S.size := by
    have := S.head_lt
    omega
  rw [objective_prefix x S.size hN]
  cases hb : S.selection ⟨0, by omega⟩
  · have ht := htest r 0 S.dustCount (by omega)
    simp [Function.update, Fin.ext_iff, hb, Selector.bit,
      TwoHeadVertexComparison.objective_apply, Repeat.oneSidedCharge, Repeat.pairs] at ⊢ ht
    nlinarith
  · have ht := htest r 1 S.dustCount (by omega)
    simp [Function.update, Fin.ext_iff, hb, Selector.bit,
      TwoHeadVertexComparison.objective_apply, Repeat.oneSidedCharge, Repeat.pairs] at ⊢ ht
    nlinarith
theorem dustRow_toCountable (x : Coefficients) (p : ℕ → ℝ) (s : ℝ) :
    MultipartiteCountableDual.dustRow p s (toCountable x) =
      x 2 - p 0 * x 4 - p 1 * x 5 - s * x 6 := by
  have hi : (∑' i, MultipartiteCountableDual.incident (toCountable x) i * p i) =
      x 4 * p 0 + x 5 * p 1 := by
    rw [tsum_eq_sum (s := {0, 1}) (by
      intro i hi
      have hi' : i ≠ 0 ∧ i ≠ 1 := by simpa using hi
      simp [incident_toCountable, hi'.1, hi'.2])]
    simp [incident_toCountable]
  rw [MultipartiteCountableDual.dustRow, hi, linear_toCountable, penalty_toCountable]
  ring
theorem two_positive_heads_positive_dust_impossible {ε : ℝ} (hε : 0 < ε)
    {z : MultipartiteProfiles.Profile}
    (hz : z ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε)
    (hmax : ∀ y ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε,
      MultipartiteProfiles.normalizedValue y ≤ MultipartiteProfiles.normalizedValue z)
    (hdust : ∀ y ∈ MultipartiteProfiles.momentFiber (1 / Real.sqrt ε - 1) z.1 (∑' k, (z.2 k) ^ 2),
      MultipartiteProfiles.limitValue y = MultipartiteProfiles.limitValue z →
        MultipartiteProfiles.dust y ≤ MultipartiteProfiles.dust z)
    (hvalue : ε < MultipartiteProfiles.normalizedValue z)
    (h₀ : 0 < z.2 0) (h₁ : 0 < z.2 1) (hzero : ∀ k, 2 ≤ k → z.2 k = 0)
    (hs : 0 < MultipartiteProfiles.dust z)
    (hhigh : ∀ D ∈ MultipartiteCountableDual.feasible,
      MultipartiteCountableDual.objective z.2 (MultipartiteProfiles.dust z) D =
        MultipartiteProfiles.limitValue z → ∀ ℓ : ℝ,
        (∀ k, 0 < z.2 k → MultipartiteCountableDual.headRow z.2 (MultipartiteProfiles.dust z) D k -
          MultipartiteCountableDual.anchorRow z.2 (MultipartiteProfiles.dust z) D = ℓ * (z.2 k - 1)) →
        1 / 2 < ℓ) : False := by
  have hden : 0 < 1 + z.1 := by linarith [hz.1.1.1.1]
  have hmaxMoment : ∀ y ∈ MultipartiteProfiles.momentFiber (1 / Real.sqrt ε - 1)
      z.1 (∑' k, (z.2 k) ^ 2),
      MultipartiteProfiles.limitValue y ≤ MultipartiteProfiles.limitValue z := by
    intro y hy
    have hyDensity : y ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε := by
      refine ⟨hy.1, ?_⟩
      change 1 + (∑' k, (y.2 k) ^ 2) = 2 * ε * (1 + y.1) ^ 2
      rw [hy.2.1, hy.2.2]
      exact hz.2
    have h := hmax y hyDensity
    change MultipartiteProfiles.limitValue y / (1 + y.1) ^ 2 ≤
      MultipartiteProfiles.limitValue z / (1 + z.1) ^ 2 at h
    rw [hy.2.1] at h
    exact (div_le_div_iff_of_pos_right (sq_pos_of_pos hden)).mp h
  have hfiniteMax (x : Coefficients) (hx : x ∈ feasible) :
      TwoHeadVertexComparison.objective 1 (z.2 0) (z.2 1) (MultipartiteProfiles.dust z) x ≤
        MultipartiteProfiles.limitValue z := finite_objective_le_profile hz.1 hx
  have hextend (x : Coefficients)
      (hx : x ∈ TwoHeadVertexComparison.optimalFace 1 (z.2 0) (z.2 1)
        (MultipartiteProfiles.dust z) (MultipartiteProfiles.limitValue z)) :
      toCountable x ∈ MultipartiteCountableDual.feasible ∧
      MultipartiteCountableDual.objective z.2 (MultipartiteProfiles.dust z) (toCountable x) =
        MultipartiteProfiles.limitValue z := by
    refine ⟨toCountable_feasible hx.1 (optimal_mem_unit_box h₀ h₁ hs hx hfiniteMax), ?_⟩
    rw [objective_toCountable]
    exact hx.2
  apply TwoHeadVertexComparison.no_optimal_face_with_strict_repeat
    (a := 1) (u₁ := z.2 0) (u₂ := z.2 1) (h := MultipartiteProfiles.dust z)
    (V := MultipartiteProfiles.limitValue z) (by norm_num) h₀ h₁ hs
    (optimalFace_nonempty hz.1 hzero) hfiniteMax
  · intro x hx
    obtain ⟨hE, hEopt⟩ := hextend x hx
    obtain ⟨ℓ, hrows, _, _⟩ := MultipartiteCountableDual.exists_unique_head_multiplier
      hε hz hmax hvalue hE hEopt 0 h₀
    have hℓ := hhigh (toCountable x) hE hEopt ℓ hrows
    have ht₀ := MultipartiteCountableDual.head_lt_one_at_greatest_dust
      hz.1 hmaxMoment hdust hE hEopt 0 1 (by omega) h₀ h₁
    have hγ := MultipartiteCountableDual.positive_gamma_of_half_lt_multiplier
      hε hz hmax hvalue hE hEopt ℓ hℓ hrows 0 h₀ ht₀
    let γ := MultipartiteCountableDual.anchorRow z.2 (MultipartiteProfiles.dust z)
      (toCountable x) - ℓ
    have hγpos : 0 < γ := by
      have hpos : 0 < γ / (1 + z.1) := hγ.2.2.symm ▸ hγ.2.1
      exact (div_pos_iff_of_pos_right hden).mp hpos
    have hstar₀ := (MultipartiteCountableDual.multiplier_le_repeatPenalty
      hε hz hmax hvalue hE hEopt ℓ 0 h₀ (hrows 0 h₀)).trans
        (MultipartiteCountableDual.repeatPenalty_le_head hE 0)
    have hstar₁ := (MultipartiteCountableDual.multiplier_le_repeatPenalty
      hε hz hmax hvalue hE hEopt ℓ 1 h₁ (hrows 1 h₁)).trans
        (MultipartiteCountableDual.repeatPenalty_le_head hE 1)
    have hc₀ := (MultipartiteCountableDual.incident_floor_of_head_multiplier
      hε hz hmax hvalue hE hEopt ℓ hrows 0 h₀ hs).1
    have hc₁ := (MultipartiteCountableDual.incident_floor_of_head_multiplier
      hε hz hmax hvalue hE hEopt ℓ hrows 1 h₁ hs).1
    have hp := MultipartiteCountableDual.penalty_floor_of_head_multiplier
      hε hz hmax hvalue hE hEopt ℓ hrows 0 h₀ hs
    have hr := MultipartiteCountableDual.dust_row_of_head_multiplier
      hε hz hmax hvalue hE hEopt ℓ hrows 0 h₀ hs
    rw [dustRow_toCountable] at hr
    refine ⟨ℓ, γ, hℓ, hγpos, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [head_toCountable] using hstar₀
    · simpa [head_toCountable] using hstar₁
    · simpa [γ, incident_toCountable, mul_comm] using hc₀
    · simpa [γ, incident_toCountable, mul_comm] using hc₁
    · simpa [γ, penalty_toCountable] using hp
    · dsimp [γ]
      linarith
  · intro x hx y hy D hD htests
    obtain ⟨hE, hEopt⟩ := hextend x hx
    rcases hy with rfl | rfl
    · have hstrict := MultipartiteCountableDual.pair_lt_repeatPenalty_at_greatest_dust
        hz.1 hmaxMoment hdust hE hEopt 0 1 (by omega) h₀ h₁
      have hrepeat := repeatPenalty_first_le hD htests
      simpa [MultipartiteCountableMeasure.kernel, pair_toCountable] using hstrict.trans_le hrepeat
    · have hstrict := MultipartiteCountableDual.pair_lt_repeatPenalty_at_greatest_dust
        hz.1 hmaxMoment hdust hE hEopt 1 0 (by omega) h₁ h₀
      have htests' : ∀ r b n : ℕ, b ≤ 1 →
          Repeat.oneSidedCharge (x 1) (x 0) (x 2) (x 3) (x 5) (x 4) (x 6) D r b n ≤ 1 := by
        simpa [VertexRepeat.swap] using htests
      have hrepeat := repeatPenalty_second_le hD htests'
      simpa [MultipartiteCountableMeasure.kernel, pair_toCountable] using hstrict.trans_le hrepeat
end Erdos1017.TwoHeadProfileBridge
end
end
