import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.AliasGrid1
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.AliasGrid2
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.AliasGrid3
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.AliasGrid4
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.AliasGrid5
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.AliasGrid6
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.AliasGrid7
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.AliasGrids
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.AliasReduction
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.OrbitHead

/- AliasInterpVerified -/
section

/-! Enumeration coverage of the admissible joint sign counts. -/
namespace GBLin.Alias.Num

theorem verified3 {i : ℕ} (hi : i < 6) : Verified 3 3 i := by
  interval_cases i
  · exact ⟨check300, by decide +kernel, by decide +kernel⟩
  · exact ⟨check310, by decide +kernel, by decide +kernel⟩
  · exact ⟨check320, by decide +kernel, by decide +kernel⟩
  · exact ⟨by simp only [entries, List.all_append, check330, check331, Bool.and_true], by decide +kernel, by decide +kernel⟩
  · exact ⟨by simp only [entries, List.all_append, check340, check341, Bool.and_true], by decide +kernel, by decide +kernel⟩
  · exact ⟨by simp only [entries, List.all_append, check350, check351, Bool.and_true], by decide +kernel, by decide +kernel⟩

theorem verified2 {i : ℕ} (hi : i < 3) : Verified 2 1 i := by
  interval_cases i
  · exact ⟨check200, by decide +kernel, by decide +kernel⟩
  · exact ⟨check210, by decide +kernel, by decide +kernel⟩
  · exact ⟨check220, by decide +kernel, by decide +kernel⟩

end GBLin.Alias.Num

end

/- AliasInterpGrid -/
section

/-!
Exact inequalities at a representative quadruple. Positive and negative
binomial coefficients are accumulated on opposite sides of the inequalities.
-/
namespace GBLin.Alias.Num

def below (j t a b : ℕ) : Bool :=
  Nat.ble (Nat.mul 10000000000 a)
    (Nat.add (Nat.mul (Nat.mul t t) (scale j)) (Nat.mul 10000000000 b))

def pointTests (A B : ℕ → ℕ) : Bool :=
  pin (A 0) fun a₀ =>
  pin (A 1) fun a₁ =>
  pin (A 2) fun a₂ =>
  pin (A 3) fun a₃ =>
  pin (A 4) fun a₄ =>
  pin (A 5) fun a₅ =>
  pin (B 0) fun b₀ =>
  pin (B 1) fun b₁ =>
  pin (B 2) fun b₂ =>
  Nat.ble (Nat.mul (Nat.mul 100264 100264) (scale 3)) (Nat.mul 10000000000 a₀) &&
  below 3 1118 a₁ a₀ &&
  below 3 1181 (a₂+a₀) (2*a₁) &&
  below 3 1775 (a₃+3*a₁) (3*a₂+a₀) &&
  below 3 3184 (a₄+6*a₂+a₀) (4*a₃+4*a₁) &&
  below 3 6608 (a₅+10*a₃+5*a₁) (5*a₄+10*a₂+a₀) &&
  below 2 107640 b₀ 0 &&
  below 2 4651 b₁ b₀ &&
  below 2 13531 (b₂+b₀) (2*b₁)

def testPoint (u v w x : ℕ) : Bool :=
  pointTests (fun i => rawCode 3 i u v w x) (fun i => rawCode 2 i u v w x)

def testSlab (u : ℕ) : Bool :=
  allN 2 fun v => allN 6 fun w => allN 18 fun x => testPoint u v w x

end GBLin.Alias.Num

end

/- AliasInterpCompare -/
section

/-! Real projected norm bounds from the finite integer comparisons. -/
namespace GBLin.Alias.Num
open Finset

theorem scale_pos (j : ℕ) : 0 < (scale j:ℝ) := by
  unfold scale
  positivity

theorem below_sound {j t a b : ℕ} (h : below j t a b = true) :
    (a:ℝ) / scale j - (b:ℝ) / scale j ≤ ((t:ℝ)/100000)^2 := by
  rw [below, Nat.ble_eq] at h
  have h' : (10000000000:ℝ)*a ≤ t*t*(scale j:ℝ) + 10000000000*b := by
    change 10000000000 * a ≤ t*t*(scale j) + 10000000000*b at h
    exact_mod_cast h
  rw [← sub_div, div_le_iff₀ (scale_pos _)]
  linear_combination (1/10000000000)*h'

theorem above_sound {a : ℕ} (h :
    Nat.ble (Nat.mul (Nat.mul 100264 100264) (scale 3)) (Nat.mul 10000000000 a) = true) :
    ((100264:ℝ)/100000)^2 ≤ (a:ℝ) / scale 3 := by
  rw [Nat.ble_eq] at h
  change 100264 * 100264 * scale 3 ≤ 10000000000 * a at h
  have h' : (100264:ℝ)*100264*scale 3 ≤ 10000000000*a := by exact_mod_cast h
  rw [le_div_iff₀ (scale_pos _)]
  linear_combination (1/10000000000)*h'

noncomputable def alt (C : ℕ → ℕ) (j i : ℕ) : ℝ :=
  ∑ k ∈ range (i+1), (-1:ℝ)^(i-k) * Nat.choose i k * ((C k:ℝ) / scale j)

theorem point_sound {A B : ℕ → ℕ} (h : pointTests A B = true) :
    highC 0 ^ 2 ≤ alt A 3 0 ∧
    (∀ i : Fin 6, i ≠ 0 → alt A 3 i.val ≤ highC i ^ 2) ∧
    (∀ i : Fin 3, alt B 2 i.val ≤ lowC i ^ 2) := by
  simp only [pointTests, pin_eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simpa [highC, alt] using above_sound h0
  · intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · have h := below_sound h1
      norm_num [alt, highC, lowC, sum_range_succ, Nat.choose] at h ⊢
      linear_combination h
    · have h := below_sound h2
      norm_num [alt, highC, lowC, sum_range_succ, Nat.choose] at h ⊢
      linear_combination h
    · have h := below_sound h3
      norm_num [alt, highC, lowC, sum_range_succ, Nat.choose] at h ⊢
      linear_combination h
    · have h := below_sound h4
      norm_num [alt, highC, lowC, sum_range_succ, Nat.choose] at h ⊢
      linear_combination h
    · have h := below_sound h5
      norm_num [alt, highC, lowC, sum_range_succ, Nat.choose] at h ⊢
      linear_combination h
  · intro i
    fin_cases i
    · have h := below_sound h6
      norm_num [alt, highC, lowC, sum_range_succ, Nat.choose] at h ⊢
      linear_combination h
    · have h := below_sound h7
      norm_num [alt, highC, lowC, sum_range_succ, Nat.choose] at h ⊢
      linear_combination h
    · have h := below_sound h8
      norm_num [alt, highC, lowC, sum_range_succ, Nat.choose] at h ⊢
      linear_combination h

end GBLin.Alias.Num

end

/- AliasInterpPoints -/
section

/-! The finite product of the four certified coordinate ranges. -/
namespace GBLin.Alias.Num

theorem product_test : allN 16 testSlab = true := by decide +kernel

theorem point_valid {u v w x : ℕ} (hu : u < 16) (hv : v < 2) (hw : w < 6) (hx : x < 18) :
    testPoint u v w x = true := by
  have h := product_test
  simp only [allN_iff, testSlab] at h
  exact h u hu v hv w hw x hx

end GBLin.Alias.Num

end

/- AliasInterpBase -/
section

/-!
Projected squared moment bounds on the complete base wheel.
The numerator is built from four local recurrences. The denominator
includes the binomial selection factor and the unit-group normalizations.
-/
namespace GBLin.Alias
open Finset GBLin.Alias.Num

private theorem projected_eq {j A m r i : ℕ} (hj : j ≤ 3) (hA : A ≤ j)
    (hr : r.Coprime (255*7*31*127)) (hi : i < m)
    (hc : ∀ {k}, k < m → Verified j A k) :
    projectedMoment r j A i =
      alt (fun k => rawCode j k (addr 255 16 r) (addr 7 2 r) (addr 31 6 r) (addr 127 18 r))
        j i := by
  unfold projectedMoment alt
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  rw [rawCode_eq hj hA hr (hc (k := k) (by omega))]

theorem projected_bounds {r : ℕ} (hr : r.Coprime (255*7*31*127)) :
    highC 0 ^ 2 ≤ projectedMoment r 3 3 0 ∧
    (∀ i : Fin 6, i ≠ 0 → projectedMoment r 3 3 i.val ≤ highC i ^ 2) ∧
    (∀ i : Fin 3, projectedMoment r 2 1 i.val ≤ lowC i ^ 2) := by
  have h := point_valid (addr_lt 255 16 r (by decide)) (addr_lt 7 2 r (by decide))
    (addr_lt 31 6 r (by decide)) (addr_lt 127 18 r (by decide))
  unfold testPoint at h
  obtain ⟨h0,h1,h2⟩ := point_sound h
  refine ⟨?_, ?_, ?_⟩
  · rw [projected_eq (m := 6) (by decide) (by decide) hr (by decide) verified3]
    exact h0
  · intro i hi
    rw [projected_eq (by decide) (by decide) hr i.isLt verified3]
    exact h1 i hi
  · intro i
    rw [projected_eq (by decide) (by decide) hr i.isLt verified2]
    exact h2 i

end GBLin.Alias

end

/- AliasInterpNorm -/
section

/-! The zeroth term is the unsquared mean, and the remaining bounds control norms. -/
noncomputable section
namespace GBLin.Alias
open Finset

def baseMean (r j : ℕ) : ℝ :=
  walk 8 j j (baseWeight 255) r * walk 3 j j (baseWeight 7) r *
    walk 5 j j (baseWeight 31) r * walk 7 j j (baseWeight 127) r

private lemma nonneg_walk {q : ℕ} [NeZero q] (h j : ℕ) (x : ZMod q) :
    0 ≤ walk h j j (baseWeight q) x := by
  unfold walk
  refine expect_nonneg fun u _ => expect_nonneg fun v _ => ?_
  unfold baseWeight
  split <;> positivity

theorem baseMean_nonneg (r j : ℕ) : 0 ≤ baseMean r j :=
  mul_nonneg (mul_nonneg (mul_nonneg (nonneg_walk _ _ _) (nonneg_walk _ _ _))
    (nonneg_walk _ _ _)) (nonneg_walk _ _ _)

private lemma walk_empty {q : ℕ} [NeZero q] (h : ℕ) (F : ZMod q → ℝ) (x : ZMod q) :
    walk h 0 0 F x = F x := by
  simp [walk]

private lemma counts_zero (A : ℕ) : fourCounts A 0 = {(0,0,0,0)} := by
  ext ⟨a,b,c,d⟩
  simp only [mem_fourCounts, mem_singleton, Prod.mk.injEq]
  omega

theorem projected_zero (r j A : ℕ) : projectedMoment r j A 0 = baseMean r j ^ 2 := by
  simp [projectedMoment, rawMoment, counts_zero, countWeight, signWeight, jointGram,
    localGram, walk_empty, baseMean]
  ring

theorem highC_nonneg (i : Fin 6) : 0 ≤ highC i := by
  fin_cases i <;> norm_num [highC]

theorem lowC_nonneg (i : Fin 3) : 0 ≤ lowC i := by
  fin_cases i <;> norm_num [lowC]

theorem base_mean_bounds {r : ℕ} (hr : r.Coprime (255*7*31*127)) :
    highC 0 ≤ baseMean r 3 ∧ baseMean r 2 ≤ lowC 0 := by
  obtain ⟨h1, -, h2⟩ := projected_bounds hr
  specialize h2 0
  change projectedMoment r 2 1 0 ≤ lowC 0 ^ 2 at h2
  rw [projected_zero] at h1 h2
  exact ⟨le_of_sq_le_sq h1 (baseMean_nonneg r 3), le_of_sq_le_sq h2 (lowC_nonneg 0)⟩

theorem base_norm_bounds {r : ℕ} (hr : r.Coprime (255*7*31*127)) :
    (∀ i : Fin 6, i ≠ 0 → Real.sqrt (projectedMoment r 3 3 i.val) ≤ highC i) ∧
    (∀ i : Fin 3, Real.sqrt (projectedMoment r 2 1 i.val) ≤ lowC i) := by
  obtain ⟨-, h1, h2⟩ := projected_bounds hr
  exact ⟨fun i hi => Real.sqrt_le_iff.mpr ⟨highC_nonneg i, h1 i hi⟩,
    fun i => Real.sqrt_le_iff.mpr ⟨lowC_nonneg i, h2 i⟩⟩

end GBLin.Alias

end

end

/- AliasRawLabels -/
section

/-! Splitting a tuple of uniform labels by its two prescribed signs
produces four independent tuples. Equal signs give a common shift,
while unequal signs give opposite shifts in the two factors. -/

noncomputable section
namespace GBLin.Alias
open Finset
open scoped BigOperators

variable {Q d i : ℕ}

private def pick (s : Finset (Fin i)) (x : Fin i → Fin d) (k : Fin s.card) : Fin d :=
  x (s.equivFin.symm k).val

private theorem pick_eq {s : Finset (Fin i)} {x y : Fin i → Fin d} (h : pick s x = pick s y)
    {k : Fin i} (hk : k ∈ s) : x k = y k := by
  simpa only [pick, Equiv.symm_apply_apply] using congrFun h (s.equivFin ⟨k,hk⟩)

private theorem sum_pick (s : Finset (Fin i)) (x : Fin i → Fin d) (f : Fin d → ZMod Q) :
    (∑ k, f (pick s x k)) = ∑ k ∈ s, f (x k) :=
  (s.equivFin.symm.sum_comp (fun t : s => f (x t.val))).trans (sum_coe_sort s (fun k => f (x k)))

private def labelSplit (S T : Finset (Fin i)) (d : ℕ) :
    (Fin i → Fin d) ≃
      (Fin (S ∩ T).card → Fin d) × (Fin (S ∪ T)ᶜ.card → Fin d) ×
      (Fin (S \ T).card → Fin d) × (Fin (T \ S).card → Fin d) :=
  Equiv.ofBijective
    (fun x => (pick (S ∩ T) x, pick (S ∪ T)ᶜ x, pick (S \ T) x, pick (T \ S) x)) (by
      rw [Fintype.bijective_iff_injective_and_card]
      constructor
      · intro x y h
        simp only [Prod.mk.injEq] at h
        funext k
        by_cases hs : k ∈ S
        · by_cases ht : k ∈ T
          · exact pick_eq h.1 (mem_inter.mpr ⟨hs,ht⟩)
          · exact pick_eq h.2.2.1 (mem_sdiff.mpr ⟨hs,ht⟩)
        · by_cases ht : k ∈ T
          · exact pick_eq h.2.2.2 (mem_sdiff.mpr ⟨ht,hs⟩)
          · exact pick_eq h.2.1 (mem_compl.mpr (fun h => (mem_union.mp h).elim hs ht))
      · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
        have hh := signCounts_total S T
        simp only [signCounts] at hh
        exact congrArg (d ^ ·) (by omega))

private theorem split_mean {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℝ) :
    (𝔼 a, 𝔼 b, 𝔼 c, 𝔼 e, F a b c e) =
    (𝔼 x : α × β × γ × δ, F x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  simp only [← expect_product', univ_product_univ]

private theorem sum_compl_split (S T : Finset (Fin i)) (f : Fin i → ZMod Q) :
    (∑ k ∈ Sᶜ, f k) = (∑ k ∈ T \ S, f k) + ∑ k ∈ (S ∪ T)ᶜ, f k := by
  rw [← sum_inter_add_sum_sdiff Sᶜ T, sdiff_eq_inter_compl T S, inter_comm T Sᶜ,
    sdiff_eq_inter_compl, compl_union]

theorem raw_labels [NeZero Q] (r : ZMod Q) (S T : Finset (Fin i)) (F G : ZMod Q → ℝ) :
    (𝔼 x : Fin i → Fin d,
      F (r + (∑ k ∈ S, (2:ZMod Q)^(x k).val) - (∑ k ∈ Sᶜ, (2:ZMod Q)^(x k).val)) *
      G (r + (∑ k ∈ T, (2:ZMod Q)^(x k).val) - (∑ k ∈ Tᶜ, (2:ZMod Q)^(x k).val))) =
    walk d (S ∩ T).card (S ∪ T)ᶜ.card
      (fun y => walk d (S \ T).card (T \ S).card (fun t => F (y+t) * G (y-t)) 0) r := by
  unfold walk
  rw [split_mean]
  refine Fintype.expect_equiv (labelSplit S T d) _ _ fun x => ?_
  let f : Fin d → ZMod Q := fun k => 2^k.val
  simp only [labelSplit, Equiv.ofBijective_apply]
  have hl (s : Finset (Fin i)) : (∑ k, (2:ZMod Q)^(pick s x k).val) =
      ∑ k ∈ s, (2:ZMod Q)^(x k).val := sum_pick s x f
  rw [hl, hl, hl, hl, ← sum_inter_add_sum_sdiff S T, ← sum_inter_add_sum_sdiff T S,
    sum_compl_split S T, sum_compl_split T S, inter_comm T S, union_comm T S]
  congr 2 <;> abel

end GBLin.Alias

end

end

/- WheelCRT -/
section

/-!
# Chinese remainder factorization of the wheel Gram kernel

The wheel `B = 255*7*31*127` has the components `255, 7, 31, 127`, on which
`2` has the pairwise coprime exact periods `8, 3, 5, 7`. A uniform label modulo
`840 = 8*3*5*7` is a uniform quadruple of local labels, and the base weight of
`B` is the product of the local base weights. Hence every walk factors, and the
walk expressions on the full wheel equal the product `jointGram`.
The proof is general in the moduli and periods; no large evaluation is used.
-/
noncomputable section
namespace GBLin.Alias
open Finset
open scoped BigOperators

/-- The local Gram kernel of `localGram` for an arbitrary base weight `W`. -/
def weightGram {q : ℕ} [NeZero q] (W : ZMod q → ℝ) (h j : ℕ) (s : FourCounts)
    (x : ZMod q) : ℝ :=
  let (a,b,c,d) := s
  walk h a d (fun y => walk h b c (fun t =>
      walk h (j-a-b) (j-c-d) W (y+t) *
      walk h (j-a-c) (j-b-d) W (y-t)) 0) x

theorem localGram_eq_weightGram (q : ℕ) [NeZero q] (h j : ℕ) (s : FourCounts)
    (x : ZMod q) : localGram q h j s x = weightGram (baseWeight q) h j s x := rfl

namespace WheelCRT

/-- Splitting uniform maps into `Fin H` along `Fin H ≃ Fin h₁ × Fin h₂`. -/
theorem expect_arrow {H h₁ h₂ : ℕ} (e : Fin H ≃ Fin h₁ × Fin h₂) (n : ℕ)
    (Φ : (Fin n → Fin h₁) → (Fin n → Fin h₂) → ℝ) :
    𝔼 u : Fin n → Fin H, Φ (fun i => (e (u i)).1) (fun i => (e (u i)).2) =
      𝔼 u₁ : Fin n → Fin h₁, 𝔼 u₂ : Fin n → Fin h₂, Φ u₁ u₂ := by
  let E : (Fin n → Fin H) ≃ (Fin n → Fin h₁) × (Fin n → Fin h₂) :=
    { toFun := fun u => (fun i => (e (u i)).1, fun i => (e (u i)).2)
      invFun := fun p i => e.symm (p.1 i, p.2 i)
      left_inv := fun u => by funext i; simp
      right_inv := fun p => by ext i <;> simp }
  have h1 : 𝔼 u₁ : Fin n → Fin h₁, 𝔼 u₂ : Fin n → Fin h₂, Φ u₁ u₂ =
      𝔼 p : (Fin n → Fin h₁) × (Fin n → Fin h₂), Φ p.1 p.2 := by
    rw [← Finset.univ_product_univ, Finset.expect_product']
  rw [h1]
  exact Fintype.expect_equiv E _ _ (fun u => rfl)

/-- Two independent labels split into independent pairs of local labels. -/
theorem expect_split {H h₁ h₂ : ℕ} (e : Fin H ≃ Fin h₁ × Fin h₂) (a b : ℕ)
    (A : (Fin a → Fin h₁) → (Fin b → Fin h₁) → ℝ)
    (B : (Fin a → Fin h₂) → (Fin b → Fin h₂) → ℝ) :
    𝔼 u : Fin a → Fin H, 𝔼 v : Fin b → Fin H,
        A (fun i => (e (u i)).1) (fun i => (e (v i)).1) *
          B (fun i => (e (u i)).2) (fun i => (e (v i)).2) =
      (𝔼 u, 𝔼 v, A u v) * (𝔼 u, 𝔼 v, B u v) := by
  calc _ = 𝔼 u : Fin a → Fin H, 𝔼 v₁ : Fin b → Fin h₁, 𝔼 v₂ : Fin b → Fin h₂,
          A (fun i => (e (u i)).1) v₁ * B (fun i => (e (u i)).2) v₂ :=
        Finset.expect_congr rfl (fun u _ =>
          expect_arrow e b (fun v₁ v₂ => A (fun i => (e (u i)).1) v₁ *
            B (fun i => (e (u i)).2) v₂))
    _ = 𝔼 u₁ : Fin a → Fin h₁, 𝔼 u₂ : Fin a → Fin h₂, 𝔼 v₁ : Fin b → Fin h₁,
          𝔼 v₂ : Fin b → Fin h₂, A u₁ v₁ * B u₂ v₂ :=
        expect_arrow e a (fun u₁ u₂ => 𝔼 v₁ : Fin b → Fin h₁, 𝔼 v₂ : Fin b → Fin h₂,
          A u₁ v₁ * B u₂ v₂)
    _ = _ := by simp_rw [Fintype.expect_mul_expect]

/-- A walk of a product weight is the product of the local walks. -/
theorem walk_split {Q m n H h₁ h₂ : ℕ} [NeZero Q] [NeZero m] [NeZero n]
    (π₁ : ZMod Q →+* ZMod m) (π₂ : ZMod Q →+* ZMod n) (e : Fin H ≃ Fin h₁ × Fin h₂)
    (he₁ : ∀ k : Fin H, (2 : ZMod m) ^ k.val = 2 ^ (e k).1.val)
    (he₂ : ∀ k : Fin H, (2 : ZMod n) ^ k.val = 2 ^ (e k).2.val)
    (a b : ℕ) {F : ZMod Q → ℝ} {F₁ : ZMod m → ℝ} {F₂ : ZMod n → ℝ}
    (hF : ∀ z, F z = F₁ (π₁ z) * F₂ (π₂ z)) (x : ZMod Q) :
    walk H a b F x = walk h₁ a b F₁ (π₁ x) * walk h₂ a b F₂ (π₂ x) := by
  unfold walk
  refine Eq.trans ?_ (expect_split e a b
    (fun u v => F₁ (π₁ x + (∑ i, (2 : ZMod m) ^ (u i).val) - (∑ i, (2 : ZMod m) ^ (v i).val)))
    (fun u v => F₂ (π₂ x + (∑ i, (2 : ZMod n) ^ (u i).val) - (∑ i, (2 : ZMod n) ^ (v i).val))))
  refine Finset.expect_congr rfl (fun u _ => Finset.expect_congr rfl (fun v _ => ?_))
  rw [hF]
  have h1 : π₁ (x + (∑ i, (2 : ZMod Q) ^ (u i).val) - (∑ i, (2 : ZMod Q) ^ (v i).val)) =
      π₁ x + (∑ i, (2 : ZMod m) ^ (e (u i)).1.val) - (∑ i, (2 : ZMod m) ^ (e (v i)).1.val) := by
    simp only [map_sub, map_add, map_sum, map_pow, map_ofNat]
    rw [Finset.sum_congr rfl (fun i _ => he₁ (u i)), Finset.sum_congr rfl (fun i _ => he₁ (v i))]
  have h2 : π₂ (x + (∑ i, (2 : ZMod Q) ^ (u i).val) - (∑ i, (2 : ZMod Q) ^ (v i).val)) =
      π₂ x + (∑ i, (2 : ZMod n) ^ (e (u i)).2.val) - (∑ i, (2 : ZMod n) ^ (e (v i)).2.val) := by
    simp only [map_sub, map_add, map_sum, map_pow, map_ofNat]
    rw [Finset.sum_congr rfl (fun i _ => he₂ (u i)), Finset.sum_congr rfl (fun i _ => he₂ (v i))]
  rw [h1, h2]

/-- The Gram kernel of a product weight is the product of the local kernels. -/
theorem gram_split {Q m n H h₁ h₂ : ℕ} [NeZero Q] [NeZero m] [NeZero n]
    (π₁ : ZMod Q →+* ZMod m) (π₂ : ZMod Q →+* ZMod n) (e : Fin H ≃ Fin h₁ × Fin h₂)
    (he₁ : ∀ k : Fin H, (2 : ZMod m) ^ k.val = 2 ^ (e k).1.val)
    (he₂ : ∀ k : Fin H, (2 : ZMod n) ^ k.val = 2 ^ (e k).2.val)
    {W : ZMod Q → ℝ} {W₁ : ZMod m → ℝ} {W₂ : ZMod n → ℝ}
    (hW : ∀ z, W z = W₁ (π₁ z) * W₂ (π₂ z)) (j : ℕ) (s : FourCounts) (x : ZMod Q) :
    weightGram W H j s x = weightGram W₁ h₁ j s (π₁ x) * weightGram W₂ h₂ j s (π₂ x) := by
  obtain ⟨a, b, c, d⟩ := s
  have hw : ∀ (a b : ℕ) (z : ZMod Q),
      walk H a b W z = walk h₁ a b W₁ (π₁ z) * walk h₂ a b W₂ (π₂ z) :=
    fun a b z => walk_split π₁ π₂ e he₁ he₂ a b hW z
  unfold weightGram
  dsimp only
  refine walk_split π₁ π₂ e he₁ he₂ a d
    (F₁ := fun y => walk h₁ b c (fun t => walk h₁ (j-a-b) (j-c-d) W₁ (y+t) *
      walk h₁ (j-a-c) (j-b-d) W₁ (y-t)) 0)
    (F₂ := fun y => walk h₂ b c (fun t => walk h₂ (j-a-b) (j-c-d) W₂ (y+t) *
      walk h₂ (j-a-c) (j-b-d) W₂ (y-t)) 0) (fun y => ?_) x
  rw [walk_split π₁ π₂ e he₁ he₂ b c
    (F₁ := fun t => walk h₁ (j-a-b) (j-c-d) W₁ (π₁ y + t) * walk h₁ (j-a-c) (j-b-d) W₁ (π₁ y - t))
    (F₂ := fun t => walk h₂ (j-a-b) (j-c-d) W₂ (π₂ y + t) * walk h₂ (j-a-c) (j-b-d) W₂ (π₂ y - t))
    (fun t => ?_) 0, map_zero, map_zero]
  rw [hw, hw, map_add, map_add, map_sub, map_sub]
  ring

/-- The Chinese remainder bijection on labels. -/
def labelCRT {h₁ h₂ : ℕ} [NeZero h₁] [NeZero h₂] (hc : Nat.Coprime h₁ h₂) :
    Fin (h₁ * h₂) ≃ Fin h₁ × Fin h₂ :=
  Equiv.ofBijective
    (fun k => (⟨k.val % h₁, Nat.mod_lt _ (NeZero.pos h₁)⟩,
      ⟨k.val % h₂, Nat.mod_lt _ (NeZero.pos h₂)⟩)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun k l hkl => ?_, by simp⟩
    simp only [Prod.mk.injEq, Fin.mk.injEq] at hkl
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt
      ((Nat.modEq_and_modEq_iff_modEq_mul hc).1 ⟨hkl.1, hkl.2⟩) k.2 l.2))

/-- The base weight of a product of coprime moduli is the product of the local ones. -/
theorem baseWeight_mul {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m*n)]
    (hmn : Nat.Coprime m n) (z : ZMod (m*n)) :
    baseWeight (m*n) z = baseWeight m (ZMod.castHom (dvd_mul_right m n) (ZMod m) z) *
      baseWeight n (ZMod.castHom (dvd_mul_left n m) (ZMod n) z) := by
  have h1 : ZMod.castHom (dvd_mul_right m n) (ZMod m) z = (z.val : ZMod m) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    rw [map_natCast]
  have h2 : ZMod.castHom (dvd_mul_left n m) (ZMod n) z = (z.val : ZMod n) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    rw [map_natCast]
  have hu : IsUnit z ↔ Nat.Coprime z.val (m*n) := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  unfold baseWeight
  rw [h1, h2, Nat.totient_mul hmn]
  by_cases ha : Nat.Coprime z.val m <;> by_cases hb : Nat.Coprime z.val n
  · rw [ite_eq_left (hu.2 (Nat.Coprime.mul_right ha hb)), ite_eq_left ((ZMod.isUnit_iff_coprime _ _).2 ha),
      ite_eq_left ((ZMod.isUnit_iff_coprime _ _).2 hb)]
    push_cast
    rw [mul_div_mul_comm]
  · rw [ite_eq_right (fun h => hb (Nat.coprime_mul_iff_right.1 (hu.1 h)).2),
      ite_eq_right (fun h => hb ((ZMod.isUnit_iff_coprime _ _).1 h)), mul_zero]
  · rw [ite_eq_right (fun h => ha (Nat.coprime_mul_iff_right.1 (hu.1 h)).1),
      ite_eq_right (fun h => ha ((ZMod.isUnit_iff_coprime _ _).1 h)), zero_mul]
  · rw [ite_eq_right (fun h => ha (Nat.coprime_mul_iff_right.1 (hu.1 h)).1),
      ite_eq_right (fun h => ha ((ZMod.isUnit_iff_coprime _ _).1 h)), zero_mul]

/-- A period of `2` modulo coprime factors gives the product period. -/
theorem two_pow_mul {m n h₁ h₂ : ℕ} (hmn : Nat.Coprime m n)
    (h₁m : (2 : ZMod m) ^ h₁ = 1) (h₂n : (2 : ZMod n) ^ h₂ = 1) :
    (2 : ZMod (m*n)) ^ (h₁ * h₂) = 1 := by
  apply (ZMod.chineseRemainder hmn).injective
  rw [map_pow, map_one, map_ofNat]
  ext
  · rw [Prod.pow_fst, Prod.fst_ofNat, Prod.fst_one, pow_mul, h₁m, one_pow]
  · rw [Prod.pow_snd, Prod.snd_ofNat, Prod.snd_one, mul_comm, pow_mul, h₂n, one_pow]

/-- Two coprime factors of the modulus with coprime periods. -/
theorem localGram_mul {m n h₁ h₂ : ℕ} [NeZero m] [NeZero n] [NeZero (m*n)]
    [NeZero h₁] [NeZero h₂] (hmn : Nat.Coprime m n) (hh : Nat.Coprime h₁ h₂)
    (h₁m : (2 : ZMod m) ^ h₁ = 1) (h₂n : (2 : ZMod n) ^ h₂ = 1)
    (j : ℕ) (s : FourCounts) (r : ℕ) :
    localGram (m*n) (h₁*h₂) j s r = localGram m h₁ j s r * localGram n h₂ j s r := by
  rw [localGram_eq_weightGram, localGram_eq_weightGram, localGram_eq_weightGram,
    gram_split (ZMod.castHom (dvd_mul_right m n) (ZMod m))
      (ZMod.castHom (dvd_mul_left n m) (ZMod n)) (labelCRT hh)
      (fun k => pow_eq_pow_mod k.val h₁m) (fun k => pow_eq_pow_mod k.val h₂n)
      (baseWeight_mul hmn) j s (r : ZMod (m*n)), map_natCast, map_natCast]

theorem two_pow_255 : (2 : ZMod 255) ^ 8 = 1 := by decide
theorem two_pow_7 : (2 : ZMod 7) ^ 3 = 1 := by decide
theorem two_pow_31 : (2 : ZMod 31) ^ 5 = 1 := by decide
theorem two_pow_127 : (2 : ZMod 127) ^ 7 = 1 := by decide

theorem coprime_1 : Nat.Coprime 255 7 := by norm_num
theorem coprime_2 : Nat.Coprime (255*7) 31 := by norm_num
theorem coprime_3 : Nat.Coprime (255*7*31) 127 := by norm_num

theorem two_pow_2 : (2 : ZMod (255*7)) ^ (8*3) = 1 :=
  two_pow_mul coprime_1 two_pow_255 two_pow_7
theorem two_pow_3 : (2 : ZMod (255*7*31)) ^ (8*3*5) = 1 :=
  two_pow_mul coprime_2 two_pow_2 two_pow_31
theorem two_pow_wheel : (2 : ZMod (255*7*31*127)) ^ (8*3*5*7) = 1 :=
  two_pow_mul coprime_3 two_pow_3 two_pow_127

/-- Changing the label period by a multiple of a period of `2`. -/
theorem walk_period {q k h : ℕ} [NeZero q] (hk : 0 < k) (h2 : (2 : ZMod q) ^ h = 1)
    (a b : ℕ) (F : ZMod q → ℝ) (x : ZMod q) :
    walk (k * h) a b F x = walk h a b F x := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hs := walk_split (ZMod.castHom (one_dvd q) (ZMod 1)) (RingHom.id (ZMod q))
    (finProdFinEquiv (m := k) (n := h)).symm (fun _ => Subsingleton.elim _ _)
    (fun u => by rw [finProdFinEquiv_symm_apply]; exact pow_eq_pow_mod u.val h2) a b
    (F := F) (F₁ := fun _ => (1:ℝ)) (F₂ := F) (fun z => (one_mul _).symm) x
  have h1 : walk k a b (fun _ : ZMod 1 => (1:ℝ)) (ZMod.castHom (one_dvd q) (ZMod 1) x) = 1 := by
    unfold walk
    simp only [Fintype.expect_const]
  rw [hs, h1, one_mul, RingHom.id_apply]

theorem gram_period {q k h : ℕ} [NeZero q] (hk : 0 < k) (h2 : (2 : ZMod q) ^ h = 1)
    (W : ZMod q → ℝ) (j : ℕ) (s : FourCounts) (x : ZMod q) :
    weightGram W (k * h) j s x = weightGram W h j s x := by
  obtain ⟨a, b, c, d⟩ := s
  unfold weightGram
  dsimp only
  simp only [walk_period hk h2]

/-- A walk of a weight pulled back along a ring map. -/
theorem walk_pull {Q m : ℕ} [NeZero Q] [NeZero m] (π : ZMod Q →+* ZMod m) (h a b : ℕ)
    {F : ZMod Q → ℝ} {G : ZMod m → ℝ} (hF : ∀ z, F z = G (π z)) (x : ZMod Q) :
    walk h a b F x = walk h a b G (π x) := by
  unfold walk
  simp only [hF, map_sub, map_add, map_sum, map_pow, map_ofNat]

theorem gram_pull {Q m : ℕ} [NeZero Q] [NeZero m] (π : ZMod Q →+* ZMod m)
    {W : ZMod Q → ℝ} {G : ZMod m → ℝ} (hW : ∀ z, W z = G (π z)) (h j : ℕ)
    (s : FourCounts) (x : ZMod Q) :
    weightGram W h j s x = weightGram G h j s (π x) := by
  obtain ⟨a, b, c, d⟩ := s
  unfold weightGram
  dsimp only
  refine walk_pull π h a d (G := fun y => walk h b c (fun t =>
    walk h (j-a-b) (j-c-d) G (y+t) * walk h (j-a-c) (j-b-d) G (y-t)) 0) (fun y => ?_) x
  rw [walk_pull π h b c (G := fun t => walk h (j-a-b) (j-c-d) G (π y + t) *
    walk h (j-a-c) (j-b-d) G (π y - t)) (fun t => ?_) 0, map_zero]
  rw [walk_pull π h _ _ hW, walk_pull π h _ _ hW, map_add, map_sub]

/-- The CRT identity with the period written as `8*3*5*7`. -/
theorem wheel_crt' (r j : ℕ) (s : FourCounts) :
    localGram (255*7*31*127) (8*3*5*7) j s r = jointGram r j s := by
  rw [localGram_mul coprime_3 (by norm_num) two_pow_3 two_pow_127,
    localGram_mul coprime_2 (by norm_num) two_pow_2 two_pow_31,
    localGram_mul coprime_1 (by norm_num) two_pow_255 two_pow_7]
  rfl

/-- If `2^d ≡ 1` modulo `2^k-1` with `2 ≤ k`, then `k ∣ d`. -/
theorem mersenne_dvd {k d : ℕ} (hk : 2 ≤ k) (h : 2 ^ d ≡ 1 [MOD 2 ^ k - 1]) : k ∣ d := by
  have hM : 2 ^ k ≡ 1 [MOD 2 ^ k - 1] :=
    ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).2 dvd_rfl).symm
  have h1 : 2 ^ d ≡ 2 ^ (d % k) [MOD 2 ^ k - 1] := by
    have := (hM.pow (d / k)).mul_right (2 ^ (d % k))
    rwa [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at this
  have h2 : 2 ^ (d % k) = 1 := by
    have hlt : d % k < k := Nat.mod_lt _ (by omega)
    have hk1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h22 : 2 ≤ 2 ^ (k - 1) :=
      le_trans (le_of_eq (pow_one 2).symm) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hle : 2 ^ (d % k) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact Nat.ModEq.eq_of_lt_of_lt (h1.symm.trans h) (by omega) (by omega)
  have h3 : d % k = 0 := Nat.pow_right_injective (le_refl 2) (h2.trans (pow_zero 2).symm)
  exact Nat.dvd_of_mod_eq_zero h3

end WheelCRT

open WheelCRT

/-- The CRT identity: the walk expressions on the full wheel are `jointGram`. -/
theorem wheel_crt (r j : ℕ) (s : FourCounts) :
    localGram (255*7*31*127) 840 j s r = jointGram r j s := by
  rw [show (840 : ℕ) = 8*3*5*7 by norm_num]
  exact wheel_crt' r j s

/-- Any positive multiple of `840` is a valid label period on the wheel. -/
theorem wheel_period {d : ℕ} (hd : 0 < d) (hd' : 840 ∣ d) (r j : ℕ) (s : FourCounts) :
    localGram (255*7*31*127) d j s r = jointGram r j s := by
  obtain ⟨k, rfl⟩ := hd'
  have hk : 0 < k := by omega
  rw [Nat.mul_comm 840 k, show (840 : ℕ) = 8*3*5*7 by norm_num, localGram_eq_weightGram,
    gram_period hk two_pow_wheel, ← localGram_eq_weightGram, wheel_crt']

/-- A full period of `2` modulo a multiple of the wheel is a multiple of `840`. -/
theorem wheel_dvd {Q d : ℕ} (hQ : 255*7*31*127 ∣ Q) (h2 : 2 ^ d ≡ 1 [MOD Q]) : 840 ∣ d := by
  have hB : 2 ^ d ≡ 1 [MOD 255*7*31*127] := Nat.ModEq.of_dvd hQ h2
  have d8 : 8 ∣ d := mersenne_dvd (k := 8) (by norm_num) (Nat.ModEq.of_dvd (by norm_num) hB)
  have d3 : 3 ∣ d := mersenne_dvd (k := 3) (by norm_num) (Nat.ModEq.of_dvd (by norm_num) hB)
  have d5 : 5 ∣ d := mersenne_dvd (k := 5) (by norm_num) (Nat.ModEq.of_dvd (by norm_num) hB)
  have d7 : 7 ∣ d := mersenne_dvd (k := 7) (by norm_num) (Nat.ModEq.of_dvd (by norm_num) hB)
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (8*3*5) 7)
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (8*3) 5)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 8 3) d8 d3) d5) d7

/-- The base weight of the wheel `255*7*31*127`, pulled back to `ZMod Q`. -/
def wheelWeight (Q : ℕ) (z : ZMod Q) : ℝ :=
  baseWeight (255*7*31*127) (ZMod.cast z)

/-- For `B ∣ Q` and a positive label period `d` with `840 ∣ d`, the Gram kernel on `ZMod Q`
of the pulled back wheel weight is `jointGram`. -/
theorem wheel_lift {Q d : ℕ} [NeZero Q] (hQ : 255*7*31*127 ∣ Q) (hd : 0 < d) (hd' : 840 ∣ d)
    (r j : ℕ) (s : FourCounts) :
    weightGram (wheelWeight Q) d j s r = jointGram r j s := by
  rw [gram_pull (ZMod.castHom hQ (ZMod (255*7*31*127))) (W := wheelWeight Q)
    (G := baseWeight (255*7*31*127))
    (fun z => rfl) d j s, map_natCast, ← localGram_eq_weightGram, wheel_period hd hd']

/-- The same for any positive `d` with `2^d ≡ 1 [MOD Q]`. -/
theorem wheel_lift_pow {Q d : ℕ} [NeZero Q] (hQ : 255*7*31*127 ∣ Q) (hd : 0 < d)
    (h2 : 2 ^ d ≡ 1 [MOD Q]) (r j : ℕ) (s : FourCounts) :
    weightGram (wheelWeight Q) d j s r = jointGram r j s :=
  wheel_lift hQ hd (wheel_dvd hQ h2) r j s

/-- The same with the period hypothesis in `ZMod Q`. -/
theorem wheel_lift_zmod {Q d : ℕ} [NeZero Q] (hQ : 255*7*31*127 ∣ Q) (hd : 0 < d)
    (h2 : (2 : ZMod Q) ^ d = 1) (r j : ℕ) (s : FourCounts) :
    weightGram (wheelWeight Q) d j s r = jointGram r j s := by
  refine wheel_lift_pow hQ hd ((ZMod.natCast_eq_natCast_iff _ _ _).1 ?_) r j s
  push_cast
  exact h2

end GBLin.Alias

end

end

/- AliasRawGram -/
section

/-! The second moment of the uncentered symmetrized kernel on the wheel. -/

namespace GBLin.Alias
open Finset
open scoped BigOperators

theorem rawSlot_pair {Q d j i : ℕ} [NeZero Q] [NeZero d] (r : ZMod Q)
    (S T : Finset (Fin i)) :
    (𝔼 x, rawSlot d j i r S x * rawSlot d j i r T x) = localGram Q d j (signCounts S T) r := by
  have hp := signCounts_fst S T
  have hq := signCounts_snd S T
  have ht := signCounts_total S T
  simp only [signCounts] at hp hq ht
  unfold rawSlot
  rw [raw_labels]
  have ha : j-S.card = j-(S ∩ T).card-(S \ T).card := by omega
  have hb : j-(i-S.card) = j-(T \ S).card-(S ∪ T)ᶜ.card := by omega
  have hc : j-T.card = j-(S ∩ T).card-(T \ S).card := by omega
  have hd : j-(i-T.card) = j-(S \ T).card-(S ∪ T)ᶜ.card := by omega
  rw [ha, hb, hc, hd]
  rfl

theorem rawK_sq {d : ℕ} [NeZero d] (hd' : 840 ∣ d) (r j A i : ℕ) :
    (𝔼 x, (rawK d j A i (r : ZMod (255*7*31*127)) x)^2) = rawMoment r j A i := by
  rw [← rawMoment_signs]
  simp only [rawK, sq, sum_mul_sum, expect_sum_comm]
  refine sum_congr rfl fun S _ => sum_congr rfl fun T _ => ?_
  rw [← wheel_period (NeZero.pos d) hd', ← rawSlot_pair, mul_expect]
  refine expect_congr rfl fun x _ => ?_
  ring

end GBLin.Alias

end

/- AliasRawBase -/
section

/-!
Fourier expansion of the normalized unit indicator. The conversion to
a product over the squarefree divisors follows AliasRestrictGram.twist_sum.
The repeated period argument is adapted from AliasTailReduction.odd_sum.
The Ramanujan sum is from GoldbachLiLiuCanonicalPrefix and the period
normalization from GoldbachLiLiuFourier in
Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8.
-/
noncomputable section
namespace GBLin.Alias
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate BigOperators

def slotChar (q a : ℕ) {Q : ℕ} [NeZero Q] (x : ZMod Q) : ℂ :=
  phase ((x.val:ℝ)*((a:ℝ)/q))

private theorem slot_phase {q : ℕ} [NeZero q] (a r : ℕ) :
    phase ((r:ℝ)*((a:ℝ)/q)) = ZMod.stdAddChar ((a : ZMod q) * (r : ZMod q)) := by
  rw [show (a : ZMod q) * (r : ZMod q) = (((a : ℤ) * r : ℤ) : ZMod q) by
    push_cast; rfl, ZMod.stdAddChar_coe]
  unfold phase
  push_cast
  congr 1
  ring

theorem slotChar_std {q Q : ℕ} [NeZero Q] [NeZero q] (h : q ∣ Q) (a : ℕ) (x : ZMod Q) :
    slotChar q a x = ZMod.stdAddChar ((a:ZMod q)*ZMod.castHom h (ZMod q) x) := by
  rw [slotChar,slot_phase]
  have he : ZMod.castHom h (ZMod q) x = (x.val:ZMod q) := by
    simpa only [map_natCast] using congrArg (ZMod.castHom h (ZMod q))
      (ZMod.natCast_zmod_val x).symm
  rw [he]

theorem slotChar_natCast {q Q : ℕ} [NeZero Q] (h : q ∣ Q) (a r : ℕ) :
    slotChar q a (r : ZMod Q) = phase ((r:ℝ)*((a:ℝ)/q)) := by
  let : NeZero q := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne Q) h⟩
  rw [slotChar_std h,map_natCast,slot_phase]

theorem slotChar_add {q Q : ℕ} [NeZero Q] (h : q ∣ Q) (a : ℕ) (x y : ZMod Q) :
    slotChar q a (x+y) = slotChar q a x * slotChar q a y := by
  let : NeZero q := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne Q) h⟩
  rw [slotChar_std h,map_add,mul_add,AddChar.map_add_eq_mul,slotChar_std h,slotChar_std h]

theorem slotChar_sub {q Q : ℕ} [NeZero Q] (h : q ∣ Q) (a : ℕ) (x y : ZMod Q) :
    slotChar q a (x-y) = slotChar q a x * conj (slotChar q a y) := by
  let : NeZero q := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne Q) h⟩
  rw [slotChar_std h,map_sub,mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul,
    AddChar.map_neg_eq_conj,slotChar_std h,slotChar_std h]

theorem slotChar_two {q Q : ℕ} [NeZero Q] (h : q ∣ Q) (a : ℕ) {d : ℕ} (t : Fin d) :
    slotChar q a ((2:ZMod Q)^t.val) = orbitChar d q a t := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat,orbitChar] using slotChar_natCast h a (2^t.val)

theorem slotChar_sum {q Q : ℕ} [NeZero Q] (h : q ∣ Q) (a : ℕ)
    {ι : Type*} (s : Finset ι) (f : ι → ZMod Q) :
    slotChar q a (∑ i ∈ s, f i) = ∏ i ∈ s, slotChar q a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [slotChar,phase]
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,slotChar_add h,ih]

private theorem totient_prod_sqfree {q : ℕ} (hs : Squarefree q) :
    (q.totient:ℂ) = ∏ p ∈ q.primeFactors, ((p:ℂ)-1) := by
  have he := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hs,mul_comm] at he
  rw [Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hs.ne_zero) he, Nat.cast_prod]
  exact prod_congr rfl fun p hp => by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le,
    Nat.cast_one]

private def slotFactor (r p : ℕ) : ℂ :=
  ((-1:ℂ)/((p:ℂ)-1)) * ((if p ∣ r then (p:ℂ) else 0)-1)

private theorem slot_factor {q : ℕ} (hs : Squarefree q) (r : ℕ) :
    ((ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ)) * reducedTwist q r =
      ∏ p ∈ q.primeFactors, slotFactor r p := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hs,
    ← (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hs.ne_zero).mpr hs,
    ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, Int.cast_pow, Int.cast_neg,
    Int.cast_one, ← prod_const, totient_prod_sqfree hs,reducedTwist_squarefree hs]
  simp only [slotFactor,prod_mul_distrib,prod_div_distrib,Int.natAbs_natCast]

theorem baseWeight_fourier {Q : ℕ} [NeZero Q] (hs : Squarefree Q) (x : ZMod Q) :
    (baseWeight Q x:ℂ) = ∑ q ∈ Q.divisors, ∑ a ∈ openNumerators q,
      ((ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ)) * slotChar q a x := by
  have hprod : (∑ q ∈ Q.divisors, ∑ a ∈ openNumerators q,
      ((ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ)) * slotChar q a x) =
      ∏ p ∈ Q.primeFactors, (1 + slotFactor x.val p) := by
    rw [prod_one_add,← Nat.divisors_filter_squarefree_of_squarefree hs,
      Nat.sum_divisors_filter_squarefree hs.ne_zero,Nat.factors_eq]
    refine sum_congr rfl fun t ht => ?_
    have ht' : t ⊆ Q.primeFactors := mem_powerset.mp ht
    have hd : (∏ p ∈ t, p) ∣ Q :=
      (prod_dvd_prod_of_subset t _ (fun p => p) ht').trans (Nat.prod_primeFactors_dvd _)
    rw [Finset.prod_val,Function.id_def,← mul_sum]
    have he (q : ℕ) : ∑ a ∈ openNumerators q, slotChar q a x = reducedTwist q x.val := by
      unfold reducedTwist
      simp only [Int.cast_natCast]
      rfl
    rw [he,slot_factor (hs.squarefree_of_dvd hd),
      Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (ht' hp))]
  rw [hprod, baseWeight]
  have hu : IsUnit x ↔ x.val.Coprime Q := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  have hne (p : ℕ) (hp : p ∈ Q.primeFactors) : (p:ℂ) - 1 ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_one)
  split_ifs with h
  · rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast,
      totient_prod_sqfree hs,show (Q:ℂ) = ∏ p ∈ Q.primeFactors, (p:ℂ) by
        rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs],← prod_div_distrib]
    refine prod_congr rfl fun p hp => ?_
    have hnd : ¬ p ∣ x.val := fun hh => Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,Nat.prime_of_mem_primeFactors hp,hh,Nat.dvd_of_mem_primeFactors hp⟩ (hu.mp h)
    rw [slotFactor,ite_eq_right hnd]
    have hn := hne p hp
    field_simp
    ring
  · obtain ⟨p,hp,hx,hQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp (mt hu.mpr h)
    have hp' : p ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hQ,hs.ne_zero⟩
    rw [Complex.ofReal_zero]
    symm
    refine prod_eq_zero hp' ?_
    rw [slotFactor,ite_eq_left hx,div_mul_cancel₀ _ (hne p hp')]
    ring

theorem norm_orbitChar (d q a : ℕ) (t : Fin d) :
    ‖orbitChar d q a t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem slot_sum_period {q d : ℕ} [NeZero q] [NeZero d]
    (ho : Odd q) (h2 : 2 ^ d ≡ 1 [MOD q]) (a : ℕ) :
    (∑ k ∈ range d, ZMod.stdAddChar ((a:ZMod q)*2^k)) / (d:ℂ) = oddOrbitLimit q a := by
  let h := orderOf (2:ZMod q)
  let F (k : ℕ) := ZMod.stdAddChar ((a : ZMod q)*2^k)
  have he : F h = F 0 := by
    unfold F h
    rw [pow_orderOf_eq_one, pow_zero]
  have hs := sum_range_succ' F h
  rw [sum_range_succ, he] at hs
  rw [AliasPack.odd_eq_period ho (h := h) rfl, ← add_right_cancel hs]
  have hd : h ∣ d := orderOf_dvd_iff_pow_eq_one.mpr (by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ q).mpr h2)
  have rep (m : ℕ) : (∑ k ∈ range (h*m), F k) = (m:ℂ) * ∑ k ∈ range h, F k := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
      rw [add_right_inj]
      refine sum_congr rfl fun k _ => ?_
      unfold F h
      rw [pow_add,pow_mul,pow_orderOf_eq_one,one_pow,one_mul]
  obtain ⟨m,hm⟩ := hd
  have hm' : m ≠ 0 := by
    intro hz
    exact (NeZero.ne d) (by rw [hm,hz,mul_zero])
  change (∑ k ∈ range d, F k) / (d:ℂ) = _
  rw [hm,rep m,Nat.cast_mul,mul_comm (h:ℂ),
    mul_div_mul_left _ _ (show (m:ℂ) ≠ 0 by exact_mod_cast hm')]

theorem orbitChar_mean {q d : ℕ} [NeZero d] (ho : Odd q)
    (h2 : 2 ^ d ≡ 1 [MOD q]) (a : ℕ) :
    (𝔼 t, orbitChar d q a t) = oddOrbitLimit q a := by
  let : NeZero q := ⟨ho.pos.ne'⟩
  have he (t : Fin d) : orbitChar d q a t = ZMod.stdAddChar ((a:ZMod q)*2^t.val) := by
    simpa only [orbitChar,Nat.cast_pow,Nat.cast_ofNat] using slot_phase (q:=q) a (2^t.val)
  simp_rw [expect_eq_sum_div_card,he,card_univ,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k => ZMod.stdAddChar ((a:ZMod q)*2^k))]
  exact slot_sum_period ho h2 a

theorem orbitChar_square {q d : ℕ} [NeZero d] (ho : Odd q)
    (h2 : 2 ^ d ≡ 1 [MOD q]) (a : ℕ) :
    (𝔼 t, (orbitChar d q a t)^2) = oddOrbitLimit q a := by
  let : NeZero q := ⟨ho.pos.ne'⟩
  let F (k : ℕ) := ZMod.stdAddChar ((a:ZMod q)*2^k)
  have he (t : Fin d) : (orbitChar d q a t)^2 = F (t.val+1) := by
    have h : orbitChar d q a t = F t.val := by
      simpa only [orbitChar,F,Nat.cast_pow,Nat.cast_ofNat] using slot_phase (q:=q) a (2^t.val)
    rw [h,sq]
    unfold F
    rw [← AddChar.map_add_eq_mul,← mul_add,← mul_two,pow_succ]
  have hd : (2:ZMod q)^d = 1 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ q).mpr h2
  have hF : F d = F 0 := by unfold F; rw [pow_zero,hd]
  have hs := sum_range_succ' F d
  rw [sum_range_succ,hF] at hs
  simp_rw [expect_eq_sum_div_card,he,card_univ,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k => F (k+1)),← add_right_cancel hs]
  exact slot_sum_period ho h2 a

end GBLin.Alias

end

end

/- AliasRawFourier -/
section

/-! Exact Fourier expansion after averaging the unmarked labels. -/
noncomputable section
namespace GBLin.Alias
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate BigOperators

theorem expect_fin_product {d : ℕ} (n : ℕ) (f : Fin d → ℂ) :
    (𝔼 u : Fin n → Fin d, ∏ k, f (u k)) = (𝔼 t, f t)^n := by
  have he := Fintype.prod_sum (fun (_ : Fin n) => f)
  simp only [prod_const,card_univ,Fintype.card_fin] at he
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,← he,div_pow]
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]

private theorem avg_slot_char {Q q d : ℕ} [NeZero Q] [NeZero d]
    (h : q ∣ Q) (ho : Odd Q) (h2 : 2 ^ d ≡ 1 [MOD Q]) (a n m : ℕ) (r : ZMod Q)
    (z : ℂ) :
    (𝔼 u : Fin n → Fin d, 𝔼 v : Fin m → Fin d,
      z * slotChar q a (r + (∑ k, (2:ZMod Q)^(u k).val) -
        (∑ k, (2:ZMod Q)^(v k).val))) =
      z * slotChar q a r * (oddOrbitLimit q a ^ n * conj (oddOrbitLimit q a) ^ m) := by
  have hh (l : ℕ) :
      (𝔼 u : Fin l → Fin d, ∏ k, orbitChar d q a (u k)) = oddOrbitLimit q a ^ l := by
    rw [expect_fin_product,orbitChar_mean (ho.of_dvd_nat h) (h2.of_dvd h)]
  have hc : (𝔼 v : Fin m → Fin d, conj (∏ k, orbitChar d q a (v k))) =
      conj (oddOrbitLimit q a)^m := by
    rw [← map_pow, ← hh m, expect_eq_sum_div_card,expect_eq_sum_div_card,
      map_div₀,map_sum,map_natCast]
  simp_rw [slotChar_sub h,slotChar_add h,slotChar_sum h,slotChar_two h,← mul_expect]
  rw [hc,← expect_mul,← mul_expect,hh n]
  ring

theorem walk_fourier {Q d : ℕ} [NeZero Q] [NeZero d] (ho : Odd Q) (hs : Squarefree Q)
    (h2 : 2 ^ d ≡ 1 [MOD Q]) (n m : ℕ) (x : ZMod Q) :
    (walk d n m (baseWeight Q) x : ℂ) = ∑ q ∈ Q.divisors, ∑ a ∈ openNumerators q,
      ((ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ)) * slotChar q a x *
        (oddOrbitLimit q a ^ n * conj (oddOrbitLimit q a) ^ m) := by
  simp_rw [walk,Complex.ofReal_expect,baseWeight_fourier hs,expect_sum_comm]
  exact sum_congr rfl fun q hq => sum_congr rfl fun a _ =>
    avg_slot_char (Nat.mem_divisors.mp hq).1 ho h2 a n m x _

theorem aliasD_eq {Q d : ℕ} [NeZero Q] [NeZero d] (ho : Odd Q) (hs : Squarefree Q)
    (h2 : 2 ^ d ≡ 1 [MOD Q]) (j r : ℕ) :
    (aliasD Q d j r : ℂ) = ∑ q ∈ Q.divisors, ∑ a ∈ openNumerators q,
      kernelCoeff q a r * ((‖oddOrbitLimit q a‖ ^ (2*j) : ℝ) : ℂ) := by
  rw [aliasD,walk_fourier ho hs h2]
  refine sum_congr rfl fun q hq => sum_congr rfl fun a _ => ?_
  rw [kernelCoeff,slotChar_natCast (Nat.mem_divisors.mp hq).1,← mul_pow,Complex.mul_conj',
    pow_mul,Complex.ofReal_pow,Complex.ofReal_pow]

theorem rawSlot_fourier {Q d : ℕ} [NeZero Q] [NeZero d] (ho : Odd Q) (hs : Squarefree Q)
    (h2 : 2 ^ d ≡ 1 [MOD Q]) (j i r : ℕ) (S : Finset (Fin i)) (x : Fin i → Fin d) :
    (rawSlot d j i (r:ZMod Q) S x : ℂ) = ∑ q ∈ Q.divisors, ∑ a ∈ openNumerators q,
      kernelCoeff q a r * (oddOrbitLimit q a ^ (j-S.card) *
        conj (oddOrbitLimit q a) ^ (j-(i-S.card)) *
        ∏ k, if k ∈ S then orbitChar d q a (x k) else conj (orbitChar d q a (x k))) := by
  rw [rawSlot,walk_fourier ho hs h2]
  refine sum_congr rfl fun q hq => sum_congr rfl fun a _ => ?_
  have h := (Nat.mem_divisors.mp hq).1
  simp only [slotChar_sub h,slotChar_add h,slotChar_natCast h,slotChar_sum h,slotChar_two h,
    map_prod,kernelCoeff,prod_ite]
  have hu : (univ.filter (fun k => k ∈ S)) = S := by ext; simp
  have hv : (univ.filter (fun k => k ∉ S)) = Sᶜ := by ext; simp
  rw [hu,hv]
  ring

theorem rawK_fourier {Q d : ℕ} [NeZero Q] [NeZero d] (ho : Odd Q) (hs : Squarefree Q)
    (h2 : 2 ^ d ≡ 1 [MOD Q]) (j A i r : ℕ) (x : Fin i → Fin d) :
    (rawK d j A i (r : ZMod Q) x : ℂ) = freqK Q d j A i false r x := by
  simp only [rawK,Complex.ofReal_sum,Complex.ofReal_mul,rawSlot_fourier ho hs h2,
    freqK,symbolK,Bool.false_eq_true,ite_false,sub_zero,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun S _ => mul_left_comm _ _ _

end GBLin.Alias

end

end

/- AliasKernelPoly -/
section

/-!
Subtracting the product of the two means from each cross moment implements
a coordinate projection. The finite differences below are polynomial identities
with independent left means, right means and cross moments.
-/
noncomputable section
namespace GBLin.Alias
open Finset

variable (z z' w w' a b c d : ℂ)

private theorem pair30 :
    pairForm 3 3 0 z z' w w' a b c d =
      z^3 * z'^3 * w^3 * w'^3 := by
  let t : List FourCounts :=
    [(0,0,0,0)]
  have hs : fourCounts 3 0 = t.toFinset := by unfold t; decide +kernel
  have hn : t.Nodup := by unfold t; decide +kernel
  rw [pairForm, hs, List.sum_toFinset _ hn]
  simp only [t, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [countWeight, signWeight, Nat.choose, Nat.factorial]

private theorem pair31 :
    pairForm 3 3 1 z z' w w' a b c d =
      1/4 * z^3 * z'^2 * w^3 * w'^2 * d +
      1/4 * z^3 * z'^2 * w^2 * w'^3 * c +
      1/4 * z^2 * z'^3 * w^3 * w'^2 * b +
      1/4 * z^2 * z'^3 * w^2 * w'^3 * a := by
  let t : List FourCounts :=
    [(0,0,0,1), (0,0,1,0), (0,1,0,0), (1,0,0,0)]
  have hs : fourCounts 3 1 = t.toFinset := by unfold t; decide +kernel
  have hn : t.Nodup := by unfold t; decide +kernel
  rw [pairForm, hs, List.sum_toFinset _ hn]
  simp only [t, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [countWeight, signWeight, Nat.choose, Nat.factorial]
  ring

private theorem pair32 :
    pairForm 3 3 2 z z' w w' a b c d =
      1/25 * z^3 * z' * w^3 * w' * d^2 +
      3/25 * z^3 * z' * w^2 * w'^2 * c * d +
      1/25 * z^3 * z' * w * w'^3 * c^2 +
      3/25 * z^2 * z'^2 * w^3 * w' * b * d +
      9/50 * z^2 * z'^2 * w^2 * w'^2 * b * c +
      1/25 * z * z'^3 * w^3 * w' * b^2 +
      9/50 * z^2 * z'^2 * w^2 * w'^2 * a * d +
      3/25 * z^2 * z'^2 * w * w'^3 * a * c +
      3/25 * z * z'^3 * w^2 * w'^2 * a * b +
      1/25 * z * z'^3 * w * w'^3 * a^2 := by
  let t : List FourCounts :=
    [(0,0,0,2), (0,0,1,1), (0,0,2,0), (0,1,0,1), (0,1,1,0), (0,2,0,0),
    (1,0,0,1), (1,0,1,0), (1,1,0,0), (2,0,0,0)]
  have hs : fourCounts 3 2 = t.toFinset := by unfold t; decide +kernel
  have hn : t.Nodup := by unfold t; decide +kernel
  rw [pairForm, hs, List.sum_toFinset _ hn]
  simp only [t, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [countWeight, signWeight, Nat.choose, Nat.factorial]
  ring

private theorem pair33 :
    pairForm 3 3 3 z z' w w' a b c d =
      1/400 * z^3 * w^3 * d^3 +
      9/400 * z^3 * w^2 * w' * c * d^2 +
      9/400 * z^3 * w * w'^2 * c^2 * d +
      1/400 * z^3 * w'^3 * c^3 +
      9/400 * z^2 * z' * w^3 * b * d^2 +
      27/200 * z^2 * z' * w^2 * w' * b * c * d +
      27/400 * z^2 * z' * w * w'^2 * b * c^2 +
      9/400 * z * z'^2 * w^3 * b^2 * d +
      27/400 * z * z'^2 * w^2 * w' * b^2 * c +
      1/400 * z'^3 * w^3 * b^3 +
      27/400 * z^2 * z' * w^2 * w' * a * d^2 +
      27/200 * z^2 * z' * w * w'^2 * a * c * d +
      9/400 * z^2 * z' * w'^3 * a * c^2 +
      27/200 * z * z'^2 * w^2 * w' * a * b * d +
      27/200 * z * z'^2 * w * w'^2 * a * b * c +
      9/400 * z'^3 * w^2 * w' * a * b^2 +
      27/400 * z * z'^2 * w * w'^2 * a^2 * d +
      9/400 * z * z'^2 * w'^3 * a^2 * c +
      9/400 * z'^3 * w * w'^2 * a^2 * b +
      1/400 * z'^3 * w'^3 * a^3 := by
  let t : List FourCounts :=
    [(0,0,0,3), (0,0,1,2), (0,0,2,1), (0,0,3,0), (0,1,0,2), (0,1,1,1),
    (0,1,2,0), (0,2,0,1), (0,2,1,0), (0,3,0,0), (1,0,0,2), (1,0,1,1),
    (1,0,2,0), (1,1,0,1), (1,1,1,0), (1,2,0,0), (2,0,0,1), (2,0,1,0),
    (2,1,0,0), (3,0,0,0)]
  have hs : fourCounts 3 3 = t.toFinset := by unfold t; decide +kernel
  have hn : t.Nodup := by unfold t; decide +kernel
  rw [pairForm, hs, List.sum_toFinset _ hn]
  simp only [t, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [countWeight, signWeight, Nat.choose, Nat.factorial]
  ring

private theorem pair34 :
    pairForm 3 3 4 z z' w w' a b c d =
      3/100 * z^2 * w^2 * b * c * d^2 +
      3/50 * z^2 * w * w' * b * c^2 * d +
      1/100 * z^2 * w'^2 * b * c^3 +
      3/50 * z * z' * w^2 * b^2 * c * d +
      3/50 * z * z' * w * w' * b^2 * c^2 +
      1/100 * z'^2 * w^2 * b^3 * c +
      1/100 * z^2 * w^2 * a * d^3 +
      3/50 * z^2 * w * w' * a * c * d^2 +
      3/100 * z^2 * w'^2 * a * c^2 * d +
      3/50 * z * z' * w^2 * a * b * d^2 +
      6/25 * z * z' * w * w' * a * b * c * d +
      3/50 * z * z' * w'^2 * a * b * c^2 +
      3/100 * z'^2 * w^2 * a * b^2 * d +
      3/50 * z'^2 * w * w' * a * b^2 * c +
      3/50 * z * z' * w * w' * a^2 * d^2 +
      3/50 * z * z' * w'^2 * a^2 * c * d +
      3/50 * z'^2 * w * w' * a^2 * b * d +
      3/100 * z'^2 * w'^2 * a^2 * b * c +
      1/100 * z'^2 * w'^2 * a^3 * d := by
  let t : List FourCounts :=
    [(0,1,1,2), (0,1,2,1), (0,1,3,0), (0,2,1,1), (0,2,2,0), (0,3,1,0),
    (1,0,0,3), (1,0,1,2), (1,0,2,1), (1,1,0,2), (1,1,1,1), (1,1,2,0),
    (1,2,0,1), (1,2,1,0), (2,0,0,2), (2,0,1,1), (2,1,0,1), (2,1,1,0),
    (3,0,0,1)]
  have hs : fourCounts 3 4 = t.toFinset := by unfold t; decide +kernel
  have hn : t.Nodup := by unfold t; decide +kernel
  rw [pairForm, hs, List.sum_toFinset _ hn]
  simp only [t, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [countWeight, signWeight, Nat.choose, Nat.factorial]
  ring

private theorem pair35 :
    pairForm 3 3 5 z z' w w' a b c d =
      3/40 * z * w * b^2 * c^2 * d +
      1/40 * z * w' * b^2 * c^3 +
      1/40 * z' * w * b^3 * c^2 +
      3/20 * z * w * a * b * c * d^2 +
      3/20 * z * w' * a * b * c^2 * d +
      3/20 * z' * w * a * b^2 * c * d +
      3/40 * z' * w' * a * b^2 * c^2 +
      1/40 * z * w * a^2 * d^3 +
      3/40 * z * w' * a^2 * c * d^2 +
      3/40 * z' * w * a^2 * b * d^2 +
      3/20 * z' * w' * a^2 * b * c * d +
      1/40 * z' * w' * a^3 * d^2 := by
  let t : List FourCounts :=
    [(0,2,2,1), (0,2,3,0), (0,3,2,0), (1,1,1,2), (1,1,2,1), (1,2,1,1),
    (1,2,2,0), (2,0,0,3), (2,0,1,2), (2,1,0,2), (2,1,1,1), (3,0,0,2)]
  have hs : fourCounts 3 5 = t.toFinset := by unfold t; decide +kernel
  have hn : t.Nodup := by unfold t; decide +kernel
  rw [pairForm, hs, List.sum_toFinset _ hn]
  simp only [t, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [countWeight, signWeight, Nat.choose, Nat.factorial]
  ring

private theorem projected30 :
    pairForm 3 3 0 z z' w w' (a-z*w) (b-z*w') (c-z'*w) (d-z'*w') =
      ∑ k ∈ range (0+1), (-1:ℂ)^(0-k) * Nat.choose 0 k *
        pairForm 3 3 k z z' w w' a b c d := by
  norm_num [sum_range_succ, Nat.choose, pair30]

private theorem projected31 :
    pairForm 3 3 1 z z' w w' (a-z*w) (b-z*w') (c-z'*w) (d-z'*w') =
      ∑ k ∈ range (1+1), (-1:ℂ)^(1-k) * Nat.choose 1 k *
        pairForm 3 3 k z z' w w' a b c d := by
  norm_num [sum_range_succ, Nat.choose, pair30, pair31]
  ring

private theorem projected32 :
    pairForm 3 3 2 z z' w w' (a-z*w) (b-z*w') (c-z'*w) (d-z'*w') =
      ∑ k ∈ range (2+1), (-1:ℂ)^(2-k) * Nat.choose 2 k *
        pairForm 3 3 k z z' w w' a b c d := by
  norm_num [sum_range_succ, Nat.choose, pair30, pair31, pair32]
  ring

private theorem projected33 :
    pairForm 3 3 3 z z' w w' (a-z*w) (b-z*w') (c-z'*w) (d-z'*w') =
      ∑ k ∈ range (3+1), (-1:ℂ)^(3-k) * Nat.choose 3 k *
        pairForm 3 3 k z z' w w' a b c d := by
  norm_num [sum_range_succ, Nat.choose, pair30, pair31, pair32, pair33]
  ring

private theorem projected34 :
    pairForm 3 3 4 z z' w w' (a-z*w) (b-z*w') (c-z'*w) (d-z'*w') =
      ∑ k ∈ range (4+1), (-1:ℂ)^(4-k) * Nat.choose 4 k *
        pairForm 3 3 k z z' w w' a b c d := by
  norm_num [sum_range_succ, Nat.choose, pair30, pair31, pair32, pair33, pair34]
  ring

private theorem projected35 :
    pairForm 3 3 5 z z' w w' (a-z*w) (b-z*w') (c-z'*w) (d-z'*w') =
      ∑ k ∈ range (5+1), (-1:ℂ)^(5-k) * Nat.choose 5 k *
        pairForm 3 3 k z z' w w' a b c d := by
  norm_num [sum_range_succ, Nat.choose, pair30, pair31, pair32, pair33, pair34, pair35]
  ring

private theorem pair20 :
    pairForm 2 1 0 z z' w w' a b c d =
      z^2 * z'^2 * w^2 * w'^2 := by
  let t : List FourCounts :=
    [(0,0,0,0)]
  have hs : fourCounts 1 0 = t.toFinset := by unfold t; decide +kernel
  have hn : t.Nodup := by unfold t; decide +kernel
  rw [pairForm, hs, List.sum_toFinset _ hn]
  simp only [t, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [countWeight, signWeight, Nat.choose, Nat.factorial]

private theorem pair21 :
    pairForm 2 1 1 z z' w w' a b c d =
      1/4 * z^2 * z' * w^2 * w' * d +
      1/4 * z^2 * z' * w * w'^2 * c +
      1/4 * z * z'^2 * w^2 * w' * b +
      1/4 * z * z'^2 * w * w'^2 * a := by
  let t : List FourCounts :=
    [(0,0,0,1), (0,0,1,0), (0,1,0,0), (1,0,0,0)]
  have hs : fourCounts 1 1 = t.toFinset := by unfold t; decide +kernel
  have hn : t.Nodup := by unfold t; decide +kernel
  rw [pairForm, hs, List.sum_toFinset _ hn]
  simp only [t, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [countWeight, signWeight, Nat.choose, Nat.factorial]
  ring

private theorem pair22 :
    pairForm 2 1 2 z z' w w' a b c d =
      1/2 * z * z' * w * w' * b * c +
      1/2 * z * z' * w * w' * a * d := by
  let t : List FourCounts :=
    [(0,1,1,0), (1,0,0,1)]
  have hs : fourCounts 1 2 = t.toFinset := by unfold t; decide +kernel
  have hn : t.Nodup := by unfold t; decide +kernel
  rw [pairForm, hs, List.sum_toFinset _ hn]
  simp only [t, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [countWeight, signWeight, Nat.choose, Nat.factorial]
  ring

private theorem projected20 :
    pairForm 2 1 0 z z' w w' (a-z*w) (b-z*w') (c-z'*w) (d-z'*w') =
      ∑ k ∈ range (0+1), (-1:ℂ)^(0-k) * Nat.choose 0 k *
        pairForm 2 1 k z z' w w' a b c d := by
  norm_num [sum_range_succ, Nat.choose, pair20]

private theorem projected21 :
    pairForm 2 1 1 z z' w w' (a-z*w) (b-z*w') (c-z'*w) (d-z'*w') =
      ∑ k ∈ range (1+1), (-1:ℂ)^(1-k) * Nat.choose 1 k *
        pairForm 2 1 k z z' w w' a b c d := by
  norm_num [sum_range_succ, Nat.choose, pair20, pair21]
  ring

private theorem projected22 :
    pairForm 2 1 2 z z' w w' (a-z*w) (b-z*w') (c-z'*w) (d-z'*w') =
      ∑ k ∈ range (2+1), (-1:ℂ)^(2-k) * Nat.choose 2 k *
        pairForm 2 1 k z z' w w' a b c d := by
  norm_num [sum_range_succ, Nat.choose, pair20, pair21, pair22]
  ring

theorem pairForm_project {j A i : ℕ}
    (hc : (j = 3 ∧ A = 3 ∧ i < 6) ∨ (j = 2 ∧ A = 1 ∧ i < 3)) :
    pairForm j A i z z' w w' (a-z*w) (b-z*w') (c-z'*w) (d-z'*w') =
      ∑ k ∈ range (i+1), (-1:ℂ)^(i-k) * Nat.choose i k *
        pairForm j A k z z' w w' a b c d := by
  rcases hc with ⟨rfl,rfl,hi⟩ | ⟨rfl,rfl,hi⟩
  · interval_cases i
    · exact projected30 z z' w w' a b c d
    · exact projected31 z z' w w' a b c d
    · exact projected32 z z' w w' a b c d
    · exact projected33 z z' w w' a b c d
    · exact projected34 z z' w w' a b c d
    · exact projected35 z z' w w' a b c d
  · interval_cases i
    · exact projected20 z z' w w' a b c d
    · exact projected21 z z' w w' a b c d
    · exact projected22 z z' w w' a b c d

end GBLin.Alias

end

end

/- AliasPairGram -/
section

/-! Pairing symmetrized sign kernels by independently averaging each label. -/

noncomputable section
namespace GBLin.Alias
open Finset
open scoped BigOperators ComplexConjugate

private theorem labels_product {i d : ℕ} (g : Fin i → Fin d → ℂ) :
    (𝔼 x : Fin i → Fin d, ∏ k, g k (x k)) = ∏ k, 𝔼 t, g k t := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Nat.cast_pow,
    Finset.prod_div_distrib, Fintype.prod_sum g, Finset.prod_const, Finset.card_univ]

private theorem split_signs {i : ℕ} (s : Finset (Fin i)) (a : ℂ) :
    (∏ k, if k ∈ s then a else (1:ℂ)) = a ^ s.card := by
  rw [Finset.prod_ite_mem_eq, Finset.prod_const]

private theorem labels_pair {i d : ℕ} (S T : Finset (Fin i)) (e f : Fin d → ℂ) :
    (𝔼 x : Fin i → Fin d,
      (∏ k, if k ∈ S then e (x k) else conj (e (x k))) *
      conj (∏ k, if k ∈ T then f (x k) else conj (f (x k)))) =
      (𝔼 t, e t * conj (f t))^(signCounts S T).1 *
      (𝔼 t, e t * f t)^(signCounts S T).2.1 *
      (𝔼 t, conj (e t) * conj (f t))^(signCounts S T).2.2.1 *
      (𝔼 t, conj (e t) * f t)^(signCounts S T).2.2.2 := by
  let g := fun k t => (if k ∈ S then e t else conj (e t)) *
    conj (if k ∈ T then f t else conj (f t))
  calc
    _ = 𝔼 x : Fin i → Fin d, ∏ k, g k (x k) := by
      refine expect_congr rfl fun x _ => ?_
      rw [map_prod, ← Finset.prod_mul_distrib]
    _ = ∏ k, 𝔼 t, g k t := labels_product g
    _ = ∏ k,
        (if k ∈ S ∩ T then (𝔼 t, e t * conj (f t)) else 1) *
        (if k ∈ S \ T then (𝔼 t, e t * f t) else 1) *
        (if k ∈ T \ S then (𝔼 t, conj (e t) * conj (f t)) else 1) *
        (if k ∈ (S ∪ T)ᶜ then (𝔼 t, conj (e t) * f t) else 1) := by
      refine prod_congr rfl fun k _ => ?_
      by_cases hs : k ∈ S <;> by_cases ht : k ∈ T <;> simp [g, hs, ht]
    _ = _ := by simp only [prod_mul_distrib, split_signs, signCounts]

private theorem sign_separate {ι : Type} [Fintype ι] (a b c u v w : ℂ) (f g : ι → ℂ) :
    (𝔼 x, a * (b * c * f x) * conj (u * (v * w * g x))) =
      a * conj u * (b * c * conj v * conj w * (𝔼 x, f x * conj (g x))) := by
  rw [mul_expect, mul_expect]
  refine expect_congr rfl fun x _ => ?_
  simp only [map_mul]
  ring

private theorem pair_signs (j A i : ℕ) (z z' w w' a b c d : ℂ) :
    (∑ S : Finset (Fin i), ∑ T : Finset (Fin i),
      (signWeight A i S.card : ℂ) * signWeight A i T.card *
      (z^(j-S.card) * z'^(j-(i-S.card)) * w^(j-T.card) * w'^(j-(i-T.card)) *
        (a^(signCounts S T).1 * b^(signCounts S T).2.1 * c^(signCounts S T).2.2.1 *
          d^(signCounts S T).2.2.2))) = pairForm j A i z z' w w' a b c d := by
  let F := fun s : FourCounts => z^(j-s.1-s.2.1) * z'^(j-s.2.2.1-s.2.2.2) *
    w^(j-s.1-s.2.2.1) * w'^(j-s.2.1-s.2.2.2) *
    a^s.1 * b^s.2.1 * c^s.2.2.1 * d^s.2.2.2
  have hc := sum_sign_counts A i F
  simp only [Complex.real_smul, Complex.ofReal_mul] at hc
  refine Eq.trans ?_ hc
  refine sum_congr rfl fun S _ => sum_congr rfl fun T _ => ?_
  have h₁ := signCounts_fst S T
  have h₂ := signCounts_snd S T
  have h₃ := signCounts_total S T
  have h₄ : (signCounts S T).2.2.1 + (signCounts S T).2.2.2 = i - S.card := by omega
  have h₅ : (signCounts S T).2.1 + (signCounts S T).2.2.2 = i - T.card := by omega
  simp only [F, Nat.sub_sub, h₁, h₂, h₄, h₅, mul_assoc]

theorem symbolK_pair {d : ℕ} [NeZero d] (j A i : ℕ) (z w : ℂ) (e f : Fin d → ℂ) :
    (𝔼 x, symbolK j A i z e x * conj (symbolK j A i w f x)) =
      pairForm j A i z (conj z) (conj w) w (𝔼 t, e t * conj (f t)) (𝔼 t, e t * f t)
        (𝔼 t, conj (e t) * conj (f t)) (𝔼 t, conj (e t) * f t) := by
  rw [← pair_signs]
  simp only [symbolK, map_sum, sum_mul]
  simp only [mul_sum, expect_sum_comm]
  refine sum_congr rfl fun S _ => sum_congr rfl fun T _ => ?_
  rw [sign_separate, Complex.conj_ofReal, map_pow, map_pow, starRingEnd_self_apply, labels_pair]

private theorem avg_conj {d : ℕ} (f : Fin d → ℂ) :
    (𝔼 t, conj (f t)) = conj (𝔼 t, f t) := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, map_div₀,
    map_sum, map_natCast]

private theorem centered_var {d : ℕ} [NeZero d] (z : ℂ) (e : Fin d → ℂ)
    (hm : (𝔼 t, e t) = z) (hu : ∀ t, ‖e t‖ = 1) :
    (𝔼 t, (e t-z) * conj (e t-z)) = 1-z*conj z := by
  have hpoint (t : Fin d) : e t * conj (e t) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]
  simp only [map_sub, sub_mul, mul_sub, hpoint, expect_sub_distrib,
    expect_const univ_nonempty, ← expect_mul, ← mul_expect, avg_conj, hm]
  ring

private theorem centered_sq {d : ℕ} [NeZero d] (z : ℂ) (e : Fin d → ℂ)
    (hm : (𝔼 t, e t) = z) (hs : (𝔼 t, e t ^ 2) = z) :
    (𝔼 t, (e t-z) * (e t-z)) = z-z^2 := by
  calc
    _ = 𝔼 t, (e t^2 - 2*z * e t + z^2) := by
      refine expect_congr rfl ?_
      intro t _
      ring
    _ = _ := by
      rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, hm, hs,
        expect_const univ_nonempty]
      ring

private theorem pair_diagonal {j A : ℕ} (h : A ≤ j) (i : ℕ) (z : ℂ) :
    pairForm j A i z (conj z) (conj z) z
      (1 - z * conj z) (z-z^2) (conj z-(conj z)^2) (1-z*conj z) =
      contraction z j A i := by
  refine sum_congr rfl ?_
  rintro ⟨a,b,c,d⟩ hs
  obtain ⟨_, h₁, h₂, h₃, h₄⟩ := mem_fourCounts.mp hs
  have he : 2*j-a-d-2*b = (j-a-b)+(j-b-d) := by omega
  have he' : 2*j-a-d-2*c = (j-c-d)+(j-a-c) := by omega
  simp only [crossTerm, he, he', pow_add]
  ring

theorem symbolK_norm {d : ℕ} [NeZero d] {j A : ℕ} (h : A ≤ j) (i : ℕ) (z : ℂ)
    (e : Fin d → ℂ) (hm : (𝔼 t, e t) = z) (hs : (𝔼 t, e t ^ 2) = z)
    (hu : ∀ t, ‖e t‖ = 1) :
    ((𝔼 x, ‖symbolK j A i z (fun t => e t - z) x‖^2 : ℝ):ℂ) = contraction z j A i := by
  have hvar := centered_var z e hm hu
  have hsq := centered_sq z e hm hs
  have hcross : (𝔼 t, conj (e t-z) * conj (e t-z)) = conj z-(conj z)^2 := by
    simp only [← map_mul]
    rw [avg_conj, hsq, map_sub, map_pow]
  have hstar : (𝔼 t, conj (e t-z) * (e t-z)) = 1-z*conj z := by
    simpa only [mul_comm (conj (_ - z))] using hvar
  rw [Complex.ofReal_expect]
  simp only [Complex.sq_norm, ← Complex.mul_conj]
  rw [symbolK_pair, hvar, hsq, hcross, hstar]
  exact pair_diagonal h i z

end GBLin.Alias

end

end

/- AliasKernelProjection -/
section

/-! Projection of a finite superposition of symmetrized symbols. -/
noncomputable section
namespace GBLin.Alias
open Finset
open scoped BigOperators ComplexConjugate

variable {d : ℕ}

private theorem mean_star (f : Fin d → ℂ) {w : ℂ} (hf : (𝔼 t, f t) = w) :
    (𝔼 t, conj (f t)) = conj w := by
  rw [← hf, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, map_div₀,
    map_sum, map_natCast]

private theorem covar [NeZero d] {e f : Fin d → ℂ} {z w : ℂ}
    (he : (𝔼 t, e t) = z) (hf : (𝔼 t, f t) = w) :
    (𝔼 t, (e t-z) * (f t-w)) = (𝔼 t, e t * f t) - z*w := by
  simp only [sub_mul, mul_sub, expect_sub_distrib, expect_const univ_nonempty,
    ← expect_mul, ← mul_expect, he, hf]
  ring

theorem symbolK_centered [NeZero d] {j A i : ℕ}
    (hc : (j = 3 ∧ A = 3 ∧ i < 6) ∨ (j = 2 ∧ A = 1 ∧ i < 3))
    {e f : Fin d → ℂ} {z w : ℂ} (he : (𝔼 t, e t) = z) (hf : (𝔼 t, f t) = w) :
    (𝔼 x, symbolK j A i z (fun t => e t - z) x *
      conj (symbolK j A i w (fun t => f t - w) x)) =
      ∑ k ∈ range (i+1), (-1:ℂ)^(i-k) * Nat.choose i k *
        (𝔼 x, symbolK j A k z e x * conj (symbolK j A k w f x)) := by
  simp only [symbolK_pair, map_sub]
  have he' : (𝔼 t, (fun t => conj (e t)) t) = conj z := mean_star e he
  have hf' : (𝔼 t, (fun t => conj (f t)) t) = conj w := mean_star f hf
  rw [covar he hf', covar he hf, covar he' hf', covar he' hf]
  exact pairForm_project _ _ _ _ _ _ _ _ hc

private theorem norm_pair {ι σ : Type} [Fintype σ] (S : Finset ι) (C : ι → ℂ)
    (F : ι → σ → ℂ) :
    ((𝔼 x, ‖∑ a ∈ S, C a * F a x‖^2 : ℝ) : ℂ) =
      ∑ a ∈ S, ∑ b ∈ S, C a * conj (C b) * (𝔼 x, F a x * conj (F b x)) := by
  rw [Complex.ofReal_expect]
  simp only [Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul_sum, expect_sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [mul_expect]
  refine expect_congr rfl fun x _ => ?_
  rw [map_mul]
  ring

theorem symbols_project [NeZero d] {j A i : ℕ}
    (hc : (j = 3 ∧ A = 3 ∧ i < 6) ∨ (j = 2 ∧ A = 1 ∧ i < 3))
    {ι : Type} (S : Finset ι) (C Z : ι → ℂ) (e : ι → Fin d → ℂ)
    (he : ∀ a ∈ S, (𝔼 t, e a t) = Z a) :
    (𝔼 x, ‖∑ a ∈ S, C a * symbolK j A i (Z a) (fun t => e a t - Z a) x‖^2) =
      ∑ k ∈ range (i+1), (-1:ℝ)^(i-k) * Nat.choose i k *
        (𝔼 x, ‖∑ a ∈ S, C a * symbolK j A k (Z a) (e a) x‖^2) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_natCast, norm_pair, mul_sum]
  rw [sum_comm (s := range (i+1))]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm (s := range (i+1))]
  refine sum_congr rfl fun b hb => ?_
  rw [symbolK_centered hc (he a ha) (he b hb), mul_sum]
  refine sum_congr rfl fun k _ => ?_
  ring

end GBLin.Alias

end

end

/- AliasProjected -/
section

/-!
Exact second moments of the centered frequency kernels at the base modulus.
The period hypothesis suffices for all independent-label averages.
-/
noncomputable section
namespace GBLin.Alias
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators

theorem freqK_project {Q d : ℕ} [NeZero d] (ho : Odd Q) (h2 : 2 ^ d ≡ 1 [MOD Q])
    (r j A i : ℕ) (hc : (j = 3 ∧ A = 3 ∧ i < 6) ∨ (j = 2 ∧ A = 1 ∧ i < 3)) :
    (𝔼 x, ‖freqK Q d j A i true r x‖^2) =
    ∑ k ∈ range (i+1), (-1:ℝ)^(i-k) * Nat.choose i k *
      (𝔼 x, ‖freqK Q d j A k false r x‖^2) := by
  let S : Finset (Σ _ : ℕ, ℕ) := Q.divisors.sigma openNumerators
  have hZ (p : Σ _ : ℕ, ℕ) (hp : p ∈ S) :
      (𝔼 t, orbitChar d p.1 p.2 t) = oddOrbitLimit p.1 p.2 := by
    have hq := Nat.dvd_of_mem_divisors (mem_sigma.mp hp).1
    exact orbitChar_mean (ho.of_dvd_nat hq) (h2.of_dvd hq) _
  simpa only [S, sum_sigma, freqK, Bool.false_eq_true, ite_true, ite_false, sub_zero] using
    symbols_project hc S (fun p => kernelCoeff p.1 p.2 r)
      (fun p => oddOrbitLimit p.1 p.2) (fun p => orbitChar d p.1 p.2) hZ

theorem wheel_sqfree : Squarefree (255*7*31*127 : ℕ) := by
  rw [Nat.squarefree_mul WheelCRT.coprime_3, Nat.squarefree_mul WheelCRT.coprime_2,
    Nat.squarefree_mul WheelCRT.coprime_1]
  simp only [Nat.squarefree_iff_nodup_primeFactorsList (by decide : (255:ℕ) ≠ 0),
    Nat.squarefree_iff_nodup_primeFactorsList (by decide : (7:ℕ) ≠ 0),
    Nat.squarefree_iff_nodup_primeFactorsList (by decide : (31:ℕ) ≠ 0),
    Nat.squarefree_iff_nodup_primeFactorsList (by decide : (127:ℕ) ≠ 0)]
  decide +kernel

theorem base_projected {d : ℕ} [NeZero d] (h2 : 2 ^ d ≡ 1 [MOD 255*7*31*127])
    (r j A i : ℕ) (hc : (j = 3 ∧ A = 3 ∧ i < 6) ∨ (j = 2 ∧ A = 1 ∧ i < 3)) :
    (𝔼 x, ‖freqK (255*7*31*127) d j A i true r x‖^2) = projectedMoment r j A i := by
  have ho : Odd (255*7*31*127 : ℕ) := by norm_num
  rw [freqK_project ho h2 r j A i hc, projectedMoment]
  refine sum_congr rfl fun k _ => ?_
  rw [← rawK_sq (wheel_dvd (dvd_refl _) h2)]
  simp only [← rawK_fourier ho wheel_sqfree h2, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem aliasD_base {d : ℕ} [NeZero d] (h2 : 2 ^ d ≡ 1 [MOD 255*7*31*127]) (r j : ℕ) :
    aliasD (255*7*31*127) d j r = baseMean r j := by
  have hp : 0 ≤ aliasD (255*7*31*127) d j r := by
    unfold aliasD walk
    refine expect_nonneg fun _ _ => expect_nonneg fun _ _ => ?_
    unfold baseWeight
    split <;> positivity
  apply (sq_eq_sq₀ hp (baseMean_nonneg r j)).mp
  rw [← projected_zero r j 0, projectedMoment, sum_range_one,
    ← rawK_sq (wheel_dvd (dvd_refl _) h2)]
  have hz : (default : Finset (Fin 0)) = ∅ := Subsingleton.elim _ _
  have hz' : (∅ : Finset (Fin 0))ᶜ = ∅ := Subsingleton.elim _ _
  simp [rawK, rawSlot, signWeight, aliasD, hz, hz']

end GBLin.Alias

end

end

/- AliasOmitDefs -/
section

/-! The high kernel averages the two choices for omitting a label weight.
The low kernel keeps one weighted label on each side. -/

noncomputable section
namespace GBLin.Alias
open scoped BigOperators

def aliasPos (Q d : ℕ) (a : Fin d) : ZMod Q := 2^a.val

def aliasNeg (Q d : ℕ) (a : Fin d) : ZMod Q := -(aliasPos Q d a)

def aliasHigh {Q d : ℕ} [NeZero Q] (h : Fin d → ℝ) (r : ZMod Q) : ℝ :=
  let e := aliasPos Q d
  let e' := aliasNeg Q d
  (T e (fun _ => 1) (T e h (T e h (T e' h (T e' h (T e' h (baseWeight Q)))))) r +
    T e h (T e h (T e h (T e' (fun _ => 1) (T e' h (T e' h (baseWeight Q)))))) r) /
    2 / (𝔼 a, h a)

def aliasLow {Q d : ℕ} [NeZero Q] (h : Fin d → ℝ) (r : ZMod Q) : ℝ :=
  let e := aliasPos Q d
  let e' := aliasNeg Q d
  T e (fun _ => 1) (T e h (T e' (fun _ => 1) (T e' h (baseWeight Q)))) r

end GBLin.Alias

end

end

/- AliasOmitSigns -/
section

/-! Averaging the signed Fourier kernel against a product of labels.
After taking the expectation, only the number of positive signs matters. -/

noncomputable section
namespace GBLin.Alias.Omit
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators ComplexConjugate

def symPoly (j A i : ℕ) (z w : ℂ) : ℂ :=
  ∑ n ∈ range (i+1), (Nat.choose i n:ℂ) * ((signWeight A i n:ℂ) *
    (z^(j-n) * (conj z)^(j-(i-n)) * (w^n * (conj w)^(i-n))))

def dot {d : ℕ} (e : Fin d → ℂ) (v : Fin d → ℝ) : ℂ := 𝔼 x, e x * (v x:ℂ)

def slot {d : ℕ} (q a : ℕ) (v : Fin d → ℝ) : ℂ := dot (orbitChar d q a) v

private theorem expect_prod {i d : ℕ} (f : Fin i → Fin d → ℂ) :
    (𝔼 x : Fin i → Fin d, ∏ k, f k (x k)) = ∏ k, 𝔼 t, f k t := by
  simp only [Fintype.expect_eq_sum_div_card, prod_div_distrib, prod_const, card_univ,
    Fintype.card_fun, Nat.cast_pow, Fintype.prod_sum]

private theorem dot_conj {d : ℕ} (e : Fin d → ℂ) (v : Fin d → ℝ) :
    dot (fun x => conj (e x)) v = conj (dot e v) := by
  simp only [dot, Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_mul, map_natCast,
    Complex.conj_ofReal]

private theorem marked {i d : ℕ} (S : Finset (Fin i)) (e : Fin d → ℂ) (v : Fin d → ℝ) :
    (𝔼 x : Fin i → Fin d, (∏ k, if k ∈ S then e (x k) else conj (e (x k))) *
      ∏ k, (v (x k):ℂ)) =
    (dot e v)^S.card * (conj (dot e v))^(i-S.card) := by
  let F (k : Fin i) (t : Fin d) := (if k ∈ S then e t else conj (e t)) * (v t:ℂ)
  simp only [← prod_mul_distrib]
  rw [expect_prod F, ← prod_mul_prod_compl S]
  have he₁ : (∏ k ∈ S, 𝔼 t, F k t) = ∏ _ ∈ S, dot e v := by
    refine prod_congr rfl fun k hk => ?_
    simp only [F, ite_eq_left hk, dot]
  have he₂ : (∏ k ∈ Sᶜ, 𝔼 t, F k t) = ∏ _ ∈ Sᶜ, conj (dot e v) := by
    refine prod_congr rfl fun k hk => ?_
    rw [← dot_conj]
    simp only [F, ite_eq_right (mem_compl.mp hk), dot]
  rw [he₁, he₂, prod_const, prod_const, card_compl, Fintype.card_fin]

theorem symbol_avg {d : ℕ} (j A i : ℕ) (z : ℂ) (e : Fin d → ℂ) (v : Fin d → ℝ) :
    (𝔼 x, symbolK j A i z e x * ∏ k, (v (x k):ℂ)) = symPoly j A i z (dot e v) := by
  simp only [symbolK, sum_mul, expect_sum_comm, mul_assoc]
  let F (n : ℕ) := (signWeight A i n:ℂ) *
    (z^(j-n) * (conj z)^(j-(i-n)) * ((dot e v)^n * (conj (dot e v))^(i-n)))
  calc
    _ = ∑ S : Finset (Fin i), F S.card := by
      refine sum_congr rfl fun S _ => ?_
      rw [← mul_expect, ← mul_expect, ← mul_expect, marked S]
      unfold F
      ring
    _ = _ := by
      rw [← powerset_univ, sum_powerset]
      simp only [sum_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl

private theorem center_dot {d : ℕ} (e : Fin d → ℂ) (z : ℂ) {v : Fin d → ℝ}
    (hv : (𝔼 x, v x) = 0) : dot (fun a => e a - z) v = dot e v := by
  simp only [dot, sub_mul, expect_sub_distrib, ← mul_expect, ← Complex.ofReal_expect,
    hv, Complex.ofReal_zero, mul_zero, sub_zero]

def spectral (Q r : ℕ) (F : ℕ → ℕ → ℂ) : ℂ :=
  ∑ q ∈ Q.divisors, ∑ a ∈ openNumerators q, kernelCoeff q a r * F q a

theorem label_eq {d : ℕ} (Q j A i r : ℕ) {v : Fin d → ℝ} (hv : (𝔼 x, v x) = 0) :
    labelPairing Q d j A i r v =
      (spectral Q r (fun q a => symPoly j A i (oddOrbitLimit q a) (slot q a v))).re := by
  have hs : (𝔼 x, freqK Q d j A i true r x * ∏ k, (v (x k):ℂ)) =
      spectral Q r (fun q a => symPoly j A i (oddOrbitLimit q a) (slot q a v)) := by
    simp only [freqK, ite_true, sum_mul, expect_sum_comm, mul_assoc]
    unfold spectral
    refine sum_congr rfl fun q _ => sum_congr rfl fun a _ => ?_
    rw [← mul_expect, symbol_avg, center_dot _ _ hv]
    rfl
  rw [← hs, Complex.re_expect, labelPairing]
  exact expect_congr rfl fun x _ => by rw [← Complex.ofReal_prod, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

end GBLin.Alias.Omit

end

end

/- AliasOmitPoly -/
section

/-! The binomial identities for the two choices of omitted labels. -/

noncomputable section
namespace GBLin.Alias.Omit
open Finset
open scoped ComplexConjugate

def P5 (z H : ℂ) : ℂ := (H^2 * z * (conj H)^3 + H^3 * (conj H)^2 * conj z) / 2

def P2 (z H : ℂ) : ℂ := H * conj H * z * conj z

private theorem radial (z : ℂ) (j : ℕ) :
    ((‖z‖^(2*j) : ℝ):ℂ) = (z*conj z)^j := by
  rw [pow_mul, Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem P5_expand (z w : ℂ) (m t : ℝ) :
    P5 z (m*z+t*w) =
      ((m^5:ℝ):ℂ) * ((‖z‖^(2*3) : ℝ):ℂ) +
      ((5*m^4*t:ℝ):ℂ) * symPoly 3 3 1 z w +
      ((10*m^3*t^2:ℝ):ℂ) * symPoly 3 3 2 z w +
      ((10*m^2*t^3:ℝ):ℂ) * symPoly 3 3 3 z w +
      ((5*m*t^4:ℝ):ℂ) * symPoly 3 3 4 z w +
      ((t^5:ℝ):ℂ) * symPoly 3 3 5 z w := by
  rw [radial]
  norm_num [P5, symPoly, sum_range_succ, signWeight, Nat.choose]
  ring

theorem P2_expand (z w : ℂ) (m t : ℝ) :
    P2 z (m*z+t*w) =
      ((m^2:ℝ):ℂ) * ((‖z‖^(2*2) : ℝ):ℂ) +
      ((2*m*t:ℝ):ℂ) * symPoly 2 1 1 z w +
      ((t^2:ℝ):ℂ) * symPoly 2 1 2 z w := by
  rw [radial]
  norm_num [P2, symPoly, sum_range_succ, signWeight, Nat.choose]
  ring

end GBLin.Alias.Omit

end

end

/- AliasOmitTransfer -/
section

/-! Transfer a string of positive and negative label translations to
multipliers of the Fourier expansion of the unit indicator. -/

noncomputable section
namespace GBLin.Alias.Omit
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators ComplexConjugate

variable {Q d : ℕ} [NeZero Q]

private def Expansion (f : ZMod Q → ℝ) (F : ℕ → ℕ → ℂ) : Prop :=
  ∀ x : ZMod Q, (f x:ℂ) = ∑ q ∈ Q.divisors, ∑ a ∈ openNumerators q,
    ((ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ)) * slotChar q a x * F q a

private theorem base_expansion (hs : Squarefree Q) :
    Expansion (baseWeight Q) (fun _ _ => 1) := by
  intro x
  simp only [baseWeight_fourier hs, mul_one]

variable {f : ZMod Q → ℝ} {F : ℕ → ℕ → ℂ}

private theorem Expansion.pos (hf : Expansion f F) (h : Fin d → ℝ) :
    Expansion (T (aliasPos Q d) h f) (fun q a => slot q a h * F q a) := by
  intro x
  unfold Expansion at hf
  simp only [T, Complex.ofReal_expect, Complex.ofReal_mul, hf, mul_sum, expect_sum_comm]
  refine sum_congr rfl fun q hq => sum_congr rfl fun a _ => ?_
  have hd := (Nat.mem_divisors.mp hq).1
  rw [slot, dot, expect_mul, mul_expect]
  refine expect_congr rfl fun t _ => ?_
  rw [aliasPos, slotChar_add hd, slotChar_two hd]
  ring

private theorem Expansion.neg (hf : Expansion f F) (h : Fin d → ℝ) :
    Expansion (T (aliasNeg Q d) h f) (fun q a => conj (slot q a h) * F q a) := by
  intro x
  unfold Expansion at hf
  simp only [T, Complex.ofReal_expect, Complex.ofReal_mul, hf, mul_sum, expect_sum_comm]
  refine sum_congr rfl fun q hq => sum_congr rfl fun a _ => ?_
  have hd := (Nat.mem_divisors.mp hq).1
  have hc : conj (slot q a h) = 𝔼 t, conj (orbitChar d q a t) * (h t:ℂ) := by
    simp only [slot, dot, Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_mul,
      map_natCast, Complex.conj_ofReal]
  rw [hc, expect_mul, mul_expect]
  refine expect_congr rfl fun t _ => ?_
  rw [aliasNeg, aliasPos, ← sub_eq_add_neg, slotChar_sub hd, slotChar_two hd]
  ring

private theorem Expansion.nat (hf : Expansion f F) (r : ℕ) :
    (f (r:ZMod Q):ℂ) = spectral Q r F := by
  rw [hf, spectral]
  refine sum_congr rfl fun q hq => sum_congr rfl fun a _ => ?_
  rw [slotChar_natCast (Nat.mem_divisors.mp hq).1]
  rfl

variable [NeZero d]

omit [NeZero Q] in
private theorem mean_slot (ho : Odd Q) (h2 : 2 ^ d ≡ 1 [MOD Q])
    {q : ℕ} (hq : q ∣ Q) (a : ℕ) :
    slot q a (fun _ : Fin d => 1) = oddOrbitLimit q a := by
  simp only [slot, dot, Complex.ofReal_one, mul_one]
  exact orbitChar_mean (ho.of_dvd_nat hq) (Nat.ModEq.of_dvd hq h2) a

omit [NeZero Q] in
theorem slot_affine (ho : Odd Q) (h2 : 2 ^ d ≡ 1 [MOD Q])
    {h v : Fin d → ℝ} {m t : ℝ} (hh : ∀ a, h a = m + t * v a)
    {q : ℕ} (hq : q ∣ Q) (a : ℕ) :
    slot q a h = m * oddOrbitLimit q a + t * slot q a v := by
  rw [← orbitChar_mean (ho.of_dvd_nat hq) (Nat.ModEq.of_dvd hq h2) a]
  simp only [slot, dot, mul_expect, ← expect_add_distrib]
  refine expect_congr rfl fun x _ => ?_
  rw [hh]
  push_cast
  ring

theorem high_fourier (ho : Odd Q) (hs : Squarefree Q) (h2 : 2 ^ d ≡ 1 [MOD Q])
    (h : Fin d → ℝ) (r : ℕ) :
    (aliasHigh h (r:ZMod Q):ℂ) =
      spectral Q r (fun q a => P5 (oddOrbitLimit q a) (slot q a h)) / ((𝔼 a, h a : ℝ):ℂ) := by
  have he := base_expansion hs
  have hx := ((((((he.neg h).neg h).neg h).pos h).pos h).pos (fun _ : Fin d => 1)).nat r
  have hy := ((((((he.neg h).neg h).neg (fun _ : Fin d => 1)).pos h).pos h).pos h).nat r
  unfold aliasHigh
  dsimp only
  rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat, hx, hy]
  congr 1
  simp only [spectral, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun q hq => sum_congr rfl fun a _ => ?_
  rw [mean_slot ho h2 (Nat.mem_divisors.mp hq).1, P5]
  ring

theorem low_fourier (ho : Odd Q) (hs : Squarefree Q) (h2 : 2 ^ d ≡ 1 [MOD Q])
    (h : Fin d → ℝ) (r : ℕ) :
    (aliasLow h (r:ZMod Q):ℂ) =
      spectral Q r (fun q a => P2 (oddOrbitLimit q a) (slot q a h)) := by
  have he := base_expansion hs
  have hx := ((((he.neg h).neg (fun _ : Fin d => 1)).pos h).pos (fun _ : Fin d => 1)).nat r
  rw [aliasLow, hx]
  unfold spectral
  refine sum_congr rfl fun q hq => sum_congr rfl fun a _ => ?_
  dsimp only
  rw [mean_slot ho h2 (Nat.mem_divisors.mp hq).1, P2]
  ring

end GBLin.Alias.Omit

end

end

/- AliasOmit -/
section

/-! The two omitted-label kernels in the centered label coordinates. -/

noncomputable section
namespace GBLin.Alias
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix Omit
open scoped BigOperators ComplexConjugate

variable {Q d : ℕ}

private theorem spec_add (Q r : ℕ) (F G : ℕ → ℕ → ℂ) :
    (spectral Q r (fun q a => F q a + G q a)).re =
      (spectral Q r F).re + (spectral Q r G).re := by
  simp only [spectral, mul_add, sum_add_distrib, Complex.add_re]

private theorem spec_scale (Q r : ℕ) (u : ℝ) (F : ℕ → ℕ → ℂ) :
    (spectral Q r (fun q a => (u:ℂ) * F q a)).re = u * (spectral Q r F).re := by
  have he : spectral Q r (fun q a => (u:ℂ) * F q a) = (u:ℂ) * spectral Q r F := by
    simp only [spectral, mul_sum, mul_left_comm _ (u:ℂ)]
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem spec_div (x : ℂ) (m : ℝ) : (x / (m:ℂ)).re = x.re / m := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]

variable [NeZero Q] [NeZero d]

omit [NeZero Q] in
private theorem spec_affine (ho : Odd Q) (h2 : 2^d ≡ 1 [MOD Q])
    {h v : Fin d → ℝ} {m t : ℝ} (hh : ∀ a, h a = m + t * v a)
    (r : ℕ) (P : ℂ → ℂ → ℂ) :
    spectral Q r (fun q a => P (oddOrbitLimit q a) (slot q a h)) =
      spectral Q r (fun q a =>
        P (oddOrbitLimit q a) (m * oddOrbitLimit q a + t * slot q a v)) := by
  unfold spectral
  refine sum_congr rfl fun q hq => sum_congr rfl fun a _ => ?_
  dsimp only
  rw [slot_affine ho h2 hh (Nat.mem_divisors.mp hq).1]

private theorem spec_base (ho : Odd Q) (hs : Squarefree Q) (h2 : 2 ^ d ≡ 1 [MOD Q])
    (j r : ℕ) :
    (spectral Q r (fun q a => ((‖oddOrbitLimit q a‖^(2*j) : ℝ):ℂ))).re =
      aliasD Q d j r := by
  rw [spectral, ← aliasD_eq ho hs h2, Complex.ofReal_re]

theorem aliasHigh_eq (ho : Odd Q) (hs : Squarefree Q) (h2 : 2 ^ d ≡ 1 [MOD Q])
    (h v : Fin d → ℝ) (m t : ℝ) (hm : 0 < m) (hv : (𝔼 a, v a) = 0)
    (hh : ∀ a, h a = m + t * v a) (r : ℕ) :
    aliasHigh h (r:ZMod Q) =
      m^4 * aliasD Q d 3 r + (5*m^4*t/m) * labelPairing Q d 3 3 1 r v +
      (10*m^3*t^2/m) * labelPairing Q d 3 3 2 r v +
      (10*m^2*t^3/m) * labelPairing Q d 3 3 3 r v +
      (5*m*t^4/m) * labelPairing Q d 3 3 4 r v +
      (t^5/m) * labelPairing Q d 3 3 5 r v := by
  have hmean : (𝔼 a, h a) = m := by
    simp only [hh, expect_add_distrib, Fintype.expect_const, ← mul_expect, hv, mul_zero, add_zero]
  have he := congrArg Complex.re (high_fourier ho hs h2 h r)
  rw [Complex.ofReal_re, hmean, spec_div, spec_affine ho h2 hh] at he
  simp only [P5_expand, spec_add, spec_scale, spec_base ho hs h2,
    ← label_eq _ _ _ _ _ hv] at he
  rw [he]
  field_simp

theorem aliasLow_eq (ho : Odd Q) (hs : Squarefree Q) (h2 : 2 ^ d ≡ 1 [MOD Q])
    (h v : Fin d → ℝ) (m t : ℝ) (hv : (𝔼 a, v a) = 0)
    (hh : ∀ a, h a = m + t * v a) (r : ℕ) :
    aliasLow h (r:ZMod Q) =
      m^2 * aliasD Q d 2 r + 2*m*t * labelPairing Q d 2 1 1 r v +
      t^2 * labelPairing Q d 2 1 2 r v := by
  have he := congrArg Complex.re (low_fourier ho hs h2 h r)
  rw [Complex.ofReal_re, spec_affine ho h2 hh] at he
  simpa only [P2_expand, spec_add, spec_scale, spec_base ho hs h2,
    ← label_eq _ _ _ _ _ hv] using he

end GBLin.Alias

end

end

/- AliasPointwise -/
section

/-! Centering the nonnegative extremizer for the threefold translation
average. When the variance vanishes the centered function can be zero. -/

noncomputable section
open Finset
open scoped BigOperators

namespace GBLin.Alias
variable {H : Type*} [Fintype H] [Nonempty H]

private theorem expect_zero_of_nonneg (u : H → ℝ) (hu : ∀ a, 0 ≤ u a)
    (h0 : (𝔼 a, u a) = 0) (a : H) : u a = 0 := by
  rw [Fintype.expect_eq_sum_div_card, div_eq_iff (by positivity), zero_mul] at h0
  exact le_antisymm ((single_le_sum (f := u) (fun i _ => hu i) (mem_univ a)).trans_eq h0) (hu a)

theorem center_unit {u : H → ℝ} (hu : ∀ a, 0 ≤ u a) (hn : (𝔼 a, u a ^ 2) = 1) :
    ∃ t : ℝ, ∃ v : H → ℝ, 0 < (𝔼 a, u a) ∧ 0 ≤ t ∧
      t = Real.sqrt (1 - (𝔼 a, u a)^2) ∧ (𝔼 a, u a)^2 + t^2 = 1 ∧
      (𝔼 a, v a) = 0 ∧ (𝔼 a, v a ^ 2) ≤ 1 ∧
      (∀ a, u a = (𝔼 i, u i) + t * v a) := by
  let m := 𝔼 a, u a
  have hm : 0 < m := by
    have h0 : 0 ≤ m := expect_nonneg (fun i _ => hu i)
    apply lt_of_le_of_ne h0
    intro he
    have huz := expect_zero_of_nonneg u hu he.symm
    simp [huz] at hn
  let f := fun a => u a - m
  have hf : (𝔼 a, f a) = 0 := by
    unfold f
    rw [expect_sub_distrib, Fintype.expect_const]
    exact sub_self _
  have hs : (𝔼 a, f a ^ 2) = 1 - m^2 := by
    have he (a : H) : f a ^ 2 = u a ^ 2 - (2*m)*u a + m^2 := by unfold f; ring
    simp only [he,expect_add_distrib,expect_sub_distrib, ← mul_expect, Fintype.expect_const, hn]
    change 1 - 2*m*m + m^2 = _
    ring
  let t := Real.sqrt (𝔼 a, f a ^ 2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = 𝔼 a, f a ^ 2 := Real.sq_sqrt (expect_nonneg (fun _ _ => sq_nonneg _))
  refine ⟨t, fun a => f a / t, hm, ht, congrArg Real.sqrt hs, ?_, ?_, ?_, ?_⟩
  · rw [ht2, hs, add_sub_cancel]
  · rw [← expect_div, hf, zero_div]
  · simp only [div_pow, ← expect_div, ht2]
    exact div_self_le_one _
  intro a
  by_cases hz : t = 0
  · have he : (𝔼 a, f a ^ 2) = 0 := by rw [← ht2, hz]; norm_num
    have hfa := expect_zero_of_nonneg _ (fun _ => sq_nonneg _) he a
    rw [hz, zero_mul, add_zero]
    exact sub_eq_zero.mp (show f a = 0 by nlinarith)
  rw [mul_div_cancel₀ _ hz]
  exact (add_sub_cancel _ _).symm

private theorem tensor_norm {d : ℕ} (i : ℕ) {v : Fin d → ℝ} (hv : (𝔼 a, v a ^ 2) ≤ 1) :
    (𝔼 x : Fin i → Fin d, (∏ k, v (x k)) ^ 2) ≤ 1 := by
  have he : (𝔼 x : Fin i → Fin d, (∏ k, v (x k)) ^ 2) = (𝔼 a, v a ^ 2) ^ i := by
    have h := Fintype.prod_sum (fun (_ : Fin i) (a : Fin d) => v a ^ 2)
    simp only [prod_const, card_univ, Fintype.card_fin, prod_pow] at h
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow, ← h,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  rw [he]
  exact pow_le_one₀ (expect_nonneg (fun _ _ => sq_nonneg _)) hv

private theorem test_bound {d i : ℕ} {v : Fin d → ℝ} (hv : (𝔼 a, v a ^ 2) ≤ 1)
    (f : (Fin i → Fin d) → ℂ) :
    (𝔼 x, (f x).re * ∏ k, v (x k)) ≤ Real.sqrt (𝔼 x, ‖f x‖ ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  refine (expect_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  refine (mul_le_of_le_one_right (expect_nonneg fun _ _ => sq_nonneg _) (tensor_norm i hv)).trans ?_
  refine expect_le_expect fun x _ => ?_
  exact sq_le_sq.mpr (by rw [abs_norm]; exact Complex.abs_re_le_norm _)

theorem labelPairing_le {Q d j A i r : ℕ} {v : Fin d → ℝ} (hv : (𝔼 a, v a ^ 2) ≤ 1) :
    labelPairing Q d j A i r v ≤
      Real.sqrt (𝔼 x, ‖freqK (255*7*31*127) d j A i true r x‖^2) + labelTail Q d j A i r := by
  let f := freqK Q d j A i true r
  let b := freqK (255*7*31*127) d j A i true r
  refine le_trans ?_ (add_le_add (test_bound hv b) (test_bound hv fun x => f x - b x))
  rw [← expect_add_distrib]
  apply le_of_eq
  refine expect_congr rfl fun x _ => ?_
  rw [Complex.sub_re, ← add_mul, add_sub_cancel]

theorem alias_pointwise {Q d : ℕ} [NeZero Q] [NeZero d] (ho : Odd Q)
    (hs : Squarefree Q) (hB : 255*7*31*127 ∣ Q) (h2 : 2 ^ d ≡ 1 [MOD Q])
    (h : Fin d → ℝ) (hn : ∀ a, 0 ≤ h a) (hu : (𝔼 a, h a^2) = 1)
    (r : ℕ) (hr : r.Coprime Q) :
    let m := 𝔼 a, h a
    let t := Real.sqrt (1-m^2)
    (t/(1+m) ≤ 33/125 → aliasHigh h (r:ZMod Q) ≤ diagonal (aliasD Q d 3 r) (residual Q d r)) ∧
    (33/125 ≤ t/(1+m) → aliasLow h (r:ZMod Q) ≤ diagonal (aliasD Q d 3 r) (residual Q d r)) := by
  obtain ⟨t, v, hm, ht, rfl, he, hv, hv2, hh⟩ := center_unit hn hu
  let m := 𝔼 a, h a
  let t := Real.sqrt (1-m^2)
  let R := residual Q d r
  have hp := h2.of_dvd hB
  have hunit := hr.of_dvd_right hB
  obtain ⟨h3,h2'⟩ := base_mean_bounds hunit
  obtain ⟨hhi,hlo⟩ := base_norm_bounds hunit
  have h0 : highC 0 ≤ aliasD Q d 3 r + R 0 := by
    change highC 0 ≤ aliasD Q d 3 r +
      (aliasD (255*7*31*127) d 3 r - aliasD Q d 3 r)
    rw [add_sub_cancel, aliasD_base hp]
    exact h3
  have h6 : aliasD Q d 2 r ≤ lowC 0 + R 6 - 7/5 * R 0 := by
    change aliasD Q d 2 r ≤ lowC 0 + (aliasD Q d 2 r - aliasD (255*7*31*127) d 2 r +
      7/5 * R 0) - 7/5 * R 0
    rw [aliasD_base hp]
    linarith only [h2']
  have hhigh (i : Fin 6) (hi : i ≠ 0) :
      labelPairing Q d 3 3 i.val r v ≤ highC i + labelTail Q d 3 3 i.val r := by
    refine (labelPairing_le hv2).trans (add_le_add_left ?_ _)
    rw [base_projected hp r 3 3 i.val (.inl ⟨rfl, rfl, i.isLt⟩)]
    exact hhi i hi
  have hlow (i : Fin 3) :
      labelPairing Q d 2 1 i.val r v ≤ lowC i + labelTail Q d 2 1 i.val r := by
    refine (labelPairing_le hv2).trans (add_le_add_left ?_ _)
    rw [base_projected hp r 2 1 i.val (.inr ⟨rfl, rfl, i.isLt⟩)]
    exact hlo i
  constructor
  · intro hc
    rw [aliasHigh_eq ho hs h2 h v m t hm hv hh r]
    exact high_diagonal hm ht he hc R h0
      (hhigh 1 (by decide)) (hhigh 2 (by decide)) (hhigh 3 (by decide))
      (hhigh 4 (by decide)) (hhigh 5 (by decide))
  · intro hc
    rw [aliasLow_eq ho hs h2 h v m t hv hh r]
    exact low_diagonal hm.le ht he hc R h0 h6 (hlow 1) (hlow 2)

end GBLin.Alias

end

end
