import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.DualMixed
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.MixedNorm

/-!
# A screened increment on the finite grid

The value at a prime is the full increment of the Selberg denominator.
On its support, the small-prime mask is one. The identities use the
grid and sieve conventions of @zhengjieji, Seven (108bb05fa).
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
-/

open Filter Finset NumberField CMGold Seven
open scoped Classical BigOperators
namespace Twenty
noncomputable section
namespace ConeSelection
open Twenty.WedgeGrid

variable {m T h n d k N : ℕ} {z : O} {ε δ c C γ C₀ : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S) {J A : Finset (Ideal O)} {L E M R I : ℕ}

def dualRise (n : ℕ) (J A : Finset (Ideal O)) (L E : ℕ) (j : Fin 4) : Γ n → ℝ :=
  q.dualLift n (fun x =>
    (if ∀ P ∈ J, x + shiftedPosition z q.b₀ j ∉ P then 1 else 0) *
      selIncrement A L E (A.filter fun P => x + shiftedPosition z q.b₀ j ∈ P))

theorem dualRise_prime (hn : h + 4*d < n) (hc : 0 ≤ c)
    (hp : ∀ P ∈ A ∪ J, Prime P ∧ (P.absNorm:ℝ) < (c*(8*T))^8)
    (hL : 1 ≤ L) (hle : L ≤ E) (j : Fin 4) {x : Γ n} (hx : q.F n j x ≠ 0) :
    q.dualRise n J A L E j x = selG A E - selG A L := by
  obtain ⟨t,ht,he⟩ := exists_ne_zero_of_sum_ne_zero hx
  change (if gridMap n t = x then q.P j t else 0) ≠ 0 at he
  split at he
  · rename_i heq
    have hh : t ∈ q.hits j := mem_filter.mpr ⟨ht,he⟩
    have ha (P) (hP : P ∈ A ∪ J) := q.selPrime_avoids hc (hp P hP).1 (hp P hP).2 j hh
    rw [P,ite_eq_left ht] at he
    have hl := (latticeWeight_ne_zero.mp he).1
    rw [dualRise,← heq,q.dualLift_val (by omega : h + 2*d < n) _ ht hl,
      ite_eq_left (fun P hP => ha P (mem_union_right _ hP)),one_mul]
    refine selIncrement_prime (fun P hP => (hp P (mem_union_left _ hP)).1) hL hle ?_
    exact disjoint_left.mpr fun P hP h => ha P (mem_union_left _ hP) (mem_filter.mp h).2
  · contradiction

theorem dualRise_mask (hn : h + 4*d < n) (j : Fin 4) {x : Γ n}
    (hx : q.dualRise n J A L E j x ≠ 0) : q.selMask n d J j x = 1 := by
  obtain ⟨t,ht,he⟩ := exists_ne_zero_of_sum_ne_zero hx
  change (if gridMap n t = x then
    (if ∀ P ∈ J, t + shiftedPosition z q.b₀ j ∉ P then (1:ℝ) else 0) *
      selIncrement A L E (A.filter fun P => t + shiftedPosition z q.b₀ j ∈ P) else 0) ≠ 0 at he
  obtain ⟨ht,_⟩ := mem_filter.mp ht
  split at he
  · rename_i heq
    have ht' : t ∈ slideCell h (d+d) q.n :=
      slideCell_mem.mpr fun i => by have := coneCell_mem.mp ht i; omega
    rw [← heq,q.selMask_val hn _ _ ht']
    split
    · rfl
    · rename_i hh
      exact (he (by rw [ite_eq_right hh,zero_mul])).elim
  · contradiction

theorem dualRise_mixed (J : Finset (Ideal O)) (L : ℕ) (hn : h + 4*d < n)
    (hE : I ≤ E) (hR : I ≤ R) (j : Fin 4) (x : Γ n) :
    q.dualLift n (dualMixed J (selUpper M E) L E I (shiftedPosition z q.b₀ j)) x =
    q.dualRise n J (selUpper M E) L E j x *
      selWeight (selUpper M R) I (q.selLarge n d (selUpper M R) j x) := by
  unfold dualRise dualLift liftWeights
  rw [sum_mul]
  refine sum_congr rfl fun t ht => ?_
  split
  · rename_i heq
    rw [dualMixed,selMixed,← heq,q.selWeight_upper_cell hE hR hn j (mem_filter.mp ht).1,mul_assoc]
  · rw [zero_mul]

theorem dualRise_selU [NeZero k] {V : Type*} (J : Finset (Ideal O)) (L : ℕ)
    (hn : h + 4*d < n) (j : Fin 4) (D : V → ℕ) (G : WedgeGrid m k N γ C₀) (g : ℤ × ℤ)
    (x : Γ n) (v : G.V) (i : V) (hE : D i ≤ E) (hR : D i ≤ R) :
    q.dualLift n (dualMixed J (selUpper M E) L E (D i) (shiftedPosition z q.b₀ j))
      (x + G.axis (gridMap n) z g v) =
    q.dualRise n J (selUpper M E) L E j (x + G.axis (gridMap n) z g v) *
      q.selU n d (selUpper M R) j D G g x v i :=
  q.dualRise_mixed J L hn hE hR j _

lemma positive_C (hδ : 0 < δ) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, ∀ (_q : FiberShell m z ε δ c C t), 0 < C := by
  filter_upwards [scaleT_log,scaleT_atTop.eventually (gridSide_bounds hδ)] with t hT hh q
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < q.cell.card by
    rw [cell,coneCell_card]
    exact pow_pos hh.1 _)
  have h₀ := hT.1
  have hb := (q.hbal x hx x (by rw [sub_self,ht_zero]; positivity)).2
    (Classical.arbitrary (InfinitePlace K))
  exact hc.trans_le (le_of_mul_le_mul_right (hb.1.trans hb.2) (by positivity))

lemma dualLift_sum_pow [Fintype (Γ n)] (hn : h + 4*d < n) (f : O → ℝ) (a : ℕ) :
    (∑ x, q.dualLift n f x ^ (a+1)) = ∑ x ∈ q.cell.filter (· ∈ q.lattice), f x ^ (a+1) := by
  simp_rw [pow_succ']
  conv_lhs => arg 2; ext x; lhs; unfold dualLift liftWeights
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_ite_eq,ite_eq_left (mem_univ _),
    q.dualLift_val (by omega : h+2*d<n) f (mem_filter.mp hx).1 (mem_filter.mp hx).2]

end ConeSelection

namespace WedgeGrid.Margin
open Twenty.ConeSelection

variable (r : Margin)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem increment_grid (a : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ {m h z ε δ c C S} (q : ConeSelection m z ε δ c C (scaleT t) h S)
      {n : ℕ} [Fintype (Γ n)], h + 4*inner t < n →
      ∀ {M D E : ℕ} {A : Finset (Ideal O)} (j : Fin 4),
      1 ≤ M → (M:ℝ) ≤ t^a → 1 ≤ D → D ≤ E → E ≤ (scaleT t)^3 →
      (∀ P ∈ A, Prime P ∧ (P.absNorm:ℝ) ≤ Real.exp (selLog t)) →
      Disjoint (q.selSmall M) A → Disjoint A q.selFixed →
      (t^101)⁻¹ ≤ primeDensity (q.selSmall M) * (selG A E - selG A D) →
      (∑ x, q.dualRise n (q.selSmall M) A D E j x ^ 2) ≤
        2 * q.selPrice (inner t) (r.drawSize t) r.count * primeDensity (q.selSmall M) *
          (selG A E - selG A D) := by
  filter_upwards [r.increment_cell a] with t hh m h z ε δ c C S q n inst hn M D E A j
    hM hM' hD hde hE hp hdis hfix hmin
  unfold dualRise
  rw [q.dualLift_sum_pow hn _ 1]
  exact hh q (shiftedPosition z q.b₀ j) hM hM' hD hde hE hp hdis hfix hmin

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem mixed_fourth_grid {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ t : ℝ in atTop, ∀ {m h z ε δ S} (q : ConeSelection m z ε δ c C (scaleT t) h S)
      {n : ℕ} [Fintype (Γ n)], h + 4*inner t < n →
      ∀ {D E I : ℕ} {A : Finset (Ideal O)} (J : Finset (Ideal O)) (j : Fin 4),
      1 ≤ D → D ≤ E → 1 ≤ I →
      (∀ P ∈ A, Prime P ∧ (P.absNorm:ℝ) ≤ Real.exp (selLog t)) → Disjoint A q.selFixed →
      (∑ x, q.dualLift n (dualMixed J A D E I (shiftedPosition z q.b₀ j)) x ^ 4) ≤
        q.selPrice (inner t) (r.drawSize t) r.count * t^(2^90:ℕ) := by
  filter_upwards [r.mixed_fourth_cell hc hC] with t hh m h z ε δ S q n inst hn D E I A J j
    hD hde hI hp hfix
  rw [q.dualLift_sum_pow hn _ 3]
  exact hh q J j hD hde hI hp hfix

end WedgeGrid.Margin
end
end Twenty
