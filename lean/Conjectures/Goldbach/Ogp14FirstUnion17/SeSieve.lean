import Conjectures.Goldbach.Ogp14FirstUnion13.Part4Sieve
import Conjectures.Goldbach.Ogp14FirstUnion17.SeSieveBound

-- Adapted from Ogp14FirstUnion13.Part4Sieve.  The fixed prime tail is
-- estimated on the two reduced residue classes modulo six.
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace FirstUnion.Seventeen
open FirstUnion.Small

def sift17 (P : Fin 6 → E.Point) (T : Finset ℤ) (X p : ℕ) : Prop :=
  ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
    ∃ Q : ℤ → Pt p, valid P T p Q ∧
      ∃ U ⊆ T, U.card = 13 ∧
        ∀ l : ℕ, l.Prime → l ≤ cutoff X → ∀ t ∈ U, localGen (Q t) l

private lemma eventual_cost {a c H : ℝ} (hH : 0 < H)
    {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 a)) (ha : a = c * H)
    (hc : c ≤ 1 / 8900) :
    ∀ᶠ X in atTop, f X ≤ H / 8890 := by
  have ht : a < H / 8890 := by
    rw [ha]
    exact (mul_le_mul_of_nonneg_right hc hH.le).trans_lt (by linarith)
  exact (hf.eventually (gt_mem_nhds ht)).mono fun _ h => le_of_lt h

private lemma fixed_layer (P : Fin 6 → E.Point) (hP : coords P) (hi : Independent P)
    (hs : Saturated P) (t : ℤ) (y : ℕ) (H : ℝ) (hH : 0 < H) :
    ∀ᶠ X in atTop, cost P t H 3001 y X ≤ H / 8890 := by
  have ht : Tendsto (cost P t H 3001 y) atTop
      (𝓝 (∑ l ∈ layers 3001 y, (1 - (Artin188.q l 1 : ℝ)) * H)) :=
    tendsto_finsetSum _ (fun l hl => one_limit P hP hi hs t l (mem_filter.mp hl).2 H hH)
  have hu : (∑ l ∈ layers 3001 y, (1 - (Artin188.q l 1 : ℝ))) ≤ 1 / 8900 :=
    (sum_le_sum fun l hl => one_bound l (mem_Ioc.mp (mem_filter.mp hl).1).1).trans
      (thin_series y)
  exact eventual_cost hH ht (by rw [sum_mul]) hu

private lemma all_layers (P : Fin 6 → E.Point) (T : Finset ℤ) (hT : T.card = 17)
    (a b X : ℕ) (H u : ℝ) (h : ∀ t ∈ T, cost P t H a b X ≤ u) :
    mass H X (someMiss P T a b) ≤ 17 * u := by
  refine (union_bound T (fun t p => ∃ l ∈ layers a b, miss P t l p) H X).trans ?_
  calc
    _ ≤ ∑ _ ∈ T, u := sum_le_sum fun t ht =>
      (union_bound (layers a b) (miss P t) H X).trans (h t ht)
    _ = _ := by simp [hT, nsmul_eq_mul]

private lemma total_mass (H : ℝ) (hH : 0 < H) :
    Tendsto (fun X => mass H X (fun _ => True)) atTop (𝓝 H) := by
  have hr : Tendsto (FiniteLevel.ratio (fun _ => True)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 2] with X hX
    have hx : 0 < (FiniteLevel.primesTo X).card :=
      card_pos.mpr ⟨2,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hX⟩,Nat.prime_two⟩⟩
    have hx' : ((FiniteLevel.primesTo X).card : ℝ) ≠ 0 := by positivity
    simp [FiniteLevel.ratio, div_self hx']
  simpa using window_limit _ hr H hH

private lemma invalid_mass (P : Fin 6 → E.Point) (hP : coords P) (hi : Independent P)
    (hs : Saturated P) (T : Finset ℤ) (hT : T.card = 17) (H : ℝ) (hH : 0 < H) :
    ∀ᶠ X in atTop, mass H X (fun p => ¬ passes P T ∅ p) ≤ H / 100000 := by
  have hv : Tendsto (fun X => mass H X (passes P T ∅)) atTop (𝓝 H) := by
    simpa using affine_density P hP hi hs T (card_pos.mp (by omega)) ∅ (by simp)
      (.inr (by simp)) H hH
  have hl := (total_mass H hH).sub hv
  rw [sub_self] at hl
  filter_upwards [hl.eventually (gt_mem_nhds (by positivity : 0 < H / 100000))] with X hX
  refine le_trans ?_ (le_of_lt hX)
  rw [le_sub_iff_add_le]
  simp only [mass, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  by_cases hp : passes P T ∅ p <;> simp [hp]

private lemma transfer (P : Fin 6 → E.Point) (T : Finset ℤ) (H : ℝ) (y X : ℕ) :
    mass H X (fun p => 13 ≤ (T.filter fun t => passes P {t} (primes 3001) p).card) ≤
      mass H X (fun p => ¬ passes P T ∅ p) +
        (mass H X (someMiss P T 3001 y) +
          (mass H X (someMiss P T y (cutoff X)) + mass H X (sift17 P T X))) := by
  let f := fun p => 13 ≤ (T.filter fun t => passes P {t} (primes 3001) p).card
  let a := fun p => passes P T ∅ p
  let b := someMiss P T 3001 y
  have ha := subtract_mass H X f (fun p => ¬ a p) (fun p => f p ∧ a p)
    (fun _ h hn => ⟨h, not_not.mp hn⟩)
  have hb := subtract_mass H X (fun p => f p ∧ a p) b (fun p => (f p ∧ a p) ∧ ¬ b p)
    (fun _ h hn => ⟨h,hn⟩)
  refine ha.trans (add_le_add le_rfl (hb.trans (add_le_add le_rfl (subtract_mass _ _ _ _ _ ?_))))
  rintro p ⟨⟨hf, hp, Q, hv, _⟩, hn⟩ hn'
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨U, hU, hc⟩ := Finset.exists_subset_card_eq hf
  have hUT : U ⊆ T := hU.trans (filter_subset _ _)
  refine ⟨hp, Q, hv, U, hUT, hc, ?_⟩
  intro l hl hcut t ht
  by_contra hm
  have he := level_failure P T p Q hv t (hUT ht) l hm
  by_cases h : l ≤ 3001
  · obtain ⟨hp', Q', hv', hg⟩ := (mem_filter.mp (hU ht)).2
    refine he.2 ⟨hp', Q', hv', ?_⟩
    intro i hi
    rw [mem_singleton.mp hi]
    exact hg l (mem_filter.mpr ⟨mem_Icc.mpr ⟨hl.two_le,h⟩,hl⟩)
  rcases le_or_gt l y with hy|hy
  · exact hn ⟨t,hUT ht,l,mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_not_ge h,hy⟩,hl⟩,he⟩
  · exact hn' ⟨t,hUT ht,l,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hy,hcut⟩,hl⟩,he⟩

theorem sieve_tail (P : Fin 6 → E.Point) (hP : coords P) (hi : Independent P)
    (hs : Saturated P) (T : Finset ℤ) (hT : T.card = 17) (H : ℝ) (hH : 0 < H) :
    ∀ᶠ X : ℕ in atTop,
      mass H X (fun p => 13 ≤ (T.filter fun t => Small.passes P {t} (primes 3001) p).card)
      ≤ 0.00195 * H + mass H X (sift17 P T X) := by
  have hm : ∀ᶠ y : ℕ in atTop, ∀ t ∈ T, ∀ᶠ X in atTop,
      cost P t H y (cutoff X) X ≤ H / 1000000 := by
    rw [eventually_all_finset]
    intro t _
    obtain ⟨C,_,hc⟩ := moving_one P hP hi hs t H
    have hlim : Tendsto (fun y : ℕ => C / (y : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [hc, hlim.eventually (gt_mem_nhds (by positivity : 0 < H / 1000000))]
      with y hy hy'
    exact hy.mono fun _ h => h.trans (le_of_lt hy')
  obtain ⟨y,hu⟩ := hm.exists
  have hu' := (eventually_all_finset T).mpr hu
  have hv : ∀ᶠ X in atTop, ∀ t ∈ T, cost P t H 3001 y X ≤ H / 8890 :=
    (eventually_all_finset T).mpr (fun t _ => fixed_layer P hP hi hs t y H hH)
  filter_upwards [invalid_mass P hP hi hs T hT H hH, hu', hv] with X h₁ h₂ h₃
  have h₄ := all_layers P T hT 3001 y X H _ h₃
  have h₅ := all_layers P T hT y (cutoff X) X H _ h₂
  linarith only [hH, h₁, h₄, h₅, transfer P T H y X]

end FirstUnion.Seventeen
