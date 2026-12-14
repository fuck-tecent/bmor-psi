import Conjectures.Goldbach.Ogp14SecondUnion13.PartJoint

-- Adapted for the second curve from Ogp14FirstUnion13 at 25b08373e.

open Finset Filter Real
open scoped Classical Topology
noncomputable section

namespace SecondUnion
namespace Small

theorem affine_of_full {P : Fin 6 → E.Point}
    (D : Artin.Family (W := W) P) (T : Finset ℤ) (ht : T.Nonempty)
    {S : Finset ℕ} (hp : Cutoff.primes S) (h : Function.Surjective (frames D hp))
    (H : ℝ) (hH : 0 < H) :
    Tendsto (fun X => mass H X (passes P T S)) atTop
      (𝓝 (((∏ l ∈ S, Artin188.q l (residueCount T l) : ℚ) : ℝ) * H)) := by
  rw [← product_of_full D hp T ht h]
  exact window_limit _ (actual_density D hp T ht) H hH

theorem affine_of_linear {P : Fin 6 → E.Point} (hs : Saturated P)
    (D : Artin.Family (W := W) P) (T : Finset ℤ) (ht : T.Nonempty)
    {S : Finset ℕ} (hp : Cutoff.primes S) (h : Function.Surjective (Kummer.lin D hp))
    (H : ℝ) (hH : 0 < H) :
    Tendsto (fun X => mass H X (passes P T S)) atTop
      (𝓝 (((∏ l ∈ S, Artin188.q l (residueCount T l) : ℚ) : ℝ) * H)) :=
  affine_of_full D T ht hp (Kummer.affine_surjective D hp hs h) H hH

lemma single_linear {P : Fin 6 → E.Point} (D : Artin.Family (W := W) P)
    (l : ℕ) (hl : l.Prime) (h : Function.Surjective (D ⟨l,hl⟩).g) :
    Function.Surjective (Kummer.lin D (S := {l}) (by simpa [Cutoff.primes] using hl)) := by
  intro a
  obtain ⟨σ,hσ⟩ := h (a ⟨l,mem_singleton_self _⟩)
  refine ⟨σ,?_⟩
  funext i
  obtain rfl : i = ⟨l,mem_singleton_self _⟩ := Subtype.ext (mem_singleton.mp i.property)
  exact hσ

-- For a single layer only the individual affine image is needed, even above
-- the first bad prime. Joint independence is used only below that prime.
theorem affine_density (P : Fin 6 → E.Point) (_hP : coords P) (_hi : Independent P)
    (hs : Saturated P) (T : Finset ℤ) (ht : T.Nonempty) (S : Finset ℕ)
    (hp : ∀ l ∈ S, Nat.Prime l) (hS : S ⊆ primes 3001 ∨ S.card ≤ 1)
    (H : ℝ) (hH : 0 < H) :
    Tendsto (fun X => mass H X (passes P T S)) atTop
      (𝓝 (((∏ l ∈ S, Artin188.q l (residueCount T l) : ℚ) : ℝ) * H)) := by
  let : (Artin.Rational W).IsElliptic := curve_elliptic
  obtain ⟨D,_,_⟩ := Artin.compatible_family (W := W) P
  refine affine_of_linear hs D T ht hp ?_ H hH
  rcases hS with h|h
  · exact joint D hp h
  rcases S.eq_empty_or_nonempty with rfl|ht'
  · exact two_only D hp (by simp)
  obtain ⟨l,rfl⟩ := Finset.card_eq_one.mp (le_antisymm h (card_pos.mpr ht'))
  have hl := hp l (mem_singleton_self _)
  exact single_linear D l hl (single _)

lemma mono_pass (P : Fin 6 → E.Point) (T : Finset ℤ) (S : Finset ℕ) (p : ℕ)
    (h : passes P T S p) : passes P T ∅ p := by
  obtain ⟨hp,Q,hQ,_⟩ := h
  exact ⟨hp,Q,hQ,by simp⟩

lemma miss_eq (P : Fin 6 → E.Point) (t : ℤ) (l X : ℕ) (H : ℝ) :
    mass H X (miss P t l) = mass H X (passes P {t} ∅) - mass H X (passes P {t} {l}) := by
  rw [eq_sub_iff_add_eq]
  simp only [mass, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  by_cases h : passes P {t} {l} p
  · simp [miss, h, mono_pass _ _ _ _ h]
  · simp [miss, h]

lemma one_limit (P : Fin 6 → E.Point) (hP : coords P) (hi : Independent P)
    (hs : Saturated P) (t : ℤ) (l : ℕ) (hl : l.Prime) (H : ℝ) (hH : 0 < H) :
    Tendsto (fun X => mass H X (miss P t l)) atTop
      (𝓝 ((1 - (Artin188.q l 1 : ℝ)) * H)) := by
  have e := affine_density P hP hi hs {t} (singleton_nonempty _) ∅
    (by simp) (.inr (by simp)) H hH
  have s := affine_density P hP hi hs {t} (singleton_nonempty _) {l}
    (by simpa using hl) (.inr (by simp)) H hH
  simp only [miss_eq, sub_mul]
  simpa [residueCount] using e.sub s

lemma one_bound (l : ℕ) (hl : 3001 < l) :
    1 - (Artin188.q l 1 : ℝ) ≤ 1 / ((l : ℝ) * (l - 1 : ℝ)) := by
  have h : 1 < (l : ℝ) := by exact_mod_cast (show 1 < l by omega)
  have h1 : 0 < (l : ℝ) := by linarith
  have h2 : 0 < (l : ℝ)^2 - 1 := by nlinarith
  have h3 : 0 < (l : ℝ)^2 - l := by nlinarith
  have h4 : 0 < (l : ℝ) - 1 := by linarith
  norm_num [Artin188.q, Artin188.loss, Artin188.A, Artin188.c]
  field_simp
  nlinarith

-- In particular this estimate needs only the individual linear images
-- for primes above 3001, independently of the small levels.
theorem count_of_linear {P : Fin 6 → E.Point} (hs : Saturated P)
    (D : Artin.Family (W := W) P)
    (h : ∀ l : Nat.Primes, 3001 < l.val → Function.Surjective (D l).g) (t : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ l ∈ layers 3001 (cutoff X),
      (((primes X).filter (miss P t l)).card : ℝ) ≤
      C * (1 / ((l : ℝ) * (l - 1 : ℝ)) * (X / log X) + l * √X * (log X)^2) := by
  apply count_from_density
  intro l hlo hl
  refine ⟨_,?_,one_bound l hlo⟩
  have e := affine_of_linear hs D {t} (singleton_nonempty _) (S := ∅)
    (by simp [Cutoff.primes]) (two_only D _ (by simp)) 1 zero_lt_one
  have s := affine_of_linear hs D {t} (singleton_nonempty _) _
    (single_linear D l hl (h ⟨l,hl⟩ hlo)) 1 zero_lt_one
  simp only [miss_eq]
  simpa [residueCount] using e.sub s

-- A sharp degree-one ideal count permits a logarithm squared here.
-- Specialize the expansion and data bounds of Ogp14Artin to one layer.
-- The main coefficient is controlled by the single-point affine image.
theorem count_one (P : Fin 6 → E.Point) (hP : coords P) (hi : Independent P) (hs : Saturated P)
    (t : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ l ∈ layers 3001 (cutoff X),
      (((primes X).filter (miss P t l)).card : ℝ) ≤
      C * (1 / ((l : ℝ) * (l - 1 : ℝ)) * (X / log X) + l * √X * (log X)^2) := by
  apply count_from_density
  intro l hlo hl
  refine ⟨_,?_,one_bound l hlo⟩
  simpa only [mul_one] using one_limit P hP hi hs t l hl 1 zero_lt_one

lemma series (a y : ℕ) (ha : 0 < a) (hy : a ≤ y) :
    (∑ l ∈ layers a y, 1 / ((l : ℝ) * (l - 1 : ℝ))) ≤ 1 / a - 1 / y := by
  induction y, hy using Nat.le_induction with
  | base => simp [layers, Finset.Ioc_eq_empty_of_le (le_refl a)]
  | succ y hy ih =>
    unfold layers at *
    rw [sum_filter, sum_Ioc_succ_top hy, ← sum_filter]
    have h : 0 < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
    have he : 1 / (y : ℝ) - 1 / (↑(y+1 : ℕ) : ℝ) =
        1 / ((↑(y+1 : ℕ) : ℝ) * (↑(y+1 : ℕ) - 1 : ℝ)) := by
      push_cast
      rw [add_sub_cancel_right]
      field_simp
      ring
    have hn : 0 ≤ 1 / ((↑(y+1 : ℕ) : ℝ) * (↑(y+1 : ℕ) - 1 : ℝ)) := by
      push_cast
      rw [add_sub_cancel_right]
      positivity
    split <;> linarith

lemma telescope (y : ℕ) (hy : 3001 ≤ y) :
    (∑ l ∈ layers 3001 y, (1 - (Artin188.q l 1 : ℝ))) ≤ 1 / 3001 - 1 / y := by
  have h := series 3001 y (by decide) hy
  norm_num only [Nat.cast_ofNat] at h
  exact (sum_le_sum fun l hl => one_bound l (mem_Ioc.mp (mem_filter.mp hl).1).1).trans h

lemma series_le (y z : ℕ) (hy : 0 < y) :
    (∑ l ∈ layers y z, 1 / ((l : ℝ) * (l - 1 : ℝ))) ≤ 1 / y := by
  rcases le_total y z with h|h
  · exact (series y z hy h).trans (sub_le_self _ (by positivity))
  · simp [layers, Ioc_eq_empty_of_le h]

lemma sum_layers (y z : ℕ) :
    (∑ l ∈ layers y z, (l : ℝ)) ≤ (z : ℝ)^2 := by
  have hc : (layers y z).card ≤ z := by
    apply (card_filter_le _ _).trans
    rw [Nat.card_Ioc]
    omega
  refine (sum_le_card_nsmul _ _ (z : ℝ) fun l hl =>
      Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hl).1).2).trans ?_
  rw [nsmul_eq_mul, sq]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

lemma cutoff_sum (y X : ℕ) (hX : 1 < (X : ℝ)) :
    (∑ l ∈ layers y (cutoff X), (l : ℝ)) * ((log X)^3 / √X) ≤ 1 / log X := by
  have hx : 0 < (X : ℝ) := by linarith
  have hl := log_pos hX
  have hz : (cutoff X : ℝ) ≤ (X : ℝ)^((1:ℝ)/4) / (log X)^2 := Nat.floor_le (by positivity)
  have hb := (sum_layers y (cutoff X)).trans (pow_le_pow_left₀ (by positivity) hz 2)
  refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (log X)^3 / √X)).trans_eq ?_
  rw [div_pow, ← Real.rpow_mul_natCast hx.le, show (1:ℝ)/4*(↑(2:ℕ):ℝ) = 1/2 by norm_num,
    ← Real.sqrt_eq_rpow]
  field_simp

lemma scale_layer (C x l H u : ℝ) (hx : 1 < x) :
    C * (u * (x / log x) + l * √x * (log x)^2) * (exp H * log x / x) =
    (C * exp H) * (u + l * ((log x)^3 / √x)) := by
  have hp : 0 < x := by linarith
  have hl := log_pos hx
  field_simp
  ring_nf
  simp [Real.sq_sqrt hp.le]

lemma moving_one (P : Fin 6 → E.Point) (hP : coords P) (hi : Independent P)
    (hs : Saturated P) (t : ℤ) (H : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
      cost P t H y (cutoff X) X ≤ C / y := by
  obtain ⟨C,hC,hc⟩ := count_one P hP hi hs t
  refine ⟨2 * (C * exp H), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 3001] with y hy
  have hy' : 0 < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hc, eventually_ge_atTop 2, hlog.eventually (eventually_ge_atTop (y : ℝ))]
    with X hcnt hX hL
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  have hl := log_pos hx
  change (y : ℝ) ≤ log X at hL
  calc
    _ ≤ ∑ l ∈ layers y (cutoff X),
        (C * exp H) * (1 / ((l : ℝ) * (l - 1 : ℝ)) + (l : ℝ) * ((log X)^3 / √X)) := by
      apply sum_le_sum
      intro l hl'
      obtain ⟨hm,hp⟩ := mem_filter.mp hl'
      obtain ⟨ha,hb⟩ := mem_Ioc.mp hm
      have hv := hcnt l (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hy.trans_lt ha,hb⟩,hp⟩)
      rw [← scale_layer C _ _ H _ hx]
      exact (weight_count H X hX _).trans (mul_le_mul_of_nonneg_right hv (by positivity))
    _ ≤ (C * exp H) * (1 / (y : ℝ) + 1 / (y : ℝ)) := by
      rw [← mul_sum, sum_add_distrib, ← sum_mul]
      refine mul_le_mul_of_nonneg_left (add_le_add (series_le _ _ (by omega)) ?_) (by positivity)
      exact (cutoff_sum y X hx).trans (one_div_le_one_div_of_le hy' hL)
    _ = _ := by ring

lemma fixed_sum {a b c H : ℝ} (hb : 0 < b) (hh : 0 < H)
    {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 a)) (ha : a = c * H)
    (hc : c ≤ 1 / 3001 - 1 / b) :
    ∀ᶠ X in atTop, f X ≤ H / 3001 := by
  have h := mul_le_mul_of_nonneg_right hc hh.le
  have ht : a < H / 3001 := by
    rw [ha]
    refine h.trans_lt ?_
    rw [sub_mul, div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, one_mul]
    exact sub_lt_self _ (div_pos hh hb)
  exact (hf.eventually (gt_mem_nhds ht)).mono fun _ h => le_of_lt h

lemma fixed_one (P : Fin 6 → E.Point) (hP : coords P) (hi : Independent P)
    (hs : Saturated P) (t : ℤ) (y : ℕ) (hy : 3001 ≤ y) (H : ℝ) (hH : 0 < H) :
    ∀ᶠ X in atTop, cost P t H 3001 y X ≤ H / 3001 := by
  have ht : Tendsto (cost P t H 3001 y) atTop
      (𝓝 (∑ l ∈ layers 3001 y, (1 - (Artin188.q l 1 : ℝ)) * H)) :=
    tendsto_finsetSum _ (fun l hl => one_limit P hP hi hs t l (mem_filter.mp hl).2 H hH)
  have hy' : 0 < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
  exact fixed_sum hy' hH ht (by rw [sum_mul]) (telescope y hy)

lemma level_failure (P : Fin 6 → E.Point) (T : Finset ℤ) (p : ℕ) [Fact p.Prime]
    (Q : ℤ → Pt p) (hv : valid P T p Q) (t : ℤ) (ht : t ∈ T)
    (l : ℕ) (hm : ¬ localGen (Q t) l) : miss P t l p := by
  have hv' : valid P {t} p Q := ⟨hv.1, by simpa using hv.2 t ht⟩
  refine ⟨⟨Fact.out,Q,hv',by simp⟩,?_⟩
  rintro ⟨hp,Q',hv'',hl⟩
  have he : Q t = Q' t := by
    have h₁ := (FiniteLevel.reduces_iff (W := W) _ _).mp (hv.2 t ht)
    have h₂ := (FiniteLevel.reduces_iff (W := W) _ _).mp (hv''.2 t (mem_singleton_self _))
    exact h₁.2.trans h₂.2.symm
  exact hm (he.symm ▸ hl l (mem_singleton_self _) t (mem_singleton_self _))

lemma union_bound {ι : Type} (s : Finset ι) (f : ι → ℕ → Prop) (H : ℝ) (X : ℕ) :
    mass H X (fun p => ∃ i ∈ s, f i p) ≤ ∑ i ∈ s, mass H X (f i) := by
  simp only [mass, sum_filter]
  rw [sum_comm (s := s)]
  refine sum_le_sum fun p hp => ?_
  have hn (i : ι) (_ : i ∈ s) : 0 ≤ if f i p then w p else 0 := by
    split
    · exact wpos hp
    · exact le_rfl
  split
  · rename_i h
    obtain ⟨i,hi,hf⟩ := h
    simpa [hf] using single_le_sum hn hi
  · exact sum_nonneg hn

def someMiss (P : Fin 6 → E.Point) (T : Finset ℤ) (a b : ℕ) (p : ℕ) : Prop :=
  ∃ t ∈ T, ∃ l ∈ layers a b, miss P t l p

lemma combined (P : Fin 6 → E.Point) (T : Finset ℤ) (hT : T.card = 13)
    (a b X : ℕ) (H u : ℝ) (h : ∀ t ∈ T, cost P t H a b X ≤ u) :
    mass H X (someMiss P T a b) ≤ 13 * u := by
  refine (union_bound T (fun t p => ∃ l ∈ layers a b, miss P t l p) H X).trans ?_
  calc
    _ ≤ ∑ _ ∈ T, u := sum_le_sum fun t ht =>
      (union_bound (layers a b) (miss P t) H X).trans (h t ht)
    _ = _ := by simp [hT, nsmul_eq_mul]

lemma sift_mass (P : Fin 6 → E.Point) (T : Finset ℤ) (H : ℝ) (y X : ℕ) :
    mass H X (passes P T (primes 3001)) ≤
    mass H X (someMiss P T 3001 y) + mass H X (someMiss P T y (cutoff X)) +
      mass H X (sift P T X) := by
  let f := passes P T (primes 3001)
  let b := someMiss P T 3001 y
  have h := subtract_mass H X f b (fun p => f p ∧ ¬ b p) (fun _ h hn => ⟨h,hn⟩)
  rw [add_assoc]
  refine h.trans (add_le_add le_rfl (subtract_mass _ _ _ _ _ ?_))
  rintro p ⟨⟨hp,Q,hv,hf⟩,hn⟩ hn'
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨hp,Q,hv,?_⟩
  intro l hl hcut t ht
  by_cases hs : l ≤ 3001
  · exact hf l (mem_filter.mpr ⟨mem_Icc.mpr ⟨hl.two_le,hs⟩,hl⟩) t ht
  by_contra hm
  have hb := level_failure P T p Q hv t ht l hm
  rcases le_or_gt l y with h|h
  · exact hn ⟨t,ht,l,mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_not_ge hs,h⟩,hl⟩,hb⟩
  · exact hn' ⟨t,ht,l,mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,hcut⟩,hl⟩,hb⟩

end Small
open SecondUnion.Small

theorem sieve_bound (P : Fin 6 → E.Point) (hP : coords P) (hi : Independent P)
    (hs : Saturated P) (T : Finset ℤ) (hT : T.card = 13) (H : ℝ) (hH : 0 < H) :
    ∀ᶠ X : ℕ in atTop, ((model T : ℝ) - 1/1000) * H ≤ mass H X (sift P T X) := by
  have ht : T.Nonempty := card_pos.mp (by omega)
  have hd := affine_density P hP hi hs T ht (primes 3001)
    (fun _ h => (mem_filter.mp h).2) (.inl (Subset.refl _)) H hH
  have hd' : ∀ᶠ X in atTop,
      ((model T : ℝ) + 13/3001) * H - H/2000 ≤ mass H X (passes P T (primes 3001)) := by
    apply (hd.eventually (lt_mem_nhds ?_)).mono
    · exact fun _ h => le_of_lt h
    unfold model primes
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat, sub_add_cancel]
    linarith
  have hm : ∀ᶠ y : ℕ in atTop, ∀ t ∈ T, ∀ᶠ X in atTop,
      cost P t H y (cutoff X) X ≤ H / 26000 := by
    rw [eventually_all_finset]
    intro t _
    obtain ⟨C,_,hc⟩ := moving_one P hP hi hs t H
    have hlim : Tendsto (fun y : ℕ => C / (y : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [hc, hlim.eventually (gt_mem_nhds (by positivity : 0 < H / 26000))]
      with y hy hy'
    exact hy.mono fun _ h => h.trans (le_of_lt hy')
  obtain ⟨y,hy,hu⟩ := ((eventually_ge_atTop 3001).and hm).exists
  have hu' := (eventually_all_finset T).mpr hu
  have hv : ∀ᶠ X in atTop, ∀ t ∈ T, cost P t H 3001 y X ≤ H / 3001 :=
    (eventually_all_finset T).mpr (fun t _ => fixed_one P hP hi hs t y hy H hH)
  filter_upwards [hd', hu', hv] with X h₁ h₂ h₃
  have h₄ := combined P T hT 3001 y X H _ h₃
  have h₅ := combined P T hT y (cutoff X) X H _ h₂
  linarith only [h₁, h₄, h₅, sift_mass P T H y X]

end SecondUnion
