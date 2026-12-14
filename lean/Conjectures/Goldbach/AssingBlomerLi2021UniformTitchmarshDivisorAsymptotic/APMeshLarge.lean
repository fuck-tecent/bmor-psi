import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshGridDefs
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshTileWeight

/-! Reduction of a box without medium coordinates to a smooth triple. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace TDAP.Mesh

variable {ι : Type} [Fintype ι]

private theorem large_split (D : ℕ) (l u : ι → ℕ) (w : ι → Option Bool)
    (K : ℕ → ℝ) (P : ι → Prop) [DecidablePred P] :
    total D l u w K =
      ∑ p ∈ rect D (fun i : {i // P i} => l i) (fun i => u i),
        prodWt (fun i => w i.val) p *
          total D (fun i : {i // ¬ P i} => l i) (fun i => u i) (fun i => w i.val)
            (fun t => K ((∏ i, p i) * t)) := by
  simp only [total, mul_sum]
  rw [← sum_product']
  apply sum_equiv (Equiv.piEquivPiSubtypeProd P (fun _ => ℕ))
  · intro p
    simp only [rect, mem_product, Fintype.mem_piFinset]
    constructor
    · intro hp
      exact ⟨fun i => hp i, fun i => hp i⟩
    · rintro ⟨hp, hq⟩ i
      by_cases hi : P i
      · exact hp ⟨i, hi⟩
      · exact hq ⟨i, hi⟩
  · intro p _
    rw [prodWt, ← Fintype.prod_subtype_mul_prod_subtype P (fun i => wt (w i) (p i)),
      ← Fintype.prod_subtype_mul_prod_subtype P p, mul_assoc]
    rfl

private theorem large_peel {n : ℕ} (D : ℕ) (l u : ι → ℕ) (w : ι → Option Bool)
    (hn : Fintype.card ι ≤ n+1) (hw : ∀ i, w i ≠ none) :
    ∃ (κ : Type) (_ : Fintype κ) (l' u' : κ → ℕ) (w' : κ → Option Bool)
      (a b : ℕ) (v : Bool),
      Fintype.card κ ≤ n ∧ (∀ i, w' i ≠ none) ∧ (∏ i, u i) = b * ∏ i, u' i ∧
      ∀ K : ℕ → ℝ, total D l u w K =
        ∑ t ∈ piece D a b, wt (some v) t * total D l' u' w' (fun z => K (t * z)) := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    refine ⟨ι, inferInstance, l, u, w, 0, 1, false, by simp, hw, one_mul _ |>.symm, ?_⟩
    intro K
    have h1 : piece D 0 1 = {1} := by
      ext t
      simp only [piece, mem_filter, mem_Ioc, mem_singleton]
      exact ⟨fun h => by omega, by rintro rfl; simp⟩
    simp [h1, wt]
  | inr h =>
    obtain ⟨i⟩ := h
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hw i)
    refine ⟨{j // j ≠ i}, inferInstance, fun j => l j, fun j => u j,
      fun j => w j, l i, u i, v, ?_, fun j => hw j,
      Fintype.prod_eq_mul_prod_subtype_ne u i, ?_⟩
    · have hh := Fintype.card_subtype_lt (p := fun j => j ≠ i) (x := i) (by simp)
      omega
    intro K
    simp only [total, mul_sum]
    rw [← sum_product']
    apply sum_equiv (Equiv.funSplitAt i ℕ)
    · intro p
      simp only [rect, mem_product, Fintype.mem_piFinset]
      constructor
      · intro hp
        exact ⟨hp i, fun j => hp j⟩
      · rintro ⟨hp, hq⟩ j
        by_cases hj : j = i
        · subst j
          exact hp
        · exact hq ⟨j, hj⟩
    · intro p _
      rw [prodWt, Fintype.prod_eq_mul_prod_subtype_ne (fun j => wt (w j) (p j)) i,
        Fintype.prod_eq_mul_prod_subtype_ne p i, hv, mul_assoc]
      rfl

private theorem large_empty [IsEmpty ι] (D : ℕ) (l u : ι → ℕ) (w : ι → Option Bool)
    (K : ℕ → ℝ) : total D l u w K = K 1 := by
  have hr : rect D l u = {fun _ => 1} := by
    ext p
    rw [mem_singleton, rect, Fintype.mem_piFinset]
    exact iff_of_true (fun i => isEmptyElim i) (funext fun i => isEmptyElim i)
  simp [total, hr, prodWt]

private theorem large_triple {x D F : ℕ} {K : ℕ → ℝ}
    (h : SmoothTriple x D K) (l u : ι → ℕ) (w : ι → Option Bool)
    (hn : Fintype.card ι ≤ 3) (hw : ∀ i, w i ≠ none)
    (hF : 1 ≤ F) (hF' : (F:ℝ) ≤ (x:ℝ) ^ (0.008:ℝ)) (hU : F * (∏ i, u i) ≤ x) :
    |total D l u w (fun t => K (F * t))| ≤ (x:ℝ) / F / L x ^ 5000 := by
  obtain ⟨ι₁, h₁, l₁, u₁, w₁, a, A, r, hn₁, hw₁, hu₁, ht₁⟩ :=
    large_peel (n:=2) D l u w hn hw
  obtain ⟨ι₂, h₂, l₂, u₂, w₂, b, B, s, hn₂, hw₂, hu₂, ht₂⟩ :=
    large_peel (n:=1) D l₁ u₁ w₁ hn₁ hw₁
  obtain ⟨ι₃, h₃, l₃, u₃, w₃, c, C, t, hn₃, _, hu₃, ht₃⟩ :=
    large_peel (n:=0) D l₂ u₂ w₂ hn₂ hw₂
  have : IsEmpty ι₃ := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn₃)
  rw [hu₁, hu₂, hu₃, Fintype.prod_empty, mul_one, ← mul_assoc, ← mul_assoc] at hU
  simp only [ht₁, ht₂, ht₃, large_empty, mul_one, mul_sum, ← mul_assoc]
  exact h F a A b B c C hF hF' hU r s t

private theorem large_count {x : ℕ} (hx : 2 ≤ x) (u : ι → ℕ)
    (hU : (∏ i, u i) ≤ x) (hu : ∀ i, (x:ℝ) ^ (0.251:ℝ) ≤ u i) :
    Fintype.card ι ≤ 3 := by
  by_contra! h
  have hn : (4 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (show 4 ≤ Fintype.card ι from h)
  have hx' : (1:ℝ) < x := by exact_mod_cast (show 1 < x from hx)
  have hh : (x:ℝ) < (x:ℝ) ^ ((0.251:ℝ) * Fintype.card ι) := by
    nth_rw 1 [← Real.rpow_one (x:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt hx' (by linarith)
  refine hh.not_ge ?_
  rw [Real.rpow_mul_natCast (by positivity)]
  calc
    _ = ∏ _i : ι, (x:ℝ) ^ (0.251:ℝ) := by rw [prod_const, card_univ]
    _ ≤ ∏ i, (u i : ℝ) := prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hu i)
    _ ≤ (x:ℝ) := by exact_mod_cast hU

private theorem large_short {x : ℕ} (hx : 1 ≤ x) (u : ι → ℕ)
    (hsize : Fintype.card ι ≤ 8) (hu : ∀ i, (u i : ℝ) ≤ (x:ℝ) ^ (0.001:ℝ)) :
    ((∏ i, u i : ℕ) : ℝ) ≤ (x:ℝ) ^ (0.008:ℝ) := by
  have hx' : (1:ℝ) ≤ x := by exact_mod_cast hx
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ _i : ι, (x:ℝ) ^ (0.001:ℝ) :=
      prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hu i)
    _ ≤ ((x:ℝ) ^ (0.001:ℝ)) ^ 8 := by
      rw [prod_const, card_univ]
      exact pow_le_pow_right₀ (Real.one_le_rpow hx' (by norm_num)) hsize
    _ = _ := by rw [← Real.rpow_mul_natCast (by positivity)]; norm_num

private theorem large_piece {x D l u : ℕ} (hL : 2 ≤ L x)
    (hwt : ∀ (w : Option Bool) {n : ℕ}, 1 ≤ n → n ≤ x → |wt w n| ≤ L x)
    (hu : 1 ≤ u) (hx : u ≤ x) (w : Option Bool)
    (hs : ∀ n ∈ Ioc l u, (u:ℝ) ≤ ratio x * n) :
    ∑ n ∈ piece D l u, |wt w n| / (n:ℝ) ≤ L x ^ 2 := by
  have hL' : 1 ≤ L x := by linarith
  have hL0 := zero_le_one.trans hL'
  have hr : ratio x ≤ L x := by
    have h1 : 1 ≤ L x ^ 350 := one_le_pow₀ hL'
    unfold ratio
    linarith [one_div_le_one_div_of_le zero_lt_one h1]
  have hu' : (0:ℝ) < u := Nat.cast_pos.mpr hu
  have hcard : (piece D l u).card ≤ u := calc
    _ ≤ (Ioc l u).card := card_le_card (filter_subset _ _)
    _ ≤ _ := by rw [Nat.card_Ioc]; omega
  calc
    _ ≤ ∑ _n ∈ piece D l u, L x ^ 2 / u := by
      refine sum_le_sum fun n hn => ?_
      have hn' := (mem_filter.mp hn).1
      obtain ⟨hnl, hnu⟩ := mem_Ioc.mp hn'
      have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
      rw [div_le_div_iff₀ hn0 hu']
      calc
        _ ≤ L x * (L x * n) := mul_le_mul (hwt w (by omega) (hnu.trans hx))
          ((hs n hn').trans (mul_le_mul_of_nonneg_right hr hn0.le)) hu'.le hL0
        _ = _ := by rw [← mul_assoc, sq]
    _ = ((piece D l u).card : ℝ) * (L x ^ 2 / u) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (u:ℝ) * (L x ^ 2 / u) := by gcongr
    _ = _ := mul_div_cancel₀ _ hu'.ne'

private theorem large_cost {x D : ℕ} (hL : 2 ≤ L x)
    (hwt : ∀ (w : Option Bool) {n : ℕ}, 1 ≤ n → n ≤ x → |wt w n| ≤ L x)
    (l u : ι → ℕ) (w : ι → Option Bool) (hsize : Fintype.card ι ≤ 8)
    (hu : ∀ i, 1 ≤ u i) (hx : ∀ i, u i ≤ x)
    (hs : ∀ i, ∀ n ∈ Ioc (l i) (u i), (u i:ℝ) ≤ ratio x * n) :
    (∑ p ∈ rect D l u, |prodWt w p| / ((∏ i, p i : ℕ):ℝ)) ≤ L x ^ 16 := by
  have hL' : 1 ≤ L x := by linarith
  simp only [rect, prodWt, abs_prod, Nat.cast_prod, ← prod_div_distrib]
  rw [← Finset.prod_univ_sum (fun i => piece D (l i) (u i))
    (fun i n => |wt (w i) n| / (n:ℝ))]
  calc
    _ ≤ ∏ _i : ι, L x ^ 2 :=
      prod_le_prod₀ (fun _ _ => by positivity)
        (fun i _ => large_piece hL hwt (hu i) (hx i) (w i) (hs i))
    _ ≤ _ := by
      rw [prod_const, card_univ, ← pow_mul]
      exact pow_le_pow_right₀ hL' (by omega)

private theorem large_mem {D : ℕ} {l u p : ι → ℕ} (hp : p ∈ rect D l u) (i : ι) :
    p i ∈ Ioc (l i) (u i) := (mem_filter.mp (Fintype.mem_piFinset.mp hp i)).1

/-- In the absence of medium coordinates, at most three factors require cancellation.
Every other factor is summed with the reciprocal weight from the smooth estimate. -/
theorem large : ∀ᶠ x : ℕ in atTop, ∀ {D : ℕ} {K : ℕ → ℝ},
    SmoothTriple x D K → ∀ {ι : Type} [Fintype ι] (l u : ι → ℕ)
    (w : ι → Option Bool), Good x l u w → (¬ ∃ i, Medium x (u i)) →
    |total D l u w K| ≤ (x:ℝ) / L x ^ 3800 := by
  filter_upwards [eventually_ge_atTop 2, tendsto_L.eventually (eventually_ge_atTop 2),
    wt_abs_le] with x hx hL hwt
  intro D K h ι _ l u w hg hm
  let P (i : ι) : Prop := (u i : ℝ) ≤ (x:ℝ) ^ (0.251:ℝ)
  let a : {i // P i} → ℕ := fun i => u i
  let b : {i // ¬ P i} → ℕ := fun i => u i
  have hL' : 1 ≤ L x := by linarith
  have hL0 := zero_lt_one.trans_le hL'
  have ha : ∀ i, 1 ≤ a i := fun i => hg.pos i
  have hsize : Fintype.card {i // P i} ≤ 8 := (Fintype.card_subtype_le P).trans hg.size
  have hsmall : ((∏ i, a i : ℕ):ℝ) ≤ (x:ℝ) ^ (0.008:ℝ) := by
    refine large_short (by omega) a hsize ?_
    intro i
    exact le_of_not_ge fun hi => hm ⟨i, hi, i.property⟩
  have hU : (∏ i, a i) * ∏ i, b i ≤ x :=
    (Fintype.prod_subtype_mul_prod_subtype P u).trans_le hg.upper
  have hB : (∏ i, b i) ≤ x :=
    (Nat.le_mul_of_pos_left _ (prod_pos (fun i _ => ha i))).trans hU
  have hcard : Fintype.card {i // ¬ P i} ≤ 3 :=
    large_count hx b hB (fun i => (lt_of_not_ge i.property).le)
  have hw : ∀ i : {i // ¬ P i}, w i ≠ none :=
    fun i hi => i.property (hg.mob i hi)
  have hu : ∀ i, u i ≤ x :=
    fun i => (single_le_prod (fun j _ => hg.pos j) (mem_univ i)).trans hg.upper
  have hc := large_cost (D:=D) hL hwt (fun i => l i.val) a
    (fun i => w i.val) hsize ha (fun i => hu i) (fun i => hg.slim i)
  rw [large_split D l u w K P]
  calc
    _ ≤ ∑ p ∈ rect D (fun i => l i.val) a,
        |prodWt (fun i => w i.val) p| / ((∏ i, p i : ℕ):ℝ) * ((x:ℝ) / L x ^ 5000) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
      have hp' : ∀ i, p i ∈ Ioc (l i.val) (a i) :=
        large_mem hp
      have hpos : 1 ≤ ∏ i, p i := prod_pos fun i _ =>
        lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (hp' i)).1
      have hle : (∏ i, p i) ≤ ∏ i, a i :=
        Finset.prod_le_prod fun i _ => (mem_Ioc.mp (hp' i)).2
      have hinner := large_triple h (fun i => l i.val) b (fun i => w i.val) hcard hw
        hpos ((Nat.cast_le.mpr hle).trans hsmall) ((Nat.mul_le_mul_right _ hle).trans hU)
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left hinner (abs_nonneg _)).trans_eq ?_
      rw [div_mul_eq_mul_div, div_right_comm (x:ℝ), mul_div_assoc]
    _ ≤ L x ^ 16 * ((x:ℝ) / L x ^ 5000) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ (x:ℝ) / L x ^ 3800 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
        mul_comm (L x ^ 16), mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL' (by norm_num)) (by positivity)

end TDAP.Mesh
end
