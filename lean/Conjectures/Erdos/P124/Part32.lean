import Conjectures.Erdos.P124.Part31
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section EPGDenseTags
open Finset
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L u v : ℕ} {τ x y ε : ℝ}

def epgTagSize (B : Finset ℕ) (c : epgCoeff) := 10*(B.sum id + ∑ j, c j) + 1

abbrev epgTags (B : Finset ℕ) (c : epgCoeff) :=
  (B → ZMod (epgTagSize B c)) × (B → Fin 12 → ZMod (epgTagSize B c)) × ZMod (epgTagSize B c)

noncomputable def epgTag (B : Finset ℕ) (c : epgCoeff) (u v : ℕ) (x : Fin 12 → ℝ) :
    epgTags B c :=
  (fun i => (epgStart c u i x : ZMod _),
   fun i j => (epgTemplate B u v x i j : ZMod _), (⌊(2:ℝ)^v*epgScalar c x⌋ : ZMod _))

lemma epg_zmod_eq {x y : ℤ} (h : (x:ZMod n) = y) (hd : |(x:ℝ) - y| < n) :
    x = y := by
  by_contra hn
  have hh : |x-y| < (n:ℤ) := by exact_mod_cast hd
  have hz : (n:ℤ) ∣ x-y :=
    Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff y x n).mp h.symm)
  exact hh.not_ge (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hn)) (by
    rcases abs_choice (x-y) with H|H
    · rwa [H]
    · rwa [H,dvd_neg]))

lemma epg_tag_size (i : B) (c : epgCoeff) :
    10*((i.val:ℝ) + epgSize c) < epgTagSize B c := by
  have h : i.val ≤ B.sum id := single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) i.property
  unfold epgSize epgTagSize
  exact_mod_cast Nat.lt_succ_of_le (Nat.mul_le_mul_left 10 (Nat.add_le_add_right h _))

lemma epg_tag_start (hb : epfModel B p) {c : epgCoeff} {x y : Fin 12 → ℝ}
    (h : epgTag B c u v x = epgTag B c u v y)
    (hs : |epgScalar c x-epgScalar c y| * 2^u ≤ 2) (i : B) :
    epgStart c u i x = epgStart c u i y := by
  apply epg_zmod_eq (congrFun (congrArg Prod.fst h) i)
  have hh : |(epfQ i u:ℝ)*epgScalar c x-(epfQ i u:ℝ)*epgScalar c y| ≤ 2*i.val := by
    rw [← mul_sub,abs_mul,Nat.abs_cast]
    have h₁ := mul_le_mul_of_nonneg_right (epfQ_lt_real (hb.radix _ i.property) u).le
      (abs_nonneg (epgScalar c x - epgScalar c y))
    have h₂ := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) i.val)
    linarith only [h₁,h₂]
  rw [abs_le] at hh
  have h₁ := abs_le.mp (epg_start_err c u i x)
  have h₂ := abs_le.mp (epg_start_err c u i y)
  rw [abs_lt]
  constructor <;> linarith only [hh,h₁,h₂,epg_tag_size i c,
    epgSize_nn c,Nat.cast_nonneg (α:=ℝ) i.val]

end EPGDenseTags

section EPGDenseSlope
open Finset
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L u v : ℕ} {τ x y ε : ℝ}

lemma epg_scale_mul (h : 2 ≤ b) (L u v : ℕ) :
    epfSlope L b u v * (↑(b^L:ℕ):ℝ)^epfDepth L b u v * (epfQ b u:ℝ) = 2^v := by
  have hp := epfQ_pos h u
  unfold epfSlope
  field_simp

lemma epg_scalar_slope (hb : epfModel B p) (hL : 1 ≤ L) (hu : u ≤ v)
    (c : epgCoeff) (i : B) (x : Fin 12 → ℝ) :
    |epfSlopes B L u v i * epScalarVal (epfRad B L i) (epRPValue c) (epgCode hb L u v x i) -
      (2^v * epgScalar c x - epfSlopes B L u v i * (epfRad B L i:ℝ)^epfDepths B L u v i *
        epgStart c u i x)| ≤ epgSize c := by
  have hi := hb.radix _ i.property
  obtain ⟨hl,hh⟩ := epf_slope hL hi hu
  have hp : (0:ℝ) ≤ epfSlope L i u v := le_trans (by positivity) hl
  have hg := mul_le_mul_of_nonneg_left (epg_code_err hb c L u v i x) hp
  rw [← abs_of_nonneg hp,← abs_mul,mul_sub,← mul_assoc,mul_sub,← mul_assoc] at hg
  rw [abs_of_nonneg hp] at hg
  change |_ - (epfSlope L i u v * (↑(i.val^L:ℕ):ℝ)^epfDepth L i u v * (epfQ i u:ℝ) *
    epgScalar c x - _)| ≤ _ at hg
  rw [epg_scale_mul hi] at hg
  exact hg.trans (mul_le_of_le_one_left (epgSize_nn c) hh)

lemma epg_scalar_gap (hb : epfModel B p) (hL : 1 ≤ L) (hu : u ≤ v)
    {c : epgCoeff} {x y : Fin 12 → ℝ} (h : epgTag B c u v x = epgTag B c u v y)
    (hs : |epgScalar c x-epgScalar c y| * 2^u ≤ 2) (i : B) :
    |epfSlopes B L u v i * (epScalarVal (epfRad B L i) (epRPValue c) (epgCode hb L u v x i) -
      epScalarVal (epfRad B L i) (epRPValue c) (epgCode hb L u v y i)) -
      2^v*(epgScalar c x - epgScalar c y)| ≤ 2 * epgSize c := by
  have hx := abs_le.mp (epg_scalar_slope hb hL hu c i x)
  have hy := abs_le.mp (epg_scalar_slope hb hL hu c i y)
  rw [epg_tag_start hb h hs i] at hx
  exact abs_le.mpr (by constructor <;> linarith only [hx,hy])

lemma epg_tag_scalar (hb : epfModel B p) (hL : 1 ≤ L) (hu : u ≤ v)
    {c : epgCoeff} {x y : Fin 12 → ℝ} (h : epgTag B c u v x = epgTag B c u v y)
    (hs : |epgScalar c x-epgScalar c y| * 2^u ≤ 2)
    (he : epgCode hb L u v x = epgCode hb L u v y) :
    ⌊(2:ℝ)^v*epgScalar c x⌋ = ⌊(2:ℝ)^v*epgScalar c y⌋ := by
  obtain ⟨b,hb'⟩ := epf_B_nonempty hb
  let i : B := ⟨b,hb'⟩
  apply epg_zmod_eq (congrArg (fun z => z.2.2) h)
  have hh := epg_scalar_gap hb hL hu h hs i
  rw [he,sub_self,mul_zero,zero_sub,abs_neg,mul_sub,abs_le] at hh
  have hi : (2:ℝ) ≤ i.val := by exact_mod_cast hb.radix _ i.property
  rw [abs_lt]
  constructor <;> linarith only [hh,hi,epg_tag_size i c,epgSize_nn c,
    Int.floor_le ((2:ℝ)^v*epgScalar c x),Int.floor_le ((2:ℝ)^v*epgScalar c y),
    Int.lt_floor_add_one ((2:ℝ)^v*epgScalar c x),Int.lt_floor_add_one ((2:ℝ)^v*epgScalar c y)]

end EPGDenseSlope

section EPGDenseTemplate
open Finset
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L u v : ℕ} {τ x y ε : ℝ}

lemma epg_scale_cmp (hb : 2 ≤ b) (hL : 1 ≤ L) (hu : u ≤ v) :
    (2:ℝ)^(v-u) ≤ (b:ℝ)*(↑(b^L:ℕ):ℝ)^epfDepth L b u v := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^u)
  rw [← pow_add,Nat.add_sub_of_le hu]
  refine (epf_depth_span_real hL hb hu).1.trans ?_
  rw [← mul_assoc,mul_comm ((2:ℝ)^u)]
  exact mul_le_mul_of_nonneg_right (epfQ_lt_real hb u).le (by positivity)

lemma epg_read_eq (hb : 1 ≤ b) (n : ℕ)
    (h : epfRead b hb n x = epfRead b hb n y) :
    (b:ℝ)^n * |Int.fract x - Int.fract y| ≤ 2 := by
  have hx := abs_lt.mp (epf_read_err hb n x)
  have hy := abs_lt.mp (epf_read_err hb n y)
  rw [h] at hx
  rw [← abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)^n),← abs_mul,abs_le,Int.fract,Int.fract]
  constructor <;> linarith only [hx,hy]

lemma epg_tag_template (hb : epfModel B p) (hL : 1 ≤ L) (hu : u ≤ v)
    {c : epgCoeff} {x y : Fin 12 → ℝ} (h : epgTag B c u v x = epgTag B c u v y)
    (he : epgCode hb L u v x = epgCode hb L u v y) :
    epgTemplate B u v x = epgTemplate B u v y := by
  funext i j
  apply epg_zmod_eq (congrFun (congrFun (congrArg (fun z => z.2.1) h) i) j)
  have hi := hb.radix _ i.property
  have he' : epfCode hb L u v (x j) i = epfCode hb L u v (y j) i :=
    funext fun k => congrFun (congrFun (congrFun he i) k) j
  let f := fun z : Fin 12 → ℝ => Int.fract ((epfQ i u:ℝ) * z j)
  have hh : (↑(i.val^L:ℕ):ℝ)^epfDepth L i u v * |f x-f y| ≤ 2 :=
    epg_read_eq (epf_pow_radix hi L) _ he'
  have hg : (2:ℝ)^(v-u) * |f x-f y| ≤ (i.val:ℝ)*2 := (mul_le_mul_of_nonneg_right (epg_scale_cmp hi hL hu)
    (abs_nonneg (f x-f y))).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) i.val))
  rw [← abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^(v-u)),← abs_mul,mul_sub,abs_le] at hg
  have hi' : (2:ℝ) ≤ i.val := by exact_mod_cast hi
  change |(⌊(2:ℝ)^(v-u)*f x⌋:ℝ)-⌊(2:ℝ)^(v-u)*f y⌋| < _
  rw [abs_lt]
  constructor <;> linarith only [hg,hi',epg_tag_size i c,epgSize_nn c,
    Int.floor_le ((2:ℝ)^(v-u)*f x),Int.floor_le ((2:ℝ)^(v-u)*f y),
    Int.lt_floor_add_one ((2:ℝ)^(v-u)*f x),Int.lt_floor_add_one ((2:ℝ)^(v-u)*f y)]

end EPGDenseTemplate

section EPGDenseRows
open Finset
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L u v : ℕ} {τ x y ε : ℝ}

noncomputable def epgRowCost (p : ℕ → ℕ → ℝ) (τ : ℝ) (u v b : ℕ) (x : Fin 12 → ℝ) :=
  ∑ j, epgPower b * epgCost p τ u v b (x j)

noncomputable def epgPrice (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (τ : ℝ)
    (u v : ℕ) (x : Fin 12 → ℝ) :=
  ∑ j, ∑ b ∈ B, epgPower b * epgCost p τ u v b (x j)

noncomputable def epgPad (B : Finset ℕ) (τ : ℝ) (L : ℕ) :=
  ∑ b ∈ B, 12*(epgPower b * (L*(-Real.log τ)))

noncomputable def epgTables (B : Finset ℕ) (L u v : ℕ) (W : epfTables B L) :
    ∀ b : B, Fin (epfDepths B L u v b) → (Fin 12 → epfAlphabet B L b) → ℝ :=
  fun i _ => epRPWeight (W i)

lemma epg_ray_cost (hb : epfModel B p) (ht : 0 < τ) (ht' : τ ≤ 1) (hL : 1 ≤ L)
    {W : epfTables B L} (i : B) (hw : epgPowerGrid i.val (p i) τ L (W i))
    (x : Fin 12 → ℝ) :
    Real.exp (-(epgRowCost p τ u v i x + 12*(epgPower i * (L*(-Real.log τ))))) ≤
      epRayWt (epgTables B L u v W i) (epgCode hb L u v x i) := by
  have he : (12:ℝ)*(epgPower i * (L*(-Real.log τ))) =
      ∑ _ : Fin 12, epgPower i * (L*(-Real.log τ)) := by simp
  rw [he,epgRowCost,← sum_add_distrib,← sum_neg_distrib,Real.exp_sum]
  simp only [epRayWt,epgTables,epRPWeight]
  rw [prod_comm (s:=univ) (t:=univ) (f:=fun k j => W i (epgCode hb L u v x i k j))]
  apply prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
  intro j _
  refine le_trans ?_ (epf_read_price (epf_pow_radix (hb.radix _ i.property) _) (hw.major _)
    ((epfQ i u:ℝ)*x j) (epfDepth L i u v))
  rw [Real.exp_le_exp,← mul_add,neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_left (epf_row_pad hL ht ht' _ _ _ _ _)
    ((by norm_num : (0:ℝ) ≤ 5).trans (epg_power_bounds i).1))

lemma epg_code_cost (hb : epfModel B p) (ht : 0 < τ) (ht' : τ ≤ 1) (hL : 1 ≤ L)
    {W : epfTables B L} (hw : ∀ i : B, epgPowerGrid i.val (p i) τ L (W i))
    (x : Fin 12 → ℝ) :
    Real.exp (-(epgPrice B p τ u v x + epgPad B τ L)) ≤
      epASWt (epgTables B L u v W) (epgCode hb L u v x) := by
  rw [epgPrice,sum_comm,epgPad,← sum_add_distrib,← sum_neg_distrib,Real.exp_sum]
  conv_lhs => rw [← prod_attach,attach_eq_univ]
  exact prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
    (fun i _ => epg_ray_cost hb ht ht' hL i (hw i) x)

end EPGDenseRows

section EPGDenseShift
open Finset
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L u v : ℕ} {τ x y ε : ℝ}

lemma epg_width_nn (u v : ℕ) : 0 ≤ epgWidth u v :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)

lemma epg_line_at (hb : epfModel B p) {A : B → Type*} {V : ∀ i, A i → ℝ}
    {W : ∀ i, Set (A i → ℝ)} {f : ℝ} (hL : 1 ≤ L)
    (hl : epLineBound (epfRad B L) V W f) (he : 0 < ε) (D : ℝ) :
    ∃ C : ℝ, ∀ u v : ℕ, u ≤ v →
      ∀ w : ∀ i, Fin (epfDepths B L u v i) → A i → ℝ, (∀ i j, w i j ∈ W i) →
      ∀ S : Finset (epASWord A (epfDepths B L u v)),
      (∀ x ∈ S, ∀ y ∈ S, ∀ i j,
        |epfSlopes B L u v i * (epScalarVal (epfRad B L i) (V i) (x i) -
          epScalarVal (epfRad B L i) (V i) (y i)) -
         epfSlopes B L u v j * (epScalarVal (epfRad B L j) (V j) (x j) -
          epScalarVal (epfRad B L j) (V j) (y j))| ≤ D) →
      ∑ z ∈ S, epASWt w z ≤ Real.exp (C + (f+ε) * epgWidth u v) := by
  obtain ⟨K,hK,h⟩ := ep_finite_bound (fun i : B => (i.val:ℝ)^(L+1))
  let R := max K D
  have hr : 1 ≤ R := hK.trans (le_max_left _ _)
  have h' (i : B) : (i.val:ℝ)^(L+1) ≤ R := (h i).trans (le_max_left _ _)
  obtain ⟨C,hC⟩ := hl ε R he hr
  obtain ⟨b,hb'⟩ := epf_B_nonempty hb
  refine ⟨C,?_⟩
  intro u v hu w hw S hs
  have hn (i : B) : |epfDepths B L u v i * Real.log (epfRad B L i) - epgWidth u v| ≤ R :=
    (epf_depth_log hL (hb.radix _ i.property) hu).trans (h' i)
  have hq (i : B) : R⁻¹ ≤ |epfSlopes B L u v i| ∧ |epfSlopes B L u v i| ≤ R := by
    obtain ⟨h₁,h₂⟩ := epf_slope hL (hb.radix _ i.property) hu
    have hp : (0:ℝ) < i.val := by exact_mod_cast (show 0 < i.val by
      have := hb.radix _ i.property; omega)
    rw [epfSlopes,abs_of_pos ((by positivity : 0 < ((i.val:ℝ)^(L+1))⁻¹).trans_le h₁)]
    have hinv := one_div_le_one_div_of_le (by positivity) (h' i)
    rw [one_div,one_div] at hinv
    exact ⟨hinv.trans h₁,h₂.trans hr⟩
  exact hC _ (epg_width_nn u v) _ hn _ hq w hw ⟨b,hb'⟩ S
    (fun x hx y hy i => (hs _ hx _ hy i _).trans (le_max_right _ _))

end EPGDenseShift

section EPGDenseHash
open Finset
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L u v : ℕ} {τ x y ε : ℝ}

lemma epg_tagged {α β : Type*} [Fintype β] [DecidableEq β] {A D : ℝ}
    (S : Finset α) (g : α → β) (f : α → ℝ)
    (h : ∀ t, ∑ x ∈ S.filter (fun x => g x = t), f x ≤ Real.exp (A+D)) :
    ∑ x ∈ S, f x ≤ Real.exp (max 1 (A + Fintype.card β) + D) := by
  rw [← sum_fiberwise_of_maps_to (g:=g) (t:=univ) (fun _ _ => mem_univ _)]
  refine (sum_le_sum (s:=univ) (fun t _ => h t)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  have hh : (Fintype.card β:ℝ) ≤ Real.exp (Fintype.card β) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [le_max_right (1:ℝ) (A + Fintype.card β)]

lemma epg_hash (hb : epfModel B p) (ht : epfTriple B p d τ) : epgHash B p τ := by
  intro ε he M hM w
  have he' : 0 < ε/2 := by positivity
  obtain ⟨L,W,hL,hw⟩ := epg_power_grid hb ht
  obtain ⟨c,hc,hl⟩ := epg_hash_grid hb ht he' hL hw M hM w
  obtain ⟨C,hC⟩ := epg_line_at hb hL hl he' (4 * epgSize c)
  let : NeZero (epgTagSize B c) := ⟨by unfold epgTagSize; omega⟩
  let D := epgPad B τ L
  refine ⟨c,hc,max 1 (D+C+Fintype.card (epgTags B c)),le_max_left _ _,?_⟩
  intro u v hu S hs hi
  refine epg_tagged (A:=D+C) S (epgTag B c u v)
    (fun x => Real.exp (-epgPrice B p τ u v x)) ?_
  intro t
  let T := S.filter fun x => epgTag B c u v x = t
  have hm {x y : Fin 12 → ℝ} (hx : x ∈ T) (hy : y ∈ T) :
      epgTag B c u v x = epgTag B c u v y ∧
      |epgScalar c x - epgScalar c y| * 2^u ≤ 2 :=
    ⟨(mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm,
     hs _ (mem_image_of_mem _ (mem_filter.mp hx).1) _
       (mem_image_of_mem _ (mem_filter.mp hy).1)⟩
  have hinj : Set.InjOn (epgCode hb L u v) ↑T := by
    intro x hx y hy he
    have hh := hm hx hy
    exact hi (mem_filter.mp hx).1 (mem_filter.mp hy).1
      (Prod.ext (epg_tag_template hb hL hu hh.1 he) (epg_tag_scalar hb hL hu hh.1 hh.2 he))
  have hg := hC u v hu (epgTables B L u v W) (fun _ _ => rfl) (T.image (epgCode hb L u v))
  have hh : ∑ x ∈ T.image (epgCode hb L u v), epASWt (epgTables B L u v W) x ≤
      Real.exp (C + (ε/2+ε/2) * epgWidth u v) := by
    apply hg
    intro a ha b hb' i j
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb'
    have h := hm hx hy
    have h₁ := abs_le.mp (epg_scalar_gap hb hL hu h.1 h.2 i)
    have h₂ := abs_le.mp (epg_scalar_gap hb hL hu h.1 h.2 j)
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂]
  rw [sum_image hinj,add_halves] at hh
  rw [add_assoc,Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (Real.exp_pos D).le)
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (epg_code_cost hb ht.floor_pos ht.floor_lt.le hL hw x) (Real.exp_pos D).le)
  rw [← Real.exp_add]
  unfold D
  congr 1
  ring

end EPGDenseHash

section EPGDenseLetters
open Finset
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L u v : ℕ} {τ x y ε : ℝ}

abbrev epgAlph (B : Finset ℕ) (L : ℕ) := ∀ i : B, Finset (epfAlphabet B L i)

noncomputable def epgCap (b L : ℕ) (U : Finset (Fin (b^L))) : ℝ :=
  min 1 (Real.log (U.card+1) / (L * Real.log b))

noncomputable def epgWt (b L : ℕ) (U : Finset (Fin (b^L))) (i : Fin (b^L)) :=
  if i ∈ U then (1:ℝ) else Real.exp (-(L*Real.log b))

noncomputable def epgCostCap (A : epgAlph B L) :=
  max 0 ((∑ i : B, epgCap i.val L (A i))+1-Fintype.card B)

lemma epg_cap_zero {U : Finset (Fin (b^L))} (h : U = ∅) : epgCap b L U = 0 := by
  simp [epgCap,h]

lemma epg_cap_nn (b L : ℕ) (U : Finset (Fin (b^L))) : 0 ≤ epgCap b L U :=
  le_min zero_le_one (div_nonneg (Real.log_nonneg (by simp))
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg b)))

lemma epg_cap_le (b L : ℕ) (U : Finset (Fin (b^L))) : epgCap b L U ≤ 1 := min_le_left _ _

lemma epg_wt_range (U : Finset (Fin (b^L))) (i : Fin (b^L)) :
    0 < epgWt b L U i ∧ epgWt b L U i ≤ 1 := by
  unfold epgWt
  split
  · exact ⟨one_pos,le_rfl⟩
  exact ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg b)))⟩

lemma epg_wt_mass (hb : 1 < b) (hL : 1 ≤ L) (U : Finset (Fin (b^L))) :
    ∑ i, epgWt b L U i ≤ Real.exp (epgCap b L U * Real.log (↑(b^L:ℕ))) := by
  unfold epgCap
  rw [min_def]
  split
  · rw [one_mul,Real.exp_log (by positivity)]
    exact (sum_le_sum (s:=univ) (fun i _ => (epg_wt_range U i).2)).trans (by simp)
  have hp := mul_pos (show (0:ℝ) < L by positivity) (ep_log_pos hb)
  rw [Nat.cast_pow,Real.log_pow,div_mul_cancel₀ _ hp.ne',Real.exp_log (by positivity)]
  have he (i : Fin (b^L)) (_ : i ∈ univ) :
      epgWt b L U i ≤ (if i ∈ U then 1 else 0) + Real.exp (-(L*Real.log b)) := by
    unfold epgWt
    split <;> simp; positivity
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,mul_one,← Real.log_pow,
    Real.exp_neg,Real.exp_log (by positivity),Nat.cast_pow,mul_inv_cancel₀ (by positivity)]

lemma epg_line_alphabet (hb : epfModel B p) (hL : 1 ≤ L) (A : epgAlph B L) :
    epLineBound (epfRad B L) (fun _ z => (z.val:ℝ))
      (fun i : B => {epgWt i L (A i)}) (epgCostCap A) := by
  refine epLine_digits (ζ:=fun i : B => epgCap i L (A i)) (epf_rad_indep hb hL) ?_ ?_
  · refine ⟨fun _ => Set.finite_singleton _,?_⟩
    intro i w hw z
    rw [Set.mem_singleton_iff.mp hw]
    exact (epg_wt_range (A i) z).1.le
  · intro i
    refine ⟨epg_cap_le _ _ _,?_⟩
    intro w hw
    rw [Set.mem_singleton_iff.mp hw]
    exact ⟨fun z => (epg_wt_range _ z).2,epg_wt_mass (hb.radix _ i.property) hL (A i)⟩

end EPGDenseLetters

section EPGDenseErrors
open Finset
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L u v : ℕ} {τ x y δ : ℝ}

noncomputable def epgErr (hb : 1 ≤ b^L) (U : Finset (Fin (b^L))) (n : ℕ) (x : ℝ) :=
  (range n).filter (fun k => epfFirst (b^L) hb ((b:ℝ)^(L*k)*x) ∉ U)

def epgIn (hb : epfModel B p) (A : epgAlph B L) (δ : ℝ) (u v : ℕ) (x : ℝ) : Prop :=
  ∀ i : B, ((epgErr (epf_pow_radix (hb.radix _ i.property) L) (A i) (epfDepth L i u v)
    ((epfQ i u:ℝ)*x)).card:ℝ) ≤ δ * epfDepth L i u v + 12

lemma epg_err_empty (hb : 1 ≤ b^L) (n : ℕ) (x : ℝ) :
    epgErr hb univ n x = ∅ := by simp [epgErr]

lemma epg_err_weight (hb : 1 ≤ b^L) (U : Finset (Fin (b^L))) (n : ℕ) (x : ℝ) :
    epRayWt (fun _ => epgWt b L U) (epfRead (b^L) hb n x) =
    Real.exp (-((epgErr hb U n x).card:ℝ) * (L*Real.log b)) := by
  rw [epf_read_wt,epgErr,neg_mul,← mul_neg,← nsmul_eq_mul,← sum_const,Real.exp_sum,
    prod_filter]
  apply prod_congr rfl
  intro i _
  rw [Nat.cast_pow,← pow_mul,epgWt]
  split <;> simp [*]

noncomputable def epgErrFix (L b : ℕ) (δ : ℝ) :=
  δ * (b:ℝ)^(L+1) + 12 * (L * Real.log b)

lemma epg_error_low (hb : 1 < b) (hL : 1 ≤ L) (hu : u ≤ v) (hd : 0 ≤ δ)
    {U : Finset (Fin (b^L))}
    (h : ((epgErr (epf_pow_radix hb L) U (epfDepth L b u v) x).card:ℝ)
      ≤ δ * epfDepth L b u v + 12) :
    Real.exp (-(epgErrFix L b δ + δ * epgWidth u v)) ≤
      epRayWt (fun _ => epgWt b L U)
        (epfRead (b^L) (epf_pow_radix hb L) (epfDepth L b u v) x) := by
  rw [epg_err_weight,Real.exp_le_exp,neg_mul,neg_le_neg_iff,epgErrFix]
  have hh := abs_le.mp (epf_depth_log hL hb hu)
  rw [Nat.cast_pow,Real.log_pow] at hh
  have hh' := mul_le_mul_of_nonneg_left hh.2 hd
  refine (mul_le_mul_of_nonneg_right h
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) (ep_log_pos hb).le)).trans ?_
  unfold epgWidth
  linarith only [hh']

noncomputable def epgSimpleTables (A : epgAlph B L) : epfTables B L :=
  fun i => epgWt i L (A i)

lemma epg_err_code (hb : epfModel B p) (hL : 1 ≤ L) (hu : u ≤ v)
    (hd : 0 ≤ δ) {A : epgAlph B L} (hh : epgIn hb A δ u v x) :
    Real.exp (-((∑ i : B, epgErrFix L i δ) + Fintype.card B * δ * epgWidth u v)) ≤
      epASWt (epfRows B L u v (epgSimpleTables A)) (epfCode hb L u v x) := by
  rw [mul_assoc,← nsmul_eq_mul,← card_univ,← sum_const,← sum_add_distrib,← sum_neg_distrib,
    Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ =>
    epg_error_low (hb.radix _ i.property) hL hu hd (hh i)

end EPGDenseErrors

section EPGDenseCount
open Finset
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L u v : ℕ} {τ x y δ ε : ℝ}

lemma epg_class_count (hb : epfModel B p) (hL : 1 ≤ L) (hd : 0 ≤ δ) (he : 0 < ε)
    (A : epgAlph B L) :
    ∃ C : ℝ, ∀ u v : ℕ, u ≤ v → ∀ S : Finset ℝ, epfSep v S →
    (∀ x ∈ S, ∀ y ∈ S, epfStarts B u x = epfStarts B u y) →
    (∀ x ∈ S, epgIn hb A δ u v x) →
    (S.card:ℝ) ≤ Real.exp (C + (epgCostCap A+ε+Fintype.card B*δ)*epgWidth u v) := by
  obtain ⟨C,hC⟩ := epg_line_at hb hL (epg_line_alphabet hb hL A) he 2
  let D := ∑ i : B, epgErrFix L i δ
  refine ⟨C+D,?_⟩
  intro u v hu S hs ht ha
  have hh := hC u v hu (epfRows B L u v (epgSimpleTables A)) (fun _ _ => rfl)
    (S.image (epfCode hb L u v)) (fun x hx y hy i j => epf_code_strip hb hL hu ht i j x hx y hy)
  erw [sum_image (epf_code_inj hb hL hu hs ht)] at hh
  have hg := sum_le_sum (s:=S) (fun x hx => epg_err_code hb hL hu hd (ha x hx))
  rw [sum_const,nsmul_eq_mul] at hg
  rw [show C+D+(epgCostCap A+ε+Fintype.card B*δ)*epgWidth u v =
    C+(epgCostCap A+ε)*epgWidth u v - (-(D+Fintype.card B*δ*epgWidth u v)) by ring,
      Real.exp_sub,le_div_iff₀ (Real.exp_pos _)]
  exact hg.trans hh

lemma epg_span_count (hb : epfModel B p) (hL : 1 ≤ L) (hd : 0 ≤ δ) (he : 0 < ε)
    (A : epgAlph B L) :
    ∃ C : ℝ, ∀ u v : ℕ, u ≤ v → ∀ S : Finset ℝ, epfSep v S → epfSpan u S →
    (∀ x ∈ S, epgIn hb A δ u v x) →
    (S.card:ℝ) ≤ Real.exp (C + (epgCostCap A+ε+Fintype.card B*δ)*epgWidth u v) := by
  obtain ⟨C,hC⟩ := epg_class_count hb hL hd he A
  let T := epfSlotTable B
  refine ⟨T.card + C,?_⟩
  intro u v hu S hs ht ha
  rcases S.eq_empty_or_nonempty with h|⟨y,hy⟩
  · rw [h,card_empty,Nat.cast_zero]; positivity
  let f := fun x => epfStarts B u x - epfStarts B u y
  have hf (x : ℝ) (hx : x ∈ S) : f x ∈ T := epf_start_tag hb (ht _ hx _ hy)
  rw [show (S.card:ℝ) = ∑ _ ∈ S, (1:ℝ) by simp,← sum_fiberwise_of_maps_to hf]
  have hg (z : B → ℤ) (_ : z ∈ T) :
      ∑ _ ∈ S.filter (fun x => f x = z), (1:ℝ) ≤
        Real.exp (C + (epgCostCap A+ε+Fintype.card B*δ)*epgWidth u v) := by
    rw [sum_const,nsmul_eq_mul,mul_one]
    refine hC _ _ hu _ (hs.subset (filter_subset _ _)) ?_
      (fun x hx => ha x (mem_filter.mp hx).1)
    intro x hx a ha
    exact sub_left_injective ((mem_filter.mp hx).2.trans (mem_filter.mp ha).2.symm)
  refine (sum_le_sum hg).trans ?_
  rw [sum_const,nsmul_eq_mul,add_assoc (T.card:ℝ) C,Real.exp_add (T.card:ℝ)]
  exact mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (Real.exp_pos _).le

lemma epg_alphabet_count (hb : epfModel B p) (hL : 1 ≤ L) (hd : 0 ≤ δ) (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A : epgAlph B L,
    ∀ u v : ℕ, u ≤ v → ∀ S : Finset ℝ, epfSep v S → epfSpan u S →
    (∀ x ∈ S, epgIn hb A δ u v x) →
    (S.card:ℝ) ≤ Real.exp (C + (epgCostCap A+ε+Fintype.card B*δ)*epgWidth u v) := by
  choose C hC using epg_span_count hb hL hd he
  obtain ⟨c,hc,h⟩ := ep_finite_bound C
  refine ⟨c,hc,?_⟩
  intro A u v hu S hs ht ha
  exact (hC A u v hu S hs ht ha).trans
    (Real.exp_le_exp.mpr (add_le_add_left (h A) _))

end EPGDenseCount

section EPGDenseCarry
open Finset
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L u v : ℕ} {τ x y δ : ℝ}

def epgMixValue (hb : 1 ≤ b) (c : epgCoeff) (z : (Fin 12 → Fin b) × ℕ) : Fin b :=
  ⟨((∑ i, c i * (z.1 i).val) + z.2) % b, Nat.mod_lt _ hb⟩

noncomputable def epgCarried (hb : 1 ≤ b) (c : epgCoeff) (U : Finset (Fin b)) :=
  ((Fintype.piFinset (fun _ : Fin 12 => U)) ×ˢ range ((∑ j, c j)+1)).image (epgMixValue hb c)

lemma epg_carried_card (hb : 1 ≤ b) (c : epgCoeff) (U : Finset (Fin b)) :
    (epgCarried hb c U).card ≤ U.card^12 * ((∑ j, c j)+1) := by
  refine card_image_le.trans (le_of_eq ?_)
  rw [card_product,card_range,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]

lemma epg_first_cast (hb : 1 ≤ b) (x : ℝ) :
    ((epfFirst b hb x).val : ZMod b) = (⌊(b:ℝ)*x⌋ : ZMod b) := by
  have hh : ((epfFirst b hb x).val:ℤ) = ⌊(b:ℝ)*x⌋ - (b:ℤ)*⌊x⌋ := by
    exact_mod_cast epf_first_real hb x
  rw [← Int.cast_natCast,hh,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,sub_zero]

lemma epg_floor_carry (b : ℕ) (c : epgCoeff) (x : Fin 12 → ℝ) :
    ∃ k : ℕ, k ≤ ∑ j, c j ∧
      ⌊(b:ℝ)*epgScalar c x⌋ = (∑ j, (c j:ℤ) * ⌊(b:ℝ)*x j⌋) + k := by
  let f := (b:ℝ)*epgScalar c x
  let k := ⌊f⌋ - (∑ j, (c j:ℤ) * ⌊(b:ℝ)*x j⌋)
  have he : f = ∑ j, (c j:ℝ)*((b:ℝ)*x j) := by
    unfold f epgScalar
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hp : (∑ j, (c j:ℤ)*⌊(b:ℝ)*x j⌋) ≤ ⌊f⌋ := by
    rw [Int.le_floor,he]
    push_cast
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Int.floor_le _) (Nat.cast_nonneg _)
  have hh : f ≤ (∑ j, (c j:ℝ)*⌊(b:ℝ)*x j⌋) + ∑ j, (c j:ℝ) := by
    rw [he,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_add_one]
    exact mul_le_mul_of_nonneg_left (Int.lt_floor_add_one _).le (Nat.cast_nonneg _)
  have hk : k ≤ ((∑ j, c j):ℕ) := by
    unfold k
    exact_mod_cast (sub_le_iff_le_add'.mpr ((Int.floor_le f).trans hh))
  refine ⟨k.toNat,by omega,?_⟩
  change ⌊f⌋ = _ + _
  unfold k
  omega

lemma epg_first_carried (hb : 1 ≤ b) (c : epgCoeff) {U : Finset (Fin b)}
    {x : Fin 12 → ℝ} (h : ∀ j, epfFirst b hb (x j) ∈ U) :
    epfFirst b hb (epgScalar c x) ∈ epgCarried hb c U := by
  obtain ⟨k,hk,h⟩ := epg_floor_carry b c x
  refine mem_image.mpr ⟨(fun i => epfFirst b hb (x i),k),
    mem_product.mpr ⟨Fintype.mem_piFinset.mpr (by assumption),mem_range.mpr (Nat.lt_succ_of_le hk)⟩,?_⟩
  have he : (((∑ i, c i * (epfFirst b hb (x i)).val)+k:ℕ):ZMod b) =
      ((epfFirst b hb (epgScalar c x)).val:ZMod b) := by
    rw [epg_first_cast,h,Int.cast_add,Int.cast_sum,Nat.cast_add,Nat.cast_sum]
    simp only [Int.cast_mul,Int.cast_natCast,Nat.cast_mul,epg_first_cast]
  have hg := congrArg ZMod.val he
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (epfFirst b hb (epgScalar c x)).isLt] at hg
  exact Fin.ext hg

end EPGDenseCarry

section EPGDenseGood
open Finset
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L u v : ℕ} {τ x y δ : ℝ}
    {X Y Z : ℕ → ℝ}

noncomputable def epgCommon (p : ℕ → ℕ → ℝ) (τ δ : ℝ) (X Y Z : ℕ → ℝ) (L b : ℕ) :=
  univ.filter (fun z : Fin (b^L) => ∃ (hb : 1 ≤ b^L) (x : ℝ),
    epfFirst (b^L) hb x = z ∧ epgGood p τ δ X Y Z L b x)

noncomputable def epgCommonA (B : Finset ℕ) (p : ℕ → ℕ → ℝ)
    (τ δ : ℝ) (X Y Z : ℕ → ℝ) (L : ℕ) : epgAlph B L :=
  fun i => epgCommon p τ δ X Y Z L i

noncomputable def epgMixA (hb : epfModel B p) (c : epgCoeff)
    (A : epgAlph B L) : epgAlph B L :=
  fun i => epgCarried (epf_pow_radix (hb.radix _ i.property) L) c (A i)

lemma epg_reg_err (h : b ∈ B) (hh : epgWordRegular B p τ δ X Y Z L u v x) (hb : 1 ≤ b^L) :
    ((epgErr hb (epgCommon p τ δ X Y Z L b) (epfDepth L b u v)
      ((epfQ b u:ℝ)*x)).card:ℝ) ≤ δ * epfDepth L b u v + 1 := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hh b h)
  intro k hk
  obtain ⟨hk,hn⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨hk,fun he => hn (mem_filter.mpr ⟨mem_univ _,hb,_,rfl,he⟩)⟩

lemma epg_reg_in (hb : epfModel B p) (hd : 0 < δ)
    (hh : epgWordRegular B p τ δ X Y Z L u v x) :
    epgIn hb (epgCommonA B p τ δ X Y Z L) (12*δ) u v x := by
  intro i
  refine (epg_reg_err i.property hh _).trans ?_
  gcongr <;> linarith

lemma epg_scalar_mul (c : epgCoeff) (t : ℝ) (x : Fin 12 → ℝ) :
    t*epgScalar c x = epgScalar c (fun j => t*x j) := by
  rw [epgScalar,epgScalar,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma epg_reg_sum (hb : epfModel B p) (c : epgCoeff) {x : Fin 12 → ℝ}
    (hh : ∀ j, epgWordRegular B p τ δ X Y Z L u v (x j)) :
    epgIn hb (epgMixA hb c (epgCommonA B p τ δ X Y Z L)) (12*δ) u v
      (epgScalar c x) := by
  intro i
  let U := epgCommon p τ δ X Y Z L i.val
  let D := epfDepth L i u v
  have hp := epf_pow_radix (hb.radix _ i.property) L
  let T (j : Fin 12) := epgErr hp U D ((epfQ i u:ℝ)*x j)
  have he : epgErr hp (epgCarried hp c U) D ((epfQ i u:ℝ)*epgScalar c x) ⊆
      univ.biUnion T := by
    intro k hk
    obtain ⟨hk,hn⟩ := mem_filter.mp hk
    by_contra ht
    apply hn
    rw [epg_scalar_mul,epg_scalar_mul]
    apply epg_first_carried
    intro j
    by_contra hj
    exact ht (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hk,hj⟩⟩)
  have hg (j : Fin 12) (_ : j ∈ univ) : ((T j).card:ℝ) ≤ δ*D+1 :=
    epg_reg_err i.property (hh j) hp
  refine le_trans (Nat.cast_le.mpr ((card_le_card he).trans card_biUnion_le)) ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum hg).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  unfold D
  norm_num
  linarith

end EPGDenseGood

section EPGDenseRate
open Finset Filter
open scoped Classical
variable {b n L : ℕ} {a z ε : ℝ} {f : ℝ → ℝ}

def epgRate (b : ℕ) (f : ℝ → ℝ) (z : ℝ) : Prop :=
  (∀ (x : ℝ) (k : ℤ), f (x-k) = f x) ∧ epfRate b (fun x => Real.exp (-f x)) z

lemma epg_long (hb : 1 < b) (he : 0 < ε) (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, x ≤ ε * (n * Real.log b) := by
  obtain ⟨N,hN⟩ := ep_choose_ceil (mul_pos he (ep_log_pos hb)) x
  filter_upwards [eventually_ge_atTop N] with n hn
  linarith only [hN,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn)
    (mul_pos he (ep_log_pos hb)).le]

lemma epg_cap_of_sum (hb : 1 < b) (hL : 1 ≤ L) {U : Finset (Fin (b^L))}
    {Z : ℕ → ℝ} (hz : ∀ i < b^L, 0 ≤ Z i)
    (hm : ∑ i ∈ range (b^L), Z i ≤ Real.exp (z * (L * Real.log b)))
    (hu : ∀ i ∈ U, Real.exp (-a*(L * Real.log b)) ≤ Z i.val)
    (hne : U.Nonempty) (he : Real.log 2 ≤ ε * (L * Real.log b)) :
    epgCap b L U ≤ z+a+ε := by
  have hp := mul_pos (show (0:ℝ)<L by positivity) (ep_log_pos hb)
  have hg := sum_le_sum hu
  rw [sum_const,nsmul_eq_mul] at hg
  have hs : ∑ i ∈ U, Z i.val ≤ ∑ i ∈ range (b^L), Z i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun i _ _ => hz i i.isLt)
  have ht := hg.trans (hs.trans hm)
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),← Real.exp_add] at ht
  have h1 : (1:ℝ) ≤ U.card := by exact_mod_cast card_pos.mpr hne
  refine (min_le_right _ _).trans ((div_le_iff₀ hp).mpr
    ((Real.log_le_iff_le_exp (by positivity)).mpr ?_))
  refine (show (U.card:ℝ)+1 ≤ 2*U.card by linarith only [h1]).trans ?_
  refine (mul_le_mul_of_nonneg_left ht zero_le_two).trans ?_
  rw [← Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_add,Real.exp_le_exp]
  linarith only [he]

lemma epgRate.cap (hb : 1 < b) (h : epgRate b f z) (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ U : Finset (Fin (b^L)), U.Nonempty → ∀ a : ℝ,
      (∀ i ∈ U, ∃ (x : ℝ) (hL : 1 ≤ b^L), epfFirst (b^L) hL x = i ∧
        ∑ k ∈ range L, f ((b:ℝ)^k*x) ≤ a * (L*Real.log b)) →
      epgCap b L U ≤ z+a+2*ε := by
  obtain ⟨N,hN⟩ := h.2 ε he
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1,
    epg_long hb he (Real.log 2)] with L hL hp he'
  obtain ⟨Z,hz,hm⟩ := hN L hL
  have hm' : ∑ i ∈ range (b^L), Z i ≤ Real.exp ((z+ε) * (L * Real.log b)) := by
    rw [Real.rpow_def_of_pos (by positivity : 0 < (b:ℝ))] at hm
    exact hm.trans_eq (congrArg Real.exp (by ring))
  intro U hu a ha
  rw [show z+a+2*ε=z+ε+a+ε by ring]
  refine epg_cap_of_sum hb hp (fun i hi => (hz i hi).1) hm' ?_ hu he'
  intro i hi
  obtain ⟨x,hL,rfl,hx⟩ := ha i hi
  obtain ⟨y,h₁,h₂,hy⟩ := epf_first_repr hL x
  push_cast at hy
  refine le_trans ?_ ((hz _ (epfFirst (b^L) hL x).isLt).2 y h₁ h₂)
  rw [← Real.exp_sum,Real.exp_le_exp,neg_mul,sum_neg_distrib,neg_le_neg_iff]
  refine le_trans (le_of_eq ?_) hx
  apply sum_congr rfl
  intro i _
  rw [hy,mul_comm (x-_),mul_sub,← Nat.cast_pow,← Int.cast_natCast,← Int.cast_mul,h.1]

end EPGDenseRate

section EPGDenseMix
open Finset Filter
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L u v : ℕ} {τ x y δ ε : ℝ}

lemma epg_carried_cap (hb : 1 < b) (c : epgCoeff) (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ U : Finset (Fin (b^L)),
      epgCap b L (epgCarried (epf_pow_radix hb _) c U) ≤ 12 * epgCap b L U + ε := by
  let R := (∑ j, c j)+1
  filter_upwards [eventually_ge_atTop 1,epg_long hb he (Real.log ((R:ℝ)+1))] with L hL h
  intro U
  have hp := mul_pos (show (0:ℝ) < L by positivity) (ep_log_pos hb)
  let T := epgCarried (epf_pow_radix hb L) c U
  have hh : (T.card:ℝ) ≤ (U.card:ℝ)^12 * R := by
    exact_mod_cast epg_carried_card (epf_pow_radix hb L) c U
  have hu : (1:ℝ) ≤ ((U.card:ℝ)+1)^12 :=
    one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hg : (T.card:ℝ)+1 ≤ ((U.card:ℝ)+1)^12 * (R+1) := by
    rw [mul_add,mul_one]
    exact add_le_add (hh.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) _) (by positivity))) hu
  have hx := Real.log_le_log (by positivity) hg
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hx
  change epgCap b L T ≤ _
  conv_rhs => rw [epgCap,min_def]
  split
  · exact (epg_cap_le _ _ _).trans (by linarith)
  refine (min_le_right _ _).trans ((div_le_iff₀ hp).mpr ?_)
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ hp.ne']
  norm_num at hx
  linarith only [hx,h]

lemma epg_lambda {h₃ h₄ X₃ X₄ ε : ℝ}
    (h₃' : h₃ ≤ 1) (h₄' : h₄ ≤ 1)
    (h₃x : h₃ ≤ 12*(0.024+6*X₃)+ε) (h₄x : h₄ ≤ 12*(0.020+12*X₄)+ε)
    (hx : 0 ≤ X₃) (hy : 0 ≤ X₄) (he : 0 ≤ ε) :
    max 0 (h₃+h₄-1) ≤ 12*5.6*(X₃+X₄) + 2*ε := by
  refine max_le (by positivity) ?_
  linarith only [h₃',h₄',h₃x,h₄x,he]

end EPGDenseMix

section EPGDenseBeta
open Finset
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L : ℕ} {τ x y δ ε : ℝ}

lemma epg_log3 : Real.log 3 ≤ 1.098613 := by
  have h := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ 1/5 by norm_num) (by norm_num) 5
  rw [show (1+(1:ℝ)/5)/(1-1/5) = 3/2 by norm_num,
    Real.log_div (by norm_num) (by norm_num)] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h,Real.log_two_lt_d9]

lemma epg_log7 : Real.log 7 ≤ 1.945911 := by
  have h := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ 3/11 by norm_num) (by norm_num) 6
  rw [show (1+(3:ℝ)/11)/(1-3/11) = 7/2^2 by norm_num,
    Real.log_div (by norm_num) (by norm_num),Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h,Real.log_two_lt_d9]

lemma epg_log_main : 0.482426 ≤ Real.log (81/50) := by
  have h := Real.sum_range_le_log_div (show (0:ℝ) ≤ 31/131 by norm_num) (by norm_num) 5
  rw [show (1+(31:ℝ)/131)/(1-31/131) = 81/50 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

lemma epg_log_aux : 0.329303 ≤ Real.log (139/100) := by
  have h := Real.sum_range_le_log_div (show (0:ℝ) ≤ 39/239 by norm_num) (by norm_num) 4
  rw [show (1+(39:ℝ)/239)/(1-39/239) = 139/100 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

lemma epg_beta81 : epfBeta 81 * Real.log (81:ℝ) ≤ 4 * Real.log (81/50) := by
  norm_num [epfBeta,epfSel]
  rw [show (81:ℝ) = 3^4 by norm_num,Real.log_pow]
  norm_num
  linarith only [epg_log3,epg_log_main]

lemma epg_beta4 : epfBeta 4 * Real.log (4:ℝ) ≤ Real.log (81/50) := by
  norm_num [epfBeta,epfSel]
  rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
  norm_num
  linarith only [Real.log_two_lt_d9,epg_log_main]

lemma epg_beta4a : epfBetaA 4 * Real.log (4:ℝ) ≤ Real.log (139/100) := by
  norm_num [epfBetaA]
  rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
  norm_num
  linarith only [Real.log_two_lt_d9,epg_log_aux]

lemma epg_beta6 : epfBeta 6 * Real.log (6:ℝ) ≤ Real.log (81/50) := by
  norm_num [epfBeta,epfSel]
  rw [show (6:ℝ) = 2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  linarith only [Real.log_two_lt_d9,epg_log3,epg_log_main]

lemma epg_beta7 : epfBeta 7 * Real.log (7:ℝ) ≤ Real.log (81/50) := by
  norm_num [epfBeta,epfSel]
  linarith only [epg_log7,epg_log_main]

end EPGDenseBeta

section EPGMaskDigits
open Finset
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L : ℕ} {τ x y δ ε : ℝ} {aux : Bool}

lemma epg_mask_size (hb : 3 ≤ b) (aux : Bool) : 3^epgMultiplicity aux b ≤ b := by
  unfold epgMultiplicity
  split_ifs <;> norm_num <;> omega

def epgMaskEmbedded (hb : 3 ≤ b) (x : epgMaskDigit aux b) : Fin b :=
  ⟨epNatRay 3 x,(epNatRay_lt (by decide) x).trans_le (epg_mask_size hb _)⟩

def epgMaskCenter (aux : Bool) (b : ℕ) : epgMaskDigit aux b := fun _ => 1

def epgMaskTotal {aux : Bool} {b n : ℕ} (x : Fin n → epgMaskDigit aux b) : ℤ :=
  ∑ i, (b:ℤ)^i.val * epgMaskValue (x i)

noncomputable def epgMaskWt {aux : Bool} {b n : ℕ} (x : Fin n → epgMaskDigit aux b) :=
  ∏ i, epgMaskProb (x i)

lemma epg_mask_embedded_eq (hb : 3 ≤ b) (x : epgMaskDigit aux b) :
    epgMaskValue x = ((epgMaskEmbedded hb x).val:ℤ) -
      (epgMaskEmbedded hb (epgMaskCenter aux b)).val := by
  simp only [epgMaskValue,epgMaskEmbedded,epgMaskCenter,epNatRay,Nat.cast_sum,
    Nat.cast_mul,Nat.cast_pow,Fin.val_one,Nat.cast_ofNat,
    Nat.cast_one,mul_sub,sum_sub_distrib]

lemma epg_mask_total_eq (hb : 3 ≤ b) (x : Fin n → epgMaskDigit aux b) :
    epgMaskTotal x = (epNatRay b (epgMaskEmbedded hb ∘ x):ℤ) -
      epNatRay b (fun _ : Fin n => epgMaskEmbedded hb (epgMaskCenter aux b)) := by
  simp only [epgMaskTotal,epg_mask_embedded_eq hb,epNatRay,Function.comp_apply,
    Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,mul_sub,sum_sub_distrib]

lemma epg_mask_total_inj (hb : 3 ≤ b) (n : ℕ) :
    Function.Injective (fun x : Fin n → epgMaskDigit aux b =>
      (epgMaskTotal x:ZMod (b^n))) := by
  intro x y he
  dsimp only at he
  rw [epg_mask_total_eq hb,epg_mask_total_eq hb,Int.cast_sub,Int.cast_sub,sub_left_inj,
    Int.cast_natCast,Int.cast_natCast] at he
  have hh := congrArg ZMod.val he
  have hb' : 0 < b := by omega
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (epNatRay_lt hb' _),
    Nat.mod_eq_of_lt (epNatRay_lt hb' _)] at hh
  have ht := epNatRay_inj hb' _ hh
  funext i
  exact epNatRay_inj (by decide : 0 < 3) _ (congrArg Fin.val (congrFun ht i))

lemma epg_mask_center (aux : Bool) (b : ℕ) : epgMaskValue (epgMaskCenter aux b) = 0 := by
  simp [epgMaskValue,epgMaskCenter]

lemma epg_mask_atom_positive (aux : Bool) (z : Fin 3) : 0 < epgMaskAtom aux z := by
  unfold epgMaskAtom
  split_ifs <;> norm_num

lemma epg_mask_prob_positive (x : epgMaskDigit aux b) : 0 < epgMaskProb x :=
  prod_pos fun _ _ => epg_mask_atom_positive _ _

lemma epg_mask_wt_positive (x : Fin n → epgMaskDigit aux b) : 0 < epgMaskWt x :=
  prod_pos fun _ _ => epg_mask_prob_positive _

lemma epg_mask_prob_max (x : epgMaskDigit aux b) :
    epgMaskProb x ≤ epgMaskProb (epgMaskCenter aux b) := by
  apply prod_le_prod₀ (fun _ _ => (epg_mask_atom_positive _ _).le)
  intro j _
  unfold epgMaskCenter epgMaskAtom
  split_ifs <;> norm_num at *

end EPGMaskDigits

section EPGMaskPeak
open Finset
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L : ℕ} {τ x y δ ε : ℝ} {aux : Bool}

noncomputable def epgBeta (aux : Bool) : ℕ → ℝ := if aux then epfBetaA else epfBeta

lemma epg_mask_atom_sum (aux : Bool) : ∑ z : Fin 3, epgMaskAtom aux z = 1 := by
  cases aux <;> norm_num [Fin.sum_univ_succ,epgMaskAtom]

lemma epg_mask_prob_sum (aux : Bool) (b : ℕ) :
    ∑ z : epgMaskDigit aux b, epgMaskProb z = 1 := by
  rw [show (∑ z : epgMaskDigit aux b, epgMaskProb z) =
    ∏ _ : Fin (epgMultiplicity aux b), ∑ z, epgMaskAtom aux z from
    (Fintype.prod_sum (fun _ : Fin (epgMultiplicity aux b) => epgMaskAtom aux)).symm]
  simp [epg_mask_atom_sum]

lemma epg_mask_wt_sum (aux : Bool) (b n : ℕ) :
    ∑ z : Fin n → epgMaskDigit aux b, epgMaskWt z = 1 := by
  rw [show (∑ z : Fin n → epgMaskDigit aux b, epgMaskWt z) =
    ∏ _ : Fin n, ∑ z : epgMaskDigit aux b, epgMaskProb z from
    (Fintype.prod_sum (fun _ : Fin n => fun z : epgMaskDigit aux b => epgMaskProb z)).symm]
  simp [epg_mask_prob_sum]

lemma epg_beta_center (ht : epfTriple B p d τ) (h : b ∈ B) (aux : Bool) :
    epgBeta aux b * Real.log b ≤
      epgMultiplicity aux b * Real.log (if aux then 139/100 else 81/50) := by
  cases aux
  · rw [ht.radices] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · simpa only [epgBeta,epgMultiplicity, Bool.false_eq_true,ite_true,ite_false,
        Nat.cast_ofNat] using epg_beta81
    · simpa [epgBeta,epgMultiplicity] using epg_beta4
    · rcases ht.last with rfl|rfl
      · simpa [epgBeta,epgMultiplicity] using epg_beta6
      · simpa [epgBeta,epgMultiplicity] using epg_beta7
  · by_cases hb : b = 4
    · subst b
      simpa [epgBeta,epgMultiplicity] using epg_beta4a
    simp [epgBeta,epgMultiplicity,epfBetaA,hb]

lemma epg_mask_center_bound (ht : epfTriple B p d τ) (h : b ∈ B) (aux : Bool) :
    epgMaskProb (epgMaskCenter aux b) ≤ Real.exp (-(epgBeta aux b * Real.log b)) := by
  have he : epgMaskProb (epgMaskCenter aux b) =
      (if aux then 139/100 else (81:ℝ)/50)⁻¹ ^ epgMultiplicity aux b := by
    cases aux <;> norm_num [epgMaskProb,epgMaskCenter,epgMaskAtom] <;> rw [div_pow]
  rw [he,← Real.log_le_iff_le_exp (by split <;> positivity),Real.log_pow,Real.log_inv,
    mul_neg,neg_le_neg_iff]
  exact epg_beta_center ht h aux

lemma epg_mask_wt_bound (ht : epfTriple B p d τ) (h : b ∈ B) (x : Fin n → epgMaskDigit aux b) :
    epgMaskWt x ≤ Real.exp (-epgBeta aux b * (n * Real.log b)) := by
  have hh := prod_le_prod₀ (s:=univ) (fun i _ => (epg_mask_prob_positive (x i)).le)
    (fun i _ => (epg_mask_prob_max (x i)).trans (epg_mask_center_bound ht h aux))
  rw [← Real.exp_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hh
  exact hh.trans_eq (congrArg Real.exp (by ring))

end EPGMaskPeak

section EPGMaskVar
open Finset
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L : ℕ} {τ x y δ ε : ℝ} {aux : Bool}

lemma epg_single_diff (aux : Bool) (x y : ℝ) :
    |epgSingle aux x - epgSingle aux y| ≤ 8*|x-y| := by
  have hh : |epfCos x - epfCos y| ≤ 8*|x-y| := by
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_four]) (abs_nonneg _)
  rw [abs_le] at hh ⊢
  unfold epgSingle
  split <;> constructor <;> linarith only [hh,abs_nonneg (x-y)]

lemma epg_single_log (aux : Bool) (x y : ℝ) :
    Real.log (epgSingle aux x) - Real.log (epgSingle aux y) ≤ 40 * |x-y| := by
  have hx := epg_single_pos aux x
  have hy := epg_single_pos aux y
  rw [← Real.log_div hx.ne' hy.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ hy]
  have hh := abs_le.mp (epg_single_diff aux x y)
  linarith only [hh,mul_le_mul_of_nonneg_left (epg_single_range aux y).1 (abs_nonneg (x-y))]

noncomputable def epgLip (aux : Bool) (b : ℕ) :=
  ∑ j : Fin (epgMultiplicity aux b), 40 * (3:ℝ)^j.val

lemma epg_mask_log (aux : Bool) (b : ℕ) (x y : ℝ) :
    Real.log (epgMask aux b x) - Real.log (epgMask aux b y) ≤ epgLip aux b * |x-y| := by
  rw [epg_mask_prod,epg_mask_prod,Real.log_prod (fun _ _ => (epg_single_pos _ _).ne'),
    Real.log_prod (fun _ _ => (epg_single_pos _ _).ne'),← sum_sub_distrib,
    epgLip,sum_mul]
  apply sum_le_sum
  intro i _
  refine (epg_single_log _ _ _).trans_eq ?_
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (3:ℝ)^i.val),mul_assoc]

lemma epg_geom_sum (hb : 1 < b) (n : ℕ) : ∑ i ∈ range n, (b:ℝ)^i ≤ (b:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    have hh := mul_le_mul_of_nonneg_left (by exact_mod_cast hb : (2:ℝ) ≤ b)
      (by positivity : 0 ≤ (b:ℝ)^n)
    linarith only [ih,hh]

lemma epg_mask_var (aux : Bool) (hb : 1 < b) (L : ℕ) (h : |x-y| ≤ ((b:ℝ)^L)⁻¹) :
    ∏ k ∈ range L, epgMask aux b (x * (b:ℝ)^k) ≤
      Real.exp (epgLip aux b) * ∏ k ∈ range L, epgMask aux b (y * (b:ℝ)^k) := by
  have hp := prod_pos (s:=range L) (fun i _ => epg_mask_pos aux b (x*(b:ℝ)^i))
  have hq := prod_pos (s:=range L) (fun i _ => epg_mask_pos aux b (y*(b:ℝ)^i))
  rw [← Real.log_le_log_iff hp (mul_pos (Real.exp_pos _) hq),
    Real.log_mul (Real.exp_pos _).ne' hq.ne',Real.log_exp,← sub_le_iff_le_add,
    Real.log_prod (fun _ _ => (epg_mask_pos _ _ _).ne'),
    Real.log_prod (fun _ _ => (epg_mask_pos _ _ _).ne'),← sum_sub_distrib]
  have hh := sum_le_sum (s:=range L)
    (fun i _ => epg_mask_log aux b (x*(b:ℝ)^i) (y*(b:ℝ)^i))
  simp only [← sub_mul,abs_mul,abs_pow,Nat.abs_cast,← mul_sum] at hh
  refine hh.trans (mul_le_of_le_one_right ?_ ?_)
  · unfold epgLip; exact sum_nonneg fun _ _ => by positivity
  · exact (mul_le_mul h (epg_geom_sum hb L) (sum_nonneg fun _ _ => by positivity)
      (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))

end EPGMaskVar

section EPGMaskGrid
open Finset AddChar ZMod
open scoped Classical
variable {b n M : ℕ} [NeZero M] {aux : Bool}

lemma epg_mask_unit (aux : Bool) (b : ℕ) (t : ℤ) (k : ZMod M) :
    epgWave (fun z : epgMaskDigit aux b => epgMaskProb z)
      (fun z => t * epgMaskValue z) k =
      epgMask aux b ((k.val / (M:ℝ)) * t) := by
  rw [epg_mask_wave,epgWave]
  apply sum_congr rfl
  intro z _
  rw [← epg_unit_grid,Int.cast_mul]
  congr 2
  ring

lemma epg_mask_grid (aux : Bool) (b n : ℕ) (k : ZMod M) :
    epgWave (fun z : Fin n → epgMaskDigit aux b => epgMaskWt z) epgMaskTotal k =
      ((∏ j ∈ range n, epgMask aux b ((k.val / (M:ℝ)) * (b:ℝ)^j)):ℝ) := by
  unfold epgMaskWt epgMaskTotal
  refine (epg_wave_prod (A:=fun _ : Fin n => epgMaskDigit aux b) (fun _ : Fin n => fun z : epgMaskDigit aux b => epgMaskProb z)
    (fun j z => (b:ℤ)^j.val * epgMaskValue z) k).trans ?_
  simp only [epg_mask_unit,Int.cast_pow,Int.cast_natCast,← Complex.ofReal_prod]
  rw [Fin.prod_univ_eq_prod_range (fun j => epgMask aux b ((k.val / (M:ℝ)) * (b:ℝ)^j))]

lemma epg_mask_mass (hb : 3 ≤ b) (aux : Bool) (n : ℕ) :
    ∑ i ∈ range (b^n), ∏ j ∈ range n, epgMask aux b ((i / (b:ℝ)^n) * (b:ℝ)^j) =
      (b:ℝ)^n * epgMaskProb (epgMaskCenter aux b) ^ n := by
  let : NeZero (b^n) := ⟨by positivity⟩
  let w (z : Fin n → epgMaskDigit aux b) := epgMaskWt z
  let z : Fin n → epgMaskDigit aux b := fun _ => epgMaskCenter aux b
  have hz : epgMaskTotal z = 0 := by simp [z,epgMaskTotal,epg_mask_center]
  have hm : epgMassAt w epgMaskTotal (0 : ZMod (b^n)) =
      epgMaskProb (epgMaskCenter aux b)^n := by
    have hh : univ.filter (fun x : Fin n → epgMaskDigit aux b =>
        (epgMaskTotal x:ZMod (b^n)) = 0) = {z} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨mem_filter.mpr ⟨mem_univ _,by rw [hz,Int.cast_zero]⟩,?_⟩
      intro y hy
      exact epg_mask_total_inj hb n ((mem_filter.mp hy).2.trans
        (by simp only [hz,Int.cast_zero]))
    rw [epgMassAt,hh,sum_singleton]
    simp only [w,z,epgMaskWt,prod_const,card_univ,Fintype.card_fin]
  have hh := epg_mass_at w epgMaskTotal (0:ZMod (b^n))
  rw [hm] at hh
  simp only [zero_mul,neg_zero,map_zero_eq_one,mul_one,w,epg_mask_grid,
    ← Complex.ofReal_sum,Nat.cast_pow] at hh
  rw [← epg_zmod_sum (M:=b^n)]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast]
  exact hh.symm

end EPGMaskGrid

section EPGMaskRate
open Finset Filter
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L : ℕ} {τ x y δ ε : ℝ} {aux : Bool}

lemma epg_radix3 (ht : epfTriple B p d τ) (h : b ∈ B) : 3 ≤ b := by
  rw [ht.radices] at h
  simp only [mem_insert,mem_singleton] at h
  rcases ht.last with rfl|rfl <;> omega

lemma epg_grid_mass (ht : epfTriple B p d τ) (h : b ∈ B) (aux : Bool) (n : ℕ) :
    ∑ i ∈ range (b^n), ∏ j ∈ range n, epgMask aux b ((i / (b:ℝ)^n) * (b:ℝ)^j) ≤
      Real.exp ((1-epgBeta aux b) * (n * Real.log b)) := by
  have hb := epg_radix3 ht h
  rw [epg_mask_mass hb]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (epg_mask_prob_positive _).le
    (epg_mask_center_bound ht h aux) _) (by positivity)).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_log (by positivity : 0 < (b:ℝ)^n),Real.log_pow,
    ← Real.exp_add]
  exact congrArg Real.exp (by ring)

lemma epg_mask_rate (ht : epfTriple B p d τ) (h : b ∈ B) (aux : Bool) :
    epfRate b (epgMask aux b) (1-epgBeta aux b) := by
  intro ε he
  have hb : 1 < b := by have := epg_radix3 ht h; omega
  obtain ⟨N,hN⟩ := eventually_atTop.mp (epg_long hb he (epgLip aux b))
  refine ⟨N,?_⟩
  intro n hn
  let Z (i : ℕ) := Real.exp (epgLip aux b) *
    ∏ j ∈ range n, epgMask aux b ((i / (b:ℝ)^n)*(b:ℝ)^j)
  refine ⟨Z,?_,?_⟩
  · intro i _
    refine ⟨mul_nonneg (Real.exp_pos _).le
      (prod_nonneg fun _ _ => (epg_mask_pos _ _ _).le),?_⟩
    intro x hx hx'
    apply epg_mask_var aux hb
    rw [add_div,add_sub_cancel_left,abs_of_nonneg (by positivity : 0 ≤ x / (b:ℝ)^n),
      ← one_div]
    exact div_le_div_of_nonneg_right hx' (by positivity)
  · unfold Z
    rw [← mul_sum,Real.rpow_def_of_pos (by positivity : 0 < (b:ℝ))]
    refine (mul_le_mul_of_nonneg_left (epg_grid_mass ht h aux n) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [hN n hn]

lemma epg_mask_rate_log (ht : epfTriple B p d τ) (h : b ∈ B) (aux : Bool) :
    epgRate b (fun x => -Real.log (epgMask aux b x)) (1-epgBeta aux b) := by
  refine ⟨fun x k => by dsimp only; rw [epg_mask_period],?_⟩
  simpa only [neg_neg,Real.exp_log (epg_mask_pos _ _ _)] using epg_mask_rate ht h aux

end EPGMaskRate

section EPGDenseLow
open Finset Filter
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L : ℕ} {τ x y δ ε : ℝ} {aux : Bool}

noncomputable def epgFL (p : ℕ → ℕ → ℝ) (τ : ℝ) (b : ℕ) (x : ℝ) :=
  -Real.log (epfFloor b (p b) τ x)

noncomputable def epgML (aux : Bool) (b : ℕ) (x : ℝ) := -Real.log (epgMask aux b x)

noncomputable def epgLL (aux : Bool) (p : ℕ → ℕ → ℝ) (τ : ℝ) (b : ℕ) (x : ℝ) :=
  (24*epgFL p τ b x - epgML aux b x) / 21

noncomputable def epgLow (aux : Bool) : ℕ → ℝ := if aux then epfLowA else epfLow

lemma epg_ll_eq (p : ℕ → ℕ → ℝ) (ht : 0 < τ) (aux : Bool) (b : ℕ) (x : ℝ) :
    Real.exp (-epgLL aux p τ b x) =
      epfLowWt (epfFloor b (p b) τ) (epgMask aux b) x := by
  have hp := epf_floor_pos ht b (p b) x
  have hq := epg_mask_pos aux b x
  rw [epfLowWt,Real.rpow_def_of_pos (by positivity),Real.log_div (by positivity) hq.ne',
    Real.log_pow,epgLL,epgFL,epgML]
  push_cast
  ring_nf

lemma epg_low_log_rate (ht : epfTriple B p d τ) (h : b ∈ B) (aux : Bool) :
    epgRate b (epgLL aux p τ b) (1-epgLow aux b) := by
  refine ⟨?_,?_⟩
  · intro x k
    rw [epgLL,epgLL,epgFL,epgFL,epgML,epgML,epg_mask_period,epf_floor_period]
  · have hh : (fun x => Real.exp (-epgLL aux p τ b x)) =
        epfLowWt (epfFloor b (p b) τ) (epgMask aux b) :=
      funext (epg_ll_eq p ht.floor_pos aux b)
    rw [hh]
    cases aux
    · exact ht.main b h
    · exact ht.aux b h

lemma epg_power_log_rate (ht : 0 < τ) {z : ℝ}
    (h : epfRate b (fun x => epfFloor b (p b) τ x ^ n) z) :
    epgRate b (fun x => (n:ℝ) * epgFL p τ b x) z := by
  refine ⟨fun x k => by dsimp only; rw [epgFL,epgFL,epf_floor_period],?_⟩
  have hh (x : ℝ) : Real.exp (-(n*epgFL p τ b x)) = epfFloor b (p b) τ x ^ n := by
    rw [epgFL,mul_neg,neg_neg,Real.exp_nat_mul,Real.exp_log (epf_floor_pos ht _ _ _)]
  simpa only [hh] using h

lemma epg_ll_sum (p : ℕ → ℕ → ℝ) (τ : ℝ) (aux : Bool) (L b : ℕ) (x : ℝ) :
    ∑ k ∈ range L, epgLL aux p τ b ((b:ℝ)^k*x) =
      (24*epfRow b (p b) τ L x - epgMaskRow (epgMask aux) b L x) / 21 := by
  simp only [epgLL,epgFL,epgML,epfRow,epgMaskRow,mul_sum,sum_sub_distrib,← Finset.sum_div]

end EPGDenseLow

section EPGDensePoint
open Finset Filter
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L : ℕ} {τ x y δ ε : ℝ} {aux : Bool}
    {X Y Z : ℕ → ℝ}

lemma epg_good_mask (hh : epgGood p τ δ X Y Z L b x) (aux : Bool) :
    |epgMaskRow (epgMask aux) b L x - (if aux then Z b else Y b) * (L*Real.log b)| ≤
      δ * (L*Real.log b) := by
  cases aux
  · exact hh.2.1
  · exact hh.2.2

def epgPoint (aux : Bool) (b : ℕ) (X Y δ h : ℝ) : Prop :=
  21*h ≤ 21*(1-epgLow aux b)+24*X-Y+70*δ ∧
  h ≤ 1 - epgBeta aux b + Y + 3*δ

lemma epg_point_eventual (ht : epfTriple B p d τ) (h : b ∈ B) (hd : 0 < δ)
    (aux : Bool) :
    ∀ᶠ L : ℕ in atTop, ∀ X Y Z : ℕ → ℝ, (epgCommon p τ δ X Y Z L b).Nonempty →
      epgPoint aux b (X b) (if aux then Z b else Y b) δ
        (epgCap b L (epgCommon p τ δ X Y Z L b)) := by
  have hb : 1 < b := by have := epg_radix3 ht h; omega
  filter_upwards [(epg_low_log_rate ht h aux).cap hb hd,
    (epg_mask_rate_log ht h aux).cap hb hd] with L hl hm
  intro X Y Z hu
  let T := if aux then Z b else Y b
  constructor
  · have hh := hl _ hu ((24*X b - T + 25*δ)/21)
    have hg : epgCap b L (epgCommon p τ δ X Y Z L b) ≤
        1-epgLow aux b + (24*X b-T+25*δ)/21 + 2*δ := by
      apply hh
      intro i hi
      obtain ⟨hb,x,he,hx⟩ := (mem_filter.mp hi).2
      refine ⟨x,hb,he,?_⟩
      rw [epg_ll_sum]
      have h₁ := abs_le.mp hx.1
      have h₂ := abs_le.mp (epg_good_mask hx aux)
      unfold T
      linarith only [h₁,h₂]
    unfold T at hg
    linarith only [hg,hd]
  · have hh := hm _ hu (T+δ)
    have hg : epgCap b L (epgCommon p τ δ X Y Z L b) ≤
        1-epgBeta aux b + (T+δ) + 2*δ := by
      apply hh
      intro i hi
      obtain ⟨hb,x,he,hx⟩ := (mem_filter.mp hi).2
      refine ⟨x,hb,he,?_⟩
      change epgMaskRow (epgMask aux) b L x ≤ _
      unfold T
      linarith only [(abs_le.mp (epg_good_mask hx aux)).2]
    unfold T at hg
    linarith only [hg]

lemma epg_power_cap (hb : 1 < b) (ht : 0 < τ) (hd : 0 < δ) {z : ℝ} (hz : 0 ≤ z)
    (hr : epfRate b (fun x => epfFloor b (p b) τ x ^ n) z) :
    ∀ᶠ L : ℕ in atTop, ∀ X Y Z : ℕ → ℝ, 0 ≤ X b →
      epgCap b L (epgCommon p τ δ X Y Z L b) ≤ z + n*(X b + δ) + 2*δ := by
  filter_upwards [(epg_power_log_rate ht hr).cap hb hd] with L hL
  intro X Y Z hx
  rcases (epgCommon p τ δ X Y Z L b).eq_empty_or_nonempty with h|h
  · rw [epg_cap_zero h]; positivity
  apply hL _ h
  intro i hi
  obtain ⟨hb,x,he,hh⟩ := (mem_filter.mp hi).2
  refine ⟨x,hb,he,?_⟩
  rw [← mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  change epfRow b (p b) τ L x ≤ _
  linarith only [(abs_le.mp hh.1).2]

end EPGDensePoint

section EPGDenseActive
open Finset Filter
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L : ℕ} {τ x y δ ε : ℝ} {aux : Bool}
    {X Y Z : ℕ → ℝ}

lemma epg_triple_card (ht : epfTriple B p d τ) : Fintype.card B = 3 := by
  rw [Fintype.card_coe,ht.radices]
  rcases ht.last with rfl|rfl <;> norm_num

lemma epg_total_cap_le (A : epgAlph B L) : epgCostCap A ≤ 1 := by
  have hh := sum_le_sum (s:=univ) (fun i (_ : i ∈ (univ : Finset B)) =>
    epg_cap_le i.val L (A i))
  rw [sum_const,nsmul_eq_mul,card_univ,mul_one] at hh
  exact max_le zero_le_one (by linarith only [hh])

lemma epg_active_nonempty (ht : epfTriple B p d τ) {A : epgAlph B L}
    (h : 0 < epgCostCap A) (i : B) : (A i).Nonempty := by
  by_contra! h'
  have hg := sum_le_sum (s:=univ.erase i) (fun j _ => epg_cap_le j.val L (A j))
  rw [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem (mem_univ i),card_univ,
    epg_triple_card ht] at hg
  rw [epgCostCap,lt_max_iff,← add_sum_erase _ _ (mem_univ i),
    epg_cap_zero h',epg_triple_card ht] at h
  norm_num at h hg
  linarith

lemma epg_active_sum (ht : epfTriple B p d τ) (hd : 0 < δ) (hε : 210*δ ≤ ε)
    {A : epgAlph B L} {X Y : ℕ → ℝ} (aux : Bool) (h : 0 < epgCostCap A)
    (hh : ∀ i : B, epgPoint aux i (X i) (Y i) δ (epgCap i.val L (A i))) :
    21*epgCostCap A ≤ 24*(∑ b ∈ B, X b) - (∑ b ∈ B, Y b) -
      21*((∑ b ∈ B, epgLow aux b)-1) + ε ∧
    epgCostCap A ≤ 1 - (∑ b ∈ B, epgBeta aux b) + (∑ b ∈ B, Y b) + ε := by
  have h₁ := sum_le_sum (s:=univ) fun i _ => (hh i).1
  have h₂ := sum_le_sum (s:=univ) fun i _ => (hh i).2
  have he := (lt_max_iff.mp h).resolve_left (lt_irrefl _)
  rw [epgCostCap,max_eq_right he.le]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,
    epg_triple_card ht,Nat.cast_ofNat,sum_coe_sort B X,sum_coe_sort B Y,
    sum_coe_sort B (epgLow aux),sum_coe_sort B (epgBeta aux)] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂,hd,hε]

lemma epg_active_eventual (ht : epfTriple B p d τ) (hd : 0 < δ) (hε : 210*δ ≤ ε) :
    ∀ᶠ L : ℕ in atTop, ∀ X Y Z : ℕ → ℝ,
      epgActive B X Y Z ε (epgCostCap (epgCommonA B p τ δ X Y Z L)) := by
  have hg : ∀ᶠ L : ℕ in atTop, ∀ i : B, ∀ aux : Bool, ∀ X Y Z : ℕ → ℝ,
      (epgCommon p τ δ X Y Z L i).Nonempty →
      epgPoint aux i (X i) (if aux then Z i else Y i) δ
        (epgCap i L (epgCommon p τ δ X Y Z L i)) :=
    eventually_all.mpr fun i => eventually_all.mpr fun aux =>
      epg_point_eventual ht i.property hd aux
  filter_upwards [hg] with L hL
  intro X Y Z
  let A := epgCommonA B p τ δ X Y Z L
  refine ⟨le_max_left _ _,epg_total_cap_le _,?_⟩
  intro h
  have hn := epg_active_nonempty ht h
  have h₁ := epg_active_sum ht hd hε (X:=X) (Y:=Y) false h
    (fun i => hL i false X Y Z (hn i))
  have h₂ := epg_active_sum ht hd hε (X:=X) (Y:=Z) true h
    (fun i => hL i true X Y Z (hn i))
  exact ⟨h₁.1,h₂.1,h₁.2,h₂.2⟩

end EPGDenseActive

section EPGDenseLambda
open Finset Filter
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L : ℕ} {τ x y δ ε : ℝ} {aux : Bool}
    {X Y Z : ℕ → ℝ}

lemma epg_cap_two (ht : epfTriple B p d τ) (A : epgAlph B L)
    {i j : B} (h : i ≠ j) :
    epgCostCap A ≤ max 0 (epgCap i.val L (A i) + epgCap j.val L (A j) - 1) := by
  have hj : j ∈ (univ.erase i) := mem_erase.mpr ⟨h.symm,mem_univ _⟩
  have hg := sum_le_sum (s:=(univ.erase i).erase j) (fun k _ => epg_cap_le k.val L (A k))
  rw [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem hj,card_erase_of_mem (mem_univ i),
    card_univ,epg_triple_card ht] at hg
  rw [epgCostCap,← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ hj,
    epg_triple_card ht]
  apply max_le_max le_rfl
  norm_num at hg ⊢
  linarith only [hg]

lemma epg_lambda_eventual (hb : epfModel B p) (ht : epfTriple B p d τ)
    (hd : 0 < δ) (c : epgCoeff) :
    ∀ᶠ L : ℕ in atTop, ∀ X Y Z : ℕ → ℝ, (∀ b ∈ B, 0 ≤ X b) →
      epgCostCap (epgMixA hb c (epgCommonA B p τ δ X Y Z L)) ≤
        12*5.6*(X 81+X 4) + 340*δ := by
  have h₃ : 81 ∈ B := by rw [ht.radices]; simp
  have h₄ : 4 ∈ B := by rw [ht.radices]; simp
  let i : B := ⟨81,h₃⟩
  let j : B := ⟨4,h₄⟩
  have hij : i ≠ j := by intro h; exact (by decide : (81:ℕ) ≠ 4) (congrArg Subtype.val h)
  have he : 0 ≤ 1 - epfTwelve 4 := by norm_num [epfTwelve,epfSel]
  filter_upwards [epg_power_cap (p:=p) (by decide : 1 < 81) ht.floor_pos hd
      (by norm_num : (0:ℝ) ≤ 0.024) ht.small,
    epg_power_cap (p:=p) (by decide : 1 < 4) ht.floor_pos hd he ht.twelve4,
    epg_carried_cap (by decide : 1 < 81) c hd,
    epg_carried_cap (by decide : 1 < 4) c hd] with L hp hq hu hv
  intro X Y Z hx
  let U := epgCommon p τ δ X Y Z L
  let A := epgMixA hb c (epgCommonA B p τ δ X Y Z L)
  have h₁ : epgCap i L (A i) ≤ 12*(0.024+6*X 81)+170*δ := by
    refine (hu (U 81)).trans ?_
    have h := hp X Y Z (hx 81 h₃)
    unfold U
    norm_num at h
    linarith only [h,hd]
  have h₂ : epgCap j L (A j) ≤ 12*(0.020+12*X 4)+170*δ := by
    refine (hv (U 4)).trans ?_
    have h := hq X Y Z (hx 4 h₄)
    unfold U
    norm_num [epfTwelve,epfSel] at h
    linarith only [h,hd]
  refine (epg_cap_two ht A hij).trans ((epg_lambda
    (epg_cap_le _ _ _) (epg_cap_le _ _ _) h₁ h₂ (hx 81 h₃) (hx 4 h₄) (by positivity)).trans_eq ?_)
  ring

end EPGDenseLambda

section EPGDenseResult
open Finset Filter
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L : ℕ} {τ x y δ ε : ℝ} {aux : Bool}
    {X Y Z : ℕ → ℝ}

lemma epg_dense (hb : epfModel B p) (ht : epfTriple B p d τ) : epgDense B p τ := by
  intro ε he c
  let δ := ε/1000
  have hd : 0 < δ := by unfold δ; positivity
  have hε : 210*δ ≤ ε := by unfold δ; linarith only [he]
  refine ⟨δ,hd,?_⟩
  filter_upwards [eventually_ge_atTop 1,epg_active_eventual ht hd hε,
    epg_lambda_eventual hb ht hd c] with L hL ha hLam
  obtain ⟨C,hC,h⟩ := epg_alphabet_count hb hL (by positivity : 0 ≤ 12*δ)
    (by positivity : 0 < ε/2)
  refine ⟨C,hC,?_⟩
  intro X Y Z hX
  let A := epgCommonA B p τ δ X Y Z L
  refine ⟨epgCostCap A,ha X Y Z,?_⟩
  intro u v hu S hs ht'
  constructor
  · intro hh
    refine (h A u v hu S hs ht' (fun x hx => epg_reg_in hb hd (hh x hx))).trans ?_
    apply Real.exp_le_exp.mpr
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_right _ (epg_width_nn _ _)
    rw [epg_triple_card ht]
    unfold δ
    push_cast
    linarith only [he]
  · intro hh
    have hg (x : ℝ) (hx : x ∈ S) : epgIn hb (epgMixA hb c A) (12*δ) u v x := by
      obtain ⟨y,rfl,hy⟩ := hh x hx
      exact epg_reg_sum hb c hy
    refine (h _ _ _ hu S hs ht' hg).trans ?_
    apply Real.exp_le_exp.mpr
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_right _ (epg_width_nn _ _)
    rw [epg_triple_card ht]
    have hh' : epgCostCap (epgMixA hb c A) ≤ 12*5.6*(X 81+X 4)+340*δ := hLam X Y Z hX
    unfold δ at hh' ⊢
    push_cast
    linarith only [hh',he]

end EPGDenseResult

section EPGLiftSplit
open Finset
open scoped Classical
variable {α β : Type*} {K A : ℝ} {M : ℕ}

lemma epg_diam_count {S : Finset ℤ} (hK : 0 ≤ K)
    (h : ∀ x ∈ S, ∀ y ∈ S, |(x:ℝ)-y| ≤ K) : (S.card:ℝ) ≤ K+1 := by
  rcases S.eq_empty_or_nonempty with he|he
  · rw [he,card_empty,Nat.cast_zero]; positivity
  let a := S.min' he
  let b := S.max' he
  have ha : a ∈ S := S.min'_mem _
  have hb : b ∈ S := S.max'_mem _
  have hs : S ⊆ Icc a b := fun x hx => mem_Icc.mpr
    ⟨S.min'_le x hx,S.le_max' x hx⟩
  have hh : a ≤ b := S.min'_le _ hb
  have hn := card_le_card hs
  rw [Int.card_Icc] at hn
  have h' : (S.card:ℤ) ≤ b+1-a := by omega
  have h'' : (S.card:ℝ) ≤ b+1-a := by exact_mod_cast h'
  linarith only [h'',(abs_le.mp (h b hb a ha)).2]

lemma epg_split_int {S : Finset α} (Z : α → ℤ) (w : α → ℝ)
    (hK : 0 ≤ K) (hA : 0 ≤ A)
    (h : ∀ x ∈ S, ∀ y ∈ S, |(Z x:ℝ)-Z y| ≤ K)
    (hh : ∀ T ⊆ S, ∀ z : ℤ, (∀ x ∈ T, Z x = z) → ∑ x ∈ T, w x ≤ A) :
    ∑ x ∈ S, w x ≤ (K+1)*A := by
  have hc : ((S.image Z).card:ℝ) ≤ K+1 := by
    apply epg_diam_count hK
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact h a ha b hb
  rw [← sum_fiberwise_of_maps_to (g:=Z) (t:=S.image Z) (fun x hx => mem_image_of_mem Z hx)]
  refine (sum_le_sum (fun z hz => hh _ (filter_subset _ _) z
    (fun x hx => (mem_filter.mp hx).2))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc hA

lemma epg_floor_diam {x y : ℝ} (h : |x-y| ≤ K) :
    |(⌊x⌋:ℝ)-⌊y⌋| ≤ K+1 := by
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h,Int.floor_le x,Int.floor_le y,
    Int.lt_floor_add_one x,Int.lt_floor_add_one y]

lemma epg_lift_residue (hM : 0 < M) {x y : ℤ} (h : (x:ZMod M) = y)
    (h' : ⌊(x:ℝ)/M⌋ = ⌊(y:ℝ)/M⌋) : x = y := by
  by_contra hn
  have hh : |(x:ℝ)/M - (y:ℝ)/M| < 1 := by
    rw [abs_lt]
    constructor <;> linarith only [congrArg (fun z : ℤ => (z:ℝ)) h',Int.floor_le ((x:ℝ)/M),Int.floor_le ((y:ℝ)/M),
      Int.lt_floor_add_one ((x:ℝ)/M),Int.lt_floor_add_one ((y:ℝ)/M)]
  rw [← sub_div,abs_div,Nat.abs_cast,div_lt_one (by positivity)] at hh
  have hk : |x-y| < (M:ℤ) := by exact_mod_cast hh
  have hz : (M:ℤ) ∣ x-y :=
    Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff y x M).mp h.symm)
  exact hk.not_ge (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hn)) (by
    rcases abs_choice (x-y) with H|H
    · rwa [H]
    · rwa [H,dvd_neg]))

end EPGLiftSplit

section EPGLiftMoment
open Finset AddChar ZMod ComplexConjugate
open scoped Classical
variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    {M : ℕ} [NeZero M]

noncomputable def epgMean (M : ℕ) [NeZero M] (w : α → ℝ) (Z : α → ℤ) :=
  (∑ k : ZMod M, ‖epgWave w Z k‖) / M

noncomputable def epgMom (M m : ℕ) [NeZero M] (w : α → ℝ) (Z : α → ℤ) :=
  (∑ k : ZMod M, ‖epgWave w Z k‖^m) / M

lemma epg_mean_nonneg (M : ℕ) [NeZero M] (w : α → ℝ) (Z : α → ℤ) :
    0 ≤ epgMean M w Z :=
  div_nonneg (sum_nonneg (fun _ _ => norm_nonneg _)) (Nat.cast_nonneg _)

lemma epg_mom_nonneg (M m : ℕ) [NeZero M] (w : α → ℝ) (Z : α → ℤ) :
    0 ≤ epgMom M m w Z :=
  div_nonneg (sum_nonneg (fun _ _ => by positivity)) (Nat.cast_nonneg _)

lemma epg_mean_le {w : α → ℝ} (hw : ∀ i, 0 ≤ w i) (Z : α → ℤ) (S : Finset α)
    (z : ZMod M) (hz : ∀ x ∈ S, (Z x:ZMod M) = z) :
    ∑ x ∈ S, w x ≤ epgMean M w Z := by
  have hM := NeZero.pos M
  rw [epgMean,le_div_iff₀' (by positivity)]
  exact epg_mass_set hw Z S z hz

abbrev epgPair (α : Type*) (m : ℕ) := (Fin m → α) × (Fin m → α)

noncomputable def epgPairWt {m : ℕ} (w : α → ℝ) (x : epgPair α m) :=
  (∏ i, w (x.1 i)) * ∏ i, w (x.2 i)

def epgPairZ {m : ℕ} (Z : α → ℤ) (x : epgPair α m) :=
  (∑ i, Z (x.1 i)) - ∑ i, Z (x.2 i)

omit [Fintype α] in
lemma epg_pair_nonneg {m : ℕ} {w : α → ℝ} (hw : ∀ i, 0 ≤ w i) (x : epgPair α m) :
    0 ≤ epgPairWt w x :=
  mul_nonneg (prod_nonneg fun _ _ => hw _) (prod_nonneg fun _ _ => hw _)

lemma epg_wave_same (w : α → ℝ) (Z : α → ℤ) (m : ℕ) (k : ZMod M) :
    epgWave (fun x : Fin m → α => ∏ i, w (x i)) (fun x => ∑ i, Z (x i)) k =
      epgWave w Z k ^ m := by
  refine (epg_wave_prod (A:=fun _ : Fin m => α) (fun _ => w) (fun _ => Z) k).trans ?_
  rw [prod_const,card_univ,Fintype.card_fin]

lemma epg_wave_pair (w : α → ℝ) (Z : α → ℤ) (m : ℕ) (k : ZMod M) :
    epgWave (epgPairWt (m:=m) w) (epgPairZ Z) k = ((‖epgWave w Z k‖^(2*m):ℝ):ℂ) := by
  unfold epgPairWt epgPairZ
  let v (x : Fin m → α) := ∏ i, w (x i)
  let Y (x : Fin m → α) := ∑ i, Z (x i)
  simp only [sub_eq_add_neg]
  refine (epg_wave_add v v Y (fun x => -Y x) k).trans ?_
  rw [epg_wave_neg,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  unfold v Y
  rw [epg_wave_same,norm_pow,← pow_mul,mul_comm m 2]

lemma epg_pair_mean (M : ℕ) [NeZero M] (w : α → ℝ) (Z : α → ℤ) (m : ℕ) :
    epgMean M (epgPairWt (m:=m) w) (epgPairZ Z) = epgMom M (2*m) w Z := by
  simp only [epgMean,epgMom,epg_wave_pair,Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]

lemma epg_pair_moment (M : ℕ) [NeZero M] (w : α → ℝ) (Z : α → ℤ) (m : ℕ) :
    epgMassAt (epgPairWt (m:=m) w) (epgPairZ Z) (0 : ZMod M) = epgMom M (2*m) w Z := by
  have hM := NeZero.pos M
  rw [epgMom,eq_div_iff (by positivity),mul_comm]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,epg_mass_at,Complex.ofReal_sum]
  simp only [epg_wave_pair,zero_mul,neg_zero,map_zero_eq_one,mul_one]

end EPGLiftMoment

section EPGLiftRound
open Finset
open scoped Classical
variable {α : Type*} {M m : ℕ} {a D : ℝ} {w : α → ℝ} {X Y : α → ℤ}

lemma epg_pair_bound (h : ∀ i, |(X i:ℝ)| ≤ D) (x : epgPair α m) :
    |(epgPairZ X x:ℝ)| ≤ 2*m*D := by
  have hh (f : Fin m → α) : |∑ i, (X (f i):ℝ)| ≤ m*D := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (s:=univ) (fun i _ => h (f i))).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  rw [epgPairZ,Int.cast_sub,Int.cast_sum,Int.cast_sum]
  exact (abs_sub _ _).trans (by linarith only [hh x.1,hh x.2])

lemma epg_pair_err (h : ∀ i, |(Y i:ℝ) - a * X i| ≤ 1) (x : epgPair α m) :
    |(epgPairZ Y x:ℝ) - a * epgPairZ X x| ≤ 2*m := by
  have hh (f : Fin m → α) : |∑ i, ((Y (f i):ℝ) - a * X (f i))| ≤ m := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (s:=univ) (fun i _ => h (f i))).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_one]
  rw [epgPairZ,epgPairZ,Int.cast_sub,Int.cast_sub,Int.cast_sum,Int.cast_sum,Int.cast_sum,
    Int.cast_sum,mul_sub,mul_sum,mul_sum,sub_sub_sub_comm,← sum_sub_distrib,← sum_sub_distrib]
  exact (abs_sub _ _).trans (by linarith only [hh x.1,hh x.2])

lemma epg_pair_diff (ha : a ≠ 0) (h : ∀ i, |(Y i:ℝ) - a * X i| ≤ 1)
    {x y : epgPair α m} (he : epgPairZ Y x = epgPairZ Y y) :
    |(epgPairZ X x:ℝ) - epgPairZ X y| ≤ 4*m/|a| := by
  have hx := abs_le.mp (epg_pair_err h x)
  have hy := abs_le.mp (epg_pair_err h y)
  rw [he] at hx
  rw [le_div_iff₀' (abs_pos.mpr ha),← abs_mul,mul_sub,abs_le]
  constructor <;> linarith only [hx,hy]

lemma epg_pair_div (hM : 0 < M) (h : ∀ i, |(Y i:ℝ)| ≤ D*M) (x y : epgPair α m) :
    |(⌊(epgPairZ Y x:ℝ)/M⌋:ℝ) - ⌊(epgPairZ Y y:ℝ)/M⌋| ≤ 4*m*D+1 := by
  apply epg_floor_diam
  rw [← sub_div,abs_div,Nat.abs_cast,div_le_iff₀ (by positivity)]
  exact (abs_sub _ _).trans (by linarith only [epg_pair_bound h x,epg_pair_bound h y])

noncomputable def epgScaled (a : ℝ) (X : α → ℤ) (i : α) := ⌊a * X i⌋

noncomputable def epgRoundFee (m : ℕ) (a : ℝ) :=
  (4*m*(|a|+1)+1+1)*(4*m/|a|+1)

lemma epg_round_fee_nn (m : ℕ) (a : ℝ) : 0 ≤ epgRoundFee m a := by
  unfold epgRoundFee
  positivity

lemma epg_scaled_err (a : ℝ) (X : α → ℤ) (i : α) :
    |(epgScaled a X i:ℝ) - a * X i| ≤ 1 := by
  rw [epgScaled,abs_le]
  constructor <;> linarith only [Int.floor_le (a*X i),Int.lt_floor_add_one (a*X i)]

lemma epg_scaled_bound (hM : 0 < M) (h : ∀ i, |(X i:ℝ)| ≤ M) (a : ℝ) (i : α) :
    |(epgScaled a X i:ℝ)| ≤ (|a|+1)*M := by
  have hh := abs_add_le ((epgScaled a X i:ℝ) - a * X i) (a * X i)
  rw [sub_add_cancel,abs_mul] at hh
  linarith only [hh,epg_scaled_err a X i,
    mul_le_mul_of_nonneg_left (h i) (abs_nonneg a),show (1:ℝ) ≤ M by exact_mod_cast hM]

end EPGLiftRound

section EPGLiftCompare
open Finset
open scoped Classical
variable {α ι : Type*} [Fintype α] [Fintype ι] {M m : ℕ} [NeZero M]
    {a D : ℝ} {w : α → ℝ} {X : α → ℤ}

lemma epg_scaled_moment (ha : a ≠ 0) (hw : ∀ i, 0 ≤ w i) (h : ∀ i, |(X i:ℝ)| ≤ M)
    (m : ℕ) :
    epgMom M (2*m) w (epgScaled a X) ≤ epgRoundFee m a * epgMom M (2*m) w X := by
  let Y := epgScaled a X
  have hM := NeZero.pos M
  rw [← epg_pair_moment,epgMassAt,epgRoundFee,mul_assoc]
  have hp := epg_mom_nonneg M (2*m) w X
  refine epg_split_int (fun x => ⌊(epgPairZ Y x:ℝ)/M⌋) _ (by positivity) (by positivity)
    (fun x _ y _ => epg_pair_div hM (epg_scaled_bound hM h a) x y) ?_
  intro T ht z hz
  have hh (x : epgPair α m) (hx : x ∈ T) (y : epgPair α m) (hy : y ∈ T) :
      epgPairZ Y x = epgPairZ Y y :=
    epg_lift_residue hM ((mem_filter.mp (ht hx)).2.trans (mem_filter.mp (ht hy)).2.symm)
      ((hz x hx).trans (hz y hy).symm)
  refine epg_split_int (epgPairZ X) _ (by positivity) hp
    (fun x hx y hy => epg_pair_diff ha (epg_scaled_err a X) (hh x hx y hy)) ?_
  intro S _ t hs
  rw [← epg_pair_mean]
  exact epg_mean_le (epg_pair_nonneg hw) _ _ (t:ZMod M)
    (fun _ hx => congrArg Int.cast (hs _ hx))

lemma epg_prod_pow_sum (h : Nonempty ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∏ i, f i ≤ ∑ i, f i ^ Fintype.card ι := by
  obtain ⟨j,hj,h⟩ := exists_max_image univ f univ_nonempty
  have hh := prod_le_prod₀ (s:=univ) (fun i _ => hf i) h
  rw [prod_const,card_univ] at hh
  exact hh.trans (single_le_sum (f:=fun i => f i ^ Fintype.card ι)
    (fun i _ => pow_nonneg (hf i) _) hj)

lemma epg_mean_product [DecidableEq ι] (hi : Nonempty ι) (M : ℕ) [NeZero M]
    (w : α → ℝ) (Z : ι → α → ℤ) :
    epgMean M (fun x : ι → α => ∏ i, w (x i)) (fun x => ∑ i, Z i (x i)) ≤
      ∑ i, epgMom M (Fintype.card ι) w (Z i) := by
  simp only [epgMean,epgMom,← Finset.sum_div]
  rw [sum_comm (f:=fun i (k : ZMod M) => ‖epgWave w (Z i) k‖ ^ Fintype.card ι)]
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (Nat.cast_nonneg _)
  intro k _
  rw [epg_wave_prod (A:=fun _ : ι => α) (fun _ => w) Z,norm_prod]
  exact epg_prod_pow_sum hi _ (fun i => norm_nonneg _)

end EPGLiftCompare

section EPGLiftDigit
open Finset AddChar ZMod
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L : ℕ} {τ x y δ ε : ℝ} {M : ℕ} [NeZero M]

abbrev epgLiftX (b n : ℕ) := Fin n → Fin b

noncomputable def epgXWt (p : ℕ → ℕ → ℝ) {b n : ℕ} (x : epgLiftX b n) :=
  ∏ i, p b (x i).val

def epgXNum {b n : ℕ} (x : epgLiftX b n) : ℤ := epNatRay b x

noncomputable def epgLen (b n : ℕ) := (n:ℝ) * Real.log b

lemma epg_len_nn (b n : ℕ) : 0 ≤ epgLen b n :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg b)

lemma epg_xwt_nonneg (hb : epfModel B p) (h : b ∈ B) (x : epgLiftX b n) : 0 ≤ epgXWt p x :=
  prod_nonneg fun _ _ => hb.nonneg _ h _

lemma epg_xwt_sum (hb : epfModel B p) (h : b ∈ B) (n : ℕ) :
    ∑ x : epgLiftX b n, epgXWt p x = 1 := by
  refine (Fintype.prod_sum (fun _ : Fin n => fun z : Fin b => p b z.val)).symm.trans ?_
  simp only [Fin.sum_univ_eq_sum_range,hb.mass b h,prod_const_one]

lemma epg_xnum_bound (hb : 0 < b) (x : epgLiftX b n) :
    |(epgXNum x:ℝ)| ≤ (↑(b^n:ℕ):ℝ) := by
  rw [epgXNum,Int.cast_natCast,Nat.abs_cast]
  exact_mod_cast (epNatRay_lt hb x).le

lemma epg_xwt_atom (ht : epfTriple B p d τ) (hb : epfModel B p) (h : b ∈ B) (x : epgLiftX b n) :
    epgXWt p x ≤ Real.exp (-epfAtom b * epgLen b n) := by
  have ha := hb.radix b h
  have hh := prod_le_prod₀ (s:=univ) (fun i _ => hb.nonneg b h (x i).val)
    (fun i _ => ht.atom b h _ (x i).isLt)
  rw [prod_const,card_univ,Fintype.card_fin,Real.rpow_def_of_pos (by positivity : 0 < (b:ℝ)),
    ← Real.exp_nat_mul] at hh
  exact hh.trans_eq (congrArg Real.exp (by unfold epgLen; ring))

lemma epg_xdigit_wave (p : ℕ → ℕ → ℝ) (b : ℕ) (t : ℤ) (k : ZMod M) :
    epgWave (fun z : Fin b => p b z.val) (fun z => t * z.val) k =
      epfRay b (p b) ((k.val / (M:ℝ)) * t) := by
  rw [epf_ray_sum,← Fin.sum_univ_eq_sum_range,epgWave]
  apply sum_congr rfl
  intro i _
  rw [← epg_unit_grid,Int.cast_mul,Int.cast_natCast]
  congr 2
  ring

lemma epg_xwave (p : ℕ → ℕ → ℝ) (b n : ℕ) (k : ZMod M) :
    epgWave (fun x : epgLiftX b n => epgXWt p x) epgXNum k =
      ∏ j ∈ range n, epfRay b (p b) ((k.val / (M:ℝ)) * (b:ℝ)^j) := by
  unfold epgXNum
  simp only [epNatRay,epgXWt,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]
  refine (epg_wave_prod (A:=fun _ : Fin n => Fin b)
    (fun _ z => p b z.val) (fun j z => (b:ℤ)^j.val*z.val) k).trans ?_
  simp only [epg_xdigit_wave,Int.cast_pow,Int.cast_natCast]
  rw [Fin.prod_univ_eq_prod_range (fun j => epfRay b (p b) ((k.val / (M:ℝ)) * (b:ℝ)^j))]

end EPGLiftDigit

section EPGLiftScalar
open Finset Filter
open scoped Classical
variable {α ι : Type*} [Fintype α] [Fintype ι] {M m : ℕ} [NeZero M]
    {a D : ℝ} {w : α → ℝ} {X : α → ℤ}

noncomputable def epgRow (a : ι → ℝ) (X : α → ℤ) (x : ι → α) :=
  ∑ i, a i * X (x i)

def epgDiam {β : Type*} (Z : β → ℝ) (S : Finset β) (D : ℝ) :=
  ∀ x ∈ S, ∀ y ∈ S, |Z x - Z y| ≤ D

noncomputable def epgScaledRow (a : ι → ℝ) (X : α → ℤ) (x : ι → α) :=
  ∑ i, epgScaled (a i) X (x i)

omit [Fintype α] in
lemma epg_scaled_row_dist (a : ι → ℝ) (X : α → ℤ) (x : ι → α) :
    |(epgScaledRow a X x:ℝ) - epgRow a X x| ≤ Fintype.card ι := by
  rw [epgScaledRow,Int.cast_sum,epgRow,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (s:=univ) (fun i _ => epg_scaled_err (a i) X (x i))).trans_eq (by simp))

omit [Fintype α] in
lemma epg_scaled_row_gap (a : ι → ℝ) (X : α → ℤ) {x y : ι → α}
    (h : |epgRow a X x - epgRow a X y| ≤ D) :
    |(epgScaledRow a X x:ℝ) - epgScaledRow a X y| ≤ D+2*Fintype.card ι := by
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h,abs_le.mp (epg_scaled_row_dist a X x),
    abs_le.mp (epg_scaled_row_dist a X y)]

lemma epg_scalar_moments [DecidableEq ι] (hi : Nonempty ι)
    (M : ℕ) [NeZero M] (a : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hD : 0 ≤ D)
    {S : Finset (ι → α)} (h : epgDiam (epgRow a X) S D) :
    (∑ x ∈ S, ∏ i, w (x i)) ≤
      (D+2*Fintype.card ι+1)*∑ i, epgMom M (Fintype.card ι) w (epgScaled (a i) X) := by
  refine epg_split_int (epgScaledRow a X) _ (by positivity)
    (sum_nonneg (fun _ _ => epg_mom_nonneg _ _ _ _)) (fun x hx y hy =>
      epg_scaled_row_gap a X (h _ hx _ hy)) ?_
  intro T _ z hz
  refine le_trans ?_ (epg_mean_product hi M w (fun i => epgScaled (a i) X))
  exact epg_mean_le (fun _ => prod_nonneg (fun _ _ => hw _)) _ _ (z:ZMod M)
    (fun _ hx => congrArg Int.cast (hz _ hx))

lemma epg_moment_interpolation (M : ℕ) [NeZero M] (w : α → ℝ) (X : α → ℤ)
    (hm : 2 ≤ m) (hm' : m ≤ 12) {t : ℝ} (ht : 0 < t) :
    epgMom M m w X ≤ t^(m-2) * epgMom M 2 w X + epgMom M 12 w X / t^(12-m) := by
  have hh (z : ℝ) (hz : 0 ≤ z) : z^m ≤ t^(m-2) * z^2 + z^12/t^(12-m) := by
    rcases le_total z t with h|h
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz h (m-2))
        (sq_nonneg z))
      rw [← pow_add,Nat.sub_add_cancel hm]
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [le_div_iff₀ (by positivity)]
      refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le h _)
        (pow_nonneg hz m)) ?_
      rw [← pow_add,Nat.add_sub_of_le hm']
  have hg := sum_le_sum (s:=univ) (fun (k : ZMod M) _ =>
    hh ‖epgWave w X k‖ (norm_nonneg _))
  rw [sum_add_distrib,← mul_sum,← Finset.sum_div] at hg
  refine (div_le_div_of_nonneg_right hg (Nat.cast_nonneg (α:=ℝ) M)).trans_eq ?_
  unfold epgMom
  ring

end EPGLiftScalar

section EPGLiftGrid
open Finset Filter ComplexConjugate
open scoped Classical
variable {α : Type*} [Fintype α] {M : ℕ} [NeZero M]
    {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L : ℕ} {τ x y δ ε : ℝ}

lemma epg_second_diag (w : α → ℝ) (Z : α → ℤ)
    (hz : Function.Injective (fun i => (Z i:ZMod M))) :
    epgMom M 2 w Z = ∑ i, w i * w i := by
  let X (z : α × α) := Z z.1-Z z.2
  let W (z : α × α) := w z.1*w z.2
  have hh (k : ZMod M) : epgWave W X k = ((‖epgWave w Z k‖^2:ℝ):ℂ) := by
    refine (epg_wave_add w w Z (fun i => -Z i) k).trans ?_
    rw [epg_wave_neg,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hg (x y : α) : ((X (x,y):ZMod M) = 0) ↔ x=y := by
    dsimp only [X]
    rw [Int.cast_sub,sub_eq_zero]
    exact hz.eq_iff
  have hm : epgMassAt W X (0 : ZMod M) = ∑ i, w i * w i := by
    rw [epgMassAt,sum_filter,Fintype.sum_prod_type]
    simp only [hg,sum_ite_eq,mem_univ,ite_true,W]
  have hM := NeZero.pos M
  rw [← hm,epgMom,div_eq_iff (by positivity),mul_comm _ (M:ℝ)]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,epg_mass_at,Complex.ofReal_sum]
  simp only [hh,zero_mul,neg_zero,AddChar.map_zero_eq_one,mul_one]

lemma epg_grid_bound (hb : 1 < b) {F : ℝ → ℝ} {s : ℝ} (hr : epfRate b F (1-s))
    (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ _ : NeZero (b^n),
      (∑ k : ZMod (b^n), ∏ j ∈ range n, F (k.val/(↑(b^n:ℕ):ℝ)*(b:ℝ)^j)) /
        (↑(b^n:ℕ):ℝ) ≤ Real.exp (-(s-ε)*epgLen b n) := by
  obtain ⟨N,hN⟩ := hr ε he
  filter_upwards [eventually_ge_atTop N] with n hn
  intro hi
  obtain ⟨Z,hz,hm⟩ := hN n hn
  rw [Nat.cast_pow,epg_zmod_sum (fun k => ∏ j ∈ range n, F (k/(b:ℝ)^n*(b:ℝ)^j))]
  have hh (k : ℕ) (hk : k ∈ range (b^n)) : ∏ j ∈ range n, F (k/(b:ℝ)^n*(b:ℝ)^j) ≤ Z k :=
    by simpa only [add_zero] using (hz k (mem_range.mp hk)).2 0 le_rfl zero_le_one
  refine (div_le_div_of_nonneg_right ((sum_le_sum hh).trans hm) (by positivity)).trans_eq ?_
  rw [Real.rpow_def_of_pos (by positivity : 0 < (b:ℝ)),
    ← Real.exp_log (by positivity : 0 < (b:ℝ)^n),Real.log_pow,← Real.exp_sub]
  exact congrArg Real.exp (by unfold epgLen; ring)

lemma epg_x_second (ht : epfTriple B p d τ) (hb : epfModel B p)
    (h : b ∈ B) (n : ℕ) [NeZero (b^n)] :
    epgMom (b^n) 2 (fun x : epgLiftX b n => epgXWt p x) epgXNum ≤
      Real.exp (-epfAtom b*epgLen b n) := by
  have hb' : 0 < b := Nat.zero_lt_of_lt (hb.radix _ h)
  have hz : Function.Injective (fun x : epgLiftX b n => (epgXNum x : ZMod (b^n))) := by
    intro x y he
    have hh := congrArg ZMod.val he
    simp only [epgXNum,Int.cast_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (epNatRay_lt hb' _)] at hh
    exact epNatRay_inj hb' _ hh
  rw [epg_second_diag _ _ hz]
  have hh := sum_le_sum (s:=univ) (fun (x : epgLiftX b n) _ =>
    mul_le_mul_of_nonneg_left (epg_xwt_atom ht hb h x) (epg_xwt_nonneg hb h x))
  rw [← sum_mul,epg_xwt_sum hb h,one_mul] at hh
  exact hh

lemma epg_x_twelfth (ht : epfTriple B p d τ) (hb : epfModel B p)
    (h : b ∈ B) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ _ : NeZero (b^n),
      epgMom (b^n) 12 (fun x : epgLiftX b n => epgXWt p x) epgXNum ≤
        Real.exp (-(epfTwelve b-ε)*epgLen b n) := by
  filter_upwards [epg_grid_bound (hb.radix _ h) (ht.twelve _ h) he] with n hn
  intro hi
  simp only [epgMom,epg_xwave,norm_prod,← prod_pow]
  exact hn hi

end EPGLiftGrid

section EPGLiftInterp
open Finset Filter
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a s t τ ε : ℝ} {b n d m : ℕ}

noncomputable def epgGap (b : ℕ) := (epfTwelve b-epfAtom b)/10

noncomputable def epgSave (b m : ℕ) := epfAtom b + (m-2:ℝ)*epgGap b

lemma epg_gap_nn (b : ℕ) : 0 ≤ epgGap b ∧ 2*epgGap b ≤ epfAtom b := by
  unfold epgGap epfTwelve epfAtom epfSel
  split_ifs <;> norm_num

lemma epg_absorb (hb : 1 < b) (he : 0 < ε) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C ≤ Real.exp (ε*epgLen b n) := by
  filter_upwards [epg_long hb he C] with n hn
  exact hn.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

lemma epg_absorb_save (hb : 1 < b) (h : s<t) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*Real.exp (-t*epgLen b n) ≤ Real.exp (-s*epgLen b n) := by
  filter_upwards [epg_absorb hb (sub_pos.mpr h) C] with n hn
  refine (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  exact congrArg Real.exp (by ring)

lemma epg_scaled_interpolate (ht : epfTriple B p d τ) (hb : epfModel B p)
    (h : b ∈ B) (ha : a ≠ 0) (hm : 2 ≤ m) (hm' : m ≤ 12) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ _ : NeZero (b^n),
      epgMom (b^n) m (fun x : epgLiftX b n => epgXWt p x) (epgScaled a epgXNum) ≤
        Real.exp (-(epgSave b m-ε)*epgLen b n) := by
  have hp := hb.radix b h
  filter_upwards [epg_x_twelfth ht hb h (half_pos he),
    epg_absorb_save hp (show epgSave b m-ε < epgSave b m-ε/2 by linarith)
      (epgRoundFee 1 a + epgRoundFee 6 a)] with n hn hg
  intro hi
  let W := fun x : epgLiftX b n => epgXWt p x
  have hr (k : ℕ) := epg_scaled_moment ha (epg_xwt_nonneg hb h)
    (M:=b^n) (epg_xnum_bound (n:=n) (Nat.zero_lt_of_lt hp)) k
  have hr2 : epgMom (b^n) 2 W (epgScaled a epgXNum) ≤
      epgRoundFee 1 a * Real.exp (-epfAtom b*epgLen b n) :=
    (hr 1).trans (mul_le_mul_of_nonneg_left (epg_x_second ht hb h n) (epg_round_fee_nn 1 a))
  have hr12 : epgMom (b^n) 12 W (epgScaled a epgXNum) ≤
      epgRoundFee 6 a * Real.exp (-(epfTwelve b-ε/2)*epgLen b n) :=
    (hr 6).trans (mul_le_mul_of_nonneg_left (hn hi) (epg_round_fee_nn 6 a))
  refine (epg_moment_interpolation (b^n) W (epgScaled a epgXNum) hm hm'
    (Real.exp_pos (-epgGap b*epgLen b n))).trans (le_trans ?_ hg)
  rw [add_mul]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left hr2 (by positivity)).trans ?_
    rw [← Real.exp_nat_mul,mul_left_comm,← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (epg_round_fee_nn 1 a)
    rw [Nat.cast_sub hm,epgSave]
    push_cast
    linarith only [mul_nonneg he.le (epg_len_nn b n)]
  · refine (div_le_div_of_nonneg_right hr12 (by positivity)).trans_eq ?_
    rw [← Real.exp_nat_mul,mul_div_assoc,← Real.exp_sub,Nat.cast_sub hm',epgSave,epgGap]
    push_cast
    exact congrArg (_*·) (congrArg Real.exp (by ring))

end EPGLiftInterp

section EPGLiftRow
open Finset Filter
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a D τ ε : ℝ} {b n d m : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma epg_row_unique [Unique ι] (ht : epfTriple B p d τ) (hb : epfModel B p)
    (h : b ∈ B) {a : ι → ℝ} (ha : ∀ i, a i ≠ 0) (hD : 0 ≤ D)
    {S : Finset (ι → epgLiftX b n)} (hs : epgDiam (epgRow a epgXNum) S D) :
    (∑ x ∈ S, ∏ i, epgXWt p (x i)) ≤
      (D/|a default|+1)*Real.exp (-epfAtom b*epgLen b n) := by
  refine epg_split_int (fun x => epgXNum (x default)) _ (by positivity)
    (Real.exp_pos _).le ?_ ?_
  · intro x hx y hy
    rw [le_div_iff₀' (abs_pos.mpr (ha default)),← abs_mul,mul_sub]
    simpa only [epgRow,Fintype.sum_unique] using hs x hx y hy
  intro T _ z hz
  rcases T.eq_empty_or_nonempty with hT|⟨x,hx⟩
  · rw [hT,sum_empty]
    exact (Real.exp_pos _).le
  have hh : T = {x} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨hx,fun y hy => ?_⟩
    funext j
    rw [Subsingleton.elim j default]
    exact epNatRay_inj (Nat.zero_lt_of_lt (hb.radix _ h)) n
      (Int.ofNat_injective ((hz y hy).trans (hz x hx).symm))
  rw [hh,sum_singleton,Fintype.prod_unique]
  exact epg_xwt_atom ht hb h _

lemma epg_row_decay (ht : epfTriple B p d τ) (hb : epfModel B p)
    (h : b ∈ B) (hi : Nonempty ι) (hm : Fintype.card ι ≤ 12)
    {a : ι → ℝ} (ha : ∀ i, a i ≠ 0) (hD : 0 ≤ D)
    {g : ℝ} (hg : g=0 ∨ g=epgGap b) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset (ι → epgLiftX b n), epgDiam (epgRow a epgXNum) S D →
      (∑ x ∈ S, ∏ i, epgXWt p (x i)) ≤
        Real.exp (-(epfAtom b + (Fintype.card ι-2:ℝ)*g-ε)*epgLen b n) := by
  have hp := hb.radix b h
  have hc : 0 < Fintype.card ι := Fintype.card_pos
  by_cases hu : Fintype.card ι=1
  · obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hu
    have hg' : 0 ≤ g := hg.elim (fun h => h.ge) (fun h => h.symm ▸ (epg_gap_nn b).1)
    have h' : (epfAtom b + (Fintype.card ι-2:ℝ)*g-ε) < epfAtom b := by
      rw [hu,Nat.cast_one]
      linarith
    filter_upwards [epg_absorb_save hp h' (D/|a default|+1)] with n hn
    exact fun S hs => (epg_row_unique ht hb h ha hD hs).trans hn
  have hm' : 2 ≤ Fintype.card ι := by omega
  have hh : (epfAtom b + (Fintype.card ι-2:ℝ)*g-ε) < epgSave b (Fintype.card ι) - ε/2 := by
    have hg' : g ≤ epgGap b := hg.elim (fun h => h.le.trans (epg_gap_nn b).1) (fun h => h.le)
    have h2 : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast hm'
    unfold epgSave
    linarith only [he,mul_le_mul_of_nonneg_left hg' (sub_nonneg.mpr h2)]
  filter_upwards [epg_absorb_save hp hh ((D+2*Fintype.card ι+1)*Fintype.card ι),
    eventually_all.mpr (fun i => epg_scaled_interpolate ht hb h (ha i) hm' hm (half_pos he))]
    with n hn hX
  intro S hs
  have : NeZero (b^n) := ⟨by positivity⟩
  refine (epg_scalar_moments hi (b^n) a (epg_xwt_nonneg hb h) hD hs).trans
    (le_trans ?_ hn)
  have hy := sum_le_sum (s:=univ) (fun i _ => hX i (inferInstance : NeZero (b^n)))
  rw [sum_const,card_univ,nsmul_eq_mul] at hy
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hy (by positivity)

end EPGLiftRow

section EPGLiftFiber
open Finset Filter
open scoped Classical
variable {α β γ ι : Type*} {A B : ℝ}

lemma epg_mass_product [DecidableEq β] [DecidableEq γ]
    {l : α → β} {r : α → γ} (hi : ∀ x y, l x = l y → r x = r y → x=y)
    {w : α → ℝ} {a : β → ℝ} {b : γ → ℝ} (ha : ∀ i, 0 ≤ a i) (hB : 0 ≤ B)
    (hw : ∀ x, w x = a (l x)*b (r x))
    {S : Finset α} (hl : ∑ i ∈ S.image l, a i ≤ A)
    (hr : ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, l x = l y) → ∑ i ∈ T.image r, b i ≤ B) :
    ∑ i ∈ S, w i ≤ A*B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl hB)
  rw [← sum_fiberwise_of_maps_to (g:=l) (t:=S.image l) (fun x hx => mem_image_of_mem l hx),
    sum_mul]
  refine sum_le_sum ?_
  intro z _
  have hh (x : α) (hx : x ∈ S.filter (fun y => l y=z)) : l x = z := (mem_filter.mp hx).2
  have he (x : α) (hx : x ∈ S.filter (fun y => l y=z)) (y : α)
      (hy : y ∈ S.filter (fun y => l y=z)) : l x=l y := (hh _ hx).trans (hh _ hy).symm
  have h := hr _ (filter_subset _ _) he
  rw [sum_image (fun x hx y hy => hi x y (he _ hx _ hy))] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (ha z))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun x hx => by rw [hw,hh x hx])

def epgRestrict (J : ι → Prop) (x : ι → α) := fun j : {i // J i} => x j.val

lemma epg_restrict_inj (J : ι → Prop) (x y : ι → α)
    (h : epgRestrict J x = epgRestrict J y)
    (h' : epgRestrict (fun i => ¬J i) x = epgRestrict (fun i => ¬J i) y) :
    x=y := by
  funext i
  by_cases hi : J i
  · exact congrFun h ⟨i,hi⟩
  · exact congrFun h' ⟨i,hi⟩

lemma epg_restrict_card [Fintype ι] (J : ι → Prop) [DecidablePred J] :
    Fintype.card {i // J i} + Fintype.card {i // ¬J i} = Fintype.card ι := by
  simpa only [sum_const,card_univ,smul_eq_mul,Nat.cast_id,mul_one] using
    Fintype.sum_subtype_add_sum_subtype J (fun _ => (1:ℕ))

lemma epg_mass_columns [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (J : ι → Prop) [DecidablePred J] (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (hB : 0 ≤ B)
    {S : Finset (ι → α)}
    (hl : (∑ x ∈ S.image (epgRestrict J), ∏ i, w (x i)) ≤ A)
    (hr : ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, epgRestrict J x = epgRestrict J y) →
      (∑ x ∈ T.image (epgRestrict (fun i => ¬J i)), ∏ i, w (x i)) ≤ B) :
    (∑ x ∈ S, ∏ i, w (x i)) ≤ A*B := by
  refine epg_mass_product (epg_restrict_inj J) ?_ hB ?_ hl hr
  · exact fun x => prod_nonneg (fun i _ => hw _)
  · exact fun x => (Fintype.prod_subtype_mul_prod_subtype J (fun i => w (x i))).symm

lemma epg_all_mass [Fintype α] [Fintype ι] [DecidableEq ι] (w : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ∑ i, w i = 1) (S : Finset (ι → α)) :
    (∑ x ∈ S, ∏ i, w (x i)) ≤ 1 := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun x _ _ => prod_nonneg (fun _ _ => hw _))).trans_eq ?_
  rw [← Fintype.prod_sum (fun _ : ι => w)]
  simp [h]

end EPGLiftFiber
