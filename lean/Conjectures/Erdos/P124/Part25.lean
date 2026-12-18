import Conjectures.Erdos.P124.Part24
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section EPFCodes
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b k n m L u v : ℕ} {τ δ x y : ℝ}
    {W : epfTables B L}

def epfDepths (B : Finset ℕ) (L u v : ℕ) (b : B) := epfDepth L b.val u v
noncomputable def epfSlopes (B : Finset ℕ) (L u v : ℕ) (b : B) := epfSlope L b.val u v

abbrev epfCodes (B : Finset ℕ) (L u v : ℕ) :=
  epASWord (epfAlphabet B L) (epfDepths B L u v)

noncomputable def epfCode (hb : epfModel B p) (L u v : ℕ) (x : ℝ) :
    epfCodes B L u v :=
  fun b => epfRead (b.val^L) (epf_pow_radix (hb.radix _ b.2) L)
    (epfDepth L b.val u v) (epfQ b.val u*x)

noncomputable def epfStarts (B : Finset ℕ) (u : ℕ) (x : ℝ) (b : B) : ℤ :=
  ⌊(epfQ b.val u:ℝ)*x⌋

noncomputable def epfRows (B : Finset ℕ) (L u v : ℕ) (W : epfTables B L) :
    ∀ b : B, Fin (epfDepths B L u v b) → epfAlphabet B L b → ℝ :=
  fun b _ => W b

lemma epf_B_nonempty (hb : epfModel B p) : B.Nonempty := by
  by_contra! h
  have hh := hb.gcd
  simp [h] at hh

noncomputable def epfCoord (B : Finset ℕ) (L u v : ℕ) (i : B)
    (z z' : epfCodes B L u v) :=
  epfSlopes B L u v i *
    (epScalarVal (epfRad B L i) (fun d : epfAlphabet B L i => (d.val:ℝ)) (z i) -
      epScalarVal (epfRad B L i) (fun d : epfAlphabet B L i => (d.val:ℝ)) (z' i))

lemma epf_coord_close (hb : epfModel B p) (hL : 1 ≤ L) (hu : u ≤ v)
    (i : B) (h : epfStarts B u x = epfStarts B u y) :
    |epfCoord B L u v i (epfCode hb L u v x) (epfCode hb L u v y) - 2^v*(x-y)| < 1 :=
  epf_slope_diff hL (hb.radix _ i.2) hu (congrFun h i)

lemma epf_code_inj (hb : epfModel B p) (hL : 1 ≤ L) (hu : u ≤ v) {S : Finset ℝ}
    (hs : epfSep v S) (ht : ∀ x ∈ S, ∀ y ∈ S, epfStarts B u x = epfStarts B u y) :
    Set.InjOn (epfCode hb L u v) S := by
  intro x hx y hy he
  by_contra hn
  obtain ⟨b,hb'⟩ := epf_B_nonempty hb
  have hh := epf_coord_close hb hL hu ⟨b,hb'⟩ (ht x hx y hy)
  rw [he,epfCoord,sub_self,mul_zero,zero_sub,abs_neg,abs_mul,abs_pow,abs_of_pos zero_lt_two,
    mul_comm] at hh
  exact (hs x hx y hy hn).not_ge hh.le

lemma epf_code_strip (hb : epfModel B p) (hL : 1 ≤ L) (hu : u ≤ v)
    {S : Finset ℝ} (ht : ∀ x ∈ S, ∀ y ∈ S, epfStarts B u x = epfStarts B u y)
    (i j : B) (z) (hz : z ∈ S.image (epfCode hb L u v))
    (z') (hz' : z' ∈ S.image (epfCode hb L u v)) :
    |epfCoord B L u v i z z' - epfCoord B L u v j z z'| ≤ 2 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz'
  have h₁ := abs_lt.mp (epf_coord_close hb hL hu i (ht x hx y hy))
  have h₂ := abs_lt.mp (epf_coord_close hb hL hu j (ht x hx y hy))
  rw [abs_le]
  constructor <;> linarith

lemma epf_code_weight (hb : epfModel B p) (hL : epfStrictGrid B p τ δ L W)
    (ht : 0 < τ) (ht' : τ ≤ 1) (hd : δ ≤ 1) (u v : ℕ) (x : ℝ) :
    Real.exp (-(1-δ)*(epfPrice B p τ u v x + B.card*(L*(-Real.log τ)))) ≤
      epASWt (epfRows B L u v W) (epfCode hb L u v x) := by
  rw [epf_price_rows hb,← nsmul_eq_mul,← sum_const,← sum_add_distrib,mul_sum,Real.exp_sum]
  conv_lhs => rw [← prod_attach,attach_eq_univ]
  apply prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
  intro b _
  have he := epf_read_price (epf_pow_radix (hb.radix _ b.2) L)
    (hL.major b _) ((epfQ b u:ℝ)*x) (epfDepth L b u v)
  refine le_trans ?_ he
  rw [Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left (epf_row_pad hL.pos ht ht' _ _ _ _ _)
    (neg_nonpos.mpr (sub_nonneg.mpr hd))

end EPFCodes

section EPFClass
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b k n m L u v : ℕ} {τ δ x y ε : ℝ}
    {W : epfTables B L}

lemma epf_block_line (hb : epfModel B p) (hL : epfStrictGrid B p τ δ L W)
    (he : 0 < ε) :
    ∃ C : ℝ, ∀ u v : ℕ, u ≤ v → ∀ S : Finset ℝ, epfSep v S →
    (∀ x ∈ S, ∀ y ∈ S, epfStarts B u x = epfStarts B u y) →
    ∑ x ∈ S, epASWt (epfRows B L u v W) (epfCode hb L u v x) ≤
      Real.exp (C + ε * ((v-u:ℕ):ℝ)) := by
  let K := 2+∑ b ∈ B,(b:ℝ)^(L+1)
  have hk : 2 ≤ K := le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)
  have hk' : (1:ℝ) ≤ K := by linarith
  have hh (i : B) : (i.val:ℝ)^(L+1) ≤ K :=
    (single_le_sum (f:=fun a : ℕ => (a:ℝ)^(L+1)) (fun _ _ => by positivity) i.2).trans
      (le_add_of_nonneg_left zero_le_two)
  obtain ⟨C,hC⟩ := hL.bound ε K he hk'
  obtain ⟨r,hr⟩ := epf_B_nonempty hb
  let l : B := ⟨r,hr⟩
  refine ⟨C,fun u v huv S hs ht => ?_⟩
  let H := ((v-u:ℕ):ℝ)*Real.log 2
  have hh' : 0 ≤ H := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
  have hn (i : B) : |epfDepths B L u v i * Real.log (epfRad B L i) - H| ≤ K :=
    (epf_depth_log hL.pos (hb.radix _ i.2) huv).trans (hh i)
  have hq (i : B) : K⁻¹ ≤ |epfSlopes B L u v i| ∧ |epfSlopes B L u v i| ≤ K := by
    obtain ⟨h₁,h₂⟩ := epf_slope hL.pos (hb.radix _ i.2) huv
    have hp : (0:ℝ) < i.val := by exact_mod_cast (show 0 < i.val by have := hb.radix _ i.2; omega)
    rw [epfSlopes,abs_of_pos ((by positivity : 0 < ((i.val:ℝ)^(L+1))⁻¹).trans_le h₁)]
    have hinv := one_div_le_one_div_of_le (by positivity) (hh i)
    rw [one_div,one_div] at hinv
    exact ⟨hinv.trans h₁,h₂.trans hk'⟩
  rw [← sum_image (epf_code_inj hb hL.pos huv hs ht)]
  refine le_trans (hC H hh' _ hn _ hq (epfRows B L u v W) (fun _ _ => rfl) l _
    (fun z hz y hy i => (epf_code_strip hb hL.pos huv ht i l z hz y hy).trans hk)) ?_
  rw [zero_add,Real.exp_le_exp]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_two_lt_d9])) he.le) _

lemma epf_block_class (hb : epfModel B p) (hL : epfStrictGrid B p τ δ L W)
    (ht : 0 < τ) (ht' : τ ≤ 1) (hd : δ ≤ 1) (he : 0 < ε) :
    ∃ C : ℝ, ∀ u v : ℕ, u ≤ v → ∀ S : Finset ℝ, epfSep v S →
    (∀ x ∈ S, ∀ y ∈ S, epfStarts B u x = epfStarts B u y) →
    ∑ x ∈ S, Real.exp (-(1-δ)*epfPrice B p τ u v x) ≤
      Real.exp (C + ε * ((v-u:ℕ):ℝ)) := by
  obtain ⟨C,hC⟩ := epf_block_line hb hL he
  let D := (1-δ) * (B.card*(L*(-Real.log τ)))
  refine ⟨D+C, fun u v hu S hs h => ?_⟩
  rw [add_assoc,Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hC u v hu S hs h) (Real.exp_pos _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (epf_code_weight hb hL ht ht' hd u v x) (Real.exp_pos D).le)
  rw [← Real.exp_add]
  unfold D
  congr 1
  ring

end EPFClass

section EPFTags
open Finset
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b k n m L u v : ℕ} {τ δ x y ε : ℝ}
    {W : epfTables B L}

def epfSpan (u : ℕ) (S : Finset ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, |x-y| * 2^u ≤ 2

def epfSlotTable (B : Finset ℕ) : Finset (B → ℤ) :=
  Fintype.piFinset fun b => Icc (-(2*(b.val:ℤ)+1)) (2*b.val+1)

lemma epf_start_tag (hb : epfModel B p) {x y : ℝ} (h : |x-y| * 2^u ≤ 2) :
    epfStarts B u x - epfStarts B u y ∈ epfSlotTable B := by
  refine Fintype.mem_piFinset.mpr fun b => mem_Icc.mpr ?_
  have hq := epfQ_lt_real (hb.radix _ b.2) u
  have hh : |(epfQ b u:ℝ)*x-epfQ b u*y| ≤ 2*b.val := by
    rw [← mul_sub,abs_mul,Nat.abs_cast]
    have h₁ := mul_le_mul_of_nonneg_right hq.le (abs_nonneg (x-y))
    have h₂ := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) b.val)
    linarith
  have h₁ := Int.floor_le ((epfQ b u:ℝ)*x)
  have h₂ := Int.floor_le ((epfQ b u:ℝ)*y)
  have h₃ := Int.lt_floor_add_one ((epfQ b u:ℝ)*x)
  have h₄ := Int.lt_floor_add_one ((epfQ b u:ℝ)*y)
  rw [Pi.sub_apply,epfStarts,epfStarts]
  rw [abs_le] at hh
  constructor
  · exact_mod_cast (show -(2*(b.val:ℝ)+1) ≤ (⌊(epfQ b u:ℝ)*x⌋:ℝ) - ⌊(epfQ b u:ℝ)*y⌋ by linarith)
  · exact_mod_cast (show (⌊(epfQ b u:ℝ)*x⌋:ℝ) - ⌊(epfQ b u:ℝ)*y⌋ ≤ 2*b.val+1 by linarith)

def epfDense (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (τ δ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧ ∀ u v : ℕ, u ≤ v →
    ∀ S : Finset ℝ, epfSep v S → epfSpan u S →
      ∑ x ∈ S, Real.exp (-(1-δ)*epfPrice B p τ u v x) ≤
        Real.exp (C + ε * ((v-u:ℕ):ℝ))

lemma epf_block_dense (hb : epfModel B p) (hL : epfStrictGrid B p τ δ L W)
    (ht : 0 < τ) (ht' : τ ≤ 1) (hd : δ ≤ 1) : epfDense B p τ δ := by
  intro ε he
  obtain ⟨C,hC⟩ := epf_block_class hb hL ht ht' hd he
  let T := epfSlotTable B
  let H := max 1 (C + T.card)
  refine ⟨H,le_max_left _ _,fun u v hu S hs h => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl|⟨y,hy⟩
  · rw [sum_empty]
    positivity
  let f := fun x => epfStarts B u x - epfStarts B u y
  have hh (x : ℝ) (hx : x ∈ S) : f x ∈ T := epf_start_tag hb (h x hx y hy)
  rw [← sum_fiberwise_of_maps_to hh]
  refine le_trans (b:=∑ _ ∈ T,Real.exp (C+ε*((v-u:ℕ):ℝ))) ?_ ?_
  · apply sum_le_sum
    intro z _
    apply hC u v hu _ (hs.subset (filter_subset _ _))
    intro x hx a ha
    exact sub_left_injective
      ((mem_filter.mp hx).2.trans (mem_filter.mp ha).2.symm)
  · rw [sum_const,nsmul_eq_mul]
    have h₁ : (T.card:ℝ) ≤ Real.exp T.card := by linarith [Real.add_one_le_exp (T.card:ℝ)]
    refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    have h₂ : C+T.card ≤ H := le_max_right _ _
    linarith

lemma epf_dense_of_strict (hb : epfModel B p) (hs : epfStrict B p) :
    ∃ τ δ : ℝ, 0 < τ ∧ τ < 1 ∧ 0 < δ ∧ δ < 1 ∧ epfDense B p τ δ := by
  obtain ⟨τ,δ,L,W,ht,ht',hd,hd',hw⟩ := epf_block_exists hb (epf_line_engine _) hs
  exact ⟨τ,δ,ht,ht',hd,hd',epf_block_dense hb hw ht ht'.le hd'.le⟩

end EPFTags

section EPFStart
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {i a j s K v N L m : ℕ}
    {A : ℕ → ℝ} {full : Bool}

lemma epf_start (hb : epfModel B p) (ha : epfMeans A) (ht : epfTrials B p i A)
    (hj : a ≤ j) (hs : j+6 ≤ s) (hv : s ≤ v) (hi : i ≤ v) (hn : v ≤ N)
    (hf : full = true → a = 0) (hk : epfIgnition B a s v K)
    (hg : 0 < epfGain A full a j)
    (hc : 2^108 * ((2:ℝ)^j / 2^s) * epfMax A s ≤ epfGain A full a j) (L : ℕ) :
    ∃ m ≥ L, ∃ (G : ℕ → epfG m → ℝ) (T : epfG m → ℂ),
      epfInput B p i a K v N m (epfGain A full a j / 2) A G T := by
  let D := epfGain A full a j
  let ε := D / (8 * epfMax A N)
  have he : 0 < ε := div_pos hg (mul_pos (by norm_num) (epf_max_pos ha _))
  have hd : D ≤ epfMax A N :=
    (epf_gain_le ha full a j).trans (epf_max_ge A (by omega))
  have hε : ε * epfMax A N = D/8 := by
    dsimp [ε]
    have := epf_max_pos ha N
    field_simp
  have hε' : ε ≤ 1 := by
    dsimp [ε]
    have h := epf_max_pos ha N
    apply (div_le_one (by positivity)).mpr
    linarith
  obtain ⟨m,hm,G,hG,h⟩ := ht N (hi.trans hn) ε he (max L (N+6))
  have hu (u) (h' : u ≤ N) : epfMean u (G i) ≤ 2 * epfMax A u := by
    have hh := (abs_le.mp (h u h')).2
    have hh' := mul_le_mul_of_nonneg_right hε' (ha.pos u).le
    linarith [epf_max_ge A (le_refl u)]
  have he' (u) (h' : u ≤ N) : |epfMean u (G i) - A u| ≤ D/8 :=
    (h u h').trans ((mul_le_mul_of_nonneg_left (epf_max_ge A h') he.le).trans hε.le)
  let T : epfG m → ℂ := fun t => epfAnn full a j s (-t)
  refine ⟨m,by omega,G,T,⟨by omega,hG,?_,?_,?_,?_,?_⟩⟩
  · intro u h₁ h₂
    exact epf_stable_ann hj hs (hv.trans h₁) (by omega) _
  · intro u h₁ h₂
    refine (epf_cyclic_budget hb hG (hi.trans h₁) h₂ (by omega)).trans ?_
    rw [epfInit,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [hu u h₂]
  · refine le_trans ?_ (epf_ann_sum hj hs (by omega) (hG.nn i) full)
    have h₁ := (abs_le.mp (he' j (by omega))).1
    have h₂ := (abs_le.mp (he' a (by omega))).2
    have h₃ : 2^103 * ((2:ℝ)^j/2^s) * epfMean s (G i) ≤ D/8 := by
      have hh := mul_le_mul_of_nonneg_left (hu s (by omega))
        (by positivity : 0 ≤ (2:ℝ)^103 * (2^j/2^s))
      have hc' : 2^108 * ((2:ℝ)^j / 2^s) * epfMax A s ≤ D := hc
      have hp : 0 < D := hg
      linarith
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change D/2 ≤ _
    have hd' : 0 < D := hg
    unfold epfAim
    have hD : D = A j - (if full then 0 else A a) := rfl
    split_ifs at hD ⊢ <;> linarith only [h₁,h₂,h₃,hD,hG.zero,hd']
  · intro t hT
    exact (epf_ann_small hj hs (by omega) hf hT).1
  · intro t hT
    obtain ⟨h₁,h₂⟩ := epf_ann_small hj hs (by omega) hf hT
    exact hk (epfAngle t) (epf_angle_half t) h₁ h₂

end EPFStart

section EPFVariation
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b k n m v : ℕ} {τ x y A : ℝ}

lemma epf_ray_shift (hb : epfModel B p) (h : b ∈ B) (hn : b^n ≤ 2^(v+1))
    (t z : epfG m) :
    ‖epfRay b (p b) ((b:ℝ)^n*epfAngle (t+z))‖ ≤
      ‖epfRay b (p b) ((b:ℝ)^n*epfAngle t)‖ +
      16 * b * (2^v / (2:ℝ)^m * epfLen z) := by
  let C := 16 * (b:ℝ) * (2^v / (2:ℝ)^m * epfLen z)
  have he (i : Fin b) :
      ‖stdAddChar ((↑(i.val*b^n):epfG m)*(t+z)) -
         stdAddChar ((↑(i.val*b^n):epfG m)*t)‖ ≤ C := by
    let a : epfG m := ↑(i.val*b^n)
    change ‖stdAddChar (a*(t+z))-stdAddChar (a*t)‖ ≤ C
    rw [mul_add,map_add_eq_mul,← mul_sub_one,norm_mul,epf_char_norm,one_mul]
    refine (epf_char_chord _).2.trans ?_
    have h₁ : epfLen a ≤ (b:ℝ)*2^(v+1) :=
      (epf_len_cast _).trans (by exact_mod_cast Nat.mul_le_mul i.isLt.le hn)
    have h₂ := (epf_len_mul a z).trans (mul_le_mul_of_nonneg_right h₁ (epf_len_nonneg z))
    push_cast
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂
      (by positivity : (0:ℝ) ≤ 8)) (by positivity : (0:ℝ) ≤ 2^m)) ?_
    dsimp [C]
    rw [pow_succ]
    exact le_of_eq (by ring)
  rw [epf_ray_char,epf_ray_char]
  refine (norm_le_norm_sub_add _ (∑ i : Fin b, (p b i:ℂ)*stdAddChar ((↑(i.val*b^n):epfG m)*t))).trans ?_
  rw [← sum_sub_distrib,add_comm]
  apply add_le_add_right
  refine (norm_sum_le _ _).trans ?_
  have hsum : ∑ i : Fin b, p b i = 1 := by rw [Fin.sum_univ_eq_sum_range,hb.mass _ h]
  refine le_trans (b:=∑ i : Fin b, p b i * C) ?_ ?_
  · apply sum_le_sum
    intro i _
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hb.nonneg _ h _)]
    exact mul_le_mul_of_nonneg_left (he i) (hb.nonneg _ h _)
  · rw [← sum_mul,hsum,one_mul]

lemma epf_shift_scale (ht : 0 < τ) (ha : τ ≤ A) (hx : 0 ≤ x) (hb : 1 ≤ y)
    (hk : 32*y ≤ k*τ) :
    min 1 (A + 16*y*x) ≤ A * ((1+2*x)/(1+x))^k := by
  have hp := ht.trans_le ha
  have he : (1+2*x)/(1+x) = 1+x/(1+x) := by field_simp; ring
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_add_mul_le_pow
    (le_trans (by norm_num : (-2:ℝ) ≤ 0) (by positivity)) k) hp.le)
  have h : 32*y ≤ A*k := hk.trans (by rw [mul_comm]; gcongr)
  have h' : (32*y)*(x/(1+x)) ≤ A*k*(x/(1+x)) := by gcongr
  rcases le_total x 1 with h₁|h₁
  · have hh : x/2 ≤ x/(1+x) := by gcongr; linarith
    have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 32*y by positivity)
    exact (min_le_right _ _).trans (by linarith)
  · have hh : 1/2 ≤ x/(1+x) := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 32*y by positivity)
    exact (min_le_left _ _).trans (by linarith)

end EPFVariation

section EPFVary
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b k n m u v : ℕ} {τ : ℝ}

noncomputable def epfW (v : ℕ) (z : epfG m) := epfWt (2^v/(2:ℝ)^m) z

lemma epfW_one (v : ℕ) (z : epfG m) : 1 ≤ epfW v z := epf_wt_one (by positivity) z

lemma epfW_mono (z : epfG m) : Monotone (fun v => epfW v z) := by
  intro u v huv
  apply epf_wt_mono
  gcongr; norm_num

lemma epfW_ratio (v : ℕ) (z : epfG m) : 1 ≤ epfW (v+1) z / epfW v z :=
  (one_le_div (one_pos.trans_le (epfW_one v z))).mpr (epfW_mono z (by omega))

lemma epf_slot_floor (hb : epfModel B p) (h : b ∈ B) (hn : b^n ≤ 2^(v+1))
    (ht : 0 < τ) (ht' : τ ≤ 1) (hk : 32*(b:ℝ) ≤ k*τ) (t z : epfG m) :
    epfFloor b (p b) τ ((b:ℝ)^n*epfAngle (t+z)) ≤
      epfFloor b (p b) τ ((b:ℝ)^n*epfAngle t) * (epfW (v+1) z/epfW v z)^k := by
  have hw : epfW (v+1) z = 1+2*(2^v/(2:ℝ)^m * epfLen z) := by
    rw [epfW,epfWt,pow_succ]
    ring
  rw [hw]
  refine le_trans ?_ (epf_shift_scale ht (le_max_left τ ‖epfRay b (p b)
    ((b:ℝ)^n*epfAngle t)‖) (by have := epf_len_nonneg z; positivity)
    (by exact_mod_cast (show 1 ≤ b by have := hb.radix b h; omega)) hk)
  refine le_min (epf_floor_le hb h ht' _) ?_
  have hh : 0 ≤ 16 * (b:ℝ) * (2^v / (2:ℝ)^m * epfLen z) := by
    have := epf_len_nonneg z
    positivity
  exact max_le ((le_max_left _ _).trans (le_add_of_nonneg_right hh))
    ((epf_ray_shift hb h hn t z).trans (add_le_add_left (le_max_right _ _) _))

lemma epf_slot_vary (hb : epfModel B p) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hk : ∀ b ∈ B, 32*(b:ℝ) ≤ k*τ) (v : ℕ) (t z : epfG m) :
    Real.exp (-epfPrice B p τ v (v+1) (epfAngle (t+z))) ≤
      Real.exp (-epfPrice B p τ v (v+1) (epfAngle t)) *
        (epfW (v+1) z/epfW v z)^(k*B.card) := by
  let E := epfPlaces B v (v+1)
  let A (x : epfG m) (i : ℕ × ℕ) := epfFloor i.1 (p i.1) τ ((i.1:ℝ)^i.2*epfAngle x)
  let R := epfW (v+1) z/epfW v z
  have hr : 1 ≤ R := epfW_ratio v z
  rw [epf_price_exp ht,epf_price_exp ht]
  refine le_trans (b:=∏ i ∈ E, A t i * R^k) ?_ ?_
  · apply prod_le_prod₀ (fun i _ => (epf_floor_pos ht _ _ _).le)
    intro i hi
    have h := epf_place_radix hi
    exact epf_slot_floor hb h (mem_filter.mp hi).2.2.le ht ht' (hk _ h) t z
  · rw [prod_mul_distrib,prod_const,← pow_mul]
    have he : E.card ≤ B.card := by simpa [E] using epf_place_card hb v (v+1)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (Nat.mul_le_mul_left k he))
      (prod_nonneg fun i _ => (epf_floor_pos ht _ _ _).le)

lemma epf_price_vary (hb : epfModel B p) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hk : ∀ b ∈ B, 32*(b:ℝ) ≤ k*τ) (h : u ≤ v) (t z : epfG m) :
    Real.exp (-epfPrice B p τ u v (epfAngle (t+z))) ≤
      Real.exp (-epfPrice B p τ u v (epfAngle t)) * (epfW v z)^(k*B.card) := by
  induction v, h using Nat.le_induction with
  | base =>
    simp only [epfPrice,epf_place_empty B le_rfl,sum_empty,neg_zero,Real.exp_zero,one_mul]
    exact one_le_pow₀ (epfW_one _ _)
  | succ v h ih =>
    rw [epf_price_add hb h (Nat.le_succ v),epf_price_add hb h (Nat.le_succ v),
      neg_add,neg_add,Real.exp_add,Real.exp_add]
    refine le_trans (mul_le_mul ih (epf_slot_vary hb ht ht' hk v t z)
      (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (pow_nonneg
        (zero_le_one.trans (epfW_one _ _)) _))) ?_
    rw [mul_mul_mul_comm,← mul_pow,mul_div_cancel₀ _ (zero_lt_one.trans_le (epfW_one v z)).ne']

lemma epf_poly_price (ht : 0 < τ) (B : Finset ℕ) (p : ℕ → ℕ → ℝ)
    (u v : ℕ) (x : epfG m) :
    ‖epfPoly B p u v x‖ ≤ Real.exp (-epfPrice B p τ u v (epfAngle x)) := by
  rw [epf_price_exp ht,epfPoly,norm_prod]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  rw [epfFloor,epf_ray_char]
  exact le_max_right _ _

end EPFVary

section EPFBand
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {M k m n i j u v : ℕ} [NeZero M]
    {F G : ZMod M → ℂ} {A C U : ℝ}

def epfBand (A : ℝ) (F : ZMod M → ℂ) : Prop :=
  ∀ x, epfCoeff F x ≠ 0 → epfLen x ≤ A

lemma epfBand.mul (hf : epfBand A F) (hg : epfBand C G) :
    epfBand (A+C) (fun t => F t * G t) := by
  intro x hx
  rw [epf_coeff_mul] at hx
  obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hy
  exact le_trans (by simpa using epf_len_add y (x-y)) (add_le_add (hf y h₁) (hg (x-y) h₂))

lemma epfBand.hat {f : ZMod M → ℂ} (h : ∀ x, f x ≠ 0 → epfLen x ≤ A) :
    epfBand A (epfHat f) := by
  unfold epfBand
  rw [epf_coeff_hat]
  exact h

lemma epf_band_poly (hb : epfModel B p) (u v M : ℕ) [NeZero M] :
    epfBand ((∑ b ∈ B,(b:ℝ))*2^v) (epfPoly (M:=M) B p u v) := by
  let f : ZMod M → ℝ := fun x => if x = 0 then 1 else 0
  have he : epfPoly (M:=M) B p u v = epfFT (epfCon B p u v f) := by
    funext t
    rw [epf_con_ft]
    simp [epfFT,epfHat,f,apply_ite Complex.ofReal]
  rw [he]
  apply epfBand.hat
  intro x hx
  have hx' : epfCon B p u v f x ≠ 0 := by exact_mod_cast hx
  obtain ⟨w,_,hw⟩ := exists_ne_zero_of_sum_ne_zero hx'
  have hh : x = ↑(epfValue w) := sub_eq_zero.mp
    (by simpa [f] using (mul_ne_zero_iff.mp hw).2)
  rw [hh]
  refine (epf_len_cast _).trans ?_
  rw [← Nat.cast_sum]
  exact_mod_cast epf_value_le hb w

lemma epfBand.shift {A s : ℕ} (hbig : epfWidth A (2*s)*2^v ≤ 2^m) (hv : v ≤ m)
    {F : epfG m → ℂ} (hf : epfBand ((A:ℝ)*2^v) F)
    {t : epfG m} {J : Set (epfG m)} (hJ : ∀ u ∈ J, epfLen (u-t) ≤ (2:ℝ)^(m-v)) (z : epfG m) :
    epfBill (1:epfG m) (2*s) (m-v) (epfMod z F) J * epfWt (1/2^v) z ^ s ≤
      epfLocalCost A s * epfAvgShift F (1/2^(m-v)) s t := by
  have hh := epf_local_shift (by positivity) (epf_dyad_split hv) hbig
    (epfCoeff F) (by simpa only [epfBand,Nat.cast_pow,Nat.cast_ofNat] using hf) hJ z
  simpa only [epf_hat_coeff,Nat.cast_pow,Nat.cast_ofNat] using hh

lemma epf_stable_budget (h : epfStable U G C) (hu : 0 < U)
    (F : ZMod M → ℝ) (hf : ∀ x, 0 ≤ F x) :
    epfBudget U (fun x => ‖epfCoeff (fun t => G t * epfFT F t) x‖) ≤ C * epfBudget U F := by
  refine le_trans ?_ (epf_stable_con h hf)
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (epf_env_pos hu _).le
  simp only [epf_coeff_mul]
  refine (norm_sum_le _ _).trans ?_
  simp only [epfFT,epf_coeff_hat,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hf _)]
  exact le_rfl

end EPFBand

section EPFTranslate
open Finset AddChar ZMod
open scoped Classical

variable {M r m n s A v : ℕ} [NeZero M] {F G : ZMod M → ℂ} {C U : ℝ}

lemma epf_bill_nn (d : ZMod M) (r m : ℕ) (F : ZMod M → ℂ) (J : Set (ZMod M)) :
    0 ≤ epfBill d r m F J :=
  sum_nonneg fun c _ => by split <;> positivity

lemma epf_bill_linear {α : Type*} (d : ZMod M) (r m : ℕ) (E : Finset α)
    (a : α → ℂ) (F : α → ZMod M → ℂ) (J : Set (ZMod M)) :
    epfBill d r m (fun t => ∑ i ∈ E, a i * F i t) J ≤
      ∑ i ∈ E, ‖a i‖ * epfBill d r m (F i) J := by
  simp only [epfBill,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro c _
  split
  · next h =>
    simp only [if_pos h,sum_mul,mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum]
    exact (norm_sum_le _ _).trans (by simp only [norm_mul,le_refl])
  · next h => simp [h]

lemma epf_bill_translate (d : ZMod M) (r m : ℕ)
    (F G : ZMod M → ℂ) (J : Set (ZMod M)) :
    epfBill d r m (fun t => F t * G t) J ≤
      ∑ z, ‖epfCoeff G z‖ * epfBill d r m (epfMod z F) J := by
  have he : (fun t => F t * G t) = fun t => ∑ z, epfCoeff G z * epfMod z F t := by
    funext t
    conv_lhs => rw [← epf_hat_coeff G,epfHat,mul_sum]
    exact sum_congr rfl fun z _ => by rw [epfMod,mul_left_comm]
  rw [he]
  exact epf_bill_linear _ _ _ _ _ _ _

lemma epf_avg_nn (F : ZMod M → ℂ) (a : ℝ) (ha : 0 ≤ a) (s : ℕ) (t : ZMod M) :
    0 ≤ epfAvgShift F a s t :=
  sum_nonneg fun e _ => div_nonneg (norm_nonneg _) (pow_nonneg (epf_wt_pos ha _).le _)

lemma epfBand.translate (hbig : epfWidth A (2*s)*2^v ≤ 2^m) (hv : v ≤ m) (hs : 4 ≤ s)
    {F : epfG m → ℂ} (hf : epfBand ((A:ℝ)*2^v) F)
    {t : epfG m} {J : Set (epfG m)} (hJ : ∀ u ∈ J, epfLen (u-t) ≤ (2:ℝ)^(m-v))
    (G : epfG m → ℂ) :
    epfBill (1:epfG m) (2*s) (m-v) (fun t => F t * G t) J ≤
      epfBudget (2^v) (fun x => ‖epfCoeff G x‖) * 2^v *
      (epfLocalCost A s * epfAvgShift F (1/2^(m-v)) s t) := by
  refine (epf_bill_translate _ _ _ _ _ _).trans ?_
  simp only [epfBudget,sum_mul]
  apply sum_le_sum
  intro z _
  have hp := epf_wt_pos (by positivity : 0 ≤ 1/(2:ℝ)^v) z
  have he := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (epf_wt_one (by positivity : 0 ≤ 1/(2:ℝ)^v) z) hs)
    (epf_bill_nn (1:epfG m) (2*s) (m-v) (epfMod z F) J)).trans
    (hf.shift hbig hv hJ z)
  refine (mul_le_mul_of_nonneg_left ((le_div_iff₀ (pow_pos hp _)).mpr he)
    (norm_nonneg (epfCoeff G z))).trans (le_of_eq ?_)
  rw [epfEnv]
  field_simp

end EPFTranslate

section EPFLow
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b k n m i u v s : ℕ} {τ x : ℝ}

lemma epf_vary_exponent (B : Finset ℕ) (ht : 0 < τ) :
    ∃ k : ℕ, ∀ b ∈ B, 32*(b:ℝ) ≤ k*τ := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((∑ b ∈ B,32*(b:ℝ))/τ)
  exact ⟨k,fun b hb => (single_le_sum (f:=fun a : ℕ => 32*(a:ℝ))
    (fun _ _ => by positivity) hb).trans ((div_lt_iff₀ ht).mp hk).le⟩

lemma epf_avg_low (hb : epfModel B p) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hk : ∀ b ∈ B, 32*(b:ℝ) ≤ k*τ) (h : i ≤ v) (hv : v ≤ m) (hs : k*B.card+2 ≤ s)
    (t : epfG m) :
    epfAvgShift (epfPoly B p i v) (1/2^(m-v)) s t ≤
      Real.exp (-epfPrice B p τ i v (epfAngle t)) * (4*2^(m-v)) := by
  let a := 1/(2:ℝ)^(m-v)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ one_le_two)
  have he : (2:ℝ)^v/2^m = a := by
    conv_lhs => rw [← epf_dyad_split_r hv]
    unfold a
    field_simp
  have hd := epf_sum_decay (2^m) ha ha' (show 2 ≤ s-k*B.card by omega)
  rw [show 4/a = 4*2^(m-v) from by dsimp [a]; field_simp] at hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  have hp := epf_wt_pos ha.le z
  have hh := (epf_poly_price ht B p i v (t+z)).trans (epf_price_vary hb ht ht' hk h t z)
  rw [epfW,he] at hh
  refine (div_le_div_of_nonneg_right hh (pow_nonneg hp.le s)).trans (le_of_eq ?_)
  rw [pow_sub₀ _ hp.ne' (by omega)]
  field_simp

noncomputable def epfOffset (B : Finset ℕ) (τ : ℝ) (i : ℕ) :=
  B.card * (i:ℝ) * (-Real.log τ)

lemma epf_price_offset (hb : epfModel B p) (ht : 0 < τ) (ht' : τ ≤ 1) (hi : i ≤ v)
    (ha : a ≤ v) (x : ℝ) :
    epfPrice B p τ a v x ≤ epfOffset B τ i + epfPrice B p τ i v x := by
  have he := epf_price_add (τ:=τ) (x:=x) hb (Nat.zero_le i) hi
  rw [epf_price_add hb (Nat.zero_le a) ha] at he
  have hx := epf_price_upper hb ht ht' 0 i x
  rw [Nat.sub_zero] at hx
  rw [epfOffset]
  linarith [epf_price_nn hb ht ht' 0 a x]

lemma epf_price_init (hb : epfModel B p) (ht : 0 < τ) (ht' : τ ≤ 1) (hi : i ≤ v)
    (ha : a ≤ v) (x : ℝ) :
    Real.exp (-epfPrice B p τ i v x) ≤
      Real.exp (epfOffset B τ i) * Real.exp (-epfPrice B p τ a v x) := by
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [epf_price_offset hb ht ht' hi ha x]

end EPFLow

section EPFCoverBill
open Finset AddChar ZMod
open scoped Classical

variable {M m n v r : ℕ} [NeZero M]

lemma epf_bill_cover {α : Type*} (d : ZMod M) (r m : ℕ) (F : ZMod M → ℂ)
    (S : Finset α) (J : α → Set (ZMod M)) (h : ∀ t, F t ≠ 0 → ∃ x ∈ S, t ∈ J x) :
    ‖∑ t, F t‖ ≤ ∑ x ∈ S, epfBill d r m F (J x) := by
  let p := epfSpline d r m
  have hp (t : ZMod M) : ∑ c, (p.w (t-c) : ℂ) = 1 := by
    have hh : ∑ c, p.w (t-c) = p.mass := Fintype.sum_equiv (Equiv.subLeft t) _ _ fun _ => rfl
    rw [← Complex.ofReal_sum,hh,epfSpline_mass,Complex.ofReal_one]
  have he : ∑ t, F t = ∑ c, ∑ t, F t * (p.w (t-c):ℂ) := by
    rw [sum_comm (f:=fun c t => F t * (p.w (t-c):ℂ))]
    simp only [← mul_sum,hp,mul_one]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  unfold epfBill
  rw [sum_comm (s:=S)]
  apply sum_le_sum
  intro c _
  have hn (x : α) : 0 ≤ if ∃ t ∈ J x, 0 < p.w (t-c)
       then ‖∑ t, F t * (p.w (t-c):ℂ)‖ else 0 := by split <;> positivity
  by_cases hh : ∑ t, F t * (p.w (t-c):ℂ) = 0
  · rw [hh,norm_zero]
    simp
  obtain ⟨t,_,ht⟩ := exists_ne_zero_of_sum_ne_zero hh
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp ht
  obtain ⟨x,hx,hx'⟩ := h t h₁
  have hk : ∃ t ∈ J x, 0 < p.w (t-c) := ⟨t,hx',lt_of_le_of_ne (p.nn _)
    (fun he => h₂ (by simp [← he]))⟩
  have hv := single_le_sum (fun x _ => hn x) hx
  rw [if_pos hk] at hv
  exact hv

lemma epf_angle_sub {t x : epfG m} (hv : v ≤ m)
    (h : |epfAngle t-epfAngle x| * 2^v ≤ 1) : epfLen (t-x) ≤ (2:ℝ)^(m-v) := by
  have hh := epf_len_zcast (M:=2^m) (t.valMinAbs-x.valMinAbs)
  rw [Int.cast_sub,coe_valMinAbs,coe_valMinAbs,Int.cast_sub] at hh
  rw [epfAngle,epfAngle,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^m),
    div_mul_eq_mul_div,div_le_one (by positivity)] at h
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^v)
  exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans (h.trans
    (by rw [mul_comm _ ((2:ℝ)^v),epf_dyad_split_r hv]))

def epfPatch (m v : ℕ) (x : ℝ) : Set (epfG m) := {t | |epfAngle t-x| * 2^v ≤ 1}

lemma epf_bill_separated (F : epfG m → ℂ) (v r : ℕ) :
    ∃ S : Finset ℝ, epfSep v S ∧
      (∀ x ∈ S, ∃ t, F t ≠ 0 ∧ epfAngle t = x) ∧
      ‖∑ t, F t‖ ≤ ∑ x ∈ S, epfBill (1:epfG m) r (m-v) F (epfPatch m v x) := by
  let T := (univ.filter (fun t => F t ≠ 0)).image epfAngle
  obtain ⟨S,h,hs,he⟩ := epf_pack_max T v
  refine ⟨S,hs,fun x hx => ?_,epf_bill_cover _ _ _ _ _ _ ?_⟩
  · obtain ⟨t,ht,ht'⟩ := mem_image.mp (h hx)
    exact ⟨t,(mem_filter.mp ht).2,ht'⟩
  · intro t ht
    exact epf_pack_cover h hs he _ (mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩)

end EPFCoverBill

section EPFStrictBill
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b k n m i K v s : ℕ} {τ D : ℝ} {A : ℕ → ℝ}
    {G : ℕ → epfG m → ℝ} {T : epfG m → ℂ}

noncomputable def epfFreeCost (B : Finset ℕ) (τ : ℝ) (i s : ℕ) :=
  2^65 * epfInit B * epfLocalCost (∑ b ∈ B,b) s * Real.exp (epfOffset B τ i) * 4

lemma epf_freecost_pos (B : Finset ℕ) (τ : ℝ) (i s : ℕ) : 0 < epfFreeCost B τ i s := by
  have hh := epf_local_pos (∑ b ∈ B,b) s
  unfold epfFreeCost epfInit
  positivity

lemma epf_free_bill (hb : epfModel B p) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hk : ∀ b ∈ B, 32*(b:ℝ) ≤ k*τ) (hi : i ≤ v) (ha : a ≤ v)
    (hs : k*B.card+2 ≤ s) (hs' : 4 ≤ s)
    (hbig : epfWidth (∑ b ∈ B,b) (2*s)*2^v ≤ 2^m)
    (H : epfInput B p i a K v v m D A G T) (t : epfG m) :
    epfBill (1:epfG m) (2*s) (m-v) (fun x => epfFT (G i) x * T x)
      (epfPatch m v (epfAngle t)) ≤
      (2:ℝ)^m * epfFreeCost B τ i s * epfMax A v *
        Real.exp (-epfPrice B p τ a v (epfAngle t)) := by
  have hv : v ≤ m := le_trans (Nat.le_add_right v 6) H.large
  let L : epfG m → ℂ := epfPoly B p i v
  let R : epfG m → ℂ := fun x => T x * epfFT (G v) x
  have he : (fun x => epfFT (G i) x * T x) = fun x => L x * R x := by
    funext x
    rw [H.cyclic.con i v le_rfl hi le_rfl,epf_con_ft]
    dsimp [L,R]
    ring
  have hl : epfBand ((↑(∑ b ∈ B,b):ℝ)*2^v) L := by
    rw [Nat.cast_sum]
    exact epf_band_poly hb _ _ _
  have hr := epf_stable_budget (H.stable v le_rfl le_rfl) (by positivity) _ (H.cyclic.nn v)
  have hc := H.budget v le_rfl le_rfl
  have h₁ := hr.trans (mul_le_mul_of_nonneg_left hc (by positivity))
  have h₂ := (epf_avg_low hb ht ht' hk hi hv hs t).trans
    (mul_le_mul_of_nonneg_right (epf_price_init hb ht ht' hi ha _) (by positivity))
  have h₃ := epf_local_pos (∑ b ∈ B,b) s
  rw [he]
  refine (hl.translate hbig hv hs' (t:=t) (fun _ hx => epf_angle_sub hv hx) R).trans ?_
  have h₄ : 0 ≤ epfBudget (2^v) (fun x => ‖epfCoeff R x‖) :=
    sum_nonneg fun x _ => mul_nonneg (epf_env_pos (by positivity) x).le (norm_nonneg _)
  have h₅ := h₄.trans h₁
  refine (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (2:ℝ)^v))
    (mul_le_mul_of_nonneg_left h₂ h₃.le)
    (mul_nonneg h₃.le (epf_avg_nn _ _ (by positivity) _ _)) (mul_nonneg h₅ (by positivity))).trans ?_
  unfold epfFreeCost
  conv_rhs => rw [← epf_dyad_split_r hv]
  exact le_of_eq (by ring)

lemma epf_free_sep (hb : epfModel B p) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hk : ∀ b ∈ B, 32*(b:ℝ) ≤ k*τ) (hi : i ≤ v) (ha : a ≤ v)
    (hs : k*B.card+2 ≤ s) (hs' : 4 ≤ s)
    (hbig : epfWidth (∑ b ∈ B,b) (2*s)*2^v ≤ 2^m)
    (H : epfInput B p i a K v v m D A G T) :
    ∃ S : Finset ℝ, epfSep v S ∧
      (∀ x ∈ S, |x| * 2^a ≤ 1 ∧ K ≤ (epfSupport B a v x).card) ∧
      D ≤ epfFreeCost B τ i s * epfMax A v *
        ∑ x ∈ S, Real.exp (-epfPrice B p τ a v x) := by
  obtain ⟨S,hS,hX,hY⟩ := epf_bill_separated (fun t => epfFT (G i) t * T t) v (2*s)
  refine ⟨S,hS,fun x hx => ?_,?_⟩
  · obtain ⟨t,ht',rfl⟩ := hX x hx
    have hh := (mul_ne_zero_iff.mp ht').2
    exact ⟨H.small t hh,H.active t hh⟩
  · apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^m)
    rw [← mul_assoc,← mul_assoc,mul_sum]
    refine H.pair.trans (hY.trans (sum_le_sum ?_))
    intro x hx
    obtain ⟨t,_,rfl⟩ := hX x hx
    exact epf_free_bill hb ht ht' hk hi ha hs hs' hbig H t

end EPFStrictBill

section EPFFree
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b k n m i K v s j : ℕ}
    {τ D : ℝ} {A : ℕ → ℝ} {full : Bool}

def epfFreeScalar (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (τ : ℝ) : Prop :=
  ∃ (δ C : ℝ), 0 < δ ∧ 1 ≤ C ∧ ∀ (a v K : ℕ), a ≤ v →
    C * epfLL (v-a) ≤ K → ∀ S : Finset ℝ, epfSep v S →
    (∀ x ∈ S, |x| * 2^a ≤ 1 ∧ K ≤ (epfSupport B a v x).card) →
      ∑ x ∈ S, Real.exp (-epfPrice B p τ a v x) ≤ Real.exp (-δ * K)

lemma epf_ll_one (n : ℕ) : 1 ≤ epfLL n := by
  apply le_add_of_nonneg_right
  apply Real.log_nonneg
  exact (Real.le_log_iff_exp_le (by positivity)).mpr (by
    linarith [Real.exp_one_lt_d9,Nat.cast_nonneg (α:=ℝ) n])

lemma epf_early_log (ha : epfMeans A) (hv : s ≤ v) (hg : 0 < epfGain A full a j)
    (hj : K ≤ s-j) (hK : 216 ≤ K)
    (hc : epfGain A full a j ≤ 2^108 * ((2:ℝ)^j / 2^s) * epfMax A s) :
    (K:ℝ) ≤ 4 * Real.log (epfMax A v / epfGain A full a j) := by
  have hm := epf_max_pos ha v
  have hh : epfGain A full a j ≤ 2^108 * ((2:ℝ)^j / 2^s) * epfMax A v :=
    hc.trans (mul_le_mul_of_nonneg_left (epf_max_mono A hv) (by positivity))
  have hl := Real.log_le_log hg hh
  rw [Real.log_mul (by positivity) hm.ne',Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at hl
  rw [Real.log_div hm.ne' hg.ne']
  have hs : (K:ℝ)+j ≤ s := by exact_mod_cast (show K+j ≤ s by omega)
  have hk : (216:ℝ) ≤ K := by exact_mod_cast hK
  push_cast at hl
  have hp := Real.log_two_gt_d9
  nlinarith

lemma epf_scalar_log {D F δ C X : ℝ} (hd : 0 < D) (hf : 0 < F) (hδ : 0 < δ)
    (hx : 0 < X) (hc : 2/δ ≤ C) (hk : 2*Real.log (2*F)/δ ≤ K)
    (h : D/2 ≤ F*X*Real.exp (-δ*K)) :
    (K:ℝ) ≤ C * Real.log (X/D) := by
  have hh := Real.log_le_log (div_pos hd zero_lt_two) h
  rw [Real.log_div hd.ne' (by norm_num),Real.log_mul (by positivity) (by positivity),
    Real.log_exp,Real.log_mul hf.ne' hx.ne'] at hh
  rw [div_le_iff₀ hδ,Real.log_mul (by norm_num) hf.ne'] at hk
  have he : δ*K ≤ 2*Real.log (X/D) := by rw [Real.log_div hx.ne' hd.ne']; linarith
  have hl : 0 ≤ Real.log (X/D) := by linarith [mul_nonneg hδ.le (Nat.cast_nonneg (α:=ℝ) K)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hl)
  rw [div_mul_eq_mul_div,le_div_iff₀ hδ,mul_comm (K:ℝ)]
  exact he

set_option maxRecDepth 4096 in
lemma epf_free_of_scalar (hb : epfModel B p) (ht : 0 < τ) (ht' : τ ≤ 1)
    (ha : epfMeans A) (htr : epfTrials B p i A) (hh : epfFreeScalar B p τ) :
    epfFreeChain B i A := by
  obtain ⟨k,hk⟩ := epf_vary_exponent B ht
  let r := k*B.card+4
  let F := epfFreeCost B τ i r
  have hf := epf_freecost_pos B τ i r
  obtain ⟨δ,C,hδ,hC,hh⟩ := hh
  obtain ⟨D,h₁,h₂⟩ := exists_ge_ge (max 216 C) (max (2/δ) (2*Real.log (2*F)/δ))
  obtain ⟨hd,hc⟩ := max_le_iff.mp h₁
  obtain ⟨hδ',hF⟩ := max_le_iff.mp h₂
  refine ⟨D,hC.trans hc,fun a j s K v full hj hs hK hv hi hfull hc' hign hg => ?_⟩
  have hd' : D ≤ K := (le_mul_of_one_le_right (by linarith : 0 ≤ D)
    (epf_ll_one _)).trans hc'
  have he : 216 ≤ K := by exact_mod_cast hd.trans hd'
  by_cases hg' : 2^108 * ((2:ℝ)^j / 2^s) * epfMax A s ≤ epfGain A full a j
  · let L := epfWidth (∑ b ∈ B,b) (2*r)*2^v
    obtain ⟨m,hm,G,T,H⟩ := epf_start hb ha htr hj hs hv hi le_rfl hfull hign hg hg' L
    have hv' : a ≤ v := by omega
    obtain ⟨S,hS,hX,hY⟩ := epf_free_sep hb ht ht' hk hi hv'
      (s:=r) (by dsimp [r];omega) (by dsimp [r];omega)
      (hm.trans_lt Nat.lt_two_pow_self).le H
    have hZ := hh a v K hv' ((mul_le_mul_of_nonneg_right hc
      (zero_le_one.trans (epf_ll_one _))).trans hc') S hS hX
    have hp := epf_max_pos ha v
    exact epf_scalar_log hg hf hδ hp hδ' (hF.trans hd')
      (hY.trans (mul_le_mul_of_nonneg_left hZ (mul_nonneg hf.le hp.le)))
  · have h := epf_early_log ha hv hg hK he (le_of_not_ge hg')
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith)
      (by linarith [Nat.cast_nonneg (α:=ℝ) K]))

end EPFFree

section EPFClockRate
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b k n m i K v s j : ℕ} {τ δ ε D : ℝ}

def epfClockRate (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (τ δ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 1 ≤ D ∧
  ∀ (a v : ℕ), a ≤ v → ∀ U : Finset ℕ, U ⊆ Ico a v →
  ∀ S : Finset ℝ, epfSep v S → epfSpan a S →
    (∀ x ∈ S, epfSupport B a v x ⊆ U) →
      ∑ x ∈ S, Real.exp (-(1-δ)*epfPrice B p τ a v x) ≤
        Real.exp (ε*U.card + D*epfLL (v-a))

lemma epf_clock_sum {α β : Type*} (S : Finset α) (T : Finset β)
    (P : α → β → Prop) (w : α → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x)
    (h : ∀ x ∈ S, ∃ t ∈ T, P x t)
    (h' : ∀ t ∈ T, ∑ x ∈ S.filter (fun x => P x t), w x ≤ D) :
    ∑ x ∈ S, w x ≤ T.card * D := by
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum h')
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro x hx
  obtain ⟨t,ht,he⟩ := h x hx
  refine le_trans (b:=if P x t then w x else 0) (by simp [he]) ?_
  exact single_le_sum (f:=fun s => if P x s then w x else 0)
    (fun s _ => by split; exact hw _ hx; exact le_rfl) ht

lemma epf_span_abs {S : Finset ℝ} (h : ∀ x ∈ S, |x| * 2^a ≤ 1) : epfSpan a S := by
  intro x hx y hy
  exact (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity : 0 ≤ (2:ℝ)^a)).trans
    (by rw [add_mul]; linarith [h x hx,h y hy])

lemma epfSpan.subset {S T : Finset ℝ} (h : epfSpan v S) (ht : T ⊆ S) : epfSpan v T :=
  fun x hx y hy => h x (ht hx) y (ht hy)

lemma epf_clock_bin (hb : epfModel B p) (ht : 0 < τ) (ht' : τ < 1)
    (hd : 0 < δ) (hc : epfClockCover B) (hr : epfClockRate B p τ δ) :
    ∃ η H : ℝ, 0 < η ∧ 1 ≤ H ∧ ∀ (a v k : ℕ), a ≤ v →
    H * epfLL (v-a) ≤ k → ∀ S : Finset ℝ, epfSep v S →
    (∀ x ∈ S, |x| * 2^a ≤ 1 ∧ (epfSupport B a v x).card = k) →
      ∑ x ∈ S, Real.exp (-epfPrice B p τ a v x) ≤ Real.exp (-η*k) := by
  obtain ⟨c,hc₀,hc'⟩ := epf_price_lower hb ht ht'
  let ε := δ*c/4
  have he : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨C,hC,hV⟩ := hc ε 1 he le_rfl
  have hp := one_pos.trans_le hC
  obtain ⟨D,hD,hU⟩ := hr (ε/C) (by positivity)
  let H := max C (D/ε)
  refine ⟨ε,H,he,hC.trans (le_max_left _ _),fun a v k hav hk S hs hx => ?_⟩
  have hl := one_pos.trans_le (epf_ll_one (v-a))
  have hk₁ := (mul_le_mul_of_nonneg_right (show C ≤ H from le_max_left _ _) hl.le).trans hk
  have hk₂ := (mul_le_mul_of_nonneg_right (show D/ε ≤ H from le_max_right _ _) hl.le).trans hk
  rw [div_mul_eq_mul_div,div_le_iff₀ he,mul_comm (k:ℝ)] at hk₂
  obtain ⟨V,hcard,hset,hcover⟩ := hV a v k hav hk₁
  refine le_trans (epf_clock_sum S V (fun x U => epfSupport B a v x ⊆ U) _
    (fun x _ => (Real.exp_pos _).le) (fun x h => hcover x (hx _ h).1 (hx _ h).2.le)
    (D:=Real.exp (-2*ε*k)) ?_) ?_
  · intro U hU'
    let R := S.filter fun x => epfSupport B a v x ⊆ U
    have hh := hU a v hav U (hset _ hU').1 R (hs.subset (filter_subset _ _))
      ((epf_span_abs (fun x h => (hx _ h).1)).subset (filter_subset _ _))
      (fun x h => (mem_filter.mp h).2)
    refine le_trans (b:=Real.exp (-δ*c*k) * ∑ x ∈ R,
      Real.exp (-(1-δ)*epfPrice B p τ a v x)) ?_ ?_
    · rw [mul_sum]
      dsimp [R]
      rw [sum_filter,sum_filter]
      apply sum_le_sum
      intro x h
      by_cases hsub : epfSupport B a v x ⊆ U
      · rw [if_pos hsub,if_pos hsub,← Real.exp_add,Real.exp_le_exp]
        have h' := hc' a v x
        rw [(hx _ h).2] at h'
        linarith [mul_le_mul_of_nonneg_left h' hd.le]
      · rw [if_neg hsub,if_neg hsub]
    · refine (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add,Real.exp_le_exp]
      have he' := mul_le_mul_of_nonneg_left (hset U hU').2 (div_pos he hp).le
      rw [← mul_assoc,div_mul_cancel₀ _ hp.ne'] at he'
      have hδ : δ*c = 4*ε := by dsimp [ε]; ring
      rw [show -δ*c = -(4*ε) from by linarith]
      linarith
  · refine (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith

end EPFClockRate

section EPFClockScalar
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b k n m i K v s j : ℕ} {τ δ ε D : ℝ}

lemma epf_series_finite {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) :
    ∑ i ∈ range n, q^i ≤ 1/(1-q) := by
  induction n with
  | zero => rw [sum_range_zero]; exact (one_div_pos.mpr (sub_pos.mpr hq')).le
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ',← mul_sum,pow_zero]
    refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left ih hq) 1) (le_of_eq ?_)
    have hh := sub_pos.mpr hq'
    field_simp
    ring

lemma epf_exp_tail (he : 0 < ε) (K n : ℕ) :
    ∑ k ∈ Ico K n, Real.exp (-ε*k) ≤ Real.exp (-ε*K) * (1/(1-Real.exp (-ε))) := by
  have hh : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)
  rw [sum_Ico_eq_sum_range]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (epf_series_finite (Real.exp_pos _).le hh (n-K)) (Real.exp_pos _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [Nat.cast_add,mul_add,Real.exp_add,mul_comm (-ε) (i:ℝ),Real.exp_nat_mul]

lemma epf_scalar_of_clock (hb : epfModel B p) (ht : 0 < τ) (ht' : τ < 1)
    (hd : 0 < δ) (hc : epfClockCover B) (hr : epfClockRate B p τ δ) :
    epfFreeScalar B p τ := by
  obtain ⟨η,H,he,hH,h⟩ := epf_clock_bin hb ht ht' hd hc hr
  have hh : Real.exp (-η) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)
  let D := 1/(1-Real.exp (-η))
  have hD : 0 < D := one_div_pos.mpr (sub_pos.mpr hh)
  let C := max H (2*Real.log D/η)
  have hc' : H ≤ C := le_max_left _ _
  refine ⟨η/2,C,by positivity,hH.trans hc',fun a v K hav hk S hs hx => ?_⟩
  let f (x : ℝ) := (epfSupport B a v x).card
  have hf (x : ℝ) (h : x ∈ S) : f x ∈ Ico K (v-a+1) := by
    refine mem_Ico.mpr ⟨(hx x h).2,Nat.lt_succ_of_le ?_⟩
    exact (card_filter_le _ _).trans (Nat.card_Ico _ _).le
  have hl := epf_ll_one (v-a)
  have hK := (le_mul_of_one_le_right (zero_le_one.trans (hH.trans hc')) hl).trans hk
  have hη := (div_le_iff₀ he).mp ((show 2*Real.log D/η ≤ C from le_max_right _ _).trans hK)
  rw [← sum_fiberwise_of_maps_to hf]
  refine le_trans (b:=∑ k ∈ Ico K (v-a+1), Real.exp (-η*k)) ?_ ?_
  · apply sum_le_sum
    intro k hk'
    have h₁ := (mul_le_mul_of_nonneg_right hc' (zero_le_one.trans hl)).trans
      (hk.trans (Nat.cast_le.mpr (mem_Ico.mp hk').1))
    exact h a v k hav h₁ _ (hs.subset (filter_subset _ _))
      (fun x hx' => ⟨(hx x (mem_filter.mp hx').1).1,(mem_filter.mp hx').2⟩)
  · refine (epf_exp_tail he _ _).trans ?_
    change Real.exp _ * D ≤ _
    rw [← Real.exp_log hD,← Real.exp_add,Real.exp_le_exp]
    linarith

end EPFClockScalar

section EPFGauge
open Finset
open scoped Classical

variable {S : Finset ℝ} {a b t u v : ℕ} {w : ℕ → ℝ → ℝ} {C : ℝ} {F : ℕ → ℝ}

structure epfGauge (a v : ℕ) (S : Finset ℝ) (F : ℕ → ℝ) : Prop where
  small : epfSpan a S
  jump : ∀ t, a ≤ t → t < v → F t < F (t+1) →
    ∃ x ∈ S, ∃ y ∈ S, 1 < |x-y| * 2^(t+1) ∧ |x-y| * 2^t ≤ 1
  bound : ∀ t u, a ≤ t → t ≤ u → u ≤ v → ∀ C : ℝ,
    (∀ R ⊆ S, epfSep u R → epfSpan t R → (R.card:ℝ) ≤ C) →
      Real.exp (F u - F t) ≤ C

noncomputable def epfGaugeOf (S : Finset ℝ) (w : ℕ → ℝ → ℝ) (t : ℕ) :=
  Real.log (epfBest S (w t) t)

lemma epf_gauge_of (h : epfSpan a S) (hs : S.Nonempty)
    (hw : ∀ t, ∀ x ∈ S, 0 < w t x)
    (hm : ∀ t u, a ≤ t → t ≤ u → u ≤ v → ∀ x ∈ S, w u x ≤ w t x) :
    epfGauge a v S (epfGaugeOf S w) := by
  refine ⟨h,?_,?_⟩
  · intro t h₁ h₂ h₃
    have hh := epf_best_pos hs (hw t) t
    have hh' := epf_best_pos hs (hw (t+1)) (t+1)
    exact epf_best_witness ((Real.log_lt_log_iff hh hh').mp h₃)
      (hm t (t+1) h₁ (by omega) h₂)
  · intro t u h₁ h₂ h₃ C hC
    have hh := epf_best_pos hs (hw t) t
    have hh' := epf_best_pos hs (hw u) u
    rw [epfGaugeOf,epfGaugeOf,Real.exp_sub,Real.exp_log hh',Real.exp_log hh,div_le_iff₀ hh,
      mul_comm C]
    refine le_trans (b:=epfBest S (fun x => w t x * 1) u) ?_ ?_
    · obtain ⟨T,ht,ht',he⟩ := epf_best_max S (w u) u
      rw [← he]
      exact (sum_le_sum (s:=T) (fun x hx => (hm t u h₁ h₂ h₃ x (ht hx)).trans
        (mul_one _).symm.le)).trans (epf_best_le ht ht' _)
    · apply epf_best_product (fun x hx => (hw t x hx).le) (fun _ _ => zero_le_one)
      intro R hr hR hR'
      simpa using hC R hr hR hR'

lemma epf_floor_injective (hs : epfSep v S) :
    Set.InjOn (fun x => ⌊(2:ℝ)^v*x⌋) S := by
  intro x hx y hy he
  by_contra hn
  have hh := hs x hx y hy hn
  have h₁ := Int.floor_le ((2:ℝ)^v*x)
  have h₂ := Int.lt_floor_add_one ((2:ℝ)^v*x)
  dsimp only at he
  rw [he] at h₁ h₂
  rw [mul_comm,← abs_of_pos (by positivity : 0 < (2:ℝ)^v),← abs_mul,mul_sub] at hh
  exact hh.not_ge (abs_le.mpr (by constructor <;> linarith [Int.floor_le ((2:ℝ)^v*y),Int.lt_floor_add_one ((2:ℝ)^v*y)]))

lemma epf_pack_step (hs : epfSep (t+1) S) (ht : epfSpan t S) : S.card ≤ 11 := by
  rcases S.eq_empty_or_nonempty with rfl|⟨y,hy⟩
  · simp
  let f := fun x => ⌊(2:ℝ)^(t+1)*x⌋
  have h (x) (hx : x ∈ S) : f x ∈ Icc (f y - 5) (f y + 5) := by
    have hh := ht x hx y hy
    rw [mul_comm,← abs_of_pos (by positivity : 0 < (2:ℝ)^t),← abs_mul,mul_sub,abs_le] at hh
    have h₁ := Int.floor_le ((2:ℝ)^(t+1)*x)
    have h₂ := Int.lt_floor_add_one ((2:ℝ)^(t+1)*x)
    have h₃ := Int.floor_le ((2:ℝ)^(t+1)*y)
    have h₄ := Int.lt_floor_add_one ((2:ℝ)^(t+1)*y)
    change (f x:ℝ) ≤ _ at h₁
    change _ < (f x:ℝ) + 1 at h₂
    change (f y:ℝ) ≤ _ at h₃
    change _ < (f y:ℝ) + 1 at h₄
    rw [pow_succ] at h₁ h₂ h₃ h₄
    rw [mem_Icc]
    exact ⟨by exact_mod_cast (show (f y:ℝ)-5 ≤ f x by linarith),
      by exact_mod_cast (show (f x:ℝ) ≤ f y+5 by linarith)⟩
  refine (card_le_card_of_injOn f h (epf_floor_injective hs)).trans ?_
  rw [Int.card_Icc]
  omega

lemma epfGauge.step (h : epfGauge a v S F) (ht : a ≤ t) (ht' : t < v) :
    F (t+1) - F t ≤ 11 := by
  have hh := h.bound t (t+1) ht (by omega) ht' 11 (fun R _ hr hr' =>
    by exact_mod_cast epf_pack_step hr hr')
  linarith [Real.add_one_le_exp (F (t+1)-F t)]

end EPFGauge

section EPFRegular
open Finset
open scoped Classical

variable {a t u v : ℕ} {S T : Finset ℕ} {F f : ℕ → ℝ} {C : ℝ}

def epfSlice (S : Finset ℕ) (u v : ℕ) := (Ico u v).filter (· ∈ S)
noncomputable def epfCount (S : Finset ℕ) (u v : ℕ) := ((epfSlice S u v).card : ℝ)
noncomputable def epfAt (S : Finset ℕ) (t : ℕ) : ℝ := if t ∈ S then 1 else 0

lemma epf_slice_mem : t ∈ epfSlice S u v ↔ u ≤ t ∧ t < v ∧ t ∈ S := by
  simp [epfSlice,and_assoc]

lemma epf_count_mono (h : S ⊆ T) (u v : ℕ) : epfCount S u v ≤ epfCount T u v := by
  have hh : epfSlice S u v ⊆ epfSlice T u v := fun _ hs => by
    obtain ⟨hl,hu,hi⟩ := epf_slice_mem.mp hs
    exact epf_slice_mem.mpr ⟨hl,hu,h hi⟩
  unfold epfCount
  exact_mod_cast card_le_card hh

lemma epf_count_nonneg (S : Finset ℕ) (u v : ℕ) : 0 ≤ epfCount S u v := Nat.cast_nonneg _

lemma epf_count_card (S : Finset ℕ) (u v : ℕ) : epfCount S u v ≤ S.card := by
  have hh : epfSlice S u v ⊆ S := fun _ h => (epf_slice_mem.mp h).2.2
  unfold epfCount
  exact_mod_cast card_le_card hh

lemma epf_count_le (S : Finset ℕ) (u v : ℕ) : epfCount S u v ≤ ((v-u:ℕ):ℝ) := by
  have hh : (epfSlice S u v).card ≤ v-u := (card_le_card (filter_subset _ _)).trans
    (Nat.card_Ico u v).le
  unfold epfCount
  exact_mod_cast hh

lemma epf_count_sum (S : Finset ℕ) (u v : ℕ) :
    epfCount S u v = ∑ t ∈ Ico u v, epfAt S t := by
  unfold epfCount epfSlice epfAt
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma epf_count_add (S : Finset ℕ) (h : t ≤ u) (h' : u ≤ v) :
    epfCount S t u + epfCount S u v = epfCount S t v := by
  simp only [epf_count_sum]
  exact sum_Ico_consecutive _ h h'

lemma epf_count_range (S : Finset ℕ) (h : u ≤ v) :
    epfCount S 0 v - epfCount S 0 u = epfCount S u v := by
  linarith [epf_count_add S (Nat.zero_le u) h]

lemma epf_count_step (S : Finset ℕ) (t : ℕ) : epfCount S t (t+1) = epfAt S t := by
  simp [epf_count_sum]

noncomputable def epfGood (a v : ℕ) (F f : ℕ → ℝ) :=
  (Ico a v).filter fun t => ∀ u, t < u → u ≤ v → ∑ i ∈ Ico t u, f i < F u - F t

lemma epf_good_mem : t ∈ epfGood a v F f ↔ a ≤ t ∧ t < v ∧
    ∀ u, t < u → u ≤ v → ∑ i ∈ Ico t u, f i < F u - F t := by
  simp [epfGood,and_assoc]

lemma epf_good_step (h : t ∈ epfGood a v F f) : f t < F (t+1) - F t := by
  obtain ⟨_,hv,hh⟩ := epf_good_mem.mp h
  simpa using hh _ (Nat.lt_succ_self t) hv

lemma epf_good_bound (h : ∀ t, a ≤ t → t < v → F (t+1) - F t ≤ 11)
    (hf : ∀ i, 0 ≤ f i) (h₁ : a ≤ t) (h₂ : t ≤ v) :
    F v - F t ≤ (∑ i ∈ Ico t v, f i) + 11 * epfCount (epfGood a v F f) t v := by
  induction n : v - t using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    rcases h₂.eq_or_lt with rfl|ht
    · simp [epf_count_sum]
    suffices ∃ u, t < u ∧ u ≤ v ∧ F u - F t ≤
        (∑ i ∈ Ico t u, f i) + 11 * epfCount (epfGood a v F f) t u by
      obtain ⟨u,hu,hu',hu''⟩ := this
      have hh := ih (v-u) (by omega) (t:=u) (by omega) hu' rfl
      rw [← sum_Ico_consecutive f hu.le hu',
        ← epf_count_add (epfGood a v F f) hu.le hu']
      linarith
    by_cases h' : t ∈ epfGood a v F f
    · refine ⟨t+1,by omega,ht,?_⟩
      rw [epf_count_step,epfAt,if_pos h']
      simpa using (by linarith [hf t,h t h₁ ht] : F (t+1) - F t ≤ f t + 11 * 1)
    rw [epf_good_mem, and_iff_right h₁, and_iff_right ht] at h'
    push Not at h'
    obtain ⟨u,hu,hu',hu''⟩ := h'
    exact ⟨u,hu,hu',hu''.trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (epf_count_nonneg _ _ _)))⟩

noncomputable def epfSharpen (a v : ℕ) (S : Finset ℕ) (ε : ℝ) (T : Finset ℕ) :=
  epfGood a v (fun t => 11*epfCount T 0 t) (fun t => ε * epfAt S t)

lemma epf_sharpen_mem {ε : ℝ} (h : t ∈ epfSharpen a v S ε T) :
    a ≤ t ∧ t < v ∧ ∀ u, t < u → u ≤ v → ε*epfCount S t u < 11*epfCount T t u := by
  obtain ⟨ht,hv,hh⟩ := epf_good_mem.mp h
  refine ⟨ht,hv,fun u hu hu' => ?_⟩
  rw [← epf_count_range T hu.le,mul_sub,epf_count_sum,Finset.mul_sum]
  exact hh _ hu hu'

lemma epf_at_nonneg (S : Finset ℕ) (t : ℕ) : 0 ≤ epfAt S t := by
  unfold epfAt
  split <;> norm_num

lemma epf_sharpen_subset {ε : ℝ} (he : 0 ≤ ε) : epfSharpen a v S ε T ⊆ T := by
  intro t h
  obtain ⟨_,hv,hh⟩ := epf_sharpen_mem h
  have hh' := (mul_nonneg he (epf_count_nonneg _ _ _)).trans_lt (hh _ (Nat.lt_succ_self t) hv)
  rw [epf_count_step,epfAt] at hh'
  split at hh' <;> simp_all

lemma epf_sharpen_bound {ε : ℝ} (he : 0 ≤ ε) (hav : a ≤ v) (S T : Finset ℕ) :
    11 * epfCount T a v ≤ ε * epfCount S a v + 11 * epfCount (epfSharpen a v S ε T) a v := by
  let G := fun t => 11 * epfCount T 0 t
  have hh (t) (_ : a ≤ t) (_ : t < v) : G (t+1) - G t ≤ 11 := by
    dsimp [G]
    rw [← mul_sub,epf_count_range T (by omega),epf_count_step,epfAt]
    split <;> norm_num
  have h := epf_good_bound hh (fun i => mul_nonneg he (epf_at_nonneg S i)) le_rfl hav
  dsimp only [G] at h
  rw [← mul_sub,epf_count_range T hav,← mul_sum,← epf_count_sum] at h
  exact h

end EPFRegular

section EPFDen
open Finset
open scoped Classical

variable {a b i j h m : ℕ} {ω : ℝ} {q : ℚ}

structure epfDen (ω : ℝ) (h : ℕ) (q : ℚ) : Prop where
  size : q.den ≤ 2^h
  error : |(q.den:ℝ)*ω-q.num| * 2^h ≤ 1

lemma epf_den_exists (ω : ℝ) (h : ℕ) : ∃ q, epfDen ω h q := by
  obtain ⟨q,hq,hq'⟩ := Real.exists_rat_abs_sub_le_and_den_le ω (Nat.two_pow_pos h)
  refine ⟨q,hq',?_⟩
  have hp := q.den_pos
  rw [le_div_iff₀ (by positivity)] at hq
  push_cast at hq
  have he : (q.num:ℝ) = q.den * (q:ℝ) := by
    rw [Rat.cast_def,mul_div_cancel₀ _ (by positivity)]
  rw [he,← mul_sub,abs_mul,Nat.abs_cast]
  nlinarith only [hq,mul_nonneg (abs_nonneg (ω-(q:ℝ))) (Nat.cast_nonneg (α:=ℝ) q.den)]

lemma epf_den_det (hi : 0 < i) (hi' : i < q.den) :
    1 ≤ |(i:ℝ)*q.num-j*q.den| := by
  have ht : (i:ℤ)*q.num ≠ (j:ℤ)*q.den := by
    intro he
    have hh := congrArg Int.natAbs he
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at hh
    have hd : q.den ∣ i*q.num.natAbs := hh ▸ dvd_mul_left _ _
    exact hi'.not_ge (Nat.le_of_dvd hi (q.reduced.symm.dvd_of_dvd_mul_right hd))
  exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr ht)

lemma epfDen.spacing (hq : epfDen ω h q) (hi : 0 < i) (hi' : 2*i ≤ q.den) (j : ℕ) :
    1 ≤ 2 * q.den * |(i:ℝ)*ω-j| := by
  have hi₀ : (2:ℝ)*i ≤ 2^h := by exact_mod_cast hi'.trans hq.size
  have hh := mul_le_mul_of_nonneg_left hi₀ (abs_nonneg ((q.den:ℝ)*ω-q.num))
  have he : |(i:ℝ)*q.num-j*q.den| ≤ q.den * |(i:ℝ)*ω-j| + i*|(q.den:ℝ)*ω-q.num| := by
    have e : (i:ℝ)*q.num-j*q.den = q.den*(i*ω-j)-i*(q.den*ω-q.num) := by ring
    rw [e]
    simpa only [abs_mul,Nat.abs_cast] using abs_sub ((q.den:ℝ)*(i*ω-j)) (i*(q.den*ω-q.num))
  linarith only [he,epf_den_det (j:=j) hi (show i < q.den by omega),hh,hq.error]

end EPFDen

section EPFAxes
open Finset
open scoped Classical

variable {a b i j h m : ℕ} {ω : ℝ} {q : ℚ}

structure epfAxes (a b : ℕ) : Prop where
  right : 2 ≤ b
  order : b ≤ a
  ind : ∀ i j : ℕ, 0 < i → 0 < j → a^i ≠ b^j

lemma epfAxes.left (H : epfAxes a b) : 2 ≤ a := H.right.trans H.order

noncomputable def epfOmega (a b : ℕ) := Real.log a / Real.log b

lemma epf_log_half (hb : 2 ≤ b) : 1/2 ≤ Real.log b :=
  le_trans (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ Real.log 2)
    (Real.log_le_log (by norm_num) (by exact_mod_cast hb))

lemma epf_log_top (hb : 2 ≤ b) : Real.log b ≤ b := by
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (b:ℝ))]

lemma epfAxes.slope (H : epfAxes a b) : 1 ≤ epfOmega a b ∧ epfOmega a b ≤ 2*a := by
  have ha := H.left
  have hb := H.right
  have hp := epf_log_half hb
  have h₁ : 0 < Real.log b := by linarith
  rw [epfOmega,le_div_iff₀ h₁,div_le_iff₀ h₁,one_mul]
  exact ⟨Real.log_le_log (by positivity) (by exact_mod_cast H.order),
    by nlinarith [epf_log_top ha]⟩

lemma epfAxes.den (H : epfAxes a b) (hh : 1 ≤ h) (hq : epfDen (epfOmega a b) h q) :
    ∃ j : ℕ, 0 < j ∧ j ≤ (2*a+1)*q.den ∧
      (2:ℝ)^h * |Real.log ((a:ℝ)^q.den) - Real.log ((b:ℝ)^j)| ≤ b := by
  have hb := H.right
  have hp := epf_log_half hb
  have h₁ : 0 < Real.log b := by linarith
  have hd : (1:ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  have h₂ : (2:ℝ) ≤ 2^h := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hh
  have he := hq.error
  have hh' : |(q.den:ℝ)*epfOmega a b-q.num| * 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)).trans he
  have hj : 0 < (q.num:ℝ) := by
    nlinarith [H.slope.1,le_abs_self ((q.den:ℝ)*epfOmega a b-q.num)]
  have hj₀ : 0 < q.num := by exact_mod_cast hj
  have hj' : (q.num:ℝ) ≤ (2*a+1)*q.den := by
    nlinarith [H.slope.2,neg_le_abs ((q.den:ℝ)*epfOmega a b-q.num)]
  lift q.num to ℕ using hj₀.le with j hj''
  refine ⟨j,by omega,by exact_mod_cast hj',?_⟩
  rw [Real.log_pow,Real.log_pow]
  have hid : (q.den:ℝ) * Real.log a - j * Real.log b =
      (q.den*epfOmega a b-j)*Real.log b := by
    unfold epfOmega
    field_simp
  rw [hid,abs_mul,abs_of_pos h₁,mul_left_comm,← mul_assoc]
  push_cast at he
  exact (mul_le_mul_of_nonneg_right he h₁.le).trans (by simpa using epf_log_top hb)

lemma epf_log_near {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |x-y| ≤ |Real.log x - Real.log y| * (y+|x-y|) := by
  have hi {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : x - y ≤ (Real.log x - Real.log y) * x := by
    have hh := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at hh
    have h := mul_le_mul_of_nonneg_right hh hx.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ hx.ne'] at h
    linarith
  rw [abs_le]
  constructor
  · have hh := hi hy hx
    have h₁ := mul_le_mul_of_nonneg_right (neg_le_abs (Real.log x-Real.log y)) hy.le
    nlinarith [mul_nonneg (abs_nonneg (Real.log x-Real.log y)) (abs_nonneg (x-y))]
  · have hh := hi hx hy
    refine hh.trans (mul_le_mul (le_abs_self _) (by linarith [le_abs_self (x-y)]) hx.le (abs_nonneg _))

end EPFAxes

section EPFDenBound
open Finset
open scoped Classical

variable {a b i j h m : ℕ} {q : ℚ}

lemma epfAxes.lower (H : epfAxes a b) :
    ∃ C : ℕ, ∀ i j : ℕ, 0 < i → 0 < j →
      b^j ≤ 2^(C*(Nat.log 2 (2+i+j)+1)^3)*Nat.dist (a^i) (b^j) := by
  obtain ⟨E,hE,he⟩ := epf_height_gap H.left H.right H.ind
  refine ⟨b*E+E,fun i j hi hj => ?_⟩
  by_cases hh : E ≤ i+j
  · have hh' := he i j 0 1 1 (by simpa) (by decide) (by simp) (by decide) (by simp)
    simp only [one_mul,zero_add,mul_one] at hh'
    exact hh'.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (by omega))))
  have hd := Nat.dist_pos_of_ne (H.ind _ _ hi hj)
  have he : b^j ≤ 2^(b*E) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left b.lt_two_pow_self.le j).trans (Nat.pow_le_pow_right
      (by positivity) (show j ≤ E by omega))
  refine he.trans (le_trans ?_ (Nat.le_mul_of_pos_right _ hd))
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by positivity))

lemma epfAxes.densize (H : epfAxes a b) (hi : 0 < i) (hj : 0 < j)
    (hu : b^j ≤ 2^m*Nat.dist (a^i) (b^j))
    (hl : (2:ℝ)^h * |Real.log ((a:ℝ)^i) - Real.log ((b:ℝ)^j)| ≤ b) :
    h ≤ b+(m+1) := by
  have ha := H.left
  have hb := H.right
  let D := Nat.dist (a^i) (b^j)
  have hd : 0 < D := Nat.dist_pos_of_ne (H.ind _ _ hi hj)
  have hD : (D:ℝ) = |(a:ℝ)^i-(b:ℝ)^j| := by
    simpa [D] using epfNat_dist_real (a^i) (b^j)
  have he := epf_log_near (x:=(a:ℝ)^i) (y:=(b:ℝ)^j) (by positivity) (by positivity)
  rw [← hD] at he
  have h₁ := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2:ℝ)^h)
  rw [← mul_assoc] at h₁
  have h₂ : 2^h*D ≤ b*(b^j+D) := by
    exact_mod_cast h₁.trans (mul_le_mul_of_nonneg_right hl (by positivity))
  apply (pow_le_pow_iff_right₀ (by decide : 1 < 2)).mp
  apply Nat.le_of_mul_le_mul_right _ hd
  rw [pow_add,pow_succ,mul_assoc]
  refine h₂.trans (Nat.mul_le_mul b.lt_two_pow_self.le ?_)
  rw [mul_right_comm]
  change b^j ≤ 2^m*D at hu
  have h₃ : D ≤ 2^m*D := Nat.le_mul_of_pos_left _ (by positivity)
  omega

lemma epfAxes.denlarge (H : epfAxes a b) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ h m : ℕ, 1 ≤ h → ∀ q : ℚ, epfDen (epfOmega a b) h q →
      q.den ≤ 2^(m+2) → h ≤ C*(m+1)^3 := by
  obtain ⟨E,he⟩ := H.lower
  let c := 2*a+4
  refine ⟨b + E*(c+3)^3 + 1,by omega,fun h m hh q hq hq' => ?_⟩
  obtain ⟨j,hj,hj',hl⟩ := H.den hh hq
  have hb := H.densize q.den_pos hj (he _ _ q.den_pos hj) hl
  have h₀ : 2+q.den+j ≤ c*q.den := by
    dsimp [c]
    nlinarith [q.den_pos]
  have h₁ := h₀.trans (Nat.mul_le_mul c.lt_two_pow_self.le hq')
  rw [← pow_add] at h₁
  have h₂ : Nat.log 2 (2+q.den+j)+1 ≤ (c+3)*(m+1) := by
    have hh := Nat.log_mono_right (b:=2) h₁
    rw [Nat.log_pow (by decide)] at hh
    nlinarith
  have h₃ := Nat.mul_le_mul_left E (Nat.pow_le_pow_left h₂ 3)
  rw [mul_pow,← mul_assoc] at h₃
  rw [add_mul,add_mul,one_mul]
  have h₄ : 0 < (m+1)^3 := by positivity
  nlinarith

end EPFDenBound

section EPFPhase
open Finset
open scoped Classical

variable {a b h m t u : ℕ} {q : ℚ}

noncomputable def epfPhaseLog (a b t : ℕ) :=
  Real.log (epfQ a t) - Real.log (epfQ b t)

def epfRecord (a b m : ℕ) : Prop :=
  ∀ t u, t+a ≤ u → u < t+2^m →
    1 ≤ (2:ℝ)^(m+4)*|epfPhaseLog a b u-epfPhaseLog a b t|

lemma epf_qidx_lip (ha : 2 ≤ a) (htu : t ≤ u) : epfQIdx a u - epfQIdx a t ≤ u-t := by
  induction u,htu using Nat.le_induction with
  | base => simp
  | succ u h ih =>
    have hh := epfQIdx_succ ha u
    omega

lemma epf_qidx_shift (ha : 2 ≤ a) (htu : t+a ≤ u) : epfQIdx a t < epfQIdx a u := by
  by_contra! h
  have hh : epfQ a u ≤ epfQ a t := Nat.pow_le_pow_right (by omega) h
  have h₁ := (epfQ_ge ha u).trans_lt (hh.trans_lt (epfQ_lt ha t))
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) htu
  rw [add_comm,pow_add] at h₂
  exact h₁.not_ge ((Nat.mul_le_mul_right _ a.lt_two_pow_self.le).trans h₂)

lemma epf_q_log_diff (ha : 2 ≤ a) (htu : t ≤ u) :
    Real.log (epfQ a u) - Real.log (epfQ a t) =
      ((epfQIdx a u - epfQIdx a t:ℕ):ℝ)*Real.log a := by
  rw [epfQ_real,epfQ_real,Real.log_pow,Real.log_pow,Nat.cast_sub (epfQIdx_mono _ htu),sub_mul]

lemma epfDen.record (H : epfAxes a b) (hq : epfDen (epfOmega a b) h q)
    (h₁ : 2^(m+1) ≤ q.den) (h₂ : q.den ≤ 2^(m+2)) : epfRecord a b m := by
  intro t u ht hu
  let i := epfQIdx a u - epfQIdx a t
  let j := epfQIdx b u - epfQIdx b t
  have hi : 0 < i := Nat.sub_pos_of_lt (epf_qidx_shift H.left ht)
  have hi' : 2*i ≤ q.den := by
    refine le_trans ?_ h₁
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ ((epf_qidx_lip H.left (by omega : t ≤ u)).trans (by omega))
  have hh := hq.spacing hi hi' j
  have hpos := epf_log_half H.right
  have hp : 0 < Real.log b := by linarith
  have he : epfPhaseLog a b u-epfPhaseLog a b t =
      ((i:ℝ)*epfOmega a b-j)*Real.log b := by
    unfold epfPhaseLog epfOmega
    have e₁ := epf_q_log_diff H.left (by omega : t ≤ u)
    have e₂ := epf_q_log_diff H.right (by omega : t ≤ u)
    rw [sub_mul,mul_assoc,div_mul_cancel₀ _ hp.ne']
    dsimp [i,j]
    linarith
  rw [he,abs_mul,abs_of_pos hp,← mul_assoc]
  refine hh.trans ?_
  rw [mul_right_comm _ |(i:ℝ)*epfOmega a b-j|]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h₃ : (q.den:ℝ) ≤ 2^(m+2) := by exact_mod_cast h₂
  have h₄ := mul_le_mul_of_nonneg_left hpos (by positivity : 0 ≤ (2:ℝ)^m)
  rw [pow_add] at h₃ ⊢
  linarith

lemma epfAxes.records (H : epfAxes a b) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ h : ℕ, C < h →
      ∃ m : ℕ, m < h ∧ h ≤ C*(m+1)^3 ∧ epfRecord a b m := by
  obtain ⟨C,hC,hc⟩ := H.denlarge
  refine ⟨C,hC,fun h hh => ?_⟩
  obtain ⟨q,hq⟩ := epf_den_exists (epfOmega a b) h
  let m := Nat.log 2 q.den - 1
  have h₂ : q.den ≤ 2^(m+2) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q.den).le.trans
      (Nat.pow_le_pow_right (by decide) (by dsimp [m]; omega))
  have hs := hc h m (by omega) q hq h₂
  have hm : 0 < m := by
    by_contra! hh'
    rw [show m = 0 by omega] at hs
    simp at hs
    omega
  have h₁ : 2^(m+1) ≤ q.den := by
    rw [show m+1 = Nat.log 2 q.den by dsimp [m] at *; omega]
    exact Nat.pow_log_le_self _ q.den_ne_zero
  have hh' := (pow_le_pow_iff_right₀ (by decide : 1 < 2)).mp (h₁.trans hq.size)
  exact ⟨m,hh',hs,hq.record H h₁ h₂⟩

end EPFPhase

section EPFRoute
open Finset
open scoped Classical

variable {a b d t u v m k i j N r : ℕ} {x y : ℝ} {S : Finset ℝ} {U : Finset ℕ}
    {B : Finset ℕ} {c : Fin r → ℕ} {X Y : Fin r → ℝ} {α : Type} [Zero α]

def epfAdjacent (d t u m E : ℕ) (x y : ℝ) : Prop :=
  ∃ z : ℤ, (2:ℝ)^m * |epfQ d t*x-epfQ d u*y-z| ≤ E

structure epfRoute (a b k E : ℕ) (U : Finset ℕ) (u N : ℕ) (S : Finset ℝ)
    (C : Finset α) where
  tag : ∀ t m : ℕ, ℝ → Fin m → α
  alphabet : ∀ t m, ∀ x ∈ S, ∀ i, tag t m x i ∈ C
  live : ∀ t m, u ≤ t → t+m ≤ N → ∃ W : Finset (Fin m),
    (W.card:ℝ) ≤ k*epfCount U t (t+m) ∧
    ∀ x ∈ S, ∀ i, tag t m x i ≠ 0 → i ∈ W
  near : ∀ t s m, ∀ x ∈ S, ∀ y ∈ S, tag t m x = tag s m y →
    ∀ d ∈ ({a,b}:Finset ℕ), epfAdjacent d t s m E x y

noncomputable def epfSound (b t m : ℕ) (x : ℝ) (i : Fin m) :=
  if epfQIdx b t+i.val < epfQIdx b (t+m) then epfDigit b (epfQIdx b t+i.val) x else 0

lemma epf_sound_bound (hb : 2 ≤ b) (t m : ℕ) (x : ℝ) (i : Fin m) :
    |epfSound b t m x i| ≤ b := by
  unfold epfSound
  split
  · exact epfDigit_bound hb _ x
  · simp

lemma epf_sound_active (hb : 2 ≤ b) (hB : b ∈ B) (h₁ : u ≤ t) (h₂ : t+m ≤ N)
    (h : epfSupport B u N x ⊆ U) {i : Fin m} (hi : epfSound b t m x i ≠ 0) :
    epfTime b (epfQIdx b t+i.val) ∈ epfSlice U t (t+m) := by
  unfold epfSound at hi
  split at hi
  next hh =>
    have hp := (epfTime_lt_QIdx hb).mp hh
    have hl := (epfQIdx_le_time hb).mp (Nat.le_add_right (epfQIdx b t) i.val)
    exact epf_slice_mem.mpr ⟨hl,hp,h (mem_filter.mpr
      ⟨mem_Ico.mpr ⟨h₁.trans hl,hp.trans_le h₂⟩,b,hB,_,rfl,hi⟩)⟩
  next => contradiction

lemma epf_digit_scale (b i j : ℕ) (x : ℝ) :
    epfDigit b j ((b:ℝ)^i*x) = epfDigit b (i+j) x := by
  unfold epfDigit
  rw [← mul_assoc,← pow_add,← mul_assoc,← pow_add,show j+1+i = i+j+1 by omega,add_comm j i]

lemma epf_digit_width (hb : 2 ≤ b) (t m : ℕ) :
    2^m ≤ b*b^(epfQIdx b (t+m) - epfQIdx b t) := by
  have hh := epfQ_ge hb (t+m)
  rw [epfQ_ratio b (show t ≤ t+m by omega),pow_add] at hh
  have hh' := hh.trans (Nat.mul_le_mul_right _ (epfQ_lt hb t).le)
  rw [mul_comm b (2^t),mul_assoc] at hh'
  exact Nat.le_of_mul_le_mul_left hh' (by positivity)

lemma epf_digit_near {x y : ℝ} (hb : 2 ≤ b) (hw : 2^m ≤ b*b^k)
    (he : ∀ j < k, epfDigit b j x = epfDigit b j y) :
    ∃ z : ℤ, (2:ℝ)^m * |x-y-z| ≤ b := by
  let z := epfRound x - epfRound y
  refine ⟨z,?_⟩
  have hh := epfDigit_transport (Nat.zero_le k) (fun i _ h => he i h)
  simp only [Nat.sub_zero,pow_zero,one_mul] at hh
  have h₀ : (b:ℝ)^k * (x-y-z) =
      ((b:ℝ)^k*x - epfRound ((b:ℝ)^k*x)) - ((b:ℝ)^k*y - epfRound ((b:ℝ)^k*y)) := by
    have hh' : (epfRound ((b:ℝ)^k*x):ℝ)-epfRound ((b:ℝ)^k*y) = (b:ℝ)^k*z := by
      exact_mod_cast hh
    linarith
  have h₁ : (b:ℝ)^k * |x-y-z| ≤ 1 := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)^k),← abs_mul,h₀]
    exact (abs_sub _ _).trans (by linarith [epfRound_err ((b:ℝ)^k*x),epfRound_err ((b:ℝ)^k*y)])
  have h₂ : (2:ℝ)^m ≤ b*(b:ℝ)^k := by exact_mod_cast hw
  refine (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_right (by positivity) h₁

lemma epf_sound_near (hb : 2 ≤ b) (h : epfSound b t m x = epfSound b u m y) :
    epfAdjacent b t u m b x y := by
  let k := min (epfQIdx b (t+m)-epfQIdx b t) (epfQIdx b (u+m)-epfQIdx b u)
  have hw : 2^m ≤ b*b^k := by
    dsimp [k]
    rcases le_total (epfQIdx b (t+m)-epfQIdx b t) (epfQIdx b (u+m)-epfQIdx b u) with h₁|h₁
    · rw [min_eq_left h₁]
      exact epf_digit_width hb _ _
    · rw [min_eq_right h₁]
      exact epf_digit_width hb _ _
  unfold epfAdjacent
  rw [epfQ_real,epfQ_real]
  apply epf_digit_near hb hw
  intro j hj
  rw [epf_digit_scale,epf_digit_scale]
  obtain ⟨ht,hu⟩ := lt_min_iff.mp hj
  have jm : j < m := by
    have hh := epf_qidx_lip hb (by omega : t ≤ t+m)
    omega
  have hh := congrFun h ⟨j,jm⟩
  simpa only [epfSound,if_pos (show epfQIdx b t+j < epfQIdx b (t+m) by omega),
    if_pos (show epfQIdx b u+j < epfQIdx b (u+m) by omega)] using hh

end EPFRoute

section EPFMix
open Finset
open scoped Classical

variable {a b d t u v m k i j N r : ℕ} {x y : ℝ} {S : Finset ℝ} {U : Finset ℕ}
    {B : Finset ℕ} {c : Fin r → ℕ} {X Y : Fin r → ℝ}

noncomputable def epfMix (c : Fin r → ℕ) (X : Fin r → ℝ) :=
  ∑ i, (c i:ℝ)*X i

def epfOrigin (B : Finset ℕ) (c : Fin r → ℕ) (U : Finset ℕ) (u N : ℕ) (x : ℝ) : Prop :=
  ∃ X : Fin r → ℝ, x = epfMix c X ∧ ∀ i, epfSupport B u N (X i) ⊆ U

def epfMixer (a r : ℕ) : Finset (Fin r × Bool → ℤ) :=
  Fintype.piFinset fun _ => Icc (-(a:ℤ)) a

noncomputable def epfNotes (a b t m : ℕ) (X : Fin r → ℝ) (i : Fin m) (j : Fin r × Bool) :=
  epfSound (if j.2 then a else b) t m (X j.1) i

def epfLive (b t m : ℕ) (U : Finset ℕ) :=
  univ.filter fun i : Fin m => epfTime b (epfQIdx b t+i.val) ∈ epfSlice U t (t+m)

lemma epf_live_bound (hb : 2 ≤ b) (t m : ℕ) (U : Finset ℕ) :
    ((epfLive b t m U).card:ℝ) ≤ epfCount U t (t+m) := by
  let f := fun i : Fin m => epfTime b (epfQIdx b t+i.val)
  have hh : Set.InjOn f (epfLive b t m U) := by
    intro x _ y _ hxy
    exact Fin.ext (Nat.add_left_cancel ((epfTime_strict hb).injective hxy))
  unfold epfCount
  exact_mod_cast card_le_card_of_injOn f (fun _ h => (mem_filter.mp h).2) hh

lemma epf_mix_close {E : ℕ} (h : ∀ i, epfAdjacent d t u m E (X i) (Y i))
    (hc : E ≤ a) :
    epfAdjacent d t u m (a*∑ i, c i) (epfMix c X) (epfMix c Y) := by
  unfold epfAdjacent at h
  choose z hz using h
  refine ⟨∑ i, (c i:ℤ)*z i,?_⟩
  have he : epfQ d t * epfMix c X - epfQ d u * epfMix c Y -
      ((∑ i, (c i:ℤ)*z i:ℤ):ℝ) =
      ∑ i, (c i:ℝ)*(epfQ d t*X i - epfQ d u*Y i - z i) := by
    unfold epfMix
    push_cast
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  push_cast
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  rw [abs_mul,Nat.abs_cast,mul_left_comm,mul_comm (a:ℝ)]
  exact mul_le_mul_of_nonneg_left ((hz i).trans (by exact_mod_cast hc)) (by positivity)

lemma epf_mix_route (H : epfAxes a b) (ha : a ∈ B) (hb : b ∈ B)
    (hs : ∀ x ∈ S, epfOrigin B c U u N x) :
    Nonempty (epfRoute a b 2 (a*∑ i, c i) U u N S (epfMixer a r)) := by
  choose! X hX he using hs
  refine ⟨{ tag := fun t m x => epfNotes a b t m (X x)
            alphabet := ?_, live := ?_, near := ?_ }⟩
  · intro t m x hx i
    apply Fintype.mem_piFinset.mpr
    intro j
    rw [mem_Icc,← abs_le]
    unfold epfNotes
    split
    · exact epf_sound_bound H.left _ _ _ _
    · exact (epf_sound_bound H.right _ _ _ _).trans (by exact_mod_cast H.order)
  · intro t m ht hm
    refine ⟨epfLive a t m U ∪ epfLive b t m U,?_,?_⟩
    · have h₁ := epf_live_bound H.left t m U
      have h₂ := epf_live_bound H.right t m U
      rw [Nat.cast_ofNat,two_mul]
      exact (Nat.cast_le.mpr (card_union_le _ _)).trans (by simpa using add_le_add h₁ h₂)
    · intro x hx i hi
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
      dsimp [epfNotes] at hj
      split at hj
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,epf_sound_active H.left ha ht hm
          (he x hx j.1) hj⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,epf_sound_active H.right hb ht hm
          (he x hx j.1) hj⟩)
  · intro t s m x hx y hy h d hd
    rw [hX x hx,hX y hy]
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl
    · refine epf_mix_close (E:=d) (fun j => epf_sound_near H.left ?_) le_rfl
      funext i
      exact congrFun (congrFun h i) (j,true)
    · refine epf_mix_close (E:=d) (fun j => epf_sound_near H.right ?_) H.order
      funext i
      exact congrFun (congrFun h i) (j,false)

end EPFMix

section EPFLists
open Finset
open scoped Classical

variable {a b k E t u N m : ℕ} {S : Finset ℝ} {U : Finset ℕ}
    {α : Type} [Zero α] {C : Finset α} {L R : ℝ}

noncomputable def epfConcise (C : Finset α) (m : ℕ) (R : ℝ) :=
  (Fintype.piFinset (fun _ : Fin m => C)).filter fun f =>
    ((univ.filter fun i => f i ≠ 0).card:ℝ) ≤ R

lemma epf_alphabet_cost (C : Finset α) (L : ℝ) :
    ∑ c ∈ C, Real.exp (if c = 0 then 0 else -L) ≤
      Real.exp (C.card*Real.exp (-L)) := by
  refine le_trans (b:=∑ c ∈ C, ((if c = 0 then (1:ℝ) else 0)+Real.exp (-L))) ?_ ?_
  · apply sum_le_sum
    intro c _
    split <;> simp <;> positivity
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq']
  split <;> linarith [Real.add_one_le_exp (C.card*Real.exp (-L))]

lemma epf_short_cost (C : Finset α) (m : ℕ) (R : ℝ) (hL : 0 ≤ L) :
    ((epfConcise C m R).card:ℝ) ≤ Real.exp (C.card*Real.exp (-L)*m+L*R) := by
  let w := fun c : α => Real.exp (if c = 0 then 0 else -L)
  have hw (c : α) : 0 ≤ w c := (Real.exp_pos _).le
  have hh (f : Fin m → α) (hf : f ∈ epfConcise C m R) :
      Real.exp (-L*R) ≤ ∏ i : Fin m, w (f i) := by
    have hh := (mem_filter.mp hf).2
    unfold w
    rw [← Real.exp_sum,Real.exp_le_exp]
    have e (i : Fin m) : (if f i = 0 then 0 else -L) = (if f i ≠ 0 then -L else 0) := by simp
    simp only [e,← sum_filter,sum_const,nsmul_eq_mul]
    rw [mul_comm _ (-L)]
    exact mul_le_mul_of_nonpos_left hh (by linarith)
  have h₁ := sum_le_sum hh
  have h₂ : (∑ f ∈ epfConcise C m R, ∏ i : Fin m, w (f i)) ≤
      ∑ f ∈ Fintype.piFinset (fun _ : Fin m => C), ∏ i : Fin m, w (f i) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
      prod_nonneg (fun _ _ => hw _))
  have h₃ := h₁.trans h₂
  rw [sum_const,nsmul_eq_mul,← Finset.prod_univ_sum (fun _ : Fin m => C) (fun _ i => w i)] at h₃
  have h₄ := h₃.trans (prod_le_prod₀ (fun _ _ => sum_nonneg (fun _ _ => hw _))
    (fun _ _ => epf_alphabet_cost C L))
  rw [prod_const,card_univ,Fintype.card_fin,← Real.exp_nat_mul,mul_comm (m:ℝ)] at h₄
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-L*R))
  rw [← Real.exp_add,show C.card*Real.exp (-L)*m+L*R+-L*R = C.card*Real.exp (-L)*m by ring]
  exact h₄

lemma epfRoute.short (h : epfRoute a b k E U u N S C) (ht : u ≤ t) (hm : t+m ≤ N)
    (hu : epfCount U t (t+m) ≤ R) {x : ℝ} (hx : x ∈ S) :
    h.tag t m x ∈ epfConcise C m (k*R) := by
  obtain ⟨W,hw,hh⟩ := h.live t m ht hm
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (h.alphabet _ _ x hx),?_⟩
  refine le_trans ?_ (hw.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)))
  exact Nat.cast_le.mpr (card_le_card (fun i hi => hh _ hx _ (mem_filter.mp hi).2))

lemma epfRoute.fixed (h : epfRoute a b k E U u N S C) (ht : u ≤ t) (hm : t+m ≤ N) :
    ((S.image (h.tag t m)).card:ℝ) ≤ Real.exp (C.card*k*epfCount U t (t+m)) := by
  obtain ⟨W,hw,hh⟩ := h.live t m ht hm
  let g := fun f : Fin m → α => fun i : W => f i
  have hg : Set.InjOn g (S.image (h.tag t m)) := by
    intro f hf f' hf' he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hf'
    funext i
    by_cases hi : i ∈ W
    · exact congrFun he ⟨i,hi⟩
    · rw [not_not.mp (mt (hh x hx i) hi),not_not.mp (mt (hh y hy i) hi)]
  have hs : (S.image (h.tag t m)).card ≤ (Fintype.piFinset (fun _ : W => C)).card := by
    apply card_le_card_of_injOn g _ hg
    intro f hf
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
    exact Fintype.mem_piFinset.mpr fun i => h.alphabet t m x hx i
  rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_coe] at hs
  have hc : (C.card:ℝ) ≤ Real.exp C.card := by linarith [Real.add_one_le_exp C.card]
  refine (Nat.cast_le.mpr hs).trans ?_
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (by positivity) hc _).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_comm (W.card:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)

end EPFLists

section EPFProximity
open Finset
open scoped Classical

variable {a b k E t s u N m : ℕ} {S : Finset ℝ} {U : Finset ℕ}
    {α : Type} [Zero α] {C : Finset α} {x y z w : ℝ}

lemma epf_log_lip (hx : 1/2 ≤ |x|) (hy : 1/2 ≤ |y|) :
    |Real.log |x| - (Real.log |y|)| ≤ 2 * |x-y| := by
  have hh {x y : ℝ} (hx : 1/2 ≤ |x|) (hy : 1/2 ≤ |y|) :
      Real.log |x| - Real.log |y| ≤ 2*|x-y| := by
    have hp : 0 < |x| := by linarith
    have hq : 0 < |y| := by linarith
    rw [← Real.log_div hp.ne' hq.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hp hq)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hq]
    linarith [abs_sub_abs_le_abs_sub x y,mul_le_mul_of_nonneg_left hy (abs_nonneg (x-y))]
  rw [abs_le]
  exact ⟨neg_le.mp (by rw [neg_sub,abs_sub_comm]; exact hh hy hx),hh hx hy⟩

lemma epf_log_rewrite (H : epfAxes a b) (t : ℕ) (hx : x ≠ 0) :
    epfPhaseLog a b t = Real.log |epfQ a t*x| - Real.log |epfQ b t*x| := by
  have ha := epfQ_pos H.left t
  have hb := epfQ_pos H.right t
  rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),epfPhaseLog]
  ring

lemma epf_small_mod (h : ∃ n : ℤ, (2:ℝ)^m * |x-n| ≤ E)
    (hx : |x| ≤ 1/2) : (2:ℝ)^m * |x| ≤ E := by
  obtain ⟨n,hn⟩ := h
  rcases eq_or_ne n 0 with rfl|hne
  · simpa using hn
  have hh : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hne
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hn
  have h₁ := abs_sub x (x-(n:ℝ))
  rw [sub_sub_cancel] at h₁
  linarith

lemma epf_adjacent_pair {d : ℕ} (h : epfAdjacent d t s m E x z)
    (h' : epfAdjacent d t s m E y w)
    (hh : |epfQ d t*(x-y)-epfQ d s*(z-w)| ≤ 1/2) :
    (2:ℝ)^m * |epfQ d t*(x-y)-epfQ d s*(z-w)| ≤ 2*E := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨n',hn'⟩ := h'
  suffices (2:ℝ)^m * |epfQ d t*(x-y)-epfQ d s*(z-w)| ≤ (↑(2*E:ℕ):ℝ) by simpa
  apply epf_small_mod _ hh
  refine ⟨n-n',?_⟩
  have he : epfQ d t*(x-y)-epfQ d s*(z-w) - ((n-n':ℤ):ℝ) =
      (epfQ d t*x-epfQ d s*z-n) - (epfQ d t*y-epfQ d s*w-n') := by push_cast; ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)).trans ?_
  push_cast
  linarith

lemma epf_q_wit {d : ℕ} (hd : 2 ≤ d) (hx : 1 < |x| * 2^(t+1)) :
    1/2 ≤ |epfQ d t*x| := by
  rw [abs_mul,Nat.abs_cast]
  rw [pow_succ] at hx
  linarith [mul_le_mul_of_nonneg_right (epfQ_ge_real hd t) (abs_nonneg x)]

lemma epf_log_phase_near (H : epfAxes a b) (hx : 1 < |x| * 2^(t+1))
    (hy : 1 < |y| * 2^(s+1))
    (h : ∀ d ∈ ({a,b}:Finset ℕ), (2:ℝ)^m * |epfQ d t*x-epfQ d s*y| ≤ 2*E) :
    (2:ℝ)^m * |epfPhaseLog a b t - epfPhaseLog a b s| ≤ 8*E := by
  have hn : x ≠ 0 := by intro hh; norm_num [hh] at hx
  have hn' : y ≠ 0 := by intro hh; norm_num [hh] at hy
  have hh (d : ℕ) (hd : 2 ≤ d) (hd' : d ∈ ({a,b}:Finset ℕ)) :
      (2:ℝ)^m * |Real.log |epfQ d t*x|- (Real.log |epfQ d s*y|)| ≤ 4*E := by
    refine (mul_le_mul_of_nonneg_left (epf_log_lip (epf_q_wit hd hx) (epf_q_wit hd hy))
      (by positivity)).trans ?_
    linarith [h d hd']
  rw [epf_log_rewrite H t hn,epf_log_rewrite H s hn',sub_sub_sub_comm]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)).trans ?_
  linarith [hh a H.left (by simp),hh b H.right (by simp)]

end EPFProximity

section EPFTicks
open Finset
open scoped Classical

variable {a b d k E t s u v N m : ℕ} {S : Finset ℝ} {U : Finset ℕ}
    {α : Type} [Zero α] {C : Finset α} {x y z w : ℝ}

def epfBoxes (a : ℕ) : Finset ℤ := Icc (-(4*(a:ℤ)+1)) (4*a+1)
noncomputable def epfTick (a t : ℕ) (x : ℝ) := ⌊(2:ℝ)*epfQ a t*x⌋

lemma epf_tick_mem (hd : 2 ≤ d) (hd' : d ≤ a) (hx : |x| *2^t ≤ 2) :
    epfTick d t x ∈ epfBoxes a := by
  have hh : |(2:ℝ)*epfQ d t*x| ≤ (4:ℝ)*a := by
    rw [abs_mul,abs_mul,Nat.abs_cast,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h₁ := mul_le_mul_of_nonneg_right (epfQ_lt_real hd t).le (abs_nonneg x)
    have h₂ := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) d)
    linarith [show (d:ℝ) ≤ a by exact_mod_cast hd']
  rw [abs_le] at hh
  have h₁ := Int.floor_le ((2:ℝ)*epfQ d t*x)
  have h₂ := Int.lt_floor_add_one ((2:ℝ)*epfQ d t*x)
  rw [epfBoxes,mem_Icc,epfTick]
  constructor
  · exact_mod_cast (show -(4*(a:ℝ)+1) ≤ (⌊(2:ℝ)*epfQ d t*x⌋:ℝ) by linarith)
  · exact_mod_cast (show (⌊(2:ℝ)*epfQ d t*x⌋:ℝ) ≤ 4*a+1 by linarith)

lemma epf_tick_close (h : epfTick d t x = epfTick d s y) :
    |epfQ d t*x-epfQ d s*y| ≤ 1/2 := by
  have h₁ := Int.floor_le ((2:ℝ)*epfQ d t*x)
  have h₂ := Int.lt_floor_add_one ((2:ℝ)*epfQ d t*x)
  unfold epfTick at h
  rw [h] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith [Int.floor_le ((2:ℝ)*epfQ d s*y),Int.lt_floor_add_one ((2:ℝ)*epfQ d s*y)]

def epfJump (t : ℕ) (x y : ℝ) := 1 < |x-y| * 2^(t+1) ∧ |x-y| * 2^t ≤ 1

noncomputable def epfRoute.label (F : epfRoute a b k E U u N S C) (m t : ℕ) (x y : ℝ) :=
  (t % a,epfTick a t (x-y),epfTick b t (x-y),F.tag t m x,F.tag t m y)

lemma epfRoute.label_sep (F : epfRoute a b k E U u N S C) (H : epfAxes a b)
    (hr : epfRecord a b m) (ht : t < s) (hs : s < t+2^m)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hw : w ∈ S)
    (h₁ : epfJump t x y) (h₂ : epfJump s z w) :
    F.label (m+(E+8)) t x y ≠ F.label (m+(E+8)) s z w := by
  intro hh
  simp only [epfRoute.label,Prod.mk.injEq] at hh
  obtain ⟨hm,ha,hb,hx',hy'⟩ := hh
  have ht' : t+a ≤ s := by
    have hd : a ∣ s-t := (Nat.modEq_iff_dvd' ht.le).mp hm
    have hp := Nat.le_of_dvd (Nat.sub_pos_of_lt ht) hd
    omega
  have hh := epf_log_phase_near (m:=m+(E+8)) (E:=E) H h₁.1 h₂.1
    (fun d hd => epf_adjacent_pair (F.near t s _ x hx z hz hx' d hd)
      (F.near t s _ y hy w hw hy' d hd) (by
        simp only [mem_insert,mem_singleton] at hd
        rcases hd with rfl|rfl
        · exact epf_tick_close ha
        · exact epf_tick_close hb))
  rw [abs_sub_comm,pow_add,pow_add] at hh
  have hr' := hr t s ht' hs
  rw [pow_add] at hr'
  have hu := mul_le_mul_of_nonneg_left hr' (by positivity : 0 ≤ (2:ℝ)^E)
  linarith [show (E:ℝ) < 2^E by exact_mod_cast E.lt_two_pow_self]

end EPFTicks

section EPFRecord
open Finset
open scoped Classical

variable {a b k E t s u v N m : ℕ} {S : Finset ℝ} {U T : Finset ℕ}
    {α : Type} [Zero α] {C : Finset α} {x y z w R L : ℝ}

def epfWits (u v : ℕ) (S : Finset ℝ) (T : Finset ℕ) : Prop :=
  ∀ t ∈ T, u ≤ t ∧ t < v ∧ ∃ x ∈ S, ∃ y ∈ S, epfJump t x y

lemma epfWits.subset {T' : Finset ℕ} (h : epfWits u v S T) (ht : T' ⊆ T) :
    epfWits u v S T' := fun t h' => h t (ht h')

def epfTickCap (a : ℕ) := a*(epfBoxes a).card*(epfBoxes a).card

lemma epfRoute.record_card (F : epfRoute a b k E U u N S C) (H : epfAxes a b)
    (hr : epfRecord a b m) (hs : T ⊆ Ico s (s+2^m)) (hw : epfWits u N S T)
    (hu : ∀ t ∈ T, t+(m+(E+8)) ≤ N ∧ epfCount U t (t+(m+(E+8))) ≤ R) :
    T.card ≤ epfTickCap a * ((epfConcise C (m+(E+8)) (k*R)).card)^2 := by
  let d := m+(E+8)
  let A := epfConcise C d (k*R)
  let D := range a ×ˢ epfBoxes a ×ˢ epfBoxes a ×ˢ A ×ˢ A
  choose! X hX Y hY hp using fun t ht => (hw t ht).2.2
  let f := fun t => F.label d t (X t) (Y t)
  have he (t) (ht : t ∈ T) : f t ∈ D := by
    have hh := (hp t ht).2.trans (by norm_num : (1:ℝ) ≤ 2)
    have h₀ := (hw t ht).1
    have hh' := hu t ht
    simp only [f,epfRoute.label,D,mem_product,mem_range]
    exact ⟨Nat.mod_lt _ (by have := H.left; omega),epf_tick_mem H.left le_rfl hh,
      epf_tick_mem H.right H.order hh,F.short h₀ hh'.1 hh'.2 (hX _ ht),
      F.short h₀ hh'.1 hh'.2 (hY _ ht)⟩
  have hn (t) (ht : t ∈ T) (z) (hz : z ∈ T) (htz : t < z) : f t ≠ f z := by
    obtain ⟨ht',_⟩ := mem_Ico.mp (hs ht)
    obtain ⟨_,hz'⟩ := mem_Ico.mp (hs hz)
    exact F.label_sep H hr htz (by omega) (hX _ ht) (hY _ ht) (hX _ hz) (hY _ hz)
      (hp _ ht) (hp _ hz)
  have hi : Set.InjOn f T := by
    intro t ht z hz eq
    exact le_antisymm (not_lt.mp (fun h => hn _ hz _ ht h eq.symm))
      (not_lt.mp (fun h => hn _ ht _ hz h eq))
  refine (card_le_card_of_injOn f he hi).trans_eq ?_
  simp only [D,A,epfTickCap,card_product,card_range,d]
  ring

lemma epfRoute.record_bound (F : epfRoute a b k E U u N S C) (H : epfAxes a b)
    (hr : epfRecord a b m) (hv : v ≤ N) (hw : epfWits u v S T)
    (hu : ∀ t ∈ T, t+(m+(E+8)) ≤ v → epfCount U t (t+(m+(E+8))) ≤ R)
    (hL : 0 ≤ L) (s : ℕ) :
    epfCount T s (s+2^m) ≤ ((m+(E+8):ℕ):ℝ) + epfTickCap a *
      Real.exp (2*(C.card*Real.exp (-L)*((m+(E+8):ℕ):ℝ)+L*(k*R))) := by
  let d := m+(E+8)
  let T' := epfSlice T s (s+2^m)
  let V := T'.filter fun t => t+d ≤ v
  have hV : V ⊆ T := fun _ h => (epf_slice_mem.mp (mem_filter.mp h).1).2.2
  have h₁ : V ⊆ Ico s (s+2^m) := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have h₂ : epfWits u N S V := by
    intro t ht
    obtain ⟨h,h',hh⟩ := hw _ (hV ht)
    exact ⟨h,h'.trans_le hv,hh⟩
  have h₃ := F.record_card H hr h₁ h₂ (fun t h =>
    ⟨(mem_filter.mp h).2.trans hv,hu _ (hV h) (mem_filter.mp h).2⟩)
  have h₄ : T' ⊆ Ico (v-d) v ∪ V := by
    intro t ht
    have hh := (hw _ (epf_slice_mem.mp ht).2.2).2.1
    by_cases h : t+d ≤ v
    · exact mem_union_right _ (mem_filter.mpr ⟨ht,h⟩)
    exact mem_union_left _ (mem_Ico.mpr ⟨by omega,hh⟩)
  have h₅ := (card_le_card h₄).trans (card_union_le _ _)
  rw [Nat.card_Ico] at h₅
  have hs : T'.card ≤ d+epfTickCap a * ((epfConcise C d (k*R)).card)^2 :=
    h₅.trans (Nat.add_le_add (by omega) h₃)
  refine (Nat.cast_le.mpr hs).trans ?_
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,two_mul,Real.exp_add,← sq]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (epf_short_cost C d (k*R) hL) _) (by positivity))

end EPFRecord

section EPFDom
open Finset Filter
open scoped Classical

variable {a b k E t s u v N m h : ℕ} {S : Finset ℝ} {U T : Finset ℕ}
    {α : Type} [Zero α] {C : Finset α} {x y z w R L : ℝ}

lemma epf_dom_pow (k : ℕ) (A : ℝ) (hR : 1 < R) :
    ∀ᶠ n : ℕ in atTop, A * (n+1:ℝ)^k ≤ R^n := by
  have hh := (tendsto_pow_const_div_const_pow_of_one_lt k hR).const_mul (|A| *2^k)
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop 1] with n he hn
  change |A| *2^k*((n:ℝ)^k/R^n) < 1 at he
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,mul_assoc,← mul_pow] at he
  exact le_trans (mul_le_mul (le_abs_self A)
    (pow_le_pow_left₀ (by positivity) (by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]) _)
    (by positivity) (abs_nonneg _)) he.le

lemma epf_nat_log_tend : Tendsto (Nat.log 2) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (2^b)] with n hn
  exact (Nat.le_log_iff_pow_le (by decide) (Nat.ne_of_gt ((Nat.two_pow_pos b).trans_le hn))).mpr hn

lemma epf_dom_log (k : ℕ) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A * ((Nat.log 2 n:ℝ)+1)^k ≤ n := by
  filter_upwards [epf_nat_log_tend.eventually (epf_dom_pow k A (by norm_num : (1:ℝ) < 2)),
    eventually_ge_atTop 1] with n he hn
  exact he.trans (by exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega))

lemma epf_dom_pow_nat (k A : ℕ) :
    ∀ᶠ n : ℕ in atTop, A * (n+1)^k ≤ 2^n := by
  filter_upwards [epf_dom_pow k A (by norm_num : (1:ℝ) < 2)] with n he
  exact_mod_cast he

lemma epf_dom_log_nat (k A : ℕ) :
    ∀ᶠ n : ℕ in atTop, A * (Nat.log 2 n+1)^k ≤ n := by
  filter_upwards [epf_dom_log k A] with n he
  exact_mod_cast he

lemma epf_log_cap (a E : ℕ) :
    ∀ᶠ m : ℕ in atTop, ((m+(E+8):ℕ):ℝ) + epfTickCap a * Real.exp ((m:ℝ)/8) ≤
      Real.exp ((m:ℝ)/4) := by
  filter_upwards [epf_dom_pow 1 ((E:ℝ)+8+epfTickCap a)
    (by rw [Real.one_lt_exp_iff]; norm_num : 1 < Real.exp (1/8))] with m he
  rw [pow_one,← Real.exp_nat_mul,show (m:ℝ)*(1/8) = m/8 by ring] at he
  rw [show (m:ℝ)/4 = m/8 + m/8 by ring,Real.exp_add]
  push_cast
  let T := Real.exp ((m:ℝ)/8)
  have ht : 1 ≤ T := Real.one_le_exp_iff.mpr (by positivity)
  have hh : (m:ℝ)+(E+8)+epfTickCap a ≤ T := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hh (zero_le_one.trans ht)]

lemma epf_log_loss (A : ℕ) :
    ∀ᶠ m : ℕ in atTop, Real.exp ((m:ℝ)/4) * ((A:ℝ)*(m+1)^3)^4 ≤ 2^m := by
  have h₀ : 1 < (2:ℝ) / Real.exp (1/4) := by
    rw [one_lt_div (Real.exp_pos _),← Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.log_two_gt_d9]
  filter_upwards [epf_dom_pow 12 ((A:ℝ)^4) h₀] with m he
  rw [div_pow,le_div_iff₀ (by positivity),← Real.exp_nat_mul] at he
  convert he using 1
  rw [show (m:ℝ)*(1/4) = m/4 by ring]
  ring

end EPFDom

section EPFInitial
open Finset Filter
open scoped Classical

variable {a b k E t s u v N m h J : ℕ} {S : Finset ℝ} {U T : Finset ℕ}
    {α : Type} [Zero α] {C : Finset α} {x y z w R L γ : ℝ}

noncomputable def epfTune (C : Finset α) := 1 + 64*(C.card:ℝ)
noncomputable def epfGamma (C : Finset α) (k : ℕ) := 1 / (64 * epfTune C * ((k:ℝ)+1))

lemma epf_tune_pos (C : Finset α) : 0 < epfTune C := by unfold epfTune; positivity

lemma epf_gamma_pos (C : Finset α) (k : ℕ) : 0 < epfGamma C k := by
  have hh := epf_tune_pos C
  unfold epfGamma
  positivity

lemma epf_tuned (C : Finset α) (k : ℕ) :
    C.card*Real.exp (-epfTune C) + epfTune C*k*epfGamma C k ≤ 1/32 := by
  have hh := epf_tune_pos C
  have h₁ : C.card*Real.exp (-epfTune C) ≤ 1/64 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have he := Real.add_one_le_exp (epfTune C)
    unfold epfTune at *
    linarith
  have h₂ : epfTune C*k*epfGamma C k ≤ 1/64 := by
    rw [epfGamma,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 64)]
    linarith
  linarith

def epfThin (U T : Finset ℕ) (v J : ℕ) (γ : ℝ) : Prop :=
  ∀ t ∈ T, ∀ n : ℕ, J ≤ n → t+n ≤ v → epfCount U t (t+n) ≤ γ*n

lemma epf_count_blocks (T : Finset ℕ) (m h : ℕ)
    (h₁ : ∀ s, epfCount T s (s+2^m) * L ≤ 2^m)
    (h₂ : m ≤ h) (s : ℕ) : epfCount T s (s+2^h)*L ≤ 2^h := by
  induction h,h₂ using Nat.le_induction generalizing s with
  | base => exact h₁ _
  | succ h _ ih =>
    rw [pow_succ,pow_succ,mul_two (2^h:ℕ),← add_assoc]
    rw [← epf_count_add T (Nat.le_add_right _ (2^h)) (Nat.le_add_right _ _)]
    linarith [ih s,ih (s+2^h)]

lemma epf_initial_records (a b k E J : ℕ) (C : Finset α) (H : epfAxes a b) :
    ∀ᶠ m : ℕ in atTop, epfRecord a b m → ∀ {U T : Finset ℕ} {u v N : ℕ} {S : Finset ℝ},
    epfRoute a b k E U u N S C → v ≤ N → epfWits u v S T →
      epfThin U T v J (epfGamma C k) →
      ∀ s, epfCount T s (s+2^m) ≤ Real.exp ((m:ℝ)/4) := by
  filter_upwards [epf_log_cap a E,eventually_ge_atTop (E+8+J)] with m hcap hm
  intro hr U T u v N S F hv hw hu s
  let d := m+(E+8)
  have he := F.record_bound H hr hv hw (fun t ht => hu t ht d (by dsimp [d]; omega))
    (epf_tune_pos C).le s
  refine he.trans (le_trans ?_ hcap)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Real.exp_le_exp]
  have h₁ := mul_le_mul_of_nonneg_right (epf_tuned C k) (Nat.cast_nonneg (α:=ℝ) d)
  have h₂ : (d:ℝ) ≤ 2*m := by exact_mod_cast (show d ≤ 2*m by dsimp [d]; omega)
  change 2 * (C.card*Real.exp (-epfTune C)*(d:ℝ)+epfTune C*(k*(epfGamma C k*d))) ≤ _
  linarith

lemma epf_initial (a b k E J : ℕ) (C : Finset α) (H : epfAxes a b) :
    ∀ᶠ h : ℕ in atTop, ∀ {U T : Finset ℕ} {u v N : ℕ} {S : Finset ℝ},
    epfRoute a b k E U u N S C → v ≤ N → epfWits u v S T →
      epfThin U T v J (epfGamma C k) →
      ∀ s, epfCount T s (s+2^h) * (h:ℝ)^4 ≤ 2^h := by
  obtain ⟨A,hA,hrec⟩ := H.records
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((epf_initial_records a b k E J C H).and (epf_log_loss A))
  filter_upwards [eventually_gt_atTop (A*(M+1)^3+A)] with h hh
  intro U T u v N S F hv hw hu
  obtain ⟨m,hm,hm',hr⟩ := hrec h (by omega)
  have hm₀ : M ≤ m := by
    by_contra! hmt
    have hh' := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega : m+1 ≤ M+1) 3)
    omega
  obtain ⟨he,hL⟩ := hM m hm₀
  refine epf_count_blocks _ m _ (fun s => ?_) hm.le
  exact le_trans (mul_le_mul (he hr F hv hw hu s)
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm') _) (by positivity)
    (Real.exp_pos _).le) hL

end EPFInitial
