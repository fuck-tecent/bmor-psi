import Conjectures.Erdos.P124.Part21
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section

open Finset MeasureTheory Metric Module
section
variable {α E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma esPack_ball {S : Finset α} (f : α → E) {s T : ℝ} (hs : 0 < s) (hT : s ≤ T)
    (h : ∀ i ∈ S, ‖f i‖ ≤ T)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → s/2 ≤ dist (f i) (f j)) :
    (S.card : ℝ) ≤ (8*T/s)^finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hp := hs.trans_le hT
  have hdis : Set.PairwiseDisjoint (S : Set α) (fun i => ball (f i) (s/4)) := by
    intro i hi j hj hij
    apply Metric.ball_disjoint_ball
    linarith [hsep i hi j hj hij]
  have hsub : (⋃ i ∈ S, ball (f i) (s/4)) ⊆ ball (0:E) (2*T) := by
    refine Set.iUnion₂_subset fun i hi => Metric.ball_subset_ball' ?_
    rw [dist_zero_right]
    linarith [h i hi]
  have hvol (z : E) (r : ℝ) (hr : 0 < r) :
      μ.real (ball z r) = r^finrank ℝ E * μ.real (ball 0 1) := by
    rw [measureReal_def, μ.addHaar_ball_of_pos _ hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hunit : 0 < μ.real (ball 0 1) := ENNReal.toReal_pos
    (Metric.measure_ball_pos μ _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hcmp := measureReal_mono (μ:=μ) hsub measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset hdis (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne), hvol _ _ (by positivity)] at hcmp
  simp only [hvol _ _ (show (0:ℝ) < s/4 by positivity), Finset.sum_const,
    nsmul_eq_mul, ← mul_assoc] at hcmp
  have hh := le_of_mul_le_mul_right hcmp hunit
  rw [show 8*T/s = 2*T/(s/4) from by ring, div_pow]
  exact (le_div_iff₀ (by positivity)).mpr hh

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma esPack_cover (S : Finset α) (f : α → E) {s : ℝ} (hs : 0 < s) :
    ∃ U ⊆ S, (∀ i ∈ U, ∀ j ∈ U, i ≠ j → s/2 ≤ dist (f i) (f j)) ∧
      ∀ i ∈ S, ∃ j ∈ U, dist (f i) (f j) < s/2 := by
  classical
  let P (U : Finset α) := ∀ i ∈ U, ∀ j ∈ U, i ≠ j → s/2 ≤ dist (f i) (f j)
  have he : (S.powerset.filter P).Nonempty := ⟨∅,by simp [P]⟩
  obtain ⟨U,hU,hmax⟩ := Finset.exists_max_image _ Finset.card he
  obtain ⟨hu,hsep⟩ := Finset.mem_filter.mp hU
  have hus := Finset.mem_powerset.mp hu
  refine ⟨U,hus,hsep,?_⟩
  intro i hi
  by_contra! h
  have hne : i ∉ U := fun hmem => by
    have := h i hmem
    rw [dist_self] at this
    linarith
  have hp : P (insert i U) := by
    intro j hj l hl hjl
    rcases Finset.mem_insert.mp hj with rfl|hj'
    · rcases Finset.mem_insert.mp hl with rfl|hl
      · contradiction
      exact h _ hl
    rcases Finset.mem_insert.mp hl with rfl|hl
    · rw [dist_comm]; exact h _ hj'
    exact hsep _ hj' _ hl hjl
  have hh := hmax (insert i U) (mem_filter.mpr
    ⟨mem_powerset.mpr (Finset.insert_subset hi hus),hp⟩)
  simp [hne] at hh

lemma esPack_span {S : Finset α} (f : α → E) {s T : ℝ} (hs : 0 < s) (hT : s ≤ T)
    {W : Submodule ℝ E}
    (h : ∀ i ∈ S, ∀ j ∈ S, f i - f j ∈ W)
    (hd : ∀ i ∈ S, ∀ j ∈ S, dist (f i) (f j) ≤ T)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → s/2 ≤ dist (f i) (f j)) :
    (S.card : ℝ) ≤ (8*T/s)^finrank ℝ W := by
  classical
  have hpos := hs.trans_le hT
  rcases S.eq_empty_or_nonempty with he|⟨j,hj⟩
  · rw [he,card_empty,Nat.cast_zero]; positivity
  let g (i : α) : W := if hi : i ∈ S then ⟨f i-f j,h i hi j hj⟩ else 0
  have hg (i) (hi : i ∈ S) : (g i : E) = f i - f j := by simp [g,hi]
  apply esPack_ball g hs hT
  · intro i hi
    change ‖(g i : E)‖ ≤ T
    rw [hg i hi, ← dist_eq_norm]
    exact hd i hi j hj
  intro i hi l hl hil
  change _ ≤ dist (g i : E) (g l : E)
  rw [hg i hi, hg l hl, dist_sub_right]
  exact hsep i hi l hl hil

end
end

section

open Finset MeasureTheory Metric Module
section
variable {α E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def esSmallRank (S : Finset α) (f : α → E) (n : ℕ) : Prop :=
  ∃ W : Submodule ℝ E, finrank ℝ W ≤ n ∧ ∀ x ∈ S, ∀ y ∈ S, f x - f y ∈ W

def esRankBelow (S : Finset α) (f : α → E) (s : ℝ) (n : ℕ) : Prop :=
  ∃ W : Submodule ℝ E, finrank ℝ W ≤ n ∧
    ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) < s → f x - f y ∈ W

def esPConst : ℕ → ℝ
  | 0 => 1
  | n+1 => 8^(n+1)*esPConst n

lemma esPConst_pos (n : ℕ) : 0 < esPConst n := by
  induction n with
  | zero => simp [esPConst]
  | succ n ih => rw [esPConst]; positivity

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma esPack_total (S : Finset α) (f : α → E) (U : Finset α)
    {s : ℝ} (hcover : ∀ i ∈ S, ∃ j ∈ U, dist (f i) (f j) < s/2)
    {P B : ℝ} (hp : 0 ≤ P)
    (h : ∀ V ⊆ S, (∀ a ∈ V, ∀ b ∈ V, dist (f a) (f b) < s) → (V.card : ℝ)*P ≤ B) :
    (S.card : ℝ)*P ≤ U.card * B := by
  classical
  let V (j : α) := S.filter fun i => dist (f i) (f j) < s/2
  have hh (j : α) : ((V j).card : ℝ)*P ≤ B := by
    apply h _ (Finset.filter_subset _ _)
    intro a ha b hb
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    exact (dist_triangle_right _ _ (f j)).trans_lt (by linarith)
  have he : S ⊆ U.biUnion V := by
    intro i hi
    obtain ⟨j,hj,hij⟩ := hcover _ hi
    exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨hi,hij⟩⟩
  have hc : S.card ≤ ∑ j ∈ U, (V j).card :=
    (Finset.card_le_card he).trans Finset.card_biUnion_le
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hc) hp).trans
  rw [Nat.cast_sum, Finset.sum_mul]
  simpa using Finset.sum_le_sum (s:=U) (fun j _ => hh j)

lemma esPack_iter (f : α → E) (hf : Function.Injective f) {n : ℕ}
    (S : Finset α) (r : Fin n → ℝ) (T : ℝ) (hT : 0 < T)
    (hr : ∀ i, 0 < r i) (hmono : Monotone r) (hu : ∀ i, r i ≤ T)
    (hd : ∀ i ∈ S, ∀ j ∈ S, dist (f i) (f j) ≤ T) (hk : esSmallRank S f n)
    (ha : ∀ i : Fin n, esRankBelow S f (r i) i.val) :
    (S.card : ℝ) * (∏ i, r i) ≤ esPConst n * T^n := by
  induction n generalizing S T with
  | zero =>
    obtain ⟨W,hW,h⟩ := hk
    have hw := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hW)
    have h1 : S.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
      hf (sub_eq_zero.mp (by simpa [hw] using h a ha b hb))
    simpa [esPConst] using (show (S.card : ℝ) ≤ 1 by exact_mod_cast h1)
  | succ n ih =>
    let s := r (Fin.last n)
    let r' := fun i : Fin n => r i.castSucc
    have hs : 0 < s := hr _
    have hst : s ≤ T := hu _
    obtain ⟨U,hU,hsep,hcover⟩ := esPack_cover S f hs
    obtain ⟨W,hW,h⟩ := hk
    have hu' : (U.card : ℝ) ≤ (8*T/s)^(n+1) := by
      apply (esPack_span f hs hst (W:=W)
        (fun i hi j hj => h i (hU hi) j (hU hj))
        (fun i hi j hj => hd i (hU hi) j (hU hj)) hsep).trans
      exact pow_le_pow_right₀ (by rw [one_le_div hs]; linarith) hW
    have hh (V : Finset α) (hV : V ⊆ S)
        (hv : ∀ a ∈ V, ∀ b ∈ V, dist (f a) (f b) < s) :
        (V.card : ℝ) * (∏ i, r' i) ≤ esPConst n * s^n := by
      apply ih V r' s hs (fun i => hr _) (fun _ _ hij => hmono (Fin.castSucc_le_castSucc_iff.mpr hij))
        (fun i => hmono (Fin.castSucc_lt_last i).le) (fun i hi j hj => (hv i hi j hj).le)
      · obtain ⟨W',hw',hh'⟩ := ha (Fin.last n)
        exact ⟨W',hw',fun i hi j hj => hh' i (hV hi) j (hV hj) (hv i hi j hj)⟩
      intro i
      obtain ⟨W',hw',hh'⟩ := ha i.castSucc
      exact ⟨W',hw',fun a ha b hb => hh' a (hV ha) b (hV hb)⟩
    have ht := esPack_total S f U hcover
      (show 0 ≤ ∏ i, r' i from Finset.prod_nonneg (fun _ _ => (hr _).le)) hh
    rw [Fin.prod_univ_castSucc,← mul_assoc,esPConst]
    apply (mul_le_mul_of_nonneg_right ht hs.le).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu'
      (mul_nonneg (esPConst_pos _).le (by positivity))) hs.le).trans
    apply le_of_eq
    rw [div_pow,mul_pow, pow_succ s]
    field_simp

end
end

section

open Finset MeasureTheory Metric Module
section
variable {α E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def esFew (f : α → E) (S : Finset α) (s : ℝ) (n : ℕ) : Prop :=
  ∃ W : Submodule ℝ E, finrank ℝ W ≤ n ∧ ∀ x ∈ S, ‖f x‖ < s → f x ∈ W

def esMany (f : α → E) (S : Finset α) (n : ℕ) : Prop :=
  ∀ W : Submodule ℝ E, finrank ℝ W < n → ∃ x ∈ S, f x ∉ W

omit [FiniteDimensional ℝ E] in
lemma esChoose (f : α → E) (S : Finset α) {n : ℕ} (hm : esMany f S n) :
    ∃ b : Fin n → α, (∀ i, b i ∈ S) ∧ LinearIndependent ℝ (fun i => f (b i)) ∧
      Monotone (fun i => ‖f (b i)‖) ∧ (∀ i, esFew f S ‖f (b i)‖ i.val) ∧
      ∀ x ∈ S, f x ∉ Submodule.span ℝ (Set.range fun i => f (b i)) →
        ∀ i, ‖f (b i)‖ ≤ ‖f x‖ := by
  classical
  induction n with
  | zero =>
    exact ⟨Fin.elim0, by simp, linearIndependent_empty_type, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun _ _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨b,hb,hli,hmo,hf,hmin⟩ := ih (fun W hW => hm W (Nat.lt_succ_of_lt hW))
    let W := Submodule.span ℝ (Set.range fun i => f (b i))
    have hW : finrank ℝ W = n := by rw [finrank_span_eq_card hli, Fintype.card_fin]
    obtain ⟨x,hx,hx'⟩ := hm W (by omega)
    let T := S.filter fun z => f z ∉ W
    obtain ⟨y,hy,hy'⟩ := Finset.exists_min_image T (fun z => ‖f z‖)
      ⟨x,mem_filter.mpr ⟨hx,hx'⟩⟩
    obtain ⟨hys,hyn⟩ := mem_filter.mp hy
    let a : Fin (n+1) → α := Fin.snoc b y
    have ha (i : Fin n) : a i.castSucc = b i := Fin.snoc_castSucc _ _ _
    have hl : a (Fin.last n) = y := Fin.snoc_last _ _
    have hi (i : Fin n) : ‖f (b i)‖ ≤ ‖f y‖ := hmin y hys hyn i
    refine ⟨a,?_,?_,?_,?_,?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => rwa [hl]
      | cast i => rw [ha]; exact hb i
    · have he : (fun i => f (a i)) = Fin.snoc (fun i => f (b i)) (f y) := by
        funext i
        cases i using Fin.lastCases <;> simp [ha,hl]
      rw [he,linearIndependent_finSnoc]
      exact ⟨hli,hyn⟩
    · intro i j hij
      cases j using Fin.lastCases with
      | last =>
        cases i using Fin.lastCases with
        | last => exact le_rfl
        | cast i => simpa [ha,hl] using hi i
      | cast j =>
        cases i using Fin.lastCases with
        | last => exact ((Fin.castSucc_lt_last j).not_ge hij).elim
        | cast i =>
          simpa [ha] using hmo (Fin.castSucc_le_castSucc_iff.mp hij)
    · intro i
      cases i using Fin.lastCases with
      | last =>
        rw [hl]
        exact ⟨W,hW.le,fun z hz hlt => by
          by_contra hn
          exact hlt.not_ge (hy' z (mem_filter.mpr ⟨hz,hn⟩))⟩
      | cast i => rw [ha]; exact hf i
    · intro z hz hne i
      have hw : W ≤ Submodule.span ℝ (Set.range fun i => f (a i)) :=
        Submodule.span_mono fun p hp => by
          obtain ⟨j,rfl⟩ := hp
          exact ⟨j.castSucc, by simp only [ha]⟩
      have hlt : ‖f y‖ ≤ ‖f z‖ :=
        hy' z (mem_filter.mpr ⟨hz,fun he => hne (hw he)⟩)
      cases i using Fin.lastCases with
      | last => rwa [hl]
      | cast i => rw [ha]; exact (hi i).trans hlt

lemma esLin_nonzero {ι : Type} {v : ι → E} (h : LinearIndependent ℝ v) (i : ι) :
    v i ≠ 0 := by
  intro hi
  exact h.notMem_span i (by rw [hi]; exact Submodule.zero_mem _)

lemma esGreedy_bound (f : α → E) (hf : Function.Injective f) (S P : Finset α)
    {T : ℝ} (hT : 0 < T) (hu : ∀ i ∈ S, ‖f i‖ ≤ T)
    (hsub : ∀ i ∈ P, ∀ j ∈ P, ∃ z ∈ S, f i - f j = f z)
    {n : ℕ} (hn : finrank ℝ E = n) (hm : esMany f S n) :
    ∃ b : Fin n → α, (∀ i, b i ∈ S) ∧ LinearIndependent ℝ (fun i => f (b i)) ∧
      Monotone (fun i => ‖f (b i)‖) ∧ (∀ i, esFew f S ‖f (b i)‖ i.val) ∧
      (P.card : ℝ) * (∏ i, ‖f (b i)‖) ≤ esPConst n * T^n := by
  obtain ⟨b,hb,hli,hmo,hfew,_⟩ := esChoose f S hm
  refine ⟨b,hb,hli,hmo,hfew,esPack_iter f hf P _ _ hT
    (fun i => norm_pos_iff.mpr (esLin_nonzero hli i)) hmo (fun i => hu _ (hb i)) ?_ ?_ ?_⟩
  · intro i hi j hj
    obtain ⟨z,hz,he⟩ := hsub i hi j hj
    rw [dist_eq_norm, he]
    exact hu _ hz
  · exact ⟨⊤,by simp [hn],by simp⟩
  intro i
  obtain ⟨W,hW,h⟩ := hfew i
  refine ⟨W,hW,?_⟩
  intro x hx y hy hlt
  obtain ⟨z,hz,he⟩ := hsub x hx y hy
  rw [dist_eq_norm, he] at hlt
  rw [he]
  exact h z hz hlt

end
end

section

open Finset Matrix Module
section
variable {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  {A : Matrix σ σ ℤ} {L : σ → ℝ} {T : ℝ}

noncomputable def esMap (A : Matrix σ σ ℤ) (L : σ → ℝ) (x : σ → ℤ) (j : σ) : ℝ :=
  Real.exp (-L j) * ((A *ᵥ x) j : ℝ)

noncomputable def esSide (A : Matrix σ σ ℤ) (L : σ → ℝ) (T : ℝ) (j : σ) : ℝ :=
  T * Real.exp (L j) / |(A.det : ℝ)|

abbrev esGrid (A : Matrix σ σ ℤ) (L : σ → ℝ) (T : ℝ) :=
  ∀ j, Fin (⌈esSide A L T j⌉₊)

noncomputable def esPoint (x : esGrid A L T) : σ → ℤ :=
  A.adjugate *ᵥ (fun j => ((x j).val : ℤ))

lemma esMap_inj (hA : A.det ≠ 0) : Function.Injective (esMap A L) := by
  intro x y he
  apply Matrix.mulVec_injective_of_det_ne_zero hA
  funext j
  have hh := mul_left_cancel₀ (Real.exp_pos (-L j)).ne' (congrFun he j)
  exact_mod_cast hh

omit [DecidableEq σ] in
lemma esMap_sub (x y : σ → ℤ) :
    esMap A L (x-y) = esMap A L x - esMap A L y := by
  ext j
  simp [esMap, Matrix.mulVec_sub, mul_sub]

lemma esMap_adj (y : σ → ℤ) (j : σ) :
    esMap A L (A.adjugate *ᵥ y) j =
      Real.exp (-L j) * ((A.det : ℝ) * (y j : ℝ)) := by
  simp only [esMap, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, Int.cast_mul]

lemma esPoint_inj (hA : A.det ≠ 0) : Function.Injective (@esPoint σ _ _ A L T) := by
  intro x y he
  funext j
  apply Fin.ext
  have hh : A.det * ((x j).val : ℤ) = A.det * ((y j).val : ℤ) := by
    have := congrFun (congrArg (fun z => A *ᵥ z) he) j
    simpa only [esPoint, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] using this
  exact_mod_cast mul_left_cancel₀ hA hh

lemma esSide_pos (hA : A.det ≠ 0) (hT : 0 < T) (j : σ) : 0 < esSide A L T j := by
  unfold esSide
  positivity

lemma esMap_bound (hA : A.det ≠ 0) (hT : 0 < T) (x y : esGrid A L T) :
    ‖esMap A L (esPoint x - esPoint y)‖ ≤ T := by
  apply (pi_norm_le_iff_of_nonneg hT.le).mpr
  intro j
  rw [esMap_sub,Pi.sub_apply, esPoint, esPoint, esMap_adj, esMap_adj,
    ← mul_sub, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hb (z : esGrid A L T) : ((z j).val : ℝ) < esSide A L T j :=
    Nat.lt_ceil.mp (z j).isLt
  have hh : |(((x j).val : ℤ) : ℝ) - (((y j).val : ℤ) : ℝ)| ≤ esSide A L T j := by
    push_cast
    rw [abs_le]
    constructor <;> linarith [hb x,hb y,
      show (0:ℝ) ≤ (x j).val by positivity, show (0:ℝ) ≤ (y j).val by positivity]
  rw [Real.exp_neg]
  have hD : 0 < |(A.det : ℝ)| := by positivity
  rw [inv_mul_le_iff₀ (Real.exp_pos _)]
  have hh' := (le_div_iff₀ hD).mp hh
  rw [mul_comm |(A.det : ℝ)|, mul_comm (Real.exp _)]
  exact hh'

lemma esGrid_lb (hA : A.det ≠ 0) (hT : 0 < T) :
    T^(Fintype.card σ) * Real.exp (∑ j, L j) / |(A.det : ℝ)|^(Fintype.card σ)
      ≤ (Fintype.card (esGrid A L T) : ℝ) := by
  apply le_trans (b:=∏ j,esSide A L T j)
  · simp only [esSide, Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, ← Real.exp_sum, le_refl]
  rw [Fintype.card_pi,Nat.cast_prod]
  apply Finset.prod_le_prod₀ (fun j _ => (esSide_pos hA hT j).le)
  intro j _
  rw [Fintype.card_fin]
  exact Nat.le_ceil _

end
end

section

open Finset Matrix Module
section
variable {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  {A : Matrix σ σ ℤ} {L : σ → ℝ} {T : ℝ}

structure esModulus (ψ : AbsoluteValue ℤ ℝ) (r : ℝ) where
  q : ℕ
  pos : 0 < q
  scale : (q : ℝ) = Real.exp (-r)
  holds : ∀ z : ℤ, (q : ℤ) ∣ z → ψ z ≤ Real.exp r

def esResidue {ψ : AbsoluteValue ℤ ℝ} {r : ℝ} (m : esModulus ψ r) (z : ℤ) : Fin m.q :=
  ⟨(z % (m.q:ℤ)).toNat, by
    have hp : (0:ℤ) < m.q := by exact_mod_cast m.pos
    exact (Int.toNat_lt (Int.emod_nonneg _ hp.ne')).mpr (Int.emod_lt_of_pos _ hp)⟩

lemma esResidue_eq {ψ : AbsoluteValue ℤ ℝ} {r : ℝ} (m : esModulus ψ r)
    {x y : ℤ} (h : esResidue m x = esResidue m y) : ψ (x-y) ≤ Real.exp r := by
  apply m.holds
  have hp : (0:ℤ) < m.q := by exact_mod_cast m.pos
  have he : x % (m.q:ℤ) = y % (m.q:ℤ) := by
    have hh := congrArg (fun t : Fin m.q => (t.val : ℤ)) h
    simpa [esResidue,Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')] using hh
  exact Int.modEq_iff_dvd.mp he.symm

lemma esMost {κ τ : Type} [Fintype κ] [Fintype τ] [Nonempty τ] (f : κ → τ) :
    ∃ S : Finset κ, Fintype.card κ ≤ Fintype.card τ * S.card ∧
      ∀ i ∈ S, ∀ j ∈ S, f i = f j := by
  classical
  let R (y : τ) := univ.filter fun i => f i = y
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image (univ : Finset τ) (fun y => (R y).card)
    Finset.univ_nonempty
  refine ⟨R z,?_,fun i hi j hj => (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm⟩
  have hh : ∑ y, (R y).card = Fintype.card κ := by
    simpa [R] using Finset.sum_fiberwise univ f (fun _ => (1:ℕ))
  rw [← hh]
  simpa using Finset.sum_le_sum (s:=univ) (fun j hj => hz _ hj)

variable {ψ : ν → AbsoluteValue ℤ ℝ} {Y : ν → σ → ℝ} {F : ν → Matrix σ σ ℤ}

def esLocal (ψ : ν → AbsoluteValue ℤ ℝ) (Y : ν → σ → ℝ)
    (F : ν → Matrix σ σ ℤ) (x : σ → ℤ) : Prop :=
  ∀ v j, ψ v ((F v *ᵥ x) j) ≤ Real.exp (Y v j)

lemma esLayer (hA : A.det ≠ 0) (hT : 0 < T)
    (L : σ → ℝ) (F : ν → Matrix σ σ ℤ)
    (M : ∀ v j, esModulus (ψ v) (Y v j)) :
    ∃ P : Finset (σ → ℤ),
      T^(Fintype.card σ) * Real.exp ((∑ j, L j) + ∑ v, ∑ j, Y v j)
        ≤ P.card * |(A.det : ℝ)|^(Fintype.card σ) ∧
      ∀ x ∈ P, ∀ y ∈ P, esLocal ψ Y F (x-y) ∧ ‖esMap A L (x-y)‖ ≤ T := by
  let K := ∀ v j, Fin (M v j).q
  have : Nonempty K := ⟨fun v j => ⟨0,(M v j).pos⟩⟩
  let f (z : esGrid A L T) : K := fun v j => esResidue (M v j) ((F v *ᵥ esPoint z) j)
  obtain ⟨S,hs,hcol⟩ := esMost f
  refine ⟨S.image esPoint,?_,?_⟩
  · have hK : (Fintype.card K : ℝ) = Real.exp (-(∑ v, ∑ j, Y v j)) := by
      simp only [K,Fintype.card_pi,Fintype.card_fin,Nat.cast_prod,
        esModulus.scale, ← Real.exp_sum, Finset.sum_neg_distrib]
    rw [Finset.card_image_of_injective _ (esPoint_inj hA)]
    have he := (esGrid_lb (L:=L) hA hT).trans (Nat.cast_le.mpr hs)
    rw [Nat.cast_mul,hK,Real.exp_neg, div_le_iff₀ (by positivity)] at he
    rw [Real.exp_add]
    rw [mul_assoc ((Real.exp _)⁻¹), inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)] at he
    rwa [← mul_assoc]
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  refine ⟨?_,esMap_bound hA hT i j⟩
  intro v a
  rw [Matrix.mulVec_sub,Pi.sub_apply]
  exact esResidue_eq (M v a) (congrFun (congrFun (hcol _ hi _ hj) v) a)

end
end

section

open Finset Matrix Module
section
variable {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  {A : Matrix σ σ ℤ} {L : σ → ℝ} {T : ℝ}

variable {ψ : ν → AbsoluteValue ℤ ℝ} {Y : ν → σ → ℝ} {F : ν → Matrix σ σ ℤ}

omit [DecidableEq σ] [DecidableEq ν] in
lemma esMultiple (F : ν → Matrix σ σ ℤ) (M : ∀ v j, esModulus (ψ v) (Y v j)) :
    ∃ b : ℤ, b ≠ 0 ∧ ∀ x : σ → ℤ, esLocal ψ Y F (b • x) := by
  let m := ∏ v, ∏ j, (M v j).q
  have hm : 0 < m := prod_pos fun v _ => prod_pos fun j _ => (M v j).pos
  refine ⟨m,by exact_mod_cast hm.ne',?_⟩
  intro x v j
  rw [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]
  apply (M v j).holds
  apply dvd_mul_of_dvd_left
  have h1 : (M v j).q ∣ ∏ j, (M v j).q := Finset.dvd_prod_of_mem _ (mem_univ _)
  have h2 : (∏ j, (M v j).q) ∣ m := Finset.dvd_prod_of_mem _ (mem_univ _)
  exact_mod_cast h1.trans h2

lemma esMany_spikes {S : Finset (σ → ℤ)} {b : ℤ} (hb : b ≠ 0) (hA : A.det ≠ 0)
    (hS : ∀ i, b • (A.adjugate *ᵥ Pi.single i (1:ℤ)) ∈ S) :
    esMany (esMap A L) S (Fintype.card σ) := by
  intro W hW
  by_contra! h
  let D (i : σ) : ℝ := Real.exp (-L i)*((A.det : ℝ)*b)
  have hd (i : σ) : D i ≠ 0 := by unfold D; positivity
  have hi (i : σ) : Pi.single i (D i) ∈ W := by
    have hh := h _ (hS i)
    rw [← Matrix.mulVec_smul] at hh
    convert hh using 1
    ext j
    rw [esMap_adj]
    by_cases hj : j = i
    · subst j
      simp [D]
    simp [hj]
  have hw : W = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have he : x = ∑ i, (x i / D i) • Pi.single i (D i) := by
      ext j
      rw [Finset.sum_apply,Finset.sum_eq_single j]
      · simp [hd]
      · intro i _ hij
        simp [Ne.symm hij]
      · simp
    rw [he]
    exact Submodule.sum_mem W fun i _ => W.smul_mem _ (hi i)
  rw [hw] at hW
  simp at hW

omit [DecidableEq ν] in
lemma esStarter (hA : A.det ≠ 0) (L : σ → ℝ)
    (M : ∀ v j, esModulus (ψ v) (Y v j)) {x : σ → ℤ}
    (hx : esLocal ψ Y F x) :
    ∃ Q : Finset (σ → ℤ), x ∈ Q ∧ (∀ y ∈ Q, esLocal ψ Y F y) ∧
      esMany (esMap A L) Q (Fintype.card σ) := by
  classical
  obtain ⟨b,hb,hb'⟩ := esMultiple F M
  let y (i : σ) := b • (A.adjugate *ᵥ Pi.single i (1:ℤ))
  refine ⟨insert x (univ.image y),mem_insert_self _ _,?_,esMany_spikes hb hA ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact hb' _
  intro i
  exact mem_insert_of_mem (Finset.mem_image.mpr ⟨i,mem_univ _,rfl⟩)

lemma esFinite_lattice (hA : A.det ≠ 0) (L : σ → ℝ)
    (M : ∀ v j, esModulus (ψ v) (Y v j)) {x : σ → ℤ}
    (hx : esLocal ψ Y F x) :
    ∃ (S P : Finset (σ → ℤ)) (T : ℝ), 0 < T ∧ x ∈ S ∧
      (∀ y ∈ S, esLocal ψ Y F y ∧ ‖esMap A L y‖ ≤ T) ∧
      (∀ a ∈ P, ∀ b ∈ P, a-b ∈ S) ∧ esMany (esMap A L) S (Fintype.card σ) ∧
      T^(Fintype.card σ) * Real.exp ((∑ j, L j) + ∑ v, ∑ j, Y v j)
        ≤ P.card * |(A.det : ℝ)|^(Fintype.card σ) := by
  classical
  obtain ⟨Q,hxQ,hQ,hfull⟩ := esStarter hA L M hx
  obtain ⟨z,hz,hz'⟩ := Finset.exists_max_image Q (fun i => ‖esMap A L i‖) ⟨x,hxQ⟩
  let T := ‖esMap A L z‖ + 1
  have hT : 0 < T := by unfold T; positivity
  obtain ⟨P,hP,hP'⟩ := esLayer hA hT L F M
  let S := Q ∪ ((P ×ˢ P).image (fun p => p.1-p.2))
  have hs : Q ⊆ S := Finset.subset_union_left
  refine ⟨S,P,T,hT,hs hxQ,?_,?_,?_,hP⟩
  · intro y hy
    rcases Finset.mem_union.mp hy with hy|hy
    · exact ⟨hQ _ hy, (hz' _ hy).trans (by unfold T; linarith)⟩
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hy
    exact hP' a (mem_product.mp hp).1 b (mem_product.mp hp).2
  · intro a ha b hb
    exact mem_union_right _ (mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩,rfl⟩)
  intro W hW
  obtain ⟨y,hy,hy'⟩ := hfull W hW
  exact ⟨y,hs hy,hy'⟩

end
end

section

open Finset Matrix Module
section
variable {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  {A : Matrix σ σ ℤ} {L : σ → ℝ} {T : ℝ}

noncomputable def esStretch (A : Matrix σ σ ℤ) (L : σ → ℝ) : Matrix σ σ ℝ :=
  Matrix.of fun i j => Real.exp (-L i)*(A i j : ℝ)

omit [DecidableEq σ] in
lemma esStretch_map (x : σ → ℤ) :
    esStretch A L *ᵥ (fun j => (x j : ℝ)) = esMap A L x := by
  ext i
  simp only [esMap, Matrix.mulVec_apply_eq_sum, esStretch, Matrix.of_apply,
    Int.cast_sum, Int.cast_mul, Finset.mul_sum,mul_assoc]

lemma esMap_det {Z : Matrix σ σ ℤ}
    (h : LinearIndependent ℝ (fun i => esMap A L (Z.col i))) : Z.det ≠ 0 := by
  let R := (Int.castRingHom ℝ).mapMatrix Z
  have hr : LinearIndependent ℝ R.col := by
    apply LinearIndependent.of_comp (esStretch A L).mulVecLin
    have he : (esStretch A L).mulVecLin ∘ R.col = fun i => esMap A L (Z.col i) :=
      funext fun _ => esStretch_map _
    rwa [he]
  have hdet : IsUnit R.det :=
    (Matrix.isUnit_iff_isUnit_det R).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hr)
  intro hz
  apply isUnit_iff_ne_zero.mp hdet
  rw [show R = _ from rfl, ← RingHom.map_det,hz,map_zero]

omit [DecidableEq σ] in
lemma esMap_entry {x : σ → ℤ} (hx : esMap A L x ≠ 0) (j : σ) :
    |((A *ᵥ x) j : ℝ)| ≤ Real.exp (L j + Real.log ‖esMap A L x‖) := by
  have h := norm_le_pi_norm (esMap A L x) j
  rw [Real.norm_eq_abs,esMap,abs_mul,abs_of_pos (Real.exp_pos _),Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _)] at h
  rwa [Real.exp_add,Real.exp_log (norm_pos_iff.mpr hx)]

lemma esMap_ne (hA : A.det ≠ 0) {x : σ → ℤ} (hx : x ≠ 0) : esMap A L x ≠ 0 :=
  fun he => hx (esMap_inj (L:=L) hA (he.trans (by ext; simp [esMap])))

omit [DecidableEq σ] in
lemma esMap_unit {x : σ → ℤ} (h : ∀ j, |((A *ᵥ x) j : ℝ)| ≤ Real.exp (L j)) :
    ‖esMap A L x‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  rw [Real.norm_eq_abs,esMap,abs_mul,abs_of_pos (Real.exp_pos _),Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
  exact h j

omit [DecidableEq σ] in
lemma esFew_zero {S : Finset (σ → ℤ)} {r : ℝ} (h : esFew (esMap A L) S r 0)
    {x : σ → ℤ} (hm : x ∈ S) (hx : esMap A L x ≠ 0) : r ≤ ‖esMap A L x‖ := by
  obtain ⟨W,hw,hh⟩ := h
  have he := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hw)
  exact le_of_not_gt fun hlt => hx (by simpa [he] using hh x hm hlt)

noncomputable def esGeoConst (A : Matrix σ σ ℤ) : ℝ :=
  Real.log (esPConst (Fintype.card σ) * |(A.det : ℝ)|^(Fintype.card σ))

lemma esMap_product {n : ℕ} (hA : A.det ≠ 0) (hT : 0 < T) (hn : Fintype.card σ = n)
    {a b : ℝ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (hl : T^n * Real.exp a ≤ b * |(A.det : ℝ)|^n)
    (hu : b * (∏ i,r i) ≤ esPConst n * T^n) :
    a + ∑ i, Real.log (r i) ≤ esGeoConst A := by
  have hD : 0 < |(A.det : ℝ)| := by positivity
  have he : Real.exp a * ∏ i, r i ≤ esPConst n * |(A.det : ℝ)|^n := by
    apply le_of_mul_le_mul_left _ (pow_pos hT n)
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right hl (Finset.prod_nonneg (fun _ _ => (hr _).le))).trans
    rw [mul_right_comm b,← mul_assoc,mul_comm (T^n)]
    exact mul_le_mul_of_nonneg_right hu (by positivity)
  have hc : 0 < esPConst n := esPConst_pos n
  unfold esGeoConst
  rw [hn,← Real.log_prod (fun i _ => (hr i).ne'),← Real.exp_le_exp,
    Real.exp_log (by positivity),Real.exp_add,Real.exp_log (Finset.prod_pos fun _ _ => hr _)]
  exact he

end
end

section

open Finset Matrix Module
section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {n : ℕ}
  {φ : Option ν → AbsoluteValue ℤ ℝ}
  {A : Option ν → Matrix (Fin n) (Fin n) ℤ} {L : Option ν → Fin n → ℝ}

noncomputable def esAtPlace (v : Option ν) (x : ℝ) : ℝ := v.elim x (fun _ => 0)

noncomputable def esAll (L : Option ν → Fin n → ℝ) : ℝ := ∑ v, ∑ i, L v i

structure esMinimum (φ : Option ν → AbsoluteValue ℤ ℝ)
    (A : Option ν → Matrix (Fin n) (Fin n) ℤ) (L : Option ν → Fin n → ℝ) where
  Z : Matrix (Fin n) (Fin n) ℤ
  r : Fin n → ℝ
  regular : Z.det ≠ 0
  mono : Monotone r
  low : ∃ i, r i ≤ 0
  entry : ∀ v i j, φ v ((A v * Z) i j) ≤ Real.exp (L v i + esAtPlace v (r j))
  total : esAll L + ∑ j, r j ≤ esGeoConst (A none)

lemma esMinimum_exists [NeZero n] (hφ : φ none = esArch)
    (ha : (A none).det ≠ 0)
    (M : ∀ v j, esModulus (φ (some v)) (L (some v) j)) {x : Fin n → ℤ}
    (hx : x ≠ 0) (h : ∀ v j, φ v ((A v *ᵥ x) j) ≤ Real.exp (L v j)) :
    Nonempty (esMinimum φ A L) := by
  let f := esMap (A none) (L none)
  obtain ⟨S,P,T,hT,hxS,hS,hsub,hfull,hcard⟩ :=
    esFinite_lattice ha (L none) M (F:=fun v => A (some v)) (x:=x) (fun v j => h _ _)
  rw [Fintype.card_fin] at hfull hcard
  have hn : finrank ℝ (Fin n → ℝ) = n := by simp
  obtain ⟨b,hb,hli,hmo,hfew,hp⟩ := esGreedy_bound f (esMap_inj ha) S P hT
    (fun i hi => (hS i hi).2) (fun i hi j hj => ⟨i-j,hsub i hi j hj,esMap_sub _ _ |>.symm⟩)
    hn hfull
  let r (i : Fin n) := Real.log ‖f (b i)‖
  have hr (i : Fin n) : 0 < ‖f (b i)‖ := norm_pos_iff.mpr (esLin_nonzero hli i)
  let Z : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => b j i
  refine ⟨⟨Z,r,esMap_det (A:=A none) (L:=L none) hli,
    (fun i j hij => Real.log_le_log (hr i) (hmo hij)),?_,?_,?_⟩⟩
  · have hh : ‖f x‖ ≤ 1 := esMap_unit (fun j => by simpa [hφ, esArch_val] using h none j)
    exact ⟨0, Real.log_nonpos (hr _).le
      ((esFew_zero (hfew 0) hxS (esMap_ne ha hx)).trans hh)⟩
  · intro v i j
    cases v with
    | none =>
      rw [hφ,esArch_val]
      exact esMap_entry (A:=A none) (L:=L none) (x:=b j) (esLin_nonzero hli j) i
    | some v =>
      simp only [esAtPlace,Option.elim,add_zero]
      exact (hS (b j) (hb j)).1 v i
  · rw [esAll,Fintype.sum_option]
    exact esMap_product ha hT (Fintype.card_fin n) hr hcard hp

end
end

section

open Finset Matrix Module
section
variable {n p : ℕ}

abbrev esIx (n p : ℕ) := Set.powersetCard (Fin n) p

noncomputable def esEmb (I : esIx n p) : Fin p ↪o Fin n :=
  Set.powersetCard.ofFinEmbEquiv.symm I

noncomputable def esWedge (p : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (esIx n p) (esIx n p) ℤ :=
  Matrix.of fun I J => (A.submatrix (esEmb I) (esEmb J)).det

noncomputable def esWBasis (n p : ℕ) :=
  (Pi.basisFun ℤ (Fin n)).exteriorPower p

lemma esWedge_fn (p : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    esWedge p A = LinearMap.toMatrix (esWBasis n p) (esWBasis n p)
      (exteriorPower.map p A.mulVecLin) := by
  ext I J
  rw [LinearMap.toMatrix_apply,esWBasis,exteriorPower.basis_apply,
    exteriorPower.map_apply_ιMulti_family, exteriorPower.basis_repr_apply,
    exteriorPower.ιMulti_family, exteriorPower.ιMultiDual_apply_ιMulti]
  rw [esWedge, Matrix.of_apply, ← Matrix.det_transpose]
  congr 1
  ext i j
  simp [esEmb,Matrix.submatrix_apply, Module.Basis.coord_apply, Matrix.col]

lemma esWedge_mul (p : ℕ) (A B : Matrix (Fin n) (Fin n) ℤ) :
    esWedge p (A*B) = esWedge p A * esWedge p B := by
  simp only [esWedge_fn, Matrix.mulVecLin_mul, exteriorPower.map_comp,
    LinearMap.toMatrix_comp (esWBasis n p) (esWBasis n p)]

lemma esWedge_one (n p : ℕ) :
    esWedge p (1 : Matrix (Fin n) (Fin n) ℤ) = 1 := by
  simp [esWedge_fn]

lemma esWedge_smul (p : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (x : ℤ) :
    esWedge p (x • A) = x^p • esWedge p A := by
  ext I J
  change (x • A.submatrix (esEmb I) (esEmb J)).det =
    x^p * (A.submatrix (esEmb I) (esEmb J)).det
  rw [Matrix.det_smul,Fintype.card_fin]

lemma esWedge_adj (p : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    esWedge p A.adjugate * esWedge p A = A.det^p • 1 := by
  rw [← esWedge_mul,Matrix.adjugate_mul, esWedge_smul, esWedge_one]

lemma esWedge_det {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.det ≠ 0) (p : ℕ) :
    (esWedge p A).det ≠ 0 := by
  have he := congrArg Matrix.det (esWedge_adj p A)
  rw [Matrix.det_mul, Matrix.det_smul,Matrix.det_one] at he
  exact right_ne_zero_of_mul (he.trans_ne (by simp [pow_ne_zero _ hA]))

lemma esWedge_relation (p : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    A.det^p • (esWedge p A).adjugate =
      (esWedge p A).det • esWedge p A.adjugate := by
  have hh := congrArg (fun M => M * (esWedge p A).adjugate) (esWedge_adj p A)
  simpa only [Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one] using hh.symm

lemma esWedge_adj_ne {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.det ≠ 0) (I J : esIx n p) :
    (esWedge p A).adjugate I J ≠ 0 ↔
      (A.adjugate.submatrix (esEmb I) (esEmb J)).det ≠ 0 := by
  have he := congrArg (fun M => M I J) (esWedge_relation p A)
  simp only [Matrix.smul_apply,smul_eq_mul] at he
  have hD := esWedge_det hA p
  have hh := congrArg (fun z : ℤ => z ≠ 0) he
  simp only [ne_eq,mul_eq_zero,not_or,pow_ne_zero _ hA,hD,not_false_eq_true,
    true_and] at hh
  exact iff_of_eq hh

end
end

section

open Finset Matrix Module
section
variable {n p : ℕ}

noncomputable def esWeight (x : Fin n → ℝ) (I : esIx n p) := ∑ i, x (esEmb I i)

lemma esWeight_embed (x : Fin n → ℝ) (f : Fin p ↪ Fin n) :
    esWeight x (Set.powersetCard.ofFinEmb p (Fin n) f) = ∑ i, x (f i) := by
  let I := Set.powersetCard.ofFinEmb p (Fin n) f
  have he : Set.powersetCard.ofFinEmb p (Fin n) (esEmb I).toEmbedding = I :=
    Set.powersetCard.ofFinEmbEquiv.apply_symm_apply I
  have hw (g : Fin p ↪ Fin n) :
      ∑ i ∈ (Set.powersetCard.ofFinEmb p (Fin n) g).val, x i = ∑ i, x (g i) := by
    rw [Set.powersetCard.val_ofFinEmb,Finset.sum_map]
  exact ((hw (esEmb I).toEmbedding).symm.trans (by rw [he])).trans (hw f)

lemma esWeight_val (x : Fin n → ℝ) (I : esIx n p) :
    esWeight x I = ∑ i ∈ I.val, x i := by
  have he : Set.powersetCard.ofFinEmb p (Fin n) (esEmb I).toEmbedding = I :=
    Set.powersetCard.ofFinEmbEquiv.apply_symm_apply I
  exact (esWeight_embed x (esEmb I).toEmbedding).symm.trans (by
    rw [he]
    change (∑ i, x (esEmb I i)) = _
    conv_rhs => rw [← he,Set.powersetCard.val_ofFinEmb, Finset.sum_map]
    rfl)

def esTimes (p : ℕ) (j : Fin n) : ℕ := (univ.filter fun I : esIx n p => j ∈ I.val).card

lemma esTimes_eq (p : ℕ) (a b : Fin n) : esTimes p a = esTimes p b := by
  let e := (Equiv.swap a b).toEmbedding
  let F : esIx n p → esIx n p := Set.powersetCard.map p e
  have hf : Function.Involutive F := by
    intro I
    apply Subtype.ext
    simp only [F,Set.powersetCard.val_map,Finset.map_map]
    have he : e.trans e = Function.Embedding.refl _ := by ext; simp [e]
    rw [he,Finset.map_refl]
  have he (I : esIx n p) : a ∈ I.val ↔ b ∈ (F I).val := by
    change a ∈ I.val ↔ b ∈ I.val.map e
    rw [Finset.mem_map]
    refine ⟨fun h => ⟨a,h,by simp [e]⟩,?_⟩
    rintro ⟨j,hj,h⟩
    exact (e.injective (h.trans (show b = e a by simp [e]))) ▸ hj
  unfold esTimes
  simp only [Finset.card_filter]
  exact Fintype.sum_bijective F hf.bijective _ _ fun I => by simp only [← he]

lemma esWeight_all (x : Fin n → ℝ) (p : ℕ) (j : Fin n) :
    ∑ I : esIx n p, esWeight x I = esTimes p j * (∑ i,x i) := by
  have he (I : esIx n p) : esWeight x I = ∑ i, if i ∈ I.val then x i else 0 := by
    rw [esWeight_val,← Finset.sum_filter]
    simp
  simp_rw [he]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← esTimes_eq p i j]
  rfl

lemma esWeight_abs {x : Fin n → ℝ} {a : ℝ} (h : ∀ i, |x i| ≤ a) (I : esIx n p) :
    |esWeight x I| ≤ p*a := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using Finset.sum_le_sum (s:=univ) (fun i _ => h (esEmb I i))

end
end

section

open Finset Matrix Module
section
variable {n p : ℕ}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

noncomputable def esPerm (σ : Type) [Fintype σ] [DecidableEq σ] : ℝ :=
  Real.log (Fintype.card (Equiv.Perm σ))

lemma esUnit_val (φ : AbsoluteValue ℤ ℝ) (u : ℤˣ) : φ (u:ℤ) = 1 := by
  rcases Int.units_eq_one_or u with rfl|rfl <;> simp

lemma esDet_upper (φ : AbsoluteValue ℤ ℝ) {A : Matrix σ σ ℤ} {x y : σ → ℝ}
    (h : ∀ i j, φ (A i j) ≤ Real.exp (x i + y j)) :
    φ A.det ≤ Real.exp ((∑ i, x i) + (∑ j, y j) + esPerm σ) := by
  rw [Matrix.det_apply']
  apply (φ.sum_le _ _).trans
  apply le_trans (b:=∑ _ : Equiv.Perm σ, Real.exp ((∑ i, x i) + ∑ j, y j))
  · apply Finset.sum_le_sum
    intro e _
    rw [φ.map_mul,Int.cast_id,esUnit_val,one_mul,map_prod]
    refine le_trans (Finset.prod_le_prod₀ (fun _ _ => φ.nonneg _)
      (fun i _ => h (e i) i)) ?_
    rw [← Real.exp_sum, Finset.sum_add_distrib,Equiv.sum_comp]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Real.exp_add _ (esPerm σ),
    esPerm,Real.exp_log (by positivity),mul_comm]

lemma esAdj_upper (φ : AbsoluteValue ℤ ℝ) {A : Matrix σ σ ℤ} {x y : σ → ℝ}
    (h : ∀ i j, φ (A i j) ≤ Real.exp (x i + y j)) (a b : σ) :
    φ (A.adjugate a b) ≤ Real.exp ((∑ i, x i) + (∑ j, y j) - x b - y a + esPerm σ) := by
  let z (i : σ) := x i - if i = b then x b + y a else 0
  have ht (i j : σ) : φ ((A.updateRow b (Pi.single a 1)) i j) ≤ Real.exp (z i + y j) := by
    by_cases hi : i = b
    · subst i
      rw [Matrix.updateRow_self]
      by_cases hj : j = a
      · subst j
        simp [z]
      simp [hj, (Real.exp_pos _).le]
    rw [Matrix.updateRow_ne hi]
    simpa [z,hi] using h i j
  rw [Matrix.adjugate_apply]
  apply (esDet_upper φ ht).trans
  rw [Real.exp_le_exp]
  simp only [z,Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
  linarith

lemma esWedge_upper (φ : AbsoluteValue ℤ ℝ) {A : Matrix (Fin n) (Fin n) ℤ}
    {x y : Fin n → ℝ} (h : ∀ i j, φ (A i j) ≤ Real.exp (x i + y j)) (I J : esIx n p) :
    φ (esWedge p A I J) ≤
      Real.exp (esWeight x I + esWeight y J + esPerm (Fin p)) :=
  esDet_upper φ (A:=A.submatrix (esEmb I) (esEmb J))
    (x:=fun i => x (esEmb I i)) (y:=fun j => y (esEmb J j)) fun _ _ => h _ _

lemma esWedge_cofactor (φ : AbsoluteValue ℤ ℝ) {A : Matrix (Fin n) (Fin n) ℤ}
    {x y : Fin n → ℝ} (h : ∀ i j, φ (A i j) ≤ Real.exp (x i + y j))
    (j : Fin n) (I J : esIx n p) :
    φ ((esWedge p A).adjugate I J) ≤ Real.exp
      (esTimes p j * ((∑ i, x i) + (∑ i, y i)) - esWeight x J - esWeight y I +
        Fintype.card (esIx n p) * esPerm (Fin p) + esPerm (esIx n p)) := by
  have h' (U V : esIx n p) : φ (esWedge p A U V) ≤
      Real.exp (esWeight x U + esPerm (Fin p) + esWeight y V) := by
    rw [add_right_comm]
    exact esWedge_upper φ h U V
  apply (esAdj_upper φ (x:=fun U => esWeight x U + esPerm (Fin p))
    (y:=esWeight y) h' I J).trans
  rw [Real.exp_le_exp, Finset.sum_add_distrib,esWeight_all x p j,esWeight_all y p j,
    sum_const,card_univ,nsmul_eq_mul]
  have hp : 0 ≤ esPerm (Fin p) := Real.log_nonneg
    (by exact_mod_cast (Fintype.card_pos (α:=Equiv.Perm (Fin p))))
  linarith

end
end

section

open Finset Matrix Module
section
variable {n p : ℕ}

lemma esDifference (I J : Finset (Fin n)) (x : Fin n → ℝ) :
    (∑ i ∈ I, x i) - ∑ j ∈ J, x j =
      (∑ i ∈ I \ J, x i) - ∑ j ∈ J \ I, x j := by
  have he (A B : Finset (Fin n)) :
      (∑ i ∈ A \ B, x i) + ∑ i ∈ A ∩ B, x i = ∑ i ∈ A, x i := by
    have hh : A \ (A ∩ B) = A \ B := by ext; simp
    simpa only [hh] using (Finset.sum_sdiff (f:=x) (Finset.inter_subset_left (s₁:=A) (s₂:=B)))
  have h1 := he I J
  have h2 := he J I
  rw [inter_comm J I] at h2
  linarith

lemma esGap_sums {r : Fin n → ℝ} (I J : esIx n p) (hIJ : I ≠ J)
    {g a : ℝ} (hg : 0 < g) (hi : ∀ i ∈ I.val, a+g ≤ r i)
    (hj : ∀ j ∉ I.val, r j ≤ a) : esWeight r J + g ≤ esWeight r I := by
  have hs : ¬ I.val ⊆ J.val := fun h =>
    hIJ (Set.powersetCard.eq_iff_subset.mpr h)
  have hc := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hs)
  have he := Finset.card_sdiff_comm
    ((Set.powersetCard.card_eq I).trans (Set.powersetCard.card_eq J).symm)
  have h1 := Finset.sum_le_sum (s:=I.val \ J.val)
    (fun i h => hi i (Finset.mem_sdiff.mp h).1)
  have h2 := Finset.sum_le_sum (s:=J.val \ I.val)
    (fun j h => hj j (Finset.mem_sdiff.mp h).2)
  rw [Finset.sum_const,nsmul_eq_mul] at h1 h2
  rw [← he] at h2
  have hd : (1:ℝ) ≤ (I.val \ J.val).card := by exact_mod_cast hc
  rw [esWeight_val, esWeight_val]
  linarith only [h1,h2,esDifference I.val J.val r,
    mul_le_mul_of_nonneg_right hd hg.le]

lemma esJump {r : Fin n → ℝ} (h0 : ∃ i, r i ≤ 0) {g : ℝ} (hg : 0 < g)
    (h : (n:ℝ)*n*g < ∑ i,r i) :
    ∃ (p : ℕ) (I : esIx n p), 0 < p ∧ p < n ∧ g ≤ esWeight r I ∧
      ∀ J : esIx n p, J ≠ I → esWeight r J + g ≤ esWeight r I := by
  classical
  obtain ⟨i0,hi0⟩ := h0
  let S (t : ℕ) := univ.filter (fun i => (t:ℝ)*g < r i)
  have he (t : ℕ) : i0 ∉ S t := fun ht =>
    (Finset.mem_filter.mp ht).2.not_ge (hi0.trans (by positivity))
  have hs (t) : (S t).card < n := by
    simpa using Finset.card_lt_univ_of_notMem (he t)
  have hsub (t : ℕ) : S (t+1) ⊆ S t := by
    intro i hi
    have hh := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,by push_cast at hh; linarith⟩
  have ht : ∃ t < n, S (t+1) = S t := by
    by_contra! hne
    have hb (t) (ht : t ≤ n) : (S t).card + t ≤ (S 0).card := by
      induction t with
      | zero => simp
      | succ t ih =>
        have hh := hsub t
        have hn := hne t ht
        have hc : (S (t+1)).card < (S t).card :=
          lt_of_not_ge (fun h => hn (Finset.eq_of_subset_of_card_le hh h))
        have := ih (by omega)
        omega
    have := hb n le_rfl
    have := hs 0
    omega
  obtain ⟨t,ht,heq⟩ := ht
  have hm : (S t).Nonempty := by
    by_contra hn
    have hr (i : Fin n) : r i ≤ (n:ℝ)*g := by
      have hh : r i ≤ (t:ℝ)*g := le_of_not_gt (fun hi => hn
        ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
      exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ht.le) hg.le)
    have hh := Finset.sum_le_sum (s:=univ) (fun i _ => hr i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc] at hh
    exact h.not_ge hh
  let I : esIx n (S t).card := ⟨S t,rfl⟩
  have hi (i) (hi : i ∈ I.val) : (t:ℝ)*g+g ≤ r i := by
    change i ∈ S t at hi
    rw [← heq] at hi
    have hh := (mem_filter.mp hi).2
    push_cast at hh
    linarith
  have hj (i) (hi : i ∉ I.val) : r i ≤ (t:ℝ)*g :=
    le_of_not_gt (fun hh => hi (mem_filter.mpr ⟨mem_univ _,hh⟩))
  refine ⟨_,I,Finset.card_pos.mpr hm,hs t,?_,
    fun J hJ => esGap_sums I J hJ.symm hg hi hj⟩
  obtain ⟨j,hj⟩ := hm
  rw [esWeight_val]
  have hle : g ≤ (t:ℝ)*g+g := le_add_of_nonneg_left (by positivity)
  exact (hle.trans (hi j hj)).trans (Finset.single_le_sum (f:=r)
    (fun i hi' => hg.le.trans (hle.trans (hi i hi'))) hj)

end
end

section

open Finset Matrix Module
section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {n : ℕ}
  {φ : Option ν → AbsoluteValue ℤ ℝ}
  {A : Option ν → Matrix (Fin n) (Fin n) ℤ} {L : Option ν → Fin n → ℝ}

lemma esLog_product {κ : Type} [Fintype κ] {ψ : κ → AbsoluteValue ℤ ℝ}
    (hψ : esProductLaw ψ) {z : ℤ} (hz : z ≠ 0) : 0 ≤ ∑ v, Real.log (ψ v z) := by
  rw [← Real.log_prod (fun v _ => (ψ v |>.pos hz).ne')]
  exact Real.log_nonneg (hψ z hz)

lemma esShift_bound {σ : Type} [Fintype σ] {f : σ → ℝ} {a b : ℝ} (h : ∀ i, -a ≤ f i)
    (ht : ∑ i, f i ≤ b) (i : σ) : f i ≤ b + Fintype.card σ * a - a := by
  have hh : f i + a ≤ ∑ j, (f j + a) :=
    Finset.single_le_sum (f:=fun j => f j+a) (fun j _ => by linarith [h j]) (mem_univ i)
  rw [Finset.sum_add_distrib,Finset.sum_const,card_univ,nsmul_eq_mul] at hh
  linarith

lemma esArch_natAbs (z : ℤ) : esArch z = (z.natAbs : ℝ) := by
  rw [esArch_val,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

lemma esArch_pos {z : ℤ} (h : z ≠ 0) : 1 ≤ esArch z := by
  rw [esArch_natAbs]
  exact_mod_cast Int.natAbs_pos.mpr h

omit [DecidableEq ν] in
lemma esAtPlace_sum (x : Fin n → ℝ) :
    ∑ v : Option ν, ∑ i, esAtPlace v (x i) = ∑ i, x i := by
  simp [Fintype.sum_option, esAtPlace, Option.elim]

omit [DecidableEq ν] [Fintype ν] in
lemma esAtPlace_weight (v : Option ν) (x : Fin n → ℝ) {p : ℕ} (I : esIx n p) :
    esWeight (fun j => esAtPlace v (x j)) I = esAtPlace v (esWeight x I) := by
  cases v <;> simp [esWeight,esAtPlace,Option.elim]

omit [DecidableEq ν] in
lemma esVolume_lower (M : esMinimum φ A L) (hφ : esProductLaw φ)
    (ha : ∀ v, (A v).det ≠ 0) :
    (∑ v, Real.log (φ v (A v).det)) - Fintype.card (Option ν) * esPerm (Fin n) ≤
      esAll L + ∑ j, M.r j := by
  have h (v) : Real.log (φ v (A v).det) + Real.log (φ v M.Z.det) ≤
      (∑ i, L v i) + (∑ i, esAtPlace v (M.r i)) + esPerm (Fin n) := by
    rw [← Real.log_mul ((φ v).pos (ha v)).ne' ((φ v).pos M.regular).ne',
      ← AbsoluteValue.map_mul,← Matrix.det_mul,
      Real.log_le_iff_le_exp ((φ v).pos (by rw [Matrix.det_mul]; exact mul_ne_zero (ha v) M.regular))]
    exact esDet_upper (φ v) (M.entry v)
  have hs := Finset.sum_le_sum (s:=univ) (fun v _ => h v)
  simp only [Finset.sum_add_distrib,esAtPlace_sum,Finset.sum_const,
    card_univ,nsmul_eq_mul] at hs
  unfold esAll
  linarith only [hs,esLog_product hφ M.regular]

omit [DecidableEq ν] in
lemma esVolume_point (M : esMinimum φ A L) (hφ : φ none = esArch)
    (ha : (A none).det ≠ 0) {b : ℝ} (hL : ∀ v j, |L v j| ≤ b) (j : Fin n) :
    -b ≤ M.r j ∧
      M.r j ≤ esGeoConst (A none) + Fintype.card (Option ν) * (n * b) + n * b - b := by
  have hl (j : Fin n) : -b ≤ M.r j := by
    obtain ⟨i,hi⟩ : ∃ i, (A none * M.Z) i j ≠ 0 := by
      by_contra! h
      have hh := Matrix.det_eq_zero_of_column_eq_zero j h
      rw [Matrix.det_mul] at hh
      exact mul_ne_zero ha M.regular hh
    have hh := M.entry none i j
    rw [hφ] at hh
    have ht := (esArch_pos hi).trans hh
    simp only [esAtPlace,Option.elim,Real.one_le_exp_iff] at ht
    linarith [(abs_le.mp (hL none i)).2]
  have hsum : -(Fintype.card (Option ν) * (n * b)) ≤ esAll L := by
    simpa [esAll] using Finset.sum_le_sum (s:=univ) (fun v _ =>
      Finset.sum_le_sum (s:=univ) (fun j _ => (abs_le.mp (hL v j)).1))
  refine ⟨hl j,?_⟩
  have hu : ∑ i, M.r i ≤ esGeoConst (A none) + Fintype.card (Option ν) * (n * b) :=
    by linarith [M.total]
  simpa only [Fintype.card_fin] using esShift_bound hl hu j

omit [DecidableEq ν] in
lemma esCofactor_upper (M : esMinimum φ A L) {p : ℕ} (j : Fin n)
    (I : esIx n p) (J : Option ν → esIx n p)
    (h : ∀ v, ((esWedge p M.Z).adjugate * (esWedge p (A v)).adjugate) I (J v) ≠ 0) :
    (∑ v, Real.log (φ v (((esWedge p M.Z).adjugate *
      (esWedge p (A v)).adjugate) I (J v)))) ≤
      esTimes p j * esGeoConst (A none) - (∑ v, esWeight (L v) (J v)) - esWeight M.r I +
        Fintype.card (Option ν) *
          (Fintype.card (esIx n p) * esPerm (Fin p) + esPerm (esIx n p)) := by
  have hh (v) : Real.log (φ v (((esWedge p M.Z).adjugate *
      (esWedge p (A v)).adjugate) I (J v))) ≤
      esTimes p j * ((∑ i, L v i) + (∑ i, esAtPlace v (M.r i))) -
        esWeight (L v) (J v) - esAtPlace v (esWeight M.r I) +
        (Fintype.card (esIx n p) * esPerm (Fin p) + esPerm (esIx n p)) := by
    rw [Real.log_le_iff_le_exp ((φ v).pos (h v)),← Matrix.adjugate_mul_distrib,
      ← esWedge_mul,← esAtPlace_weight,← add_assoc]
    exact esWedge_cofactor (φ v) (M.entry v) j I (J v)
  have he : ∑ v : Option ν, esAtPlace v (esWeight M.r I) = esWeight M.r I := by
    simp [Fintype.sum_option, esAtPlace, Option.elim]
  refine (Finset.sum_le_sum (s:=univ) (fun v _ => hh v)).trans ?_
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    card_univ,nsmul_eq_mul,← Finset.mul_sum,esAtPlace_sum,he]
  have hu := mul_le_mul_of_nonneg_left M.total (Nat.cast_nonneg (α:=ℝ) (esTimes p j))
  unfold esAll at hu
  linarith only [hu]

end
end

section

open Finset Matrix Module
section
variable {σ ν : Type} [Fintype σ] [Fintype ν]
  {φ : ν → AbsoluteValue ℤ ℝ}
  {w C : ℕ}

noncomputable def esFee (x : σ → ℤ) := Real.log (1 + ∑ i, ((x i).natAbs:ℝ))

lemma esFee_nonneg (x : σ → ℤ) : 0 ≤ esFee x :=
  Real.log_nonneg (le_add_of_nonneg_right (by positivity))

lemma esDot_upper (ψ : AbsoluteValue ℤ ℝ) (x y : σ → ℤ) {b : ℝ}
    (h : ∀ i, x i ≠ 0 → ψ (y i) ≤ Real.exp b) : ψ (x ⬝ᵥ y) ≤ Real.exp (esFee x + b) := by
  apply (ψ.sum_le _ _).trans
  rw [Real.exp_add,esFee,Real.exp_log (by positivity)]
  apply le_trans (b:=(∑ i, ((x i).natAbs:ℝ)) * Real.exp b)
  · rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : x i = 0
    · simp [hi]
    rw [ψ.map_mul]
    exact mul_le_mul (esAbs_bound ψ _) (h _ hi) (ψ.nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

lemma esLog_point (hφ : esProductLaw φ) {z : ℤ} (hz : z ≠ 0)
    {b : ℝ} (h : esArch z ≤ Real.exp b) (v : ν) :
    -(Fintype.card ν*b) ≤ Real.log (φ v z) ∧ Real.log (φ v z) ≤ b := by
  have hh (u) : Real.log (φ u z) ≤ b := by
    rw [Real.log_le_iff_le_exp ((φ u).pos hz)]
    exact (esAbs_bound _ _).trans (by rwa [esArch_natAbs] at h)
  have he : 0 ≤ b := Real.one_le_exp_iff.mp ((esArch_pos hz).trans h)
  have hs : ∑ u, -Real.log (φ u z) ≤ 0 := by
    rw [Finset.sum_neg_distrib]
    exact neg_nonpos.mpr (esLog_product hφ hz)
  exact ⟨by linarith only [he,esShift_bound (fun u => neg_le_neg (hh u)) hs v],hh v⟩

lemma esRatio_dvd {x y : ℤ} (hx : x ≠ 0) : x ∣ ((y / (x:ℚ)).den:ℤ)*y := by
  let t := y / (x:ℚ)
  have hh := Rat.num_div_den t
  have h1 : (t.den:ℚ) ≠ 0 := by exact_mod_cast t.den_pos.ne'
  have h2 : (x:ℚ) ≠ 0 := by exact_mod_cast hx
  have he := (div_eq_div_iff h1 h2).mp hh
  refine ⟨t.num,?_⟩
  rw [mul_comm,mul_comm x]
  change y * (t.den:ℤ) = t.num * x
  exact_mod_cast he.symm

lemma esNormalize {R : σ → ℤ} (hr : ∃ i, R i ≠ 0)
    (h : ¬ esHigh (fun i => (R i:ℚ)) w C) :
    ∃ (d : ℕ) (u : ℤ) (z : σ → ℤ), 0 < d ∧ u ≠ 0 ∧
      C * Real.log (d:ℝ) ≤ Fintype.card σ * (w:ℝ) ∧
      (∀ j, (z j).natAbs ≤ d) ∧ (∀ j, d * R j = u * z j) := by
  obtain ⟨i,hi⟩ := hr
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image (univ:Finset σ)
    (fun j => (R j).natAbs) ⟨i,mem_univ i⟩
  have hu := (Int.natAbs_pos.mpr hi).trans_le (ha i (mem_univ i))
  have hr := Int.natAbs_pos.mp hu
  have hq : (R a:ℚ) ≠ 0 := by exact_mod_cast hr
  let f (j : σ) := ((R j:ℚ)/R a).den
  let d := ∏ j, f j
  have hf (j : σ) : f j ^ C ≤ 2^w := by
    by_cases hj : a = j
    · subst j
      simp only [f,div_self hq,Rat.den_one,one_pow]
      exact Nat.one_le_pow _ _ (by decide)
    exact le_of_not_gt (fun h' => h ⟨a,j,hj,hq,h'.le⟩)
  have hd : 0 < d := Finset.prod_pos fun _ _ => Rat.den_pos _
  have hb : (d:ℝ)^C ≤ ((2:ℝ)^w) ^ Fintype.card σ := by
    have hh := Finset.prod_le_prod₀ (s:=univ) (fun j _ => Nat.zero_le _)
      (fun j _ => hf j)
    rw [Finset.prod_pow, Finset.prod_const, Finset.card_univ] at hh
    exact_mod_cast hh
  have hg (j : σ) : R a ∣ (d:ℤ)*R j := by
    have hdj : (f j:ℤ) ∣ d := by exact_mod_cast Finset.dvd_prod_of_mem f (mem_univ j)
    exact (esRatio_dvd (y:=R j) hr).trans (mul_dvd_mul_right hdj _)
  choose z hz using hg
  refine ⟨d,R a,z,hd,hr,?_,?_,hz⟩
  · have hh := Real.log_le_log (by positivity) hb
    rw [Real.log_pow,Real.log_pow,Real.log_pow] at hh
    have hl := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9] :
      Real.log 2 ≤ 1) (show 0 ≤ (Fintype.card σ:ℝ)*w by positivity)
    linarith
  intro j
  have he := congrArg Int.natAbs (hz j)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at he
  exact Nat.le_of_mul_le_mul_left (he.symm.trans_le
    ((Nat.mul_le_mul_left d (ha j (mem_univ j))).trans_eq (mul_comm _ _))) hu

end
end

section

open Finset Matrix Module
section
variable {σ ν : Type} [Fintype σ] [Fintype ν]
  {φ : ν → AbsoluteValue ℤ ℝ}
  {w C : ℕ}

lemma esDot_ne {x y : σ → ℤ} (h : x ⬝ᵥ y ≠ 0) : ∃ i, y i ≠ 0 := by
  by_contra! h0
  exact h (by simp [dotProduct,h0])

lemma esRead_one (hφ : esProductLaw φ) {x y z : σ → ℤ} {d : ℕ} {u : ℤ}
    (hd : 0 < d) (hu : u ≠ 0) (hz : ∀ j, (z j).natAbs ≤ d)
    (he : ∀ j, d * y j = u * z j) (h : x ⬝ᵥ y ≠ 0) (v : ν) :
    Real.log (φ v u) - Fintype.card ν * esFee x -
      (Fintype.card ν+1) * Real.log (d:ℝ) ≤ Real.log (φ v (x ⬝ᵥ y)) := by
  have hh : (d:ℤ)*(x ⬝ᵥ y) = u*(x ⬝ᵥ z) := by
    rw [dotProduct, dotProduct,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_left_comm,he,mul_left_comm]
  have hd' : (d:ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hn := mul_ne_zero hd' h
  rw [hh] at hn
  have hx := right_ne_zero_of_mul hn
  have ht := congrArg (fun a => Real.log (φ v a)) hh
  simp only [AbsoluteValue.map_mul,Real.log_mul ((φ v).pos hd').ne' ((φ v).pos h).ne',
    Real.log_mul ((φ v).pos hu).ne' ((φ v).pos hx).ne'] at ht
  have hv : Real.log (φ v d) ≤ Real.log (d:ℝ) :=
    Real.log_le_log ((φ v).pos hd') (by simpa using esAbs_bound (φ v) d)
  have he' : esArch (x ⬝ᵥ z) ≤ Real.exp (esFee x + Real.log d) := by
    apply esDot_upper
    intro i _
    rw [esArch_natAbs, Real.exp_log (by positivity)]
    exact_mod_cast hz i
  linarith only [hv,ht,(esLog_point hφ hx he' v).1]

lemma esRead_all (hφ : esProductLaw φ) {X : ν → σ → ℤ} {y : σ → ℤ} [Nonempty ν]
    (h : ∀ v, X v ⬝ᵥ y ≠ 0) (hl : ¬ esHigh (fun i => (y i:ℚ)) w C) :
    -(C * Fintype.card ν * (∑ v, esFee (X v))) -
      Fintype.card ν * (Fintype.card ν+1:ℝ) * Fintype.card σ * w ≤
        C * (∑ v, Real.log (φ v (X v ⬝ᵥ y))) := by
  obtain ⟨v⟩ := ‹Nonempty ν›
  obtain ⟨d,u,z,hd,hu,hb,hz,he⟩ := esNormalize (esDot_ne (h v)) hl
  have hs := Finset.sum_le_sum (s:=univ) (fun j _ => esRead_one hφ hd hu hz he (h j) j)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,card_univ,nsmul_eq_mul] at hs
  have hp := esLog_product hφ hu
  have ht := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ Fintype.card ν * (Fintype.card ν+1:ℝ) by positivity)
  linarith only [ht,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) C),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) C) hp]

open Filter in
lemma esEventually_linear {a b c : ℝ} (h : a < b) :
    ∀ᶠ w : ℕ in atTop, a*w + c < b*w := by
  have ht : Tendsto (fun w : ℕ => (b-a)*(w:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr h)
  filter_upwards [ht.eventually (eventually_gt_atTop c)] with w hw
  change c < (b-a)*w at hw
  linarith

open Filter in
lemma esRead_high (hφ : esProductLaw φ) (X : ν → σ → ℤ) [Nonempty ν]
    {ε : ℝ} (hC : Fintype.card ν * (Fintype.card ν+1:ℝ) * Fintype.card σ < C*ε) :
    ∀ᶠ w : ℕ in atTop, ∀ y : σ → ℤ, (∀ v, X v ⬝ᵥ y ≠ 0) →
      (∑ v, Real.log (φ v (X v ⬝ᵥ y))) ≤ -(ε*w) →
      esHigh (fun i => (y i:ℚ)) w C := by
  filter_upwards [esEventually_linear hC (c:=C * Fintype.card ν * ∑ v, esFee (X v))]
    with w hw y hy h
  by_contra h'
  linarith only [hw, esRead_all hφ hy h',
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) C)]

end
end

section

open Finset Matrix Module
section
variable {σ : Type} [Fintype σ] [DecidableEq σ]
  {D T : Finset σ} {x : Matrix σ σ ℝ} {a : σ → ℝ} {i p : σ}

def esDual (D T : Finset σ) (x : Matrix σ σ ℝ) : Prop :=
  ∀ y : σ → ℝ, ∃ g : σ → ℝ, ∀ j ∈ D, ∑ r ∈ T, g r * x r j = y j

noncomputable def esProj (x : Matrix σ σ ℝ) (i p : σ) :=
  Matrix.of fun r k => (x r k - (x r i / x p i) * x p k)/2

omit [Fintype σ] [DecidableEq σ] in
lemma esDual_pivot (h : esDual D T x) (hi : i ∈ D) :
    ∃ p ∈ T, x p i ≠ 0 ∧ ∀ r ∈ T, |x r i| ≤ |x p i| := by
  obtain ⟨g,hg⟩ := h (fun _ => 1)
  have he : ∃ r ∈ T, x r i ≠ 0 := by
    by_contra! h0
    exact zero_ne_one ((Finset.sum_eq_zero (s:=T) (f:=fun r => g r*x r i)
      (fun r hr => by simp [h0 r hr])).symm.trans (hg i hi))
  obtain ⟨r,hr,h0⟩ := he
  obtain ⟨p,hp,hm⟩ := Finset.exists_max_image T (fun r => |x r i|) ⟨r,hr⟩
  exact ⟨p,hp,abs_pos.mp ((abs_pos.mpr h0).trans_le (hm r hr)),hm⟩

omit [Fintype σ] [DecidableEq σ] in
lemma esProj_bound (h : ∀ r ∈ T, ∀ k ∈ D, |x r k| ≤ Real.exp (a k))
    (hp : p ∈ T) (hn : x p i ≠ 0) (hm : ∀ r ∈ T, |x r i| ≤ |x p i|)
    (r : σ) (hr : r ∈ T) (k : σ) (hk : k ∈ D) : |esProj x i p r k| ≤ Real.exp (a k) := by
  have hh : |x r i / x p i| ≤ 1 := by
    rw [abs_div,div_le_iff₀ (abs_pos.mpr hn),one_mul]
    exact hm r hr
  have he : |x r i / x p i * x p k| ≤ Real.exp (a k) := by
    rw [abs_mul]
    exact (mul_le_mul hh (h p hp k hk) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [esProj, Matrix.of_apply,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [abs_sub (x r k) (x r i / x p i * x p k), h r hr k hk, he]

omit [Fintype σ] in
lemma esDual_proj (h : esDual D T x) (hi : i ∈ D) (hp : p ∈ T) (hn : x p i ≠ 0) :
    esDual (D.erase i) (T.erase p) (esProj x i p) := by
  intro y
  obtain ⟨g,hg⟩ := h (Function.update y i 0)
  have he := hg i hi
  rw [Function.update_self] at he
  refine ⟨fun r => 2 * g r,?_⟩
  intro k hk
  obtain ⟨hk',hk''⟩ := mem_erase.mp hk
  have hh := hg k hk''
  rw [Function.update_of_ne hk'] at hh
  have hv : esProj x i p p k = 0 := by simp [esProj,div_self hn]
  rw [Finset.sum_erase_eq_sub hp,hv,mul_zero,sub_zero]
  calc
    _ = ∑ r ∈ T, (g r * x r k - (g r * x r i) * (x p k / x p i)) := by
      exact Finset.sum_congr rfl fun r _ => by rw [esProj, Matrix.of_apply]; ring
    _ = y k := by rw [Finset.sum_sub_distrib,← Finset.sum_mul,he,hh,zero_mul,sub_zero]

end
end

section

open Finset Matrix Module
section
variable {σ : Type} [Fintype σ] [DecidableEq σ]
  {D T : Finset σ} {x : Matrix σ σ ℝ} {a : σ → ℝ} {i p : σ}

variable {U : Matrix σ σ ℤ} {α : σ → ℤ}

def esSpan (D : Finset σ) (U : Matrix σ σ ℤ) : Prop :=
  ∀ y : σ → ℝ, (∀ j ∉ D, y j = 0) →
    ∃ z : σ → ℝ, ∀ j, (∑ k, (U j k:ℝ) * z k) = y j

def esRowRaise (U : Matrix σ σ ℤ) (i : σ) (α : σ → ℤ) :=
  Matrix.of fun j k => U j k + if j = i then α k else 0

lemma esRowRaise_span (h : esSpan (D.erase i) U) (hu : ∀ j, U j i = 0) (ha : α i = 1) :
    esSpan D (esRowRaise U i α) := by
  intro y hy
  obtain ⟨z,hz⟩ := h (Function.update y i 0) (by
    intro j hj
    by_cases hji : j = i
    · simp [hji]
    rw [Function.update_of_ne hji]
    exact hy j (fun hj' => hj (mem_erase.mpr ⟨hji,hj'⟩)))
  let b := y i - ∑ k, (α k:ℝ) * z k
  refine ⟨fun k => z k + if k = i then b else 0,?_⟩
  intro j
  simp only [esRowRaise,Matrix.of_apply,mul_add,mul_ite,mul_zero,
    Finset.sum_add_distrib,Finset.sum_ite_eq',mem_univ,ite_true,hu,ha]
  simp only [Int.cast_add,add_mul,Finset.sum_add_distrib,hz]
  by_cases hj : j = i
  · simp [hj,b]
  simp [hj]

noncomputable def esReadRow (x : Matrix σ σ ℝ) (U : Matrix σ σ ℤ) (r j : σ) :=
  ∑ k, x r k * (U k j:ℝ)

omit [DecidableEq σ] in
lemma esReadRow_zero (x : Matrix σ σ ℝ) (hu : ∀ k, U k i = 0) (r : σ) :
    esReadRow x U r i = 0 := by simp [esReadRow,hu]

lemma esReadRow_eq (r j : σ) :
    esReadRow x (esRowRaise U i α) r j = esReadRow x U r j + x r i * α j := by
  simp [esReadRow,esRowRaise,mul_add,mul_ite,Finset.sum_add_distrib]

omit [DecidableEq σ] in
lemma esReadRow_project (x : Matrix σ σ ℝ) (U : Matrix σ σ ℤ)
    (i p r j : σ) (a : ℤ) :
    esReadRow x U r j + x r i * a =
      2 * esReadRow (esProj x i p) U r j + x r i * (esReadRow x U p j / x p i + a) := by
  unfold esReadRow
  rw [mul_add (x r i),← add_assoc, add_left_inj]
  rw [Finset.sum_div,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [esProj, Matrix.of_apply]; ring

end
end

section

open Finset Matrix Module
section
variable {σ : Type} [Fintype σ] [DecidableEq σ]
  {D T : Finset σ} {x : Matrix σ σ ℝ} {a : σ → ℝ} {i p : σ}

lemma esRestore (x : Matrix σ σ ℝ) (p : σ) (hi : i ∈ D)
    {U : Matrix σ σ ℤ} (hs : esSpan (D.erase i) U)
    (hu : ∀ j ∉ D.erase i, ∀ k, U k j = 0) :
    ∃ V : Matrix σ σ ℤ, esSpan D V ∧ (∀ j ∉ D, ∀ k, V k j = 0) ∧
      ∀ r j, |esReadRow x V r j| ≤
        2 * |esReadRow (esProj x i p) U r j| + |x r i| := by
  let t (j : σ) := esReadRow x U p j / x p i
  let α (j : σ) : ℤ := if j = i then 1 else -⌊t j⌋
  have hh : ∀ k, U k i = 0 := hu i (notMem_erase i D)
  have he (j) : |t j + α j| ≤ (1:ℝ) := by
    by_cases hj : j = i
    · simp [hj,t,α,esReadRow_zero x hh]
    simp only [α,ite_eq_right hj,Int.cast_neg,abs_le]
    constructor <;> linarith [Int.floor_le (t j),Int.lt_floor_add_one (t j)]
  refine ⟨esRowRaise U i α,esRowRaise_span hs hh (by simp [α]),?_,?_⟩
  · intro j hj k
    have hu' := hu j (fun h => hj (mem_erase.mp h).2)
    have hji : j ≠ i := fun h => hj (h.symm ▸ hi)
    simp [esRowRaise,α,hji,t,esReadRow_zero x hu',hu']
  intro r j
  rw [esReadRow_eq,esReadRow_project x U i p]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · simp
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (he j)

omit [DecidableEq σ] in
lemma esReadRow_pivot (hn : x p i ≠ 0) (U : Matrix σ σ ℤ) (j : σ) :
    esReadRow (esProj x i p) U p j = 0 := by
  simp [esReadRow,esProj,div_self hn]

end
end

section

open Finset Matrix Module
section
variable {σ : Type} [Fintype σ] [DecidableEq σ]
  {D T : Finset σ} {x : Matrix σ σ ℝ} {a : σ → ℝ} {i p : σ}

lemma esTriangle {l u : ℝ} (hlu : l ≤ u) (hD : T.card = D.card + 1)
    (h : esDual D T x) (hb : ∀ j ∈ D, l ≤ a j ∧ a j ≤ u)
    (hx : ∀ r ∈ T, ∀ k ∈ D, |x r k| ≤ Real.exp (a k)) :
    ∃ (θ : σ → ℝ) (U : Matrix σ σ ℤ), esSpan D U ∧ (∀ j ∉ D, ∀ k, U k j = 0) ∧
      (∀ r ∈ T, l ≤ θ r ∧ θ r ≤ u) ∧ (∑ r ∈ T, θ r) = (∑ j ∈ D, a j) + u ∧
      (∀ r ∈ T, ∀ j, |esReadRow x U r j| ≤ 3^D.card * Real.exp (θ r)) := by
  induction D using Finset.strongInductionOn generalizing l T x with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with h0|hne
    · subst D
      refine ⟨fun _ => u,0,?_,by simp,fun _ _ => ⟨hlu,le_rfl⟩,by simp [hD],?_⟩
      · intro y hy
        exact ⟨0,fun j => by simp [hy j (by simp)]⟩
      intro r _ j
      simp [esReadRow,(Real.exp_pos _).le]
    obtain ⟨i,hi,hmi⟩ := Finset.exists_min_image D a hne
    obtain ⟨p,hp,hn,hm⟩ := esDual_pivot h hi
    have hc : (T.erase p).card = (D.erase i).card + 1 := by
      rw [Finset.card_erase_of_mem hi,Finset.card_erase_of_mem hp,hD]
      have := Finset.card_pos.mpr hne
      omega
    obtain ⟨θ,U,hs,hu,ht,he,hr⟩ := ih (D.erase i) (Finset.erase_ssubset hi) (hb i hi).2
      hc (esDual_proj h hi hp hn)
      (fun j hj => ⟨hmi j (mem_erase.mp hj).2,(hb j (mem_erase.mp hj).2).2⟩)
      (fun r hr k hk => esProj_bound hx hp hn hm r (mem_erase.mp hr).2 k (mem_erase.mp hk).2)
    obtain ⟨V,hV,hv,hB⟩ := esRestore x p hi hs hu
    let ψ := Function.update θ p (a i)
    refine ⟨ψ,V,hV,hv,?_,?_,?_⟩
    · intro r hr
      by_cases h0 : r = p
      · simpa [ψ,h0] using hb i hi
      have hh := ht r (mem_erase.mpr ⟨h0,hr⟩)
      simpa [ψ,h0] using And.intro ((hb i hi).1.trans hh.1) hh.2
    · have hψ : ∑ r ∈ T.erase p, ψ r = ∑ r ∈ T.erase p, θ r :=
        Finset.sum_congr rfl fun r hr => Function.update_of_ne (mem_erase.mp hr).1 _ _
      rw [← Finset.add_sum_erase T ψ hp,hψ,he,← Finset.add_sum_erase D a hi]
      simp [ψ,add_assoc]
    intro r hr' j
    apply (hB r j).trans
    have hi' := hx r hr' i hi
    by_cases h0 : r = p
    · subst r
      simp only [esReadRow_pivot hn,abs_zero,mul_zero,zero_add,ψ,Function.update_self]
      exact hi'.trans (le_mul_of_one_le_left (Real.exp_pos _).le
        (one_le_pow₀ (by norm_num)))
    have hr'' := mem_erase.mpr ⟨h0,hr'⟩
    have hl := Real.exp_le_exp.mpr (ht r hr'').1
    have hc' : D.card = (D.erase i).card + 1 := by
      rw [Finset.card_erase_of_mem hi]
      have := Finset.card_pos.mpr hne
      omega
    rw [show ψ r = θ r from Function.update_of_ne h0 _ _,hc',pow_succ]
    have hl' : Real.exp (θ r) ≤ 3^(D.erase i).card * Real.exp (θ r) :=
      le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (by norm_num))
    linarith only [hi',hl,hl',hr r hr'' j]

end
end

section

open Finset Matrix Module
section
variable {σ : Type} [Fintype σ] [DecidableEq σ]
  {D T : Finset σ} {x : Matrix σ σ ℝ} {a : σ → ℝ} {i p : σ}

noncomputable def esRescale (B : Matrix σ σ ℤ) (b : σ → ℝ) :=
  Matrix.of fun r k => (B r k:ℝ) / Real.exp (b r)

lemma esReal_regular {B : Matrix σ σ ℤ} (h : B.det ≠ 0) :
    IsUnit ((Int.castRingHom ℝ).mapMatrix B).det := by
  rw [← RingHom.map_det,isUnit_iff_ne_zero]
  simpa using h

lemma esReal_dual {B : Matrix σ σ ℤ} (h : B.det ≠ 0) (b : σ → ℝ) (s : Finset σ) :
    esDual s univ (esRescale B b) := by
  intro y
  let M := (Int.castRingHom ℝ).mapMatrix B
  let z := y ᵥ* M⁻¹
  have he : z ᵥ* M = y := by
    rw [show z = y ᵥ* M⁻¹ from rfl,Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul M
      (esReal_regular h), Matrix.vecMul_one]
  refine ⟨fun r => z r * Real.exp (b r),?_⟩
  intro j _
  apply Eq.trans _ (congrFun he j)
  change _ = ∑ r, z r * (B r j:ℝ)
  exact Finset.sum_congr rfl fun r _ => by
    rw [esRescale,Matrix.of_apply]
    field_simp

omit [Fintype σ] [DecidableEq σ] in
lemma esRescale_entry (B : Matrix σ σ ℤ) (b : σ → ℝ) {j r : σ}
    (h : esArch (B r j) ≤ Real.exp (b r + a j)) :
    |esRescale B b r j| ≤ Real.exp (a j) := by
  rw [esRescale, Matrix.of_apply,abs_div,abs_of_pos (Real.exp_pos _),
    div_le_iff₀ (Real.exp_pos _),mul_comm,← Real.exp_add]
  exact h

omit [DecidableEq σ] in
lemma esRescale_read (B U : Matrix σ σ ℤ) (b : σ → ℝ) (r j : σ) :
    esArch ((B*U) r j) =
      |esReadRow (esRescale B b) U r j| * Real.exp (b r) := by
  rw [esArch_val,← abs_of_pos (Real.exp_pos (b r))]
  rw [← abs_mul,esReadRow,Finset.sum_mul,Matrix.mul_apply,Int.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [esRescale,Matrix.of_apply,Int.cast_mul]
  field_simp

lemma esReal_preimage {B : Matrix σ σ ℤ} (h : B.det ≠ 0) (z : σ → ℝ)
    (hz : (∑ j, (B.adjugate i j:ℝ) * z j) = 0) :
    ∃ y : σ → ℝ, y i = 0 ∧ (Int.castRingHom ℝ).mapMatrix B *ᵥ y = z := by
  let V : Matrix σ σ ℤ →+* Matrix σ σ ℝ := (Int.castRingHom ℝ).mapMatrix
  have he : V B * V B.adjugate = (B.det:ℝ) • (1 : Matrix σ σ ℝ) := by
    rw [← map_mul,Matrix.mul_adjugate]
    rw [map_zsmul,map_one,Int.cast_smul_eq_zsmul]
  refine ⟨(B.det:ℝ)⁻¹ • (V B.adjugate *ᵥ z),?_,?_⟩
  · change (B.det:ℝ)⁻¹ * (∑ j, (B.adjugate i j:ℝ) * z j) = 0
    rw [hz,mul_zero]
  change V B *ᵥ _ = z
  rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,he,Matrix.smul_mulVec,Matrix.one_mulVec,
    inv_smul_smul₀ (by exact_mod_cast h)]

lemma esReal_cover {B U : Matrix σ σ ℤ} (h : B.det ≠ 0)
    (hu : esSpan (univ.erase i) U) (z : σ → ℝ)
    (hz : (∑ j, ((B.adjugate i j:ℚ):ℝ) * z j) = 0) :
    ∃ x : σ → ℝ, ∀ j, (∑ l, ((B*U) j l : ℝ) * x l) = z j := by
  obtain ⟨y,hyi,hy⟩ := esReal_preimage h (i:=i) z (by simpa using hz)
  obtain ⟨t,ht⟩ := hu y (by simpa using hyi)
  have he : (Int.castRingHom ℝ).mapMatrix U *ᵥ t = y := funext ht
  have hf : (Int.castRingHom ℝ).mapMatrix (B*U) *ᵥ t = z := by
    rw [map_mul,← Matrix.mulVec_mulVec,he,hy]
  exact ⟨t,fun j => congrFun hf j⟩

end
end

section

open Finset Matrix Module
section
variable {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν]
  {φ : Option ν → AbsoluteValue ℤ ℝ}
  {A : Option ν → Matrix σ σ ℤ} {L : Option ν → σ → ℝ}
  {B : Matrix σ σ ℤ} {a : σ → ℝ} {i : σ}

noncomputable def esRoundCost (σ : Type) [Fintype σ] : ℝ :=
  Real.log ((Fintype.card σ:ℝ) + 3^Fintype.card σ)

omit [DecidableEq σ] in
lemma esRound_finite (ψ : AbsoluteValue ℤ ℝ) (hψ : ∀ t, ψ t ≤ 1) (U : Matrix σ σ ℤ)
    {r : σ} {b : ℝ} (h : ∀ j, ψ (B r j) ≤ Real.exp b) (j : σ) :
    ψ ((B*U) r j) ≤ Real.exp (b + esRoundCost σ) := by
  rw [Matrix.mul_apply,Real.exp_add,esRoundCost,Real.exp_log (by positivity)]
  apply (ψ.sum_le _ _).trans
  refine le_trans (b:=∑ _ : σ, Real.exp b) (Finset.sum_le_sum ?_) ?_
  · intro k _
    rw [ψ.map_mul]
    exact (mul_le_of_le_one_right (ψ.nonneg _) (hψ _)).trans (h k)
  rw [Finset.sum_const,card_univ,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

lemma esRound_arch {r : σ} {b : σ → ℝ} {θ : ℝ} (U : Matrix σ σ ℤ) (i j : σ)
    (h : |esReadRow (esRescale B b) U r j| ≤ 3^(univ.erase i).card * Real.exp θ) :
    esArch ((B*U) r j) ≤ Real.exp (b r + θ + esRoundCost σ) := by
  rw [esRescale_read B U b,Real.exp_add,Real.exp_add,esRoundCost,Real.exp_log (by positivity)]
  have he : (3:ℝ)^(univ.erase i).card ≤ (Fintype.card σ:ℝ) + 3^Fintype.card σ :=
    (pow_le_pow_right₀ (by norm_num) (card_le_univ (univ.erase i))).trans
      (le_add_of_nonneg_left (by positivity))
  apply (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
      (Real.exp_pos θ).le) (Real.exp_pos _).le).trans
  exact le_of_eq (by ring)

omit [Fintype ν] in
lemma esRound (hφ : φ none = esArch) (hf : ∀ v t, φ (some v) t ≤ 1)
    (ha : (A none).det ≠ 0) (hB : B.det ≠ 0)
    (h : ∀ v r j, φ v ((A v*B) r j) ≤ Real.exp (L v r + esAtPlace v (a j)))
    {b g : ℝ} (hb : ∀ j, |a j| ≤ b) (hg : 0 < g) (hi : g ≤ a i)
    (hm : ∀ j, j ≠ i → a j + g ≤ a i) :
    ∃ (θ : σ → ℝ) (U : Matrix σ σ ℤ), esSpan (univ.erase i) U ∧
      (∀ j, |θ j| ≤ b) ∧ (∑ j, θ j) = (∑ j, a j) - g ∧
      ∀ v r j, φ v ((A v * (B * U)) r j) ≤
        Real.exp (L v r + esAtPlace v (θ r) + esRoundCost σ) := by
  let D := univ.erase i
  have hc : (univ : Finset σ).card = D.card + 1 := by
    exact (Finset.card_erase_add_one (mem_univ i)).symm
  have hd : (A none*B).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero ha hB
  have hl : -b ≤ a i - g := by linarith [(abs_le.mp (hb i)).2]
  obtain ⟨θ,U,hs,_,ht,he,hx⟩ :=
    esTriangle (a:=a) hl hc (esReal_dual hd (L none) D)
      (fun j hj => ⟨(abs_le.mp (hb j)).1,by linarith [hm j (mem_erase.mp hj).1]⟩)
      (fun r _ j _ => esRescale_entry _ _ (by simpa [hφ, esAtPlace, Option.elim] using h none r j))
  refine ⟨θ,U,hs,?_,?_,?_⟩
  · intro j
    have hh := ht j (mem_univ j)
    exact abs_le.mpr ⟨hh.1,by linarith [hh.2,(abs_le.mp (hb i)).2]⟩
  · rw [he,show D = univ.erase i from rfl,Finset.sum_erase_eq_sub (mem_univ i)]
    ring
  intro v r j
  rw [← Matrix.mul_assoc]
  cases v with
  | none =>
    rw [hφ]
    exact esRound_arch U i j (hx r (mem_univ r) j)
  | some v =>
    simp only [esAtPlace, Option.elim, add_zero]
    exact esRound_finite (φ (some v)) (hf v) U
      (fun j => by simpa [esAtPlace,Option.elim] using h (some v) r j) j

end
end

section

open Finset Matrix Module
section
variable {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν]
  {φ : Option ν → AbsoluteValue ℤ ℝ}
  {A : Option ν → Matrix σ σ ℤ} {L : Option ν → σ → ℝ}
  {B : Matrix σ σ ℤ} {a : σ → ℝ} {i : σ}

structure esPlaces (φ : Option ν → AbsoluteValue ℤ ℝ) : Prop where
  product : esProductLaw φ
  arch : φ none = esArch
  finite : ∀ v x, φ (some v) x ≤ 1
  modulus : ∀ v (x : ℤ), x ≠ 0 →
    Nonempty (esModulus (φ (some v)) (Real.log (φ (some v) x)))

noncomputable def esRounded (L : Option ν → σ → ℝ) (θ : σ → ℝ)
    (v : Option ν) (j : σ) : ℝ := L v j + esAtPlace v (θ j) + esRoundCost σ

omit [DecidableEq σ] [Fintype ν] in
lemma esRounded_bound {θ : σ → ℝ} {a b : ℝ}
    (hL : ∀ v j, |L v j| ≤ a) (ht : ∀ j, |θ j| ≤ a)
    (hb : 2*a + |esRoundCost σ| ≤ b) (v : Option ν) (j : σ) :
    |esRounded L θ v j| ≤ b := by
  have he : |esAtPlace v (θ j)| ≤ a := by
    cases v with
    | none => exact ht j
    | some v => simpa [esAtPlace,Option.elim] using (abs_nonneg _).trans (ht j)
  apply (abs_add_le _ _).trans
  linarith only [hb,hL v j,he,abs_add_le (L v j) (esAtPlace v (θ j))]

omit [DecidableEq σ] in
lemma esRounded_all [Nonempty σ] (θ : σ → ℝ) :
    (∑ v, esMean (esRounded L θ v)) * Fintype.card σ =
      (∑ v, ∑ j, L v j) + (∑ j, θ j) +
      Fintype.card (Option ν) * (Fintype.card σ * esRoundCost σ) := by
  rw [Finset.sum_mul]
  simp only [esMean_sum,esRounded,Finset.sum_add_distrib,Finset.sum_const,
    card_univ,nsmul_eq_mul]
  simp [Fintype.sum_option, esAtPlace, Option.elim]

omit [DecidableEq σ] in
lemma esRounded_gap [Nonempty σ] {θ : σ → ℝ} {c g ε : ℝ} {w C : ℕ}
    (hL : (∑ v, ∑ j, L v j) + (∑ j, θ j) ≤ c - g)
    (hc : c + Fintype.card (Option ν) * (Fintype.card σ * esRoundCost σ) ≤ ε*w)
    (hg : 2*ε*w ≤ g)
    (hC : 4*(Fintype.card (Option ν):ℝ)*Fintype.card σ ≤ C*ε) :
    C * (∑ v, esMean (esRounded L θ v)) ≤ -(4 * (Fintype.card (Option ν) : ℝ) * w) := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < Fintype.card σ by positivity)
  rw [mul_assoc,esRounded_all]
  have hb : (∑ v, ∑ j, L v j) + (∑ j, θ j) +
      Fintype.card (Option ν) * (Fintype.card σ * esRoundCost σ) ≤ -(ε*w) := by
    linarith only [hL,hg,hc]
  linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) C),
    mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (α:=ℝ) w)]

open Filter

lemma esRead_matrix (hφ : esProductLaw φ) (A : Option ν → Matrix σ σ ℤ)
    {C : ℕ} {ε : ℝ}
    (hC : (Fintype.card (Option ν):ℝ) * (Fintype.card (Option ν)+1) * Fintype.card σ < C*ε) :
    ∀ᶠ w : ℕ in atTop, ∀ (J : Option ν → σ) (B : Matrix σ σ ℤ) (i : σ),
      (∀ v, (B.adjugate * (A v).adjugate) i (J v) ≠ 0) →
      (∑ v, Real.log (φ v ((B.adjugate * (A v).adjugate) i (J v)))) ≤ -(ε*w) →
      esHigh (fun j => (B.adjugate i j:ℚ)) w C := by
  classical
  refine eventually_all.mpr fun J => ?_
  filter_upwards [esRead_high hφ (fun v => (A v).adjugate.col (J v)) hC] with w hw B i h1 h2
  have he (v) : (A v).adjugate.col (J v) ⬝ᵥ B.adjugate.row i =
      (B.adjugate * (A v).adjugate) i (J v) := dotProduct_comm _ _
  apply hw (B.adjugate.row i)
  · simpa only [he] using h1
  simpa only [he] using h2

end
end

section

open Finset Matrix Module
section
variable {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν]
  {φ : Option ν → AbsoluteValue ℤ ℝ}
  {A : Option ν → Matrix σ σ ℤ} {L : Option ν → σ → ℝ}
  {B : Matrix σ σ ℤ} {a : σ → ℝ} {i : σ}

open Filter

lemma esNoPlane [Nonempty σ] (hp : esPlaces φ) (ha : ∀ v, (A v).det ≠ 0)
    (b c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ∀ (B : Matrix σ σ ℤ) (L : Option ν → σ → ℝ)
      (a : σ → ℝ) (i : σ) (J : Option ν → σ),
      B.det ≠ 0 →
      (∀ v r j, φ v ((A v*B) r j) ≤ Real.exp (L v r + esAtPlace v (a j))) →
      (∀ v j, |L v j| ≤ b*w) → (∀ j, |a j| ≤ b*w) →
      (∑ v, ∑ j, L v j) + (∑ j, a j) ≤ c →
      2*ε*w ≤ a i → (∀ j, j ≠ i → a j + 2*ε*w ≤ a i) →
      (∀ v, (B.adjugate * (A v).adjugate) i (J v) ≠ 0) →
      (∑ v, Real.log (φ v ((B.adjugate * (A v).adjugate) i (J v)))) ≤ -(ε*w) →
      False := by
  let s := (Fintype.card (Option ν):ℝ)
  let d := (Fintype.card σ:ℝ)
  obtain ⟨C,hC⟩ := exists_nat_gt (max (max (2*b) 0) (max (s*(s+1)*d) (4*s*d) / ε))
  obtain ⟨⟨h1,h2⟩,h3⟩ := (and_congr (max_lt_iff) Iff.rfl).mp (max_lt_iff.mp hC)
  obtain ⟨h4,h5⟩ := max_lt_iff.mp ((div_lt_iff₀ hε).mp h3)
  have hc : 0 < C := by exact_mod_cast h2
  have ht := esEventually_linear h1 (c:=|esRoundCost σ|)
  have hh := esEventually_linear hε (c:=c + s * (d * esRoundCost σ))
  filter_upwards [ht,hh,esRead_matrix hp.product A h4,esNoHeights hc hp.product ha,
    eventually_gt_atTop 0] with w hw hw' hr hn hw0 B L a i J hB h hL hb hsum hi hm he hf
  obtain ⟨θ,U,hu,hθ,htot,hctl⟩ := esRound hp.arch hp.finite (ha none) hB h hb
    (by positivity) hi hm
  refine hn ⟨⟨fun j => (B.adjugate i j:ℚ),B*U,esRounded L θ,hr J B i he hf,
    esReal_cover hB hu,hctl,esRounded_bound hL hθ (by linarith only [hw]),?_⟩⟩
  apply esRounded_gap (c:=c) (g:=2*ε*w) _ _ le_rfl h5.le
  · rw [htot]
    linarith only [hsum]
  simpa only [zero_mul,zero_add,s,d] using hw'.le

end
end

section

open Finset Matrix Module
section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {n : ℕ}
  {φ : Option ν → AbsoluteValue ℤ ℝ}
  {A : Option ν → Matrix (Fin n) (Fin n) ℤ} {L : Option ν → Fin n → ℝ}

variable {p : ℕ}

noncomputable def esExt (L : Option ν → Fin n → ℝ) (p : ℕ)
    (v : Option ν) (J : esIx n p) := esWeight (L v) J + esPerm (Fin p)

omit [DecidableEq ν] in
lemma esExt_control (M : esMinimum φ A L) (v : Option ν) (I J : esIx n p) :
    φ v ((esWedge p (A v) * esWedge p M.Z) I J) ≤
      Real.exp (esExt L p v I + esAtPlace v (esWeight M.r J)) := by
  rw [← esWedge_mul,esExt,add_right_comm,← esAtPlace_weight]
  exact esWedge_upper (φ v) (M.entry v) I J

omit [DecidableEq ν] in
lemma esExt_total (M : esMinimum φ A L) (j : Fin n) (p : ℕ) :
    (∑ v, ∑ I, esExt L p v I) + (∑ I : esIx n p, esWeight M.r I) ≤
      esTimes p j * esGeoConst (A none) +
        Fintype.card (Option ν) * (Fintype.card (esIx n p) * esPerm (Fin p)) := by
  simp only [esExt,Finset.sum_add_distrib,Finset.sum_const,card_univ,nsmul_eq_mul,
    fun x => esWeight_all x p j,← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left M.total (Nat.cast_nonneg (α:=ℝ) (esTimes p j))
  unfold esAll at h
  linarith only [h]

omit [DecidableEq ν] [Fintype ν] in
lemma esExt_bound {w : ℕ} (hw : 0 < w) {b : ℝ} (h : ∀ v j, |L v j| ≤ b*w)
    (v : Option ν) (I : esIx n p) :
    |esExt L p v I| ≤ (p*b + |esPerm (Fin p)|)*w := by
  apply (abs_add_le _ _).trans
  have hh : (1:ℝ) ≤ w := by exact_mod_cast hw
  linarith only [esWeight_abs (h v) I,
    mul_le_mul_of_nonneg_left hh (abs_nonneg (esPerm (Fin p)))]

lemma esWeight_bound {w : ℕ} {b : ℝ} {x : Fin n → ℝ} (h : ∀ j, |x j| ≤ b*w)
    (I : esIx n p) : |esWeight x I| ≤ (p*b + |esPerm (Fin p)|)*w := by
  apply (esWeight_abs h I).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)

noncomputable def esCofCost (A : Option ν → Matrix (Fin n) (Fin n) ℤ) (p : ℕ) (j : Fin n) :=
  esTimes p j * esGeoConst (A none) + Fintype.card (Option ν) *
    (Fintype.card (esIx n p) * esPerm (Fin p) + esPerm (esIx n p))

open Filter

omit [DecidableEq ν] in
lemma esNoWedge (hp : esPlaces φ) (ha : ∀ v, (A v).det ≠ 0)
    (b : ℝ) {ε : ℝ} (hε : 0 < ε) (j : Fin n) (I : esIx n p) :
    ∀ᶠ w : ℕ in atTop, ∀ {L : Option ν → Fin n → ℝ} (M : esMinimum φ A L)
      (J : Option ν → esIx n p),
      (∀ v j, |L v j| ≤ b*w) → (∀ j, |M.r j| ≤ b*w) →
      4*ε*w ≤ esWeight M.r I →
      (∀ K : esIx n p, K ≠ I → esWeight M.r K + 4*ε*w ≤ esWeight M.r I) →
      (∀ v, ((esWedge p M.Z).adjugate * (esWedge p (A v)).adjugate) I (J v) ≠ 0) →
      -(ε*w) ≤ ∑ v, esWeight (L v) (J v) → False := by
  let _ : Nonempty (esIx n p) := ⟨I⟩
  have ht := esNoPlane hp (A:=fun v => esWedge p (A v)) (fun v => esWedge_det (ha v) p)
    (p*b + |esPerm (Fin p)|) (esTimes p j * esGeoConst (A none) +
      Fintype.card (Option ν) * (Fintype.card (esIx n p) * esPerm (Fin p))) hε
  filter_upwards [ht,esEventually_linear hε (c:=esCofCost A p j),eventually_gt_atTop 0]
    with w hw hc hw0 L M J hL hr hi hm he hf
  have hg : 2*ε*w ≤ 4*ε*w := by linarith [show 0 ≤ ε*w by positivity]
  refine hw _ _ _ I J (esWedge_det M.regular p) (esExt_control M) (esExt_bound hw0 hL)
    (esWeight_bound hr) (esExt_total M j p) (hg.trans hi)
    (fun K hK => (add_le_add_right hg _).trans (hm K hK)) he ?_
  apply (esCofactor_upper M j I J he).trans
  unfold esCofCost at hc
  linarith only [hc,hf,hi,show 0 ≤ ε*w by positivity]

end
end

section

open Finset Matrix Module
section
variable {n p : ℕ} {S : Matrix (Fin p) (Fin n) ℤ} {J : esIx n p}
  {a : Fin n → ℝ}

noncomputable def esMinor (S : Matrix (Fin p) (Fin n) ℤ) (J : esIx n p) :=
  S.submatrix id (esEmb J)

def esMaximal (S : Matrix (Fin p) (Fin n) ℤ) (a : Fin n → ℝ) (J : esIx n p) : Prop :=
  (esMinor S J).det ≠ 0 ∧ ∀ K, (esMinor S K).det ≠ 0 → esWeight a K ≤ esWeight a J

lemma esMinor_sort (f : Fin p ↪ Fin n) (h : (S.submatrix id f).det ≠ 0) :
    (esMinor S (Set.powersetCard.ofFinEmb p (Fin n) f)).det ≠ 0 := by
  let J := Set.powersetCard.ofFinEmb p (Fin n) f
  have he (i : Fin p) : ∃ j, esEmb J j = f i := by
    apply (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J (f i)).mpr
    simp [J]
  choose g hg using he
  have hin : Function.Injective g := fun i j heq =>
    f.injective ((hg i).symm.trans ((congrArg (esEmb J) heq).trans (hg j)))
  let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hin)
  have hh : S.submatrix id f = (esMinor S J).submatrix id e := by
    ext i j
    change S i (f j) = S i (esEmb J (g j))
    rw [hg]
  rw [hh,Matrix.det_permute'] at h
  exact right_ne_zero_of_mul h

lemma esMinor_max (hm : esMaximal S a J) {f : Fin p → Fin n}
    (h : (S.submatrix id f).det ≠ 0) : ∑ i, a (f i) ≤ esWeight a J := by
  have hin : Function.Injective f := by
    intro i j he
    by_contra hn
    exact h (Matrix.det_zero_of_column_eq hn (fun k => by simp [he]))
  let g : Fin p ↪ Fin n := ⟨f,hin⟩
  exact (esWeight_embed a g).symm.trans_le (hm.2 _ (esMinor_sort g h))

lemma esPivot_minor (S : Matrix (Fin p) (Fin n) ℤ) (J : esIx n p)
    (i : Fin p) (j : Fin n) :
    ((esMinor S J).adjugate * S) i j =
      (S.submatrix id (Function.update (esEmb J) i j)).det := by
  change ((esMinor S J).adjugate *ᵥ S.col j) i = _
  rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
  congr 1
  ext r k
  by_cases hk : k = i <;> simp [esMinor,hk]

lemma esPivot (hm : esMaximal S a J) {i : Fin p} {j : Fin n}
    (hc : ((esMinor S J).adjugate * S) i j ≠ 0) : a j ≤ a (esEmb J i) := by
  rw [esPivot_minor] at hc
  have hh := esMinor_max hm hc
  rw [← Finset.add_sum_erase _ _ (mem_univ i),esWeight,
    ← Finset.add_sum_erase _ _ (mem_univ i),Function.update_self] at hh
  have he : (∑ k ∈ univ.erase i, a (Function.update (esEmb J) i j k)) =
      ∑ k ∈ univ.erase i, a (esEmb J k) :=
    Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]
  rw [he] at hh
  exact le_of_add_le_add_right hh

end
end

section

open Finset Matrix Module Filter
section
variable {ν α : Type} [Fintype ν] {n p : ℕ}
  {φ : Option ν → AbsoluteValue ℤ ℝ}
  {A : Option ν → Matrix (Fin n) (Fin n) ℤ}
  {l : Filter α} {w : α → ℕ} {x : α → Fin n → ℤ}
  {U : Matrix (Fin p) (Fin n) ℤ} {J : Option ν → esIx n p}

def esFree (l : Filter α) (x : α → Fin n → ℤ) : Prop :=
  ∀ y : Fin n → ℤ, y ≠ 0 → ∀ᶠ t in l, y ⬝ᵥ x t ≠ 0

def esWithin (l : Filter α) (w : α → ℕ) (x : α → Fin n → ℤ) : Prop :=
  ∀ᶠ t in l, ∀ j, esArch (x t j) ≤ Real.exp (w t)

noncomputable def esLogs (φ : Option ν → AbsoluteValue ℤ ℝ)
    (A : Option ν → Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ)
    (v : Option ν) (j : Fin n) := Real.log (φ v ((A v *ᵥ x) j))

def esRank (φ : Option ν → AbsoluteValue ℤ ℝ) (l : Filter α) (n : ℕ) : Prop :=
  ∀ (A : Option ν → Matrix (Fin n) (Fin n) ℤ), (∀ v, (A v).det ≠ 0) →
    ∀ (w : α → ℕ) (x : α → Fin n → ℤ), Tendsto w l atTop →
      esFree l x → esWithin l w x → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ t in l, -(ε*w t) < esAll (esLogs φ A (x t))

lemma esPull_ne {B : Matrix (Fin n) (Fin n) ℤ} {K : esIx n p}
    (h : (esMinor (U*B) K).det ≠ 0) {y : Fin p → ℤ} (hy : y ≠ 0) : y ᵥ* U ≠ 0 := by
  intro he
  have hh : y ᵥ* (U*B) = 0 := by rw [← Matrix.vecMul_vecMul,he,Matrix.zero_vecMul]
  let M := esMinor (U*B) K
  have hz : y ᵥ* M = 0 := funext fun j => congrFun hh (esEmb K j)
  have ht := congrArg (fun z => z ᵥ* M.adjugate) hz
  simp only [Matrix.vecMul_vecMul,Matrix.mul_adjugate,Matrix.vecMul_smul,
    Matrix.vecMul_one,Matrix.zero_vecMul] at ht
  exact smul_ne_zero h hy ht

lemma esFree_image (h : esFree l x) {B : Matrix (Fin n) (Fin n) ℤ} {K : esIx n p}
    (hu : (esMinor (U*B) K).det ≠ 0) : esFree l (fun t => U *ᵥ x t) := by
  intro y hy
  simpa only [Matrix.dotProduct_mulVec] using h _ (esPull_ne hu hy)

lemma esWithin_image (h : esWithin l w x) (hw : Tendsto w l atTop)
    (U : Matrix (Fin p) (Fin n) ℤ) : esWithin l (fun t => 2*w t) (fun t => U *ᵥ x t) := by
  have ht : Tendsto (fun t => (w t:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hw
  apply eventually_all.mpr
  intro j
  filter_upwards [h,ht.eventually (eventually_ge_atTop (esFee (U.row j)))]
    with t hx ht'
  apply (esDot_upper esArch (U.row j) (x t) (fun i _ => hx i)).trans
  rw [Real.exp_le_exp]
  push_cast
  change esFee (U.row j) ≤ (w t:ℝ) at ht'
  linarith

lemma esFree_values (h : esFree l x) (ha : ∀ v, (A v).det ≠ 0) :
    ∀ᶠ t in l, ∀ v j, (A v *ᵥ x t) j ≠ 0 := by
  refine eventually_all.mpr fun v => eventually_all.mpr fun j => h ((A v).row j) ?_
  intro he
  exact ha v (Matrix.det_eq_zero_of_row_eq_zero j (fun k => congrFun he k))

lemma esDouble (hw : Tendsto w l atTop) : Tendsto (fun t => 2*w t) l atTop :=
  tendsto_atTop_mono (fun _ => by omega) hw

end
end

section

open Finset Matrix Module Filter
section
variable {ν α : Type} [Fintype ν] {n p : ℕ}
  {φ : Option ν → AbsoluteValue ℤ ℝ}
  {A : Option ν → Matrix (Fin n) (Fin n) ℤ}
  {l : Filter α} {w : α → ℕ} {x : α → Fin n → ℤ}
  {U : Matrix (Fin p) (Fin n) ℤ} {J : Option ν → esIx n p}

noncomputable def esQuot (A : Option ν → Matrix (Fin n) (Fin n) ℤ)
    (U : Matrix (Fin p) (Fin n) ℤ) (J : Option ν → esIx n p)
    (v : Option ν) := (esMinor (U*(A v).adjugate) (J v)).adjugate

noncomputable def esQR (A : Option ν → Matrix (Fin n) (Fin n) ℤ)
    (U : Matrix (Fin p) (Fin n) ℤ) (J : Option ν → esIx n p)
    (v : Option ν) := esQuot A U J v * (U*(A v).adjugate)

noncomputable def esQFee (φ : Option ν → AbsoluteValue ℤ ℝ)
    (A : Option ν → Matrix (Fin n) (Fin n) ℤ)
    (U : Matrix (Fin p) (Fin n) ℤ) (J : Option ν → esIx n p)
    (v : Option ν) (j : Fin p) :=
  esFee ((esQR A U J v).row j) - Real.log (φ v (A v).det)

omit [Fintype ν] in
lemma esQR_eq (A : Option ν → Matrix (Fin n) (Fin n) ℤ) (U : Matrix (Fin p) (Fin n) ℤ)
    (J : Option ν → esIx n p) (v : Option ν) (z : Fin n → ℤ) :
    esQR A U J v *ᵥ (A v *ᵥ z) = (A v).det • (esQuot A U J v *ᵥ (U *ᵥ z)) := by
  rw [esQR,Matrix.mulVec_mulVec,Matrix.mul_assoc,Matrix.mul_assoc,
    Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,
    Matrix.smul_mulVec,Matrix.mulVec_mulVec]

omit [Fintype ν] in
lemma esQFee_bound (ha : ∀ v, (A v).det ≠ 0) {z : Fin n → ℤ}
    (hz : ∀ v j, (A v *ᵥ z) j ≠ 0)
    (hy : ∀ v j, (esQuot A U J v *ᵥ (U *ᵥ z)) j ≠ 0)
    (hm : ∀ v, esMaximal (U*(A v).adjugate) (esLogs φ A z v) (J v))
    (v : Option ν) (i : Fin p) :
    esLogs φ (esQuot A U J) (U *ᵥ z) v i ≤
      esQFee φ A U J v i + esLogs φ A z v (esEmb (J v) i) := by
  have hh : φ v ((esQR A U J v *ᵥ (A v *ᵥ z)) i) ≤
      Real.exp (esFee ((esQR A U J v).row i) + esLogs φ A z v (esEmb (J v) i)) := by
    refine esDot_upper (φ v) _ _ ?_
    intro j hj
    exact (Real.log_le_iff_le_exp ((φ v).pos (hz v j))).mp
      (esPivot (hm v) (i:=i) (j:=j) hj)
  rw [esQR_eq,Pi.smul_apply,smul_eq_mul,← Real.log_le_iff_le_exp
    ((φ v).pos (mul_ne_zero (ha v) (hy v i))),AbsoluteValue.map_mul,
    Real.log_mul ((φ v).pos (ha v)).ne' ((φ v).pos (hy v i)).ne'] at hh
  unfold esLogs esQFee at *
  linarith only [hh]

lemma esQuot_total (ha : ∀ v, (A v).det ≠ 0) {z : Fin n → ℤ}
    (hz : ∀ v j, (A v *ᵥ z) j ≠ 0)
    (hy : ∀ v j, (esQuot A U J v *ᵥ (U *ᵥ z)) j ≠ 0)
    (hm : ∀ v, esMaximal (U*(A v).adjugate) (esLogs φ A z v) (J v)) :
    esAll (esLogs φ (esQuot A U J) (U *ᵥ z)) ≤
      esAll (esQFee φ A U J) + ∑ v, esWeight (esLogs φ A z v) (J v) := by
  unfold esAll
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ => by
    rw [esWeight,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => esQFee_bound ha hz hy hm v i

end
end

section

open Finset Matrix Module Filter
section
variable {ν α : Type} [Fintype ν] {n p : ℕ}
  {φ : Option ν → AbsoluteValue ℤ ℝ}
  {A : Option ν → Matrix (Fin n) (Fin n) ℤ}
  {l : Filter α} {w : α → ℕ} {x : α → Fin n → ℤ}
  {U : Matrix (Fin p) (Fin n) ℤ} {J : Option ν → esIx n p}

lemma esQuot_fixed (ih : esRank φ l p) (ha : ∀ v, (A v).det ≠ 0)
    (hw : Tendsto w l atTop) (hf : esFree l x) (hb : esWithin l w x)
    {ε : ℝ} (hε : 0 < ε) (U : Matrix (Fin p) (Fin n) ℤ) (J : Option ν → esIx n p) :
    ∀ᶠ t in l, (∀ v, esMaximal (U*(A v).adjugate) (esLogs φ A (x t) v) (J v)) →
      -(ε*w t) ≤ ∑ v, esWeight (esLogs φ A (x t) v) (J v) := by
  by_cases h : ∀ v, (esMinor (U*(A v).adjugate) (J v)).det ≠ 0
  · have hd (v) : (esQuot A U J v).det ≠ 0 := by
      rw [esQuot,Matrix.det_adjugate]
      exact pow_ne_zero _ (h v)
    have hfx := esFree_image hf (h none)
    have hlow := ih _ hd _ _ (esDouble hw) hfx (esWithin_image hb hw U) (ε/4) (by positivity)
    have hc := hw.eventually (esEventually_linear (show 0 < ε/2 by positivity)
      (c:=esAll (esQFee φ A U J)))
    filter_upwards [hlow,hc,esFree_values hf ha,esFree_values hfx hd]
      with t ht hc' hz hy hm
    have hu := esQuot_total ha hz hy hm
    push_cast at ht
    linarith only [ht,hc',hu]
  exact Eventually.of_forall fun _ hm => False.elim (h (fun v => (hm v).1))

def esPattern (A : Option ν → Matrix (Fin n) (Fin n) ℤ)
    (U : Matrix (Fin p) (Fin n) ℤ) (v : Option ν) : Set (esIx n p) :=
  { K | (esMinor (U*(A v).adjugate) K).det ≠ 0 }

omit [Fintype ν] in
lemma esPattern_copy {V : Matrix (Fin p) (Fin n) ℤ} (he : esPattern A U = esPattern A V)
    (v : Option ν) {a : Fin n → ℝ} {K : esIx n p}
    (hm : esMaximal (U*(A v).adjugate) a K) : esMaximal (V*(A v).adjugate) a K := by
  have hh (T : esIx n p) : (esMinor (U*(A v).adjugate) T).det ≠ 0 ↔
      (esMinor (V*(A v).adjugate) T).det ≠ 0 := by
    change T ∈ esPattern A U v ↔ T ∈ esPattern A V v
    rw [he]
  exact ⟨(hh K).mp hm.1,fun T hT => hm.2 T ((hh T).mpr hT)⟩

lemma esQuot_uniform (ih : esRank φ l p) (ha : ∀ v, (A v).det ≠ 0)
    (hw : Tendsto w l atTop) (hf : esFree l x) (hb : esWithin l w x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in l, ∀ (U : Matrix (Fin p) (Fin n) ℤ) (J : Option ν → esIx n p),
      (∀ v, esMaximal (U*(A v).adjugate) (esLogs φ A (x t) v) (J v)) →
      -(ε*w t) ≤ ∑ v, esWeight (esLogs φ A (x t) v) (J v) := by
  classical
  have h : ∀ᶠ t in l, ∀ (P : Option ν → Set (esIx n p))
      (J : Option ν → esIx n p) (U : Matrix (Fin p) (Fin n) ℤ), esPattern A U = P →
      (∀ v, esMaximal (U*(A v).adjugate) (esLogs φ A (x t) v) (J v)) →
      -(ε*w t) ≤ ∑ v, esWeight (esLogs φ A (x t) v) (J v) := by
    refine eventually_all.mpr fun P => eventually_all.mpr fun J => ?_
    by_cases hP : ∃ V : Matrix (Fin p) (Fin n) ℤ, esPattern A V = P
    · obtain ⟨V,rfl⟩ := hP
      filter_upwards [esQuot_fixed ih ha hw hf hb hε V J] with t ht U he hm
      exact ht (fun v => esPattern_copy he v (hm v))
    exact Eventually.of_forall fun _ U he => False.elim (hP ⟨U,he⟩)
  filter_upwards [h] with t ht U J
  exact ht _ J U rfl

end
end
