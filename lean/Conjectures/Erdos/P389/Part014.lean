import Conjectures.Erdos.P389.Part013


                   
section
open scoped BigOperators
open Finset Filter Topology

noncomputable section

                                                                         
                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396PeriodCode (Γ : Type*) (h M : ℕ) :=
  E396Seg h × (E396Seg (M / h + 2) → Γ)

variable {Γ Δ : Type*} {h M : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396Remainder (hh : 0 < h) (n : ℤ) : E396Seg h :=
  ⟨n % (h : ℤ), mem_Ico.mpr ⟨Int.emod_nonneg _ (by positivity),
    Int.emod_lt_of_pos _ (by positivity)⟩⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396PeriodWord (hh : 0 < h) (d : Γ → E396Seg h → Δ) (c : ℤ → Γ) (n : ℤ) : Δ :=
  d (c (n / h)) (e396Remainder hh n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_period_word_at (hh : 0 < h) (d : Γ → E396Seg h → Δ)
    (c : ℤ → Γ) (j : ℤ) (x : E396Seg h) :
    e396PeriodWord hh d c (j*h+x.val) = d (c j) x := by
  obtain ⟨hx,hx'⟩ := mem_Ico.mp x.property
  have hr : e396Remainder hh (x.val + j*h) = x := by
    apply Subtype.ext
    dsimp only [e396Remainder]
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt hx hx']
  rw [e396PeriodWord, add_comm, hr,
    Int.add_mul_ediv_right _ _ (by positivity), Int.ediv_eq_zero_of_lt hx hx', zero_add]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396EncodeSegment (hh : 0 < h) (M : ℕ) (c : ℤ → Γ) (n : ℤ) : E396PeriodCode Γ h M :=
  (e396Remainder hh n, fun j => c (n / h + j.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396Cell (hh : 0 < h) (r : E396Seg h) (t : E396Seg M) :
    E396Seg (M / h + 2) × E396Seg h :=
  (⟨(r.val+t.val) / h, by
    obtain ⟨hr,hr'⟩ := mem_Ico.mp r.property
    obtain ⟨ht,ht'⟩ := mem_Ico.mp t.property
    apply mem_Ico.mpr
    refine ⟨Int.ediv_nonneg (add_nonneg hr ht) (by positivity), ?_⟩
    rw [Int.ediv_lt_iff_lt_mul (by positivity)]
    have hb : (M : ℤ) < h * (((M/h : ℕ) : ℤ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ M hh
    rw [Nat.cast_add, Nat.cast_ofNat]
    nlinarith only [hr', ht', hb]⟩, e396Remainder hh (r.val + t.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cell_pos (hh : 0 < h) (n : ℤ) (t : E396Seg M) :
    let a := e396Cell hh (e396Remainder hh n) t
    (n / h + a.1.val) * h + a.2.val = n + t.val := by
  dsimp only [e396Cell, e396Remainder]
  rw [add_mul, add_assoc, Int.ediv_mul_add_emod, ← add_assoc, Int.ediv_mul_add_emod]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cell_inj (hh : 0 < h) (n : ℤ) :
    Function.Injective (fun t : E396Seg M => e396Cell hh (e396Remainder hh n) t) := by
  intro t t' he
  dsimp only at he
  apply Subtype.ext
  apply add_left_cancel (a := n)
  rw [← e396_cell_pos hh n t, ← e396_cell_pos hh n t', he]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396DecodeSegment (hh : 0 < h) (d : Γ → E396Seg h → Δ)
    (a : E396PeriodCode Γ h M) (t : E396Seg M) : Δ :=
  let b := e396Cell hh a.1 t
  d (a.2 b.1) b.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_segment_word (hh : 0 < h) (d : Γ → E396Seg h → Δ)
    (c : ℤ → Γ) (n : ℤ) (t : E396Seg M) :
    e396DecodeSegment hh d (e396EncodeSegment hh M c n) t =
      e396PeriodWord hh d c (n + t.val) := by
  rw [← e396_cell_pos hh n t, e396_period_word_at]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_segment_code (hh : 0 < h) (d : Γ → E396Seg h → Δ)
    (c : ℤ → Γ) (n n' : ℤ)
    (he : e396EncodeSegment hh M c n = e396EncodeSegment hh M c n') :
    ∀ t : E396Seg M, e396PeriodWord hh d c (n+t.val) =
      e396PeriodWord hh d c (n'+t.val) := by
  intro t
  rw [← e396_segment_word, ← e396_segment_word, he]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_block_count_le (hM : h ≤ M) :
    (M / h + 2) * h ≤ 3 * M := by
  rw [add_mul]
  have := Nat.div_mul_le_self M h
  omega

                                                                          
                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_segment_error (hh : 0 < h) (hM : h ≤ M) (n : ℤ) {ε : ℝ} (hε : 0 ≤ ε)
    (f : ℤ → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hs : ∀ j : ℤ, (𝔼 x : E396Seg h, f (j*h + x.val)) ≤ ε) :
    (𝔼 t : E396Seg M, f (n+t.val)) ≤ 3 * ε := by
  let g := fun a : E396Seg (M / h + 2) × E396Seg h =>
    f ((n / h + a.1.val) * h + a.2.val)
  let cell := fun t : E396Seg M => e396Cell hh (e396Remainder hh n) t
  have hi : Function.Injective cell := e396_cell_inj hh n
  have ht : ∀ t : E396Seg M, g (cell t) = f (n + t.val) :=
    fun t => congrArg f (e396_cell_pos hh n t)
  have hc : (M / h + 2 : ℕ) * (h : ℝ) ≤ 3 * (M : ℝ) := by
    exact_mod_cast e396_block_count_le hM
  have hM' := hh.trans_le hM
  rw [Fintype.expect_eq_sum_div_card, e396_seg_card, div_le_iff₀ (by positivity)]
  calc
    _ = ∑ t : E396Seg M, g (cell t) := by simp only [ht]
    _ = ∑ a ∈ univ.image cell, g a := (Finset.sum_image hi.injOn).symm
    _ ≤ ∑ a, g a := Finset.sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun a _ _ => hf _)
    _ = ∑ j : E396Seg (M / h + 2), ∑ x : E396Seg h, g (j,x) := Fintype.sum_prod_type g
    _ ≤ ∑ _j : E396Seg (M / h + 2), ε * h := by
      apply Finset.sum_le_sum
      intro j _
      have hj := hs (n / h + j.val)
      rw [Fintype.expect_eq_sum_div_card, e396_seg_card,
        div_le_iff₀ (by positivity)] at hj
      exact hj
    _ ≤ _ := by
      rw [sum_const,card_univ,e396_seg_card,nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right hc hε]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_segment_card [Fintype Γ] (h M : ℕ) :
    Fintype.card (E396PeriodCode Γ h M) = h * Fintype.card Γ ^ (M / h + 2) := by
  rw [Fintype.card_prod, Fintype.card_fun, e396_seg_card, e396_seg_card]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_segment_rate [Fintype Γ] [Nonempty Γ] (hh : 0 < h) (hM : h ≤ M) :
    Real.log (Fintype.card (E396PeriodCode Γ h M)) / M ≤
      Real.log (h : ℝ) / h + 3 * (Real.log (Fintype.card Γ) / h) := by
  have hp : (0 : ℝ) < h := by positivity
  have hm : (h : ℝ) ≤ M := by exact_mod_cast hM
  have hc : (M / h + 2 : ℕ) * (h : ℝ) ≤ 3 * (M : ℝ) := by
    exact_mod_cast e396_block_count_le hM
  have hg : (1 : ℝ) ≤ Fintype.card Γ := by exact_mod_cast Fintype.card_pos (α := Γ)
  have hg' := Real.log_nonneg hg
  rw [e396_segment_card, Nat.cast_mul, Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, add_div]
  refine add_le_add (div_le_div_of_nonneg_left
    (Real.log_nonneg (by exact_mod_cast hh)) hp hm) ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (hp.trans_le hm) hp]
  linarith only [mul_le_mul_of_nonneg_right hc hg']

end
end

                  
section
open scoped BigOperators
open Finset Filter Topology

noncomputable section

                                                                 
                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396Book {Δ : Type*} (x : ℤ → Δ) (M : ℕ) (C : ℝ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ Real.log (k : ℝ) ≤ C ∧ ∃ c : ℤ → Fin k,
    ∀ a b, c a = c b → ∀ i : E396Seg M, x (a + i.val) = x (b + i.val)

variable {Δ Γ Θ Ω : Type*} {M : ℕ} {C D : ℝ} {x : ℤ → Δ} {y : ℤ → Γ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Book.mk {A : Type*} [Fintype A] (c : ℤ → A)
    (hc : Real.log (Fintype.card A) ≤ C)
    (h : ∀ a b, c a = c b → ∀ i : E396Seg M, x (a + i.val) = x (b + i.val)) :
    e396Book x M C := by
  have : Nonempty A := ⟨c 0⟩
  let e := Fintype.equivFin A
  exact ⟨Fintype.card A, Fintype.card_pos, hc, fun n => e (c n),
    fun a b he => h a b (e.injective he)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Book.const (a : Δ) (M : ℕ) (hC : 0 ≤ C) :
    e396Book (fun _ => a) M C :=
  ⟨1,by omega,by simpa using hC,fun _ => 0,fun _ _ _ _ => rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Book.mono (hx : e396Book x M C) (h : C ≤ D) : e396Book x M D := by
  obtain ⟨k,hk,hc,c,h⟩ := hx
  exact ⟨k,hk,hc.trans ‹C ≤ D›,c,h⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Book.map (hx : e396Book x M C) (f : Δ → Θ) :
    e396Book (fun n => f (x n)) M C := by
  obtain ⟨k,hk,hc,c,h⟩ := hx
  exact ⟨k,hk,hc,c,fun a b he i => congrArg f (h a b he i)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Book.zip (hx : e396Book x M C) (hy : e396Book y M D) (f : Δ → Γ → Θ) :
    e396Book (fun n => f (x n) (y n)) M (C+D) := by
  obtain ⟨k,hk,hc,c,h⟩ := hx
  obtain ⟨l,hl,hd,d,h'⟩ := hy
  refine e396Book.mk (fun n => (c n, d n)) ?_ ?_
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    exact add_le_add hc hd
  · intro a b he i
    obtain ⟨ha,hb⟩ := Prod.mk.inj he
    exact congrArg₂ f (h a b ha i) (h' a b hb i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Book.shift (hx : e396Book x M C) (t : ℤ) :
    e396Book (fun n => x (n+t)) M C := by
  obtain ⟨k,hk,hc,c,h⟩ := hx
  refine ⟨k,hk,hc,fun a => c (a+t), fun a b he i => ?_⟩
  simpa only [add_right_comm a i.val t,add_right_comm b i.val t] using h (a+t) (b+t) he i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_period_book [Fintype Γ] [Nonempty Γ] {h : ℕ} (hh : 0 < h) (hM : h ≤ M)
    (d : Γ → E396Seg h → Δ) (c : ℤ → Γ) :
    e396Book (e396PeriodWord hh d c) M
      ((Real.log (h : ℝ) / h + 3 * (Real.log (Fintype.card Γ) / h)) * M) := by
  refine e396Book.mk (e396EncodeSegment hh M c) ?_ (e396_segment_code hh d c)
  have := hh.trans_le hM
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < M)).mp (e396_segment_rate hh hM)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_log_seg_rate :
    Tendsto (fun h : ℕ => Real.log (h : ℝ) / h) atTop (𝓝 0) := by
  simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396DualRate (s : Finset ι) (K h : ℕ) : ℝ :=
  Real.log (h : ℝ) / h + 3 *
    (Real.log (Fintype.card (E396CubeTable s h (e396MaskRate h) K)) / h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_dual_rate (s : Finset ι) (K : ℕ) :
    Tendsto (e396DualRate s K) atTop (𝓝 0) := by
  unfold e396DualRate
  simpa only [mul_zero, add_zero] using e396_log_seg_rate.add ((e396_dual_code_rate s K).const_mul 3)

                                                                       
                                                                          
                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_dual_book (s : Finset ι) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧
      ∀ᶠ h : ℕ in atTop, ∀ g : Finset ι → ℤ → ℝ,
        (∀ T ∈ s.powerset.erase ∅, ∀ z, |g T z| ≤ 1) →
        ∃ x : ℤ → E396Alphabet K, ∀ M ≥ h,
          e396Book x M (e396DualRate s K h * M) ∧
          ∀ n : ℤ, (𝔼 t : E396Seg M, (e396Read (x (n+t.val)) -
            e396_interval_dual s h g (n+t.val))^2) ≤ ε := by
  obtain ⟨K,hK,_,ha⟩ := e396_dual_compression s (ε/3) (by positivity)
  refine ⟨K,hK,?_⟩
  filter_upwards [ha, eventually_gt_atTop 0] with h hh hp g hg
  have ht := fun j : ℤ => hh g hg (j*h)
  choose c hc using ht
  let d : E396CubeTable s h (e396MaskRate h) K → E396Seg h → E396Alphabet K :=
    e396CubeDecoder
  let x := e396PeriodWord hp d c
  refine ⟨x, fun M hM => ⟨e396_period_book hp hM d c, fun n => ?_⟩⟩
  let f := fun z : ℤ => (e396Read (x z) - e396_interval_dual s h g z)^2
  have hs : ∀ j : ℤ, (𝔼 t : E396Seg h, f (j*h + t.val)) ≤ ε / 3 := by
    intro j
    simp only [f,x,e396_period_word_at]
    exact hc j
  exact (e396_segment_error hp hM n (by positivity) f (fun _ => sq_nonneg _) hs).trans_eq
    (by ring)

end
end

                     
section
open scoped BigOperators
open Finset Filter Topology

noncomputable section

                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396Sparse {Δ : Type*} (u : Filter ℕ) (L : ℕ → ℕ) (x : ℕ → ℤ → Δ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X in u, ∀ M ≥ L X, e396Book (x X) M (ε * M)

variable {Δ Γ Θ : Type*} {u : Filter ℕ} {L : ℕ → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Sparse.const (u : Filter ℕ) (L : ℕ → ℕ) (a : Δ) :
    e396Sparse u L (fun _ _ => a) := by
  intro ε hp
  exact Eventually.of_forall fun _ M _ => e396Book.const a M (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Sparse.map {x : ℕ → ℤ → Δ} (hx : e396Sparse u L x) (f : Δ → Θ) :
    e396Sparse u L (fun X n => f (x X n)) := by
  intro ε hp
  filter_upwards [hx ε hp] with X hX M hM
  exact (hX M hM).map f

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Sparse.zip {x : ℕ → ℤ → Δ} {y : ℕ → ℤ → Γ}
    (hx : e396Sparse u L x) (hy : e396Sparse u L y) (f : Δ → Γ → Θ) :
    e396Sparse u L (fun X n => f (x X n) (y X n)) := by
  intro ε hp
  filter_upwards [hx _ (half_pos hp), hy _ (half_pos hp)] with X hX hY M hM
  exact ((hX M hM).zip (hY M hM) f).mono (le_of_eq (by ring))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Sparse.shift {x : ℕ → ℤ → Δ} (hx : e396Sparse u L x) (b : ℕ → ℤ) :
    e396Sparse u L (fun X n => x X (n+b X)) := by
  intro ε hp
  filter_upwards [hx ε hp] with X hX M hM
  exact (hX M hM).shift (b X)

variable {w : E396Window} {x y : w.A}

                                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.sparse (w : E396Window) (L : ℕ → ℕ) (x : w.A) : Prop :=
  (∃ A : Finset ℝ, ∀ X n, x.val X n ∈ A) ∧ e396Sparse w.base L x.val

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.sparse.bounded (hx : w.sparse L x) : w.bounded x := by
  obtain ⟨A,hA⟩ := hx.1
  exact ⟨∑ a ∈ A, |a|, fun X n =>
    Finset.single_le_sum (f := fun a => |a|) (fun _ _ => abs_nonneg _) (hA X n)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.sparse.zip (hx : w.sparse L x) (hy : w.sparse L y)
    (f : ℝ → ℝ → ℝ) (z : w.A) (he : ∀ X n, z.val X n = f (x.val X n) (y.val X n)) :
    w.sparse L z := by
  obtain ⟨A,hA⟩ := hx.1
  obtain ⟨B,hB⟩ := hy.1
  constructor
  · exact ⟨image₂ f A B, fun X n =>
      mem_image₂.mpr ⟨_,hA X n,_,hB X n,(he X n).symm⟩⟩
  · rw [show z.val = fun X n => f (x.val X n) (y.val X n) from funext fun X => funext (he X)]
    exact hx.2.zip hy.2 f

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.sparse.map (hx : w.sparse L x) (f : ℝ → ℝ)
    (z : w.A) (he : ∀ X n, z.val X n = f (x.val X n)) : w.sparse L z :=
  hx.zip hx (fun a _ => f a) z he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.sparse.const (w : E396Window) (L : ℕ → ℕ) (a : ℝ)
    (z : w.A) (he : ∀ X n, z.val X n = a) : w.sparse L z := by
  constructor
  · exact ⟨{a}, fun X n => mem_singleton.mpr (he X n)⟩
  · rw [show z.val = fun _ _ => a from funext fun X => funext (he X)]
    exact e396Sparse.const _ _ a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.books (w : E396Window) (L : ℕ → ℕ) : Subalgebra ℝ w.A := {
  carrier := {x | w.sparse L x}
  zero_mem' := E396Window.sparse.const w L 0 _ (fun _ _ => rfl)
  one_mem' := E396Window.sparse.const w L 1 _ (fun _ _ => rfl)
  algebraMap_mem' := fun a => E396Window.sparse.const w L a _ (fun _ _ => rfl)
  , add_mem' := fun hx hy => E396Window.sparse.zip hx hy (· + ·) _ (fun _ _ => rfl)
  mul_mem' := fun hx hy => E396Window.sparse.zip hx hy (· * ·) _ (fun _ _ => rfl)
}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.books_bdd (w : E396Window) (L : ℕ → ℕ) :
    ∀ x ∈ w.books L, w.bounded x := fun _ hx => E396Window.sparse.bounded hx

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.mean_of_segments {T : ℕ → ℕ} (ht : Tendsto T w.base atTop)
    (hs : w.shortStable T) (hx : w.bounded x) {ε : ℝ}
    (he : ∀ᶠ X in w.base, ∀ n : ℤ,
      (𝔼 b : E396Seg (T X), x.val X (n+b.val)) ≤ ε) : w.E x ≤ ε := by
  apply le_of_forall_pos_le_add
  intro η hη
  refine le_of_tendsto (w.limit x) ?_
  filter_upwards [hs.test x (w.shortMoments_bdd T x hx) η hη,
    ht.eventually (eventually_gt_atTop 0), he] with X hX hp he'
  have := e396_seg_nonempty hp
  have ha : w.avg X (fun n => 𝔼 b : E396Seg (T X), x.val X (n+b.val)) ≤ ε := by
    exact (w.mono X (show (fun n => 𝔼 b : E396Seg (T X), x.val X (n+b.val)) ≤
      (fun _ => ε) from he')).trans_eq (w.const_avg X ε)
  rw [e396_map_expect] at ha
  have hb : w.avg X (x.val X) - η ≤
      𝔼 b : E396Seg (T X), w.avg X (fun n => x.val X (n+b.val)) := by
    refine Finset.le_expect univ_nonempty ?_
    intro b _
    have h := hX b.val b.property (fun _ => 1) (fun _ => by simp)
    simp only [mul_one] at h
    linarith only [(abs_le.mp h).1]
  linarith only [ha,hb]

end
end

                    
section
open scoped BigOperators
open Finset Filter Topology

noncomputable section

variable {w : E396Window} {L : ℕ → ℕ} {d : ℕ} {R : (ℕ → ℕ) → Prop} {x : w.A}

                                                                    
                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.Dual.compress (hx : w.Dual d R x)
    (hR : ∀ T, R T → Tendsto T w.base atTop ∧ w.shortStable T ∧
      ∀ᶠ X in w.base, T X ≤ L X) : w.approx (w.books L) x := by
  classical
  intro ε hp
  have hb : w.bounded x := hx.test.1
  obtain ⟨s,T,g,hT,hg,he⟩ := hx
  obtain ⟨ht,hs,hle⟩ := hR T hT
  obtain ⟨K,hK,ha⟩ := e396_dual_book s (ε/2) (half_pos hp)
  obtain ⟨H,hH⟩ := eventually_atTop.mp ha
  have hz : ∀ X, ∃ z : ℤ → E396Alphabet K, (¬ H ≤ T X) ∨ ∀ M ≥ T X,
      e396Book z M (e396DualRate s K (T X) * M) ∧
      ∀ n : ℤ, (𝔼 b : E396Seg M, (e396Read (z (n+b.val)) -
        e396_interval_dual s (T X) (g X) (n+b.val))^2) ≤ ε/2 := by
    intro X
    by_cases h : H ≤ T X
    · obtain ⟨z,hz⟩ := hH (T X) h (g X) (fun U _ n => hg X U n)
      exact ⟨z,Or.inr hz⟩
    exact ⟨fun _ => e396Letter K 0 (by simp),Or.inl h⟩
  choose z hzChoice using hz
  have hz (X : ℕ) (h : H ≤ T X) := (hzChoice X).resolve_left (not_not.mpr h)
  let f := fun X n => e396Read (z X n)
  have hf : ∀ X n, |f X n| ≤ 1 := fun X n => e396_read_bound hK _
  let y : w.A := ⟨f,w.bdd 1 hf⟩
  have hy : w.sparse L y := by
    constructor
    · exact ⟨univ.image (e396Read (K := K)), fun X n => mem_image.mpr
        ⟨z X n,mem_univ _,rfl⟩⟩
    · intro η hη
      filter_upwards [hle,ht.eventually (eventually_ge_atTop H),
        ((e396_dual_rate s K).comp ht).eventually (gt_mem_nhds hη)] with X hl hu hc M hM
      have hc' : e396DualRate s K (T X) ≤ η := le_of_lt hc
      exact (((hz X hu M (hl.trans hM)).1.map e396Read).mono
        (mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg M)))
  refine ⟨y,hy,lt_of_le_of_lt ?_ (half_lt_self hp)⟩
  have hxy : w.bounded (x-y) :=
    ⟨2,fun X n => (abs_sub _ _).trans (show |x.val X n| + |f X n| ≤ 2 by
      rw [he]; linarith only [e396_dual_le_one s (T X) (g X) (hg X) n, hf X n])⟩
  have hxy2 : w.bounded ((x-y)^2) := by
    rw [sq]
    exact hxy.mul hxy
  apply E396Window.mean_of_segments ht hs hxy2
  filter_upwards [ht.eventually (eventually_ge_atTop H)] with X hX n
  have hn := (hz X hX (T X) le_rfl).2 n
  change (𝔼 b : E396Seg (T X),
    (x.val X (n+b.val) - e396Read (z X (n+b.val)))^2) ≤ ε/2
  simp only [he]
  simpa only [sub_sq_comm (e396Read _) (e396_interval_dual _ _ _ _)] using hn

                                                                            
                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.tests_compress (hR : ∀ T, R T →
      Tendsto T w.base atTop ∧ w.shortStable T ∧ ∀ᶠ X in w.base, T X ≤ L X)
    (hx : x ∈ w.tests d R) : w.approx (w.books L) x := by
  have hi : w.duals d R ≤ w.test (w.books L) (w.books_bdd L) := by
    apply Algebra.adjoin_le
    intro z hz
    have hz' : w.Dual d R z := hz
    exact ⟨hz'.test.1, hz'.compress hR⟩
  refine E396Window.approx.join ?_
  intro ε hp
  obtain ⟨a,ha,ha'⟩ := hx.2 ε hp
  exact ⟨a,(hi ha).2,ha'⟩

end
end

                    
section
open scoped BigOperators
open Finset Filter Topology

noncomputable section

                                                                     
                                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Book.symbols {Δ : Type*} {M : ℕ} {C : ℝ} {x : ℤ → Δ}
    (hx : e396Book x M C) (hM : 0 < M) :
    ∃ k : ℕ, 0 < k ∧ Real.log (k : ℝ) ≤ C ∧ ∃ c a : ℤ → Fin k,
      (∀ i j, a i = a j ↔ x i = x j) ∧
      ∀ i j, c i = c j → ∀ t : ℕ, t < M → a (i+t) = a (j+t) := by
  classical
  obtain ⟨k,hk,hC,c,hc⟩ := hx
  let d : Set.range x → ℤ := fun y => Classical.choose y.property
  have hd : ∀ y, x (d y) = y.val := fun y => Classical.choose_spec y.property
  let r : ℤ → Set.range x := fun i => ⟨x i, i, rfl⟩
  let a := fun i => c (d (r i))
  have ha : ∀ i j, a i = a j ↔ x i = x j := by
    intro i j
    constructor
    · intro he
      have ht := hc (d (r i)) (d (r j)) he (⟨0,by simp [hM]⟩ : E396Seg M)
      simpa only [add_zero,hd] using ht
    · intro he
      exact congrArg (c ∘ d) (show r i = r j from Subtype.ext he)
  refine ⟨k,hk,hC,c,a,ha,fun i j he t ht => (ha _ _).mpr ?_⟩
  exact hc i j he ⟨(t : ℤ),by simp [ht]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Book.nat {Δ : Type*} {M : ℕ} {C : ℝ} {x : ℤ → Δ}
    (hx : e396Book x M C) (hM : 0 < M) (b : ℤ) :
    ∃ k : ℕ, 0 < k ∧ Real.log (k : ℝ) ≤ C ∧ ∃ c a : ℕ → Fin k,
      (∀ i j, a i = a j ↔ x (i+b) = x (j+b)) ∧
      ∀ i j, c i = c j → ∀ t : ℕ, t < M → a (i+t) = a (j+t) := by
  obtain ⟨k,hk,hC,c,a,ha,hc⟩ := (hx.shift b).symbols hM
  refine ⟨k,hk,hC,fun i => c i,fun i => a i,fun i j => ha i j,?_⟩
  intro i j he t ht
  simpa only [Nat.cast_add] using hc i j he t ht

                                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396UnitPos (u : ℝ) := min 1 (max 0 u)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_unit_pos (u : ℝ) : 0 ≤ e396UnitPos u ∧ e396UnitPos u ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_unit_pos_dist {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) (u : ℝ) :
    |v - e396UnitPos u| ≤ |v-u| := by
  unfold e396UnitPos
  rw [abs_sub_comm v, abs_sub_comm v, abs_le]
  constructor
  · apply le_sub_iff_add_le.mpr
    apply le_min
    · linarith [abs_nonneg (u-v)]
    · exact le_trans (by linarith [neg_abs_le (u-v)]) (le_max_right 0 u)
  · apply sub_le_iff_le_add.mpr
    refine le_trans (min_le_right _ _) (max_le ?_ ?_)
    · linarith [abs_nonneg (u-v)]
    · linarith [le_abs_self (u-v)]

variable {w : E396Window} {L : ℕ → ℕ} {x : w.A}

                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.approx.books_unit (hx : w.approx (w.books L) x) (h0 : 0 ≤ x)
    (h1 : x ≤ 1) (ε : ℝ) (hp : 0 < ε) :
    ∃ z, w.isEstimator (w.books L) z ∧ w.E ((x-z)^2) < ε := by
  obtain ⟨y,hy,he⟩ := hx ε hp
  let g := fun X n => e396UnitPos (y.val X n)
  have hg (X : ℕ) (n : ℤ) : 0 ≤ g X n ∧ g X n ≤ 1 := e396_unit_pos _
  let z : w.A := ⟨g,w.bdd (f := g) 1 (fun X n =>
    (abs_of_nonneg (hg X n).1).le.trans (hg X n).2)⟩
  have hz : w.sparse L z := (show w.sparse L y from hy).map e396UnitPos z (fun _ _ => rfl)
  have hz0 : 0 ≤ z := show (0 : ℕ → ℤ → ℝ) ≤ z.val from fun X n => (hg X n).1
  have hz1 : z ≤ 1 := show z.val ≤ (1 : ℕ → ℤ → ℝ) from fun X n => (hg X n).2
  refine ⟨z,⟨hz,hz0,hz1⟩,lt_of_le_of_lt (w.E_mono ?_) he⟩
  change ((x-z)^2).val ≤ ((x-y)^2).val
  intro X n
  have hp := e396_unit_pos_dist ((show (0 : ℕ → ℤ → ℝ) ≤ x.val from h0) X n)
    ((show x.val ≤ (1 : ℕ → ℤ → ℝ) from h1) X n) (y.val X n)
  have hs := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs, sq_abs] at hs
  exact hs

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.approx.books_unit_moments (hx : w.approx (w.books L) x)
    (h0 : 0 ≤ x) (h1 : x ≤ 1) (ε : ℝ) (hp : 0 < ε) :
    ∃ z, w.isEstimator (w.books L) z ∧ ∀ᶠ X in w.base, ∀ k : ℕ, 0 < k →
      w.avg X (fun n => |x.val X n - z.val X n|^k) < ε := by
  obtain ⟨z,hz,he⟩ := hx.books_unit h0 h1 (ε^2) (by positivity)
  refine ⟨z,hz,?_⟩
  filter_upwards [(w.limit _).eventually (gt_mem_nhds he)] with X he' k hk
  let A := fun n => |x.val X n - z.val X n|^k
  let B := fun n => (x.val X n - z.val X n)^2
  have ht : (2 * ε) • A ≤ B + (fun _ => ε^2) := by
    intro n
    have hu : |x.val X n - z.val X n| ≤ 1 := by
      have ha : 0 ≤ x.val X n := (show (0 : ℕ → ℤ → ℝ) ≤ x.val from h0) X n
      have hb : x.val X n ≤ 1 := (show x.val ≤ (1 : ℕ → ℤ → ℝ) from h1) X n
      have hc : 0 ≤ z.val X n := (show (0 : ℕ → ℤ → ℝ) ≤ z.val from hz.2.1) X n
      have hd : z.val X n ≤ 1 := (show z.val ≤ (1 : ℕ → ℤ → ℝ) from hz.2.2) X n
      rw [abs_le]
      constructor <;> linarith
    have hpow : A n ≤ |x.val X n - z.val X n| :=
      (pow_le_pow_of_le_one (abs_nonneg _) hu hk).trans_eq (pow_one _)
    change 2 * ε * A n ≤ (x.val X n - z.val X n)^2 + ε^2
    refine (mul_le_mul_of_nonneg_left hpow (by positivity)).trans ?_
    rw [← sq_abs]
    nlinarith only [Erdos389Aux.rootSqNonnegative (ε - |x.val X n - z.val X n|)]
  have hs := w.mono X ht
  rw [map_smul, map_add, smul_eq_mul, w.const_avg] at hs
  change w.avg X B < ε^2 at he'
  change w.avg X A < ε
  exact lt_of_mul_lt_mul_left (by nlinarith only [he',hs] : (2*ε)*w.avg X A < (2*ε)*ε)
    (by positivity)

end
end

                  
section
open scoped BigOperators
open Finset Filter Topology

noncomputable section

variable {Δ Γ ι : Type*} {M q : ℕ} {C : ℝ} {x : ℤ → Δ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cell_div (hq : 0 < q) (n : ℤ) (i : E396Seg M) :
    (n + i.val) / q = n / q + (e396Cell hq (e396Remainder hq n) i).1.val := by
  let a := e396Cell hq (e396Remainder hq n) i
  obtain ⟨hl,hu⟩ := mem_Ico.mp a.2.property
  have he : n + i.val = a.2.val + (n/q + a.1.val) * q := by
    rw [add_comm a.2.val]
    exact (e396_cell_pos hq n i).symm
  rw [he, Int.add_mul_ediv_right _ _ (by positivity), Int.ediv_eq_zero_of_lt hl hu, zero_add]

                                                                           
                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Book.dilate (hq : 0 < q) (hx : e396Book x (M/q+2) C)
    (d : Δ → Γ) (z : Γ) :
    e396Book (fun n => if (q : ℤ) ∣ n then d (x (n / q)) else z)
      M (Real.log (q : ℝ) + C) := by
  obtain ⟨k,hk,hC,c,hc⟩ := hx
  refine e396Book.mk (fun n => (e396Remainder hq n, c (n/q))) ?_ ?_
  · rw [Fintype.card_prod, e396_seg_card, Fintype.card_fin, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    exact add_le_add le_rfl hC
  · intro a b he i
    obtain ⟨hr,ht⟩ := Prod.mk.inj he
    have hm : a ≡ b [ZMOD (q : ℤ)] := congrArg Subtype.val hr
    simp only [(hm.add_right i.val).dvd_iff]
    rw [e396_cell_div hq a i, e396_cell_div hq b i,
      hr, hc _ _ ht]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Book.sum [AddCommMonoid Γ] (s : Finset ι) (f : ι → ℤ → Γ)
    (g : ι → ℝ) (hf : ∀ i ∈ s, e396Book (f i) M (g i)) :
    e396Book (fun n => ∑ i ∈ s, f i n) M (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using e396Book.const (0 : Γ) M (C := 0) le_rfl
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (mem_insert_self _ _)).zip (ih (fun i hi => hf i (mem_insert_of_mem hi))) (·+·)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Book.divisors [AddCommMonoid Γ] (P : Finset ℕ) (d : ℕ → Δ → Γ)
    (hp : ∀ q ∈ P, 0 < q ∧ q ≤ M) (hC : 0 ≤ C)
    (hx : ∀ q ∈ P, e396Book x (M/q+2) (C * ((M/q+2 : ℕ) : ℝ))) :
    e396Book (fun n => ∑ q ∈ P, if (q : ℤ) ∣ n then d q (x (n / q)) else 0)
      M ((∑ q ∈ P, Real.log (q : ℝ)) + 3 * C * M * (∑ q ∈ P, (q : ℝ)⁻¹)) := by
  have ha (q : ℕ) (hq : q ∈ P) := (hx q hq).dilate (hp q hq).1 (d q) 0
  refine (e396Book.sum P (fun q n => if (q : ℤ) ∣ n then d q (x (n / q)) else 0)
    (fun q => Real.log (q : ℝ) + C * ((M/q+2 : ℕ) : ℝ)) ha).mono ?_
  rw [sum_add_distrib, Finset.mul_sum]
  refine add_le_add le_rfl (sum_le_sum ?_)
  intro p hq
  obtain ⟨hp0,hpM⟩ := hp p hq
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have he : ((M/p+2 : ℕ) : ℝ) * (p : ℝ) ≤ 3 * (M : ℝ) := by
    exact_mod_cast e396_block_count_le hpM
  linarith only [mul_le_mul_of_nonneg_left he hC]

                                                                           
                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Sparse.divisors [AddCommMonoid Γ] {u : Filter ℕ} {L H : ℕ → ℕ}
    {x : ℕ → ℤ → Δ} (hx : e396Sparse u L x)
    (P : ℕ → Finset ℕ) (d : ℕ → ℕ → Δ → Γ)
    (hp : ∀ᶠ X in u, ∀ q ∈ P X, 0 < q ∧ q ≤ H X ∧ L X * q ≤ H X)
    (hmass : ∃ B : ℝ, ∀ᶠ X in u, (∑ q ∈ P X, (q : ℝ)⁻¹) ≤ B)
    (hcost : ∀ ε : ℝ, 0 < ε → ∀ᶠ X in u, (∑ q ∈ P X, Real.log (q : ℝ)) ≤ ε * H X) :
    e396Sparse u H (fun X n =>
      ∑ q ∈ P X, if (q : ℤ) ∣ n then d X q (x X (n/q)) else 0) := by
  intro ε he
  obtain ⟨B,hB⟩ := hmass
  let δ := ε / (6 * (|B| + 1))
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [hp, hB, hcost _ (half_pos he), hx _ hd] with X hp' hm hc hX M hM
  refine (e396Book.divisors (P X) (d X) (x := x X)
    (fun q hq => ⟨(hp' q hq).1, (hp' q hq).2.1.trans hM⟩) hd.le ?_).mono ?_
  · intro q hq
    have hl := (Nat.le_div_iff_mul_le (hp' q hq).1).mpr ((hp' q hq).2.2.trans hM)
    exact hX _ (by omega)
  · have hh : (H X : ℝ) ≤ M := by exact_mod_cast hM
    have ha : (∑ q ∈ P X, (q : ℝ)⁻¹) ≤ |B| + 1 :=
      hm.trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
    refine (add_le_add (hc.trans (mul_le_mul_of_nonneg_left hh (by positivity)))
      (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 3 * δ * M))).trans_eq ?_
    unfold δ
    field_simp
    ring

end
end

                      
section
open scoped BigOperators
open Finset Filter Topology

noncomputable section

                                                                   
                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396Predict {Δ : Type*} (u : Filter ℕ) (H : ℕ → ℕ)
    (D : ℕ → ℤ → Δ) (x : ℕ → ℤ → ℝ) : Prop :=
  ∃ (Γ : Type) (c : ℕ → ℤ → Γ), e396Sparse u H c ∧
    ∀ᶠ X in u, ∀ n m, c X n = c X m → D X n = D X m → x X n = x X m

variable {Δ : Type*} {u : Filter ℕ} {H : ℕ → ℕ} {D : ℕ → ℤ → Δ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Predict.of_sparse {x : ℕ → ℤ → ℝ} (hx : e396Sparse u H x) :
    e396Predict u H D x :=
  ⟨ℝ,x,hx,Eventually.of_forall fun _ _ _ h _ => h⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Predict.of_side {x : ℕ → ℤ → ℝ}
    (hx : ∀ᶠ X in u, ∀ n m, D X n = D X m → x X n = x X m) :
    e396Predict u H D x := by
  refine ⟨Unit,fun _ _ => (),e396Sparse.const _ _ (),?_⟩
  filter_upwards [hx] with X hX n m _
  exact hX n m

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Predict.map {x : ℕ → ℤ → ℝ} (hx : e396Predict u H D x)
    (g : ℝ → ℝ) : e396Predict u H D (fun X n => g (x X n)) := by
  obtain ⟨Γ,c,hc,h⟩ := hx
  refine ⟨Γ,c,hc,?_⟩
  filter_upwards [h] with X hX n m he hd
  exact congrArg g (hX n m he hd)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Predict.zip {x y : ℕ → ℤ → ℝ} (hx : e396Predict u H D x)
    (hy : e396Predict u H D y) (g : ℝ → ℝ → ℝ) :
    e396Predict u H D (fun X n => g (x X n) (y X n)) := by
  obtain ⟨Γ,c,hc,h⟩ := hx
  obtain ⟨Θ,d,hd,h'⟩ := hy
  refine ⟨Γ × Θ,fun X n => (c X n,d X n),hc.zip hd Prod.mk,?_⟩
  filter_upwards [h,h'] with X hX hX' n m he hb
  obtain ⟨ha,hb'⟩ := Prod.mk.inj he
  exact congrArg₂ g (hX n m ha hb) (hX' n m hb' hb)

                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.readable (w : E396Window) (H : ℕ → ℕ)
    (D : ℕ → ℤ → Δ) (x : w.A) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε →
    ∃ z : w.A, w.bounded z ∧ e396Predict w.base H D z.val ∧
      ∀ᶠ X in w.base, w.avg X (fun n => |x.val X n - z.val X n|^k) < ε

variable {w : E396Window} {x y : w.A}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.readable_of_estimator
    (hx : w.approx (w.books H) x) (hunit : 0 ≤ x ∧ x ≤ 1) : w.readable H D x := by
  intro k hk ε hp
  obtain ⟨z,hz,he⟩ := hx.books_unit_moments hunit.1 hunit.2 ε hp
  have hz' : w.sparse H z := hz.1
  exact ⟨z,hz'.bounded,e396Predict.of_sparse hz'.2,he.mono fun _ h => h k hk⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.readable_of_predict
    (hx : e396Predict w.base H D x.val) : w.readable H D x := by
  intro k hk ε hp
  have hm : w.moments x.val := x.property
  obtain ⟨M,hM⟩ := hm (k+1) 0
  let C := (|M|+1) / ε
  have hC : 0 < C := by unfold C; positivity
  refine ⟨w.cut x C,w.cut_bounded x C,hx.map (fun v => if |v| ≤ C then v else 0),?_⟩
  filter_upwards [hM] with X hX
  simp only [add_zero] at hX
  have he : C • (fun n => |x.val X n - (w.cut x C).val X n|^k) ≤
      (fun n => |x.val X n|^(k+1)) := by
    intro n
    change C * |x.val X n - (if |x.val X n| ≤ C then x.val X n else 0)|^k ≤ |x.val X n|^(k+1)
    split
    · simp [zero_pow hk.ne']
    · rename_i h
      rw [sub_zero,pow_succ']
      exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (by positivity)
  have hh := (w.mono X he).trans hX
  rw [map_smul, smul_eq_mul] at hh
  refine lt_of_mul_lt_mul_left (hh.trans_lt ?_) hC.le
  unfold C
  rw [div_mul_cancel₀ _ hp.ne']
  exact lt_add_of_le_of_pos (le_abs_self _) zero_lt_one

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.readable.sub (hx : w.readable H D x)
    (hy : w.readable H D y) : w.readable H D (x-y) := by
  intro k hk ε hp
  let B : ℝ := 2^(k-1)
  have hb : 0 < B := by unfold B; positivity
  let δ := ε / (2 * B)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨a,⟨U,hu⟩,ha,he⟩ := hx k hk δ hd
  obtain ⟨b,⟨V,hv⟩,hb',he'⟩ := hy k hk δ hd
  refine ⟨a-b,⟨U+V,fun X n => (abs_sub _ _).trans (add_le_add (hu X n) (hv X n))⟩,
    ha.zip hb' (·-·),?_⟩
  filter_upwards [he,he'] with X hX hX'
  let A := fun n => |x.val X n - a.val X n|^k
  let A' := fun n => |y.val X n - b.val X n|^k
  refine lt_of_le_of_lt (w.mono X (show (fun n =>
    |(x-y).val X n - (a-b).val X n|^k) ≤ B • (A+A') from ?_)) ?_
  · intro n
    change |(x.val X n - y.val X n) - (a.val X n - b.val X n)|^k ≤ _
    rw [sub_sub_sub_comm]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) k).trans
      (add_pow_le (abs_nonneg _) (abs_nonneg _) k)
  · rw [map_smul, smul_eq_mul, map_add]
    refine (mul_lt_mul_of_pos_left (add_lt_add hX hX') hb).trans_eq ?_
    unfold δ
    field_simp
    ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.readable.var_mul (hx : w.readable H D x)
    (y : w.A) (k : ℕ) (hk : 0 < k) (ε : ℝ) (hp : 0 < ε) :
    ∃ a : w.A, w.bounded a ∧ e396Predict w.base H D a.val ∧
      ∀ᶠ X in w.base, w.avg X (fun n =>
        |y.val X n * (x.val X n - a.val X n)|^k) < ε := by
  have hm : w.moments y.val := y.property
  obtain ⟨M,hM⟩ := hm (k*2) 0
  let δ := ε / (|M|+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨a,ha,ha',hh⟩ := hx (k*2) (by positivity) (δ*ε) (by positivity)
  refine ⟨a,ha,ha',?_⟩
  filter_upwards [hh,hM] with X hX hY
  simp only [add_zero] at hY
  let A := fun n => |x.val X n - a.val X n|^(k*2)
  let Y := fun n => |y.val X n|^(k*2)
  let B := fun n => |y.val X n * (x.val X n - a.val X n)|^k
  have he : (2*δ) • B ≤ A + δ^2 • Y := by
    intro n
    simp only [A,Y,B,Pi.smul_apply,Pi.add_apply,smul_eq_mul,abs_mul,mul_pow,pow_mul]
    nlinarith only [Erdos389Aux.rootSqNonnegative
      (|x.val X n - a.val X n|^k - δ * |y.val X n|^k)]
  have hs := w.mono X he
  rw [map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul] at hs
  have he' : (δ^2) * w.avg X Y ≤ δ * ε := by
    have hu : w.avg X Y ≤ |M| + 1 :=
      hY.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    refine (mul_le_mul_of_nonneg_left hu (Erdos389Aux.rootSqNonnegative _)).trans_eq ?_
    unfold δ
    field_simp
  change w.avg X A < δ*ε at hX
  exact lt_of_mul_lt_mul_left
    (by linarith only [hs,hX,he'] : (2*δ) * w.avg X B < (2*δ) * ε) (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.readable.mul (hx : w.readable H D x)
    (hy : w.readable H D y) : w.readable H D (x*y) := by
  intro k hk ε hp
  let B : ℝ := 2^(k-1)
  have hb : 0 < B := by unfold B; positivity
  let δ := ε / (2 * B)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨b,hb₁,hb₂,he'⟩ := hy.var_mul x k hk δ hd
  obtain ⟨a,ha₁,ha₂,he⟩ := hx.var_mul b k hk δ hd
  refine ⟨a*b,ha₁.mul hb₁,ha₂.zip hb₂ (·*·),?_⟩
  filter_upwards [he,he'] with X hX hX'
  let A := fun n => |b.val X n * (x.val X n - a.val X n)|^k
  let A' := fun n => |x.val X n * (y.val X n - b.val X n)|^k
  refine lt_of_le_of_lt (w.mono X (show (fun n =>
    |(x*y).val X n - (a*b).val X n|^k) ≤ B • (A+A') from ?_)) ?_
  · intro n
    change |x.val X n * y.val X n - a.val X n * b.val X n|^k ≤ _
    rw [show x.val X n * y.val X n - a.val X n * b.val X n =
      b.val X n * (x.val X n - a.val X n) + x.val X n * (y.val X n - b.val X n) by ring]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) k).trans
      (add_pow_le (abs_nonneg _) (abs_nonneg _) k)
  · rw [map_smul, smul_eq_mul, map_add]
    refine (mul_lt_mul_of_pos_left (add_lt_add hX hX') hb).trans_eq ?_
    unfold δ
    field_simp
    ring

end
end

                 
section
open Filter Topology Finset Function

                                                                         
                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.divisorSum (w : E396Window) (P : ℕ → Finset ℕ) (X : ℕ) :
    (ℕ × ℤ → ℝ) →ₗ[ℝ] ℝ where
  toFun F := w.avg X (fun n => ∑ p ∈ P X, if (p:ℤ) ∣ n then F (p,n) else 0)
  map_add' F G := by
    rw [← map_add]
    congr 1
    funext n
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    split <;> simp
  map_smul' c F := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    funext n
    simp only [Pi.smul_apply, smul_eq_mul, mul_sum, mul_ite, mul_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.divisorMean (w : E396Window) (P : ℕ → Finset ℕ) (X : ℕ) :
    (ℕ × ℤ → ℝ) →ₗ[ℝ] ℝ :=
  (w.divisorSum P X 1)⁻¹ • w.divisorSum P X

variable {w : E396Window} {B : ℕ → ℕ} {P : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.divisorSum_apply (w : E396Window) (P : ℕ → Finset ℕ) (X : ℕ) (F : ℕ × ℤ → ℝ) :
    w.divisorSum P X F = w.avg X (fun n => ∑ p ∈ P X, if (p:ℤ) ∣ n then F (p,n) else 0) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.divisorSum_swap (w : E396Window) (P : ℕ → Finset ℕ) (X : ℕ) (F : ℕ × ℤ → ℝ) :
    w.divisorSum P X F = ∑ p ∈ P X, w.avg X (fun n => if (p:ℤ) ∣ n then F (p,n) else 0) := by
  rw [← map_sum, w.divisorSum_apply]
  congr 1
  funext n
  rw [Finset.sum_apply]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.divisorSum_mono (w : E396Window) (P : ℕ → Finset ℕ) (X : ℕ) :
    Monotone (w.divisorSum P X) := by
  intro F G h
  apply w.mono
  intro n
  apply sum_le_sum
  intro p _
  split
  · exact h _
  exact le_rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.divisorSum_mul (w : E396Window) (P : ℕ → Finset ℕ) (X : ℕ) (f : ℤ → ℝ) :
    w.divisorSum P X (fun t => f t.2) =
      w.avg X (fun n => f n * (e396_pcount P X n:ℝ)) := by
  rw [w.divisorSum_apply]
  congr 1
  funext n
  simp only [e396_pcount, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.divisorSum_limit (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B) (x : w.A) :
    Tendsto (fun X => w.divisorSum P X (fun t => x.val X t.2)) w.base
      (𝓝 (w.E (x * hp.array hw h))) := by
  refine (w.limit _).congr fun X => ?_
  rw [w.divisorSum_mul]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.divisorSum_mass (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B) :
    Tendsto (fun X => w.divisorSum P X 1) w.base (𝓝 (w.E (hp.array hw h))) := by
  have t := hp.divisorSum_limit hw h 1
  rw [one_mul] at t
  exact t

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.divisorMean_apply (w : E396Window) (P : ℕ → Finset ℕ) (X : ℕ) (F : ℕ × ℤ → ℝ) :
    w.divisorMean P X F = (w.divisorSum P X 1)⁻¹ * w.divisorSum P X F := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.divisorMean_mono (w : E396Window) (P : ℕ → Finset ℕ) (X : ℕ) :
    Monotone (w.divisorMean P X) := by
  have hn : 0 ≤ w.divisorSum P X 1 := by
    rw [← map_zero (w.divisorSum P X)]
    exact w.divisorSum_mono _ _ zero_le_one
  intro F G h
  exact mul_le_mul_of_nonneg_left (w.divisorSum_mono _ _ h) (inv_nonneg.mpr hn)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.divisorMean_norm (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hL : 0 < w.E (hp.array hw h)) :
    ∀ᶠ X in w.base, w.divisorMean P X 1 = 1 := by
  filter_upwards [(hp.divisorSum_mass hw h).eventually (lt_mem_nhds hL)] with X hX
  exact inv_mul_cancel₀ hX.ne'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.divisorMean_limit (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hL : 0 < w.E (hp.array hw h)) (x : w.A) :
    Tendsto (fun X => w.divisorMean P X (fun t => x.val X t.2)) w.base
      (𝓝 ((w.E (hp.array hw h))⁻¹ * w.E (x * hp.array hw h))) :=
  ((hp.divisorSum_mass hw h).inv₀ hL.ne').mul (hp.divisorSum_limit hw h x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.divisorMean_zero (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hL : 0 < w.E (hp.array hw h)) (F : ℕ → ℕ × ℤ → ℝ)
    (hF : Tendsto (fun X => w.divisorSum P X (F X)) w.base (𝓝 0)) :
    Tendsto (fun X => w.divisorMean P X (F X)) w.base (𝓝 0) := by
  simpa only [mul_zero,w.divisorMean_apply] using ((hp.divisorSum_mass hw h).inv₀ hL.ne').mul hF

                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_divMove (b : ℤ) (t : ℕ × ℤ) : ℕ × ℤ := (t.1, t.2 + b * t.1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_divMove_harm {X Y : ℕ} (hX : 0 < X) (hXY : X ≤ Y)
    (F : ℕ × ℤ → ℝ) (hF : ∀ t, |F t| ≤ 1) (k p : ℕ) :
    |lowDigitRAvg X Y (fun n => if (p:ℤ) ∣ n then F (p,n) else 0) -
      lowDigitRAvg X Y (fun n => if (p:ℤ) ∣ n then F (e396_divMove k (p,n)) else 0)| ≤
      ((k:ℝ) * p) * (2 * lowDigitWeightAB X Y X) := by
  let f (n : ℕ) := if (p:ℤ) ∣ n then F (p,n) else 0
  have hf (n : ℕ) : |f n| ≤ 1 := by
    unfold f
    split
    · exact hF _
    simp
  have hs : ∀ j : ℕ, |lowDigitRAvg X Y f - lowDigitRAvg X Y (fun n => f (n+j))| ≤
      j * (2 * lowDigitWeightAB X Y X) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      refine (abs_sub_le _ (lowDigitRAvg X Y (fun n => f (n+j))) _).trans (add_le_add ih ?_)
      simpa only [add_assoc, add_comm 1 j] using
        e396_harm_shift_step hX hXY (fun n => f (n+j)) (fun _ => hf _)
  simpa only [f, Nat.cast_add, Nat.cast_mul, Int.dvd_add_mul_self, e396_divMove] using hs (k*p)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_divMove_sum {X : ℕ} (S : Finset ℕ) (hp : ∀ p ∈ S, 0 < p)
    (hs : ∀ p ∈ S, p^2 ≤ X) : (∑ p ∈ S, p) ≤ X := by
  by_cases hn : S.Nonempty
  · let T := S.max' hn
    have hu : S ⊆ Icc 1 T := fun p h => mem_Icc.mpr ⟨hp p h, le_max' S p h⟩
    have hc : S.card ≤ T := by simpa using card_le_card hu
    refine le_trans (sum_le_sum (g := fun _ => T) fun p h => le_max' S p h) ?_
    rw [sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ hc).trans (by rw [← sq]; exact hs T (max'_mem S hn))
  simp [not_nonempty_iff_eq_empty.mp hn]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.divisorMean_move_unit (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hL : 0 < w.E (hp.array hw h)) (F : ℕ → ℕ × ℤ → ℝ)
    (hF : ∀ X t, |F X t| ≤ 1) (b : ℤ) (hb : 0 ≤ b) :
    Tendsto (fun X => w.divisorMean P X (F X) - w.divisorMean P X (F X ∘ e396_divMove b))
      w.base (𝓝 0) := by
  lift b to ℕ using hb
  simp_rw [← map_sub]
  apply hp.divisorMean_zero hw h hL
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht := (h.const_div_atTop (2*(b:ℝ))).eventually (gt_mem_nhds hε)
  filter_upwards [hw, hp.grow 0, hp.small 2, w.cofinal (eventually_gt_atTop 0),
    w.cofinal h.le, w.cofinal ht] with X hwX hpX hs hX hXY hc
  rw [Real.dist_eq, sub_zero, map_sub, w.divisorSum_swap, w.divisorSum_swap, ← sum_sub_distrib]
  refine lt_of_le_of_lt ((abs_sum_le_sum_abs _ _).trans ?_) hc
  let W := lowDigitWeightAB X (B X) X
  have hW : 0 ≤ W := lowDigitWeightAB_nonneg _ _ _
  calc
    _ ≤ ∑ p ∈ P X, ((b:ℝ)*p) * (2*W) := by
      apply sum_le_sum
      intro p _
      rw [hwX, hwX]
      exact e396_divMove_harm hX hXY (F X) (hF X) b p
    _ ≤ ((b:ℝ)*X) * (2*W) := by
      rw [← sum_mul, ← mul_sum]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [Nat.cast_sum] using
        (Nat.cast_le (α := ℝ)).mpr (e396_divMove_sum (P X) hpX hs)
    _ = 2*(b:ℝ) / lowDigitHarm (id X) (B X) := by
      simp only [W, lowDigitWeightAB, id_eq]
      have hX' : (X:ℝ) ≠ 0 := by positivity
      rw [← mul_div_assoc, ← mul_div_assoc]
      congr 1
      field_simp
end

                  
section
open Filter Topology Finset Function

variable {w : E396Window} {B : ℕ → ℕ} {P : ℕ → Finset ℕ}

                                                                           
                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.divisorSum_move_le (hp : w.PrimeBand P) (hw : w.harmonic B)
    (F : ℕ → ℕ × ℤ → ℝ) (hF : ∀ X t, 0 ≤ F X t)
    (hs : ∀ (X : ℕ) (t : ℕ × ℤ), t.2 ∉ Ico (X:ℤ) (B X) → F X t = 0) (b : ℤ) :
    ∀ᶠ X in w.base, w.divisorSum P X (F X ∘ e396_divMove b) ≤
      2 * w.divisorSum P X (F X) := by
  filter_upwards [hw, hp.grow b.natAbs, hp.small 2, w.cofinal (eventually_gt_atTop 0)]
    with X hwX hg hsmall hX
  rw [w.divisorSum_swap, w.divisorSum_swap, mul_sum]
  apply sum_le_sum
  intro p hmem
  have hbp : |b * (p:ℤ)| ≤ (X:ℤ) := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg p), ← Int.natCast_natAbs]
    exact_mod_cast (Nat.mul_le_mul_right p (hg p hmem).le).trans (by
      rw [← sq]; exact hsmall p hmem)
  let f (n : ℤ) := if (p:ℤ) ∣ n then F X (p,n) else 0
  have hf (n : ℤ) : 0 ≤ f n := by
    unfold f
    split
    · exact hF _ _
    exact le_rfl
  have hf' (n : ℤ) (hn : n ∉ Ico (X:ℤ) (B X)) : f n = 0 := by
    unfold f
    split
    · exact hs _ _ hn
    rfl
  rw [hwX, hwX]
  simpa only [f, Int.dvd_add_mul_self, Function.comp_apply, e396_divMove] using
    e396_harm_supported hX f hf hf' _ hbp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.divisorMean_move_le (hp : w.PrimeBand P) (hw : w.harmonic B)
    (F : ℕ → ℕ × ℤ → ℝ) (hF : ∀ X t, 0 ≤ F X t)
    (hs : ∀ (X : ℕ) (t : ℕ × ℤ), t.2 ∉ Ico (X:ℤ) (B X) → F X t = 0) (b : ℤ) :
    ∀ᶠ X in w.base, w.divisorMean P X (F X ∘ e396_divMove b) ≤
      2 * w.divisorMean P X (F X) := by
  filter_upwards [hp.divisorSum_move_le hw F hF hs b] with X he
  have hn : 0 ≤ w.divisorSum P X 1 := by
    rw [← map_zero (w.divisorSum P X)]
    exact w.divisorSum_mono _ _ zero_le_one
  rw [w.divisorMean_apply, w.divisorMean_apply, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn)
  exact he

                                                                   
                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.divisorMean_moment (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hL : 0 < w.E (hp.array hw h)) (x : w.A) (k : ℕ) (hk : k ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℤ, ∀ᶠ X in w.base, w.divisorMean P X
      (fun t => |(w.trim B x).val X (t.2 + b * t.1)|^k) ≤ C := by
  let y := w.trim B x
  let F (X : ℕ) (t : ℕ × ℤ) := |y.val X t.2|^k
  let a : w.A := ⟨fun X n => |y.val X n|^k, by
    have hm : w.moments y.val := y.property
    change w.moments (fun X n => |y.val X n|^k)
    intro r j
    simpa only [pow_mul, abs_pow, abs_abs] using hm (k*r) j⟩
  let A := (w.E (hp.array hw h))⁻¹ * w.E (a * hp.array hw h)
  have ht : Tendsto (fun X => w.divisorMean P X (F X)) w.base (𝓝 A) :=
    hp.divisorMean_limit hw h hL a
  refine ⟨2 * (|A| + 1), by positivity, fun b => ?_⟩
  have hs : ∀ (X : ℕ) (t : ℕ × ℤ), t.2 ∉ Ico (X:ℤ) (B X) → F X t = 0 := by
    intro X t hn
    simp only [F, y, w.trim_apply, ite_eq_right hn, abs_zero, zero_pow hk]
  have hA : A < |A| + 1 := lt_add_of_le_of_pos (le_abs_self _) zero_lt_one
  filter_upwards [hp.divisorMean_move_le hw F (fun _ _ => by unfold F; positivity) hs b,
    ht.eventually (gt_mem_nhds hA)] with X he hl
  exact he.trans (mul_le_mul_of_nonneg_left hl.le (by norm_num))

                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_unitCut (C x : ℝ) : ℝ := if |x| ≤ C then x / C else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_unitCut_le {C : ℝ} (hC : 0 < C) (x : ℝ) : |e396_unitCut C x| ≤ 1 := by
  unfold e396_unitCut
  split
  · rwa [abs_div, abs_of_pos hC, div_le_one hC]
  simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_unitCut_error {Ω : Type*} (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (hm : Monotone E)
    {C : ℝ} (hC : 0 < C) (F : Ω → ℝ) :
    |E F - C * E (e396_unitCut C ∘ F)| ≤ E (F^2) / C := by
  let D := C • (F - C • (e396_unitCut C ∘ F))
  have he (ω : Ω) : |D ω| ≤ (F^2) ω := by
    simp only [D, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, comp_apply, Pi.pow_apply, e396_unitCut]
    split
    · rw [mul_div_cancel₀ _ hC.ne', sub_self, mul_zero, abs_zero]
      exact sq_nonneg _
    · rw [mul_zero, sub_zero, abs_mul, abs_of_pos hC, ← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge ‹_›) (abs_nonneg _)
  have hD : |E D| ≤ E (F^2) := by
    rw [abs_le]
    constructor
    · rw [neg_le, ← map_neg]
      exact hm (show -D ≤ F^2 from fun ω => (neg_le_abs _).trans (he ω))
    exact hm (show D ≤ F^2 from fun ω => (le_abs_self _).trans (he ω))
  rw [le_div_iff₀ hC, mul_comm]
  simpa only [D, map_smul, smul_eq_mul, map_sub, abs_mul, abs_of_pos hC] using hD



                                                                           
                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.divisorMean_move (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hL : 0 < w.E (hp.array hw h)) (F : ℕ → ℕ × ℤ → ℝ)
    {M : ℝ} (hM : 0 < M) (hF : ∀ᶠ X in w.base, w.divisorMean P X (F X ^ 2) ≤ M)
    (b : ℤ) (hb : 0 ≤ b)
    (hFb : ∀ᶠ X in w.base, w.divisorMean P X ((F X ∘ e396_divMove b)^2) ≤ M) :
    Tendsto (fun X => w.divisorMean P X (F X) - w.divisorMean P X (F X ∘ e396_divMove b))
      w.base (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C := M / (ε/4)
  have hc : 0 < C := by unfold C; positivity
  have he : M / C = ε/4 := by unfold C; field_simp
  have ht := hp.divisorMean_move_unit hw h hL (fun X => e396_unitCut C ∘ F X)
    (fun _ _ => e396_unitCut_le hc _) b hb
  filter_upwards [hF, hFb, Metric.tendsto_nhds.mp ht (ε/4/C) (by positivity)]
    with X hX hXb hcut
  rw [Real.dist_eq, sub_zero] at hcut ⊢
  let E := w.divisorMean P X
  have h₀ : |E (F X) - C * E (e396_unitCut C ∘ F X)| ≤ ε/4 :=
    (e396_unitCut_error E (w.divisorMean_mono P X) hc _).trans
      ((div_le_div_of_nonneg_right hX hc.le).trans_eq he)
  have h₁ : |C * E (e396_unitCut C ∘ (F X ∘ e396_divMove b)) -
      E (F X ∘ e396_divMove b)| ≤ ε/4 := by
    rw [abs_sub_comm]
    exact (e396_unitCut_error E (w.divisorMean_mono P X) hc _).trans
      ((div_le_div_of_nonneg_right hXb hc.le).trans_eq he)
  have h₂ : |C * E (e396_unitCut C ∘ F X) -
      C * E (e396_unitCut C ∘ (F X ∘ e396_divMove b))| < ε/4 := by
    rw [← mul_sub, abs_mul, abs_of_pos hc, mul_comm]
    exact (lt_div_iff₀ hc).mp hcut
  refine lt_of_le_of_lt ((abs_sub_le _ (C * E (e396_unitCut C ∘ F X)) _).trans
    (add_le_add h₀ ((abs_sub_le _ (C * E (e396_unitCut C ∘ (F X ∘ e396_divMove b))) _).trans
      (add_le_add h₂.le h₁)))) ?_
  linarith
end

                
section
open Filter Topology Finset Function

variable {w : E396Window} {B : ℕ → ℕ} {P : ℕ → Finset ℕ}

                                                                       
                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.move_count_le (hp : w.PrimeBand P) (hw : w.harmonic B)
    (_h : lowDigitLong id B) (x : w.A) (k : ℕ) (hk : k ≠ 0) (b : ℤ) :
    ∀ᶠ X in w.base, w.divisorSum P X (fun t => |(w.trim B x).val X (t.2 + b * t.1)|^k) ≤
      2 * w.avg X (fun n => |x.val X n|^k * (e396_pcount P X n : ℝ)) := by
  let F (X : ℕ) (t : ℕ × ℤ) := |(w.trim B x).val X t.2|^k
  have hs : ∀ (X : ℕ) (t : ℕ × ℤ), t.2 ∉ Ico (X:ℤ) (B X) → F X t = 0 := by
    intro X t hn
    simp only [F, w.trim_apply, ite_eq_right hn, abs_zero, zero_pow hk]
  filter_upwards [hp.divisorSum_move_le hw F (fun _ _ => by unfold F; positivity) hs b]
    with X he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← w.divisorSum_mul]
  apply w.divisorSum_mono
  intro t
  simp only [F, w.trim_apply]
  split
  · exact le_rfl
  rw [abs_zero, zero_pow hk]
  positivity

                                                                       
                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.move_recip_le (hp : w.PrimeBand P) (hw : w.harmonic B)
    (_h : lowDigitLong id B) (x : w.A) (k : ℕ) (hk : k ≠ 0) (b : ℤ) :
    ∀ᶠ X in w.base, w.avg X (fun n => ∑ p ∈ P X,
      (p:ℝ)⁻¹ * |(w.trim B x).val X (n + b * p)|^k) ≤
        2 * e396_pmass P X * w.avg X (fun n => |x.val X n|^k) := by
  filter_upwards [hw, hp.grow b.natAbs, hp.small 2, w.cofinal (eventually_gt_atTop 0)]
    with X hwX hg hsmall hX
  let f (n : ℤ) := |(w.trim B x).val X n|^k
  have hs (n : ℤ) (hn : n ∉ Ico (X:ℤ) (B X)) : f n = 0 := by
    simp only [f, w.trim_apply, ite_eq_right hn, abs_zero, zero_pow hk]
  have he : w.avg X f = w.avg X (fun n => |x.val X n|^k) := by
    rw [hwX, hwX]
    refine sum_congr rfl fun n hn => ?_
    simp only [f, w.trim_mem B x X n hn]
  let g (p : ℕ) (n : ℤ) := f (n + b*p)
  have he' : (fun n => ∑ p ∈ P X, (p:ℝ)⁻¹ * |(w.trim B x).val X (n+b*p)|^k) =
      ∑ p ∈ P X, (p:ℝ)⁻¹ • g p := by
    funext n
    rw [Finset.sum_apply]
    rfl
  rw [he', map_sum, ← he, e396_pmass, mul_sum, sum_mul]
  apply sum_le_sum
  intro p hmem
  have hbp : |b * (p:ℤ)| ≤ (X:ℤ) := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg p), ← Int.natCast_natAbs]
    exact_mod_cast (Nat.mul_le_mul_right p (hg p hmem).le).trans (by
      rw [← sq]; exact hsmall p hmem)
  rw [map_smul, smul_eq_mul, mul_assoc, mul_left_comm 2, hwX, hwX]
  exact mul_le_mul_of_nonneg_left
    (e396_harm_supported hX f (fun _ => by unfold f; positivity) hs _ hbp) (by positivity)
end

                  
section
open scoped BigOperators
open Finset Filter Topology

noncomputable section

                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Book.rise (a : ℤ) (M : ℕ) :
    e396Book (fun n => a ≤ n) M (Real.log ((M : ℝ)+1)) := by
  let c (n : ℤ) : Fin (M+1) := ⟨min M (a-n).toNat, by omega⟩
  refine e396Book.mk c (by rw [Fintype.card_fin]; push_cast; exact le_rfl) ?_
  intro n m he i
  have hc := congrArg Fin.val he
  dsimp only [c] at hc
  obtain ⟨hl,hu⟩ := mem_Ico.mp i.property
  apply propext
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Sparse.rise {u : Filter ℕ} {H : ℕ → ℕ} (ht : Tendsto H u atTop) (a : ℕ → ℤ) :
    e396Sparse u H (fun X n => a X ≤ n) := by
  have hr : Tendsto (fun n : ℕ => Real.log ((n : ℝ)+1) / n) atTop (𝓝 0) := by
    have hu : Tendsto (fun n : ℕ => Real.log (n : ℝ) / n + 1 / (n : ℝ)) atTop (𝓝 0) := by
      simpa only [add_zero] using e396_log_seg_rate.add
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · exact Eventually.of_forall fun n => div_nonneg
        (Real.log_nonneg (by simp)) (by positivity)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hh := Real.log_le_log (by positivity : 0 < (n : ℝ)+1)
      (by linarith : (n : ℝ)+1 ≤ n*2)
    rw [Real.log_mul (by positivity) (by positivity)] at hh
    linarith only [hh, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)]
  intro ε hp
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hr.eventually (gt_mem_nhds hp))
  filter_upwards [ht.eventually (eventually_ge_atTop K),
    ht.eventually (eventually_gt_atTop 0)] with X hX hp' M hM
  have := hp'.trans_le hM
  exact (e396Book.rise (a X) M).mono
    ((div_le_iff₀ (by positivity)).mp (hK M (hX.trans hM)).le)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Predict.trim {w : E396Window} {x : w.A} {Δ : Type*}
    {D : ℕ → ℤ → Δ} {H : ℕ → ℕ} (hx : e396Predict w.base H D x.val)
    (ht : Tendsto H w.base atTop) (B : ℕ → ℕ) :
    e396Predict w.base H D (w.trim B x).val := by
  classical
  let g : Prop → Prop → ℝ := fun a b => if a ∧ ¬b then 1 else 0
  have ha := (e396Sparse.rise ht (fun X => (X : ℤ))).zip
    (e396Sparse.rise ht (fun X => (B X : ℤ))) g
  have he : (w.trim B x).val = (fun (X : ℕ) (n : ℤ) =>
      g (X ≤ n) (B X ≤ n) * x.val X n) := by
    funext X n
    simp only [w.trim_apply,mem_Ico,g,not_le,ite_mul,one_mul,zero_mul]
  rw [he]
  exact (e396Predict.of_sparse ha).zip hx (·*·)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.bounded.trim {w : E396Window} {x : w.A}
    (hx : w.bounded x) (B : ℕ → ℕ) : w.bounded (w.trim B x) := by
  obtain ⟨C,hC⟩ := hx
  refine ⟨C,fun X n => ?_⟩
  rw [w.trim_apply]
  split
  · exact hC X n
  exact (abs_zero.le.trans ((abs_nonneg _).trans (hC X n)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.trim_sub (w : E396Window) (B : ℕ → ℕ) (x y : w.A) :
    w.trim B (x-y) = w.trim B x - w.trim B y := by
  unfold E396Window.trim
  exact mul_sub _ _ _

end
end

                    
section
open Filter Topology Finset Function

variable {w : E396Window} {B : ℕ → ℕ} {P : ℕ → Finset ℕ}

                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.divPair (w : E396Window) (x z : w.A) (X : ℕ) (t : ℕ × ℤ) : ℝ :=
  x.val X t.2 * z.val X (t.2 / t.1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.divisorMean_congr (w : E396Window) {P : ℕ → Finset ℕ} {X : ℕ}
    {F G : ℕ × ℤ → ℝ} (h : ∀ p ∈ P X, ∀ n : ℤ, F (p,n) = G (p,n)) :
    w.divisorMean P X F = w.divisorMean P X G := by
  rw [w.divisorMean_apply, w.divisorMean_apply, w.divisorSum_apply P X F, w.divisorSum_apply P X G]
  congr 2
  funext n
  apply sum_congr rfl
  intro p hp
  rw [h p hp]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.divPair_move (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hL : 0 < w.E (hp.array hw h)) (x z : w.A)
    (hz : ∀ X n, |z.val X n| ≤ 1) (b : ℤ) (hb : 0 ≤ b) :
    Tendsto (fun X => w.divisorMean P X (w.divPair (w.trim B x) z X) -
      w.divisorMean P X (w.divPair (w.trim B x) z X ∘ e396_divMove b)) w.base (𝓝 0) := by
  obtain ⟨M,hM,he⟩ := hp.divisorMean_moment hw h hL x 2 (by decide)
  have hc : ∀ c : ℤ, ∀ᶠ X in w.base,
      w.divisorMean P X ((w.divPair (w.trim B x) z X ∘ e396_divMove c)^2) ≤ M := by
    intro c
    filter_upwards [he c] with X hm
    refine le_trans (w.divisorMean_mono P X ?_) hm
    intro t
    rw [Pi.pow_apply, ← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    simp only [comp_apply, E396Window.divPair, e396_divMove, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hz _ _)
  apply hp.divisorMean_move hw h hL _ hM _ b hb (hc b)
  have h₀ : e396_divMove 0 = id := by
    ext t <;> simp [e396_divMove]
  simpa only [h₀, comp_id] using hc 0

                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_prod_le_sum_abs {δ : Type*} [Fintype δ] [Nonempty δ] (f : δ → ℝ) :
    ∏ j, f j ≤ ∑ j, |f j| ^ Fintype.card δ := by
  obtain ⟨m, hm, hmax⟩ := exists_max_image univ (fun j => |f j|) univ_nonempty
  refine (le_abs_self _).trans ?_
  rw [Finset.abs_prod]
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) hmax).trans ?_
  rw [prod_const, card_univ]
  exact single_le_sum (f := fun j => |f j| ^ Fintype.card δ) (fun _ _ => by positivity) hm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.divisorMean_prod_le (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hL : 0 < w.E (hp.array hw h)) (x : w.A)
    (δ : Type*) [Fintype δ] [Nonempty δ] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : δ → ℤ, ∀ᶠ X in w.base, w.divisorMean P X
      (fun t => ∏ T, (w.trim B x).val X (t.2 + v T * t.1)) ≤ M := by
  obtain ⟨C,hC,he⟩ := hp.divisorMean_moment hw h hL x (Fintype.card δ) Fintype.card_ne_zero
  refine ⟨Fintype.card δ * C, by positivity, fun v => ?_⟩
  filter_upwards [Filter.eventually_all.mpr (fun T => he (v T))] with X hm
  let f (T : δ) (t : ℕ × ℤ) := (w.trim B x).val X (t.2 + v T * t.1)
  let g (T : δ) (t : ℕ × ℤ) := |f T t|^Fintype.card δ
  calc
    _ ≤ w.divisorMean P X (∑ T, g T) := by
      apply w.divisorMean_mono
      intro t
      rw [Finset.sum_apply]
      exact e396_prod_le_sum_abs (fun T => f T t)
    _ ≤ ∑ _T : δ, C := by
      rw [map_sum]
      exact sum_le_sum (fun T _ => hm T)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]



                                                                     
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.divPair_word (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hL : 0 < w.E (hp.array hw h)) (d : ℕ) [Nontrivial (Fin d)]
    (R : (ℕ → ℕ) → Prop) (hR : ∀ L, R L → Tendsto L w.base atTop)
    (x : w.A) (hd : ∀ v : Finset (Fin d) → ℤ, Injective v →
      Tendsto (fun X => w.avg X (fun n => ∑ p ∈ P X,
        if (p:ℤ) ∣ n then ∏ T, (w.trim B x).val X (n+v T*(p:ℤ)) else 0)) w.base (𝓝 0))
    {κ : Type} [Fintype κ] (z : κ → w.A) (hz : ∀ j, w.Dual d R (z j)) :
    Tendsto (fun X => w.divisorMean P X (w.divPair (w.trim B x) (∏ j, z j) X)) w.base (𝓝 0) := by
  unfold E396Window.Dual at hz
  choose s L g hL' hg he using hz
  obtain ⟨M,hM,hm⟩ := hp.divisorMean_prod_le hw h hL x (Finset (Fin d))
  refine e396_distinct_correlation_tendsto w.base (w.divisorMean P)
    (Eventually.of_forall (w.divisorMean_mono P)) (hp.divisorMean_norm hw h hL)
    s (fun X j => L j X) (fun j => hR _ (hL' j))
    (fun X t b => (w.trim B x).val X (t.2 + b * t.1))
    (fun X t j T a => g j X T (t.2 / t.1 + a))
    (Eventually.of_forall fun X t j T _ a => hg j X T _) M hM ?_ ?_ _ ?_
  · intro H _
    exact e396_eventually_shifts _ hm _
  · intro H _ η hη
    apply e396_eventually_shifts
    intro v
    by_cases hv : Injective v
    · have ht := hp.divisorMean_zero hw h hL
        (fun X t => ∏ T, (w.trim B x).val X (t.2 + v T * t.1)) (hd v hv)
      exact (ht.eventually (gt_mem_nhds hη)).mono fun _ hc _ => hc.le
    exact Eventually.of_forall fun _ h' => (hv h').elim
  · intro b hb
    have hu : ∀ X n, |(∏ j, z j).val X n| ≤ 1 := by
      intro X n
      rw [w.eval_prod, Finset.abs_prod]
      apply prod_le_one₀ (fun _ _ => abs_nonneg _)
      intro j _
      rw [he]
      exact e396_dual_le_one _ _ _ (hg j X) _
    refine (hp.divPair_move hw h hL x (∏ j, z j) hu b hb).congr' ?_
    filter_upwards [hp.grow 0] with X hpX
    congr 1
    apply w.divisorMean_congr
    intro p hp' n
    have hp₀ : (p:ℤ) ≠ 0 := by exact_mod_cast (hpX p hp').ne'
    simp only [comp_apply, e396_divMove, E396Window.divPair, Int.add_mul_ediv_right _ _ hp₀,
      w.eval_prod, he, e396_interval_dual, add_assoc]
end

                     
section
open scoped BigOperators
open Finset Filter Topology

noncomputable section

variable {ι Ω : Type*}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_prod_perturb_aux (x y : ι → ℝ) (s : Finset ι) {c : ℝ} (hc : 0 < c)
    (hu : c ≤ 1) :
    |(∏ i ∈ s, x i) - ∏ i ∈ s, y i| ≤
      c * ∏ i ∈ s, (|x i| + |x i - y i| / c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc.le
  | @insert a s ha ih =>
    let F (i : ι) := |x i| + |x i - y i| / c
    let X := ∏ i ∈ s, x i
    let Y := ∏ i ∈ s, y i
    have hh : |Y| ≤ ∏ i ∈ s, F i := by
      unfold Y
      rw [abs_prod]
      apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro i _
      have ht := abs_sub (x i) (x i - y i)
      rw [sub_sub_cancel] at ht
      exact ht.trans (add_le_add le_rfl (le_div_iff₀ hc |>.mpr
        (mul_le_of_le_one_right (abs_nonneg _) hu)))
    rw [prod_insert ha,prod_insert ha,prod_insert ha]
    change |x a * X - y a * Y| ≤ c * (F a * ∏ i ∈ s, F i)
    rw [show x a * X - y a * Y = x a * (X-Y) + (x a-y a)*Y by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left ih (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hh (abs_nonneg _))).trans_eq ?_
    unfold F
    field_simp

variable [Fintype ι] [Nonempty ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_prod_perturb (x y : ι → ℝ) {c : ℝ} (hc : 0 < c) (hu : c ≤ 1) :
    |(∏ i, x i) - ∏ i, y i| ≤
      c * 2^(Fintype.card ι - 1) *
        ((∑ i, |x i|^Fintype.card ι) +
          (c^Fintype.card ι)⁻¹ * ∑ i, |x i - y i|^Fintype.card ι) := by
  refine (e396_prod_perturb_aux x y univ hc hu).trans ?_
  rw [mul_assoc c, Finset.mul_sum, ← sum_add_distrib, Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hc.le
  refine (e396_prod_le_sum_abs _).trans (sum_le_sum ?_)
  intro i _
  rw [abs_of_nonneg (by positivity : 0 ≤ |x i| + |x i - y i| / c), ← div_eq_inv_mul, ← div_pow]
  exact add_pow_le (abs_nonneg _) (by positivity) _

                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mean_perturb (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (hm : Monotone E)
    (x y : ι → Ω → ℝ) {c A D : ℝ} (hc : 0 < c) (hu : c ≤ 1)
    (hx : ∀ i, E (fun t => |x i t|^Fintype.card ι) ≤ A)
    (hd : ∀ i, E (fun t => |x i t - y i t|^Fintype.card ι) ≤ D) :
    |E (fun t => ∏ i, x i t) - E (fun t => ∏ i, y i t)| ≤
      c * 2^(Fintype.card ι - 1) *
        (Fintype.card ι * A + (c^Fintype.card ι)⁻¹ * (Fintype.card ι * D)) := by
  let f (i : ι) := fun t => |x i t|^Fintype.card ι
  let g (i : ι) := fun t => |x i t - y i t|^Fintype.card ι
  rw [← map_sub]
  refine (e396_linear_abs E hm _).trans ?_
  refine le_trans (b := E ((c * 2^(Fintype.card ι - 1)) •
    ((∑ i, f i) + (c^Fintype.card ι)⁻¹ • (∑ i, g i)))) (hm ?_) ?_
  · intro t
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,Finset.sum_apply]
    exact e396_prod_perturb (fun i => x i t) (fun i => y i t) hc hu
  rw [map_smul,map_add,map_smul,map_sum,map_sum,smul_eq_mul,smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add
  · exact (sum_le_sum (fun i _ => hx i)).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul])
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (sum_le_sum (fun i _ => hd i)).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul])

end
end

                  
section
open scoped BigOperators
open Finset Filter Topology

noncomputable section

                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.recipSum (w : E396Window) (P : ℕ → Finset ℕ) (X : ℕ) :
    (ℕ × ℤ → ℝ) →ₗ[ℝ] ℝ where
  toFun F := w.avg X (fun n => ∑ p ∈ P X, (p:ℝ)⁻¹ * F (p,n))
  map_add' F G := by
    rw [← map_add]
    congr 1
    funext n
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c F := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    funext n
    simp only [Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm c]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.recipSum_mono (w : E396Window) (P : ℕ → Finset ℕ) (X : ℕ) :
    Monotone (w.recipSum P X) := by
  intro F G h
  apply w.mono
  intro n
  exact sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (h _) (by positivity))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.recipSum_eq (w : E396Window) (P : ℕ → Finset ℕ) (X : ℕ)
    (F : ℕ × ℤ → ℝ) :
    w.recipSum P X F = ∑ p ∈ P X, (p:ℝ)⁻¹ * w.avg X (fun n => F (p,n)) := by
  change w.avg X (fun n => ∑ p ∈ P X, (p:ℝ)⁻¹ * F (p,n)) = _
  have he : (fun n => ∑ p ∈ P X, (p:ℝ)⁻¹ * F (p,n)) =
      ∑ p ∈ P X, (p:ℝ)⁻¹ • (fun n => F (p,n)) := by
    funext n
    rw [Finset.sum_apply]
    rfl
  rw [he,map_sum]
  exact sum_congr rfl fun _ _ => map_smul _ _ _

variable {w : E396Window} {P : ℕ → Finset ℕ} {B : ℕ → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.mul_moment_small (w : E396Window) (X : ℕ)
    (a b : ℤ → ℝ) {t : ℝ} (ht : 0 < t)
    (ha : w.avg X (fun n => a n ^ 2) ≤ t^2) :
    2 * w.avg X (fun n => a n * b n) ≤ (1 + w.avg X (fun n => b n ^ 2)) * t := by
  have hh : (2*t) • (fun n => a n * b n) ≤
      (fun n => a n^2) + t^2 • (fun n => b n^2) := by
    intro n
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    nlinarith only [Erdos389Aux.rootSqNonnegative (a n - t * b n)]
  have he := w.mono X hh
  rw [map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul] at he
  apply le_of_mul_le_mul_left _ ht
  linarith only [he,ha]

                                                                        
                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.move_small (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : w.A) (k : ℕ), k ≠ 0 → ∀ t : ℝ, 0 < t →
      (∀ᶠ X in w.base, w.avg X (fun n => |y.val X n|^(k*2)) ≤ t^2) →
      ∀ b : ℤ, ∀ᶠ X in w.base,
        w.divisorSum P X (fun z => |(w.trim B y).val X (z.2+b*z.1)|^k) ≤ C*t ∧
        w.recipSum P X (fun z => |(w.trim B y).val X (z.2+b*z.1)|^k) ≤ C*t := by
  obtain ⟨A,hA⟩ := hp.mass
  obtain ⟨D,hD⟩ := hp.moments hw h 2 0
  let C := 1 + |D| + 2 * |A|
  refine ⟨C,by unfold C; positivity,fun y k hk t ht hy b => ?_⟩
  filter_upwards [hA,hD,hy,hp.move_count_le hw h y k hk b,hp.move_recip_le hw h y k hk b]
    with X ha hd he hu hv
  let a := fun n => |y.val X n|^k
  let f := fun n => (e396_pcount P X n : ℝ)
  have he' : w.avg X (fun n => a n^2) ≤ t^2 := by
    simpa only [a,pow_mul] using he
  have hd' : w.avg X (fun n => f n^2) ≤ D := by
    simpa only [f,add_zero,sq_abs] using hd
  constructor
  · refine (hu.trans (w.mul_moment_small X a f ht he')).trans ?_
    apply mul_le_mul_of_nonneg_right _ ht.le
    unfold C
    linarith only [hd',le_abs_self D,abs_nonneg A]
  · have hh := w.mul_moment_small X a (fun _ => 1) ht he'
    simp only [mul_one,one_pow,w.const_avg] at hh
    have hh' : w.avg X a ≤ t := by linarith only [hh]
    have hm : 0 ≤ e396_pmass P X := sum_nonneg fun _ _ => by positivity
    refine (hv.trans (mul_le_mul_of_nonneg_left hh'
      (by positivity : 0 ≤ 2 * e396_pmass P X))).trans ?_
    apply mul_le_mul_of_nonneg_right _ ht.le
    change e396_pmass P X ≤ A at ha
    unfold C
    linarith only [ha,le_abs_self A,abs_nonneg D]

end
end

                  
section
                           
open Finset Filter Topology
noncomputable section

variable {Q P : Finset ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem e389Pow_step' (R : ℕ) (h : 4 ≤ R) : 3 * (1 + (R : ℝ)) ≤ 2 ^ R := by
  induction R, h using Nat.le_induction with
  | base => norm_num
  | succ R h ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℝ) R]

                                                                      
                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E389Budget.of_scale {N H R A X D : ℕ} {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ (X:ℝ)⁻¹)
    (hr : 4 ≤ R) (hH : H ≤ R) (hA : Real.log A ≤ R)
    (hN : N ≤ 2 ^ R) (hQ : Q.card * H + 1 ≤ 2 ^ D)
    (hHits : 16 * ((H : ℝ) * ∑ q ∈ Q, (1 : ℝ) / q) ≤ R)
    (hCost : 2 ^ ((D+4)*R) ≤ X) :
    E389Budget N H R A Q u := by
  have ht := e389Pow_step' R hr
  have hr' : 4 ≤ (R : ℝ) := by exact_mod_cast hr
  have hH' : (H : ℝ) ≤ R := by exact_mod_cast hH
  have hR : (R : ℝ) + 1 ≤ 2 ^ R := by linarith
  have hN' : (N : ℝ) ≤ 2 ^ R := by exact_mod_cast hN
  have hQ' : (Q.card * H + 1 : ℝ) ≤ 2 ^ D := by exact_mod_cast hQ
  have hX : 0 < X := lt_of_lt_of_le (by positivity) hCost
  have hc : (2 : ℝ) ^ ((D+4)*R) ≤ X := by exact_mod_cast hCost
  have huX : u * 2 ^ ((D+4)*R) ≤ 1 :=
    (mul_le_mul hu' hc (by positivity) (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
  constructor
  · have hl : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg R)]
  · calc
      _ ≤ (2 : ℝ)^R * 2^R * (2^D)^R * u * 4^R := by gcongr
      _ = u * 2 ^ ((D+4)*R) := by
        rw [show (4 : ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_mul]
        rw [show (D+4)*R = R+R+(D*R)+(2*R) by ring]
        simp only [pow_add]
        ring
      _ ≤ _ := huX
  · have hlog : Real.log N ≤ R := by
      by_cases hn : N = 0
      · simp [hn]
      refine (Real.log_le_iff_le_exp (by positivity)).mpr (hN'.trans ?_)
      have h : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      exact (pow_le_pow_left₀ (by norm_num) h R).trans (by rw [← Real.exp_nat_mul, mul_one])
    linarith
  · have hbnd : (1 : ℝ) + H * Real.log A ≤ (2 ^ R)^2 := by
      have hh := pow_le_pow_left₀ (by positivity) hR 2
      have hm := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg H)
      have hrm := mul_le_mul_of_nonneg_right hH' (Nat.cast_nonneg R)
      nlinarith
    have hmul : 2 * (H : ℝ) ≤ 2 ^ R := by linarith
    calc
      _ ≤ ((2 : ℝ)^R)^2 * (2^R * u) := by gcongr
      _ = u * 2^(R*2+R) := by rw [pow_add, pow_mul]; ring
      _ ≤ u * 2 ^ ((D+4)*R) := by
        have h : R*2+R ≤ (D+4)*R := by nlinarith
        gcongr
        norm_num
      _ ≤ _ := huX


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Dyadic_hits (w : ℕ) :
    (∑ q ∈ range (2 ^ w), (1 : ℝ) / q) ≤ w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [pow_succ, Nat.mul_two, sum_range_add, Nat.cast_succ]
    refine add_le_add ih ?_
    have h : 0 < (2 : ℝ) ^ w := by positivity
    calc
      _ ≤ ∑ _ ∈ range (2 ^ w), (1 : ℝ) / (2 ^ w) := by
        refine sum_le_sum (fun q _ => one_div_le_one_div_of_le h ?_)
        push_cast
        exact le_add_of_nonneg_right (by positivity)
      _ = 1 := by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; field_simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Full_mod {H : ℕ} (hP : ∀ p ∈ P, p < H) (hH : 0 < H) :
    (∏ p ∈ P, p) ≤ H^H := by
  have hc : P.card ≤ H :=
    (card_le_card (show P ⊆ range H from fun p hp => mem_range.mpr (hP p hp))).trans_eq
      (card_range _)
  calc
    _ ≤ ∏ _ ∈ P, H := Finset.prod_le_prod (fun p hp => (hP p hp).le)
    _ = H^P.card := by rw [prod_const]
    _ ≤ _ := Nat.pow_le_pow_right hH hc

                                                                           
                                                               
                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E389Budget.polylog {H A w X b : ℕ} {u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ (X:ℝ)⁻¹) (hH : 0 < H) (hw : H ≤ 2 ^ w)
    (hP : ∀ p ∈ P, p < H) (hb : b ≤ H^H) (hq : ∀ q ∈ Q, q < 2 ^ w)
    (ha : Real.log A ≤ H) (hc : 2 ^ (80 * H * (w+1)^2) ≤ X) :
    E389Budget ((∏ p ∈ P, p)*b) H (16 * H * (w+1)) A Q u := by
  have hQ : Q ⊆ range (2 ^ w) := fun q h => mem_range.mpr (hq q h)
  have hcQ := (card_le_card hQ).trans_eq (card_range _)
  have hsum : (∑ q ∈ Q, (1 : ℝ) / q) ≤ w :=
    (sum_le_sum_of_subset_of_nonneg hQ (fun _ _ _ => by positivity)).trans (e389Dyadic_hits w)
  have hHR : H ≤ 16 * H * (w+1) := by nlinarith
  refine E389Budget.of_scale (D := w+w+1) hu hu' (by nlinarith) hHR
    (ha.trans (by exact_mod_cast hHR)) ?_ ?_ ?_ ?_
  · calc
      _ ≤ H ^ H * H ^ H := Nat.mul_le_mul (e389Full_mod hP hH) hb
      _ ≤ (2 ^ w)^H * (2 ^ w)^H := by gcongr
      _ = 2 ^ (w * H + w * H) := by rw [pow_add,pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
  · calc
      _ ≤ 2^w * 2^w + 1 := Nat.add_le_add_right (Nat.mul_le_mul hcQ hw) 1
      _ = 2^(w+w) + 1 := by rw [pow_add]
      _ ≤ _ := by
        rw [pow_succ, Nat.mul_two]
        exact Nat.add_le_add_left (Nat.succ_le_of_lt (by positivity)) _
  · push_cast
    have hh := Nat.cast_nonneg (α:=ℝ) H
    nlinarith [mul_le_mul_of_nonneg_left hsum hh]
  · suffices (w+w+1+4) * (16 * H * (w+1)) ≤ 80 * H * (w+1)^2 from
      (Nat.pow_le_pow_right (by decide) this).trans hc
    calc
      _ ≤ (5 * (w+1)) * (16 * H * (w+1)) := by gcongr; omega
      _ = _ := by ring


                      
end
end

                     
section
open Finset Filter Topology

noncomputable section

variable {Δ Λ : Type*} {K M : ℕ} {C : ℝ} {x : ℤ → Δ}

                                                                      
                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Book.cond (hx : e396Book x M C) (w : E389Law (Fin K))
    (n : ℕ) (u : ℤ) (S : Setoid (Fin K)) :
    e389Cond w (e389At K n (e389Word (fun i : ℕ => x (i+u)) M)) S ≤ C := by
  obtain ⟨k,hk,hC,c,hc⟩ := hx.shift u
  have : NeZero k := ⟨hk.ne'⟩
  refine (e389Cond_code w (fun i => c (e389Number n i)) _ S ?_).trans ?_
  · intro i j he _
    apply e389Word_eq.mpr
    intro t ht
    simpa only [Nat.cast_add] using hc _ _ he ⟨(t:ℤ),by simp [ht]⟩
  · simpa only [Fintype.card_fin] using hC

                                                                    
                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Book.cond_finite (hx : e396Book x M C) (hM : 0 < M) (u : ℤ) :
    ∃ k : ℕ, 0 < k ∧ Real.log (k : ℝ) ≤ C ∧ ∃ a : ℕ → Fin k,
      (∀ i j, a i = a j ↔ x (i+u) = x (j+u)) ∧
      ∀ (K : ℕ) (w : E389Law (Fin K)) (n : ℕ) (S : Setoid (Fin K)),
        e389Cond w (e389At K n (e389Word a M)) S ≤ C := by
  obtain ⟨k,hk,hC,c,a,ha,hc⟩ := hx.nat hM u
  have : NeZero k := ⟨hk.ne'⟩
  refine ⟨k,hk,hC,a,ha,fun K w n S => ?_⟩
  refine (e389Cond_code w (fun i => c (e389Number n i)) _ S ?_).trans ?_
  · intro i j he _
    exact e389Word_eq.mpr (hc _ _ he)
  · simpa only [Fintype.card_fin] using hC

                                                                     
                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Book.prime (W : E389Window K)
    (n j L h b R : ℕ) (u : ℤ) (g : ℕ → Λ)
    (P Q : Finset ℕ) (A : ℕ → ℕ → ℝ)
    (hh : 0 < h) (hx : e396Book x (h * 2 ^ j) C)
    (hb : 0 < b) (hp : ∀ p ∈ P, Nat.Prime p ∧ p.Coprime b)
    (hj : ∀ i ∈ P, j ≤ Nat.log 2 i ∧ Nat.log 2 i < j + L)
    (hq : ∀ q ∈ Q, Nat.Prime q ∧ h * 2 ^ (j+L) ≤ q ∧ b.Coprime q)
    (hdisj : Disjoint P Q)
    (hg : ∀ i k, i ≡ k [MOD b] → (∀ q ∈ Q, q ∣ i ↔ q ∣ k) → g i = g k)
    (hobs : ∀ p ∈ P, ∀ i k,
      (∀ t : ℕ, t < h * 2 ^ Nat.log 2 p → x (((i+t:ℕ):ℤ)+u) = x (((k+t:ℕ):ℤ)+u)) →
      (∀ t : ℕ, t < h * 2 ^ Nat.log 2 p → g (i+t) = g (k+t)) →
      ∀ a < 2 ^ Nat.log 2 p, A p (i+a) = A p (k+a))
    (hA : ∀ p, ∀ i, |A p i| ≤ 1)
    (hcost : ∀ k : ℕ, 0 < k → Real.log (k : ℝ) ≤ C →
      E389Budget ((∏ p ∈ P, p) * b) (h * 2 ^ (j+L)) R k Q (W.wt 0)) :
    let mass := ∑ p ∈ P, (p : ℝ)⁻¹
    let ε := 2 * (((2 ^ (j+L) : ℕ) : ℝ) ^ 2) * W.wt 0
    (∑ p ∈ P, (p : ℝ)⁻¹ * |e389Discrepancy W n p (A p)|) ^ 2 ≤
      2 * (mass * ε) ^ 2 + 144 * mass * ((C + 6) / ((2 ^ j : ℕ) : ℝ)) := by
  obtain ⟨k,hk,hC,a,ha,hc⟩ := hx.cond_finite (by positivity) u
  have : NeZero k := ⟨hk.ne'⟩
  have hobs' : ∀ p ∈ P, ∀ i l,
      e389Word a (h * 2 ^ Nat.log 2 p) i = e389Word a (h * 2 ^ Nat.log 2 p) l →
      e389Word g (h * 2 ^ Nat.log 2 p) i = e389Word g (h * 2 ^ Nat.log 2 p) l →
      ∀ t < 2 ^ Nat.log 2 p, A p (i+t) = A p (l+t) := by
    intro p hp' i l he he'
    exact hobs p hp' i l (fun t ht => (ha _ _).mp (e389Word_eq.mp he t ht))
      (e389Word_eq.mp he')
  have hd := e389Prime_clean W n j L h b R a g P Q A hb hp hj hq hdisj hg hobs' hA
    (by rw [Fintype.card_fin]; exact hcost k hk hC)
  refine hd.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  exact div_le_div_of_nonneg_right (add_le_add (hc _ _ _ _) le_rfl) (by positivity)

end
end

                    
section
                                                            
open Finset Filter Topology
noncomputable section

variable {Γ ι : Type*} {K n B X H j L w : ℕ} {P Q : Finset ℕ}
    {x : ℤ → Γ} {f : ℤ → ℝ} {a : ι → ℤ} {C : ℝ} {A : ℕ → ℤ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389Observed (Q : Finset ℕ) (n : ℕ) : ℕ → Prop :=
  fun q => q ∈ Q ∧ q ∣ n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Observed_eq {i k : ℕ} :
    e389Observed Q i = e389Observed Q k ↔ ∀ q ∈ Q, q ∣ i ↔ q ∣ k := by
  constructor
  · intro h q hq
    simpa [e389Observed,hq] using iff_of_eq (congrFun h q)
  · intro h
    funext q
    apply propext
    by_cases hq : q ∈ Q
    · simp [e389Observed,hq,h q hq]
    · simp [e389Observed,hq]

                                                                
                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Observed_split (Q : Finset ℕ) (H : ℕ) (i k : ℕ)
    (hi : i ≡ k [MOD ∏ q ∈ Q.filter (· < H), q])
    (hk : ∀ q ∈ Q.filter (H ≤ ·), q ∣ i ↔ q ∣ k) :
    e389Observed Q i = e389Observed Q k := by
  apply e389Observed_eq.mpr
  intro q hq
  rcases lt_or_ge q H with h|h
  · exact hi.dvd_iff (dvd_prod_of_mem _ (mem_filter.mpr ⟨hq,h⟩))
  · exact hk _ (mem_filter.mpr ⟨hq,h⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Observed_slot {a : ℤ} {p i : ℕ} (ha : |a| ≤ B)
    (hi : i < 2 ^ Nat.log 2 p) :
    ∃ t < (4 * B + 1) * 2 ^ Nat.log 2 p,
      (t : ℤ) = i + ((B : ℤ) + a) * p := by
  let d := 2 ^ Nat.log 2 p
  have hp : p ≤ 2*d := by
    unfold d
    rw [← pow_succ']
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
  rw [abs_le] at ha
  have ha₁ : 0 ≤ (B : ℤ) + a := by omega
  have ha₂ : (B : ℤ) + a ≤ 2*B := by omega
  let t := (i:ℤ) + ((B : ℤ) + a) * p
  have ht : 0 ≤ t := add_nonneg (by positivity) (mul_nonneg ha₁ (by positivity))
  have ht' : t < (4 * (B:ℤ) + 1) * d := by
    have hc := mul_le_mul ha₂ (show (p:ℤ) ≤ 2*d by exact_mod_cast hp)
      (by positivity) (by positivity)
    have hi' : (i:ℤ) < d := by exact_mod_cast hi
    unfold t
    linarith
  refine ⟨t.toNat,?_,Int.toNat_of_nonneg ht⟩
  have ht'' : (t.toNat:ℤ) < (4 * (B:ℤ) + 1) * d := by rwa [Int.toNat_of_nonneg ht]
  exact_mod_cast ht''

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Observed_pattern (ha : ∀ r, |a r| ≤ B)
    (hf : ∀ i k : ℕ, x i = x k → (∀ q ∈ Q, q ∣ i ↔ q ∣ k) → f i = f k)
    (hA : ∀ p : ℕ, ∀ i k : ℤ, (∀ r, f (i + a r * p) = f (k + a r * p)) → A p i = A p k)
    (p i k : ℕ)
    (hx : ∀ t < (4 * B + 1) * 2 ^ Nat.log 2 p, x (((i+t:ℕ):ℤ)+0) = x (((k+t:ℕ):ℤ)+0))
    (hg : ∀ t < (4 * B + 1) * 2 ^ Nat.log 2 p, e389Observed Q (i+t) = e389Observed Q (k+t))
    (d : ℕ) (hd : d < 2 ^ Nat.log 2 p) :
    A p ((i + d + B * p:ℕ) : ℤ) = A p ((k + d + B * p:ℕ) : ℤ) := by
  apply hA
  intro r
  obtain ⟨t,ht,he⟩ := e389Observed_slot (ha r) hd
  have hh := hf (i+t) (k+t) (by simpa only [add_zero] using hx t ht) (e389Observed_eq.mp (hg t ht))
  push_cast at hh ⊢
  rw [he] at hh
  convert hh using 2 <;> ring


                                                                           
                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Observed_estimate (W : E389Window K) (n : ℕ)
    (hu : W.wt 0 ≤ (X:ℝ)⁻¹) (ha : ∀ r, |a r| ≤ B)
    (hx : e396Book x ((4*B+1)*2^j) C)
    (hf : ∀ i k : ℕ, x i = x k → (∀ q ∈ Q, q ∣ i ↔ q ∣ k) → f i = f k)
    (hA : ∀ p : ℕ, ∀ i k : ℤ, (∀ r, f (i + a r * p) = f (k + a r * p)) → A p i = A p k)
    (hAb : ∀ p i, |A p i| ≤ 1) (hp : ∀ p ∈ P, Nat.Prime p)
    (hj : ∀ p ∈ P, j ≤ Nat.log 2 p ∧ Nat.log 2 p < j + L)
    (hq : ∀ q ∈ Q, Nat.Prime q ∧ q < 2 ^ w) (hd : Disjoint P Q)
    (hwidth : (4*B+1)*2^(j+L) ≤ 2^w) (hC : C ≤ (((4*B+1)*2^(j+L) : ℕ):ℝ))
    (hcost : 2 ^ (80 * ((4*B+1)*2^(j+L)) * (w+1)^2) ≤ X) :
    let mass := e396_mass P
    let ε := 2 * (((2 ^ (j+L) : ℕ) : ℝ) ^ 2) * W.wt 0
    (e396_weighted P (fun p => |e389Discrepancy W n p
      (fun i => A p ((i+B*p : ℕ) : ℤ))|)) ^ 2 ≤
        2 * (mass * ε) ^ 2 + 144 * mass * ((C + 6) / ((2 ^ j : ℕ) : ℝ)) := by
  let H := (4*B+1)*2^(j+L)
  let S := Q.filter (· < H)
  let T := Q.filter (H ≤ ·)
  let b := ∏ q ∈ S, q
  let R := 16 * H * (w+1)
  have hH : 0 < H := by unfold H; positivity
  have hb : 0 < b := prod_pos fun q h => (hq q (mem_filter.mp h).1).1.pos
  have hp' : ∀ p ∈ P, Nat.Prime p ∧ p.Coprime b := by
    intro p h
    refine ⟨hp _ h,Nat.coprime_prod_right_iff.mpr ?_⟩
    intro q hq'
    have hq'' := (mem_filter.mp hq').1
    exact (Nat.coprime_primes (hp _ h) (hq _ hq'').1).mpr
      (fun he => disjoint_left.mp hd h (he.symm ▸ hq''))
  have hq' : ∀ q ∈ T, Nat.Prime q ∧ H ≤ q ∧ b.Coprime q := by
    intro q h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    refine ⟨(hq _ h).1, h', Nat.coprime_prod_left_iff.mpr ?_⟩
    intro r hr
    obtain ⟨hr,hr'⟩ := mem_filter.mp hr
    exact (Nat.coprime_primes (hq _ hr).1 (hq _ h).1).mpr (ne_of_lt (hr'.trans_le h'))
  have hd' : Disjoint P T := hd.mono_right (filter_subset _ _)
  have hP : ∀ p ∈ P, p < H := by
    intro p h
    have hh : p < 2^(j+L) := Nat.lt_pow_of_log_lt (by decide) (hj p h).2
    exact hh.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  have hbud : ∀ k : ℕ, 0 < k → Real.log k ≤ C →
      E389Budget ((∏ p ∈ P, p)*b) H R k T (W.wt 0) := by
    intro k _ h
    exact E389Budget.polylog (W.pos 0).le hu hH hwidth hP
      (e389Full_mod (fun q hq => (mem_filter.mp hq).2) hH)
      (fun q hh => (hq _ (mem_filter.mp hh).1).2) (h.trans hC) hcost
  exact e396Book.prime W n j L (4*B+1) b R 0 (e389Observed Q) P T
    (fun p i => A p ((i+B*p : ℕ) : ℤ)) (by positivity) hx hb hp' hj hq' hd'
    (e389Observed_split Q H) (fun p _ => e389Observed_pattern ha hf hA p)
    (fun p i => hAb p _) hbud


                                                                               
                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Discrepancy_move (W : E389Window K) (n B : ℕ) {p : ℕ} (hp : 0 < p)
    (F : ℕ → ℝ) (hf : ∀ i, |F i| ≤ 1) :
    |e389Discrepancy W n p F| ≤ |e389Discrepancy W n p (fun i => F (i+B*p))| +
      B * (2 * (p : ℝ)^2 * W.wt 0) := by
  let G (i : ℕ) := ((if p ∣ n+i then (p:ℝ) else 0)-1) * F (n+i)
  have hg (i : ℕ) : |G i| ≤ (p:ℝ) := by
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
    unfold G
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (hf _)).trans ?_
    split <;> rw [abs_le] <;> constructor <;> linarith
  have he (i : ℕ) :
      G (i+B*p) = ((if p ∣ n+i then (p:ℝ) else 0)-1) * F (n+i+B*p) := by
    unfold G
    simp only [← Nat.add_assoc, Nat.dvd_add_left (dvd_mul_left p B)]
  have hs := e389Window_shift W G (B*p) p hg
  simp_rw [he] at hs
  change |e389Discrepancy W n p (fun i => F (i+B*p)) - e389Discrepancy W n p F| ≤ _ at hs
  rw [abs_sub_comm] at hs
  have hx := abs_sub_abs_le_abs_sub (e389Discrepancy W n p F)
    (e389Discrepancy W n p (fun i => F (i+B*p)))
  push_cast at hs
  linarith [hx.trans hs]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Weighted_move (W : E389Window K) (n B : ℕ) {T : ℕ}
    (hp : ∀ p ∈ P, 0 < p ∧ p ≤ T) (hAb : ∀ p i, |A p i| ≤ 1) :
    e396_weighted P (fun p => |e389Discrepancy W n p (fun i => A p i)|) ≤
      e396_weighted P (fun p => |e389Discrepancy W n p (fun i => A p ((i+B*p:ℕ):ℤ))|) +
      e396_mass P * (B * (2 * (T:ℝ)^2 * W.wt 0)) := by
  rw [e396_mass, sum_mul, e396_weighted, e396_weighted, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro p h
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hs := e389Discrepancy_move W n B (hp _ h).1 (fun i => A p i) (fun _ => hAb p _)
  have hpos := W.pos 0
  refine hs.trans (add_le_add le_rfl ?_)
  have hle := (hp _ h).2
  gcongr


                      
end
end

                   
section
                                                  
open Finset Filter Topology
noncomputable section

                                                                       
                                                                              
                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Window.entropyScales (w : E396Window) (P Q : ℕ → Finset ℕ)
    (H : ℕ → ℕ) : Prop where
  grow : Tendsto H w.base atTop
  prime : ∀ᶠ X in w.base, ∀ p ∈ P X, Nat.Prime p
  mass : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X in w.base, δ ≤ e396_mass (P X)
  side : ∀ᶠ X in w.base, ∀ q ∈ Q X, Nat.Prime q
  disj : ∀ᶠ X in w.base, Disjoint (P X) (Q X)
  windows : ∀ c : ℕ, 0 < c → ∀ᶠ X in w.base, ∃ j L k : ℕ,
    H X ≤ 2 ^ j ∧ (∀ p ∈ P X, j ≤ Nat.log 2 p ∧ Nat.log 2 p < j + L) ∧
    (∀ q ∈ Q X, q < 2 ^ k) ∧ c * 2 ^ (j+L) ≤ 2^k ∧
    2 ^ (80 * (c * 2 ^ (j+L)) * (k+1)^2) ≤ X

                      
end
end

                   
section
                             
open Finset Filter Topology
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Move_square {U V M B ε W δ : ℝ} (hU : 0 ≤ U) (hW : 0 ≤ W)
    (hδ : 0 < δ) (hm : δ ≤ M)
    (hu : U ≤ V + M * (B * ε))
    (hv : V^2 ≤ 2 * (M * ε)^2 + 144 * M * W) :
    (U/M)^2 ≤ (4+2*B^2) * ε^2 + 288 / δ * W := by
  have hm' : 0 < M := hδ.trans_le hm
  have hsq : U^2 ≤ (4+2*B^2) * ε^2 * M^2 + 288 * M * W := by
    have hu₂ := pow_le_pow_left₀ hU hu 2
    nlinarith only [hu₂, hv, sq_nonneg (V - M * (B * ε))]
  calc
    _ ≤ (4+2*B^2) * ε^2 + 288 / M * W := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      convert hsq using 1
      field_simp
    _ ≤ _ := by gcongr

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Window_tiny {u : ℝ} {S T X c k : ℕ} (hS : 0 < S)
    (hST : S ≤ T) (hc : 0 < c) (hu : u ≤ (X:ℝ)⁻¹)
    (hcost : 2 ^ (80 * (c*T) * (k+1)^2) ≤ X) :
    2 * (T:ℝ)^2 * u ≤ 2 / S := by
  have hX : 0 < X := lt_of_lt_of_le (by positivity) hcost
  have hle : S * T^2 ≤ X := by
    have ht : T ≤ c*T := Nat.le_mul_of_pos_left _ hc
    have h1 : 3*T ≤ 80*(c*T) := by omega
    have h2 : 80*(c*T) ≤ 80*(c*T)*(k+1)^2 := Nat.le_mul_of_pos_right _ (by positivity)
    calc
      _ ≤ T*T^2 := by gcongr
      _ = T^3 := by ring
      _ ≤ (2^T)^3 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=T)).le _
      _ = 2^(3*T) := by rw [← pow_mul, mul_comm T 3]
      _ ≤ _ := (Nat.pow_le_pow_right (by decide) (h1.trans h2)).trans hcost
  have hr : (S:ℝ) * (T:ℝ)^2 ≤ X := by exact_mod_cast hle
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  field_simp
  nlinarith


variable {Γ ι : Type*} {B X Y H j L k : ℕ} {P Q : Finset ℕ}
    {x : ℤ → Γ} {f : ℤ → ℝ} {a : ι → ℤ} {η δ : ℝ} {A : ℕ → ℤ → ℝ}
    {w : E396Window}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.discrepancyAt (w : E396Window) (P : Finset ℕ) (X : ℕ) (A : ℕ → ℤ → ℝ) :=
  e396_weighted P (fun p => |w.avg X (fun n =>
    ((if (p:ℤ) ∣ n then (p:ℝ) else 0)-1) * A p n)|) / e396_mass P

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.discrepancy_eq
    (hX : 0 < X) (hXY : 1 ≤ lowDigitHarm X Y)
    (hw : ∀ F, w.avg X F = lowDigitRAvg X Y (fun n : ℕ => F n))
    (P : Finset ℕ) (A : ℕ → ℤ → ℝ) :
    w.discrepancyAt P X A =
      e396_weighted P (fun p => |e389Discrepancy (e389Harmonic X Y hX hXY) X p
        (fun n => A p n)|) / e396_mass P := by
  simp only [discrepancyAt,e396_weighted,hw,e389Harmonic_discrepancy,Int.natCast_dvd_natCast]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.discrepancy_bound
    (hX : 0 < X) (hXY : 1 ≤ lowDigitHarm X Y)
    (hw : ∀ F, w.avg X F = lowDigitRAvg X Y (fun n : ℕ => F n))
    (ha : ∀ r, |a r| ≤ B)
    (hη : 0 < η) (hη' : η ≤ 1) (hδ : 0 < δ) (hm : δ ≤ e396_mass P)
    (hx : e396Book x ((4*B+1)*2^j) (η * (((4*B+1)*2^j : ℕ) : ℝ)))
    (hf : ∀ i k : ℕ, x i = x k → (∀ q ∈ Q, q ∣ i ↔ q ∣ k) → f i = f k)
    (hA : ∀ p : ℕ, ∀ i l : ℤ, (∀ r, f (i + a r * p) = f (l + a r * p)) → A p i = A p l)
    (hAb : ∀ p i, |A p i| ≤ 1) (hp : ∀ p ∈ P, Nat.Prime p)
    (hj : ∀ p ∈ P, j ≤ Nat.log 2 p ∧ Nat.log 2 p < j + L)
    (hq : ∀ q ∈ Q, Nat.Prime q ∧ q < 2 ^ k) (hd : Disjoint P Q)
    (hwidth : (4*B+1)*2^(j+L) ≤ 2^k)
    (hcost : 2 ^ (80 * ((4*B+1)*2^(j+L)) * (k+1)^2) ≤ X)
    (hH : 0 < H) (hH' : H ≤ 2 ^ j) :
    w.discrepancyAt P X A ^ 2 ≤
      (4+2*(B:ℝ)^2) * (2/H)^2 + 288 / δ * (η * (4*B+1) + 6/H) := by
  let W := e389Harmonic X Y hX hXY
  let T : ℕ := 2 ^ (j+L)
  let S : ℕ := 2 ^ j
  let c := 4*B+1
  have hc : 0 < c := by unfold c; positivity
  have hST : S ≤ T := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have hC : η * ((c*S:ℕ):ℝ) ≤ ((c*T:ℕ):ℝ) := by
    refine (mul_le_of_le_one_left (by positivity) hη').trans ?_
    exact_mod_cast Nat.mul_le_mul_left c hST
  have hu : W.wt 0 ≤ (X:ℝ)⁻¹ := e389Harmonic_small X Y hX hXY
  have hv := e389Observed_estimate W X hu ha hx hf hA hAb hp hj hq hd hwidth hC hcost
  dsimp only at hv
  have hm' := e389Weighted_move W X B (P:=P) (T:=T)
    (fun p h => ⟨(hp _ h).pos, (Nat.lt_pow_of_log_lt (by decide) (hj p h).2).le⟩) hAb
  rw [E396Window.discrepancy_eq hX hXY hw]
  have hU : 0 ≤ e396_weighted P (fun p => |e389Discrepancy W X p (fun n => A p n)|) :=
    sum_nonneg (fun _ _ => by positivity)
  have hsq := e389Move_square hU (by positivity) hδ hm hm' hv
  have hε := e389Window_tiny hH (hH'.trans hST) hc hu hcost
  have hpos := W.pos 0
  refine hsq.trans (add_le_add (by gcongr) (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  have he : (η * ((c*S:ℕ):ℝ) + 6) / (S : ℝ) = η * c + 6 / S := by
    have hs : 0 < S := hH.trans_le hH'
    rw [Nat.cast_mul]
    field_simp
  rw [he]
  have hh : (H:ℝ) ≤ S := by exact_mod_cast hH'
  convert add_le_add (le_refl (η * (c:ℝ))) (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 6)
    (by positivity) hh) using 1
  simp [c]


                      
end
end

                   
section
                                                  
open Finset Filter Topology
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Vanish {u : Filter ℕ} {d : ℕ → ℝ} {H : ℕ → ℕ} {δ : ℝ} (B : ℕ)
    (hH : Tendsto H u atTop) (hδ : 0 < δ)
    (h : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ᶠ X in u,
      d X ^ 2 ≤ (4+2*(B:ℝ)^2) * (2/(H X))^2 + 288 / δ * (η * (4*B+1) + 6/(H X))) :
    Tendsto d u (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := min 1 (ε^2 * δ / (576 * (4*B+1)))
  have hp : 0 < η := by unfold η; positivity
  have he : 288 / δ * (η * (4*B+1)) < ε^2 := by
    calc
      _ ≤ 288 / δ * ((ε^2 * δ / (576 * (4*B+1))) * (4*B+1)) := by
        have hη : η ≤ ε^2 * δ / (576 * (4*B+1)) := min_le_right _ _
        gcongr
      _ = ε^2 / 2 := by field_simp; norm_num
      _ < _ := half_lt_self (by positivity)
  have hc : Tendsto (fun X => (H X : ℝ)) u atTop := tendsto_natCast_atTop_atTop.comp hH
  have hl : Tendsto (fun X => (4+2*(B:ℝ)^2) * (2/(H X))^2 +
      288 / δ * (η * (4*B+1) + 6/(H X))) u (𝓝 (288 / δ * (η * (4*B+1)))) := by
    have hu := (((hc.const_div_atTop (2:ℝ)).pow 2).const_mul (4+2*(B:ℝ)^2)).add
      (((hc.const_div_atTop (6:ℝ)).const_add (η * (4*B+1))).const_mul (288 / δ))
    simpa using hu
  filter_upwards [h η hp (min_le_left _ _),hl.eventually (gt_mem_nhds he)] with X hX he'
  have hg : (d X)^2 < ε^2 := hX.trans_lt he'
  rw [Real.dist_eq, sub_zero]
  exact (sq_lt_sq.mp hg).trans_eq (abs_of_pos hε)

variable {Δ ι : Type*} {w : E396Window} {Y H : ℕ → ℕ} {P Q : ℕ → Finset ℕ}
    {D : ℕ → ℤ → Δ} {a : ι → ℤ} {B : ℕ}

                                                                    
                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.predict_test_discrepancy (hw : w.harmonic Y) (h : lowDigitLong id Y)
    (ha : ∀ i, |a i| ≤ B) (hs : w.entropyScales P Q H)
    (hD : ∀ᶠ X in w.base, ∀ i k : ℤ,
      (∀ q ∈ Q X, (q:ℤ) ∣ i ↔ (q:ℤ) ∣ k) → D X i = D X k)
    {z : ℕ → ℤ → ℝ} (hz : e396Predict w.base H D z)
    {A : ℕ → ℕ → ℤ → ℝ} (hAb : ∀ X p i, |A X p i| ≤ 1)
    (hA : ∀ X p : ℕ, ∀ i k : ℤ,
      (∀ r, z X (i + a r * p) = z X (k + a r * p)) → A X p i = A X p k) :
    Tendsto (fun X => w.discrepancyAt (P X) X (A X)) w.base (𝓝 0) := by
  obtain ⟨Γ,x,hx,hread⟩ := hz
  obtain ⟨δ,hδ,hm⟩ := hs.mass
  apply e389Vanish B hs.grow hδ
  intro η hη hη'
  filter_upwards [w.cofinal (eventually_gt_atTop 0),
    w.cofinal (h.eventually (eventually_ge_atTop 1)), hw, hm,
    hx η hη, hread, hD, hs.prime, hs.side, hs.disj,
    hs.grow.eventually (eventually_gt_atTop 0), hs.windows (4*B+1) (by positivity)]
    with X hX hXY hwX hmX hxX hrX hDX hp hq hd hH hw'
  obtain ⟨j,L,k,hH',hj,hq',hk,hk'⟩ := hw'
  have hlen : H X ≤ (4*B+1)*2^j := hH'.trans (Nat.le_mul_of_pos_left _ (by positivity))
  refine E396Window.discrepancy_bound hX hXY hwX ha hη hη' hδ hmX (hxX _ hlen) ?_
    (hA X) (hAb X) hp hj (fun q hq'' => ⟨hq _ hq'', hq' _ hq''⟩) hd hk hk' hH hH'
  intro i l he hh
  refine hrX _ _ he (hDX _ _ ?_)
  intro q h
  simpa only [Int.natCast_dvd_natCast] using hh q h


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.discrepancyAt_scale (w : E396Window) (P : Finset ℕ) (X : ℕ)
    (A : ℕ → ℤ → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    w.discrepancyAt P X (fun p n => c * A p n) = c * w.discrepancyAt P X A := by
  unfold discrepancyAt e396_weighted
  rw [← mul_div_assoc, mul_sum]
  congr 1
  apply sum_congr rfl
  intro p _
  let F : ℤ → ℝ := fun n => ((if (p:ℤ) ∣ n then (p:ℝ) else 0)-1) * A p n
  have he : (fun n : ℤ => ((if (p:ℤ) ∣ n then (p:ℝ) else 0)-1) * (c*A p n)) =
      c • F := by
    funext n
    exact mul_left_comm _ _ _
  dsimp only
  rw [he,map_smul,smul_eq_mul,abs_mul,abs_of_nonneg hc]
  exact mul_left_comm _ _ _

                                                                         
                                                                      
                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.predict_discrepancy [Fintype ι]
    (hw : w.harmonic Y) (h : lowDigitLong id Y) (a : ι → ℤ)
    (hs : w.entropyScales P Q H)
    (hD : ∀ᶠ X in w.base, ∀ i k : ℤ,
      (∀ q ∈ Q X, (q:ℤ) ∣ i ↔ (q:ℤ) ∣ k) → D X i = D X k)
    {z : w.A} (hb : w.bounded z) (hz : e396Predict w.base H D z.val) :
    Tendsto (fun X => e396_weighted (P X) (fun p =>
      |w.avg X (fun n => ((if (p:ℤ) ∣ n then (p:ℝ) else 0)-1) *
        ∏ i, z.val X (n+a i*p))|) / e396_mass (P X)) w.base (𝓝 0) := by
  obtain ⟨C,hC⟩ := hb
  let B := ∑ i, (a i).natAbs
  have ha (i : ι) : |a i| ≤ B := by
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (single_le_sum (f:=fun i => (a i).natAbs) (fun _ _ => by omega)
      (mem_univ i))
  let M := (|C|+1)^Fintype.card ι
  have hM : 0 < M := by unfold M; positivity
  let F (X p : ℕ) (n : ℤ) := ∏ i, z.val X (n+a i*p)
  have hF (X p : ℕ) (n : ℤ) : |F X p n| ≤ M := by
    unfold F
    rw [Finset.abs_prod]
    refine le_trans (Finset.prod_le_prod₀ (fun i _ => abs_nonneg (z.val X (n+a i*p)))
      (g:=fun _ => |C|+1) (fun i _ => (hC X _).trans ?_)) ?_
    · linarith [le_abs_self C]
    · simp [M]
  let A (X p : ℕ) (n : ℤ) := F X p n / M
  have hAb (X p : ℕ) (n : ℤ) : |A X p n| ≤ 1 := by
    unfold A
    rw [abs_div,abs_of_pos hM]
    exact (div_le_one hM).mpr (hF _ _ _)
  have hA (X p : ℕ) (i k : ℤ) (he : ∀ r, z.val X (i+a r*p) = z.val X (k+a r*p)) :
      A X p i = A X p k := by
    unfold A F
    exact congrArg (· / M) (prod_congr rfl (fun r _ => he r))
  have ht := (E396Window.predict_test_discrepancy hw h ha hs hD hz hAb hA).const_mul M
  rw [mul_zero] at ht
  apply ht.congr'
  refine Eventually.of_forall ?_
  intro X
  dsimp only
  rw [← E396Window.discrepancyAt_scale _ _ _ _ hM.le]
  have he : (fun p n => M * A X p n) = F X := by
    funext p n
    exact mul_div_cancel₀ _ hM.ne'
  rw [he]
  rfl


                      
end
end
