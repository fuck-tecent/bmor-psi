import Mathlib

/-
Erdős 389 and 396, mathematical proof and original code by Elias.
Public accepted result: https://conjectures.io/results/fcadfefc-1bc3-42d7-8ef2-a8f94fdc6cd5
Original source SHA256: 33ab0e42f8b6c69eff4de5337dcc9f0dbdd788a731b67a079d7568e7b03a464c
Original source has no explicit license statement; no new license is asserted.
-/


namespace Erdos389Aux
abbrev rootSqNonnegative := @sq_nonneg
abbrev rootAddLeAdd := @add_le_add
abbrev rootSquare := @sq
abbrev rootMulAdd := @mul_add
end Erdos389Aux

  
                                                                        
                                                                            
                                                                          
                                                                              
  

                  
section
open Filter Topology

                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Window where
  avg : ℕ → (ℤ → ℝ) →ₗ[ℝ] ℝ
  mono : ∀ i, Monotone (avg i)
  norm : ∀ i, avg i 1 = 1
  u : Ultrafilter ℕ
  cofinal : (u : Filter ℕ) ≤ atTop

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Window.base (w : E396Window) := (w.u : Filter ℕ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.const_avg (w : E396Window) (i : ℕ) (b : ℝ) :
    w.avg i (fun _ => b) = b := by
  rw [show (fun _ : ℤ => b) = b • (1 : ℤ → ℝ) by ext; simp, map_smul, w.norm, smul_eq_mul, mul_one]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.moments (w : E396Window) (f : ℕ → ℤ → ℝ) : Prop :=
  ∀ (k : ℕ) (h : ℤ), ∃ C : ℝ,
    ∀ᶠ i in w.base, w.avg i (fun n => |f i (n+h)| ^ k) ≤ C

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.bdd (w : E396Window) {f : ℕ → ℤ → ℝ} (C : ℝ)
    (hf : ∀ i n, |f i n| ≤ C) : w.moments f := by
  intro k h
  refine ⟨C^k, Eventually.of_forall fun i => ?_⟩
  apply le_trans _ (w.const_avg i (C^k)).le
  exact w.mono _ (fun n => pow_le_pow_left₀ (abs_nonneg _) (hf i (n+h)) _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.moments_add (w : E396Window) {f g : ℕ → ℤ → ℝ}
    (hf : w.moments f) (hg : w.moments g) : w.moments (f+g) := by
  intro k h
  obtain ⟨C,hC⟩ := hf k h
  obtain ⟨D,hD⟩ := hg k h
  refine ⟨2^(k-1)*(C+D), ?_⟩
  filter_upwards [hC,hD] with i hi hj
  let a := fun n => |f i (n+h)|^k
  let b := fun n => |g i (n+h)|^k
  calc
    _ ≤ w.avg i (((2:ℝ)^(k-1)) • (a+b)) := by
      apply w.mono
      intro n
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) k).trans
        (add_pow_le (abs_nonneg _) (abs_nonneg _) k)
    _ ≤ _ := by
      rw [map_smul, smul_eq_mul, map_add]
      exact mul_le_mul_of_nonneg_left (add_le_add hi hj) (by positivity)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.moments_mul (w : E396Window) {f g : ℕ → ℤ → ℝ}
    (hf : w.moments f) (hg : w.moments g) : w.moments (f*g) := by
  intro k h
  obtain ⟨C,hC⟩ := hf (k*2) h
  obtain ⟨D,hD⟩ := hg (k*2) h
  refine ⟨C+D, ?_⟩
  filter_upwards [hC,hD] with i hi hj
  let a := fun n => |f i (n+h)|^(k*2)
  let b := fun n => |g i (n+h)|^(k*2)
  calc
    _ ≤ w.avg i (a+b) := by
      apply w.mono
      intro n
      simp only [Pi.mul_apply, Pi.add_apply, abs_mul, mul_pow, a, b, pow_mul]
      nlinarith only [two_mul_le_add_sq (|f i (n+h)|^k) (|g i (n+h)|^k),
        mul_nonneg (pow_nonneg (abs_nonneg (f i (n+h))) k) (pow_nonneg (abs_nonneg (g i (n+h))) k)]
    _ ≤ _ := by rw [map_add]; exact add_le_add hi hj

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.A (w : E396Window) : Subalgebra ℝ (ℕ → ℤ → ℝ) := {
  carrier := {f | w.moments f}
  mul_mem' := fun hf hg => w.moments_mul hf hg
  , add_mem' := fun hf hg => w.moments_add hf hg
  zero_mem' := w.bdd 0 (fun _ _ => by simp)
  one_mem' := w.bdd 1 (fun _ _ => by simp)
  algebraMap_mem' := fun b => w.bdd |b| (fun _ _ => by simp)
}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.sq_nonneg (w : E396Window) (x : w.A) : 0 ≤ x ^ 2 := by
  change (0 : ℕ → ℤ → ℝ) ≤ x.val ^ 2
  intro i n
  simp only [Pi.zero_apply, Pi.pow_apply]
  exact Erdos389Aux.rootSqNonnegative _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.exists_limit (w : E396Window) (x : w.A) :
    ∃ b : ℝ, Tendsto (fun i => w.avg i (x.val i)) w.base (𝓝 b) := by
  have hx : w.moments x.val := x.property
  obtain ⟨C,hC⟩ := hx 1 0
  simp only [add_zero, pow_one] at hC
  let f := fun i => w.avg i (x.val i)
  have hc : ∀ᶠ i in w.base, f i ∈ Set.Icc (-C) C := by
    filter_upwards [hC] with i hi
    have hu : f i ≤ w.avg i (fun n => |x.val i n|) := w.mono i (fun n => le_abs_self _)
    have hl : -f i ≤ w.avg i (fun n => |x.val i n|) := by
      unfold f
      rw [← map_neg]
      exact w.mono _ (fun n => neg_le_abs _)
    exact ⟨neg_le.mp (hl.trans hi),hu.trans hi⟩
  obtain ⟨b,_,h⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (w.u.map f)
    (le_principal_iff.mpr hc)
  exact ⟨b,h⟩


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.E (w : E396Window) : w.A →ₗ[ℝ] ℝ where
  toFun := fun x => (w.exists_limit x).choose
  map_add' x y := by
    refine tendsto_nhds_unique (w.exists_limit (x + y)).choose_spec ?_
    have ht := (w.exists_limit x).choose_spec.add (w.exists_limit y).choose_spec
    exact ht.congr' (Eventually.of_forall fun i => (map_add (w.avg i) (x.val i) (y.val i)).symm)
  map_smul' c x := by
    refine tendsto_nhds_unique (w.exists_limit (c • x)).choose_spec ?_
    have ht := (w.exists_limit x).choose_spec.const_mul c
    exact ht.congr' (Eventually.of_forall fun i => (map_smul (w.avg i) c (x.val i)).symm)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.limit (w : E396Window) (x : w.A) :
    Tendsto (fun i => w.avg i (x.val i)) w.base (𝓝 (w.E x)) :=
  (w.exists_limit x).choose_spec

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.E_mono (w : E396Window) : Monotone w.E := by
  intro x y h
  exact le_of_tendsto_of_tendsto (w.limit x) (w.limit y)
    (Eventually.of_forall (fun i => w.mono _ (show x.val i ≤ y.val i from
      (show x.val ≤ y.val from h) i)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.E_one (w : E396Window) : w.E 1 = 1 :=
  tendsto_nhds_unique (w.limit 1) (tendsto_const_nhds.congr'
    (Eventually.of_forall fun i => (w.norm i).symm))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.T (w : E396Window) (h : ℤ) : w.A →ₐ[ℝ] w.A where
  toFun x := ⟨fun i n => x.val i (n+h), by
    have hx : w.moments x.val := x.property
    change w.moments (fun i n => x.val i (n+h))
    intro k t
    simpa only [add_assoc] using hx k (t+h)⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' := fun _ _ => rfl
  map_mul' := fun _ _ => rfl
  commutes' := fun _ => rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.T_apply (w : E396Window) (h : ℤ) (x : w.A) (i : ℕ) (n : ℤ) :
    (w.T h x).val i n = x.val i (n+h) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.T_mono (w : E396Window) (h : ℤ) : Monotone (w.T h) := by
  intro x y hxy
  change (w.T h x).val ≤ (w.T h y).val
  exact fun i n => (show x.val ≤ y.val from hxy) i (n+h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.T_back (w : E396Window) (h : ℤ) (x : w.A) :
    w.T (-h) (w.T h x) = x := by
  apply Subtype.ext
  ext i n
  rw [w.T_apply,w.T_apply,neg_add_cancel_right]



set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.bounded (w : E396Window) (x : w.A) : Prop :=
  ∃ C : ℝ, ∀ i n, |x.val i n| ≤ C

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.cut (w : E396Window) (x : w.A) (C : ℝ) : w.A :=
  ⟨fun i n => if |x.val i n| ≤ C then x.val i n else 0,
    w.bdd (f := fun i n => if |x.val i n| ≤ C then x.val i n else 0) |C| (fun i n => by
      split
      · exact le_trans ‹_› (le_abs_self _)
      · rw [abs_zero]; exact abs_nonneg _)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.cut_bounded (w : E396Window) (x : w.A) (C : ℝ) :
    w.bounded (w.cut x C) := by
  refine ⟨|C|, ?_⟩
  intro i n
  change |if |x.val i n| ≤ C then x.val i n else 0| ≤ _
  split
  · exact le_trans ‹_› (le_abs_self _)
  · rw [abs_zero]; exact abs_nonneg _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.cut_error (w : E396Window) (x : w.A) {C : ℝ} (hC : 0 < C) :
    C * |w.E x - w.E (w.cut x C)| ≤ w.E (x^2) := by
  rw [← map_sub, ← abs_of_pos hC, ← abs_mul, abs_of_pos hC, ← smul_eq_mul, ← map_smul]
  have h (i : ℕ) (n : ℤ) :
      |C * (x.val i n - (w.cut x C).val i n)| ≤ (x.val i n) ^ 2 := by
    change |C * (x.val i n - if |x.val i n| ≤ C then x.val i n else 0)| ≤ _
    split
    · simp [Erdos389Aux.rootSqNonnegative]
    · rw [sub_zero, abs_mul, abs_of_pos hC, ← sq_abs]
      nlinarith [not_le.mp ‹_›, abs_nonneg (x.val i n)]
  rw [abs_le]
  constructor
  · rw [neg_le, ← map_neg]
    apply w.E_mono
    change (-(C • (x - w.cut x C))).val ≤ (x^2).val
    intro i n
    exact (neg_le_abs _).trans (h i n)
  · apply w.E_mono
    change (C • (x - w.cut x C)).val ≤ (x^2).val
    intro i n
    exact (le_abs_self _).trans (h i n)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.stationary (w : E396Window) : Prop :=
  ∀ (h : ℤ) (x : w.A), w.bounded x → w.E (w.T h x) = w.E x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.T_invariant (w : E396Window) (hs : w.stationary) (h : ℤ) (x : w.A) :
    w.E (w.T h x) = w.E x := by
  by_contra hn
  let d := |w.E (w.T h x) - w.E x|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hn)
  let C := (w.E ((w.T h x)^2) + w.E (x^2) + 1) / d
  have hp (z : w.A) : 0 ≤ w.E (z^2) := by simpa using w.E_mono (w.sq_nonneg z)
  have hc : 0 < C := div_pos (by linarith [hp x, hp (w.T h x)]) hd
  have he : w.cut (w.T h x) C = w.T h (w.cut x C) := by
    rfl
  have h1 := w.cut_error (w.T h x) hc
  rw [he, hs _ _ (w.cut_bounded x C)] at h1
  have h2 := w.cut_error x hc
  have h3 := mul_le_mul_of_nonneg_left (abs_sub_le (w.E (w.T h x)) (w.E (w.cut x C)) (w.E x)) hc.le
  rw [abs_sub_comm (w.E (w.cut x C)) (w.E x)] at h3
  have h4 : C * d = _ := div_mul_cancel₀ (w.E ((w.T h x)^2) + w.E (x^2) + 1) hd.ne'
  unfold d at h4
  linarith



set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.E_sq (w : E396Window) (x : w.A) : 0 ≤ w.E (x^2) := by
  simpa using w.E_mono (w.sq_nonneg x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.apClosed (w : E396Window) (Z : Subalgebra ℝ w.A) : Prop :=
  ∀ x : w.A, w.bounded x → (∀ ε : ℝ, 0 < ε → ∃ z ∈ Z, w.E ((x-z)^2) < ε) → x ∈ Z

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.unit_bdd (w : E396Window) (x : w.A) (hx : 0 ≤ x ∧ x ≤ 1) : w.bounded x := by
  refine ⟨1,fun i n => ?_⟩
  have hn : 0 ≤ x.val i n := (show (0 : ℕ → ℤ → ℝ) ≤ x.val from hx.1) i n
  exact (abs_of_nonneg hn).le.trans ((show x.val ≤ (1 : ℕ → ℤ → ℝ) from hx.2) i n)
end

                
section
open Filter

                                                                    
                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.superScale (w : E396Window) (H : ℕ → ℕ) : Prop :=
  (∀ k : ℕ, ∀ᶠ X in w.base, (Nat.log 2 X)^k ≤ H X) ∧ (∀ᶠ X in w.base, H X^4 ≤ X)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.tendsto {w : E396Window} {H : ℕ → ℕ}
    (hH : w.superScale H) : Tendsto H w.base atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [hH.1 1, w.cofinal (eventually_ge_atTop (2^n : ℕ))] with X hu hX
  rw [pow_one] at hu
  exact (Nat.le_log_of_pow_le (by decide : 1 < 2) hX).trans hu
end

           
section
open scoped BigOperators
open Finset Function

section

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]

                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_expect_pow_two (f : α → ℝ) (k : ℕ) :
    (𝔼 x, f x) ^ (2 ^ k) ≤ 𝔼 x, (f x) ^ (2 ^ k) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have h : (𝔼 x, f x) ^ 2 ≤ 𝔼 x, f x ^ 2 := by
      simpa only [mul_one, one_pow, Fintype.expect_const] using
        (Finset.expect_mul_sq_le_sq_mul_sq univ f (fun _ => (1 : ℝ)))
    simp only [pow_succ' (2 : ℕ) k, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) h (2 ^ k)).trans (ih (fun x => f x ^ 2))

                                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_update_avg (i : ι) (f : (ι → α) → ℝ) :
    (𝔼 x : ι → α, 𝔼 y : ι → α, f (update x i (y i))) = 𝔼 x, f x := by
  let σ : ((ι → α) × (ι → α)) → ((ι → α) × (ι → α)) :=
    fun p => (update p.1 i (p.2 i), update p.2 i (p.1 i))
  have hs : Involutive σ := by
    rintro ⟨x, y⟩
    simp [σ]
  have h := Fintype.expect_bijective σ hs.bijective
    (fun p => f (update p.1 i (p.2 i))) (fun p => f p.1) (fun _ => rfl)
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_product] at h
  simpa only [Fintype.expect_const] using h

                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_update_factor (i : ι) (f g : (ι → α) → ℝ)
    (hg : ∀ x t, g (update x i t) = g x) :
    (𝔼 x, f x * g x) =
      𝔼 x, (𝔼 y : ι → α, f (update x i (y i))) * g x := by
  rw [← e396_update_avg i (fun x => f x * g x)]
  simp only [hg, Finset.expect_mul]

                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_box_square (i : ι) (f g : (ι → α) → ℝ)
    (hg : ∀ x t, g (update x i t) = g x)
    (hbound : ∀ x, |g x| ≤ 1) :
    (𝔼 x, f x * g x) ^ 2 ≤
      𝔼 y : ι → α, 𝔼 x, f x * f (update x i (y i)) := by
  let m := fun x => 𝔼 y : ι → α, f (update x i (y i))
  have hm : ∀ x t, m (update x i t) = m x := by simp [m]
  have h₁ : (𝔼 x, g x ^ 2) ≤ 1 := by
    calc
      _ ≤ 𝔼 _ : ι → α, (1 : ℝ) := by
        apply Finset.expect_le_expect
        intro x _
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hbound x) 2
      _ = 1 := Fintype.expect_const _
  rw [e396_update_factor i f g hg]
  calc
    _ ≤ (𝔼 x, m x ^ 2) * 𝔼 x, g x ^ 2 :=
      Finset.expect_mul_sq_le_sq_mul_sq univ m g
    _ ≤ (𝔼 x, m x ^ 2) * 1 := by
      exact mul_le_mul_of_nonneg_left h₁ (Finset.expect_nonneg (fun _ _ => sq_nonneg _))
    _ = 𝔼 x, f x * m x := by
      rw [mul_one, e396_update_factor i f m hm]
      simp only [sq, m]
    _ = _ := by
      simp only [m, Finset.mul_expect]
      exact Finset.expect_comm _ _ _

                                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_box_corner (x y : ι → α) (T : Finset ι) : ι → α :=
  fun i => if i ∈ T then y i else x i

omit [Fintype ι] [Fintype α] [Nonempty α] in
                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_box_pair (f : (ι → α) → ℝ) {S : Finset ι} {i : ι} (hi : i ∉ S)
    (x y z : ι → α) :
    (∏ T ∈ S.powerset, (f (e396_box_corner x z T) *
      f (update (e396_box_corner x z T) i (y i)))) =
      ∏ T ∈ (insert i S).powerset, f (e396_box_corner x (update z i (y i)) T) := by
  rw [Finset.prod_powerset_insert hi, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro T hT
  have hnot := Finset.notMem_of_mem_powerset_of_notMem hT hi
  have h₀ : e396_box_corner x (update z i (y i)) T = e396_box_corner x z T := by
    funext j
    by_cases e : j = i <;> simp [e396_box_corner, e, hnot]
  have h₁ : e396_box_corner x (update z i (y i)) (insert i T) =
      update (e396_box_corner x z T) i (y i) := by
    funext j
    by_cases e : j = i <;> simp [e396_box_corner, e]
  rw [h₀, h₁]

                                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_box_cs_aux (S : Finset ι) (f : (ι → α) → ℝ) (g : ι → (ι → α) → ℝ)
    (hbound : ∀ i ∈ S, ∀ x, |g i x| ≤ 1)
    (homit : ∀ i ∈ S, ∀ x t, g i (update x i t) = g i x) :
    (𝔼 x, f x * ∏ i ∈ S, g i x) ^ (2 ^ S.card) ≤
      𝔼 x, 𝔼 y, ∏ T ∈ S.powerset, f (e396_box_corner x y T) := by
  induction S using Finset.induction_on generalizing f g with
  | empty =>
    have h : ∀ x y : ι → α, e396_box_corner x y ∅ = x := by
      intro x y
      funext j
      simp [e396_box_corner]
    simp [h]
  | @insert i S hi ih =>
    let F (y x : ι → α) := f x * f (update x i (y i))
    let G (y : ι → α) (j : ι) (x : ι → α) := g j x * g j (update x i (y i))
    let A (x : ι → α) := f x * ∏ j ∈ S, g j x
    have h₀ : (𝔼 x, f x * ∏ j ∈ insert i S, g j x) ^ 2 ≤
        𝔼 y, 𝔼 x, F y x * ∏ j ∈ S, G y j x := by
      have h := e396_box_square i A (g i)
        (homit i (mem_insert_self _ _)) (hbound i (mem_insert_self _ _))
      simpa only [A, G, F, prod_insert hi, Finset.prod_mul_distrib,
        mul_comm, mul_assoc, mul_left_comm] using h
    have h₁ : ∀ y, (𝔼 x, F y x * ∏ j ∈ S, G y j x) ^ (2 ^ S.card) ≤
        𝔼 x, 𝔼 z, ∏ T ∈ S.powerset, F y (e396_box_corner x z T) := by
      intro y
      apply ih (F y) (G y)
      · intro j hj x
        have hb := hbound j (mem_insert_of_mem hj)
        dsimp only [G]
        rw [abs_mul]
        simpa only [one_mul] using mul_le_mul (hb x) (hb (update x i (y i)))
          (abs_nonneg _) zero_le_one
      · intro j hj x t
        have hji : j ≠ i := fun e => hi (e ▸ hj)
        have ho := homit j (mem_insert_of_mem hj)
        simp only [G, update_comm hji t (y i) x, ho]
    rw [card_insert_of_notMem hi, pow_succ' (2 : ℕ) S.card, pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) h₀ (2 ^ S.card)).trans ?_
    refine (e396_expect_pow_two _ _).trans ?_
    refine (Finset.expect_le_expect (s := univ) (fun y _ => h₁ y)).trans ?_
    apply le_of_eq
    simp only [F, e396_box_pair f hi]
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro x _
    rw [Finset.expect_comm]
    exact e396_update_avg i (fun z =>
      ∏ T ∈ (insert i S).powerset, f (e396_box_corner x z T))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_abs_pow_two (a : ℝ) (k : ℕ) (hk : k ≠ 0) :
    |a| ^ (2 ^ k) = a ^ (2 ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [pow_succ' (2 : ℕ) m, pow_mul, pow_mul, sq_abs]

                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_box_cs {β : Type*} [Fintype β] [Nonempty β]
    {S : Finset ι} (hS : S.Nonempty)
    (f : β → (ι → α) → ℝ) (g : β → ι → (ι → α) → ℝ)
    (hbound : ∀ b i, i ∈ S → ∀ x, |g b i x| ≤ 1)
    (homit : ∀ b i, i ∈ S → ∀ x t, g b i (update x i t) = g b i x) :
    |𝔼 b, 𝔼 x, f b x * ∏ i ∈ S, g b i x| ^ (2 ^ S.card) ≤
      𝔼 b, 𝔼 x, 𝔼 y, ∏ T ∈ S.powerset, f b (e396_box_corner x y T) := by
  rw [e396_abs_pow_two _ _ (card_pos.mpr hS).ne']
  refine (e396_expect_pow_two _ S.card).trans ?_
  exact Finset.expect_le_expect fun b _ => e396_box_cs_aux S (f b) (g b) (hbound b) (homit b)

                                                                              
                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_box_cs_family {β δ : Type*} [Fintype β] [Nonempty β]
    {S : Finset ι} (hS : S.Nonempty) (D : Finset δ)
    (f : β → (ι → α) → ℝ) (g : β → δ → (ι → α) → ℝ)
    (hbound : ∀ b j, j ∈ D → ∀ x, |g b j x| ≤ 1)
    (homit : ∀ b j, j ∈ D → ∃ i ∈ S, ∀ x t, g b j (update x i t) = g b j x) :
    |𝔼 b, 𝔼 x, f b x * ∏ j ∈ D, g b j x| ^ (2 ^ S.card) ≤
      𝔼 b, 𝔼 x, 𝔼 y, ∏ T ∈ S.powerset, f b (e396_box_corner x y T) := by
  have : Nonempty ι := hS.to_type
  choose! σ hσ ho using homit
  let g' (b : β) (i : ι) (x : ι → α) := ∏ j ∈ D with σ b j = i, g b j x
  have h₀ : ∀ b i, i ∈ S → ∀ x, |g' b i x| ≤ 1 := by
    intro b i _ x
    dsimp only [g']
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
      (fun j hj => hbound b j (mem_filter.mp hj).1 x)
  have h₁ : ∀ b i, i ∈ S → ∀ x t, g' b i (update x i t) = g' b i x := by
    intro b i _ x t
    apply Finset.prod_congr rfl
    intro j hj
    obtain ⟨hj', rfl⟩ := mem_filter.mp hj
    exact ho b j hj' x t
  have h₂ : ∀ b x, (∏ i ∈ S, g' b i x) = ∏ j ∈ D, g b j x :=
    fun b x => Finset.prod_fiberwise_of_maps_to (hσ b) (fun j => g b j x)
  simpa only [h₂] using e396_box_cs hS f g' h₀ h₁

variable {G : Type*} [AddCommGroup G]

omit [Fintype α] [Nonempty α] in
                                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_corner_sum (w : ι → α → G) (x y : ι → α) (T : Finset ι) :
    (∑ i, w i (e396_box_corner x y T i)) =
      (∑ i, w i (x i)) + ∑ i ∈ T, (w i (y i) - w i (x i)) := by
  rw [← Fintype.sum_ite_mem T (fun i => w i (y i) - w i (x i)), ← sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ T <;> simp [e396_box_corner, h]

variable [Fintype G]

omit [Nonempty α] in
                                                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cube_eval (w : ι → α → G) (S : Finset ι) (f : Finset ι → G → ℝ) :
    (𝔼 n, 𝔼 x : ι → α, 𝔼 y : ι → α, ∏ T ∈ S.powerset,
      f T (n + ∑ i, w i (e396_box_corner x y T i))) =
      𝔼 n, 𝔼 x : ι → α, 𝔼 y : ι → α, ∏ T ∈ S.powerset,
        f T (n + ∑ i ∈ T, (w i (y i) - w i (x i))) := by
  rw [Finset.expect_comm, Finset.expect_comm univ univ (fun (n : G) (x : ι → α) =>
    𝔼 y : ι → α, ∏ T ∈ S.powerset, f T (n + ∑ i ∈ T, (w i (y i) - w i (x i))))]
  apply Finset.expect_congr rfl
  intro x _
  apply Fintype.expect_equiv (Equiv.addRight (∑ i, w i (x i)))
  intro n
  simp only [e396_corner_sum, Equiv.coe_addRight, add_assoc]

                                                                                
                                                                                       
                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cube_cs (w : ι → α → G) {S : Finset ι} (hS : S.Nonempty)
    (f : G → ℝ) (g : G → ι → (ι → α) → ℝ)
    (hbound : ∀ n i, i ∈ S → ∀ x, |g n i x| ≤ 1)
    (homit : ∀ n i, i ∈ S → ∀ x t, g n i (update x i t) = g n i x) :
    |𝔼 n, 𝔼 x : ι → α, f (n + ∑ i, w i (x i)) * ∏ i ∈ S, g n i x| ^ (2 ^ S.card) ≤
      𝔼 n, 𝔼 x : ι → α, 𝔼 y : ι → α, ∏ T ∈ S.powerset,
        f (n + ∑ i ∈ T, (w i (y i) - w i (x i))) := by
  exact (e396_box_cs hS (fun n x => f (n + ∑ i, w i (x i))) g hbound homit).trans_eq
    (e396_cube_eval w S (fun _ => f))

                                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cube_cs_family {β δ : Type*} [Fintype β] [Nonempty β]
    (w : ι → α → G) {S : Finset ι} (hS : S.Nonempty) (D : Finset δ)
    (f : G → ℝ) (g : G → β → δ → (ι → α) → ℝ)
    (hbound : ∀ n b j, j ∈ D → ∀ x, |g n b j x| ≤ 1)
    (homit : ∀ n b j, j ∈ D → ∃ i ∈ S, ∀ x t, g n b j (update x i t) = g n b j x) :
    |𝔼 n, 𝔼 b, 𝔼 x : ι → α, f (n + ∑ i, w i (x i)) * ∏ j ∈ D, g n b j x| ^
       (2 ^ S.card) ≤
      𝔼 n, 𝔼 x : ι → α, 𝔼 y : ι → α, ∏ T ∈ S.powerset,
        f (n + ∑ i ∈ T, (w i (y i) - w i (x i))) := by
  rw [← e396_cube_eval w S (fun _ => f)]
  have h := e396_box_cs_family hS D
    (fun (p : G × β) (x : ι → α) => f (p.1 + ∑ i, w i (x i)))
    (fun p => g p.1 p.2) (fun p => hbound p.1 p.2) (fun p => homit p.1 p.2)
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_product] at h
  simpa only [Fintype.expect_const] using h

                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_dual_cube (w : ι → α → G) (S : Finset ι)
    (f : Finset ι → G → ℝ) (n : G) : ℝ :=
  𝔼 x : ι → α, 𝔼 y : ι → α, ∏ T ∈ S.powerset.erase ∅,
    f T (n + ∑ i ∈ T, (w i (y i) - w i (x i)))

omit [Nonempty α] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_dual_pair (w : ι → α → G) (S : Finset ι) (f : Finset ι → G → ℝ) :
    (𝔼 n, f ∅ n * e396_dual_cube w S f n) =
      𝔼 n, 𝔼 x : ι → α, 𝔼 y : ι → α, ∏ T ∈ S.powerset,
        f T (n + ∑ i ∈ T, (w i (y i) - w i (x i))) := by
  simp only [e396_dual_cube, mul_expect]
  apply Finset.expect_congr rfl
  intro n _
  apply Finset.expect_congr rfl
  intro x _
  apply Finset.expect_congr rfl
  intro y _
  rw [← Finset.mul_prod_erase _ _ (show (∅ : Finset ι) ∈ S.powerset by simp)]
  simp

omit [Fintype G] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_dual_cube_bound (w : ι → α → G) (S : Finset ι) (f : Finset ι → G → ℝ)
    (hbound : ∀ T ∈ S.powerset.erase ∅, ∀ z, |f T z| ≤ 1) (n : G) :
    |e396_dual_cube w S f n| ≤ 1 := by
  unfold e396_dual_cube
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le univ_nonempty ?_)
  intro x _
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le univ_nonempty ?_)
  intro y _
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun T hT => hbound T hT _)

                                                                          
                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_dual_correl (w : ι → α → G) {S : Finset ι} (hS : S.Nonempty)
    (f : Finset ι → G → ℝ) (hbound : ∀ T ∈ S.powerset.erase ∅, ∀ z, |f T z| ≤ 1) :
    |𝔼 n, f ∅ n * e396_dual_cube w S f n| ^ (2 ^ S.card) ≤
      𝔼 n, f ∅ n * e396_dual_cube w S (fun _ => f ∅) n := by
  let g (n : G) (y : ι → α) (T : Finset ι) (x : ι → α) :=
    f T (n + ∑ i, w i (e396_box_corner x y T i))
  have hb : ∀ n y T, T ∈ S.powerset.erase ∅ → ∀ x, |g n y T x| ≤ 1 :=
    fun _ _ T hT _ => hbound T hT _
  have ho : ∀ n y T, T ∈ S.powerset.erase ∅ →
      ∃ i ∈ S, ∀ x t, g n y T (update x i t) = g n y T x := by
    intro n y T hT
    obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hT
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    refine ⟨i, Finset.mem_powerset.mp hsub hi, ?_⟩
    intro x t
    have he : e396_box_corner (update x i t) y T = e396_box_corner x y T := by
      funext j
      by_cases hj : j = i <;> simp [e396_box_corner, hj, hi]
    simp only [g, he]
  have h := e396_cube_cs_family w hS (S.powerset.erase ∅) (f ∅) g hb ho
  rw [e396_dual_pair, ← e396_cube_eval, e396_dual_pair w S (fun _ => f ∅)]
  refine le_trans (le_of_eq ?_) h
  congr 2
  apply Finset.expect_congr rfl
  intro n _
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro y _
  apply Finset.expect_congr rfl
  intro x _
  rw [← Finset.mul_prod_erase _ _ (show (∅ : Finset ι) ∈ S.powerset by simp)]
  have he : e396_box_corner x y ∅ = x := by
    funext j
    simp [e396_box_corner]
  simp only [he, g]

                                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cube_mean (w : ι → α → G) {S : Finset ι} (hS : S.Nonempty)
    (f : G → ℝ) :
    |𝔼 n, f n| ^ (2 ^ S.card) ≤
      𝔼 n, f n * e396_dual_cube w S (fun _ => f) n := by
  let F (T : Finset ι) (z : G) := if T = ∅ then f z else (1 : ℝ)
  have hF : ∀ T ∈ S.powerset.erase ∅, ∀ z, |F T z| ≤ 1 := by
    intro T hT z
    simp [F, (mem_erase.mp hT).1]
  have h : ∀ n, e396_dual_cube w S F n = 1 := by
    intro n
    unfold e396_dual_cube
    have hp : ∀ x y : ι → α, (∏ T ∈ S.powerset.erase ∅,
        F T (n + ∑ i ∈ T, (w i (y i) - w i (x i)))) = 1 := by
      intro x y
      apply Finset.prod_eq_one
      intro T hT
      simp [F, (mem_erase.mp hT).1]
    simp only [hp, Fintype.expect_const]
  have he : F ∅ = f := by funext z; simp [F]
  simpa only [h, he, mul_one] using e396_dual_correl w hS F hF

                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_expect_add_shift (f : G → ℝ) (u : α → G) :
    (𝔼 z, 𝔼 t, f (z + u t)) = 𝔼 z, f z := by
  rw [Finset.expect_comm]
  have h : ∀ t, (𝔼 z, f (z + u t)) = 𝔼 z, f z := by
    intro t
    exact Fintype.expect_equiv (Equiv.addRight (u t)) _ _ (fun _ => rfl)
  simp only [h, Fintype.expect_const]

variable {V : Type*} [AddCommGroup V] [Fintype V]

                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_expect_hom (L : V →+ G) (hL : Function.Surjective L) (f : G → ℝ) :
    (𝔼 z, f (L z)) = 𝔼 n, f n := by
  choose u hu using hL
  rw [← e396_expect_add_shift (fun z => f (L z)) u]
  have h : ∀ z, (𝔼 t, f (L (z + u t))) = 𝔼 n, f n := by
    intro z
    apply Fintype.expect_equiv (Equiv.addLeft (L z))
    intro t
    rw [map_add, hu]
    rfl
  simp only [h, Fintype.expect_const]

omit [Fintype α] [Nonempty α] [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_shift_omits (v : ι → α → V) (g : V → ℝ) (i : ι)
    (h : ∀ z t, g (z + v i t) = g z) (z : V) (x : ι → α) (t : α) :
    g (z + ∑ j, v j (update x i t j)) = g (z + ∑ j, v j (x j)) := by
  have he : (∑ j ∈ univ.erase i, v j (update x i t j)) =
      ∑ j ∈ univ.erase i, v j (x j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [update_of_ne (mem_erase.mp hj).1]
  rw [← sum_erase_add _ (fun j => v j (update x i t j)) (mem_univ i),
    ← sum_erase_add _ (fun j => v j (x j)) (mem_univ i), he, ← add_assoc,
    ← add_assoc, h, h]

                                                                           
                                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_von_neumann {δ : Type*}
    (L : V →+ G) (hL : Function.Surjective L) (v : ι → α → V)
    {S : Finset ι} (hS : S.Nonempty) (D : Finset δ)
    (f : G → ℝ) (g : δ → V → ℝ)
    (hbound : ∀ j ∈ D, ∀ z, |g j z| ≤ 1)
    (homit : ∀ j ∈ D, ∃ i ∈ S, ∀ z t, g j (z + v i t) = g j z) :
    |𝔼 z, f (L z) * ∏ j ∈ D, g j z| ^ (2 ^ S.card) ≤
      𝔼 n, f n * e396_dual_cube (fun i a => L (v i a)) S (fun _ => f) n := by
  let F (z : V) (x : ι → α) := f (L (z + ∑ i, v i (x i)))
  let H (z : V) (j : δ) (x : ι → α) := g j (z + ∑ i, v i (x i))
  have h₀ : ∀ z j, j ∈ D → ∀ x, |H z j x| ≤ 1 := fun _ j hj _ => hbound j hj _
  have h₁ : ∀ z j, j ∈ D → ∃ i ∈ S, ∀ x t, H z j (update x i t) = H z j x := by
    intro z j hj
    obtain ⟨i, hi, ho⟩ := homit j hj
    exact ⟨i, hi, e396_shift_omits v _ i ho z⟩
  rw [← e396_expect_add_shift (fun z => f (L z) * ∏ j ∈ D, g j z)
      (fun x : ι → α => ∑ i, v i (x i)),
    e396_dual_pair (fun i a => L (v i a)) S (fun _ => f),
    ← e396_cube_eval (fun i a => L (v i a)) S (fun _ => f)]
  refine (e396_box_cs_family hS D F H h₀ h₁).trans_eq ?_
  simp only [F, map_add, map_sum]
  exact e396_expect_hom L hL (fun n =>
    𝔼 x : ι → α, 𝔼 y : ι → α, ∏ T ∈ S.powerset,
      f (n + ∑ i, L (v i (e396_box_corner x y T i))))

                                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_dual_global (S : Finset ι) (f : Finset ι → G → ℝ) :
    (𝔼 n, f ∅ n * e396_dual_cube (fun (_ : ι) (a : G) => a) S f n) =
      𝔼 n, 𝔼 t : ι → G, ∏ T ∈ S.powerset, f T (n + ∑ i ∈ T, t i) := by
  rw [e396_dual_pair]
  apply Finset.expect_congr rfl
  intro n _
  have h : ∀ x : ι → G, (𝔼 y : ι → G, ∏ T ∈ S.powerset,
      f T (n + ∑ i ∈ T, (y i - x i))) =
        𝔼 t : ι → G, ∏ T ∈ S.powerset, f T (n + ∑ i ∈ T, t i) :=
    fun x => Fintype.expect_equiv (Equiv.subRight x) _ _ (fun _ => rfl)
  simp only [h, Fintype.expect_const]

                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_von_neumann_global {δ : Type*} (L : V →+ G) (v : ι → G → V)
    (hv : ∀ i t, L (v i t) = t) {S : Finset ι} (hS : S.Nonempty)
    (D : Finset δ) (f : G → ℝ) (g : δ → V → ℝ)
    (hbound : ∀ j ∈ D, ∀ z, |g j z| ≤ 1)
    (homit : ∀ j ∈ D, ∃ i ∈ S, ∀ z t, g j (z + v i t) = g j z) :
    |𝔼 z, f (L z) * ∏ j ∈ D, g j z| ^ (2 ^ S.card) ≤
      𝔼 n, 𝔼 t : ι → G, ∏ T ∈ S.powerset, f (n + ∑ i ∈ T, t i) := by
  let i := hS.choose
  have hL : Function.Surjective L := fun t => ⟨v i t, hv i t⟩
  have h := e396_von_neumann L hL v hS D f g hbound homit
  simp only [hv] at h
  exact h.trans_eq (e396_dual_global S (fun _ => f))

omit [Nonempty α] in
                                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_prod_expect (f : ι → α → ℝ) :
    (∏ i, 𝔼 a, f i a) = 𝔼 x : ι → α, ∏ i, f i (x i) := by
  simp only [Fintype.expect_eq_sum_div_card, Finset.prod_div_distrib, Fintype.prod_sum,
    prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]

                                                                                     
                                                                                         
                                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_global_dual_product [Nontrivial ι] {κ : Type*} [Fintype κ]
    (s : κ → Finset ι) (L : κ → G →+ G) (f : G → ℝ)
    (a : κ → ι → G → ℝ) (g : κ → Finset ι → G → ℝ)
    (ha : ∀ j i z, |a j i z| ≤ 1)
    (hg : ∀ j, ∀ T ∈ (s j).powerset.erase ∅, ∀ z, |g j T z| ≤ 1) :
    |𝔼 z, f z * ∏ j, (𝔼 y : ι → G,
      (∏ i, a j i (y i)) * ∏ T ∈ (s j).powerset.erase ∅, g j T (L j z + ∑ i ∈ T, y i))| ^
       (2 ^ Fintype.card ι) ≤
      𝔼 n, 𝔼 t : ι → G, ∏ T ∈ (univ : Finset ι).powerset, f (n + ∑ i ∈ T, t i) := by
  classical
  let v (i : ι) (t : G) : G × (κ → ι → G) :=
    (t, fun j r => if r = i then -L j t else 0)
  let p := AddMonoidHom.fst G (κ → ι → G)
  let b (u : κ × (ι ⊕ Finset ι)) (z : G × (κ → ι → G)) :=
    Sum.elim (fun i => a u.1 i (z.2 u.1 i))
      (fun T => if T ∈ (s u.1).powerset.erase ∅ then
        g u.1 T (L u.1 z.1 + ∑ i ∈ T, z.2 u.1 i) else 1) u.2
  have hb : ∀ u ∈ univ, ∀ z, |b u z| ≤ 1 := by
    rintro ⟨j, i | T⟩ _ z
    · exact ha j i _
    · by_cases h : T ∈ (s j).powerset.erase ∅
      · simpa only [b, Sum.elim_inr, ite_eq_left h] using hg j T h (L j z.1 + ∑ i ∈ T, z.2 j i)
      · simp only [b, Sum.elim_inr, ite_eq_right h, abs_one, le_refl]
  have ho : ∀ u ∈ univ, ∃ i ∈ univ, ∀ z t, b u (z + v i t) = b u z := by
    rintro ⟨j, r | T⟩ _
    · obtain ⟨i, hi⟩ := exists_ne r
      refine ⟨i, mem_univ _, ?_⟩
      intro z t
      simp [b, v, Ne.symm hi]
    · by_cases h : T ∈ (s j).powerset.erase ∅
      · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp h).1
        refine ⟨i, mem_univ _, ?_⟩
        intro z t
        simp only [b, v, Sum.elim_inr, ite_eq_left h, Prod.fst_add, Prod.snd_add,
          Pi.add_apply, map_add, sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hi]
        congr 1
        abel
      · obtain ⟨i⟩ := (inferInstance : Nonempty ι)
        refine ⟨i, mem_univ _, ?_⟩
        intro z t
        simp only [b, Sum.elim_inr, ite_eq_right h]
  have h := e396_von_neumann_global p v (fun _ _ => rfl) univ_nonempty univ f b hb ho
  rw [← Finset.univ_product_univ, Finset.expect_product, card_univ] at h
  refine le_trans (le_of_eq ?_) h
  congr 2
  apply Finset.expect_congr rfl
  intro z _
  rw [e396_prod_expect, mul_expect]
  apply Finset.expect_congr rfl
  intro y _
  rw [Fintype.prod_prod_type]
  change f z * _ = f z * _
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [Fintype.prod_sum_type]
  simp only [b, Sum.elim_inl, Sum.elim_inr, Fintype.prod_ite_mem]

                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_ap_form {R : Type*} [CommRing R] (a : R) : R × R →+ R where
  toFun z := z.1 + a * z.2
  map_zero' := by simp
  map_add' x y := by
    change (x.1 + y.1) + a * (x.2 + y.2) = x.1 + a * x.2 + (y.1 + a * y.2)
    ring

                                                                               
                                                                                        
                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_ap_local {R : Type*} [CommRing R] [Fintype R]
    (a : R) (b : ι → R) (u : Option ι → α → R)
    (f q : R → ℝ) (g : ι → R → ℝ)
    (hq : ∀ d, |q d| ≤ 1) (hg : ∀ i z, |g i z| ≤ 1) :
    |𝔼 z, 𝔼 d, f (z + a * d) * (q d * ∏ i, g i (z + b i * d))| ^
       (2 ^ (Fintype.card ι + 1)) ≤
      𝔼 n, f n * e396_dual_cube
        (fun i t => Option.elim i (u none t) (fun j => (a - b j) * u (some j) t))
        univ (fun _ => f) n := by
  let v : Option ι → α → R × R := fun i t =>
    Option.elim i (u none t, 0) (fun j => (-(b j * u (some j) t), u (some j) t))
  let H : Option ι → R × R → ℝ := fun i z =>
    Option.elim i (q z.2) (fun j => g j (z.1 + b j * z.2))
  have hL : Function.Surjective (e396_ap_form a) :=
    fun y => ⟨(y, 0), by simp [e396_ap_form]⟩
  have hb : ∀ i ∈ univ, ∀ z, |H i z| ≤ 1 := by
    rintro (_ | j) _ z
    · exact hq _
    · exact hg _ _
  have ho : ∀ i ∈ univ, ∃ k ∈ univ, ∀ z t, H i (z + v k t) = H i z := by
    intro i _
    refine ⟨i, mem_univ _, ?_⟩
    intro z t
    cases i with
    | none => simp [H, v]
    | some j =>
      change g j (z.1 + -(b j * u (some j) t) + b j * (z.2 + u (some j) t)) =
        g j (z.1 + b j * z.2)
      congr 1
      ring
  have he : ∀ i t, e396_ap_form a (v i t) =
      Option.elim i (u none t) (fun j => (a - b j) * u (some j) t) := by
    rintro (_ | j) t
    · simp [e396_ap_form, v]
    · change -(b j * u (some j) t) + a * u (some j) t = (a - b j) * u (some j) t
      ring
  have h := e396_von_neumann (e396_ap_form a) hL v univ_nonempty univ f H hb ho
  rw [← Finset.univ_product_univ, Finset.expect_product] at h
  simp only [he, Fintype.prod_option, card_univ, Fintype.card_option] at h
  exact h

                                                                               
                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_ap_global {K : Type*} [Field K] [Fintype K]
    (a : K) (b : ι → K) (ha : ∀ j, a ≠ b j)
    (f q : K → ℝ) (g : ι → K → ℝ)
    (hq : ∀ d, |q d| ≤ 1) (hg : ∀ i z, |g i z| ≤ 1) :
    |𝔼 z, 𝔼 d, f (z + a * d) * (q d * ∏ i, g i (z + b i * d))| ^
       (2 ^ (Fintype.card ι + 1)) ≤
      𝔼 n, 𝔼 t : Option ι → K, ∏ T ∈ (univ : Finset (Option ι)).powerset,
        f (n + ∑ i ∈ T, t i) := by
  let u (i : Option ι) (t : K) := Option.elim i t (fun j => t / (a - b j))
  have he : ∀ i : Option ι, ∀ t : K,
      Option.elim i (u none t) (fun j => (a - b j) * u (some j) t) = t := by
    rintro (_ | j) t
    · rfl
    · exact mul_div_cancel₀ t (sub_ne_zero.mpr (ha j))
  have h := e396_ap_local a b u f q g hq hg
  simp only [he] at h
  exact h.trans_eq (e396_dual_global univ (fun _ => f))

end
end

                  
section
open scoped BigOperators
open Finset Function

section

                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_expect_extend {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (e : A → B) (he : Injective e) (f : A → ℝ) (g : B → ℝ)
    (hzero : ∀ y ∉ Set.range e, g y = 0) (hcomp : ∀ x, f x = g (e x)) :
    (𝔼 y, g y) = (Fintype.card A : ℝ) / Fintype.card B * 𝔼 x, f x := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    ← Fintype.sum_of_injective e he f g hzero hcomp]
  have hA : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hB : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

variable {ι H G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup H] [AddCommGroup G]

                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_vertex (x : H) (y : ι → H) (T : Finset ι) : H :=
  x + ∑ i ∈ T, (y i - x)

                                                                                   
                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_interval_cube (ι : Type*) [Fintype ι] [DecidableEq ι]
    [DecidableEq H] (I : Finset H) (f : Finset ι → H → ℝ) : ℝ :=
  𝔼 x : I, 𝔼 y : ι → I, ∏ T ∈ (univ : Finset ι).powerset,
    (if e396_vertex x.val (fun i => (y i).val) T ∈ I then
      f T (e396_vertex x.val (fun i => (y i).val) T) else 0)

omit [Fintype ι] in
                                                                            
                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cube_nowrap (I : Finset H) (L : H →+ G)
    (hpair : ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ∀ d ∈ I, L (a+b) = L (c+d) → a+b = c+d)
    (x : H) (hx : x ∈ I) (y : ι → H) (hy : ∀ i, y i ∈ I)
    (himage : ∀ T, ∃ z ∈ I, L (e396_vertex x y T) = L z) :
    ∀ T, e396_vertex x y T ∈ I := by
  intro T
  induction T using Finset.induction_on with
  | empty => simpa [e396_vertex] using hx
  | @insert i T hi ih =>
    obtain ⟨z, hz, he⟩ := himage (insert i T)
    have h₀ : e396_vertex x y T + y i = e396_vertex x y (insert i T) + x := by
      unfold e396_vertex
      rw [sum_insert hi]
      abel
    have h₁ : L (e396_vertex x y T + y i) = L (z + x) := by
      rw [h₀, map_add, he, map_add]
    have h₂ := hpair _ ih _ (hy i) z hz x hx h₁
    rw [add_right_cancel (h₀.symm.trans h₂)]
    exact hz

omit [Fintype ι] [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cube_embed_inj (I : Finset H) (L : H →+ G)
    (hpair : ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ∀ d ∈ I, L (a+b) = L (c+d) → a+b = c+d) :
    Injective (fun p : I × (ι → I) =>
      (L p.1.val, fun i => L (p.2 i).val - L p.1.val)) := by
  have h : Injective (fun x : I => L x.val) := by
    intro x y he
    apply Subtype.ext
    have hsum := hpair _ x.property _ x.property _ y.property _ x.property (by
      rw [map_add, map_add, show L x.val = L y.val from he])
    exact add_right_cancel hsum
  intro p q hpq
  have hx : L p.1.val = L q.1.val := congrArg Prod.fst hpq
  refine Prod.ext (h hx) ?_
  funext i
  have hi : L (p.2 i).val - L p.1.val = L (q.2 i).val - L q.1.val :=
    congrFun (congrArg Prod.snd hpq) i
  rw [hx] at hi
  exact h (sub_left_inj.mp hi)

omit [DecidableEq ι] in
                                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cube_embed_support (I : Finset H) (L : H →+ G)
    (F : Finset ι → G → ℝ) (hzero : ∀ T z, F T z ≠ 0 → ∃ x ∈ I, L x = z)
    (q : G × (ι → G))
    (h : q ∉ Set.range (fun p : I × (ι → I) =>
      (L p.1.val, fun i => L (p.2 i).val - L p.1.val))) :
    (∏ T ∈ (univ : Finset ι).powerset, F T (q.1 + ∑ i ∈ T, q.2 i)) = 0 := by
  by_contra hn
  have hF : ∀ T : Finset ι, ∃ x ∈ I, L x = q.1 + ∑ i ∈ T, q.2 i := by
    intro T
    exact hzero T _ (Finset.prod_ne_zero_iff.mp hn T (by simp))
  obtain ⟨x, hx, ex⟩ := hF ∅
  simp only [sum_empty, add_zero] at ex
  choose y hy ey using fun i => hF {i}
  apply h
  refine ⟨(⟨x, hx⟩, fun i => ⟨y i, hy i⟩), Prod.ext ex ?_⟩
  funext i
  change L (y i) - L x = q.2 i
  rw [ey, ex, sum_singleton]
  abel

variable [DecidableEq H]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cube_embed_product (I : Finset H) (L : H →+ G)
    (hpair : ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ∀ d ∈ I, L (a+b) = L (c+d) → a+b = c+d)
    (f : Finset ι → H → ℝ) (F : Finset ι → G → ℝ)
    (hzero : ∀ T z, F T z ≠ 0 → ∃ x ∈ I, L x = z)
    (hcomp : ∀ T x, x ∈ I → F T (L x) = f T x)
    (x : H) (hx : x ∈ I) (y : ι → H) (hy : ∀ i, y i ∈ I) :
    (∏ T ∈ (univ : Finset ι).powerset,
      (if e396_vertex x y T ∈ I then f T (e396_vertex x y T) else 0)) =
    ∏ T ∈ (univ : Finset ι).powerset, F T (L x + ∑ i ∈ T, (L (y i) - L x)) := by
  have he : ∀ T, L x + (∑ i ∈ T, (L (y i) - L x)) = L (e396_vertex x y T) := by
    intro T
    simp only [e396_vertex, map_add, map_sum, map_sub]
  simp only [he]
  by_cases h : ∀ T, e396_vertex x y T ∈ I
  · apply Finset.prod_congr rfl
    intro T _
    rw [ite_eq_left (h T), hcomp _ _ (h T)]
  · have h₀ : ∃ T : Finset ι, F T (L (e396_vertex x y T)) = 0 := by
      by_contra! hne
      apply h
      apply e396_cube_nowrap I L hpair x hx y hy
      intro T
      obtain ⟨z, hz, hez⟩ := hzero _ _ (hne T)
      exact ⟨z, hz, hez.symm⟩
    obtain ⟨T, hT⟩ := h₀
    push Not at h
    obtain ⟨U, hU⟩ := h
    rw [Finset.prod_eq_zero (show U ∈ (univ : Finset ι).powerset by simp)
      (ite_eq_right hU), Finset.prod_eq_zero (show T ∈ (univ : Finset ι).powerset by simp) hT]

                                                                         
                                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cube_embed [Fintype G] (I : Finset H) (hI : I.Nonempty) (L : H →+ G)
    (hpair : ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ∀ d ∈ I, L (a+b) = L (c+d) → a+b = c+d)
    (f : Finset ι → H → ℝ) (F : Finset ι → G → ℝ)
    (hzero : ∀ T z, F T z ≠ 0 → ∃ x ∈ I, L x = z)
    (hcomp : ∀ T x, x ∈ I → F T (L x) = f T x) :
    (𝔼 n, 𝔼 t : ι → G, ∏ T ∈ (univ : Finset ι).powerset, F T (n + ∑ i ∈ T, t i)) =
      ((I.card : ℝ) / Fintype.card G) ^ (Fintype.card ι + 1) *
        e396_interval_cube ι I f := by
  have : Nonempty I := hI.to_subtype
  let g (p : I × (ι → I)) := ∏ T ∈ (univ : Finset ι).powerset,
    (if e396_vertex p.1.val (fun i => (p.2 i).val) T ∈ I then
      f T (e396_vertex p.1.val (fun i => (p.2 i).val) T) else 0)
  let G' (q : G × (ι → G)) :=
     ∏ T ∈ (univ : Finset ι).powerset, F T (q.1 + ∑ i ∈ T, q.2 i)
  have h := e396_expect_extend _ (e396_cube_embed_inj (ι := ι) I L hpair) g G'
    (e396_cube_embed_support I L F hzero)
    (fun p => e396_cube_embed_product I L hpair f F hzero hcomp p.1.val p.1.property
      (fun i => (p.2 i).val) (fun i => (p.2 i).property))
  rw [← Finset.univ_product_univ, ← Finset.univ_product_univ (α := I), Finset.expect_product,
    Finset.expect_product] at h
  simpa only [g, G', e396_interval_cube, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_coe, Nat.cast_mul, Nat.cast_pow, pow_succ' (_ : ℝ) (Fintype.card ι),
    div_pow, div_mul_div_comm] using h

                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_cyclic_ext (m : ℕ) (I : Finset ℤ) (f : ℤ → ℝ) (z : ZMod m) : ℝ :=
  ∑ x ∈ I, if (x : ZMod m) = z then f x else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_Ico_pair (m h : ℕ) (u : ℤ) (hm : 2*h ≤ m) :
    ∀ a ∈ Ico u (u+h), ∀ b ∈ Ico u (u+h), ∀ c ∈ Ico u (u+h), ∀ d ∈ Ico u (u+h),
      ((a+b : ℤ) : ZMod m) = ((c+d : ℤ) : ZMod m) → a+b = c+d := by
  intro a ha b hb c hc d hd he
  simp only [mem_Ico] at ha hb hc hd
  have he' : ((a+b-(u+u) : ℤ) : ZMod m) = ((c+d-(u+u) : ℤ) : ZMod m) := by
    rw [Int.cast_sub, Int.cast_sub, he]
  rw [ZMod.intCast_eq_intCast_iff', Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega)] at he'
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cyclic_ext_apply (m h : ℕ) (u : ℤ) (hm : 2*h ≤ m)
    (f : ℤ → ℝ) (x : ℤ) (hx : x ∈ Ico u (u+h)) :
    e396_cyclic_ext m (Ico u (u+h)) f x = f x := by
  unfold e396_cyclic_ext
  rw [Finset.sum_eq_single_of_mem x hx, ite_eq_left rfl]
  intro y hy hne
  apply ite_eq_right
  intro he
  apply hne
  have hsum := e396_Ico_pair m h u hm y hy x hx x hx x hx (by
    rw [Int.cast_add, Int.cast_add, he])
  exact add_right_cancel hsum

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cyclic_ext_support (m : ℕ) (I : Finset ℤ) (f : ℤ → ℝ)
    (z : ZMod m) (hz : e396_cyclic_ext m I f z ≠ 0) : ∃ x ∈ I, (x : ZMod m) = z := by
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  exact ⟨x, hx, by_contra (fun he => hne (ite_eq_right he))⟩

                                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cube_cyclic_interval (m h : ℕ) [NeZero m] (u : ℤ)
    (hh : 0 < h) (hm : 2*h ≤ m) (f : Finset ι → ℤ → ℝ) :
    (𝔼 n, 𝔼 t : ι → ZMod m, ∏ T ∈ (univ : Finset ι).powerset,
      e396_cyclic_ext m (Ico u (u+h)) (f T) (n + ∑ i ∈ T, t i)) =
      ((h : ℝ) / m) ^ (Fintype.card ι + 1) * e396_interval_cube ι (Ico u (u+h)) f := by
  let I := Ico u (u+h)
  have hI : I.Nonempty := ⟨u, by simp [I, hh]⟩
  have he := e396_cube_embed I hI (Int.castRingHom (ZMod m)).toAddMonoidHom
    (e396_Ico_pair m h u hm) f (fun T => e396_cyclic_ext m I (f T))
    (fun T => e396_cyclic_ext_support m I (f T))
    (fun T => e396_cyclic_ext_apply m h u hm (f T))
  have hcard : I.card = h := by simp [I, Int.card_Ico]
  rw [ZMod.card, hcard] at he
  exact he

                                                                                  
                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cyclic_test (m : ℕ) [NeZero m] (I : Finset ℤ) (hI : I.Nonempty)
    (f : ℤ → ℝ) (g : ZMod m → ℝ) :
    (𝔼 z, e396_cyclic_ext m I f z * g z) =
      (I.card : ℝ) / m * 𝔼 x ∈ I, f x * g x := by
  simp only [card_univ, Finset.expect_eq_sum_div_card,
    e396_cyclic_ext, ZMod.card, sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, ite_eq_left (mem_univ _)]
  have hcard : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hI.card_ne_zero
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  field_simp

                                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_interval_cube_mean (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (h : ℕ) (u : ℤ) (hh : 0 < h) (f : ℤ → ℝ) :
    |(1 / 2 : ℝ) * 𝔼 x ∈ Ico u (u+h), f x| ^ (2 ^ Fintype.card ι) ≤
      (1 / 2 : ℝ) ^ (Fintype.card ι + 1) *
        e396_interval_cube ι (Ico u (u+h)) (fun _ => f) := by
  let m := 2*h
  have : NeZero m := ⟨by unfold m; omega⟩
  let I := Ico u (u+h)
  have hI : I.Nonempty := ⟨u, by simp [I, hh]⟩
  have hcard : I.card = h := by simp [I, Int.card_Ico]
  have hr : (h : ℝ) / m = 1 / 2 := by
    unfold m
    push_cast
    have hne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
    field_simp
  let F := e396_cyclic_ext m I f
  have he := e396_cube_mean (fun (_ : ι) (a : ZMod m) => a) univ_nonempty F
  rw [card_univ, e396_dual_global univ (fun _ => F)] at he
  have he' := he.trans_eq (e396_cube_cyclic_interval (ι := ι) m h u hh le_rfl (fun _ => f))
  have hmean : (𝔼 z, F z) = (1 / 2 : ℝ) * 𝔼 x ∈ I, f x := by
    simpa only [mul_one, hcard, hr] using e396_cyclic_test m I hI f (fun _ => 1)
  rw [hmean, hr] at he'
  exact he'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_interval_cube_nonneg (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (h : ℕ) (u : ℤ) (hh : 0 < h) (f : ℤ → ℝ) :
    0 ≤ e396_interval_cube ι (Ico u (u+h)) (fun _ => f) := by
  have h₀ := e396_interval_cube_mean ι h u hh f
  have h₁ := (pow_nonneg (abs_nonneg _) _).trans h₀
  exact nonneg_of_mul_nonneg_right h₁ (by positivity)

                                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cyclic_ext_bound (m h : ℕ) (u : ℤ) (hm : 2*h ≤ m)
    (f : ℤ → ℝ) (hf : ∀ x, |f x| ≤ 1) (z : ZMod m) :
    |e396_cyclic_ext m (Ico u (u+h)) f z| ≤ 1 := by
  by_cases hz : e396_cyclic_ext m (Ico u (u+h)) f z = 0
  · simp [hz]
  obtain ⟨x, hx, rfl⟩ := e396_cyclic_ext_support _ _ _ _ hz
  rw [e396_cyclic_ext_apply m h u hm f x hx]
  exact hf x

                                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cyclic_box_test (m h : ℕ) [NeZero m] (u : ℤ) (hh : 0 < h) (hm : 2*h ≤ m)
    (g : (ι → ZMod m) → ℝ) :
    (𝔼 y : ι → ZMod m, (∏ i, e396_cyclic_ext m (Ico u (u+h)) (fun _ => 1) (y i)) * g y) =
      ((h : ℝ) / m) ^ Fintype.card ι *
        𝔼 y : ι → Ico u (u+h), g (fun i => (y i).val) := by
  let I := Ico u (u+h)
  have hI : I.Nonempty := ⟨u, by simp [I, hh]⟩
  have : Nonempty I := hI.to_subtype
  let e (y : ι → I) : ι → ZMod m := fun i => (y i).val
  have he : Injective e := by
    intro y z hyz
    funext i
    apply Subtype.ext
    have hi : ((y i).val : ZMod m) = (z i).val := congrFun hyz i
    have hsum := e396_Ico_pair m h u hm _ (y i).property _ (y i).property
      _ (z i).property _ (y i).property (by rw [Int.cast_add, Int.cast_add, hi])
    exact add_right_cancel hsum
  let a := e396_cyclic_ext m I (fun _ => 1)
  have hzero : ∀ y ∉ Set.range e, (∏ i, a (y i)) * g y = 0 := by
    intro y hy
    by_contra hn
    have h₀ := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hn)
    choose x hx ex using fun i => e396_cyclic_ext_support m I (fun _ => 1) (y i)
      (h₀ i (mem_univ i))
    exact hy ⟨(fun i => ⟨x i, hx i⟩), funext ex⟩
  have hcomp : ∀ y, g (e y) = (∏ i, a (e y i)) * g (e y) := by
    intro y
    have hones : ∀ i, a (e y i) = 1 :=
      fun i => e396_cyclic_ext_apply m h u hm (fun _ => 1) _ (y i).property
    simp only [hones, prod_const_one, one_mul]
  have hc : I.card = h := by simp [I, Int.card_Ico]
  have heq := e396_expect_extend e he (fun y => g (e y))
    (fun y => (∏ i, a (y i)) * g y) hzero hcomp
  simp only [Fintype.card_fun, Fintype.card_coe, ZMod.card, hc, Nat.cast_pow, ← div_pow] at heq
  exact heq

                                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_interval_dual (s : Finset ι) (h : ℕ) (g : Finset ι → ℤ → ℝ)
    (x : ℤ) : ℝ :=
  𝔼 y : ι → Ico (0 : ℤ) h, ∏ T ∈ s.powerset.erase ∅, g T (x + ∑ i ∈ T, (y i).val)

omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_interval_corner (h : ℕ) (u x : ℤ) (hx : x ∈ Ico u (u+h))
    (y : ι → Ico (0 : ℤ) h) (T : Finset ι) :
    x + (∑ i ∈ T, (y i).val) ∈ Ico u (u + ↑((Fintype.card ι + 1) * h)) := by
  have h₀ : 0 ≤ ∑ i ∈ T, (y i).val :=
    sum_nonneg fun i _ => (mem_Ico.mp (y i).property).1
  have h₁ : (∑ i ∈ T, (y i).val) ≤ ∑ _ ∈ T, (h : ℤ) :=
    sum_le_sum fun i _ => (mem_Ico.mp (y i).property).2.le
  have h₂ : (T.card : ℤ) * h ≤ (Fintype.card ι : ℤ) * h := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast T.card_le_univ) (by positivity)
  rw [sum_const, nsmul_eq_mul] at h₁
  rw [mem_Ico] at hx ⊢
  push_cast
  rw [add_mul, one_mul]
  omega

                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cyclic_dual_eval (m h : ℕ) [NeZero m] (u : ℤ) (hh : 0 < h)
    (hm : 2 * ((Fintype.card ι + 1) * h) ≤ m)
    (s : Finset ι) (g : Finset ι → ℤ → ℝ) (x : ℤ) (hx : x ∈ Ico u (u+h)) :
    (𝔼 y : ι → ZMod m,
       (∏ i, e396_cyclic_ext m (Ico (0 : ℤ) h) (fun _ => 1) (y i)) *
       ∏ T ∈ s.powerset.erase ∅, e396_cyclic_ext m
         (Ico u (u + ↑((Fintype.card ι + 1) * h))) (g T) (x + ∑ i ∈ T, y i)) =
      ((h : ℝ) / m) ^ Fintype.card ι * e396_interval_dual s h g x := by
  have hm' : 2*h ≤ m := by rw [Nat.add_mul, one_mul] at hm; omega
  have hb := e396_cyclic_box_test m h 0 hh hm' (fun y : ι → ZMod m =>
    ∏ T ∈ s.powerset.erase ∅, e396_cyclic_ext m
      (Ico u (u + ↑((Fintype.card ι + 1) * h))) (g T) (x + ∑ i ∈ T, y i))
  rw [zero_add (h : ℤ)] at hb
  rw [hb]
  congr 1
  unfold e396_interval_dual
  apply Finset.expect_congr rfl
  intro y _
  apply Finset.prod_congr rfl
  intro T _
  simpa only [Int.cast_add, Int.cast_sum] using
    e396_cyclic_ext_apply m _ u hm (g T) _ (e396_interval_corner h u x hx y T)

                                                                             
                                                                                    
                                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_interval_dual_product [Nontrivial ι] {κ : Type*} [Fintype κ]
    (h : ℕ) (u : ℤ) (hh : 0 < h) (s : κ → Finset ι) (f : ℤ → ℝ)
    (g : κ → Finset ι → ℤ → ℝ)
    (hg : ∀ j, ∀ T ∈ (s j).powerset.erase ∅, ∀ z, |g j T z| ≤ 1) :
    let c := (2 * ((Fintype.card ι : ℝ) + 1))⁻¹
    |c * ((c ^ Fintype.card ι) ^ Fintype.card κ *
      (𝔼 x ∈ Ico u (u+h), f x * ∏ j, e396_interval_dual (s j) h (g j) x))| ^
       (2 ^ Fintype.card ι) ≤
      c ^ (Fintype.card ι + 1) * e396_interval_cube ι (Ico u (u+h)) (fun _ => f) := by
  intro c
  let l := (Fintype.card ι + 1) * h
  let m := 2 * l
  have hm : 2*h ≤ m := by unfold m l; rw [Nat.add_mul, one_mul]; omega
  have : NeZero m := ⟨by omega⟩
  have hc : (h : ℝ) / m = c := by
    unfold m l c
    push_cast
    have hne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
    field_simp
  let I := Ico u (u+h)
  let J := Ico (0 : ℤ) h
  let K := Ico u (u+l)
  have hI : I.Nonempty := ⟨u, by simp [I, hh]⟩
  have ic : I.card = h := by simp [I, Int.card_Ico]
  let a := e396_cyclic_ext m J (fun _ => 1)
  let F := e396_cyclic_ext m I f
  let G' (j : κ) (T : Finset ι) := e396_cyclic_ext m K (g j T)
  have ha : ∀ z, |a z| ≤ 1 := by
    simpa only [zero_add] using e396_cyclic_ext_bound m h 0 hm (fun _ => 1) (by simp)
  have hG : ∀ j, ∀ T ∈ (s j).powerset.erase ∅, ∀ z, |G' j T z| ≤ 1 :=
    fun j T hT => e396_cyclic_ext_bound m l u le_rfl (g j T) (hg j T hT)
  let b (z : ZMod m) (j : κ) := 𝔼 y : ι → ZMod m, (∏ i, a (y i)) *
    ∏ T ∈ (s j).powerset.erase ∅, G' j T (z + ∑ i ∈ T, y i)
  have hb : ∀ x ∈ I, ∀ j, b x j = c ^ Fintype.card ι *
      e396_interval_dual (s j) h (g j) x := by
    intro x hx j
    have he := e396_cyclic_dual_eval m h u hh le_rfl (s j) (g j) x hx
    rw [hc] at he
    exact he
  have htest := e396_cyclic_test m I hI f (fun z => ∏ j, b z j)
  rw [ic, hc] at htest
  have hpair : (𝔼 z, F z * ∏ j, b z j) =
      c * ((c ^ Fintype.card ι) ^ Fintype.card κ *
        (𝔼 x ∈ I, f x * ∏ j, e396_interval_dual (s j) h (g j) x)) := by
    refine htest.trans ?_
    congr 1
    rw [mul_expect]
    apply Finset.expect_congr rfl
    intro x hx
    simp only [hb x hx, prod_mul_distrib, prod_const, card_univ]
    ring
  have hglobal := e396_global_dual_product s (fun _ => AddMonoidHom.id (ZMod m))
    F (fun _ _ => a) G' (fun _ _ => ha) hG
  have hrhs := e396_cube_cyclic_interval (ι := ι) m h u hh hm (fun _ => f)
  rw [hc] at hrhs
  rw [← hpair]
  exact hglobal.trans_eq hrhs

end
end

               
section
open scoped BigOperators
open Finset Function

section

                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_expect_coe {α : Type*} (I : Finset α) (f : α → ℝ) :
    (𝔼 x : I, f x.val) = 𝔼 x ∈ I, f x := by
  simp only [Finset.expect_eq_sum_div_card, card_univ, Fintype.card_coe, Finset.sum_coe_sort]

                                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_expect_interval_shift (L : ℕ) (r : ℤ) (hr : 0 ≤ r)
    (f : ℤ → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |(𝔼 x : Ico (0 : ℤ) L, f x.val) - (𝔼 x : Ico (0 : ℤ) L, f (x.val + r))| ≤
      2 * (r : ℝ) / L := by
  have split : ∀ a b : ℤ, 0 ≤ a → a ≤ b →
      (∑ i ∈ Ico 0 a, f i) + (∑ i ∈ Ico a b, f i) = ∑ i ∈ Ico 0 b, f i := by
    intro a b ha hb
    rw [← sum_union (Ico_disjoint_Ico_consecutive 0 a b), Ico_union_Ico_eq_Ico ha hb]
  have hdiff : (∑ i ∈ Ico (0 : ℤ) L, f i) - (∑ i ∈ Ico r (L+r), f i) =
      (∑ i ∈ Ico 0 r, f i) - ∑ i ∈ Ico (L : ℤ) (L+r), f i := by
    have h₀ := split L (L+r) (by omega) (by omega)
    have h₁ := split r (L+r) hr (by omega)
    linarith
  have hbound : ∀ a : ℤ, |∑ i ∈ Ico a (a+r), f i| ≤ (r : ℝ) := by
    intro a
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h := Finset.sum_le_sum (s := Ico a (a+r)) (fun i _ => hf i)
    simp only [sum_const, nsmul_eq_mul, mul_one, Int.card_Ico, add_sub_cancel_left] at h
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hr] at h
    exact h
  rw [e396_expect_coe _ f, e396_expect_coe _ (fun x => f (x+r)),
    Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, ← sub_div, abs_div,
    sum_Ico_add', zero_add, hdiff, Int.card_Ico,
    sub_zero, Int.toNat_natCast, abs_of_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h₀ := hbound 0
  rw [zero_add] at h₀
  calc
    _ ≤ |∑ i ∈ Ico 0 r, f i| + |∑ i ∈ Ico (L : ℤ) (L+r), f i| := abs_sub _ _
    _ ≤ (r : ℝ) + r := add_le_add h₀ (hbound L)
    _ = _ := by ring

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]

                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_update_avg_scalar (i : ι) (f : (ι → α) → ℝ) :
    (𝔼 x : ι → α, 𝔼 t : α, f (update x i t)) = 𝔼 x, f x := by
  let σ : ((ι → α) × α) → ((ι → α) × α) := fun p => (update p.1 i p.2, p.1 i)
  have hs : Involutive σ := by
    rintro ⟨x, y⟩
    simp [σ]
  have h := Fintype.expect_bijective σ hs.bijective
    (fun p => f (update p.1 i p.2)) (fun p => f p.1) (fun _ => rfl)
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_product] at h
  simpa only [Fintype.expect_const] using h

                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_box_shift_aux (L : ℕ) (hL : 0 < L)
    (f : (ι → ℤ) → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (r : ι → ℤ) (hr : ∀ i, 0 ≤ r i) (S : Finset ι) :
    |(𝔼 x : ι → Ico (0 : ℤ) L, f (fun i => (x i).val)) -
      (𝔼 x : ι → Ico (0 : ℤ) L, f (fun i => (x i).val + if i ∈ S then r i else 0))| ≤
      ∑ i ∈ S, 2 * (r i : ℝ) / L := by
  have : Nonempty (Ico (0 : ℤ) L) := ⟨⟨0, by simp [hL]⟩⟩
  let F (T : Finset ι) (x : ι → Ico (0 : ℤ) L) :=
    f (fun i => (x i).val + if i ∈ T then r i else 0)
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi, add_comm]
    refine (abs_sub_le _ (𝔼 x, F S x) _).trans (add_le_add ih ?_)
    change |(𝔼 x, F S x) - 𝔼 x, F (insert i S) x| ≤ _
    rw [← e396_update_avg_scalar i (F S), ← e396_update_avg_scalar i (F (insert i S)),
      ← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le univ_nonempty ?_)
    intro x _
    let g (t : ℤ) := f (update (fun j => (x j).val + if j ∈ S then r j else 0) i t)
    have h₀ : ∀ t, F S (update x i t) = g t.val := by
      intro t
      dsimp only [F, g]
      congr 1
      funext j
      by_cases hj : j = i <;> simp [hj, hi]
    have h₁ : ∀ t, F (insert i S) (update x i t) = g (t.val + r i) := by
      intro t
      dsimp only [F, g]
      congr 1
      funext j
      by_cases hj : j = i <;> simp [hj]
    simp only [h₀, h₁]
    exact e396_expect_interval_shift L (r i) (hr i) g (fun _ => hf _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_box_shift (L h : ℕ) (hL : 0 < L)
    (f : (ι → ℤ) → ℝ) (hf : ∀ x, |f x| ≤ 1) (r : ι → Ico (0 : ℤ) h) :
    |(𝔼 x : ι → Ico (0 : ℤ) L, f (fun i => (x i).val)) -
      (𝔼 x : ι → Ico (0 : ℤ) L, f (fun i => (x i).val + (r i).val))| ≤
      (Fintype.card ι : ℝ) * (2 * h / L) := by
  have he := e396_box_shift_aux L hL f hf (fun i => (r i).val)
    (fun i => (mem_Ico.mp (r i).property).1) univ
  simp only [mem_univ, ite_true] at he
  refine he.trans ?_
  calc
    _ ≤ ∑ _ : ι, (2 : ℝ) * h / L := by
      apply Finset.sum_le_sum
      intro i _
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast (mem_Ico.mp (r i).property).2.le
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_expect_dist_const (a : ℝ) (g : α → ℝ) (δ : ℝ)
    (h : ∀ x, |a - g x| ≤ δ) : |a - 𝔼 x, g x| ≤ δ := by
  rw [← Fintype.expect_const (ι := α) a, ← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le univ_nonempty (fun x _ => h x))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_interval_dual_bound (s : Finset ι) (h : ℕ) (hh : 0 < h)
    (g : Finset ι → ℤ → ℝ) (hg : ∀ T ∈ s.powerset.erase ∅, ∀ z, |g T z| ≤ 1) (x : ℤ) :
    |e396_interval_dual s h g x| ≤ 1 := by
  have : Nonempty (Ico (0 : ℤ) h) := ⟨⟨0, by simp [hh]⟩⟩
  unfold e396_interval_dual
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le univ_nonempty ?_)
  intro y _
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun T hT => hg T hT _)

                                                                              
                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_interval_dual_localize (s : Finset ι) (L h : ℕ) (hL : 0 < L) (hh : 0 < h)
    (g : Finset ι → ℤ → ℝ) (hg : ∀ T ∈ s.powerset.erase ∅, ∀ z, |g T z| ≤ 1) (x : ℤ) :
    |e396_interval_dual s L g x -
       𝔼 r : ι → Ico (0 : ℤ) L, e396_interval_dual s h
          (fun T z => g T (z + ∑ i ∈ T, (r i).val)) x| ≤
      (Fintype.card ι : ℝ) * (2 * h / L) := by
  have : Nonempty (Ico (0 : ℤ) h) := ⟨⟨0, by simp [hh]⟩⟩
  let F (y : ι → ℤ) := ∏ T ∈ s.powerset.erase ∅, g T (x + ∑ i ∈ T, y i)
  have hb : ∀ y, |F y| ≤ 1 := by
    intro y
    unfold F
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun T hT => hg T hT _)
  unfold e396_interval_dual
  rw [Finset.expect_comm]
  apply e396_expect_dist_const
  intro y
  have he := e396_box_shift L h hL F hb y
  simpa only [F, sum_add_distrib, add_assoc, add_comm, add_left_comm] using he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_prod_diff {δ : Type*} (D : Finset δ) (a b : δ → ℝ)
    (ha : ∀ j, |a j| ≤ 1) (hb : ∀ j, |b j| ≤ 1) :
    |(∏ j ∈ D, a j) - ∏ j ∈ D, b j| ≤ ∑ j ∈ D, |a j - b j| := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert j D hj ih =>
    rw [prod_insert hj, prod_insert hj, sum_insert hj]
    refine (abs_sub_le _ (b j * ∏ i ∈ D, a i) _).trans (add_le_add ?_ ?_)
    · rw [← sub_mul, abs_mul, Finset.abs_prod]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => ha i))
    · rw [← mul_sub, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hb j)).trans ih

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_prod_expect_pi {β : ι → Type*} [∀ i, Fintype (β i)]
    (f : ∀ i, β i → ℝ) :
    (∏ i, 𝔼 a, f i a) = 𝔼 x : ∀ i, β i, ∏ i, f i (x i) := by
  simp only [Fintype.expect_eq_sum_div_card, Finset.prod_div_distrib, Fintype.prod_sum,
    Fintype.card_pi, Nat.cast_prod]

                                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_test_dist {β : Type*} (I : Finset β) (f a b : β → ℝ) (δ : ℝ)
    (h : ∀ x, |a x - b x| ≤ δ) :
    max 0 (|𝔼 x ∈ I, f x * a x| - δ * (𝔼 x ∈ I, |f x|)) ≤ |𝔼 x ∈ I, f x * b x| := by
  have h₀ : |(𝔼 x ∈ I, f x * a x) - 𝔼 x ∈ I, f x * b x| ≤ δ * (𝔼 x ∈ I, |f x|) := by
    rw [← Finset.expect_sub_distrib, Finset.mul_expect]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect ?_)
    intro x _
    rw [← mul_sub, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h x) (abs_nonneg _)
  have h₁ := abs_sub_le (𝔼 x ∈ I, f x * a x) (𝔼 x ∈ I, f x * b x) 0
  simp only [sub_zero] at h₁
  exact max_le (abs_nonneg _) (by linarith)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_expect_pow_abs (f : α → ℝ) (k : ℕ) :
    |𝔼 x, f x| ^ (2 ^ k) ≤ 𝔼 x, |f x| ^ (2 ^ k) :=
  (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_expect_le _ _) _).trans
    (e396_expect_pow_two (fun x => |f x|) k)

                                                                          
                                                                            
                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_interval_dual_product_arbitrary [Nontrivial ι] {κ : Type*} [Fintype κ]
    (h : ℕ) (u : ℤ) (hh : 0 < h) (s : κ → Finset ι) (L : κ → ℕ) (hL : ∀ j, 0 < L j)
    (f : ℤ → ℝ) (g : κ → Finset ι → ℤ → ℝ)
    (hg : ∀ j, ∀ T ∈ (s j).powerset.erase ∅, ∀ z, |g j T z| ≤ 1) :
    let c := (2 * ((Fintype.card ι : ℝ) + 1))⁻¹
    let δ := ∑ j, (Fintype.card ι : ℝ) * (2 * h / L j)
    let I := Ico u (u+h)
    (c * ((c ^ Fintype.card ι) ^ Fintype.card κ *
      max 0 (|𝔼 x ∈ I, f x * ∏ j, e396_interval_dual (s j) (L j) (g j) x| -
        δ * (𝔼 x ∈ I, |f x|)))) ^ (2 ^ Fintype.card ι) ≤
      c ^ (Fintype.card ι + 1) * e396_interval_cube ι I (fun _ => f) := by
  classical
  intro c δ I
  let R (j : κ) := ι → Ico (0 : ℤ) (L j)
  have : ∀ j, Nonempty (R j) := fun j => ⟨fun _ => ⟨0, by simp [hL j]⟩⟩
  let A (j : κ) (x : ℤ) := e396_interval_dual (s j) (L j) (g j) x
  let G (j : κ) (r : R j) (T : Finset ι) (z : ℤ) := g j T (z + ∑ i ∈ T, (r i).val)
  let B (j : κ) (x : ℤ) := 𝔼 r : R j, e396_interval_dual (s j) h (G j r) x
  have hG : ∀ j r, ∀ T ∈ (s j).powerset.erase ∅, ∀ z, |G j r T z| ≤ 1 :=
    fun j _ T hT _ => hg j T hT _
  have hA : ∀ j x, |A j x| ≤ 1 :=
    fun j => e396_interval_dual_bound (s j) (L j) (hL j) (g j) (hg j)
  have hB : ∀ j x, |B j x| ≤ 1 := by
    intro j x
    unfold B
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le univ_nonempty ?_)
    exact fun r _ => e396_interval_dual_bound (s j) h hh _ (hG j r) x
  have hdiff : ∀ x, |(∏ j, A j x) - ∏ j, B j x| ≤ δ := by
    intro x
    refine (e396_prod_diff univ (fun j => A j x) (fun j => B j x)
      (fun j => hA j x) (fun j => hB j x)).trans ?_
    exact Finset.sum_le_sum fun j _ =>
      e396_interval_dual_localize (s j) (L j) h (hL j) hh (g j) (hg j) x
  have htest := e396_test_dist I f (fun x => ∏ j, A j x) (fun x => ∏ j, B j x) δ hdiff
  let b (r : ∀ j, R j) := 𝔼 x ∈ I, f x * ∏ j, e396_interval_dual (s j) h (G j (r j)) x
  have he : (𝔼 x ∈ I, f x * ∏ j, B j x) = 𝔼 r, b r := by
    unfold b
    rw [Finset.expect_comm univ I]
    apply Finset.expect_congr rfl
    intro x _
    unfold B
    rw [e396_prod_expect_pi, mul_expect]
  have hc : 0 ≤ c := by unfold c; positivity
  have hd : 0 ≤ (c ^ Fintype.card ι) ^ Fintype.card κ := by positivity
  rw [he] at htest
  refine (pow_le_pow_left₀ (mul_nonneg hc (mul_nonneg hd (le_max_left 0 _)))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htest hd) hc) _).trans ?_
  rw [← abs_of_nonneg hd, ← abs_mul, ← abs_of_nonneg hc, ← abs_mul]
  simp only [mul_expect, abs_of_nonneg hc]
  refine (e396_expect_pow_abs _ _).trans ?_
  apply Finset.expect_le univ_nonempty
  intro r _
  exact e396_interval_dual_product h u hh s f (fun j => G j (r j)) (fun j => hG j (r j))

end
end

                  
section
open scoped BigOperators
open Finset Function

section

                                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_unique_prob {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p]
    (hp : ∀ a b, p a → p b → a = b) :
    (𝔼 a, if p a then (1 : ℝ) else 0) ≤ 1 / Fintype.card A := by
  rw [Fintype.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases h : ∃ a, p a
  · obtain ⟨a, ha⟩ := h
    rw [sum_eq_single_of_mem a (mem_univ _), ite_eq_left ha]
    exact fun b _ hb => ite_eq_right (fun h' => hb (hp b a h' ha))
  · push Not at h
    simp [h]

variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup H] [DecidableEq H]

omit [Fintype ι] [DecidableEq H] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_vertex_update (I : Finset H) (x : H) (y : ι → I) (i : ι) (t : I)
    (T : Finset ι) :
    e396_vertex x (fun j => (update y i t j).val) T =
      e396_vertex x (fun j => (y j).val) (T.erase i) +
        (if i ∈ T then t.val - x else 0) := by
  have he : (∑ j ∈ T.erase i, ((update y i t j).val - x)) =
      ∑ j ∈ T.erase i, ((y j).val - x) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [update_of_ne (mem_erase.mp hj).1]
  unfold e396_vertex
  by_cases hi : i ∈ T
  · rw [← sum_erase_add _ (fun j => (update y i t j).val - x) hi, he, update_self,
      ite_eq_left hi, add_assoc]
  · rw [erase_eq_of_notMem hi] at he ⊢
    rw [ite_eq_right hi, add_zero, he]

                                                                                 
                                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_vertex_collision_aux (I : Finset H) (hI : I.Nonempty) (x : H)
    (T U : Finset ι) (i : ι) (hi : i ∈ T) (hi' : i ∉ U) :
    (𝔼 y : ι → I, if e396_vertex x (fun j => (y j).val) T =
      e396_vertex x (fun j => (y j).val) U then (1 : ℝ) else 0) ≤ 1 / I.card := by
  have : Nonempty I := hI.to_subtype
  rw [← e396_update_avg_scalar i]
  apply Finset.expect_le univ_nonempty
  intro y _
  rw [← Fintype.card_coe]
  apply e396_unique_prob
  intro a b ha hb
  simp only [e396_vertex_update, ite_eq_left hi, ite_eq_right hi', add_zero] at ha hb
  exact Subtype.ext (sub_left_inj.mp (add_left_cancel (ha.trans hb.symm)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_vertex_collision (I : Finset H) (hI : I.Nonempty) (x : H)
    (T U : Finset ι) :
    (𝔼 y : ι → I, if T ≠ U ∧ e396_vertex x (fun j => (y j).val) T =
      e396_vertex x (fun j => (y j).val) U then (1 : ℝ) else 0) ≤ 1 / I.card := by
  by_cases he : T = U
  · simp [he]
  simp only [he, ne_eq, not_false_eq_true, true_and]
  by_cases h : T ⊆ U
  · have h' : ¬U ⊆ T := fun h' => he (Subset.antisymm h h')
    obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp h'
    simpa only [eq_comm] using e396_vertex_collision_aux I hI x U T i hi hi'
  · obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp h
    exact e396_vertex_collision_aux I hI x T U i hi hi'

                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_collision (v : Finset ι → H) : ℝ :=
  ∑ T ∈ (univ : Finset ι).powerset, ∑ U ∈ (univ : Finset ι).powerset,
    if T ≠ U ∧ v T = v U then (1 : ℝ) else 0

omit [AddCommGroup H] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_collision_nonneg (v : Finset ι → H) : 0 ≤ e396_collision v := by
  unfold e396_collision
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> norm_num

omit [AddCommGroup H] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_collision_ge_one (v : Finset ι → H) (h : ¬ Injective v) :
    1 ≤ e396_collision v := by
  unfold Injective at h
  push Not at h
  obtain ⟨T, U, he, hn⟩ := h
  unfold e396_collision
  refine le_trans ?_ (Finset.single_le_sum (f := fun T =>
    ∑ W ∈ (univ : Finset ι).powerset, if T ≠ W ∧ v T = v W then (1 : ℝ) else 0)
    (fun _ _ => Finset.sum_nonneg (fun _ _ => by split <;> norm_num))
    (show T ∈ (univ : Finset ι).powerset by simp))
  refine le_trans ?_ (Finset.single_le_sum (f := fun W =>
    if T ≠ W ∧ v T = v W then (1 : ℝ) else 0)
    (fun _ _ => by split <;> norm_num)
    (show U ∈ (univ : Finset ι).powerset by simp))
  rw [ite_eq_left ⟨hn, he⟩]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_collision_mean (I : Finset H) (hI : I.Nonempty) (x : H) :
    (𝔼 y : ι → I, e396_collision (e396_vertex x (fun i => (y i).val))) ≤
      ((2 : ℝ) ^ Fintype.card ι) ^ 2 / I.card := by
  unfold e396_collision
  simp only [Finset.expect_sum_comm]
  calc
    _ ≤ ∑ _ ∈ (univ : Finset ι).powerset, ∑ _ ∈ (univ : Finset ι).powerset,
        (1 : ℝ) / I.card :=
      Finset.sum_le_sum fun T _ => Finset.sum_le_sum fun U _ => e396_vertex_collision I hI x T U
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, card_powerset, card_univ, Nat.cast_pow, Nat.cast_ofNat]
      ring

variable {Ω : Type*}

                                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_map_expect {A : Type*} (E : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (D : Finset A) (f : A → Ω → ℝ) :
    E (fun ω => 𝔼 x ∈ D, f x ω) = 𝔼 x ∈ D, E (f x) := by
  have he : (fun ω => 𝔼 x ∈ D, f x ω) =
      (D.card : ℝ)⁻¹ • (∑ x ∈ D, f x) := by
    funext ω
    simp only [Finset.expect_eq_sum_div_card, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      div_eq_inv_mul]
  rw [he, map_smul, map_sum, smul_eq_mul, Finset.expect_eq_sum_div_card, div_eq_inv_mul]

                                                                              
                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cube_from_distinct (ι : Type*) [Fintype ι] [DecidableEq ι]
    (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (I : Finset H) (hI : I.Nonempty) (f : Ω → H → ℝ)
    (M η : ℝ) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hb : ∀ v : Finset ι → H, (∀ T, v T ∈ I) →
      E (fun ω => ∏ T, f ω (v T)) ≤ M)
    (hd : ∀ v : Finset ι → H, (∀ T, v T ∈ I) → Injective v →
      E (fun ω => ∏ T, f ω (v T)) ≤ η) :
    E (fun ω => e396_interval_cube ι I (fun _ => f ω)) ≤
      η + M * (((2 : ℝ) ^ Fintype.card ι) ^ 2 / I.card) := by
  have : Nonempty I := hI.to_subtype
  let g (v : Finset ι → H) := E (fun ω => ∏ T, if v T ∈ I then f ω (v T) else 0)
  have hg : ∀ v, g v ≤ η + M * e396_collision v := by
    intro v
    have h₀ := mul_nonneg hM (e396_collision_nonneg v)
    by_cases hv : ∀ T, v T ∈ I
    · have he : g v = E (fun ω => ∏ T, f ω (v T)) := by
        simp only [g, ite_eq_left (hv _)]
      rw [he]
      by_cases hi : Injective v
      · exact (hd v hv hi).trans (le_add_of_nonneg_right h₀)
      · exact (hb v hv).trans ((le_mul_of_one_le_right hM
          (e396_collision_ge_one v hi)).trans (le_add_of_nonneg_left hη))
    · push Not at hv
      obtain ⟨T, hT⟩ := hv
      have he : (fun ω => ∏ U, if v U ∈ I then f ω (v U) else 0) = 0 := by
        funext ω
        exact Finset.prod_eq_zero (mem_univ T) (ite_eq_right hT)
      unfold g
      rw [he, map_zero]
      exact add_nonneg hη h₀
  unfold e396_interval_cube
  simp only [powerset_univ]
  rw [e396_map_expect]
  apply Finset.expect_le univ_nonempty
  intro x _
  rw [e396_map_expect]
  have he := Finset.expect_le_expect (s := univ) (fun (y : ι → I) _ =>
    hg (e396_vertex x.val (fun i => (y i).val)))
  refine he.trans ?_
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (e396_collision_mean I hI x.val) hM)

                                                                            
                                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_linear_pow_two (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (hmono : Monotone E) (hone : E 1 = 1)
    (f : Ω → ℝ) (k : ℕ) :
    E f ^ (2 ^ k) ≤ E (fun ω => f ω ^ (2 ^ k)) := by
  have hsq : ∀ g, E g ^ 2 ≤ E (fun ω => g ω ^ 2) := by
    intro g
    have hp : (0 : Ω → ℝ) ≤
        (fun ω => g ω ^ 2) - (2 * E g) • g + (E g ^ 2) • (1 : Ω → ℝ) := by
      intro ω
      simp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
        smul_eq_mul, mul_one]
      nlinarith [sq_nonneg (g ω - E g)]
    have he := hmono hp
    rw [map_zero, map_add, map_sub, map_smul, map_smul, hone, smul_eq_mul, smul_eq_mul] at he
    linarith
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ' (2 : ℕ) k, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) (hsq f) (2 ^ k)).trans (ih (fun ω => f ω ^ 2))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_linear_abs (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (hmono : Monotone E) (f : Ω → ℝ) :
    |E f| ≤ E (fun ω => |f ω|) := by
  have hneg : E (-f) ≤ E (fun ω => |f ω|) := hmono (fun ω => neg_le_abs (f ω))
  rw [map_neg] at hneg
  exact abs_le.mpr ⟨neg_le.mp hneg, hmono (fun ω => le_abs_self _)⟩

                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_linear_loss (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (hmono : Monotone E) (hone : E 1 = 1)
    (a b U : Ω → ℝ) (C D δ : ℝ) (hC : 0 ≤ C) (k : ℕ)
    (h : ∀ ω, (C * max 0 (|a ω| - δ * b ω)) ^ (2 ^ k) ≤ D * U ω) :
    (C * max 0 (|E a| - δ * E b)) ^ (2 ^ k) ≤ D * E U := by
  let g (ω : Ω) := max 0 (|a ω| - δ * b ω)
  have hg : max 0 (|E a| - δ * E b) ≤ E g := by
    apply max_le
    · rw [← map_zero E]
      exact hmono (fun _ => le_max_left _ _)
    · have h₀ : E ((fun ω => |a ω|) - δ • b) ≤ E g := hmono (fun _ => le_max_right _ _)
      rw [map_sub, map_smul, smul_eq_mul] at h₀
      exact (sub_le_sub (e396_linear_abs E hmono a) le_rfl).trans h₀
  have hc : C * max 0 (|E a| - δ * E b) ≤ E (C • g) := by
    rw [map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hg hC
  refine (pow_le_pow_left₀ (mul_nonneg hC (le_max_left 0 _)) hc _).trans ?_
  refine (e396_linear_pow_two E hmono hone _ k).trans ?_
  rw [← smul_eq_mul, ← map_smul]
  exact hmono h

                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_average_dual_test [Nontrivial ι] {κ : Type*} [Fintype κ]
    (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (hmono : Monotone E) (hone : E 1 = 1)
    (h : ℕ) (u : ℤ) (hh : 0 < h) (s : κ → Finset ι) (L : κ → ℕ) (hL : ∀ j, 0 < L j)
    (f : Ω → ℤ → ℝ) (g : Ω → κ → Finset ι → ℤ → ℝ)
    (hg : ∀ ω j, ∀ T ∈ (s j).powerset.erase ∅, ∀ z, |g ω j T z| ≤ 1) :
    let c := (2 * ((Fintype.card ι : ℝ) + 1))⁻¹
    let δ := ∑ j, (Fintype.card ι : ℝ) * (2 * h / L j)
    let I := Ico u (u+h)
    ((c * (c ^ Fintype.card ι) ^ Fintype.card κ) *
      max 0 (|E (fun ω => 𝔼 x ∈ I, f ω x * ∏ j,
        e396_interval_dual (s j) (L j) (g ω j) x)| -
        δ * E (fun ω => 𝔼 x ∈ I, |f ω x|))) ^ (2 ^ Fintype.card ι) ≤
      c ^ (Fintype.card ι + 1) * E (fun ω => e396_interval_cube ι I (fun _ => f ω)) := by
  intro c δ I
  apply e396_linear_loss E hmono hone
  · unfold c; positivity
  · intro ω
    rw [mul_assoc]
    exact e396_interval_dual_product_arbitrary h u hh s L hL (f ω) (g ω) (hg ω)

                                                                              
                                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_distinct_correlation [Nontrivial ι] {κ : Type*} [Fintype κ]
    (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (hmono : Monotone E) (hone : E 1 = 1)
    (h : ℕ) (u : ℤ) (hh : 0 < h) (s : κ → Finset ι) (L : κ → ℕ) (hL : ∀ j, 0 < L j)
    (f : Ω → ℤ → ℝ) (g : Ω → κ → Finset ι → ℤ → ℝ)
    (hg : ∀ ω j, ∀ T ∈ (s j).powerset.erase ∅, ∀ z, |g ω j T z| ≤ 1)
    (M η : ℝ) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hb : ∀ v : Finset ι → ℤ, (∀ T, v T ∈ Ico u (u+h)) →
      E (fun ω => ∏ T, f ω (v T)) ≤ M)
    (hd : ∀ v : Finset ι → ℤ, (∀ T, v T ∈ Ico u (u+h)) → Injective v →
      E (fun ω => ∏ T, f ω (v T)) ≤ η) :
    let c := (2 * ((Fintype.card ι : ℝ) + 1))⁻¹
    let δ := ∑ j, (Fintype.card ι : ℝ) * (2 * h / L j)
    let I := Ico u (u+h)
    ((c * (c ^ Fintype.card ι) ^ Fintype.card κ) *
      max 0 (|E (fun ω => 𝔼 x ∈ I, f ω x * ∏ j,
        e396_interval_dual (s j) (L j) (g ω j) x)| -
        δ * E (fun ω => 𝔼 x ∈ I, |f ω x|))) ^ (2 ^ Fintype.card ι) ≤
      c ^ (Fintype.card ι + 1) * (η + M * (((2 : ℝ) ^ Fintype.card ι) ^ 2 / h)) := by
  intro c δ I
  have hI : I.Nonempty := ⟨u, by simp [I, hh]⟩
  have hic : I.card = h := by simp [I, Int.card_Ico]
  have he := e396_cube_from_distinct ι E I hI f M η hM hη hb hd
  rw [hic] at he
  exact (e396_average_dual_test E hmono hone h u hh s L hL f g hg).trans
    (mul_le_mul_of_nonneg_left he (by positivity))

end
end

                   
section
open scoped BigOperators
open Finset Function Filter Topology

section

variable {β Ω ι : Type*} [Fintype ι] [DecidableEq ι]

                                                                              
                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_decay_pow (l : Filter β) (a : β → ℝ) (b err : ℕ → β → ℝ)
    (C D M Q : ℝ) (hC : 0 < C) (hD : 0 < D) (R : ℕ)
    (hshift : ∀ h : ℕ, 0 < h → Tendsto (fun X => a X - b h X) l (𝓝 0))
    (herr : ∀ h : ℕ, 0 < h → Tendsto (err h) l (𝓝 0))
    (hbound : ∀ h : ℕ, 0 < h → ∀ η : ℝ, 0 < η → ∀ᶠ X in l,
      (C * max 0 (|b h X| - err h X)) ^ R ≤ D * (η + M * (Q / h))) :
    Tendsto a l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := (C * (ε/3)) ^ R / D / 2
  have hη : 0 < η := by unfold η; positivity
  have ht : Tendsto (fun h : ℕ => M * (Q / h)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_const_nhds (x := M)).mul
        ((tendsto_const_nhds (x := Q)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))))
  obtain ⟨h, hh, hq⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (ht.eventually (gt_mem_nhds hη))).exists
  have htarget : D * (η + η) = (C * (ε/3)) ^ R := by
    unfold η
    field_simp
    ring
  have hsmall : D * (η + M * (Q / h)) < (C * (ε/3)) ^ R := by
    rw [← htarget]
    exact mul_lt_mul_of_pos_left (add_lt_add_right hq η) hD
  have hthird : (0 : ℝ) < ε / 3 := by positivity
  filter_upwards [hbound h hh η hη,
    Metric.tendsto_nhds.mp (hshift h hh) (ε/3) hthird,
    (herr h hh).eventually (gt_mem_nhds hthird)] with X hb hs he
  rw [Real.dist_eq, sub_zero] at hs ⊢
  by_contra! hbad
  have hb' : ε / 3 ≤ max 0 (|b h X| - err h X) := by
    refine le_trans ?_ (le_max_right _ _)
    have htri := abs_sub_le (a X) (b h X) 0
    rw [sub_zero, sub_zero] at htri
    linarith
  exact (not_le_of_gt (hb.trans_lt hsmall))
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hb' hC.le) R)

                                                                             
                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cube_first_moment (ι : Type*) [Fintype ι] [Nonempty ι]
    (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (hmono : Monotone E) (hone : E 1 = 1)
    (I : Finset ℤ) (hI : I.Nonempty) (f : Ω → ℤ → ℝ) (M : ℝ)
    (hb : ∀ v : Finset ι → ℤ, (∀ T, v T ∈ I) →
      E (fun ω => ∏ T, f ω (v T)) ≤ M) :
    E (fun ω => 𝔼 x ∈ I, |f ω x|) ≤ 1 + M := by
  rw [e396_map_expect]
  apply Finset.expect_le hI
  intro x hx
  let g (ω : Ω) := ∏ _T : Finset ι, f ω x
  have h : (fun ω => |f ω x|) ≤ (1 : Ω → ℝ) + g := by
    intro ω
    have hc : Fintype.card (Finset ι) = 2 ^ Fintype.card ι := Fintype.card_finset
    simp only [Pi.add_apply, Pi.one_apply, g, prod_const, card_univ, hc,
      ← e396_abs_pow_two (f ω x) _ Fintype.card_ne_zero]
    by_cases h₀ : |f ω x| ≤ 1
    · exact h₀.trans (le_add_of_nonneg_right (by positivity))
    exact (le_self_pow₀ (le_of_not_ge h₀) (by positivity)).trans (le_add_of_nonneg_left zero_le_one)
  have he := hmono h
  rw [map_add, hone] at he
  exact he.trans (add_le_add le_rfl (hb (fun _ => x) (fun _ => hx)))

                                                                            
                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_stationary_window (l : Filter β) (E : β → (Ω → ℝ) →ₗ[ℝ] ℝ)
    (a : β → ℝ) (F : β → Ω → ℤ → ℝ)
    (hshift : ∀ x : ℤ, 0 ≤ x →
      Tendsto (fun X => a X - E X (fun ω => F X ω x)) l (𝓝 0))
    (h : ℕ) (hh : 0 < h) :
    Tendsto (fun X => a X - E X (fun ω => 𝔼 x ∈ Ico (0 : ℤ) h, F X ω x)) l (𝓝 0) := by
  let I := Ico (0 : ℤ) h
  have hI : I.Nonempty := ⟨0, by simp [I, hh]⟩
  have hsum : Tendsto (fun X => ∑ x ∈ I, (a X - E X (fun ω => F X ω x))) l (𝓝 0) := by
    simpa using tendsto_finsetSum (a := fun _ => (0 : ℝ)) I
      (fun x hx => hshift x (mem_Ico.mp hx).1)
  have havg : Tendsto (fun X => 𝔼 x ∈ I, (a X - E X (fun ω => F X ω x))) l (𝓝 0) := by
    simpa only [Finset.expect_eq_sum_div_card, zero_div] using hsum.div_const (I.card : ℝ)
  refine havg.congr ?_
  intro X
  rw [e396_map_expect, Finset.expect_sub_distrib, Finset.expect_const hI]

                                                                                  
                                                                                  
                                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_distinct_correlation_tendsto [Nontrivial ι] {κ : Type*} [Fintype κ]
    (l : Filter β) (E : β → (Ω → ℝ) →ₗ[ℝ] ℝ)
    (hmono : ∀ᶠ X in l, Monotone (E X)) (hone : ∀ᶠ X in l, E X 1 = 1)
    (s : κ → Finset ι) (L : β → κ → ℕ)
    (hL : ∀ j, Tendsto (fun X => L X j) l atTop)
    (f : β → Ω → ℤ → ℝ) (g : β → Ω → κ → Finset ι → ℤ → ℝ)
    (hg : ∀ᶠ X in l, ∀ ω j, ∀ T ∈ (s j).powerset.erase ∅, ∀ z, |g X ω j T z| ≤ 1)
    (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ h : ℕ, 0 < h → ∀ᶠ X in l, ∀ v : Finset ι → ℤ,
      (∀ T, v T ∈ Ico (0 : ℤ) h) → E X (fun ω => ∏ T, f X ω (v T)) ≤ M)
    (hd : ∀ h : ℕ, 0 < h → ∀ η : ℝ, 0 < η → ∀ᶠ X in l, ∀ v : Finset ι → ℤ,
      (∀ T, v T ∈ Ico (0 : ℤ) h) → Injective v →
      E X (fun ω => ∏ T, f X ω (v T)) ≤ η)
    (a : β → ℝ)
    (hshift : ∀ x : ℤ, 0 ≤ x → Tendsto (fun X => a X -
      E X (fun ω => f X ω x * ∏ j, e396_interval_dual (s j) (L X j) (g X ω j) x))
      l (𝓝 0)) :
    Tendsto a l (𝓝 0) := by
  let c := (2 * ((Fintype.card ι : ℝ) + 1))⁻¹
  let C := c * (c ^ Fintype.card ι) ^ Fintype.card κ
  let D := c ^ (Fintype.card ι + 1)
  let δ (h : ℕ) (X : β) := ∑ j, (Fintype.card ι : ℝ) * (2 * h / L X j)
  let F (X : β) (ω : Ω) (x : ℤ) :=
    f X ω x * ∏ j, e396_interval_dual (s j) (L X j) (g X ω j) x
  let b (h : ℕ) (X : β) := E X (fun ω => 𝔼 x ∈ Ico (0 : ℤ) h, F X ω x)
  have hc : 0 < c := by unfold c; positivity
  have hC : 0 < C := by unfold C; positivity
  have hD : 0 < D := by unfold D; positivity
  have hpos : ∀ᶠ X in l, ∀ j, 0 < L X j :=
    Filter.eventually_all.mpr fun j => (hL j).eventually (eventually_gt_atTop 0)
  refine e396_decay_pow l a b (fun h X => δ h X * (1 + M)) C D M
      (((2 : ℝ) ^ Fintype.card ι) ^ 2) hC hD (2 ^ Fintype.card ι)
      (e396_stationary_window l E a F hshift) ?_ ?_
  · intro h _
    have hδ : Tendsto (δ h) l (𝓝 0) := by
      have hterm : ∀ j : κ, Tendsto
          (fun X => (Fintype.card ι : ℝ) * (2 * h / L X j)) l (𝓝 0) := by
        intro j
        have hcast := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (hL j)
        simpa only [mul_zero, Function.comp_apply] using
          ((tendsto_const_nhds (x := (Fintype.card ι : ℝ))).mul
            ((tendsto_const_nhds (x := (2 : ℝ) * h)).div_atTop hcast))
      simpa only [δ, sum_const_zero] using tendsto_finsetSum (a := fun _ => (0 : ℝ)) univ
        (fun j _ => hterm j)
    simpa only [zero_mul] using hδ.mul_const (1 + M)
  · intro h hh η hη
    filter_upwards [hmono, hone, hpos, hg, hb h hh, hd h hh η hη]
      with X hmon hon hL' hg' hb' hd'
    have hI : (Ico (0 : ℤ) h).Nonempty := ⟨0, by simp [hh]⟩
    have h₁ := e396_cube_first_moment ι (E X) hmon hon _ hI (f X) M hb'
    have h₂ := e396_distinct_correlation (E X) hmon hon h 0 hh s (L X) hL' (f X) (g X)
      hg' M η hM hη.le (by rw [zero_add]; exact hb') (by rw [zero_add]; exact hd')
    simp only [zero_add] at h₂
    have hδ : 0 ≤ δ h X := Finset.sum_nonneg fun _ _ => by positivity
    refine le_trans ?_ h₂
    apply pow_le_pow_left₀ (mul_nonneg hC.le (le_max_left 0 _))
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl
      (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left h₁ hδ))) hC.le

end
end

                
section
open scoped BigOperators
open Finset Function Filter Topology

section

variable {β Ω ι : Type*} [Fintype ι] [DecidableEq ι]

                                                                              
                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_interval_dual_localize_affine (a : ℕ) (s : Finset ι) (L h : ℕ) (hL : 0 < L) (hh : 0 < h)
    (g : Finset ι → ℤ → ℝ) (hg : ∀ T ∈ s.powerset.erase ∅, ∀ z, |g T z| ≤ 1) (x : ℤ) :
    |e396_interval_dual s L g (a*x) -
       𝔼 r : ι → Ico (0 : ℤ) L, e396_interval_dual s h
          (fun T z => g T (a*z + ∑ i ∈ T, (r i).val)) x| ≤
      (Fintype.card ι : ℝ) * (2 * ((a : ℝ) * h + 1) / L) := by
  have : Nonempty (Ico (0 : ℤ) h) := ⟨⟨0, by simp [hh]⟩⟩
  let F (y : ι → ℤ) := ∏ T ∈ s.powerset.erase ∅, g T (a*x + ∑ i ∈ T, y i)
  have hb : ∀ y, |F y| ≤ 1 := by
    intro y
    unfold F
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun T hT => hg T hT _)
  unfold e396_interval_dual
  rw [Finset.expect_comm]
  apply e396_expect_dist_const
  intro y
  let t (i : ι) : Ico (0 : ℤ) ((a*h+1 : ℕ) : ℤ) :=
    ⟨a * (y i).val, by
      obtain ⟨hi, hj⟩ := mem_Ico.mp (y i).property
      rw [mem_Ico]
      push_cast
      exact ⟨mul_nonneg (by positivity) hi,
        (mul_le_mul_of_nonneg_left hj.le (Nat.cast_nonneg a)).trans_lt (by omega)⟩⟩
  have he := e396_box_shift L (a*h+1) hL F hb t
  simpa only [F, t, sum_add_distrib, Nat.cast_add, Nat.cast_mul, Nat.cast_one, mul_add,
    Finset.mul_sum, add_assoc, add_comm, add_left_comm] using he

                                                                          
                                                                            
                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_interval_dual_product_arbitrary_affine [Nontrivial ι] {κ : Type*} [Fintype κ]
    (h : ℕ) (u : ℤ) (hh : 0 < h) (s : κ → Finset ι) (L : κ → ℕ) (hL : ∀ j, 0 < L j)
    (c₀ : κ → ℕ) (f : ℤ → ℝ) (g : κ → Finset ι → ℤ → ℝ)
    (hg : ∀ j, ∀ T ∈ (s j).powerset.erase ∅, ∀ z, |g j T z| ≤ 1) :
    let c := (2 * ((Fintype.card ι : ℝ) + 1))⁻¹
    let δ := ∑ j, (Fintype.card ι : ℝ) * (2 * ((c₀ j : ℝ) * h + 1) / L j)
    let I := Ico u (u+h)
    (c * ((c ^ Fintype.card ι) ^ Fintype.card κ *
      max 0 (|𝔼 x ∈ I, f x * ∏ j, e396_interval_dual (s j) (L j) (g j) (c₀ j * x)| -
        δ * (𝔼 x ∈ I, |f x|)))) ^ (2 ^ Fintype.card ι) ≤
      c ^ (Fintype.card ι + 1) * e396_interval_cube ι I (fun _ => f) := by
  classical
  intro c δ I
  let R (j : κ) := ι → Ico (0 : ℤ) (L j)
  have : ∀ j, Nonempty (R j) := fun j => ⟨fun _ => ⟨0, by simp [hL j]⟩⟩
  let A (j : κ) (x : ℤ) := e396_interval_dual (s j) (L j) (g j) (c₀ j * x)
  let G (j : κ) (r : R j) (T : Finset ι) (z : ℤ) := g j T (c₀ j * z + ∑ i ∈ T, (r i).val)
  let B (j : κ) (x : ℤ) := 𝔼 r : R j, e396_interval_dual (s j) h (G j r) x
  have hG : ∀ j r, ∀ T ∈ (s j).powerset.erase ∅, ∀ z, |G j r T z| ≤ 1 :=
    fun j _ T hT _ => hg j T hT _
  have hA : ∀ j x, |A j x| ≤ 1 :=
    fun j x => e396_interval_dual_bound (s j) (L j) (hL j) (g j) (hg j) (c₀ j * x)
  have hB : ∀ j x, |B j x| ≤ 1 := by
    intro j x
    unfold B
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le univ_nonempty ?_)
    exact fun r _ => e396_interval_dual_bound (s j) h hh _ (hG j r) x
  have hdiff : ∀ x, |(∏ j, A j x) - ∏ j, B j x| ≤ δ := by
    intro x
    refine (e396_prod_diff univ (fun j => A j x) (fun j => B j x)
      (fun j => hA j x) (fun j => hB j x)).trans ?_
    exact Finset.sum_le_sum fun j _ =>
      e396_interval_dual_localize_affine (c₀ j) (s j) (L j) h (hL j) hh (g j) (hg j) x
  have htest := e396_test_dist I f (fun x => ∏ j, A j x) (fun x => ∏ j, B j x) δ hdiff
  let b (r : ∀ j, R j) := 𝔼 x ∈ I, f x * ∏ j, e396_interval_dual (s j) h (G j (r j)) x
  have he : (𝔼 x ∈ I, f x * ∏ j, B j x) = 𝔼 r, b r := by
    unfold b
    rw [Finset.expect_comm univ I]
    apply Finset.expect_congr rfl
    intro x _
    unfold B
    rw [e396_prod_expect_pi, mul_expect]
  have hc : 0 ≤ c := by unfold c; positivity
  have hd : 0 ≤ (c ^ Fintype.card ι) ^ Fintype.card κ := by positivity
  rw [he] at htest
  refine (pow_le_pow_left₀ (mul_nonneg hc (mul_nonneg hd (le_max_left 0 _)))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htest hd) hc) _).trans ?_
  rw [← abs_of_nonneg hd, ← abs_mul, ← abs_of_nonneg hc, ← abs_mul]
  simp only [mul_expect, abs_of_nonneg hc]
  refine (e396_expect_pow_abs _ _).trans ?_
  apply Finset.expect_le univ_nonempty
  intro r _
  exact e396_interval_dual_product h u hh s f (fun j => G j (r j)) (fun j => hG j (r j))

                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_average_dual_test_affine [Nontrivial ι] {κ : Type*} [Fintype κ]
    (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (hmono : Monotone E) (hone : E 1 = 1)
    (h : ℕ) (u : ℤ) (hh : 0 < h) (s : κ → Finset ι) (L : κ → ℕ) (hL : ∀ j, 0 < L j)
    (c₀ : κ → ℕ) (f : Ω → ℤ → ℝ) (g : Ω → κ → Finset ι → ℤ → ℝ)
    (hg : ∀ ω j, ∀ T ∈ (s j).powerset.erase ∅, ∀ z, |g ω j T z| ≤ 1) :
    let c := (2 * ((Fintype.card ι : ℝ) + 1))⁻¹
    let δ := ∑ j, (Fintype.card ι : ℝ) * (2 * ((c₀ j : ℝ) * h + 1) / L j)
    let I := Ico u (u+h)
    ((c * (c ^ Fintype.card ι) ^ Fintype.card κ) *
      max 0 (|E (fun ω => 𝔼 x ∈ I, f ω x * ∏ j,
        e396_interval_dual (s j) (L j) (g ω j) (c₀ j * x))| -
        δ * E (fun ω => 𝔼 x ∈ I, |f ω x|))) ^ (2 ^ Fintype.card ι) ≤
      c ^ (Fintype.card ι + 1) * E (fun ω => e396_interval_cube ι I (fun _ => f ω)) := by
  intro c δ I
  apply e396_linear_loss E hmono hone
  · unfold c; positivity
  · intro ω
    rw [mul_assoc]
    exact e396_interval_dual_product_arbitrary_affine h u hh s L hL c₀ (f ω) (g ω) (hg ω)

                                                                              
                                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_distinct_correlation_affine [Nontrivial ι] {κ : Type*} [Fintype κ]
    (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (hmono : Monotone E) (hone : E 1 = 1)
    (h : ℕ) (u : ℤ) (hh : 0 < h) (s : κ → Finset ι) (L : κ → ℕ) (hL : ∀ j, 0 < L j)
    (c₀ : κ → ℕ) (f : Ω → ℤ → ℝ) (g : Ω → κ → Finset ι → ℤ → ℝ)
    (hg : ∀ ω j, ∀ T ∈ (s j).powerset.erase ∅, ∀ z, |g ω j T z| ≤ 1)
    (M η : ℝ) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hb : ∀ v : Finset ι → ℤ, (∀ T, v T ∈ Ico u (u+h)) →
      E (fun ω => ∏ T, f ω (v T)) ≤ M)
    (hd : ∀ v : Finset ι → ℤ, (∀ T, v T ∈ Ico u (u+h)) → Injective v →
      E (fun ω => ∏ T, f ω (v T)) ≤ η) :
    let c := (2 * ((Fintype.card ι : ℝ) + 1))⁻¹
    let δ := ∑ j, (Fintype.card ι : ℝ) * (2 * ((c₀ j : ℝ) * h + 1) / L j)
    let I := Ico u (u+h)
    ((c * (c ^ Fintype.card ι) ^ Fintype.card κ) *
      max 0 (|E (fun ω => 𝔼 x ∈ I, f ω x * ∏ j,
        e396_interval_dual (s j) (L j) (g ω j) (c₀ j * x))| -
        δ * E (fun ω => 𝔼 x ∈ I, |f ω x|))) ^ (2 ^ Fintype.card ι) ≤
      c ^ (Fintype.card ι + 1) * (η + M * (((2 : ℝ) ^ Fintype.card ι) ^ 2 / h)) := by
  intro c δ I
  have hI : I.Nonempty := ⟨u, by simp [I, hh]⟩
  have hic : I.card = h := by simp [I, Int.card_Ico]
  have he := e396_cube_from_distinct ι E I hI f M η hM hη hb hd
  rw [hic] at he
  exact (e396_average_dual_test_affine E hmono hone h u hh s L hL c₀ f g hg).trans
    (mul_le_mul_of_nonneg_left he (by positivity))

                                                                                  
                                                                                  
                                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_distinct_correlation_tendsto_affine [Nontrivial ι] {κ : Type*} [Fintype κ]
    (l : Filter β) (E : β → (Ω → ℝ) →ₗ[ℝ] ℝ)
    (hmono : ∀ᶠ X in l, Monotone (E X)) (hone : ∀ᶠ X in l, E X 1 = 1)
    (s : κ → Finset ι) (L : β → κ → ℕ)
    (hL : ∀ j, Tendsto (fun X => L X j) l atTop)
    (c₀ : κ → ℕ) (f : β → Ω → ℤ → ℝ) (g : β → Ω → κ → Finset ι → ℤ → ℝ)
    (hg : ∀ᶠ X in l, ∀ ω j, ∀ T ∈ (s j).powerset.erase ∅, ∀ z, |g X ω j T z| ≤ 1)
    (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ h : ℕ, 0 < h → ∀ᶠ X in l, ∀ v : Finset ι → ℤ,
      (∀ T, v T ∈ Ico (0 : ℤ) h) → E X (fun ω => ∏ T, f X ω (v T)) ≤ M)
    (hd : ∀ h : ℕ, 0 < h → ∀ η : ℝ, 0 < η → ∀ᶠ X in l, ∀ v : Finset ι → ℤ,
      (∀ T, v T ∈ Ico (0 : ℤ) h) → Injective v →
      E X (fun ω => ∏ T, f X ω (v T)) ≤ η)
    (a : β → ℝ)
    (hshift : ∀ x : ℤ, 0 ≤ x → Tendsto (fun X => a X -
      E X (fun ω => f X ω x * ∏ j, e396_interval_dual (s j) (L X j) (g X ω j) (c₀ j * x)))
      l (𝓝 0)) :
    Tendsto a l (𝓝 0) := by
  let c := (2 * ((Fintype.card ι : ℝ) + 1))⁻¹
  let C := c * (c ^ Fintype.card ι) ^ Fintype.card κ
  let D := c ^ (Fintype.card ι + 1)
  let δ (h : ℕ) (X : β) := ∑ j, (Fintype.card ι : ℝ) * (2 * ((c₀ j : ℝ) * h + 1) / L X j)
  let F (X : β) (ω : Ω) (x : ℤ) :=
    f X ω x * ∏ j, e396_interval_dual (s j) (L X j) (g X ω j) (c₀ j * x)
  let b (h : ℕ) (X : β) := E X (fun ω => 𝔼 x ∈ Ico (0 : ℤ) h, F X ω x)
  have hc : 0 < c := by unfold c; positivity
  have hC : 0 < C := by unfold C; positivity
  have hD : 0 < D := by unfold D; positivity
  have hpos : ∀ᶠ X in l, ∀ j, 0 < L X j :=
    Filter.eventually_all.mpr fun j => (hL j).eventually (eventually_gt_atTop 0)
  refine e396_decay_pow l a b (fun h X => δ h X * (1 + M)) C D M
      (((2 : ℝ) ^ Fintype.card ι) ^ 2) hC hD (2 ^ Fintype.card ι)
      (e396_stationary_window l E a F hshift) ?_ ?_
  · intro h _
    have hδ : Tendsto (δ h) l (𝓝 0) := by
      have hterm : ∀ j : κ, Tendsto
          (fun X => (Fintype.card ι : ℝ) * (2 * ((c₀ j : ℝ) * h + 1) / L X j)) l (𝓝 0) := by
        intro j
        have hcast := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (hL j)
        simpa only [mul_zero, Function.comp_apply] using
          ((tendsto_const_nhds (x := (Fintype.card ι : ℝ))).mul
            ((tendsto_const_nhds (x := (2 : ℝ) * ((c₀ j : ℝ) * h + 1))).div_atTop hcast))
      simpa only [δ, sum_const_zero] using tendsto_finsetSum (a := fun _ => (0 : ℝ)) univ
        (fun j _ => hterm j)
    simpa only [zero_mul] using hδ.mul_const (1 + M)
  · intro h hh η hη
    filter_upwards [hmono, hone, hpos, hg, hb h hh, hd h hh η hη]
      with X hmon hon hL' hg' hb' hd'
    have hI : (Ico (0 : ℤ) h).Nonempty := ⟨0, by simp [hh]⟩
    have h₁ := e396_cube_first_moment ι (E X) hmon hon _ hI (f X) M hb'
    have h₂ := e396_distinct_correlation_affine (E X) hmon hon h 0 hh s (L X) hL' c₀ (f X) (g X)
      hg' M η hM hη.le (by rw [zero_add]; exact hb') (by rw [zero_add]; exact hd')
    simp only [zero_add] at h₂
    have hδ : 0 ≤ δ h X := Finset.sum_nonneg fun _ _ => by positivity
    refine le_trans ?_ h₂
    apply pow_le_pow_left₀ (mul_nonneg hC.le (le_max_left 0 _))
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl
      (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left h₁ hδ))) hC.le

end
end
