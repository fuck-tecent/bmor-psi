import Conjectures.Erdos.Ms19PortraitGap.Invariant
import Conjectures.Erdos.Ms19PortraitGap.Orbit

/-! Algebraic form of the area obstruction on a single cycle. -/

noncomputable section
namespace Portrait

lemma rotate {A : Type} {n : ℕ} {x : ℕ → A} (he : x n = x 0) (i : Fin n) :
    x (finRotate n i).val = x (i.val+1) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [finRotate_apply, Fin.val_add_one]
    split
    next h => rw [h,Fin.val_last,he]
    next => rfl

variable {K : Type} [Field K]
variable {x : ℕ → K} {n : ℕ}

lemma factors_ne (h : mult x n ≠ 0) (i : ℕ) (hi : i < n) : 2*x i ≠ 0 :=
  fun e => h (Finset.prod_eq_zero (Finset.mem_range.mpr hi) e)

lemma prefix_ne (h : mult x n ≠ 0) {i : ℕ} (hi : i ≤ n) : mult x i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j hj => factors_ne h j ((Finset.mem_range.mp hj).trans_le hi)

lemma norm_mult (σ : K →+* ℂ) {q : ℕ} (hq : 0 < q) (h : mult x n ^ q = 1) :
    ‖σ (mult x n)‖ = 1 := by
  have eq : ‖σ (mult x n)‖^q = 1 := by rw [← norm_pow,← map_pow,h,map_one,norm_one]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hq.ne').mp (eq.trans (one_pow _).symm)

open Area

variable [CharZero K]

theorem no_invariant (σ : K →+* ℂ) {c : K} (hn : 0 < n)
    (hc : x n = x 0) (step : ∀ i, x (i+1) = x i^2+c)
    (inj : Set.InjOn x (Set.Iio n)) {q : ℕ} (hq : 0 < q) (h : mult x n ^ q = 1)
    (a : ℕ → K) (b : K) (ha : a n = a 0)
    (rule : ∀ i < n, a (i+1) = transport (x i) (a i) b)
    (nonzero : b ≠ 0 ∨ a 0 ≠ 0) :
    ∑ i ∈ Finset.range n, a i ≠ 0 := by
  have hm : mult x n ≠ 0 := fun e => one_ne_zero ((h.symm.trans (by rw [e,zero_pow hq.ne'])))
  have sx (i : Fin n) : σ (x (finRotate n i).val) = quad (σ c) (σ (x i.val)) := by
    rw [rotate hc,step,map_add,map_pow]; rfl
  have hne (i : Fin n) : σ (x i.val) ≠ 0 :=
    (map_ne_zero σ).mpr (right_ne_zero_of_mul (factors_ne hm i i.isLt))
  let r (i : Fin n) := ‖σ (mult x i.val)‖
  have hp (i : Fin n) : 0 < r i :=
    norm_pos_iff.mpr ((map_ne_zero σ).mpr (prefix_ne hm i.isLt.le))
  have hr (i : Fin n) : r (finRotate n i) = ‖2*σ (x i.val)‖ * r i := by
    have e : (fun k => ‖σ (mult x k)‖) n = (fun k => ‖σ (mult x k)‖) 0 := by
      simp [norm_mult σ hq h]
    refine (rotate (x := fun k => ‖σ (mult x k)‖) e i).trans ?_
    simp only [mult_succ,map_mul,map_ofNat]
    exact norm_mul _ _
  have hg (i : Fin n) : σ (a (finRotate n i).val) =
      transport (σ (x i.val)) (σ (a i.val)) (σ b) := by
    rw [rotate ha,rule _ i.isLt]
    simp [transport,map_ofNat]
  have hi : Function.Injective (fun i : Fin n => σ (x i.val)) :=
    fun i j he => Fin.ext (inj i.isLt j.isLt (σ.injective he))
  have hne' : σ b ≠ 0 ∨ σ (a 0) ≠ 0 :=
    nonzero.imp (map_ne_zero σ).mpr (map_ne_zero σ).mpr
  have hnz := obstruction (σ c) (fun i : Fin n => σ (x i.val)) (fun i => σ (a i.val))
    (σ b) (finRotate n) (finRotate n).bijective sx hi hne r hp hr hg ⟨0,hn⟩ hne'
  intro e
  apply hnz
  rw [Fin.sum_univ_eq_sum_range (fun i => σ (a i)),← map_sum,e,map_zero]

end Portrait
end
