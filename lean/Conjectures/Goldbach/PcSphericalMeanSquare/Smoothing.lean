import Conjectures.Goldbach.PcSphericalMeanSquare.Posterior

namespace SphMS.SpherePC
noncomputable section
open Finset Function CarryGap
variable {ι α : Type} [Fintype ι] [DecidableEq ι] {A B C U : Finset ι}

theorem av_sub (t : ι → Finset α) (w : ι → α → ℝ) (f g : (ι → α) → ℝ) :
    av t w (fun z => f z - g z) = av t w f - av t w g := by
  simp only [av,mul_sub,sum_sub_distrib]

structure Gate (A : Finset ι) where
  val : Plan ι → Pair ι → ℝ
  bit : ∀ r z, val r z = 0 ∨ val r z = 1
  localize : ∀ r s z w, (∀ i ∈ A, r i = s i) → (∀ i ∈ A, z i = w i) →
    val r z = val s w

namespace Model
variable (m : Model ι)

omit [Fintype ι] in
theorem turn_eq (r s : Plan ι) (z : Pair ι) (h : ∀ i ∈ A, r i = s i) :
    m.turn A r z = m.turn A s z := by
  funext i
  by_cases hi : i ∈ A
  · simp only [turn,h i hi]
  · simp [turn,hi]

omit [Fintype ι] in
theorem turn_ext (r s : Plan ι) (z w : Pair ι) (h : ∀ i ∈ A, r i = s i)
    (he : ∀ i ∈ A, z i = w i) (i) (hi : i ∈ A) : m.turn A r z i = m.turn A s w i := by
  simp only [turn,h i hi,he i hi]

def dual (k : Gate A) : Gate A where
  val r z := k.val r (m.turn A r z)
  bit _ _ := k.bit ..
  localize r s z w h e := k.localize r s _ _ h (m.turn_ext r s z w h e)

def act (k : Gate A) (f : Pair ι → ℝ) (r z) := k.val r z * f (m.turn A r z)
def smooth (k : Gate A) (f : Pair ι → ℝ) (z) :=
  av m.plans (m.post A z) (fun r => m.act k f r z)

omit [Fintype ι] in
theorem act_eq (k : Gate A) (f) (r s z) (h : ∀ i ∈ A, r i = s i) :
    m.act k f r z = m.act k f s z := by
  rw [act,act,k.localize r s z z h (fun _ _ => rfl),m.turn_eq r s z h]

theorem smooth_dot (k : Gate A) (f g : Pair ι → ℝ) :
    av m.states m.mu (fun z => m.smooth k f z * g z) =
      m.joint (fun r z => m.act k f r z * g z) := by
  rw [m.integrate_one A _ (fun r s z h => by rw [m.act_eq k f r s z h])]
  simp only [smooth,av_right]

theorem smooth_sq (k : Gate A) (f) :
    m.energy (m.smooth k f) = m.joint (fun r z =>
      av m.plans (m.post A z) (fun s => m.act k f r z * m.act k f s z)) := by
  simp only [av_mul]
  simpa only [energy,sq,smooth] using m.smooth_dot k f (m.smooth k f)

theorem smooth_energy_le (k : Gate A) (f) :
    m.energy (m.smooth k f) ≤ m.energy f := by
  calc
    _ ≤ av m.states m.mu (fun z =>
        av m.plans (m.post A z) (fun r => m.act k f r z ^ 2)) := by
      exact av_le m.mass_nn fun z _ => av_sq (m.postW_nn A z) (m.postW_sum A z) _
    _ = m.joint (fun r z => m.act k f r z ^ 2) := by
      symm
      exact m.integrate_one A _ fun r s z h => by rw [m.act_eq k f r s z h]
    _ ≤ m.joint (fun r z => f (m.turn A r z) ^ 2) := by
      apply m.joint_le
      intro r _ z _
      rcases k.bit r z with he|he <;> simp [act,he,sq_nonneg]
    _ = _ := (m.joint_turn A (fun _ z => f z ^ 2)).symm.trans (m.marginal _)

theorem smooth_test (k : Gate A) (f g) :
    m.test (m.smooth k f) g ≤ m.test f (m.smooth (m.dual k) g) := by
  have hd : av m.states m.mu (fun z => m.smooth k f z * g z) =
      av m.states m.mu (fun z => f z * m.smooth (m.dual k) g z) := by
    rw [m.smooth_dot,show (fun z => f z * m.smooth (m.dual k) g z) =
      (fun z => m.smooth (m.dual k) g z * f z) by funext; apply mul_comm,m.smooth_dot,
      m.joint_turn A]
    refine sum_congr rfl fun r _ => congrArg (m.dens r * ·) (sum_congr rfl fun z hz => ?_)
    simp only [act,dual,m.turn_turn _ _ hz]
    ring
  simp only [test,av_sub,mul_assoc,av_mul,hd]
  exact sub_le_sub_left (m.smooth_energy_le (m.dual k) g) _

theorem turn_state (A r) {z} (hz : z ∈ grid m.states) :
    m.turn A r z ∈ grid m.states := by
  refine mem.mpr fun i => ?_
  have h : z i ∈ (m.s i).sqr 0 := mem.mp hz i
  unfold turn
  split
  · rw [states,Params.mem_sqr,Params.ok,Params.flip]
    rw [Params.mem_sqr,Params.ok] at h
    have := (m.s i).m_mono (r i)
    dsimp
    omega
  · exact h

theorem smooth_fixed (k : Gate A) {f} (h : Disjoint A U) (hf : m.fixed U f) :
    m.fixed U (m.smooth k f) := by
  intro i hi z hz u hu
  have hn : i ∉ A := fun ha => disjoint_left.mp h ha hi
  have he (j) (hj : j ∈ A) : update z i u j = z j :=
    update_of_ne (by rintro rfl; contradiction) ..
  unfold smooth
  rw [m.post_eq (fun j hj => he j (mem_inter.mp hj).1)]
  refine sum_congr rfl fun r _ => congrArg (wt (m.post A z) r * ·) ?_
  have ht : m.turn A r (update z i u) = update (m.turn A r z) i u := by
    funext j
    by_cases hj : j = i
    · subst j; simp [turn,hn]
    · simp [turn,update_of_ne hj]
  have ho : u ∈ (m.s i).cls (m.turn A r z i) := by simpa [turn,hn] using hu
  change m.act k f r (update z i u) = m.act k f r z
  simp only [act,k.localize r r (update z i u) z (fun _ _ => rfl) he,ht,hf i hi _ (m.turn_state A r hz) _ ho]

end Model
end
end SphMS.SpherePC
