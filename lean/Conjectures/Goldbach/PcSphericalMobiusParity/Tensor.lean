import Conjectures.Goldbach.PcSphericalMobiusParity.Complement

open Finset Function CarryGap
noncomputable section
namespace SpherePC.Model

variable {ι : Type} [Fintype ι] [DecidableEq ι] (m : Model ι)

def low (S : Finset ι) (d : ℕ) (M : ℝ) (f : Pair ι → ℝ) : Prop :=
  ∀ U ⊆ S, S.card < U.card + d → ∀ g, m.fixed U g → m.test f g ≤ M

theorem low_P {S : Finset ι} {i : ι} {d M f} (hi : i ∈ m.J) (hs : i ∉ S)
    (h : m.low (insert i S) d M f) : m.low S d M (m.P i f) := by
  intro U hu hd g hg
  have he := card_insert_of_notMem (show i ∉ U from fun hi => hs (hu hi))
  exact (m.test_P hi f g).trans (h (insert i U) (insert_subset_insert i hu)
    (by rw [he,card_insert_of_notMem hs]; omega) _ (m.more_fixed hg))

theorem low_R {S : Finset ι} {i : ι} {d M f} (hi : i ∈ m.J) (hs : i ∉ S)
    (h : m.low (insert i S) (d+1) M f) : m.low S d M (m.R i f) := by
  intro U hu hd g hg
  exact (m.test_R hi f g).trans (h U (hu.trans (subset_insert ..))
    (by rw [card_insert_of_notMem hs]; omega) _ (m.fixed_R hg))

theorem norm_walk {l : List ι} (hl : ∀ i ∈ l, i ∈ m.J) (f) :
    m.energy (m.walk l f) ≤ m.energy f := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    have hi := hl i (List.mem_cons_self ..)
    have hq : 0 ≤ 1 - m.q i := by
      have hp := (m.s i).hp
      have hr := rate_pos (m.s i).b
      rw [sub_nonneg,q,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hr.le) hp.le
    rw [walk]
    refine (m.energy_K hi _).trans (le_trans ?_ (ih fun j hj => hl j (List.mem_cons_of_mem _ hj)))
    linarith only [mul_le_mul_of_nonneg_left (m.energy_P hi (m.walk l f)) hq]

theorem tensor {l : List ι} {q η M : ℝ} {d : ℕ} {f}
    (hl : ∀ i ∈ l, i ∈ m.J) (hn : l.Nodup)
    (he : 0 < η) (he' : η ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hm : 0 ≤ M) (hs : ∀ i ∈ l, m.q i = q)
    (ht : m.low l.toFinset d M f) :
    m.energy (m.walk l f) ≤ q^d * m.energy f + (1+η)^l.length * (η⁻¹)^d * M := by
  induction l generalizing d f with
  | nil =>
    cases d with
    | zero => simp only [walk,pow_zero,one_mul]; exact le_add_of_nonneg_right (by positivity)
    | succ d =>
      have ht' : m.energy f ≤ M := by
        rw [← m.test_self]
        exact ht ∅ (empty_subset _) (by simp) f (by intro i hi; simp at hi)
      rw [walk,List.length_nil,pow_zero,one_mul]
      refine ht'.trans (le_add_of_nonneg_of_le (mul_nonneg (pow_nonneg hq _) (m.energy_nn f)) ?_)
      exact le_mul_of_one_le_left hm (one_le_pow₀ ((one_le_inv₀ he).mpr he'))
  | cons i l ih =>
    cases d with
    | zero =>
      rw [pow_zero,one_mul]
      exact (m.norm_walk hl f).trans (le_add_of_nonneg_right (by positivity))
    | succ d =>
      obtain ⟨hi,hl⟩ := List.forall_mem_cons.mp hl
      obtain ⟨hi',hn⟩ := List.nodup_cons.mp hn
      obtain ⟨eq,hs⟩ := List.forall_mem_cons.mp hs
      have hi'' : i ∉ l.toFinset := by simpa using hi'
      rw [List.toFinset_cons] at ht
      have hR := ih hl hn hs (m.low_R hi hi'' ht)
      have hP := ih hl hn hs (m.low_P hi hi'' ht)
      refine (m.walk_split hi hi' f).trans ?_
      rw [eq,List.length_cons]
      refine (add_le_add (mul_le_mul_of_nonneg_left hR hq) hP).trans ?_
      rw [← m.split_energy hi f,pow_succ,pow_succ,pow_succ]
      have hqη : q * ((1+η)^l.length * (η⁻¹)^d * M) ≤ (1+η)^l.length * (η⁻¹)^d * M :=
        mul_le_of_le_one_left (by positivity) hq'
      have ha := mul_inv_cancel₀ he.ne'
      linear_combination hqη - (1+η)^l.length * (η⁻¹)^d * M * ha

end SpherePC.Model
