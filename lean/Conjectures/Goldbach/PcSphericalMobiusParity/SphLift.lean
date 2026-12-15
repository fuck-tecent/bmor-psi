import Conjectures.Goldbach.PcSphericalMobiusParity.SphAxes

open Finset Function SpherePC
noncomputable section
namespace CheckDD

variable {α β γ ι : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α] [Inhabited α]
  [DecidableEq β] [DecidableEq γ]

theorem slice_le {t : ι → Finset α} (i : ι) (f g : (ι → α) → ℝ)
    (h : ∀ x ∈ grid t, ∑ u ∈ t i, f (update x i u) ≤ ∑ u ∈ t i, g (update x i u)) :
    ∑ x ∈ grid t, f x ≤ ∑ x ∈ grid t, g x := by
  by_cases he : (grid t).Nonempty
  · obtain ⟨x,hx⟩ := he
    have hp := card_pos.mpr (show (t i).Nonempty from ⟨x i,mem.mp hx i⟩)
    have scale (v : (ι → α) → ℝ) := raw_resample t (fun _ _ => 1) i v
    simp only [av,wt,prod_const_one,one_mul,sum_const,nsmul_eq_mul,mul_one] at scale
    apply le_of_mul_le_mul_left _ (show 0 < ((t i).card:ℝ) from Nat.cast_pos.mpr hp)
    rw [← scale,← scale]
    exact sum_le_sum h
  · simp [not_nonempty_iff_eq_empty.mp he]

def Gap (s : Finset α) (a b : α → β) (c : α → γ) (q : ℝ) :=
  (∀ x ∈ s, ∀ y ∈ s, a y = a x → c y = c x) ∧
  ∀ f : α → ℝ, stable s b f →
    let r : α → ℝ := fun x => f x - pr s c f x
    en s (pr s a r) ≤ q * en s r

variable {t : ι → Finset α} {a b : ι → α → β} {c : ι → α → γ}
  {S : Finset ι} {i : ι} {f : (ι → α) → ℝ} {q : ℝ}

theorem pr_at (a : ι → α → β) (f : (ι → α) → ℝ) {x} (hx : x ∈ grid t)
    {u} (hu : u ∈ t i) :
    pr (grid t) (axis a i) f (update x i u) =
      pr (t i) (a i) (fun v => f (update x i v)) u := by
  rw [slice_pr _ _ _ (upd hx hu)]
  simp only [update_self,update_idem]

theorem cut_gap (hg : Gap (t i) (a i) (b i) (c i) q) (hf : stable (grid t) (axis b i) f) :
    let r := fun x => f x - pr (grid t) (axis c i) f x
    en (grid t) (pr (grid t) (axis a i) r) ≤ q * en (grid t) r := by
  intro r
  rw [en,en,mul_sum]
  apply slice_le i
  intro x hx
  let u := fun v => f (update x i v)
  let v := fun z => u z - pr (t i) (c i) u z
  have hv (z) (hz : z ∈ t i) : r (update x i z) = v z := by
    dsimp only [r,v,u]
    rw [pr_at c f hx hz]
  have ha (z) (hz : z ∈ t i) :
      pr (grid t) (axis a i) r (update x i z) = pr (t i) (a i) v z := by
    rw [pr_at a r hx hz]
    exact congrArg (_ * ·) (sum_congr rfl fun j hj => hv j (mem_filter.mp hj).1)
  refine le_trans (le_of_eq (sum_congr (g := fun z => pr (t i) (a i) v z ^ 2) rfl
    (fun z hz => congrArg (· ^ 2) (ha z hz)))) ?_
  refine (hg.2 u (stable_slice hf hx)).trans_eq ?_
  change q * en (t i) v = _
  rw [en,mul_sum]
  exact sum_congr rfl fun z hz => by rw [hv z hz]

theorem gap_st (hg : Gap (t i) (a i) (b i) (c i) q)
    (hf : stable (grid t) (axis c i) f) : stable (grid t) (axis a i) f := by
  intro x hx y hy he
  have e := axis_iff.mp he
  exact hf x hx y hy (axis_iff.mpr ⟨e.1,hg.1 _ (mem.mp hx i) _ (mem.mp hy i) e.2⟩)

def Low (t : ι → Finset α) (c : ι → α → γ) (S : Finset ι) (d : ℕ) (M : ℝ)
    (f : (ι → α) → ℝ) :=
  ∀ U ⊆ S, S.card < U.card + d → ∀ g, fix t c U g → tst (grid t) f g ≤ M

variable {d : ℕ} {M : ℝ}

theorem low_head (hi : i ∉ S) (hf : Low t c (insert i S) d M f) :
    Low t c S d M (pr (grid t) (axis c i) f) := by
  intro U hu hd g hg
  have ni : i ∉ U := fun hi' => hi (hu hi')
  refine (tst_pr _ _ _ _).1.trans (hf (insert i U) (insert_subset_insert i hu) ?_
    _ (extend_fix hg ni))
  rw [card_insert_of_notMem hi,card_insert_of_notMem ni]
  omega

theorem low_tail (hi : i ∉ S) (hf : Low t c (insert i S) (d+1) M f) (a : ι → α → β) :
    Low t c S d M (pr (grid t) (axis a i) (fun x => f x - pr (grid t) (axis c i) f x)) := by
  intro U hu hd g hg
  have ni : i ∉ U := fun hi' => hi (hu hi')
  have h1 := keep_fix hg ni a
  refine (tst_pr _ _ _ _).1.trans ((tst_pr _ _ _ _).2.trans
    (hf U (hu.trans (subset_insert ..)) ?_ _ (sub_fix h1 (keep_fix h1 ni c))))
  rw [card_insert_of_notMem hi]
  omega

end CheckDD
