import Conjectures.Goldbach.PcSphericalMobiusParity.SphLow

open Finset Function SpherePC
noncomputable section
namespace CheckDD

variable {α β γ : Type} [DecidableEq γ] {s : Finset α} {t : Finset β} {k : α × β → γ}

def tens (f : α → ℝ) (g : β → ℝ) (u : α × β) := f u.1 * g u.2

theorem tens_energy (s : Finset α) (t : Finset β) (k : α × β → γ) (f : α → ℝ) (g : β → ℝ) :
    let A := pr (s ×ˢ t) k (tens f g)
    pairing s t f g (fun x y => A (x,y)) =
      mean (s ×ˢ t) (fun u => A u ^ 2) := by
  intro A
  have h : (∑ u ∈ s ×ˢ t, tens f g u * A u) = ∑ u ∈ s ×ˢ t, A u ^ 2 := by
    simp only [sq]
    have hh := perp (tens f g) (pr_st (s ×ˢ t) k (tens f g))
    simp only [sub_mul,sum_sub_distrib,sub_eq_zero] at hh
    exact hh
  rw [mean,← h]
  change _ = mean (s ×ˢ t) (fun u => tens f g u * A u)
  rw [mean_prod,avg_swap]
  refine avg_congr fun y _ => ?_
  rw [← avg_mul']
  exact avg_congr fun x _ => by dsimp [tens]; ring

theorem get_test {f : α → ℝ} {g : β → ℝ} {u : α × β → ℝ} (hu : stable (s ×ˢ t) k u)
    {r : ℕ} {M : ℝ} (hr : 0 < r) (hm : 0 ≤ M)
    (hb : (pairing s t f g (fun x y => pr (s ×ˢ t) k (tens f g) (x,y)) ^ 2)^r ≤
      (M ^ 2)^r) :
    tst (s ×ˢ t) (tens f g) u ≤ ((s ×ˢ t).card:ℝ) * M := by
  rw [← tst_move _ hu]
  refine (tst_le ..).trans ?_
  have H := le_of_pow_le_pow_left₀ hr.ne' (sq_nonneg M) hb
  have h1 := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hm H
  rw [tens_energy] at h1
  by_cases he : (s ×ˢ t).Nonempty
  · exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr he.card_pos)).mp h1
  · simp [not_nonempty_iff_eq_empty.mp he,en]

variable {h r d : ℕ} {S T : Box h} {V : Finset (Fin h)}
  {q D M : ℝ} {f g : (Fin h → ℕ) → ℝ}

def Gaps (r d : ℕ) (S T : Box h) (V : Finset (Fin h)) (q : ℝ) :=
  ∀ i ∈ Vᶜ, Gap (rows r S T i) (mk d (Equiv.refl _)) (mk d (finRotate r)) (wk d) q

theorem bound_cycle (hp : Pinned S T V) (hv : V.card ≤ h/20000)
    (hf : ∀ u ∈ grid S ×ˢ grid T, |tens f g u| ≤ 1)
    (hs : (grid S).Nonempty) (ht : (grid T).Nonempty)
    (hq : 0 ≤ q) (hd : 0 < D) (hm : 0 ≤ M)
    (hg : Gaps r d S T V q)
    (hu : ∀ U : Finset (Fin h), Uᶜ.card ≤ h/10000 → U ⊆ Vᶜ → Dual S T d r U (tens f g) M)
    (hcost : q^(h/20000) + 2^h * M ≤ D^2) :
    cycMean (grid S) (kernel (grid T)
      (fun x y => pr (grid S ×ˢ grid T) (tags d V) (tens f g) (x,y))) r ≤ D := by
  rw [← matrix_mean,mean]
  have he : (grid (rows r S T)).Nonempty := by
    rw [← card_pos,(matChart S T (finRotate r)).card,cube,grid,Fintype.card_piFinset]
    exact prod_pos fun _ _ => card_pos.mpr (hs.product ht)
  rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr he.card_pos),mul_comm _ D]
  refine lift_scaled hq (by positivity) hd hg (fixed_batch (finRotate r)) (fixed_batch _)
    (batch_low hp hv hu) (batch_en hf) (batch_en hf) ?_
  have he' : (2:ℝ)^Vᶜ.card ≤ 2^h :=
    pow_le_pow_right₀ (by norm_num) (by simpa using card_le_univ Vᶜ)
  have h1 := (add_le_add le_rfl (mul_le_mul_of_nonneg_right he' hm)).trans hcost
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h1
    (Nat.cast_nonneg (α := ℝ) (grid (rows r S T)).card))

theorem combine {k : ℕ} {A : ℝ} (hp : Pinned S T V) (hv : V.card ≤ h/20000)
    (hf : ∀ u ∈ grid S, |f u| ≤ 1) (hg : ∀ u ∈ grid T, |g u| ≤ 1)
    (hs : (grid S).Nonempty) (ht : (grid T).Nonempty)
    (hq : 0 ≤ q) (hd : 0 < A) (hm : 0 ≤ M)
    (hgap : Gaps (2^(k+1)) d S T V q)
    (hu : ∀ U : Finset (Fin h), Uᶜ.card ≤ h/10000 → U ⊆ Vᶜ → Dual S T d (2^(k+1)) U (tens f g) M)
    (hc : q^(h/20000) + 2^h * M ≤ ((A^2)^(2^(k+1)))^2)
    (u) (hu' : stable (grid S ×ˢ grid T) (tags d V) u) :
    tst (grid S ×ˢ grid T) (tens f g) u ≤ ((grid S ×ˢ grid T).card:ℝ) * A := by
  have hh (p) (h : p ∈ grid S ×ˢ grid T) : |tens f g p| ≤ 1 := by
    rw [tens,abs_mul]
    obtain ⟨h1,h2⟩ := mem_product.mp h
    exact (mul_le_mul (hf _ h1) (hg _ h2) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
  refine get_test hu' (by positivity : 0 < 2^(k+1)) hd.le ?_
  exact (cyclic _ hs ht hf hg k).trans (bound_cycle hp hv hh hs ht hq (by positivity) hm hgap hu hc)

end CheckDD
