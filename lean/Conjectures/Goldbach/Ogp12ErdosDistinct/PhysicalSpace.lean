import Conjectures.Goldbach.Ogp12ErdosDistinct.IncidenceSquare
import Conjectures.Goldbach.Ogp12ErdosDistinct.DiskMass

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset Filter GaussianChen
noncomputable section

def NormalKernel (X : ℝ) (q : ℕ) (w : ℤ × ℤ) (p : ℤ → ℂ) : Prop :=
  Kernel X q w p ∧ (∑' k, ‖p k‖) = 1

def boundedMask (Y : ℝ) (q c : ℕ) (w : ℤ × ℤ) (f : ℤ × ℤ → ℂ) : Prop :=
  (∀ z, ‖f z‖ ≤ 1) ∧ ∀ z, f z ≠ 0 → (rad w : ℝ) * rad z ≤ Y ∧ rad w * rad z % q = c % q

def lineOp (q : ℕ) (w : ℤ × ℤ) (p : ℤ → ℂ) (f : ℤ × ℤ → ℂ) (z : ℤ × ℤ) :=
  ∑' k, p k * f (shift q w k z)

def dualKernel (p : ℤ → ℂ) (k : ℤ) := starRingEnd ℂ (p (-k))

def gram (q c : ℕ) (w : ℤ × ℤ) (p : ℤ → ℂ) (f : ℤ × ℤ → ℂ) :=
  lineOp q w (dualKernel p) (lineOp q w p (mask q c w f))

lemma dual_normal {X : ℝ} {q : ℕ} {w : ℤ × ℤ} {p : ℤ → ℂ} (hp : NormalKernel X q w p) :
    NormalKernel X q w (dualKernel p) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · apply (hp.1.1.preimage (Equiv.neg ℤ).injective.injOn).subset
    intro k hk
    change p (-k) ≠ 0
    exact fun h => hk (by simp [dualKernel, h])
  · have he : (∑' k : ℤ, p (-k)) = 1 := ((Equiv.neg ℤ).tsum_eq p).trans hp.1.2.1
    simp only [dualKernel, ← tsum_star, starRingEnd_apply, he, star_one]
  · intro k hk
    have hn : p (-k) ≠ 0 := fun h => hk (by simp [dualKernel, h])
    simpa using hp.1.2.2 (-k) hn
  · simp only [dualKernel, RCLike.norm_conj]
    exact ((Equiv.neg ℤ).tsum_eq (fun k => ‖p k‖)).trans hp.2

lemma line_bound {p : ℤ → ℂ} (hp : (Function.support p).Finite) (hp' : (∑' k, ‖p k‖) = 1)
    {f : ℤ × ℤ → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (q : ℕ) (w z : ℤ × ℤ) :
    ‖lineOp q w p f z‖ ≤ 1 := by
  have hz (k : ℤ) (hk : k ∉ hp.toFinset) : p k = 0 :=
    not_ne_iff.mp fun h => hk (hp.mem_toFinset.mpr h)
  rw [lineOp, tsum_eq_sum (s := hp.toFinset) (fun k hk => by rw [hz k hk, zero_mul])]
  rw [tsum_eq_sum (s := hp.toFinset) (fun k hk => by rw [hz k hk, norm_zero])] at hp'
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans_eq hp')
  intro k _; rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hf _)

theorem bounded_line {X Y : ℝ} {q c : ℕ} (hq : 1 ≤ q) {w : ℤ × ℤ} {p : ℤ → ℂ}
    (hp : NormalKernel X q w p) {f : ℤ × ℤ → ℂ} (hf : boundedMask Y q c w f) :
    boundedMask (2 * Y + 2 * X) q c w (lineOp q w p f) := by
  refine ⟨line_bound hp.1.1 hp.2 hf.1 q w, fun z hz => ?_⟩
  have hex : ∃ k, p k * f (shift q w k z) ≠ 0 := by
    by_contra! h; exact hz (by simp [lineOp, h])
  obtain ⟨k, hk⟩ := hex
  obtain ⟨hpk, hfk⟩ := mul_ne_zero_iff.mp hk
  obtain ⟨hn, hm⟩ := hf.2 _ hfk
  refine ⟨?_, ((shift_invariants hq w k z).2.symm.mul_left (rad w)).trans hm⟩
  nlinarith only [mul_le_mul_of_nonneg_left (shift_size q w k z) (Nat.cast_nonneg (α := ℝ) (rad w)),
    hp.1.2.2 k hpk, hn]

theorem bounded_gram {X : ℝ} {q : ℕ} (hq : 1 ≤ q) (c : ℕ) {w : ℤ × ℤ} {p : ℤ → ℂ}
    (hp : NormalKernel X q w p) {f : ℤ × ℤ → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    (hs : ∀ z, f z ≠ 0 → (rad w : ℝ) * rad z ≤ X) :
    boundedMask (10 * X) q c w (gram q c w p f) := by
  rw [show 10 * X = 2 * (2 * X + 2 * X) + 2 * X by ring]
  apply bounded_line hq (dual_normal hp)
  apply bounded_line hq hp
  refine ⟨fun z => ?_, fun z hz => ⟨hs z (mask_ne hz).2, (mask_ne hz).1⟩⟩
  unfold mask; split
  · exact hf z
  · simp

lemma direction_card {X θ : ℝ} (hx : 0 ≤ X) : ((directions X θ).card : ℝ) ≤ 60 * X := by
  have hs : directions X θ ⊆ (gBallPos ⌊X⌋₊).map lattice.toEmbedding := by
    intro w hw
    obtain ⟨hp, hu⟩ := direction_size hw
    exact mem_map.mpr ⟨lattice.symm w, mem_gBallPos.mpr ⟨(gnorm_pos_iff _).mp hp, hu⟩,
      lattice.apply_symm_apply _⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [card_map]
  exact (disk_card_bound _).trans (mul_le_mul_of_nonneg_left (Nat.floor_le hx) (by norm_num))

def aggregate (Q : Finset ℕ) (c : ℕ → ℕ) (p : ℕ → ℤ × ℤ → ℤ → ℂ)
    (f : ℤ × ℤ → ℤ × ℤ → ℂ) (w z : ℤ × ℤ) := ∑ q ∈ Q, gram q (c q) w (p q w) (f w) z

theorem physical_space {X θ : ℝ} (hx : 1 ≤ X) (hθ : θ < 1 / 8) {c : ℕ → ℕ}
    {Q : Finset ℕ} (hq : Q ⊆ unitModuli X θ c) {W : Finset (ℤ × ℤ)} (hw : W ⊆ directions X θ)
    {p : ℕ → ℤ × ℤ → ℤ → ℂ} (hp : ∀ q ∈ Q, ∀ w ∈ W, NormalKernel X q w (p q w))
    {f : ℤ × ℤ → ℤ × ℤ → ℂ} (hf : ∀ w ∈ W, ∀ z, ‖f w z‖ ≤ 1)
    (hs : ∀ w ∈ W, ∀ z, f w z ≠ 0 → (rad w : ℝ) * rad z ≤ X) :
    ∑ w ∈ W, ∑' z, ‖aggregate Q c p f w z‖ ^ 2 ≤ 540 * X * (1 + Real.log (10 * X)) ^ 64 := by
  have hx' : 0 < X := by linarith
  have hy : 1 ≤ 10 * X := by linarith
  have hr : (⌊X ^ θ⌋₊ : ℝ) ^ 4 ≤ 10 * X := by
    refine (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity : 0 ≤ X ^ θ)) 4).trans ?_
    rw [← Real.rpow_mul_natCast hx'.le]
    exact (Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith : θ * (↑(4 : ℕ) : ℝ) ≤ 1)).trans
      (by rw [Real.rpow_one]; linarith)
  have hqr : Q ⊆ Icc 1 ⌊X ^ θ⌋₊ := hq.trans (filter_subset _ _)
  have hc : ∀ q ∈ Q, (c q).Coprime q := fun _ h => (mem_filter.mp (hq h)).2
  have hb (q : ℕ) (h : q ∈ Q) (w : ℤ × ℤ) (h' : w ∈ W) :=
    bounded_gram (mem_Icc.mp (hqr h)).1 (c q) (hp q h w h') (hf w h') (hs w h')
  refine le_trans (physical_majorant hy hr hqr hc (fun w h => (direction_size (hw h)).1)
    (G := aggregate Q c p f) ?_ ?_) ?_
  · intro w h z
    refine (norm_sum_le _ _).trans (sum_le_sum fun q h' => ?_)
    have ht := hb q h' w h
    unfold hits; split
    · exact ht.1 _
    next hn => rw [not_ne_iff.mp fun he => hn (ht.2 z he).2, norm_zero]
  · intro w h z hz
    obtain ⟨q, h', hne⟩ := exists_ne_zero_of_sum_ne_zero hz
    exact Nat.le_floor (by rw [Nat.cast_mul]; exact ((hb q h' w h).2 z hne).1)
  · have hcard := (Nat.cast_le.mpr (card_le_card hw)).trans (direction_card hx'.le)
    have hl := one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg hy) : 1 ≤ 1 + Real.log (10 * X))
      (n := 64)
    linarith only [hcard, mul_le_mul_of_nonneg_left hl hx'.le]

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
