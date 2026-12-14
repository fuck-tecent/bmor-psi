import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.DirectionalCosts

/-! Averaging the two directional inequalities.
The targets are fixed in each Cauchy step and averaged before the final
variance estimate. The first loss is removed before taking the second square. -/
noncomputable section
namespace ShortAP.Directional
open Finset
open scoped BigOperators

private def diffAvg (q : ℕ) (F : ℤ → ℝ) := 𝔼 a ∈ segment q, 𝔼 b ∈ segment q, F (b-a)

private theorem diff_mono {q : ℕ} {F G : ℤ → ℝ}
    (h : ∀ i, |i| ≤ (q:ℤ) → F i ≤ G i) : diffAvg q F ≤ diffAvg q G := by
  refine expect_le_expect fun a ha => expect_le_expect fun b hb => h _ ?_
  obtain ⟨ha,ha'⟩ := mem_Ico.mp ha
  obtain ⟨hb,hb'⟩ := mem_Ico.mp hb
  rw [abs_le]
  omega

private theorem diff_mul (q : ℕ) (c : ℝ) (F : ℤ → ℝ) :
    diffAvg q (fun i => c * F i) = c * diffAvg q F := by
  simp only [diffAvg, mul_expect]

private theorem diff_add (q : ℕ) (F G : ℤ → ℝ) :
    diffAvg q (fun i => F i + G i) = diffAvg q F + diffAvg q G := by
  simp only [diffAvg, expect_add_distrib]

private theorem diff_const {q : ℕ} (hq : 0 < q) (c : ℝ) :
    diffAvg q (fun _ => c) = c := by simp only [diffAvg, expect_const (seg_ne hq)]

private theorem diff_sq (q : ℕ) (F : ℤ → ℝ) :
    (diffAvg q F)^2 ≤ diffAvg q (fun h => (F h)^2) := by
  unfold diffAvg
  exact (exp_sq _ _).trans (expect_le_expect fun a _ => exp_sq _ _)

private theorem diff_expect (q : ℕ) (E : Finset ℤ) (F : ℤ → ℤ → ℝ) :
    (𝔼 n ∈ E, diffAvg q (F n)) = diffAvg q (fun i => 𝔼 n ∈ E, F n i) := by
  unfold diffAvg
  rw [expect_comm]
  exact expect_congr rfl fun _ _ => expect_comm _ _ _

namespace Scheme
variable {m a b : ℕ} (p : Scheme m a b) {D : Vec m → ℤ → ℝ}

private def source (D : Vec m → ℤ → ℝ) (n : ℤ) (l : Vec m) (x : ℤ) :=
  target p.A p.B p.W p.ν p.f l x * D l (n-x)

private def mean (F : ℤ → Vec m → ℤ → ℝ) :=
  𝔼 n ∈ p.E, 𝔼 l ∈ box m p.q, (∑ x ∈ p.J, F n l x) / p.Z

private theorem mean_sq (F : ℤ → Vec m → ℤ → ℝ) (G : ℤ → ℤ → Vec m → ℤ → ℝ)
    (h : ∀ n, (𝔼 l ∈ box m p.q, (∑ x ∈ p.J, F n l x) / p.Z)^2 ≤
      2^m*p.C * diffAvg p.q (fun i => 𝔼 l ∈ box m p.q, (∑ x ∈ p.J, G i n l x) / p.Z)) :
    (p.mean F)^2 ≤ 2^m*p.C * diffAvg p.q (fun i => p.mean (G i)) := by
  unfold mean
  refine (exp_sq _ _).trans ((expect_le_expect fun n _ => h n).trans_eq ?_)
  rw [← mul_expect, diff_expect]

private theorem initial_sq (hd : p.Admissible D) :
    (p.mean (p.source D))^2 ≤ 2^m*p.C * diffAvg p.q (fun h =>
      p.mean (fun n => p.first D n h)) := by
  apply p.mean_sq
  intro n
  have he : (𝔼 l ∈ box m p.q, (∑ x ∈ p.J, p.source D n l x) / p.Z) =
      (𝔼 l ∈ box m p.q, (∑ x ∈ p.J, weight p.A p.W p.f l x * p.start D n l x) / p.Z) := by
    refine expect_congr rfl fun l hl => congrArg (· / p.Z) (sum_congr rfl fun x hx => ?_)
    exact (p.start_eq hd n hl hx).symm
  rw [he]
  refine box_step (p.start D n) p.hZ p.hq p.hR p.hA p.hf p.hν p.hC p.mass_A ?_
  intro l x h
  obtain ⟨hl,hx,_⟩ := p.center_mem (left_ne_zero_of_mul h)
  exact ⟨hl,hx⟩

private theorem kept_sq {h : ℤ} (hh : |h| ≤ (p.q:ℤ)) :
    (p.mean (fun n => p.kept D n h))^2 ≤ 2^m*p.C * diffAvg p.q (fun k =>
      p.mean (fun n => p.last D n h k)) := by
  apply p.mean_sq
  intro n
  by_cases he : h = 0
  · simp [he, kept, last, diffAvg]
  simp only [kept, last, ite_eq_right he]
  refine box_step (p.middle D n h) p.hZ p.hq p.hS (p.pair_shift h)
    p.hf p.hν p.hC (p.mass_pair hh) ?_
  intro l x ht
  obtain ⟨hl,hx,_⟩ := p.center_mem (left_ne_zero_of_mul (right_ne_zero_of_mul ht))
  exact ⟨hl,hx⟩

private theorem remove_loss (hd : p.Admissible D) :
    diffAvg p.q (fun h => p.mean (fun n => p.first D n h)) ≤
      diffAvg p.q (fun h => p.mean (fun n => p.kept D n h)) +
        9*p.C*lossOne p.q p.L p.A p.B p.r p.s := by
  let F := fun h => 𝔼 l ∈ box m p.q, lossCost p.L (loss (formsS1 p.A p.B p.r p.s l) h)
  change _ ≤ _ + 9*p.C*diffAvg p.q F
  rw [← diff_mul, ← diff_add]
  apply diff_mono
  intro h hh
  unfold mean
  rw [← expect_const p.hE (9*p.C*F h), ← expect_add_distrib]
  refine expect_le_expect fun n _ => ?_
  unfold F
  rw [mul_expect, ← expect_add_distrib]
  exact expect_le_expect fun l hl => p.first_le hd n hh hl

private theorem last_mean {δ : ℝ} (hδ : 0 < δ) (hv : p.Variance δ) (hd : p.Admissible D) :
    diffAvg p.q (fun h => diffAvg p.q (fun k => p.mean (fun n => p.last D n h k))) ≤
      1000*δ + 81*p.C*lossTwo p.q p.L p.A p.B p.r p.s := by
  let F := fun h k => 𝔼 l ∈ box m p.q,
    if h = 0 then 0 else lossCost p.L (loss (formsS2 p.A p.B p.r p.s l h) k)
  have he : lossTwo p.q p.L p.A p.B p.r p.s =
      diffAvg p.q (fun h => diffAvg p.q (F h)) := by
    unfold lossTwo diffAvg F
    refine expect_congr rfl fun h₁ _ => expect_congr rfl fun h₂ _ => ?_
    simp only [sub_eq_zero, eq_comm (a := h₂) (b := h₁)]
  rw [he, ← diff_mul, ← diff_const p.hq (1000*δ), ← diff_add]
  refine diff_mono fun h hh => ?_
  rw [← diff_mul, ← diff_const p.hq (1000*δ), ← diff_add]
  refine diff_mono fun k hk => ?_
  unfold F mean
  rw [expect_comm, mul_expect, ← expect_const (box_ne m p.hq) (1000*δ), ← expect_add_distrib]
  exact expect_le_expect fun l hl => p.last_le hδ hv hd hh hk hl


private theorem two_squares {δ : ℝ} (hδ : 0 < δ) (hv : p.Variance δ) (hd : p.Admissible D)
    (h₁ : lossOne p.q p.L p.A p.B p.r p.s ≤ δ)
    (h₂ : lossTwo p.q p.L p.A p.B p.r p.s ≤ δ) :
    ∃ t : ℝ, (p.mean (p.source D))^2 ≤ 2^m*p.C*(t + 9*p.C*δ) ∧
      t^2 ≤ 2^m*p.C*(1000*δ + 81*p.C*δ) := by
  have hc := p.hC
  have hM : 0 ≤ 2^m*p.C := by positivity
  refine ⟨diffAvg p.q (fun h => p.mean (fun n => p.kept D n h)), ?_, ?_⟩
  · refine (p.initial_sq hd).trans (mul_le_mul_of_nonneg_left ((p.remove_loss hd).trans ?_) hM)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (by positivity))
  · refine (diff_sq _ _).trans ((diff_mono (fun h hh => p.kept_sq (D := D) hh)).trans ?_)
    rw [diff_mul]
    refine mul_le_mul_of_nonneg_left ((p.last_mean hδ hv hd).trans ?_) hM
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ (by positivity))

private theorem tolerance {ε C : ℝ} (hε : 0 < ε) (hc : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M t v : ℝ, 0 ≤ M → M ≤ 16*C →
      v^2 ≤ M*(t+9*C*δ) → t^2 ≤ M*(1000*δ+81*C*δ) → |v| ≤ ε := by
  let M₀ := 16*C
  let τ := ε^2/(2*M₀)
  have hM₀ : 0 < M₀ := by unfold M₀; positivity
  have hτ : 0 < τ := by unfold τ; positivity
  let δ := min (τ^2/(M₀*(1000+81*C))) (τ/(9*C))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  intro M t v hM hM' hv ht
  have h₁ : 9*C*δ ≤ τ := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 9*C)).mp (min_le_right _ _)
  have h₂ : M₀*(1000+81*C)*δ ≤ τ^2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < M₀*(1000+81*C))).mp (min_le_left _ _)
  have ht' : t ≤ τ := by
    refine le_trans (le_abs_self t) ((sq_le_sq₀ (abs_nonneg _) hτ.le).mp ?_)
    rw [sq_abs]
    refine ht.trans ((mul_le_mul_of_nonneg_right hM' (by positivity)).trans ?_)
    rw [← add_mul, ← mul_assoc]
    exact h₂
  refine (sq_le_sq₀ (abs_nonneg _) hε.le).mp ?_
  rw [sq_abs]
  refine hv.trans ((mul_le_mul_of_nonneg_left (add_le_add ht' h₁) hM).trans ?_)
  refine (mul_le_mul_of_nonneg_right hM' (by positivity)).trans_eq ?_
  change M₀ * (τ+τ) = _
  unfold τ
  field_simp
  ring

theorem choose_delta {ε : ℝ} (hε : 0 < ε) {C : ℝ} (hC : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {m a b : ℕ} (p : Scheme m a b), p.C = C →
      p.Variance δ → lossOne p.q p.L p.A p.B p.r p.s ≤ δ →
      lossTwo p.q p.L p.A p.B p.r p.s ≤ δ → TestBound p.q p.A p.B p.W p.ν p.f p.E p.J p.Z ε := by
  obtain ⟨δ,hδ,ht⟩ := tolerance hε hC
  refine ⟨δ,hδ,?_⟩
  intro m a b p hc hv h₁ h₂ D hD hnice
  obtain ⟨t,hu,hl⟩ := p.two_squares hδ hv (D := D) ⟨hD,hnice⟩ h₁ h₂
  rw [hc] at hu hl
  rw [expect_comm]
  refine ht (2^m * C) t (p.mean (p.source D)) (by positivity) ?_ hu hl
  have hm : (2:ℝ)^m ≤ 2^4 := pow_le_pow_right₀ (by norm_num) p.mq
  exact mul_le_mul_of_nonneg_right (hm.trans_eq (by norm_num)) (by positivity)

end Scheme
end ShortAP.Directional
