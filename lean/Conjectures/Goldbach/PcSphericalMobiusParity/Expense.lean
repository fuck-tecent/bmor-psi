import Conjectures.Goldbach.PcSphericalMobiusParity.Integral

open Finset Real
noncomputable section
namespace SpherePC

theorem absorb (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 ≤ x →
      x^n * exp (-c*x) ≤ K * exp (-(c/2)*x) := by
  have hn : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h2 : 0 < c/2 := by positivity
  refine ⟨n.factorial / (c/2)^n,by positivity,?_⟩
  intro x hx
  have ha := Real.pow_div_factorial_le_exp _ (mul_nonneg h2.le hx) n
  rw [mul_pow,div_le_iff₀ hn] at ha
  have hu : x^n ≤ (n.factorial / (c/2)^n) * exp (c/2*x) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (x^n),mul_comm (n.factorial:ℝ)]
    exact ha
  refine (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← exp_add]
  congr 2
  ring

theorem exp_weaker {x y c d : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (hd : 0 < d)
    (hcd : d ≤ c) : exp (-c*x) ≤ exp (-d*y) := by
  rw [exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
  exact mul_le_mul hcd hxy hy (hd.le.trans hcd)

def Budget (b k : ℕ) (κ C M D E c : ℝ) :=
  ∀ (h s : ℕ) (p : ℝ), 1 ≤ s → s ≤ h → (s:ℝ) ≤ p*h →
    (2*(s:ℝ)+1)*expense b h k κ C M D p ≤ E * exp (-c*s)

set_option maxHeartbeats 600000 in
theorem budget {b k : ℕ} {κ C M D : ℝ} (hb : 100 ≤ b) (hk : 0 < k) (hκ : 0 < κ)
    (hm : 0 < M) (hd : 0 < D) :
    ∃ E c : ℝ, 0 < E ∧ 0 < c ∧ Budget b k κ C M D E c := by
  let t := speed b k κ / 2
  let r := min (missRate b) (min (rareRate b/2) (t/2))
  have ht : 0 < t := half_pos (speed_pos b hk hκ)
  have hr : 0 < r := lt_min (miss_pos hb) (lt_min (half_pos (rare_pos hb)) (half_pos ht))
  obtain ⟨A,hA,ha⟩ := absorb 2 (rare_pos hb)
  obtain ⟨B,hB,hb'⟩ := absorb 4 ht
  obtain ⟨T,hT,hT'⟩ := absorb 1 hr
  let L := 8^4*((M+scale b^2)*C^2)
  let E := 2*(C^2+scale b^2*A) + (L*B+(1+D))
  have hL : 0 ≤ L := by unfold L; positivity
  have hE : 0 < E := by unfold E; positivity
  refine ⟨3*E*T,r/2,by positivity,by positivity,?_⟩
  intro h s p hs hsh hsp
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hp : 0 ≤ p*h := (Nat.cast_nonneg _).trans hsp
  have h0 : 0 ≤ (s:ℝ) := by positivity
  have h1 := exp_weaker h0 hsp hr (show r ≤ missRate b from min_le_left ..)
  have h2 := exp_weaker h0 (Nat.cast_le.mpr hsh) hr
    (show r ≤ rareRate b/2 from (min_le_right ..).trans (min_le_left ..))
  have h3 := exp_weaker h0 hsp hr (show r ≤ t/2 from (min_le_right ..).trans (min_le_right ..))
  have ht2 : r ≤ t/2 := (min_le_right ..).trans (min_le_right ..)
  have h4 := exp_weaker h0 hsp hr (show r ≤ t by linarith)
  have ha' := (ha h (by positivity)).trans (mul_le_mul_of_nonneg_left h2 hA.le)
  have hb'' := (hb' _ hp).trans (mul_le_mul_of_nonneg_left h3 hB.le)
  have h5 : expense b h k κ C M D p ≤ E * exp (-r*s) := by
    change 2 * (C^2 * exp (-missRate b * (p*h)) + (scale b*h)^2 * exp (-rareRate b*h)) +
      ((8*(p*h))^4 * ((M+scale b^2)*C^2) + (1+D)) * exp (-t * (p*h)) ≤ _
    dsimp only [E]
    have hu := mul_le_mul_of_nonneg_left hb'' hL
    dsimp only [L] at hu ⊢
    linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg C),
      mul_le_mul_of_nonneg_left ha' (sq_nonneg (scale b)),hu,
      mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 1+D)]
  refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans ?_
  calc
    _ ≤ (3*(s:ℝ))*(E * exp (-r*s)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 3*E * ((s:ℝ)^1 * exp (-r*s)) := by ring
    _ ≤ _ := by
      rw [mul_assoc (3*E)]
      exact mul_le_mul_of_nonneg_left (hT' _ h0) (by positivity)

end SpherePC
