import Conjectures.Goldbach.Ogp14SieveAsymptotic.Part1Base

open Filter Topology
noncomputable section
namespace SieveBalance

-- The starting scale and both constants are independent of m.
lemma uniform_doubling {f g : ℕ → ℝ → ℝ} {D : ℕ → ℝ} {b C : ℝ}
    (hf : ∀ m, Tendsto (f m) atTop (𝓝 (D m)))
    (hb : b < 0) (hc : 0 < C)
    (h : ∀ᶠ x : ℝ in atTop, ∀ m, |g m x - f m x| ≤ C*x^b ∧ |g m x - f m (2*x)| ≤ C*x^b) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop, ∀ m, |g m x - D m| ≤ K*x^b := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  have hq := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) hb
  let B := 2*C / (1 - 2^b)
  have hB : 0 < B := div_pos (by positivity) (by linarith)
  have eq : 2*C + B*2^b = B := by
    have he : B * (1 - 2^b) = 2*C := div_mul_cancel₀ _ (by linarith)
    linarith
  refine ⟨C+B,by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop M, eventually_gt_atTop 0] with x hx hpos
  intro m
  have step (y : ℝ) (hy : M ≤ y) (h0 : 0 < y) :
      |f m y - f m (2*y)| + B*(2*y)^b ≤ B*y^b := by
    obtain ⟨h1,h2⟩ := hM y hy m
    rw [Real.mul_rpow (by norm_num) h0.le, ← mul_assoc]
    rw [abs_sub_comm (g m y)] at h1
    have h3 := abs_sub_le (f m y) (g m y) (f m (2*y))
    linarith [congrArg (fun t => t * y^b) eq]
  have bound (n : ℕ) : |f m x - f m (2^n*x)| + B*(2^n*x)^b ≤ B*x^b := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      have hxn : x ≤ 2^n*x := le_mul_of_one_le_left hpos.le (one_le_pow₀ (by norm_num))
      linarith [step _ (hx.trans hxn) (hpos.trans_le hxn),
        abs_sub_le (f m x) (f m (2^n*x)) (f m (2*(2^n*x)))]
  have lim := (hf m).comp
    ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).atTop_mul_const hpos)
  have close : |f m x - D m| ≤ B*x^b := by
    refine le_of_tendsto (tendsto_const_nhds.sub lim).abs (Eventually.of_forall fun n => ?_)
    exact (le_add_of_nonneg_right (by positivity)).trans (bound n)
  rw [add_mul]
  exact (abs_sub_le _ (f m x) _).trans (add_le_add (hM x hx m).1 close)

theorem uniform_assemble {r : ℝ} {d : ℕ → ℝ} {F G : ℕ → ℝ → ℝ}
    (hr : 7 ≤ r) (hd : ∀ m, Tendsto (F m) atTop (𝓝 (d m)))
    (hu : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ m : ℕ, ∀ Z : ℝ, X^alpha r ≤ Z → Z ≤ 2*X^alpha r →
        |G m X - F m Z * li X| ≤ C*X^(1-saving r+e)) :
    ∀ ε : ℝ, 0 < ε → ∃ C X₀ : ℝ, 0 < C ∧ ∀ X : ℝ, X₀ ≤ X → ∀ m : ℕ,
      |G m X - d m * li X| ≤ C*X^(1-saving r+ε) := by
  intro ε hε
  obtain ⟨ha,ha1,hk,_⟩ := exponents hr
  let e := min (ε/4) (saving r/4)
  have he : 0 < e := by unfold e; positivity
  have hb : -saving r + 2*e < 0 := by
    linarith [show e ≤ saving r/4 from min_le_right _ _]
  obtain ⟨A,hA,hf⟩ := hu e he
  let f := fun (m : ℕ) (X : ℝ) => F m (X ^ alpha r)
  let g := fun (m : ℕ) (X : ℝ) => G m X / li X
  have hlim : ∀ m, Tendsto (f m) atTop (𝓝 (d m)) :=
    fun m => (hd m).comp (tendsto_rpow_atTop ha)
  have hs : ∀ᶠ X : ℝ in atTop, ∀ m : ℕ,
      |g m X - f m X| ≤ (2*A/e)*X^(-saving r+2*e) ∧
      |g m X - f m (2*X)| ≤ (2*A/e)*X^(-saving r+2*e) := by
    filter_upwards [hf,eventually_ge_atTop 4] with X hF' hX
    intro m
    have hx0 : 0 < X := by linarith
    have aux (Z : ℝ) (h1 : X^alpha r ≤ Z) (h2 : Z ≤ 2*X^alpha r) :
        |g m X - F m Z| ≤ (2*A/e)*X^(-saving r+2*e) :=
      normalize hX he hA (hF' m Z h1 h2)
    constructor
    · exact aux _ le_rfl (le_mul_of_one_le_left (by positivity) (by norm_num))
    · apply aux
      · exact Real.rpow_le_rpow hx0.le (by linarith) ha.le
      · rw [Real.mul_rpow (by norm_num) hx0.le]
        have hh2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha1
        rw [Real.rpow_one] at hh2
        exact mul_le_mul_of_nonneg_right hh2 (by positivity)
  obtain ⟨B,hB,hclose⟩ := uniform_doubling hlim hb (by positivity) hs
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  refine ⟨B/Real.log 2, ?_⟩
  suffices ∀ᶠ X : ℝ in atTop, ∀ m, |G m X - d m*li X| ≤ B/Real.log 2 * X^(1-saving r+ε) by
    obtain ⟨M,hM⟩ := eventually_atTop.1 this
    exact ⟨M,by positivity,hM⟩
  filter_upwards [hclose,eventually_ge_atTop 4] with X h hX
  intro m
  have hx : 0 < X := by linarith
  have hlog := Real.log_pos (show 1 < X by linarith)
  have hli : 0 < li X := lt_of_lt_of_le (by positivity) (li_bounds hX).1
  calc
    _ = |g m X - d m| * li X := by
      unfold g
      rw [div_sub' hli.ne', mul_comm (li X), abs_div, abs_of_pos hli, div_mul_cancel₀ _ hli.ne']
    _ ≤ B*X^(-saving r+2*e) * (X/Real.log 2) := by
      exact mul_le_mul (h m) (li_bounds hX).2 hli.le (by positivity)
    _ = B/Real.log 2 * X^(1+(-saving r+2*e)) := by rw [Real.rpow_add hx 1,Real.rpow_one]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      linarith [show e ≤ ε/4 from min_le_left _ _]

end SieveBalance
end
