import Mathlib

/- A single monotone smooth transition, beginning at log(6/5).
Its width in the original integer variable is O(√X). -/
open Real Filter Finset
open scoped Topology
namespace SmoothStep
noncomputable section

lemma uniform : ∃ K : ℝ, 1 ≤ K ∧
    ∀ x : ℝ, 2 * |iteratedDeriv 2 smoothTransition x| ≤ K^2 := by
  have hc : Continuous (iteratedDeriv 2 smoothTransition) :=
    (show ContDiff ℝ 2 smoothTransition from smoothTransition.contDiff).continuous_iteratedDeriv 2
      (by norm_num)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0:ℝ) 1) hc.continuousOn
  refine ⟨|C|+2, by linarith [abs_nonneg C], ?_⟩
  intro x
  by_cases h : x ∈ Set.Icc (0:ℝ) 1
  · have h' := hC x h
    rw [Real.norm_eq_abs] at h'
    nlinarith [le_abs_self C, abs_nonneg C, sq_nonneg |C|]
  · have hex : ∃ c : ℝ, smoothTransition =ᶠ[𝓝 x] fun _ => c := by
      simp only [Set.mem_Icc, not_and] at h
      rcases lt_or_ge x 0 with hx|hx
      · refine ⟨0, ?_⟩
        filter_upwards [gt_mem_nhds hx] with y hy
        exact smoothTransition.zero_of_nonpos (le_of_lt hy)
      · refine ⟨1, ?_⟩
        filter_upwards [lt_mem_nhds (lt_of_not_ge (h hx))] with y hy
        exact smoothTransition.one_of_one_le (le_of_lt hy)
    obtain ⟨c,hc'⟩ := hex
    rw [hc'.iteratedDeriv_eq 2, iteratedDeriv_const]
    norm_num
    positivity

def ramp (w t : ℝ) := 2 * π * smoothTransition (w * (t - log (6/5:ℝ)))

lemma smooth (w : ℝ) (j : ℕ) : ContDiff ℝ j (ramp w) := by
  have h : ContDiff ℝ j smoothTransition := smoothTransition.contDiff
  exact contDiff_const.mul (h.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))

lemma slope {w : ℝ} (hw : 0 ≤ w) (t : ℝ) : 0 ≤ deriv (ramp w) t := by
  apply Monotone.deriv_nonneg
  intro x y h
  exact mul_le_mul_of_nonneg_left (smoothTransition.monotone
    (mul_le_mul_of_nonneg_left (sub_le_sub_right h _) hw)) (by positivity)

lemma curve {K : ℝ} (hK : 1 ≤ K)
    (hb : ∀ x : ℝ, 2 * |iteratedDeriv 2 smoothTransition x| ≤ K^2)
    (X : ℕ) (t : ℝ) : |iteratedDeriv 2 (ramp (√X / K)) t| ≤ π * X := by
  have hk : 0 < K := by linarith
  let w := √X / K
  have eq : w^2 * K^2 = X := by
    rw [← mul_pow, show w*K = √X from div_mul_cancel₀ _ hk.ne', Real.sq_sqrt (by positivity)]
  change |iteratedDeriv 2 (fun u => 2*π*smoothTransition (w*(u-log (6/5:ℝ)))) t| ≤ _
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_sub_const 2
    (fun v => smoothTransition (w*v)) (log (6/5:ℝ)), iteratedDeriv_comp_const_mul
      (show ContDiff ℝ (2:ℕ) smoothTransition from smoothTransition.contDiff) w]
  simp only [abs_mul, abs_of_pos pi_pos, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_nonneg (sq_nonneg w)]
  apply le_trans _ (le_of_eq (congrArg (fun u : ℝ => π*u) eq))
  have h := mul_le_mul_of_nonneg_left (hb (w*(t-log (6/5:ℝ)))) (show 0 ≤ π*w^2 by positivity)
  linarith

def sample (X : ℕ) (k : ℕ) := log ((k:ℝ)/X)
def R (X : ℕ) := Finset.Icc X (5*X/4)
def e (t : ℝ) := Complex.exp (Complex.I * (t:ℂ))
def bad (X : ℕ) (w : ℝ) := (R X).filter fun k => e (ramp w (sample X k)) ≠ 1

lemma low {X k : ℕ} {w : ℝ} (hw : 0 ≤ w) (hx : (0:ℝ) < X) (hk : k ∈ R X)
    (hl : 5*(k:ℝ) ≤ 6*X) : ramp w (sample X k) = 0 := by
  have hk' : (X:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have h : sample X k ≤ log (6/5:ℝ) := log_le_log (div_pos (hx.trans_le hk') hx)
    ((div_le_iff₀ hx).mpr (by linarith))
  rw [ramp, smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hw
    (sub_nonpos.mpr h)), mul_zero]

lemma high {X k : ℕ} {K : ℝ} (hK : 1 ≤ K) (hx : (0:ℝ) < X) (hk : k ∈ R X)
    (hl : 6*(X:ℝ)/5 + 3*K*√X ≤ k) : ramp (√X/K) (sample X k) = 2*π := by
  have hp : 0 < K := by linarith
  have hs : 0 < √(X:ℝ) := by positivity
  obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hk
  have hk' : (X:ℝ) ≤ k := by exact_mod_cast ha
  have hkp := hx.trans_le hk'
  have hu : 4*(k:ℝ) ≤ 5*X := by exact_mod_cast (show 4*k ≤ 5*X by omega)
  have hr : 1 - (6*(X:ℝ)/5)/k ≤ sample X k - log (6/5:ℝ) := by
    have he : 6*(X:ℝ)/5/k = (6/5:ℝ)/((k:ℝ)/X) := by field_simp
    rw [he]
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (6/5:ℝ)/((k:ℝ)/X))
    rw [Real.log_div (by norm_num) (by positivity)] at h
    unfold sample
    linarith
  have h1 : 1 ≤ √X/K * (1 - (6*(X:ℝ)/5)/k) := by
    have h := mul_le_mul_of_nonneg_left hl hs.le
    have h' := mul_le_mul_of_nonneg_left hu hp.le
    have eq := congrArg (fun y : ℝ => K*y) (Real.sq_sqrt hx.le)
    field_simp
    nlinarith [mul_pos hp hx]
  rw [ramp, smoothTransition.one_of_one_le
    (h1.trans (mul_le_mul_of_nonneg_left hr (by positivity))), mul_one]

lemma outside {X k : ℕ} {w : ℝ}
    (h : ramp w (sample X k) = 0 ∨ ramp w (sample X k) = 2*π) : k ∉ bad X w := by
  intro hk
  apply (Finset.mem_filter.mp hk).2
  rcases h with h|h
  · simp [h,e]
  · rw [h, e, mul_comm Complex.I]
    push_cast
    exact Complex.exp_two_pi_mul_I

lemma few {X : ℕ} {K : ℝ} (hK : 1 ≤ K) (hx : (0:ℝ) < X) (hs : 1 ≤ √(X:ℝ)) :
    ((bad X (√X/K)).card:ℝ) ≤ (3*K+2)*√X := by
  let a := 6*(X:ℝ)/5
  let b := a+3*K*√X
  have hp : 0 < K := by linarith
  have hab : a ≤ b := le_add_of_nonneg_right (by positivity)
  have sub : bad X (√X/K) ⊆ Finset.Icc ⌊a⌋₊ ⌊b⌋₊ := by
    intro k hk
    have hr := (Finset.mem_filter.mp hk).1
    have hl : a < k := by
      by_contra! h
      unfold a at h
      exact outside (Or.inl (low (by positivity) hx hr (by linarith))) hk
    have hu : (k:ℝ) < b := by
      by_contra! h
      exact outside (Or.inr (high hK hx hr h)) hk
    exact Finset.mem_Icc.mpr ⟨(Nat.floor_lt (by unfold a; positivity)).mpr hl |>.le,
      Nat.le_floor hu.le⟩
  have hfin : ((bad X (√X/K)).card : ℝ) ≤ ((Finset.Icc ⌊a⌋₊ ⌊b⌋₊).card:ℝ) :=
    by exact_mod_cast Finset.card_le_card sub
  have hf := Nat.floor_mono hab
  rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hfin
  have hb : (⌊b⌋₊:ℝ) ≤ b := Nat.floor_le (by unfold b a; positivity)
  unfold b at hb hfin
  linarith [Nat.lt_floor_add_one a]

def good (X : ℕ) (w : ℝ) :=
  (Finset.range (X+1)).filter fun m =>
    8*m ∈ R X ∧ 9*m ∈ R X ∧ 8*m ∉ bad X w ∧ 9*m ∉ bad X w

def diff (X : ℕ) (w : ℝ) (m : ℕ) :=
  ramp w (sample X (9*m)) - ramp w (sample X (8*m))

lemma count {X : ℕ} {K : ℝ} (hK : 1 ≤ K) (hx : 1000 ≤ X) (hs : 1000*K ≤ √(X:ℝ)) :
    (X:ℝ)/1000 ≤ (((good X (√X/K)).filter (fun m => diff X (√X/K) m = 0)).card:ℝ) ∧
    (X:ℝ)/1000 ≤ (((good X (√X/K)).filter (fun m => diff X (√X/K) m = 2*π)).card:ℝ) := by
  let w := √X/K
  have hp : 0 < K := by linarith
  have hxp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hw : 0 ≤ w := by unfold w; positivity
  have aux (m : ℕ) (hl : 125*X ≤ 1000*m) (hu : 1000*m ≤ 138*X)
      (d : ℝ) (hd : d = 0 ∨ d = 2*π)
      (hh : 9*m ∈ R X → ramp w (sample X (9*m)) = d) :
      m ∈ (good X w).filter (fun m => diff X w m = d) := by
    have h8 : 8*m ∈ R X := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h9 : 9*m ∈ R X := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have he8 := low hw hxp h8 (by exact_mod_cast (show 5*(8*m) ≤ 6*X by omega))
    have he9 := hh h9
    have hg : m ∈ good X w :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h8,h9,outside (Or.inl he8),
        outside (by rw [he9]; exact hd)⟩
    exact Finset.mem_filter.mpr ⟨hg, by rw [diff,he8,he9,sub_zero]⟩
  have transfer (U V : Finset ℕ) (h : X ≤ 1000*U.card) (hsub : U ⊆ V) :
      (X:ℝ)/1000 ≤ V.card := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1000), mul_comm]
    exact_mod_cast h.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))
  constructor
  · apply transfer (Finset.Icc (126*X/1000) (129*X/1000)) _ (by rw [Nat.card_Icc]; omega)
    intro m hm
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hm
    apply aux m (by omega) (by omega) 0 (Or.inl rfl)
    intro h9
    exact low hw hxp h9 (by exact_mod_cast (show 5*(9*m) ≤ 6*X by omega))
  · apply transfer (Finset.Icc (136*X/1000) (138*X/1000)) _ (by rw [Nat.card_Icc]; omega)
    intro m hm
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hm
    apply aux m (by omega) (by omega) (2*π) (Or.inr rfl)
    intro h9
    apply high hK hxp h9
    have h : 135*(X:ℝ) ≤ 1000*m := by exact_mod_cast (show 135*X ≤ 1000*m by omega)
    have hh := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (X:ℝ))
    push_cast
    nlinarith [Real.sq_sqrt hxp.le]

end
end SmoothStep

open SmoothStep in
theorem Conjectures.TriangleLogSaving.Cx5 :
let e := fun t : ℝ => Complex.exp (Complex.I * (t:ℂ))
let R := fun X : ℕ => Finset.Icc X (5*X/4)
let L := Real.log (5/4:ℝ)
∃ C : ℝ, 0 < C ∧
∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
∃ φ : ℝ → ℝ, (∀ j : ℕ, ContDiff ℝ j φ) ∧
 (∀ t ∈ Set.Icc 0 L, |iteratedDeriv 2 φ t| ≤ Real.pi*X) ∧
 (∀ t ∈ Set.Icc 0 L, 0 ≤ deriv φ t) ∧
 let t := fun k : ℕ => Real.log ((k:ℝ)/X)
 let B := (R X).filter (fun k => e (φ (t k)) ≠ 1)
 (B.card:ℝ) ≤ C*Real.sqrt X ∧
 let G := (Finset.range (X+1)).filter
   (fun m => 8*m ∈ R X ∧ 9*m ∈ R X ∧ 8*m ∉ B ∧ 9*m ∉ B)
 let D := fun m : ℕ => φ (t (9*m))-φ (t (8*m))
 (X:ℝ)/1000 ≤ ((G.filter (fun m => D m = 0)).card:ℝ) ∧
 (X:ℝ)/1000 ≤ ((G.filter (fun m => D m = 2*Real.pi)).card:ℝ) := by
  obtain ⟨K,hK,hb⟩ := SmoothStep.uniform
  have hp : 0 < K := by linarith
  have ht : Tendsto (fun X : ℕ => √(X:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hn⟩ := eventually_atTop.mp (ht.eventually_ge_atTop (1000*K))
  refine ⟨3*K+2,by positivity,max N 1000,by omega,?_⟩
  intro X hX
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hs := hn X (by omega)
  exact ⟨ramp (√X/K), smooth _, fun t _ => curve hK hb X t,
    fun t _ => slope (by positivity) t, few hK hx (by linarith),
    SmoothStep.count hK (by omega) hs⟩
