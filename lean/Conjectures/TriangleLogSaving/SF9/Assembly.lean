import Conjectures.TriangleLogSaving.SF9.Large

/- The separation into small and large square factors and the use
   of Mellin analysis follow Gorodetsky, Matomäki, Radziwiłł and
   Rodgers, arXiv 2006.04060. Here finite Fourier sums and direct
   rational spacing control the small factors. For the large ones
   the available critical-line bound permits a single application
   of the weighted mean value inequality. -/
noncomputable section
open MeasureTheory Finset
namespace SquareWindow

def cell (f : ℕ → ℝ) (n : ℕ) :=
  (Set.Ico (n:ℝ) (n+1:ℝ)).indicator (fun _ => (f n)^2)

def major (M : ℕ) (f : ℕ → ℝ) (x : ℝ) := ∑ n ∈ range M, cell f n x

lemma cell_int (f : ℕ → ℝ) (n : ℕ) : Integrable (cell f n) :=
  (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by simp))

lemma major_int (M : ℕ) (f : ℕ → ℝ) : Integrable (major M f) :=
  integrable_finsetSum _ (fun n _ => cell_int f n)

lemma major_value {M : ℕ} (f : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) (hm : x < M) :
    (f ⌊x⌋₊)^2 ≤ major M f x := by
  have hmem : x ∈ Set.Ico (⌊x⌋₊:ℝ) ((⌊x⌋₊:ℝ)+1) :=
    ⟨Nat.floor_le hx,Nat.lt_floor_add_one x⟩
  have hh : cell f ⌊x⌋₊ x = (f ⌊x⌋₊)^2 := Set.indicator_of_mem hmem _
  rw [← hh]
  exact single_le_sum (f := fun n => cell f n x)
    (fun n _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
    (mem_range.mpr ((Nat.floor_lt hx).mpr hm))

lemma major_sum (M : ℕ) (f : ℕ → ℝ) (X : ℝ) :
    (∫ x in Set.Icc X (2*X), major M f x) ≤ ∑ n ∈ range M, (f n)^2 := by
  have hn (x : ℝ) : 0 ≤ major M f x :=
    sum_nonneg (fun _ _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
  apply (setIntegral_le_integral (major_int M f) (Filter.Eventually.of_forall hn)).trans_eq
  unfold major
  rw [integral_finsetSum _ (fun n _ => cell_int f n)]
  apply sum_congr rfl
  intro n _
  unfold cell
  rw [integral_indicator_const _ measurableSet_Ico,Real.volume_real_Ico,add_sub_cancel_left,
    max_eq_left zero_le_one,one_smul]

def part (D H n : ℕ) := ∑ d ∈ Icc 1 D, centered d H n

lemma disc_major {X : ℝ} {H : ℕ} (hx : 2 ≤ X) (hh : 1 ≤ H) (hhx : (H:ℝ) ≤ X) :
    (∫ x in Set.Icc X (2*X), major (cap X) (part (cut X H) H) x) ≤
      (4*smallC)*budget X H :=
  (major_sum _ _ _).trans (small_discrete hx hh hhx
    (cut_pos hx (by exact_mod_cast hh)) (cut_hi hx) (cap_hi hx))

lemma den_error {X : ℝ} {H : ℕ} (hx : 2 ≤ X) (hhx : (H:ℝ) ≤ X) :
    |H * ((∑ d ∈ Icc 1 (cap X), den d) - 6/Real.pi^2)| ≤ 1 := by
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (den_tail (cap X)) (Nat.cast_nonneg H)).trans
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [cap_lo hx]

lemma three_sq {a b c : ℝ} (hc : |c| ≤ 1) :
    (a+b+c)^2 ≤ 3*(a^2+b^2+1) := by
  have h := abs_le.mp hc
  nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]

lemma combine_pt {X x : ℝ} {H : ℕ} (hx : 2 ≤ X) (hh : 1 ≤ H) (hhx : (H:ℝ) ≤ X)
    (ht : x ∈ Set.Icc X (2*X)) :
    err H x ^ 2 ≤ 3 * (major (cap X) (part (cut X H) H) x +
      ‖big (cut X H) (cap X) (x+H) - big (cut X H) (cap X) x‖^2 + 1) := by
  have hx₀ : 0 ≤ x := by linarith [ht.1]
  have hn : x + H ≤ (cap X:ℝ)^2 := by linarith [cap_sq hx,ht.2]
  have ht' : x < cap X := by
    unfold cap
    linarith [Nat.lt_floor_add_one (3*X),ht.2]
  have hdc := cut_le_cap hx (by exact_mod_cast hh : 1 ≤ (H:ℝ)) hhx
  rw [split_mass hx₀ hn hdc]
  apply (three_sq (den_error hx hhx)).trans
  rw [big_window _ _ hx₀]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (major_value _ hx₀ ht') le_rfl) le_rfl) (by norm_num)


lemma int_estimate (rh : RiemannHypothesis) : IntEstimate := by
  obtain ⟨K,hk,hb⟩ := large_bound rh
  have hc : 0 < smallC := by unfold smallC; positivity
  refine ⟨3*(4*smallC+K+1),by positivity,?_⟩
  intro X H hx hh hhx
  have hx₀ : 0 < X := by linarith
  have hh₁ : 1 ≤ (H:ℝ) := by exact_mod_cast hh
  have hh₀ : 0 < (H:ℝ) := by linarith
  let D := cut X H
  let N := cap X
  let S := Set.Icc X (2*X)
  let g := major N (part D H)
  let j := fun x => ‖big D N (x+H) - big D N x‖^2
  have hi : IntegrableOn g S := (major_int _ _).integrableOn
  have hj : IntegrableOn j S := big_int _ _ _ _
  have h1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) S := integrableOn_const (by unfold S; simp)
  have hi' : IntegrableOn (fun x => g x + j x) S := hi.add hj
  have hi'' : IntegrableOn (fun x => g x + j x + 1) S := hi'.add h1
  have ha : (∫ x in S, g x) ≤ 4*smallC*budget X H := disc_major hx hh hhx
  have ha' : (∫ x in S, j x) ≤ K*budget X H := hb X H hx hh₁ hhx
  have ht : (∫ _x in S, (1:ℝ)) ≤ budget X H := by
    unfold S
    rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (by linarith),smul_eq_mul,
      mul_one,show 2*X-X = X by ring]
    exact (le_mul_of_one_le_right hx₀.le (Real.one_le_sqrt.mpr hh₁)).trans
      (le_add_of_nonneg_right (by positivity))
  calc
    _ ≤ ∫ x in S, 3*(g x + j x + 1) := by
      exact setIntegral_mono_on (errInt hx hh₀) (hi''.const_mul 3) measurableSet_Icc
        (fun _ ht' => combine_pt hx hh hhx ht')
    _ ≤ _ := by
      rw [integral_const_mul,integral_add hi' h1,integral_add hi hj]
      linarith

end SquareWindow
end
