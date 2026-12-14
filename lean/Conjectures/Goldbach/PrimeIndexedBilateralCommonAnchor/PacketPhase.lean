import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.IntegerEstimate

open Filter Finset MeasureTheory
open scoped Classical
namespace BilateralAnchor.Cost
open Mellin

noncomputable def cTable (f : ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ k ∈ range 10, ∑ a ∈ range (k+2), ∑ b ∈ range (k+1-a+1), f a b (k+1-a-b)

theorem cTable_bound {f : ℕ → ℕ → ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a b c, a+b+c ∈ Icc 1 10 → ‖f a b c‖ ≤ C) : ‖cTable f‖ ≤ 1210 * C := by
  have ht := table_bound (f:=fun a b c => ‖f a b c‖) hC fun a b c hj =>
    (abs_of_nonneg (norm_nonneg _)).le.trans (h a b c hj)
  refine le_trans ?_ ((le_abs_self _).trans ht)
  exact (norm_sum_le ..).trans (sum_le_sum fun _ _ =>
    (norm_sum_le ..).trans (sum_le_sum fun _ _ => norm_sum_le ..))

noncomputable def signedDensity (N x : ℕ) : ℝ :=
  table fun a b c => sliceNorm a b c N x * signedWeight a b

theorem signedDensity_bound (N x : ℕ) : |signedDensity N x| ≤ 1210*(sliceCap*100) := by
  refine table_bound (by unfold sliceCap; positivity) fun a b c hj => ?_
  obtain ⟨_,hu⟩ := mem_Icc.mp hj
  rw [abs_mul,abs_of_nonneg (sliceNorm_nonneg _ _ _ _ _)]
  exact mul_le_mul (sliceNorm_cap hu N x) (signedWeight_le (by omega) (by omega))
    (abs_nonneg _) (by unfold sliceCap; positivity)

variable {N x q l u : ℕ} (hN : 1 ≤ N) (χ : DirichletCharacter ℂ q) (t : ℝ)

theorem cTable_expand (S : Finset ℕ) :
    (∑ n ∈ S, (primeExpansion N hN n signedWeight:ℂ) * twist χ t n) =
      cTable (fun a b c => atomRange hN χ a b c t S * (signedWeight a b:ℂ)) := by
  simp only [primeExpansion,table,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,cTable,atomRange]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun n _ => mul_right_comm .. 

theorem signed_step {E : ℝ} (he : 0 ≤ E) (hl : 1 ≤ l) (hu : u ≤ N)
    (hr : ∑ n ∈ Ioc l u, repeatedError N n ≤ E)
    (ha : ∀ a b c, a+b+c ∈ Icc 1 10 →
      ‖atomRange hN χ a b c t (Ioc l u) -
        (if χ = 1 ∧ t = 0 then ((u-l:ℕ):ℂ) * (sliceNorm a b c N x:ℂ) else 0)‖ ≤ E) :
    ‖(∑ n ∈ Ioc l u, (specSigned N n:ℂ) * twist χ t n) -
      (if χ = 1 ∧ t = 0 then ((u-l:ℕ):ℂ) * (signedDensity N x:ℂ) else 0)‖ ≤ 121001 * E := by
  let f (a b c : ℕ) := (atomRange hN χ a b c t (Ioc l u) -
    (if χ = 1 ∧ t = 0 then ((u-l:ℕ):ℂ) * (sliceNorm a b c N x:ℂ) else 0)) *
      (signedWeight a b:ℂ)
  have ht : ‖cTable f‖ ≤ 1210 * (E * 100) := by
    refine cTable_bound (by positivity) fun a b c hj => ?_
    have := (mem_Icc.mp hj).2
    unfold f
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (ha a b c hj) (signedWeight_le (by omega) (by omega)) (abs_nonneg _) he
  have hi : cTable f = (∑ n ∈ Ioc l u, (primeExpansion N hN n signedWeight:ℂ) * twist χ t n) -
      (if χ = 1 ∧ t = 0 then ((u-l:ℕ):ℂ) * (signedDensity N x:ℂ) else 0) := by
    rw [cTable_expand hN χ t]
    by_cases hh : χ = 1 ∧ t = 0
    · simp only [cTable,f,ite_eq_left hh,sub_mul,sum_sub_distrib,signedDensity,table,
        Complex.ofReal_sum,Complex.ofReal_mul,mul_sum,mul_assoc]
    · simp only [cTable,f,ite_eq_right hh,sub_zero]
  rw [hi] at ht
  rw [show 121001 * E = E + 1210 * (E*100) by ring]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ ht)
  rw [← sum_sub_distrib]
  refine (norm_sum_le ..).trans ((sum_le_sum fun n hn => ?_).trans hr)
  obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
  rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (twist_bound ..)).trans
    (primeExpansion_diff hN (hl.trans_lt hn₁) (hn₂.trans hu) (F:=signedWeight)
      fun _ _ hu hv => signedWeight_le hu hv)

end BilateralAnchor.Cost

open Filter Finset MeasureTheory
open scoped Classical
namespace BilateralAnchor.Cost
open Mellin

theorem repeated_many (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ, (S.card:ℝ) ≤ (N:ℝ)/Real.log N ^ A ∧
      ∀ x ∈ Icc (N/5) (4*N/5), x ∉ S →
        ∀ l u : ℕ, x ≤ l → u ≤ x+1100*H N →
          ∑ n ∈ Ioc l u, repeatedError N n ≤ (H N:ℝ)/Real.log N ^ A := by
  filter_upwards [mesh_size 1,eventually_ge_atTop 60,height_tendsto.eventually_gt_atTop 0,
    repeatedError_small (A+A) (1/1100) (by norm_num)] with N hsize hn hh hs
  have hH : 0 < (H N:ℝ) := Nat.cast_pos.mpr hh
  have hh' : 26400 * H N ≤ N := by exact_mod_cast hsize.2.2.1
  have hp : 0 < Real.log N := lt_of_lt_of_le (by norm_num) hsize.2.1
  let L := Real.log N ^ A
  have hL : 0 < L := by unfold L; positivity
  let F := fun n => L * L * repeatedError N n
  have hf (n : ℕ) : 0 ≤ F n := mul_nonneg (by positivity) (repeatedError_nonneg ..)
  rw [pow_add] at hs
  let W := Ioc 0 (1100*H N)
  let S := (Icc (N/5) (4*N/5)).filter fun x => H N * L < ∑ i ∈ W, F (x+i)
  refine ⟨S,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (mul_pos hH hL)
    calc
      H N * L * S.card = ∑ _ ∈ S, H N * L := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ x ∈ S, ∑ i ∈ W, F (x+i) := sum_le_sum fun _ h => (mem_filter.mp h).2.le
      _ ≤ ∑ _ ∈ W, 1/1100 * (N:ℝ) := by
        rw [sum_comm]
        refine sum_le_sum fun i hi => (mass_image S (Icc 2 N) (fun x => x+i) F hf ?_ ?_).trans hs
        · intro x hx
          have := mem_Icc.mp (mem_filter.mp hx).1
          have := mem_Ioc.mp hi
          rw [mem_Icc]
          omega
        · intro x _ y _ he
          exact Nat.add_right_cancel he
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,show W.card = 1100*H N by simp [W]]
        change _ = H N * L * ((N:ℝ)/L)
        push_cast
        field_simp
  intro x hx hxs l u hxl hux
  have hx' : ∑ i ∈ W, F (x+i) ≤ H N * L :=
    le_of_not_gt fun h => hxs (mem_filter.mpr ⟨hx,h⟩)
  have hshift : ∑ n ∈ Ioc l u, F n ≤ ∑ i ∈ W, F (x+i) := by
    have h' : ∑ n ∈ Ioc l u, F n = ∑ n ∈ Ioc l u, F (x+(n-x)) :=
      sum_congr rfl fun n hn => by rw [Nat.add_sub_of_le (hxl.trans (mem_Ioc.mp hn).1.le)]
    rw [h']
    apply mass_image (Ioc l u) W (fun n => n-x) (fun i => F (x+i)) (fun _ => hf _)
    · intro n hn
      have := mem_Ioc.mp hn
      rw [mem_Ioc]
      omega
    · intro n hn m hm he
      have h₁ := mem_Ioc.mp hn
      have h₂ := mem_Ioc.mp hm
      change n-x = m-x at he
      omega
  have hfinal := hshift.trans hx'
  unfold F at hfinal
  rw [← mul_sum,mul_comm (H N:ℝ),mul_assoc] at hfinal
  rw [le_div_iff₀ hL,mul_comm]
  exact le_of_mul_le_mul_left hfinal hL

end BilateralAnchor.Cost

open Filter Finset MeasureTheory
open scoped Classical
namespace BilateralAnchor.Cost
open Mellin

theorem signed_phase (A B : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (t : ℝ), |t| ≤ (N : ℝ)^2 →
      (t = 0 ∨ (N:ℝ)/H N * Real.log N^(A+3) ≤ |t|) →
      ∃ S : Finset ℕ, (S.card : ℝ) ≤ (N : ℝ) / Real.log N ^ A ∧
        ∀ x ∈ Icc (N/5) (4*N/5), x ∉ S →
        ∀ l u : ℕ, x ≤ l → l ≤ u → u ≤ x+1100*H N →
        ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.log N ^ B →
        ∀ χ : DirichletCharacter ℂ q,
        ‖(∑ n ∈ Ioc l u, (specSigned N n:ℂ) * twist χ t n) -
          (if χ = 1 ∧ t = 0 then ((u-l:ℕ):ℂ) * (signedDensity N x:ℂ) else 0)‖ ≤
          (H N : ℝ) / Real.log N ^ A := by
  filter_upwards [atom_phase (A+1) B,repeated_many (A+1),eventually_ge_atTop 60,
    mesh_size 1,slice_log_grows.eventually_ge_atTop 121001] with N ha hr hn hm hl
  intro t ht ht'
  have hN : 1 ≤ N := by omega
  have hh : 26400 * H N ≤ N := by exact_mod_cast hm.2.2.1
  have hp : 0 < Real.log N := by linarith
  obtain ⟨S,_,hS,hgood⟩ := ha hN t ht ht'
  obtain ⟨R,hR,hbad⟩ := hr
  have budget (y C : ℝ) (hy : 0 ≤ y) (hC : C ≤ 121001) :
      C * (y/Real.log N^(A+1)) ≤ y / Real.log N ^ A := by
    rw [pow_succ,← div_div,← mul_div_assoc,div_le_iff₀ hp,mul_comm _ (Real.log N)]
    exact mul_le_mul_of_nonneg_right (hC.trans hl) (by positivity)
  refine ⟨S ∪ R,?_,?_⟩
  · refine (Nat.cast_le.mpr (card_union_le S R)).trans ?_
    rw [Nat.cast_add]
    exact (add_le_add hS hR).trans (by rw [← two_mul]; exact budget _ _ (by positivity) (by norm_num))
  intro x hx hx' l u hxl hlu hux q _ hq χ
  have hx₁ := mem_Icc.mp hx
  refine (signed_step hN χ t (by positivity) (by omega) (by omega)
    (hbad x hx (fun h => hx' (mem_union_right _ h)) l u hxl hux)
    (hgood x hx (fun h => hx' (mem_union_left _ h)) l u hxl hlu hux q hq χ)).trans ?_
  exact budget _ _ (by positivity) le_rfl

theorem signed_decays (A B : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (t : ℝ), |t| ≤ (N : ℝ)^2 →
      (N:ℝ)/H N * Real.log N^(A+3) ≤ |t| →
      ∃ S : Finset ℕ, (S.card : ℝ) ≤ (N : ℝ) / Real.log N ^ A ∧
        ∀ x ∈ Icc (N/5) (4*N/5), x ∉ S →
        ∀ l u : ℕ, x ≤ l → l ≤ u → u ≤ x+1100*H N →
        ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.log N ^ B →
        ∀ χ : DirichletCharacter ℂ q,
        ‖∑ n ∈ Ioc l u, (specSigned N n:ℂ) * twist χ t n‖ ≤ (H N : ℝ) / Real.log N ^ A := by
  filter_upwards [signed_phase A B,height_tendsto.eventually_gt_atTop 0,
    mesh_size 1] with N h hh hs t ht ht'
  have hp : 0 < Real.log N := lt_of_lt_of_le (by norm_num) hs.2.1
  have hn : 0 < (N:ℝ) := lt_of_lt_of_le (by norm_num) hs.1
  have ht₁ : t ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) ht')
  simpa only [ht₁,and_false,ite_false,sub_zero] using h t ht (Or.inr ht')

theorem signed_characters (A B : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      ∃ S : Finset ℕ, (S.card : ℝ) ≤ (N : ℝ) / Real.log N ^ A ∧
        ∀ x ∈ Icc (N/5) (4*N/5), x ∉ S →
          SliceCharacters x (x+1100*H N) (Real.log N ^ B) ((H N : ℝ) / Real.log N ^ A)
            (specSigned N) (signedDensity N x) ∧
          SliceUnits x (x+1100*H N) (Real.log N ^ B) (specSigned N) := by
  filter_upwards [signed_phase A B,log_le_specV B] with N h hv
  obtain ⟨S,hS,hgood⟩ := h 0 (by simp) (Or.inl rfl)
  refine ⟨S,hS,fun x hx hx' => ⟨?_,slice_signed_units hv⟩⟩
  intro l u hl hlu hu q hq hq' χ
  let _ : NeZero q := ⟨hq.ne'⟩
  simpa only [twist,phase,zero_mul,Complex.ofReal_zero,Complex.exp_zero,mul_one,and_true]
    using hgood x hx hx' l u hl hlu hu q hq' χ

end BilateralAnchor.Cost
