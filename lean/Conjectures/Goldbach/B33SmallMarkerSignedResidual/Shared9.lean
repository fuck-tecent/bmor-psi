import Conjectures.Cuts.Task489a40c6a852ca12aefaa364
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared2
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared4
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared5
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared8
import Mathlib

section

namespace B33RawWindowDecay

open Finset Filter Real B33ZeroWindow B33WindowScales B33ScaleLoss B33RawWindowBudget
open B33ActualSmoothingEdge B33NonzeroAggregation B33RHKernelMain
noncomputable section

private theorem edge_power {n P Q₀ W J : ℕ} {D : ℝ} (hn : 1 ≤ n) (hP : 0 < P)
    (hPQ : Q₀ ≤ P) (hPm : (P:ℝ) ≤ (n:ℝ)^(59/128:ℝ))
    (hW : (W:ℝ) ≤ (n:ℝ)^(255/256:ℝ)/P) :
    2*(P:ℝ)*(3*(W:ℝ)+Q₀)*(J:ℝ)^2*L n*pointCap D n ≤
      (8*4097*D^4)*(J:ℝ)^2*(n:ℝ)^(1021/1024:ℝ) := by
  let x := (n:ℝ)
  have hx : 0 < x := by dsimp [x]; exact_mod_cast (show 0 < n by omega)
  have hx₁ : 1 ≤ x := by dsimp [x]; exact_mod_cast hn
  have hP₀ : (0:ℝ) < P := by exact_mod_cast hP
  have hq : (Q₀:ℝ) ≤ P := by exact_mod_cast hPQ
  have hPW : (P:ℝ)*W ≤ x^(255/256:ℝ) := by
    rw [mul_comm]
    exact (le_div_iff₀ hP₀).mp hW
  have hPQ' : (P:ℝ)*Q₀ ≤ x^(255/256:ℝ) := by
    calc
      _ ≤ (P:ℝ)*P := mul_le_mul_of_nonneg_left hq hP₀.le
      _ ≤ (x^(59/128:ℝ))*(x^(59/128:ℝ)) := mul_le_mul hPm hPm hP₀.le (by positivity)
      _ ≤ _ := by
        rw [←Real.rpow_add hx]
        exact Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)
  have hL : L n ≤ 4097*x^(1/4096:ℝ) := by
    have h := Real.log_le_rpow_div hx.le (by norm_num : (0:ℝ) < 1/4096)
    have h₁ := Real.one_le_rpow hx₁ (by norm_num : (0:ℝ) ≤ 1/4096)
    unfold L
    dsimp only [x] at h h₁ ⊢
    linarith only [h,h₁]
  have hPL : 2*(P:ℝ)*(3*(W:ℝ)+Q₀) ≤ 8*x^(255/256:ℝ) := by
    nlinarith only [hPW,hPQ']
  have hL₀ : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hcap := pointCap_nonneg D n
  calc
    _ ≤ (8*x^(255/256:ℝ))*(J:ℝ)^2*(4097*x^(1/4096:ℝ))*pointCap D n := by
      gcongr
    _ = (8*4097*D^4)*(J:ℝ)^2*(x^(255/256:ℝ)*(x^(1/4096:ℝ)*x^(12/65536:ℝ))) := by
      dsimp only [pointCap,x]
      ring
    _ ≤ _ := by
      rw [←Real.rpow_add hx,←Real.rpow_add hx]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)) (by positivity)

theorem raw_dyadic_decay (hRH : RiemannHypothesis) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (P Q₀ lo hi : ℕ) (Q : Finset ℕ),
      0 < Q₀ → Q₀ ≤ P → (P:ℝ) ≤ (n:ℝ)^(59/128:ℝ) → lo ≤ n/P → hi ≤ n →
      Q ⊆ Ico Q₀ (Q₀+Q₀) → (∀ q ∈ Q,q.Prime ∧ U n < q ∧ q.Coprime n ∧ q ≤ n) →
      ‖rawWindow n lo hi (shifts n) (markerPairs n P Q)‖ ≤
        ((2*3^16:ℝ)*(shifts n:ℝ)^2*n)/(L n)^A +
          C*(shifts n:ℝ)^2*(n:ℝ)^(1021/1024:ℝ) := by
  obtain ⟨C,hC,hsmooth⟩ := B33SmoothedDecay.smoothed_dyadic_decay hRH A
  obtain ⟨D,hD,hτ⟩ := divisor_power_constant
  refine ⟨C+(8*4097*D^4),add_pos_of_pos_of_nonneg hC (by positivity),?_⟩
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpmax := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 69/128)).comp hcast).eventually_ge_atTop
    (2:ℝ)
  filter_upwards [hsmooth,eventual_sizes,hpmax,eventually_ge_atTop (8:ℕ)] with n hsm hn hnm hn₈
  intro P Q₀ lo hi Q hQ₀ hQP hPmax hlo hhi hbox hQ
  obtain ⟨hn₁,hnW,_,_⟩ := hn
  let W := width n P
  let J := shifts n
  let S := markerPairs n P Q
  have hP : 0 < P := hQ₀.trans_le hQP
  have hx : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx₁ : (1:ℝ) ≤ n := by exact_mod_cast hn₁
  have hPr : (1:ℝ) ≤ P := by exact_mod_cast hP
  obtain ⟨hW,_,hWmax⟩ := width_bounds hn₁ hP hPmax hnW
  have hWn : W ≤ n := by
    have h₁ : (W:ℝ) ≤ (n:ℝ)^(255/256:ℝ)/P := hWmax
    have h₂ := h₁.trans (div_le_self (by positivity) hPr)
    exact_mod_cast h₂.trans (Real.rpow_le_self_of_one_le hx₁ (by norm_num))
  have hJn : J ≤ n := by
    have h : (J:ℝ) ≤ (n:ℝ)^(1/32:ℝ) := Nat.floor_le (by positivity)
    exact_mod_cast h.trans (Real.rpow_le_self_of_one_le hx₁ (by norm_num))
  have hPP : P+P ≤ n := by
    change (2:ℝ) ≤ (n:ℝ)^(69/128:ℝ) at hnm
    have h : (P:ℝ)+(P:ℝ) ≤ n := calc
      _ ≤ (2:ℝ)*(n:ℝ)^(59/128:ℝ) := by linarith
      _ ≤ (n:ℝ)^(69/128:ℝ)*(n:ℝ)^(59/128:ℝ) := mul_le_mul_of_nonneg_right hnm (by positivity)
      _ = _ := by rw [←Real.rpow_add hx,show (69/128:ℝ)+59/128=1 by norm_num,Real.rpow_one]
    exact_mod_cast h
  have hS : S ⊆ (Ico P (P+P)).product (Ico Q₀ (Q₀+Q₀)) := by
    intro j hj
    obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp hj).1
    exact mem_product.mpr ⟨hp,hbox hq⟩
  have hmarks (j : ℕ × ℕ) (hj : j ∈ S) :
      1 < j.1 ∧ 1 < j.2 ∧ j.1.Coprime n ∧ j.2.Coprime n ∧
        j.1.Coprime j.2 ∧ j.1 ≤ n ∧ j.2 ≤ n := by
    obtain ⟨hj',hpN,hpq⟩ := mem_filter.mp hj
    obtain ⟨hp,hq⟩ := mem_product.mp hj'
    obtain ⟨hqP,_,hqN,hqn⟩ := hQ _ hq
    have hq₂ := hqP.two_le
    have hqmax := (mem_Ico.mp (hbox hq)).2
    obtain ⟨hp₁,hp₂⟩ := mem_Ico.mp hp
    exact ⟨by omega,by omega,hpN,hqN,hpq,hp₂.le.trans hPP,hqn⟩
  have herr := (rawWindow_edge_bound (lo := lo) S hn₈ hQ₀ hhi hW hWn hJn hS hmarks hD hτ).trans
    (edge_power (J := J) (D := D) hn₁ hP hQP hPmax hWmax)
  have hraw : ‖rawWindow n lo hi J S‖ ≤
      ‖smoothedWindow n lo hi J 3 S (fun _ => W)‖+
      ‖smoothedWindow n lo hi J 3 S (fun _ => W)-rawWindow n lo hi J S‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le
      (smoothedWindow n lo hi J 3 S (fun _ => W))
      (smoothedWindow n lo hi J 3 S (fun _ => W)-rawWindow n lo hi J S)
  exact hraw.trans ((add_le_add (hsm P Q₀ lo hi Q hQ₀ hQP hPmax hlo hbox hQ) herr).trans_eq (by
    change _ = _ + _*(J:ℝ)^2*(n:ℝ)^(1021/1024:ℝ)
    ring))

end
end B33RawWindowDecay

end

section

namespace B33FullWindowDecay

open Finset Filter Real B33ZeroWindow B33WindowScales B33ScaleLoss
open B33RawWindowBudget B33LargeTagWindow B33NonzeroAggregation B33RHKernelMain
noncomputable section

private theorem large_power {n P Q₀ J : ℕ} {D : ℝ} (hn : 1 ≤ n) (hP : 0 < P) (hD : 0 ≤ D)
    (hPQ : Q₀ ≤ P) (hPm : (P:ℝ) ≤ (n:ℝ)^(59/128:ℝ)) :
    (16*D^5)*(n:ℝ)^(16*(1/1048576):ℝ)*(J:ℝ)^2*L n*
      ((P:ℝ)*((n/P+1:ℕ):ℝ)/(cutoff n:ℝ)+(P:ℝ)*Q₀) ≤
      (48*65537*D^5)*(J:ℝ)^2*(n:ℝ)^(16383/16384:ℝ) := by
  have hx : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hP₀ : (0:ℝ) < P := by exact_mod_cast hP
  have hPn : (P:ℝ) ≤ n := hPm.trans (Real.rpow_le_self_of_one_le hx₁ (by norm_num))
  have hq : (Q₀:ℝ) ≤ P := by exact_mod_cast hPQ
  have hG : (n:ℝ)^(1/8192:ℝ) ≤ (cutoff n:ℝ) := Nat.le_ceil _
  have hG₀ : 0 < (n:ℝ)^(1/8192:ℝ) := Real.rpow_pos_of_pos hx _
  have hnG : (n:ℝ)/(cutoff n:ℝ) ≤ (n:ℝ)^(8191/8192:ℝ) := by
    apply (div_le_div_of_nonneg_left hx.le hG₀ hG).trans_eq
    apply (div_eq_iff hG₀.ne').2
    rw [←Real.rpow_add hx,show (8191/8192:ℝ)+1/8192=1 by norm_num,Real.rpow_one]
  have hNp : (P:ℝ)*((n/P+1:ℕ):ℝ) ≤ 2*(n:ℝ) := by
    have hdiv : P*(n/P) ≤ n := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self n P
    have hdivR : (P:ℝ)*((n/P:ℕ):ℝ) ≤ n := by exact_mod_cast hdiv
    push_cast
    nlinarith only [hdivR,hPn]
  have hPQ' : (P:ℝ)*Q₀ ≤ (n:ℝ)^(8191/8192:ℝ) := by
    calc
      _ ≤ (P:ℝ)*P := mul_le_mul_of_nonneg_left hq hP₀.le
      _ ≤ ((n:ℝ)^(59/128:ℝ))*((n:ℝ)^(59/128:ℝ)) := mul_le_mul hPm hPm hP₀.le (by positivity)
      _ ≤ _ := by
        rw [←Real.rpow_add hx]
        exact Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)
  have hcap : (P:ℝ)*((n/P+1:ℕ):ℝ)/(cutoff n:ℝ)+(P:ℝ)*Q₀ ≤ 3*(n:ℝ)^(8191/8192:ℝ) := by
    have h := div_le_div_of_nonneg_right hNp (by positivity : 0 ≤ (cutoff n:ℝ))
    rw [show 2*(n:ℝ)/(cutoff n:ℝ) = 2*((n:ℝ)/cutoff n) from mul_div_assoc _ _ _] at h
    linarith only [h,hnG,hPQ']
  have hL : L n ≤ 65537*(n:ℝ)^(1/65536:ℝ) := by
    have h := Real.log_le_rpow_div hx.le (by norm_num : (0:ℝ) < 1/65536)
    have h₁ := Real.one_le_rpow hx₁ (by norm_num : (0:ℝ) ≤ 1/65536)
    unfold L
    linarith only [h,h₁]
  have hL₀ : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  calc
    _ ≤ (16*D^5)*(n:ℝ)^(16*(1/1048576):ℝ)*(J:ℝ)^2*(65537*(n:ℝ)^(1/65536:ℝ))*
        (3*(n:ℝ)^(8191/8192:ℝ)) := by gcongr
    _ = (48*65537*D^5)*(J:ℝ)^2*
        ((n:ℝ)^(16*(1/1048576):ℝ)*((n:ℝ)^(1/65536:ℝ)*(n:ℝ)^(8191/8192:ℝ))) := by ring
    _ ≤ _ := by
      rw [←Real.rpow_add hx,←Real.rpow_add hx]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)) (by positivity)

set_option maxHeartbeats 900000 in
theorem full_dyadic_decay (hRH : RiemannHypothesis) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (P Q₀ lo hi : ℕ) (Q : Finset ℕ),
      0 < Q₀ → Q₀ ≤ P → (P:ℝ) ≤ (n:ℝ)^(59/128:ℝ) → lo ≤ n/P → hi ≤ n →
      Q ⊆ Ico Q₀ (Q₀+Q₀) → (∀ q ∈ Q,q.Prime ∧ U n < q ∧ q.Coprime n ∧ q ≤ n) →
      ‖fullWindow n lo hi (shifts n) (markerPairs n P Q)‖ ≤
        ((2*3^16:ℝ)*(shifts n:ℝ)^2*n)/(L n)^A +
          C*(shifts n:ℝ)^2*(n:ℝ)^(16383/16384:ℝ) := by
  obtain ⟨C,hC,hraw⟩ := B33RawWindowDecay.raw_dyadic_decay hRH A
  obtain ⟨D,hD,hτ'⟩ := divisor_root_constant 1048576 (by decide)
  have hτ : ∀ t : ℕ, 0 < t → (t.divisors.card:ℝ) ≤ D*(t:ℝ)^(1/1048576:ℝ) := by
    simpa only [Nat.cast_ofNat] using hτ'
  refine ⟨C+48*65537*D^5,add_pos_of_pos_of_nonneg hC (by positivity),?_⟩
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpmax := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 69/128)).comp hcast).eventually_ge_atTop
    (2:ℝ)
  filter_upwards [hraw,hpmax,eventually_ge_atTop (8:ℕ)] with n hraw hnmax hn₈
  intro P Q₀ lo hi Q hQ₀ hQP hPm hlo hhi hbox hQ
  have hn : 1 ≤ n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnR' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hP : 0 < P := hQ₀.trans_le hQP
  let J := shifts n
  let S := markerPairs n P Q
  have hG : 0 < cutoff n := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hnR _)
  have hJn : J ≤ n := by
    have h : (J:ℝ) ≤ (n:ℝ)^(1/32:ℝ) := Nat.floor_le (by positivity)
    exact_mod_cast h.trans (Real.rpow_le_self_of_one_le hnR' (by norm_num))
  have hPP : P+P ≤ n := by
    change (2:ℝ) ≤ (n:ℝ)^(69/128:ℝ) at hnmax
    have h : (P:ℝ)+(P:ℝ) ≤ n := calc
      _ ≤ (2:ℝ)*(n:ℝ)^(59/128:ℝ) := by linarith
      _ ≤ (n:ℝ)^(69/128:ℝ)*(n:ℝ)^(59/128:ℝ) := mul_le_mul_of_nonneg_right hnmax (by positivity)
      _ = _ := by rw [←Real.rpow_add hnR,show (69/128:ℝ)+59/128=1 by norm_num,Real.rpow_one]
    exact_mod_cast h
  have hS : S ⊆ (Ico P (P+P)).product (Ico Q₀ (Q₀+Q₀)) := by
    intro j hj
    obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp hj).1
    exact mem_product.mpr ⟨hp,hbox hq⟩
  have hmarks (j : ℕ × ℕ) (hj : j ∈ S) :
      1 < j.1 ∧ j.2.Prime ∧ U n < j.2 ∧ j.1.Coprime n ∧
        j.2.Coprime n ∧ j.1.Coprime j.2 ∧ j.1 ≤ n ∧ j.2 ≤ n := by
    obtain ⟨hj',hpN,hpq⟩ := mem_filter.mp hj
    obtain ⟨hp,hq⟩ := mem_product.mp hj'
    obtain ⟨hqP,hqu,hqN,hqn⟩ := hQ _ hq
    have hq₂ := hqP.two_le
    have hqmax := (mem_Ico.mp (hbox hq)).2
    obtain ⟨hp₁,hp₂⟩ := mem_Ico.mp hp
    exact ⟨by omega,hqP,hqu,hpN,hqN,hpq,hp₂.le.trans hPP,hqn⟩
  have hlarge := (largeWindow_bound (lo := lo) S hn₈ hP hQ₀ hhi hJn hG hS hmarks hD
    (by norm_num : (0:ℝ) ≤ 1/1048576) hτ).trans (large_power (J := J) hn hP (by linarith) hQP hPm)
  have hra := hraw P Q₀ lo hi Q hQ₀ hQP hPm hlo hhi hbox hQ
  have hpow : C*(J:ℝ)^2*(n:ℝ)^(1021/1024:ℝ) ≤ C*(J:ℝ)^2*(n:ℝ)^(16383/16384:ℝ) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR' (by norm_num)) (by positivity)
  change ‖fullWindow n lo hi J S‖ ≤ _
  rw [fullWindow_split]
  refine (norm_add_le _ _).trans ?_
  exact (add_le_add (hra.trans (add_le_add le_rfl hpow)) hlarge).trans_eq (by
    change _ = _ + _*(J:ℝ)^2*(n:ℝ)^(16383/16384:ℝ)
    ring)

end
end B33FullWindowDecay

end

section

namespace B33FullPointIdentity

open Finset ArithmeticFunction B33ZeroAssembly B33TaggedRowTransform B33WindowTranslate
open B33TrueShift B33CrossCount
open scoped Classical
noncomputable section

private def truncC (U : ℕ) (v : ℤ) : ℂ :=
  ∑ d ∈ Icc 1 U, if (d:ℤ) ∣ v then (moebius d:ℂ) else 0

private theorem truncC_eq (U : ℕ) (v : ℤ) : truncC U v = (trunc U v:ℂ) := by
  have hI : Icc 1 U = Ioc 0 U := by
    ext d
    simp only [mem_Icc,mem_Ioc]
    omega
  unfold truncC trunc
  rw [hI,Complex.ofReal_sum]
  exact sum_congr rfl (fun d _ => by split_ifs <;> push_cast <;> rfl)

theorem point_eq_product {N k a b : ℤ} {p q : ℕ} (hq : 0 < q) (U : ℕ)
    (hrow : (p:ℤ)*a+q*b=N) :
    pointWith (fun _ _ _ _ => True) N p q U k a =
      ((point U (a,b)*point U (step p q k (a,b)):ℝ):ℂ) := by
  have he (d e f g : ℕ) : onRow N p q d e f g k a ↔
      B33WindowTranslate.tagged p q d e f g (a,b) k := by
    constructor
    · rintro ⟨b',hb',ht⟩
      have hq' : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne'
      have hB : b'=b := mul_left_cancel₀ hq' (by linear_combination hb'-hrow)
      simpa only [hB] using ht
    · exact fun h => ⟨b,hrow,h⟩
  have hf : ((point U (a,b)*point U (step p q k (a,b)):ℝ):ℂ) =
      truncC U b * (truncC U (a+q*k) * (truncC U (b-p*k) * truncC U a)) := by
    simp only [point,step,Complex.ofReal_mul,truncC_eq]
    ring
  rw [hf]
  unfold truncC pointWith
  simp_rw [Finset.sum_mul,Finset.mul_sum,he]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro f _
  apply sum_congr rfl
  intro g _
  apply sum_congr rfl
  intro d _
  dsimp only [B33WindowTranslate.tagged]
  by_cases hd : (d:ℤ) ∣ a <;> by_cases he : (e:ℤ) ∣ b <;>
    by_cases hf : (f:ℤ) ∣ a+q*k <;> by_cases hg : (g:ℤ) ∣ b-p*k <;>
    simp [hd,he,hf,hg] <;> ring

end
end B33FullPointIdentity

end

section

namespace B33WindowEdges
open Finset B33TrueShift B33OffShortShift B33BoxCount B33BoxDensity B33CrossCount
open scoped Classical
noncomputable section

private theorem row_card (n p q : ℕ) (l h L H : ℤ) (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (k : ℕ) (hspan : span n p q l h L H ≤ (q:ℝ)*k) :
    (box n p q 1 1 l h L H).card ≤ k+1 := by
  have hr := box_density_sharp n p q 1 1 l h L H hp hq Nat.zero_lt_one Nat.zero_lt_one
  simp only [mul_one,hc.gcd_eq_one,one_dvd,ite_true,Nat.cast_one,one_mul] at hr
  have hd : span n p q l h L H/(q:ℝ) ≤ k :=
    (div_le_iff₀ (by exact_mod_cast hq)).mpr (by simpa only [mul_comm] using hspan)
  exact_mod_cast (show ((box n p q 1 1 l h L H).card:ℝ) ≤ (k:ℝ)+1 by
    linarith only [(abs_le.mp hr).2,hd])

theorem lost_count (n lo hi p q k : ℕ) (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) :
    ((points n lo hi (p,q)) \ hits n lo hi p q (k:ℤ)).card ≤ 2*(k+1) := by
  let X := box n p q 1 1 ((hi:ℤ)-q*k) hi lo hi
  let Y := box n p q 1 1 lo hi lo ((lo:ℤ)+p*k)
  have hs : points n lo hi (p,q) \ hits n lo hi p q (k:ℤ) ⊆ X ∪ Y := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨hxy,hline,_⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp hxy
    obtain ⟨hal,hau⟩ := mem_Ioc.mp ha
    obtain ⟨hbl,hbu⟩ := mem_Ioc.mp hb
    have hkq : 0 ≤ (q:ℤ)*k := by positivity
    have hkp : 0 ≤ (p:ℤ)*k := by positivity
    by_cases hA : (hi:ℤ)-q*k < x.1
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨hA,hau⟩,hb⟩,hline,by simp⟩)
    by_cases hB : x.2 ≤ (lo:ℤ)+p*k
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_Ioc.mpr ⟨hbl,hB⟩⟩,hline,by simp⟩)
    exfalso
    apply hn
    apply mem_filter.mpr
    refine ⟨hx,mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,?_,by simp⟩⟩
    · exact mem_Ioc.mpr ⟨by dsimp [step]; linarith,by dsimp [step]; linarith [le_of_not_gt hA]⟩
    · exact mem_Ioc.mpr ⟨by dsimp [step]; linarith [lt_of_not_ge hB],by dsimp [step]; linarith⟩
    · dsimp [step]; linear_combination hline
  have hX : X.card ≤ k+1 := by
    apply row_card _ _ _ _ _ _ _ hp hq hc
    unfold span
    push_cast
    apply max_le
    · linarith only [min_le_left (hi:ℝ) (((n:ℝ)-q*lo)/p),
        le_max_left ((hi:ℝ)-q*k) (((n:ℝ)-q*hi)/p)]
    · positivity
  have hY : Y.card ≤ k+1 := by
    apply row_card _ _ _ _ _ _ _ hp hq hc
    unfold span
    push_cast
    apply max_le
    · have h : ((n:ℝ)-q*lo)/p - ((n:ℝ)-q*(lo+p*k))/p=(q:ℝ)*k := by
        have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
        field_simp
        <;> ring
      linarith only [min_le_right (hi:ℝ) (((n:ℝ)-q*lo)/p),
        le_max_right (lo:ℝ) (((n:ℝ)-q*(lo+p*k))/p),h]
    · positivity
  exact (card_le_card hs).trans (card_union_le _ _ |>.trans (by omega))

end
end B33WindowEdges

end

section

namespace B33OriginalRowWindow

open Finset B33ZeroWindow B33ZeroAssembly B33ActualSmoothingEdge
open B33TrueShift B33CrossCount B33FullPointIdentity
open scoped Classical
noncomputable section

theorem rowBox_iff_points {n lo hi p q : ℕ} {a b : ℤ}
    (hp : 0 < p) (hq : 0 < q) (hline : (p:ℤ)*a+q*b=n) :
    a ∈ rowBox n lo hi (p,q) ↔ (a,b) ∈ points n lo hi (p,q) := by
  have hqR : (0:ℤ) < q := by exact_mod_cast hq
  have mem_iff :
      (a,b) ∈ points n lo hi (p,q) ↔ (lo:ℤ)<a ∧ a≤hi ∧ (lo:ℤ)<b ∧ b≤hi := by
    simp [points,B33BoxCount.box,hline,and_assoc]
  rw [mem_iff,rowBox_eq]
  have hnat (ha : 0 ≤ a) (hb : 0 ≤ b) :
      p*a.toNat+q*b.toNat=n := by
    exact_mod_cast
      (show (p:ℤ)*(a.toNat:ℤ)+q*(b.toNat:ℤ)=n by rwa [Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb])
  constructor
  · intro ha
    obtain ⟨hal,hau⟩ := mem_Ico.mp ha
    have ha₀ : 0 ≤ a := (by positivity : (0:ℤ) ≤ B33MovingRow.lower n q lo hi p).trans hal
    have hu : (B33MovingRow.upper n q lo hi p:ℤ) ≤ (((n-q*(lo+1))/p+1:ℕ):ℤ) := by
      exact_mod_cast (show B33MovingRow.upper n q lo hi p ≤ (n-q*(lo+1))/p+1 from min_le_right _ _)
    have haNat : a.toNat < (n-q*(lo+1))/p+1 := by
      exact_mod_cast (show (a.toNat:ℤ) < (((n-q*(lo+1))/p+1:ℕ):ℤ) by
        rw [Int.toNat_of_nonneg ha₀]
        exact hau.trans_le hu)
    have hpa : p*a.toNat ≤ n := by
      rw [Nat.mul_comm p]
      exact ((Nat.le_div_iff_mul_le hp).mp (by omega : a.toNat ≤ (n-q*(lo+1))/p)).trans (Nat.sub_le _ _)
    have hpaR : (p:ℤ)*a ≤ n := by
      have h : (p:ℤ)*(a.toNat:ℤ) ≤ n := by exact_mod_cast hpa
      simpa only [Int.toNat_of_nonneg ha₀] using h
    have hb₀ : 0 ≤ b := by
      by_contra! hb
      linarith only [mul_neg_of_pos_of_neg hqR hb,hline,hpaR]
    have ha' : a.toNat ∈ Ico (B33MovingRow.lower n q lo hi p) (B33MovingRow.upper n q lo hi p) := by
      exact mem_Ico.mpr ⟨by exact_mod_cast (show (B33MovingRow.lower n q lo hi p:ℤ) ≤ a.toNat by
        rw [Int.toNat_of_nonneg ha₀]; exact hal),by
        exact_mod_cast (show (a.toNat:ℤ) < B33MovingRow.upper n q lo hi p by
          rw [Int.toNat_of_nonneg ha₀]; exact hau)⟩
    have hb := (B33MovingRow.box_iff hp hq (hnat ha₀ hb₀)).2 ha'
    have castBox : (lo:ℤ)<(a.toNat:ℤ) ∧ (a.toNat:ℤ)≤hi ∧
        (lo:ℤ)<(b.toNat:ℤ) ∧ (b.toNat:ℤ)≤hi := by exact_mod_cast hb
    simpa only [Int.toNat_of_nonneg ha₀,Int.toNat_of_nonneg hb₀] using castBox
  · intro h
    have ha₀ : 0 ≤ a := (Int.natCast_nonneg lo).trans h.1.le
    have hb₀ : 0 ≤ b := (Int.natCast_nonneg lo).trans h.2.2.1.le
    have hin : lo<a.toNat ∧ a.toNat≤hi ∧ lo<b.toNat ∧ b.toNat≤hi := by
      exact_mod_cast (show (lo:ℤ)<(a.toNat:ℤ) ∧ (a.toNat:ℤ)≤hi ∧ (lo:ℤ)<(b.toNat:ℤ) ∧
        (b.toNat:ℤ)≤hi by simpa only [Int.toNat_of_nonneg ha₀,Int.toNat_of_nonneg hb₀] using h)
    obtain ⟨hl,hu⟩ := mem_Ico.mp ((B33MovingRow.box_iff hp hq (hnat ha₀ hb₀)).1 hin)
    apply mem_Ico.mpr
    have hlR : (B33MovingRow.lower n q lo hi p:ℤ) ≤ a.toNat := by exact_mod_cast hl
    have huR : (a.toNat:ℤ) < B33MovingRow.upper n q lo hi p := by exact_mod_cast hu
    simpa only [Int.toNat_of_nonneg ha₀] using And.intro hlR huR

def rowTerm (U p q : ℕ) (k : ℤ) (x : ℤ × ℤ) : ℂ :=
  ((point U x*point U (step p q k x):ℝ):ℂ)

theorem full_row_as_points {n lo hi p q U : ℕ} (hp : 0 < p) (hq : 0 < q) (k : ℤ) :
    (∑ a ∈ rowBox n lo hi (p,q),pointWith (fun _ _ _ _ => True) n p q U k a) =
      ∑ x ∈ points n lo hi (p,q),rowTerm U p q k x := by
  let A := rowBox n lo hi (p,q)
  let S := A.filter (fun a => ∃ b : ℤ,(p:ℤ)*a+q*b=n)
  let f := pointWith (fun _ _ _ _ => True) n p q U k
  have he : (∑ a ∈ S,f a) = ∑ a ∈ A,f a :=
    sum_subset (filter_subset _ _) (fun a ha hna => B33RawPointBudget.pointWith_off_row _
      (fun h => hna (mem_filter.mpr ⟨ha,h⟩)))
  have hr (x : ℤ × ℤ) (hx : x ∈ points n lo hi (p,q)) : (p:ℤ)*x.1+q*x.2=n :=
    (mem_filter.mp hx).2.1
  change (∑ a ∈ A,f a) = _
  rw [←he]
  symm
  apply sum_bij (fun x _ => x.1)
  · intro x hx
    exact mem_filter.mpr ⟨(rowBox_iff_points hp hq (hr x hx)).2 hx,x.2,hr x hx⟩
  · intro x hx y hy hxy
    have hq' : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne'
    have h₂ : x.2=y.2 := mul_left_cancel₀ hq' (by
      have h₁ := hr x hx
      rw [hxy] at h₁
      linear_combination h₁-hr y hy)
    exact Prod.ext hxy h₂
  · intro a ha
    obtain ⟨haA,b,hb⟩ := mem_filter.mp ha
    exact ⟨(a,b),(rowBox_iff_points hp hq hb).1 haA,rfl⟩
  · intro x hx
    exact (point_eq_product hq U (hr x hx)).symm

def boxWindow (n lo hi J : ℕ) (S : Finset (ℕ × ℕ)) : ℂ :=
  weightedWindow S J (fun j k => ∑ x ∈ hits n lo hi j.1 j.2 (k:ℤ),
    rowTerm (B33RHKernelMain.U n) j.1 j.2 k x)

theorem row_release_error {n lo hi p q k : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p.Coprime q)
    {B : ℝ} (hB : 0 ≤ B) (hw : ∀ x ∈ points n lo hi (p,q),
      ‖rowTerm (B33RHKernelMain.U n) p q k x‖ ≤ B) :
    ‖(∑ a ∈ rowBox n lo hi (p,q),pointWith (fun _ _ _ _ => True) n p q (B33RHKernelMain.U n) k a) -
      ∑ x ∈ hits n lo hi p q (k:ℤ),rowTerm (B33RHKernelMain.U n) p q k x‖ ≤ 2*((k:ℝ)+1)*B := by
  rw [full_row_as_points hp hq]
  let V := points n lo hi (p,q)
  let H := hits n lo hi p q (k:ℤ)
  let w := rowTerm (B33RHKernelMain.U n) p q k
  have hsub : H ⊆ V := filter_subset _ _
  change ‖(∑ x ∈ V,w x)-∑ x ∈ H,w x‖ ≤ _
  rw [←sum_sdiff_eq_sub hsub]
  calc
    _ ≤ ∑ x ∈ V\H, ‖w x‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ V\H, B := sum_le_sum (fun x hx => hw x (mem_sdiff.mp hx).1)
    _ = ((V\H).card:ℝ)*B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast B33WindowEdges.lost_count n lo hi p q k hp hq hpq) hB

end
end B33OriginalRowWindow

end

section

namespace B33BoxWindowDecay

open Finset Filter Real ArithmeticFunction B33ZeroWindow B33ZeroAssembly B33FullPointIdentity
open B33RawWindowBudget B33LargeTagWindow B33NonzeroAggregation B33RHKernelMain
open B33OriginalRowWindow B33ActualSmoothingEdge B33WindowScales B33ScaleLoss B33TrueShift
open scoped Classical
noncomputable section

set_option maxHeartbeats 800000 in
theorem boxWindow_edge {n lo hi P Q₀ J : ℕ} (S : Finset (ℕ × ℕ))
    (hn : 8 ≤ n) (hhi : hi ≤ n) (hJn : J ≤ n)
    (hbox : S ⊆ (Ico P (P+P)).product (Ico Q₀ (Q₀+Q₀)))
    (hmarks : ∀ j ∈ S, 1 < j.1 ∧ 1 < j.2 ∧ j.1.Coprime n ∧ j.2.Coprime n ∧
      j.1.Coprime j.2 ∧ j.1 ≤ n ∧ j.2 ≤ n)
    {D : ℝ} (hD : 1 ≤ D)
    (hτ : ∀ t : ℕ, 0 < t → (t.divisors.card:ℝ) ≤ D*(t:ℝ)^(1/65536:ℝ)) :
    ‖fullWindow n lo hi J S-boxWindow n lo hi J S‖ ≤
      2*(P:ℝ)*Q₀*(J:ℝ)^3*L n*pointCap D n := by
  let cap := pointCap D n
  let err (j : ℕ × ℕ) (k : ℕ) :=
    (∑ a ∈ rowBox n lo hi j,pointWith (fun _ _ _ _ => True) n j.1 j.2 (U n) k a) -
      ∑ x ∈ B33CrossCount.hits n lo hi j.1 j.2 (k:ℤ),rowTerm (U n) j.1 j.2 k x
  have hcap : 0 ≤ cap := pointCap_nonneg D n
  have hL : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have he (j : ℕ × ℕ) (hj : j ∈ S) (k : ℕ) (hk : k ∈ Ico 1 J) : ‖err j k‖ ≤ 2*(J:ℝ)*cap := by
    obtain ⟨hp,hq,hpN,hqN,hpq,hpn,hqn⟩ := hmarks j hj
    have hp₀ : 0 < j.1 := by omega
    have hq₀ : 0 < j.2 := by omega
    have hkn := (mem_Ico.mp hk).2.le.trans hJn
    have hpoint (x : ℤ × ℤ) (hx : x ∈ points n lo hi (j.1,j.2)) :
        ‖rowTerm (U n) j.1 j.2 k x‖ ≤ cap := by
      obtain ⟨hxBox,hxLine,_⟩ := mem_filter.mp hx
      obtain ⟨ha,_⟩ := mem_product.mp hxBox
      obtain ⟨hal,hah⟩ := mem_Ioc.mp ha
      have hi' : (hi:ℤ) ≤ n := by exact_mod_cast hhi
      have ha₀ : 0 ≤ x.1 := (Int.natCast_nonneg lo).trans hal.le
      have hmax : x.1 ≤ 5*(n:ℤ) := by omega
      have hb := pointWith_bound (fun _ _ _ _ => True) (U := U n) hn hp hq hpN hqN
        hpn hqn hkn ha₀ hmax hD (by norm_num : (0:ℝ) ≤ 1/65536) hτ
      rw [point_eq_product hq₀ (U n) (k := (k:ℤ)) hxLine] at hb
      simpa only [cap,pointCap,rowTerm,show 12*(1/65536:ℝ)=12/65536 by norm_num] using hb
    apply (row_release_error hp₀ hq₀ hpq hcap hpoint).trans
    have hkJ : (k:ℝ)+1 ≤ J := by exact_mod_cast (Nat.succ_le_of_lt (mem_Ico.mp hk).2)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkJ (by norm_num)) hcap
  have hcard : (S.card:ℝ) ≤ (P:ℝ)*Q₀ := by
    exact_mod_cast (card_le_card hbox).trans_eq (by simp [Nat.card_Ico])
  unfold fullWindow boxWindow weightedWindow
  simp_rw [←sum_sub_distrib,←mul_sub]
  simp_rw [←sum_sub_distrib,←mul_sub]
  change ‖∑ j ∈ S,(vonMangoldt j.2:ℂ)*∑ k ∈ Ico 1 J,((J-k:ℕ):ℂ)*err j k‖ ≤ _
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ S,L n*((J:ℝ)^2*(2*(J:ℝ)*cap)) := by
      apply sum_le_sum
      intro j hj
      have hq : 0 < j.2 := by have := (hmarks j hj).2.1; omega
      have hqR : (0:ℝ) < j.2 := by exact_mod_cast hq
      have hqn : (j.2:ℝ) ≤ n := by exact_mod_cast (hmarks j hj).2.2.2.2.2.2
      have hlog : vonMangoldt j.2 ≤ L n :=
        (vonMangoldt_le_log.trans (Real.log_le_log hqR hqn)).trans (by unfold L; linarith)
      rw [norm_mul,Complex.norm_of_nonneg vonMangoldt_nonneg]
      apply mul_le_mul hlog _ (norm_nonneg _) hL
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ k ∈ Ico 1 J, ((J-k:ℕ):ℝ)*(2*(J:ℝ)*cap) := by
          apply sum_le_sum
          intro k hk
          rw [norm_mul,Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (he j hj k hk) (by positivity)
        _ ≤ _ := by
          rw [←sum_mul]
          exact mul_le_mul_of_nonneg_right (triangle_le J) (by positivity)
    _ ≤ (P:ℝ)*Q₀*(L n*((J:ℝ)^2*(2*(J:ℝ)*cap))) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by dsimp only [cap]; ring

private theorem edge_power {n P Q₀ : ℕ} {D : ℝ} (hn : 1 ≤ n) (hPQ : Q₀ ≤ P)
    (hPmax : (P:ℝ) ≤ (n:ℝ)^(59/128:ℝ)) :
    2*(P:ℝ)*Q₀*(shifts n:ℝ)^3*L n*pointCap D n ≤
      (8194*D^4)*(shifts n:ℝ)^2*(n:ℝ)^(16383/16384:ℝ) := by
  have hx : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hq : (Q₀:ℝ) ≤ P := by exact_mod_cast hPQ
  have hPQ' : (P:ℝ)*Q₀ ≤ (n:ℝ)^(59/64:ℝ) := by
    calc
      _ ≤ (P:ℝ)*P := mul_le_mul_of_nonneg_left hq (by positivity)
      _ ≤ ((n:ℝ)^(59/128:ℝ))*((n:ℝ)^(59/128:ℝ)) := mul_le_mul hPmax hPmax (by positivity) (by positivity)
      _ = _ := by rw [←Real.rpow_add hx,show (59/128:ℝ)+59/128=59/64 by norm_num]
  have hJ : (shifts n:ℝ) ≤ (n:ℝ)^(1/32:ℝ) := Nat.floor_le (by positivity)
  have hL : L n ≤ 4097*(n:ℝ)^(1/4096:ℝ) := by
    have h := Real.log_le_rpow_div hx.le (by norm_num : (0:ℝ) < 1/4096)
    have h₁ := Real.one_le_rpow hx₁ (by norm_num : (0:ℝ) ≤ 1/4096)
    unfold L
    linarith only [h,h₁]
  have hL₀ : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hcap := pointCap_nonneg D n
  rw [show 2*(P:ℝ)*Q₀*(shifts n:ℝ)^3*L n*pointCap D n =
    (2*(shifts n:ℝ)^2)*((P:ℝ)*Q₀)*(shifts n:ℝ)*L n*pointCap D n by ring]
  calc
    _ ≤ (2*(shifts n:ℝ)^2)*(n:ℝ)^(59/64:ℝ)*(n:ℝ)^(1/32:ℝ)*
        (4097*(n:ℝ)^(1/4096:ℝ))*pointCap D n := by gcongr
    _ = (8194*D^4)*(shifts n:ℝ)^2*((n:ℝ)^(59/64:ℝ)*
        ((n:ℝ)^(1/32:ℝ)*((n:ℝ)^(1/4096:ℝ)*(n:ℝ)^(12/65536:ℝ)))) := by dsimp [pointCap]; ring
    _ ≤ _ := by
      rw [←Real.rpow_add hx,←Real.rpow_add hx,←Real.rpow_add hx]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)) (by positivity)

set_option maxHeartbeats 900000 in
theorem box_dyadic_decay (hRH : RiemannHypothesis) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (P Q₀ lo hi : ℕ) (Q : Finset ℕ),
      0 < Q₀ → Q₀ ≤ P → (P:ℝ) ≤ (n:ℝ)^(59/128:ℝ) → lo ≤ n/P → hi ≤ n →
      Q ⊆ Ico Q₀ (Q₀+Q₀) → (∀ q ∈ Q,q.Prime ∧ U n < q ∧ q.Coprime n ∧ q ≤ n) →
      ‖boxWindow n lo hi (shifts n) (markerPairs n P Q)‖ ≤
        ((2*3^16:ℝ)*(shifts n:ℝ)^2*n)/(L n)^A +
          C*(shifts n:ℝ)^2*(n:ℝ)^(16383/16384:ℝ) := by
  obtain ⟨C,hC,hfull⟩ := B33FullWindowDecay.full_dyadic_decay hRH A
  obtain ⟨D,hD,hτ⟩ := divisor_power_constant
  refine ⟨C+8194*D^4,add_pos_of_pos_of_nonneg hC (by positivity),?_⟩
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpmax := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 69/128)).comp hcast).eventually_ge_atTop
    (2:ℝ)
  filter_upwards [hfull,hpmax,eventually_ge_atTop (8:ℕ)] with n hf hnmax hn₈
  intro P Q₀ lo hi Q hQ₀ hQP hPm hlo hhi hbox hQ
  have hn : 1 ≤ n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnR' : (1:ℝ) ≤ n := by exact_mod_cast hn
  let J := shifts n
  let S := markerPairs n P Q
  have hJn : J ≤ n := by
    have h : (J:ℝ) ≤ (n:ℝ)^(1/32:ℝ) := Nat.floor_le (by positivity)
    exact_mod_cast h.trans (Real.rpow_le_self_of_one_le hnR' (by norm_num))
  have hPP : P+P ≤ n := by
    change (2:ℝ) ≤ (n:ℝ)^(69/128:ℝ) at hnmax
    have h : (P:ℝ)+(P:ℝ) ≤ n := calc
      _ ≤ (2:ℝ)*(n:ℝ)^(59/128:ℝ) := by linarith
      _ ≤ (n:ℝ)^(69/128:ℝ)*(n:ℝ)^(59/128:ℝ) := mul_le_mul_of_nonneg_right hnmax (by positivity)
      _ = _ := by rw [←Real.rpow_add hnR,show (69/128:ℝ)+59/128=1 by norm_num,Real.rpow_one]
    exact_mod_cast h
  have hS : S ⊆ (Ico P (P+P)).product (Ico Q₀ (Q₀+Q₀)) := by
    intro j hj
    obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp hj).1
    exact mem_product.mpr ⟨hp,hbox hq⟩
  have hmarks (j : ℕ × ℕ) (hj : j ∈ S) : 1 < j.1 ∧ 1 < j.2 ∧ j.1.Coprime n ∧ j.2.Coprime n ∧
      j.1.Coprime j.2 ∧ j.1 ≤ n ∧ j.2 ≤ n := by
    obtain ⟨hj',hpN,hpq⟩ := mem_filter.mp hj
    obtain ⟨hp,hq⟩ := mem_product.mp hj'
    obtain ⟨hqP,_,hqN,hqn⟩ := hQ _ hq
    have hq₂ := hqP.two_le
    have hqmax := (mem_Ico.mp (hbox hq)).2
    obtain ⟨hp₁,hp₂⟩ := mem_Ico.mp hp
    exact ⟨by omega,hqP.one_lt,hpN,hqN,hpq,hp₂.le.trans hPP,hqn⟩
  have herr := (boxWindow_edge (lo := lo) S hn₈ hhi hJn hS hmarks hD hτ).trans
    (edge_power (D := D) hn hQP hPm)
  have hf' := hf P Q₀ lo hi Q hQ₀ hQP hPm hlo hhi hbox hQ
  have hb : ‖boxWindow n lo hi J S‖ ≤
      ‖fullWindow n lo hi J S‖+‖fullWindow n lo hi J S-boxWindow n lo hi J S‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le (fullWindow n lo hi J S)
      (fullWindow n lo hi J S-boxWindow n lo hi J S)
  exact hb.trans ((add_le_add hf' herr).trans_eq (by
    change _ = _ + _*(J:ℝ)^2*(n:ℝ)^(16383/16384:ℝ)
    ring))

end
end B33BoxWindowDecay

end

section

namespace B33Overlap
open Finset B33TrueShift B33OffShortShift
open scoped Classical
noncomputable section

def triangle (J a b : ℕ) := min (a+J) (b+J) - max a b

theorem triangle_self (J a : ℕ) : triangle J a a = J := by simp [triangle]
theorem triangle_zero {J a b : ℕ} (h : a+J ≤ b ∨ b+J ≤ a) : triangle J a b = 0 := by
  unfold triangle
  omega

private theorem cover {a T J : ℕ} (ha : a ≤ T) :
    ((range (T+J)).filter (fun m => a ≤ m ∧ m < a+J)) = Ico a (a+J) := by
  ext m
  simp only [mem_filter,mem_range,mem_Ico]
  omega
private theorem overlap {a b T J : ℕ} (ha : a ≤ T) :
    ((range (T+J)).filter (fun m => (a ≤ m ∧ m < a+J) ∧ (b ≤ m ∧ m < b+J))).card =
      triangle J a b := by
  have he : ((range (T+J)).filter (fun m => (a ≤ m ∧ m < a+J) ∧ (b ≤ m ∧ m < b+J))) =
      Ico (max a b) (min (a+J) (b+J)) := by
    ext m
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [he,Nat.card_Ico]
  rfl

theorem short_window {α : Type*} (V : Finset α) (t : α → ℕ) (f : α → ℝ)
    (T J : ℕ) (ht : ∀ x ∈ V, t x ≤ T) :
    ((J:ℝ)*∑ x ∈ V,f x)^2 ≤ ((T:ℝ)+J) *
      ∑ x ∈ V,∑ y ∈ V,(triangle J (t x) (t y):ℝ)*(f x*f y) := by
  let M := range (T+J)
  let live := fun (x : α) (m : ℕ) => t x ≤ m ∧ m < t x+J
  let g := fun (m : ℕ) (x : α) => if live x m then f x else 0
  have h1 : (∑ m ∈ M,∑ x ∈ V,g m x) = (J:ℝ)*∑ x ∈ V,f x := by
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro x hx
    dsimp only [g,live,M]
    rw [← sum_filter,cover (ht x hx),sum_const,nsmul_eq_mul,Nat.card_Ico]
    simp
  have h2 : (∑ m ∈ M,(∑ x ∈ V,g m x)^2) =
      ∑ x ∈ V,∑ y ∈ V,(triangle J (t x) (t y):ℝ)*(f x*f y) := by
    simp_rw [sq,sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    rw [sum_comm]
    apply sum_congr rfl
    intro y hy
    calc
      _ = ∑ m ∈ M,if live x m ∧ live y m then f x*f y else 0 := by
        apply sum_congr rfl
        intro m hm
        by_cases h : live x m <;> by_cases h' : live y m <;> simp [g,h,h']
      _ = _ := by
        dsimp only [live,M]
        rw [← sum_filter,sum_const,nsmul_eq_mul,overlap (ht x hx)]
  have h := sq_sum_le_card_mul_sum_sq (s:=M) (f:=fun m => ∑ x ∈ V,g m x)
  simpa only [h1,h2,M,card_range,Nat.cast_add] using h

def idx (q : ℕ) (x : Point) : ℕ := x.1.toNat/q

theorem idx_le {n lo hi p q : ℕ} {x : Point} (hp : 0 < p) (hx : x ∈ points n lo hi (p,q)) :
    idx q x ≤ n/(p*q) := by
  obtain ⟨hm,hl,_⟩ := mem_filter.mp hx
  obtain ⟨ha,hb⟩ := mem_product.mp hm
  have ha' := lt_of_le_of_lt (Int.natCast_nonneg lo) (mem_Ioc.mp ha).1
  have hb' := lt_of_le_of_lt (Int.natCast_nonneg lo) (mem_Ioc.mp hb).1
  change (p:ℤ)*x.1+(q:ℤ)*x.2=(n:ℤ) at hl
  have hprod : p*x.1.toNat ≤ n := by
    exact_mod_cast (show (p:ℤ)*(x.1.toNat:ℤ) ≤ (n:ℤ) by
      rw [Int.toNat_of_nonneg ha'.le]; nlinarith only [hl,mul_nonneg (Int.natCast_nonneg q) hb'.le])
  have hbound : x.1.toNat ≤ n/p := (Nat.le_div_iff_mul_le hp).mpr (by simpa [mul_comm] using hprod)
  change x.1.toNat/q ≤ n/(p*q)
  rw [← Nat.div_div_eq_div_mul]
  exact Nat.div_le_div_right hbound

def offWindow (n lo hi U J : ℕ) (j : ℕ × ℕ) : ℝ :=
  let V := points n lo hi j
  ∑ x ∈ V,∑ y ∈ V.erase x,(triangle J (idx j.2 x) (idx j.2 y):ℝ)*(point U x*point U y)

theorem row_window (n lo hi U p q J T : ℕ) (hp : 0 < p) (ht : n/(p*q) ≤ T) :
    ((J:ℝ)*B33BoxRows.row n lo hi U p q)^2 ≤ ((T:ℝ)+J) *
      (J*(∑ x ∈ points n lo hi (p,q),(point U x)^2) + offWindow n lo hi U J (p,q)) := by
  rw [row_points n lo hi U (p,q)]
  apply (short_window _ (idx q) (point U) T J (fun _ hx => (idx_le hp hx).trans ht)).trans_eq
  congr 1
  unfold offWindow
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  rw [← add_sum_erase _ _ hx]
  simp only [triangle_self,sq]

theorem index_of_shift {q : ℕ} {x y : Point} {k : ℤ} (hq : 0 < q)
    (hx : 0 ≤ x.1) (hy : 0 ≤ y.1) (hs : y.1-x.1=(q:ℤ)*k) :
    (idx q y:ℤ)-(idx q x:ℤ)=k := by
  have he : y.1=x.1+k*q := by rw [mul_comm k]; linarith
  have hq' : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [idx,Int.natCast_ediv,Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy]
  rw [he,Int.add_mul_ediv_right _ _ hq']
  ring

end
end B33Overlap

end

section

namespace B33OriginalOffWindow

open Finset ArithmeticFunction B33Overlap B33TrueShift B33CrossCount B33OriginalRowWindow
open B33ZeroWindow B33RHKernelMain B33LargeTagLocalization
open scoped Classical
noncomputable section

private theorem positive_half {α : Type*} [DecidableEq α] (V : Finset α) (i : α → ℕ)
    (hi : Set.InjOn i ↑V) (w : α → α → ℝ) (hs : ∀ x y, w x y = w y x) :
    (∑ x ∈ V,∑ y ∈ V.erase x,w x y) =
      2*∑ x ∈ V,∑ y ∈ V.filter (fun y => i x < i y),w x y := by
  let A (x : α) := V.filter (fun y => i x < i y)
  let B (x : α) := V.filter (fun y => i y < i x)
  have he (x : α) (hx : x ∈ V) : V.erase x = A x ∪ B x := by
    ext y
    simp only [A,B,mem_erase,mem_union,mem_filter]
    constructor
    · rintro ⟨hxy,hy⟩
      have hneq : i x ≠ i y := fun h => hxy ((hi hx hy h).symm)
      exact (lt_or_gt_of_ne hneq).elim (fun h => Or.inl ⟨hy,h⟩) (fun h => Or.inr ⟨hy,h⟩)
    · rintro (⟨hy,h⟩|⟨hy,h⟩)
      · exact ⟨fun hxy => (ne_of_lt h) (congrArg i hxy.symm),hy⟩
      · exact ⟨fun hxy => (ne_of_lt h) (congrArg i hxy),hy⟩
  have hd (x : α) : Disjoint (A x) (B x) := by
    refine disjoint_left.mpr ?_
    intro y ha hb
    exact (not_lt_of_ge (mem_filter.mp hb).2.le) (mem_filter.mp ha).2
  have hswap : (∑ x ∈ V,∑ y ∈ B x,w x y) = ∑ x ∈ V,∑ y ∈ A x,w x y := by
    simp_rw [A,B,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    exact sum_congr rfl (fun y _ => by rw [hs y x])
  calc
    _ = ∑ x ∈ V,((∑ y ∈ A x,w x y)+(∑ y ∈ B x,w x y)) :=
      sum_congr rfl (fun x hx => by rw [he x hx,sum_union (hd x)])
    _ = _ := by rw [sum_add_distrib,hswap]; ring

private theorem row_shift {n lo hi p q : ℕ} (hq : 0 < q) (hpq : p.Coprime q) {x y : ℤ × ℤ}
    (hx : x ∈ points n lo hi (p,q)) (hy : y ∈ points n lo hi (p,q)) :
    y = step p q ((idx q y:ℤ)-idx q x) x := by
  have hxP := mem_filter.mp hx
  have hyP := mem_filter.mp hy
  obtain ⟨k,hk₁,hk₂⟩ := along_row hpq hyP.2.1 hxP.2.1
  have hx₀ : 0 ≤ x.1 := (by positivity : (0:ℤ) ≤ lo).trans
    (mem_Ioc.mp (mem_product.mp hxP.1).1).1.le
  have hy₀ : 0 ≤ y.1 := (by positivity : (0:ℤ) ≤ lo).trans
    (mem_Ioc.mp (mem_product.mp hyP.1).1).1.le
  rw [index_of_shift hq hx₀ hy₀ hk₁]
  apply Prod.ext
  · dsimp [step]; linarith only [hk₁]
  · dsimp [step]; linarith only [hk₂]

private theorem pos_index_filter {n lo hi p q U J : ℕ} {x : ℤ × ℤ}
    (hq : 0 < q) (hpq : p.Coprime q) (hx : x ∈ points n lo hi (p,q)) :
    (∑ y ∈ (points n lo hi (p,q)).filter (fun y => idx q x < idx q y),
      (triangle J (idx q x) (idx q y):ℝ)*(point U x*point U y)) =
    ∑ k ∈ (Ico 1 J).filter (fun (k : ℕ) => step p q (k:ℤ) x ∈ points n lo hi (p,q)),
      ((J-k:ℕ):ℝ)*(point U x*point U (step p q (k:ℤ) x)) := by
  let V := points n lo hi (p,q)
  let Y := V.filter (fun y => idx q x < idx q y)
  let Z := V.filter (fun y => idx q x < idx q y ∧ idx q y < idx q x+J)
  let K := (Ico 1 J).filter (fun (k : ℕ) => step p q (k:ℤ) x ∈ V)
  let F := fun y => (triangle J (idx q x) (idx q y):ℝ)*(point U x*point U y)
  have hsub : Z ⊆ Y := fun _ hz =>
    mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.1⟩
  have he : (∑ y ∈ Z,F y) = ∑ y ∈ Y,F y := by
    apply sum_subset hsub
    intro y hy hn
    have hy' := mem_filter.mp hy
    have hn' : idx q x+J ≤ idx q y := by
      by_contra! h
      exact hn (mem_filter.mpr ⟨hy'.1,hy'.2,h⟩)
    simp only [F,triangle_zero (Or.inl hn'),Nat.cast_zero,zero_mul]
  change (∑ y ∈ Y,F y) = _
  rw [←he]
  have hre (y : ℤ × ℤ) (hy : y ∈ Z) :
      y = step p q ((idx q y-idx q x:ℕ):ℤ) x := by
    rw [Int.ofNat_sub (mem_filter.mp hy).2.1.le]
    exact row_shift hq hpq hx (mem_filter.mp hy).1
  have hi (k : ℕ) (hk : k ∈ K) :
      (idx q (step p q (k:ℤ) x):ℤ)-(idx q x:ℤ)=k := by
    have hx₀ : 0 ≤ x.1 := (by positivity : (0:ℤ) ≤ lo).trans
      (mem_Ioc.mp (mem_product.mp (mem_filter.mp hx).1).1).1.le
    have hk' := (mem_filter.mp hk).2
    have hy₀ : 0 ≤ (step p q (k:ℤ) x).1 := (by positivity : (0:ℤ) ≤ lo).trans
      (mem_Ioc.mp (mem_product.mp (mem_filter.mp hk').1).1).1.le
    apply index_of_shift hq hx₀ hy₀
    dsimp [step]
    ring
  change (∑ y ∈ Z,F y) = ∑ k ∈ K,_
  apply sum_bij (fun y _ => idx q y-idx q x)
  · intro y hy
    obtain ⟨hyV,hyl,hyh⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by rw [←hre y hy]; exact hyV⟩
  · intro y hy z hz h
    exact (hre y hy).trans ((congrArg (fun k : ℕ => step p q (k:ℤ) x) h).trans (hre z hz).symm)
  · intro k hk
    have hh := hi k hk
    obtain ⟨hkl,hkh⟩ := mem_Ico.mp (mem_filter.mp hk).1
    exact ⟨step p q (k:ℤ) x,mem_filter.mpr ⟨(mem_filter.mp hk).2,by omega,by omega⟩,by omega⟩
  · intro y hy
    have hy' := (mem_filter.mp hy).2
    have ht : triangle J (idx q x) (idx q y) = J-(idx q y-idx q x) := by
      unfold triangle
      omega
    dsimp only [F]
    rw [ht,←hre y hy]

def positiveRow (n lo hi U J p q : ℕ) : ℝ :=
  ∑ k ∈ Ico 1 J, ((J-k:ℕ):ℝ)*
    ∑ x ∈ hits n lo hi p q (k:ℤ),point U x*point U (step p q (k:ℤ) x)

theorem offWindow_eq_positive (n lo hi U J p q : ℕ) (hq : 0 < q) (hpq : p.Coprime q) :
    offWindow n lo hi U J (p,q) = 2*positiveRow n lo hi U J p q := by
  let V := points n lo hi (p,q)
  let w x y := (triangle J (idx q x) (idx q y):ℝ)*(point U x*point U y)
  have hinj : Set.InjOn (idx q) ↑V := by
    intro x hx y hy he
    have h := row_shift hq hpq (show x ∈ V from hx) (show y ∈ V from hy)
    rw [he,sub_self] at h
    simpa [step] using h.symm
  have hs (x y : ℤ × ℤ) : w x y=w y x := by
    simp only [w,triangle,min_comm,max_comm]
    ring
  change (∑ x ∈ V,∑ y ∈ V.erase x,w x y)=_
  refine (positive_half V (idx q) hinj w hs).trans ?_
  congr 1
  calc
    _ = ∑ x ∈ V,∑ k ∈ (Ico 1 J).filter (fun (k : ℕ) => step p q (k:ℤ) x ∈ V),
        ((J-k:ℕ):ℝ)*(point U x*point U (step p q (k:ℤ) x)) :=
      sum_congr rfl (fun _ hx => pos_index_filter hq hpq hx)
    _ = _ := by
      unfold positiveRow hits
      simp_rw [sum_filter,mul_sum,mul_ite,mul_zero]
      exact sum_comm

theorem boxWindow_eq_offWindow (n lo hi J : ℕ) (S : Finset (ℕ × ℕ))
    (h : ∀ j ∈ S,0 < j.2 ∧ j.1.Coprime j.2) :
    (2:ℂ)*boxWindow n lo hi J S =
      ((∑ j ∈ S,vonMangoldt j.2*offWindow n lo hi (U n) J j:ℝ):ℂ) := by
  unfold boxWindow weightedWindow
  rw [mul_sum,Complex.ofReal_sum]
  apply sum_congr rfl
  rintro ⟨p,q⟩ hj
  have hq := (h (p,q) hj).1
  have hpq := (h (p,q) hj).2
  rw [offWindow_eq_positive n lo hi (U n) J p q hq hpq]
  unfold positiveRow rowTerm
  push_cast
  ring

end
end B33OriginalOffWindow

end

section

namespace B33RelaxedRowEnergy

open Finset ArithmeticFunction B33ShiftEnergy B33TrueShift B33SignedSquare
open scoped Classical
noncomputable section

private theorem tau_ge_one {m : ℕ} (hm : 0 < m) : 1 ≤ tau m := by
  have hmem : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,hm.ne'⟩
  have h : 0 < m.divisors.card := card_pos.mpr ⟨1,hmem⟩
  unfold tau
  exact_mod_cast (show 1 ≤ m.divisors.card by omega)

private theorem weight_at {n m : ℕ} (hm : m ∈ Ioo 0 n) (S : Finset Pair) :
    ∑ j ∈ S.filter (rowsAt n m),vonMangoldt j.2 ≤ (Real.log n)*tau m := by
  obtain ⟨hm₁,hm₂⟩ := mem_Ioo.mp hm
  have ht : 0 < n-m := by omega
  have hs : S.filter (rowsAt n m) ⊆ m.divisors.product (n-m).divisors := by
    intro j hj
    obtain ⟨h1,h2⟩ := (mem_filter.mp hj).2
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h1,hm₁.ne'⟩,Nat.mem_divisors.mpr ⟨h2,ht.ne'⟩⟩
  calc
    _ ≤ ∑ j ∈ m.divisors.product (n-m).divisors,vonMangoldt j.2 :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => vonMangoldt_nonneg)
    _ = (Real.log (n-m:ℕ))*tau m := by
      calc
        _ = ∑ _p ∈ m.divisors,∑ q ∈ (n-m).divisors,vonMangoldt q :=
          sum_product _ _ (fun j : ℕ × ℕ => vonMangoldt j.2)
        _ = _ := by simp [vonMangoldt_sum,tau,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast ht) (by exact_mod_cast Nat.sub_le n m)) (by unfold tau; positivity)

private theorem cost_total (n : ℕ) :
    ∑ m ∈ Ioo 0 n,tau m*cost n m ≤ (n:ℝ)*(harmonic n:ℝ)^63 := by
  let I := Ioo 0 n
  let J := Ioc 0 n
  let f := fun m : ℕ => n-m
  have hs : I ⊆ J := fun m hm => mem_Ioc.mpr ⟨(mem_Ioo.mp hm).1,(mem_Ioo.mp hm).2.le⟩
  have hs' : I.image f ⊆ J := by
    intro t ht
    obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
    obtain ⟨ha,hb⟩ := mem_Ioo.mp hm
    exact mem_Ioc.mpr ⟨by dsimp [f]; omega,Nat.sub_le _ _⟩
  have hinj : Set.InjOn f ↑I := by
    intro a ha b hb hab
    have h1 := (mem_Ioo.mp ha).2
    have h2 := (mem_Ioo.mp hb).2
    dsimp [f] at hab
    omega
  have h1 := sum_le_sum_of_subset_of_nonneg (f:=fun m => (tau m)^6) hs (fun _ _ _ => by positivity)
  have h2 := sum_le_sum_of_subset_of_nonneg (f:=fun m => (tau m)^6) hs' (fun _ _ _ => by positivity)
  rw [sum_image hinj] at h2
  apply le_trans _ (B33DivisorMoment.sum_divisor_sixth_power_le n)
  calc
    _ ≤ ∑ m ∈ I,((tau m)^6+(tau (f m))^6)/2 := by
      apply sum_le_sum
      intro m hm
      have ht : 0 < n-m := by have := (mem_Ioo.mp hm).2; omega
      have hpos : 1 ≤ tau (n-m) := tau_ge_one ht
      unfold cost
      dsimp only [f]
      calc
        _ ≤ (tau m)^3*(tau (n-m))^3 := by
          rw [show tau m*((tau m)^2*(tau (n-m))^2) = (tau m)^3*(tau (n-m))^2 by ring,pow_succ (tau (n-m)) 2]
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg _) hpos) (by unfold tau; positivity)
        _ ≤ _ := by nlinarith only [sq_nonneg ((tau m)^3-(tau (n-m))^3)]
    _ ≤ _ := by
      rw [←sum_div,sum_add_distrib]
      change _ ≤ ∑ m ∈ J,(tau m)^6
      linarith only [h1,h2]

theorem energy (n lo hi U : ℕ) (S : Finset Pair)
    (hS : ∀ j ∈ S, 0 < j.1 ∧ 0 < j.2) :
    (∑ j ∈ S,vonMangoldt j.2 * ∑ x ∈ points n lo hi j,(point U x)^2) ≤
      (Real.log n)*((n:ℝ)*(harmonic n:ℝ)^63) := by
  let I := Ioo 0 n
  calc
    _ ≤ ∑ j ∈ S,vonMangoldt j.2 * ∑ m ∈ I.filter (fun m => rowsAt n m j),cost n m := by
      apply sum_le_sum
      rintro ⟨p,q⟩ hj
      exact mul_le_mul_of_nonneg_left (row_energy n lo hi U p q (hS _ hj).1 (hS _ hj).2) vonMangoldt_nonneg
    _ = ∑ m ∈ I,(∑ j ∈ S.filter (rowsAt n m),vonMangoldt j.2)*cost n m := by
      simp only [sum_filter,mul_sum,sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]
      exact sum_comm
    _ ≤ ∑ m ∈ I,Real.log n*(tau m*cost n m) := by
      apply sum_le_sum
      intro m hm
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (weight_at hm S) (by unfold cost; positivity)
    _ ≤ _ := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (cost_total n) (Real.log_natCast_nonneg n)

end
end B33RelaxedRowEnergy

end

section

namespace B33BalancedFirstMoment

open Finset Filter ArithmeticFunction Real B33Overlap B33TrueShift B33OriginalRowWindow
open B33OriginalOffWindow B33RHKernelMain B33WindowScales B33NonzeroAggregation
open scoped Classical
noncomputable section

def firstMoment (n lo hi : ℕ) (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) : ℝ :=
  ∑ j ∈ S,vonMangoldt j.2*c j*B33BoxRows.row n lo hi (U n) j.1 j.2

set_option maxHeartbeats 900000 in
theorem firstMoment_square {n lo hi P Q₀ J : ℕ} (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ)
    (hP : 0 < P) (hQ₀ : 0 < Q₀)
    (hbox : S ⊆ (Ico P (P+P)).product (Ico Q₀ (Q₀+Q₀)))
    (hmarks : ∀ j ∈ S,j.1.Coprime j.2 ∧ j.2 ≤ n)
    (hc : ∀ j ∈ S, |c j| ≤ L n) :
    ((J:ℝ)*firstMoment n lo hi S c)^2 ≤
      ((P:ℝ)*Q₀*(L n)^3)*(((n/(P*Q₀):ℕ):ℝ)+J)*
        ((J:ℝ)*(n:ℝ)*(L n)^64+2*‖boxWindow n lo hi J S‖) := by
  let R (j : ℕ × ℕ) := B33BoxRows.row n lo hi (U n) j.1 j.2
  let T := n/(P*Q₀)
  let V (j : ℕ × ℕ) := vonMangoldt j.2
  have hL : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hpos (j : ℕ × ℕ) (hj : j ∈ S) : 0 < j.1 ∧ 0 < j.2 := by
    obtain ⟨hp,hq⟩ := mem_product.mp (hbox hj)
    exact ⟨hP.trans_le (mem_Ico.mp hp).1,hQ₀.trans_le (mem_Ico.mp hq).1⟩
  have hcard : (S.card:ℝ) ≤ (P:ℝ)*Q₀ := by
    exact_mod_cast (card_le_card hbox).trans_eq (by simp [Nat.card_Ico])
  have hW : ∑ j ∈ S,V j*(c j)^2 ≤ (P:ℝ)*Q₀*(L n)^3 := by
    calc
      _ ≤ ∑ _j ∈ S,(L n)^3 := by
        apply sum_le_sum
        intro j hj
        have hqR : (0:ℝ) < j.2 := by exact_mod_cast (hpos j hj).2
        have hqn : (j.2:ℝ) ≤ n := by exact_mod_cast (hmarks j hj).2
        have hlog : V j ≤ L n :=
          (vonMangoldt_le_log.trans (Real.log_le_log hqR hqn)).trans (by unfold L; linarith)
        have hsq := pow_le_pow_left₀ (abs_nonneg _) (hc j hj) 2
        rw [sq_abs] at hsq
        exact (mul_le_mul hlog hsq (sq_nonneg _) hL).trans_eq (by ring)
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (r := fun j => V j*c j*((J:ℝ)*R j)) (f := fun j => V j*(c j)^2) (g := fun j => V j*((J:ℝ)*R j)^2)
    (fun j _ => mul_nonneg vonMangoldt_nonneg (sq_nonneg _))
    (fun j _ => mul_nonneg vonMangoldt_nonneg (sq_nonneg _)) (fun j _ => le_of_eq (by ring))
  have hs : (J:ℝ)*firstMoment n lo hi S c = ∑ j ∈ S,V j*c j*((J:ℝ)*R j) := by
    rw [firstMoment,mul_sum]
    exact sum_congr rfl (fun j _ => by dsimp only [R,V]; ring)
  rw [hs]
  apply hcs.trans
  have henergy := B33RelaxedRowEnergy.energy n lo hi (U n) S hpos
  have hharm := harmonic_le_one_add_log n
  have hharmp := B33DivisorMoment.real_harmonic_nonneg n
  have henergy' : (∑ j ∈ S,V j*∑ x ∈ points n lo hi j,(point (U n) x)^2) ≤
      (n:ℝ)*(L n)^64 := by
    apply henergy.trans
    have hsix : (harmonic n:ℝ)^63 ≤ (L n)^63 := pow_le_pow_left₀ hharmp hharm 63
    calc
      _ ≤ (L n)*((n:ℝ)*(L n)^63) := mul_le_mul (by unfold L; linarith)
        (mul_le_mul_of_nonneg_left hsix (by positivity)) (by positivity) hL
      _ = _ := by ring
  let hoff (j : ℕ × ℕ) := offWindow n lo hi (U n) J j
  have hO : (∑ j ∈ S,V j*hoff j) ≤ 2*‖boxWindow n lo hi J S‖ := by
    let z := ∑ j ∈ S,V j*hoff j
    have he : (2:ℂ)*boxWindow n lo hi J S=(z:ℂ) :=
      boxWindow_eq_offWindow n lo hi J S (fun j hj => ⟨(hpos j hj).2,(hmarks j hj).1⟩)
    have hnorm := congrArg norm he
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,show ‖(2:ℂ)‖=(2:ℝ) by norm_num] at hnorm
    change z ≤ _
    exact (le_abs_self z).trans_eq hnorm.symm
  have hQ : ∑ j ∈ S,V j*((J:ℝ)*R j)^2 ≤ ((T:ℝ)+J)*
      ((J:ℝ)*(n:ℝ)*(L n)^64+2*‖boxWindow n lo hi J S‖) := by
    calc
      _ ≤ ∑ j ∈ S,V j*(((T:ℝ)+J)*((J:ℝ)*(∑ x ∈ points n lo hi j,(point (U n) x)^2)+hoff j)) := by
        apply sum_le_sum
        rintro ⟨p,q⟩ hj
        obtain ⟨hp',hq'⟩ := mem_product.mp (hbox hj)
        have hb : P*Q₀ ≤ p*q := Nat.mul_le_mul (mem_Ico.mp hp').1 (mem_Ico.mp hq').1
        have ht : n/(p*q) ≤ T := Nat.div_le_div_left hb (Nat.mul_pos hP hQ₀)
        exact mul_le_mul_of_nonneg_left (row_window n lo hi (U n) p q J T (hpos (p,q) hj).1 ht)
          vonMangoldt_nonneg
      _ = ((T:ℝ)+J)*((J:ℝ)*(∑ j ∈ S,V j*∑ x ∈ points n lo hi j,(point (U n) x)^2)
          +∑ j ∈ S,V j*hoff j) := by
        rw [mul_sum,←sum_add_distrib,mul_sum]
        exact sum_congr rfl (fun j _ => by ring)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add _ hO
        calc
          _ ≤ (J:ℝ)*((n:ℝ)*(L n)^64) := mul_le_mul_of_nonneg_left henergy' (by positivity)
          _ = _ := by ring
  exact (mul_le_mul hW hQ (sum_nonneg (fun j _ => mul_nonneg vonMangoldt_nonneg (sq_nonneg _)))
    (by positivity)).trans_eq (by ring)

end
end B33BalancedFirstMoment

end

section

namespace B33LogPower

open Filter Real B33RHKernelMain

theorem eventually_log_le_rpow (k : ℕ) {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (L n)^k ≤ c*(n:ℝ)^s := by
  let d := (s/2)/((k:ℝ)+1)
  let C := (1+1/d)^k
  have hd : 0 < d := by dsimp [d]; positivity
  have hdk : d*(k:ℝ) ≤ s/2 := by
    have hd' : d*((k:ℝ)+1)=s/2 := (div_mul_cancel₀ _ (by positivity : (k:ℝ)+1 ≠ 0))
    nlinarith only [hd',hd.le]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpow := ((tendsto_rpow_atTop (show 0 < s/2 by linarith)).comp hcast).eventually_ge_atTop (C/c)
  filter_upwards [hpow,eventually_ge_atTop (1:ℕ)] with n hp hn
  have hx : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hL₀ : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hL : L n ≤ (1+1/d)*(n:ℝ)^d := by
    have h := Real.log_le_rpow_div hx.le hd
    have ho := Real.one_le_rpow hx₁ hd.le
    unfold L
    calc
      _ ≤ (n:ℝ)^d+(n:ℝ)^d/d := add_le_add ho h
      _ = _ := by ring
  have hC' : C ≤ c*(n:ℝ)^(s/2) := by
    change C/c ≤ (n:ℝ)^(s/2) at hp
    simpa only [mul_comm] using (div_le_iff₀ hc).1 hp
  calc
    _ ≤ ((1+1/d)*(n:ℝ)^d)^k := pow_le_pow_left₀ hL₀ hL k
    _ = C*(n:ℝ)^(d*(k:ℝ)) := by rw [mul_pow,Real.rpow_mul_natCast hx.le]
    _ ≤ C*(n:ℝ)^(s/2) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx₁ hdk) hC
    _ ≤ (c*(n:ℝ)^(s/2))*(n:ℝ)^(s/2) := mul_le_mul_of_nonneg_right hC' (by positivity)
    _ = _ := by rw [mul_assoc,←Real.rpow_add hx,show s/2+s/2=s by ring]

end B33LogPower

end

section

namespace B33BalancedLogRates

open Finset Filter Real B33RHKernelMain B33WindowScales B33ZeroWindow
open B33NonzeroAggregation B33BalancedFirstMoment
noncomputable section

private theorem marker_scale {n P Q₀ : ℕ} (hn : 1 ≤ n) (hPQ : Q₀ ≤ P)
    (hPm : (P:ℝ) ≤ (n:ℝ)^(59/128:ℝ)) :
    (P:ℝ)*Q₀*(((n/(P*Q₀):ℕ):ℝ)+shifts n) ≤ 2*(n:ℝ) := by
  have hx : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hq : (Q₀:ℝ) ≤ P := by exact_mod_cast hPQ
  have hJ : (shifts n:ℝ) ≤ (n:ℝ)^(1/32:ℝ) := Nat.floor_le (by positivity)
  have hd : (P:ℝ)*Q₀*((n/(P*Q₀):ℕ):ℝ) ≤ n := by
    exact_mod_cast (show (P*Q₀)*(n/(P*Q₀)) ≤ n by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)
  have hprod : (P:ℝ)*Q₀*(shifts n:ℝ) ≤ n := by
    calc
      _ ≤ ((n:ℝ)^(59/128:ℝ))*((n:ℝ)^(59/128:ℝ))*((n:ℝ)^(1/32:ℝ)) := by
        gcongr <;> exact hq.trans hPm
      _ ≤ _ := by
        rw [←Real.rpow_add hx,←Real.rpow_add hx]
        exact Real.rpow_le_self_of_one_le hx₁ (by norm_num)
  rw [mul_add]
  linarith only [hd,hprod]

private theorem close_budget {n J a : ℕ} {M C : ℝ}
    (hn : 0 < n) (hJ : (0:ℝ) < J) (hC : 0 < C)
    (hd : (L n)^(64+(2*a+3)) ≤ J)
    (hp : C*(L n)^(2*a+3) ≤ (n:ℝ)^(1/16384:ℝ))
    (hb : ((J:ℝ)*M)^2 ≤ (2*(n:ℝ)*(L n)^3)*
      ((J:ℝ)*(n:ℝ)*(L n)^64+2*((2*3^16:ℝ)*(J:ℝ)^2*n/(L n)^(2*a+3)+
        C*(J:ℝ)^2*(n:ℝ)^(16383/16384:ℝ)))) :
    |M| ≤ (6+4*(2*3^16:ℝ))*(n:ℝ)/(L n)^a := by
  let A := 2*a+3
  let B := (2*3^16:ℝ)
  let K := 6+4*B
  let X := (n:ℝ)/(L n)^a
  let Y := (J:ℝ)^2*n/(L n)^A
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have hl : 0 < L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hla : 0 < (L n)^A := pow_pos hl _
  have hK : 1 ≤ K := by norm_num [K,B]
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have h₁ : (J:ℝ)*(n:ℝ)*(L n)^64 ≤ Y := by
    apply (le_div_iff₀ hla).2
    have h : (L n)^64*(L n)^A ≤ J := by
      calc
        _ = (L n)^(64+A) := (pow_add (L n) 64 A).symm
        _ ≤ _ := hd
    calc
      _ = ((J:ℝ)*n)*((L n)^64*(L n)^A) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)
  have h₂ : C*(J:ℝ)^2*(n:ℝ)^(16383/16384:ℝ) ≤ Y := by
    apply (le_div_iff₀ hla).2
    calc
      _ = ((J:ℝ)^2*(n:ℝ)^(16383/16384:ℝ))*(C*(L n)^A) := by ring
      _ ≤ ((J:ℝ)^2*(n:ℝ)^(16383/16384:ℝ))*(n:ℝ)^(1/16384:ℝ) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by rw [mul_assoc,←Real.rpow_add hx,show (16383/16384:ℝ)+1/16384=1 by norm_num,Real.rpow_one]
  have hh : ((J:ℝ)*M)^2 ≤ (J:ℝ)^2*(K*X^2) := by
    apply hb.trans
    change (2*(n:ℝ)*(L n)^3)*
      ((J:ℝ)*(n:ℝ)*(L n)^64+2*(B*(J:ℝ)^2*n/(L n)^A+C*(J:ℝ)^2*(n:ℝ)^(16383/16384:ℝ))) ≤ _
    rw [show B*(J:ℝ)^2*n/(L n)^A = B*Y by dsimp [Y]; ring]
    apply (mul_le_mul_of_nonneg_left
      (add_le_add h₁ (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₂) (by norm_num : (0:ℝ) ≤ 2)))
      (by positivity)).trans_eq
    have hpow : (L n)^A = (L n)^3*((L n)^a)^2 := by
      rw [show A=3+a*2 by dsimp [A]; omega,pow_add,pow_mul]
    dsimp only [Y,X,K]
    rw [hpow]
    field_simp
    <;> ring
  have hM : M^2 ≤ K*X^2 := by
    rw [mul_pow] at hh
    exact le_of_mul_le_mul_left hh (pow_pos hJ _)
  have hK' : K ≤ K^2 := by nlinarith only [hK,mul_nonneg (show 0 ≤ K by linarith) (show 0 ≤ K-1 by linarith)]
  have hsq : |M|^2 ≤ (K*X)^2 := by
    rw [sq_abs,mul_pow]
    exact hM.trans (mul_le_mul_of_nonneg_right hK' (sq_nonneg _))
  have h := (sq_le_sq₀ (abs_nonneg M) (mul_nonneg (by linarith) hX)).1 hsq
  change |M| ≤ K*(n:ℝ)/(L n)^a
  simpa only [X,mul_div_assoc] using h

set_option maxHeartbeats 1200000 in
theorem balanced_first_log_rates (hRH : RiemannHypothesis) (a : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (P Q₀ lo hi : ℕ) (Q : Finset ℕ) (c : ℕ × ℕ → ℝ),
      0 < Q₀ → Q₀ ≤ P → (P:ℝ) ≤ (n:ℝ)^(59/128:ℝ) → lo ≤ n/P → hi ≤ n →
      Q ⊆ Ico Q₀ (Q₀+Q₀) → (∀ q ∈ Q,q.Prime ∧ U n < q ∧ q.Coprime n ∧ q ≤ n) →
      (∀ j ∈ markerPairs n P Q,|c j| ≤ L n) →
      |firstMoment n lo hi (markerPairs n P Q) c| ≤ (6+4*(2*3^16:ℝ))*(n:ℝ)/(L n)^a := by
  obtain ⟨C,hC,hbox⟩ := B33BoxWindowDecay.box_dyadic_decay hRH (2*a+3)
  have hlo := B33LogPower.eventually_log_le_rpow (64+(2*a+3))
    (by norm_num : (0:ℝ) < 1/32) (by norm_num : (0:ℝ) < 1/2)
  have hhi := B33LogPower.eventually_log_le_rpow (2*a+3)
    (by norm_num : (0:ℝ) < 1/16384) (show 0 < 1/C by positivity)
  filter_upwards [eventual_sizes,hbox,hlo,hhi] with n hn hf hd hp
  intro P Q₀ lo hi Q c hQ₀ hQP hPm hl hh hband hQ hc
  obtain ⟨hn₁,_,hshift,_⟩ := hn
  have hn₀ : 0 < n := by omega
  let J := shifts n
  let S := markerPairs n P Q
  have hP := hQ₀.trans_le hQP
  have hL : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  obtain ⟨hj,hj₁,_⟩ := shift_bounds hshift
  have hJ : (0:ℝ) < J := by exact_mod_cast hj
  have hd' : (L n)^(64+(2*a+3)) ≤ J := by
    apply le_trans _ hj₁
    simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul,mul_one] using hd
  have hp' : C*(L n)^(2*a+3) ≤ (n:ℝ)^(1/16384:ℝ) := by
    have h : (L n)^(2*a+3) ≤ (n:ℝ)^(1/16384:ℝ)/C := by
      simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul,mul_one] using hp
    simpa only [mul_comm] using (le_div_iff₀ hC).1 h
  have hS : S ⊆ (Ico P (P+P)).product (Ico Q₀ (Q₀+Q₀)) := by
    intro j hj
    obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp hj).1
    exact mem_product.mpr ⟨hp,hband hq⟩
  have hmarks (j : ℕ × ℕ) (hj : j ∈ S) : j.1.Coprime j.2 ∧ j.2 ≤ n := by
    obtain ⟨hJ,_,hcop⟩ := mem_filter.mp hj
    exact ⟨hcop,(hQ _ (mem_product.mp hJ).2).2.2.2⟩
  have hb := firstMoment_square (lo := lo) (hi := hi) (J := J) S c hP hQ₀ hS hmarks hc
  have hg := hf P Q₀ lo hi Q hQ₀ hQP hPm hl hh hband hQ
  have hscale := marker_scale hn₁ hQP hPm
  refine close_budget hn₀ hJ hC hd' hp' (hb.trans ?_)
  rw [show ((P:ℝ)*Q₀*(L n)^3)*(((n/(P*Q₀):ℕ):ℝ)+J) =
    ((P:ℝ)*Q₀*(((n/(P*Q₀):ℕ):ℝ)+J))*(L n)^3 by ring]
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_right hscale (by positivity)
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (by norm_num))
  · positivity
  · positivity

end
end B33BalancedLogRates

end

section

namespace B33CappedTypeI
open Finset Complex Real ArithmeticFunction T33 HalfW
noncomputable section

def X (n U A1 A2 K : ℕ) (t : ℝ) : ℂ :=
  -∑ k∈Ioc U K,∑ d∈Icc 1 U,(vonMangoldt k:ℂ)*(((moebius d:ℤ):ℝ):ℂ)*tyI_X A1 A2 n k d t

def M (n U A1 A2 K q : ℕ) (b : ℝ) : ℂ :=
  -∑ k∈Ioc U K,∑ d∈Icc 1 U,(vonMangoldt k:ℂ)*(((moebius d:ℤ):ℝ):ℂ)*
    (if q ∣ d*k then tyI_J A1 A2 n k b/((d:ℂ)*(k:ℂ)) else 0)

set_option maxHeartbeats 4000000 in
theorem eval_arrays (n U A1 A2 K q h : ℕ) (b : ℝ) (hn : 2 ≤ n) (hKn : K ≤ n)
    (hq : 1 ≤ q) (hh : h.Coprime q)
    (hb : (U:ℝ)*(K:ℝ)*|b| ≤ 1/(2*(q:ℝ))) :
    ‖X n U A1 A2 K ((h:ℝ)/q+b)-M n U A1 A2 K q b‖ ≤
      7*U*((K:ℝ)+q)*Real.log n*(1+Real.log q) := by
  unfold X M
  have hq0' : 0 < q := hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq1

  have hpair : ∀ k ∈ Finset.Ioc U K, ∀ d ∈ Finset.Icc 1 U,
      ‖tyI_X A1 A2 n k d ((h:ℝ)/q + b) -
        (if q ∣ d*k then tyI_J A1 A2 n k b / ((d:ℂ)*(k:ℂ)) else 0)‖ ≤
      tyI_bnd (q / Nat.gcd d q) (d / Nat.gcd d q * h) k := by
    intro k hk d hd
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.mp hk
    obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp hd
    have hgpos : 0 < Nat.gcd d q := Nat.gcd_pos_of_pos_right d hq0'
    have hqp : q = Nat.gcd d q * (q / Nat.gcd d q) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d q)).symm
    have hdd : d = Nat.gcd d q * (d / Nat.gcd d q) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d q)).symm
    have hp : 1 ≤ q / Nat.gcd d q := Nat.div_pos (Nat.le_of_dvd hq0' (Nat.gcd_dvd_right d q)) hgpos
    have hcop : Nat.Coprime (d / Nat.gcd d q) (q / Nat.gcd d q) := Nat.coprime_div_gcd_div_gcd hgpos
    have hbk : ((d*k : ℕ):ℝ)*|b| ≤ 1/(2*(q:ℝ)) := by
      refine le_trans ?_ hb
      have h1 : ((d*k : ℕ):ℝ) ≤ (U:ℝ)*(K:ℝ) := by
        have h2 : d*k ≤ U*K := Nat.mul_le_mul hd2 hk2
        exact_mod_cast h2
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg b)
    exact tyI_pair n A1 A2 q h d k (Nat.gcd d q) (q / Nat.gcd d q) (d / Nat.gcd d q) b hh hd1 (by omega)
      hgpos hp hqp hdd hcop hbk
  rw [neg_sub_neg, ← Finset.sum_sub_distrib]

  have hkb : ∀ k ∈ Finset.Ioc U K,
      ‖(∑ d ∈ Finset.Icc 1 U, ((vonMangoldt k : ℝ) : ℂ) * ((((moebius : ℕ → ℤ) d : ℤ) : ℝ) : ℂ) *
          (if q ∣ d*k then tyI_J A1 A2 n k b / ((d:ℂ)*(k:ℂ)) else 0)) -
        ∑ d ∈ Finset.Icc 1 U, ((vonMangoldt k : ℝ) : ℂ) * ((((moebius : ℕ → ℤ) d : ℤ) : ℝ) : ℂ) *
          tyI_X A1 A2 n k d ((h:ℝ)/q + b)‖ ≤
      ∑ d ∈ Finset.Icc 1 U, Real.log n * tyI_bnd (q / Nat.gcd d q) (d / Nat.gcd d q * h) k := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.mp hk
    rw [← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro d hd
    rw [← mul_sub, norm_mul, norm_mul, norm_sub_rev]
    have h1 : ‖((vonMangoldt k : ℝ) : ℂ)‖ ≤ Real.log n := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
      apply vonMangoldt_le_log.trans
      apply Real.log_le_log
      · exact_mod_cast (by omega : 0 < k)
      · exact_mod_cast hk2.trans hKn
    have h2 : ‖((((moebius : ℕ → ℤ) d : ℤ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact_mod_cast abs_moebius_le_one (n := d)
    have h3 := hpair k hk d hd
    calc _ ≤ Real.log n * 1 * tyI_bnd (q / Nat.gcd d q) (d / Nat.gcd d q * h) k :=
          mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hlogn) h3 (norm_nonneg _)
            (mul_nonneg hlogn zero_le_one)
      _ = _ := by ring
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum hkb).trans
  rw [Finset.sum_comm]

  have hdb : ∀ d ∈ Finset.Icc 1 U,
      ∑ k ∈ Finset.Ioc U K, Real.log n * tyI_bnd (q / Nat.gcd d q) (d / Nat.gcd d q * h) k ≤
        Real.log n * (6*((K:ℝ)+q)*(1 + Real.log q)) := by
    intro d _
    have hgpos : 0 < Nat.gcd d q := Nat.gcd_pos_of_pos_right d hq0'
    have hp : 1 ≤ q / Nat.gcd d q := Nat.div_pos (Nat.le_of_dvd hq0' (Nat.gcd_dvd_right d q)) hgpos
    have hcop : Nat.Coprime (d / Nat.gcd d q) (q / Nat.gcd d q) := Nat.coprime_div_gcd_div_gcd hgpos
    have hhp : Nat.Coprime h (q / Nat.gcd d q) :=
      hh.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right d q))
    have hc : Nat.Coprime (d / Nat.gcd d q * h) (q / Nat.gcd d q) := Nat.Coprime.mul_left hcop hhp
    have hple : q / Nat.gcd d q ≤ q := Nat.div_le_self q _
    have h1 := tyI_block_bound (q / Nat.gcd d q) (d / Nat.gcd d q * h) U K hp hc
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hlogn
    apply h1.trans
    have hpr : ((q / Nat.gcd d q : ℕ):ℝ) ≤ q := by exact_mod_cast hple
    have hp1 : (1:ℝ) ≤ ((q / Nat.gcd d q : ℕ):ℝ) := by exact_mod_cast hp
    have hlp : Real.log ((q / Nat.gcd d q : ℕ):ℝ) ≤ Real.log q := Real.log_le_log (by linarith) hpr
    have hlp0 : 0 ≤ Real.log ((q / Nat.gcd d q : ℕ):ℝ) := Real.log_nonneg hp1
    have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
    have e1 : ((K:ℝ) + ((q / Nat.gcd d q : ℕ):ℝ))*(1 + Real.log ((q / Nat.gcd d q : ℕ):ℝ)) ≤
        ((K:ℝ) + q)*(1 + Real.log q) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  apply (Finset.sum_le_sum hdb).trans
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  have hU0 : (0:ℝ) ≤ U := Nat.cast_nonneg U
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
  have hpos : 0 ≤ (U:ℝ) * (((K:ℝ) + q) * Real.log n * (1 + Real.log q)) :=
    mul_nonneg hU0 (mul_nonneg (mul_nonneg (by linarith) hlogn) (by linarith))
  linarith

end
end B33CappedTypeI

end

section

namespace B33CofactorReindex
open Finset

theorem reindex (n L H U cap : ℕ) (hL : 0 < L) (G : ℕ → ℕ → ℕ → ℂ) :
    (∑ m∈range (n+1),∑ a∈m.divisors.filter
        (fun a => L < a ∧ a ≤ H ∧ U < m / a ∧ m / a ≤ cap),G m a (m / a)) =
    ∑ k∈Ioc U (min cap (n/L)),∑ a∈Ioc L H,
      if a*k ≤ n then G (a*k) a k else 0 := by
  classical
  simp_rw [← sum_filter]
  rw [sum_sigma',sum_sigma']
  apply sum_bij (fun (r : Σ _ : ℕ,ℕ) _ => (⟨r.1 / r.2,r.2⟩ : Σ _ : ℕ,ℕ))
  · intro r hr
    obtain ⟨hm,ha⟩ := mem_sigma.mp hr
    obtain ⟨had,haL,haH,hUk,hcap⟩ := mem_filter.mp ha
    have hmn : r.1 ≤ n := by have hh := mem_range.mp hm; omega
    have hdiv := (Nat.mem_divisors.mp had).1
    have hmul : r.2*(r.1 / r.2)=r.1 := Nat.mul_div_cancel' hdiv
    have hLk : L*(r.1 / r.2) ≤ n := by
      have hh := Nat.mul_le_mul haL.le (le_refl (r.1 / r.2))
      rw [hmul] at hh
      exact hh.trans hmn
    have hkN : r.1 / r.2 ≤ n/L := (Nat.le_div_iff_mul_le hL).mpr (by
      simpa only [mul_comm] using hLk)
    apply mem_sigma.mpr
    refine ⟨mem_Ioc.mpr ⟨hUk,le_min hcap hkN⟩,mem_filter.mpr ⟨mem_Ioc.mpr ⟨haL,haH⟩,?_⟩⟩
    simpa only [hmul] using hmn
  · intro r hr s hs heq
    have ha : r.2=s.2 := by
      have hh := congrArg (fun x : Σ _ : ℕ,ℕ => x.2) heq
      exact hh
    have hk : r.1 / r.2=s.1 / s.2 := congrArg Sigma.fst heq
    have hdr := (Nat.mem_divisors.mp (mem_filter.mp (mem_sigma.mp hr).2).1).1
    have hds := (Nat.mem_divisors.mp (mem_filter.mp (mem_sigma.mp hs).2).1).1
    apply Sigma.ext
    · calc
        r.1=r.2*(r.1 / r.2) := (Nat.mul_div_cancel' hdr).symm
        _=s.2*(s.1 / s.2) := by rw [hk,ha]
        _=s.1 := Nat.mul_div_cancel' hds
    · exact heq_of_eq ha
  · intro t ht
    obtain ⟨hk,ha⟩ := mem_sigma.mp ht
    obtain ⟨hUk,hkmax⟩ := mem_Ioc.mp hk
    obtain ⟨haLH,han⟩ := mem_filter.mp ha
    obtain ⟨haL,haH⟩ := mem_Ioc.mp haLH
    have ha0 : 0 < t.2 := hL.trans haL
    have hk0 : 0 < t.1 := lt_of_le_of_lt (Nat.zero_le U) hUk
    have hdiv : t.2 ∣ t.2*t.1 := dvd_mul_right _ _
    have hratio : t.2*t.1 / t.2=t.1 := Nat.mul_div_cancel_left _ ha0
    refine ⟨⟨t.2*t.1,t.2⟩,?_,?_⟩
    · apply mem_sigma.mpr
      refine ⟨mem_range.mpr (by exact Nat.lt_succ_of_le han),mem_filter.mpr ⟨?_,?_⟩⟩
      · exact Nat.mem_divisors.mpr ⟨hdiv,Nat.mul_ne_zero ha0.ne' hk0.ne'⟩
      · simpa only [hratio] using And.intro haL (And.intro haH
          (And.intro hUk (le_trans hkmax (min_le_left _ _))))
    · apply Sigma.ext
      · exact hratio
      · rfl
  · intro r hr
    have hd := (Nat.mem_divisors.mp (mem_filter.mp (mem_sigma.mp hr).2).1).1
    rw [Nat.mul_div_cancel' hd]

end B33CofactorReindex

end

section

namespace B33FourierSupport
open Finset Complex Real MeasureTheory
noncomputable section

def E (x : ℝ) : ℂ := Complex.exp (((2*Real.pi*x : ℝ):ℂ)*Complex.I)

theorem E_norm (x : ℝ) : ‖E x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem E_add (x y : ℝ) : E (x+y) = E x*E y := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem E_cont : Continuous E := by unfold E; fun_prop

theorem E_orth (j : ℤ) : ∫ t in (0:ℝ)..1,E ((j:ℝ)*t) = if j=0 then 1 else 0 := by
  by_cases h : j=0
  · subst h
    simp [E]
  · rw [if_neg h]
    have hc : (2*Real.pi*j:ℂ)*Complex.I ≠ 0 := by
      have hj : (j:ℂ) ≠ 0 := by exact_mod_cast h
      have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hj,hp]
    have he (t : ℝ) : E ((j:ℝ)*t) =
        Complex.exp (((2*Real.pi*j:ℂ)*Complex.I)*t) := by
      unfold E
      congr 1
      push_cast
      ring
    simp_rw [he]
    rw [integral_exp_mul_complex hc]
    have hx : (2*Real.pi*j:ℂ)*Complex.I = (j:ℂ)*(2*Real.pi*Complex.I) := by ring
    simp [hx,Complex.exp_int_mul_two_pi_mul_I]

theorem E_conj (x : ℝ) : (starRingEnd ℂ) (E x)=E (-x) := by
  unfold E
  rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  push_cast
  ring

def wave (S : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ m ∈ S,c m*E ((m:ℝ)*t)

theorem wave_cont (S : Finset ℕ) (c : ℕ → ℂ) : Continuous (wave S c) := by
  exact continuous_finsetSum _ fun m _ =>
    continuous_const.mul (E_cont.comp (continuous_const.mul continuous_id))

theorem parseval (S : Finset ℕ) (c : ℕ → ℂ) :
    ∫ t in (0:ℝ)..1,‖wave S c t‖^2 = ∑ m ∈ S,‖c m‖^2 := by
  have hexp (t : ℝ) : ((‖wave S c t‖^2:ℝ):ℂ) =
      ∑ m ∈ S,∑ k ∈ S,(c m*(starRingEnd ℂ) (c k))*E ((((m:ℤ)-(k:ℤ):ℤ):ℝ)*t) := by
    unfold wave
    rw [Complex.ofReal_pow,← Complex.mul_conj',map_sum,Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    apply Finset.sum_congr rfl
    intro k hk
    have he : E ((m:ℝ)*t)*E (-((k:ℝ)*t)) = E ((((m:ℤ)-(k:ℤ):ℤ):ℝ)*t) := by
      rw [← E_add]
      congr 1
      push_cast
      ring
    have hc : (starRingEnd ℂ) (c k*E ((k:ℝ)*t)) =
        (starRingEnd ℂ) (c k)*E (-((k:ℝ)*t)) := by rw [map_mul,E_conj]
    rw [hc,← he]
    ring
  have hint : ((∫ t in (0:ℝ)..1,‖wave S c t‖^2:ℝ):ℂ) =
      ((∑ m ∈ S,‖c m‖^2:ℝ):ℂ) := by
    rw [Complex.ofReal_sum,← intervalIntegral.integral_ofReal]
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro m hm
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [intervalIntegral.integral_const_mul,E_orth]
        have he (k : ℕ) : ((m:ℤ)-(k:ℤ)=0) ↔ k=m := by omega
        simp only [he,mul_ite,mul_one,mul_zero]
        rw [Finset.sum_ite_eq' S m,ite_eq_left hm,Complex.mul_conj',Complex.ofReal_pow]
      · intro k hk
        exact (continuous_const.mul (E_cont.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    · intro m hm
      exact (continuous_finsetSum _ fun k _ =>
        continuous_const.mul (E_cont.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  exact Complex.ofReal_injective hint

theorem masked_product_bound (S T : Finset ℕ) (c d : ℕ → ℂ) (mask : ℝ → ℂ)
    (hmask : ∀ t,‖mask t‖ ≤ 1) {v : ℝ} (hv : 0 < v) :
    ‖∫ t in (0:ℝ)..1,mask t*wave S c t*wave T d t‖ ≤
      (v^2*(∑ m ∈ S,‖c m‖^2)+(∑ m ∈ T,‖d m‖^2))/(2*v) := by
  have hc : Continuous (fun t : ℝ => ‖wave S c t‖^2) := (wave_cont S c).norm.pow 2
  have hd : Continuous (fun t : ℝ => ‖wave T d t‖^2) := (wave_cont T d).norm.pow 2
  have hint : IntervalIntegrable (fun t =>
      (v^2*‖wave S c t‖^2+‖wave T d t‖^2)/(2*v)) volume 0 1 :=
    ((continuous_const.mul hc).add hd |>.div_const (2*v)).intervalIntegrable _ _
  have hb (t : ℝ) : ‖mask t*wave S c t*wave T d t‖ ≤
      (v^2*‖wave S c t‖^2+‖wave T d t‖^2)/(2*v) := by
    rw [norm_mul,norm_mul]
    calc
      _ ≤ ‖wave S c t‖*‖wave T d t‖ := by
        simpa using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hmask t) (norm_nonneg _)) (norm_nonneg (wave T d t))
      _ ≤ _ := by
        apply (le_div_iff₀ (by positivity : 0 < 2*v)).mpr
        nlinarith [sq_nonneg (v*‖wave S c t‖-‖wave T d t‖)]
  calc
    _ ≤ ∫ t in (0:ℝ)..1,(v^2*‖wave S c t‖^2+‖wave T d t‖^2)/(2*v) :=
      intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
        (Filter.Eventually.of_forall (fun t ht => hb t)) hint
    _ = _ := by
      rw [intervalIntegral.integral_div,intervalIntegral.integral_add
        (hc.intervalIntegrable _ _ |>.const_mul _) (hd.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul,parseval,parseval]

end
end B33FourierSupport

end

section

namespace B33RecordWave
open Finset ArithmeticFunction B33ArithmeticSupport B33FourierSupport
noncomputable section

abbrev Record := Σ _ : ℕ,Σ _ : ℕ,ℕ

def records (n lo hi U : ℕ) : Finset Record :=
  (Finset.range (n+1)).sigma fun m =>
    (m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U < m / a)).sigma fun a =>
      a.divisors.filter fun d => d ≤ U

def weight (r : Record) : ℝ :=
  -((moebius r.2.2:ℤ):ℝ)*vonMangoldt (r.1 / r.2.1)

def recordWave (R : Finset Record) (t : ℝ) : ℂ :=
  ∑ r ∈ R,(weight r:ℂ)*E ((r.1:ℝ)*t)

def capped (n lo hi U A B : ℕ) : Finset Record :=
  (records n lo hi U).filter (fun r => r.2.1 ≤ A ∧ r.1 / r.2.1 ≤ B)

theorem capped_eq_coeff (n lo hi U A B : ℕ) (t : ℝ) :
    recordWave (capped n lo hi U A B) t =
      wave (range (n+1)) (fun m => (coeff m lo hi U A B:ℂ)) t := by
  classical
  unfold recordWave capped
  rw [sum_filter]
  unfold records
  rw [sum_sigma]
  unfold wave
  apply sum_congr rfl
  intro m hm
  rw [sum_sigma]
  simp only [coeff,divisorsIn,Complex.ofReal_sum,Finset.sum_mul,sum_filter]
  apply sum_congr rfl
  intro a ha
  by_cases h0 : lo < a ∧ a ≤ hi ∧ U < m / a
  · by_cases h1 : a ≤ A ∧ m / a ≤ B
    · simp [h0,h1,weight,Finset.sum_mul,ite_mul,apply_ite]
    · simp [h0,h1,weight]
  · have hbad : ¬(lo < a ∧ a ≤ hi ∧ U < m / a ∧ a ≤ A ∧ m / a ≤ B) := by tauto
    simp [h0,hbad]

theorem coeff_zero (lo hi U A B : ℕ) : coeff 0 lo hi U A B=0 := by
  simp [coeff,divisorsIn]

theorem range_eq_Icc (n lo hi U A B : ℕ) (t : ℝ) :
    wave (range (n+1)) (fun m => (coeff m lo hi U A B:ℂ)) t =
      wave (Icc 1 n) (fun m => (coeff m lo hi U A B:ℂ)) t := by
  unfold wave
  symm
  apply sum_subset
  · intro m hm
    simp only [mem_Icc,mem_range] at hm ⊢
    omega
  · intro m hm hnot
    have hm0 : m=0 := by
      simp only [mem_Icc,mem_range,not_and,not_le] at hm hnot
      omega
    subst m
    simp [coeff_zero]

theorem support_restriction (n lo hi U A B : ℕ) (hAB : A*B ≤ n) (t : ℝ) :
    recordWave (capped n lo hi U A B) t =
      wave (Icc 1 (A*B)) (fun m => (coeff m lo hi U A B:ℂ)) t := by
  rw [capped_eq_coeff,range_eq_Icc]
  unfold wave
  symm
  apply sum_subset
  · intro m hm
    simp only [mem_Icc] at hm ⊢
    omega
  · intro m hm hnot
    have h : A*B < m := by
      simp only [mem_Icc,not_and,not_le] at hm hnot
      omega
    simp [coeff_eq_zero_of_support h]

end
end B33RecordWave

end
