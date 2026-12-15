import Conjectures.Goldbach.FfsumGap.GapWeight
import Conjectures.Goldbach.FfsumGap.GapCut

/- Fixed depth sums in characteristic two. Adapted from Changlong Du,
OurGoldbachProofs/char2-twin-primes-goldbach 2e6d1e78, Part64.
Source mapping and MIT and Apache notices accompany the main file. -/


/- Source Part64AxisOneTail -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part63 Part36b1b Part34
open scoped Classical
noncomputable section
noncomputable local instance AxisOneTailfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {d a n l : ℕ} {h : K[X]}

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
theorem axisOne_weight_second_moment (c : ℕ)
    (hh : IsMonicOfDegree h (d+a+gapN))
    (w : MonicDegK K d → MonicDegK K a → ℂ)
    (hw : ∀ D A, ‖w D A‖ ≤
      (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    (∑ D, ∑ A, ‖w D A‖^2) ≤
      ((↑(d+a:ℕ):ℝ)+gapN+1)^compactAxisMassExponent c * (qK K:ℝ)^(d+a+gapN) := by
  refine le_trans ?_ (axisOne_shifted_product_moment d a (c*2) hh)
  refine sum_le_sum fun D _ => sum_le_sum fun A _ => ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (hw D A) 2

set_option maxHeartbeats 4000000 in
def axisOneSquareBudget (B C : ℕ) : ℕ :=
  2^(2*(2*(compactAxisMassExponent C+1)+1+2*B)+1)

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
theorem axisOne_bad_square_power (B c : ℕ)
    (ha : d+a=n+1) (hh : IsMonicOfDegree h (d+a+gapN))
    (hn : 3≤n) (hqN : qK K^gapN≤n) (hbig : axisOneSquareBudget B c≤n)
    (w : MonicDegK K d → MonicDegK K a → ℂ)
    (hw : ∀ D A, ‖w D A‖ ≤
      (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    ‖∑ D ∈ compactAxisBadSquare K d ((Nat.clog 2 n)^2), ∑ A, w D A‖ *
      (n:ℝ)^B ≤ (qK K:ℝ)^(n+1) := by
  let E := compactAxisMassExponent c+1
  let q : ℝ := qK K
  let t := (Nat.clog 2 n)^2
  let Y := ‖∑ D ∈ compactAxisBadSquare K d t, ∑ A, w D A‖
  have hq : 0<q := by unfold q; exact_mod_cast (Fintype.card_pos (α:=K))
  have hN : (3:ℝ)≤n := by exact_mod_cast hn
  have hQN : q^gapN≤(n:ℝ) := by unfold q; exact_mod_cast hqN
  have hg : (gapN:ℝ)+1 ≤ n := by exact_mod_cast (gap_size hqN).1
  have hds : (d:ℝ)+1≤(n:ℝ)+1+gapN+1 := by
    have hd : d≤n+1 := by omega
    have hd' : (d:ℝ)≤(n:ℝ)+1 := by exact_mod_cast hd
    linarith
  have hw' := axisOne_weight_second_moment c hh w hw
  rw [ha,Nat.cast_add,Nat.cast_one] at hw'
  have hf : Y^2*q^t ≤ ((n:ℝ)+1+gapN+1)^E*(q^(n+1))^2*q^gapN := by
    refine (compact_axis_bad_square_cauchy d a t w).trans ?_
    rw [ha]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hds (by positivity)) hw'
      (by positivity) (by positivity)).trans_eq ?_
    rw [pow_add q (n+1) gapN]
    unfold E
    rw [pow_succ]
    ring
  have hpol : ((n:ℝ)+1+gapN+1)^E * q^gapN * ((n:ℝ)^B)^2 ≤ q^t := by
    have hp : (↑n:ℝ)+1+gapN+1≤((n:ℝ)+1)^2 := by nlinarith
    have hpol' := compact_axis_clog_square_absorb (p:=2*E+1+2*B)
      (show 2≤qK K from Fintype.one_lt_card) hbig
    have hpolR : ((n:ℝ)+1)^(2*E+1+2*B) ≤ q^t := by
      unfold q t
      exact_mod_cast hpol'
    refine le_trans ?_ hpolR
    rw [pow_add ((n:ℝ)+1) (2*E+1),pow_succ ((n:ℝ)+1) (2*E),
      pow_mul ((n:ℝ)+1) 2 E,show 2*B=B*2 by omega,pow_mul ((n:ℝ)+1) B 2]
    have hqq : q^gapN≤(n:ℝ)+1 := by linarith
    gcongr
    linarith
  change Y*(n:ℝ)^B ≤ q^(n+1)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  apply le_of_mul_le_mul_right _ (pow_pos hq t)
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hf (by positivity)).trans ?_
  calc
    _ = (q^(n+1))^2 * (((n:ℝ)+1+gapN+1)^E * q^gapN * ((n:ℝ)^B)^2) := by ring
    _ ≤ _ := by
      exact (mul_le_mul_of_nonneg_left hpol (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
theorem axisOne_bad_alpha (B c C : ℕ)
    (hh : IsMonicOfDegree h (d+a+gapN)) (hn : 2 ≤ d+a) (hqN : qK K^gapN≤d+a)
    (R : Finset (MonicDegK K d)) (α : MonicDegK K a → ℂ)
    (hα : ∀ A, ‖α A‖ ≤ compactDivisorMass A.val ^ C)
    (w : MonicDegK K d → MonicDegK K a → ℂ)
    (hw : ∀ D A, ‖w D A‖ ≤
      (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    ‖∑ D ∈ R, ∑ A ∈ univ.filter (fun A => (↑(d+a:ℕ):ℝ)^compactAxisAlphaCut (B+1) c C < ‖α A‖),
      w D A‖ * (↑(d+a:ℕ):ℝ)^B ≤ (qK K:ℝ)^(d+a) := by
  let n := d+a
  let H := 2^((c+C+1)*2)-1
  let S := univ.filter (fun A => (n:ℝ)^compactAxisAlphaCut (B+1) c C < ‖α A‖)
  let T := fun (D : MonicDegK K d) (A : MonicDegK K a) =>
    compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h)
  have hi (D A) (hA : A ∈ S) : ‖w D A‖ * (n:ℝ)^(2*H+B+1) ≤ T D A^(c+C) := by
    have hX := D.property.1.mul A.property.1
    have hY := axisOne_shift_degree
      ((show IsMonicOfDegree D.val d from ⟨D.property.2,D.property.1⟩).mul
        (show IsMonicOfDegree A.val a from ⟨A.property.2,A.property.1⟩)) hh
    have ha : compactDivisorMass A.val ≤ T D A :=
      (compactDivisorMass_mono (dvd_mul_left A.val D.val) hX.ne_zero).trans
        (le_mul_of_one_le_right (compactDivisorMass_nonneg _)
          (compactDivisorMass_one_le hY.ne_zero))
    have hb : (n:ℝ)^(2*H+B+1) ≤ T D A ^ C :=
      ((mem_filter.mp hA).2.le.trans (hα A)).trans
        (pow_le_pow_left₀ (compactDivisorMass_nonneg _) ha _)
    rw [pow_add (T D A)]
    exact mul_le_mul (hw D A) hb (by positivity) ((norm_nonneg _).trans (hw D A))
  have ht (D A) : 0 ≤ T D A^(c+C) :=
    pow_nonneg (mul_nonneg (compactDivisorMass_nonneg _) (compactDivisorMass_nonneg _)) _
  have hw' : ‖∑ D ∈ R, ∑ A ∈ S, w D A‖ * (n:ℝ)^(2*H+B+1) ≤
      ((n:ℝ)+gapN+1)^H * (qK K:ℝ)^(n+gapN) := by
    refine le_trans ?_ (axisOne_shifted_product_moment d a (c+C) hh)
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
    rw [sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ R)
      (fun D _ _ => sum_nonneg fun A _ => ht D A))
    refine sum_le_sum fun D _ => ?_
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
    rw [sum_mul]
    exact (sum_le_sum (hi D)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun A _ _ => ht D A))
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hg : (gapN:ℝ)+1 ≤ n := by exact_mod_cast (gap_size hqN).1
  have hpoly : ((n:ℝ)+gapN+1)^H ≤ (n:ℝ)^(2*H) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  change ‖∑ D ∈ R, ∑ A ∈ S, w D A‖ * (n:ℝ)^B ≤ (qK K:ℝ)^n
  have hpos : (0:ℝ) < n := by linarith
  have hqN' : (qK K:ℝ)^gapN≤n := by unfold n; exact_mod_cast hqN
  have hpay : ((n:ℝ)+gapN+1)^H * (qK K:ℝ)^(n+gapN) ≤
      (qK K:ℝ)^n * (n:ℝ)^(2*H+1) := by
    rw [pow_add _ n gapN,pow_succ _ (2*H)]
    calc
      _ = (qK K:ℝ)^n * (((n:ℝ)+gapN+1)^H*(qK K:ℝ)^gapN) := by ring
      _ ≤ _ := by gcongr
  apply le_of_mul_le_mul_right _ (pow_pos hpos (2*H+1))
  rw [mul_assoc,←pow_add,show B+(2*H+1)=2*H+B+1 by omega]
  exact hw'.trans hpay

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
theorem axisOne_coupled_bounds {d b : ℕ}
    (C l : ℕ) (α β : K[X] → ℂ) (T : K[X] → K[X] → Finset K[X])
    (γ : K[X] → K[X] → ℂ) {h : K[X]} (hh : IsMonicOfDegree h (d+b+gapN))
    (D : MonicDegK K d) (A : MonicDegK K b)
    (hα : ‖α A.val‖ ≤ compactDivisorMass A.val ^ C)
    (hβ : ‖β D.val‖ ≤ compactDivisorMass D.val ^ C)
    (hT : ∀ M F, T M F ⊆ monicDivisorsK F)
    (hγ : ∀ M F, ∀ E ∈ T M F,
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C) :
    let w := compactAxisCoupled h α β (compactAxisTag T γ)
    let Y := D.val*A.val+h
    let P := (compactDivisorMass (D.val*A.val)*compactDivisorMass Y)^(2*C+2)
    ‖∑ M ∈ compactAxisInnerSet D.val A.val h l, w D.val A.val M (Y /ₘ M)‖ ≤ P ∧
      ∀ M ∈ compactAxisInnerSet D.val A.val h l, ‖w D.val A.val M (Y /ₘ M)‖ ≤ P := by
  have hX := D.property.1.mul A.property.1
  have hY := (axisOne_shift_degree
    ((show IsMonicOfDegree D.val d from ⟨D.property.2,D.property.1⟩).mul
      (show IsMonicOfDegree A.val b from ⟨A.property.2,A.property.1⟩)) hh).ne_zero
  have H := compact_axis_coupled_subset_bound C α β T γ hX.ne_zero hY hα hβ hT hγ
  intro w Y P
  refine ⟨H _ (filter_subset _ _),?_⟩
  intro M hM
  have hI : M ∈ monicDivisorsK Y := (mem_filter.mp hM).1
  have hb := H {M} (singleton_subset_iff.mpr hI)
  rw [sum_singleton] at hb
  exact hb

set_option maxHeartbeats 4000000 in
theorem axisOne_insert_power {J : ℕ} (R : Finset (MonicDegK K d))
    (r c B : ℕ) (ρ : Fin J → ℕ) (hbase : d+(l+a)=n+1)
    (hh : IsMonicOfDegree h (d+(l+a)+gapN)) (hn : 3≤n) (hqN : qK K^gapN≤n)
    (C : ℝ) (hC : C≤(n:ℝ))
    (hW : ∀ D ∈ R, compactWError ρ (sqPartK D.val) (sqfCoreK D.val) h l a r /
      ((qK K:ℝ)^a*(qK K:ℝ)^l) ≤ C/(n:ℝ)^(2*compactAxisLiftExponent c+2*B+2))
    (w : K[X]→K[X]→K[X]→K[X]→ℂ)
    (hw : ∀ D ∈ R, ∀ A : MonicDegK K (l+a), ∀ M ∈ compactAxisInnerSet D.val A.val h l,
      ‖w D.val A.val M ((D.val*A.val+h)/ₘ M)‖ ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    ‖compactAxisInsertedSum h R l a r ρ w-compactAxisSourceSum h R l a w‖*(n:ℝ)^B ≤
      (qK K:ℝ)^(n+1) := by
  let q : ℝ := qK K
  let N : ℝ := n
  let E := compactAxisLiftExponent c
  let p := 2*E+2*B+1
  let V (D : MonicDegK K d) := compactWError ρ (sqPartK D.val) (sqfCoreK D.val) h l a r
  let Y := ‖compactAxisInsertedSum h R l a r ρ w-compactAxisSourceSum h R l a w‖
  have hq : 0<q := by unfold q; exact_mod_cast (Fintype.card_pos (α:=K))
  have hN : 3≤N := by unfold N; exact_mod_cast hn
  have hN0 : 0<N := by linarith
  have hQN : q^gapN≤N := by unfold q N; exact_mod_cast hqN
  have hf := axisOne_insert_weight R l a r c ρ hh w hw
  rw [hbase,Nat.cast_add,Nat.cast_one] at hf
  have hf' : Y^2 ≤ (N^(2*E+1)*q^(n+1))*∑ D ∈ R,V D := by
    refine hf.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => by unfold compactWError; positivity))
    change (N+1+gapN+1)^E*q^(n+1+gapN) ≤ N^(2*E+1)*q^(n+1)
    rw [pow_add q (n+1) gapN,pow_succ N (2*E),pow_mul N 2 E]
    have hg : (gapN:ℝ)+1 ≤ N := by unfold N; exact_mod_cast (gap_size hqN).1
    have hp : N+1+gapN+1≤N^2 := by nlinarith
    calc
      _ = ((N+1+gapN+1)^E*q^gapN)*q^(n+1) := by ring
      _ ≤ _ := by gcongr
  have hVD (D : MonicDegK K d) (hd : D∈R) : V D*N^p ≤ q^a*q^l := by
    have hD : V D/(q^a*q^l) ≤ C/N^(p+1) := hW D hd
    rw [div_le_div_iff₀ (by positivity) (by positivity),pow_succ,← mul_assoc] at hD
    apply le_of_mul_le_mul_right _ hN0
    exact hD.trans ((mul_le_mul_of_nonneg_right hC (by positivity)).trans_eq (mul_comm _ _))
  have hV : (∑ D ∈ R,V D) * N^p ≤ q^(n+1) := by
    rw [sum_mul]
    refine (sum_le_sum hVD).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have hc : (R.card:ℝ)≤q^d := by
      unfold q
      exact_mod_cast ((card_le_univ R).trans_eq (card_monicDegK d))
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
    rw [mul_comm (q^a),←pow_add,←pow_add,hbase]
  change Y*N^B ≤ q^(n+1)
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_right _ (pow_pos hN0 (2*E+1))
  calc
    (Y*N^B)^2*N^(2*E+1) = Y^2*N^p := by
      rw [mul_pow,←pow_mul,mul_assoc,←pow_add]
      congr 2
      unfold p
      omega
    _ ≤ (N^(2*E+1)*q^(n+1))*(∑ D ∈ R,V D)*N^p :=
      mul_le_mul_of_nonneg_right hf' (by positivity)
    _ ≤ (N^(2*E+1)*q^(n+1))*q^(n+1) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hV (by positivity)
    _ = _ := by ring

end
end SuperPolyChar2.Gap


/- Source Part64AxisOneCoupled -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part63 Part36b1b Part34
open scoped Classical
noncomputable section
noncomputable local instance AxisOneCoupledfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {d a n l : ℕ}

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
theorem axisOne_source_trim {d a : ℕ}
    (C B l : ℕ) (α β : K[X] → ℂ) (T : K[X] → K[X] → Finset K[X])
    (γ : K[X] → K[X] → ℂ) {h : K[X]} (hh : IsMonicOfDegree h (d+(l+a)+gapN))
    (hn : 3≤n) (hbase : d+(l+a)=n+1) (hqN : qK K^gapN≤n)
    (hbig : axisOneSquareBudget B (2*C+2)≤n)
    (hα : ∀ A : MonicDegK K (l+a), ‖α A.val‖ ≤ compactDivisorMass A.val ^ C)
    (hβ : ∀ D : MonicDegK K d, ‖β D.val‖ ≤ compactDivisorMass D.val ^ C)
    (hT : ∀ M F, T M F ⊆ monicDivisorsK F)
    (hγ : ∀ M F, ∀ E ∈ T M F,
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C) :
    let R := univ \ compactAxisBadSquare K d ((Nat.clog 2 n)^2)
    let α' := compactAxisAlphaClip (n+1) (compactAxisAlphaCut (B+1) (2*C+2) C) α
    let tag := compactAxisTag T γ
    ‖compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l a (compactAxisCoupled h α β tag) -
      compactAxisSourceSum h R l a (compactAxisCoupled h α' β tag)‖ *
        (n:ℝ)^B ≤ 2*(qK K:ℝ)^(n+1) := by
  intro R α' tag
  let w := compactAxisCoupled h α β tag
  let u := fun (D : MonicDegK K d) (A : MonicDegK K (l+a)) =>
    ∑ M ∈ compactAxisInnerSet D.val A.val h l, w D.val A.val M ((D.val*A.val+h) /ₘ M)
  have hw (D A) : ‖u D A‖ ≤
      (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^(2*C+2) :=
    (axisOne_coupled_bounds C l α β T γ hh D A (hα A) (hβ D) hT hγ).1
  have hs := axisOne_bad_square_power B (2*C+2) hbase hh hn hqN hbig u hw
  have ht := axisOne_bad_alpha B (2*C+2) C hh (by omega) (by omega) R
    (fun A => α A.val) hα u hw
  let V := compactAxisSourceSum h R l a w
  have hsplit : compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l a w - V =
      ∑ D ∈ compactAxisBadSquare K d ((Nat.clog 2 n)^2), ∑ A, u D A := by
    change (∑ D, ∑ A, u D A) - (∑ D ∈ R, ∑ A, u D A) = _
    exact sub_eq_iff_eq_add'.mpr (sum_sdiff (subset_univ _)).symm
  have hclip := compact_axis_clip_sub h R l a (compactAxisAlphaCut (B+1) (2*C+2) C) α β tag
  dsimp only at hclip
  rw [hbase] at hclip ht
  refine (mul_le_mul_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ V _)
    (pow_nonneg (Nat.cast_nonneg _) _)).trans ?_
  rw [add_mul,two_mul,hsplit]
  apply add_le_add hs
  unfold V w α'
  rw [hclip]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) ht
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast Nat.le_succ n

set_option maxHeartbeats 4000000 in
theorem axisOne_insert_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {J : ℕ} (hJ : 0 < J) (c B : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d l v : ℕ, l ≤ d →
    68*n ≤ J*(n-2*d) → J*v ≤ n → rise ≤ v →
    let z := 16*n/J
    ∃ r k m : ℕ, z ≤ r ∧ z ≤ m ∧ k+phase = r+m ∧ d+l+(n+1-d-l) = n+1 ∧
      r+2*m = n+1-d-l+phase ∧ r+(n+1-d-l) = 2*k+phase ∧
    let ρ := witnessDegree J (d+r+v)
    StrictMono ρ ∧ (∑ i, ρ i) = d+r+v ∧
      (∀ i, 0 < ρ i ∧ d+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r) ∧
    ∀ h : K[X], IsMonicOfDegree h (n+1+gapN) →
    ∀ R : Finset (MonicDegK K d), (∀ D ∈ R, D ∉ compactAxisBadSquare K d ((Nat.clog 2 n)^2)) →
    ∀ w : K[X] → K[X] → K[X] → K[X] → ℂ,
    (∀ D ∈ R, ∀ A : MonicDegK K (l+(n+1-d-l)), ∀ M ∈ compactAxisInnerSet D.val A.val h l,
      ‖w D.val A.val M ((D.val*A.val+h) /ₘ M)‖ ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) →
    ‖compactAxisInsertedSum h R l (n+1-d-l) r ρ w - compactAxisSourceSum h R l (n+1-d-l) w‖ *
      (n:ℝ)^B ≤ (qK K:ℝ)^(n+1) := by
  obtain ⟨C,hC,h⟩ := axisOne_weight_uniform (hayesSqrtRoots_charTwo K) hJ
  let p := 2*compactAxisLiftExponent c+2*B+2
  obtain ⟨N,hN⟩ := h p
  obtain ⟨L,hL⟩ := exists_nat_gt C
  refine ⟨max N (max L (max (qK K^gapN) 3)),?_⟩
  intro n hn d l v hl hd hv hgv z
  have gs := gap_spec
  obtain ⟨h₁,h₂,hqN,h₃⟩ := show N ≤ n ∧ L ≤ n ∧ qK K^gapN≤n ∧ 3≤n by omega
  have hCn : C ≤ (n:ℝ) := hL.le.trans (Nat.cast_le.mpr h₂)
  obtain ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hpos⟩ := hN n h₁ d l v hl hd hv hgv
  obtain ⟨hmon,ht,hgap,hW⟩ := hpos
  refine ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hmon,ht,hgap,?_⟩
  intro h hh R hR w hw
  have hne := hh.ne_zero
  let ρ := witnessDegree J (d+r+v)
  have ha' : d+(l+(n+1-d-l))=n+1 := by omega
  have hW' (D : MonicDegK K d) (hD : D ∈ R) :
      compactWError ρ (sqPartK D.val) (sqfCoreK D.val) h l (n+1-d-l) r /
        ((qK K:ℝ)^(n+1-d-l)*(qK K:ℝ)^l) ≤ C/(n:ℝ)^p := by
    obtain ⟨hs,hQ,hsq,he⟩ := sqPartK_props D.property.1
    by_cases hu : IsCoprime D.val h
    · have hu' : IsCoprime (sqfCoreK D.val) h := by
        have hco : IsCoprime ((sqPartK D.val)^2*sqfCoreK D.val) h := he ▸ hu
        exact hco.of_mul_left_right
      have hd' : (sqfCoreK D.val).natDegree+2*(sqPartK D.val).natDegree = d := by
        have hdeg := congrArg natDegree he
        rw [D.property.2,(hs.pow 2).natDegree_mul hQ,natDegree_pow] at hdeg
        omega
      have hcut : (sqPartK D.val).natDegree ≤ (Nat.clog 2 n)^2 := by
        by_contra! hbad
        exact hR D hD (mem_filter.mpr ⟨mem_univ _,_,hs,hbad,_,he⟩)
      exact (hW _ _ h hs hQ hsq hu' hne hh hd' hcut).2
    · have hempty : compactShortSide D.val h l = ∅ := by
        apply eq_empty_of_forall_notMem
        intro M hM
        exact hu (compactShortSide_mem.mp hM).2.2.of_mul_left_left
      unfold compactWError
      rw [← he,hempty,sum_empty,zero_div]
      positivity
  have H : IsMonicOfDegree h (d+(l+(n+1-d-l))+gapN) := by rwa [ha']
  exact axisOne_insert_power R r c B ρ ha' H h₃ hqN C hCn hW' w hw

set_option maxHeartbeats 4000000 in
private theorem compact_axis_three_errors {N B : ℕ} {q : ℕ} (hq : 0 < q)
    (hn : 3 ≤ N) (X Y Z : ℂ)
    (hxy : ‖X-Y‖*(N:ℝ)^(B+1) ≤ 2*(q:ℝ)^(N+1))
    (hzy : ‖Z-Y‖*(N:ℝ)^(B+1) ≤ (q:ℝ)^(N+1)) :
    ‖X/(q:ℂ)^(N+1)-Z/(q:ℂ)^(N+1)‖ * (N:ℝ)^B ≤ 1 := by
  have hQ : 0 < (q:ℝ)^(N+1) := by positivity
  have he : ‖X-Z‖*(N:ℝ)^(B+1) ≤ 2*(q:ℝ)^(N+1)+(q:ℝ)^(N+1) := by
    refine (mul_le_mul_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ Y _)
      (by positivity)).trans ?_
    rw [add_mul,norm_sub_rev Y Z]
    exact add_le_add hxy hzy
  rw [← sub_div,norm_div,norm_pow,Complex.norm_natCast,div_mul_eq_mul_div,
    div_le_iff₀ hQ,one_mul]
  have hN : (3:ℝ) ≤ N := by exact_mod_cast hn
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < N by linarith)
  rw [mul_assoc,←pow_succ]
  exact he.trans (by nlinarith only [hN,hQ])

set_option maxHeartbeats 4000000 in
theorem axisOne_coupled_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {J : ℕ} (hJ : 0 < J) (C B : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d l v : ℕ,
    2*(Nat.clog 2 n)^2+l ≤ d → 68*n ≤ J*(n-2*d) → J*v ≤ n → rise ≤ v →
    let z := 16*n/J
    ∃ r k m : ℕ, z ≤ r ∧ z ≤ m ∧ k+phase = r+m ∧ d+l+(n+1-d-l) = n+1 ∧
      r+2*m = n+1-d-l+phase ∧ r+(n+1-d-l) = 2*k+phase ∧
    let ρ := witnessDegree J (d+r+v)
    StrictMono ρ ∧ (∑ i, ρ i) = d+r+v ∧
      (∀ i, 0 < ρ i ∧ d+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r) ∧
    ∀ h : K[X], IsMonicOfDegree h (n+1+gapN) →
    ∀ (α β : K[X] → ℂ) (T : K[X] → K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ),
    (∀ A : MonicDegK K (l+(n+1-d-l)), ‖α A.val‖ ≤ compactDivisorMass A.val ^ C) →
    (∀ D : MonicDegK K d, ‖β D.val‖ ≤ compactDivisorMass D.val ^ C) →
    (∀ M F, T M F ⊆ monicDivisorsK F) →
    (∀ M F, ∀ E ∈ T M F,
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C) →
    let S := (range ((Nat.clog 2 n)^2+1)).filter fun b => 2*b+l ≤ d
    let α' := compactAxisAlphaClip (n+1) (compactAxisAlphaCut (B+2) (2*C+2) C) α
    let tag := compactAxisTag T γ
    ‖compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l (n+1-d-l)
          (compactAxisCoupled h α β tag) / (qK K:ℂ)^(n+1) -
        compactSignedW ρ S d l (n+1-d-l) r α' β tag h‖ * (n:ℝ)^B ≤ 1 := by
  obtain ⟨N,hN⟩ := axisOne_insert_uniform K hJ (2*C+2) (B+1)
  let N' := axisOneSquareBudget (B+1) (2*C+2)
  refine ⟨max N (max N' (max (qK K^gapN) 3)),?_⟩
  intro n hn d l v hl hd hv hgv z
  have gs := gap_spec
  obtain ⟨h₁,h₂,hqN,h₃⟩ := show N ≤ n ∧ N' ≤ n ∧ qK K^gapN≤n ∧ 3 ≤ n by omega
  obtain ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hmon,ht,hgap,hW⟩ := hN n h₁ d l v (by omega) hd hv hgv
  refine ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hmon,ht,hgap,?_⟩
  intro h hh α β T γ hα hβ hT hγ S α' tag
  have ha' : d+(l+(n+1-d-l)) = n+1 := by omega
  have hh' : IsMonicOfDegree h (d+(l+(n+1-d-l))+gapN) := by rwa [ha']
  have hS (b) (hb : b ∈ S) : 2*b ≤ d := by
    have := (mem_filter.mp hb).2
    omega
  let R := compactAxisKept K d S
  have hR : R = univ \ compactAxisBadSquare K d ((Nat.clog 2 n)^2) :=
    compact_axis_kept_eq K hl
  have hOK (D) (hD : D ∈ R) : D ∉ compactAxisBadSquare K d ((Nat.clog 2 n)^2) :=
    (mem_sdiff.mp (hR ▸ hD)).2
  have htrim := axisOne_source_trim (a:=n+1-d-l) C (B+1) l α β T γ hh'
    h₃ ha' hqN h₂ hα hβ hT hγ
  dsimp only at htrim
  rw [← hR] at htrim
  have hrest := hW h hh R hOK (compactAxisCoupled h α' β tag) (by
    intro D _ A M hM
    exact (axisOne_coupled_bounds C l α' β T γ hh' D A
      ((compact_axis_clip_norm _ _ α A.val).1.trans (hα A)) (hβ D) hT hγ).2 M hM)
  rw [← compact_axis_inserted_eq_signed _ _ _ _ _ _ hS,ha]
  exact compact_axis_three_errors (show 0 < qK K from Fintype.card_pos)
    h₃ _ _ _ htrim hrest

end
end SuperPolyChar2.Gap

namespace SuperPolyChar2.Gap
variable [Lag]

open Polynomial Part63 Finset GoldbachF2tExp2CorrAux.Part27a1 Part32a Part34
open scoped Classical
noncomputable section
noncomputable local instance AxisOneDiagonalfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance AxisOneDiagonalfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {d b l a J r k H n : ℕ} {ρ : Fin J → ℕ} {h s Q : K[X]}

set_option maxHeartbeats 4000000 in
private theorem compact_diag_short (ρ : Fin J → ℕ) (l a r : ℕ)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h s Q : K[X]) :
    compactDiagMass ρ l a r β tag h s Q =
      ∑ M ∈ compactShortSide (s^2*Q) h l, ∑ X : MonicDegK K a, ∑ π ∈ monicIrredFinsetK K r,
        ‖compactSignedQ ρ β tag s Q h M X.val π‖^2 := by
  rw [compactDiagMass,compactShortSide,sum_filter,sum_image Subtype.val_injective.injOn]
  refine sum_congr rfl fun M _ => ?_
  by_cases hg : IsCoprime (s^2*Q) M.val ∧ IsCoprime (s^2*Q*M.val) h
  · rw [ite_eq_left hg]
  · simp [compactSignedQ,hg]

set_option maxHeartbeats 4000000 in
private theorem compact_diag_point_bound
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ)
    (hs : s.Monic) (hQ : Q.Monic)
    (hh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+gapN))
    (hk : r+a = 2*k+phase) (hρ : ∀ i, 0 < ρ i)
    (hL : s.natDegree+Q.natDegree+k+rise ≤ n)
    (hp : 1 ≤ compactWitnessDensity ρ (s^2*Q) * (n:ℝ)^(2*J))
    {M : K[X]} (hM : M ∈ compactShortSide (s^2*Q) h l) (X : MonicDegK K a)
    {π : K[X]} (hπ : π ∈ monicIrredFinsetK K r) :
    ‖compactSignedQ ρ β tag s Q h M X.val π‖^2 ≤
      (n:ℝ)^(6*J) * ‖compactAxisLiftedWeight h (compactDiagWeight β tag) (s^2*Q) M X.val‖^2 := by
  let D := s^2*Q
  let e := (compactAxisLift D h M).2
  let F := D*X.val+e
  let Z := axisDivisorCount ρ D (axisD (π*Q) F)
  let Y := compactAxisLiftedWeight h (compactDiagWeight β tag) D M X.val
  let p := compactWitnessDensity ρ D
  obtain ⟨hm,hc,_⟩ := compactShortSide_mem.mp hM
  obtain ⟨hπm,hπd,_⟩ := mem_monicIrredFinsetK.mp hπ
  have hD : IsMonicOfDegree D (2*s.natDegree+Q.natDegree) := by
    refine ⟨?_,(hs.pow 2).mul hQ⟩
    unfold D
    rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow]
  have he := (axisOne_lift_stats hD hm hc hh).2.2
  have hπ' : IsMonicOfDegree π r := ⟨hπd,hπm⟩
  have hX : IsMonicOfDegree X.val a := ⟨X.property.2,X.property.1⟩
  have hmono := real_long_degree hs hQ hπ' he hk (axisOne_raw_lower hπ' hX hk)
  have hu : ‖Z‖ ≤ (n:ℝ)^J := by
    have hd := compact_axis_divisor_mass hmono hρ
      (fun _ => (Nat.div_le_self _ _).trans hL) D
    change ‖axisDivisorCount ρ D (longConductor π s Q e (axisD π X.val))‖ ≤ _ at hd
    rw [longConductor_eq_axisD] at hd
    exact hd
  have hp' : 0 < p := pos_of_mul_pos_left (zero_lt_one.trans_le hp) (by positivity)
  have hpp : 1/p ≤ (n:ℝ)^(2*J) :=
    (div_le_iff₀ hp').mpr (by rw [mul_comm]; exact hp)
  have hc' : ‖compactSignedQ ρ β tag s Q h M X.val π‖ ≤ ‖Y‖ * (n:ℝ)^(3*J) := by
    unfold compactSignedQ
    dsimp only
    split
    · change ‖Y * (if π ∣ D*F*h then 0 else Z) / (p:ℂ)‖ ≤ _
      have hZ : ‖if π ∣ D*F*h then 0 else Z‖ ≤ (n:ℝ)^J := by
        split
        · rw [norm_zero]; positivity
        · exact hu
      rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp',
        div_eq_mul_one_div,show 3*J=J+2*J by omega,pow_add,← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hZ (norm_nonneg _)) hpp
        (by positivity) (by positivity)
    · rw [norm_zero]; positivity
  refine (pow_le_pow_left₀ (norm_nonneg _) hc' 2).trans_eq ?_
  rw [mul_pow,← pow_mul,show 3*J*2 = 6*J by omega,mul_comm]

set_option maxHeartbeats 4000000 in
private theorem compact_axis_diag_mass_sq (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ)
    (hs : s.Monic) (hQ : Q.Monic) (hdeg : (s^2*Q).natDegree=d) (hh : IsMonicOfDegree h (d+l+a+gapN))
    (hk : r+a = 2*k+phase) (hr : r+2*rise+2≤a) (hn : 4 ≤ n) (he : d+l+a = n+1)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ n ∧ 4*n ≤ qK K^ρ i) :
    compactDiagMass ρ l a r β tag h s Q ≤
      (Iq K r:ℝ) * (n:ℝ)^(6*J) *
        ∑ M ∈ compactShortSide (s^2*Q) h l, ∑ X : MonicDegK K a,
          ‖compactAxisLiftedWeight h (compactDiagWeight β tag) (s^2*Q) M X.val‖^2 := by
  have hL : s.natDegree+Q.natDegree+k+rise ≤ n := by
    rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow] at hdeg
    omega
  have hp := compact_axis_density_lower ((hs.pow 2).mul hQ).ne_zero hn ρ
    (fun i => ⟨(hρ i).1,(hρ i).2.1,(show 4*(s^2*Q).natDegree
      ≤ 4*n by omega).trans (hρ i).2.2⟩)
  have hh' : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+gapN) := by
    have hD : 2*s.natDegree+Q.natDegree=d := by
      simpa only [(hs.pow 2).natDegree_mul hQ,natDegree_pow] using hdeg
    rwa [hD]
  rw [compact_diag_short,mul_sum]
  refine sum_le_sum fun M hM => ?_
  rw [mul_sum]
  refine sum_le_sum fun X _ => ?_
  refine (sum_le_sum (s := monicIrredFinsetK K r)
    (fun π hπ => compact_diag_point_bound β tag hs hQ hh' hk (fun i => (hρ i).1)
      hL hp hM X hπ)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  rfl

set_option maxHeartbeats 4000000 in
theorem axisOne_diag_mass_bound (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ)
    (D : MonicDegK K d) (hh : IsMonicOfDegree h (d+l+a+gapN))
    (hk : r+a = 2*k+phase) (hr : r+2*rise+2≤a) (hn : 4 ≤ n) (he : d+l+a = n+1)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ n ∧ 4*n ≤ qK K^ρ i) :
    compactDiagMass ρ l a r β tag h (sqPartK D.val) (sqfCoreK D.val) ≤
      (Iq K r:ℝ) * (n:ℝ)^(6*J) *
        ∑ M ∈ compactShortSide D.val h l, ∑ X : MonicDegK K a,
          ‖compactAxisLiftedWeight h (compactDiagWeight β tag) D.val M X.val‖^2 := by
  obtain ⟨hs,hQ,_,hD⟩ := sqPartK_props D.property.1
  have hdeg : ((sqPartK D.val)^2*sqfCoreK D.val).natDegree = d := by
    rw [←hD,D.property.2]
  have hu := compact_axis_diag_mass_sq β tag hs hQ hdeg hh hk hr hn he hρ
  rw [← hD] at hu
  exact hu

set_option maxHeartbeats 4000000 in
private theorem compact_diag_div_bound {Y C Q I P T Z : ℝ}
    (hq : 0 < Q) (hi : 0 < I) (hp : 0 < P)
    (hY : 0 ≤ Y) (h : Y ≤ I*C*Z) (hle : P ≤ T) :
    Y / (Q*I*T) ≤ C*Z/(Q*P) := by
  refine (div_le_div_of_nonneg_left hY (by positivity)
    (mul_le_mul_of_nonneg_left hle (show 0 ≤ Q*I by positivity))).trans ?_
  refine (div_le_div_of_nonneg_right h (by positivity)).trans_eq ?_
  field_simp

set_option maxHeartbeats 4000000 in
theorem axisOne_diag_moment (ρ : Fin J → ℕ) (S : Finset ℕ)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X]) (c : ℕ)
    (hh : IsMonicOfDegree h (d+l+a+gapN)) (hk : r+a = 2*k+phase)
    (hr : 0 < r) (hr' : r+2*rise+2≤a) (hn : 4 ≤ n) (he : d+l+a = n+1)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ n ∧ 4*n ≤ qK K^ρ i)
    (hS : ∀ b ∈ S, 2*b+l+H ≤ d)
    (hw : ∀ D ∈ compactAxisKept K d S, ∀ A : MonicDegK K (l+a),
      ∀ M ∈ compactAxisInnerSet D.val A.val h l,
      ‖compactDiagWeight β tag D.val A.val M ((D.val*A.val+h) /ₘ M)‖ ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    (∑ i ∈ compactAxisBlocks K S l a r, compactBlockWeight K d l a r i.1 *
      compactBlockDiag ρ d β tag h i) ≤
      (n:ℝ)^(6*J) * ((n:ℝ)+1+gapN+1)^compactAxisLiftExponent c * (qK K:ℝ)^gapN / (qK K:ℝ)^H := by
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  have hq' : 1 ≤ (qK K:ℝ) := by exact_mod_cast (show 1 ≤ qK K from Fintype.card_pos)
  have hi : 0 < (Iq K r:ℝ) := by
    have hl := Iq_lower_bound (K:=K) hr
    have hx : 0 < qK K ^ r := pow_pos Fintype.card_pos _
    exact_mod_cast Nat.pos_of_ne_zero (fun h0 : Iq K r = 0 => by
      rw [h0,Nat.mul_zero,Nat.mul_zero] at hl; omega)
  have hbound (D) (hd : D ∈ compactAxisKept K d S) := compact_diag_div_bound
    (T := (qK K:ℝ)^(d-2*(sqPartK D.val).natDegree-l))
    (pow_pos hq (d+l+a)) hi (pow_pos hq H)
    (show 0 ≤ compactDiagMass ρ l a r β tag h (sqPartK D.val) (sqfCoreK D.val) by
      unfold compactDiagMass; positivity)
    (axisOne_diag_mass_bound β tag D hh hk hr' hn he hρ)
    (pow_le_pow_right₀ hq' (by have := hS _ (mem_filter.mp hd).2; omega))
  rw [compact_axis_diag_identity _ _ _ _ _ _ _ _ _ (fun b hb => by have := hS b hb; omega)]
  refine (sum_le_sum hbound).trans ?_
  rw [← sum_div,← mul_sum]
  have hl := axisOne_lift_second (compactAxisKept K d S) l a c
    (show IsMonicOfDegree h (d+(l+a)+gapN) by rwa [← Nat.add_assoc]) (compactDiagWeight β tag) hw
  rw [← Nat.add_assoc,he] at hl
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl
    (show 0 ≤ (n:ℝ)^(6*J) by positivity)) (by positivity)).trans_eq ?_
  rw [he,Nat.cast_add,Nat.cast_one,pow_add (qK K:ℝ) (n+1) gapN]
  field_simp

set_option maxHeartbeats 4000000 in
theorem axisOne_diag_power (ρ : Fin J → ℕ) (S : Finset ℕ)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X]) (c B : ℕ)
    (hJ : 0 < J) (hh : IsMonicOfDegree h (n+1+gapN)) (hk : r+a = 2*k+phase)
    (hr : 0 < r) (hr' : r+2*rise+2≤a) (hz : 16*n/J ≤ r) (he : d+l+a = n+1)
    (hn : 2^(11+J+6*J+2*compactAxisLiftExponent c+B) ≤ n) (hqN : qK K^gapN≤n)
    (hρ : ∀ i, r < 2*(J*ρ i) ∧ 2*ρ i < r)
    (hS : ∀ b ∈ S, b ≤ (Nat.clog 2 n)^2) (hg : 3*(Nat.clog 2 n)^2+l ≤ d)
    (hw : ∀ D ∈ compactAxisKept K d S, ∀ A : MonicDegK K (l+a),
      ∀ M ∈ compactAxisInnerSet D.val A.val h l,
      ‖compactDiagWeight β tag D.val A.val M ((D.val*A.val+h) /ₘ M)‖ ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    (∑ i ∈ compactAxisBlocks K S l a r, compactBlockWeight K d l a r i.1 *
      compactBlockDiag ρ d β tag h i) ≤ 1/(n:ℝ)^B := by
  let u := Nat.clog 2 n
  let E := compactAxisLiftExponent c
  have hu : 11+J+6*J+2*E+B ≤ u :=
    (Nat.le_log_of_pow_le (by decide : 1 < 2) hn).trans (Nat.log_le_clog _ _)
  have hn₁ : 2^(10+J) ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 10+J ≤ 11+J+6*J+2*E+B by omega)).trans hn
  have hn₄ : 4 ≤ n := (show 4 ≤ 2^(10+J) from
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ 10+J by omega)).trans hn₁
  have hsq : 8*u^2 ≤ r := compact_axis_square_cut hJ hn₁ le_rfl hz
  have hq : 2 ≤ qK K := Fintype.one_lt_card
  have hpow : n ≤ qK K^u := (Nat.le_pow_clog (by decide : 1 < 2) n).trans
    (Nat.pow_le_pow_left hq _)
  have hρ' (i) : 0 < ρ i ∧ ρ i ≤ n ∧ 4*n ≤ qK K^ρ i := by
    have hi := hρ i
    have h₁ : 2*(J*(2*u)) ≤ r := by
      rw [Nat.mul_left_comm J 2 u]
      have hb : J*u ≤ u^2 := by rw [sq]; exact Nat.mul_le_mul_right u (by omega)
      omega
    have h₂ := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left (h₁.trans_lt hi.1))
    refine ⟨by omega,by omega,?_⟩
    apply le_trans _ (Nat.pow_le_pow_right (show 0 < qK K by omega) h₂.le)
    rw [Nat.mul_comm 2,pow_mul]
    exact (Nat.mul_le_mul_right n hn₄).trans ((sq n).symm.le.trans (Nat.pow_le_pow_left hpow _))
  have hbound := axisOne_diag_moment ρ S β tag h c (by rwa [he]) hk hr hr' hn₄ he hρ'
    (H:=u^2) (fun b hb => by have := hS b hb; unfold u; omega) hw
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn₄
  have hq' : 0 < (qK K:ℝ) := by exact_mod_cast (show 0 < qK K by omega)
  refine hbound.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hqN' : (qK K:ℝ)^gapN≤n := by exact_mod_cast hqN
  have hg' : (gapN:ℝ)+1 ≤ n := by exact_mod_cast (gap_size hqN).1
  have hsmall : ((n:ℝ)+1+gapN+1)^E ≤ (n:ℝ)^(2*E) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have htr : n^(6*J+2*E+1+B) ≤ qK K^(u^2) := by
    refine (Nat.pow_le_pow_left hpow _).trans ?_
    rw [← pow_mul,sq]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega))
  have hr' : (n:ℝ)^(6*J+2*E+1+B) ≤ (qK K:ℝ)^(u^2) := by exact_mod_cast htr
  refine le_trans ?_ hr'
  rw [pow_add _ (6*J+2*E+1),pow_succ _ (6*J+2*E),pow_add _ (6*J)]
  gcongr

open Part36b1b

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
private theorem compact_diag_unsplit (C : ℕ) (β : K[X] → ℂ)
    (T : K[X] → K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ)
    {D A M : K[X]} (hX : D*A ≠ 0) (hY : D*A+h ≠ 0)
    (hM : M ∈ monicDivisorsK (D*A+h))
    (hβ : ‖β D‖ ≤ compactDivisorMass D ^ C)
    (hT : ∀ M F, T M F ⊆ monicDivisorsK F)
    (hγ : ∀ M F, ∀ E ∈ T M F,
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C) :
    ‖compactDiagWeight β (fun M F => ∑ E ∈ T M F, γ M E) D A M ((D*A+h) /ₘ M)‖ ≤
      (compactDivisorMass (D*A)*compactDivisorMass (D*A+h))^(2*C+2) := by
  let F := fun M : K[X] => (D*A+h) /ₘ M
  let f := fun M E : K[X] => β D * (muK (F M) : ℂ) * γ M E
  have hu : 1 ≤ compactDivisorMass A ^ C :=
    one_le_pow₀ (compactDivisorMass_one_le (right_ne_zero_of_mul hX))
  have hsum :
      compactDiagWeight β (fun M F => ∑ E ∈ T M F, γ M E) D A M ((D*A+h) /ₘ M) =
      ∑ M ∈ ({M} : Finset K[X]), ∑ E ∈ T M (F M), f M E := by
    rw [sum_singleton,compactDiagWeight,mul_sum]
  rw [hsum]
  refine compact_axis_inner_weight_le hX hY C {M} (fun M => T M (F M)) f
    (singleton_subset_iff.mpr hM) (fun M _ => hT M (F M)) ?_
  intro M _ E hE
  have hμ : ‖(muK (F M):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast abs_muK_le_one (F M)
  have hb : ‖β D‖ * ‖(muK (F M):ℂ)‖ ≤ compactDivisorMass D ^ C * compactDivisorMass A ^ C :=
    ((mul_le_of_le_one_right (norm_nonneg _) hμ).trans hβ).trans
      (le_mul_of_one_le_right (pow_nonneg (compactDivisorMass_nonneg _) _) hu)
  unfold f
  rw [norm_mul,norm_mul]
  exact mul_le_mul hb (hγ _ _ _ hE) (norm_nonneg _)
    (mul_nonneg (pow_nonneg (compactDivisorMass_nonneg _) _)
      (pow_nonneg (compactDivisorMass_nonneg _) _))

set_option maxHeartbeats 4000000 in
theorem axisOne_diag_coupled (ρ : Fin J → ℕ) (S : Finset ℕ) (β : K[X] → ℂ)
    (T : K[X] → K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ) (h : K[X]) (C B : ℕ)
    (hJ : 0 < J) (hh : IsMonicOfDegree h (n+1+gapN)) (hk : r+a = 2*k+phase)
    (hr : 0 < r) (hr' : r+2*rise+2≤a) (hz : 16*n/J ≤ r) (he : d+l+a = n+1)
    (hn : 2^(11+J+6*J+2*compactAxisLiftExponent (2*C+2)+B) ≤ n) (hqN : qK K^gapN≤n)
    (hρ : ∀ i, r < 2*(J*ρ i) ∧ 2*ρ i < r)
    (hS : ∀ b ∈ S, b ≤ (Nat.clog 2 n)^2) (hg : 3*(Nat.clog 2 n)^2+l ≤ d)
    (hβ : ∀ D : MonicDegK K d, ‖β D.val‖ ≤ compactDivisorMass D.val ^ C)
    (hT : ∀ M F, T M F ⊆ monicDivisorsK F)
    (hγ : ∀ M F, ∀ E ∈ T M F,
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C) :
    (∑ i ∈ compactAxisBlocks K S l a r, compactBlockWeight K d l a r i.1 *
      compactBlockDiag ρ d β (fun M F => ∑ E ∈ T M F, γ M E) h i) ≤ 1/(n:ℝ)^B := by
  refine axisOne_diag_power ρ S β _ h (2*C+2) B hJ hh hk hr hr' hz he hn hqN hρ hS hg ?_
  intro D _ A M hM
  have hX := D.property.1.mul A.property.1
  have hdeg : (D.val*A.val).natDegree = n+1 := by
    rw [D.property.1.natDegree_mul A.property.1,D.property.2,A.property.2,← Nat.add_assoc,he]
  have hy := axisOne_shift_degree
    (show IsMonicOfDegree (D.val*A.val) (n+1) from ⟨hdeg,hX⟩)
    (show IsMonicOfDegree h ((n+1)+gapN) from hh)
  exact compact_diag_unsplit C β T γ hX.ne_zero hy.ne_zero (mem_filter.mp hM).1 (hβ D) hT hγ

end
end SuperPolyChar2.Gap


/- Source Part64AxisOneCross -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part36b1b Part63
open scoped Classical
noncomputable section
noncomputable local instance AxisOneCrossfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J : ℕ}

set_option maxHeartbeats 4000000 in
private theorem compact_cross_pay {B p : ℕ} {n D X : ℝ}
    (hn : 0 < n) (z w : ℂ)
    (hzw : ‖z-w‖ * n^(B+1) ≤ 1)
    (hw : ‖w‖^2 ≤ 2*(n^p)^2*(D+X))
    (hd : D ≤ 1/n^(2*(B+p)+2)) :
    (‖z‖ * n^B)^2 ≤ 6/n^2 + 4*n^(2*(B+p))*X := by
  have he : ‖z-w‖^2*(n^B)^2 ≤ 1/n^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [← mul_pow,← mul_pow,mul_assoc,← pow_succ]
    exact (pow_le_pow_left₀ (by positivity) hzw 2).trans_eq (one_pow _)
  have hdiag : n^(2*(B+p))*D ≤ 1/n^2 := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity),pow_add] at hd
    rwa [mul_comm (n^(2*(B+p))),mul_assoc]
  have h₁ : ‖z‖^2 ≤ 2*‖z-w‖^2+2*‖w‖^2 := by
    have htri : ‖z‖ ≤ ‖z-w‖+‖w‖ := by
      simpa using norm_add_le (z-w) w
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith only [h₁,sq_nonneg (‖z-w‖-‖w‖)]
  have hpow : n^(2*(B+p)) = (n^B)^2*(n^p)^2 := by
    rw [Nat.mul_comm 2,pow_mul,pow_add,mul_pow]
  calc
    (‖z‖*n^B)^2 = ‖z‖^2*(n^B)^2 := mul_pow _ _ _
    _ ≤ (2*‖z-w‖^2+2*(2*(n^p)^2*(D+X)))*(n^B)^2 :=
      mul_le_mul_of_nonneg_right (h₁.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hw (by norm_num)))) (sq_nonneg _)
    _ = 2*(‖z-w‖^2*(n^B)^2)+4*(n^(2*(B+p))*D)+4*n^(2*(B+p))*X := by
      rw [hpow]
      ring
    _ ≤ 2*(1/n^2)+4*(1/n^2)+4*n^(2*(B+p))*X := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num))
        (mul_le_mul_of_nonneg_left hdiag (by norm_num))) le_rfl
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
theorem axisOne_offdiagonal_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {J : ℕ} (hJ : 0 < J) (C B : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d l v : ℕ,
    3*(Nat.clog 2 n)^2+l ≤ d → 68*n ≤ J*(n-2*d) → J*v ≤ n → rise ≤ v →
    let z := 16*n/J
    ∃ r k m : ℕ, z ≤ r ∧ z ≤ m ∧ k+phase = r+m ∧ d+l+(n+1-d-l) = n+1 ∧
      r+2*m = n+1-d-l+phase ∧ r+(n+1-d-l) = 2*k+phase ∧
    let ρ := witnessDegree J (d+r+v)
    StrictMono ρ ∧ (∑ i, ρ i) = d+r+v ∧
      (∀ i, 0 < ρ i ∧ d+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r) ∧
    ∀ h : K[X], IsMonicOfDegree h (n+1+gapN) →
    ∀ (α β : K[X] → ℂ) (T : K[X] → K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ),
    (∀ A : MonicDegK K (l+(n+1-d-l)), ‖α A.val‖ ≤ compactDivisorMass A.val ^ C) →
    (∀ D : MonicDegK K d, ‖β D.val‖ ≤ compactDivisorMass D.val ^ C) →
    (∀ M F, T M F ⊆ monicDivisorsK F) →
    (∀ M F, ∀ E ∈ T M F,
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C) →
    let S := (range ((Nat.clog 2 n)^2+1)).filter fun b => 2*b+l ≤ d
    let p := 2*compactAxisAlphaCut (B+3) (2*C+2) C
    let tag := compactAxisTag T γ
    let L := compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l (n+1-d-l)
          (compactAxisCoupled h α β tag) / (qK K:ℂ)^(n+1)
    let X := compactAxisSignedCross ρ S d l (n+1-d-l) r β tag h
    (‖L‖ * (n:ℝ)^B)^2 ≤ 6/(n:ℝ)^2 + 4*(n:ℝ)^(2*(B+p))*X ∧
      (X ≤ 1/(n:ℝ)^(2*(B+p)+2) → ‖L‖ * (n:ℝ)^B ≤ 1) := by
  let p := 2*compactAxisAlphaCut (B+3) (2*C+2) C
  let A := 2*(B+p)+2
  obtain ⟨N,hN⟩ := axisOne_coupled_uniform K hJ C (B+1)
  let N' := 2^(11+J+6*J+2*compactAxisLiftExponent (2*C+2)+A)
  refine ⟨max N (max N' (max (qK K^gapN) 4)),?_⟩
  intro n hn d l v hl hd hv hgv z
  have gs := gap_spec
  obtain ⟨h₁,h₂₃⟩ := max_le_iff.mp hn
  obtain ⟨h₂,hq4⟩ := max_le_iff.mp h₂₃
  obtain ⟨hqN,h₃⟩ := max_le_iff.mp hq4
  obtain ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hmon,ht,hgap,hW⟩ := hN n h₁ d l v
    ((Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3)) l).trans hl) hd hv hgv
  refine ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hmon,ht,hgap,?_⟩
  intro h hh α β T γ hα hβ hT hγ S p' tag L X
  let ρ := witnessDegree J (d+r+v)
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast h₃
  have hn0 : (0:ℝ) < n := (by norm_num : (0:ℝ) < 4).trans_le hn'
  have hp : 0 < r := (Nat.zero_le _).trans_lt ((hgap ⟨0,hJ⟩).2.2.2)
  have hρ (i : Fin J) : r < 2*(J*ρ i) ∧ 2*ρ i < r := by
    obtain ⟨_,H,_,H'⟩ := hgap i
    exact ⟨((Nat.le_add_left r d).trans (Nat.le_add_right _ v)).trans_lt H,H'⟩
  have hS (b) (hb : b ∈ S) : b ≤ (Nat.clog 2 n)^2 :=
    Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hb).1)
  have hlarge : 16*v ≤ m := le_trans ((Nat.le_div_iff_mul_le hJ).mpr
    (by rw [mul_assoc,mul_comm v J]; exact Nat.mul_le_mul_left 16 hv)) hm
  have hdiag := axisOne_diag_coupled ρ S β T γ h C A hJ hh hk hp
    (by have := (hgap ⟨0,hJ⟩).2.2.1; omega) hr ha h₂ hqN hρ hS hl hβ hT hγ
  let p₀ := compactAxisAlphaCut (B+3) (2*C+2) C
  let α' := compactAxisAlphaClip (n+1) p₀ α
  let Y := compactSignedW ρ S d l (n+1-d-l) r α' β tag h
  have herr : ‖L-Y‖ * (n:ℝ)^(B+1) ≤ 1 := hW h hh α β T γ hα hβ hT hγ
  have hw := compact_axis_block_cauchy_split ρ S d l (n+1-d-l) r α' β tag h
    (fun _ hb => (mem_filter.mp hb).2) hp (pow_nonneg hn0.le p)
    (fun j _ => ((compact_axis_clip_norm (n+1) p₀ α j).2).trans (by
      have hpow : (↑(n+1:ℕ):ℝ)≤(n:ℝ)^2 := by push_cast; nlinarith
      change (↑(n+1:ℕ):ℝ)^p₀ ≤ (n:ℝ)^(2*p₀)
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hpow _))
  have H : (‖L‖ * (n:ℝ)^B)^2 ≤ 6/(n:ℝ)^2 + 4*(n:ℝ)^(2*(B+p))*X :=
    compact_cross_pay (B:=B) (p:=p) (X:=X) (D:=∑ i ∈ compactAxisBlocks K S l (n+1-d-l) r,
      compactBlockWeight K d l (n+1-d-l) r i.1 * compactBlockDiag ρ d β tag h i) hn0 L Y herr hw hdiag
  exact ⟨H,compact_axis_signed_cross_sufficient (B:=B) (p:=p) (X:=X) hn' L H⟩

end
end SuperPolyChar2.Gap
