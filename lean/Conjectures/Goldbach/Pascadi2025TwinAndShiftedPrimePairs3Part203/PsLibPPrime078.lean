import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPPrime073
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPPrime077

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Prime078
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of PrimeLongCells, PrimeCellDispatch, PrimeBoundary, PrimeShellMask, PrimeAssembly.
section SourcePrimeLongCells

namespace Pascal.Prime

open Finset Filter ArithmeticFunction Real
open Goldbach.Dyadic2k.HighModulus WnqmGoldbach19.Boxes
open SingleSmoothHighModulus.Task3Boundary (L tau)
open scoped Classical

noncomputable section

theorem meshAtom_roughInterval {H T P j W : ℕ} (hH : 1 < H) (b : Slot j → Fin (depth H))
    (k : Slot j → Fin (r3Count H W)) (i : Slot j) (hi : smoothSlot i) :
    ∃ l u : ℕ, ∃ A : Arith, Monotone A ∧ A 0 = 0 ∧ u ≤ H+1 ∧
      (∀ n, A n ≤ 1+Real.log n) ∧ (Ico l u ⊆ r3Fiber H W (k i).val) ∧
      hbMeshAtom (T := T) (P := P) W b k i = roughInterval P l u A := by
  obtain ⟨l,u,A,hm,hA,hu,hh,hsub,he⟩ := meshAtom_smooth (T := T) (P := P) hH b k i hi
  refine ⟨l,u,A,hm,hA,hu,hh,hsub,?_⟩
  ext n
  rw [he, sift_smooth_indicator]
  change _ = if n ∈ Ico l u then _ else 0
  simp only [mul_comm (A n)]

theorem roughInterval_unit (P : ℕ) : roughInterval P 1 2 (zeta : Arith) = 1 := by
  ext n
  have he : n ∈ Ico 1 2 ↔ n = 1 := by simp only [mem_Ico]; omega
  by_cases hn : n = 1
  · subst n
    simp [roughInterval,SingleSmoothHighModulus.Task3.Bonferroni.indicator]
  · have hI : n ∉ Ico 1 2 := fun h => hn (he.mp h)
    simp [roughInterval,hn]

theorem smooth_unit_profile :
    Monotone (zeta : Arith) ∧ (zeta : Arith) 0 = 0 ∧
      (∀ n, (zeta : Arith) n ≤ 1+Real.log n) := by
  refine ⟨?_,ArithmeticFunction.map_zero,?_⟩
  · intro u v huv
    by_cases hu : u = 0
    · by_cases hv : v = 0 <;> simp [hu,hv,zeta_apply]
    · have hv : v ≠ 0 := ((Nat.pos_of_ne_zero hu).trans_le huv).ne'
      simp [zeta_apply_ne hu,zeta_apply_ne hv]
  · intro n
    by_cases hn : n=0
    · simp [hn]
    · have he : (zeta:Arith) n=1 := by simp [zeta_apply_ne hn]
      rw [he]
      linarith [Real.log_natCast_nonneg n]

theorem long_cell_single_support {H T P j W l u : ℕ} (hH : 1 < H) (b : Slot j → Fin (depth H))
    (k : Slot j → Fin (r3Count H W)) (hk : meshInterior H W l u k) (i : Slot j)
    {m v : ℕ} (hm : meshGroup (T := T) (P := P) b k ({i} : Finset (Slot j))ᶜ m ≠ 0)
    (hv : v ∈ r3Fiber H W (k i).val) : m*v ∈ Ioc l u := by
  obtain ⟨f,hf,hm⟩ := meshGroup_factorization b k ({i} : Finset (Slot j))ᶜ hm
  let g := Function.update f i v
  have hgi (j : Slot _) : g j ∈ r3Fiber H W (k j).val := by
    by_cases hj : j = i
    · simpa [g,hj] using hv
    · simpa [g,Function.update_of_ne hj] using (hm j (by simp [hj])).1
  have hprod : (∏ j, g j) = m*v := by
    have he := prod_mul_prod_compl ({i} : Finset (Slot _)) g
    rw [prod_singleton,show g i = v by simp [g]] at he
    have hu : ∏ j ∈ ({i} : Finset (Slot _))ᶜ, g j = m := by
      rw [← hf]
      refine prod_congr rfl fun j hj => ?_
      simp [g,Function.update_of_ne (show j ≠ i by simpa using hj)]
    rw [hu,mul_comm] at he
    exact he.symm
  rw [← hprod]
  exact meshInterior_product hH hk hgi

theorem long_cell_two_support {H T P j W l u : ℕ} (hH : 1 < H) (b : Slot j → Fin (depth H))
    (k : Slot j → Fin (r3Count H W)) (hk : meshInterior H W l u k) (i j' : Slot j)
    (hij : i ≠ j') {m v w : ℕ}
    (hm : meshGroup (T := T) (P := P) b k ({i,j'} : Finset (Slot j))ᶜ m ≠ 0)
    (hv : v ∈ r3Fiber H W (k i).val) (hw : w ∈ r3Fiber H W (k j').val) :
    m*v*w ∈ Ioc l u := by
  obtain ⟨f,hf,hm⟩ := meshGroup_factorization b k ({i,j'} : Finset (Slot j))ᶜ hm
  let g := Function.update (Function.update f i v) j' w
  have hi : g i = v := by simp [g,Function.update_of_ne hij]
  have hj : g j' = w := by simp [g]
  have hgi (z : Slot _) : g z ∈ r3Fiber H W (k z).val := by
    by_cases h₁ : z = i
    · subst z; rwa [hi]
    by_cases h₂ : z = j'
    · subst z; rwa [hj]
    simpa [g,Function.update_of_ne h₁,Function.update_of_ne h₂] using
      (hm z (by simp [h₁,h₂])).1
  have hprod : (∏ z, g z) = m*v*w := by
    have he := prod_mul_prod_compl ({i,j'} : Finset (Slot _)) g
    rw [prod_insert (by simpa using hij : i ∉ ({j'} : Finset (Slot _))),prod_singleton,hi,hj] at he
    have hu : ∏ z ∈ ({i,j'} : Finset (Slot _))ᶜ, g z = m := by
      rw [← hf]
      refine prod_congr rfl fun z hz => ?_
      obtain ⟨h₁,h₂⟩ : z ≠ i ∧ z ≠ j' := by simpa using hz
      simp [g,Function.update_of_ne h₁,Function.update_of_ne h₂]
    rw [hu] at he
    exact he.symm.trans (by ring)
  rw [← hprod]
  exact meshInterior_product hH hk hgi

set_option maxHeartbeats 500000 in
theorem eventually_long_cells (a A W : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (l u : ℕ), a ≤ l → u ≤ H →
    ∀ (j : ℕ) (_ : 1 ≤ j) (_ : j ≤ 3) (b : Slot j → Fin (depth H))
      (k : Slot j → Fin (r3Count H W)) (s : Finset (Slot j)),
      meshInterior H W l u k → s.Nonempty → s.card ≤ 2 →
      (∀ i ∈ s, smoothSlot i) → (hbLength b sᶜ:ℝ) < (H:ℝ)^(6/100:ℝ) →
      ∀ Q lam, 0 < Q → Q ≤ (H:ℝ)^(5/8:ℝ) → TriplyFactorable Q lam →
        |∑ q ∈ sourceModuli a Q, lam q *
          centeredOn a q (Ioc l u)
            (hbMeshBox (T := Nat.nthRoot 3 H) (P := primeRoughProduct H) W b k)| ≤
          (H:ℝ)/Real.log H^A := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [eventually_long_saving a A, eventually_gt_atTop 1, hlog.eventually_ge_atTop 1,
    ht.eventually ((tendsto_rpow_atTop (show (0:ℝ) < 94/100 by norm_num)).eventually_ge_atTop 64)]
    with H hsave hH hL h64
  intro l u ha hu j hj hj' b k s hk hs hs' hsm hlen Q lam hQ hQ' hlam
  let T := Nat.nthRoot 3 H
  let P := primeRoughProduct H
  let B := meshGroup (T := T) (P := P) b k sᶜ
  have hc : sᶜ.card ≤ 6 := by
    have h := card_le_univ sᶜ
    rw [slot_card hj] at h
    omega
  have hlog1 : 1 ≤ Real.log H := hL
  have hL' : 0 ≤ L H := by unfold L; linarith
  have hH₀ : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hpow : 64*(H:ℝ)^(6/100:ℝ) ≤ H := by
    refine (mul_le_mul_of_nonneg_right h64 (Real.rpow_nonneg hH₀.le _)).trans_eq ?_
    rw [← Real.rpow_add hH₀,show (94/100+6/100:ℝ)=1 by norm_num,Real.rpow_one]
  have hBS (t : ℕ) (ht : B t ≠ 0) : t ∈ Ioc 0 H := by
    have hb := (meshGroup_support hH b k sᶜ ht).2.2.2
    have hp : (2:ℕ)^sᶜ.card ≤ 64 := (Nat.pow_le_pow_right (by decide) hc).trans (by decide)
    refine mem_Ioc.mpr ⟨Nat.pos_of_ne_zero (fun h => ht (h ▸ ArithmeticFunction.map_zero)),?_⟩
    exact_mod_cast (show (t:ℝ) ≤ H from
      (by exact_mod_cast hb.trans (Nat.mul_le_mul_right _ hp) : (t:ℝ) ≤ 64*(hbLength b sᶜ:ℝ)).trans
        ((mul_le_mul_of_nonneg_left hlen.le (by norm_num)).trans hpow))
  have hB (t : ℕ) (ht : 0 < t) (ht' : t ≤ H) : |B t| ≤ L H^6*tau t^6 := by
    have he := meshGroup_size (T:=T) (P:=P) ht ht' hlog1 b k sᶜ hc
    rw [mul_pow] at he
    refine he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) ?_ 6) ?_)
    · unfold L; linarith
    · positivity
  have hM : (∑ t ∈ Ioc 0 H, |B t|) ≤ 1*(H:ℝ)^(6/100:ℝ)*L H^6 := by
    rw [one_mul]
    apply (meshGroup_l1 (T:=T) (P:=P) le_rfl hlog1 b k sᶜ).trans
    have hp : Real.log H^sᶜ.card ≤ L H^6 :=
      (pow_le_pow_right₀ hlog1 hc).trans (pow_le_pow_left₀ (by linarith) (by unfold L; linarith) _)
    exact mul_le_mul hlen.le hp (pow_nonneg (by linarith) _) (Real.rpow_nonneg hH₀.le _)
  have hsplit := meshBox_split (T:=T) (P:=P) b k s
  have hsc : 1 ≤ s.card := card_pos.mpr hs
  rcases (show s.card = 1 ∨ s.card = 2 by omega) with hsingle | htwo
  · obtain ⟨i,hi⟩ := card_eq_one.mp hsingle
    subst s
    obtain ⟨l₁,u₁,F,hF,hF0,hU,hF',hsub,hEq⟩ := meshAtom_roughInterval (T:=T) (P:=P) hH b k i
      (hsm i (mem_singleton_self _))
    have hbox : hbMeshBox (T:=T) (P:=P) W b k =
        B * (roughInterval P l₁ u₁ F * roughInterval P 1 2 zeta) := by
      rw [roughInterval_unit,mul_one,hsplit, mul_comm B,← hEq,meshGroup,prod_singleton]
    rw [hbox]
    refine hsave l u l₁ u₁ 1 2 1 Q lam B F zeta ha hu hQ hQ' hlam hBS hB hM le_rfl
      hF smooth_unit_profile.1 hF0 smooth_unit_profile.2.1 hF' smooth_unit_profile.2.2 hU (by omega) ?_
    intro m v w hm hv hw _ _
    have he : w = 1 := by have := mem_Ico.mp hw; omega
    rw [he,mul_one]
    exact long_cell_single_support hH b k hk i hm (hsub hv)
  · obtain ⟨i,i',hii',hi⟩ := card_eq_two.mp htwo
    subst s
    obtain ⟨l₁,u₁,F,hF,hF0,hU,hF',hsub,hEq⟩ := meshAtom_roughInterval (T:=T) (P:=P) hH b k i
      (hsm i (by simp))
    obtain ⟨l₂,u₂,G,hG,hG0,hU',hG',hsub',hEq'⟩ := meshAtom_roughInterval (T:=T) (P:=P) hH b k i'
      (hsm i' (by simp))
    have hbox : hbMeshBox (T:=T) (P:=P) W b k =
        B * (roughInterval P l₁ u₁ F * roughInterval P l₂ u₂ G) := by
      rw [hsplit,mul_comm B,← hEq,← hEq',meshGroup,prod_insert (by simpa using hii'),prod_singleton]
    rw [hbox]
    refine hsave l u l₁ u₁ l₂ u₂ 1 Q lam B F G ha hu hQ hQ' hlam hBS hB hM le_rfl
      hF hG hF0 hG0 hF' hG' hU hU' ?_
    intro m v w hm hv hw _ _
    exact long_cell_two_support hH b k hk i i' hii' hm (hsub hv) (hsub' hw)

end

end Pascal.Prime

end SourcePrimeLongCells

section SourcePrimeCellDispatch

namespace Pascal.Prime

open Finset Filter ArithmeticFunction Real
open Goldbach.Dyadic2k.HighModulus WnqmGoldbach19.Boxes
open scoped Classical

noncomputable section

set_option maxHeartbeats 500000 in
theorem eventually_all_cells (hGRH : Goldbach.GRH) (hII : TypeII)
    (a A W : ℕ) (ha : 1 ≤ a) (hW : 1 ≤ W) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/10000) :
    ∀ᶠ H : ℕ in atTop, ∀ (l u : ℕ), a ≤ l → H/2 ≤ l → u ≤ H →
    ∀ (j : ℕ) (_ : 1 ≤ j) (_ : j ≤ 3) (b : Slot j → Fin (depth H))
      (k : Slot j → Fin (r3Count H W)),
      meshInterior H W l u k → ∀ Q lam, 0 < Q → Q ≤ (H:ℝ)^(5/8-η) → TriplyFactorable Q lam →
        |∑ q ∈ sourceModuli a Q, lam q *
          centeredOn a q (Ioc l u)
            (hbMeshBox (T := Nat.nthRoot 3 H) (P := primeRoughProduct H) W b k)| ≤
          (H:ℝ)/Real.log H^A := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_bilinear_cells hGRH hII a A W ha hW hη hη',
    eventually_long_cells a A W, eventually_gt_atTop 1,
    ht.eventually ((tendsto_rpow_atTop (show (0:ℝ) < 1/1000 by norm_num)).eventually_ge_atTop 128)]
    with H hshort hlong hH h128
  intro l u hal hlu hu j hj hj' b k hk Q lam hQ hQ' hlam
  let T := Nat.nthRoot 3 H
  let P := primeRoughProduct H
  by_cases hz : ∀ n ∈ Ioc l u, hbMeshBox (T:=T) (P:=P) W b k n = 0
  · have he (q : ℕ) : centeredOn a q (Ioc l u) (hbMeshBox (T:=T) (P:=P) W b k) = 0 :=
      sum_eq_zero fun n hn => by rw [hz n hn,zero_mul]
    simp only [he,mul_zero,sum_const_zero,abs_zero]
    positivity
  push Not at hz
  obtain ⟨n,hn,hne⟩ := hz
  have hx : meshGroup (T:=T) (P:=P) b k univ n ≠ 0 := hne
  have hs := meshGroup_support hH b k univ hx
  have hhi : hbLength b univ ≤ H := hs.2.2.1.trans ((mem_Ioc.mp hn).2.trans hu)
  have hnt : H ≤ 2*n := by have := hlu.trans_lt (mem_Ioc.mp hn).1; omega
  have h64 : (2:ℕ)^(univ : Finset (Slot j)).card ≤ 64 := by
    rw [card_univ,slot_card hj]
    exact (Nat.pow_le_pow_right (by decide) (by omega : 2*j ≤ 6)).trans (by decide)
  have hbig : (H:ℝ) ≤ 128*(hbLength b univ:ℝ) := by
    exact_mod_cast hnt.trans ((Nat.mul_le_mul_left 2
      (hs.2.2.2.trans (Nat.mul_le_mul_right _ h64))).trans_eq (by ring))
  have hH₀ : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hlo : (H:ℝ)^(999/1000:ℝ) ≤ hbLength b univ := by
    rw [show (999/1000:ℝ)=1-1/1000 by norm_num,Real.rpow_sub hH₀,Real.rpow_one,
      div_le_iff₀ (by positivity)]
    exact hbig.trans ((mul_le_mul_of_nonneg_right h128
      (Nat.cast_nonneg (α:=ℝ) (hbLength b univ))).trans_eq (mul_comm _ _))
  obtain ⟨f,_,hf⟩ := meshGroup_factorization b k univ hx
  have hcut (i : Fin j) : 2^(b (.inr (.inl i))).val ≤ T := by
    let z : Slot j := .inr (.inl i)
    have hh := band_mem (hf z (mem_univ z)).2
    have hne' : sift P (WnqmGoldbach19.HeathBrown.truncatedMoebius T) (f z) ≠ 0 := hh.2.2
    by_cases h : f z ≤ T
    · exact hh.1.trans h
    · exact (hne' (by simp [WnqmGoldbach19.HeathBrown.truncatedMoebius_apply,h])).elim
  rcases classify_dyadic_lengths hH hj hj' b hlo hhi hcut with hb|hc
  · obtain ⟨s,hs₁,hs₂,hs₃⟩ := hb
    exact hshort l u hlu hu j hj hj' b k s hk hs₁ hs₂ hs₃ Q lam hQ' hlam
  · obtain ⟨s,hs₁,hs₂,hs₃,hs₄⟩ := hc
    have hQ'' : Q ≤ (H:ℝ)^(5/8:ℝ) := hQ'.trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hH.le) (by linarith))
    exact hlong l u hal hu j hj hj' b k s hk hs₁ hs₂ hs₃ hs₄ Q lam hQ hQ'' hlam

end

end Pascal.Prime

end SourcePrimeCellDispatch

section SourcePrimeBoundary

namespace Pascal.Prime

open Finset Filter ArithmeticFunction Real
open Goldbach.Dyadic2k.HighModulus WnqmGoldbach19.Boxes
open SingleSmoothHighModulus.Task3Boundary (L tau loss)
open scoped Classical

noncomputable section

def weightedOn (a : ℕ) (R V : Finset ℕ) (lam : ℕ → ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ n ∈ V, f n * weightedKernel a R lam n

theorem weightedCentered_eq (a : ℕ) (R V : Finset ℕ) (lam : ℕ → ℝ) (F : Arith) :
    (∑ q ∈ R, lam q * centeredOn a q V F) = weightedOn a R V lam F := by
  simp only [weightedOn,centeredOn,mul_sum,weightedKernel]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem sourceModuli_subset {a H : ℕ} {Q : ℝ} (hQ : Q ≤ H) :
    sourceModuli a Q ⊆ Icc 1 H := fun _ hq =>
  mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hq).1).1,
    (mem_Icc.mp (mem_filter.mp hq).1).2.trans (Nat.floor_le_of_le hQ)⟩

def sparseExponent (A : ℕ) : ℕ := A+6+loss 6 0+1

private theorem sparse_budget_algebra (x H : ℝ) (A E : ℕ) (hx : x ≠ 0) :
    3*(2*x^6)*(H/x^(A+6+E+1))*(2*x)^E =
      (6*(2:ℝ)^E/x)*(H/x^A) := by
  rw [mul_pow]
  simp only [pow_add,pow_one]
  field_simp
  ring

set_option maxRecDepth 5000 in
set_option maxHeartbeats 600000 in
theorem eventually_sparse (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (a : ℕ) (V R : Finset ℕ) (lam f : ℕ → ℝ),
      V ⊆ Ioc a H → R ⊆ Icc 1 H → (∀ q ∈ R, |lam q| ≤ 1) →
      ((V.card:ℝ) ≤ (H:ℝ)/Real.log H^(2*sparseExponent A)) →
      (∀ n ∈ V, |f n| ≤ 2*Real.log H^6*tau n^6) →
      |weightedOn a R V lam f| ≤ (H:ℝ)/Real.log H^A := by
  let E := loss 6 0
  let K := sparseExponent A
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [eventually_ge_atTop 1,hlog.eventually_ge_atTop 1,
    hlog.eventually_ge_atTop (6*(2:ℝ)^E)] with H hH hL hsize
  intro a V R lam f hV hR hlam hc hf
  have hL₁ : 1 ≤ Real.log H := hL
  have hL₀ : 0 < Real.log H := by linarith
  have hs : Real.sqrt ((V.card:ℝ)*H) ≤ H/Real.log H^K := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    refine (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans_eq ?_
    rw [show (2:ℕ)*sparseExponent A = K*2 by exact Nat.mul_comm _ _,pow_mul,div_pow]
    ring
  have hL' : L H^E ≤ (2*Real.log H)^E := by
    exact pow_le_pow_left₀ (by unfold L; positivity) (by unfold L; linarith) _
  unfold weightedOn
  refine (abs_sum_le_sum_abs _ _).trans ((weightedKernel_sparse hH hV hR
    (show 0 ≤ 2*Real.log H^6 by positivity) hlam hf).trans ?_)
  calc
    _ ≤ 3*(2*Real.log H^6)*(H/Real.log H^K)*(2*Real.log H)^E := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity)) hL'
        (pow_nonneg (zero_le_one.trans (SingleSmoothHighModulus.Task3Boundary.one_le_L H hH)) _)
        (by positivity)
    _ = (6*(2:ℝ)^E/Real.log H)*(H/Real.log H^A) := by
      exact sparse_budget_algebra _ _ A E hL₀.ne'
    _ ≤ _ := by
      have hsize' : 6*(2:ℝ)^E ≤ Real.log H := hsize
      exact mul_le_of_le_one_left (by positivity) ((div_le_one hL₀).mpr hsize')

set_option maxHeartbeats 650000 in
theorem mesh_boundary_error {a H T P j W l u : ℕ} {R : Finset ℕ} {lam : ℕ → ℝ}
    (hH : 1 < H) (hL : 1 ≤ Real.log H) (ha : a ≤ l) (hu : u ≤ H)
    (hj : 1 ≤ j) (hj' : j ≤ 3) (b : Slot j → Fin (depth H)) (A : ℕ)
    (hbound : ∀ (V : Finset ℕ) (f : ℕ → ℝ), V ⊆ Ioc a H →
      (V.card:ℝ) ≤ (H:ℝ)/Real.log H^(2*sparseExponent A) →
      (∀ n ∈ V, |f n| ≤ 2*Real.log H^6*tau n^6) →
      |weightedOn a R V lam f| ≤ (H:ℝ)/Real.log H^A)
    (hc : ((meshBoundary H W (2*j) l u).card:ℝ) ≤ (H:ℝ)/Real.log H^(2*sparseExponent A)) :
    |(∑ q ∈ R, lam q * centeredOn a q (Ioc l u) (hbBox H T P j b)) -
      ∑ k ∈ (univ : Finset (Slot j → Fin (r3Count H W))).filter (meshInterior H W l u),
        ∑ q ∈ R, lam q * centeredOn a q (Ioc l u) (hbMeshBox (T:=T) (P:=P) W b k)| ≤
      (H:ℝ)/Real.log H^A := by
  let V := Ioc l u
  let B := meshBoundary H W (2*j) l u
  let S := (univ : Finset (Slot j → Fin (r3Count H W))).filter (meshInterior H W l u)
  let f (n : ℕ) := hbBox H T P j b n - ∑ k ∈ S, hbMeshBox (T:=T) (P:=P) W b k n
  have hsub : B ⊆ V := filter_subset _ _
  have hzero (n : ℕ) (hn : n ∈ V) (hn' : n ∉ B) : f n = 0 := by
    dsimp [f]
    apply sub_eq_zero.mpr
    rw [show B = meshBoundary H W (Fintype.card (Slot j)) l u by simp [B,slot_card hj]] at hn'
    exact (hbMeshBox_cover (T:=T) (P:=P) hH ((mem_Ioc.mp hn).2.trans hu) hn hn' b).symm
  have he : (∑ q ∈ R, lam q * centeredOn a q V (hbBox H T P j b)) -
      ∑ k ∈ S, ∑ q ∈ R, lam q * centeredOn a q V (hbMeshBox (T:=T) (P:=P) W b k) =
      weightedOn a R B lam f := by
    simp only [weightedCentered_eq,weightedOn]
    rw [sum_comm]
    simp only [← sum_mul,← sum_sub_distrib,← sub_mul]
    change (∑ n ∈ V, f n * weightedKernel a R lam n) = _
    exact (sum_subset hsub (fun n hn hn' => by rw [hzero n hn hn',zero_mul])).symm
  rw [he]
  refine hbound B f (fun n hn => mem_Ioc.mpr
    ⟨ha.trans_lt (mem_Ioc.mp (hsub hn)).1,(mem_Ioc.mp (hsub hn)).2.trans hu⟩) hc ?_
  intro n hn
  have hnH := (mem_Ioc.mp (hsub hn)).2.trans hu
  have hn₀ := (Nat.zero_le l).trans_lt (mem_Ioc.mp (hsub hn)).1
  have ht : 1 ≤ tau n := by
    unfold tau
    exact_mod_cast card_pos.mpr ⟨n,Nat.mem_divisors_self n hn₀.ne'⟩
  have h6 : Real.log H^(2*j)*tau n^(2*j) ≤ Real.log H^6*tau n^6 :=
    mul_le_mul (pow_le_pow_right₀ hL (by omega)) (pow_le_pow_right₀ ht (by omega))
      (by positivity) (by positivity)
  exact (abs_sub _ _).trans ((add_le_add ((hbBox_envelope hnH hL hj b).trans h6)
    ((hbMeshBox_envelope (T:=T) (P:=P) hnH hL hj b S).trans h6)).trans_eq (by ring))

end

end Pascal.Prime

end SourcePrimeBoundary

section SourcePrimeShellMask

namespace Pascal.Prime

open Finset Filter ArithmeticFunction Real
open Goldbach.Dyadic2k.HighModulus WnqmGoldbach19.Boxes
open SingleSmoothHighModulus.Task3Boundary (tau)
open scoped Classical

noncomputable section

theorem depth_le_log_sq {H : ℕ} (hL : 3 ≤ Real.log H) : (depth H:ℝ) ≤ Real.log H^2 := by
  have hH : H ≠ 0 := by intro h; subst H; norm_num at hL
  have hp : (2:ℝ)^Nat.log 2 H ≤ H := by exact_mod_cast Nat.pow_log_le_self 2 hH
  have ht := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at ht
  have h₂ : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hN : (Nat.log 2 H:ℝ) ≤ 2*Real.log H := by
    nlinarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 H))]
  change ((Nat.log 2 H+1:ℕ):ℝ) ≤ _
  push_cast
  nlinarith [mul_nonneg (show 0 ≤ Real.log H-3 by linarith)
    (show 0 ≤ Real.log H by linarith)]

theorem eventually_meshBoundary_small (A : ℕ) :
    let W := 2*sparseExponent A+1+2
    ∀ᶠ H : ℕ in atTop, ∀ (d l u : ℕ), d ≤ 8 → l ≤ u → u ≤ H →
      ((meshBoundary H W d l u).card:ℝ) ≤ (H:ℝ)/Real.log H^(2*sparseExponent A) := by
  let K := 2*sparseExponent A
  let P := K+1
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [r3_grid_width P,hlog.eventually_ge_atTop 4,
    ht.eventually (abl_eventually_logPower_mul_le_rpow P (C:=1) (η:=1) (by norm_num) (by norm_num))]
    with H hw hL ht
  intro d l u hd hlu hu
  have hp : 0 < Real.log H := by change 4 ≤ Real.log H at hL; linarith
  have hL' : 4 ≤ Real.log H := hL
  have hW' : meshWidth H (P+2) d ≤ 1+(Real.log H^P)⁻¹ :=
    (meshWidth_mono H (P+2) hd).trans hw.2
  have hcard := meshBoundary_card (inv_nonneg.mpr (pow_nonneg hp.le _)) hW' hu hlu
  have h₁ : 1 ≤ (H:ℝ)/Real.log H^P := by
    apply (le_div_iff₀ (pow_pos hp _)).mpr
    simpa using ht
  have h₂ : 4*((H:ℝ)/Real.log H^P) ≤ H/Real.log H^K := by
    rw [show P = K+1 by rfl,pow_succ,← div_div]
    have h₃ : 4/Real.log H ≤ 1 := (div_le_one hp).mpr hL'
    calc
      _ = (H/Real.log H^K)*(4/Real.log H) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h₃
  refine hcard.trans ((calc
    2*(Real.log H^P)⁻¹*(H:ℝ)+2 = 2*((H:ℝ)/Real.log H^P)+2 := by rw [div_eq_mul_inv]; ring
    _ ≤ 4*((H:ℝ)/Real.log H^P) := by linarith only [h₁]).trans h₂)

def deletedPrimePowers (H l u : ℕ) : Finset ℕ :=
  (Ioc l u).filter fun n => ¬ n.Coprime (primeRoughProduct H) ∧ vonMangoldt n ≠ 0

theorem deletedPrimePowers_card {H l u : ℕ} (hu : u ≤ H) :
    (deletedPrimePowers H l u).card ≤ ablRoughPrimeBound H * Nat.log 2 H := by
  let S := Icc 1 (ablRoughPrimeBound H) ×ˢ Icc 1 (Nat.log 2 H)
  let f : ℕ × ℕ → ℕ := fun p => p.1^p.2
  have hsub : deletedPrimePowers H l u ⊆ S.image f := by
    intro n hn
    obtain ⟨hI,hNc,hN⟩ := mem_filter.mp hn
    obtain ⟨k,hk,hk',p,hp,he,hp'⟩ :=
      (isPrimePow_nat_iff_bounded_log n).mp (vonMangoldt_ne_zero_iff.mp hN)
    have hpW : p ≤ ablRoughPrimeBound H := by
      by_contra h
      apply hNc
      rw [he,Nat.coprime_pow_left_iff hk']
      apply (hp'.coprime_iff_not_dvd).mpr
      intro hdiv
      have hpM := coprime_factorial_primes p (ablRoughPrimeBound H)
      have hc : p.Coprime (primeRoughProduct H) := by
        apply hpM.mpr
        intro q hq hqp hqw
        have hqp' := (Nat.dvd_prime hp').mp hqp
        rcases hqp' with hq₁ | heq
        · exact hq.ne_one hq₁
        · exact h (heq ▸ (Nat.mem_primesLE.mp hqw).1)
      exact ((hp'.coprime_iff_not_dvd).mp hc) hdiv
    apply mem_image.mpr
    exact ⟨(p,k),mem_product.mpr ⟨mem_Icc.mpr ⟨hp'.pos,hpW⟩,
      mem_Icc.mpr ⟨hk',hk.trans (Nat.log_mono_right ((mem_Ioc.mp hI).2.trans hu))⟩⟩,he.symm⟩
  exact (card_le_card hsub).trans ((card_image_le).trans_eq (by simp [S]))

set_option maxHeartbeats 600000 in
theorem eventually_mask_saving (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (a l u : ℕ) (Q : ℝ) (lam : ℕ → ℝ),
      a ≤ l → u ≤ H → Q ≤ H → TriplyFactorable Q lam →
      |(∑ q ∈ sourceModuli a Q, lam q * centeredOn a q (Ioc l u) vonMangoldt) -
       (∑ q ∈ sourceModuli a Q, lam q * centeredOn a q (Ioc l u)
         (sift (primeRoughProduct H) vonMangoldt))| ≤ (H:ℝ)/Real.log H^A := by
  let J := 2*sparseExponent A
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [eventually_sparse A, hlog.eventually_ge_atTop 3, hlog.eventually_ge_atTop (Real.exp 2),
    ht.eventually (abl_eventually_logPower_mul_le_rpow (J+2) (C:=1) (η:=3/4)
      (by norm_num) (by norm_num))] with H hs hL hlog₂ hpow
  intro a l u Q lam ha hu hQ hlam
  let R := sourceModuli a Q
  let D := deletedPrimePowers H l u
  let f : ℕ → ℝ := fun n => vonMangoldt n - sift (primeRoughProduct H) vonMangoldt n
  have hL' : 3 ≤ Real.log H := hL
  have hL₁ : 1 ≤ Real.log H := by linarith
  have hL₀ : 0 < Real.log H := by linarith
  have hH₀ : 0 < (H:ℝ) := by
    by_contra h
    have h' : (H:ℝ) = 0 := le_antisymm (le_of_not_gt h) (Nat.cast_nonneg _)
    rw [h',Real.log_zero] at hL'
    linarith
  have hw : (ablRoughPrimeBound H:ℝ) ≤ (H:ℝ)^(1/4:ℝ) := by
    refine (Nat.floor_le (Real.exp_nonneg _)).trans ?_
    rw [Real.rpow_def_of_pos hH₀]
    apply Real.exp_le_exp.mpr
    have hb : (2:ℝ) ≤ Real.log (Real.log H) := by
      have hl := Real.log_le_log (Real.exp_pos 2) hlog₂
      rwa [Real.log_exp] at hl
    apply (div_le_iff₀ (by positivity : 0 < Real.log (Real.log H)^2)).mpr
    have hsquare : (4:ℝ) ≤ Real.log (Real.log H)^2 := by
      exact (by norm_num : (4:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ (by norm_num) hb 2)
    have he := mul_le_mul_of_nonneg_left hsquare (show 0 ≤ Real.log H*(1/4:ℝ) by positivity)
    nlinarith only [he]
  have hD : (D.card:ℝ) ≤ H/Real.log H^J := by
    calc
      _ ≤ (ablRoughPrimeBound H:ℝ)*(Nat.log 2 H:ℝ) := by exact_mod_cast deletedPrimePowers_card hu
      _ ≤ (H:ℝ)^(1/4:ℝ)*Real.log H^2 := by
        apply mul_le_mul hw _ (Nat.cast_nonneg _) (Real.rpow_nonneg hH₀.le _)
        exact (by change (Nat.log 2 H:ℝ) ≤ (((Nat.log 2 H+1:ℕ):ℝ)); exact_mod_cast Nat.le_succ _ :
          (Nat.log 2 H:ℝ) ≤ (depth H:ℝ)).trans (depth_le_log_sq hL)
      _ ≤ _ := by
        apply (le_div_iff₀ (pow_pos hL₀ _)).mpr
        have hp := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hH₀.le (1/4:ℝ))
        rw [← Real.rpow_add hH₀,show (1/4+3/4:ℝ)=1 by norm_num,Real.rpow_one,pow_add,one_mul] at hp
        simpa only [mul_assoc,mul_comm,mul_left_comm] using hp
  have he : weightedOn a R D lam f =
      (∑ q ∈ R, lam q * centeredOn a q (Ioc l u) vonMangoldt) -
       ∑ q ∈ R, lam q * centeredOn a q (Ioc l u) (sift (primeRoughProduct H) vonMangoldt) := by
    simp only [weightedCentered_eq,weightedOn,← sum_sub_distrib,← sub_mul]
    refine sum_subset (filter_subset _ _) fun n hn hn' => ?_
    have h : ¬ (¬ n.Coprime (primeRoughProduct H) ∧ vonMangoldt n ≠ 0) :=
      fun hc => hn' (mem_filter.mpr ⟨hn,hc⟩)
    by_cases hc : n.Coprime (primeRoughProduct H)
    · dsimp only [f]
      rw [sift_apply,ite_eq_left hc,sub_self,zero_mul]
    · have hz : vonMangoldt n = 0 := by tauto
      simp [f,hz]
  rw [← he]
  refine hs a D R lam f ?_ (sourceModuli_subset hQ)
    (fun q hq => hlam.abs_le q (mem_Icc.mp (sourceModuli_subset hQ hq)).1) hD ?_
  · intro n hn
    have hi := (mem_filter.mp hn).1
    exact mem_Ioc.mpr ⟨ha.trans_lt (mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2.trans hu⟩
  · intro n hn
    have hi := (mem_filter.mp hn).1
    have hn₀ : 0 < n := (Nat.zero_le l).trans_lt (mem_Ioc.mp hi).1
    have hnH : n ≤ H := (mem_Ioc.mp hi).2.trans hu
    have htau : 1 ≤ tau n := by
      unfold tau
      exact_mod_cast card_pos.mpr ⟨n,Nat.mem_divisors_self n hn₀.ne'⟩
    rw [show f n = vonMangoldt n by dsimp only [f]; rw [sift_apply,ite_eq_right (mem_filter.mp hn).2.1,sub_zero],
      abs_of_nonneg vonMangoldt_nonneg]
    calc
      _ ≤ Real.log n := vonMangoldt_le_log
      _ ≤ Real.log H := Real.log_le_log (by exact_mod_cast hn₀) (by exact_mod_cast hnH)
      _ ≤ 2*Real.log H^6*tau n^6 := by
        have h := pow_le_pow_right₀ hL₁ (show 1 ≤ 6 by decide)
        have ht' := one_le_pow₀ htau (n:=6)
        rw [pow_one] at h
        nlinarith only [h,mul_le_mul_of_nonneg_left ht' (pow_nonneg hL₀.le 6),hL₀]

end

end Pascal.Prime

end SourcePrimeShellMask

section SourcePrimeAssembly

namespace Pascal.Prime

open Finset Filter ArithmeticFunction Real
open Goldbach.Dyadic2k.HighModulus WnqmGoldbach19.Boxes
open SingleSmoothHighModulus.Task3Boundary (tau)
open scoped Classical

noncomputable section

private theorem cell_log_budget (x H : ℝ) (h : 1 ≤ x) (A k : ℕ) :
    x^k*(H/x^(A+k)) = H/x^A := by
  rw [pow_add]
  have hp : 0 < x := by linarith
  field_simp

private theorem shell_log_budget (x H : ℝ) (h : 3 ≤ x) (hH : 0 ≤ H) (A : ℕ) :
    3*(3*(x^12*(H/x^(A+15)))) ≤ H/x^A := by
  have h₀ : 0 < x := by linarith
  have h₁ : 9 ≤ x^3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) h 3]
  calc
    _ = (9/x^3)*(H/x^A) := by
      rw [pow_add,show (15:ℕ)=12+3 by decide,pow_add]
      field_simp
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (pow_pos h₀ _)).mpr h₁)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 900000 in
theorem eventually_sifted_shell (hGRH : Goldbach.GRH) (hII : TypeII)
    (a A : ℕ) (ha : 1 ≤ a) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/10000) :
    ∀ᶠ H : ℕ in atTop, ∀ (l u : ℕ), a ≤ l → H/2 ≤ l → u ≤ H →
    ∀ Q lam, Q ≤ (H:ℝ)^(5/8-η) → TriplyFactorable Q lam →
      |∑ q ∈ sourceModuli a Q, lam q * centeredOn a q (Ioc l u)
        (sift (primeRoughProduct H) vonMangoldt)| ≤ (H:ℝ)/Real.log H^A := by
  let B := A+15
  let W := 2*sparseExponent (B+1)+1+2
  let D := (W+2)*6
  let C := B+1+D
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [eventually_all_cells hGRH hII a C W ha (by unfold W; omega) hη hη',
    eventually_sparse (B+1), eventually_meshBoundary_small (B+1), eventually_gt_atTop 1,
    hlog.eventually_ge_atTop 3] with H hcell hsparse hsmall hH hL
  intro l u hal hlu hu Q lam hQ hlam
  let R := sourceModuli a Q
  let T := Nat.nthRoot 3 H
  let P := primeRoughProduct H
  let V := Ioc l u
  have hL' : 3 ≤ Real.log H := hL
  have hL₀ : 0 < Real.log H := by linarith
  have hL₁ : 1 ≤ Real.log H := by linarith
  by_cases hQ₀ : 0 < Q
  swap
  · have hQR : R = ∅ := by
      have hf : ⌊Q⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      simp [R,sourceModuli,hf]
    rw [show sourceModuli a Q = ∅ from hQR,sum_empty,abs_zero]
    positivity
  by_cases hlu' : l ≤ u
  swap
  · simp only [Ioc_eq_empty_of_le (le_of_not_ge hlu'),centeredOn,sum_empty,mul_zero,sum_const_zero,abs_zero]
    positivity
  have hH₁ : (1:ℝ) ≤ H := by exact_mod_cast hH.le
  have hHR : Q ≤ H := hQ.trans (Real.rpow_le_self_of_one_le hH₁ (by linarith))
  have hR : R ⊆ Icc 1 H := sourceModuli_subset hHR
  have hc (q : ℕ) (hq : q ∈ R) : |lam q| ≤ 1 := hlam.abs_le q (mem_Icc.mp (hR hq)).1
  have hV : V ⊆ Icc 1 H := fun _ hn =>
    mem_Icc.mpr ⟨(ha.trans hal).trans (mem_Ioc.mp hn).1.le,(mem_Ioc.mp hn).2.trans hu⟩
  have hbox (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 3) (b : Slot j → Fin (depth H)) :
      |∑ q ∈ R, lam q * centeredOn a q V (hbBox H T P j b)| ≤ (H:ℝ)/Real.log H^B := by
    let S := (univ : Finset (Slot j → Fin (r3Count H W))).filter (meshInterior H W l u)
    let Y := ∑ k ∈ S, ∑ q ∈ R, lam q * centeredOn a q V (hbMeshBox (T:=T) (P:=P) W b k)
    have hsmall' := hsmall (2*j) l u (by omega) hlu' hu
    have htr : |(∑ q ∈ R, lam q * centeredOn a q V (hbBox H T P j b))-Y| ≤
        (H:ℝ)/Real.log H^(B+1) :=
      mesh_boundary_error hH hL₁ hal hu hj hj' b (B+1)
        (fun U f hU hcard hf => hsparse a U R lam f hU hR hc hcard hf) hsmall'
    have hcard : (S.card:ℝ) ≤ Real.log H^D := by
      have ht : S.card ≤ (r3Count H W)^(2*j) := by
        simpa [Fintype.card_fun,slot_card hj] using card_filter_le (univ : Finset (Slot j → Fin (r3Count H W)))
          (meshInterior H W l u)
      calc
        _ ≤ ((r3Count H W:ℕ):ℝ)^(2*j) := by exact_mod_cast ht
        _ ≤ (Real.log H^(W+2))^(2*j) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (r3_count_le hL' W) _
        _ ≤ _ := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ hL₁ (Nat.mul_le_mul_left _ (by omega))
    have hY : |Y| ≤ (H:ℝ)/Real.log H^(B+1) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _k ∈ S, (H:ℝ)/Real.log H^C := by
          refine sum_le_sum fun k hk => ?_
          exact hcell l u hal hlu hu j hj hj' b k (mem_filter.mp hk).2 Q lam hQ₀ hQ hlam
        _ = (S.card:ℝ)*(H/Real.log H^C) := by simp
        _ ≤ Real.log H^D*(H/Real.log H^C) := by gcongr
        _ = _ := cell_log_budget _ _ hL₁ (B+1) D
    have hn := abs_add_le ((∑ q ∈ R, lam q * centeredOn a q V (hbBox H T P j b))-Y) Y
    rw [sub_add_cancel] at hn
    refine hn.trans ((add_le_add htr hY).trans ?_)
    rw [pow_succ,← div_div]
    have hl₂ : 2/Real.log H ≤ 1 := (div_le_one hL₀).mpr (by linarith)
    calc
      _ = (H/Real.log H^B)*(2/Real.log H) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hl₂
  have he : (∑ q ∈ R, lam q * centeredOn a q V (sift P vonMangoldt)) =
      ∑ j ∈ Icc 1 3, (-1:ℝ)^(j-1)*(Nat.choose 3 j:ℝ) *
        ∑ b : Slot j → Fin (depth H), ∑ q ∈ R, lam q * centeredOn a q V (hbBox H T P j b) := by
    simp only [centeredHB hV,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun _ _ => by ring
  have hjb (j : ℕ) (hj : j ∈ Icc 1 3) :
      |(-1:ℝ)^(j-1)*(Nat.choose 3 j:ℝ) *
        ∑ b : Slot j → Fin (depth H), ∑ q ∈ R, lam q * centeredOn a q V (hbBox H T P j b)| ≤
        3*(Real.log H^12*(H/Real.log H^B)) := by
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
    have hcard : (Fintype.card (Slot j → Fin (depth H)):ℝ) ≤ Real.log H^12 := by
      rw [Fintype.card_fun,Fintype.card_fin,slot_card hj₁,Nat.cast_pow]
      exact ((pow_le_pow_left₀ (Nat.cast_nonneg _) (depth_le_log_sq hL) _).trans_eq
        (pow_mul _ _ _).symm).trans (pow_le_pow_right₀ hL₁ (by omega))
    have hC : |(-1:ℝ)^(j-1)*(Nat.choose 3 j:ℝ)| ≤ 3 := by
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      interval_cases j <;> norm_num [Nat.choose]
    rw [abs_mul]
    apply mul_le_mul hC _ (abs_nonneg _) (by norm_num)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _b : Slot j → Fin (depth H), (H:ℝ)/Real.log H^B :=
        sum_le_sum fun b _ => hbox j hj₁ hj₂ b
      _ = (Fintype.card (Slot j → Fin (depth H)):ℝ)*(H/Real.log H^B) := by simp
      _ ≤ _ := by gcongr
  change |∑ q ∈ R, lam q * centeredOn a q V (sift P vonMangoldt)| ≤ _
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hjb).trans ?_)
  rw [sum_const,nsmul_eq_mul,show (Icc 1 3 : Finset ℕ).card = 3 by decide]
  exact shell_log_budget _ _ hL (Nat.cast_nonneg _) A

theorem eventually_hb_shell (hGRH : Goldbach.GRH) (hII : TypeII)
    (a A : ℕ) (ha : 1 ≤ a) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/10000) :
    ∀ᶠ H : ℕ in atTop, ∀ (l u : ℕ), a ≤ l → H/2 ≤ l → u ≤ H →
    ∀ Q lam, Q ≤ (H:ℝ)^(5/8-η) → TriplyFactorable Q lam →
      |∑ q ∈ sourceModuli a Q, lam q * centeredOn a q (Ioc l u) vonMangoldt| ≤
        (H:ℝ)/Real.log H^A := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [eventually_sifted_shell hGRH hII a (A+1) ha hη hη',
    eventually_mask_saving (A+1), hlog.eventually_ge_atTop 2, eventually_ge_atTop 1]
    with H hs hm hL hH
  intro l u hal hlu hu Q lam hQ hlam
  let R := sourceModuli a Q
  let X := ∑ q ∈ R, lam q * centeredOn a q (Ioc l u) vonMangoldt
  let Y := ∑ q ∈ R, lam q * centeredOn a q (Ioc l u) (sift (primeRoughProduct H) vonMangoldt)
  have hQ' : Q ≤ H := hQ.trans (Real.rpow_le_self_of_one_le (by exact_mod_cast hH) (by linarith))
  have hh : |X-Y| ≤ (H:ℝ)/Real.log H^(A+1) := hm a l u Q lam hal hu hQ' hlam
  have he : |Y| ≤ (H:ℝ)/Real.log H^(A+1) := hs l u hal hlu hu Q lam hQ hlam
  have ht := abs_add_le (X-Y) Y
  rw [sub_add_cancel] at ht
  change |X| ≤ _
  refine ht.trans ((add_le_add hh he).trans ?_)
  have hL' : 2 ≤ Real.log H := hL
  have hL₀ : 0 < Real.log H := by linarith
  rw [pow_succ,← div_div]
  calc
    _ = (H/Real.log H^A)*(2/Real.log H) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hL₀).mpr hL')

end

end Pascal.Prime

end SourcePrimeAssembly
