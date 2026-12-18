import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp

namespace TLSK052

open scoped ComplexOrder

theorem det_bound_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (hb : B.PosSemidef) {d : ℝ} (hd : 0 < d)
    (hdiag : ∀ i, (B i i).re ≤ d) : B.det.re ≤ d ^ Fintype.card ι := by
  let f := hb.isHermitian.eigenvalues
  have hf : ∀ i, 0 ≤ f i := hb.eigenvalues_nonneg
  have hsum : ∑ i, f i ≤ (Fintype.card ι : ℝ) * d := by
    calc
      ∑ i, f i = B.trace.re := by
        rw [hb.isHermitian.trace_eq_sum_eigenvalues]
        simp [f, Complex.re_sum]
      _ = ∑ i, (B i i).re := by simp [Matrix.trace, Complex.re_sum]
      _ ≤ ∑ _ : ι, d := Finset.sum_le_sum (fun i _ => hdiag i)
      _ = _ := by simp
  have hsum' : ∑ i, (f i / d - 1) ≤ 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, sub_nonpos]
    simpa using (div_le_iff₀ hd).mpr hsum
  have hexp : Real.exp (∑ i, (f i / d - 1)) ≤ 1 := by
    simpa using Real.exp_le_exp.mpr hsum'
  calc
    B.det.re = ∏ i, f i := by
      rw [hb.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
      exact Complex.ofReal_re _
    _ ≤ ∏ i, (d * Real.exp (f i / d - 1)) := by
      refine Finset.prod_le_prod₀ (fun i _ => hf i) (fun i _ => ?_)
      rw [mul_comm, ← div_le_iff₀ hd]
      simpa using Real.add_one_le_exp (f i / d - 1)
    _ = d ^ Fintype.card ι * Real.exp (∑ i, (f i / d - 1)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Real.exp_sum]
    _ ≤ _ := mul_le_of_le_one_right (pow_nonneg hd.le _) hexp

theorem diag_le_one {M : ℕ} (K : Matrix (Fin M) (Fin M) ℂ)
    (hq : ∀ x : Fin M → ℂ,
      let q := (∑ i, ∑ j, star (x i)*K i j*x j).re
      0 ≤ q ∧ q ≤ ∑ i, ‖x i‖^2)
    (i : Fin M) : (K i i).re ≤ 1 := by
  have hv : ∀ j : Fin M, ‖if j = i then (1 : ℂ) else 0‖ ^ 2 = (if j = i then (1 : ℝ) else 0) := by
    intro j
    by_cases h : j = i <;> simp [h]
  simpa [ite_mul, mul_ite, hv] using (hq (fun j => if j = i then 1 else 0)).2

theorem det_bound {M : ℕ} (K : Matrix (Fin M) (Fin M) ℂ)
    (hK : ∀ i j, K i j = star (K j i))
    (hq : ∀ x : Fin M → ℂ,
      let q := (∑ i, ∑ j, star (x i)*K i j*x j).re
      0 ≤ q ∧ q ≤ ∑ i, ‖x i‖^2)
    (A : Finset (Fin M)) {d : ℝ} (hd : 0 < d) (hdiag : ∀ i ∈ A, (K i i).re ≤ d) :
    (Matrix.det (fun i j : A => K i.val j.val)).re ≤ d ^ A.card := by
  have hh : K.IsHermitian := by
    ext i j
    exact (hK i j).symm
  have hk : K.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hh, fun x => ?_⟩
    refine RCLike.nonneg_iff.mpr ⟨?_, hh.im_star_dotProduct_mulVec_self x⟩
    change 0 ≤ (∑ i, star (x i) * ∑ j, K i j * x j).re
    simpa only [Finset.mul_sum, mul_assoc] using (hq x).1
  have hs := det_bound_psd _ (hk.submatrix (fun i : A => i.val)) hd (fun i => hdiag i.val i.property)
  rw [Fintype.card_coe] at hs
  exact hs

end TLSK052

namespace K052V2

private theorem powerset_pow {ι : Type*} (s : Finset ι) (x : ℝ) :
    (1 + x) ^ s.card = ∑ A ∈ s.powerset, x ^ A.card := by
  simpa only [Finset.prod_const] using Finset.prod_one_add (f := fun _ => x) s

theorem moment_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Finset ι) (p : Finset ι → ℝ) (d : ℝ)
    (hinc : ∀ A : Finset ι, A ⊆ W →
      (∑ S ∈ Finset.univ.filter (fun S : Finset ι => A ⊆ S), p S) ≤ d ^ A.card) :
    (∑ S : Finset ι, p S * (4 : ℝ) ^ (W ∩ S).card) ≤ (1 + 3 * d) ^ W.card := by
  have expand (S : Finset ι) :
      p S * (4 : ℝ) ^ (W ∩ S).card =
        ∑ A ∈ W.powerset, if A ⊆ S then p S * (3 : ℝ) ^ A.card else 0 := by
    have heq : (W ∩ S).powerset = W.powerset.filter (fun A => A ⊆ S) := by
      ext A
      simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_inter_iff]
    rw [show (4 : ℝ) = 1 + 3 by norm_num, powerset_pow, heq, Finset.mul_sum,
      Finset.sum_filter]
  simp_rw [expand]
  rw [Finset.sum_comm, powerset_pow]
  refine Finset.sum_le_sum ?_
  intro A hA
  rw [← Finset.sum_filter, ← Finset.sum_mul, mul_comm (3 : ℝ) d, mul_pow]
  exact mul_le_mul_of_nonneg_right (hinc A (Finset.mem_powerset.mp hA))
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _)

end K052V2

namespace K052Tail

theorem markov {α : Type*} [Fintype α] (p : α → ℝ) (k : α → ℕ) (m : ℕ)
    (hp : ∀ s, 0 ≤ p s)
    (hm : (∑ s, p s * (4 : ℝ) ^ k s) ≤ Real.exp (3 + (3/2 : ℝ) * Real.log ((m : ℝ) + 2))) :
    (∑ s ∈ Finset.univ.filter (fun s => 2 * Real.log ((m : ℝ)+2) < (k s : ℝ)), p s) ≤
      Real.exp 3 * ((m : ℝ)+2)^((-6/5):ℝ) := by
  let L := Real.log ((m : ℝ) + 2)
  let C := Real.exp ((27/10 : ℝ) * L)
  let B := Finset.univ.filter (fun s => 2 * L < (k s : ℝ))
  have hx : 0 < (m : ℝ) + 2 := by positivity
  have h4 : (27/20 : ℝ) ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_gt_d9]
  have hlift (s : α) (hs : s ∈ B) : C ≤ (4 : ℝ) ^ k s := by
    have h : 2 * L < (k s : ℝ) := (Finset.mem_filter.mp hs).2
    rw [← Real.exp_log (by positivity : 0 < (4 : ℝ) ^ k s), Real.log_pow]
    apply Real.exp_le_exp.mpr
    calc
      (27/10 : ℝ) * L = (2 * L) * (27/20 : ℝ) := by ring
      _ ≤ (k s : ℝ) * Real.log 4 := mul_le_mul h.le h4 (by norm_num) (by positivity)
  have hsum : (∑ s ∈ B, p s) * C ≤ Real.exp (3 + (3/2 : ℝ) * L) := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ s ∈ B, p s * (4 : ℝ) ^ k s :=
        Finset.sum_le_sum (fun s hs => mul_le_mul_of_nonneg_left (hlift s hs) (hp s))
      _ ≤ ∑ s, p s * (4 : ℝ) ^ k s :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
          (fun s _ _ => mul_nonneg (hp s) (by positivity))
      _ ≤ _ := hm
  have hcancel : Real.exp 3 * ((m : ℝ)+2)^((-6/5):ℝ) * C =
      Real.exp (3 + (3/2 : ℝ) * L) := by
    unfold C L
    rw [Real.rpow_def_of_pos hx, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  exact le_of_mul_le_mul_right (hsum.trans_eq hcancel.symm) (Real.exp_pos _)

theorem tail (ε : ℝ) (hε : 0 < ε) :
    ∃ J : ℕ, 10 ≤ J ∧ ∀ F : Finset ℕ, (∀ m ∈ F, J ≤ m) →
      (∑ m ∈ F, Real.exp 3 * ((m : ℝ)+2)^((-6/5):ℝ)) ≤ ε := by
  have hb : Summable (fun n : ℕ => (n : ℝ)^((-6/5):ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hf : Summable (fun n : ℕ => Real.exp 3 * ((n : ℝ)+2)^((-6/5):ℝ)) := by
    have hs := (summable_nat_add_iff 2).mpr hb
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hs.mul_left (Real.exp 3)
  obtain ⟨A, hA⟩ := summable_iff_vanishing.mp hf (Set.Iio ε) (Iio_mem_nhds hε)
  refine ⟨max 10 (A.sup id + 1), le_max_left _ _, ?_⟩
  intro F hF
  have hd : Disjoint F A := by
    apply Finset.disjoint_left.mpr
    intro m hm ha
    have h₁ : m ≤ A.sup id := Finset.le_sup (f := id) ha
    have h₂ : A.sup id + 1 ≤ m := (le_max_right _ _).trans (hF m hm)
    exact (Nat.not_succ_le_self _) (h₂.trans h₁)
  exact (Set.mem_Iio.mp (hA F hd)).le

end K052Tail

namespace TLSK052Grid

noncomputable def window {M : ℕ} (γ : Fin M → ℝ) (m : ℕ) : Finset (Fin M) :=
  Finset.univ.filter fun i => (m : ℝ) - 1 ≤ γ i ∧ γ i ≤ (m : ℝ) + 2

theorem count {M : ℕ} {L : ℝ} (hL : 0 < L) (first : ℕ)
    (γ : Fin M → ℝ)
    (hg : ∀ i, γ i = 2*Real.pi*(((first+i.val:ℕ):ℝ)+1/8)/L)
    (m : ℕ) : ((window γ m).card : ℝ) ≤ L/2 + 1 := by
  let W := window γ m
  by_cases h : W.Nonempty
  · let i := W.min' h
    let j := W.max' h
    have hi : i ∈ W := Finset.min'_mem W h
    have hj : j ∈ W := Finset.max'_mem W h
    have hij : i.val ≤ j.val := Finset.le_max' W i hi
    have hcard : W.card ≤ (Finset.Icc i.val j.val).card := by
      refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
      · intro k hk
        exact Finset.mem_Icc.mpr ⟨Finset.min'_le W k hk, Finset.le_max' W k hk⟩
      · exact Fin.val_injective.injOn
    rw [Nat.card_Icc] at hcard
    have hcard' : (W.card : ℝ) + i.val ≤ j.val + (1 : ℝ) := by
      exact_mod_cast (show W.card + i.val ≤ j.val + 1 by omega)
    have h1 := (Finset.mem_filter.mp hi).2.1
    have h2 := (Finset.mem_filter.mp hj).2.2
    rw [hg i, le_div_iff₀ hL, Nat.cast_add] at h1
    rw [hg j, div_le_iff₀ hL, Nat.cast_add] at h2
    have hp : 0 ≤ (Real.pi - 3) * ((j.val : ℝ) - i.val) :=
      mul_nonneg (by linarith [Real.pi_gt_three]) (sub_nonneg.mpr (by exact_mod_cast hij))
    change (W.card : ℝ) ≤ _
    linarith only [h1, h2, hp, hcard']
  · change (W.card : ℝ) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero]
    positivity

theorem weight {L : ℝ} (hL : 0 < L) (m n : ℕ)
    (hn : (n:ℝ) ≤ L/2 + 1) {d : ℝ} (hd : 0 < d)
    (hd1 : d ≤ 1) (hdL : d ≤ Real.log ((m:ℝ)+2) / L) :
    3*d*(n:ℝ) ≤ 3 + (3/2:ℝ)*Real.log ((m:ℝ)+2) := by
  have h := mul_le_mul_of_nonneg_left hn hd.le
  linarith only [h, hd1, (le_div_iff₀ hL).mp hdL]

theorem mirror {M : ℕ} (γ : Fin M → ℝ) (hg : ∀ i, 0 < γ i)
    (S : Finset (Fin M)) (t : ℝ) (ht : 10 ≤ |t|) :
    (S.filter (fun i => |γ i-t| ≤ 1)).card +
    (S.filter (fun i => |-γ i-t| ≤ 1)).card ≤
      (window γ ⌊|t|⌋₊ ∩ S).card := by
  have hlo := Nat.floor_le (abs_nonneg t)
  have hhi := Nat.lt_floor_add_one |t|
  by_cases hs : 0 ≤ t
  · rw [abs_of_nonneg hs] at ht hlo hhi
    have he : S.filter (fun i => |-γ i-t| ≤ 1) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hb := (abs_le.mp (Finset.mem_filter.mp hi).2).1
      linarith [hg i]
    rw [he, Finset.card_empty, Nat.add_zero, abs_of_nonneg hs]
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hiS, hti⟩ := Finset.mem_filter.mp hi
    obtain ⟨hli, hui⟩ := abs_le.mp hti
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by constructor <;> linarith⟩, hiS⟩
  · have hs' := le_of_not_ge hs
    rw [abs_of_nonpos hs'] at ht hlo hhi
    have he : S.filter (fun i => |γ i-t| ≤ 1) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hb := (abs_le.mp (Finset.mem_filter.mp hi).2).2
      linarith [hg i]
    rw [he, Finset.card_empty, Nat.zero_add, abs_of_nonpos hs']
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hiS, hti⟩ := Finset.mem_filter.mp hi
    obtain ⟨hli, hui⟩ := abs_le.mp hti
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by constructor <;> linarith⟩, hiS⟩

end TLSK052Grid

namespace TLSK052Grid

theorem cover {α : Type*} [Fintype α] (B : Finset α)
    (p : α → ℝ) (hp : ∀ s, 0 ≤ p s) (J : ℕ)
    (E : ℕ → Finset α) (w : ℕ → ℝ) (ε : ℝ)
    (hc : ∀ s ∈ B, ∃ m : ℕ, J ≤ m ∧ s ∈ E m)
    (he : ∀ m, (∑ s ∈ E m, p s) ≤ w m)
    (ht : ∀ F : Finset ℕ, (∀ m ∈ F, J ≤ m) → (∑ m ∈ F, w m) ≤ ε) :
    (∑ s ∈ B, p s) ≤ ε := by
  classical
  choose f hf using (show ∀ s : ↥B, ∃ m : ℕ, J ≤ m ∧ s.val ∈ E m from
    fun s => hc s.val s.property)
  let F := B.attach.image f
  have hF : ∀ m ∈ F, J ≤ m := by
    intro m hm
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hm
    exact (hf s).1
  calc
    (∑ s ∈ B, p s) ≤ ∑ s ∈ B, ∑ m ∈ F, if s ∈ E m then p s else 0 := by
      refine Finset.sum_le_sum fun s hs => ?_
      let u : ↥B := ⟨s,hs⟩
      have hs' : s ∈ E (f u) := (hf u).2
      have hm : f u ∈ F := Finset.mem_image_of_mem f (Finset.mem_attach _ u)
      have h := Finset.single_le_sum
        (f := fun m => if s ∈ E m then p s else 0)
        (fun m _ => by split <;> simp [hp s]) hm
      simpa only [ite_eq_left hs'] using h
    _ = ∑ m ∈ F, ∑ s ∈ B, if s ∈ E m then p s else 0 := Finset.sum_comm
    _ ≤ ∑ m ∈ F, w m := by
      refine Finset.sum_le_sum fun m _ => ?_
      rw [← Finset.sum_filter]
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (fun s hs => (Finset.mem_filter.mp hs).2) (fun s _ _ => hp s)) (he m)
    _ ≤ ε := ht F hF

end TLSK052Grid

theorem Conjectures.TriangleLogSaving.K052V2 : (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 10 ≤ T ∧ ∀ N : ℕ, 16 ≤ N →
let X := (N:ℝ)/2
let L := Real.log X
let first := ⌈10*L/(2*Real.pi)-1/8⌉₊
let last := ⌊Real.sqrt X/(2*Real.pi)-1/8⌋₊
let M := last+1-first
let γ : Fin M → ℝ := fun i => 2*Real.pi*(((first+i.val:ℕ):ℝ)+1/8)/L
let ρ : Fin M → ℝ := fun i => Real.log (γ i/(2*Real.pi))/L
∀ (K : Matrix (Fin M) (Fin M) ℂ) (p : Finset (Fin M) → ℝ),
 (∀ i j, K i j = star (K j i)) →
 (∀ x : Fin M → ℂ,
   let q := (∑ i, ∑ j, star (x i)*K i j*x j).re
   0 ≤ q ∧ q ≤ ∑ i, ‖x i‖^2) → (∀ i, K i i = (ρ i:ℂ)) →
 (∀ S, 0 ≤ p S) → (∑ S, p S) = 1 →
 (∀ A : Finset (Fin M),
  (((∑ S ∈ Finset.univ.filter (fun S : Finset (Fin M) => A ⊆ S), p S):ℝ):ℂ) =
  Matrix.det (fun i j : A => K i.val j.val)) →
let bad : Finset (Fin M) → Prop := fun S =>
 ∃ t : ℝ, T ≤ |t| ∧ 2*Real.log (|t|+2) <
  (((S.filter (fun i => |γ i-t| ≤ 1)).card +
    (S.filter (fun i => |-γ i-t| ≤ 1)).card : ℕ):ℝ)
letI : DecidablePred bad := Classical.decPred _
(∑ S ∈ Finset.univ.filter bad, p S) ≤ ε) := by
  classical
  intro ε hε
  obtain ⟨J, hJ, htail⟩ := K052Tail.tail ε hε
  have hJ' : (10 : ℝ) ≤ J := by exact_mod_cast hJ
  refine ⟨(J : ℝ), hJ', ?_⟩
  intro N hN X L first last M γ ρ K p hK hq hρ hp _hprob hinc bad
  have hX : 1 < X := by
    dsimp only [X]
    linarith only [show (16 : ℝ) ≤ N by exact_mod_cast hN]
  have hL : 0 < L := Real.log_pos hX
  have hg (i : Fin M) : 0 < γ i := by
    dsimp only [γ]
    positivity
  let W (m : ℕ) := TLSK052Grid.window γ m
  let k (m : ℕ) (S : Finset (Fin M)) := (W m ∩ S).card
  let E (m : ℕ) := Finset.univ.filter fun S => 2 * Real.log ((m : ℝ)+2) < (k m S : ℝ)
  have he (m : ℕ) : (∑ S ∈ E m, p S) ≤ Real.exp 3 * ((m : ℝ)+2)^((-6/5):ℝ) := by
    apply K052Tail.markov p (k m) m hp
    let d := min 1 (Real.log ((m : ℝ)+2) / L)
    have hd : 0 < d := lt_min (by norm_num)
      (div_pos (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])) hL)
    have hdiag (i : Fin M) (hi : i ∈ W m) : (K i i).re ≤ d := by
      refine le_min (TLSK052.diag_le_one K hq i) ?_
      rw [hρ i, Complex.ofReal_re]
      have hm : γ i ≤ (m : ℝ) + 2 := (Finset.mem_filter.mp hi).2.2
      have hg' : γ i / (2 * Real.pi) ≤ γ i := by
        exact div_le_self (hg i).le (by linarith [Real.pi_gt_three])
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (div_pos (hg i) (by positivity)) (hg'.trans hm)) hL.le
    have hi (A : Finset (Fin M)) (ha : A ⊆ W m) :
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin M) => A ⊆ S), p S) ≤ d ^ A.card := by
      have hb := TLSK052.det_bound K hK hq A hd (fun i h => hdiag i (ha h))
      rw [← hinc A, Complex.ofReal_re] at hb
      exact hb
    have hn : ((W m).card : ℝ) ≤ L/2 + 1 :=
      TLSK052Grid.count hL first γ (fun _ => rfl) m
    have hw := TLSK052Grid.weight hL m (W m).card hn hd (min_le_left _ _) (min_le_right _ _)
    refine (K052V2.moment_le (W m) p d hi).trans ?_
    calc
      (1 + 3 * d) ^ (W m).card ≤ Real.exp (3 * d) ^ (W m).card := by
        apply pow_le_pow_left₀ (by positivity)
        rw [add_comm]
        exact Real.add_one_le_exp _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul, mul_comm]
        exact Real.exp_le_exp.mpr hw
  refine TLSK052Grid.cover (Finset.univ.filter bad) p hp J E
    (fun m => Real.exp 3 * ((m : ℝ)+2)^((-6/5):ℝ)) ε ?_ he htail
  intro S hS
  obtain ⟨t, ht, hbad⟩ := (Finset.mem_filter.mp hS).2
  refine ⟨⌊|t|⌋₊, Nat.le_floor ht, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have hlog := Real.log_le_log (show (0:ℝ) < (⌊|t|⌋₊ : ℝ) + 2 by positivity)
    (add_le_add_left (Nat.floor_le (abs_nonneg t)) 2)
  have hmir := TLSK052Grid.mirror γ hg S t (hJ'.trans ht)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ) ≤ 2))
    (lt_of_lt_of_le hbad (Nat.cast_le.mpr hmir))
