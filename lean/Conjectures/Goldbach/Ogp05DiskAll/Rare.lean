import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Graph
import Conjectures.Goldbach.Ogp05DiskAll.Forest
import Conjectures.Goldbach.Ogp05DiskAll.Recorded

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace ProhibitedPrimeFamily

variable {h : G} {J M : ℕ} (F : ProhibitedPrimeFamily h J M)

abbrev Code (R : ℕ) := PrimeWordEncoding R (R*(J+M)) F.P F.Q
def feasible (s : ℕ) {R : ℕ} (e : F.Code R) :=
  e.Witnesses 1 0 (fun _ => 0) (fun _ => R) h s J (fun d q => (d,q) ∈ F.pairs)
def exactCode (s : ℕ) {R : ℕ} (e : F.Code R) :=
  F.feasible s e ∧ e.decode.length = R ∧
  (∀ a ∈ e.decode, (a.tuple,a.padding) ∈ F.pairs) ∧
  e.weight = ∏ p ∈ wordDivisorPrimeSupport e.decode, (gnorm p : ℝ)⁻¹

theorem lone {s : ℕ} {n : G} {w : List SignedStep}
    (hw : ProhibitedWitness h s (fun d q => (d,q) ∈ F.pairs) n w) :
    ∃ e : F.Code w.length, F.exactCode s e ∧ e.decode = w := by
  have hs := hw.2.1.2.2.1
  have ht (t) (ht : t ∈ w) := F.tuple_squarefree _ (hs t ht)
  have hq (t) (ht : t ∈ w) := F.padding_squarefree _ (hs t ht)
  have hc (t) (ht : t ∈ w) := F.tuple_card _ (hs t ht)
  have hT : Fintype.card (ActualPrimeSlot w.get) ≤ w.length * (J+M) :=
    actualPrimeSlot_card_le _ J M
      (fun i => (hc _ (List.get_mem _ i)).le)
      (fun i => F.padding_card _ (hs _ (List.get_mem _ i)))
  obtain ⟨p,hp,_⟩ := hw.2.1.2.2.2.2.2
  have hpw := (mem_wordPrimeSupport_iff p w ht).mpr ⟨0,hp⟩
  obtain ⟨a,ha,hpa⟩ := (mem_wordPrimeSupport p w).mp hpw
  have hpP : p ∈ F.P := F.tuple_pool _ (hs a ha) hpa
  have he : NumericalWitnessEvent [] (fun _ : Fin 1 => w) (Subtype.val : F.P → G)
      h s J (fun d q => (d,q) ∈ F.pairs) := by
    refine ⟨fun _ => ⟨p,hpP⟩, fun _ => 0, fun _ => 0, monotone_const, fun _ => le_rfl,
      Subtype.val_injective, fun u => F.primeP u.val u.property, fun _ => hw.2,
      fun _ => ht, fun _ => hc, fun _ => F.supplied_word_support w hs, fun _ => hpw,
      fun i j hne => (hne (Subsingleton.elim j i)).elim, ?_, n, ?_⟩
    · intro i v hv
      have := hv.index_lt
      simp at this
    · intro i
      simpa using hw.1
  have he' : NumericalWitnessEvent ((List.ofFn w.get).take 0)
      (fun _ : Fin 1 => ((List.ofFn w.get).drop 0).take w.length)
      (Subtype.val : F.P → G) h s J (fun d q => (d,q) ∈ F.pairs) := by
    simpa using he
  obtain ⟨e,hew,hed,heq⟩ := PrimeWordEncoding.covers_witnesses w.get hT
    (fun i => ht _ (List.get_mem _ i)) (fun i => hq _ (List.get_mem _ i))
    (fun i => F.tuple_pool _ (hs _ (List.get_mem _ i)))
    (fun i => F.padding_pool _ (hs _ (List.get_mem _ i)))
    (fun i k => F.disjoint.mono (F.tuple_pool _ (hs _ (List.get_mem _ i)))
      (F.padding_pool _ (hs _ (List.get_mem _ k)))) F.primeP
    0 (fun _ => 0) (fun _ => w.length) h s J (fun d q => (d,q) ∈ F.pairs) _ he'
  rw [List.ofFn_get] at hed heq
  exact ⟨e,⟨hew, by rw [hed], by rwa [hed], by rwa [hed]⟩,hed⟩

end ProhibitedPrimeFamily
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace ProhibitedPrimeFamily

variable {h : G} {J M : ℕ} (F : ProhibitedPrimeFamily h J M)

theorem support_card (w : List SignedStep)
    (hs : ∀ t ∈ w, (t.tuple,t.padding) ∈ F.pairs) :
    (wordDivisorPrimeSupport w).card ≤ w.length * (J+M) := by
  induction w with
  | nil => simp [wordDivisorPrimeSupport]
  | cons t w ih =>
    have hw := ih (fun a ha => hs a (List.mem_cons_of_mem t ha))
    have ht := hs t List.mem_cons_self
    have htm : (t.padding * t.tuple).primeFactors.card ≤ J+M := by
      rw [primeFactors_mul (F.padding_squarefree _ ht).ne_zero (F.tuple_squarefree _ ht).ne_zero]
      apply (card_union_le _ _).trans
      have h1 := F.padding_card _ ht
      have h2 := F.tuple_card _ ht
      rw [Nat.add_comm J]
      exact Nat.add_le_add h1 h2.le
    calc
      (wordDivisorPrimeSupport (t :: w)).card ≤ (t.padding * t.tuple).primeFactors.card + (wordDivisorPrimeSupport w).card := by
        simpa only [wordDivisorPrimeSupport, List.toFinset_cons, Finset.biUnion_insert] using
          Finset.card_union_le (t.padding * t.tuple).primeFactors (wordDivisorPrimeSupport w)
      _ ≤ J+M+w.length*(J+M) := Nat.add_le_add htm hw
      _ = (t :: w).length * (J+M) := by simp [Nat.add_mul, Nat.add_comm]

theorem positive_count {L X : ℝ} (hl : 1000 ≤ L) (hx : exp (L^200000/2) ≤ X)
    (hu : ∀ p ∈ F.P ∪ F.Q, N p ≤ exp L)
    (w : List SignedStep) (hs : ∀ t ∈ w, (t.tuple,t.padding) ∈ F.pairs)
    (hc : (w.length:ℝ) * (J + (M:ℝ)) ≤ L^2) :
    (((disk X).filter fun n => PositiveWord h n w).card : ℝ) ≤
      47 * X * ∏ p ∈ wordDivisorPrimeSupport w, (gnorm p : ℝ)⁻¹ := by
  let S := wordDivisorPrimeSupport w
  have hsub := F.supplied_word_support_subset w hs
  have hp : ∀ p ∈ S, IsPrimaryPrime p :=
    fun p hp => F.prime ⟨p,hsub hp⟩
  have hx0 := (exp_pos _).le.trans hx
  by_cases hne : ((disk X).filter fun n => PositiveWord h n w).Nonempty
  · obtain ⟨a, ha⟩ := hne
    have hf := fun n => positiveWord_iff_prime_tests h n w
      (fun t ht => F.whole_squarefree _ (hs t ht))
    have hsubset : ((disk X).filter fun n => PositiveWord h n w) ⊆ coset X (prodG S) a := by
      intro n hn
      refine mem_coset.mpr ⟨mem_disk.mp (mem_filter.mp hn).1,(prodG_dvd hp _).mpr ?_⟩
      intro p hps
      obtain ⟨k,hk⟩ := (mem_wordDivisorPrimeSupport w p).mp hps
      have hd := dvd_sub ((hf n).mp (mem_filter.mp hn).2 k p hk)
        ((hf a).mp (mem_filter.mp ha).2 k p hk)
      simpa only [add_sub_add_right_eq_sub] using hd
    have hr : N (prodG S) ≤ X := by
      apply (prodG_room (by linarith : 1 ≤ L) (fun p h => hu p (hsub h))).trans
      apply le_trans _ ((large_room hl).trans hx)
      apply exp_le_exp.mpr
      rw [pow_succ L 2]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hc) (by linarith)
      exact_mod_cast F.support_card w hs
    have he := coset_le hx0 (prodG_nz hp) a ((one_le_div (N_pos (prodG_nz hp))).mpr hr) le_rfl
    apply (Nat.cast_le.mpr (card_le_card hsubset)).trans
    apply he.trans
    rw [prodG,N_prod]
    simp only [S,N_nat,prod_inv_distrib,div_eq_mul_inv,mul_assoc,le_refl]
  · rw [not_nonempty_iff_eq_empty.mp hne,card_empty,Nat.cast_zero]
    positivity

end ProhibitedPrimeFamily
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace ProhibitedPrimeFamily

variable {h : G} {J M : ℕ} (F : ProhibitedPrimeFamily h J M)

def costAt (s R : ℕ) : ℝ := ∑ e : F.Code R, if F.feasible s e then e.weight else 0

theorem count_sum {L X : ℝ} (hl : 1000 ≤ L) (hx : exp (L^200000/2) ≤ X)
    (hu : ∀ p ∈ F.P ∪ F.Q, N p ≤ exp L) (s : ℕ)
    (hc : ∀ R ∈ Icc 1 s, (R:ℝ) * (J + (M:ℝ)) ≤ L^2) :
    (((disk X).filter fun n => ProhibitedSite h s (fun d q => (d,q) ∈ F.pairs) n).card : ℝ) ≤
      47 * X * ∑ R ∈ Icc 1 s, F.costAt s R := by
  let E (R : ℕ) : Finset (F.Code R) := univ.filter (F.exactCode s)
  let W (R : ℕ) (e : F.Code R) := (disk X).filter fun n => PositiveWord h n e.decode
  have hb : ((disk X).filter fun n => ProhibitedSite h s (fun d q => (d,q) ∈ F.pairs) n) ⊆
      (Icc 1 s).biUnion (fun R => (E R).biUnion (W R)) := by
    intro n hn
    obtain ⟨hd,w,hw⟩ := mem_filter.mp hn
    obtain ⟨e,hee,hed⟩ := F.lone hw
    refine mem_biUnion.mpr ⟨w.length,mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 3) hw.2.1.1,
      hw.2.1.2.1⟩, mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,hee⟩,?_⟩⟩
    exact mem_filter.mpr ⟨hd,by rw [hed]; exact hw.1⟩
  refine (Nat.cast_le.mpr (card_le_card hb)).trans ?_
  apply (Nat.cast_le.mpr (card_biUnion_le ..)).trans
  rw [Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro R hR
  apply (Nat.cast_le.mpr (card_biUnion_le ..)).trans
  rw [Nat.cast_sum,costAt,mul_sum]
  have hx0 := (exp_pos _).le.trans hx
  calc
    _ ≤ ∑ e ∈ E R, 47 * X * (if F.feasible s e then e.weight else 0) := by
      apply sum_le_sum
      intro e he
      obtain ⟨hf,hr,hs,hw⟩ := (mem_filter.mp he).2
      rw [if_pos hf,hw]
      exact F.positive_count hl hx hu e.decode hs (by rw [hr]; exact hc R hR)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
      intro e _ _
      have := e.weight_nonneg
      split_ifs <;> positivity)

end ProhibitedPrimeFamily
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

lemma rare_budget {L : ℝ} (hl : 1000 ≤ L) (hlog : 2 ≤ log L)
    (ht : 1000 * log L ≤ L ^ (1/10:ℝ)) {R : ℕ} (hr : R ≤ shortLength L) :
    exp (63 * √L * (log √L)^2 + (3 + 7 * 202) * R * (log √L)^2) *
      exp (2 * log L - L^(199/200:ℝ)) ≤ exp (-(10002 * log L)) := by
  have hL : 1 ≤ L := by linarith
  have h0 : 0 < L := by linarith
  have hs : 1 ≤ √L := Real.one_le_sqrt.mpr hL
  have hh : (R:ℝ) ≤ √L := by
    rw [Real.sqrt_eq_rpow]
    exact (Nat.cast_le.mpr hr).trans
      ((Nat.floor_le (Real.rpow_nonneg h0.le _)).trans
        (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)))
  have hx : √L * (1000 * log L)^2 ≤ L^(199/200:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    have hq : 0 ≤ log L := by linarith
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 2)
      (Real.rpow_nonneg h0.le (1/2:ℝ))).trans ?_
    rw [← Real.rpow_mul_natCast h0.le, ← Real.rpow_add h0]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hq := mul_le_mul_of_nonneg_right hs (sq_nonneg (log L))
  have hh' := mul_le_mul_of_nonneg_right hh (sq_nonneg (log L))
  have hq' : log L ≤ log L ^ 2 := by nlinarith
  rw [← exp_add,exp_le_exp,Real.log_sqrt h0.le]
  linarith only [hx,hq,hh',hq',hlog]

namespace ShiftGraph
variable {L : ℝ} (u : ShiftGraph L)

lemma short_slots (hl : 1000 ≤ L) (hlog : 2 ≤ log L)
    (ht : 1000 * log L ≤ L ^ (1/10:ℝ)) {R : ℕ} (hr : R ≤ shortLength L) :
    (R:ℝ) + ↑(R * (u.J + ⌊100 * log L⌋₊)) + 1 ≤ L := by
  have hL : 1 ≤ L := by linarith
  have h0 : 0 < L := by linarith
  have hs : 1 ≤ √L := Real.one_le_sqrt.mpr hL
  have he : L ^ (1/10:ℝ) ≤ √L := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h1 := ht.trans he
  have hh : (R:ℝ) ≤ √L :=
    (Nat.cast_le.mpr hr).trans ((Nat.floor_le (Real.rpow_nonneg h0.le _)).trans he)
  have hM := Nat.floor_le (show 0 ≤ 100 * log L by linarith)
  have h2 : (u.J:ℝ) + ⌊100 * log L⌋₊ + 2 ≤ √L := by linarith [u.hJL]
  have h3 := mul_le_mul hh h2 (by positivity) (Real.sqrt_nonneg _)
  push_cast
  have h4 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg L)
  have h5 := mul_le_mul_of_nonneg_right hh (show 0 ≤ (u.J:ℝ) + ⌊100 * log L⌋₊ by positivity)
  linarith [Real.mul_self_sqrt h0.le]

lemma short_catalog (hl : 1000 ≤ L) (hlog : 2 ≤ log L)
    (ht : 1000 * log L ≤ L ^ (1/10:ℝ)) {R : ℕ} (hr1 : 1 ≤ R) (hr : R ≤ shortLength L)
    (htot : primeHarmonicMass u.data.P ≤ L) (hpad : primeHarmonicMass u.data.Q ≤ L) :
    let T := R * (u.J + ⌊100 * log L⌋₊)
    witnessCatalogCost R T 1 (T+R) (primeHarmonicMass u.data.P) (primeHarmonicMass u.data.Q)
      ≤ exp (63 * √L * (log √L)^2 + (3 + 7 * 202) * R * (log √L)^2) := by
  let T := R * (u.J + ⌊100 * log L⌋₊)
  have hs : 1 ≤ √L := Real.one_le_sqrt.mpr (by linarith)
  have ht' : (R:ℝ) + T + 1 ≤ (√L)^2 := by
    rw [Real.sq_sqrt (by linarith : 0 ≤ L)]
    exact u.short_slots hl hlog ht hr
  have h0 : 0 ≤ L := by linarith
  have h2 : 1 ≤ log √L := by rw [Real.log_sqrt h0]; linarith
  have h3 : (T:ℝ) ≤ 202 * R * log √L := by
    have hM := Nat.floor_le (show 0 ≤ 100 * log L by linarith)
    rw [Real.log_sqrt h0, show (202:ℝ) * R * (log L / 2) = R * (101 * log L) by ring]
    dsimp [T]
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith [u.hJL]) (by positivity)
  apply witnessCatalogCost_exp_bound R T 1 (T+R) (√L) 202 hr1 hs h2 h3
    (by linarith [(Nat.cast_nonneg (α := ℝ) R)]) (by linarith [(Nat.cast_nonneg (α := ℝ) T)])
    (by omega) (by omega) (by push_cast; linarith) (by push_cast; linarith) _ _
    (by unfold primeHarmonicMass; positivity) (by unfold primeHarmonicMass; positivity)
  · rwa [Real.sq_sqrt h0]
  · rwa [Real.sq_sqrt h0]

end ShiftGraph
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace ShiftGraph
variable {L : ℝ} (u : ShiftGraph L)

theorem eventually_rare :
    ∀ᶠ L : ℝ in atTop, ∀ u : ShiftGraph L, primeHarmonicMass u.data.P ≤ L →
      primeHarmonicMass u.data.Q ≤ L → ∀ X : ℝ, exp (L^200000/2) ≤ X →
      (((disk X).filter fun n => ¬ u.keep n).card : ℝ) ≤ X * exp (-(10000 * log L)) := by
  filter_upwards [eventually_ge_atTop (1000:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 2), log_tiny (by norm_num : (0:ℝ)<1000) (by norm_num : (0:ℝ)<1/10),
    eventually_singleton_progression_factor] with L hl hlog ht hf
  intro u htot hpad X hx
  have h0 : 0 < L := by linarith
  have hx0 := (exp_pos _).le.trans hx
  let B := ⌊exp L⌋₊
  let H := ⌈exp (L ^ (199/200:ℝ))⌉₊
  have hB : 1 ≤ B := Nat.floor_pos.mpr (one_le_exp h0.le)
  have hH : exp (L^(199/200:ℝ)) ≤ H := Nat.le_ceil _
  have hp : 0 < H := by exact_mod_cast (exp_pos _).trans_le hH
  have hf' := hf B H hB (Nat.floor_le (exp_pos _).le) hH
  let s := shortLength L
  let M := ⌊100 * log L⌋₊
  have hc (R) (hr : R ∈ Icc 1 s) :
      (R:ℝ) * (u.J + (M:ℝ)) ≤ L^2 := by
    have he := u.short_slots hl hlog ht (mem_Icc.mp hr).2
    push_cast at he
    apply le_trans _ (show L ≤ L^2 by nlinarith)
    unfold M
    linarith [Nat.cast_nonneg (α := ℝ) R]
  have hb (R) (hr : R ∈ Icc 1 s) :
      u.data.costAt s R ≤ exp (-(10002 * log L)) := by
    let T := R * (u.J + M)
    have hw := encoded_witness_sum_le R T 1 1 (T+R) 0 u.h s u.J
      (fun _ => 0) (fun _ => R) u.data.P u.data.Q u.pair (by omega) (by decide)
      u.data.primeP u.one_tot H B hp hB (fun p h => Nat.ceil_le.mpr (u.low p h))
      (fun p h => u.hB p (mem_union_left _ h)) hf'.2
    rw [pow_one] at hw
    refine hw.trans (le_trans ?_ (rare_budget hl hlog ht (mem_Icc.mp hr).2))
    have hnn : 0 ≤ 141 * (1 + log (B:ℝ)) / (H:ℝ) := by
      have := Real.log_nonneg (show (1:ℝ) ≤ B by exact_mod_cast hB)
      positivity
    exact mul_le_mul (u.short_catalog hl hlog ht (mem_Icc.mp hr).1 (mem_Icc.mp hr).2 htot hpad)
      hf'.1 hnn (exp_pos _).le
  have hx' := u.data.count_sum hl hx
    (fun _ h => by rw [N_nat]; exact u.up _ h) s hc
  simp only [keep,not_not]
  apply hx'.trans
  apply (mul_le_mul_of_nonneg_left (sum_le_sum hb) (by positivity : 0 ≤ 47*X)).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  have hs : (s:ℝ) ≤ L := (Nat.floor_le (Real.rpow_nonneg h0.le _)).trans
    (Real.rpow_le_self_of_one_le (by linarith) (by norm_num))
  calc
    _ ≤ L * X * (L * exp (-(10002 * log L))) := by gcongr; linarith
    _ = _ := by
      conv_lhs =>
        lhs; lhs; rw [← exp_log h0]
      conv_lhs =>
        rhs; lhs; rw [← exp_log h0]
      rw [mul_comm (exp (log L)) X, mul_assoc,← exp_add,← exp_add]
      congr 2
      ring
