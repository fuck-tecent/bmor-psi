import Mathlib

-- Based on the sensitive-block sampling argument in S. McGuire,
-- Dimension-free log-rank and lifting for AND-functions, Theorem 3,
-- https://eccc.weizmann.ac.il/report/2026/370/
-- We use a finite weighted path count and apply Mathlib's extremal
-- derivative inequality directly to a one-variable probability polynomial.
namespace McgFractional
open Finset
noncomputable section
open scoped Classical

variable {n m : ℕ}

-- Sampling with replacement. A path has either kept or removed the
-- chosen block from the residual set. Count paths instead of events.
private def mass (p : Finset (Fin n) → ℝ) (B : Fin m → Finset (Fin n)) : ℝ :=
  ∏ i, p (B i)

private theorem mass_one {p : Finset (Fin n) → ℝ} (hp : ∑ T, p T = 1) :
    ∑ B : Fin m → Finset (Fin n), mass p B = 1 := by
  have h := Finset.sum_pow' (univ : Finset (Finset (Fin n))) p m
  rw [hp,one_pow] at h
  simpa [mass,Fintype.piFinset_univ] using h.symm

private theorem resample (p : Finset (Fin n) → ℝ) (i : Fin m)
    (g : (Fin m → Finset (Fin n)) → ℝ) (hp : ∑ T, p T = 1) :
    ∑ B, mass p B * g B =
      ∑ T, p T * ∑ B, mass p B * g (Function.update B i T) := by
  let pair := (Fin m → Finset (Fin n)) × Finset (Fin n)
  let swap : pair → pair := fun u => (Function.update u.1 i u.2, u.1 i)
  have back : Function.Involutive swap := by
    rintro ⟨B,T⟩
    simp [swap]
  let val : pair → ℝ := fun u => p u.2 * (mass p u.1 * g u.1)
  have eq := (show pair ≃ pair from ⟨swap,swap,back,back⟩).sum_comp val
  have step (B : Fin m → Finset (Fin n)) (T : Finset (Fin n)) :
      val (swap (B,T)) = p T * (mass p B * g (Function.update B i T)) := by
    change p (B i) * (mass p (Function.update B i T) * g (Function.update B i T)) = _
    unfold mass
    rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => p (B j)) (mem_univ i)]
    have same : ∏ j ∈ univ.erase i, p (Function.update B i T j) =
        ∏ j ∈ univ.erase i, p (B j) := by
      exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [same,Function.update_self]
    ring
  change ∑ u : pair, val (swap u) = ∑ u : pair, val u at eq
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  simp only [step] at eq
  rw [sum_comm] at eq
  simp only [← mul_sum] at eq
  rw [eq]
  simp only [val,← sum_mul,hp,one_mul]

private def cost (B : Fin m → Finset (Fin n)) :
    ℕ → Finset (Fin m) → Finset (Fin n) → ℝ
  | 0, _, _ => 1
  | d+1, I, S =>
    if h : S.Nonempty then
      ∑ i ∈ I, if S.min' h ∈ B i then
        cost B d (I.erase i) S + cost B d (I.erase i) (S \ B i) else 0
    else 0

private theorem cost_nonneg (B : Fin m → Finset (Fin n)) (d : ℕ)
    (I : Finset (Fin m)) (S : Finset (Fin n)) : 0 ≤ cost B d I S := by
  induction d generalizing I S with
  | zero => simp [cost]
  | succ d ih =>
    rw [cost]
    split
    · exact sum_nonneg fun i _ => ite_nonneg (add_nonneg (ih _ _) (ih _ _)) le_rfl
    · exact le_rfl

private theorem cost_same (B B' : Fin m → Finset (Fin n)) (d : ℕ)
    (I : Finset (Fin m)) (S : Finset (Fin n)) (h : ∀ i ∈ I, B i = B' i) :
    cost B d I S = cost B' d I S := by
  induction d generalizing I S with
  | zero => rfl
  | succ d ih =>
    rw [cost,cost]
    split
    · refine sum_congr rfl fun i hi => ?_
      have sub : ∀ j ∈ I.erase i, B j = B' j := fun j hj => h j (mem_erase.mp hj).2
      rw [h i hi, ih _ S sub, ih _ (S \ B' i) sub]
    · rfl

private theorem cost_mean (p : Finset (Fin n) → ℝ) (hp : ∑ T, p T = 1)
    (p0 : ∀ T, 0 ≤ p T)
    (light : ∀ x : Fin n, (4*(m : ℝ)) * (∑ T ∈ univ.filter (fun T : Finset (Fin n) => x ∈ T), p T) ≤ 1)
    (d : ℕ) (I : Finset (Fin m)) (S : Finset (Fin n)) :
    ∑ B, mass p B * cost B d I S ≤ (1/2 : ℝ)^d := by
  induction d generalizing I S with
  | zero => simp [cost,mass_one hp]
  | succ d ih =>
    by_cases h : S.Nonempty
    · let x := S.min' h
      let branch (i : Fin m) (B : Fin m → Finset (Fin n)) :=
        if x ∈ B i then cost B d (I.erase i) S + cost B d (I.erase i) (S \ B i) else 0
      have per (i : Fin m) : (∑ B, mass p B * branch i B) ≤
          (∑ T ∈ univ.filter (fun T : Finset (Fin n) => x ∈ T),p T) * (2 * (1/2 : ℝ)^d) := by
        rw [resample p i _ hp,sum_filter,sum_mul]
        refine sum_le_sum fun T _ => ?_
        have same (B : Fin m → Finset (Fin n)) (Z : Finset (Fin n)) :
            cost (Function.update B i T) d (I.erase i) Z = cost B d (I.erase i) Z :=
          cost_same _ _ _ _ _ fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
        by_cases mem : x ∈ T
        · simp only [branch,Function.update_self,ite_eq_left mem,same,mul_add,sum_add_distrib]
          rw [← mul_add]
          apply mul_le_mul_of_nonneg_left _ (p0 _)
          linarith only [ih (I.erase i) S, ih (I.erase i) (S \ T)]
        · simp [branch,mem]
      simp only [cost,dite_eq_left h, mul_sum]
      rw [sum_comm]
      apply (Finset.sum_le_card_nsmul _ _ _ fun i _ => per i).trans
      rw [nsmul_eq_mul]
      have ic : (I.card : ℝ) ≤ m := by exact_mod_cast card_le_univ I |>.trans (Fintype.card_fin _).le
      have zero : 0 ≤ (∑ T ∈ univ.filter (fun T : Finset (Fin n) => x ∈ T), p T) :=
        sum_nonneg fun T _ => p0 T
      have bound := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ic
        (by norm_num : (0 : ℝ) ≤ 4)) zero).trans (light x)
      rw [pow_succ]
      linarith only [mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ (1/2 : ℝ)^d)]
    · simp only [cost,dite_eq_right h,mul_zero,sum_const_zero]
      positivity

private theorem choose_blocks (p : Finset (Fin n) → ℝ) (hp : ∑ T, p T = 1)
    (p0 : ∀ T, 0 ≤ p T)
    (light : ∀ x : Fin n, (4*(m : ℝ)) * (∑ T ∈ univ.filter (fun T : Finset (Fin n) => x ∈ T), p T) ≤ 1)
    (D : Finset (Finset (Fin n))) (Y : Finset (Fin n)) (d : ℕ) (hd : D.card < 2^d) :
    ∃ B : Fin m → Finset (Fin n), (∀ i, 0 < p (B i)) ∧
      ∀ S ∈ D, cost B d univ (S \ Y) < 1 := by
  let c := fun B : Fin m → Finset (Fin n) => ∑ S ∈ D, cost B d univ (S \ Y)
  have small : ∑ B, mass p B * c B < 1 := by
    simp only [c,mul_sum]
    rw [sum_comm]
    refine (sum_le_card_nsmul D _ ((1/2 : ℝ)^d) fun S _ =>
      cost_mean p hp p0 light d univ (S \ Y)).trans_lt ?_
    rw [nsmul_eq_mul,div_pow,one_pow,← div_eq_mul_one_div,div_lt_one (by positivity)]
    exact_mod_cast hd
  obtain ⟨B,hB,hc⟩ : ∃ B : Fin m → Finset (Fin n), 0 < mass p B ∧ c B < 1 := by
    by_contra! fail
    apply small.not_ge
    conv_lhs => rw [← mass_one (m := m) hp]
    refine sum_le_sum fun B _ => ?_
    have hn : 0 ≤ mass p B := prod_nonneg fun i _ => p0 _
    rcases hn.eq_or_lt with z | pos
    · rw [← z,zero_mul]
    · exact le_mul_of_one_le_right hn (fail B pos)
  refine ⟨B,?_,?_⟩
  · intro i
    apply lt_of_le_of_ne (p0 _)
    intro e
    exact hB.ne' (prod_eq_zero (mem_univ i) e.symm)
  · intro S hS
    exact lt_of_le_of_lt (single_le_sum (f := fun T => cost B d univ (T \ Y))
      (fun T _ => cost_nonneg _ _ _ _) hS) hc

open Polynomial

-- Bernoulli averaging with success probability (1-x)/2. At x = 1
-- the empty input is certain, and the derivative sees the singletons.
private def off : ℝ[X] := C (1/2) * (1+X)
private def onBit : ℝ[X] := C (1/2) * (1-X)

private def avg (I : Finset (Fin m)) (f : Finset (Fin m) → ℝ) : ℝ[X] :=
  ∑ A ∈ I.powerset, C (f A) * ∏ i ∈ I, if i ∈ A then onBit else off

private theorem avg_step {I : Finset (Fin m)} {i : Fin m} (hi : i ∉ I)
    (f : Finset (Fin m) → ℝ) :
    avg (insert i I) f = off * avg I f + onBit * avg I (fun T => f (insert i T)) := by
  unfold avg
  rw [sum_powerset_insert hi,mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun A hA => ?_
    rw [prod_insert hi,ite_eq_right (fun h => hi (mem_powerset.mp hA h))]
    ring
  · refine sum_congr rfl fun A _ => ?_
    rw [prod_insert hi,ite_eq_left (mem_insert_self _ _)]
    have same : (∏ j ∈ I, if j ∈ insert i A then onBit else off) =
        ∏ j ∈ I, if j ∈ A then onBit else off := by
      refine prod_congr rfl fun j hj => ?_
      have ne : j ≠ i := by rintro rfl; contradiction
      simp [ne]
    rw [same]
    ring

private theorem avg_zero_at (I : Finset (Fin m)) (f : Finset (Fin m) → ℝ) :
    (avg I f).eval 1 = f ∅ := by
  induction I using Finset.induction_on with
  | empty => simp [avg]
  | @insert i I hi ih =>
    rw [avg_step hi]
    simp only [off,onBit,eval_add,eval_mul,eval_C,eval_sub,eval_one,eval_X,ih]
    ring

private theorem avg_deriv (I : Finset (Fin m)) (f : Finset (Fin m) → ℝ)
    (δ : ℝ) (h : ∀ i ∈ I, f ∅ - f {i} = δ) :
    (derivative (avg I f)).eval 1 = I.card * δ / 2 := by
  induction I using Finset.induction_on with
  | empty => simp [avg]
  | @insert i I hi ih =>
    have recd := ih (fun j hj => h j (mem_insert_of_mem hj))
    rw [avg_step hi,card_insert_of_notMem hi]
    simp only [map_add,derivative_mul,eval_mul,eval_add,avg_zero_at,recd,Nat.cast_add,Nat.cast_one]
    simp only [off,onBit,derivative_mul,map_add,map_sub,derivative_C,derivative_one,
      derivative_X,eval_mul,eval_add,eval_sub,eval_zero,eval_one,eval_X,eval_C]
    have atI := h i (mem_insert_self _ _)
    simp only [insert_empty_eq] at *
    linear_combination atI / 2

private theorem avg_bound (I : Finset (Fin m)) (f : Finset (Fin m) → ℝ)
    (hf : ∀ A, |f A| ≤ 1) (x : ℝ) (hx : x ∈ Set.Icc (-1) 1) :
    |(avg I f).eval x| ≤ 1 := by
  induction I using Finset.induction_on generalizing f with
  | empty => simpa [avg] using hf ∅
  | @insert i I hi ih =>
    have l := ih f hf
    have r := ih (fun T => f (insert i T)) (fun T => hf _)
    rw [avg_step hi,eval_add,eval_mul,eval_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ off.eval x by
      simp only [off,eval_mul,eval_C,eval_add,eval_one,eval_X]; linarith [hx.1]),
      abs_of_nonneg (show 0 ≤ onBit.eval x by
        simp only [onBit,eval_mul,eval_C,eval_sub,eval_one,eval_X]; linarith [hx.2])]
    simp only [off,onBit,eval_mul,eval_C,eval_add,eval_one,eval_X,eval_sub]
    nlinarith only [mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ 1+x by linarith [hx.1]),
      mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr hx.2)]

private theorem avg_const (I : Finset (Fin m)) (v : ℝ) : avg I (fun _ => v) = C v := by
  induction I using Finset.induction_on with
  | empty => simp [avg]
  | @insert i I hi ih =>
    rw [avg_step hi,ih,← add_mul]
    have norm : off + onBit = 1 := by
      unfold off onBit
      rw [← mul_add,show (1+X)+(1-X) = (2 : ℝ[X]) by ring,← map_ofNat C 2,← map_mul]
      norm_num
    rw [norm,one_mul]

-- A monomial asks whether its residual set is covered by the selected blocks.
private def mono (B : Fin m → Finset (Fin n)) (S : Finset (Fin n))
    (A : Finset (Fin m)) : ℝ := if S ⊆ A.biUnion B then 1 else 0

private theorem remove_iff {U T S : Finset (Fin n)} :
    S ⊆ U ∪ T ↔ S \ U ⊆ T := by
  constructor
  · intro a x hx
    obtain ⟨i,j⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (a i)).resolve_left j
  · intro a x hx
    by_cases h : x ∈ U
    · exact mem_union.mpr (.inl h)
    · exact mem_union.mpr (.inr (a (mem_sdiff.mpr ⟨hx,h⟩)))

private theorem mono_degree (B : Fin m → Finset (Fin n)) (d : ℕ)
    (I : Finset (Fin m)) (S : Finset (Fin n)) (small : cost B d I S < 1) :
    (avg I (mono B S)).natDegree ≤ d := by
  induction d generalizing I S with
  | zero => simp [cost] at small
  | succ d ih =>
    by_cases ne : S.Nonempty
    · by_cases found : ∃ i ∈ I, S.min' ne ∈ B i
      · obtain ⟨i,hi,hx⟩ := found
        rw [cost,dite_eq_left ne] at small
        have ch := lt_of_le_of_lt (single_le_sum (fun j (_ : j ∈ I) =>
          ite_nonneg (add_nonneg (cost_nonneg B d (I.erase j) S)
            (cost_nonneg B d (I.erase j) (S \ B j))) le_rfl) hi) small
        rw [ite_eq_left hx] at ch
        have a := ih (I.erase i) S (lt_of_le_of_lt (le_add_of_nonneg_right (cost_nonneg _ _ _ _)) ch)
        have b := ih (I.erase i) (S \ B i)
          (lt_of_le_of_lt (le_add_of_nonneg_left (cost_nonneg _ _ _ _)) ch)
        have branch : (fun T => mono B S (insert i T)) = mono B (S \ B i) := by
          funext T
          simp only [mono,biUnion_insert,remove_iff]
        have split := avg_step (notMem_erase i I) (mono B S)
        rw [insert_erase hi,branch] at split
        rw [split]
        apply (natDegree_add_le _ _).trans
        have dl : off.natDegree ≤ 1 := by
          unfold off
          exact natDegree_mul_le.trans (by
            rw [natDegree_C,zero_add]; exact (natDegree_add_le _ _).trans (by simp))
        have dr : onBit.natDegree ≤ 1 := by
          unfold onBit
          exact natDegree_mul_le.trans (by
            rw [natDegree_C,zero_add]; exact (natDegree_sub_le _ _).trans (by simp))
        rw [add_comm d 1]
        exact max_le (natDegree_mul_le.trans (Nat.add_le_add dl a))
          (natDegree_mul_le.trans (Nat.add_le_add dr b))
      · have eq : avg I (mono B S) = 0 := by
          refine sum_eq_zero fun A hA => ?_
          have no : ¬ S ⊆ A.biUnion B := by
            intro sub
            obtain ⟨i,hi,hx⟩ := mem_biUnion.mp (sub (min'_mem S ne))
            exact found ⟨i,mem_powerset.mp hA hi,hx⟩
          simp [mono,no]
        simp [eq]
    · rw [not_nonempty_iff_eq_empty.mp ne]
      have e : mono B ∅ = fun _ => 1 := by funext A; simp [mono]
      simp [e,avg_const]

private theorem avg_linear {J : Type} (I : Finset (Fin m)) (D : Finset J) (a : J → ℝ)
    (u : J → Finset (Fin m) → ℝ) :
    avg I (fun A => ∑ S ∈ D, a S * u S A) =
      ∑ S ∈ D, C (a S) * avg I (u S) := by
  unfold avg
  simp only [map_sum,map_mul,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

private theorem avg_complement (I : Finset (Fin m)) (f : Finset (Fin m) → ℝ) :
    avg I (fun A => 1-f A) = C 1 - avg I f := by
  rw [← avg_const I]
  simp only [avg,map_sub,sub_mul,sum_sub_distrib]

private theorem sensitivity (f : Finset (Fin m) → ℝ) (d : ℕ)
    (hdeg : (avg univ f).natDegree ≤ d) (hf : ∀ A, f A = 0 ∨ f A = 1)
    (flip : ∀ i, f {i} ≠ f ∅) : (m : ℝ) / 2 ≤ (d : ℝ)^2 := by
  have h (q : Finset (Fin m) → ℝ) (hq : ∀ A, |q A| ≤ 1) (der : ∀ i, q ∅ - q {i} = 1)
      (deg : (avg univ q).natDegree ≤ d) :
      (m : ℝ) / 2 ≤ (d : ℝ)^2 := by
    have c := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
      (k := 1) (le_refl (1 : ℝ)) (degree_le_of_natDegree_le deg) (avg_bound _ _ hq)
    simpa only [Function.iterate_one, Chebyshev.derivative_T_eval_one,Int.cast_natCast,
      avg_deriv univ q 1 (fun i _ => der i),card_univ,Fintype.card_fin,mul_one] using c
  rcases hf ∅ with e|e
  · apply h (fun A => 1-f A)
    · intro A
      rcases hf A with v|v <;> norm_num [v]
    · intro i
      rcases hf {i} with v|v
      · exact False.elim (flip i (v.trans e.symm))
      · rw [v,e]; norm_num
    · rw [avg_complement]
      exact (natDegree_sub_le _ _).trans (max_le (by simp) hdeg)
  · apply h f _ _ hdeg
    · intro A
      rcases hf A with v|v <;> norm_num [v]
    · intro i
      rcases hf {i} with v|v
      · rw [v,e]; norm_num
      · exact False.elim (flip i (v.trans e.symm))

end
end McgFractional

open McgFractional

set_option maxHeartbeats 1200000 in

theorem Conjectures.LogRank.McgPacking : (by
  classical
  exact
    ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ) (a : Finset (Fin n) → ℝ),
    let f := fun X : Finset (Fin n) => ∑ S ∈ X.powerset, a S
    let s := (Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅ ∧ a S ≠ 0)).card
    (∀ X, f X = 0 ∨ f X = 1) →
    ∀ (X : Finset (Fin n)) (w : Finset (Fin n) → ℝ),
    (∀ T, 0 ≤ w T) → (∀ T, 0 < w T → Disjoint X T ∧ f (X ∪ T) ≠ f X) →
    (∀ i : Fin n, (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∈ T), w T) ≤ 1) →
    (∑ T, w T) ≤ (C : ℝ)*(1+(Nat.log 2 s : ℝ))^2) := by
  classical
  refine ⟨12, by decide, ?_⟩
  intro n a f s bool Y w nonneg active capacity
  let D := Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅ ∧ a S ≠ 0)
  let d := Nat.log 2 s + 1
  let m := 2*d^2 + 1
  let W := ∑ T, w T
  by_contra! big
  have big' : 12 * (d : ℝ)^2 < W := by
    simpa [W,d,add_comm] using big
  have dpos : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_pos (Nat.log 2 s)
  have room : 4 * (m : ℝ) ≤ W := by
    simp only [m,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    nlinarith
  have pos : 0 < W := by linarith [sq_nonneg (d : ℝ)]
  let p := fun T => w T / W
  have norm : ∑ T, p T = 1 := by
    unfold p
    rw [← Finset.sum_div]
    exact div_self pos.ne'
  have light (x : Fin n) :
      (4*(m : ℝ)) * (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => x ∈ T), p T) ≤ 1 := by
    unfold p
    rw [← Finset.sum_div,← mul_div_assoc,div_le_iff₀ pos,one_mul]
    exact (mul_le_of_le_one_right (by positivity) (capacity x)).trans room
  obtain ⟨B,ok,path⟩ := choose_blocks p norm (fun T => div_nonneg (nonneg T) pos.le)
    light D Y d (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s)
  let g := fun A : Finset (Fin m) => f (Y ∪ A.biUnion B)
  have changes (i : Fin m) : g {i} ≠ g ∅ := by
    have wp : 0 < w (B i) := by simpa using (lt_div_iff₀ pos).mp (ok i)
    simpa [g] using (active (B i) wp).2
  have rep : g = fun A => ∑ S, a S * mono B (S \ Y) A := by
    funext A
    unfold g f mono
    rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun S => S ⊆ Y ∪ A.biUnion B)
      (f := fun S => a S * if S \ Y ⊆ A.biUnion B then (1 : ℝ) else 0)
      (by intro S _ h; by_contra bad; simp [mt remove_iff.mpr bad] at h)]
    have same : (Finset.univ.filter (fun S => S ⊆ Y ∪ A.biUnion B)) = (Y ∪ A.biUnion B).powerset := by
      ext S
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_powerset]
    rw [same]
    exact Finset.sum_congr rfl fun S h => by
      rw [ite_eq_left (remove_iff.mp (Finset.mem_powerset.mp h)),mul_one]
  have deg : (avg Finset.univ g).natDegree ≤ d := by
    rw [rep,avg_linear Finset.univ Finset.univ a (fun S => mono B (S \ Y))]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun S _ => ?_
    by_cases z : a S = 0
    · simp [z]
    have cs : cost B d Finset.univ (S \ Y) < 1 := by
      by_cases e : S = ∅
      · simp [e,d,cost]
      · exact path S (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,z⟩)
    exact Polynomial.natDegree_mul_le.trans (by
      rw [Polynomial.natDegree_C,zero_add]
      exact mono_degree _ _ _ _ cs)
  have lim := sensitivity g d deg (fun _ => bool _) changes
  simp only [m,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] at lim
  linarith
