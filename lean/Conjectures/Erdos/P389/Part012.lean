import Conjectures.Erdos.P389.Part011


             
section
open Finset Filter Topology
open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] {w : E396Window}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_slope_bound (h : ι → ℤ) :
    ∃ B : ℕ, ∀ i, |h i| ≤ B := by
  let t (i : ι) := (h i).natAbs
  refine ⟨univ.sup t, fun i => ?_⟩
  rw [← Int.natCast_natAbs]
  exact_mod_cast (Finset.le_sup (f := t) (mem_univ i))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_prod_except [DecidableEq ι] (r : ι) (f : ι → ℝ) :
    (∏ i, f i) = f r * ∏ i : {i // i ≠ r}, f i.val := by
  have he := Finset.prod_subtype (p := fun i => i ≠ r) (F := inferInstance)
    (univ.erase r) (by intro i; simp) f
  rw [← he, Finset.mul_prod_erase _ _ (mem_univ r)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.weighted_mul {P : ℕ → Finset ℕ}
    (F G : ℕ → ℕ → ℤ → ℝ) (C : ℝ)
    (h : ∀ X p n, G X p n = C * F X p n)
    (hf : Tendsto (fun X => e396_weighted (P X) (fun p => w.avg X (F X p)) / e396_mass (P X))
      w.base (𝓝 0)) :
    Tendsto (fun X => e396_weighted (P X) (fun p => w.avg X (G X p)) / e396_mass (P X))
      w.base (𝓝 0) := by
  have he (X p : ℕ) : G X p = C • F X p := funext (h X p)
  have he' (X : ℕ) : e396_weighted (P X) (fun p => w.avg X (G X p)) =
      C * e396_weighted (P X) (fun p => w.avg X (F X p)) := by
    simp only [e396_weighted,he,map_smul,smul_eq_mul,mul_sum]
    exact sum_congr rfl (fun p _ => mul_left_comm _ _ _)
  simp only [he',mul_div_assoc]
  simpa only [mul_zero] using hf.const_mul C

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.prime_corr_cutoff {Y : ℕ → ℕ} (hw : w.harmonic Y) (h : lowDigitLong id Y)
    (M : ℕ → ℕ) (hM : Tendsto M w.base atTop)
    (hslow : ∀ C : ℕ, ∀ᶠ X in w.base, C * M X ≤ X)
    {R : (ℕ → ℕ) → Prop} (hR : w.APscales (fun X => (Icc 1 (M X)).filter Nat.Prime) R)
    (Q : ℕ) (f : ι → w.A) (a : ι → ℤ)
    (ha : Function.Injective a) (ha₀ : ∀ i, a i ≠ 0)
    (hf : ∀ i X n, |(f i).val X n| ≤ 1) {s : ℕ} (hs : Fintype.card ι + 2 ≤ s)
    (horth : ∃ r, ∀ z ∈ w.tests s R, w.E (f r * z) = 0) :
    Tendsto (fun X => e396_weighted ((Icc 1 (M X)).filter Nat.Prime)
      (fun p => w.avg X (fun n => (if (Q:ℤ) ∣ n then (Q:ℝ) else 0) *
        ∏ i, (f i).val X (n+a i*(p:ℤ)))) / e396_mass ((Icc 1 (M X)).filter Nat.Prime))
      w.base (𝓝 0) := by
  classical
  obtain ⟨r,hr⟩ := horth
  obtain ⟨B,hB⟩ := e396_slope_bound a
  let J := {i : ι // i ≠ r}
  let b : Option J → ℤ := fun i => i.elim 0 (fun j => a j.val)
  let g : ℕ → Option J → ℤ → ℝ := fun X i n =>
    i.elim (if (Q:ℤ) ∣ n then 1 else 0) (fun j => (f j.val).val X n)
  have hb (i : Option J) : |b i| ≤ B := by
    cases i with
    | none => simp [b]
    | some j => exact hB _
  have hab (i : Option J) : a r ≠ b i := by
    cases i with
    | none => exact ha₀ r
    | some j => exact fun hh => j.property (ha hh).symm
  have hg (X : ℕ) (i : Option J) (n : ℤ) : |g X i n| ≤ 1 := by
    cases i with
    | none => simp [g]; split <;> simp
    | some j => exact hf j.val X n
  have hs' : Fintype.card (Option J) + 2 ≤ s := by
    have hlt : Fintype.card J < Fintype.card ι :=
      Fintype.card_subtype_lt (p := fun i => i ≠ r) (x := r) (by simp)
    rw [Fintype.card_option]
    omega
  have hp := E396Window.prime_corr hw h (AdmissibleP.initial w M hM)
    (Eventually.of_forall (fun X p hp => (mem_Icc.mp (mem_filter.mp hp).1).2))
    (hslow (4*B+1)) hR (hB r) hb (ha₀ r) hab hg
    (APmoments.bdd _ ⟨1,hf r⟩)
    (fun z hz => hr z (w.tests_mono hs' (fun _ hz => hz) hz))
  refine E396Window.weighted_mul (fun X p => e396_AProw (a r) b ((f r).val X) (g X) p) _ Q ?_ hp
  intro X p n
  rw [e396_prod_except r, e396_AProw, Fintype.prod_option]
  simp only [g,b,Option.elim_none,Option.elim_some,zero_mul,add_zero]
  split <;> ring
end
end

           
section
open Filter Topology Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.perp (w : E396Window) (d : ℕ) (R : (ℕ → ℕ) → Prop) (x : w.A) : Prop :=
  ∀ z ∈ w.tests d R, w.E (x*z) = 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.hasBands (w : E396Window) (u d : ℕ) (H : ℕ → ℕ) : Prop :=
  ∃ μ l : ℝ, 0 < μ ∧ 0 < l ∧
    ∀ S ∈ w.tests d (w.bottom H), 0 ≤ S ∧ S ≤ 1 → ∀ N : ℕ, ∃ J : ℕ, N < J ∧
      Nonempty (Erdos389EntropyBands w.E (w.Y u) S μ l J)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.unit_val (w : E396Window) {x : w.A} (h : 0 ≤ x ∧ x ≤ 1)
    (X : ℕ) (n : ℤ) : 0 ≤ x.val X n ∧ x.val X n ≤ 1 :=
  ⟨(show (0 : ℕ → ℤ → ℝ) ≤ x.val from h.1) X n,
   (show x.val ≤ (1 : ℕ → ℤ → ℝ) from h.2) X n⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.block_of_bands {w : E396Window} {B : ℕ → ℕ}
    (hw : w.harmonic B) (h : lowDigitLong id B) (hB : lowDigitShort B)
    {K d b u : ℕ} [Nontrivial (Fin d)] (hd : 2 ≤ d) (hb : 4 * 2^d ≤ b)
    (hu : 2*b < u) {H : ℕ → ℕ}
    (ha : w.affineNull (4*K) w.dStable (w.perp d (w.bottom H)))
    (hs : w.hasBands u d H) : w.blockLaw B K b u := by
  obtain ⟨μ,l,hμ,hl,hbands⟩ := hs
  obtain ⟨F,hF,hproj⟩ := w.project_tests d (w.bottom H) (w.Y u) (w.Y_unit u)
  have hf := hw.estimator_dStable h (fun _ hc => w.bottom_scaleClosed H hc) hd hF hproj
  have hg := (w.Y_dStable u).sub hf
  refine ha.blockLaw_of_entropy hw h hB (by omega) (by omega) hb hu (fun _ hL => hL.1)
    hF (fun r _ _ => hf.pow r ?_) (fun r _ _ => hg.pow r ?_) hproj hproj hμ hl hbands
  · intro X n
    exact (abs_of_nonneg (w.unit_val hF.2 X n).1).le.trans (w.unit_val hF.2 X n).2
  · intro X n
    change |(w.Y u).val X n - F.val X n| ≤ 1
    have hu' := w.unit_val (w.Y_unit u) X n
    have hf' := w.unit_val hF.2 X n
    exact abs_le.mpr ⟨by linarith, by linarith⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryInput_of_bands {B H : ℕ → ℕ} (h : lowDigitLong id B) (hB : lowDigitShort B)
    (ha : ∀ (w : E396Window), w.harmonic B → ∀ t : ℕ,
      w.affineNull t w.dStable (w.perp (t+2) (w.bottom H)))
    (hs : ∀ d : ℕ, 2 ≤ d → ∀ u₀ : ℕ, ∃ u ≥ u₀,
      ∀ w : E396Window, w.harmonic B → w.hasBands u d H) : carryInput := by
  refine carryInput_of_blockLaw h ?_
  intro K hK
  let d := 4*K+2
  let b := 4*2^d
  have hd : 2 ≤ d := by unfold d; omega
  have : Fact (1 < d) := ⟨by omega⟩
  refine ⟨b,by unfold b; positivity,?_⟩
  intro u₀
  obtain ⟨u,hu,hu'⟩ := hs d hd (u₀+2*b+1)
  exact ⟨u,by omega,fun w hw => hw.block_of_bands h hB hd le_rfl (by omega)
    (ha w hw (4*K)) (hu' w hw)⟩
end

             
section
                                                                              
                                                                               
                                                                             

open Finset

noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E389Law (Ω : Type*) [Fintype Ω] where
  wt : Ω → ℝ
  pos : ∀ x, 0 < wt x
  total : ∑ x, wt x = 1

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]

                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389Part (f : Ω → ℝ) (P : Ω → Prop) : ℝ := by
  classical
  exact ∑ x, if P x then f x else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Part_nonneg (f : Ω → ℝ) (P : Ω → Prop) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ e389Part f P := by
  classical
  unfold e389Part
  exact sum_nonneg fun x _ => by split <;> simp [hf]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Part_mono (f : Ω → ℝ) (P Q : Ω → Prop) (hf : ∀ x, 0 ≤ f x)
    (h : ∀ x, P x → Q x) : e389Part f P ≤ e389Part f Q := by
  classical
  unfold e389Part
  refine sum_le_sum ?_
  intro x _
  by_cases hx : P x
  · simp [hx, h x hx]
  · simp only [ite_eq_right hx]
    split <;> simp [hf]

variable (w : E389Law Ω)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389Mass (A : Setoid Ω) (x : Ω) : ℝ := e389Part w.wt (A x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Mass_pos (A : Setoid Ω) (x : Ω) : 0 < e389Mass w A x := by
  classical
  unfold e389Mass e389Part
  refine sum_pos' (fun y _ => ?_) ⟨x, mem_univ _, ?_⟩
  · split
    · exact (w.pos y).le
    · exact le_rfl
  · simp [w.pos]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Mass_eq (A : Setoid Ω) {x y : Ω} (h : A x y) :
    e389Mass w A x = e389Mass w A y := by
  unfold e389Mass
  have : A x = A y := funext fun _ =>
    propext ⟨A.trans' (A.symm' h), A.trans' h⟩
  rw [this]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Mass_mono {A B : Setoid Ω} (h : A ≤ B) (x : Ω) :
    e389Mass w A x ≤ e389Mass w B x :=
  e389Part_mono _ _ _ (fun y => (w.pos y).le) (fun _ hh => h hh)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389H (A : Setoid Ω) : ℝ :=
  -∑ x, w.wt x * Real.log (e389Mass w A x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389Cond (A B : Setoid Ω) : ℝ := e389H w (A ⊓ B) - e389H w B

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389H_anti {A B : Setoid Ω} (h : A ≤ B) : e389H w B ≤ e389H w A := by
  unfold e389H
  refine neg_le_neg (sum_le_sum ?_)
  intro x _
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (e389Mass_pos w A x) (e389Mass_mono w h x)) (w.pos x).le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Cond_nonneg (A B : Setoid Ω) : 0 ≤ e389Cond w A B :=
  sub_nonneg.mpr (e389H_anti w inf_le_right)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Cond_expand (A B : Setoid Ω) :
    e389Cond w A B =
      ∑ x, w.wt x * Real.log (e389Mass w B x / e389Mass w (A ⊓ B) x) := by
  unfold e389Cond e389H
  simp_rw [Real.log_div (e389Mass_pos w _ _).ne' (e389Mass_pos w _ _).ne', mul_sub]
  rw [sum_sub_distrib]
  ring

                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Atom (A : Setoid Ω) (P : Ω → Prop) (hP : ∀ x y, P x → P y → A x y) :
    e389Part (fun x => w.wt x / e389Mass w A x) P ≤ 1 := by
  classical
  by_cases h : ∃ z, P z
  · obtain ⟨z, hz⟩ := h
    calc
      _ ≤ e389Part (fun x => w.wt x / e389Mass w A x) (A z) :=
        e389Part_mono _ _ _ (fun x =>
          div_nonneg (w.pos x).le (e389Mass_pos w _ _).le) (fun x => hP _ _ hz)
      _ = e389Mass w A z / e389Mass w A z := by
        conv_rhs => lhs; unfold e389Mass e389Part
        unfold e389Part
        rw [sum_div]
        refine sum_congr rfl ?_
        intro x _
        by_cases hx : A z x
        · simp [hx, e389Mass_eq w A hx]
        · simp [hx]
      _ = 1 := div_self (e389Mass_pos w _ _).ne'
  · push Not at h
    simp [e389Part, h]

                                                                     
                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Score_mass (A B : Setoid Ω) (q : Ω → Γ → ℝ) (R : Ω → Γ → Prop)
    (hR : ∀ x y t, R x t → R y t → A x y)
    (hq : ∀ x t, 0 ≤ q x t) (hqn : ∀ x, ∑ t, q x t = 1)
    (hobs : ∀ x y, B x y → q x = q y) :
    ∑ x, w.wt x * (e389Part (q x) (R x) * e389Mass w B x /
      e389Mass w (A ⊓ B) x) ≤ 1 := by
  classical
  let m := e389Mass w (A ⊓ B)
  let P (y : Ω) (t : Γ) (x : Ω) := B x y ∧ R x t
  have he (x : Ω) :
      w.wt x * (e389Part (q x) (R x) * e389Mass w B x / m x) =
      ∑ y, w.wt y * ∑ t, q y t * (if P y t x then w.wt x / m x else 0) := by
    unfold e389Mass e389Part
    rw [mul_sum, sum_div, mul_sum]
    refine sum_congr rfl ?_
    intro y _
    rw [sum_mul, sum_div, mul_sum, mul_sum]
    refine sum_congr rfl ?_
    intro t _
    by_cases h : B x y
    · by_cases hr : R x t
      · simp only [P, h, hr, and_self, ite_true, hobs _ _ h]
        ring
      · simp [P, h, hr]
    · simp [P, h]
  change ∑ x, w.wt x * (e389Part (q x) (R x) * e389Mass w B x / m x) ≤ 1
  simp_rw [he]
  rw [sum_comm, ← w.total]
  refine sum_le_sum ?_
  intro y _
  rw [← mul_sum, sum_comm]
  refine mul_le_of_le_one_right (w.pos y).le ?_
  rw [← hqn y]
  refine sum_le_sum ?_
  intro t _
  rw [← mul_sum]
  refine mul_le_of_le_one_right (hq y t) ?_
  refine le_trans (le_of_eq ?_) (e389Atom w (A ⊓ B) (P y t) (fun x z hx hz =>
    ⟨hR x z t hx.2 hz.2, B.trans' hx.1 (B.symm' hz.1)⟩))
  unfold e389Part
  refine sum_congr rfl ?_
  intro x _
  by_cases hh : P y t x <;> simp [hh, m]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Score (A B : Setoid Ω) (q : Ω → Γ → ℝ) (R : Ω → Γ → Prop)
    (hR : ∀ x y t, R x t → R y t → A x y)
    (hq : ∀ x t, 0 ≤ q x t) (hqn : ∀ x, ∑ t, q x t = 1)
    (hobs : ∀ x y, B x y → q x = q y)
    (hm : ∀ x, 0 < e389Part (q x) (R x)) :
    e389Cond w A B ≤ -∑ x, w.wt x * Real.log (e389Part (q x) (R x)) := by
  have h := e389Score_mass w A B q R hR hq hqn hobs
  rw [e389Cond_expand, le_neg_iff_add_nonpos_right, ← sum_add_distrib]
  calc
    _ ≤ ∑ x, (w.wt x * (e389Part (q x) (R x) * e389Mass w B x /
          e389Mass w (A ⊓ B) x) - w.wt x) := by
      refine sum_le_sum ?_
      intro x _
      rw [← mul_add, add_comm, ← Real.log_mul (hm x).ne'
        (div_pos (e389Mass_pos w _ _) (e389Mass_pos w _ _)).ne', ← mul_div_assoc]
      have he := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
        (div_pos (mul_pos (hm x) (e389Mass_pos w B x)) (e389Mass_pos w (A ⊓ B) x)))
        (w.pos x).le
      rwa [mul_sub, mul_one] at he
    _ ≤ 0 := by rw [sum_sub_distrib, w.total]; exact sub_nonpos.mpr h

                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Cond_mono (A : Setoid Ω) {B C : Setoid Ω} (h : B ≤ C) :
    e389Cond w A B ≤ e389Cond w A C := by
  classical
  let q (x y : Ω) := (if C x y then w.wt y else 0) / e389Mass w C x
  have hq (x y : Ω) : 0 ≤ q x y := by
    unfold q
    refine div_nonneg ?_ (e389Mass_pos w _ _).le
    split
    · exact (w.pos y).le
    · exact le_rfl
  have hqn (x : Ω) : ∑ y, q x y = 1 := by
    unfold q
    rw [← sum_div]
    exact div_self (e389Mass_pos w C x).ne'
  have hobs (x y : Ω) (hxy : B x y) : q x = q y := by
    have hc : C x y := h hxy
    funext z
    unfold q
    rw [e389Mass_eq w C hc]
    by_cases hz : C y z
    · simp [C.trans' hc hz, hz]
    · have hnot : ¬C x z := fun ht => hz (C.trans' (C.symm' hc) ht)
      simp [hz, hnot]
  have hp (x : Ω) : e389Part (q x) (A x) =
      e389Mass w (A ⊓ C) x / e389Mass w C x := by
    conv_rhs => lhs; unfold e389Mass e389Part
    unfold e389Part q
    rw [sum_div]
    refine sum_congr rfl ?_
    intro y _
    have hiff : (A ⊓ C) x y ↔ A x y ∧ C x y := Iff.rfl
    by_cases ha : A x y <;> by_cases hc : C x y <;> simp [ha, hc, hiff]
  have hscore := e389Score w A B q A
    (fun _ _ _ hx hy => A.trans' hx (A.symm' hy)) hq hqn hobs
    (fun x => by rw [hp]; exact div_pos (e389Mass_pos w _ _) (e389Mass_pos w _ _))
  refine hscore.trans_eq ?_
  rw [e389Cond_expand, ← sum_neg_distrib]
  refine sum_congr rfl ?_
  intro x _
  rw [hp, ← mul_neg, ← Real.log_inv, inv_div]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Cond_chain (A B C : Setoid Ω) :
    e389Cond w (A ⊓ B) C = e389Cond w A (B ⊓ C) + e389Cond w B C := by
  unfold e389Cond
  rw [inf_assoc]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Cond_subadd (A B C : Setoid Ω) :
    e389Cond w (A ⊓ B) C ≤ e389Cond w A C + e389Cond w B C := by
  rw [e389Cond_chain]
  exact add_le_add_left (e389Cond_mono w A inf_le_right) _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Cond_sum {ι : Type*} (A : ι → Setoid Ω) (T : Finset ι) (C : Setoid Ω) :
    e389Cond w (T.inf A) C ≤ ∑ i ∈ T, e389Cond w (A i) C := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [e389Cond]
  | @insert i T hi ih =>
    rw [Finset.inf_insert, sum_insert hi]
    exact (e389Cond_subadd w _ _ _).trans (add_le_add_right ih _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Log_lower {u t : ℝ} (hu : |u| ≤ 1) (ht : |t| ≤ 1) :
    u / 4 * t - u ^ 2 / 8 ≤ Real.log (1 + u / 4 * t) := by
  have hp := mul_le_mul hu ht (abs_nonneg _) zero_le_one
  rw [← abs_mul, one_mul] at hp
  have hlo := (abs_le.mp hp).1
  have hsq := pow_le_pow_left₀ (abs_nonneg t) ht 2
  rw [sq_abs, one_pow] at hsq
  have hn := mul_le_mul_of_nonneg_left hsq (sq_nonneg u)
  have hh : 0 < 1 + u / 4 * t := by linarith
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hh)
  rw [le_sub_comm, ← one_div, div_le_iff₀ hh]
  nlinarith only [hn, mul_nonneg (sq_nonneg u) (show 0 ≤ 1 + u * t by linarith)]

                                                                       
                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Test [Nonempty Γ] (B : Setoid Ω) (a : Ω → Γ) (f : Ω → Γ → ℝ)
    (hobs : ∀ x y, B x y → f x = f y) (hb : ∀ x t, |f x t| ≤ 1)
    (hc : ∀ x, ∑ t, f x t = 0) :
    (∑ x, w.wt x * f x (a x)) ^ 2 ≤
      8 * (Real.log (Fintype.card Γ) - e389Cond w (Setoid.ker a) B) := by
  classical
  let u := ∑ x, w.wt x * f x (a x)
  let N := (Fintype.card Γ : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have hu : |u| ≤ 1 := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    rw [← w.total]
    refine sum_le_sum ?_
    intro x _
    rw [abs_mul, abs_of_pos (w.pos x)]
    exact mul_le_of_le_one_right (w.pos x).le (hb _ _)
  let q (x : Ω) (t : Γ) := (1 + u / 4 * f x t) / N
  have hq (x : Ω) (t : Γ) : 0 < q x t := by
    have hp := mul_le_mul hu (hb x t) (abs_nonneg _) zero_le_one
    rw [← abs_mul, one_mul] at hp
    exact div_pos (by linarith [(abs_le.mp hp).1]) hN
  have hqn (x : Ω) : ∑ t, q x t = 1 := by
    unfold q
    rw [← sum_div, sum_add_distrib, ← mul_sum, hc, mul_zero, add_zero, sum_const,
      card_univ, nsmul_eq_mul, mul_one]
    exact div_self hN.ne'
  have hqo (x y : Ω) (h : B x y) : q x = q y := by
    funext t
    unfold q
    rw [hobs _ _ h]
  let R (x : Ω) (t : Γ) := t = a x
  have hr (x : Ω) : e389Part (q x) (R x) = q x (a x) := by
    unfold e389Part R
    rw [sum_eq_single (a x)]
    · simp
    · intro t _ ht
      simp [ht]
    · simp
  have h := e389Score w (Setoid.ker a) B q R
    (fun _ _ _ hx hy => show a _ = a _ from Eq.trans (Eq.symm hx) hy)
    (fun x t => (hq x t).le) hqn hqo (fun x => by rw [hr]; exact hq _ _)
  have hs : ∑ x, w.wt x * (u / 4 * f x (a x) - u ^ 2 / 8 - Real.log N) ≤
      ∑ x, w.wt x * Real.log (e389Part (q x) (R x)) := by
    refine sum_le_sum ?_
    intro x _
    refine mul_le_mul_of_nonneg_left ?_ (w.pos x).le
    rw [hr]
    have hn := (div_pos_iff_of_pos_right hN).mp (hq x (a x))
    unfold q
    rw [Real.log_div hn.ne' hN.ne']
    exact sub_le_sub_right (e389Log_lower hu (hb _ _)) _
  simp_rw [mul_sub] at hs
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, w.total] at hs
  have he : ∑ x, w.wt x * (u / 4 * f x (a x)) = u / 4 * u := by
    conv_rhs => rhs; unfold u
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro x _
    ring
  rw [he] at hs
  change u ^ 2 ≤ 8 * (Real.log N - e389Cond w (Setoid.ker a) B)
  linarith only [h, hs]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Cond_swap (A B C : Setoid Ω) :
    e389Cond w A B - e389Cond w A (C ⊓ B) =
    e389Cond w C B - e389Cond w C (A ⊓ B) := by
  unfold e389Cond
  rw [inf_left_comm A C B]
  ring

                                                                      
                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Band {ι : Type*} (T : Finset ι) (Γ : ι → Type*)
    [∀ i, Fintype (Γ i)] [∀ i, Nonempty (Γ i)]
    (B C : Setoid Ω) (a : ∀ i, Ω → Γ i) (f : ∀ i, Ω → Γ i → ℝ)
    (hobs : ∀ i ∈ T, ∀ x y, (C ⊓ B) x y → f i x = f i y)
    (hb : ∀ i ∈ T, ∀ x t, |f i x t| ≤ 1) (hc : ∀ i ∈ T, ∀ x, ∑ t, f i x t = 0)
    (η : ℝ) (hind : ∑ i ∈ T, Real.log (Fintype.card (Γ i)) ≤
      e389Cond w (T.inf fun i => Setoid.ker (a i)) B + η) :
    ∑ i ∈ T, (∑ x, w.wt x * f i x (a i x)) ^ 2 ≤
      8 * (e389Cond w C B -
        e389Cond w C ((T.inf fun i => Setoid.ker (a i)) ⊓ B) + η) := by
  calc
    _ ≤ ∑ i ∈ T, 8 * (Real.log (Fintype.card (Γ i)) -
        e389Cond w (Setoid.ker (a i)) (C ⊓ B)) :=
      sum_le_sum fun i hi => e389Test w _ _ _ (hobs i hi) (hb i hi) (hc i hi)
    _ ≤ _ := by
      rw [← mul_sum, sum_sub_distrib, e389Cond_swap w C B]
      have h := e389Cond_sum w (fun i => Setoid.ker (a i)) T (C ⊓ B)
      linarith only [h, hind]

                                                                    
                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Split (C D B E G : Setoid Ω) (hD : C ≤ D) (hB : C ≤ B) :
    e389Cond w (E ⊓ G) C ≤ e389Cond w E D + e389Cond w G B :=
  (e389Cond_subadd w _ _ _).trans (add_le_add (e389Cond_mono w E hD) (e389Cond_mono w G hB))

                                                                    
                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Decrement {ι : Type*} (K : ℕ) (T : ℕ → Finset ι) (Γ : ι → Type*)
    [∀ i, Fintype (Γ i)] [∀ i, Nonempty (Γ i)]
    (B C : ℕ → Setoid Ω) (a : ∀ i, Ω → Γ i) (f : ℕ → ∀ i, Ω → Γ i → ℝ)
    (P η δ : ℕ → ℝ) (hP : ∀ k, 0 < P k) (hd : ∀ k, P (k + 1) = 2 * P k)
    (hobs : ∀ k < K, ∀ i ∈ T k, ∀ x y, (C k ⊓ B k) x y → f k i x = f k i y)
    (hb : ∀ k < K, ∀ i ∈ T k, ∀ x t, |f k i x t| ≤ 1)
    (hc : ∀ k < K, ∀ i ∈ T k, ∀ x, ∑ t, f k i x t = 0)
    (hind : ∀ k < K, ∑ i ∈ T k, Real.log (Fintype.card (Γ i)) ≤
      e389Cond w ((T k).inf fun i => Setoid.ker (a i)) (B k) + η k)
    (hsplit : ∀ k < K, e389Cond w (C (k + 1)) (B (k + 1)) ≤
      2 * (e389Cond w (C k) (((T k).inf fun i => Setoid.ker (a i)) ⊓ B k) + δ k)) :
    (∑ k ∈ range K, (∑ i ∈ T k, (∑ x, w.wt x * f k i x (a i x)) ^ 2) / P k) ≤
      8 * (e389Cond w (C 0) (B 0) / P 0 + ∑ k ∈ range K, (η k + δ k) / P k) := by
  let e (k : ℕ) := e389Cond w (C k) (B k) / P k
  calc
    _ ≤ ∑ k ∈ range K, 8 * ((e k - e (k + 1)) + (η k + δ k) / P k) := by
      refine sum_le_sum ?_
      intro k hk
      have h := mem_range.mp hk
      have h1 := e389Band w (T k) Γ (B k) (C k) a (f k)
        (hobs k h) (hb k h) (hc k h) _ (hind k h)
      unfold e
      rw [hd]
      have h2 := hsplit k h
      have hp := hP k
      field_simp
      linarith only [h1, h2]
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, sum_range_sub']
      have he : 0 ≤ e K := div_nonneg (e389Cond_nonneg w _ _) (hP _).le
      change 8 * _ ≤ 8 * (e 0 + _)
      exact mul_le_mul_of_nonneg_left (add_le_add_left (sub_le_self _ he) _) (by norm_num)

                                                                  
                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Absolute {ι : Type*} (K : ℕ) (T : ℕ → Finset ι)
    (P : ℕ → ℝ) (v : ι → ℝ) (d : ℕ → ι → ℝ) (A : ℝ)
    (hP : ∀ k, 0 < P k)
    (hv : ∀ k < K, ∀ i ∈ T k, 0 ≤ v i ∧ v i ≤ 1 / P k)
    (hd : (∑ k ∈ range K, (∑ i ∈ T k, d k i ^ 2) / P k) ≤ A) :
    (∑ k ∈ range K, ∑ i ∈ T k, v i * |d k i|) ^ 2 ≤
      (∑ k ∈ range K, ∑ i ∈ T k, v i) * A := by
  have hnon (k : ℕ) (hk : k ∈ range K) :
      0 ≤ ∑ i ∈ T k, v i := sum_nonneg fun i hi => (hv _ (mem_range.mp hk) i hi).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (sum_nonneg hnon))
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ hnon
    (fun k _ => div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (hP k).le) ?_
  intro k hk
  rw [sum_div]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i hi => (hv _ (mem_range.mp hk) i hi).1)
    (fun _ _ => div_nonneg (sq_nonneg _) (hP k).le) ?_
  intro i hi
  obtain ⟨h0,h1⟩ := hv _ (mem_range.mp hk) i hi
  rw [mul_pow, sq_abs, sq (v i), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h0
  simpa [div_eq_mul_inv, mul_comm] using
    (mul_le_mul_of_nonneg_right h1 (sq_nonneg (d k i)))

variable {Δ : Type*} [Fintype Δ]

                                                                      
                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389ResidueHit (r : Δ → Γ) (A : Ω → Δ → ℝ) (x : Ω) (t : Γ) (j : Δ) : ℝ := by
  classical
  exact (if t = r j then (Fintype.card Γ : ℝ) * A x j else 0) - A x j

                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389ResidueScore (r : Δ → Γ) (A : Ω → Δ → ℝ) (x : Ω) (t : Γ) : ℝ :=
  (∑ j, e389ResidueHit r A x t j) / (3 * (Fintype.card Δ : ℝ))

omit [Fintype Ω] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Residue_center (r : Δ → Γ) (A : Ω → Δ → ℝ) (x : Ω) :
    ∑ t, e389ResidueScore r A x t = 0 := by
  classical
  unfold e389ResidueScore
  rw [← sum_div, sum_comm]
  have h (j : Δ) : ∑ t, e389ResidueHit r A x t j = 0 := by
    unfold e389ResidueHit
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    simp
  simp [h]

omit [Fintype Ω] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Residue_obs (r : Δ → Γ) (A : Ω → Δ → ℝ) {x y : Ω} (h : A x = A y) :
    e389ResidueScore r A x = e389ResidueScore r A y := by
  funext t
  unfold e389ResidueScore e389ResidueHit
  rw [h]

omit [Fintype Ω] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Residue_bound [Nonempty Δ] (r : Δ → Γ) (A : Ω → Δ → ℝ)
    (hr : Function.Injective r) (hcard : Fintype.card Γ ≤ 2 * Fintype.card Δ)
    (hA : ∀ x j, |A x j| ≤ 1) (x : Ω) (t : Γ) :
    |e389ResidueScore r A x t| ≤ 1 := by
  classical
  have h1 : |∑ j, A x j| ≤ (Fintype.card Δ : ℝ) := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    simpa using sum_le_sum (s := univ) (fun j _ => hA x j)
  let g (j : Δ) := if t = r j then (Fintype.card Γ : ℝ) * A x j else 0
  have h2 : |∑ j, g j| ≤ (Fintype.card Γ : ℝ) := by
    by_cases h : ∃ j, t = r j
    · obtain ⟨j,hj⟩ := h
      rw [sum_eq_single j]
      · unfold g
        rw [ite_eq_left hj, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hA _ _)
      · intro i _ hi
        have hn : t ≠ r i := fun hti => hi (hr (hti.symm.trans hj))
        simp [g, hn]
      · simp
    · push Not at h
      simp [g,h]
  have hP : (0 : ℝ) < Fintype.card Δ := by positivity
  have hN : (Fintype.card Γ : ℝ) ≤ 2 * Fintype.card Δ := by exact_mod_cast hcard
  unfold e389ResidueScore e389ResidueHit
  rw [abs_div, abs_of_pos (by positivity : 0 < 3 * (Fintype.card Δ : ℝ)),
    div_le_iff₀ (by positivity), one_mul, sum_sub_distrib]
  refine le_trans (abs_sub _ _) ?_
  change |∑ j, g j| + |∑ j, A x j| ≤ _
  linarith only [h1,h2,hN]

                                                                        
                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Residue_translate [Nonempty Δ] (r : Δ → Γ) (A : Ω → Δ → ℝ)
    (a : Ω → Γ) (d ε : ℝ)
    (htrans : ∀ j, |(∑ x, w.wt x * e389ResidueHit r A x (a x) j) - d| ≤ ε) :
    |3 * (∑ x, w.wt x * e389ResidueScore r A x (a x)) - d| ≤ ε := by
  let D (j : Δ) := ∑ x, w.wt x * e389ResidueHit r A x (a x) j
  have hP : (0 : ℝ) < Fintype.card Δ := by positivity
  have he : 3 * (∑ x, w.wt x * e389ResidueScore r A x (a x)) - d =
      (∑ j, (D j - d)) / (Fintype.card Δ : ℝ) := by
    unfold e389ResidueScore D
    simp_rw [← mul_div_assoc, mul_sum]
    rw [← mul_sum, ← sum_div, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_comm]
    field_simp
  rw [he, abs_div, abs_of_pos hP, div_le_iff₀ hP]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  simpa [D, mul_comm] using sum_le_sum (s := univ) (fun j _ => htrans j)

                                                                     
                                                                      
                                                                       
                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Residue_decrement {ι : Type*} (K : ℕ) (T : ℕ → Finset ι)
    (Γ : ι → Type*) [∀ i, Fintype (Γ i)] [∀ i, Nonempty (Γ i)]
    (Δ : ℕ → Type*) [∀ k, Fintype (Δ k)] [∀ k, Nonempty (Δ k)]
    (B C : ℕ → Setoid Ω) (a : ∀ i, Ω → Γ i) (r : ∀ k i, Δ k → Γ i)
    (A : ∀ k, ι → Ω → Δ k → ℝ) (d : ℕ → ι → ℝ) (η δ : ℕ → ℝ) (ε : ℝ)
    (hd : ∀ k, Fintype.card (Δ (k + 1)) = 2 * Fintype.card (Δ k))
    (hr : ∀ k < K, ∀ i ∈ T k, Function.Injective (r k i))
    (hcard : ∀ k < K, ∀ i ∈ T k, Fintype.card (Γ i) ≤ 2 * Fintype.card (Δ k))
    (hobs : ∀ k < K, ∀ i ∈ T k, ∀ x y, (C k ⊓ B k) x y → A k i x = A k i y)
    (hb : ∀ k < K, ∀ i ∈ T k, ∀ x t, |A k i x t| ≤ 1)
    (hind : ∀ k < K, ∑ i ∈ T k, Real.log (Fintype.card (Γ i)) ≤
      e389Cond w ((T k).inf fun i => Setoid.ker (a i)) (B k) + η k)
    (hsplit : ∀ k < K, e389Cond w (C (k + 1)) (B (k + 1)) ≤
      2 * (e389Cond w (C k) (((T k).inf fun i => Setoid.ker (a i)) ⊓ B k) + δ k))
    (htrans : ∀ k < K, ∀ i ∈ T k, ∀ j,
      |(∑ x, w.wt x * e389ResidueHit (r k i) (A k i) x (a i x) j) - d k i| ≤ ε) :
    let L := ∑ k ∈ range K, ∑ i ∈ T k, (1 : ℝ) / Fintype.card (Γ i)
    (∑ k ∈ range K, ∑ i ∈ T k, (1 : ℝ) / Fintype.card (Γ i) * |d k i|) ^ 2 ≤
      2 * (L * ε) ^ 2 + 144 * L * (e389Cond w (C 0) (B 0) / Fintype.card (Δ 0) +
        ∑ k ∈ range K, (η k + δ k) / Fintype.card (Δ k)) := by
  intro L
  let P (k : ℕ) : ℝ := Fintype.card (Δ k)
  let v (i : ι) : ℝ := 1 / Fintype.card (Γ i)
  let f (k : ℕ) (i : ι) := e389ResidueScore (r k i) (A k i)
  let U (k : ℕ) (i : ι) := ∑ x, w.wt x * f k i x (a i x)
  let V := ∑ k ∈ range K, ∑ i ∈ T k, v i * |U k i|
  let D := ∑ k ∈ range K, ∑ i ∈ T k, v i * |d k i|
  let H := e389Cond w (C 0) (B 0) / P 0 + ∑ k ∈ range K, (η k + δ k) / P k
  have hP (k : ℕ) : 0 < P k := by unfold P; positivity
  have hd' (k : ℕ) : P (k+1) = 2 * P k := by unfold P; exact_mod_cast hd k
  have hv (k : ℕ) (hk : k < K) (i : ι) (hi : i ∈ T k) :
      0 ≤ v i ∧ v i ≤ 1 / P k := by
    unfold v P
    exact ⟨by positivity, one_div_le_one_div_of_le (hP k)
      (by exact_mod_cast Fintype.card_le_of_injective _ (hr k hk i hi))⟩
  have hu := e389Decrement w K T Γ B C a f P η δ hP hd'
    (fun k hk i hi x y h => e389Residue_obs _ _ (hobs k hk i hi x y h))
    (fun k hk i hi => e389Residue_bound _ _ (hr k hk i hi) (hcard k hk i hi) (hb k hk i hi))
    (fun _ _ _ _ => e389Residue_center _ _) hind hsplit
  have hv2 : V ^ 2 ≤ L * (8 * H) := e389Absolute K T P v U _ hP hv hu
  have hd0 : 0 ≤ D := by
    unfold D v
    positivity
  have hd1 : D ≤ 3 * V + L * ε := by
    change D ≤ 3 * V + (∑ k ∈ range K, ∑ i ∈ T k, v i) * ε
    unfold D V
    rw [mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_le_sum ?_
    intro k hk
    rw [mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_le_sum ?_
    intro i hi
    have ht : |3 * U k i - d k i| ≤ ε :=
      e389Residue_translate w _ _ _ _ _ (htrans k (mem_range.mp hk) i hi)
    have htt : |d k i| ≤ 3 * |U k i| + ε := by
      rw [abs_le] at ht ⊢
      constructor <;> linarith [le_abs_self (U k i), neg_le_abs (U k i)]
    have he := mul_le_mul_of_nonneg_left htt (hv k (mem_range.mp hk) i hi).1
    linarith only [he]
  change D ^ 2 ≤ 2 * (L * ε) ^ 2 + 144 * L * H
  refine (pow_le_pow_left₀ hd0 hd1 2).trans ?_
  nlinarith only [hv2, sq_nonneg (3 * V - L * ε)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389NegResidue (P p : ℕ) (j : Fin P) : ZMod p := -((j : ℕ) : ZMod p)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389NegResidue_inj {P p : ℕ} (h : P ≤ p) :
    Function.Injective (e389NegResidue P p) := by
  intro i j hij
  unfold e389NegResidue at hij
  have hv := congrArg ZMod.val (neg_injective hij)
  rw [ZMod.val_natCast_of_lt (i.isLt.trans_le h),
      ZMod.val_natCast_of_lt (j.isLt.trans_le h)] at hv
  exact Fin.ext hv

omit [Fintype Ω] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389ResidueHit_nat {P p : ℕ} [NeZero p] (A : Ω → Fin P → ℝ)
    (x : Ω) (n : ℕ) (j : Fin P) :
    e389ResidueHit (e389NegResidue P p) A x (n : ZMod p) j =
      ((if p ∣ n + j.val then (p : ℝ) else 0) - 1) * A x j := by
  classical
  have h : (n : ZMod p) = e389NegResidue P p j ↔ p ∣ n + j.val := by
    rw [e389NegResidue, eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  unfold e389ResidueHit
  rw [ZMod.card, sub_mul, one_mul]
  by_cases hh : p ∣ n + j.val
  · simp [hh, h.mpr hh]
  · simp [hh, mt h.mp hh]

variable {Λ Ω' : Type*} [Fintype Ω']

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389SideMass (b : Ω → Λ) (y : Λ) := e389Part w.wt fun x => b x = y

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389JointMass (a : Ω → Γ) (b : Ω → Λ) (y : Λ) (t : Γ) :=
  e389Part w.wt fun x => a x = t ∧ b x = y

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389Predict (a : Ω → Γ) (b : Ω → Λ) (y : Λ) (t : Γ) :=
  if e389SideMass w b y = 0 then (Fintype.card Γ : ℝ)⁻¹
  else e389JointMass w a b y t / e389SideMass w b y

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Predict_nonneg (a : Ω → Γ) (b : Ω → Λ) (y : Λ) (t : Γ) :
    0 ≤ e389Predict w a b y t := by
  unfold e389Predict
  split
  · positivity
  · exact div_nonneg (e389Part_nonneg _ _ fun x => (w.pos x).le)
      (e389Part_nonneg _ _ fun x => (w.pos x).le)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Predict_total [Nonempty Γ] (a : Ω → Γ) (b : Ω → Λ) (y : Λ) :
    ∑ t, e389Predict w a b y t = 1 := by
  classical
  unfold e389Predict
  by_cases he : e389SideMass w b y = 0
  · simp only [he, ite_true, sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  · simp only [he, ite_false, ← sum_div]
    refine Eq.trans ?_ (div_self he)
    congr 1
    unfold e389JointMass e389SideMass e389Part
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro x _
    rw [sum_eq_single (a x)]
    · by_cases h : b x = y <;> simp [h]
    · intro t _ ht
      simp [Ne.symm ht]
    · simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Predict_at (a : Ω → Γ) (b : Ω → Λ) (x : Ω) :
    e389Predict w a b (b x) (a x) =
      e389Mass w (Setoid.ker a ⊓ Setoid.ker b) x / e389Mass w (Setoid.ker b) x := by
  classical
  have hb : e389SideMass w b (b x) = e389Mass w (Setoid.ker b) x := by
    unfold e389SideMass e389Mass e389Part
    refine sum_congr rfl ?_
    intro y _
    have h : Setoid.ker b x y ↔ b y = b x := eq_comm
    by_cases hy : b y = b x <;> simp only [h, hy, ite_true, ite_false]
  have hj : e389JointMass w a b (b x) (a x) =
      e389Mass w (Setoid.ker a ⊓ Setoid.ker b) x := by
    unfold e389JointMass e389Mass e389Part
    refine sum_congr rfl ?_
    intro y _
    have h : (Setoid.ker a ⊓ Setoid.ker b) x y ↔ a y = a x ∧ b y = b x :=
      and_congr eq_comm eq_comm
    by_cases hy : a y = a x ∧ b y = b x <;> simp [h, hy]
  unfold e389Predict
  rw [hb, hj, ite_eq_right (e389Mass_pos w _ _).ne']

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Cond_predict (a : Ω → Γ) (b : Ω → Λ) :
    e389Cond w (Setoid.ker a) (Setoid.ker b) =
      ∑ x, w.wt x * (-Real.log (e389Predict w a b (b x) (a x))) := by
  rw [e389Cond_expand]
  refine sum_congr rfl ?_
  intro x _
  rw [e389Predict_at, ← Real.log_inv, inv_div]

                                                                   
                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389Near (v : E389Law Ω') (a : Ω → Γ) (b : Ω → Λ)
    (a' : Ω' → Γ) (b' : Ω' → Λ) (ε : ℝ) : Prop :=
  ∀ (M : ℝ) (F : Λ → Γ → ℝ), (∀ y t, |F y t| ≤ M) →
    (∑ x, v.wt x * F (b' x) (a' x)) ≤ (∑ x, w.wt x * F (b x) (a x)) + M * ε

                                                                         
                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Cond_cont [Nonempty Γ] (v : E389Law Ω') (a : Ω → Γ) (b : Ω → Λ)
    (a' : Ω' → Γ) (b' : Ω' → Λ) (ε δ : ℝ) (hδ : 0 < δ)
    (hnear : e389Near w v a b a' b' ε) :
    e389Cond v (Setoid.ker a') (Setoid.ker b') ≤
      e389Cond w (Setoid.ker a) (Setoid.ker b) + δ +
        Real.log ((1 + δ) * (Fintype.card Γ : ℝ) / δ) * ε := by
  classical
  let N := (Fintype.card Γ : ℝ)
  have hN : 0 < N := by unfold N; positivity
  let q (y : Λ) (t : Γ) := (e389Predict w a b y t + δ / N) / (1 + δ)
  have hq (y : Λ) (t : Γ) : 0 < q y t :=
    div_pos (add_pos_of_nonneg_of_pos (e389Predict_nonneg w a b y t)
      (div_pos hδ hN)) (by positivity)
  have hqn (y : Λ) : ∑ t, q y t = 1 := by
    unfold q
    rw [← sum_div, sum_add_distrib, e389Predict_total, sum_const, card_univ, nsmul_eq_mul]
    change (1 + N * (δ / N)) / (1 + δ) = 1
    field_simp
  let M := Real.log ((1 + δ) * N / δ)
  let F (y : Λ) (t : Γ) := -Real.log (q y t)
  have hF (y : Λ) (t : Γ) : |F y t| ≤ M := by
    have hu : q y t ≤ 1 :=
      (single_le_sum (f := q y) (fun j _ => (hq y j).le) (mem_univ t)).trans (hqn y).le
    unfold F M
    rw [abs_of_nonneg (neg_nonneg.mpr (Real.log_nonpos (hq _ _).le hu)), ← Real.log_inv]
    refine Real.log_le_log (inv_pos.mpr (hq _ _)) ?_
    rw [← one_div, div_le_iff₀ (hq _ _)]
    unfold q
    have hp := e389Predict_nonneg w a b y t
    field_simp
    nlinarith only [mul_nonneg hN.le hp]
  have hs : e389Cond v (Setoid.ker a') (Setoid.ker b') ≤
      ∑ x, v.wt x * F (b' x) (a' x) := by
    let R (x : Ω') (t : Γ) := t = a' x
    have hr (x : Ω') : e389Part (q (b' x)) (R x) = q (b' x) (a' x) := by
      unfold e389Part R
      rw [sum_eq_single (a' x)]
      · simp
      · intro t _ ht
        simp [ht]
      · simp
    have ht := e389Score v (Setoid.ker a') (Setoid.ker b') (fun x => q (b' x)) R
      (fun _ _ _ hx hy => show a' _ = a' _ from Eq.trans (Eq.symm hx) hy)
      (fun x t => (hq (b' x) t).le) (fun x => hqn (b' x))
      (fun _ _ h => congrArg q h) (fun x => by rw [hr]; exact hq _ _)
    simpa only [hr, F, mul_neg, sum_neg_distrib] using ht
  refine (hs.trans (hnear M F hF)).trans (add_le_add_left ?_ _)
  rw [e389Cond_predict]
  have he : δ = ∑ x, w.wt x * δ := by rw [← sum_mul, w.total, one_mul]
  conv_rhs => rhs; rw [he]
  rw [← sum_add_distrib]
  refine sum_le_sum ?_
  intro x _
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (w.pos x).le
  have hp : 0 < e389Predict w a b (b x) (a x) := by
    rw [e389Predict_at]
    exact div_pos (e389Mass_pos w _ _) (e389Mass_pos w _ _)
  have hlo : Real.log (e389Predict w a b (b x) (a x) / (1 + δ)) ≤
      Real.log (q (b x) (a x)) := by
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  rw [Real.log_div hp.ne' (by positivity)] at hlo
  unfold F
  linarith only [hlo, Real.log_le_sub_one_of_pos (show 0 < 1 + δ by positivity)]

                                                                         
                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389Uniform (Γ : Type*) [Fintype Γ] [Nonempty Γ] : E389Law (Ω × Γ) where
  wt x := w.wt x.1 / Fintype.card Γ
  pos x := div_pos (w.pos _) (by positivity)
  total := by
    rw [Fintype.sum_prod_type]
    refine Eq.trans ?_ w.total
    refine sum_congr rfl ?_
    intro x _
    change (∑ _y : Γ, w.wt x / (Fintype.card Γ : ℝ)) = _
    rw [sum_const, card_univ, nsmul_eq_mul]
    have h : (0 : ℝ) < Fintype.card Γ := by positivity
    field_simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Uniform_cond (Γ : Type*) [Fintype Γ] [Nonempty Γ] (b : Ω → Λ) :
    e389Cond (e389Uniform w Γ) (Setoid.ker Prod.snd) (Setoid.ker (fun x => b x.1)) =
      Real.log (Fintype.card Γ) := by
  classical
  let B : Ω × Γ → Λ := fun x => b x.1
  let U := e389Uniform w Γ
  let N := (Fintype.card Γ : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have h1 (x : Ω × Γ) : e389Mass U (Setoid.ker B) x =
      e389Mass w (Setoid.ker b) x.1 := by
    unfold e389Mass e389Part
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl ?_
    intro y _
    by_cases h : b x.1 = b y
    · simp [Setoid.ker_def, U, B, e389Uniform, h]
      change N * (w.wt y / N) = w.wt y
      field_simp
    · simp [Setoid.ker_def, B, h]
  have h2 (x : Ω × Γ) : e389Mass U (Setoid.ker Prod.snd ⊓ Setoid.ker B) x =
      e389Mass w (Setoid.ker b) x.1 / N := by
    unfold e389Mass e389Part
    rw [Fintype.sum_prod_type, sum_div]
    refine sum_congr rfl ?_
    intro y _
    have h (t : Γ) : (Setoid.ker Prod.snd ⊓ Setoid.ker B) x (y,t) ↔
        x.2 = t ∧ b x.1 = b y := Iff.rfl
    rw [sum_eq_single x.2]
    · by_cases he : b x.1 = b y <;> simp [h, he, U, e389Uniform, N]
    · intro t _ ht
      simp [h, Ne.symm ht]
    · simp
  have hpred (x : Ω × Γ) : e389Predict U Prod.snd B (B x) x.2 = N⁻¹ := by
    rw [e389Predict_at, h1, h2]
    have hp := e389Mass_pos w (Setoid.ker b) x.1
    field_simp
  change e389Cond U (Setoid.ker Prod.snd) (Setoid.ker B) = Real.log N
  rw [e389Cond_predict]
  simp_rw [hpred, Real.log_inv, neg_neg]
  rw [← sum_mul, U.total, one_mul]

                                                                  
                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Uniform_defect [Nonempty Γ] (v : E389Law Ω') (a : Ω → Γ) (b : Ω → Λ)
    (b' : Ω' → Λ) (ε δ : ℝ) (hδ : 0 < δ)
    (hnear : e389Near w (e389Uniform v Γ) a b Prod.snd (fun x => b' x.1) ε) :
    Real.log (Fintype.card Γ) ≤ e389Cond w (Setoid.ker a) (Setoid.ker b) + δ +
      Real.log ((1 + δ) * (Fintype.card Γ : ℝ) / δ) * ε := by
  have he := e389Cond_cont w _ _ _ _ _ _ _ hδ hnear
  rwa [e389Uniform_cond] at he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Joint_defect {ι : Type*} [DecidableEq ι] (T : Finset ι) (Γ : ι → Type*)
    [∀ i, Fintype (Γ i)] [∀ i, Nonempty (Γ i)]
    (v : E389Law Ω') (a : ∀ i, Ω → Γ i) (b : Ω → Λ) (b' : Ω' → Λ)
    (ε δ : ℝ) (hδ : 0 < δ)
    (hnear : e389Near w (e389Uniform v (∀ i : T, Γ i))
      (fun x (i : T) => a i x) b Prod.snd (fun x => b' x.1) ε) :
    ∑ i ∈ T, Real.log (Fintype.card (Γ i)) ≤
      e389Cond w (T.inf fun i => Setoid.ker (a i)) (Setoid.ker b) +
        (δ + Real.log ((1 + δ) * (∏ i ∈ T, (Fintype.card (Γ i) : ℝ)) / δ) * ε) := by
  have h := e389Uniform_defect w _ _ _ _ _ _ hδ hnear
  have he : Setoid.ker (fun x (i : T) => a i x) =
      T.inf fun i => Setoid.ker (a i) := by
    refine le_antisymm (Finset.le_inf ?_) ?_
    · intro i hi x y hxy
      exact congrFun (show (fun j : T => a j x) = fun j : T => a j y from hxy) ⟨i,hi⟩
    · intro x y hxy
      apply funext
      intro i
      have hh : (T.inf fun j => Setoid.ker (a j)) ≤ Setoid.ker (a i) :=
        Finset.inf_le i.property
      exact hh hxy
  have hn : (Fintype.card (∀ i : T, Γ i) : ℝ) =
      ∏ i ∈ T, (Fintype.card (Γ i) : ℝ) := by
    rw [Fintype.card_pi, show (Finset.univ : Finset T) = T.attach by rfl,
      Finset.prod_attach T (fun i => Fintype.card (Γ i)), Nat.cast_prod]
  rw [hn, he, add_assoc, Real.log_prod (fun i _ => by positivity)] at h
  exact h

                                                                      
                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Cond_coarsen {A C B : Setoid Ω} (h : C ⊓ B ≤ A) :
    e389Cond w A B ≤ e389Cond w C B := by
  unfold e389Cond
  exact sub_le_sub_right (e389H_anti w (le_inf h inf_le_right)) _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Cond_card [Nonempty Γ] (a : Ω → Γ) (B : Setoid Ω) :
    e389Cond w (Setoid.ker a) B ≤ Real.log (Fintype.card Γ) := by
  classical
  let q (_x : Ω) (_t : Γ) := (Fintype.card Γ : ℝ)⁻¹
  let R (x : Ω) (t : Γ) := t = a x
  have hr (x : Ω) : e389Part (q x) (R x) = (Fintype.card Γ : ℝ)⁻¹ := by
    unfold e389Part R q
    rw [sum_eq_single (a x)]
    · simp
    · intro t _ ht
      simp [ht]
    · simp
  have hn (x : Ω) : ∑ t, q x t = 1 := by
    unfold q
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]
  have ht := e389Score w (Setoid.ker a) B q R
    (fun _ _ _ hx hy => show a _ = a _ from Eq.trans (Eq.symm hx) hy)
    (fun _ _ => by unfold q; positivity) hn
    (fun _ _ _ => rfl) (fun x => by rw [hr]; positivity)
  simp_rw [hr, Real.log_inv] at ht
  rwa [← sum_mul, w.total, one_mul, neg_neg] at ht

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Cond_code [Nonempty Γ] (a : Ω → Γ) (A B : Setoid Ω)
    (h : ∀ x y, a x = a y → B x y → A x y) :
    e389Cond w A B ≤ Real.log (Fintype.card Γ) :=
  (e389Cond_coarsen w (C := Setoid.ker a)
    (fun x y he => h x y he.1 he.2)).trans (e389Cond_card w a B)
end
end

                   
section
                                                                    
                                                                        
                                            

open Finset

noncomputable section

variable {ι : Type*}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389Coef (f : Finset ι → ℝ) (s : Finset ι) :=
  ∑ t ∈ s.powerset, (-1 : ℝ) ^ (s.card - t.card) * f t

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389Trunc (R : ℕ) (f : Finset ι → ℝ) (s : Finset ι) :=
  ∑ t ∈ s.powerset, if t.card < R then e389Coef f t else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Coef_bound (f : Finset ι → ℝ) (M : ℝ) (h : ∀ t, |f t| ≤ M) (s : Finset ι) :
    |e389Coef f s| ≤ (2 : ℝ) ^ s.card * M := by
  unfold e389Coef
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _t ∈ s.powerset, M := by
      refine sum_le_sum ?_
      intro t _
      simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using h t
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_powerset]; push_cast; rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Coef_insert [DecidableEq ι] (f : Finset ι → ℝ)
    {i : ι} {s : Finset ι} (hi : i ∉ s) :
    e389Coef f (insert i s) = e389Coef (fun t => f (insert i t) - f t) s := by
  unfold e389Coef
  rw [sum_powerset_insert hi, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro t ht
  have hts := mem_powerset.mp ht
  have hit : i ∉ t := fun h => hi (hts h)
  have hcard := card_le_card hts
  rw [card_insert_of_notMem hi, card_insert_of_notMem hit,
    Nat.succ_sub_succ_eq_sub, show s.card + 1 - t.card = s.card - t.card + 1 by omega, pow_succ]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Trunc_insert [DecidableEq ι] (R : ℕ) (f : Finset ι → ℝ)
    {i : ι} {s : Finset ι} (hi : i ∉ s) :
    e389Trunc (R + 1) f (insert i s) = e389Trunc (R + 1) f s +
      e389Trunc R (fun t => f (insert i t) - f t) s := by
  unfold e389Trunc
  rw [sum_powerset_insert hi]
  congr 1
  refine sum_congr rfl ?_
  intro t ht
  have hit : i ∉ t := fun h => hi (mem_powerset.mp ht h)
  simp only [card_insert_of_notMem hit, Nat.add_lt_add_iff_right, e389Coef_insert f hit]

                                                                       
                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Trunc_error (s : Finset ι) (R : ℕ) (f : Finset ι → ℝ) (M : ℝ)
    (h : ∀ t, |f t| ≤ M) :
    |f s - e389Trunc R f s| ≤ (2 : ℝ) ^ R * M * (s.card.choose R : ℝ) := by
  classical
  induction s using Finset.induction_on generalizing R f M with
  | empty =>
    cases R with
    | zero => simpa [e389Trunc] using h ∅
    | succ r => simp [e389Trunc,e389Coef]
  | @insert i s hi ih =>
    cases R with
    | zero => simpa [e389Trunc] using h (insert i s)
    | succ r =>
      let g (t : Finset ι) := f (insert i t) - f t
      have hg (t : Finset ι) : |g t| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith only [h (insert i t),h t])
      have h1 := ih (r+1) f M h
      have h2 := ih r g (2 * M) hg
      rw [e389Trunc_insert r f hi, card_insert_of_notMem hi, Nat.choose_succ_succ]
      have he : f (insert i s) - (e389Trunc (r + 1) f s + e389Trunc r g s) =
          (f s - e389Trunc (r+1) f s) + (g s - e389Trunc r g s) := by
        unfold g
        ring
      rw [he]
      refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
      push_cast
      rw [pow_succ]
      exact le_of_eq (by ring)

variable [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389Small (U : Finset ι) (R : ℕ) := (range R).biUnion fun j => powersetCard j U

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Small_mem {U t : Finset ι} {R : ℕ} :
    t ∈ e389Small U R ↔ t ⊆ U ∧ t.card < R := by
  simp [e389Small, mem_powersetCard]
  exact and_comm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Small_card (U : Finset ι) (R : ℕ) :
    (e389Small U R).card ≤ R * (U.card + 1) ^ R := by
  unfold e389Small
  refine (card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ _j ∈ range R, (U.card + 1) ^ R := by
      refine sum_le_sum ?_
      intro j hj
      rw [card_powersetCard]
      have h := mem_range.mp hj
      exact (Nat.choose_le_pow _ _).trans
        ((Nat.pow_le_pow_left (Nat.le_succ _) j).trans
          (Nat.pow_le_pow_right (by omega) h.le))
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Trunc_subset (U s : Finset ι) (R : ℕ) (f : Finset ι → ℝ) (h : s ⊆ U) :
    e389Trunc R f s = ∑ t ∈ e389Small U R, if t ⊆ s then e389Coef f t else 0 := by
  unfold e389Trunc
  rw [← sum_filter, ← sum_filter]
  congr 1
  ext t
  simp only [mem_filter, mem_powerset, e389Small_mem]
  exact ⟨fun ht => ⟨⟨ht.1.trans h, ht.2⟩, ht.1⟩,fun ht => ⟨ht.2, ht.1.2⟩⟩

variable {Ω Γ : Type*} [Fintype Ω] [DecidableEq Γ]

                                                                   
                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389Cylinder (w : Ω → ℝ) (a : Ω → Γ) (H : Ω → Finset ι) (c : Γ) (s : Finset ι) :=
  ∑ x, if a x = c ∧ s ⊆ H x then w x else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Trunc_sum [Fintype Γ] (w : Ω → ℝ) (a : Ω → Γ) (H : Ω → Finset ι)
    (U : Finset ι) (R : ℕ) (F : Γ → Finset ι → ℝ) (hU : ∀ x, H x ⊆ U) :
    (∑ x, w x * e389Trunc R (F (a x)) (H x)) =
    ∑ c, ∑ s ∈ e389Small U R, e389Coef (F c) s * e389Cylinder w a H c s := by
  unfold e389Cylinder
  simp_rw [mul_sum]
  conv_rhs =>
    arg 2
    ext c
    rw [sum_comm]
  rw [sum_comm (s := (univ : Finset Γ))]
  refine sum_congr rfl ?_
  intro x _
  rw [sum_eq_single (a x)]
  · rw [e389Trunc_subset U _ R _ (hU x), mul_sum]
    refine sum_congr rfl ?_
    intro s _
    by_cases h : s ⊆ H x <;> simp [h, mul_comm]
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389Tail (w : Ω → ℝ) (H : Ω → Finset ι) (R : ℕ) :=
  ∑ x, w x * ((H x).card.choose R : ℝ)

omit [DecidableEq ι] [DecidableEq Γ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Trunc_mean_error (w : Ω → ℝ) (a : Ω → Γ) (H : Ω → Finset ι)
    (R : ℕ) (F : Γ → Finset ι → ℝ) (M : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hF : ∀ c s, |F c s| ≤ M) :
    |(∑ x, w x * F (a x) (H x)) - ∑ x, w x * e389Trunc R (F (a x)) (H x)| ≤
      2 ^ R * M * e389Tail w H R := by
  unfold e389Tail
  rw [← sum_sub_distrib, mul_sum]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
  intro x _
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw x)]
  refine (mul_le_mul_of_nonneg_left (e389Trunc_error _ _ _ _ (hF (a x))) (hw x)).trans ?_
  exact le_of_eq (by ring)

variable {Ω' : Type*} [Fintype Ω'] [Fintype Γ]

                                                                     
                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Tail_sum (w : Ω → ℝ) (a : Ω → Γ) (H : Ω → Finset ι)
    (U : Finset ι) (R : ℕ) (hU : ∀ x, H x ⊆ U) :
    e389Tail w H R = ∑ c, ∑ s ∈ powersetCard R U, e389Cylinder w a H c s := by
  unfold e389Tail e389Cylinder
  conv_rhs =>
    arg 2
    ext c
    rw [sum_comm]
  rw [sum_comm (s := (univ : Finset Γ))]
  refine sum_congr rfl ?_
  intro x _
  rw [sum_eq_single (a x)]
  · simp only [true_and, eq_self]
    rw [← sum_filter]
    have he : {s ∈ powersetCard R U | s ⊆ H x} = powersetCard R (H x) := by
      ext s
      simp only [mem_filter, mem_powersetCard]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (hU x),h.2⟩,h.1⟩⟩
    rw [he, sum_const, nsmul_eq_mul, card_powersetCard, mul_comm]
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Tail_compare (w : Ω → ℝ) (v : Ω' → ℝ) (a : Ω → Γ) (b : Ω' → Γ)
    (H : Ω → Finset ι) (G : Ω' → Finset ι) (U : Finset ι) (R : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε) (hU : ∀ x, H x ⊆ U) (hV : ∀ y, G y ⊆ U)
    (hc : ∀ c s, s ⊆ U → s.card ≤ R →
      |e389Cylinder w a H c s - e389Cylinder v b G c s| ≤ ε) :
    e389Tail w H R ≤ e389Tail v G R +
      (Fintype.card Γ : ℝ) * ((U.card : ℝ) + 1) ^ R * ε := by
  rw [e389Tail_sum w a H U R hU, e389Tail_sum v b G U R hV, ← sub_le_iff_le_add',
    ← sum_sub_distrib]
  calc
    _ ≤ ∑ _c : Γ, ∑ _s ∈ powersetCard R U, ε := by
      refine sum_le_sum ?_
      intro c _
      rw [← sum_sub_distrib]
      refine sum_le_sum ?_
      intro s hs
      obtain ⟨hsu,hse⟩ := mem_powersetCard.mp hs
      exact (le_abs_self _).trans (hc c s hsu hse.le)
    _ ≤ _ := by
      rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ, card_powersetCard,
        ← mul_assoc]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hε
      exact_mod_cast (Nat.choose_le_pow U.card R).trans (Nat.pow_le_pow_left (Nat.le_succ _) R)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Trunc_compare (w : Ω → ℝ) (v : Ω' → ℝ) (a : Ω → Γ) (b : Ω' → Γ)
    (H : Ω → Finset ι) (G : Ω' → Finset ι) (U : Finset ι) (R : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε) (hU : ∀ x, H x ⊆ U) (hV : ∀ y, G y ⊆ U)
    (hc : ∀ c s, s ⊆ U → s.card ≤ R →
      |e389Cylinder w a H c s - e389Cylinder v b G c s| ≤ ε)
    (F : Γ → Finset ι → ℝ) (M : ℝ) (hM : 0 ≤ M) (hF : ∀ c s, |F c s| ≤ M) :
    |(∑ x, w x * e389Trunc R (F (a x)) (H x)) -
      ∑ y, v y * e389Trunc R (F (b y)) (G y)| ≤
      (Fintype.card Γ : ℝ) * (R * ((U.card : ℝ) + 1) ^ R) * (2 ^ R * M * ε) := by
  rw [e389Trunc_sum w a H U R F hU, e389Trunc_sum v b G U R F hV,
    ← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _c : Γ, ∑ _s ∈ e389Small U R, 2 ^ R * M * ε := by
      refine sum_le_sum ?_
      intro c _
      rw [← sum_sub_distrib]
      refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
      intro s hs
      obtain ⟨hsu,hse⟩ := e389Small_mem.mp hs
      rw [← mul_sub, abs_mul]
      have hbound : |e389Coef (F c) s| ≤ (2 : ℝ) ^ R * M :=
        (e389Coef_bound _ _ (hF c) s).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hse.le) hM)
      exact mul_le_mul hbound (hc _ _ hsu hse.le) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (by positivity)
      exact_mod_cast e389Small_card U R

                                                                   
                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Tail_exp (w : Ω → ℝ) (a : Ω → Γ) (H : Ω → Finset ι)
    (U : Finset ι) (R : ℕ) (hU : ∀ x, H x ⊆ U) (intensity : ι → ℝ) (hintensity : ∀ i, 0 ≤ intensity i)
    (hprod : ∀ s ∈ powersetCard R U, (∑ c, e389Cylinder w a H c s) ≤ ∏ i ∈ s, intensity i) :
    e389Tail w H R ≤ Real.exp (8 * ∑ i ∈ U, intensity i) / 8 ^ R := by
  rw [e389Tail_sum w a H U R hU, sum_comm, le_div_iff₀ (by positivity), mul_comm, mul_sum]
  calc
    _ ≤ ∑ s ∈ powersetCard R U, ∏ i ∈ s, 8 * intensity i := by
      refine sum_le_sum ?_
      intro s hs
      rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hs).2]
      exact mul_le_mul_of_nonneg_left (hprod s hs) (by positivity)
    _ ≤ ∑ s ∈ U.powerset, ∏ i ∈ s, 8 * intensity i :=
      sum_le_sum_of_subset_of_nonneg
        (fun _ hs => mem_powerset.mpr (mem_powersetCard.mp hs).1)
        (fun _ _ _ => prod_nonneg (fun i _ => mul_nonneg (by norm_num) (hintensity i)))
    _ ≤ _ := by
      rw [← prod_one_add, mul_sum]
      exact Real.prod_one_add_le_exp_sum _ (fun i => mul_nonneg (by norm_num) (hintensity i))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389SparseError (N D R : ℕ) (ε L : ℝ) : ℝ :=
  2 ^ R * (2 * (Real.exp (8 * L) / 8 ^ R) + (N : ℝ) * (R + 1 : ℝ) * (D + 1 : ℝ) ^ R * ε)

                                                                     
                                                                         
                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Sparse_compare (w : Ω → ℝ) (v : Ω' → ℝ) (a : Ω → Γ) (b : Ω' → Γ)
    (H : Ω → Finset ι) (G : Ω' → Finset ι) (U : Finset ι) (R : ℕ) (ε : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (hε : 0 ≤ ε) (hU : ∀ x, H x ⊆ U) (hV : ∀ y, G y ⊆ U)
    (hc : ∀ c s, s ⊆ U → s.card ≤ R →
      |e389Cylinder w a H c s - e389Cylinder v b G c s| ≤ ε)
    (intensity : ι → ℝ) (hintensity : ∀ i, 0 ≤ intensity i)
    (hprod : ∀ s ∈ powersetCard R U, (∑ c, e389Cylinder v b G c s) ≤ ∏ i ∈ s, intensity i)
    (F : Γ → Finset ι → ℝ) (M : ℝ) (hM : 0 ≤ M) (hF : ∀ c s, |F c s| ≤ M) :
    |(∑ x, w x * F (a x) (H x)) - ∑ y, v y * F (b y) (G y)| ≤
      M * e389SparseError (Fintype.card Γ) U.card R ε (∑ i ∈ U, intensity i) := by
  let A := ∑ x, w x * e389Trunc R (F (a x)) (H x)
  let B := ∑ y, v y * e389Trunc R (F (b y)) (G y)
  have ha := e389Trunc_mean_error w a H R F M hw hF
  have hb := e389Trunc_mean_error v b G R F M hv hF
  have hd := e389Trunc_compare w v a b H G U R ε hε hU hV hc F M hM hF
  have h1 := e389Tail_compare w v a b H G U R ε hε hU hV hc
  have h2 := e389Tail_exp v b G U R hV intensity hintensity hprod
  have h1' := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 ^ R * M by positivity)
  have h2' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 ^ R * M by positivity)
  have he : |(∑ x, w x * F (a x) (H x)) - ∑ y, v y * F (b y) (G y)| ≤
      (|(∑ x, w x * F (a x) (H x)) - A| + |A - B|) +
      |(∑ y, v y * F (b y) (G y)) - B| := by
    rw [abs_sub_comm (∑ y, v y * F (b y) (G y)) B]
    exact (abs_sub_le _ B _).trans (add_le_add_left (abs_sub_le _ A _) _)
  refine he.trans ?_
  unfold A B e389SparseError
  linarith only [ha,hb,hd,h1',h2']

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389Saw (d r n : ℕ) : ℝ := ((r - (n : ZMod d)).val : ℝ) / d

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Saw_bound {d : ℕ} (hd : 0 < d) (r n : ℕ) :
    0 ≤ e389Saw d r n ∧ e389Saw d r n ≤ 1 := by
  have : NeZero d := ⟨hd.ne'⟩
  unfold e389Saw
  exact ⟨by positivity, (div_le_one (by positivity)).mpr
    (by exact_mod_cast (ZMod.val_lt _).le)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Saw_diff {d : ℕ} (hd : 0 < d) (r n : ℕ) :
    e389Saw d r (n+1) - e389Saw d r n =
      (if n ≡ r [MOD d] then (1 : ℝ) else 0) - 1 / d := by
  have : NeZero d := ⟨hd.ne'⟩
  unfold e389Saw
  rw [Nat.cast_add, Nat.cast_one, ← sub_sub]
  by_cases h : n ≡ r [MOD d]
  · have he := (ZMod.natCast_eq_natCast_iff n r d).mpr h
    rw [ite_eq_left h, he, sub_self, zero_sub, ZMod.val_zero, Nat.cast_zero, zero_div, sub_zero]
    have hv : (-1 : ZMod d).val + 1 = d := by
      cases d with
      | zero => omega
      | succ k => rw [ZMod.val_neg_one]
    have hv' : ((-1 : ZMod d).val : ℝ) + 1 = d := by exact_mod_cast hv
    field_simp
    linarith
  · have hne : (r : ZMod d) - (n : ZMod d) ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm (mt (ZMod.natCast_eq_natCast_iff _ _ _).mp h))
    have hv : 0 < ((r : ZMod d) - (n : ZMod d)).val :=
      Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp hne)
    have hd' := ZMod.val_lt ((r : ZMod d) - (n : ZMod d))
    have h1 : (1 : ZMod d).val = 1 := ZMod.val_one'' (by omega)
    rw [ite_eq_right h, ZMod.val_sub (show (1 : ZMod d).val ≤
      ((r : ZMod d) - (n : ZMod d)).val by omega), h1,
      Nat.cast_sub hv, Nat.cast_one]
    ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Weighted_diff (K : ℕ) (w g : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hdec : Antitone w) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) :
    -(w 0 * g 0) ≤ ∑ i ∈ range K, w i * (g (i+1) - g i) ∧
      (∑ i ∈ range K, w i * (g (i+1) - g i)) ≤ w 0 * (1 - g 0) := by
  induction K generalizing w g with
  | zero =>
    rw [range_zero, sum_empty]
    exact ⟨neg_nonpos.mpr (mul_nonneg (hw _) (hg _).1),
      mul_nonneg (hw _) (sub_nonneg.mpr (hg _).2)⟩
  | succ k ih =>
    have h := ih (fun i => w (i+1)) (fun i => g (i+1)) (fun _ => hw _)
      (fun _ _ h => hdec (Nat.add_le_add_right h _)) (fun _ => hg _)
    rw [sum_range_succ']
    have hh := hdec (show 0 ≤ 1 by omega)
    simp only [zero_add] at h ⊢
    constructor
    · linarith only [h.1,mul_le_mul_of_nonneg_right hh (hg 1).1]
    · linarith only [h.2,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (hg 1).2)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Weighted_mod {d : ℕ} (hd : 0 < d) (K n r : ℕ) (w : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hdec : Antitone w) (hn : ∑ i ∈ range K, w i = 1) :
    |(∑ i ∈ range K, if n+i ≡ r [MOD d] then w i else 0) - 1 / d| ≤ w 0 := by
  let g (i : ℕ) := e389Saw d r (n+i)
  have h := e389Weighted_diff K w g hw hdec (fun i => e389Saw_bound hd _ _)
  have he : (∑ i ∈ range K, if n+i ≡ r [MOD d] then w i else 0) - 1 / d =
      ∑ i ∈ range K, w i * (g (i+1) - g i) := by
    conv_lhs => rhs; rw [← one_mul (1 / (d : ℝ))]
    conv_lhs => rhs; lhs; rw [← hn]
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro i _
    unfold g
    rw [← add_assoc, e389Saw_diff hd, mul_sub]
    by_cases h' : n+i ≡ r [MOD d] <;> simp [h']
  rw [he, abs_le]
  have h0 := e389Saw_bound hd r (n+0)
  change 0 ≤ g 0 ∧ g 0 ≤ 1 at h0
  constructor
  · exact (neg_le_neg (mul_le_of_le_one_right (hw _) h0.2)).trans h.1
  · exact h.2.trans (mul_le_of_le_one_right (hw _) (sub_le_self _ h0.1))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Complete_mod {d D : ℕ} (hd : 0 < d) (hD : 0 < D) (h : d ∣ D) (r : ℕ) :
    (∑ i ∈ range D, if i ≡ r [MOD d] then (1 : ℝ) / D else 0) = 1 / d := by
  have ht := sum_range_sub (e389Saw d r) D
  have he : e389Saw d r D = e389Saw d r 0 := by
    simp [e389Saw, (ZMod.natCast_eq_zero_iff D d).mpr h]
  rw [he, sub_self] at ht
  simp_rw [e389Saw_diff hd] at ht
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sub_eq_zero] at ht
  calc
    _ = (∑ i ∈ range D, if i ≡ r [MOD d] then (1 : ℝ) else 0) / D := by
      rw [sum_div]
      refine sum_congr rfl ?_
      intro i _
      split <;> simp
    _ = _ := by rw [ht]; field_simp

omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Coprime_iff (s : Finset ι) (q : ι → ℕ)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (q i).Coprime (q j)) (a b : ℕ) :
    a ≡ b [MOD ∏ i ∈ s, q i] ↔ ∀ i ∈ s, a ≡ b [MOD q i] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | @insert i s hi ih =>
    have hp : (q i).Coprime (∏ j ∈ s, q j) :=
      Nat.coprime_prod_right_iff.mpr fun j hj =>
        hc i (mem_insert_self _ _) j (mem_insert_of_mem hj) (fun h => hi (h.symm ▸ hj))
    have hr := ih (fun x hx y hy => hc x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
    rw [prod_insert hi, ← Nat.modEq_and_modEq_iff_modEq_mul hp, hr]
    simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389Hits (U : Finset ι) (q t : ι → ℕ) (n : ℕ) :=
  U.filter fun i => n ≡ t i [MOD q i]

omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Hits_congruence (U s : Finset ι) (q t : ι → ℕ)
    (hc : ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
      ∀ n : ℕ, n ≡ t i [MOD q i] → n ≡ t j [MOD q j] → (q i).Coprime (q j))
    {z : ℕ} (hz : s ⊆ e389Hits U q t z) (n : ℕ) :
    s ⊆ e389Hits U q t n ↔ n ≡ z [MOD ∏ i ∈ s, q i] := by
  have hp (i : ι) (hi : i ∈ s) : i ∈ U ∧ z ≡ t i [MOD q i] :=
    mem_filter.mp (hz hi)
  have hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (q i).Coprime (q j) :=
    fun i hi j hj h => hc i (hp i hi).1 j (hp j hj).1 h z (hp i hi).2 (hp j hj).2
  rw [e389Coprime_iff s q hd]
  constructor
  · intro hn i hi
    exact (mem_filter.mp (hn hi)).2.trans (hp i hi).2.symm
  · intro h i hi
    exact mem_filter.mpr ⟨(hp i hi).1,(h i hi).trans (hp i hi).2⟩

omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Cylinder_congruence {d : ℕ} (U s : Finset ι) (q t : ι → ℕ)
    (hc : ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
      ∀ n : ℕ, n ≡ t i [MOD q i] → n ≡ t j [MOD q j] → (q i).Coprime (q j))
    (hd : ∀ i ∈ U, d.Coprime (q i)) {z : ℕ} {c : ZMod d}
    (hz : (z : ZMod d) = c ∧ s ⊆ e389Hits U q t z) (n : ℕ) :
    ((n : ZMod d) = c ∧ s ⊆ e389Hits U q t n) ↔ n ≡ z [MOD d * ∏ i ∈ s, q i] := by
  have hp : d.Coprime (∏ i ∈ s, q i) :=
    Nat.coprime_prod_right_iff.mpr fun i hi => hd i (mem_filter.mp (hz.2 hi)).1
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hp, ← hz.1, ZMod.natCast_eq_natCast_iff,
    e389Hits_congruence U s q t hc hz.2]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389CongrMass (d n K : ℕ) (w : ℕ → ℝ) (U s : Finset ι) (q t : ι → ℕ) (c : ZMod d) :=
  ∑ i ∈ range K, if ((n+i : ℕ) : ZMod d) = c ∧ s ⊆ e389Hits U q t (n+i) then w i else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389CongrMass_eq (d n K : ℕ) (w : ℕ → ℝ) (U s : Finset ι)
    (q t : ι → ℕ) (c : ZMod d) :
    e389Cylinder (fun i : Fin K => w i)
      (fun i => ((n + i.val : ℕ) : ZMod d)) (fun i => e389Hits U q t (n+i.val)) c s =
      e389CongrMass d n K w U s q t c := by
  unfold e389CongrMass e389Cylinder
  rw [← Fin.sum_univ_eq_sum_range]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389CongrMass_compare {d D : ℕ} (K n : ℕ) (w : ℕ → ℝ)
    (U s : Finset ι) (hs : s ⊆ U) (q t : ι → ℕ) (c : ZMod d)
    (hw : ∀ i, 0 ≤ w i) (hdec : Antitone w) (hn : ∑ i ∈ range K, w i = 1)
    (hd : 0 < d) (hD : 0 < D) (hq : ∀ i ∈ U, 0 < q i)
    (hm : d * (∏ i ∈ U, q i) ∣ D)
    (hc : ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
      ∀ n : ℕ, n ≡ t i [MOD q i] → n ≡ t j [MOD q j] → (q i).Coprime (q j))
    (hcop : ∀ i ∈ U, d.Coprime (q i)) :
    |e389CongrMass d n K w U s q t c -
        e389CongrMass d 0 D (fun _ => 1 / D) U s q t c| ≤ w 0 ∧
      e389CongrMass d 0 D (fun _ => 1 / D) U s q t c ≤ 1 / ((d * ∏ i ∈ s, q i : ℕ) : ℝ) := by
  let m := d * ∏ i ∈ s, q i
  have hp : 0 < m := Nat.mul_pos hd (prod_pos (fun i hi => hq i (hs hi)))
  have hdvd : m ∣ D := dvd_trans
    (Nat.mul_dvd_mul_left d (prod_dvd_prod_of_subset s U q hs)) hm
  by_cases hh : ∃ z : ℕ, (z : ZMod d) = c ∧ s ⊆ e389Hits U q t z
  · obtain ⟨z,hz⟩ := hh
    have he (n K : ℕ) (w : ℕ → ℝ) : e389CongrMass d n K w U s q t c =
        ∑ i ∈ range K, if n+i ≡ z [MOD m] then w i else 0 := by
      unfold e389CongrMass
      refine sum_congr rfl ?_
      intro i _
      exact if_congr (e389Cylinder_congruence U s q t hc hcop hz _) rfl rfl
    have he0 : e389CongrMass d 0 D (fun _ => 1 / D) U s q t c = 1 / (m : ℝ) := by
      rw [he]
      simpa only [zero_add] using e389Complete_mod hp hD hdvd z
    rw [he0, he]
    exact ⟨e389Weighted_mod hp K n z w hw hdec hn, le_rfl⟩
  · have he (n K : ℕ) (w : ℕ → ℝ) : e389CongrMass d n K w U s q t c = 0 := by
      unfold e389CongrMass
      exact sum_eq_zero fun i _ => ite_eq_right (fun h => hh ⟨n+i,h⟩)
    rw [he, he, sub_zero, abs_zero]
    exact ⟨hw _, by positivity⟩

                                                                         
                                                                             
                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Sparse_congruence {d D : ℕ} (K n R : ℕ) (w : ℕ → ℝ)
    (U : Finset ι) (q t : ι → ℕ)
    (hw : ∀ i, 0 ≤ w i) (hdec : Antitone w) (hn : ∑ i ∈ range K, w i = 1)
    (hd : 0 < d) (hD : 0 < D) (hq : ∀ i ∈ U, 0 < q i)
    (hm : d * (∏ i ∈ U, q i) ∣ D)
    (hc : ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
      ∀ n : ℕ, n ≡ t i [MOD q i] → n ≡ t j [MOD q j] → (q i).Coprime (q j))
    (hcop : ∀ i ∈ U, d.Coprime (q i))
    (F : ZMod d → Finset ι → ℝ) (M : ℝ) (hM : 0 ≤ M) (hF : ∀ c s, |F c s| ≤ M) :
    |(∑ i ∈ range K, w i * F ((n+i : ℕ) : ZMod d) (e389Hits U q t (n+i))) -
      ∑ i ∈ range D, (1 : ℝ) / D * F (i : ZMod d) (e389Hits U q t i)| ≤
      M * e389SparseError d U.card R (w 0) (∑ i ∈ U, (1 : ℝ) / q i) := by
  have : NeZero d := ⟨hd.ne'⟩
  let a (i : Fin K) := ((n + i.val : ℕ) : ZMod d)
  let b (i : Fin D) := ((0 + i.val : ℕ) : ZMod d)
  let H (i : Fin K) := e389Hits U q t (n+i.val)
  let G (i : Fin D) := e389Hits U q t (0+i.val)
  let W (i : Fin K) := w i.val
  let V (_i : Fin D) := (1 : ℝ) / D
  have hcmp (c : ZMod d) (s : Finset ι) (hs : s ⊆ U) :
      |e389Cylinder W a H c s - e389Cylinder V b G c s| ≤ w 0 ∧
      e389Cylinder V b G c s ≤ 1 / ((d * ∏ i ∈ s, q i : ℕ) : ℝ) := by
    rw [show e389Cylinder W a H c s = _ from e389CongrMass_eq d n K w U s q t c,
      show e389Cylinder V b G c s = _ from e389CongrMass_eq d 0 D (fun _ => 1 / D) U s q t c]
    exact e389CongrMass_compare K n w U s hs q t c hw hdec hn hd hD hq hm hc hcop
  have hprod (s : Finset ι) (hs : s ∈ powersetCard R U) :
      (∑ c, e389Cylinder V b G c s) ≤ ∏ i ∈ s, (1 : ℝ) / q i := by
    refine le_trans (sum_le_sum (s := univ)
      (fun c _ => (hcmp c s (mem_powersetCard.mp hs).1).2)) ?_
    rw [sum_const, nsmul_eq_mul, card_univ, ZMod.card, Nat.cast_mul, Nat.cast_prod,
      prod_div_distrib, prod_const_one]
    exact le_of_eq (by field_simp)
  have hs := e389Sparse_compare W V a b H G U R (w 0) (fun i => hw _) (fun _ => by
    unfold V; positivity) (hw _) (fun _ => filter_subset _ _) (fun _ => filter_subset _ _)
    (fun c s h _ => (hcmp c s h).1) (fun i => 1 / q i) (fun _ => by positivity)
    hprod F M hM hF
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  simpa only [W,V,a,b,H,G,zero_add,ZMod.card] using hs

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389FinZ (d : ℕ) [NeZero d] : Fin d ≃ ZMod d where
  toFun x := x.val
  invFun x := ⟨x.val, x.val_lt⟩
  left_inv x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)
  right_inv x := ZMod.natCast_zmod_val x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Complete_sum {d B : ℕ} [NeZero d] [NeZero B] (h : d.Coprime B)
    (f : ZMod d → ZMod B → ℝ) :
    (∑ i ∈ range (d * B), f (i : ZMod d) (i : ZMod B)) =
      ∑ y : ZMod B × ZMod d, f y.2 y.1 := by
  let e := (e389FinZ (d * B)).trans ((ZMod.chineseRemainder h).toEquiv.trans (Equiv.prodComm _ _))
  rw [← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv e _ _ ?_
  intro i
  change f (i.val : ZMod d) (i.val : ZMod B) =
    f ((ZMod.chineseRemainder h) (i.val : ZMod (d * B))).1
      ((ZMod.chineseRemainder h) (i.val : ZMod (d * B))).2
  rw [map_natCast]
  rfl

omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Hits_mod (U : Finset ι) (q t : ι → ℕ) {n m B : ℕ}
    (h : n ≡ m [MOD B]) (hd : ∀ i ∈ U, q i ∣ B) :
    e389Hits U q t n = e389Hits U q t m := by
  ext i
  simp only [e389Hits, mem_filter]
  refine and_congr_right ?_
  intro hi
  have he := h.of_dvd (hd i hi)
  exact ⟨he.symm.trans, he.trans⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389ModVal {B : ℕ} [NeZero B] (i : ℕ) : i ≡ (i : ZMod B).val [MOD B] := by
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]

                                                                    
                                                                         
                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Sparse_resample {d e B : ℕ} [NeZero d] [NeZero e] [NeZero B]
    (K n R : ℕ) (w : ℕ → ℝ) (U : Finset ι) (q t : ι → ℕ)
    (hw : ∀ i, 0 ≤ w i) (hdec : Antitone w) (hn : ∑ i ∈ range K, w i = 1)
    (hq : ∀ i ∈ U, 0 < q i) (hm : e * (∏ i ∈ U, q i) ∣ B)
    (hc : ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
      ∀ n : ℕ, n ≡ t i [MOD q i] → n ≡ t j [MOD q j] → (q i).Coprime (q j))
    (hcop : ∀ i ∈ U, (d * e).Coprime (q i)) (hdB : d.Coprime B)
    (F : ZMod d → ZMod e → Finset ι → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hF : ∀ c v s, |F c v s| ≤ M) :
    |(∑ i ∈ range K, w i * F ((n+i : ℕ) : ZMod d) ((n+i : ℕ) : ZMod e)
         (e389Hits U q t (n+i))) -
      ∑ y : ZMod B × ZMod d, (1 : ℝ) / B / d *
        F y.2 (y.1.val : ZMod e) (e389Hits U q t y.1.val)| ≤
      M * e389SparseError (d * e) U.card R (w 0) (∑ i ∈ U, (1 : ℝ) / q i) := by
  have he : e ∣ B := dvd_trans (dvd_mul_right _ _) hm
  have hd : d.Coprime e := hdB.of_dvd_right he
  have hqB (i : ι) (hi : i ∈ U) : q i ∣ B :=
    dvd_trans (dvd_trans (dvd_prod_of_mem q hi) (dvd_mul_left _ _)) hm
  let G (c : ZMod (d * e)) := F ((ZMod.chineseRemainder hd) c).1
      ((ZMod.chineseRemainder hd) c).2
  have hG (i : ℕ) : G (i : ZMod (d * e)) = F (i : ZMod d) (i : ZMod e) := by
    unfold G
    rw [map_natCast]
    rfl
  have hfull : d * e * (∏ i ∈ U, q i) ∣ d * B := by
    rw [mul_assoc]
    exact Nat.mul_dvd_mul_left d hm
  have hs := e389Sparse_congruence K n R w U q t hw hdec hn
    (Nat.pos_of_ne_zero (NeZero.ne _)) (Nat.pos_of_ne_zero (NeZero.ne _)) hq hfull hc
    hcop G M hM (fun _ _ => hF _ _ _)
  let f (z : ZMod d) (u : ZMod B) := (1 : ℝ) / B / d *
    F z (u.val : ZMod e) (e389Hits U q t u.val)
  have hi (i : ℕ) : (1 : ℝ) / (d * B : ℕ) * G (i : ZMod (d * e)) (e389Hits U q t i) =
      f (i : ZMod d) (i : ZMod B) := by
    have hc' := e389ModVal (B := B) i
    have hx := (ZMod.natCast_eq_natCast_iff i _ e).mpr (hc'.of_dvd he)
    unfold f
    rw [hG, hx, e389Hits_mod U q t hc' hqB, Nat.cast_mul]
    ring
  simp_rw [hi] at hs
  rw [e389Complete_sum hdB f] at hs
  simp_rw [hG] at hs
  exact hs
end
end
