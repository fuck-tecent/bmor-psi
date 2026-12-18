import Mathlib

namespace Shift63
open MeasureTheory Set Filter Topology
noncomputable section

def add (a x : ℝ) : ℝ :=
  (AddCircle.equivIoc (1:ℝ) 0 ((x : AddCircle (1:ℝ)) + (a : AddCircle (1:ℝ)))).val

lemma add_preserving (a : ℝ) : MeasurePreserving (add a)
    (volume.restrict (Icc 0 1)) (volume.restrict (Icc 0 1)) := by
  have hm := (measurePreserving_add_right volume (a:AddCircle (1:ℝ))).comp
    (AddCircle.measurePreserving_mk (1:ℝ) 0)
  have hh := (measurePreserving_subtype_coe measurableSet_Ioc).comp
    ((AddCircle.measurePreserving_equivIoc 1 (a:=0)).comp hm)
  change MeasurePreserving (add a) (volume.restrict (Ioc 0 (0+1)))
    (volume.restrict (Ioc 0 (0+1))) at hh
  rw [zero_add,Measure.restrict_congr_set Ioc_ae_eq_Icc] at hh
  exact hh

lemma rotate_mod_one (a x : ℝ) : ∃ m : ℤ, add a x = x + a + (m:ℝ) := by
  have hh : ((add a x - (x+a):ℝ) : AddCircle (1:ℝ)) = 0 := by
    rw [AddCircle.coe_sub,AddCircle.coe_add,sub_eq_zero]
    exact AddCircle.coe_equivIoc
  obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff 1).mp hh
  rw [zsmul_eq_mul,mul_one] at hm
  exact ⟨m,by linarith⟩

abbrev X (K : ℕ) := Fin (K+1) → ℝ
def cube (K : ℕ) := Icc (0:X K) (fun _ => 1)
def tr {K : ℕ} (a x : X K) : X K := fun i => add (a i) (x i)

lemma invariant {K : ℕ} (a : X K) (f : X K → ℝ) (hf : IntegrableOn f (cube K)) :
    (∫ x in cube K, f (tr a x)) = ∫ x in cube K, f x := by
  have ht : MeasurePreserving (tr a) (volume.restrict (cube K))
      (volume.restrict (cube K)) := by
    unfold cube
    rw [volume_pi,← Set.pi_univ_Icc, Measure.restrict_pi_pi]
    exact measurePreserving_pi (fun _ => volume.restrict (Icc (0:ℝ) 1))
      (fun _ => volume.restrict (Icc (0:ℝ) 1)) (f:=fun i => add (a i))
      (fun i => add_preserving (a i))
  have hm : AEStronglyMeasurable f (Measure.map (tr a) (volume.restrict (cube K))) := by
    rw [ht.map_eq];exact hf.aestronglyMeasurable
  rw [← integral_map ht.measurable.aemeasurable hm,ht.map_eq]

def small (Q : ℕ) := (Finset.range (Q+1)).filter Nat.Prime
def core (Q n : ℕ) := n / (∏ p ∈ small Q, p ^ n.factorization p)
def twist (S : Finset ℕ) (d : ℕ → ℕ → ℝ) (n : ℕ) :=
  ∑ p ∈ S, if n.factorization p ≥ 2 then d p (n.factorization p) else 0

lemma Pval {Q p : ℕ} (hp : p ∈ small Q) : p.Prime ∧ p ≤ Q := by
  obtain ⟨h,hp⟩ := Finset.mem_filter.mp hp
  exact ⟨hp,Nat.le_of_lt_succ (Finset.mem_range.mp h)⟩

lemma tw_small {Q : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p ∧ Q < p)
    (d : ℕ → ℕ → ℝ) (n : ℕ) (hn : n ≤ Q) : twist S d n = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  simp [Nat.factorization_eq_zero_of_lt (hn.trans_lt (hS p hp).2)]

lemma core_val (Q n : ℕ) (hn : 1 ≤ n) (p : ℕ) (hp : Q < p) :
    (core Q n).factorization p = n.factorization p := by
  let f (q : ℕ) := q ^ n.factorization q
  have h0 (q : ℕ) (hq : q ∈ small Q) : f q ≠ 0 :=
    pow_ne_zero _ (Pval hq).1.ne_zero
  have h (l : ℕ) : (∏ q ∈ small Q, f q).factorization l =
      if l ∈ small Q then n.factorization l else 0 := by
    rw [Nat.factorization_prod_apply h0]
    have hq (q : ℕ) (hq : q ∈ small Q) : (f q).factorization l =
        if l = q then n.factorization q else 0 := by
      rw [show f q = q ^ n.factorization q by rfl,Nat.factorization_pow,(Pval hq).1.factorization]
      simp [Finsupp.single_apply,eq_comm]
    rw [Finset.sum_congr rfl hq,Finset.sum_ite_eq]
  have hd : (∏ q ∈ small Q, f q) ∣ n := by
    apply (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr h0) (by omega)).mp
    intro l
    rw [h]
    split <;> omega
  have hpm : p ∉ small Q := fun hh => hp.not_ge (Pval hh).2
  unfold core
  rw [Nat.factorization_div hd,Finsupp.tsub_apply,h,ite_eq_right hpm,Nat.sub_zero]

lemma tw_core {Q : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p ∧ Q < p)
    (d : ℕ → ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    twist S d (core Q n) = twist S d n := by
  unfold twist
  apply Finset.sum_congr rfl
  intro p hp
  rw [core_val Q n hn p (hS p hp).2]

def b {K : ℕ} (x : X K) (j : ℕ) : ℝ := x (Fin.ofNat (K+1) j)

def angle {K : ℕ} (Q : ℕ) (x : X K) (n : ℕ) :=
  2*Real.pi*((∑ p ∈ small Q, (n.factorization p:ℝ) * b x p) +
    if core Q n = 1 then 0 else b x (core Q n))

def shift (K : ℕ) (S : Finset ℕ) (d : ℕ → ℕ → ℝ) : X K :=
  fun i => twist S d i.val / (2*Real.pi)

lemma phase {K Q : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p ∧ Q < p)
    (hk : Q ≤ K) (d : ℕ → ℕ → ℝ) (x : X K) (n : ℕ) (hn : n ∈ Finset.Icc 1 K) :
    ∃ r : ℤ, angle Q (tr (shift K S d) x) n =
      angle Q x n + twist S d n + (r:ℝ)*(2*Real.pi) := by
  obtain ⟨hn,hK⟩ := Finset.mem_Icc.mp hn
  let a := shift K S d
  have hcoord (l : ℕ) : ∃ m : ℤ, b (tr a x) l = b x l + b a l + m :=
    rotate_mod_one _ _
  choose m hm using hcoord
  have ha (l : ℕ) (hl : l ≤ K) : b a l = twist S d l / (2*Real.pi) := by
    simp only [b,a,shift,Fin.val_ofNat,Nat.mod_eq_of_lt (Nat.lt_succ_of_le hl)]
  let j := ∑ p ∈ small Q, (n.factorization p:ℤ) * m p
  have he : (∑ p ∈ small Q, (n.factorization p:ℝ) * b (tr a x) p) =
      (∑ p ∈ small Q, (n.factorization p:ℝ) * b x p) + j := by
    unfold j
    push_cast
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hl := (Pval hp).2
    rw [hm,ha p (hl.trans hk),tw_small hS d p hl]
    ring
  have hr : ∃ l : ℤ, (if core Q n = 1 then 0 else b (tr a x) (core Q n)) =
      (if core Q n = 1 then 0 else b x (core Q n)) +
        twist S d n/(2*Real.pi) + (l:ℝ) := by
    have ht := tw_core hS d n hn
    by_cases h1 : core Q n = 1
    · refine ⟨0,?_⟩
      have hz : twist S d 1 = 0 := by simp [twist]
      rw [h1,hz] at ht
      simp [h1,← ht]
    · have hl : core Q n ≤ K := (Nat.div_le_self n _).trans hK
      exact ⟨m (core Q n),by rw [ite_eq_right h1,ite_eq_right h1,hm,ha _ hl,ht]⟩
  obtain ⟨l,hl⟩ := hr
  refine ⟨j+l,?_⟩
  unfold angle
  rw [he,hl,Int.cast_add]
  have hp := Real.pi_pos
  field_simp
  ring

open Complex in
lemma gamma_log : ∃ G : ℂ → ℂ,
  G (1/4) = (Real.log ‖Complex.Gamma (1/4)‖:ℂ) ∧
  ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w := by
  let U := {w : ℂ | 0 < w.re}
  have hn : (1/4:ℂ) ∈ U := by norm_num [U]
  have hu : IsOpen U := isOpen_lt continuous_const continuous_re
  have hc : Convex ℝ U := convex_halfSpace_gt Complex.reCLM.isLinear 0
  let := hc.contractibleSpace ⟨_,hn⟩
  have hs : IsSimplyConnected U := inferInstanceAs (SimplyConnectedSpace U)
  have hd (w : ℂ) (hw : w ∈ U) : DifferentiableAt ℂ Gamma w := by
    apply differentiableAt_Gamma
    intro n en
    have : 0 < w.re := hw
    rw [en] at this
    simp at this
    exact (not_lt_of_ge (Nat.cast_nonneg n : (0:ℝ) ≤ n)) this
  obtain ⟨g,hg,he⟩ := exists_continuousOn_eqOn_exp_comp hs hu
    (continuousOn_of_forall_continuousAt (fun w hw => (hd w hw).continuousAt))
    (by rintro ⟨w,hw,h⟩;exact Gamma_ne_zero_of_re_pos hw h)
  have hg' (w : ℂ) (hw : w ∈ U) : exp (g w) = Gamma w := he hw
  have hgD (w : ℂ) (hw : w ∈ U) : DifferentiableAt ℂ g w := by
    have hnz := Gamma_ne_zero_of_re_pos (show 0 < w.re from hw)
    have hq : Gamma w/Gamma w ∈ slitPlane := by rw [div_self hnz];exact one_mem_slitPlane
    have hdr := (((hd w hw).div_const (Gamma w)).clog hq).add_const (g w)
    apply hdr.congr_of_eventuallyEq
    have ht : Tendsto (fun z => (g z - g w).im) (𝓝 w) (𝓝 0) := by
      have hf : ContinuousAt (fun z => g z - g w) w :=
        (hg.continuousAt (hu.mem_nhds hw)).sub continuousAt_const
      simpa [Function.comp_def] using (Complex.continuous_im.continuousAt.comp hf).tendsto
    filter_upwards [hu.mem_nhds hw,ht (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos)
      Real.pi_pos)] with z hz hz'
    rw [← hg' z hz,← hg' w hw,← exp_sub,log_exp hz'.1 hz'.2.le,sub_add_cancel]
  let c := (Real.log ‖Gamma (1/4)‖:ℂ)
  have hc0 : exp c = Gamma (1/4) := by
    have hpos := Real.Gamma_pos_of_pos (show 0 < (1/4:ℝ) by norm_num)
    have heq : Gamma (1/4) = (Real.Gamma (1/4):ℂ) := by
      rw [← Gamma_ofReal];norm_num
    unfold c
    rw [← Complex.ofReal_exp,heq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos,
      Real.exp_log hpos]
  refine ⟨fun w => g w - g (1/4) + c,by simp [c],fun w hw =>
    ⟨((hgD w hw).sub_const _).add_const _,?_⟩⟩
  rw [exp_add,exp_sub,hg' w hw,hg' _ hn,hc0,div_mul_cancel₀ _ (Gamma_ne_zero_of_re_pos hn)]

lemma cos_phase (u v : ℂ) (x : ℝ) (r : ℤ) :
    Complex.cos (u + ((x + (r:ℝ)*(2*Real.pi):ℝ):ℂ) - v) =
      Complex.cos (u + (x:ℂ) - v) := by
  push_cast
  convert Complex.cos_add_int_mul_two_pi (u + (x:ℂ) - v) r using 2
  ring

lemma transform {K Q : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p ∧ Q < p)
    (hq : Q ≤ K) (d : ℕ → ℕ → ℝ) (x : X K) (Rr th : ℂ → ℂ) :
    let F := fun (a : ℕ → ℝ) (z : ℂ) => Rr z +
      ∑ n ∈ Finset.Icc 1 K,
        2 * Complex.cos (th z + (a n : ℂ) - z * (Real.log n : ℂ)) / (Real.sqrt n : ℂ)
    F (angle Q (tr (shift K S d) x) + twist S 0) = F (angle Q x + twist S d) := by
  intro F
  funext z
  apply congrArg (Rr z + ·)
  apply Finset.sum_congr rfl
  intro n hn
  have hz : twist S 0 n = 0 := by simp [twist]
  obtain ⟨r,hr⟩ := phase hS hq d x n hn
  simp only [Pi.add_apply,hz,add_zero,hr]
  rw [cos_phase]

end
end Shift63

theorem Conjectures.TriangleLogSaving.Am63 : (open MeasureTheory in
open scoped Classical in
let IsLogGamma (G : ℂ → ℂ) : Prop :=
  G (1/4) = (Real.log ‖Complex.Gamma (1/4)‖:ℂ) ∧
  ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w

let th (G : ℂ → ℂ) : ℂ → ℂ :=
  fun z => (G (1/4+Complex.I*z/2)-G (1/4-Complex.I*z/2))/(2*Complex.I)
  - z*(Real.log Real.pi:ℂ)/2

let Rr (K : ℕ) : ℂ → ℂ := fun z =>
  let y := z/(2*(Real.pi:ℂ))
  let p := y^(1/2:ℂ)-(K:ℂ)
  let C₀ := if p = 1/4 ∨ p = 3/4 then (1/2:ℂ) else
    Complex.cos (2*(Real.pi:ℂ)*(p^2-p-1/16))/Complex.cos (2*(Real.pi:ℂ)*p)
  (-1:ℂ)^(K-1)*y^(-1/4:ℂ)*C₀

∃ G : ℂ → ℂ, IsLogGamma G ∧
∀ (K Q₀ Q R : ℕ) (S : Finset ℕ) (t L : ℝ),
(∀ p ∈ S, Nat.Prime p ∧ Q < p ∧ p ≤ R) →
Q₀ ≤ Q → Q < R → R^2 ≤ K →
let ell := 2 * Real.sqrt t
2 * Real.pi * (K:ℝ)^2 ≤ t →
t + ell < 2 * Real.pi * ((K:ℝ)+1)^2 →
let h := Real.log (t / (2 * Real.pi)) / 2
let u := L - 2*h
Real.log (2 * Real.pi) - 3/10 ≤ u →
(∀ m : ℕ, 2 ≤ m →
  u ∉ Set.Icc (2*((m:ℝ)-1)*h - 2*(m:ℝ)*Real.log 16)
    (2*((m:ℝ)-1)*h + (m:ℝ)/2)) →
let X := Fin (K+1) → ℝ
let μ : Measure X := volume.restrict (Set.Icc (0:X) (fun _ => 1))
let v := fun n p : ℕ => n.factorization p
let angle := fun (q : ℕ) (x : X) (n : ℕ) =>
  let P := (Finset.range (q+1)).filter Nat.Prime
  let r := n / (∏ p ∈ P, p ^ v n p)
  let b := fun j : ℕ => x (Fin.ofNat (K+1) j)
  2 * Real.pi * ((∑ p ∈ P, (v n p : ℝ) * b p) +
    if r = 1 then 0 else b r)
let twist := fun (d : ℕ → ℕ → ℝ) (n : ℕ) =>
  ∑ p ∈ S, if v n p ≥ 2 then d p (v n p) else 0
let F := fun (a : ℕ → ℝ) (z : ℂ) => Rr K z +
  ∑ n ∈ Finset.Icc 1 K,
    2 * Complex.cos (th G z + (a n : ℂ) - z * (Real.log n : ℂ)) /
      (Real.sqrt n : ℂ)
let roots := fun a => {z : ℂ | t < z.re ∧ z.re < t + ell ∧
  |L * z.im| ≤ 2 ∧ F a z = 0}
let cut := fun y : ℝ => if |y| ≤ 1 then (1:ℝ) else
  if |y| < 2 then Real.cos (Real.pi * (|y|-1)/2)^2 else 0
let w := fun (j : ℕ) (z : ℂ) =>
  let lam := ell / K
  let s := (z.re - (t + ((j:ℝ)+1/2)*lam)) / lam
  let b := if |s| < 1 then Real.cos (Real.pi*s/2)^2 else 0
  ((b * cut (L*z.im) : ℝ) : ℂ) * Complex.exp (Complex.I * L * z)
let off := fun a =>
  ∑ j ∈ Finset.range K,
    let m := fun z => analyticOrderNatAt (F a) z
    let W := ∑ᶠ z ∈ roots a, (m z : ℂ) * w j z
    let D := ∑ᶠ z ∈ roots a, (m z : ℝ) * ‖w j z‖^2
    ‖W‖^2 - D
let obs := fun q d (x : X) => off (angle q x + twist d)
let avg := fun q d => ∫ x, obs q d x ∂μ

(∀ a : ℕ → ℝ, (roots a).Finite ∧ ∀ z ∈ roots a, AnalyticAt ℂ (F a) z ∧
 0 < analyticOrderNatAt (F a) z) →
(∀ d, Integrable (obs Q d) μ) → ∀ d, avg Q d = avg Q 0) := by
  intro IsLogGamma th Rr
  obtain ⟨G,hG⟩ := Shift63.gamma_log
  refine ⟨G,hG,?_⟩
  intro K Q₀ Q R S t L hS _ hqr hrk ell _ _ h u _ _ X μ v angle twist F roots cut w off obs avg _ hi d
  have hq : Q ≤ K := by nlinarith
  let a := Shift63.shift K S d
  have hb (x : X) : F (angle Q (Shift63.tr a x) + twist 0) = F (angle Q x + twist d) := by
    exact Shift63.transform (S:=S) (fun p hp => ⟨(hS p hp).1,(hS p hp).2.1⟩)
      hq d x (Rr K) (th G)
  have he (x : X) : obs Q 0 (Shift63.tr a x) = obs Q d x := by
    simp only [obs,off,roots,hb x]
  change (∫ x, obs Q d x ∂μ) = ∫ x, obs Q 0 x ∂μ
  simp_rw [← he]
  exact Shift63.invariant a (obs Q 0) (hi 0)
