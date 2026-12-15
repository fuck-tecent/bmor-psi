import Mathlib
import Conjectures.Goldbach.Shimura1975SymmetricSquareEulerIdentity
import Conjectures.Erdos.EpsMrtShortExponential.P011
import Conjectures.EmberEdisonNumberTheory.OeisLindelofZetaStripBound.Crude

/- Local disk estimate adapted from openai/math, Apache-2.0,
0a7d702ba75db81ba09de7600adeefcd637588c1, OAI.NumberTheory.Jacobsthal.Analysis.LocalZeroLogDerivative,
via Goldbach Conjectures.EmberEdisonNumberTheory.OaiJacobsthalMain.Jacobsthal.Analysis.LocalZeroLogDerivative.
Uses the public Erdos970 lemmas directly instead of the Jacobsthal dependency chain. -/
namespace LocalZ
open Filter
open scoped Topology BigOperators
theorem exists_local_zero_log_derivative_constant :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ), 1 < B → ∀ f : ℂ → ℂ,
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z) →
      f 0 = 1 → (∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖f z‖ ≤ B) →
      ∃ S : Finset ℂ, (∀ z, z ∈ S ↔ ‖z‖ ≤ 19/20 ∧ f z = 0) ∧
        ∀ z : ℂ, ‖z‖ ≤ 17/20 → f z ≠ 0 →
          ‖deriv f z / f z - ∑ rho ∈ S, (analyticOrderAt f rho).toNat / (z-rho)‖ ≤
            C * Real.log B := by
  classical
  let K : ℝ := 16 * (9/10)^2 / (((9/10)-(17/20))^3) +
    1 / (((39/40)^2/(19/20)-(19/20)) * Real.log ((39/40)/(19/20)))
  refine ⟨max 1 K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro B hB f hf hf0 hfB
  have hfne : f 0 ≠ 0 := by rw [hf0]; norm_num
  have hfinite : (Erdos970.zerosetKfR (19/20) (by norm_num) f).Finite :=
    Erdos970.lem_Contra_finiteKR (19/20) (by norm_num) (by norm_num) f hf ⟨0, by simp, hfne⟩
  have hex (rho : ℂ) : ∃ g : ℂ → ℂ,
      rho ∈ Erdos970.zerosetKfR (19/20) (by norm_num) f →
      AnalyticAt ℂ g rho ∧ g rho ≠ 0 ∧
      ∀ᶠ z in 𝓝 rho, f z = (z-rho)^(analyticOrderAt f rho).toNat * g z := by
    by_cases hr : rho ∈ Erdos970.zerosetKfR (19/20) (by norm_num) f
    · obtain ⟨g, hg⟩ := Erdos970.lem_analytic_zero_factor (39/40) (19/20)
        (by norm_num) (by norm_num) (by norm_num) f hf hfne rho hr
      exact ⟨g, fun _ => hg⟩
    · exact ⟨fun _ => 1, fun h => (hr h).elim⟩
  choose g hg using hex
  refine ⟨hfinite.toFinset, ?_, ?_⟩
  · intro z
    simp only [Set.Finite.mem_toFinset, Erdos970.zerosetKfR, Set.mem_ofPred_eq,
      Metric.mem_closedBall, dist_zero_right]
  · intro z hz hzne
    have hz' : z ∈ Metric.closedBall (0 : ℂ) (17/20) \
        Erdos970.zerosetKfR (19/20) (by norm_num) f := by
      refine ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hz, ?_⟩
      intro h
      exact hzne h.2
    have h := Erdos970.final_ineq1 B hB (17/20) (9/10) (39/40) (19/20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      f hf hf0 hfinite hg
      (fun w hw => hfB w ((Metric.closedBall_subset_closedBall (by norm_num : (39/40:ℝ) ≤ 1)) hw)) z hz'
    apply h.trans
    exact mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) K) (Real.log_pos hB).le

end LocalZ
open Complex Filter Set Topology
open scoped Real BigOperators ComplexConjugate
noncomputable section
namespace LocalZ
def line (x t : ℝ) := (x:ℂ) + (t:ℂ)*I
@[simp] lemma line_re (x t : ℝ) : (line x t).re = x := by simp [line]
@[simp] lemma line_im (x t : ℝ) : (line x t).im = t := by simp [line]
def slide (t : ℝ) (z : ℂ) := line (5/4) t + (3/4)*z
def pos (x : ℝ) : ℂ := ↑((x-5/4)*(4/3))
lemma rel (x t : ℝ) : slide t (pos x) = line x t := by
  unfold slide line pos
  push_cast
  ring
lemma pos_bound {x : ℝ} (h : 3/4 ≤ x) (h' : x ≤ 9/8) : ‖pos x‖ ≤ 17/20 := by
  rw [pos,norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith

def part (f : ℂ → ℂ) (σ : ℝ) (ρ : ℂ) :=
  ((analyticOrderAt f ρ).toNat : ℂ) / (pos σ - ρ)
lemma part_pos {f : ℂ → ℂ} {σ : ℝ} (h : 1 < σ)
    {ρ : ℂ} (hρ : (slide 0 ρ).re ≤ 1) : 0 ≤ (part f σ ρ).re := by
  norm_num [slide,mul_re] at hρ
  rw [part,div_re,natCast_im,zero_mul,zero_div,add_zero,natCast_re,sub_re,pos,ofReal_re]
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (normSq_nonneg _)

lemma part_low {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 1))
    (h0 : f 0 = 1) {σ β : ℝ} (hσ : 1 < σ) (hβ : 3/4 ≤ β) (hu : β ≤ 1)
    (hz : f (pos β) = 0) : (3/4) * (1/(σ-β)) ≤ (part f σ (pos β)).re := by
  have hm : pos β ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (pos_bound hβ (by linarith)).trans (by norm_num)
  have ht : analyticOrderAt f (pos β) ≠ ⊤ := by
    intro ht
    have hh : EqOn f (fun _ => 0) (Metric.closedBall (0 : ℂ) 1) :=
      hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_closedBall (0 : ℂ) 1).isPreconnected hm (analyticOrderAt_eq_top.mp ht)
    have h1 : f 0 = 0 := hh (by simp)
    simp [h0] at h1
  have hn : analyticOrderAt f (pos β) ≠ 0 :=
    mt (hf _ hm).analyticOrderAt_eq_zero.mp (not_not.mpr hz)
  have ha : (1:ℝ) ≤ ↑(analyticOrderAt f (pos β)).toNat := by
    have e : (analyticOrderAt f (pos β)).toNat ≠ 0 := by
      intro h
      exact hn (by rw [← ENat.natCast_toNat ht,h];rfl)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr e
  rw [part,pos,pos,← ofReal_sub,← ofReal_natCast,← ofReal_div,ofReal_re]
  have he : 0 < σ-β := by linarith
  rw [show (σ-5/4)*(4/3)-(β-5/4)*(4/3) = (σ-β)*(4/3) by ring]
  apply le_trans _ (div_le_div_of_nonneg_right ha (by positivity : 0 ≤ (σ-β)*(4/3)))
  exact le_of_eq (by field_simp)
lemma slide_re (t : ℝ) (z : ℂ) : (slide t z).re = 5/4 + 3/4*z.re := by
  norm_num [slide,mul_re]
lemma slide_im (t : ℝ) (z : ℂ) : (slide t z).im = t + 3/4*z.im := by
  norm_num [slide,mul_im]
lemma slide_bounds (t : ℝ) (ht : 4 ≤ |t|) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    1/4 ≤ (slide t z).re ∧ (slide t z).re ≤ 2 ∧
    2 ≤ |(slide t z).im| ∧ |(slide t z).im| ≤ |t|+1 := by
  rw [slide_re,slide_im]
  obtain ⟨a,b⟩ := abs_le.mp ((abs_re_le_norm z).trans hz)
  obtain ⟨c,d⟩ := abs_le.mp ((abs_im_le_norm z).trans hz)
  refine ⟨by linarith,by linarith,?_,abs_le.mpr ⟨?_,?_⟩⟩
  · rcases le_abs.mp ht with h|h
    · exact le_abs.mpr (Or.inl (by linarith))
    · exact le_abs.mpr (Or.inr (by linarith))
  · linarith [neg_le_abs t]
  · linarith [le_abs_self t]

lemma zetaBound : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1/4 ≤ z.re → z.re ≤ 2 →
    2 ≤ |z.im| → ‖riemannZeta z‖ ≤ C * (|z.im|+5) := by
  obtain ⟨C,hc,hC⟩ := LindelofRH.zeta_crude
  refine ⟨C,hc,?_⟩
  intro z hl hu h
  rcases le_abs.mp h with hp|hp
  · rw [abs_of_nonneg (by linarith : 0 ≤ z.im)]
    exact hC z hl (by linarith) hp
  · have h1 := hC (conj z) (by simpa using hl) (by simp;linarith) (by simpa)
    rwa [riemannZeta_conj,RCLike.norm_conj,conj_im,← abs_of_nonpos (by linarith : z.im ≤ 0)] at h1

def normF (F : ℂ → ℂ) (t : ℝ) (z : ℂ) := F (slide t z) / F (line (5/4) t)
lemma normDer {F : ℂ → ℂ} {σ t : ℝ} (ha : DifferentiableAt ℂ F (line σ t))
    (hn : F (line (5/4) t) ≠ 0) :
    deriv (normF F t) (pos σ) / normF F t (pos σ) =
      (3/4 : ℂ) * (deriv F (line σ t) / F (line σ t)) := by
  have h : HasDerivAt (slide t) (3/4) (pos σ) := by
    simpa only [slide,mul_one] using! (((hasDerivAt_id' (pos σ)).const_mul (3/4:ℂ)).const_add (line (5/4) t))
  have hd := (show DifferentiableAt ℂ F (slide t (pos σ)) by rwa [rel]).hasDerivAt.comp
    (pos σ) h
  have hh : HasDerivAt (normF F t) _ (pos σ) := hd.div_const (F (line (5/4) t))
  rw [hh.deriv,normF,rel,div_div_div_cancel_right₀ hn]
  ring
lemma disk (F : ℂ → ℂ) (hn : ∀ s : ℂ, 1 < s.re → F s ≠ 0)
    (ha : ∀ z : ℂ, z ≠ 1 → AnalyticAt ℂ F z)
    (D : ℝ) (hd : 1 ≤ D)
    (bound : ∀ t : ℝ, 4 ≤ |t| → ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖normF F t z‖ ≤ (12 * (1+|t|)) ^ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ t σ : ℝ, 4 ≤ |t| → 1 < σ → σ ≤ 9/8 →
      -(deriv F (line σ t) / F (line σ t)).re ≤ C * Real.log (12 * (1+|t|)) ∧
      ∀ β : ℝ, 3/4 ≤ β → β ≤ 1 → F (line β t) = 0 →
      -(deriv F (line σ t) / F (line σ t)).re ≤ C * Real.log (12 * (1+|t|)) - 1/(σ-β) := by
  obtain ⟨K,hk,hK⟩ := exists_local_zero_log_derivative_constant
  have hd' : 0 < D := by linarith
  refine ⟨4/3*K*D,by positivity,?_⟩
  intro t σ ht hs hu
  have hc := hn (line (5/4) t) (by norm_num)
  let f := normF F t
  have hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 1) := by
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    have ne : slide t z ≠ 1 := by
      have h := (slide_bounds t ht z hz).2.2.1
      intro e
      norm_num [e] at h
    have hz' : AnalyticAt ℂ (slide t) z :=
      analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    exact ((ha _ ne).comp hz').div_const
  have h0 : f 0 = 1 := by simp [f,normF,slide,hc]
  obtain ⟨S,hS,hineq⟩ := hK ((12*(1+|t|))^D)
    (Real.one_lt_rpow (by linarith) hd') f hf h0 (fun z hz =>
      bound t ht z (by simpa using hz))
  have hx : f (pos σ) ≠ 0 := by
    unfold f normF
    rw [rel]
    exact div_ne_zero (hn _ (by simpa using hs)) hc
  have h := hineq (pos σ) (pos_bound (by linarith) hu) hx
  have hpos : ∀ ρ ∈ S, 0 ≤ (part f σ ρ).re := by
    intro ρ hρ
    apply part_pos hs
    by_contra! hlt
    have hh := (hS ρ).mp hρ
    exact div_ne_zero (hn (slide t ρ) (by rwa [slide_re,← slide_re 0])) hc hh.2
  have hder : DifferentiableAt ℂ F (line σ t) := (ha _ (by
    intro e;have h := congrArg re e;simp at h;linarith)).differentiableAt
  have ht' := (re_le_norm _).trans (show ‖(∑ ρ ∈ S, part f σ ρ) - deriv f (pos σ) / f (pos σ)‖ ≤
    K * Real.log ((12*(1+|t|))^D) from (norm_sub_rev _ _).trans_le h)
  rw [sub_re,re_sum,Real.log_rpow (by positivity)] at ht'
  have eq : (deriv f (pos σ) / f (pos σ)).re = 3/4 * (deriv F (line σ t) / F (line σ t)).re := by
    rw [show f = normF F t from rfl,normDer hder hc]
    norm_num [mul_re]
  rw [eq] at ht'
  constructor
  · linarith [Finset.sum_nonneg hpos]
  intro β hβ hlo hzero
  have hfz : f (pos β) = 0 := by simp [f,normF,rel,hzero]
  have hm : pos β ∈ S := (hS _).mpr ⟨(pos_bound hβ (by linarith)).trans (by norm_num),hfz⟩
  have hl := (part_low hf h0 hs hβ hlo hfz).trans (Finset.single_le_sum hpos hm)
  linarith
lemma invBound {ι : Type} {g : ι → ℂ} {x : ℂ} (h : HasProd g x) (hn : x ≠ 0)
    (v : ι → ℝ) (hv : Summable v) (hp : ∀ i, 0 ≤ v i)
    (hb : ∀ i, ‖(g i)⁻¹‖ ≤ Real.exp (v i)) :
    ‖x⁻¹‖ ≤ Real.exp (∑' i, v i) := by
  apply le_of_tendsto' (h.inv₀ hn).norm
  intro s
  calc
    _ ≤ ∏ i ∈ s, Real.exp (v i) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hb i)
    _ ≤ _ := by rw [← Real.exp_sum]; exact Real.exp_le_exp.mpr (hv.sum_le_tsum _ (fun i _ => hp i))

def r (p : ℕ) := ‖(p:ℂ)^(-(5/4:ℂ))‖
def v (p : ℕ) := 3*r p + ‖ShimuraSS.F (5/4) p‖
lemma ur (t : ℝ) (p : ℕ) : ‖(p:ℂ)^(-line (5/4) t)‖ = r p := by
  unfold r
  rw [norm_natCast_cpow_of_re_ne_zero _ (by norm_num),
    norm_natCast_cpow_of_re_ne_zero _ (by norm_num)]
  norm_num

lemma e1 (u : ℂ) : ‖1-u‖ ≤ Real.exp ‖u‖ := by
  apply (norm_sub_le _ _).trans
  rw [norm_one,add_comm]
  exact Real.add_one_le_exp _
lemma e2 (u a : ℂ) :
    ‖(1-u)*(1-(a-2)*u+u^2)‖ ≤ Real.exp (3*‖u‖ + ‖a*u‖) := by
  rw [show 1-(a-2)*u+u^2 = (1+u)^2 - a*u by ring, norm_mul,
    show 3*‖u‖ + ‖a*u‖ = ‖u‖ + (‖u‖+‖u‖ + ‖a*u‖) by ring,Real.exp_add]
  apply mul_le_mul (e1 _) _ (norm_nonneg _) (Real.exp_pos _).le
  apply (norm_sub_le _ _).trans
  rw [norm_pow,Real.exp_add]
  have h : ‖1+u‖ ≤ Real.exp ‖u‖ := by simpa using e1 (-u)
  have h1 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [sq (Real.exp _),← Real.exp_add] at h1
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ‖a*u‖)
    (Real.exp_pos (‖u‖+‖u‖)).le
  have h3 := le_mul_of_one_le_left (norm_nonneg (a*u))
    (Real.one_le_exp (by positivity : 0 ≤ ‖u‖+‖u‖))
  linarith

lemma center (L : ℂ → ℂ) (hl : ∀ s : ℂ, 1 < s.re → HasProd (ShimuraSS.fac s) (L s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ‖(riemannZeta (line (5/4) t) * L (line (5/4) t))⁻¹‖ ≤ C := by
  have hs : 1 < (5/4:ℂ).re := by norm_num
  have hr : Summable r := summable_riemannZetaSummand hs
  have hv : Summable v := (hr.mul_left 3).add (ShimuraSS.F_sum hs).norm
  let g : Nat.Primes → ℝ := fun p => r p
  have hg : Summable g := hr.subtype Nat.Prime
  refine ⟨Real.exp (∑' p, g p) * Real.exp (∑' p, v p),by positivity,?_⟩
  intro t
  have ht : 1 < (line (5/4) t).re := by norm_num
  have hn : L (line (5/4) t) ≠ 0 := by
    obtain ⟨l,hn,h⟩ := ShimuraSS.product ht
    exact (hl _ ht).unique h ▸ hn
  rw [mul_inv,norm_mul]
  apply mul_le_mul _ _ (norm_nonneg _) (Real.exp_pos _).le
  · apply invBound (riemannZeta_eulerProduct_hasProd ht) (riemannZeta_ne_zero_of_one_lt_re ht)
      _ hg (fun _ => norm_nonneg _)
    intro p
    rw [inv_inv]
    exact (e1 _).trans_eq (congrArg Real.exp (ur t p))
  · apply invBound (hl _ ht) hn _ hv (fun p => by unfold v r;positivity)
    intro p
    unfold ShimuraSS.fac
    split_ifs with hp
    · rw [inv_inv,ShimuraSS.den]
      apply (e2 _ _).trans_eq
      rw [v,ShimuraSS.F_prime hp,norm_mul,norm_mul,ur]
      rfl
    · rw [inv_one,norm_one]
      apply Real.one_le_exp
      unfold v r;positivity
lemma globalBound (L : ℂ → ℂ) (hl : ∀ s : ℂ, 1 < s.re → HasProd (ShimuraSS.fac s) (L s))
    (growth : ∃ B : ℝ, 1 ≤ B ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 →
      ‖L s‖ ≤ B * (1 + |s.im|) ^ B) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ t : ℝ, 4 ≤ |t| → ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖normF (fun s => riemannZeta s * L s) t z‖ ≤ (12 * (1+|t|)) ^ D := by
  obtain ⟨K,hk,hK⟩ := center L hl
  obtain ⟨C,hc,hC⟩ := zetaBound
  obtain ⟨B,hb,hB⟩ := growth
  have hb' : 0 ≤ B := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (C*B*K)
  refine ⟨↑N + (1+B), by linarith [Nat.cast_nonneg (α:=ℝ) N],?_⟩
  intro t ht z hz
  obtain ⟨h1,h2,h3,h4⟩ := slide_bounds t ht z hz
  let X := 12 * (1+|t|)
  have hx : 2 ≤ X := by unfold X;linarith
  have hp : 0 < X := by linarith
  have hxN : C*B*K ≤ X^(N:ℝ) := by
    rw [Real.rpow_natCast]
    have h : (N:ℝ) < 2^N := by exact_mod_cast Nat.lt_two_pow_self
    exact (hN.trans h).le.trans (pow_le_pow_left₀ (by norm_num) hx _)
  have hZ : ‖riemannZeta (slide t z)‖ ≤ C*X :=
    (hC _ h1 h2 h3).trans (mul_le_mul_of_nonneg_left (by unfold X;linarith) hc.le)
  have hL : ‖L (slide t z)‖ ≤ B*X^B :=
    (hB _ (by linarith) h2).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by unfold X;linarith) hb') hb')
  rw [normF,div_eq_mul_inv,norm_mul,norm_mul]
  calc
    _ ≤ C*X*(B*X^B)*K := mul_le_mul (mul_le_mul hZ hL (norm_nonneg _) (by positivity))
      (hK t) (norm_nonneg _) (by positivity)
    _ = C*B*K * X^(1+B) := by rw [Real.rpow_add hp,Real.rpow_one];ring
    _ ≤ X^(N:ℝ) * X^(1+B) := mul_le_mul_of_nonneg_right hxN (by positivity)
    _ = _ := (Real.rpow_add hp _ _).symm
end LocalZ
end

theorem Conjectures.Goldbach.Shimura1975LocalZeroContribution : (by
  classical
  exact
    let tau (n : ℕ) : ℤ :=
      (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
    let fac := fun (s : ℂ) (p : ℕ) =>
      if Nat.Prime p then
        let u := (p : ℂ) ^ (-s)
        ((1 - u) * (1 - ((tau p : ℂ)^2 / (p : ℂ)^11 - 2) * u + u^2))⁻¹
      else (1 : ℂ)
    ∀ L : ℂ → ℂ, Differentiable ℂ L → (∀ s : ℂ, 1 < s.re → HasProd (fac s) (L s)) →
    (∃ B : ℝ, 1 ≤ B ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 →
        ‖L s‖ ≤ B * (1 + |s.im|) ^ B) →
    let F := fun s : ℂ => riemannZeta s * L s
    let A := fun s : ℂ => -(deriv F s / F s).re
    (∃ C : ℝ, 0 < C ∧ ∀ t σ : ℝ, 4 ≤ |t| → 1 < σ → σ ≤ 9/8 →
        A ((σ : ℂ) + t * Complex.I) ≤ C * Real.log (12 * (1 + |t|)) ∧
        ∀ β : ℝ, 3/4 ≤ β → β ≤ 1 → L ((β : ℂ) + t * Complex.I) = 0 →
          A ((σ : ℂ) + t * Complex.I) ≤ C * Real.log (12 * (1 + |t|)) - 1/(σ-β))) := by
  classical
  intro tau fac L hL prod growth F A
  have hl : ∀ s : ℂ, 1 < s.re → HasProd (ShimuraSS.fac s) (L s) := prod
  have hn : ∀ s : ℂ, 1 < s.re → F s ≠ 0 := by
    intro s hs
    obtain ⟨l,hn,h⟩ := ShimuraSS.product hs
    exact mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re hs) ((hl s hs).unique h ▸ hn)
  have ha : ∀ z : ℂ, z ≠ 1 → AnalyticAt ℂ F z := by
    intro z hz
    have hu : DifferentiableOn ℂ riemannZeta {1}ᶜ :=
      fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt
    exact (hu.analyticOnNhd isOpen_compl_singleton z hz).mul
      (hL.differentiableOn.analyticOnNhd isOpen_univ z (Set.mem_univ _))
  obtain ⟨D,hd,hD⟩ := LocalZ.globalBound L hl growth
  obtain ⟨C,hc,hC⟩ := LocalZ.disk F hn ha D hd hD
  refine ⟨C,hc,?_⟩
  intro t σ ht hs hu
  obtain ⟨a,b⟩ := hC t σ ht hs hu
  refine ⟨a,?_⟩
  intro β hb h1 hz
  exact b β hb h1 (mul_eq_zero_of_right _ hz)
