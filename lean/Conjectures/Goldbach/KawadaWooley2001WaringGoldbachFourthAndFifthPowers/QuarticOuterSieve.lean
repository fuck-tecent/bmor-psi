import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.CubicWeyl
import Conjectures.Goldbach.AnalyticLargeSieve
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticSpectralWeights

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Finset MeasureTheory QuarticDifference QuarticPruning
open AnalyticNumberTheory.ExponentialSums
open AnalyticNumberTheory.AdditiveNumberTheory (continuous_e)
open scoped Classical

def damp (P : ℝ) (H : ℕ) (β : ℝ) := ∑ h ∈ Icc 1 H,P/(1+|β| *h*P^3)

theorem damp_cont {P : ℝ} (hp : 0<P) (H : ℕ) : Continuous (damp P H) := by
  apply continuous_finsetSum
  intro n _
  have hg : Continuous (fun t : ℝ => 1+|t| * (n:ℝ)*P^3) :=
    continuous_const.add ((continuous_abs.mul continuous_const).mul continuous_const)
  apply continuous_const.div hg
  intro t
  positivity

theorem damp_nn {P : ℝ} (hp : 0<P) (H : ℕ) (β : ℝ) : 0 ≤ damp P H β :=
  sum_nonneg fun n _ => by positivity

private theorem damp_integral {P U : ℝ} (hP : 0<P) (hU : 0≤U) {H : ℕ} (hH : 0<H) :
    (∫ β in (0:ℝ)..U,damp P H β) ≤ (1+Real.log H)*Real.log (1+U*H*P^3)/P^2 := by
  have he := local_pruning_integral (q := 1) (by decide) hH hP hU
  simp only [Nat.gcd_one_left,Nat.cast_one,one_mul,Nat.divisors_one,card_singleton] at he
  apply le_trans (le_of_eq _) he
  apply intervalIntegral.integral_congr
  intro β hβ
  rw [Set.uIcc_of_le hU] at hβ
  simp [damp,abs_of_nonneg hβ.1]

private theorem compare_damp {P β : ℝ} (hP : 0<P) (hβ : 0≤β) (H q : ℕ) (hq : 0<q) :
    (∑ n ∈ Icc 1 H,(q.gcd n:ℝ)*P/(1+β*n*P^3)) ≤
      ((q.divisors.card:ℝ)*(1+Real.log H))*damp P H β := by
  let t := β*P^3
  have ht : 0 ≤ t := by dsimp [t];positivity
  have hg := sum_gcd_damped (H := H) hq ht
  have hh : P*((H:ℝ)/(1+t*H)) ≤ damp P H β := by
    calc
      _ = ∑ _ ∈ Icc 1 H,P/(1+t*H) := by simp [Nat.card_Icc];ring
      _ ≤ _ := by
        apply sum_le_sum
        intro n hn
        rw [abs_of_nonneg hβ,show β*(n:ℝ)*P^3=t*n by dsimp [t];ring]
        apply div_le_div_of_nonneg_left hP.le (by positivity)
        gcongr
        exact (mem_Icc.mp hn).2
  calc
    _ = P*∑ n ∈ Icc 1 H,(q.gcd n:ℝ)/(1+t*n) := by
      dsimp [t];rw [mul_sum];apply sum_congr rfl;intro n _;ring
    _ ≤ P*((H/(1+t*H))*(q.divisors.card:ℝ)*(1+Real.log H)) := mul_le_mul_of_nonneg_left hg hP.le
    _ = ((q.divisors.card:ℝ)*(1+Real.log H))*(P*(H/(1+t*H))) := by ring
    _ ≤ _ := by have hl := Real.log_natCast_nonneg H;gcongr

private theorem kernel_cont' (P W : ℝ) : Continuous (shortKernel P W) := by
  rw [show shortKernel P W = fun β => ∑ z ∈ shifts P W, e (β*(cubicPhase (z.1:ℤ) z.2:ℝ))
    from funext (kernel_eq_cubic P W)]
  exact continuous_finsetSum _ (fun _ _ => continuous_e.comp (continuous_id.mul continuous_const))

/-- On a dyadic or arbitrary denominator band, a common translated Farey
sample bound separates the cubic kernel from the remaining trigonometric
polynomial. The rational half-arcs may have different widths. -/
theorem kernel_of_samples {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∃ D : ℝ, 0<D ∧ ∀ (H : ℕ) (J : Finset ℕ) (K Q P W U A : ℝ)
      (B : ℕ → ℝ) (F : ℝ → ℂ),
      0<H → 0<P → 0≤U → 0≤A → 0<K → 0≤Q → (H:ℝ)≤P → Q≤P →
      (∀ q ∈ J, 0<q ∧ K≤q ∧ (q:ℝ)≤Q) → ⌊cutoff P W⌋≤(H:ℤ) →
      (∀ q ∈ J,0≤B q ∧ B q≤U ∧ B q*H*P^2*q≤1/100) → Continuous F →
      (∀ β ∈ Set.Icc 0 U, (∑ q ∈ J,∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ‖F ((a:ℝ)/q+β)‖^2) ≤ A) →
      (∑ q ∈ J,∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ β in (0:ℝ)..B q,max 0 (‖shortKernel P W ((a:ℝ)/q+β)‖-C*H*P^(3/4+ε))*‖F ((a:ℝ)/q+β)‖^2) ≤
        D*K^(-1/4:ℝ)*Q^(2*ε)*A*(1+Real.log H)^2*Real.log (1+U*H*P^3)/P^2 := by
  obtain ⟨C,hC,hkernel⟩ := CubicWeyl.kernel_weyl_major hε
  obtain ⟨D,hD,hdiv⟩ := card_divisors_le_rpow hε
  refine ⟨C,hC,C*D,mul_pos hC hD,?_⟩
  intro H J K Q P W U A B F hH hP hU hA hK hQ0 hHP hQP hJ hcut hB hF hsample
  have hlog := Real.log_natCast_nonneg H
  let c := C*D*K^(-1/4:ℝ)*Q^(2*ε)*(1+Real.log H)
  have hc : 0≤c := by dsimp [c];positivity
  let Z (q a : ℕ) (β : ℝ) := ‖F ((a:ℝ)/q+β)‖^2
  have hz (q a : ℕ) : Continuous (Z q a) := ((hF.comp (continuous_const.add continuous_id)).norm.pow 2)
  let G (q a : ℕ) (β : ℝ) := max 0 (‖shortKernel P W ((a:ℝ)/q+β)‖-C*H*P^(3/4+ε))*Z q a β
  have hg (q a : ℕ) : Continuous (G q a) :=
    (continuous_const.max ((((kernel_cont' P W).comp (continuous_const.add continuous_id)).norm).sub continuous_const)).mul (hz q a)
  have hl (q : ℕ) (hq : q∈J) (a : ℕ) (ha : a.Coprime q) (β : ℝ) (hβ : β∈Set.Icc 0 (B q)) :
      G q a β ≤ c*damp P H β*Z q a β := by
    have hβ0 := hβ.1
    obtain ⟨hq0,hKq,hqQ⟩ := hJ q hq
    obtain ⟨hb,_,hsm⟩ := hB q hq
    have hqr : 0<(q:ℝ) := Nat.cast_pos.mpr hq0
    have hQ : 0<Q := hqr.trans_le hqQ
    let _ : NeZero q := ⟨hq0.ne'⟩
    have hk := hkernel (a:ℤ) (by simpa using ha) hH hP hβ.1 (hqQ.trans hQP) hHP hcut
      (show β*H*P^2*q ≤ 1/100 by apply le_trans _ hsm;gcongr;exact hβ.2)
    push_cast at hk
    have hd := compare_damp hP hβ.1 H q hq0
    have hqpow : (q:ℝ)^(-1/4+ε) ≤ K^(-1/4:ℝ)*Q^ε := by
      rw [Real.rpow_add hqr]
      exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hK hKq (by norm_num))
        (Real.rpow_le_rpow hqr.le hqQ hε.le) (by positivity) (by positivity)
    have ht : (q.divisors.card:ℝ) ≤ D*Q^ε := (hdiv _ hq0).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hqr.le hqQ hε.le) hD.le)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply max_le (mul_nonneg hc (damp_nn hP H β))
    calc
      _ ≤ C*((q:ℝ)^(-1/4+ε)*(∑ n ∈ Icc 1 H,(q.gcd n:ℝ)*P/(1+β*n*P^3))) := by linarith
      _ ≤ C*((K^(-1/4:ℝ)*Q^ε)*(((D*Q^ε)*(1+Real.log H))*damp P H β)) := by
        have hnn := sum_nonneg (s := Icc 1 H) (fun n _ => by positivity : ∀ n ∈ Icc 1 H,0≤(q.gcd n:ℝ)*P/(1+β*n*P^3))
        apply mul_le_mul_of_nonneg_left _ hC.le
        apply mul_le_mul hqpow _ hnn (by positivity)
        exact hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity)) (damp_nn hP H β))
      _ = _ := by dsimp [c];rw [show 2*ε=ε+ε by ring,Real.rpow_add hQ];ring
  have hi (q : ℕ) (hq : q∈J) (a : ℕ) (ha : a∈(range q).filter (fun a => a.Coprime q)) :
      (∫ β in (0:ℝ)..B q,G q a β) ≤ ∫ β in (0:ℝ)..U,c*damp P H β*Z q a β := by
    obtain ⟨hb,hbu,hs⟩ := hB q hq
    have hd : Continuous (fun β => c*damp P H β*Z q a β) :=
      (continuous_const.mul (damp_cont hP H)).mul (hz q a)
    apply (intervalIntegral.integral_mono_on hb ((hg _ _).intervalIntegrable _ _) (hd.intervalIntegrable _ _)
      (hl _ hq _ (mem_filter.mp ha).2)).trans
    apply intervalIntegral.integral_mono_interval le_rfl hb hbu
    · exact Filter.Eventually.of_forall (fun x => mul_nonneg (mul_nonneg hc (damp_nn hP H x)) (sq_nonneg _))
    · exact hd.intervalIntegrable _ _
  have hd := damp_integral hP hU hH
  let R (q : ℕ) := (range q).filter (fun a => a.Coprime q)
  have hcont (q a : ℕ) : Continuous (fun β => c*damp P H β*Z q a β) :=
    (continuous_const.mul (damp_cont hP H)).mul (hz _ _)
  calc
    _ ≤ ∑ q ∈ J,∑ a ∈ R q,∫ β in (0:ℝ)..U,c*damp P H β*Z q a β :=
      sum_le_sum (fun q hq => sum_le_sum (hi q hq))
    _ = ∫ β in (0:ℝ)..U,∑ q ∈ J,∑ a ∈ R q,c*damp P H β*Z q a β := by
      rw [intervalIntegral.integral_finsetSum (fun q _ =>
        (continuous_finsetSum _ (fun a _ => hcont q a)).intervalIntegrable _ _)]
      apply sum_congr rfl;intro q _
      rw [intervalIntegral.integral_finsetSum (fun a _ => (hcont q a).intervalIntegrable _ _)]
    _ ≤ ∫ β in (0:ℝ)..U,(c*A)*damp P H β := by
      apply intervalIntegral.integral_mono_on hU
        ((continuous_finsetSum _ (fun q _ => continuous_finsetSum _ (fun a _ => hcont q a))).intervalIntegrable _ _)
        ((continuous_const.mul (damp_cont hP H)).intervalIntegrable _ _)
      intro β hβ
      simp_rw [←mul_sum]
      have hh := mul_le_mul_of_nonneg_left (hsample _ hβ) (mul_nonneg hc (damp_nn hP H β))
      exact hh.trans_eq (show c*damp P H β*A=(c*A)*damp P H β by ring)
    _ = (c*A)*(∫ β in (0:ℝ)..U,damp P H β) := intervalIntegral.integral_const_mul ..
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left hd (mul_nonneg hc hA)).trans_eq
      dsimp [c];ring

end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Finset MeasureTheory
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical

def poly (c : ℕ → ℂ) (N : ℕ) (α : ℝ) := ∑ n ∈ range N,c n*e ((n:ℝ)*α)

/-- The indexed analytic large sieve is uniform under a common real translation
of all Farey points. Multiplying the nth coefficient by e(nβ) preserves its norm. -/
theorem shifted_sieve (c : ℕ → ℂ) (N Q : ℕ) (β : ℝ) :
    (∑ q ∈ Icc 1 Q,∑ a ∈ (range q).filter (fun a => a.Coprime q),‖poly c N ((a:ℝ)/q+β)‖^2) ≤
      (Real.pi*N+(Q:ℝ)^2)*(∑ n ∈ range N,‖c n‖^2) := by
  let b (n : ℕ) := c n*e ((n:ℝ)*β)
  have hl := Conjectures.Goldbach.AnalyticLargeSieve 0 N Q b
  let E (x : ℝ) := Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
  have hE (x : ℝ) : E x=e x := by unfold E e;push_cast;rfl
  change (∑ q ∈ Icc 1 Q,∑ a ∈ (range q).filter _,‖∑ n ∈ Ico 0 (0+N),b n*E ((n:ℝ)*((a:ℝ)/q))‖^2) ≤ _ at hl
  simp only [zero_add,Nat.Ico_zero_eq_range,hE] at hl
  have hb (n : ℕ) : ‖b n‖=‖c n‖ := by simp [b,norm_e]
  have hs (x : ℝ) : (∑ n ∈ range N,b n*e ((n:ℝ)*x))=poly c N (x+β) := by
    apply sum_congr rfl;intro n _
    dsimp [b];rw [mul_add,e_add];ring
  simp_rw [hs,hb] at hl
  exact hl

/-- Apply the translated Farey sieve directly to a tuple-generating exponential
sum. The coefficient norm is its actual mean value, including all multiplicities. -/
theorem sampled_tuple_mean {ι : Type*} (S : Finset ι) (φ : ι → ℕ) (N Q : ℕ)
    (hN : ∀ x ∈ S,φ x<N) (β : ℝ) :
    (∑ q ∈ Icc 1 Q,∑ a ∈ (range q).filter (fun a => a.Coprime q),
      ‖genExpSum (fun _ => 1) (fun x => (φ x:ℤ)) S ((a:ℝ)/q+β)‖^2) ≤
      (Real.pi*N+(Q:ℝ)^2)*(∫ α in (0:ℝ)..1,‖genExpSum (fun _ => 1) (fun x => (φ x:ℤ)) S α‖^2) := by
  classical
  let c (n : ℕ) : ℂ := (S.filter (fun x => φ x=n)).card
  have hm : ∀ x ∈ S,φ x ∈ range N := fun x hx => mem_range.mpr (hN x hx)
  have he (α : ℝ) : genExpSum (fun _ => 1) (fun x => (φ x:ℤ)) S α = poly c N α := by
    simp only [genExpSum,one_mul,Int.cast_natCast]
    rw [←sum_fiberwise_of_maps_to hm (fun x => e (α*(φ x:ℝ)))]
    apply sum_congr rfl
    intro n _
    calc
      _ = ∑ _ ∈ S.filter (fun x => φ x=n), e ((n:ℝ)*α) := by
        apply sum_congr rfl;intro x hx
        rw [(mem_filter.mp hx).2,mul_comm]
      _ = _ := by simp [c]
  have hi := QuarticDavenport.fiber_moment S φ (range N) hm
  have hnorm : (∑ n ∈ range N,‖c n‖^2) =
      ∑ n ∈ range N,(((S.filter (fun x => φ x=n)).card:ℝ)^2) := by simp [c]
  simp_rw [he] at hi ⊢
  simpa only [hi,hnorm] using shifted_sieve c N Q β

/-- Take N ≪ P^(13/4), as for the outer dyadic tail, and denominators
q ≥ P^(1−ρ). The power in the large-sieve contribution is 1+ρ/4+2ε,
before the displayed logarithmic factors in the integral estimate. -/
theorem top_denominator_power {P K Q N A ρ ε : ℝ} (hp : 1≤P) (hε : 0≤ε)
    (hK : P^(1-ρ) ≤ K) (hQ : 0≤Q) (hQP : Q≤P) (hN : N≤A*P^(13/4:ℝ)) (hN0 : 0≤N) :
    K^(-1/4:ℝ)*Q^(2*ε)*(Real.pi*N+Q^2)/P^2 ≤
      (Real.pi*A+1)*P^(1+ρ/4+2*ε) := by
  have hp' := zero_lt_one.trans_le hp
  have hk := (Real.rpow_pos_of_pos hp' (1-ρ)).trans_le hK
  have hqpow := Real.rpow_le_rpow hQ hQP (show 0≤2*ε by linarith)
  have hn : Real.pi*N+Q^2 ≤ (Real.pi*A+1)*P^(13/4:ℝ) := by
    have h2 : Q^2 ≤ P^(13/4:ℝ) := by
      apply (pow_le_pow_left₀ hQ hQP 2).trans
      rw [←Real.rpow_natCast P 2]
      exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left hN Real.pi_pos.le,h2]
  have hA : 0≤A := nonneg_of_mul_nonneg_left (hN0.trans hN) (Real.rpow_pos_of_pos hp' _)
  apply (div_le_iff₀ (by positivity : 0<P^2)).2
  calc
    _ ≤ (P^(1-ρ))^(-1/4:ℝ)*P^(2*ε)*((Real.pi*A+1)*P^(13/4:ℝ)) := by
      apply mul_le_mul _ hn (by positivity) (by positivity)
      exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hp' _) hK (by norm_num)) hqpow (by positivity) (by positivity)
    _ = _ := by
      rw [←Real.rpow_mul hp'.le]
      calc
        _ = (Real.pi*A+1)*(P^((1-ρ)*(-1/4:ℝ))*P^(2*ε)*P^(13/4:ℝ)) := by ring
        _ = (Real.pi*A+1)*(P^(1+ρ/4+2*ε)*P^2) := by
          congr 1
          rw [←Real.rpow_add hp',←Real.rpow_add hp',←Real.rpow_natCast P 2,←Real.rpow_add hp']
          congr 1
          norm_num
          ring
        _ = _ := by ring

/-- The genuine tuple moment is the denominator-band bound's sole mean input. -/
theorem tuple_kernel_excess {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∃ D : ℝ, 0<D ∧ ∀ (H N Q : ℕ) (J : Finset ℕ)
      (K P W U : ℝ) (B : ℕ → ℝ) {ι : Type} (S : Finset ι) (φ : ι → ℕ),
      (∀ x ∈ S,φ x<N) → 0<H → 0<P → 0≤U → 0<K → (H:ℝ)≤P → (Q:ℝ)≤P →
      (∀ q ∈ J,0<q ∧ K≤q ∧ q≤Q) → ⌊KawadaWooley.QuarticDifference.cutoff P W⌋≤(H:ℤ) →
      (∀ q ∈ J,0≤B q ∧ B q≤U ∧ B q*H*P^2*q≤1/100) →
      let F := genExpSum (fun _ => 1) (fun x => (φ x:ℤ)) S
      (∑ q ∈ J,∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ β in (0:ℝ)..B q,max 0 (‖KawadaWooley.QuarticDifference.shortKernel P W ((a:ℝ)/q+β)‖-C*H*P^(3/4+ε))*‖F ((a:ℝ)/q+β)‖^2) ≤
        D*K^(-1/4:ℝ)*(Q:ℝ)^(2*ε)*((Real.pi*N+(Q:ℝ)^2)*(∫ α in (0:ℝ)..1,‖F α‖^2))*
          (1+Real.log H)^2*Real.log (1+U*H*P^3)/P^2 := by
  obtain ⟨C,hC,D,hD,h⟩ := kernel_of_samples hε
  refine ⟨C,hC,D,hD,?_⟩
  intro H N Q J K P W U B ι S φ hN hH hp hU hK hHP hQP hband hcut hB F
  have hm : 0≤∫ α in (0:ℝ)..1,‖F α‖^2 := intervalIntegral.integral_nonneg (by norm_num) (fun α _ => sq_nonneg _)
  apply h H J K Q P W U _ B F hH hp hU (by positivity) hK (by positivity) hHP hQP
    (fun q hq => ⟨(hband q hq).1,(hband q hq).2.1,by exact_mod_cast (hband q hq).2.2⟩) hcut hB (continuous_genExpSum ..)
  intro β _
  apply le_trans _ (sampled_tuple_mean S φ N Q hN β)
  apply sum_le_sum_of_subset_of_nonneg (fun q hq => mem_Icc.mpr ⟨(hband q hq).1,(hband q hq).2.2⟩)
  intro q _ _
  exact sum_nonneg fun a _ => sq_nonneg _

end KawadaWooley.QuarticOuterArcs
end
end
