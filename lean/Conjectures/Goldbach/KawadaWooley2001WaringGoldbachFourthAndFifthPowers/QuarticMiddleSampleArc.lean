import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticOuterSieve
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticMiddleBlocks
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticMiddleWidth
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticTypeIError
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticArcBands

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Finset MeasureTheory QuarticDifference
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical

/-- The large sieve for the remaining tuple after one or more dyadic blocks
have been bounded at the reduced sample points. -/
theorem sampled_remainder_kernel {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∃ D : ℝ, 0<D ∧ ∀ (H N Q : ℕ) (J : Finset ℕ)
      (K P W U A : ℝ) (g : ℝ → ℂ) (B : ℕ → ℝ) {ι : Type} (S : Finset ι) (φ : ι → ℕ),
      (∀ x ∈ S,φ x<N) → 0<H → 0<P → 0≤U → 0<K → (H:ℝ)≤P → (Q:ℝ)≤P →
      (∀ q ∈ J,0<q ∧ K≤q ∧ q≤Q) → ⌊cutoff P W⌋≤(H:ℤ) →
      (∀ q ∈ J,0≤B q ∧ B q≤U ∧ B q*H*P^2*q≤1/100) →
      Continuous g → (∀ β ∈ Set.Icc 0 U, ∀ q ∈ J, ∀ a ∈ range q, a.Coprime q → ‖g ((a:ℝ)/q+β)‖≤A) →
      let F := genExpSum (fun _ => 1) (fun x => (φ x:ℤ)) S
      (∑ q ∈ J,∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ β in (0:ℝ)..B q,max 0 (‖shortKernel P W ((a:ℝ)/q+β)‖-C*H*P^(3/4+ε))*
          ‖g ((a:ℝ)/q+β)*F ((a:ℝ)/q+β)‖^2) ≤
          D*K^(-1/4:ℝ)*(Q:ℝ)^(2*ε)*(A^2*((Real.pi*N+(Q:ℝ)^2)*(∫ α in (0:ℝ)..1,‖F α‖^2)))*
            (1+Real.log H)^2*Real.log (1+U*H*P^3)/P^2 := by
  obtain ⟨C,hC,D,hD,h⟩ := kernel_of_samples hε
  refine ⟨C,hC,D,hD,?_⟩
  intro H N Q J K P W U A g B ι S φ hN hH hp hU hK hHP hQP hband hcut hB hg hcap F
  let T := (Real.pi*N+(Q:ℝ)^2)*(∫ α in (0:ℝ)..1,‖F α‖^2)
  have hm : 0≤∫ α in (0:ℝ)..1,‖F α‖^2 := intervalIntegral.integral_nonneg (by norm_num) (fun α _ => sq_nonneg _)
  have hT : 0≤T := by dsimp [T]; positivity
  have hsm (β : ℝ) (hb : β ∈ Set.Icc 0 U) :
      (∑ q ∈ J,∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ‖g ((a:ℝ)/q+β)*F ((a:ℝ)/q+β)‖^2) ≤ A^2*T := by
    calc
      _ ≤ ∑ q ∈ J,∑ a ∈ (range q).filter (fun a => a.Coprime q),
          A^2*‖F ((a:ℝ)/q+β)‖^2 := by
        apply sum_le_sum
        intro q hq
        apply sum_le_sum
        intro a ha
        obtain ⟨ha,hcop⟩ := mem_filter.mp ha
        rw [norm_mul,mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hcap β hb q hq a ha hcop) 2) (sq_nonneg _)
      _ = A^2*(∑ q ∈ J,∑ a ∈ (range q).filter (fun a => a.Coprime q),‖F ((a:ℝ)/q+β)‖^2) := by
        simp_rw [←mul_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply le_trans _ (sampled_tuple_mean S φ N Q hN β)
        apply sum_le_sum_of_subset_of_nonneg (fun q hq => mem_Icc.mpr ⟨(hband q hq).1,(hband q hq).2.2⟩)
        intro q _ _
        exact sum_nonneg fun a _ => sq_nonneg _
  exact h H J K Q P W U (A^2*T) B (fun α => g α*F α) hH hp hU (by positivity) hK (by positivity) hHP hQP
    (fun q hq => ⟨(hband q hq).1,(hband q hq).2.1,by exact_mod_cast (hband q hq).2.2⟩)
    hcut hB (hg.mul (continuous_genExpSum ..)) hsm
end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Finset MeasureTheory QuarticDifference QuarticFirstRepeated QuarticWeight
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical

/-- Uniform local approximation on a dyadic denominator band, with both
the complete fourth-power term and the imperfect rational sum. -/
theorem band_block_all {ε : ℝ} (hε : 0<ε) :
    ∃ E : ℝ, 0<E ∧ ∀ (q a : ℕ) (Y K Q β : ℝ), 0<q → a.Coprime q →
      0<Y → 0<K → K≤q → (q:ℝ)≤Q → |β| *Y^3*q≤1/64 →
        ‖block Y ((a:ℝ)/q+β)‖ ≤ E*(Y*K^(-(1/4):ℝ)+Q^(7/8+ε)) := by
  obtain ⟨C,hC,h⟩ := block_with_error hε
  let D := (4:ℝ)^256
  have hD : 1≤D := by dsimp [D];norm_num
  refine ⟨C*D,by dsimp [D];positivity,?_⟩
  intro q a Y K Q β hq ha hY hK hKq hqQ hβ
  have hqr : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hw := ((w4_bounds hq).2).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hK hKq (by norm_num : -(1/4:ℝ)≤0)) (by positivity))
  have hpow := Real.rpow_le_rpow hqr.le hqQ (by positivity : (0:ℝ)≤7/8+ε)
  apply (h q a hq ha Y β hY hβ).trans
  calc
    _ ≤ C*((D*K^(-(1/4):ℝ))*Y+Q^(7/8+ε)) := by gcongr
    _ ≤ _ := by
      have hh := mul_nonneg (sub_nonneg.mpr hD) (Real.rpow_nonneg (hqr.le.trans hqQ) (7/8+ε))
      nlinarith only [mul_nonneg hC.le hh]

/-- On a middle band, take the specified quartic blocks out of the translated
large sieve. The Fourier length N and the true mean refer only to the remaining tuple. -/
theorem sampled_block_product {ε : ℝ} (hε : 0<ε) :
    ∃ C D E : ℝ, 0<C ∧ 0<D ∧ 0<E ∧ ∀ (H N Q : ℕ) (J : Finset ℕ) (K P W U : ℝ)
      (B : ℕ → ℝ) (I : Finset ℕ) (Y : ℕ → ℝ) {ι : Type} (S : Finset ι) (φ : ι → ℕ),
      (∀ x ∈ S,φ x<N) → 0<H → 0<P → 0≤U → 0<K → (H:ℝ)≤P → (Q:ℝ)≤P →
      (∀ q ∈ J,0<q ∧ K≤q ∧ q≤Q) → ⌊cutoff P W⌋≤(H:ℤ) →
      (∀ q ∈ J,0≤B q ∧ B q≤U ∧ B q*H*P^2*q≤1/100) →
      (∀ i ∈ I, 0<Y i ∧ U*(Y i)^3*Q≤1/64) →
      let F := genExpSum (fun _ => 1) (fun x => (φ x:ℤ)) S
      (∑ q ∈ J,∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ β in (0:ℝ)..B q,max 0 (‖shortKernel P W ((a:ℝ)/q+β)‖-C*H*P^(3/4+ε))*
          ‖(∏ i ∈ I,block (Y i) ((a:ℝ)/q+β))*F ((a:ℝ)/q+β)‖^2) ≤
          D*K^(-1/4:ℝ)*(Q:ℝ)^(2*ε)*((∏ i ∈ I,E*(Y i*K^(-(1/4):ℝ)+(Q:ℝ)^(7/8+ε)))^2*
          ((Real.pi*N+(Q:ℝ)^2)*(∫ α in (0:ℝ)..1,‖F α‖^2)))*
          (1+Real.log H)^2*Real.log (1+U*H*P^3)/P^2 := by
  obtain ⟨C,hC,D,hD,h⟩ := sampled_remainder_kernel hε
  obtain ⟨E,hE,he⟩ := band_block_all hε
  refine ⟨C,D,E,hC,hD,hE,?_⟩
  intro H N Q J K P W U B I Y ι S φ hN hH hp hU hK hHP hQP hband hcut hB hY F
  apply h H N Q J K P W U _ (fun α => ∏ i ∈ I,block (Y i) α) B S φ hN hH hp hU hK hHP hQP hband hcut hB
  · exact continuous_finsetProd _ (fun i _ => continuous_genExpSum ..)
  · intro β hβ q hq a ha hcop
    have hqQ : (q:ℝ)≤Q := by exact_mod_cast (hband q hq).2.2
    rw [norm_prod]
    apply prod_le_prod₀ (fun i _ => norm_nonneg _)
    intro i hi
    obtain ⟨hy,hs⟩ := hY i hi
    apply he q a (Y i) K Q β (hband q hq).1 hcop hy hK (hband q hq).2.1 hqQ
    rw [abs_of_nonneg hβ.1]
    apply le_trans _ hs
    exact mul_le_mul (mul_le_mul_of_nonneg_right hβ.2 (by positivity)) hqQ (Nat.cast_nonneg _) (by positivity)
end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Finset MeasureTheory QuarticDifference QuarticFirstRepeated QuarticRanges
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical

/-- Translated large-sieve estimate for actual products of diminishing dyadic
quartic sums. The Fourier length is determined by the largest remaining block. -/
theorem sampled_dyadic_tail {ε : ℝ} (hε : 0<ε) :
    ∃ C D E : ℝ, 0<C ∧ 0<D ∧ 0<E ∧ ∀ (H Q r : ℕ) (J : Finset ℕ) (K P W U T : ℝ)
      (B : ℕ → ℝ) (I : Finset ℕ) (Y : ℕ → ℝ) (Z : Fin r → ℝ),
      0<H → 0<P → 0≤U → 0<K → (H:ℝ)≤P → (Q:ℝ)≤P →
      (∀ q ∈ J,0<q ∧ K≤q ∧ q≤Q) → ⌊cutoff P W⌋≤(H:ℤ) →
      (∀ q ∈ J,0≤B q ∧ B q≤U ∧ B q*H*P^2*q≤1/100) →
      (∀ i ∈ I, 0<Y i ∧ U*(Y i)^3*Q≤1/64) → 0≤T → (∀ i, Z i≤T) →
      let F := fun α => ∏ i,block (Z i) α
      (∑ q ∈ J,∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ β in (0:ℝ)..B q,max 0 (‖shortKernel P W ((a:ℝ)/q+β)‖-C*H*P^(3/4+ε))*
          ‖(∏ i ∈ I,block (Y i) ((a:ℝ)/q+β))*F ((a:ℝ)/q+β)‖^2) ≤
          D*K^(-1/4:ℝ)*(Q:ℝ)^(2*ε)*((∏ i ∈ I,E*(Y i*K^(-(1/4):ℝ)+(Q:ℝ)^(7/8+ε)))^2*
            ((Real.pi*(r*(2*T)^4+1)+(Q:ℝ)^2)*(∫ α in (0:ℝ)..1,‖F α‖^2)))*
          (1+Real.log H)^2*Real.log (1+U*H*P^3)/P^2 := by
  obtain ⟨C,D,E,hC,hD,hE,h⟩ := sampled_block_product hε
  refine ⟨C,D,E,hC,hD,hE,?_⟩
  intro H Q r J K P W U T B I Y Z hH hp hU hK hHP hQP hband hcut hB hY hT hZ F
  let S := Fintype.piFinset (fun i => dyadic (Z i))
  let φ := fun u : Fin r → ℕ => ∑ i,(u i)^4
  let N := r*⌊2*T⌋₊^4+1
  have hb (u : Fin r → ℕ) (hu : u∈S) : φ u<N := by
    have hh : φ u ≤ ∑ _i : Fin r,⌊2*T⌋₊^4 := by
      apply sum_le_sum
      intro i _
      apply Nat.pow_le_pow_left
      have hi := mem_Ioc.mp (Fintype.mem_piFinset.mp hu i)
      exact hi.2.trans (Nat.floor_mono (by linarith [hZ i]))
    simpa [N] using Nat.lt_succ_of_le hh
  have hF (α : ℝ) : F α=genExpSum (fun _ => 1) (fun u => (φ u:ℤ)) S α := by
    dsimp only [F,S,block,genExpSum]
    simp only [one_mul,Finset.prod_univ_sum]
    apply sum_congr rfl
    intro u _
    rw [←e_sum,←Finset.mul_sum]
    simp [φ]
  have h' := h H N Q J K P W U B I Y S φ hb hH hp hU hK hHP hQP hband hcut hB hY
  dsimp only at h'
  simp_rw [←hF] at h'
  apply h'.trans
  have hN : (N:ℝ)≤r*(2*T)^4+1 := by dsimp [N];push_cast;gcongr;exact Nat.floor_le (by positivity)
  have hm := intervalIntegral.integral_nonneg (μ:=MeasureTheory.volume) (by norm_num : (0:ℝ)≤1) (fun x _ => sq_nonneg ‖F x‖)
  have hlog := Real.log_natCast_nonneg H
  have hlog' := Real.log_nonneg (le_add_of_nonneg_right (by positivity) : 1≤1+U*H*P^3)
  gcongr
end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs

/-- On one dyadic band, the maximal displacement comes from the lower
endpoint R. Combining Q≤2R with Q≤P^(3/4) controls the longest quartic
block at every translated sample, including the band at P^(3/4). -/
theorem band_local_width {P Y : ℝ} {R Q : ℕ} (hp : 1≤P) (hR : 0<R) (hQ : 0<Q)
    (hQR : (Q:ℝ)≤2*R) (hQP : (Q:ℝ)≤P^(3/4:ℝ)) (hy : 0≤Y) (hy' : Y≤P^(13/16:ℝ)) :
    middleWidth P R*Y^3*Q≤1/64 := by
  have hp0 := zero_lt_one.trans_le hp
  have hr : 0<(R:ℝ) := Nat.cast_pos.mpr hR
  have hq : 0<(Q:ℝ) := Nat.cast_pos.mpr hQ
  have ha : (2:ℝ)^(1/4:ℝ)≤3/2 := by
    calc _ ≤ ((3/2:ℝ)^4)^(1/4:ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
         _ = _ := by rw [←Real.rpow_natCast (3/2:ℝ) 4,←Real.rpow_mul (by norm_num)];norm_num
  have h1 : (Q:ℝ)^(1/4:ℝ)≤(3/2)*(R:ℝ)^(1/4:ℝ) := by
    calc _ ≤ (2*R:ℝ)^(1/4:ℝ) := Real.rpow_le_rpow hq.le hQR (by norm_num)
         _ ≤ _ := by rw [Real.mul_rpow (by norm_num) hr.le];exact mul_le_mul_of_nonneg_right ha (by positivity)
  have h2 : (Q:ℝ)^(3/4:ℝ)≤P^(9/16:ℝ) := by
    calc _ ≤ (P^(3/4:ℝ))^(3/4:ℝ) := Real.rpow_le_rpow hq.le hQP (by norm_num)
         _ = _ := by rw [←Real.rpow_mul hp0.le];norm_num
  have h3 := mul_le_mul h1 h2 (Real.rpow_nonneg hq.le _) (by positivity)
  rw [←Real.rpow_add hq,show (1/4:ℝ)+3/4=1 by norm_num,Real.rpow_one] at h3
  have hh := mul_le_mul (pow_le_pow_left₀ hy hy' 3) h3 hq.le (by positivity)
  have he : (P^(13/16:ℝ))^3*P^(9/16:ℝ)=P^3 := by
    rw [←Real.rpow_natCast (P^(13/16:ℝ)) 3,←Real.rpow_mul hp0.le,←Real.rpow_add hp0];norm_num
  have hd := Real.rpow_pos_of_pos hr (1/4:ℝ)
  unfold middleWidth
  field_simp
  nlinarith only [hh,mul_le_mul_of_nonneg_right he.le (show 0≤3/2*(R:ℝ)^(1/4:ℝ) by positivity),
    mul_nonneg (pow_nonneg hp0.le 3) hd.le]

theorem width_decreasing {P : ℝ} (hp : 0<P) {R q : ℕ} (hR : 0<R) (hrq : R≤q) :
    middleWidth P q ≤ middleWidth P R := by
  have hr : 0<(R:ℝ) := Nat.cast_pos.mpr hR
  unfold middleWidth
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le (Nat.cast_le.mpr hrq) (by norm_num)) (by positivity)
end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Finset Filter MeasureTheory QuarticDifference QuarticFirstRepeated

/-- Uniform removal of the rational approximation errors from the cutoff Q
of a sample band. Each removed dyadic block costs at most one factor P^η. -/
theorem block_band_size {P R Q y c η : ℝ} (hp : 1≤P) (hR : 1≤R) (hc : R=P^c)
    (hQ : 0≤Q) (hq : Q≤2*R) (hrp : R≤P) (hη : 0≤η) (hη' : η≤1/8) :
    P^y*R^(-(1/4):ℝ)+Q^(7/8+η) ≤ 2*P^η*(P^(y-c/4)+P^(7*c/8)) := by
  have hp0 := zero_lt_one.trans_le hp
  have hr := zero_lt_one.trans_le hR
  have he : 0≤7/8+η := by linarith
  have h2 : (2:ℝ)^(7/8+η)≤2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    (by linarith only [hη'] : 7/8+η≤1)).trans_eq (Real.rpow_one _)
  have h₁ : P^y*R^(-(1/4):ℝ)=P^(y-c/4) := by
    rw [hc,←Real.rpow_mul hp0.le,←Real.rpow_add hp0];congr 1;ring
  have h₂ : Q^(7/8+η) ≤ 2*P^η*P^(7*c/8) := by
    apply (Real.rpow_le_rpow hQ hq he).trans
    rw [Real.mul_rpow (by norm_num) hr.le,Real.rpow_add hr]
    have hR7 : R^(7/8:ℝ)=P^(7*c/8) := by rw [hc,←Real.rpow_mul hp0.le];congr 1;ring
    rw [hR7]
    calc _ ≤ 2*(P^(7*c/8)*P^η) := mul_le_mul h2 (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hrp hη) (by positivity)) (by positivity) (by norm_num)
         _ = _ := by ring
  have hone := Real.one_le_rpow hp hη
  rw [h₁]
  nlinarith only [h₂,mul_le_mul_of_nonneg_right hone (Real.rpow_nonneg hp0.le (y-c/4)),Real.rpow_nonneg hp0.le (y-c/4)]

/-- The Fourier length of the sampled tuple and the Farey spacing are both
bounded by its longest block to the fourth power in the ranges used here. -/
theorem sample_frequency_cost {P R Q c w : ℝ} (hp : 1≤P) (hR : R=P^c) (hQ0 : 0≤Q)
    (hQ : Q≤2*R) (hw : 0≤w) (hc : 2*c≤4*w) (r : ℕ) :
    Real.pi*(r*(2*P^w)^4+1)+Q^2 ≤ (16*Real.pi*r+Real.pi+4)*P^(4*w) := by
  have hp0 := zero_lt_one.trans_le hp
  have ha : (P^w)^4=P^(4*w) := by rw [←Real.rpow_mul_natCast hp0.le];congr 1;push_cast;ring
  have hb : Q^2≤4*P^(4*w) := by
    apply (pow_le_pow_left₀ hQ0 hQ 2).trans
    rw [mul_pow,hR,←Real.rpow_mul_natCast hp0.le]
    norm_num
    exact Real.rpow_le_rpow_of_exponent_le hp (by linarith)
  have hone := Real.one_le_rpow hp (by positivity : 0≤4*w)
  rw [mul_pow,ha]
  nlinarith only [hb,mul_le_mul_of_nonneg_left hone Real.pi_pos.le]
end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Finset

/-- Taking at most two actual quartic factors out of the translated
sieve costs four arbitrarily small powers of P after squaring. -/
theorem sample_product_cost (I : Finset ℕ) (y : ℕ→ℝ) {P R Q c η E : ℝ}
    (hp : 1≤P) (hR : 1≤R) (hc : R=P^c) (hQ : 0≤Q) (hq : Q≤2*R) (hrp : R≤P)
    (hη : 0≤η) (hη' : η≤1/8) (hE : 0≤E) (hI : I.card≤2) :
    (∏ i ∈ I,E*(P^(y i)*R^(-(1/4):ℝ)+Q^(7/8+η)))^2 ≤
      (1+2*E)^4*P^(4*η)*(∏ i ∈ I,(P^(y i-c/4)+P^(7*c/8)))^2 := by
  have hp0 := zero_lt_one.trans_le hp
  let A := fun i => P^(y i-c/4)+P^(7*c/8)
  let L := (1+2*E)*P^η
  have ha (i : ℕ) : 0≤A i := by dsimp [A];positivity
  have hL : 1≤L := by
    have he : 1≤1+2*E := by linarith
    exact one_le_mul_of_one_le_of_one_le he (Real.one_le_rpow hp hη)
  have hcap (i : ℕ) : E*(P^(y i)*R^(-(1/4):ℝ)+Q^(7/8+η)) ≤ L*A i := by
    have h := mul_le_mul_of_nonneg_left (block_band_size (y:=y i) hp hR hc hQ hq hrp hη hη') hE
    dsimp only [L,A]
    nlinarith only [h,mul_nonneg (Real.rpow_nonneg hp0.le η) (ha i)]
  have hnon (i : ℕ) : 0≤E*(P^(y i)*R^(-(1/4):ℝ)+Q^(7/8+η)) := by positivity
  have hh := prod_le_prod₀ (fun i (_ : i∈I) => hnon i) (fun i (_ : i∈I) => hcap i)
  have hs : (∏ i ∈ I,L*A i) = L^I.card*(∏ i ∈ I,A i) := by rw [prod_mul_distrib,prod_const]
  have hi : L^I.card≤L^2 := pow_le_pow_right₀ hL hI
  have ht := (hh.trans_eq hs).trans (mul_le_mul_of_nonneg_right hi (prod_nonneg (fun i _ => ha i)))
  apply (pow_le_pow_left₀ (prod_nonneg (fun i _ => hnon i)) ht 2).trans_eq
  rw [show P^(4*η)=(P^η)^4 by rw [←Real.rpow_mul_natCast hp0.le];congr 1;push_cast;ring]
  dsimp only [A,L]
  ring
end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Finset

/-- Scalar normalization of the translated large sieve on either outer
stage. The arithmetic inequality hdiag is supplied by the one- or two-block
power estimate; hm is the actual second moment of the remaining tuple. -/
theorem sampled_cost_to_diagonal (I : Finset ℕ) (y : ℕ→ℝ) (r : ℕ)
    {P R Q c v m b η E M A : ℝ} (hp : 1≤P) (hR : 1≤R) (hc : R=P^c) (hQ : 0≤Q)
    (hq : Q≤2*R) (hrp : R≤P) (hqp : Q≤P) (hη : 0≤η) (hη' : η≤1/8) (hE : 0≤E)
    (hI : I.card≤2) (hv : 0≤v) (hfreq : 2*c≤4*v)
    (hM : 0≤M) (hA : 0≤A) (hm : M≤A*P^(m+η))
    (hdiag : P^(-c/4)*(∏ i ∈ I,(P^(y i-c/4)+P^(7*c/8)))^2*P^(4*v)*P^m ≤ 16*P^(b+2)) :
    R^(-(1/4):ℝ)*Q^(2*η)*((∏ i ∈ I,E*(P^(y i)*R^(-(1/4):ℝ)+Q^(7/8+η)))^2*
       ((Real.pi*(r*(2*P^v)^4+1)+Q^2)*M)) ≤
      (16*(1+2*E)^4*(16*Real.pi*r+Real.pi+4)*A)*P^(b+2+7*η) := by
  have hp0 := zero_lt_one.trans_le hp
  let V := (∏ i ∈ I,(P^(y i-c/4)+P^(7*c/8)))^2
  let G := 16*Real.pi*r+Real.pi+4
  let D := (1+2*E)^4*G*A
  have hD : 0≤D := by dsimp [D,G];positivity
  have hG : 0≤G := by dsimp [G];positivity
  have hV : 0≤V := sq_nonneg _
  have hh := sample_product_cost I y hp hR hc hQ hq hrp hη hη' hE hI
  have hf := sample_frequency_cost hp hc hQ hq hv hfreq r
  have hu : R^(-(1/4):ℝ)=P^(-c/4) := by rw [hc,←Real.rpow_mul hp0.le];congr 1;ring
  have hqp' := Real.rpow_le_rpow hQ hqp (show 0≤2*η by positivity)
  rw [hu] at hh
  rw [hu]
  calc
    _ ≤ P^(-c/4)*P^(2*η)*(((1+2*E)^4*P^(4*η)*V)*((G*P^(4*v))*(A*P^(m+η)))) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hqp' (by positivity)) _ (by positivity) (by positivity)
      apply mul_le_mul hh _ (by positivity) (by positivity)
      exact mul_le_mul hf hm hM (by positivity)
    _ = D*P^(7*η)*(P^(-c/4)*V*P^(4*v)*P^m) := by
      rw [Real.rpow_add hp0 m η,show 7*η=(2*η+4*η)+η by ring,Real.rpow_add hp0 (2*η+4*η) η,
        Real.rpow_add hp0 (2*η) (4*η)]
      dsimp only [D]
      ring
    _ ≤ D*P^(7*η)*(16*P^(b+2)) := mul_le_mul_of_nonneg_left hdiag (by positivity)
    _ = _ := by
      rw [Real.rpow_add hp0 (b+2) (7*η)]
      dsimp only [D,G]
      ring
end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Filter Finset MeasureTheory QuarticDifference QuarticFirstRepeated

/-- Apply the sampled estimate at the same widths as the lower-band
estimate and the full unit-interval major-arc cover. -/
theorem sampled_actual_band {η : ℝ} (hη : 0<η) :
    ∃ C D E : ℝ,0<C ∧ 0<D ∧ 0<E ∧ ∀ (H R Q r : ℕ) (J I : Finset ℕ) (P W T : ℝ)
      (Y : ℕ→ℝ) (Z : Fin r→ℝ), 1≤P → 0<H → 0<R → 0<Q → (Q:ℝ)≤2*R → (Q:ℝ)≤P^(3/4:ℝ) →
      (H:ℝ)≤P^(7/16:ℝ) → (∀ q∈J,R≤q ∧ q≤Q) → ⌊cutoff P W⌋≤(H:ℤ) →
      (∀ i∈I,0<Y i ∧ Y i≤P^(13/16:ℝ)) → 0≤T → (∀ i,Z i≤T) →
      let F := fun α => ∏ i,block (Z i) α
      (∑ q ∈ J,∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ β in (0:ℝ)..middleWidth P q,max 0 (‖shortKernel P W ((a:ℝ)/q+β)‖-C*H*P^(3/4+η))*
          ‖(∏ i ∈ I,block (Y i) ((a:ℝ)/q+β))*F ((a:ℝ)/q+β)‖^2) ≤
          D*(R:ℝ)^(-1/4:ℝ)*(Q:ℝ)^(2*η)*((∏ i ∈ I,E*(Y i*(R:ℝ)^(-(1/4):ℝ)+(Q:ℝ)^(7/8+η)))^2*
            ((Real.pi*(r*(2*T)^4+1)+(Q:ℝ)^2)*(∫ α in (0:ℝ)..1,‖F α‖^2)))*
          (1+Real.log H)^2*Real.log (1+(H:ℝ)/100)/P^2 := by
  obtain ⟨C,D,E,hC,hD,hE,h⟩ := sampled_dyadic_tail hη
  refine ⟨C,D,E,hC,hD,hE,?_⟩
  intro H R Q r J I P W T Y Z hp hH hR hQ hQR hQP hHP hband hcut hY hT hZ F
  have hp0 := zero_lt_one.trans_le hp
  have hr : 0<(R:ℝ) := Nat.cast_pos.mpr hR
  have hw (q : ℕ) (hq : q∈J) := middle_width_bounds (Y:=0) (Z:=0) hp (hR.trans_le (hband q hq).1)
    ((show (q:ℝ)≤Q by exact_mod_cast (hband q hq).2).trans hQP) hHP le_rfl (by positivity) le_rfl (by positivity)
  have hU : 0 ≤ middleWidth P R := by unfold middleWidth;positivity
  have hr1 : 1≤(R:ℝ) := by exact_mod_cast hR
  have hU' : middleWidth P R≤1/(100*P^3) := by
    unfold middleWidth
    apply one_div_le_one_div_of_le (by positivity)
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hr1 (by norm_num))
  have ht := h H Q r J R P W (middleWidth P R) T (middleWidth P) I Y Z hH hp0 hU hr
    (hHP.trans ((Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (7/16:ℝ)≤1)).trans_eq (Real.rpow_one _)))
    (hQP.trans ((Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (3/4:ℝ)≤1)).trans_eq (Real.rpow_one _)))
    (fun q hq => ⟨hR.trans_le (hband q hq).1,by exact_mod_cast (hband q hq).1,(hband q hq).2⟩) hcut
    (fun q hq => ⟨(hw q hq).1,width_decreasing hp0 hR (hband q hq).1,(hw q hq).2.2.1⟩)
    (fun i hi => ⟨(hY i hi).1,band_local_width hp hR hQ hQR hQP (hY i hi).1.le (hY i hi).2⟩) hT hZ
  apply ht.trans
  have hm := intervalIntegral.integral_nonneg (μ:=volume) (by norm_num : (0:ℝ)≤1) (fun α _ => sq_nonneg ‖F α‖)
  have hlog := Real.log_natCast_nonneg H
  have hb : middleWidth P R*H*P^3 ≤ H/100 := by
    calc _ ≤ 1/(100*P^3)*H*P^3 := by gcongr
         _ = _ := by field_simp
  have hh := Real.log_le_log (by positivity : 0<1+middleWidth P R*H*P^3)
    (show 1+middleWidth P R*H*P^3 ≤ 1+H/100 by linarith only [hb])
  gcongr
end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Filter Finset MeasureTheory QuarticDifference QuarticFirstRepeated

set_option maxHeartbeats 650000 in
/-- Normalization of the analytic bound on a single clipped dyadic band.
Only the mean estimate for its remaining genuine blocks and the explicit
scalar exponent inequality depend on which stage and band have been chosen. -/
theorem sampled_band_normalized {η : ℝ} (hη : 0<η) (hη' : η≤1/8) :
    ∃ C K : ℝ,0<C ∧ 0<K ∧ ∀ (H R Q r : ℕ) (J I : Finset ℕ) (P W c v m b A : ℝ)
      (y : ℕ→ℝ) (Z : Fin r→ℝ), 1≤P → 0<H → 0<R → 0<Q → (R:ℝ)=P^c →
      (R:ℝ)≤P → (Q:ℝ)≤2*R → (Q:ℝ)≤P^(3/4:ℝ) → (H:ℝ)≤P^(7/16:ℝ) →
      (∀ q∈J,R≤q ∧ q≤Q) → ⌊cutoff P W⌋≤(H:ℤ) → I.card≤2 →
      (∀ i∈I,y i≤13/16) → 0≤v → 2*c≤4*v → (∀ i,Z i≤P^v) → 0≤A →
      let F := fun α => ∏ i,block (Z i) α
      (∫ α in (0:ℝ)..1,‖F α‖^2)≤A*P^(m+η) →
      P^(-c/4)*(∏ i∈I,(P^(y i-c/4)+P^(7*c/8)))^2*P^(4*v)*P^m≤16*P^(b+2) →
      (∑ q ∈ J,∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ β in (0:ℝ)..middleWidth P q,max 0 (‖shortKernel P W ((a:ℝ)/q+β)‖-C*H*P^(3/4+η))*
          ‖(∏ i ∈ I,block (P^(y i)) ((a:ℝ)/q+β))*F ((a:ℝ)/q+β)‖^2) ≤
        K*(16*Real.pi*r+Real.pi+4)*A*(1+Real.log P)^3*P^(b+7*η) := by
  obtain ⟨C,D,E,hC,hD,hE,h⟩ := sampled_actual_band hη
  refine ⟨C,16*D*(1+2*E)^4,hC,by positivity,?_⟩
  intro H R Q r J I P W c v m b A y Z hp hH hR hQ hc hR' hQR hQP hHP hJ hcut hI hy hv hfreq hZ hA F hm hs
  have hp0 := zero_lt_one.trans_le hp
  have hP (a : ℝ) (ha : a≤1) : P^a≤P := (Real.rpow_le_rpow_of_exponent_le hp ha).trans_eq (Real.rpow_one _)
  have hH' := hHP.trans (hP _ (by norm_num))
  have hQ' := hQP.trans (hP _ (by norm_num))
  have hM := intervalIntegral.integral_nonneg (μ:=volume) (by norm_num : (0:ℝ)≤1) (fun α _ => sq_nonneg ‖F α‖)
  have h₁ := Real.log_le_log (Nat.cast_pos.mpr hH) hH'
  have h₂ : Real.log (1+(H:ℝ)/100)≤1+Real.log P := by
    have hh := Real.log_le_log (by positivity : 0<1+(H:ℝ)/100) (by linarith : 1+(H:ℝ)/100≤2*P)
    rw [Real.log_mul (by norm_num) hp0.ne'] at hh
    linarith only [hh,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hb := h H R Q r J I P W (P^v) (fun i => P^(y i)) Z hp hH hR hQ hQR hQP hHP hJ hcut
    (fun i hi => ⟨by positivity,Real.rpow_le_rpow_of_exponent_le hp (hy i hi)⟩) (by positivity) hZ
  have hu := sampled_cost_to_diagonal I y r hp (show 1≤(R:ℝ) by exact_mod_cast hR) hc (Nat.cast_nonneg Q)
    hQR hR' hQ' hη.le hη' hE.le hI hv hfreq hM hA hm hs
  have hHlog := Real.log_natCast_nonneg H
  have hPlog := Real.log_nonneg hp
  have hlog := Real.log_nonneg (le_add_of_nonneg_right (by positivity) : 1≤1+(H:ℝ)/100)
  let G := 16*Real.pi*r+Real.pi+4
  have hG : 0≤G := by dsimp [G];positivity
  apply hb.trans
  apply (div_le_iff₀ (by positivity : 0<P^2)).mpr
  calc
    _ ≤ D*((16*(1+2*E)^4*G*A)*P^(b+2+7*η))*(1+Real.log P)^2*(1+Real.log P) := by
      apply mul_le_mul _ h₂ hlog (by positivity)
      apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) (by linarith only [h₁] : 1+Real.log H≤1+Real.log P) 2)
        (sq_nonneg _) (by positivity)
      simpa only [G,F,neg_div,mul_assoc] using mul_le_mul_of_nonneg_left hu hD.le
    _ = _ := by
      rw [show b+2+7*η=(b+7*η)+2 by ring,Real.rpow_add hp0 (b+7*η) 2]
      norm_num only [Real.rpow_ofNat]
      dsimp only [G]
      ring
end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Finset Filter MeasureTheory QuarticDifference QuarticFirstRepeated

/-- A band meeting the exact moment and power budgets contributes the
diagonal P^b up to any prescribed small power. The same exponent and constants
apply to all three sampled constructions. -/
theorem sampled_band_epsilon {δ : ℝ} (hδ : 0<δ) :
    ∃ η C K : ℝ,0<η ∧ η≤δ ∧ 0<C ∧ 0<K ∧ ∀ (H R Q r : ℕ) (J I : Finset ℕ) (P W c v m b A : ℝ)
      (y : ℕ→ℝ) (Z : Fin r→ℝ), 2≤P → 0<H → 0<R → 0<Q → (R:ℝ)=P^c →
      (R:ℝ)≤P → (Q:ℝ)≤2*R → (Q:ℝ)≤P^(3/4:ℝ) → (H:ℝ)≤P^(7/16:ℝ) →
      (∀ q∈J,R≤q ∧ q≤Q) → ⌊cutoff P W⌋≤(H:ℤ) → I.card≤2 →
      (∀ i∈I,y i≤13/16) → 0≤v → 2*c≤4*v → (∀ i,Z i≤P^v) → 0≤A →
      let F := fun α => ∏ i,block (Z i) α
      (∫ α in (0:ℝ)..1,‖F α‖^2)≤A*P^(m+η) →
      P^(-c/4)*(∏ i∈I,(P^(y i-c/4)+P^(7*c/8)))^2*P^(4*v)*P^m≤16*P^(b+2) →
      (∑ q ∈ J,∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ β in (0:ℝ)..middleWidth P q,max 0 (‖shortKernel P W ((a:ℝ)/q+β)‖-C*H*P^(3/4+η))*
          ‖(∏ i ∈ I,block (P^(y i)) ((a:ℝ)/q+β))*F ((a:ℝ)/q+β)‖^2) ≤
        K*(16*Real.pi*r+Real.pi+4)*A*P^(b+δ) := by
  let η := min (δ/16) (1/16:ℝ)
  have hη : 0<η := lt_min (by positivity) (by norm_num)
  have hη₁ : η≤δ/16 := min_le_left ..
  have hη₂ : η≤1/8 := (min_le_right ..).trans (by norm_num : (1/16:ℝ)≤1/8)
  obtain ⟨C,K,hC,hK,h⟩ := sampled_band_normalized hη hη₂
  obtain ⟨L,hL,hl⟩ := KawadaWooley.Vaughan.typeI_log_absorb (half_pos hδ)
  refine ⟨η,C,K*L,hη,by linarith,hC,mul_pos hK hL,?_⟩
  intro H R Q r J I P W c v m b A y Z hp hH hR hQ hc hrp hQR hQP hHP hJ hcut hI hy hv hfreq hZ hA F hm hs
  have hp' : 1≤P := by linarith
  have hp0 := zero_lt_one.trans_le hp'
  apply (h H R Q r J I P W c v m b A y Z hp' hH hR hQ hc hrp hQR hQP hHP hJ hcut hI hy hv hfreq hZ hA hm hs).trans
  let G := 16*Real.pi*r+Real.pi+4
  have hG : 0≤G := by dsimp [G];positivity
  have hlog : (1+Real.log P)^3≤L*P^(δ/2) := by
    apply le_trans _ (hl P hp)
    have hh := Real.log_le_log hp0 (show P≤2*P by linarith)
    have hn := Real.log_nonneg hp'
    apply (pow_le_pow_left₀ (by positivity) (by linarith only [hh] : 1+Real.log P≤1+Real.log (2*P)) 3).trans
    exact pow_le_pow_right₀ (by linarith : 1≤1+Real.log (2*P)) (by decide : 3≤4)
  calc
    _ ≤ K*G*A*(L*P^(δ/2))*P^(b+7*η) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity)) (by positivity)
    _ = (K*L)*G*A*P^(δ/2+(b+7*η)) := by rw [Real.rpow_add hp0 (δ/2) (b+7*η)];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp' (by linarith only [hη₁,hδ])) (by positivity)
end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Finset Filter MeasureTheory QuarticDifference QuarticFirstRepeated
open AnalyticNumberTheory.AdditiveNumberTheory

/-- The sampled estimate as a bound on the actual circle-cover mass. The
top denominator is clipped to the cover and the major-arc threshold is the
one used by the full-period recurrence. -/
theorem sampled_arc_mass {δ : ℝ} (hδ : 0<δ) :
    ∃ η C K : ℝ,0<η ∧ η≤δ ∧ 0<C ∧ 0<K ∧ ∀ s : ℕ,1 ≤ s → ∀ᶠ P : ℝ in atTop,
      ∀ (R r : ℕ) (J I : Finset ℕ) (c v m b A : ℝ) (y : ℕ→ℝ) (Z : Fin r→ℝ) (T : Fin s→ℝ),
      0<R → (R:ℝ)=P^c → (R:ℝ)≤P^(3/4:ℝ) → J⊆majorArcDenoms (P^(3/4:ℝ)) →
      (∀ q∈J,R≤q ∧ q≤2*R) → I.card≤2 → (∀ i∈I,y i≤13/16) → 0≤v → 2*c≤4*v →
      (∀ i,Z i≤P^v) → 0≤A →
      let F := fun α => ∏ i,block (Z i) α
      (∀ x,outerTail T x=(∏ i∈I,block (P^(y i)) x)*F x) →
      (∫ α in (0:ℝ)..1,‖F α‖^2)≤A*P^(m+η) →
      P^(-c/4)*(∏ i∈I,(P^(y i-c/4)+P^(7*c/8)))^2*P^(4*v)*P^m≤16*P^(b+2) →
      (∑ q∈J,arcMass T P (C*outerShifts s P*P^(3/4+δ)) q)≤
        K*(16*Real.pi*r+Real.pi+4)*A*P^(b+δ) := by
  obtain ⟨η,C,K,hη,hed,hC,hK,h⟩ := sampled_band_epsilon hδ
  refine ⟨η,C,K,hη,hed,hC,hK,?_⟩
  intro s hs
  filter_upwards [outer_shifts_valid s hs,eventually_ge_atTop (2:ℝ)] with P hh hp R r J I c v m b A y Z T hR hc hR' hJ hband hI hy hv hfreq hZ hA F hpoly hM hdiag
  obtain ⟨hp',hH,hHP,_,hcut⟩ := hh
  have hp0 := zero_lt_one.trans_le hp'
  have hRU : (R:ℝ)≤P := hR'.trans ((Real.rpow_le_rpow_of_exponent_le hp' (by norm_num : (3/4:ℝ)≤1)).trans_eq (Real.rpow_one _))
  let Q := min (2*R) ⌊P^(3/4:ℝ)⌋₊
  have hQ : 0<Q := lt_min (by omega) (Nat.floor_pos.mpr (Real.one_le_rpow hp' (by norm_num)))
  have hQR : (Q:ℝ)≤2*R := by exact_mod_cast (min_le_left (2*R) ⌊P^(3/4:ℝ)⌋₊)
  have hQP : (Q:ℝ)≤P^(3/4:ℝ) := (Nat.cast_le.mpr (min_le_right (2*R) ⌊P^(3/4:ℝ)⌋₊)).trans (Nat.floor_le (by positivity))
  have hsub (q : ℕ) (hq : q∈J) : R≤q ∧ q≤Q :=
    ⟨(hband q hq).1,le_min (hband q hq).2 (mem_Icc.mp (hJ hq)).2⟩
  have hb := h (outerShifts s P) R Q r J I P (outerWidth s P) c v m b A y Z hp hH hR hQ hc hRU hQR hQP hHP hsub hcut hI hy hv hfreq hZ hA hM hdiag
  have hcap := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp' (by linarith only [hed] : 3/4+η≤3/4+δ))
    (show 0≤C*outerShifts s P by positivity)
  calc
    _ ≤ ∑ q∈J,arcMass T P (C*outerShifts s P*P^(3/4+η)) q := sum_le_sum (fun q _ => arcMass_antitone T hp0.le q hcap)
    _ ≤ _ := by simpa only [arcMass,coprimeResidues,hpoly,F] using hb
end KawadaWooley.QuarticOuterArcs
end
end
