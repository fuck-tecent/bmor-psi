import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticArcIntegral
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticFirstRepeated
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticPrimeMinor
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticArcBands
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.DyadicAbel
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticMiddleBlocks
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticMiddleWidth
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevGauss
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.LocalSeries
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticResidual
import Mathlib.NumberTheory.Harmonic.Bounds
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevUnitVaughan
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevTypeIInput
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Library.CircleMethod
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevGlobalTails
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticBuchstabWindow
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevFarSize
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticSieveAssembly
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevFarReduction
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticFourthStep
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticSpectralWeights
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticTerminalMoment
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevPointwise
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticMiddleSampleArc
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevSieveRows

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Filter Finset MeasureTheory QuarticDifference QuarticRanges QuarticPrimeMinor QuarticFirstRepeated
open scoped Classical

def stageOneTail (P : ℝ) (i : Fin 4) := P^(![13/16,13/16*(91/111),
  13/16*(78/111),13/16*(78/111)] i:ℝ)

def stageZeroTail (P : ℝ) (i : Fin 5) := P^(![13/16,(13/16)^2,
  (13/16)^2*(91/111),(13/16)^2*(78/111),(13/16)^2*(78/111)] i:ℝ)

def stageOneExponent : ℝ := 1+(13/16)*(1439/444)
def stageZeroExponent : ℝ := 1+(13/16)*stageOneExponent

theorem stageOne_scale {P : ℝ} (hp : 1≤P) (i : Fin 4) :
    0 ≤ stageOneTail P i ∧ stageOneTail P i≤P^(13/16:ℝ) := by
  unfold stageOneTail
  refine ⟨Real.rpow_nonneg (zero_le_one.trans hp) _,Real.rpow_le_rpow_of_exponent_le hp ?_⟩
  fin_cases i <;> norm_num

theorem stageZero_scale {P : ℝ} (hp : 1≤P) (i : Fin 5) :
    0 ≤ stageZeroTail P i ∧ stageZeroTail P i≤P^(13/16:ℝ) := by
  unfold stageZeroTail
  refine ⟨Real.rpow_nonneg (zero_le_one.trans hp) _,Real.rpow_le_rpow_of_exponent_le hp ?_⟩
  fin_cases i <;> norm_num

theorem one_polynomial {P : ℝ} (hp : 0≤P) (x : ℝ) :
    outerTail (stageOneTail P) x =
      block (P^(13/16:ℝ)) x*(block ((P^(13/16:ℝ))^(91/111:ℝ)) x*
        (block ((P^(13/16:ℝ))^(78/111:ℝ)) x)^2) := by
  simp [outerTail,stageOneTail,Fin.prod_univ_succ,←Real.rpow_mul hp,quarticSum,block,pow_two]

theorem zero_polynomial {P : ℝ} (hp : 0≤P) (x : ℝ) :
    outerTail (stageZeroTail P) x = quarticSum (P^(13/16:ℝ)) x*outerTail (stageOneTail (P^(13/16:ℝ))) x := by
  simp [outerTail,stageOneTail,stageZeroTail,Fin.prod_univ_succ,←Real.rpow_mul hp,pow_two,mul_assoc]

theorem six_polynomial (P x : ℝ) :
    quarticSum P x*outerTail (stageZeroTail P) x = F P x := by
  simp [outerTail,stageZeroTail,Fin.prod_univ_succ,F,j6,quarticSum,fj,size,rangeExponent]

end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Finset Filter MeasureTheory QuarticDifference QuarticFirstRepeated
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical

theorem stage_zero_shape (P x : ℝ) :
    outerTail (stageZeroTail P) x = block (P^(13/16:ℝ)) x*block (P^(169/256:ℝ)) x*
      (block (P^(169/256*(91/111):ℝ)) x*(block (P^(169/256*(78/111):ℝ)) x)^2) := by
  norm_num [outerTail,stageZeroTail,Fin.prod_univ_succ,quarticSum,block,pow_two,mul_assoc]

theorem stage_one_shape (P x : ℝ) :
    outerTail (stageOneTail P) x = block (P^(13/16:ℝ)) x*block (P^(1183/1776:ℝ)) x*
      (block (P^(169/296:ℝ)) x)^2 := by
  norm_num [outerTail,stageOneTail,Fin.prod_univ_succ,quarticSum,block,pow_two,mul_assoc]

theorem local_band_cutoff {P c : ℝ} (hp : 1≤P) (hc : 0≤c) (hgap : 3≤P^(1/100:ℝ))
    (S : Finset ℕ) (hpos : ∀ q∈S,0<q) (hwin : ∀ q∈S,(q:ℝ)≤2*P^c) :
    ∃ Q : ℕ,2≤Q ∧ S⊆Ico 1 Q ∧ (Q:ℝ)≤P^(c+1/100) := by
  let Q := ⌊2*P^c⌋₊+1
  have hpp := Real.one_le_rpow hp hc
  have hp0 := zero_lt_one.trans_le hp
  have hfl : 1≤⌊2*P^c⌋₊ := Nat.le_floor (by push_cast;linarith)
  refine ⟨Q,by dsimp [Q];omega,?_,?_⟩
  · intro q hq
    exact mem_Ico.mpr ⟨hpos q hq,Nat.lt_succ_of_le (Nat.le_floor (hwin q hq))⟩
  · dsimp [Q]
    push_cast
    rw [Real.rpow_add hp0]
    calc
      _ ≤ 2*P^c+1 := by linarith only [Nat.floor_le (show 0≤2*P^c by positivity)]
      _ ≤ P^c*3 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hgap (by positivity)

theorem normalize_arc_mass_bound {r : ℕ} (Q : Fin r→ℝ) {P ε A A' K K' t u : ℝ}
    (H : ℕ) (S : Finset ℕ) (hp : 1≤P) (hε : 0≤ε) (hA : 0≤A) (hh : A≤A')
    (hK : 0≤K) (hK' : K≤K') (htu : t≤u)
    (hs : (∑ q∈S,arcMass Q P (A*H*P^(3/4+ε/12)) q)≤K*P^(t+ε)) :
    (∑ q∈S,arcMass Q P (A'*H*P^(3/4+ε)) q)≤K'*P^(u+ε) := by
  apply le_trans _ (hs.trans _)
  · apply sum_le_sum;intro q _
    apply arcMass_antitone Q (zero_le_one.trans hp) q
    exact mul_le_mul (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))
      (Real.rpow_le_rpow_of_exponent_le hp (by linarith)) (by positivity) (by have := hA.trans hh;positivity)
  · exact mul_le_mul hK' (Real.rpow_le_rpow_of_exponent_le hp (by linarith))
      (by positivity) (hK.trans hK')

end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Finset QuarticFirstRepeated QuarticMonomial
open scoped Classical

/-- A third dyadic block saves a power on the transition band W≤q≤66W³,
including non-squarefree denominators. -/
theorem transition_block {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (q a : ℕ) (W β : ℝ), 1≤W → W≤(q:ℝ) → (q:ℝ)≤66*W^3 →
      a.Coprime q → |β|≤1/(q:ℝ)^2 → ‖block W ((a:ℝ)/q+β)‖ ≤ C*W^(7/8+ε) := by
  obtain ⟨C,hC,h⟩ := large_denominator hε
  refine ⟨C,hC,?_⟩
  intro q a W β hW hq hq' ha hb
  have hw : 0≤W := zero_le_one.trans hW
  have hend : ((⌊W⌋₊+L W:ℕ):ℝ) ≤ 2*W := by rw [ends hw];exact Nat.floor_le (by positivity)
  have hL : (L W:ℝ) ≤ 2*W := by push_cast at hend; linarith only [hend,(Nat.cast_nonneg ⌊W⌋₊:0≤(⌊W⌋₊:ℝ))]
  rw [eq_sum hw]
  apply h (a:ℤ) hW hq hq' hL (by simpa using ha)
  simpa using hb

/-- Exact budgets for the two critical terms in each deliberately overlapping
transition, in the local scale of its outer block. -/
theorem transition_budgets :
    let y := (13/16:ℝ)
    let z := y^2
    let w := z*(91/111)
    let v := z*(78/111)
    let d := 3-(y+z+w+2*v)
    let z' := (1183/1776:ℝ)
    let w' := (169/296:ℝ)
    let d' := 3-(y+z'+2*w')
    (5/2)*(27/50) < 2*z+d ∧ (21/4)*(27/50) < 2*(y+z)+d ∧
    (5/2)*(31/50) < 2*z'+d' ∧ (21/4)*(31/50) < 2*(y+z')+d' ∧
    (5/2)*(13/20) < 2*z'+d'+w'/4 ∧ (21/4)*(13/20) < 2*(y+z')+d'+w'/4 ∧
    w'<31/50 ∧ (13/20:ℝ)<3*w' := by norm_num
end KawadaWooley.QuarticOuterArcs
end
end

section
namespace KawadaWooley.QuarticOuterArcs

/-- After taking the first two blocks out of the stage-zero samples, these
are the four powers of P relative to the diagonal. They include the error
in either block and the simultaneous error. -/
theorem stage_zero_two_blocks {c : ℝ} (hc : 53/100≤c) (hc' : c≤31/50) :
    let y := (13/16:ℝ)
    let z := (169/256:ℝ)
    let w := z*(91/111)
    4*w-3+y+z-5*c/4≤ -(1/500:ℝ) ∧ 4*w-3+y-z+c≤ -(1/500:ℝ) ∧
    4*w-3-y+z+c≤ -(1/500:ℝ) ∧ 4*w-3-y-z+13*c/4≤ -(1/500:ℝ) ∧
    2*c≤4*w := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

/-- In each upper middle band the first block alone can be bounded at the
sample points, with a positive margin for both terms in the estimate. -/
theorem stage_one_block {c z : ℝ}
    (hs : z=169/256 ∧ 61/100≤c ∨ z=1183/1776 ∧ 16/25≤c) (hc : c≤3/4) :
    4*z-3+13/16-3*c/4≤ -(1/500:ℝ) ∧ 4*z-3-13/16+3*c/2≤ -(1/500:ℝ) ∧ 2*c≤4*z := by
  rcases hs with ⟨rfl,hh⟩|⟨rfl,hh⟩ <;> refine ⟨?_,?_,?_⟩ <;> linarith

/-- The bands overlap by fixed powers, allowing dyadic denominator intervals
to be contained in a single applicable band for all sufficiently large P. -/
theorem stage_cover_slack :
    (53/100:ℝ)<27/50 ∧ (61/100:ℝ)<31/50 ∧ (16/25:ℝ)<13/20 := by norm_num

end KawadaWooley.QuarticOuterArcs
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Finset MeasureTheory QuarticDifference QuarticPruning QuarticFirstRepeated QuarticMonomial QuarticWeight

/-- Integrated excess of the actual two quartic blocks and any bounded tail.
The three costs come respectively from two rational main terms, one local
error, and two local errors, with arbitrary positive denominators. -/
theorem double_block_kernel {ε : ℝ} (hε : 0<ε) :
    ∃ C K : ℝ, 0<C ∧ 0<K ∧ ∀ (H Q : ℕ), 0<H → 2≤Q →
    ∀ (P W X U Y Z S : ℝ) (B : ℕ → ℝ) (g : ℕ → ℕ → ℝ → ℂ),
      0<P → 0≤U → 0<Y → 0<Z → 0≤S → (Q:ℝ)≤X → (H:ℝ)≤X → ⌊cutoff P W⌋ ≤ (H:ℤ) →
      (∀ q ∈ Ico 1 Q, 0≤B q ∧ B q≤U ∧ B q*H*P^2*q≤1/100 ∧ B q*Y^3*q≤1/64 ∧ B q*Z^3*q≤1/64) →
      (∀ q a, Continuous (g q a)) →
      (∀ q ∈ Ico 1 Q, ∀ a ∈ range q, a.Coprime q → ∀ β ∈ Set.Icc 0 (B q), ‖g q a β‖≤S) →
      (∑ q ∈ Ico 1 Q,∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ β in (0:ℝ)..B q, max 0 (‖shortKernel P W ((a:ℝ)/q+β)‖-C*H*X^(3/4+ε))*
          ‖block Y ((a:ℝ)/q+β)*block Z ((a:ℝ)/q+β)*g q a β‖^2) ≤
        K*S^2*((Q:ℝ)^(2*ε)*Real.log Q*(Y*Z)^2+(Q:ℝ)^(5/2+5*ε)*(Y^2+Z^2)+(Q:ℝ)^(21/4+6*ε))*
          (1+Real.log H)*Real.log (1+U*H*P^3)/P^2 := by
  obtain ⟨C,hC,hkern⟩ := kernel_excess_of_caps hε
  obtain ⟨D,hD,hblock⟩ := block_with_error hε
  obtain ⟨K,hK,hsum⟩ := double_block_sum hε
  refine ⟨C,C*K*D^4,hC,by positivity,?_⟩
  intro H Q hH hQ P W X U Y Z S B g hP hU hY hZ hS hQX hHX hcut hB hg hSg
  let V := fun q : ℕ => (w4 q*Y+(q:ℝ)^(7/8+ε))*(w4 q*Z+(q:ℝ)^(7/8+ε))
  let f := fun q a : ℕ => fun β : ℝ => block Y ((a:ℝ)/q+β)*block Z ((a:ℝ)/q+β)*g q a β
  let A := fun q : ℕ => (q:ℝ)^(3/4+ε)*(q.divisors.card:ℝ)
  have h := hkern H Q hH (by omega) P W X U B (fun q => (D^2*S)*V q) f hP hU hQX hHX hcut
    (fun q hq => ⟨(hB q hq).1,(hB q hq).2.1,(hB q hq).2.2.1⟩)
  have hfc (q a : ℕ) : Continuous (f q a) := by
    have hc (R : ℝ) : Continuous (block R) := AnalyticNumberTheory.AdditiveNumberTheory.continuous_genExpSum ..
    exact (((hc Y).mul (hc Z)).comp (continuous_const.add continuous_id)).mul (hg q a)
  apply (h hfc ?_).trans
  · have hlog := Real.log_natCast_nonneg H
    have hlog' := Real.log_nonneg (le_add_of_nonneg_right (by positivity) : 1≤1+U*H*P^3)
    have he : (∑ q ∈ Ico 1 Q,A q*((D^2*S)*V q)^2) = (D^2*S)^2*(∑ q ∈ Ico 1 Q,A q*(V q)^2) := by
      rw [mul_sum]; apply sum_congr rfl; intro q _;ring
    change (∑ q ∈ Ico 1 Q,A q*((D^2*S)*V q)^2)*_ ≤ _
    rw [he]
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsum Q hQ Y Z) (sq_nonneg (D^2*S))) (by positivity))
    apply le_of_eq
    ring
  · intro q hq a ha hcop β hβ
    obtain ⟨_,_,_,hy,hz⟩ := hB q hq
    have hb (T : ℝ) (ht : 0<T) (hh : B q*T^3*q≤1/64) : |β| *T^3*q≤1/64 := by
      rw [abs_of_nonneg hβ.1]
      apply le_trans _ hh;gcongr;exact hβ.2
    have hw := w4_nonneg q
    have hx := hblock q a (mem_Ico.mp hq).1 hcop Y β hY (hb Y hY hy)
    have hx' := hblock q a (mem_Ico.mp hq).1 hcop Z β hZ (hb Z hZ hz)
    dsimp only [f]
    rw [norm_mul,norm_mul]
    exact (mul_le_mul (mul_le_mul hx hx' (norm_nonneg _) (by positivity)) (hSg q hq a ha hcop β hβ) (norm_nonneg _) (by positivity)).trans_eq (by dsimp [V];ring)
end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Finset MeasureTheory QuarticDifference QuarticFirstRepeated

/-- Concrete dissection on all positive rational half-arcs of width
1/(100P³q^(1/4)), for the dyadic lengths used in both outer stages. -/
theorem middle_kernel_on_dissection {ε : ℝ} (hε : 0<ε) :
    ∃ C K : ℝ, 0<C ∧ 0<K ∧ ∀ (H Q : ℕ), 0<H → 2≤Q →
    ∀ (P W Y Z S : ℝ) (g : ℕ → ℕ → ℝ → ℂ),
      1≤P → 0<Y → 0<Z → 0≤S → (Q:ℝ)≤P^(3/4:ℝ) → (H:ℝ)≤P^(7/16:ℝ) →
      Y≤P^(13/16:ℝ) → Z≤P^(13/16:ℝ) → ⌊cutoff P W⌋≤(H:ℤ) →
      (∀ q a, Continuous (g q a)) → (∀ q ∈ Ico 1 Q, ∀ a ∈ range q, a.Coprime q →
        ∀ β ∈ Set.Icc 0 (middleWidth P q), ‖g q a β‖≤S) →
      (∑ q ∈ Ico 1 Q,∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ β in (0:ℝ)..middleWidth P q, max 0 (‖shortKernel P W ((a:ℝ)/q+β)‖-C*H*P^(3/4+ε))*
          ‖block Y ((a:ℝ)/q+β)*block Z ((a:ℝ)/q+β)*g q a β‖^2) ≤
        K*S^2*((Q:ℝ)^(2*ε)*Real.log Q*(Y*Z)^2+(Q:ℝ)^(5/2+5*ε)*(Y^2+Z^2)+(Q:ℝ)^(21/4+6*ε))*
          (1+Real.log H)*Real.log (1+(H:ℝ)/100)/P^2 := by
  obtain ⟨C,K,hC,hK,h⟩ := double_block_kernel hε
  refine ⟨C,K,hC,hK,?_⟩
  intro H Q hH hQ P W Y Z S g hP hY hZ hS hQP hHP hYP hZP hc hg hSg
  have hp := zero_lt_one.trans_le hP
  have hpow (r : ℝ) (hr : r≤1) : P^r≤P :=
    (Real.rpow_le_rpow_of_exponent_le hP hr).trans_eq (Real.rpow_one _)
  have hw (q : ℕ) (hq : q∈Ico 1 Q) := middle_width_bounds hP (mem_Ico.mp hq).1
    ((show (q:ℝ)≤Q by exact_mod_cast (mem_Ico.mp hq).2.le).trans hQP) hHP hY.le hYP hZ.le hZP
  have ht := h H Q hH hQ P W P (1/(100*P^3)) Y Z S (middleWidth P) g hp (by positivity) hY hZ hS
    (hQP.trans (hpow _ (by norm_num))) (hHP.trans (hpow _ (by norm_num))) hc
    (fun q hq => ⟨(hw q hq).1,(hw q hq).2.1,(hw q hq).2.2.1,(hw q hq).2.2.2.1,(hw q hq).2.2.2.2.1⟩) hg hSg
  have he : 1/(100*P^3)*(H:ℝ)*P^3=H/100 := by field_simp
  simpa only [he] using ht
end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs

/-- Normalize the three rational-block costs to the diagonal P times the
product of the tail lengths. Here s is an optional saving on the remaining tail. -/
theorem small_powers_to_diagonal {P t y z c s : ℝ} (hP : 1≤P) (hy : z≤y)
    (hmain : t≤3+2*s) (hone : (5/2)*c≤2*z+3-t+2*s)
    (htwo : (21/4)*c≤2*(y+z)+3-t+2*s) :
    (P^(t-y-z-s))^2*((P^y*P^z)^2+P^(c*(5/2:ℝ))*((P^y)^2+(P^z)^2)+P^(c*(21/4:ℝ))) ≤
      4*P^(3+t) := by
  have hp := zero_lt_one.trans_le hP
  have hpow (a : ℝ) (ha : a≤3+t) : P^a≤P^(3+t) := Real.rpow_le_rpow_of_exponent_le hP ha
  have h₁ : (P^(t-y-z-s))^2*(P^y*P^z)^2≤P^(3+t) := by
    rw [←Real.rpow_add hp,←Real.rpow_mul_natCast hp.le,←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp]
    apply hpow
    norm_num
    linarith
  have h₂ (b : ℝ) (hb : b≤y) : (P^(t-y-z-s))^2*P^(c*(5/2:ℝ))*(P^b)^2≤P^(3+t) := by
    rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp,←Real.rpow_add hp]
    apply hpow
    norm_num
    linarith
  have h₃ : (P^(t-y-z-s))^2*P^(c*(21/4:ℝ))≤P^(3+t) := by
    rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp]
    apply hpow
    norm_num
    linarith
  linarith only [h₁,h₂ y le_rfl,h₂ z hy,h₃]

end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Filter Finset MeasureTheory QuarticDifference QuarticFirstRepeated

/-- Put the denominator powers and the logarithm from the three central
errors into one arbitrarily small loss, leaving their actual diagonal size. -/
theorem small_cost {P Q t y z c s ε : ℝ} (hP : 1≤P) (hQ : 1≤Q)
    (hqP : Q≤P) (hQc : Q≤P^c) (hε : 0<ε) (hy : z≤y)
    (hmain : t≤3+2*s) (hone : (5/2)*c≤2*z+3-t+2*s)
    (htwo : (21/4)*c≤2*(y+z)+3-t+2*s) :
    (P^(t-y-z-s))^2*(Q^(2*ε)*Real.log Q*(P^y*P^z)^2+
      Q^(5/2+5*ε)*((P^y)^2+(P^z)^2)+Q^(21/4+6*ε)) ≤
      4*(1+Real.log P)*P^(6*ε)*P^(3+t) := by
  have hp := zero_lt_one.trans_le hP
  have hq := zero_lt_one.trans_le hQ
  have hlog := Real.log_nonneg hP
  have he (a : ℝ) (ha : 0≤a) (ha' : a≤6) : Q^(a*ε)≤P^(6*ε) := by
    apply (Real.rpow_le_rpow hq.le hqP (mul_nonneg ha hε.le)).trans
    exact Real.rpow_le_rpow_of_exponent_le hP (mul_le_mul_of_nonneg_right ha' hε.le)
  have hg (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hb' : b≤6) :
      Q^(a+b*ε)≤((1+Real.log P)*P^(6*ε))*P^(c*a) := by
    have h₁ : Q^a≤P^(c*a) :=
      (Real.rpow_le_rpow hq.le hQc ha).trans_eq (Real.rpow_mul hp.le c a).symm
    rw [Real.rpow_add hq]
    calc
      _ ≤ P^(c*a)*P^(6*ε) := mul_le_mul h₁ (he b hb hb') (by positivity) (by positivity)
      _ ≤ _ := by
        have hh := mul_nonneg hlog (mul_nonneg (Real.rpow_nonneg hp.le (6*ε)) (Real.rpow_nonneg hp.le (c*a)))
        linarith only [hh]
  let L := (1+Real.log P)*P^(6*ε)
  have hL : 0≤L := by dsimp [L];positivity
  have hl : Q^(2*ε)*Real.log Q ≤ L := by
    rw [mul_comm]
    exact mul_le_mul (by linarith only [Real.log_le_log hq hqP] : Real.log Q≤1+Real.log P)
      (he 2 (by norm_num) (by norm_num)) (by positivity) (by positivity)
  have hh := small_powers_to_diagonal hP hy hmain hone htwo
  calc
    _ ≤ (P^(t-y-z-s))^2*(L*(P^y*P^z)^2+(L*P^(c*(5/2:ℝ)))*((P^y)^2+(P^z)^2)+L*P^(c*(21/4:ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (hg _ 5 (by norm_num) (by norm_num) (by norm_num)) (by positivity)))
        (hg _ 6 (by norm_num) (by norm_num) (by norm_num))
    _ = L*((P^(t-y-z-s))^2*((P^y*P^z)^2+P^(c*(5/2:ℝ))*((P^y)^2+(P^z)^2)+P^(c*(21/4:ℝ)))) := by ring
    _ ≤ L*(4*P^(3+t)) := mul_le_mul_of_nonneg_left hh hL
    _ = _ := by dsimp [L]; ring

end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Filter Finset MeasureTheory QuarticDifference QuarticFirstRepeated

private theorem absorb_three_logs {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ P : ℝ in atTop, (1+Real.log P)^3≤P^(δ/2) := by
  have h := (isLittleO_log_rpow_rpow_atTop (3:ℝ) (half_pos hδ)).bound (by norm_num : (0:ℝ)<1/8)
  filter_upwards [h,eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with P hh hp hl
  change ‖(Real.log P)^(3:ℝ)‖ ≤ 1/8*‖P^(δ/2)‖ at hh
  rw [Real.rpow_ofNat,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at hh
  have hx := pow_le_pow_left₀ (by positivity : 0≤1+Real.log P) (by linarith : 1+Real.log P≤2*Real.log P) 3
  linarith only [hx,hh]

/-- The positive central dissection is of diagonal order up to P^δ whenever
the two explicit rational error bounds hold. S measures the remaining blocks. -/
theorem small_band_diagonal {δ : ℝ} (hδ : 0<δ) :
    ∃ C K : ℝ, 0<C ∧ 0<K ∧ ∀ᶠ P : ℝ in atTop, ∀ (H Q : ℕ) (W S t y z c s : ℝ)
      (g : ℕ → ℕ → ℝ → ℂ), 0<H → 2≤Q → 0≤S → y≤13/16 → z≤y → c≤3/4 →
      (Q:ℝ)≤P^c → (H:ℝ)≤P^(7/16:ℝ) → ⌊cutoff P W⌋≤(H:ℤ) →
      t≤3+2*s → (5/2)*c≤2*z+3-t+2*s → (21/4)*c≤2*(y+z)+3-t+2*s →
      (∀ q a, Continuous (g q a)) → (∀ q ∈ Ico 1 Q, ∀ a ∈ range q, a.Coprime q →
        ∀ β ∈ Set.Icc 0 (middleWidth P q), ‖g q a β‖≤S*P^(t-y-z-s)) →
      (∑ q ∈ Ico 1 Q,∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ β in (0:ℝ)..middleWidth P q, max 0 (‖shortKernel P W ((a:ℝ)/q+β)‖-C*H*P^(3/4+δ/12))*
          ‖block (P^y) ((a:ℝ)/q+β)*block (P^z) ((a:ℝ)/q+β)*g q a β‖^2) ≤ K*S^2*P^(1+t+δ) := by
  obtain ⟨C,K,hC,hK,h⟩ := middle_kernel_on_dissection (show 0<δ/12 by positivity)
  refine ⟨C,4*K,hC,by positivity,?_⟩
  filter_upwards [absorb_three_logs hδ,eventually_ge_atTop (1:ℝ)] with P hlog hp H Q W S t y z c s g hH hQ hS hy hz hc hQc hHp hcut hmain hone htwo hg hsg
  have hp0 := zero_lt_one.trans_le hp
  have hH' : (H:ℝ)≤P := hHp.trans ((Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (7/16:ℝ)≤1)).trans_eq (Real.rpow_one _))
  have hQ1 : 1≤(Q:ℝ) := by exact_mod_cast (show 1≤Q by omega)
  have hQP := hQc.trans (Real.rpow_le_rpow_of_exponent_le hp hc)
  have hq' : (Q:ℝ)≤P := hQP.trans ((Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (3/4:ℝ)≤1)).trans_eq (Real.rpow_one _))
  have hh0 : 0<(H:ℝ) := Nat.cast_pos.mpr hH
  have h₁ := Real.log_le_log hh0 hH'
  have h₂ : Real.log (1+(H:ℝ)/100)≤1+Real.log P := by
    have hx := Real.log_le_log (by positivity : 0<1+(H:ℝ)/100) (by linarith : 1+(H:ℝ)/100≤2*P)
    rw [Real.log_mul (by norm_num) hp0.ne'] at hx
    linarith only [hx,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hl' := Real.log_nonneg hp
  have hHlog := Real.log_natCast_nonneg H
  have hpos := Real.log_nonneg (le_add_of_nonneg_right (by positivity) : 1≤1+(H:ℝ)/100)
  have hb := h H Q hH hQ P W (P^y) (P^z) (S*P^(t-y-z-s)) g hp (by positivity) (by positivity)
    (by positivity) hQP hHp (Real.rpow_le_rpow_of_exponent_le hp hy)
    (Real.rpow_le_rpow_of_exponent_le hp (hz.trans hy)) hcut hg hsg
  apply hb.trans
  let A := (Q:ℝ)^(2*(δ/12))*Real.log Q*(P^y*P^z)^2+(Q:ℝ)^(5/2+5*(δ/12))*((P^y)^2+(P^z)^2)+(Q:ℝ)^(21/4+6*(δ/12))
  have hh := small_cost hp hQ1 hq' hQc (show 0<δ/12 by positivity) hz hmain hone htwo
  apply (div_le_iff₀ (by positivity : 0 < P^2)).mpr
  calc
    _ = (K*S^2)*((P^(t-y-z-s))^2*A)*(1+Real.log H)*Real.log (1+(H:ℝ)/100) := by dsimp only [A];ring
    _ ≤ (K*S^2)*(4*(1+Real.log P)*P^(6*(δ/12))*P^(3+t))*(1+Real.log P)*(1+Real.log P) := by
      apply mul_le_mul _ h₂ hpos (by positivity)
      apply mul_le_mul _ (by linarith only [h₁] : 1+Real.log H≤1+Real.log P) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    _ = 4*K*S^2*P^(6*(δ/12))*P^(3+t)*(1+Real.log P)^3 := by ring
    _ ≤ 4*K*S^2*P^(6*(δ/12))*P^(3+t)*P^(δ/2) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 4*K*S^2*P^(1+t+δ)*P^2 := by
      rw [show P^2=P^(2:ℝ) by norm_num]
      rw [mul_assoc (4*K*S^2),mul_assoc (4*K*S^2),mul_assoc (4*K*S^2)]
      rw [←Real.rpow_add hp0,←Real.rpow_add hp0,←Real.rpow_add hp0]
      congr 2
      ring
end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Filter Finset MeasureTheory QuarticDifference QuarticFirstRepeated QuarticRanges

/-- The small-band diagonal estimate only needs the bound on the remaining
factors at denominators in the selected band. This allows a Weyl saving on
a third block after the lower edge reaches that block's length. -/
theorem small_band_subset {δ : ℝ} (hδ : 0<δ) :
    ∃ C K : ℝ, 0<C ∧ 0<K ∧ ∀ᶠ P : ℝ in atTop, ∀ (H Q : ℕ) (J : Finset ℕ) (W S t y z c s : ℝ)
      (g : ℕ → ℕ → ℝ → ℂ), 0<H → 2≤Q → J⊆Ico 1 Q → 0≤S → y≤13/16 → z≤y → c≤3/4 →
      (Q:ℝ)≤P^c → (H:ℝ)≤P^(7/16:ℝ) → ⌊cutoff P W⌋≤(H:ℤ) →
      t≤3+2*s → (5/2)*c≤2*z+3-t+2*s → (21/4)*c≤2*(y+z)+3-t+2*s →
      (∀ q a, Continuous (g q a)) → (∀ q ∈ J, ∀ a ∈ range q, a.Coprime q →
        ∀ β ∈ Set.Icc 0 (middleWidth P q), ‖g q a β‖≤S*P^(t-y-z-s)) →
      (∑ q ∈ J,∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ β in (0:ℝ)..middleWidth P q, max 0 (‖shortKernel P W ((a:ℝ)/q+β)‖-C*H*P^(3/4+δ/12))*
          ‖block (P^y) ((a:ℝ)/q+β)*block (P^z) ((a:ℝ)/q+β)*g q a β‖^2) ≤ K*S^2*P^(1+t+δ) := by
  obtain ⟨C,K,hC,hK,h⟩ := small_band_diagonal hδ
  refine ⟨C,K,hC,hK,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with P hh hp H Q J W S t y z c s g hH hQ hJ hS hy hz hc hQc hHp hcut hmain hone htwo hg hsg
  let f := fun q a => if q∈J then g q a else fun _ => (0:ℂ)
  have hcont (q a : ℕ) : Continuous (f q a) := by
    by_cases hq : q∈J <;> simp [f,hq,hg,continuous_const]
  have hsmall := hh H Q W S t y z c s f hH hQ hS hy hz hc hQc hHp hcut hmain hone htwo hcont (by
    intro q _ a ha ha' β hβ
    by_cases hq : q∈J
    · simpa [f,hq] using hsg q hq a ha ha' β hβ
    · simp [f,hq,mul_nonneg hS (Real.rpow_nonneg hp.le _)])
  apply le_trans _ hsmall
  apply le_of_eq
  symm
  rw [←Finset.sum_subset hJ (fun q hq hq' => by simp [f,hq'])]
  apply sum_congr rfl
  intro q hq
  simp [f,hq]

/-- Trivial product bound on an actual remaining dyadic tuple. -/
theorem dyadic_product_cap {r : ℕ} (P : ℝ) (hp : 0<P) (w : Fin r → ℝ) (α : ℝ) :
    ‖∏ i,block (P^(w i)) α‖≤2^r*P^(∑ i,w i) := by
  rw [norm_prod]
  calc
    _ ≤ ∏ i,2*P^(w i) := by
      apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      apply (block_norm _ _).trans
      rw [cardinality,dyadic,Nat.card_Ioc]
      exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
    _ = _ := by rw [prod_mul_distrib,Real.rpow_sum_of_pos hp];simp
end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Filter Finset MeasureTheory QuarticDifference QuarticFirstRepeated QuarticRanges
open AnalyticNumberTheory.AdditiveNumberTheory

/-- Actual diminishing-range mean on all small rational bands with two
long controlled blocks and an arbitrary finite tail of dyadic blocks. -/
theorem small_band_products {δ : ℝ} (hδ : 0<δ) :
    ∃ C K : ℝ, 0<C ∧ 0<K ∧ ∀ᶠ P : ℝ in atTop, ∀ (H Q r : ℕ) (J : Finset ℕ) (W y z c : ℝ)
      (w : Fin r → ℝ), 0<H → 2≤Q → J⊆Ico 1 Q → y≤13/16 → z≤y → c≤3/4 →
      (Q:ℝ)≤P^c → (H:ℝ)≤P^(7/16:ℝ) → ⌊cutoff P W⌋≤(H:ℤ) →
      let t := y+z+∑ i,w i
      t≤3 → (5/2)*c≤2*z+3-t → (21/4)*c≤2*(y+z)+3-t →
      (∑ q ∈ J,∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ β in (0:ℝ)..middleWidth P q, max 0 (‖shortKernel P W ((a:ℝ)/q+β)‖-C*H*P^(3/4+δ/12))*
          ‖block (P^y) ((a:ℝ)/q+β)*block (P^z) ((a:ℝ)/q+β)*(∏ i,block (P^(w i)) ((a:ℝ)/q+β))‖^2) ≤
        K*((2:ℝ)^r)^2*P^(1+t+δ) := by
  obtain ⟨C,K,hC,hK,h⟩ := small_band_subset hδ
  refine ⟨C,K,hC,hK,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with P hh hp H Q r J W y z c w hH hQ hJ hy hz hc hQc hHp hcut t ht ho he
  let g := fun q a : ℕ => fun β : ℝ => ∏ i,block (P^(w i)) ((a:ℝ)/q+β)
  have hcont (q a : ℕ) : Continuous (g q a) := by
    apply continuous_finsetProd
    intro i _
    exact (continuous_genExpSum ..).comp (continuous_const.add continuous_id)
  apply hh H Q J W (2^r) t y z c 0 g hH hQ hJ (by positivity) hy hz hc hQc hHp hcut
    (by linarith only [ht]) (by linarith only [ho]) (by linarith only [he]) hcont
  intro q hq a ha hcop β hβ
  simpa only [g,show t-y-z-0=∑ i,w i by dsimp [t];ring] using dyadic_product_cap P hp w ((a:ℝ)/q+β)
end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Filter Finset MeasureTheory QuarticDifference QuarticFirstRepeated

/-- The lower denominator pieces of both actual outer-stage tails have a
diagonal central contribution. The second tuple has two identical short blocks. -/
theorem two_lower_bands {δ : ℝ} (hδ : 0<δ) :
    ∃ C K : ℝ, 0<C ∧ 0<K ∧ ∀ᶠ P : ℝ in atTop, ∀ (H Q : ℕ) (J : Finset ℕ) (W : ℝ),
      0<H → 2≤Q → J⊆Ico 1 Q → (H:ℝ)≤P^(7/16:ℝ) → ⌊cutoff P W⌋≤(H:ℤ) →
      let y := (13/16:ℝ)
      let A := fun z : ℝ => block (P^z)
      let F := fun (z : ℝ) (g : ℝ → ℂ) => ∑ q ∈ J,∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ β in (0:ℝ)..middleWidth P q,max 0 (‖shortKernel P W ((a:ℝ)/q+β)‖-C*H*P^(3/4+δ/12))*
          ‖A y ((a:ℝ)/q+β)*A z ((a:ℝ)/q+β)*g ((a:ℝ)/q+β)‖^2
      let z := (169/256:ℝ)
      let w := z*(91/111)
      let v := z*(78/111)
      let z' := (1183/1776:ℝ)
      let w' := (169/296:ℝ)
      ((Q:ℝ)≤P^(27/50:ℝ) → F z (fun α => A w α*(A v α)^2) ≤ K*P^(1+(y+z+w+2*v)+δ)) ∧
      ((Q:ℝ)≤P^(63/100:ℝ) → F z' (fun α => (A w' α)^2) ≤ K*P^(1+(y+z'+2*w')+δ)) := by
  obtain ⟨C,K,hC,hK,h⟩ := small_band_products hδ
  refine ⟨C,64*K,hC,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with P hh hp H Q J W hH hQ hJ hHp hcut y A F z w v z' w'
  constructor
  · intro hQc
    let f : Fin 3 → ℝ := ![w,v,v]
    have hx := hh H Q 3 J W y z (27/50) f hH hQ hJ (by norm_num [y]) (by norm_num [y,z]) (by norm_num) hQc hHp hcut
    simp [f,Fin.sum_univ_three,Fin.prod_univ_three] at hx
    specialize hx (by norm_num [y,z,w,v]) (by norm_num [y,z,w,v]) (by norm_num [y,z,w,v])
    rw [show (y+z+(w+v+v))=y+z+w+2*v by ring,show K*((2:ℝ)^3)^2=64*K by ring] at hx
    simpa only [F,A,norm_mul,norm_pow,sq,mul_assoc] using hx
  · intro hQc
    let f : Fin 2 → ℝ := ![w',w']
    have hx := hh H Q 2 J W y z' (63/100) f hH hQ hJ (by norm_num [y]) (by norm_num [y,z']) (by norm_num) hQc hHp hcut
    simp [f,Fin.sum_univ_two,Fin.prod_univ_two] at hx
    specialize hx (by norm_num [y,z',w']) (by norm_num [y,z',w']) (by norm_num [y,z',w'])
    apply le_trans _ (show K*16*P^(1+(y+z'+2*w')+δ) ≤ 64*K*P^(1+(y+z'+2*w')+δ) by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith)
    rw [show (y+z'+(w'+w'))=y+z'+2*w' by ring,show K*((2:ℝ)^2)^2=K*16 by ring] at hx
    simpa only [F,A,norm_mul,norm_pow,sq,mul_assoc] using hx
end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Finset QuarticFirstRepeated

/-- Saving on one of the two identical short blocks in the second central
transition. The range of admissible denominators lies between W and W³. -/
theorem third_block_saving :
    ∃ C : ℝ, 0<C ∧ ∀ {P : ℝ} (q a : ℕ) (β : ℝ), 1≤P → 0<q → a.Coprime q →
      P^(31/50:ℝ)≤q → (q:ℝ)≤P^(13/20:ℝ) → β∈Set.Icc 0 (middleWidth P q) →
      let w := (169/296:ℝ)
      ‖(block (P^w) ((a:ℝ)/q+β))^2‖ ≤ C*P^(2*w-w/10) := by
  obtain ⟨C,hC,h⟩ := transition_block (by norm_num : (0:ℝ)<1/40)
  refine ⟨2*C,by positivity,?_⟩
  intro P q a β hP hq ha hq₁ hq₂ hβ w
  have hp := zero_lt_one.trans_le hP
  have hW : 1≤P^w := Real.one_le_rpow hP (by norm_num [w])
  have hWq := (Real.rpow_le_rpow_of_exponent_le hP (by norm_num [w] : w≤31/50)).trans hq₁
  have hqW : (q:ℝ)≤66*(P^w)^3 := by
    calc
      _ ≤ P^(13/20:ℝ) := hq₂
      _ ≤ P^(w*(3:ℝ)) := Real.rpow_le_rpow_of_exponent_le hP (by norm_num [w])
      _ = (P^w)^3 := by rw [Real.rpow_mul hp.le];norm_num
      _ ≤ _ := by nlinarith only [pow_nonneg (Real.rpow_nonneg hp.le w) 3]
  have hqP := hq₂.trans (Real.rpow_le_rpow_of_exponent_le hP (by norm_num : (13/20:ℝ)≤3/4))
  have hwidth := middle_width_bounds (H:=0) (Y:=0) (Z:=0) hP hq hqP (by positivity) le_rfl (by positivity) le_rfl (by positivity)
  have hb := h q a (P^w) β hW hWq hqW ha (by rw [abs_of_nonneg hβ.1];exact hβ.2.trans hwidth.2.2.2.2.2)
  have ht := dyadic_product_cap P hp (fun _ : Fin 1 => w) ((a:ℝ)/q+β)
  simp only [Fin.prod_univ_one,Fin.sum_univ_one,pow_one] at ht
  rw [norm_pow,sq]
  apply (mul_le_mul hb ht (norm_nonneg _) (by positivity)).trans_eq
  rw [←Real.rpow_mul hp.le]
  calc
    _ = 2*C*(P^(w*(7/8+1/40))*P^w) := by ring
    _ = _ := by rw [←Real.rpow_add hp];congr 2;ring
end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Filter Finset MeasureTheory QuarticDifference QuarticFirstRepeated
open AnalyticNumberTheory.AdditiveNumberTheory

/-- The intermediate band at the second outer stage. The two identical short
blocks here are the actual Weyl sums from the original mean value. -/
theorem second_stage_transition {δ : ℝ} (hδ : 0<δ) :
    ∃ C K : ℝ,0<C ∧ 0<K ∧ ∀ᶠ P : ℝ in atTop, ∀ (H Q : ℕ) (J : Finset ℕ) (W : ℝ),
      0<H → 2≤Q → J⊆Ico 1 Q → (∀ q∈J,P^(31/50:ℝ)≤q) → (Q:ℝ)≤P^(13/20:ℝ) →
      (H:ℝ)≤P^(7/16:ℝ) → ⌊cutoff P W⌋≤(H:ℤ) →
      let y := (13/16:ℝ)
      let z := (1183/1776:ℝ)
      let w := (169/296:ℝ)
      let A := fun v : ℝ => block (P^v)
      (∑ q ∈ J,∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ β in (0:ℝ)..middleWidth P q, max 0 (‖shortKernel P W ((a:ℝ)/q+β)‖-C*H*P^(3/4+δ/12))*
          ‖A y ((a:ℝ)/q+β)*A z ((a:ℝ)/q+β)*(A w ((a:ℝ)/q+β))^2‖^2) ≤
        K*P^(1+(y+z+2*w)+δ) := by
  obtain ⟨C,K,hC,hK,h⟩ := small_band_subset hδ
  obtain ⟨D,hD,hd⟩ := third_block_saving
  refine ⟨C,K*D^2,hC,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with P hh hp H Q J W hH hQ hJ hlow hhigh hHp hcut y z w A
  let t := y+z+2*w
  let g := fun q a : ℕ => fun β : ℝ => (A w ((a:ℝ)/q+β))^2
  have hcont (q a : ℕ) : Continuous (g q a) := by
    have hx : Continuous (A w) := continuous_genExpSum ..
    exact (hx.comp (continuous_const.add continuous_id)).pow 2
  apply hh H Q J W D t y z (13/20) (w/10) g hH hQ hJ hD.le (by norm_num [y]) (by norm_num [y,z])
    (by norm_num) hhigh hHp hcut (by norm_num [t,y,z,w]) (by norm_num [t,y,z,w]) (by norm_num [t,y,z,w]) hcont
  intro q hq a ha hcop β hβ
  obtain ⟨hq0,hq'⟩ := mem_Ico.mp (hJ hq)
  have hr : (q:ℝ)≤P^(13/20:ℝ) := (show (q:ℝ)≤Q by exact_mod_cast hq'.le).trans hhigh
  simpa only [g,A,show t-y-z-w/10=2*w-w/10 by dsimp [t];ring] using hd q a β hp hq0 hcop (hlow _ hq) hr hβ
end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Finset Filter MeasureTheory QuarticDifference QuarticFirstRepeated
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical

/-- Actual arc masses on both lower bands and the second-stage transition.
One common cap applies on all three regions. The integer upper denominator is
chosen above every q in the window, absorbing both the factor two and rounding. -/
theorem lower_and_transition_masses {ε : ℝ} (hε : 0<ε) :
    ∃ A B : ℝ,0<A ∧ 0<B ∧ ∀ᶠ P : ℝ in atTop,
      ∀ c : ℝ,0≤c → ∀ S⊆majorArcDenoms (P^(3/4:ℝ)),
        (∀ q∈S,P^c≤q ∧ (q:ℝ)≤2*P^c) →
        (c≤53/100 → ∑ q∈S,arcMass (stageZeroTail P) P (A*outerShifts 5 P*P^(3/4+ε)) q
          ≤B*P^(stageZeroExponent+ε)) ∧
        (c≤16/25 → ∑ q∈S,arcMass (stageOneTail P) P (A*outerShifts 4 P*P^(3/4+ε)) q
          ≤B*P^(stageOneExponent+ε)) := by
  obtain ⟨C,K,hC,hK,hlo⟩ := two_lower_bands hε
  obtain ⟨D,L,hD,hL,htr⟩ := second_stage_transition hε
  have hg : Tendsto (fun P : ℝ => P^(1/100:ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  refine ⟨max C D,max K L,hC.trans_le (le_max_left ..),hK.trans_le (le_max_left ..),?_⟩
  filter_upwards [hlo,htr,hg.eventually_ge_atTop 3,outer_shifts_valid 5 (by decide),
    outer_shifts_valid 4 (by decide)] with P hlo htr hg h5 h4
  obtain ⟨hp,hH5,hH5',_,hcut5⟩ := h5
  obtain ⟨_,hH4,hH4',_,hcut4⟩ := h4
  intro c hc S hS hw
  obtain ⟨Q,hQ,hSQ,hQP⟩ := local_band_cutoff hp hc hg S
    (fun _ h => (mem_Icc.mp (hS h)).1) (fun q hq => (hw q hq).2)
  constructor
  · intro hc₁
    have hbound := (hlo (outerShifts 5 P) Q S (outerWidth 5 P) hH5 hQ hSQ hH5' hcut5).1
      (hQP.trans (Real.rpow_le_rpow_of_exponent_le hp (by linarith)))
    apply normalize_arc_mass_bound (stageZeroTail P) (outerShifts 5 P) S hp hε.le hC.le (le_max_left ..)
      hK.le (le_max_left ..) (by norm_num [stageZeroExponent,stageOneExponent] :
        1+(13/16+169/256+(169/256)*(91/111)+2*((169/256)*(78/111)):ℝ)≤ stageZeroExponent)
    simpa only [arcMass,stage_zero_shape,coprimeResidues] using hbound
  · intro hc₁
    by_cases hc₂ : c≤31/50
    · have hbound := (hlo (outerShifts 4 P) Q S (outerWidth 4 P) hH4 hQ hSQ hH4' hcut4).2
        (hQP.trans (Real.rpow_le_rpow_of_exponent_le hp (by linarith)))
      apply normalize_arc_mass_bound (stageOneTail P) (outerShifts 4 P) S hp hε.le hC.le (le_max_left ..)
        hK.le (le_max_left ..) (by norm_num [stageOneExponent] :
          1+(13/16+1183/1776+2*(169/296):ℝ)≤ stageOneExponent)
      simpa only [arcMass,stage_one_shape,coprimeResidues] using hbound
    · have hbound := htr (outerShifts 4 P) Q S (outerWidth 4 P) hH4 hQ hSQ
        (fun q hq => (Real.rpow_le_rpow_of_exponent_le hp (le_of_not_ge hc₂)).trans (hw q hq).1)
        (hQP.trans (Real.rpow_le_rpow_of_exponent_le hp (by linarith))) hH4' hcut4
      apply normalize_arc_mass_bound (stageOneTail P) (outerShifts 4 P) S hp hε.le hD.le (le_max_right ..)
        hL.le (le_max_right ..) (by norm_num [stageOneExponent] :
          1+(13/16+1183/1776+2*(169/296):ℝ)≤ stageOneExponent)
      simpa only [arcMass,stage_one_shape,coprimeResidues] using hbound

end KawadaWooley.QuarticOuterArcs
end
end

section
namespace KawadaWooley.QuarticKumchev
open Finset AnalyticNumberTheory.ExponentialSums
open scoped Classical
noncomputable section

def unitWeight (q a n : ℕ) : ℂ :=
  if n.Coprime q then e ((a:ℝ)/q*(n:ℝ)^4) else 0

def periodMean (q : ℕ) (w : ℕ → ℂ) := (∑ j ∈ range q,w j)/(q:ℂ)

theorem unitWeight_periodic {q : ℕ} [NeZero q] (a k n : ℕ) :
    unitWeight q a (k*q+n)=unitWeight q a n := by
  have ht (r : ℕ) : e ((a:ℝ)/q*(r:ℝ)^4)=ZMod.stdAddChar ((a:ZMod q)*(r:ZMod q)^4) := by
    rw [show (a:ZMod q)*(r:ZMod q)^4=(((a:ℤ)*(r:ℤ)^4:ℤ):ZMod q) by simp,ZMod.stdAddChar_coe]
    unfold e
    push_cast
    congr 1
    ring
  have hc : (k*q+n).Coprime q ↔ n.Coprime q := by simp [Nat.Coprime,Nat.add_comm (k*q) n]
  simp only [unitWeight,hc,ht]
  simp

theorem unitWeight_norm (q a n : ℕ) : ‖unitWeight q a n‖≤1 := by
  unfold unitWeight
  split <;> simp [norm_e]

theorem unitWeight_mean {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {q : ℕ} [NeZero q] (a : ℕ),a.Coprime q →
    ‖periodMean q (unitWeight q a)‖ ≤ C*(q:ℝ)^(ε-1/2) := by
  obtain ⟨C,hC,h⟩ := twisted_quartic_bound hε
  refine ⟨C,hC,?_⟩
  intro q _ a ha
  have hq : 0<(q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have ht := h q (fun _ => 1) (ZMod.unitOfCoprime a ha) (by simp) (by simp)
  have he : (∑ n ∈ range q,unitWeight q a n)=KawadaGauss.unitGauss 4 q a := by
    rw [KawadaGauss.unitGauss,sum_filter]
    have hphase (x : ℝ) : e x=KawadaGauss.phase x := by
      unfold e KawadaGauss.phase
      congr 1
      ring
    simp only [unitWeight,hphase]
  rw [periodMean,he,KawadaGauss.unitGauss_eq_char,norm_div,Complex.norm_natCast,div_le_iff₀ hq]
  simp only [ZMod.coe_unitOfCoprime,twistedQuartic,one_mul] at ht
  apply ht.trans_eq
  calc C*(q:ℝ)^(1/2+ε)=C*(q:ℝ)^((ε-1/2)+1) := by congr 2; ring
       _ = _ := by rw [Real.rpow_add hq,Real.rpow_one];ring

/-- Complete periods cancel after centering the rational weight. The last
incomplete period has at most q terms, including at a nonintegral endpoint. -/
theorem centered_prefix {q : ℕ} (hq : 0<q) (w : ℕ → ℂ)
    (hw : ∀ n,‖w n‖≤1) (hper : ∀ k n,w (k*q+n)=w n) (N : ℕ) :
    ‖∑ n ∈ range N,(w n-periodMean q w)‖≤2*q := by
  let c := periodMean q w
  let f (n : ℕ) := w n-c
  have hqr : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hqc : (q:ℂ)≠0 := by exact_mod_cast hq.ne'
  have hc : ‖c‖≤1 := by
    rw [show c=(∑ j∈range q,w j)/(q:ℂ) from rfl,norm_div,Complex.norm_natCast,div_le_one hqr]
    exact (norm_sum_le _ _).trans ((sum_le_sum fun n _ => hw n).trans_eq (by simp))
  have hf (n : ℕ) : ‖f n‖≤2 := (norm_sub_le _ _).trans (by linarith only [hw n,hc])
  have h0 : ∑ n∈range q,f n=0 := by
    simp only [f,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,c,periodMean]
    field_simp <;> simp
  have hfull (k : ℕ) : ∑ n∈range (k*q),f n=0 := by
    induction k with
    | zero => simp
    | succ k ih => simpa only [Nat.succ_mul,sum_range_add,ih,zero_add,f,hper] using h0
  let r := Nat.mod N q
  have hr : (r:ℝ)≤q := by exact_mod_cast (Nat.mod_lt N hq).le
  have he : N/q*q+r=N := Nat.div_add_mod' N q
  change ‖∑ n∈range N,f n‖≤_
  conv_lhs => rw [←he,sum_range_add,hfull,zero_add]
  calc _ ≤ ∑ _n∈range r,(2:ℝ) := (norm_sum_le _ _).trans (sum_le_sum fun n _ => hf _)
       _ ≤ _ := by simp only [sum_const,card_range,nsmul_eq_mul];linarith
end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset AnalyticNumberTheory.ExponentialSums
open scoped Classical
noncomputable section

private def slow (b x : ℝ) := e (b*x^4)
private def slowDeriv (b x : ℝ) :=
  (2*(Real.pi:ℂ)*Complex.I)*(b:ℂ)*(4:ℂ)*(x:ℂ)^3*slow b x

private theorem slow_deriv (b x : ℝ) : HasDerivAt (slow b) (slowDeriv b x) x := by
  have hd := ((hasDerivAt_pow 4 x).const_mul b).ofReal_comp
  have h := (hd.const_mul (2*(Real.pi:ℂ)*Complex.I)).cexp
  convert h using 1
  · funext t
    dsimp [slow,e]
    congr 1
    push_cast
    ring
  · dsimp [slow,slowDeriv,e]
    push_cast
    rw [show 2*(Real.pi:ℂ)*(b*(x:ℂ)^4)*Complex.I=2*(Real.pi:ℂ)*Complex.I*(b*(x:ℂ)^4) by ring]
    ring

/-- Removing the periodic mean costs one modulus times the variation of
the quartic phase on any subinterval of a positive dyadic interval. -/
theorem periodic_abel {q : ℕ} (hq : 0<q) (w : ℕ → ℂ)
    (hw : ∀ n,‖w n‖≤1) (hper : ∀ k n,w (k*q+n)=w n) {Y Z b : ℝ}
    (hY : 0<Y) (hZ : Y≤Z) (hZ' : Z≤2*Y) :
    ‖(∑ n∈Ioc ⌊Y⌋₊ ⌊Z⌋₊,e (b*(n:ℝ)^4)*w n)-
      periodMean q w*(∑ n∈Ioc ⌊Y⌋₊ ⌊Z⌋₊,e (b*(n:ℝ)^4))‖ ≤
      2*q*(2+64*Real.pi*|b| *Y^4) := by
  let f (n : ℕ) := w n-periodMean q w
  have hpre (x : ℝ) (_ : x∈Set.Icc Y Z) :
      ‖(∑ n∈Icc 0 ⌊x⌋₊,f n)-(0:ℂ)*x‖≤2*q := by
    simpa only [zero_mul,sub_zero,←Nat.range_succ_eq_Icc_zero] using
      centered_prefix hq w hw hper (⌊x⌋₊+1)
  have hg : Continuous (slowDeriv b) := by unfold slowDeriv slow e;fun_prop
  have hK (x : ℝ) (hx : x∈Set.Icc Y Z) : ‖slowDeriv b x‖≤64*Real.pi*|b| *Y^3 := by
    have hx0 := hY.le.trans hx.1
    have hz := pow_le_pow_left₀ hx0 (hx.2.trans hZ') 3
    simp only [slowDeriv,slow,norm_mul,norm_pow,norm_e,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx0,abs_of_pos Real.pi_pos]
    norm_num
    nlinarith only [mul_nonneg (mul_nonneg Real.pi_pos.le (abs_nonneg b)) (sub_nonneg.mpr hz)]
  have hh := dyadic_abel_error hY.le hZ f 0 (slow b) (slowDeriv b)
    (fun x _ => slow_deriv b x) hg.continuousOn (F:=1) (fun x _ => by simp [slow,norm_e]) hK hpre
  simp only [zero_mul,sub_zero] at hh
  have he : (∑ n∈Ioc ⌊Y⌋₊ ⌊Z⌋₊,slow b n*f n)=
      (∑ n∈Ioc ⌊Y⌋₊ ⌊Z⌋₊,e (b*(n:ℝ)^4)*w n)-
      periodMean q w*(∑ n∈Ioc ⌊Y⌋₊ ⌊Z⌋₊,e (b*(n:ℝ)^4)) := by
    rw [mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun j _ => by unfold slow f;ring
  rw [he] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hlen : Z-Y≤Y := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left hlen (show 0≤64*Real.pi*|b| *Y^3 by positivity)]

/-- A reduced-residue quartic row, with arbitrary real upper endpoint. -/
theorem narrow_unit_row {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {q : ℕ} [NeZero q] (a : ℕ) (Y Z b : ℝ),a.Coprime q →
    0<Y → Y≤Z → Z≤2*Y → |b| *Y^3≤1/64 →
    ‖∑ n∈(Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter (fun n => n.Coprime q),e (((a:ℝ)/q+b)*(n:ℝ)^4)‖ ≤
      C*(q:ℝ)^(ε-1/2)*Y/(1+|b| *Y^4)+2*q*(2+64*Real.pi*|b| *Y^4) := by
  obtain ⟨C,hC,hmean⟩ := unitWeight_mean hε
  refine ⟨4*C,by positivity,?_⟩
  intro q _ a Y Z b ha hY hZ hZ' hb
  let w := unitWeight q a
  let S := Ioc ⌊Y⌋₊ ⌊Z⌋₊
  have hsum : (∑ n∈S.filter (fun n => n.Coprime q),e (((a:ℝ)/q+b)*(n:ℝ)^4))=
      ∑ n∈S,e (b*(n:ℝ)^4)*w n := by
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases h : n.Coprime q <;> simp [w,unitWeight,h,add_mul,e_add,mul_comm]
  rw [hsum]
  have herr := periodic_abel (NeZero.pos q) w (unitWeight_norm q a) (unitWeight_periodic a) (b:=b) hY hZ hZ'
  have he : ⌊Y⌋₊+(⌊Z⌋₊-⌊Y⌋₊)=⌊Z⌋₊ := Nat.add_sub_of_le (Nat.floor_mono hZ)
  have hres := QuarticMonomial.residual_bound (A:=⌊Y⌋₊) (L:=⌊Z⌋₊-⌊Y⌋₊) hY
    (Nat.lt_floor_add_one Y).le (by rw [he];exact (Nat.floor_le (hY.le.trans hZ)).trans hZ') hb
  rw [he] at hres
  let v := ∑ n∈S,e (b*(n:ℝ)^4)
  let t := ∑ n∈S,e (b*(n:ℝ)^4)*w n
  have ht := norm_sub_norm_le t (periodMean q w*v)
  have hmain := mul_le_mul (hmean a ha) hres (norm_nonneg _) (by positivity)
  rw [norm_mul] at ht
  change ‖t-periodMean q w*v‖≤_ at herr
  change ‖periodMean q w‖*‖v‖≤_ at hmain
  calc ‖t‖ ≤ C*(q:ℝ)^(ε-1/2)*(4*Y/(1+|b| *Y^4))+2*q*(2+64*Real.pi*|b| *Y^4) := by linarith
       _ = _ := by ring
end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Filter
noncomputable section

/-- On the narrow arcs every row with small first factor satisfies the
first derivative condition for the residual quartic phase. -/
theorem typeI_derivative :
    ∀ᶠ P : ℝ in atTop,∀ (R q b : ℝ),0≤R → R≤P^(1/3:ℝ) → 1≤q →
    q*(1+|b| *P^4)≤2*P^(1/3:ℝ) → |b| *R*P^3≤1/64 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).eventually
    (eventually_ge_atTop (128:ℝ))] with P hp h128 R q b hR hR' hq hH
  let S := P^(1/3:ℝ)
  have hs : 128≤S := h128
  have hs3 : S^3=P := by dsimp [S];rw [←Real.rpow_mul_natCast hp.le];norm_num
  have he : |b| *P^4≤2*S := calc
    _ ≤ 1+|b| *P^4 := by linarith
    _ ≤ q*(1+|b| *P^4) := le_mul_of_one_le_left (by positivity) hq
    _ ≤ _ := hH
  have hx := mul_le_mul he hR' hR (show 0≤2*S by linarith)
  have hs' := mul_le_mul_of_nonneg_right hs (sq_nonneg S)
  apply le_of_mul_le_mul_right (a:=P) _ hp
  nlinarith only [hx,hs',hs3]

/-- The complete-period main term gives the square-root saving in the
combined height, with the modulus divisor loss kept explicit. -/
theorem typeI_height_main {q P T ε : ℝ} (hq : 0<q) (hP : 0≤P) (hT : 1≤T) :
    q^(ε-1/2)*P/T≤q^ε*P/Real.sqrt (q*T) := by
  have ht := zero_lt_one.trans_le hT
  have hS := Real.sqrt_pos.mpr (mul_pos hq ht)
  have hroot : Real.sqrt T≤T := by
    rw [Real.sqrt_le_left ht.le]
    nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr hT)]
  have hr : q^(ε-1/2)*Real.sqrt q=q^ε := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add hq];congr 1;ring
  apply (div_le_div_iff₀ ht hS).mpr
  rw [Real.sqrt_mul hq.le]
  calc q^(ε-1/2)*P*(Real.sqrt q*Real.sqrt T)=(q^(ε-1/2)*Real.sqrt q)*P*Real.sqrt T := by ring
       _ ≤ _ := by rw [hr];exact mul_le_mul_of_nonneg_left hroot (by positivity)

theorem typeI_height_error {q P R b : ℝ} (hp : 0<P) (hq : 0≤q) (hR : 0≤R) (hR' : R≤P^(1/3:ℝ))
    (hH : q*(1+|b| *P^4)≤2*P^(1/3:ℝ)) :
    2*q*(2+64*Real.pi*|b| *P^4)*R≤4*(2+64*Real.pi)*P^(2/3:ℝ) := by
  let D := 2+64*Real.pi
  have hD : 0≤D := by dsimp [D];positivity
  have hh : 2+64*Real.pi*|b| *P^4≤D*(1+|b| *P^4) := by
    dsimp [D];nlinarith only [Real.pi_pos.le,mul_nonneg (abs_nonneg b) (pow_nonneg hp.le 4)]
  have h₁ := mul_le_mul_of_nonneg_left hh (show 0≤2*q by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hH (show 0≤2*D by positivity)
  have h₃ : 2*q*(2+64*Real.pi*|b| *P^4)≤4*D*P^(1/3:ℝ) := by linarith only [h₁,h₂]
  calc _ ≤ (4*D*P^(1/3:ℝ))*P^(1/3:ℝ) := mul_le_mul h₃ hR' hR (by positivity)
       _ = _ := by rw [mul_assoc (4*D),←Real.rpow_add hp];norm_num [D]
end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
noncomputable section

/-- A common numerical bound for the constant and logarithmically weighted
short rows. Only three powers of the dyadic logarithm are used. -/
theorem typeI_budget {P q b ε C : ℝ} {R : ℕ} (hp : 1≤P) (hq : 1≤q) (hε : 0≤ε)
    (hC : 0≤C) (hR : (R:ℝ)≤P^(1/3:ℝ)) (hRP : (R:ℝ)≤P)
    (hH : q*(1+|b| *P^4)≤2*P^(1/3:ℝ)) :
    (1+Real.log (2*P))*(2*Real.log (2*P)+1)*
      (C*q^(ε-1/2)*P/(1+|b| *P^4)*(harmonic R:ℝ)+2*q*(2+64*Real.pi*|b| *P^4)*R) ≤
    (2*(C+4*(2+64*Real.pi)))*q^ε*(1+Real.log (2*P))^3*
      (P^(11/12:ℝ)+P/Real.sqrt (q*(1+|b| *P^4))) := by
  let L := 1+Real.log (2*P)
  let J := P/Real.sqrt (q*(1+|b| *P^4))
  let D := 4*(2+64*Real.pi)
  have hp0 := zero_lt_one.trans_le hp
  have hq0 := zero_lt_one.trans_le hq
  have hlog := Real.log_nonneg (show 1≤2*P by linarith)
  have hl1 : 1≤L := by dsimp [L];linarith
  have hl0 : 0≤L := by linarith
  have hJ : 0≤J := by dsimp [J];positivity
  have hD : 0≤D := by dsimp [D];positivity
  have hqε := Real.one_le_rpow hq hε
  have hL' : 2*Real.log (2*P)+1≤2*L := by dsimp [L];linarith
  have hr : (harmonic R:ℝ)≤L := by
    obtain rfl|h := Nat.eq_zero_or_pos R
    · simpa using hl0
    · exact (harmonic_le_one_add_log R).trans (add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr h)
        (show (R:ℝ)≤2*P by linarith)) 1)
  have hr0 : 0≤(harmonic R:ℝ) := by
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    positivity
  have ht := typeI_height_main (ε:=ε) hq0 hp0.le
    (le_add_of_nonneg_right (show 0≤|b| *P^4 by positivity))
  have ht' : C*q^(ε-1/2)*P/(1+|b| *P^4)≤C*q^ε*J := by
    dsimp [J];convert mul_le_mul_of_nonneg_left ht hC using 1 <;> ring
  have hsmall := typeI_height_error hp0 hq0.le (Nat.cast_nonneg R) hR hH
  have hpow : P^(2/3:ℝ)≤P^(11/12:ℝ) := Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
  have hfac : 1≤q^ε*L := one_le_mul_of_one_le_of_one_le hqε hl1
  have hsmall' : 2*q*(2+64*Real.pi*|b| *P^4)*R≤D*P^(11/12:ℝ)*(q^ε*L) :=
    (hsmall.trans (mul_le_mul_of_nonneg_left hpow hD)).trans
      (le_mul_of_one_le_right (by positivity) hfac)
  have hbig := mul_le_mul ht' hr hr0 (by positivity)
  have htotal : C*q^(ε-1/2)*P/(1+|b| *P^4)*(harmonic R:ℝ)+2*q*(2+64*Real.pi*|b| *P^4)*R ≤
      (C+D)*(q^ε*L)*(P^(11/12:ℝ)+J) := by
    nlinarith only [hsmall',hbig,mul_nonneg (mul_nonneg hC (show 0≤q^ε*L by positivity))
      (Real.rpow_nonneg hp0.le (11/12:ℝ)),mul_nonneg (mul_nonneg hD (show 0≤q^ε*L by positivity)) hJ]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hL' hl0) htotal
    (by positivity) (by positivity)).trans_eq (by dsimp only [L,J,D];ring)
end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset AnalyticNumberTheory.ExponentialSums
open scoped Classical
noncomputable section

/-- Inserting a logarithm in a row with a uniform estimate for its initial
segments costs at most twice the endpoint logarithm plus one. -/
theorem log_weighted_row (q : ℕ) (f : ℕ→ℂ) {Y Z E : ℝ} (hY : 1≤Y)
    (hZ : Y≤Z) (hZ' : Z≤2*Y)
    (hpre : ∀ t∈Set.Icc Y Z,‖∑ n∈(Ioc ⌊Y⌋₊ ⌊t⌋₊).filter (fun n => n.Coprime q),f n‖≤E) :
    ‖∑ n∈(Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter (fun n => n.Coprime q),(Real.log n:ℂ)*f n‖≤
      E*(2*Real.log (2*Y)+1) := by
  let w (n : ℕ) := if ⌊Y⌋₊<n ∧ n.Coprime q then f n else 0
  have hy := zero_lt_one.trans_le hY
  have hE := (norm_nonneg _).trans (hpre Y ⟨le_rfl,hZ⟩)
  have hsum (t : ℝ) : (∑ n∈Icc 0 ⌊t⌋₊,w n)=
      ∑ n∈(Ioc ⌊Y⌋₊ ⌊t⌋₊).filter (fun n => n.Coprime q),f n := by
    unfold w
    rw [←sum_filter]
    congr 1
    ext j
    simp only [mem_filter,mem_Icc,mem_Ioc,Nat.zero_le,true_and]
    tauto
  have hgrad : ContinuousOn (fun t : ℝ => ((t⁻¹:ℝ):ℂ)) (Set.Icc Y Z) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.inv₀ fun t ht => (hy.trans_le ht.1).ne')
  have hlog (t : ℝ) (ht : t∈Set.Icc Y Z) : ‖(Real.log t:ℂ)‖≤Real.log (2*Y) := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (hY.trans ht.1))]
    exact Real.log_le_log (hy.trans_le ht.1) (ht.2.trans hZ')
  have hg (t : ℝ) (ht : t∈Set.Icc Y Z) : ‖((t⁻¹:ℝ):ℂ)‖≤Y⁻¹ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hy.le.trans ht.1))]
    exact inv_anti₀ hy ht.1
  have h := dyadic_abel_error hy.le hZ w 0 (fun t => (Real.log t:ℂ)) (fun t => ((t⁻¹:ℝ):ℂ))
    (fun t ht => (Real.hasDerivAt_log (hy.trans_le ht.1).ne').ofReal_comp)
    hgrad hlog hg (fun t ht => by simpa only [zero_mul,sub_zero,hsum] using hpre t ht)
  simp only [zero_mul,sub_zero] at h
  have hid : (∑ n∈Ioc ⌊Y⌋₊ ⌊Z⌋₊,(Real.log n:ℂ)*w n)=
      ∑ n∈(Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter (fun n => n.Coprime q),(Real.log n:ℂ)*f n := by
    rw [sum_filter]
    apply sum_congr rfl
    exact fun j hj => by by_cases hh : j.Coprime q <;> simp [w,(mem_Ioc.mp hj).1,hh]
  rw [hid] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hE
  have hh := mul_le_mul_of_nonneg_left (show Z-Y≤Y by linarith) (inv_nonneg.mpr hy.le)
  rw [inv_mul_cancel₀ hy.ne'] at hh
  linarith

def typeIWeight (useLog : Bool) (n : ℕ) : ℝ := if useLog then Real.log n else 1

/-- The Type I inner sum, uniformly in the first factor, with either Vaughan weight. -/
theorem dilated_unit_row {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {q : ℕ} [NeZero q] (a m : ℕ) (P X b : ℝ) (useLog : Bool),
    a.Coprime q → m.Coprime q → 0 < m → (m:ℝ)≤P → P≤X → X≤2*P → |b| *m*P^3≤1/64 →
    ‖∑ n∈(Ioc (⌊P⌋₊/m) (⌊X⌋₊/m)).filter (fun n => n.Coprime q),
      (typeIWeight useLog n:ℂ)*e (((a:ℝ)/q+b)*((m*n:ℕ):ℝ)^4)‖ ≤
      (C*(q:ℝ)^(ε-1/2)*(P/m)/(1+|b| *P^4)+2*q*(2+64*Real.pi*|b| *P^4))*(2*Real.log (2*P)+1) := by
  obtain ⟨C,hC,hrow⟩ := narrow_unit_row hε
  refine ⟨C,hC,?_⟩
  intro q _ a m P X b sw ha hc hm hmP hX hX' hb
  have hm' : 0<(m:ℝ) := Nat.cast_pos.mpr hm
  have hm1 : 1≤(m:ℝ) := by exact_mod_cast hm
  have hp := hm'.trans_le hmP
  let Y := P/m
  let Z := X/m
  have hy : 1≤Y := (one_le_div hm').mpr hmP
  have hz : Y≤Z := div_le_div_of_nonneg_right hX hm'.le
  have hz' : Z≤2*Y := (div_le_div_of_nonneg_right hX' hm'.le).trans_eq (by dsimp [Y];ring)
  let f (j : ℕ) := e (((a:ℝ)/q+b)*((m*j:ℕ):ℝ)^4)
  let E := C*(q:ℝ)^(ε-1/2)*Y/(1+|b| *P^4)+2*q*(2+64*Real.pi*|b| *P^4)
  have hE : 0≤E := by dsimp [E,Y];positivity
  have hphase (j : ℕ) : e ((((a*m^4:ℕ):ℝ)/q+b*(m:ℝ)^4)*(j:ℝ)^4)=f j := by
    dsimp [f];push_cast;congr 1;ring
  have h3 : |b*(m:ℝ)^4| *Y^3=|b| *m*P^3 := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg hm'.le _)]
    dsimp [Y];field_simp
  have h4 : |b*(m:ℝ)^4| *Y^4=|b| *P^4 := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg hm'.le _)]
    dsimp [Y];field_simp
  have hpre (t : ℝ) (ht : t∈Set.Icc Y Z) :
      ‖∑ n∈(Ioc ⌊Y⌋₊ ⌊t⌋₊).filter (fun n => n.Coprime q),f n‖≤E := by
    have h := hrow (a*m^4) Y t (b*(m:ℝ)^4) (ha.mul_left (hc.pow_left 4)) (zero_lt_one.trans_le hy)
      ht.1 (ht.2.trans hz') (h3.trans_le hb)
    simpa only [E,show 64*Real.pi*|b*(m:ℝ)^4| *Y^4=64*Real.pi*(|b*(m:ℝ)^4| *Y^4) by ring,h4,hphase,mul_assoc] using h
  have hzP : Y≤P := div_le_self hp.le hm1
  have hlog := Real.log_le_log (show 0<2*Y by linarith) (mul_le_mul_of_nonneg_left hzP (by norm_num : (0:ℝ)≤2))
  have hlog' : 0≤Real.log (2*P) := Real.log_nonneg (by linarith)
  rw [←Nat.floor_div_natCast,←Nat.floor_div_natCast]
  cases sw
  · simp only [typeIWeight,Bool.false_eq_true,ite_false,Complex.ofReal_one,one_mul]
    exact (hpre Z ⟨hz,le_rfl⟩).trans (le_mul_of_one_le_right hE (by linarith))
  · simp only [typeIWeight,ite_true]
    exact (log_weighted_row q f hy hz hz' hpre).trans (mul_le_mul_of_nonneg_left (by linarith) hE)
end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset AnalyticNumberTheory.ExponentialSums
open scoped Classical
noncomputable section

/-- Summing the Type I rows costs a harmonic sum in the main term and
a factor R in the error from the incomplete periods. -/
theorem bounded_unit_block {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {q : ℕ} [NeZero q] (a R : ℕ) (P X b K : ℝ) (u : ℕ→ℝ) (sw : Bool),
    a.Coprime q → 1≤P → (R:ℝ)≤P → P≤X → X≤2*P → |b| *R*P^3≤1/64 → 0≤K →
    (∀ m∈Icc 1 R,|u m|≤K) → (∀ m,R < m → u m=0) →
    ‖unitBlock q ⌊P⌋₊ ⌊X⌋₊ u (typeIWeight sw) (fun j => e (((a:ℝ)/q+b)*(j:ℝ)^4))‖ ≤
      K*(2*Real.log (2*P)+1)*(C*(q:ℝ)^(ε-1/2)*P/(1+|b| *P^4)*(harmonic R:ℝ)+
        2*q*(2+64*Real.pi*|b| *P^4)*R) := by
  obtain ⟨C,hC,hrow⟩ := dilated_unit_row hε
  refine ⟨C,hC,?_⟩
  intro q _ a R P X b K u sw ha hP hRP hX hX' hb hK hu hsupp
  let S := (Icc 1 R).filter (fun m => m.Coprime q)
  let T := (Ioc 0 ⌊X⌋₊).filter (fun m => m.Coprime q)
  let f (m : ℕ) := ∑ n∈(Ioc (⌊P⌋₊/m) (⌊X⌋₊/m)).filter (fun n => n.Coprime q),
    (typeIWeight sw n:ℂ)*e (((a:ℝ)/q+b)*((m*n:ℕ):ℝ)^4)
  have hsub : S⊆T := by
    intro m hm
    obtain ⟨hm,hc⟩ := mem_filter.mp hm
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hm
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₁,h₂.trans (Nat.le_floor (hRP.trans hX))⟩,hc⟩
  have hid : unitBlock q ⌊P⌋₊ ⌊X⌋₊ u (typeIWeight sw) (fun j => e (((a:ℝ)/q+b)*(j:ℝ)^4))=
      ∑ m∈S,(u m:ℂ)*f m := by
    unfold unitBlock
    simp only [mul_assoc,←mul_sum]
    change (∑ m∈T,(u m:ℂ)*f m)=_
    symm
    apply sum_subset hsub
    intro m hm hnot
    obtain ⟨hm,hc⟩ := mem_filter.mp hm
    have hmR : R < m := lt_of_not_ge (fun h => hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Ioc.mp hm).1,h⟩,hc⟩))
    simp [hsupp m hmR]
  let A := C*(q:ℝ)^(ε-1/2)*P/(1+|b| *P^4)
  let D := 2*(q:ℝ)*(2+64*Real.pi*|b| *P^4)
  let L := 2*Real.log (2*P)+1
  have hp := zero_lt_one.trans_le hP
  have hlog : 0≤Real.log (2*P) := Real.log_nonneg (by linarith)
  have hL : 0≤L := by dsimp [L];linarith
  have hA : 0≤A := by dsimp [A];positivity
  have hD : 0≤D := by dsimp [D];positivity
  let g (m : ℕ) := K*L*(A*(m:ℝ)⁻¹+D)
  have hterm (m : ℕ) (hm : m∈S) : ‖(u m:ℂ)*f m‖≤g m := by
    obtain ⟨hm,hc⟩ := mem_filter.mp hm
    obtain ⟨hm1,hmR⟩ := mem_Icc.mp hm
    have hmR' : (m:ℝ)≤R := Nat.cast_le.mpr hmR
    have h₃ : |b| *m*P^3≤1/64 := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmR' (abs_nonneg _)) (pow_nonneg hp.le _)).trans hb
    have h := hrow a m P X b sw ha hc hm1 (hmR'.trans hRP) hX hX' h₃
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_mul (hu m hm) h (norm_nonneg _) hK).trans_eq
    dsimp [g,A,D,L]
    ring
  rw [hid]
  apply (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  apply (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun m _ _ => (show 0≤g m by dsimp [g];positivity))).trans_eq
  change (∑ m∈Icc 1 R,K*L*(A*(m:ℝ)⁻¹+D))=K*L*(A*(harmonic R:ℝ)+D*R)
  simp only [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,
    harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  simp [Nat.card_Icc,mul_comm D]
end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Filter Finset Vaughan ArithmeticFunction
open scoped Classical
noncomputable section

private theorem lambda_zero_cut {R m : ℕ} (hm : R*R < m) : lambdaZero R R m=0 := by
  rw [lambdaZero,ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro d hd
  have he := (Nat.mem_divisorsAntidiagonal.mp hd).1
  by_cases h : d.1≤R
  · have h' : ¬d.2≤R := fun hl => hm.not_ge (he ▸ Nat.mul_le_mul h hl)
    simp [smallLambda,truncation,h']
  · simp [smallMu_eq,h]

/-- The two short pieces of Vaughan's identity have the same square-root
height decay on the narrow arcs, including the precise dyadic endpoints. -/
theorem actual_unit_typeI {ε : ℝ} (hε : 0<ε) : unitTypeIInput ε 3 := by
  obtain ⟨C,hC,hrow⟩ := bounded_unit_block hε
  let D := 2*(C+4*(2+64*Real.pi))
  refine ⟨D,by dsimp [D];positivity,?_⟩
  filter_upwards [typeI_derivative,eventually_ge_atTop (1:ℝ)] with P hd hp
  intro x a q B _ ha hB hB' hH
  let b := x-(a:ℝ)/q
  let X := max P (B:ℝ)
  let R := ⌊P^(1/6:ℝ)⌋₊
  let L := 1+Real.log (2*P)
  have hp' := zero_lt_one.trans_le hp
  have hx : P≤X := le_max_left ..
  have hx' : X≤2*P := max_le (by linarith) hB'
  have hfloor : ⌊X⌋₊=B := by
    rcases le_total P (B:ℝ) with h|h
    · simp [X,max_eq_right h]
    · simp [X,max_eq_left h,le_antisymm hB (Nat.le_floor h)]
  have hR : (R:ℝ)≤P^(1/6:ℝ) := Nat.floor_le (Real.rpow_nonneg hp'.le _)
  have hR1 : 1≤R := Nat.le_floor (by simpa using Real.one_le_rpow hp (by norm_num : (0:ℝ)≤1/6))
  have hs : ((R*R:ℕ):ℝ)≤P^(1/3:ℝ) := by
    rw [Nat.cast_mul]
    apply (mul_le_mul hR hR (Nat.cast_nonneg _) (Real.rpow_nonneg hp'.le _)).trans_eq
    rw [←Real.rpow_add hp'];norm_num
  have hsP := hs.trans (Real.rpow_le_self_of_one_le hp (by norm_num : (1/3:ℝ)≤1))
  have hq : 1≤(q:ℝ) := by exact_mod_cast (NeZero.pos q)
  have he : height P x a q=(q:ℝ)*(1+|b| *P^4) := by unfold height b;ring
  rw [he] at hH
  have hlog : 0≤Real.log (2*P) := Real.log_nonneg (by linarith)
  have hl : 0≤L := by dsimp [L];linarith
  have hdef : (a:ℝ)/q+b=x := by dsimp [b];ring
  have hsmall := hd (R*R:ℕ) q b (Nat.cast_nonneg _) hs hq hH
  have hboth (u : ℕ→ℝ) (sw : Bool) (hu : ∀ m∈Icc 1 (R*R),|u m|≤L) (hz : ∀ m,R*R < m → u m=0) :=
    (hrow a (R*R) P X b L u sw ha hp hsP hx hx' hsmall hl hu hz).trans
      (typeI_budget hp hq hε.le hC.le hs hsP hH)
  have hmu (m : ℕ) (_ : m∈Icc 1 (R*R)) : |smallMu R m|≤L := by
    rw [smallMu_eq]
    split_ifs
    · have h : |(moebius m:ℝ)|≤1 := by exact_mod_cast abs_moebius_le_one (n:=m)
      dsimp [L];linarith
    · simpa using hl
  have hmus (m : ℕ) (h : R*R < m) : smallMu R m=0 := by
    have h' : R≤R*R := Nat.le_mul_of_pos_left R hR1
    simp [smallMu_eq,not_le_of_gt (h'.trans_lt h)]
  have hlam (m : ℕ) (hm : m∈Icc 1 (R*R)) : |lambdaZero R R m|≤L := by
    have hpos : 0<(m:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hm).1
    have hmR : (m:ℝ)≤(R*R:ℕ) := Nat.cast_le.mpr (mem_Icc.mp hm).2
    have H := Real.log_le_log hpos (show (m:ℝ)≤2*P by linarith)
    exact (lambdaZero_abs_le R R m).trans (by dsimp [L];linarith)
  have hphase (t : ℝ) : AnalyticNumberTheory.ExponentialSums.e t=AnalyticNumberTheory.AdditiveNumberTheory.e t := by
    simp [AnalyticNumberTheory.ExponentialSums.e,AnalyticNumberTheory.AdditiveNumberTheory.e]
  have htrue : typeIWeight true=(fun n : ℕ => Real.log n) := rfl
  have hfalse : typeIWeight false=(fun _ : ℕ => (1:ℝ)) := rfl
  simpa only [hfloor,hdef,he,htrue,hfalse,hphase,D,R] using
    And.intro (hboth (smallMu R) true hmu hmus) (hboth (lambdaZero R R) false hlam (fun _ => lambda_zero_cut))
end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset Bilinear Comparison AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical
noncomputable section

theorem product_phase_eq {P α : ℝ} {m n : ℕ} (hp : 0≤P) (hn : 0<n) :
    productPhase P α m n=if P<(m:ℝ)*n ∧ (m:ℝ)*n≤2*P then e (α*((m:ℝ)*n)^4) else 0 := by
  have hn' := Nat.cast_pos (α:=ℝ).mpr hn
  have he : m∈Ioc ⌊P/n⌋₊ ⌊2*P/n⌋₊ ↔ P<(m:ℝ)*n ∧ (m:ℝ)*n≤2*P := by
    rw [mem_Ioc,Nat.floor_lt (by positivity),Nat.le_floor_iff (by positivity),div_lt_iff₀ hn',le_div_iff₀ hn']
  simp only [productPhase,phase,he]
  rfl

/-- The bilinear input for the two small-prime sums with columns up to twice
P^(1/3), retaining arbitrary weights on each pair of row factors. -/
theorem prime_bilinear_global {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {P α : ℝ} {q a : ℕ} (T : Finset ℕ) (S : Finset (ℕ×ℕ)),
      4096≤P → 0≤α → 0<q → a.Coprime q → (q:ℝ)≤P^(47/21:ℝ) → |(q:ℝ)*α-a|<1/P^(47/21:ℝ) →
      P^(1/3:ℝ)≤height P α a q → (∀ v∈T,P^(1/12:ℝ)≤v ∧ (v:ℝ)≤2*P^(1/3:ℝ)) →
      bounded S T (fun t v => productPhase P α (t.1*t.2) v)
        (((Nat.log 2 ⌊P⌋₊+1:ℕ):ℝ)*(C*(2*P)^ε*P^(23/24+ε)*(1+Real.log (2*P)))) := by
  obtain ⟨C,hC,h⟩ := bilinear_block_wide hε
  obtain ⟨K,hK,htau⟩ := AnalyticNumberTheory.ExponentialSums.card_divisors_le_rpow hε
  refine ⟨K*C,by positivity,?_⟩
  intro P α q a T S hp hα hq hc hQ he hH hT u v hu hv
  have hp₀ : 0<P := by linarith
  have hL : 0≤1+Real.log (2*P) := by linarith only [Real.log_nonneg (by linarith : 1≤2*P)]
  let W := K*(2*P)^ε
  have hW : 0<W := mul_pos hK (Real.rpow_pos_of_pos (by positivity) _)
  unfold Comparison.box
  apply sum_typeII_sparse_scaled 2 (by norm_num) (by norm_num) S T (fun t => t.1*t.2) _ hp (by positivity)
  · intro t _ n hn hz
    have hs := hT n hn
    have hn' : 0<n := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hp₀ _).trans_le hs.1)
    change u t*v n*productPhase P α (t.1*t.2) n≠0 at hz
    rw [product_phase_eq hp₀.le hn'] at hz
    by_cases hh : P<((t.1*t.2:ℕ):ℝ)*n ∧ ((t.1*t.2:ℕ):ℝ)*n≤2*P
    · exact ⟨hh.1,hh.2,hs⟩
    · rw [if_neg hh,mul_zero] at hz
      exact False.elim (hz rfl)
  · intro M N A V hM hMP hN hNM hsc hlo hhi hA hV hrow hcol
    have hb := h V (fun n : ℕ => ⌊P/n⌋₊) (fun n : ℕ => ⌊2*P/n⌋₊) (by linarith) hM (le_refl (2*M)) hMP
      hN hNM hsc (by linarith only [hlo]) hhi hα hq hc hQ he hH hcol
    have hf (m : ℕ) (hm : m∈Ioc M (2*M)) : ((A.filter (fun t => t.1*t.2=m)).card:ℝ)≤W := by
      have hm' := hM.trans (mem_Ioc.mp hm).1
      apply (Nat.cast_le.mpr (factor_pair_card A hm')).trans ((htau m hm').trans _)
      apply mul_le_mul_of_nonneg_left _ hK.le
      apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ hε.le
      have hh := Nat.cast_le (α:=ℝ).mpr (mem_Ioc.mp hm).2
      push_cast at hh;linarith
    have hs (n : ℕ) (_ : n∈V) : ((V.filter (fun i => id i=n)).card:ℝ)≤1 := by
      exact_mod_cast (card_le_one_iff.mpr (fun h₁ h₂ => (mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm) : (V.filter (fun i => id i=n)).card≤1)
    have hl := lift_fibres (fun t : ℕ×ℕ => t.1*t.2) id hW zero_lt_one hrow (fun _ h => h) hf hs hb
    have hh := hl u v (fun t ht => hu t (hA ht)) (fun n hn => hv n (hV hn))
    apply hh.trans_eq
    dsimp only [W];ring

/-- Small-prime and Buchstab correction rows with the two exact ordering
conditions. The first row factor can in particular be fixed to one. -/
theorem prime_bilinear_ordered {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {P α : ℝ} {q a : ℕ} (T : Finset ℕ) (S : Finset (ℕ×ℕ)) (X : ℕ),
      4096≤P → 0≤α → 0<q → a.Coprime q → (q:ℝ)≤P^(47/21:ℝ) → |(q:ℝ)*α-a|<1/P^(47/21:ℝ) →
      P^(1/3:ℝ)≤height P α a q → (∀ v∈T,P^(1/12:ℝ)≤v ∧ (v:ℝ)≤2*P^(1/3:ℝ)) →
      (∀ t∈S,0<t.1 ∧ 0<t.2 ∧ t.1≤X ∧ t.2≤X) → (∀ v∈T,v≤X) →
      ‖∑ t∈S,∑ v∈T,if t.1≤t.2*v ∧ v≤t.2.minFac then productPhase P α (t.1*t.2) v else 0‖ ≤
        ((Nat.log 2 X+2:ℕ):ℝ)^2*
        (((Nat.log 2 ⌊P⌋₊+1:ℕ):ℝ)*(C*(2*P)^ε*P^(23/24+ε)*(1+Real.log (2*P)))) := by
  obtain ⟨C,hC,h⟩ := prime_bilinear_global hε
  refine ⟨C,hC,?_⟩
  intro P α q a T S X hp hα hq hc hQ he hH hT hS hX
  let l := Nat.log 2 X+1
  let E := ((Nat.log 2 ⌊P⌋₊+1:ℕ):ℝ)*(C*(2*P)^ε*P^(23/24+ε)*(1+Real.log (2*P)))
  have hp₀ : 0<P := by linarith
  have hE : 0≤E := by dsimp only [E];positivity [Real.log_nonneg (by linarith : 1≤2*P)]
  have hx : X<2^l := Nat.lt_pow_succ_log_self (by decide) _
  have hb := h T S hp hα hq hc hQ he hH hT
  have hh := gt_mask hb l (fun t => t.2.minFac) (fun v => v-1)
    (fun t ht => ((Nat.minFac_le (hS t ht).2.1).trans (hS t ht).2.2.2).trans_lt hx)
    (fun v ht => ((Nat.sub_le ..).trans (hX v ht)).trans_lt hx)
  have hh' := lt_mask hh l (fun t => (t.1-1)/t.2) id
    (fun t ht => ((Nat.div_le_self ..).trans ((Nat.sub_le ..).trans (hS t ht).2.2.1)).trans_lt hx)
    (fun v ht => (hX v ht).trans_lt hx)
  have hv := hh' (fun _ => 1) (fun _ => 1) (fun _ _ => by simp) (fun _ _ => by simp)
  simp only [Comparison.box,one_mul,Comparison.restrict,id_eq] at hv
  have hsum : (∑ t∈S,∑ v∈T,if t.1≤t.2*v ∧ v≤t.2.minFac then productPhase P α (t.1*t.2) v else 0) =
      ∑ t∈S,∑ v∈T,if (t.1-1)/t.2<v then if v-1<t.2.minFac then productPhase P α (t.1*t.2) v else 0 else 0 := by
    apply sum_congr rfl
    intro t ht;apply sum_congr rfl
    intro v hT'
    have hs := hS t ht
    have hv' : 0<v := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hp₀ _).trans_le (hT v hT').1)
    have hm : (t.1-1)/t.2<v ↔ t.1≤t.2*v := by rw [Nat.div_lt_iff_lt_mul hs.2.1,Nat.mul_comm v];omega
    have hn : v-1<t.2.minFac ↔ v≤t.2.minFac := by omega
    by_cases h₁ : t.1≤t.2*v <;> by_cases h₂ : v≤t.2.minFac <;> simp [hm,hn,h₁,h₂]
  rw [hsum]
  apply hv.trans
  change (l:ℝ)*(((l+1:ℕ):ℝ)*E)≤((l+1:ℕ):ℝ)^2*E
  rw [←mul_assoc,pow_two]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ l)) (Nat.cast_nonneg _)) hE

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset Bilinear AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical
noncomputable section

private theorem ordered_prime_window {P : ℝ} (hp : 0≤P) {p v : ℕ} (hD : 0<p*v) (j : ℕ) :
    j∈Ioc (⌊P⌋₊/(p*v)) (⌊2*P⌋₊/(p*v)) ↔ P<((p*j:ℕ):ℝ)*v ∧ ((p*j:ℕ):ℝ)*v≤2*P := by
  rw [mem_Ioc,Nat.div_lt_iff_lt_mul hD,Nat.le_div_iff_mul_le hD,
    Nat.floor_lt hp,Nat.le_floor_iff (by linarith)]
  push_cast
  ring_nf

private theorem ordered_rough_slice {P α : ℝ} (hp : 0≤P) {p v : ℕ} (hp' : 0<p) (hv : 0<v)
    (h₁ : p≤v → p*v≤⌊P⌋₊) :
    (∑ j∈Ioc (⌊P⌋₊/(p*v)) (⌊2*P⌋₊/(p*v)),
      if p≤v*j then sift v j (quarticPhaseValue α (p*(v*j))) else 0) =
    ∑ j∈Ioc 1 ⌊2*P⌋₊,if p≤j*v ∧ v≤j.minFac then productPhase P α (p*j) v else 0 := by
  let U := ⌊2*P⌋₊
  let J := Ioc (⌊P⌋₊/(p*v)) (U/(p*v))
  let f (j : ℕ) := if p≤j*v ∧ v≤j.minFac then productPhase P α (p*j) v else 0
  have hD := Nat.mul_pos hp' hv
  have hJ : J⊆Ioc 0 U := by
    intro j hj;obtain ⟨h,h'⟩ := mem_Ioc.mp hj
    exact mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt h,h'.trans (Nat.div_le_self ..)⟩
  have hz (j : ℕ) (hj : j∈Ioc 0 U) (hout : j∉J) : f j=0 := by
    have hfalse := fun h => hout ((ordered_prime_window hp hD j).mpr h)
    dsimp only [f]
    rw [product_phase_eq hp hv,if_neg hfalse]
    split_ifs <;> rfl
  have hunit : f 1=0 := by
    by_cases hh : p≤v
    · apply hz 1 (by
        have hh' := h₁ hh
        have hpU := Nat.floor_le_floor (show P≤2*P by linarith)
        exact mem_Ioc.mpr ⟨by decide,(Nat.succ_le_of_lt hD).trans (hh'.trans hpU)⟩)
      intro hj
      have hh' := (Nat.div_lt_iff_lt_mul hD).mp (mem_Ioc.mp hj).1
      simp at hh'
      exact Nat.not_lt_of_ge (h₁ hh) hh'
    · simp [f,hh]
  have ho : (∑ j∈J,if p≤v*j then sift v j (quarticPhaseValue α (p*(v*j))) else 0)=∑ j∈J,f j := by
    apply sum_congr rfl
    intro j hj
    by_cases hj₁ : j=1
    · subst j;rw [hunit]
      have hh : ¬p≤v := by
        intro h
        have h' := (Nat.div_lt_iff_lt_mul hD).mp (mem_Ioc.mp hj).1
        simp at h'
        exact Nat.not_lt_of_ge (h₁ h) h'
      simp [hh]
    · have hr : rough v j ↔ v≤j.minFac := (rough_iff).trans (or_iff_right hj₁)
      have hph := (ordered_prime_window hp hD j).mp hj
      have he : quarticPhaseValue α (p*(v*j))=e (α*(((p*j:ℕ):ℝ)*v)^4) := by
        unfold quarticPhaseValue;push_cast;ring_nf
      rw [he]
      simp only [f,product_phase_eq hp hv,if_pos hph,sift,hr,Nat.mul_comm v j]
      by_cases h : p≤j*v <;> by_cases h' : v≤j.minFac <;> simp [h,h']
  change _=∑ j∈Ioc 1 U,f j
  apply ho.trans
  apply (sum_subset hJ hz).trans
  symm
  apply sum_subset (Ioc_subset_Ioc_left (by decide : 0≤1))
  intro j hj hout
  have : j=1 := by have hh := mem_Ioc.mp hj;simp only [mem_Ioc] at hout;omega
  rwa [this]

/-- In the two Buchstab sums the small prime is the short column. A singleton
outer row p=1 covers the first sum. The only possible unit inner variable has
zero weight under the displayed endpoint condition. -/
theorem grouped_ordered_rough {P α : ℝ} (hp : 0≤P) (S T : Finset ℕ)
    (hS : ∀ p∈S,0<p) (hT : ∀ v∈T,0<v) (h₁ : ∀ p∈S,∀ v∈T,p≤v → p*v≤⌊P⌋₊) :
    (∑ p∈S,∑ v∈T,∑ j∈Ioc (⌊P⌋₊/(p*v)) (⌊2*P⌋₊/(p*v)),
      if p≤v*j then sift v j (quarticPhaseValue α (p*(v*j))) else 0) =
    ∑ t∈S ×ˢ Ioc 1 ⌊2*P⌋₊,∑ v∈T,if t.1≤t.2*v ∧ v≤t.2.minFac then productPhase P α (t.1*t.2) v else 0 := by
  rw [sum_product]
  apply sum_congr rfl
  intro p hp'
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  exact ordered_rough_slice hp (hS p hp') (hT v hv) (h₁ p hp' v hv)

/-- Both small-prime sums in the four-term identity have uniform cancellation
on the high arcs. The bound includes the final dyadic bin and the prime square
endpoints in both comparators. -/
theorem buchstab_small_prime_bounds {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {P α : ℝ} {q a : ℕ},
      4096≤P → 0≤α → 0<q → a.Coprime q → (q:ℝ)≤P^(47/21:ℝ) → |(q:ℝ)*α-a|<1/P^(47/21:ℝ) →
      P^(1/3:ℝ)≤height P α a q →
      let X := ⌊2*P⌋₊
      let l := buchstabLower P
      let m := buchstabMiddle P
      let t := buchstabTop P
      let E := ((Nat.log 2 X+2:ℕ):ℝ)^2*
        (((Nat.log 2 ⌊P⌋₊+1:ℕ):ℝ)*(C*(2*P)^ε*P^(23/24+ε)*(1+Real.log (2*P))))
      ‖roughSmall ⌊P⌋₊ X l m (quarticPhaseValue α)‖≤E ∧
      ‖roughCorrection ⌊P⌋₊ X l m t (quarticPhaseValue α)‖≤E := by
  obtain ⟨C,hC,h⟩ := prime_bilinear_ordered hε
  refine ⟨C,hC,?_⟩
  intro P α q a hp hα hq hc hQ he hH
  let X := ⌊2*P⌋₊
  let L := ⌊P⌋₊
  let l := buchstabLower P
  let m := buchstabMiddle P
  let t := buchstabTop P
  let T := smallPrimes l m
  let S := largePrimes m t
  let J := Ioc 1 X
  let E := ((Nat.log 2 X+2:ℕ):ℝ)^2*(((Nat.log 2 L+1:ℕ):ℝ)*(C*(2*P)^ε*P^(23/24+ε)*(1+Real.log (2*P))))
  have hp₁ : 1≤P := by linarith
  have hp₀ := zero_lt_one.trans_le hp₁
  have hLX : L≤X := Nat.floor_le_floor (by linarith)
  obtain ⟨_,_,hmt,hL,hTL,_,_⟩ := buchstab_cutoffs hp
  have hv {v : ℕ} (h' : v∈T) : 0<v ∧ l≤v ∧ v ≤ m := by
    have hv' := mem_filter.mp h';have hi := mem_Ico.mp hv'.1
    exact ⟨hv'.2.pos,hi.1,by omega⟩
  have hs {p : ℕ} (h' : p∈S) : 0<p ∧ m < p ∧ p < t := by
    have hp' := mem_filter.mp h';have hi := mem_Ico.mp hp'.1
    exact ⟨hp'.2.pos,hi.1,hi.2⟩
  have hT (v : ℕ) (hv' : v∈T) : P^(1/12:ℝ)≤v ∧ (v:ℝ)≤2*P^(1/3:ℝ) :=
    ⟨(Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num : (1/12:ℝ)≤1/4)).trans
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (hv hv').2.1)),
      (Nat.cast_le.mpr (hv hv').2.2).trans (Nat.floor_le (by positivity))⟩
  have hml : m≤L := by change m+1 ≤ t at hmt;change t≤L+1 at hTL;omega
  have hTX (v : ℕ) (hv' : v∈T) : v≤X := (hv hv').2.2.trans (hml.trans hLX)
  have bound (A : Finset ℕ) (hA : ∀ p∈A,0<p ∧ p≤X) (h₁ : ∀ p∈A,∀ v∈T,p≤v → p*v≤L) :
      ‖∑ p∈A,∑ v∈T,∑ j∈Ioc (L/(p*v)) (X/(p*v)),
        if p≤v*j then sift v j (quarticPhaseValue α (p*(v*j))) else 0‖≤E := by
    have hh := h T (A ×ˢ J) X hp hα hq hc hQ he hH hT (by
      intro b hb
      obtain ⟨ha,hj⟩ := mem_product.mp hb
      have hh := mem_Ioc.mp hj
      exact ⟨(hA _ ha).1,by omega,(hA _ ha).2,hh.2⟩) hTX
    rw [←grouped_ordered_rough hp₀.le A T (fun p hp' => (hA p hp').1) (fun _ ht => (hv ht).1) h₁] at hh
    exact hh
  constructor
  · have hh := bound {1} (by
      intro p hp';have heq := mem_singleton.mp hp';subst p;exact ⟨by decide,hL.trans hLX⟩)
      (by intro p hp' v hv' _;rw [mem_singleton.mp hp',one_mul];exact (hv hv').2.2.trans hml)
    simp only [sum_singleton,one_mul] at hh
    apply le_trans _ hh
    apply le_of_eq;congr 1
    apply sum_congr rfl
    intro v hv'
    apply sum_congr rfl
    intro j hj
    have hj' : 0<j := (Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1
    have hpos : 1≤v*j := Nat.mul_pos (hv hv').1 hj'
    simp only [if_pos hpos]
  · exact bound S (fun p hp' => ⟨(hs hp').1,(Nat.le_of_lt_succ ((hs hp').2.2.trans_le hTL)).trans hLX⟩)
      (fun p hp' v hv' hz => False.elim ((not_lt_of_ge hz) ((hv hv').2.2.trans_lt (hs hp').2.1)))


end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Filter Finset KawadaQuarticMajorArcs
noncomputable section

/-- Both small-prime Buchstab sums in the common far-arc envelope. -/
theorem buchstab_small_prime_envelope {ε : ℝ} (hε : 0<ε) :
    ∃ K : ℝ,0<K ∧ ∀ {P x : ℝ} {a q : ℕ},
      4096≤P → 0≤x → 0<q → a.Coprime q → (q:ℝ)≤P^(47/21:ℝ) → |(q:ℝ)*x-a|<1/P^(47/21:ℝ) →
      P^(1/3:ℝ)≤height P x a q →
      let L := ⌊P⌋₊
      let X := ⌊2*P⌋₊
      let l := buchstabLower P
      let m := buchstabMiddle P
      let t := buchstabTop P
      let w := quarticPhaseValue x
      ‖roughSmall L X l m w‖≤ sieveEnvelope ε K P ∧
      ‖roughCorrection L X l m t w‖≤ sieveEnvelope ε K P := by
  obtain ⟨C,hC,hS⟩ := buchstab_small_prime_bounds hε
  refine ⟨8^6*C,by positivity,?_⟩
  intro P x a q hp hx hq hc hQ he hH
  let L := ⌊P⌋₊
  let X := ⌊2*P⌋₊
  let l := buchstabLower P
  let m := buchstabMiddle P
  let t := buchstabTop P
  let w := quarticPhaseValue x
  let b := ((Nat.log 2 L+1:ℕ):ℝ)
  let z := ((Nat.log 2 X+2:ℕ):ℝ)
  let Z := 1+Real.log (2*P)
  have hp₁ : 1≤P := by linarith
  have hZ : 1≤Z := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hb : b≤8*Z := by
    apply le_trans _ (sieve_binary_count hp₁ (X:=L) ((Nat.floor_le (by linarith)).trans (by linarith)))
    exact (Nat.cast_le (α:=ℝ)).mpr (by omega : Nat.log 2 L+1≤Nat.log 2 L+2)
  have hz : z≤8*Z := sieve_binary_count hp₁ ((Nat.floor_le (by linarith)).trans (by linarith))
  have hcom := sieve_product_le (P:=P) (ε:=ε) (θ:=ε) (x:=b) (y:=1) (z:=z) (k:=2) hp₁ hC.le
    (by linarith) (by decide) (Nat.cast_nonneg _) zero_le_one (Nat.cast_nonneg _) hb (by linarith) hz
  let E := z^2*(b*(C*(2*P)^ε*P^(23/24+ε)*Z))
  have hE : E≤ sieveEnvelope ε (8^6*C) P := by
    convert hcom using 1 <;> dsimp only [E,Z] <;> ring
  obtain ⟨hs,ht⟩ := hS hp hx hq hc hQ he hH
  exact ⟨hs.trans hE,ht.trans hE⟩

end
end KawadaWooley.QuarticKumchev
end

section
noncomputable section
namespace KawadaWooley.QuarticKumchev
open Filter Finset
open scoped Classical

/-- Apply the fixed-primorial estimate twice, at the singleton and at all the
large Buchstab primes. The open upper cutoff on the primes includes the
integer square-root endpoint. -/
theorem far_prime_of_ordered_rows {δ : ℝ} (hδ : 0<δ)
    (hr : ∃ K : ℝ,0<K ∧ ∀ᶠ P : ℝ in atTop,∀ (x : ℝ) (a q : ℕ) (M : Finset ℕ),
      0≤x → 0<q → a.Coprime q → (q:ℝ)≤P^(47/21:ℝ) → |(q:ℝ)*x-a|<1/P^(47/21:ℝ) →
      P^(1/3:ℝ)≤height P x a q → M⊆Icc 1 ⌊Real.sqrt (2*P)⌋₊ →
      ‖analyticRows M (fun p j => p ≤ j) P x‖ ≤ sieveEnvelope (δ/4) K P) :
    farPrimeInput δ := by
  obtain ⟨K,hK,hr⟩ := hr
  obtain ⟨A,hA,hsmall⟩ := buchstab_small_prime_envelope (show 0<δ/4 by positivity)
  let B := 2*K+2*A
  have hB : 0<B := by dsimp [B];positivity
  refine ⟨B*2^(δ/2:ℝ)*3^7,by positivity,?_⟩
  filter_upwards [hr,far_cutoff_scales,sieve_envelope_absorb hδ hB.le] with P hr hscale hbudget x a q hx hq hc hQ he hH
  obtain ⟨hp,_,ht,_⟩ := hscale
  have hsing : ({1}:Finset ℕ)⊆Icc 1 ⌊Real.sqrt (2*P)⌋₊ := singleton_subset_iff.mpr
    (mem_Icc.mpr ⟨le_rfl,by omega⟩)
  have hlarge : largePrimes (buchstabMiddle P) (buchstabTop P)⊆Icc 1 ⌊Real.sqrt (2*P)⌋₊ := by
    intro p h
    obtain ⟨hi,hp'⟩ := mem_filter.mp h
    have hlt := (mem_Ico.mp hi).2
    change p<⌊Real.sqrt (2*P)⌋₊+1 at hlt
    exact mem_Icc.mpr ⟨hp'.pos,by omega⟩
  have h₁ := hr x a q _ hx hq hc hQ he hH hsing
  have h₂ := hr x a q _ hx hq hc hQ he hH hlarge
  obtain ⟨h₃,h₄⟩ := hsmall hp hx hq hc hQ he hH
  rw [quartic_prime_range_dissection hp]
  have hnorm (u v w z : ℂ) : ‖u-v-w+z‖≤‖u‖+‖v‖+‖w‖+‖z‖ :=
    (norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (norm_sub_le u v) le_rfl)) le_rfl)
  apply (hnorm _ _ _ _).trans
  apply le_trans _ hbudget
  have hh : sieveEnvelope (δ/4) B P=2*sieveEnvelope (δ/4) K P+2*sieveEnvelope (δ/4) A P := by
    unfold sieveEnvelope B;ring
  rw [hh]
  linarith only [h₁,h₂,h₃,h₄]
end KawadaWooley.QuarticKumchev
end
end

section
noncomputable section
namespace KawadaWooley.QuarticDavenport
open Finset MeasureTheory QuarticRanges QuarticFirstRepeated
open scoped Classical

/-- The next four actual ranges give exponent 1439/444. The diagonal exponent
is 1432/444. The 7/444 loss is from the second of the three quartic extensions. -/
theorem four_block_mean {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ P : ℝ, 1 ≤ P →
      (∫ x in (0:ℝ)..1, ‖block P x*(block (P^(91/111:ℝ)) x*(block (P^(78/111:ℝ)) x)^2)‖^2) ≤
        C*P^(1439/444+ε) := by
  obtain ⟨C,hC,hstep⟩ := fourth_step (show 0 < ε/2 by positivity)
  obtain ⟨K,hK,htr⟩ := terminal_diagonal_mean (show 0 < ε/2 by positivity)
  refine ⟨C*K,by positivity,?_⟩
  intro P hP
  have hp : 0 < P := by linarith
  let Y := P^(91/111:ℝ)
  let Z := P^(78/111:ℝ)
  let A := tripleSupport Y Z
  let V := quarticSupport P Y Z
  let M := (tripleTuples Y Z).card
  have hY : 1 ≤ Y := Real.one_le_rpow hP (by norm_num)
  have hZ : 1 ≤ Z := Real.one_le_rpow hP (by norm_num)
  have hZY : Z ≤ Y := Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
  have hcap : (M:ℝ) ≤ 8*P^(247/111:ℝ) := by
    dsimp only [M,tripleTuples]
    simp only [card_product,Nat.cast_mul]
    calc
      _ ≤ (2*Y)*((2*Z)*(2*Z)) := by
        apply mul_le_mul (dyadic_card_bounds hY).2 _ (by positivity) (by positivity)
        exact mul_le_mul (dyadic_card_bounds hZ).2 (dyadic_card_bounds hZ).2 (by positivity) (by positivity)
      _ = _ := by
        have he : P^(247/111:ℝ)=Y*(Z*Z) := by
          dsimp [Y,Z];rw [←Real.rpow_add hp,←Real.rpow_add hp];norm_num
        rw [he];ring
  have hM : (M:ℝ) ≤ 8*P^3 := by
    apply hcap.trans
    rw [←Real.rpow_natCast P 3]
    gcongr;norm_num
  have hA : (A.card:ℝ) ≤ 8*P^(247/111:ℝ) := by
    apply le_trans _ hcap
    exact_mod_cast card_image_le (s := tripleTuples Y Z) (f := tripleValue)
  have hspan : ∀ a ∈ A, (a:ℝ) ≤ 48*P^(364/111:ℝ) := by
    intro a ha
    obtain ⟨p,hp',rfl⟩ := mem_image.mp ha
    obtain ⟨hx,hz⟩ := mem_product.mp hp'
    obtain ⟨hz₁,hz₂⟩ := mem_product.mp hz
    have hbound {Q : ℝ} (hQ : 1 ≤ Q) {n : ℕ} (hn : n ∈ dyadic Q) : (n:ℝ) ≤ 2*Q :=
      (Nat.le_floor_iff (by linarith : 0 ≤ 2*Q)).mp (mem_Ioc.mp hn).2
    have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ (p.1:ℝ)) (hbound hY hx) 4
    have hz' : 2*Z ≤ 2*Y := by gcongr
    have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ (p.2.1:ℝ)) ((hbound hZ hz₁).trans hz') 4
    have h₃ := pow_le_pow_left₀ (by positivity : 0 ≤ (p.2.2:ℝ)) ((hbound hZ hz₂).trans hz') 4
    have he : Y^4 = P^(364/111:ℝ) := by
      dsimp [Y];rw [←Real.rpow_natCast,←Real.rpow_mul hp.le];norm_num
    unfold tripleValue
    push_cast
    rw [←he]
    nlinarith
  have hw (a : ℕ) (ha : a ∈ A) : 1 ≤ tripleWeight Y Z a ∧ tripleWeight Y Z a ≤ M := by
    obtain ⟨p,hp',he⟩ := mem_image.mp ha
    refine ⟨card_pos.mpr ⟨p,mem_filter.mpr ⟨hp',he⟩⟩,card_filter_le ..⟩
  have hv (p : ℕ × ℕ) (hp' : p ∈ dyadic P ×ˢ A) : total p ∈ V := mem_image_of_mem _ hp'
  have hs := hstep P hP A V _ M hv hw hM hA hspan
  have he : Y^(6/7:ℝ)=Z := by
    dsimp [Y,Z];rw [←Real.rpow_mul hp.le];norm_num
  have hm := htr Y hY
  rw [he,triple_moment_weights] at hm
  rw [quartic_moment_weights]
  apply hs.trans
  calc
    _ ≤ C*P^(1+7/444+ε/2)*(K*Y^(19/7+ε/2)) := by gcongr
    _ ≤ (C*K)*P^(1439/444+ε) := by
      dsimp [Y]
      rw [←Real.rpow_mul hp.le,mul_mul_mul_comm,←Real.rpow_add hp]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hP
      linarith

theorem fourth_range_mean {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0<C ∧ ∀ P : ℝ, 1 ≤ P →
      (∫ x in (0:ℝ)..1, ‖fj P 2 x*(fj P 3 x*(fj P 4 x)^2)‖^2) ≤
        C*(size P 2)^(1439/444+ε) := by
  obtain ⟨C,hC,hm⟩ := four_block_mean hε
  refine ⟨C,hC,?_⟩
  intro P hp
  have h₂ : (size P 2)^(91/111:ℝ) = size P 3 := by
    unfold size;rw [←Real.rpow_mul (zero_le_one.trans hp)];congr 1
  have h₃ : (size P 2)^(78/111:ℝ) = size P 4 := by
    unfold size;rw [←Real.rpow_mul (zero_le_one.trans hp)];congr 1
  have h := hm _ (size_ge_one hp 2)
  rw [h₂,h₃] at h
  exact h

end KawadaWooley.QuarticDavenport
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Filter Finset MeasureTheory QuarticDifference QuarticRanges QuarticPrimeMinor QuarticFirstRepeated
open scoped Classical

/-- The four-block Davenport estimate and the central bands give the five-block mean
at exponent 1 + (13/16)(1439/444), with an arbitrarily small extra power. -/
theorem five_of_central (hb : CentralBands stageOneTail stageOneExponent) {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ P : ℝ in atTop,
      (∫ x in (0:ℝ)..1,‖quarticSum P x*outerTail (stageOneTail P) x‖^2)≤C*P^(stageOneExponent+ε) := by
  apply outer_step_bands (by decide) stageOneTail ((13/16)*(1439/444))
    ((eventually_ge_atTop (1:ℝ)).mono fun _ hp => stageOne_scale hp) _ hb hε
  intro η hη
  obtain ⟨C,hC,hm⟩ := QuarticDavenport.four_block_mean hη
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with P hp
  have hp0 := zero_le_one.trans hp
  simp_rw [one_polynomial hp0]
  apply (hm _ (Real.one_le_rpow hp (by norm_num))).trans
  rw [←Real.rpow_mul hp0]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.rpow_le_rpow_of_exponent_le hp;linarith

/-- A second genuine extension transfers the same error to the six-block product. -/
theorem six_of_central (h₁ : CentralBands stageOneTail stageOneExponent)
    (h₀ : CentralBands stageZeroTail stageZeroExponent) {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ P : ℝ in atTop,
      (∫ x in (0:ℝ)..1,‖F P x‖^2)≤C*P^(stageZeroExponent+ε) := by
  have htail (η : ℝ) (hη : 0<η) : ∃ C : ℝ,0<C ∧ ∀ᶠ P : ℝ in atTop,
      (∫ x in (0:ℝ)..1,‖outerTail (stageZeroTail P) x‖^2)≤C*P^((13/16)*stageOneExponent+η) := by
    obtain ⟨C,hC,hm⟩ := five_of_central h₁ hη
    have ht : Tendsto (fun P : ℝ => P^(13/16:ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    refine ⟨C,hC,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually hm] with P hp hm
    have hp0 := zero_le_one.trans hp
    simp_rw [zero_polynomial hp0]
    apply hm.trans
    rw [←Real.rpow_mul hp0]
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.rpow_le_rpow_of_exponent_le hp;linarith
  obtain ⟨C,hC,hm⟩ := outer_step_bands (by decide) stageZeroTail ((13/16)*stageOneExponent)
    ((eventually_ge_atTop (1:ℝ)).mono fun _ hp => stageZero_scale hp) htail h₀ hε
  exact ⟨C,hC,hm.mono fun P h => by simpa only [six_polynomial,stageZeroExponent] using h⟩

/-- The resulting excess above the true dyadic mass is exactly 1183/113664
before adding the arbitrarily small slack. -/
theorem six_mass_of_central (h₁ : CentralBands stageOneTail stageOneExponent)
    (h₀ : CentralBands stageZeroTail stageZeroExponent) {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ P : ℝ in atTop,
      (∫ x in (0:ℝ)..1,‖F P x‖^2)≤C*P^(1183/113664+ε)*mass P := by
  obtain ⟨C,hC,hm⟩ := six_of_central h₁ h₀ hε
  refine ⟨64*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hm] with P hp h
  have hp0 := zero_lt_one.trans_le hp
  apply h.trans
  rw [show stageZeroExponent+ε=(1183/113664+ε)+56003/14208 by dsimp [stageZeroExponent,stageOneExponent];ring,Real.rpow_add hp0]
  have hh := mul_le_mul_of_nonneg_left (mass_bounds hp).1 (show 0≤C*P^(1183/113664+ε) by positivity)
  linarith only [hh]

/-- A concrete bridge from the two central dyadic estimates and the prime
pointwise estimate to the fourteen-prime assertion in the frozen theorem. -/
theorem quartic_of_central_and_prime (h₁ : CentralBands stageOneTail stageOneExponent)
    (h₀ : CentralBands stageZeroTail stageZeroExponent)
    (hp : ∀ δ : ℝ,0<δ → QuarticKumchev.neededInput δ) :
    ∃ N₄ : ℕ,240≤N₄ ∧ ∀ N : ℕ,N₄≤N → N % 240=14 →
      ∃ p : Fin 14→ℕ,(∀ i,p i∈Icc 7 N ∧ (p i).Prime) ∧ (∑ i,p i^4)=N := by
  obtain ⟨C,hC,hm⟩ := six_mass_of_central h₁ h₀ (by norm_num : (0:ℝ)<1/1000)
  exact QuarticKumchev.quartic_of_needed_and_mean (by norm_num : (1183/113664:ℝ)+1/1000<37271/1776000) hC.le hp hm

end KawadaWooley.QuarticOuterArcs
end
end

section
namespace KawadaWooley.QuarticOuterArcs

private theorem sum_powers {P : ℝ} (hP : 1≤P) (u v : ℝ) :
    P^u+P^v≤2*P^(max u v) := by
  linarith only [Real.rpow_le_rpow_of_exponent_le hP (le_max_left u v),
    Real.rpow_le_rpow_of_exponent_le hP (le_max_right u v)]

/-- After dividing by the target diagonal, the one-block sample has bounded
cost when each possible local term can absorb the supplied tail loss l. -/
theorem one_sample_powers {P l z y c : ℝ} (hP : 1≤P)
    (hmain : 4*z-3+y-3*c/4+l≤0) (herr : 4*z-3-y+3*c/2+l≤0) :
    P^(4*z-3-y+l-c/4)*(P^(y-c/4)+P^(7*c/8))^2≤4 := by
  have hp := zero_lt_one.trans_le hP
  let m := max (y-c/4) (7*c/8)
  have hm : 4*z-3-y+l-c/4+m*2≤0 := by dsimp [m];rcases max_cases (y-c/4) (7*c/8) with h|h <;> rw [h.1] <;> linarith
  have hs := pow_le_pow_left₀ (by positivity) (sum_powers hP (y-c/4) (7*c/8)) 2
  calc
    _ ≤ P^(4*z-3-y+l-c/4)*(2*P^m)^2 := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 4*P^(4*z-3-y+l-c/4+m*2) := by rw [Real.rpow_add hp (4*z-3-y+l-c/4) (m*2),Real.rpow_mul hp.le m 2];norm_num;ring
    _ ≤ 4 := by linarith only [Real.rpow_le_one_of_one_le_of_nonpos hP hm]

/-- The normalized two-block sample has four possible terms. This bound
retains the cost of the remaining true three-block mean. -/
theorem two_sample_powers {P l w y z c : ℝ} (hP : 1≤P)
    (hmm : 4*w-3+y+z-5*c/4+l≤0) (hme : 4*w-3+y-z+c+l≤0)
    (hem : 4*w-3-y+z+c+l≤0) (hee : 4*w-3-y-z+13*c/4+l≤0) :
    P^(4*w-3-y-z+l-c/4)*((P^(y-c/4)+P^(7*c/8))*(P^(z-c/4)+P^(7*c/8)))^2≤16 := by
  have hp := zero_lt_one.trans_le hP
  let a := max (y-c/4) (7*c/8)
  let b := max (z-c/4) (7*c/8)
  let v := 4*w-3-y-z+l-c/4
  have hab : v+(a+b)*2≤0 := by
    dsimp [v,a,b]
    rcases max_cases (y-c/4) (7*c/8) with h|h <;> rw [h.1] <;>
      rcases max_cases (z-c/4) (7*c/8) with h'|h' <;> rw [h'.1] <;> linarith
  have hs := mul_le_mul (sum_powers hP (y-c/4) (7*c/8)) (sum_powers hP (z-c/4) (7*c/8)) (by positivity) (by positivity)
  calc
    _ ≤ P^v*((2*P^a)*(2*P^b))^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2) (by positivity)
    _ = 16*P^(v+(a+b)*2) := by
      rw [Real.rpow_add hp v ((a+b)*2),Real.rpow_mul hp.le (a+b) 2,Real.rpow_add hp a b]
      norm_num
      ring
    _ ≤ 16 := by linarith only [Real.rpow_le_one_of_one_le_of_nonpos hP hab]

theorem overlap_with_four_block_loss {c : ℝ} (h₁ : 31/50≤c) (h₂ : c≤3/4) :
    let y := (13/16:ℝ)
    let z := (169/256:ℝ)
    let l := z*(7/444)
    4*z-3+y-3*c/4+l≤ -(1/1000:ℝ) ∧ 4*z-3-y+3*c/2+l≤ -(1/1000:ℝ) := by
  dsimp only
  constructor <;> linarith
end KawadaWooley.QuarticOuterArcs
end

section
namespace KawadaWooley.QuarticOuterArcs

theorem one_sample_diagonal {P z y c m l : ℝ} (hp : 1≤P)
    (hmain : 4*z-3+y-3*c/4+l≤0) (herr : 4*z-3-y+3*c/2+l≤0) :
    P^(-c/4)*(P^(y-c/4)+P^(7*c/8))^2*P^(4*z)*P^(m+l)≤16*P^((1+y+m)+2) := by
  let A := (P^(y-c/4)+P^(7*c/8))^2
  have hp0 := zero_lt_one.trans_le hp
  have h := one_sample_powers hp hmain herr
  have he : -c/4+4*z+(m+l)=((1+y+m)+2)+(4*z-3-y+l-c/4) := by ring
  calc
    _ = P^(-c/4+4*z+(m+l))*A := by
      rw [Real.rpow_add hp0 (-c/4+4*z) (m+l),Real.rpow_add hp0 (-c/4) (4*z)]
      dsimp [A];ring
    _ = P^((1+y+m)+2)*(P^(4*z-3-y+l-c/4)*A) := by rw [he,Real.rpow_add hp0 ((1+y+m)+2)];ring
    _ ≤ P^((1+y+m)+2)*4 := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by linarith only [Real.rpow_nonneg hp0.le ((1+y+m)+2)]

theorem two_sample_diagonal {P w y z c m l : ℝ} (hp : 1≤P)
    (hmm : 4*w-3+y+z-5*c/4+l≤0) (hme : 4*w-3+y-z+c+l≤0)
    (hem : 4*w-3-y+z+c+l≤0) (hee : 4*w-3-y-z+13*c/4+l≤0) :
    P^(-c/4)*((P^(y-c/4)+P^(7*c/8))*(P^(z-c/4)+P^(7*c/8)))^2*P^(4*w)*P^(m+l)≤
      16*P^((1+y+z+m)+2) := by
  let A := ((P^(y-c/4)+P^(7*c/8))*(P^(z-c/4)+P^(7*c/8)))^2
  have hp0 := zero_lt_one.trans_le hp
  have h := two_sample_powers hp hmm hme hem hee
  have he : -c/4+4*w+(m+l)=((1+y+z+m)+2)+(4*w-3-y-z+l-c/4) := by ring
  calc
    _ = P^(-c/4+4*w+(m+l))*A := by
      rw [Real.rpow_add hp0 (-c/4+4*w) (m+l),Real.rpow_add hp0 (-c/4) (4*w)]
      dsimp [A];ring
    _ = P^((1+y+z+m)+2)*(P^(4*w-3-y-z+l-c/4)*A) := by rw [he,Real.rpow_add hp0 ((1+y+z+m)+2)];ring
    _ ≤ P^((1+y+z+m)+2)*16 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := mul_comm ..
end KawadaWooley.QuarticOuterArcs
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Finset MeasureTheory QuarticFirstRepeated QuarticDavenport

/-- The actual terminal tuple when the first one or two factors are removed
from either outer stage. Its mean is diagonal uniformly in the scaling power. -/
def sampledTriple (P w : ℝ) : Fin 3→ℝ := ![P^w,P^(w*(6/7:ℝ)),P^(w*(6/7:ℝ))]

def sampledFour (P z : ℝ) : Fin 4→ℝ := ![P^z,P^(z*(91/111:ℝ)),P^(z*(78/111:ℝ)),P^(z*(78/111:ℝ))]

theorem sampledTriple_polynomial (P w x : ℝ) :
    (∏ i,block (sampledTriple P w i) x) =
      block (P^w) x*(block (P^(w*(6/7:ℝ))) x)^2 := by
  simp [sampledTriple,Fin.prod_univ_succ,sq,mul_assoc]

theorem sampledFour_polynomial (P z x : ℝ) :
    (∏ i,block (sampledFour P z i) x) =
      block (P^z) x*(block (P^(z*(91/111:ℝ))) x*(block (P^(z*(78/111:ℝ))) x)^2) := by
  simp [sampledFour,Fin.prod_univ_succ,sq,mul_assoc]

theorem sampledTriple_le {P w : ℝ} (hp : 1≤P) (hw : 0≤w) (i : Fin 3) : sampledTriple P w i≤P^w := by
  fin_cases i <;> dsimp [sampledTriple] <;> apply Real.rpow_le_rpow_of_exponent_le hp <;> linarith

theorem sampledFour_le {P z : ℝ} (hp : 1≤P) (hz : 0≤z) (i : Fin 4) : sampledFour P z i≤P^z := by
  fin_cases i <;> dsimp [sampledFour] <;> apply Real.rpow_le_rpow_of_exponent_le hp <;> linarith

theorem sample_tail_means {η : ℝ} (hη : 0<η) :
    ∃ A B : ℝ,0<A ∧ 0<B ∧ ∀ P z : ℝ,1≤P → 0≤z → z≤1 →
      (∫ x in (0:ℝ)..1,‖∏ i,block (sampledTriple P z i) x‖^2) ≤ A*P^(z*(19/7)+η) ∧
      (∫ x in (0:ℝ)..1,‖∏ i,block (sampledFour P z i) x‖^2) ≤ B*P^(z*(1439/444)+η) := by
  obtain ⟨A,hA,ha⟩ := terminal_diagonal_mean hη
  obtain ⟨B,hB,hb⟩ := four_block_mean hη
  refine ⟨A,B,hA,hB,?_⟩
  intro P z hp hz hz'
  have hp0 := zero_lt_one.trans_le hp
  have hZ := Real.one_le_rpow hp hz
  have h₁ := ha _ hZ
  have h₂ := hb _ hZ
  simp_rw [←Real.rpow_mul hp0.le] at h₁ h₂
  have he (t : ℝ) : P^(z*(t+η))≤P^(z*t+η) := by
    apply Real.rpow_le_rpow_of_exponent_le hp
    nlinarith only [mul_le_mul_of_nonneg_right hz' hη.le]
  constructor
  · simp_rw [sampledTriple_polynomial]
    exact h₁.trans (mul_le_mul_of_nonneg_left (he _) hA.le)
  · simp_rw [sampledFour_polynomial]
    exact h₂.trans (mul_le_mul_of_nonneg_left (he _) hB.le)
end KawadaWooley.QuarticOuterArcs
end
end

section
namespace KawadaWooley.QuarticOuterArcs

/-- Exact diagonal exponents of the two outer means. -/
noncomputable def centralOnePower : ℝ := 1+13/16+(1183/1776)*(19/7)
noncomputable def centralZeroPower : ℝ := 1+13/16+(169/256)*(1432/444)

theorem two_block_budget {P c : ℝ} (hp : 1≤P) (h₁ : 53/100≤c) (h₂ : c≤63/100) :
    let y := (13/16:ℝ)
    let z := (169/256:ℝ)
    let w := z*(91/111)
    2*c≤4*w ∧ P^(-c/4)*((P^(y-c/4)+P^(7*c/8))*(P^(z-c/4)+P^(7*c/8)))^2*P^(4*w)*P^(w*(19/7)) ≤
      16*P^(centralZeroPower+2) := by
  intro y z w
  have h := two_sample_diagonal (y:=y) (z:=z) (w:=w) (c:=c) (m:=w*(19/7)) (l:=0) hp
  have hh := h (by dsimp [y,z,w];linarith) (by dsimp [y,z,w];linarith)
    (by dsimp [y,z,w];linarith) (by dsimp [y,z,w];linarith)
  constructor
  · dsimp [w,z]; linarith
  · simpa only [add_zero,show 1+y+z+w*(19/7)=centralZeroPower by norm_num [w,y,z,centralZeroPower]] using hh

theorem first_one_block_budget {P c : ℝ} (hp : 1≤P) (h₁ : 31/50≤c) (h₂ : c≤3/4) :
    let y := (13/16:ℝ)
    let z := (169/256:ℝ)
    2*c≤4*z ∧ P^(-c/4)*(P^(y-c/4)+P^(7*c/8))^2*P^(4*z)*P^(z*(1439/444)) ≤
      16*P^(centralZeroPower+2) := by
  intro y z
  have h := one_sample_diagonal (y:=y) (z:=z) (c:=c) (m:=z*(1432/444)) (l:=z*(7/444)) hp
  have hh := h (by dsimp [y,z];linarith) (by dsimp [y,z];linarith)
  constructor
  · dsimp [z];linarith
  · simpa only [show z*(1432/444)+z*(7/444)=z*(1439/444) by ring,
      show 1+y+z*(1432/444)=centralZeroPower by norm_num [y,z,centralZeroPower]] using hh

theorem second_one_block_budget {P c : ℝ} (hp : 1≤P) (h₁ : 16/25≤c) (h₂ : c≤3/4) :
    let y := (13/16:ℝ)
    let z := (1183/1776:ℝ)
    2*c≤4*z ∧ P^(-c/4)*(P^(y-c/4)+P^(7*c/8))^2*P^(4*z)*P^(z*(19/7)) ≤
      16*P^(centralOnePower+2) := by
  intro y z
  have h := one_sample_diagonal (y:=y) (z:=z) (c:=c) (m:=z*(19/7)) (l:=0) hp
  have hh := h (by dsimp [y,z];linarith) (by dsimp [y,z];linarith)
  constructor
  · dsimp [z];linarith
  · simpa only [add_zero,show 1+y+z*(19/7)=centralOnePower by norm_num [y,z,centralOnePower]] using hh
end KawadaWooley.QuarticOuterArcs
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Finset Filter MeasureTheory QuarticDifference QuarticFirstRepeated
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical

private def zeroPair (i : ℕ) : ℝ := if i=0 then 13/16 else 169/256

private theorem zero_two_sample (P x : ℝ) :
    outerTail (stageZeroTail P) x=(∏ i∈({0,1}:Finset ℕ),block (P^(zeroPair i)) x)*
      ∏ i,block (sampledTriple P ((169/256)*(91/111)) i) x := by
  rw [stage_zero_shape,sampledTriple_polynomial]
  norm_num [zeroPair,prod_insert,mul_assoc]

private theorem zero_one_sample (P x : ℝ) :
    outerTail (stageZeroTail P) x=(∏ _i∈({0}:Finset ℕ),block (P^(13/16:ℝ)) x)*
      ∏ i,block (sampledFour P (169/256) i) x := by
  rw [stage_zero_shape,sampledFour_polynomial]
  simp [mul_assoc]

/-- On every clipped upper-middle dyadic bin at the first outer stage, the
two-block large-sieve window and its overlapping one-block window yield the
sharp central budget even though the remaining four-block mean loses 7/444. -/
theorem zero_upper_sample_masses {ε : ℝ} (hε : 0<ε) :
    ∃ A B : ℝ,0<A ∧ 0<B ∧ ∀ᶠ P : ℝ in atTop,∀ (R : ℕ) (c : ℝ) (S : Finset ℕ),
      0<R → (R:ℝ)=P^c → 53/100≤c → c≤3/4 → S⊆majorArcDenoms (P^(3/4:ℝ)) →
      (∀ q∈S,R≤q ∧ q≤2*R) →
      (∑ q∈S,arcMass (stageZeroTail P) P (A*outerShifts 5 P*P^(3/4+ε)) q)≤
        B*P^(stageZeroExponent+ε) := by
  obtain ⟨η,C,K,hη,_,hC,hK,hs⟩ := sampled_arc_mass hε
  obtain ⟨A,B,hA,hB,hm⟩ := sample_tail_means hη
  let U := K*(16*Real.pi*(3:ℝ)+Real.pi+4)*A
  let V := K*(16*Real.pi*(4:ℝ)+Real.pi+4)*B
  have hU : 0<U := by dsimp [U];positivity
  have hV : 0<V := by dsimp [V];positivity
  refine ⟨C,max U V,hC,hU.trans_le (le_max_left ..),?_⟩
  filter_upwards [hs 5 (by decide),eventually_ge_atTop (1:ℝ)] with P hs hp
  intro R c S hR hRc hc hc' hS hwin
  let z := (169/256:ℝ)
  let w := z*(91/111)
  have hz : 0≤z := by norm_num [z]
  have hw : 0≤w := by norm_num [w,z]
  have hRU : (R:ℝ)≤P^(3/4:ℝ) := by rw [hRc];exact Real.rpow_le_rpow_of_exponent_le hp hc'
  have htar : P^(centralZeroPower+ε)≤P^(stageZeroExponent+ε) := by
    have he : centralZeroPower ≤ stageZeroExponent := by norm_num [centralZeroPower,stageZeroExponent,stageOneExponent]
    exact Real.rpow_le_rpow_of_exponent_le hp (by linarith only [he])
  by_cases hcut : c≤63/100
  · obtain ⟨hfreq,hbud⟩ := two_block_budget hp hc hcut
    have hb := hs R 3 S {0,1} c w (w*(19/7)) centralZeroPower A zeroPair (sampledTriple P w) (stageZeroTail P)
      hR hRc hRU hS hwin (by decide) (by intro i _;dsimp [zeroPair];split <;> norm_num)
      hw hfreq (sampledTriple_le hp hw) hA.le (zero_two_sample P)
      (hm P w hp hw (by norm_num [w,z])).1
      (by simpa only [zeroPair,Finset.prod_insert (by decide : 0∉({1}:Finset ℕ)),Finset.prod_singleton,
          ite_true,ite_false,Nat.one_ne_zero] using hbud)
    apply hb.trans
    change U*P^(centralZeroPower+ε)≤_
    exact mul_le_mul (le_max_left ..) htar (by positivity) (hU.le.trans (le_max_left ..))
  · obtain ⟨hfreq,hbud⟩ := first_one_block_budget hp (by linarith : 31/50≤c) hc'
    have hb := hs R 4 S {0} c z (z*(1439/444)) centralZeroPower B (fun _ => 13/16) (sampledFour P z) (stageZeroTail P)
      hR hRc hRU hS hwin (by decide) (fun _ _ => le_rfl) hz hfreq (sampledFour_le hp hz) hB.le
      (zero_one_sample P) (hm P z hp hz (by norm_num [z])).2 (by simpa only [prod_singleton] using hbud)
    apply hb.trans
    change V*P^(centralZeroPower+ε)≤_
    exact mul_le_mul (le_max_right ..) htar (by positivity) (hV.le.trans (le_max_right ..))

end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Filter Finset MeasureTheory
open AnalyticNumberTheory.AdditiveNumberTheory

/-- Join overlapping lower and upper estimates at a common threshold in each
integer dyadic interval. -/
theorem join_central_bands {r : ℕ} (T : ℝ→Fin r→ℝ) (b a : ℝ)
    (lo : ∀ ε : ℝ,0<ε → ∃ A B : ℝ,0<A ∧ 0<B ∧ ∀ᶠ P : ℝ in atTop,
      ∀ c : ℝ,0≤c → ∀ S⊆majorArcDenoms (P^(3/4:ℝ)),
        (∀ q∈S,P^c≤q ∧ (q:ℝ)≤2*P^c) → c≤a →
        (∑ q∈S,arcMass (T P) P (A*outerShifts r P*P^(3/4+ε)) q)≤B*P^(b+ε))
    (hi : ∀ ε : ℝ,0<ε → ∃ A B : ℝ,0<A ∧ 0<B ∧ ∀ᶠ P : ℝ in atTop,
      ∀ (R : ℕ) (c : ℝ) (S : Finset ℕ),0<R → (R:ℝ)=P^c → a≤c → c≤3/4 →
        S⊆majorArcDenoms (P^(3/4:ℝ)) → (∀ q∈S,R≤q ∧ q≤2*R) →
        (∑ q∈S,arcMass (T P) P (A*outerShifts r P*P^(3/4+ε)) q)≤B*P^(b+ε)) :
    CentralBands T b := by
  intro ε hε
  obtain ⟨A,B,hA,hB,hl⟩ := lo ε hε
  obtain ⟨C,D,hC,hD,hu⟩ := hi ε hε
  refine ⟨max A C,max B D,hA.le.trans (le_max_left ..),hB.trans_le (le_max_left ..),?_⟩
  filter_upwards [hl,hu,eventually_gt_atTop (1:ℝ)] with P hl hu hp
  intro S hS R hR hRU hwin
  let c := Real.logb P R
  have hR0 : 0<(R:ℝ) := Nat.cast_pos.mpr hR
  have hc : P^c=R := Real.rpow_logb (zero_lt_one.trans hp) hp.ne' hR0
  have hc₀ : 0≤c := Real.logb_nonneg hp (by exact_mod_cast hR)
  have hc₁ : c≤3/4 := (Real.logb_le_iff_le_rpow hp hR0).mpr hRU
  have weaken (U V : ℝ) (hU : U ≤ max A C) (hV : V ≤ max B D)
      (hb : (∑ q∈S,arcMass (T P) P (U*outerShifts r P*P^(3/4+ε)) q)≤V*P^(b+ε)) :
      (∑ q∈S,arcMass (T P) P (max A C*outerShifts r P*P^(3/4+ε)) q) ≤ max B D*P^(b+ε) := by
    have hP := zero_lt_one.trans hp
    apply le_trans _ (hb.trans (mul_le_mul_of_nonneg_right hV (by positivity)))
    apply sum_le_sum
    intro q _
    apply arcMass_antitone (T P) hP.le q
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hU (Nat.cast_nonneg _)) (by positivity)
  by_cases h : c≤a
  · exact weaken A B (le_max_left ..) (le_max_left ..)
      (hl c hc₀ S hS (by simpa only [hc] using hwin) h)
  · exact weaken C D (le_max_right ..) (le_max_right ..)
      (hu R c S hR hc.symm (le_of_not_ge h) hc₁ hS (fun q hq => by
        have hh := hwin q hq
        exact ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩))
end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Finset Filter MeasureTheory QuarticDifference QuarticFirstRepeated
open AnalyticNumberTheory.AdditiveNumberTheory

private theorem one_sample_shape (P x : ℝ) :
    outerTail (stageOneTail P) x=(∏ _i∈({0}:Finset ℕ),block (P^(13/16:ℝ)) x)*
      ∏ i,block (sampledTriple P (1183/1776) i) x := by
  rw [stage_one_shape,sampledTriple_polynomial]
  norm_num [mul_assoc]

/-- The translated large sieve controls every dyadic denominator band in the
upper part of the five-block quartic recurrence. -/
theorem one_upper_sample_masses {ε : ℝ} (hε : 0<ε) :
    ∃ A B : ℝ,0<A ∧ 0<B ∧ ∀ᶠ P : ℝ in atTop,∀ (R : ℕ) (c : ℝ) (S : Finset ℕ),
      0<R → (R:ℝ)=P^c → 16/25≤c → c≤3/4 → S⊆majorArcDenoms (P^(3/4:ℝ)) →
      (∀ q∈S,R≤q ∧ q≤2*R) →
      (∑ q∈S,arcMass (stageOneTail P) P (A*outerShifts 4 P*P^(3/4+ε)) q)≤
        B*P^(stageOneExponent+ε) := by
  obtain ⟨η,C,K,hη,_,hC,hK,hs⟩ := sampled_arc_mass hε
  obtain ⟨A,_,hA,_,hm⟩ := sample_tail_means hη
  let z := (1183/1776:ℝ)
  let V := K*(16*Real.pi*(3:ℝ)+Real.pi+4)*A
  have hV : 0<V := by dsimp [V];positivity
  refine ⟨C,V,hC,hV,?_⟩
  filter_upwards [hs 4 (by decide),eventually_ge_atTop (1:ℝ)] with P hs hp
  intro R c S hR hRc hc hc' hS hwin
  obtain ⟨hfreq,hbud⟩ := second_one_block_budget hp hc hc'
  have hz : 0≤z := by norm_num [z]
  have hRU : (R:ℝ)≤P^(3/4:ℝ) := by rw [hRc];exact Real.rpow_le_rpow_of_exponent_le hp hc'
  apply (hs R 3 S {0} c z (z*(19/7)) centralOnePower A (fun _ => 13/16)
    (sampledTriple P z) (stageOneTail P) hR hRc hRU hS hwin (by decide) (fun _ _ => le_rfl)
    hz hfreq (sampledTriple_le hp hz) hA.le (one_sample_shape P)
    (hm P z hp hz (by norm_num [z])).1 (by simpa only [prod_singleton] using hbud)).trans
  apply mul_le_mul_of_nonneg_left _ hV.le
  exact Real.rpow_le_rpow_of_exponent_le hp (add_le_add
    (by norm_num [centralOnePower,stageOneExponent] : centralOnePower ≤ stageOneExponent) (le_refl ε))
end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Filter Finset MeasureTheory QuarticPrimeMinor QuarticRanges

/-- The lower, transition and sampled upper bands cover the entire range of
denominators in both recurrences. -/
theorem quartic_outer_bands :
    CentralBands stageOneTail stageOneExponent ∧ CentralBands stageZeroTail stageZeroExponent := by
  constructor
  · apply join_central_bands stageOneTail stageOneExponent (16/25) _ (fun _ => one_upper_sample_masses)
    intro ε hε
    obtain ⟨A,B,hA,hB,h⟩ := lower_and_transition_masses hε
    refine ⟨A,B,hA,hB,h.mono ?_⟩
    intro P h c hc S hS hw
    exact (h c hc S hS hw).2
  · apply join_central_bands stageZeroTail stageZeroExponent (53/100) _ (fun _ => zero_upper_sample_masses)
    intro ε hε
    obtain ⟨A,B,hA,hB,h⟩ := lower_and_transition_masses hε
    refine ⟨A,B,hA,hB,h.mono ?_⟩
    intro P h c hc S hS hw
    exact (h c hc S hS hw).1

/-- Six actual quartic blocks at the frozen scales have a mean bounded by
their diagonal mass times an excess power 1183/113664 plus arbitrary epsilon. -/
theorem quartic_six_block_mean {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ P : ℝ in atTop,
      (∫ x in (0:ℝ)..1,‖F P x‖^2)≤C*P^(1183/113664+ε)*mass P :=
  six_mass_of_central quartic_outer_bands.1 quartic_outer_bands.2 hε

/-- With the integer mean established, the prime minor-arc bound is the
remaining hypothesis for this fourteen-prime representation theorem. -/
theorem quartic_of_prime (hp : ∀ δ : ℝ,0<δ → QuarticKumchev.neededInput δ) :
    ∃ N₄ : ℕ,240≤N₄ ∧ ∀ N : ℕ,N₄≤N → N % 240=14 →
      ∃ p : Fin 14→ℕ,(∀ i,p i∈Icc 7 N ∧ (p i).Prime) ∧ (∑ i,p i^4)=N :=
  quartic_of_central_and_prime quartic_outer_bands.1 quartic_outer_bands.2 hp
end KawadaWooley.QuarticOuterArcs
end
end

section
namespace KawadaWooley.QuarticKumchev
open Finset
noncomputable section

theorem actual_narrow_prime {δ : ℝ} (hδ : 0<δ) : narrowPrimeInput δ :=
  narrow_prime_of_typeI hδ (actual_unit_typeI hδ)

/-- The estimates inside twice the cube-root arc height and the six-block
mean are unconditional in this reduction to the distant rational arcs. -/
theorem quartic_of_far (hf : ∀ δ : ℝ,0<δ → farPrimeInput δ) :
    ∃ N₄ : ℕ,240≤N₄ ∧ ∀ N : ℕ,N₄≤N → Nat.mod N 240=14 →
      ∃ p : Fin 14→ℕ,(∀ i,p i∈Icc 7 N ∧ (p i).Prime) ∧ (∑ i,p i^4)=N :=
  QuarticOuterArcs.quartic_of_prime fun δ hδ => needed_of_narrow_far (actual_narrow_prime hδ) (hf δ hδ)
end
end KawadaWooley.QuarticKumchev
end

section
noncomputable section
namespace KawadaWooley.QuarticKumchev
open Finset

theorem actual_far_prime {δ : ℝ} (hδ : 0<δ) : farPrimeInput δ :=
  far_prime_of_ordered_rows hδ (ordered_sieve_rows (show 0<δ/4 by positivity))

/-- Every sufficiently large natural number congruent to 14 modulo 240 is
a sum of fourteen fourth powers of primes at least seven. -/
theorem quartic_representation :
    ∃ N₄ : ℕ,240≤N₄ ∧ ∀ N : ℕ,N₄≤N → Nat.mod N 240=14 →
      ∃ p : Fin 14→ℕ,(∀ i,p i∈Icc 7 N ∧ (p i).Prime) ∧ (∑ i,p i^4)=N :=
  quartic_of_far fun _ hδ => actual_far_prime hδ

end KawadaWooley.QuarticKumchev
end
end
