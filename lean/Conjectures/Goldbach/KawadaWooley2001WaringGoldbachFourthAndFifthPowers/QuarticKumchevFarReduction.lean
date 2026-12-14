import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.DyadicAbel
import Conjectures.Goldbach.MultiplicativeLargeSieve
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevGauss
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevLift
import Mathlib
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Library.CircleMethod
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevUnitVaughan
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticVaughanRanges
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevPointwise
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticMajorArcs
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevTypeIInput
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevNarrowNormalize

section
namespace KawadaWooley.Comparison
open Finset
noncomputable section
variable {ι κ : Type*}

private theorem exp_series (z : ℂ) : HasSum (fun n : ℕ => z^n/(n.factorial:ℂ)) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ,NormedSpace.exp_eq_tsum_div]
  exact (NormedSpace.expSeries_div_summable z).hasSum

/-- Multiplication of a bilinear kernel by the exponential of a bounded
separable phase costs an absolute factor exp(‖c‖). This controls errors
from independently rounding both arguments of a finite Fourier transform. -/
theorem exp_product {S : Finset ι} {T : Finset κ} {F : ι → κ → ℂ} {B : ℝ}
    (h : bounded S T F B) (c : ℂ) (x : ι → ℂ) (y : κ → ℂ)
    (hx : ∀ i ∈ S,‖x i‖≤1) (hy : ∀ j ∈ T,‖y j‖≤1) :
    bounded S T (fun i j => Complex.exp (c*x i*y j)*F i j) (Real.exp ‖c‖*B) := by
  intro u v hu hv
  let V (n : ℕ) := box S T F (fun i => u i*(x i)^n) (fun j => v j*(y j)^n)
  have hV (n : ℕ) : ‖V n‖≤B := by
    apply h
    · intro i hi
      rw [norm_mul,norm_pow]
      exact mul_le_one₀ (hu i hi) (by positivity) (pow_le_one₀ (norm_nonneg _) (hx i hi))
    · intro j hj
      rw [norm_mul,norm_pow]
      exact mul_le_one₀ (hv j hj) (by positivity) (pow_le_one₀ (norm_nonneg _) (hy j hj))
  let coeff (n : ℕ) := c^n/(n.factorial:ℂ)
  have hnorm (n : ℕ) : ‖coeff n‖=‖c‖^n/(n.factorial:ℝ) := by simp [coeff,norm_div,norm_pow]
  have hsum : HasSum (fun n => coeff n*V n) (box S T (fun i j => Complex.exp (c*x i*y j)*F i j) u v) := by
    let g (i : ι) (j : κ) (n : ℕ) := u i*v j*F i j*((c*x i*y j)^n/(n.factorial:ℂ))
    have hg (i : ι) (j : κ) : HasSum (g i j) (u i*v j*(Complex.exp (c*x i*y j)*F i j)) := by
      convert (exp_series (c*x i*y j)).mul_left (u i*v j*F i j) using 1 <;> ring
    have hh := hasSum_sum (s:=S) fun i _ => hasSum_sum (s:=T) fun j _ => hg i j
    refine hh.congr_fun ?_
    intro n
    dsimp only [g,V,coeff,box]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_pow,mul_pow];ring
  have hsum' : HasSum (fun n : ℕ => ‖c‖^n/(n.factorial:ℝ)*B) (Real.exp ‖c‖*B) := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable ‖c‖).hasSum.mul_right B
  exact hsum.norm_le_of_bounded hsum' (fun n => by rw [norm_mul,hnorm];exact mul_le_mul_of_nonneg_left (hV n) (by positivity))

end
end KawadaWooley.Comparison
end

section
namespace KawadaWooley.QuarticKumchev
open Finset Complex Conjectures.Goldbach.MultiplicativeLargeSieve_aux
open scoped Classical ComplexConjugate
noncomputable section

def gridDft {H : ℕ} [NeZero H] (v : ZMod H → ℂ) (a : ZMod H) :=
  ∑ b : ZMod H, v b*ZMod.stdAddChar (a*b)

private theorem dft_energy {H : ℕ} [NeZero H] (v : ZMod H → ℂ) :
    ∑ a : ZMod H,‖gridDft v a‖^2=(H:ℝ)*∑ b : ZMod H,‖v b‖^2 := by
  have he (a : ZMod H) : (Complex.normSq (gridDft v a):ℂ) =
      ∑ x : ZMod H, ∑ y : ZMod H, (conj (v x)*v y)*ZMod.stdAddChar (a*(y-x)) := by
    rw [Complex.normSq_eq_conj_mul_self,gridDft]
    simp only [map_sum,map_mul,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rw [←AddChar.map_neg_eq_conj,show a*(y-x)= -(a*x)+a*y by ring,AddChar.map_add_eq_mul];ring
  apply Complex.ofReal_injective
  simp only [←Complex.normSq_eq_norm_sq,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,he]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp_rw [←mul_sum,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar H),ZMod.card,sub_eq_zero]
  push_cast
  simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true,Complex.normSq_eq_conj_mul_self];ring

private theorem grid_cauchy {H : ℕ} [NeZero H] (u v : ZMod H → ℂ) :
    ‖∑ a : ZMod H,u a*gridDft v a‖ ≤ Real.sqrt H*
      (Real.sqrt (∑ a : ZMod H,‖u a‖^2)*Real.sqrt (∑ b : ZMod H,‖v b‖^2)) := by
  apply (norm_sum_le _ _).trans
  simp only [norm_mul]
  apply (Real.sum_mul_le_sqrt_mul_sqrt univ (fun a => ‖u a‖) (fun a => ‖gridDft v a‖)).trans_eq
  rw [dft_energy,Real.sqrt_mul (Nat.cast_nonneg H)];ring

/-- Additive and multiplicative Plancherel on the same grid. The ordinary
DFT spans the oscillation in the product, while the character transform
separates the two unit residues modulo q. -/
theorem hybrid_grid {q H : ℕ} [NeZero q] [NeZero H] (u v : ZMod H → (ZMod q)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q,‖∑ i : ZMod H,unitCharSum (u i) χ*
      gridDft (fun j => unitCharSum (v j) χ) i‖) ≤
      (q.totient:ℝ)*Real.sqrt H*(Real.sqrt (∑ i : ZMod H,∑ r : (ZMod q)ˣ,‖u i r‖^2)*
        Real.sqrt (∑ j : ZMod H,∑ s : (ZMod q)ˣ,‖v j s‖^2)) := by
  let E (w : ZMod H → (ZMod q)ˣ → ℂ) (χ : DirichletCharacter ℂ q) := ∑ i : ZMod H,‖unitCharSum (w i) χ‖^2
  have he (w : ZMod H → (ZMod q)ˣ → ℂ) : ∑ χ : DirichletCharacter ℂ q,E w χ=
      (q.totient:ℝ)*∑ i : ZMod H,∑ r : (ZMod q)ˣ,‖w i r‖^2 := by
    dsimp only [E];rw [sum_comm,mul_sum];apply sum_congr rfl;intro i _
    have hh := charParseval_normSq (n:=q) (w i)
    have hu : @univ (ZMod q)ˣ (unitFintype q) = univ := by ext;simp
    simpa only [hu] using hh
  have hs (w : ZMod H → (ZMod q)ˣ → ℂ) (χ : DirichletCharacter ℂ q) : 0≤E w χ :=
    sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ q, Real.sqrt H*(Real.sqrt (E u χ)*Real.sqrt (E v χ)) :=
      sum_le_sum fun χ _ => grid_cauchy _ _
    _ ≤ Real.sqrt H*(Real.sqrt (∑ χ : DirichletCharacter ℂ q,E u χ)*Real.sqrt (∑ χ : DirichletCharacter ℂ q,E v χ)) := by
      rw [←mul_sum];exact mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le univ (hs u) (hs v)) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [he,he,Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_mul (Nat.cast_nonneg _)]
      have hh := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) q.totient)
      linear_combination (Real.sqrt H*Real.sqrt (∑ i : ZMod H,∑ r : (ZMod q)ˣ,‖u i r‖^2)*
        Real.sqrt (∑ i : ZMod H,∑ r : (ZMod q)ˣ,‖v i r‖^2))*hh

/-- Summing coefficients in the same grid cell and residue class increases
their squared energy by at most the largest multiplicity of any such cell. -/
theorem grid_pushforward {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Finset ι) (f : ι → κ) (w : ι → ℂ) {L : ℝ}
    (hL : ∀ k : κ,((S.filter (fun i => f i=k)).card:ℝ)≤L) :
    ∑ k : κ,‖∑ i ∈ S.filter (fun i => f i=k),w i‖^2 ≤ L*∑ i ∈ S,‖w i‖^2 := by
  rw [←sum_fiberwise_of_maps_to (s:=S) (t:=univ) (g:=f) (fun _ _ => mem_univ _),mul_sum]
  apply sum_le_sum
  intro k _
  let F := S.filter (fun i => f i=k)
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  have h := sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℝ)) (fun i => ‖w i‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hL k) (sum_nonneg fun _ _ => sq_nonneg _))

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset
open scoped Classical
noncomputable section
variable {q : ℕ} [NeZero q]

/-- Complete character expansion (5.5), for arbitrary weights and arbitrary
unit residues. In a dyadic prime sum with q<P each summand is such a unit. -/
theorem character_expansion {ι : Type*} (S : Finset ι) (n : ι → (ZMod q)ˣ)
    (w : ι → ℂ) (a : ZMod q) :
    (q.totient:ℂ)*(∑ i ∈ S,w i*ZMod.stdAddChar (a*(n i:ZMod q)^4)) =
      ∑ χ : DirichletCharacter ℂ q,twistedQuartic (fun u => χ ((u:ZMod q)⁻¹)) a *
        ∑ i ∈ S,w i*χ (n i:ZMod q) := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [twistedQuartic,sum_mul]
  rw [sum_comm]
  let g (u : (ZMod q)ˣ) := ZMod.stdAddChar (a*(u:ZMod q)^4)
  have he (u : (ZMod q)ˣ) : (∑ χ : DirichletCharacter ℂ q,
      χ (u:ZMod q)⁻¹*g u*(w i*χ (n i:ZMod q))) =
        if u=n i then (q.totient:ℂ)*w i*g u else 0 := by
    calc _ = (w i*g u)*∑ χ : DirichletCharacter ℂ q,χ (u:ZMod q)⁻¹*χ (n i:ZMod q) := by
          rw [mul_sum];apply sum_congr rfl;intro χ _;ring
         _ = _ := by rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit];simp only [Units.val_inj];split_ifs <;> ring
  change _= ∑ u : (ZMod q)ˣ,∑ χ : DirichletCharacter ℂ q,χ (u:ZMod q)⁻¹*g u*(w i*χ (n i:ZMod q))
  simp_rw [he]
  simp [g,mul_assoc]

/-- Consequence of (5.5) and the uniform complete-sum estimate (5.6).
The sole remaining quantity is the first absolute moment of the twisted
incomplete sums, with each Dirichlet character occurring exactly once. -/
theorem character_reduction {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ (q : ℕ) [NeZero q] {ι : Type*} (S : Finset ι)
      (n : ι → (ZMod q)ˣ) (w : ι → ℂ) (a : (ZMod q)ˣ),
      (q.totient:ℝ)*‖∑ i ∈ S,w i*ZMod.stdAddChar ((a:ZMod q)*(n i:ZMod q)^4)‖ ≤
        C*(q:ℝ)^(1/2+ε)*∑ χ : DirichletCharacter ℂ q,‖∑ i ∈ S,w i*χ (n i:ZMod q)‖ := by
  obtain ⟨C,hC,h⟩ := twisted_quartic_bound hε
  refine ⟨C,hC,?_⟩
  intro q hq ι S n w a
  have hnorm (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) : ‖χ (u:ZMod q)⁻¹‖=1 := by
    simpa only [ZMod.inv_coe_unit] using χ.unit_norm_eq_one u⁻¹
  have hmul (χ : DirichletCharacter ℂ q) (u v : (ZMod q)ˣ) :
      χ (↑(u*v):ZMod q)⁻¹=χ (u:ZMod q)⁻¹*χ (v:ZMod q)⁻¹ := by
    rw [ZMod.inv_coe_unit (u*v),ZMod.inv_coe_unit u,ZMod.inv_coe_unit v,mul_inv_rev,Units.val_mul,map_mul,mul_comm]
  have hid := congrArg (fun z : ℂ => ‖z‖) (character_expansion S n w (a:ZMod q))
  simp only [norm_mul,Complex.norm_natCast] at hid
  rw [hid,mul_sum]
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun χ _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h q _ a (hnorm χ) (hmul χ)) (norm_nonneg _)

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset Complex Conjectures.Goldbach.MultiplicativeLargeSieve_aux
open scoped Classical
noncomputable section

abbrev cell (q H : ℕ) := ZMod H × (ZMod q)ˣ

def gridPhase {q H : ℕ} [NeZero q] [NeZero H] (a : (ZMod q)ˣ) (i j : cell q H) :=
  ZMod.stdAddChar (i.1*j.1)*ZMod.stdAddChar ((a:ZMod q)*(↑(i.2*j.2):ZMod q)^4)

/-- The ℓ² operator estimate on the entire additive grid and unit group,
including the original quartic rational phase. -/
theorem grid_matrix {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0< C ∧ ∀ (q H : ℕ) [NeZero q] [NeZero H] (a : (ZMod q)ˣ)
      (U V : cell q H → ℂ),
      ‖∑ i : cell q H, ∑ j : cell q H,U i*V j*gridPhase a i j‖ ≤
        C*(q:ℝ)^(1/2+ε)*Real.sqrt H*
        (Real.sqrt (∑ i : cell q H,‖U i‖^2)*Real.sqrt (∑ j : cell q H,‖V j‖^2)) := by
  obtain ⟨C,hC,h⟩ := character_reduction hε
  refine ⟨C,hC,?_⟩
  intro q H hq hH a U V
  let n (t : cell q H×cell q H) := t.1.2*t.2.2
  let w (t : cell q H×cell q H) := U t.1*V t.2*ZMod.stdAddChar (t.1.1*t.2.1)
  let X (χ : DirichletCharacter ℂ q) := ∑ i : ZMod H,unitCharSum (fun r => U (i,r)) χ*
    gridDft (fun j => unitCharSum (fun s => V (j,s)) χ) i
  have hX (χ : DirichletCharacter ℂ q) :
      (∑ t : cell q H×cell q H,w t*χ (n t:ZMod q))=X χ := by
    dsimp only [X,gridDft,unitCharSum,n,w]
    have hu : @univ (ZMod q)ˣ (unitFintype q) = univ := by ext;simp
    simp only [Fintype.sum_prod_type,Units.val_mul,map_mul,sum_mul,mul_sum,hu]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    apply sum_congr rfl
    intro r _
    ring
  have hleft : (∑ t : cell q H×cell q H,w t*ZMod.stdAddChar ((a:ZMod q)*(n t:ZMod q)^4))=
      ∑ i : cell q H,∑ j : cell q H,U i*V j*gridPhase a i j := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    dsimp only [w,n,gridPhase];ring
  have hr := h q univ n w a
  rw [hleft] at hr
  simp_rw [hX] at hr
  have hg := hybrid_grid (fun i r => U (i,r)) (fun j s => V (j,s))
  have hφ : (0:ℝ)< q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
  apply (mul_le_mul_iff_right₀ hφ).mp
  apply hr.trans
  apply (mul_le_mul_of_nonneg_left hg (by positivity : 0≤ C*(q:ℝ)^(1/2+ε))).trans_eq
  simp only [Fintype.sum_prod_type];ring

private theorem weighted_energy {α : Type*} (A : Finset α) (w c : α → ℂ) (hw : ∀ i ∈ A,‖w i‖≤1) :
      ∑ i ∈ A,‖w i*c i‖^2 ≤ ∑ i ∈ A,‖c i‖^2 := by
    apply sum_le_sum
    intro i hi
    rw [norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hw i hi)) _

/-- Transfer of the grid matrix estimate to arbitrary dyadic integer supports.
L and J are the largest multiplicities in a single cell and unit residue. -/
theorem sampled_grid {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0< C ∧ ∀ (q H : ℕ) [NeZero q] [NeZero H] (a : (ZMod q)ˣ)
      {ι κ : Type*} (S : Finset ι) (T : Finset κ) (f : ι → cell q H) (g : κ → cell q H) (a₀ : ι → ℂ) (b₀ : κ → ℂ) (L J : ℝ),
      0≤ L → 0≤ J → (∀ c,((S.filter (fun i => f i=c)).card:ℝ)≤ L) →
      (∀ c,((T.filter (fun j => g j=c)).card:ℝ)≤ J) →
      Comparison.bounded S T (fun i j => a₀ i*b₀ j*gridPhase a (f i) (g j))
        (C*(q:ℝ)^(1/2+ε)*Real.sqrt H*(Real.sqrt (L*∑ i ∈ S,‖a₀ i‖^2)*Real.sqrt (J*∑ j ∈ T,‖b₀ j‖^2))) := by
  obtain ⟨C,hC,h⟩ := grid_matrix hε
  refine ⟨C,hC,?_⟩
  intro q H hq hH a ι κ S T f g a₀ b₀ L J hL hJ hf hg u v hu hv
  let U (i : cell q H) := ∑ r ∈ S.filter (fun r => f r=i),u r*a₀ r
  let V (j : cell q H) := ∑ s ∈ T.filter (fun s => g s=j),v s*b₀ s
  have he : Comparison.box S T (fun i j => a₀ i*b₀ j*gridPhase a (f i) (g j)) u v =
      ∑ i : cell q H,∑ j : cell q H,U i*V j*gridPhase a i j := by
    dsimp only [Comparison.box]
    rw [←sum_fiberwise_of_maps_to (s:=S) (t:=univ) (g:=f) (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    rw [←sum_fiberwise_of_maps_to (s:=T) (t:=univ) (g:=g) (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro j _
    dsimp only [U,V]
    simp only [sum_mul,mul_sum]
    apply sum_congr rfl
    intro s hs
    apply sum_congr rfl
    intro r hr
    rw [(mem_filter.mp hr).2,(mem_filter.mp hs).2];ring

  rw [he]
  apply (h q H a U V).trans
  gcongr
  · exact (grid_pushforward S f (fun r => u r*a₀ r) hf).trans (mul_le_mul_of_nonneg_left (weighted_energy S u a₀ hu) hL)
  · exact (grid_pushforward T g (fun r => v r*b₀ r) hg).trans (mul_le_mul_of_nonneg_left (weighted_energy T v b₀ hv) hJ)

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.Comparison
open Finset Complex
noncomputable section
variable {ι κ : Type*}

private def osc (t : ℝ) : ℂ := Complex.exp (2*Real.pi*(t:ℂ)*Complex.I)

/-- Write a real product phase as the finite Fourier matrix times two
separable bounded corrections. The scale γ can differ from H by two, and
either sign of the real phase is allowed. -/
theorem round_product {S : Finset ι} {T : Finset κ} {F : ι → κ → ℂ} {E γ : ℝ}
    {H : ℕ} [NeZero H] (σ : ℤ) (hσ : |σ|≤1) (hγ : |γ-(H:ℝ)|≤2)
    (x : ι → ℝ) (y : κ → ℝ) (hx : ∀ i ∈ S,0≤x i ∧ x i≤1) (hy : ∀ j ∈ T,0≤y j ∧ y j≤1)
    (h : bounded S T (fun i j => ZMod.stdAddChar
      ((σ:ZMod H)*(⌊(H:ℝ)*x i⌋₊:ZMod H)*(⌊(H:ℝ)*y j⌋₊:ZMod H))*F i j) E) :
    bounded S T (fun i j => Complex.exp (2*Real.pi*((σ:ℂ)*(γ:ℂ)*(x i:ℂ)*(y j:ℂ))*Complex.I)*F i j)
      (Real.exp (8*Real.pi)*E) := by
  let I₀ (i : ι) := ⌊(H:ℝ)*x i⌋₊
  let J₀ (j : κ) := ⌊(H:ℝ)*y j⌋₊
  let A (i : ι) := (γ*x i-I₀ i)/3
  let B (j : κ) := (H:ℝ)*y j-J₀ j
  let D (i : ι) := (I₀ i:ℝ)/H
  let c : ℂ := 2*Real.pi*(σ:ℂ)*Complex.I
  let base (i : ι) (j : κ) := ZMod.stdAddChar ((σ:ZMod H)*(I₀ i:ZMod H)*(J₀ j:ZMod H))*F i j
  have hHp := Nat.cast_pos (α:=ℝ).mpr (Nat.pos_of_ne_zero (NeZero.ne H))
  have hA (i : ι) (hi : i∈S) : ‖(A i:ℂ)‖≤1 := by
    obtain ⟨hlo,hhi⟩ := hx i hi
    have h1 := Nat.floor_le (show 0≤(H:ℝ)*x i by positivity)
    have h2 := Nat.lt_floor_add_one ((H:ℝ)*x i)
    have hd := mul_le_mul hγ hhi hlo (by norm_num : (0:ℝ)≤2)
    have hh : |(γ-(H:ℝ))*x i|≤2 := by rw [abs_mul,abs_of_nonneg hlo];linarith only [hd]
    rw [abs_le] at hh
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    dsimp only [A,I₀]
    constructor <;> linarith only [hh.1,hh.2,h1,h2]
  have hB (j : κ) (hj : j∈T) : ‖(B j:ℂ)‖≤1 := by
    have h1 := Nat.floor_le (mul_nonneg hHp.le (hy j hj).1)
    have h2 := Nat.lt_floor_add_one ((H:ℝ)*y j)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    dsimp only [B,J₀]
    constructor <;> linarith
  have hD (i : ι) (hi : i∈S) : ‖(D i:ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by dsimp only [D];positivity),div_le_one hHp]
    exact (Nat.floor_le (mul_nonneg hHp.le (hx i hi).1)).trans (mul_le_of_le_one_right hHp.le (hx i hi).2)
  have hy' (j : κ) (hj : j∈T) : ‖((y j:ℝ):ℂ)‖≤1 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hy j hj).1] using (hy j hj).2
  have hb : bounded S T base E := h
  have h1 := exp_product hb c (fun i => (D i:ℂ)) (fun j => (B j:ℂ)) hD hB
  have h2 := exp_product h1 (3*c) (fun i => (A i:ℂ)) (fun j => ((y j:ℝ):ℂ)) hA hy'
  have hchar (i : ι) (j : κ) : ZMod.stdAddChar ((σ:ZMod H)*(I₀ i:ZMod H)*(J₀ j:ZMod H))=
      Complex.exp (c*(I₀ i:ℂ)*(J₀ j:ℂ)/H) := by
    rw [show (σ:ZMod H)*(I₀ i:ZMod H)*(J₀ j:ZMod H) = ((σ*(I₀ i:ℤ)*(J₀ j:ℤ):ℤ):ZMod H) by push_cast;rfl,
      ZMod.stdAddChar_coe]
    congr 1;dsimp only [c];push_cast;ring
  have heq (i : ι) (j : κ) : Complex.exp ((3*c)*(A i:ℂ)*(y j:ℂ))*
      (Complex.exp (c*(D i:ℂ)*(B j:ℂ))*base i j)=
      Complex.exp (2*Real.pi*((σ:ℂ)*(γ:ℂ)*(x i:ℂ)*(y j:ℂ))*Complex.I)*F i j := by
    dsimp only [base]
    rw [hchar,←mul_assoc,←mul_assoc,←Complex.exp_add,←Complex.exp_add]
    congr 2
    dsimp only [A,B,D,c]
    push_cast
    field_simp [show (H:ℂ)≠0 by exact_mod_cast NeZero.ne H]
    ring
  have hE : 0≤E := (norm_nonneg _).trans (h (fun _ => 0) (fun _ => 0) (by simp) (by simp))
  have hcn : ‖c‖≤2*Real.pi := by
    have hs : |(σ:ℝ)|≤1 := by exact_mod_cast hσ
    simpa [c,norm_mul,abs_of_pos Real.pi_pos,Complex.norm_intCast] using
      mul_le_of_le_one_right (show 0≤2*Real.pi by positivity) hs
  intro u v hu hv
  have hh := h2 u v hu hv
  simp_rw [heq] at hh
  apply hh.trans
  rw [←mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ hE
  apply Real.exp_le_exp.mpr
  rw [norm_mul]
  norm_num
  linarith

end
end KawadaWooley.Comparison
end

section
namespace KawadaWooley.QuarticKumchev
open Finset Comparison
open scoped Classical
noncomputable section

/-- Finite hybrid double large sieve for a real product phase and quartic
unit residues. All losses from rounding the real arguments are absolute. -/
theorem real_sampled_grid {ε : ℝ} (hε : 0< ε) :
    ∃ C : ℝ,0< C ∧ ∀ (q H : ℕ) [NeZero q] [NeZero H] (a : (ZMod q)ˣ)
      {ι κ : Type*} (S : Finset ι) (T : Finset κ) (x : ι → ℝ) (y : κ → ℝ)
      (r : ι → (ZMod q)ˣ) (s : κ → (ZMod q)ˣ) (w : ι → ℂ) (v : κ → ℂ)
      (σ : ℤ) (γ L J : ℝ), |σ|≤1 → |γ-(H:ℝ)|≤2 → 0≤L → 0≤J →
      (∀ i ∈ S,0≤x i ∧ x i≤1) → (∀ j ∈ T,0≤y j ∧ y j≤1) →
      (∀ c : cell q H,((S.filter (fun i => (((σ:ZMod H)*(⌊(H:ℝ)*x i⌋₊:ZMod H),r i):cell q H)=c)).card:ℝ)≤L) →
      (∀ c : cell q H,((T.filter (fun j => (((⌊(H:ℝ)*y j⌋₊:ZMod H),s j):cell q H)=c)).card:ℝ)≤J) →
      bounded S T (fun i j => w i*v j*Complex.exp (2*Real.pi*((σ:ℂ)*(γ:ℂ)*(x i:ℂ)*(y j:ℂ))*Complex.I)*
        ZMod.stdAddChar ((a:ZMod q)*(↑(r i*s j):ZMod q)^4))
        (C*(q:ℝ)^(1/2+ε)*Real.sqrt H*
          (Real.sqrt (L*∑ i ∈ S,‖w i‖^2)*Real.sqrt (J*∑ j ∈ T,‖v j‖^2))) := by
  obtain ⟨C,hC,h⟩ := sampled_grid hε
  refine ⟨Real.exp (8*Real.pi)*C,by positivity,?_⟩
  intro q H hq hH a ι κ S T x y r s w v σ γ L J hσ hγ hL hJ hx hy hf hg
  let f (i : ι) : cell q H := ((σ:ZMod H)*(⌊(H:ℝ)*x i⌋₊:ZMod H),r i)
  let g (j : κ) : cell q H := ((⌊(H:ℝ)*y j⌋₊:ZMod H),s j)
  let F (i : ι) (j : κ) := w i*v j*ZMod.stdAddChar ((a:ZMod q)*(↑(r i*s j):ZMod q)^4)
  let E := C*(q:ℝ)^(1/2+ε)*Real.sqrt H*(Real.sqrt (L*∑ i ∈ S,‖w i‖^2)*Real.sqrt (J*∑ j ∈ T,‖v j‖^2))
  have hr := h q H a S T f g w v L J hL hJ hf hg
  have hs : bounded S T (fun i j => ZMod.stdAddChar
      ((σ:ZMod H)*(⌊(H:ℝ)*x i⌋₊:ZMod H)*(⌊(H:ℝ)*y j⌋₊:ZMod H))*F i j) E := by
    apply restrict_congr _ hr
    intro i _ j _
    dsimp only [F,f,g,gridPhase];ring
  have hh := round_product σ hσ hγ x y hx hy hs
  have hR : Real.exp (8*Real.pi)*E=(Real.exp (8*Real.pi)*C)*(q:ℝ)^(1/2+ε)*Real.sqrt H*
          (Real.sqrt (L*∑ i ∈ S,‖w i‖^2)*Real.sqrt (J*∑ j ∈ T,‖v j‖^2)) := by dsimp only [E];ring
  rw [←hR]
  apply restrict_congr _ hh
  intro i _ j _
  dsimp only [F];ring

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset
open scoped Classical
noncomputable section

/-- A residue class meeting a set of diameter at most X contains at most
1+X/q of its elements. This form works for real widths below one as well. -/
theorem residue_card_of_diameter {q : ℕ} (hq : 0< q) (S : Finset ℕ) {X : ℝ} (hX : 0≤ X)
    (hr : ∀ i ∈ S,∀ j ∈ S,(i:ZMod q)=j)
    (hd : ∀ i ∈ S,∀ j ∈ S,i≤ j → (j:ℝ)-i≤ X) :
    (S.card:ℝ)≤1+X/q := by
  by_cases hs : S.Nonempty
  · let a := S.min' hs
    have ha : a∈S := min'_mem _ _
    have hlo (i : ℕ) (hi : i∈S) : a≤ i := min'_le _ _ hi
    have hdiv (i : ℕ) (hi : i∈S) : q∣i-a := (Nat.modEq_iff_dvd' (hlo i hi)).mp
      ((ZMod.natCast_eq_natCast_iff a i q).mp (hr a ha i hi))
    have hq' : 0<(q:ℝ) := Nat.cast_pos.mpr hq
    have hle : S.card≤(range (⌊X/q⌋₊+1)).card := by
      apply card_le_card_of_injOn (fun i => (i-a)/q)
      · intro i hi
        apply mem_range.mpr ∘ Nat.lt_succ_of_le
        apply (Nat.le_floor_iff (div_nonneg hX hq'.le)).mpr
        apply (le_div_iff₀ hq').mpr
        have he : (i-a)/q*q=i-a := Nat.div_mul_cancel (hdiv i hi)
        have h := congrArg (fun n : ℕ => (n:ℝ)) he
        rw [Nat.cast_mul,Nat.cast_sub (hlo i hi)] at h
        exact h.le.trans (hd a ha i hi (hlo i hi))
      · intro i hi j hj h
        have he := congrArg (fun n : ℕ => n*q) h
        dsimp at he
        rw [Nat.div_mul_cancel (hdiv i hi),Nat.div_mul_cancel (hdiv j hj)] at he
        have hi' := hlo i hi
        have hj' := hlo j hj
        omega
    rw [card_range] at hle
    have hh : (S.card:ℝ)≤(⌊X/q⌋₊:ℝ)+1 := by exact_mod_cast hle
    linarith only [hh,Nat.floor_le (div_nonneg hX hq'.le)]
  · rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero];positivity

/-- A quartic bin in a dyadic variable, normalized on (M,2M], has diameter
at most 4096M/H. The coarser normalization also permits the column range up
to 4M. -/
def quarticLabel (H : ℕ) (M : ℝ) (m : ℕ) := ⌊(H:ℝ)*((m:ℝ)/(8*M))^4⌋₊

theorem fourth_label_diameter {H m n : ℕ} {M : ℝ} (hH : 0< H) (hM : 0< M)
    (hm : M≤ m) (hmn : m≤ n) (h : quarticLabel H M m=quarticLabel H M n) :
    (n:ℝ)-m≤4096*M/H := by
  have hH' := Nat.cast_pos (α:=ℝ).mpr hH
  have hmn' : (m:ℝ)≤ n := by exact_mod_cast hmn
  let x := (m:ℝ)/(8*M)
  let y := (n:ℝ)/(8*M)
  have hx : 1/8≤ x := (le_div_iff₀ (by positivity)).mpr (by linarith only [hm])
  have hxy : x≤ y := div_le_div_of_nonneg_right hmn' (by positivity)
  have h₁ := Nat.floor_le (show 0≤(H:ℝ)*x^4 by positivity)
  have h₂ := Nat.lt_floor_add_one ((H:ℝ)*y^4)
  change ⌊(H:ℝ)*x^4⌋₊=⌊(H:ℝ)*y^4⌋₊ at h
  rw [←h] at h₂
  have hx₀ : 0≤ x := by linarith
  have hy₀ : 0≤ y := hx₀.trans hxy
  have hpow : y-x≤512*(y^4-x^4) := by
    have h1 : x^3 ≤ x^3+x^2*y+x*y^2+y^3 := by linarith only [mul_nonneg (sq_nonneg x) hy₀,mul_nonneg hx₀ (sq_nonneg y),pow_nonneg hy₀ 3]
    have h2 : (1/8:ℝ)^3≤ x^3 := pow_le_pow_left₀ (by norm_num) hx _
    have hh := mul_le_mul_of_nonneg_right (h2.trans h1) (sub_nonneg.mpr hxy)
    nlinarith only [hh]
  have hl := mul_le_mul_of_nonneg_left hpow hH'.le
  have hx' : x*(8*M)=m := div_mul_cancel₀ _ (by positivity)
  have hy' : y*(8*M)=n := div_mul_cancel₀ _ (by positivity)
  apply (le_div_iff₀ hH').mpr
  have hh : (H:ℝ)*(y-x)≤512 := by linarith only [h₁,h₂,hl]
  have hh' := mul_le_mul_of_nonneg_right hh (show 0≤8*M by positivity)
  calc ((n:ℝ)-m)*H=(y*(8*M)-x*(8*M))*H := by rw [hx',hy']
       _≤ _ := by convert hh' using 1 <;> ring

/-- Uniform multiplicity bound in each joint quartic bin and residue class,
on any support between M and 4M. -/
theorem quartic_grid_card {q H : ℕ} [NeZero q] [NeZero H] {M : ℝ} (hM : 0< M)
    (S : Finset ℕ) (hS : ∀ m ∈ S,M≤ m ∧ (m:ℝ)≤4*M) (k : ZMod H) (r : ZMod q) :
    ((S.filter (fun m => (quarticLabel H M m:ZMod H)=k ∧ (m:ZMod q)=r)).card:ℝ)≤
      1+4096*M/H/q := by
  have hHp := Nat.pos_of_ne_zero (NeZero.ne H)
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have hlabel (m : ℕ) (hm : m∈S) : quarticLabel H M m< H := by
    apply (Nat.floor_lt (by positivity : 0≤(H:ℝ)*((m:ℝ)/(8*M))^4)).mpr
    have h₀ : 0≤(m:ℝ)/(8*M) := by positivity
    have h₁ : (m:ℝ)/(8*M)<1 := (div_lt_one (by positivity)).mpr (by linarith only [(hS m hm).2,hM])
    simpa only [mul_one] using mul_lt_mul_of_pos_left (pow_lt_one₀ h₀ h₁ (by decide : 4≠0)) (Nat.cast_pos.mpr hHp)
  apply residue_card_of_diameter hq _ (by positivity)
  · intro i hi j hj
    exact (mem_filter.mp hi).2.2.trans (mem_filter.mp hj).2.2.symm
  · intro i hi j hj hij
    obtain ⟨his,hik,_⟩ := mem_filter.mp hi
    obtain ⟨hjs,hjk,_⟩ := mem_filter.mp hj
    have hEq := congrArg ZMod.val (hik.trans hjk.symm)
    rw [ZMod.val_natCast_of_lt (hlabel i his),ZMod.val_natCast_of_lt (hlabel j hjs)] at hEq
    exact fourth_label_diameter hHp hM (hS i his).1 hij hEq

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset Comparison AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical
noncomputable section

def sampleWidth (β M N : ℝ) : ℕ := ⌊|β| *((8*M)*(8*N))^4⌋₊+1

private theorem signed_cell {q H : ℕ} [NeZero q] [NeZero H] (S : Finset ℕ)
    (M : ℝ) (hM : 0< M) (hS : ∀ m ∈ S,M≤ m ∧ (m:ℝ)≤4*M) (r : ℕ → (ZMod q)ˣ)
    (hr : ∀ m ∈ S,(r m:ZMod q)=m) (σ : ℤ) (hσ : σ=1 ∨ σ= -1) (c : cell q H) :
    ((S.filter (fun m => (((σ:ZMod H)*(quarticLabel H M m:ZMod H),r m):cell q H)=c)).card:ℝ)≤
      1+4096*M/H/q := by
  let k : ZMod H := (σ:ZMod H)*c.1
  have he : S.filter (fun m => (((σ:ZMod H)*(quarticLabel H M m:ZMod H),r m):cell q H)=c) ⊆
      S.filter (fun m => (quarticLabel H M m:ZMod H)=k ∧ (m:ZMod q)=(c.2:ZMod q)) := by
    intro m hm
    obtain ⟨hms,h⟩ := mem_filter.mp hm
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun u : cell q H => (u.2:ZMod q)) h
    refine mem_filter.mpr ⟨hms,?_,(hr m hms).symm.trans h₂⟩
    dsimp only [Prod.fst] at h₁
    rcases hσ with rfl|rfl
    · simpa [k] using h₁
    · simpa [k] using congrArg Neg.neg h₁
  apply le_trans _ (quartic_grid_card hM S hS k c.2)
  exact_mod_cast card_le_card he

set_option maxHeartbeats 600000 in
/-- The complete narrow-arc Type II estimate before simplifying its elementary
envelope. The row and column weights are charged only by their actual squared
energies; restrictions to smaller subsets are allowed. -/
theorem narrow_quartic_grid {ε : ℝ} (hε : 0< ε) :
    ∃ C : ℝ,0< C ∧ ∀ (q a : ℕ) [NeZero q] (P M N β : ℝ) (S T : Finset ℕ) (u v : ℕ → ℂ),
      a.Coprime q → 0< M → 0< N → 2*M*N=P →
      (∀ m ∈ S,M≤ m ∧ (m:ℝ)≤4*M ∧ m.Coprime q) →
      (∀ n ∈ T,N≤ n ∧ (n:ℝ)≤4*N ∧ n.Coprime q) →
      let H := sampleWidth β M N
      let L := 1+4096*M/H/q
      let J := 1+4096*N/H/q
      bounded S T (fun m n => u m*v n*e (((a:ℝ)/q+β)*((m:ℝ)*n)^4))
        (C*(q:ℝ)^(1/2+ε)*Real.sqrt H*(Real.sqrt (L*∑ m ∈ S,‖u m‖^2)*Real.sqrt (J*∑ n ∈ T,‖v n‖^2))) := by
  obtain ⟨C,hC,h⟩ := real_sampled_grid hε
  refine ⟨C,hC,?_⟩
  intro q a hq P M N β S T u v hc hm hn _ hS hT
  let γ := |β| *((8*M)*(8*N))^4
  let H := sampleWidth β M N
  letI : NeZero H := ⟨Nat.succ_ne_zero _⟩
  let x (m : ℕ) := ((m:ℝ)/(8*M))^4
  let y (n : ℕ) := ((n:ℝ)/(8*N))^4
  let σ : ℤ := if 0≤β then 1 else -1
  let r (m : ℕ) := if hg : m.Coprime q then ZMod.unitOfCoprime m hg else 1
  let b := ZMod.unitOfCoprime a hc
  have hσ : σ=1 ∨ σ= -1 := by dsimp only [σ];split_ifs <;> simp
  have habs : |σ|≤1 := by rcases hσ with h|h <;> rw [h] <;> norm_num
  have hb : (σ:ℝ)*|β|=β := by
    dsimp only [σ];split_ifs with hh <;> simp [abs_of_nonneg,abs_of_neg,hh,lt_of_not_ge]
  have hγ₀ : 0≤γ := by dsimp only [γ];positivity
  have hd : |γ-(H:ℝ)|≤2 := by
    change |γ-((⌊γ⌋₊+1:ℕ):ℝ)|≤2
    push_cast;rw [abs_le]
    constructor <;> linarith only [Nat.floor_le hγ₀,Nat.lt_floor_add_one γ]
  have hunit (m : ℕ) (hmq : m.Coprime q) : (r m:ZMod q)=m := by
    dsimp only [r];split_ifs;exact ZMod.coe_unitOfCoprime ..
  have hbnd {Y : ℝ} (hY : 0< Y) (n : ℕ) (hn : (n:ℝ)≤4*Y) : 0≤((n:ℝ)/(8*Y))^4 ∧ ((n:ℝ)/(8*Y))^4≤1 := by
    refine ⟨by positivity,pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith))⟩
  let L := 1+4096*M/H/q
  let J := 1+4096*N/H/q
  have hf (c : cell q H) := signed_cell S M hm (fun m h => ⟨(hS m h).1,(hS m h).2.1⟩) r
    (fun m h => hunit m (hS m h).2.2) σ hσ c
  have hg (c : cell q H) := signed_cell T N hn (fun n h => ⟨(hT n h).1,(hT n h).2.1⟩) r
    (fun n h => hunit n (hT n h).2.2) 1 (Or.inl rfl) c
  have hh := h q H b S T x y r r u v σ γ L J habs hd (by dsimp only [L];positivity) (by dsimp only [J];positivity)
    (fun m h => hbnd hm m (hS m h).2.1) (fun n h => hbnd hn n (hT n h).2.1)
    hf (fun c => by simpa only [Int.cast_one,one_mul,J,y,quarticLabel] using hg c)
  apply restrict_congr _ hh
  intro m hms n hnt
  have ha' : (b:ZMod q)=a := ZMod.coe_unitOfCoprime ..
  have hx : (σ:ℝ)*γ*x m*y n=β*((m:ℝ)*n)^4 := by
    calc _=((σ:ℝ)*|β|)*((m:ℝ)*n)^4 := by dsimp only [γ,x,y];field_simp [hm.ne',hn.ne']
         _=_ := by rw [hb]
  rw [ha',Units.val_mul,hunit m (hS m hms).2.2,hunit n (hT n hnt).2.2]
  have hc' : ZMod.stdAddChar ((a:ZMod q)*((m:ZMod q)*(n:ZMod q))^4)=e ((a:ℝ)/q*((m:ℝ)*n)^4) := by
    rw [show (a:ZMod q)*((m:ZMod q)*(n:ZMod q))^4 = (((a:ℤ)*((m:ℤ)*n)^4:ℤ):ZMod q) by push_cast;rfl,ZMod.stdAddChar_coe]
    unfold e;congr 1;push_cast;ring
  rw [hc',add_mul,e_add]
  have hp : Complex.exp (2*Real.pi*((σ:ℂ)*(γ:ℂ)*(x m:ℂ)*(y n:ℂ))*Complex.I)=e (β*((m:ℝ)*n)^4) := by
    rw [←hx];unfold e;push_cast;rfl
  rw [hp];ring

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset Vaughan ArithmeticFunction AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical
noncomputable section

def unitCoeff (q : ℕ) (u : ℕ → ℝ) (m : ℕ) : ℂ := if m.Coprime q then (u m:ℂ) else 0

theorem unitBlock_rectangle (q A B : ℕ) (u v : ℕ → ℝ) (α : ℝ) :
    unitBlock q A B u v (fun n => e (α*(n:ℝ)^4))=
      rectangle A B 0 B 0 B α (unitCoeff q u) (unitCoeff q v) := by
  rw [rectangle_full_inner]
  dsimp only [unitBlock]
  rw [sum_filter]
  apply sum_congr rfl
  intro m _
  rw [mul_sum,sum_filter]
  by_cases hmc : m.Coprime q
  · rw [if_pos hmc]
    apply sum_congr rfl
    intro n _
    dsimp only [unitCoeff]
    rw [if_pos hmc]
    by_cases hnc : n.Coprime q
    · simp only [if_pos hnc,Nat.cast_mul,mul_assoc];rfl
    · simp only [if_neg hnc,mul_zero,zero_mul]
  · simp [unitCoeff,hmc]

private theorem unit_truncate {q A B X Y R : ℕ} (α : ℝ) (u : ℕ → ℝ) (v : ℕ → ℂ) :
    rectangle A B 0 B X Y α (unitCoeff q (fun m => if R< m then u m else 0)) v=
      rectangle A B R B X Y α (unitCoeff q u) v := by
  apply (rectangle_outer_congr (a':=fun m => if m∈Ioc R B then unitCoeff q u m else 0) ?_).trans
    (rectangle_mask_outer α _ v (Ioc_subset_Ioc (Nat.zero_le _) le_rfl))
  intro m hm
  have hmb := (mem_Ioc.mp hm).2
  by_cases hc : m.Coprime q <;> by_cases hr : R< m <;> simp [unitCoeff,hc,mem_Ioc,hmb,hr]

theorem unit_typeIII_rectangle (q A B R : ℕ) (α : ℝ) :
    unitBlock q A B (fun m => if R< m then lambdaOne R m else 0)
      (fun n => if R<n then vonMangoldt n else 0) (fun n => e (α*(n:ℝ)^4)) =
      rectangle A B R B R B α (unitCoeff q (lambdaOne R)) (unitCoeff q vonMangoldt) := by
  rw [unitBlock_rectangle,unit_truncate,rectangle_transpose,unit_truncate,rectangle_transpose]

theorem filtered_bilinear (q A B M M' : ℕ) (T : Finset ℕ) (α : ℝ) (u v : ℕ → ℝ) :
    Bilinear.bilinear 4 α M M' T (fun n => A/n) (fun n => B/n) (unitCoeff q u) (unitCoeff q v)=
      ∑ m ∈ (Ioc M M').filter (fun m => m.Coprime q), ∑ n ∈ T.filter (fun n => n.Coprime q),
        if m∈Ioc (A/n) (B/n) then (u m:ℂ)*(v n:ℂ)*e (α*((m:ℝ)*n)^4) else 0 := by
  dsimp only [Bilinear.bilinear]
  rw [sum_filter]
  apply sum_congr rfl
  intro m _
  by_cases hmc : m.Coprime q
  · rw [if_pos hmc,mul_sum,sum_filter]
    apply sum_congr rfl
    intro n _
    dsimp only [unitCoeff,Bilinear.phase]
    rw [if_pos hmc]
    by_cases hc : n.Coprime q
    · simp only [if_pos hc]
      split_ifs <;> simp only [mul_zero,mul_assoc] <;> rfl
    · simp only [if_neg hc,mul_zero,zero_mul]
  · simp only [unitCoeff,hmc,if_false,zero_mul]

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
noncomputable section

private theorem sqrt_split {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    Real.sqrt (a+b)≤Real.sqrt a+Real.sqrt b := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith only [Real.sq_sqrt ha,Real.sq_sqrt hb,mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- The four terms of the finite double-large-sieve bound. The square-root
loss in the side lengths has the right sign for an unbalanced Type II block. -/
theorem grid_envelope {F M N : ℝ} (hf : 0< F) (hm : 0≤M) (hn : 0≤N) :
    Real.sqrt F*(Real.sqrt ((1+4096*M/F)*M)*Real.sqrt ((1+4096*N/F)*N)) ≤
      Real.sqrt (F*(M*N))+64*Real.sqrt (M*(M*N))+64*Real.sqrt (N*(M*N))+4096*(M*N)/Real.sqrt F := by
  let A := F*(M*N)
  let B := 4096*(M*(M*N))
  let C := 4096*(N*(M*N))
  let D := (4096*(M*N))^2/F
  have hA : 0≤A := by dsimp only [A];positivity
  have hB : 0≤B := by dsimp only [B];positivity
  have hC : 0≤C := by dsimp only [C];positivity
  have hD : 0≤D := by dsimp only [D];positivity
  calc
    _ = Real.sqrt (A+B+C+D) := by
      rw [←Real.sqrt_mul (show 0≤(1+4096*M/F)*M by positivity),←Real.sqrt_mul hf.le]
      congr 1;dsimp only [A,B,C,D];field_simp;ring
    _ ≤ Real.sqrt A+Real.sqrt B+Real.sqrt C+Real.sqrt D := by
      linarith only [sqrt_split hA hB,sqrt_split (add_nonneg hA hB) hC,sqrt_split (add_nonneg (add_nonneg hA hB) hC) hD]
    _ = _ := by
      dsimp only [A,B,C,D]
      rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4096),Real.sqrt_mul (by norm_num : (0:ℝ)≤4096),
        Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (by positivity)]
      norm_num

theorem sample_width_bounds {P M N β : ℝ} (hm : 0< M) (hn : 0< N) (hsc : 2*M*N=P) :
    1+P^4*|β|≤2*(sampleWidth β M N:ℝ) ∧ (sampleWidth β M N:ℝ)≤32^4*(1+P^4*|β|) := by
  let x := |β| *((8*M)*(8*N))^4
  have hx : 0≤x := by dsimp only [x];positivity
  have hx' : x=32^4*(P^4*|β|) := by dsimp only [x];rw [←hsc];ring
  have h₁ := Nat.floor_le hx
  have h₂ := Nat.lt_floor_add_one x
  change 1+P^4*|β|≤2*((⌊x⌋₊+1:ℕ):ℝ) ∧ ((⌊x⌋₊+1:ℕ):ℝ)≤_
  push_cast;constructor <;> nlinarith only [h₁,h₂,hx',Nat.cast_nonneg (α:=ℝ) ⌊x⌋₊]

/-- With Hq ≪ P^(1/3) and side lengths at most 4P^(5/6), every term other
than the damped rational contribution is at most a constant times P^(11/12). -/
theorem narrow_envelope {P M N β q : ℝ} (hp : 1≤P) (hm : 0< M) (hn : 0< N)
    (hq : 1≤q) (hsc : 2*M*N=P) (hs : q*(1+P^4*|β|)≤2*P^(1/3:ℝ))
    (hM : M≤4*P^(5/6:ℝ)) (hN : N≤4*P^(5/6:ℝ)) :
    let H := (sampleWidth β M N:ℝ)
    Real.sqrt q*Real.sqrt H*
      (Real.sqrt ((1+4096*M/H/q)*M)*Real.sqrt ((1+4096*N/H/q)*N)) ≤
      100000*(P^(11/12:ℝ)+P/Real.sqrt (q*(1+P^4*|β|))) := by
  let H := (sampleWidth β M N:ℝ)
  let F := q*H
  let Z := q*(1+P^4*|β|)
  have hp₀ := zero_lt_one.trans_le hp
  have hq₀ := zero_lt_one.trans_le hq
  have hH : 0< H := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hf : 0< F := mul_pos hq₀ hH
  have hz : 0< Z := by dsimp only [Z];positivity
  obtain ⟨hlo,hhi⟩ := sample_width_bounds (β:=β) hm hn hsc
  have hF₁ : Z≤2*F := by dsimp only [Z,F];nlinarith only [mul_le_mul_of_nonneg_left hlo hq₀.le]
  have hF₂ : F≤32^4*(2*P^(1/3:ℝ)) := by
    dsimp only [F]
    nlinarith only [mul_le_mul_of_nonneg_left hhi hq₀.le,hs]
  have h₁ : M*N≤P := by nlinarith only [hsc,mul_nonneg hm.le hn.le]
  have pow₁ : P^(1/3:ℝ)*P=(P^(2/3:ℝ))^2 := by
    conv_lhs => rhs;rw [←Real.rpow_one P]
    rw [←Real.rpow_add hp₀,←Real.rpow_mul_natCast hp₀.le];norm_num
  have pow₂ : P^(5/6:ℝ)*P=(P^(11/12:ℝ))^2 := by
    conv_lhs => rhs;rw [←Real.rpow_one P]
    rw [←Real.rpow_add hp₀,←Real.rpow_mul_natCast hp₀.le];norm_num
  have he₁ : Real.sqrt (F*(M*N))≤2048*P^(11/12:ℝ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp
      (by norm_num : (2/3:ℝ)≤11/12)) (by norm_num : (0:ℝ)≤2048))
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hh := mul_le_mul hF₂ h₁ (mul_nonneg hm.le hn.le) (by positivity)
    nlinarith only [hh,pow₁,sq_nonneg (P^(2/3:ℝ))]
  have he₂ (K : ℝ) (hk : K≤4*P^(5/6:ℝ)) : Real.sqrt (K*(M*N))≤2*P^(11/12:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [mul_le_mul hk h₁ (mul_nonneg hm.le hn.le) (by positivity),pow₂]
  have hZ : Real.sqrt Z≤2*Real.sqrt F := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [hF₁,Real.sq_sqrt hf.le,hf]⟩
  have he₄ : (M*N)/Real.sqrt F≤2*(P/Real.sqrt Z) := by
    have hz' := Real.sqrt_pos.mpr hz
    have hf' := Real.sqrt_pos.mpr hf
    rw [←mul_div_assoc,div_le_div_iff₀ hf' hz']
    nlinarith only [mul_le_mul h₁ hZ (Real.sqrt_nonneg _) hp₀.le]
  have hbase := grid_envelope hf hm.le hn.le
  change _≤100000*(P^(11/12:ℝ)+P/Real.sqrt Z)
  have heq (K : ℝ) : 4096*K/H/q=4096*K/F := by dsimp only [F];field_simp
  rw [←Real.sqrt_mul hq₀.le,heq,heq]
  apply hbase.trans
  rw [mul_div_assoc]
  calc _ ≤ 2048*P^(11/12:ℝ)+64*(2*P^(11/12:ℝ))+64*(2*P^(11/12:ℝ))+4096*(2*(P/Real.sqrt Z)) := by
         gcongr <;> first | exact he₁ | exact he₂ M hM | exact he₂ N hN | exact he₄
       _ ≤ _ := by linarith only [Real.rpow_nonneg hp₀.le (11/12:ℝ),div_nonneg hp₀.le (Real.sqrt_nonneg Z)]

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset Comparison AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical
noncomputable section

/-- A dyadic Type II sum on the narrow arcs, with the exact row interval
depending on the column, coprimality on both sides, and ℓ² coefficient costs. -/
theorem narrow_typeII {ε : ℝ} (hε : 0< ε) :
    ∃ C : ℝ,0< C ∧ ∀ (q a : ℕ) [NeZero q] {P M N α K : ℝ} (X : ℕ)
      (S T : Finset ℕ) (u v : ℕ → ℂ) (lo hi : ℕ → ℕ),
      1≤P → 0< M → 0< N → 2*M*N=P → a.Coprime q → 0≤K →
      height P α a q≤2*P^(1/3:ℝ) → M≤4*P^(5/6:ℝ) → N≤4*P^(5/6:ℝ) →
      (∀ m ∈ S,M≤ m ∧ (m:ℝ)≤4*M ∧ m.Coprime q ∧ m≤X) →
      (∀ n ∈ T,N≤ n ∧ (n:ℝ)≤4*N ∧ n.Coprime q ∧ lo n≤X ∧ hi n≤X) →
      (∑ m ∈ S,‖u m‖^2)≤M*K^2 → (∑ n ∈ T,‖v n‖^2)≤N*K^2 →
      ‖∑ m ∈ S,∑ n ∈ T,if m∈Ioc (lo n) (hi n) then u m*v n*e (α*((m:ℝ)*n)^4) else 0‖ ≤
        ((Nat.log 2 X+2:ℕ):ℝ)^2*C*(q:ℝ)^ε*K^2*(P^(11/12:ℝ)+P/Real.sqrt (height P α a q)) := by
  obtain ⟨C,hC,h⟩ := narrow_quartic_grid hε
  refine ⟨100000*C,by positivity,?_⟩
  intro q a hq P M N α K X S T u v lo hi hp hm hn hsc hc hK hz hM hN hS hT hU hV
  let β := α-(a:ℝ)/q
  let H := (sampleWidth β M N:ℝ)
  let L := 1+4096*M/H/q
  let J := 1+4096*N/H/q
  let Z := height P α a q
  let j := Nat.log 2 X+1
  have hq' : 0<(q:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hH : 0< H := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hL : 0≤L := by dsimp only [L];positivity
  have hJ : 0≤J := by dsimp only [J];positivity
  have hh := h q a P M N β S T u v hc hm hn hsc
    (fun m h => ⟨(hS m h).1,(hS m h).2.1,(hS m h).2.2.1⟩)
    (fun n h => ⟨(hT n h).1,(hT n h).2.1,(hT n h).2.2.1⟩)
  have hx : (a:ℝ)/q+β=α := by dsimp only [β];ring
  rw [hx] at hh
  have hpow := Nat.lt_pow_succ_log_self (by decide : 1<2) X
  have hmask := interval_mask hh j id lo hi
    (fun m hm => (hS m hm).2.2.2.trans_lt hpow) (fun n hn => (hT n hn).2.2.2.1.trans_lt hpow)
    (fun n hn => (hT n hn).2.2.2.2.trans_lt hpow)
  have hres := hmask (fun _ => 1) (fun _ => 1) (by simp) (by simp)
  simp only [Comparison.box,Comparison.restrict,id_eq,one_mul,mem_Ioc] at hres ⊢
  apply hres.trans
  have hs (Y A E : ℝ) (hY : 0≤Y) (hA : 0≤A) (h : E≤Y*K^2) :
      Real.sqrt (A*E)≤Real.sqrt (A*Y)*K := by
    calc _≤Real.sqrt (A*(Y*K^2)) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h hA)
         _=_ := by rw [←mul_assoc,Real.sqrt_mul (mul_nonneg hA hY),Real.sqrt_sq hK]
  have hb := mul_le_mul (hs M L _ hm.le hL hU) (hs N J _ hn.le hJ hV) (Real.sqrt_nonneg _) (by positivity)
  have hen := narrow_envelope (β:=β) hp hm hn (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) hsc hz hM hN
  have hqp : (q:ℝ)^(1/2+ε)=Real.sqrt q*(q:ℝ)^ε := by rw [Real.rpow_add hq',Real.sqrt_eq_rpow]
  let Y := P^(11/12:ℝ)+P/Real.sqrt Z
  change ((j+1:ℕ):ℝ)^2*(C*(q:ℝ)^(1/2+ε)*Real.sqrt H*(Real.sqrt (L*_)*Real.sqrt (J*_)))≤_
  rw [hqp]
  calc _ ≤ ((j+1:ℕ):ℝ)^2*(C*(Real.sqrt q*(q:ℝ)^ε)*Real.sqrt H*
      ((Real.sqrt (L*M)*K)*(Real.sqrt (J*N)*K))) := by gcongr
       _ = (((j+1:ℕ):ℝ)^2*C*(q:ℝ)^ε*K^2)*
         (Real.sqrt q*Real.sqrt H*(Real.sqrt (L*M)*Real.sqrt (J*N))) := by ring
       _ ≤ (((j+1:ℕ):ℝ)^2*C*(q:ℝ)^ε*K^2)*(100000*Y) := mul_le_mul_of_nonneg_left hen (by positivity)
       _ = _ := by dsimp only [j,Y,Z];ring

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset Vaughan ArithmeticFunction AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical
noncomputable section

/-- The large-factor Vaughan rectangle with its actual coefficients and product
cutoffs. Both factors exceed P^(1/6); hence the longer one has length at most
2P^(5/6), leaving room in the square-root error. -/
theorem narrow_vaughan_III {ε : ℝ} (hε : 0< ε) :
    ∃ C : ℝ,0< C ∧ ∀ (q a : ℕ) [NeZero q] {P α : ℝ} {B : ℕ},
      4096≤P → (B:ℝ)≤2*P → ⌊P⌋₊≤B → a.Coprime q → height P α a q≤2*P^(1/3:ℝ) →
      let R := ⌊P^(1/6:ℝ)⌋₊
      ‖unitBlock q ⌊P⌋₊ B (fun m => if R< m then lambdaOne R m else 0)
        (fun n => if R<n then vonMangoldt n else 0) (fun n => e (α*(n:ℝ)^4))‖ ≤
        ((Nat.log 2 B+2:ℕ):ℝ)^3*C*(q:ℝ)^ε*(1+Real.log (2*P))^4*(P^(11/12:ℝ)+P/Real.sqrt (height P α a q)) := by
  obtain ⟨C,hC,h⟩ := narrow_typeII hε
  refine ⟨16*C,by positivity,?_⟩
  intro q a hq P α B hp hB hab hc hz
  let R := ⌊P^(1/6:ℝ)⌋₊
  let L := 1+Real.log (2*P)
  let K := 4*L^2
  let Z := height P α a q
  let Y := P^(11/12:ℝ)+P/Real.sqrt Z
  let E := ((Nat.log 2 B+2:ℕ):ℝ)^2*C*(q:ℝ)^ε*K^2*Y
  have hp₁ : 1≤P := by linarith
  have hp₀ := zero_lt_one.trans_le hp₁
  have hL : 1≤L := by dsimp only [L];linarith only [Real.log_nonneg (by linarith : 1≤2*P)]
  have hE : 0≤E := by dsimp only [E,Y,K];positivity
  have hR : 0< R := Nat.floor_pos.mpr (Real.one_le_rpow hp₁ (by norm_num))
  have hRp : P^(1/6:ℝ)<(R:ℝ)+1 := Nat.lt_floor_add_one _
  have hprod : P^(5/6:ℝ)*P^(1/6:ℝ)=P := by rw [←Real.rpow_add hp₀];norm_num
  have hK : 0≤K := by dsimp only [K];positivity
  dsimp only
  rw [unit_typeIII_rectangle]
  apply (rectangle_dyadic_bound α _ _ hE hR ?_).trans
  · have hh : ((Nat.log 2 B+1:ℕ):ℝ)≤(Nat.log 2 B+2:ℕ) := by exact_mod_cast (by omega : Nat.log 2 B+1≤Nat.log 2 B+2)
    calc _≤((Nat.log 2 B+2:ℕ):ℝ)*E := mul_le_mul_of_nonneg_right hh hE
         _=_ := by dsimp only [E,K,L,Y,Z];ring
  intro m u hm hmu hcut
  let N := P/(2*(m:ℝ))
  let S := (Ioc m u).filter (fun i => i.Coprime q)
  let W := Ioc (max R (⌊P⌋₊/u)) (min B (B/(m+1)))
  let T := W.filter (fun i => i.Coprime q)
  have hm₀ := hR.trans_le hm
  have hm' := Nat.cast_pos (α:=ℝ).mpr hm₀
  have hN : 0< N := div_pos hp₀ (by positivity)
  have hsc : 2*(m:ℝ)*N=P := by dsimp only [N];field_simp
  have hum := hcut.trans (min_le_right ..)
  have hub := hcut.trans (min_le_left ..)
  have hT (n : ℕ) (hw : n∈W) : N<(n:ℝ) ∧ (n:ℝ)≤4*N := vaughan_columns hm₀ hmu hum hB hw
  have hT' (n : ℕ) (hw : n∈W) : n∈Ioc 0 B := mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp hw).1,(mem_Ioc.mp hw).2.trans (min_le_left ..)⟩
  rw [filtered_bilinear]
  change ‖∑ i ∈ S,∑ n ∈ T,_‖≤E
  by_cases ht : T.Nonempty
  · obtain ⟨n,hn⟩ := ht
    have hnW := (mem_filter.mp hn).1
    have hnb' : R<n := (le_max_left ..).trans_lt (mem_Ioc.mp hnW).1
    have hnb : P^(1/6:ℝ)<n := (Nat.floor_lt (Real.rpow_nonneg hp₀.le _)).mp hnb'
    have hnupper := (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mp ((mem_Ioc.mp hnW).2.trans (min_le_right ..))
    have hmn : (m:ℝ)*n≤2*P := by
      have hh := (Nat.cast_le (α:=ℝ)).mpr ((Nat.mul_le_mul_left n (Nat.le_succ m)).trans hnupper)
      rw [Nat.cast_mul] at hh
      calc _=(n:ℝ)*m := mul_comm ..
           _≤_ := hh.trans hB
    have hscaleM : (m:ℝ)≤4*P^(5/6:ℝ) := by
      apply (mul_le_mul_iff_of_pos_right (Real.rpow_pos_of_pos hp₀ (1/6:ℝ))).mp
      rw [mul_assoc,hprod]
      linarith only [(mul_le_mul_of_nonneg_left hnb.le hm'.le).trans hmn,hp₀]
    have hscaleN : N≤4*P^(5/6:ℝ) := by
      have hmR := Nat.cast_le (α:=ℝ).mpr hm
      have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast (Nat.succ_le_of_lt hm₀)
      have hhalf : P^(1/6:ℝ)≤2*(m:ℝ) := by linarith only [hRp,hmR,hm₁]
      apply (div_le_iff₀ (by positivity : 0<2*(m:ℝ))).mpr
      linarith only [mul_le_mul_of_nonneg_left hhalf (Real.rpow_nonneg hp₀.le (5/6:ℝ)),hprod,hp₀]
    obtain ⟨hrow,hcol⟩ := vaughan_coefficients hp₁ hmu hum ((Nat.cast_le.mpr hub).trans hB) hB R R
      (a:=lambdaOne R) (b:=vonMangoldt) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inr rfl)))
    have hsE : (∑ i ∈ S,‖(lambdaOne R i:ℂ)‖^2)≤(m:ℝ)*K^2 := by
      apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans (hrow.trans ?_)
      dsimp only [K];push_cast
      have hh := mul_le_mul_of_nonneg_left hL (pow_nonneg (zero_le_one.trans hL) 3)
      change 2*(m:ℝ)*L^3 ≤ (m:ℝ)*(4*L^2)^2
      nlinarith only [mul_le_mul_of_nonneg_left hh hm'.le,mul_nonneg hm'.le (pow_nonneg (zero_le_one.trans hL) 4)]
    have htE : (∑ i ∈ T,‖(vonMangoldt i:ℂ)‖^2)≤N*K^2 := by
      have hsub : T⊆Ioc 0 ⌊4*N⌋₊ := by
        intro i hi
        have hw := (mem_filter.mp hi).1
        exact mem_Ioc.mpr ⟨(mem_Ioc.mp (hT' i hw)).1,(Nat.le_floor_iff (by positivity)).mpr (hT i hw).2⟩
      have hcard : (T.card:ℝ)≤4*N := by
        have hh := card_le_card hsub
        rw [Nat.card_Ioc,Nat.sub_zero] at hh
        exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (by positivity))
      calc _≤∑ _i ∈ T,L^2 := sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hcol i (hT' i (mem_filter.mp hi).1)) 2
           _≤_ := by
             rw [sum_const,nsmul_eq_mul]
             apply (mul_le_mul_of_nonneg_right hcard (sq_nonneg L)).trans
             dsimp only [K]
             have hh := pow_le_pow_left₀ (by norm_num) hL 2
             nlinarith only [mul_le_mul_of_nonneg_left (show 1≤L^2 by simpa using hh) (mul_nonneg hN.le (sq_nonneg L)),mul_nonneg hN.le (sq_nonneg (L^2))]
    apply h q a B S T (fun m => (lambdaOne R m:ℂ)) (fun n => (vonMangoldt n:ℂ))
      (fun n => ⌊P⌋₊/n) (fun n => B/n) hp₁ hm' hN hsc hc hK hz hscaleM hscaleN _ _ hsE htE
    · intro i hi
      obtain ⟨hi,hc'⟩ := mem_filter.mp hi
      obtain ⟨hl,hh⟩ := mem_Ioc.mp hi
      exact ⟨by exact_mod_cast hl.le,by exact_mod_cast (by omega : i≤4*m),hc',hh.trans hub⟩
    · intro i hi
      obtain ⟨hw,hc'⟩ := mem_filter.mp hi
      exact ⟨(hT i hw).1.le,(hT i hw).2,hc',(Nat.div_le_self ..).trans hab,Nat.div_le_self ..⟩
  · rw [not_nonempty_iff_eq_empty.mp ht];simp [hE]

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset Vaughan ArithmeticFunction KawadaQuarticMajorArcs AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical
noncomputable section

/-- Removing the logarithmic prime weight after Vaughan's identity on unit
residues costs at most two proper-prime-power mass errors. -/
theorem prime_of_unit_blocks {q A B U : ℕ} (hq : 0< q) (hqA : q≤A) (hA : 2≤A)
    (hab : A≤B) (hU : 1≤U) (hUA : U≤A) (x I₁ I₂ III : ℝ)
    (h₁ : ∀ b∈Icc A B,‖unitBlock q A b (smallMu U) (fun n => Real.log n) (fun n => e (x*(n:ℝ)^4))‖≤I₁)
    (h₂ : ∀ b∈Icc A B,‖unitBlock q A b (lambdaZero U U) (fun _ => 1) (fun n => e (x*(n:ℝ)^4))‖≤I₂)
    (h₃ : ∀ b∈Icc A B,‖unitBlock q A b (fun m => if U< m then lambdaOne U m else 0)
      (fun n => if U<n then vonMangoldt n else 0) (fun n => e (x*(n:ℝ)^4))‖≤III) :
    ‖∑ n ∈ (Ioc A B).filter Nat.Prime,e (x*(n:ℝ)^4)‖≤(I₁+I₂+III+4*Real.sqrt B*Real.log B)/Real.log A := by
  let w (n : ℕ) := e (x*(n:ℝ)^4)
  let E := I₁+I₂+III+2*Real.sqrt B*Real.log B
  have he (n : ℕ) : KawadaWooley.oscillation 3 x (n:ℝ)=w n := by
    rw [oscillation_eq];rfl
  have hp := KawadaWooley.prime_weyl_of_mangoldt 3 A B hA hab x E (by
    intro b hl hh
    have hb := mem_Icc.mpr ⟨hl,hh⟩
    simp_rw [he]
    let D := ∑ n ∈ Ioc A b,(vonMangoldt n:ℂ)*w n
    let W := ∑ n ∈ (Ioc A b).filter (fun n => n.Coprime q),(vonMangoldt n:ℂ)*w n
    have hpow : ‖D-W‖≤2*Real.sqrt B*Real.log B := nonunit_mangoldt_error q A b B hq hqA (by omega) hh w
      (fun n _ => (norm_e _).le)
    have hW : ‖W‖≤I₁+I₂+III := by
      rw [show W=_ from unit_vaughan q U U A b hUA hU w]
      exact (norm_sub_le ..).trans (add_le_add ((norm_sub_le ..).trans (add_le_add (h₁ b hb) (h₂ b hb))) (h₃ b hb))
    have hsum := norm_add_le (D-W) W
    rw [sub_add_cancel] at hsum
    change ‖D‖≤E
    dsimp only [E]
    linarith)
  simp_rw [he] at hp
  apply hp.trans_eq
  dsimp only [E];ring

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset Filter Vaughan ArithmeticFunction KawadaQuarticMajorArcs AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical
noncomputable section

/-- The narrow arcs in the precise envelope used by the fourteen-prime reduction. -/
def narrowPrimeInput (δ : ℝ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∃ c : ℝ, ∀ᶠ P : ℝ in atTop, ∀ (x : ℝ) (a q : ℕ),
    0<q → a.Coprime q → height P x a q≤2*P^(1/3:ℝ) →
    ‖primeBlock P x‖ ≤ C*(P^(23/24+δ)+(q:ℝ)^δ*P*(Real.log P)^c/Real.sqrt (height P x a q))

/-- Joining the Type I interval sums and the finite hybrid-grid Type II estimate,
then removing the Mangoldt weight, preserves the denominator saving. -/
theorem narrow_prime_of_typeI {δ : ℝ} (hδ : 0<δ) {j : ℕ} (hI : unitTypeIInput δ j) :
    narrowPrimeInput δ := by
  obtain ⟨D,hD,hI⟩ := hI
  obtain ⟨C,hC,hIII⟩ := narrow_vaughan_III hδ
  let k := max j 7
  let K := 2*D+8*C+16
  have hK : 0<K := by dsimp only [K];positivity
  refine ⟨K*3^k,by positivity,k,?_⟩
  filter_upwards [hI,normalize_narrow hδ.le hK.le k,eventually_ge_atTop (4096:ℝ)] with P hI hn hp x a q hq hc hH
  letI : NeZero q := ⟨hq.ne'⟩
  let R := ⌊P^(1/6:ℝ)⌋₊
  let B := ⌊2*P⌋₊
  let A := ⌊P⌋₊
  let L := 1+Real.log (2*P)
  let H := height P x a q
  let Y := P^(11/12:ℝ)+P/Real.sqrt H
  let F := (q:ℝ)^δ*L^k*Y
  have hp₁ : 1≤P := by linarith
  have hp₀ := zero_lt_one.trans_le hp₁
  have hq' : 1≤(q:ℝ) := by exact_mod_cast hq
  have hqH : (q:ℝ)≤H := le_mul_of_one_le_right (Nat.cast_nonneg _) (le_add_of_nonneg_right (by positivity))
  have htwo : 2*P^(1/3:ℝ)≤P := by
    have h₂ : 2≤P^(2/3:ℝ) := by
      calc _ ≤ (8:ℝ)^(1/3:ℝ) := by rw [show (8:ℝ)=(2:ℝ)^(3:ℕ) by norm_num,←Real.rpow_natCast_mul (by norm_num)];norm_num
           _ ≤ P^(2/3:ℝ) := (Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)).trans
            (Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num))
    calc _ ≤ P^(2/3:ℝ)*P^(1/3:ℝ) := by gcongr
         _ = _ := by rw [←Real.rpow_add hp₀];norm_num
  have hqP := hqH.trans (hH.trans htwo)
  have hAB : A≤B := Nat.floor_le_floor (by linarith)
  have hB : (B:ℝ)≤2*P := Nat.floor_le (by linarith)
  have hA₄ : 4≤A := (Nat.le_floor_iff hp₀.le).mpr (by norm_num;linarith)
  have hlogA : 1≤Real.log A :=
    calc _ ≤ Real.log (2*2) := by rw [Real.log_mul (by norm_num) (by norm_num)];linarith only [Real.log_two_gt_d9]
         _ ≤ Real.log A := Real.log_le_log (by norm_num) (by exact_mod_cast hA₄)
  have hL : 1≤L := by dsimp only [L];linarith only [Real.log_nonneg (by linarith : 1≤2*P)]
  have hY : 0≤Y := by dsimp only [Y];positivity
  have hF : 0≤F := by dsimp only [F];positivity
  have hW := Real.one_le_rpow hq' hδ.le
  have hjk : L^j≤L^k := pow_le_pow_right₀ hL (le_max_left ..)
  have h7k : L^7≤L^k := pow_le_pow_right₀ hL (le_max_right ..)
  have hFK : P^(11/12:ℝ)≤Y := le_add_of_nonneg_right (by positivity)
  have hLk : L≤L^k := by simpa only [pow_one] using pow_le_pow_right₀ hL (show 1≤k by dsimp only [k];omega)
  have hR₁ : 1≤R := Nat.floor_pos.mpr (Real.one_le_rpow hp₁ (by norm_num))
  have hRA : R≤A := Nat.floor_le_floor (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp₁ (show (1/6:ℝ)≤1 by norm_num))
  have h1 (b : ℕ) (hb : b∈Icc A B) :=
    hI x a q b hc (mem_Icc.mp hb).1 ((Nat.cast_le.mpr (mem_Icc.mp hb).2).trans hB) hH
  have hIf : D*(q:ℝ)^δ*L^j*Y≤D*F := by dsimp only [F];rw [←mul_assoc,←mul_assoc];gcongr
  have h3 (b : ℕ) (hb : b∈Icc A B) := hIII q a (P:=P) (B:=b) (α:=x) hp
    ((Nat.cast_le.mpr (mem_Icc.mp hb).2).trans hB) (mem_Icc.mp hb).1 hc hH
  have hIII' (b : ℕ) (hb : b∈Icc A B) : ((Nat.log 2 b+2:ℕ):ℝ)^3*C*(q:ℝ)^δ*L^4*Y≤8*C*F := by
    have hb' := binary_count_le hp₁ ((Nat.cast_le.mpr (mem_Icc.mp hb).2).trans hB)
    calc _ ≤ (2*L)^3*C*(q:ℝ)^δ*L^4*Y := by gcongr
         _ = 8*C*((q:ℝ)^δ*L^7*Y) := by ring
         _ ≤ _ := by dsimp only [F];gcongr
  have hsqrt : Real.sqrt B≤2*P^(11/12:ℝ) := by
    calc _ ≤ Real.sqrt (4*P) := Real.sqrt_le_sqrt (by linarith)
         _ = 2*P^(1/2:ℝ) := by rw [Real.sqrt_mul (by norm_num),Real.sqrt_eq_rpow P];norm_num
         _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp₁ (show (1/2:ℝ)≤11/12 by norm_num)) (by norm_num)
  have hlogB : Real.log B≤L := by
    have hbpos := Nat.cast_pos (α:=ℝ).mpr (show 0<B by omega)
    dsimp only [L];linarith only [Real.log_le_log hbpos hB]
  have hextra : 4*Real.sqrt B*Real.log B ≤ 16*F := by
    calc _ ≤ 4*(2*P^(11/12:ℝ))*L := by gcongr
         _ ≤ 8*L^k*Y := by rw [show 4*(2*P^(11/12:ℝ))*L=8*L*P^(11/12:ℝ) by ring];gcongr
         _ ≤ 8*((q:ℝ)^δ*L^k*Y) := by nlinarith only [mul_le_mul_of_nonneg_right hW (mul_nonneg (pow_nonneg (zero_le_one.trans hL) k) hY)]
         _ ≤ 16*F := by change 8*F≤_;linarith
  have hb := prime_of_unit_blocks hq ((Nat.le_floor_iff hp₀.le).mpr hqP) (by omega : 2≤A) hAB hR₁ hRA x
    (D*F) (D*F) (8*C*F) (fun b hb => (h1 b hb).1.trans hIf) (fun b hb => (h1 b hb).2.trans hIf)
    (fun b hb => (h3 b hb).trans (hIII' b hb))
  rw [primeBlock_eq_sum]
  simp_rw [oscillation_eq]
  apply hb.trans
  apply le_trans ((div_le_iff₀ (zero_lt_one.trans_le hlogA)).mpr (show _≤K*F*Real.log A from
    (by unfold K;linarith only [hextra] : _≤K*F).trans (le_mul_of_one_le_right (mul_nonneg hK.le hF) hlogA)))
  exact (by simpa only [F,Y,L,H,mul_assoc] using hn q H (Nat.cast_nonneg _) hqP)

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Filter KawadaQuarticMajorArcs
noncomputable section

/-- The remaining prime estimate on arcs of height at least P^(1/3).
The rational approximants have the scale used by the sieve bounds. -/
def farPrimeInput (δ : ℝ) : Prop :=
  ∃ C : ℝ,0<C ∧ ∀ᶠ P : ℝ in atTop, ∀ (x : ℝ) (a q : ℕ),
    0≤x → 0<q → a.Coprime q → (q:ℝ)≤P^(47/21:ℝ) →
    |(q:ℝ)*x-a|<1/P^(47/21:ℝ) → P^(1/3:ℝ)≤height P x a q →
    ‖primeBlock P x‖≤C*P^(23/24+δ)

/-- The narrow and far estimates cover every improved rational approximant. -/
theorem needed_of_narrow_far {δ : ℝ} (hn : narrowPrimeInput δ) (hf : farPrimeInput δ) :
    neededInput δ := by
  obtain ⟨A,hA,c,hn⟩ := hn
  obtain ⟨B,hB,hf⟩ := hf
  refine ⟨A+B,by positivity,c,?_⟩
  filter_upwards [hn,hf,eventually_gt_atTop (1:ℝ)] with P hn hf hp x a q hx hq hc hQ he _
  have hq0 := Nat.cast_pos (α:=ℝ).mpr hq
  have hphase : |(q:ℝ)*x-a|=(q:ℝ)*|x-(a:ℝ)/q| := by
    calc _=|(q:ℝ)*(x-(a:ℝ)/q)| := by congr 1;field_simp
         _=_ := by rw [abs_mul,abs_of_pos hq0]
  have hH : (q:ℝ)+P^4*|(q:ℝ)*x-a|=height P x a q := by rw [hphase];unfold height;ring
  rw [hH]
  let W := (q:ℝ)^δ*P*(Real.log P)^c/Real.sqrt (height P x a q)
  have hw : 0≤W := by dsimp only [W];positivity [Real.log_pos hp]
  have hy := Real.rpow_nonneg (zero_le_one.trans hp.le) (23/24+δ)
  change ‖primeBlock P x‖≤(A+B)*(P^(23/24+δ)+W)
  by_cases hz : height P x a q≤2*P^(1/3:ℝ)
  · exact (hn x a q hq hc hz).trans (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hy hw))
  · have hh : P^(1/3:ℝ)≤height P x a q := by linarith only [lt_of_not_ge hz,Real.rpow_nonneg (zero_le_one.trans hp.le) (1/3:ℝ)]
    exact (hf x a q hx hq hc hQ he hh).trans
      (mul_le_mul (by linarith) (le_add_of_nonneg_right hw) hy (by positivity))

end
end KawadaWooley.QuarticKumchev
end
