import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.FiniteMajorComparison
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.FrozenMaskedWitness
import Mathlib.Tactic.FieldSimp
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.CompletePrincipal
import Mathlib.Tactic.Ring

open MeasureTheory Finset AnalyticNumberTheory.AdditiveNumberTheory
open scoped Interval
namespace SignedArcs

theorem grown_annulus_finite_compare
    (S W : ℝ → ℂ) (hS : Continuous S) (hW : Continuous W) (hp : Function.Periodic S 1)
    (m : ℕ → ℂ) (n : ℤ) (Q : ℕ) {X K E C : ℝ}
    (hX : 0<X) (hK : 0<K) (hsep : 2*K<X) (hwide : 4*K^2<X)
    (hQ : (Q:ℝ)≤K) (hwidth : (Q:ℝ)^2≤2*K)
    (hE : 0≤E) (hC : 0≤C) (hc : ∀ v, ‖W v‖≤C)
    (hm : ∀ q : ℕ, 1≤q → (q:ℝ)≤K → ‖m q‖≤1)
    (happrox : ∀ q : ℕ, 1≤q → (q:ℝ)≤K → ∀ a∈coprimeResidues q,
      ∀ t∈Set.Icc ((a:ℝ)/q-2*K/((q:ℝ)*X)) ((a:ℝ)/q+2*K/((q:ℝ)*X)),
      ‖S t-m q*((X:ℂ)*W (X*(t-(a:ℝ)/q)))‖≤E) :
    let A := principalCoefficient m n
    let Core := (∑ q∈Icc 1 ⌊K⌋₊, A q*windowKernel W X n (2*K/(q:ℝ))) -
      (∑ q∈Icc 1 Q, A q*windowKernel W X n (Q:ℝ))
    ‖grownAnnulus S (smallArc X Q) (grownArc X K) n-(X:ℂ)*Core‖≤
      2*(E*(2*(X*C)+E)*(4*K^2/X)) := by
  dsimp only
  let f : ℝ → ℂ := fun t => S t^2*e (-(n:ℝ)*t)
  let U := Set.Ioc (0:ℝ) 1
  let old := smallArc X Q
  let grown := grownArc X K
  have hOld : MeasurableSet old := measurable_indexed_arcs (·≤Q) (fun _ => (Q:ℝ)/X)
  have hsub : old ⊆ grown := fun _ hx => frozen_small_arc_subset_enlarged hX hQ hwidth hx
  have hf : Continuous f := (hS.pow 2).mul
    (continuous_e.comp (continuous_const.mul continuous_id))
  have hfi : IntegrableOn f (U ∩ grown) :=
    hf.integrableOn_Icc.mono_set (Set.inter_subset_left.trans Set.Ioc_subset_Icc_self)
  have hi := integral_inter_add_sdiff hOld hfi
  have he1 : (U∩grown)∩old = U∩old := by
    ext t
    simp only [Set.mem_inter_iff]
    constructor
    · rintro ⟨⟨hu,_⟩,ho⟩; exact ⟨hu,ho⟩
    · rintro ⟨hu,ho⟩; exact ⟨⟨hu,hsub ho⟩,ho⟩
  have he2 : (U∩grown) \ old = (U \ old) ∩ grown := by
    ext t; simp only [Set.mem_inter_iff,Set.mem_sdiff]; tauto
  rw [he1,he2] at hi
  have hue : grownAnnulus S old grown n = (∫ t in U∩grown, f t)-(∫ t in U∩old, f t) := by
    change (∫ t in (U \ old) ∩ grown, f t) = _
    exact eq_sub_of_add_eq' hi
  have hRg {q : ℕ} (hq : 1≤q) :
      0≤2*K/((q:ℝ)*X) ∧ 2*K/((q:ℝ)*X)<1/(q:ℝ) := by
    have hqr : (0:ℝ)<q := by exact_mod_cast hq
    refine ⟨by positivity, (div_lt_div_iff₀ (mul_pos hqr hX) hqr).2 ?_⟩
    simpa only [one_mul,mul_comm X (q:ℝ)] using mul_lt_mul_of_pos_right hsep hqr
  have hRs {q : ℕ} (hq : 1≤q) (hqQ : q≤Q) : (Q:ℝ)/X≤2*K/((q:ℝ)*X) := by
    have hqr : (0:ℝ)<q := by exact_mod_cast hq
    have hq' : (q:ℝ)≤Q := by exact_mod_cast hqQ
    apply (div_le_div_iff₀ hX (mul_pos hqr hX)).2
    have hh := (mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg Q)).trans
      (by simpa only [pow_two] using hwidth)
    nlinarith only [mul_le_mul_of_nonneg_right hh hX.le]
  have hG := finite_major_comparison ⌊K⌋₊ (fun q => 2*K/((q:ℝ)*X)) S W hS hW hp m n
    hX hK (Nat.floor_le hK.le) hwide hE hC hc
    (fun q hq _ => ⟨(hRg hq).1,(hRg hq).2,le_rfl⟩)
    (fun q hq hqK => hm q hq ((Nat.le_floor_iff hK.le).1 hqK))
    (fun q hq => happrox q (mem_Icc.mp hq).1 ((Nat.le_floor_iff hK.le).1 (mem_Icc.mp hq).2))
  have hO := finite_major_comparison Q (fun _ => (Q:ℝ)/X) S W hS hW hp m n
    hX hK hQ hwide hE hC hc
    (fun q hq hqQ => ⟨by positivity,(hRs hq hqQ).trans_lt (hRg hq).2,hRs hq hqQ⟩)
    (fun q hq hqQ => hm q hq ((Nat.cast_le.mpr hqQ).trans hQ))
    (fun q hq a ha t ht => by
      have h := hRs (mem_Icc.mp hq).1 (mem_Icc.mp hq).2
      exact happrox q (mem_Icc.mp hq).1 ((Nat.cast_le.mpr (mem_Icc.mp hq).2).trans hQ)
        a ha t ⟨(sub_le_sub_left h _).trans ht.1,ht.2.trans (add_le_add_right h _)⟩)
  have hgset : {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤⌊K⌋₊ ∧ a≤q ∧ a.Coprime q ∧
      |t-(a:ℝ)/(q:ℝ)|≤2*K/((q:ℝ)*X)} = grown := by
    unfold grown grownArc
    simp_rw [Nat.le_floor_iff hK.le]
  rw [hgset] at hG
  have hwr {q : ℕ} (hq : 1≤q) : X*(2*K/((q:ℝ)*X))=2*K/(q:ℝ) := by
    have hqr : (0:ℝ)<q := by exact_mod_cast hq
    field_simp
  have hG' : ‖(∫ t in U∩grown, f t) -
      (X:ℂ)*(∑ q∈Icc 1 ⌊K⌋₊, principalCoefficient m n q*windowKernel W X n (2*K/(q:ℝ)))‖ ≤
      E*(2*(X*C)+E)*(4*K^2/X) := by
    convert hG using 4
    apply sum_congr rfl
    intro q hq
    rw [hwr (mem_Icc.mp hq).1]
  have hO' : ‖(∫ t in U∩old, f t) -
      (X:ℂ)*(∑ q∈Icc 1 Q, principalCoefficient m n q*windowKernel W X n (Q:ℝ))‖ ≤
      E*(2*(X*C)+E)*(4*K^2/X) := by
    have ho : X*((Q:ℝ)/X)=(Q:ℝ) := by field_simp
    simpa only [ho,U,old,smallArc,f] using hO
  rw [hue,mul_sub,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add hG' hO').trans_eq (by ring))

end SignedArcs
