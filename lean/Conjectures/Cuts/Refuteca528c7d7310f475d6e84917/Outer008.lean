import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer005
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer007
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

section Src079

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ : Type} {K : Type*} [DecidableEq σ] [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {M : σ → ℕ} {g : σ} {x y : Fin 2 → σ} {S : Set (σ → W p s K)}
variable {n : Fin 2 → ℕ} {v : Fin 2 → ℝ} {b t D B : ℕ} {r d e c z ρ : ℝ}
variable {F H : WP (Fin 2) s K}

def WSplit (S : Set (σ → W p s K)) (M : σ → ℕ) (g : σ)
    (x : Fin 2 → σ) (n : Fin 2 → ℕ) (v : Fin 2 → ℝ)
    (b t : ℕ) (r d e z : ℝ) (F : WP (Fin 2) s K) : Prop :=
  ∃ A, WBox p n d A ∧ Deg (scaledWt p v) e A ∧
    JetFactor S M g t r z (X (g,(0:Fin s))^b *
      waeval (p := p) (fun j => wx (x j)) (F-A))

namespace WSplit

theorem low (hf : WBox p n d F) (he : Deg (scaledWt p v) e F) :
    WSplit S M g x n v b t r d e z F := by
  refine ⟨F,hf,he,?_⟩
  rw [sub_self,map_zero,mul_zero]
  exact JetFactor.zero

theorem high (hf : JetFactor S M g t r z (X (g,(0:Fin s))^b *
    waeval (p := p) (fun j => wx (x j)) F)) :
    WSplit S M g x n v b t r d e z F := by
  refine ⟨0,WBox.zero,Deg.zero,?_⟩
  rw [sub_zero]
  exact hf

theorem zero : WSplit S M g x n v b t r d e z 0 := low WBox.zero Deg.zero

theorem add (hf : WSplit S M g x n v b t r d e z F) (hh : WSplit S M g x n v b t r d e z H) :
    WSplit S M g x n v b t r d e z (F+H) := by
  obtain ⟨A,hA,ha,hf'⟩ := hf
  obtain ⟨B,hB,hb,hh'⟩ := hh
  refine ⟨A+B,hA.add hB,ha.add hb,?_⟩
  rw [add_sub_add_comm,map_add,mul_add]
  exact hf'.add hh'

theorem sum {ι : Type*} {u : Finset ι} {Q : ι → WP (Fin 2) s K}
    (hQ : ∀ j ∈ u, WSplit S M g x n v b t r d e z (Q j)) :
    WSplit S M g x n v b t r d e z (∑ j ∈ u, Q j) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert j u hj ih =>
    rw [Finset.sum_insert hj]
    exact add (hQ _ (Finset.mem_insert_self _ _)) (ih (fun a ha => hQ _ (Finset.mem_insert_of_mem ha)))

end WSplit

omit [NeZero s] in
theorem WBox.waeval_axes (hf : WBox p n d F) (hd : 0 ≤ d)
    (hx : Function.Injective x) (hm : ∀ j, n j ≤ M (x j)) :
    WBox p M d (waeval (p := p) (fun j => wx (R := K) (x j)) F) := by
  simpa only [map_zero,sub_zero] using hf.embed hd hx hm (fun _ => 0)

variable [CharP K p]

theorem wSplit_term (x y : Fin 2 → σ) (g : σ) (M : σ → ℕ) (n : Fin 2 → ℕ)
    (hx : Function.Injective x) (hm : ∀ i, n i ≤ M (x i)) (hg : 1 ≤ M g)
    (hy : ∀ i, 1 ≤ M (y i)) (v : Fin 2 → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hc : ∀ i, v i*n i ≤ c)
    (b t D : ℕ) {j k : ℕ} (hj : j ≤ D) (hk : k ≤ D)
    (hF : WBox p n ((D+2:ℝ)*(((p:ℝ)^(s-1)))) F)
    (he : Deg (scaledWt p v) ((ρ*D+2*c)*(((p:ℝ)^(s-1)))) F) :
    WSplit (wCenters p s K x g y n) M g x n v (b*(p^(s-1))) (t*(p^(s-1))) ((((p:ℝ)^(s-1)))/2)
      ((3*D+2:ℝ)*(((p:ℝ)^(s-1)))) ((ρ*D+(↑(t-b)+2)*c)*(((p:ℝ)^(s-1)))) ((5*D+b+2:ℝ)*(((p:ℝ)^(s-1))))
      ((wAxisChunk K s 0 (n 0) (p^(s-1)))^j * (wAxisChunk K s 1 (n 1) (p^(s-1)))^k * F) := by
  have hcap : 0 ≤ c := (mul_nonneg (hv 0) (Nat.cast_nonneg _)).trans (hc 0)
  have hP : 0 ≤ (((p:ℝ)^(s-1))) := by positivity
  by_cases h : b+j+k < t
  · apply WSplit.low
    · have h₀ := (wAxisChunk_box (K:=K) (p:=p) (s:=s) n 0 (p^(s-1))).pow j
      have h₁ := (wAxisChunk_box (K:=K) (p:=p) (s:=s) n 1 (p^(s-1))).pow k
      refine ((h₀.mul h₁).mul hF).mono ?_
      push_cast
      have hsum : (j:ℝ)+k ≤ 2*D := by exact_mod_cast (show j+k ≤ 2*D from by omega)
      linarith [mul_le_mul_of_nonneg_right hsum hP]
    · have h₀ := (wAxisChunk_deg_scaledWt (K:=K) (p:=p) (s:=s) n 0 (p^(s-1)) v (hv 0) (hc 0)).pow j
      have h₁ := (wAxisChunk_deg_scaledWt (K:=K) (p:=p) (s:=s) n 1 (p^(s-1)) v (hv 1) (hc 1)).pow k
      refine ((h₀.mul h₁).mul he).mono ?_
      rw [Nat.cast_pow]
      have hsum : (j:ℝ)+k ≤ ↑(t-b) := by exact_mod_cast (show j+k ≤ t-b from by omega)
      linarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hcap hP)]
  · apply WSplit.high
    rw [map_mul,map_mul,map_pow,map_pow]
    have h₀ := (wAxisChunk_jetFactor (K:=K) (p:=p) (s:=s) x y g n M 0 (hy 0)).pow j
    have h₁ := (wAxisChunk_jetFactor (K:=K) (p:=p) (s:=s) x y g n M 1 (hy 1)).pow k
    have h₂ := (h₀.mul h₁).mul_right (hF.waeval_axes (by positivity) hx hm)
    have ht : t*(p^(s-1)) ≤ b*(p^(s-1))+((p^(s-1))*j+(p^(s-1))*k) := by
      calc
        _ ≤ (b+j+k)*(p^(s-1)) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    refine ((JetFactor.base_pow _ _ _ _ _).mul_weaken h₂ hg ht).mono ?_ le_rfl
    push_cast
    have hsum : (j:ℝ)+k ≤ 2*D := by exact_mod_cast (show j+k ≤ 2*D from by omega)
    linarith [mul_le_mul_of_nonneg_right hsum hP]

theorem witt_split (x y : Fin 2 → σ) (g : σ) (M : σ → ℕ) (n : Fin 2 → ℕ)
    (hx : Function.Injective x) (hn : ∀ i, 0 < n i)
    (hm : ∀ i, n i ≤ M (x i)) (hg : 1 ≤ M g) (hy : ∀ i, 1 ≤ M (y i))
    (v : Fin 2 → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ ρ) (hc : ∀ i, v i*n i ≤ c)
    (b t D : ℕ) (hF : WBox p n ((D:ℝ)*(((p:ℝ)^(s-1)))) F) :
    WSplit (wCenters p s K x g y n) M g x n v (b*(p^(s-1))) (t*(p^(s-1))) ((((p:ℝ)^(s-1)))/2)
      ((3*D+2:ℝ)*(((p:ℝ)^(s-1)))) ((ρ*D+(↑(t-b)+2)*c)*(((p:ℝ)^(s-1)))) ((5*D+b+2:ℝ)*(((p:ℝ)^(s-1)))) F := by
  have hF' : WBox p n ((D:ℝ)*(((p^(s-1)):ℕ):ℝ)) F := by simpa only [Nat.cast_pow] using hF
  have hF'' := hF'
  rw [show n = ![n 0,n 1] from funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)] at hF''
  have hP : 0 < (p^(s-1)) := pow_pos (Fact.out (p := p.Prime)).pos _
  obtain ⟨U,V,hUV,heq⟩ :=
    exists_witt_axis_expansion (n 0) (n 1) D (p^(s-1)) (hn 0) (hn 1) hP F hF''
  rw [heq]
  apply WSplit.sum
  intro a ha
  apply WSplit.sum
  intro j hj
  apply WSplit.sum
  intro k hk
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hU := (hUV a ha j hj').1
  have hV := (hUV a ha k hk').2
  have hb := hF'.wittRemainderTerm ha (U a j) (V a k) hU hV
  have he := hF'.deg_scaledWt_wittRemainderTerm ha (U a j) (V a k) hU hV v hv hc
  rw [Nat.cast_pow] at hb he
  exact wSplit_term x y g M n hx hm hg hy v (fun i => (hv i).1) hc b t D hj' hk' hb he

end Singmaster
end

end Src079

section Src080

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ : Type} {K : Type*} [DecidableEq σ] [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {M : σ → ℕ} {g : σ} {x : Fin 2 → σ} {S : Set (σ → W p s K)}
variable {n : Fin 2 → ℕ} {v : Fin 2 → ℝ} {ζ : σ → W p s K}
variable {b t : ℕ} {r d e z r' d' e' z' : ℝ} {F H : WP (Fin 2) s K}

def WCorrect (S : Set (σ → W p s K)) (M : σ → ℕ) (g : σ)
    (x : Fin 2 → σ) (n : Fin 2 → ℕ) (v : Fin 2 → ℝ) (ζ : σ → W p s K)
    (b t : ℕ) (r d e z : ℝ) (F : WP (Fin 2) s K) : Prop :=
  ∃ A, WBox p n d A ∧ Deg (scaledWt p v) e A ∧ waeval (ζ ∘ x) A = 0 ∧
    JetFactor S M g t r z (X (g,(0:Fin s))^b *
      waeval (p := p) (fun j => wx (x j)) (F-A))

namespace WCorrect

theorem high (hf : JetFactor S M g t r z
    (X (g,(0:Fin s))^b * waeval (p := p) (fun j => wx (x j)) F)) :
    WCorrect S M g x n v ζ b t r d e z F := by
  refine ⟨0,WBox.zero,Deg.zero,map_zero _,?_⟩
  rwa [sub_zero]

theorem zero : WCorrect S M g x n v ζ b t r d e z 0 := by
  apply high
  rw [map_zero,mul_zero]
  exact JetFactor.zero

theorem add (hf : WCorrect S M g x n v ζ b t r d e z F)
    (hh : WCorrect S M g x n v ζ b t r d e z H) :
    WCorrect S M g x n v ζ b t r d e z (F+H) := by
  obtain ⟨A,hA,ha,ha₀,hf'⟩ := hf
  obtain ⟨B,hB,hb,hb₀,hh'⟩ := hh
  refine ⟨A+B,hA.add hB,ha.add hb,?_,?_⟩
  · rw [map_add,ha₀,hb₀,add_zero]
  · rw [add_sub_add_comm,map_add,mul_add]
    exact hf'.add hh'

theorem sum {ι : Type*} {u : Finset ι} {Q : ι → WP (Fin 2) s K}
    (hQ : ∀ j ∈ u, WCorrect S M g x n v ζ b t r d e z (Q j)) :
    WCorrect S M g x n v ζ b t r d e z (∑ j ∈ u, Q j) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert j u hj ih =>
    rw [Finset.sum_insert hj]
    exact add (hQ _ (Finset.mem_insert_self _ _)) (ih (fun a ha => hQ _ (Finset.mem_insert_of_mem ha)))

theorem mono (hf : WCorrect S M g x n v ζ b t r d e z F)
    (hdr : d ≤ d') (her : e ≤ e') (hzr : z ≤ z') (hrr : r' ≤ r) :
    WCorrect S M g x n v ζ b t r' d' e' z' F := by
  obtain ⟨A,hA,ha,ha₀,hf'⟩ := hf
  exact ⟨A,hA.mono hdr,ha.mono her,ha₀,hf'.mono hzr hrr⟩

end WCorrect

theorem WSplit.correct_mul (hf : WSplit S M g x n v b t r d e z F)
    (hH : WBox p n d' H) (hh : Deg (scaledWt p v) e' H)
    (hH₀ : waeval (ζ ∘ x) H = 0)
    (hjet : JetFactor S M g b r z' (waeval (p := p) (fun j => wx (x j)) H)) :
    WCorrect S M g x n v ζ b (t+b) r (d+d') (e+e') (z+z') (F*H) := by
  obtain ⟨A,hA,ha,hf'⟩ := hf
  refine ⟨A*H,hA.mul hH,ha.mul hh,?_,?_⟩
  · rw [map_mul,hH₀,mul_zero]
  · rw [← sub_mul,map_mul,← mul_assoc]
    exact hf'.mul hjet

end Singmaster
end

end Src080

section Src081

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ : Type} {K : Type*} [DecidableEq σ] [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {m : σ → ℕ} {d e r t : ℝ} {f : WP (Fin 2) s K} {b : ℕ} {i : σ}
variable [CharP K p]
variable {S : Set (σ → W p s K)}

variable {n : Fin 2 → ℕ} {x y : Fin 2 → σ}

structure WittScale (s q : ℕ) : Prop where
  hs : 2 ≤ s
  hq : 0 < q
  tax : s*(4*s+1) ≤ 200*q
  energy : s^2 ≤ 200*q
  scale : 120*(slotBudgetK:ℝ) ≤ ((1/100:ℝ)*Real.log s)^2

theorem exists_witt_scale : ∃ s q₀, ∀ q : ℕ, q₀ ≤ q → WittScale s q := by
  obtain ⟨s,hs,hscale⟩ := exists_slot_scale
  refine ⟨s,s*(4*s+1)+s^2+1,fun q hq => ⟨hs,?_,?_,?_,hscale⟩⟩ <;> omega

def wWindowCost (s q : ℕ) : ℕ := slotFactor s q + 2*(200*q+s)
def wQuotCost (s q : ℕ) : ℕ := slotFactor s q + (6*s+3)*wWindowCost s q
def wElimCost (s q : ℕ) : ℕ := elimCost 2 (s-1) (slotFactor s q)

variable {q : ℕ}

theorem WittSource.quotient
    (hf : WittSource p n q f)
    (hi : 1 ≤ m i) (hx : Function.Injective x) (hn : ∀ j, 0 < n j)
    (hnp : ∀ j, n j ≤ p) (hm : ∀ j, n j ≤ m (x j)) (hy : ∀ j, 1 ≤ m (y j))
    (a : Fin 2 × Fin s →₀ ℕ) (ha : Finsupp.weight (wt p) a ≤ 4*s*(p:ℝ)^(s-1))
    (u : Fin 2 → ℕ) (hu : ∀ j, u j ≤ 4*n j) :
    JetFactor (wCenters p s K x i y n) m i (200*q*p^(s-1)) ((p:ℝ)^(s-1)/2)
      (wQuotCost s q * (p:ℝ)^(s-1))
      (waeval (p := p) (fun j => wx (x j))
        (shift (fun j => (u j : W p s K)) (invDeriv p a f))) := by
  let N := wWindowCost s q * p^(s-1)
  have hb : 200*q*p^(s-1) ≤ slotOrder p s q := Nat.mul_le_mul_right _ (by omega)
  have hp : p^(s-1) ∣ slotOrder p s q := dvd_mul_left _ _
  have h1 : ((200*q*p^(s-1):ℕ):ℝ)+s*((p:ℝ)^(s-1)/2) ≤ (slotOrder p s q : ℝ) := by
    unfold slotOrder
    push_cast
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (pow_nonneg (Nat.cast_nonneg p) (s-1))]
  have h2 : slotFactor s q * (p:ℝ)^(s-1) + 2*(slotOrder p s q:ℝ) ≤ (N:ℝ) := by
    unfold N wWindowCost slotOrder
    push_cast
    apply le_of_eq
    ring
  have hglobal := jetFactor_global hb hp h1 (by positivity) h2 hi hx hn hnp hm hy
    ((hf.box.inv a).shift (fun j => (u j : W p s K))) (hf.translated a ha u hu)
  refine hglobal.mono ?_ le_rfl
  unfold N wQuotCost
  push_cast
  apply le_of_eq
  ring

theorem witt_certificate (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    [PerfectRing K p] (h : WittScale s q) (hn : ∀ j, 1200 ≤ n j)
    (hnp : ∀ j, n j ≤ p) (hp : wElimCost s q < p) :
    ∃ (f : WP (Fin 2) s K) (B : MvPolynomial (Fin 2) K)
      (R : (Fin 2 × Fin s →₀ ℕ) → WP (Fin 2) s K),
      f ≠ 0 ∧ Deg (energy p) (slotFactor s q * (p:ℝ)^(s-1)) f ∧
      (∀ j, Deg (wAxis p j) (2*q*(p:ℝ)^(s-1)*n j) f) ∧
      B ≠ 0 ∧ (∀ j, B.degreeOf j ≤ wElimCost s q*n j) ∧
      (∀ a, WBox p n (wElimCost s q*(p:ℝ)^(s-1)) (R a)) ∧
      (aeval (fun j => ((X (j,(0:Fin s))) : WP (Fin 2) s K)^(p^(s-1))) B =
        ∑ a ∈ invSupport p f with Finsupp.weight (wt p) a ≤ 4*s*(p:ℝ)^(s-1),
          R a * invDeriv p a f) ∧
      ∀ {τ : Type} [DecidableEq τ] {M : τ → ℕ} {g : τ} {X' Y : Fin 2 → τ},
        1 ≤ M g → Function.Injective X' → (∀ j, n j ≤ M (X' j)) → (∀ j, 1 ≤ M (Y j)) →
        ∀ a : Fin 2 × Fin s →₀ ℕ, Finsupp.weight (wt p) a ≤ 4*s*(p:ℝ)^(s-1) →
        ∀ u : Fin 2 → ℕ, (∀ j, u j ≤ 4*n j) →
        JetFactor (wCenters p s K X' g Y n) M g (200*q*p^(s-1)) ((p:ℝ)^(s-1)/2)
          (wQuotCost s q * (p:ℝ)^(s-1))
          (waeval (p := p) (fun j => wx (X' j))
            (shift (fun j => (u j : W p s K)) (invDeriv p a f))) := by
  obtain ⟨f,hf⟩ := exists_witt_source K p h.hs h.hq hn h.tax h.energy h.scale
  obtain ⟨B,R,hB,hd,hR,heq⟩ := witt_projection (a := slotFactor s q) hp hf.ne hf.box
  refine ⟨f,B,R,hf.ne,hf.en,hf.axis,hB,hd,hR,heq,?_⟩
  intro τ _ M g X' Y hg hx hm hy a ha u hu
  exact hf.quotient hg hx (fun j => lt_of_lt_of_le (by decide) (hn j)) hnp hm hy a ha u hu

end Singmaster
end

end Src081

section Src082

namespace Singmaster
open MvPolynomial

variable {K : Type*} [Field K]

private noncomputable def shiftHom (u v : K) :
    MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval (fun i => X i + C (if i = 0 then u else v))

private theorem shiftHom_X (u v : K) (i : Fin 2) :
    shiftHom u v (X i) = X i + C (if i = 0 then u else v) := by
  simp [shiftHom]

private theorem shiftHom_C (u v a : K) : shiftHom u v (C a) = C a := by
  simp [shiftHom, algebraMap_eq]

private theorem shiftHom_add (x y u v : K) :
    (shiftHom x y).comp (shiftHom u v) = shiftHom (x+u) (y+v) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, shiftHom_X, map_add, shiftHom_C]
  split <;> simp [add_assoc, map_add, *]

private theorem shiftHom_zero : shiftHom (0 : K) 0 = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [shiftHom_X]

noncomputable def shift₂ (u v : K) :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom (shiftHom u v) (shiftHom (-u) (-v))
    (by rw [shiftHom_add]; simpa using (shiftHom_zero (K := K)))
    (by rw [shiftHom_add]; simpa using (shiftHom_zero (K := K)))

private theorem shift₂_X (u v : K) (i : Fin 2) :
    shift₂ u v (X i) = X i + C (if i = 0 then u else v) :=
  shiftHom_X u v i

@[simp] theorem shift₂_X_zero (u v : K) : shift₂ u v (X 0) = X 0 + C u := by
  simp [shift₂_X]

@[simp] theorem shift₂_X_one (u v : K) : shift₂ u v (X 1) = X 1 + C v := by
  simp [shift₂_X]

@[simp] theorem shift₂_C (u v c : K) : shift₂ u v (C c) = C c :=
  shiftHom_C u v c

theorem shift₂_add (x y u v : K) (P : MvPolynomial (Fin 2) K) :
    shift₂ x y (shift₂ u v P) = shift₂ (x+u) (y+v) P :=
  DFunLike.congr_fun (shiftHom_add x y u v) P

@[simp] theorem shift₂_zero : shift₂ (0 : K) 0 = AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro P
  exact DFunLike.congr_fun shiftHom_zero P

@[simp] theorem shift₂_symm (u v : K) : (shift₂ u v).symm = shift₂ (-u) (-v) := by
  apply AlgEquiv.ext
  intro P
  rfl

private theorem shift₂_degreeOf_le (u v : K) (P : MvPolynomial (Fin 2) K) (i : Fin 2) :
    (shift₂ u v P).degreeOf i ≤ P.degreeOf i := by
  classical
  have hp : shift₂ u v P = ∑ s ∈ P.support, shift₂ u v (monomial s (P.coeff s)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [hp]
  refine (degreeOf_sum_le _ _ _).trans ?_
  apply Finset.sup_le
  intro s hs
  have ht : (shift₂ u v (monomial s (P.coeff s))).degreeOf i ≤ s i := by
    rw [monomial_eq, map_mul, shift₂_C, Finsupp.prod, map_prod]
    refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans ?_)
    calc
      _ ≤ ∑ j ∈ s.support, (if i = j then s j else 0) := by
        apply Finset.sum_le_sum
        intro j _
        rw [map_pow]
        refine (degreeOf_pow_le _ _ _).trans ?_
        have hh := (degreeOf_add_le i (X j : MvPolynomial (Fin 2) K)
          (C (if j = 0 then u else v)))
        rw [degreeOf_C, max_zero, degreeOf_X] at hh
        rw [shift₂_X]
        exact (Nat.mul_le_mul_left (s j) hh).trans (by split <;> simp_all)
      _ = s i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [Ne.symm hj]
        · intro hi
          simp [Finsupp.notMem_support_iff.mp hi]
  exact ht.trans (by rw [degreeOf_eq_sup]; exact Finset.le_sup (f := fun z => z i) hs)

theorem shift₂_degreeOf (u v : K) (P : MvPolynomial (Fin 2) K) (i : Fin 2) :
    (shift₂ u v P).degreeOf i = P.degreeOf i := by
  apply le_antisymm (shift₂_degreeOf_le u v P i)
  have h := shift₂_degreeOf_le (-u) (-v) (shift₂ u v P) i
  simpa [shift₂_add] using h

private theorem unit_eq_C (U : (MvPolynomial (Fin 2) K)ˣ) :
    (U : MvPolynomial (Fin 2) K) = C ((U : MvPolynomial (Fin 2) K).coeff 0) := by
  classical
  let P := (U : MvPolynomial (Fin 2) K)
  have hdeg (i : Fin 2) : P.degreeOf i = 0 := by
    have h := degreeOf_mul_eq (n := i) U.ne_zero (U⁻¹).ne_zero
    rw [Units.mul_inv, degreeOf_one] at h
    change 0 = P.degreeOf i + _ at h
    omega
  change P = C (P.coeff 0)
  apply MvPolynomial.ext
  intro s
  rw [coeff_C]
  split
  · rename_i hs
    simp [hs]
  · rename_i hs
    by_contra hn
    have hmem : s ∈ P.support := mem_support_iff.mpr hn
    apply hs
    ext i
    have hle : s i ≤ P.degreeOf i := by
      rw [degreeOf_eq_sup]
      exact Finset.le_sup (f := fun z => z i) hmem
    exact (Nat.eq_zero_of_le_zero (by simpa only [hdeg i] using hle)).symm

theorem shift₂_eq_of_associated (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (u v : K) (P : MvPolynomial (Fin 2) K) (hP : P ≠ 0)
    (h : Associated (shift₂ u v P) P) : shift₂ u v P = P := by
  obtain ⟨U, hU⟩ := h.symm
  let c := (U : MvPolynomial (Fin 2) K).coeff 0
  have htrans : shift₂ u v P = P * C c := by
    rw [← hU, unit_eq_C U]
  have hiter (n : ℕ) : shift₂ (n • u) (n • v) P = P * C (c^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, succ_nsmul, ← shift₂_add, htrans, map_mul, shift₂_C, ih]
      rw [mul_assoc, ← map_mul, pow_succ]
  have hp : shift₂ (p • u) (p • v) P = P * C (c^p) := hiter p
  rw [nsmul_eq_mul, nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul, zero_mul,
    shift₂_zero] at hp
  change P = P * C (c^p) at hp
  have hcp : c^p = 1 := by
    have he : P * C (c^p) = P * C 1 := by simpa using hp.symm
    exact C_injective (Fin 2) K (mul_left_cancel₀ hP he)
  have hz : (c-1)^p = 0 := by rw [sub_pow_char, hcp, one_pow, sub_self]
  have hc : c = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
  simpa [hc] using htrans

end Singmaster

end Src082

section Src083

namespace Singmaster
open MvPolynomial
variable {K : Type*} [Field K]

private def pair (x y : K) (i : Fin 2) : K := if i = 0 then x else y

private noncomputable def lineHom (u v x y : K) :
    MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval (fun i => Polynomial.C (pair x y i) +
    Polynomial.C (pair u v i) * Polynomial.X)

private theorem line_degree (u v x y : K) (P : MvPolynomial (Fin 2) K) :
    (lineHom u v x y P).natDegree ≤ P.totalDegree := by
  classical
  have hh : lineHom u v x y P =
      ∑ s ∈ P.support, lineHom u v x y (monomial s (P.coeff s)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [hh]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  rw [lineHom, monomial_eq, map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq,
    Finsupp.prod, map_prod]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum ?_).trans (le_totalDegree hs)
  intro j _
  rw [map_pow, MvPolynomial.aeval_X]
  refine Polynomial.natDegree_pow_le.trans ?_
  have hd : (Polynomial.C (pair x y j) + Polynomial.C (pair u v j) *
      Polynomial.X).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by simp)
  simpa using Nat.mul_le_mul_left (s j) hd

private theorem line_zero (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (u v x y : K) (P : MvPolynomial (Fin 2) K)
    (hD : P.totalDegree < p) (hT : shift₂ u v P = P)
    (hZ : MvPolynomial.eval (pair x y) P = 0) : lineHom u v x y P = 0 := by
  have hiter (n : ℕ) : shift₂ (n • u) (n • v) P = P := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, succ_nsmul, ← shift₂_add, hT, ih]
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (ι := Fin p) (f := fun n => (n.val : K))
  · intro i j hij
    apply Fin.ext
    have h := (CharP.cast_eq_iff_mod_eq K p).mp hij
    simpa only [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using h
  · intro n
    have hh : (Polynomial.aeval (n.val : K)).comp (lineHom u v x y) =
        (MvPolynomial.aeval (pair x y)).comp (shift₂ (n.val • u) (n.val • v)).toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;>
        (simp [lineHom, pair, nsmul_eq_mul]; ring)
    have he := DFunLike.congr_fun hh P
    change Polynomial.eval (n.val : K) (lineHom u v x y P) =
      MvPolynomial.eval (pair x y) (shift₂ (n.val • u) (n.val • v) P) at he
    rw [he, hiter, hZ]
  · simpa using (line_degree u v x y P).trans_lt hD

private theorem dvd_aeval_sub {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {s : Type*} (L : A) (f g : s → A) (hfg : ∀ i, L ∣ f i - g i)
    (P : MvPolynomial s R) :
    L ∣ MvPolynomial.aeval f P - MvPolynomial.aeval g P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ =>
    simpa only [map_add, add_sub_add_comm] using dvd_add hP hQ
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.aeval_X]
    have h := dvd_add (dvd_mul_of_dvd_right (hfg i) (MvPolynomial.aeval f P))
      (dvd_mul_of_dvd_left hP (g i))
    convert h using 1; ring

theorem period_line_dvd (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (u v x y : K) (hn : u ≠ 0 ∨ v ≠ 0) (P : MvPolynomial (Fin 2) K)
    (hD : P.totalDegree < p) (hT : shift₂ u v P = P)
    (hZ : MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x else y) P = 0) :
    C v * X 0 + C (-u) * X 1 - C (v*x + (-u)*y) ∣ P := by
  obtain ⟨a,b,hab⟩ : ∃ a b : K, a*u+b*v = 1 := by
    rcases hn with hu | hv
    · exact ⟨u⁻¹, 0, by simp [hu]⟩
    · exact ⟨0, v⁻¹, by simp [hv]⟩
  let L : MvPolynomial (Fin 2) K := C v * X 0 + C (-u) * X 1 - C (v*x + (-u)*y)
  let t : MvPolynomial (Fin 2) K := C a * (X 0 - C x) + C b * (X 1 - C y)
  let f : Fin 2 → MvPolynomial (Fin 2) K := fun i => C (pair x y i) + C (pair u v i) * t
  have hf : (Polynomial.aeval t).comp (lineHom u v x y) = MvPolynomial.aeval f := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [lineHom, f, algebraMap_eq]
  have hz : MvPolynomial.aeval f P = 0 := by
    rw [← DFunLike.congr_fun hf P]
    change Polynomial.aeval t (lineHom u v x y P) = 0
    rw [line_zero p u v x y P hD hT hZ, map_zero]
  have hd : ∀ i : Fin 2, L ∣ f i - X i := by
    have hC := congrArg (C (σ := Fin 2)) hab
    simp only [map_add, map_mul, map_one] at hC
    intro i
    fin_cases i
    · refine ⟨-C b, ?_⟩
      change C x + C u * t - (X (0 : Fin 2)) = L * -C b
      simp only [t, L, map_add, map_mul, map_neg]
      linear_combination (X (0 : Fin 2) - C x) * hC
    · refine ⟨C a, ?_⟩
      change C y + C v * t - (X (1 : Fin 2)) = L * C a
      simp only [t, L, map_add, map_mul, map_neg]
      linear_combination (X (1 : Fin 2) - C y) * hC
  have hh := dvd_aeval_sub L f X hd P
  rw [hz, MvPolynomial.aeval_X_left_apply, zero_sub, dvd_neg] at hh
  exact hh

theorem period_line_associated (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (u v x y : K) (hn : u ≠ 0 ∨ v ≠ 0) (P : MvPolynomial (Fin 2) K)
    (hD : P.totalDegree < p) (hT : shift₂ u v P = P)
    (hZ : MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x else y) P = 0)
    (hirr : Irreducible P) :
    Associated P (C v * X 0 + C (-u) * X 1 - C (v*x + (-u)*y)) := by
  let L : MvPolynomial (Fin 2) K := C v * X 0 + C (-u) * X 1 - C (v*x + (-u)*y)
  have hnU : ¬ IsUnit L := by
    intro h
    have h' := h.map (MvPolynomial.eval (pair x y))
    have hL : MvPolynomial.eval (pair x y) L = 0 := by simp [L, pair]
    rw [hL] at h'
    simp at h'
  obtain ⟨Q,hQ⟩ : L ∣ P := period_line_dvd p u v x y hn P hD hT hZ
  have hQU : IsUnit Q := (hirr.isUnit_or_isUnit hQ).resolve_left hnU
  obtain ⟨U,hU⟩ := hQU
  exact (show Associated L P from ⟨U, hU ▸ hQ.symm⟩).symm

end Singmaster

end Src083

section Src084

namespace Singmaster

def solutions (t : ℕ) : Set (ℕ × ℕ) :=
  {x | 1 ≤ x.2 ∧ x.2 < x.1 ∧ x.1.choose x.2 = t}

def Statement : Prop :=
  ∃ C : ℕ, ∀ t : ℕ, t > 1 → (solutions t).Finite ∧ (solutions t).ncard ≤ C

def half (t : ℕ) : Set (ℕ × ℕ) :=
  {x | 1 ≤ x.2 ∧ 2 * x.2 ≤ x.1 ∧ x.1.choose x.2 = t}

def mirror (x : ℕ × ℕ) : ℕ × ℕ := (x.1, x.1 - x.2)

theorem choose_strict_row {a b k : ℕ} (hk : 0 < k) (ha : k ≤ a) (hab : a < b) :
    a.choose k < b.choose k := by
  have h : a.choose k < (a+1).choose k := by
    rw [Nat.choose_succ_left a k hk]
    have hp : 0 < a.choose (k-1) := Nat.choose_pos (by omega)
    omega
  exact h.trans_le (Nat.choose_le_choose k hab)

theorem row_le_choose {a k : ℕ} (hk : 1 ≤ k) (ha : 2 * k ≤ a) :
    a ≤ a.choose k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem column_inj (t : ℕ) : Set.InjOn Prod.snd (half t) := by
  rintro ⟨a,k⟩ ⟨hk,ha,he⟩ ⟨b,l⟩ ⟨_,hb,hf⟩ h
  change k = l at h
  subst l
  change 1 ≤ k at hk
  change 2 * k ≤ a at ha
  change 2 * k ≤ b at hb
  change a.choose k = t at he
  change b.choose k = t at hf
  have hrow : a = b := by
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact False.elim ((choose_strict_row hk (by omega) hlt).ne (he.trans hf.symm))
    · exact heq
    · exact False.elim ((choose_strict_row hk (by omega) hgt).ne (hf.trans he.symm))
  exact Prod.ext hrow rfl

theorem bounded_columns {t m : ℕ} {s : Set (ℕ × ℕ)} (hs : s ⊆ half t)
    (hm : ∀ x ∈ s, x.2 < m) : s.Finite ∧ s.ncard ≤ m := by
  have hmap : Set.MapsTo Prod.snd s (Finset.range m : Set ℕ) := by
    intro x hx
    exact Finset.mem_range.mpr (hm x hx)
  have hi := (column_inj t).mono hs
  have hf := (Finset.range m).finite_toSet
  refine ⟨Set.Finite.of_injOn hmap hi hf, ?_⟩
  simpa only [Set.ncard_coe_finset, Finset.card_range] using (Set.ncard_le_ncard_of_injOn Prod.snd (fun x hx => hmap hx) hi hf)

theorem half_finite_bound (t : ℕ) : (half t).Finite ∧ (half t).ncard ≤ t := by
  refine bounded_columns (Set.Subset.rfl) ?_
  intro x hx
  obtain ⟨hk,ha,ht⟩ := hx
  have hb := row_le_choose hk ha
  omega

theorem solution_cover (t : ℕ) :
    solutions t ⊆ (half t) ∪ mirror '' (half t) := by
  rintro ⟨a,k⟩ ⟨hk,ha,ht⟩
  change 1 ≤ k at hk
  change k < a at ha
  change a.choose k = t at ht
  by_cases h : 2 * k ≤ a
  · exact Or.inl ⟨hk,h,ht⟩
  · right
    refine ⟨(a,a-k),?_,?_⟩
    · change 1 ≤ a-k ∧ 2 * (a-k) ≤ a ∧ a.choose (a-k) = t
      exact ⟨by omega,by omega,(Nat.choose_symm ha.le).trans ht⟩
    · exact Prod.ext rfl (Nat.sub_sub_self ha.le)

theorem solutions_finite_bound (t : ℕ) :
    (solutions t).Finite ∧ (solutions t).ncard ≤ 2 * (half t).ncard := by
  have hf := (half_finite_bound t).1
  have hu := hf.union (hf.image mirror)
  have hle := Set.ncard_le_ncard (solution_cover t) hu
  have hsum := Set.ncard_union_le (half t) (mirror '' half t)
  have him := Set.ncard_image_le (f := mirror) hf
  exact ⟨hu.subset (solution_cover t), by omega⟩

end Singmaster

end Src084

section Src085

namespace Singmaster

def normalValues (m n : ℕ) (b d : ℤ) : Finset ℤ :=
  ((Finset.range m) ×ˢ (Finset.range n)).image
    (fun z => b * (z.1 : ℤ) + d * (z.2 : ℤ))

theorem le_normalValues_card_left {m n : ℕ} {b d : ℤ}
    (hn : 0 < n) (hb : b ≠ 0) : m ≤ (normalValues m n b d).card := by
  have h : (Finset.range m).card ≤ (normalValues m n b d).card := by
    apply Finset.card_le_card_of_injOn (fun x : ℕ => b * (x : ℤ))
    · intro x hx
      change x ∈ Finset.range m at hx
      change b * (x : ℤ) ∈ normalValues m n b d
      exact Finset.mem_image.mpr ⟨(x,0), Finset.mem_product.mpr
        ⟨hx, Finset.mem_range.mpr hn⟩, by simp⟩
    · intro x _ y _ hxy
      change b * (x : ℤ) = b * (y : ℤ) at hxy
      have := mul_left_cancel₀ hb hxy
      omega
  simpa using h

theorem le_normalValues_card_right {m n : ℕ} {b d : ℤ}
    (hm : 0 < m) (hd : d ≠ 0) : n ≤ (normalValues m n b d).card := by
  have h : (Finset.range n).card ≤ (normalValues m n b d).card := by
    apply Finset.card_le_card_of_injOn (fun y : ℕ => d * (y : ℤ))
    · intro y hy
      change y ∈ Finset.range n at hy
      change d * (y : ℤ) ∈ normalValues m n b d
      exact Finset.mem_image.mpr ⟨(0,y), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hm, hy⟩, by simp⟩
    · intro x _ y _ hxy
      change d * (x : ℤ) = d * (y : ℤ) at hxy
      have := mul_left_cancel₀ hd hxy
      omega
  simpa using h

private theorem normal_collision_dvd {b d : ℤ} {x y x' y' : ℕ}
    (hcop : Nat.Coprime b.natAbs d.natAbs)
    (h : b * (x : ℤ) + d * (y : ℤ) = b * (x' : ℤ) + d * (y' : ℤ)) :
    d ∣ (x : ℤ) - x' := by
  have ha : d ∣ b * ((x : ℤ) - x') := ⟨(y' : ℤ) - y, by linarith [h]⟩
  exact Int.dvd_of_dvd_mul_right_of_gcd_one ha hcop.symm

private theorem normal_rect_lower {m n m' n' : ℕ} {b d : ℤ}
    (hm : m' ≤ m) (hn : n' ≤ n) (hb : b ≠ 0) (hd : d ≠ 0)
    (hcop : Nat.Coprime b.natAbs d.natAbs)
    (hsmall : m' ≤ d.natAbs ∨ n' ≤ b.natAbs) :
    m' * n' ≤ (normalValues m n b d).card := by
  have h : ((Finset.range m') ×ˢ (Finset.range n')).card ≤
      (normalValues m n b d).card := by
    apply Finset.card_le_card_of_injOn (fun z => b * (z.1 : ℤ) + d * (z.2 : ℤ))
    · intro z hz
      change z ∈ Finset.range m' ×ˢ Finset.range n' at hz
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz
      change _ ∈ normalValues m n b d
      refine Finset.mem_image.mpr ⟨z, Finset.mem_product.mpr ⟨?_,?_⟩, rfl⟩
      · exact Finset.mem_range.mpr ((Finset.mem_range.mp hx).trans_le hm)
      · exact Finset.mem_range.mpr ((Finset.mem_range.mp hy).trans_le hn)
    · rintro ⟨x,y⟩ hxy ⟨x',y'⟩ hxy' hh
      change (x,y) ∈ Finset.range m' ×ˢ Finset.range n' at hxy
      change (x',y') ∈ Finset.range m' ×ˢ Finset.range n' at hxy'
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
      obtain ⟨hx',hy'⟩ := Finset.mem_product.mp hxy'
      change b * (x : ℤ) + d * (y : ℤ) = b * (x' : ℤ) + d * (y' : ℤ) at hh
      rcases hsmall with hm' | hn'
      · have hxd := normal_collision_dvd hcop hh
        have hx := Finset.mem_range.mp hx
        have hx' := Finset.mem_range.mp hx'
        have he : (x : ℤ) - x' = 0 := by
          apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hxd
          omega
        have hxe : x = x' := by omega
        subst x'
        have hye : d * (y : ℤ) = d * (y' : ℤ) := by linarith only [hh]
        have := mul_left_cancel₀ hd hye
        exact Prod.ext rfl (by omega)
      · have hh' : d * (y : ℤ) + b * (x : ℤ) = d * (y' : ℤ) + b * (x' : ℤ) := by
          linarith only [hh]
        have hyd := normal_collision_dvd hcop.symm hh'
        have hy := Finset.mem_range.mp hy
        have hy' := Finset.mem_range.mp hy'
        have he : (y : ℤ) - y' = 0 := by
          apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hyd
          omega
        have hye : y = y' := by omega
        subst y'
        have hxe : b * (x : ℤ) = b * (x' : ℤ) := by linarith only [hh]
        have := mul_left_cancel₀ hb hxe
        exact Prod.ext (by omega) rfl
  simpa using h

theorem normal_coeff_bounds {m n C e : ℕ} {b d : ℤ}
    (hm : 2*C ≤ m) (hmn : m ≤ n) (hC : 0 < C) (he : 0 < e)
    (hb : b ≠ 0) (hd : d ≠ 0) (hcop : Nat.Coprime b.natAbs d.natAbs)
    (hcount : e * (normalValues m n b d).card ≤ C*m) :
    n ≤ C*m ∧ e ≤ C ∧ b.natAbs ≤ C ∧ d.natAbs ≤ C := by
  have hmpos : 0 < m := by omega
  have hcard : (normalValues m n b d).card ≤ C*m := by
    have h1 := Nat.mul_le_mul_right (normalValues m n b d).card (show 1 ≤ e by omega)
    rw [Nat.one_mul] at h1
    exact h1.trans hcount
  have hncard := le_normalValues_card_right (n := n) (b := b) hmpos hd
  have he_le : e ≤ C := by
    apply Nat.le_of_mul_le_mul_right (c := m) _ hmpos
    exact (Nat.mul_le_mul_left e (hmn.trans hncard)).trans hcount
  have hb_min : min n b.natAbs ≤ C := by
    apply Nat.le_of_mul_le_mul_left _ hmpos
    rw [Nat.mul_comm m C]
    exact (normal_rect_lower (le_refl m) (min_le_left ..) hb hd hcop
      (Or.inr (min_le_right ..))).trans hcard
  have hd_min : min m d.natAbs ≤ C := by
    apply Nat.le_of_mul_le_mul_right (c := m) _ hmpos
    exact ((Nat.mul_le_mul_left _ hmn).trans
      (normal_rect_lower (min_le_left ..) (le_refl n) hb hd hcop
        (Or.inl (min_le_right ..)))).trans hcard
  exact ⟨hncard.trans hcard, he_le, by omega, by omega⟩

theorem normal_mod_eq_iff {n p x y x' y' : ℕ} {b d : ℤ}
    (hp : 10*n^2 < p) (hb : b.natAbs ≤ n) (hd : d.natAbs ≤ n)
    (hx : x ≤ n) (hy : y ≤ n) (hx' : x' ≤ n) (hy' : y' ≤ n) :
    (b * (x : ℤ) + d * (y : ℤ)) % (p : ℤ) =
      (b * (x' : ℤ) + d * (y' : ℤ)) % (p : ℤ) ↔
    b * (x : ℤ) + d * (y : ℤ) = b * (x' : ℤ) + d * (y' : ℤ) := by
  refine ⟨fun h => ?_, fun h => congrArg (fun z : ℤ => z % ↑p) h⟩
  apply Int.eq_of_sub_eq_zero
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
  · exact Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
  · have hh :
        b * (x : ℤ) + d * (y : ℤ) - (b * (x' : ℤ) + d * (y' : ℤ)) =
        b * ((x : ℤ)-x') + d * ((y : ℤ)-y') := by simp only [mul_sub]; omega
    rw [hh]
    have hxabs : ((x : ℤ)-x').natAbs ≤ n := by omega
    have hyabs : ((y : ℤ)-y').natAbs ≤ n := by omega
    have h1 := Int.natAbs_add_le (b * ((x : ℤ)-x')) (d * ((y : ℤ)-y'))
    rw [Int.natAbs_mul, Int.natAbs_mul] at h1
    have h2 := Nat.mul_le_mul hb hxabs
    have h3 := Nat.mul_le_mul hd hyabs
    simpa using (show (b * ((x : ℤ)-x') + d * ((y : ℤ)-y')).natAbs < p by
      nlinarith only [h1,h2,h3,hp])

end Singmaster

end Src085

section Src086

open scoped BigOperators
namespace Singmaster

variable {A ι : Type*} [CommRing A] [Fintype ι]

omit [Fintype ι] in
private theorem prod_sup_le_sup_prod (J : Ideal A) (W : ι → Ideal A) (s : Finset ι) :
    (∏ i ∈ s, (J ⊔ W i)) ≤ J ⊔ (∏ i ∈ s, W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    refine (Ideal.mul_mono_right ih).trans ?_
    rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    apply sup_le
    · exact sup_le (Ideal.mul_le_left.trans le_sup_left) (Ideal.mul_le_left.trans le_sup_left)
    · exact sup_le (Ideal.mul_le_right.trans le_sup_left) le_sup_right

theorem crt_truncated_membership (V : ι → Ideal A) (hV : Pairwise fun i j => V i ⊔ V j = ⊤)
    (J : Ideal A) (M : ℕ) {f : A} (hf : ∀ i, f ∈ J ⊔ V i ^ M) :
    f ∈ J ⊔ (⨅ i, V i) ^ M := by
  classical
  have hpow : Pairwise fun i j => V i ^ M ⊔ V j ^ M = ⊤ :=
    fun _ _ hij => Ideal.pow_sup_pow_eq_top (hV hij)
  have hp1 : (∏ i, V i) = ⨅ i, V i := by
    simpa using (Ideal.prod_eq_iInf_of_pairwise_isCoprime
      (s := Finset.univ) (J := V) (fun i _ j _ hij => Ideal.isCoprime_iff_sup_eq.mpr (hV hij)))
  have hp2 : (∏ i, J ⊔ V i ^ M) = ⨅ i, J ⊔ V i ^ M := by
    apply Eq.trans (Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ) ?_)
    · simp
    · intro i _ j _ hij
      apply Ideal.isCoprime_iff_sup_eq.mpr
      apply top_unique
      rw [← hpow hij]
      exact sup_le_sup le_sup_right le_sup_right
  have hm : f ∈ ∏ i, J ⊔ V i ^ M := hp2 ▸ (Ideal.mem_iInf.mpr hf)
  have hh := prod_sup_le_sup_prod J (fun i => V i ^ M) Finset.univ hm
  rwa [Finset.prod_pow, hp1] at hh

section Length
variable {K : Type*} [Field K] [Algebra K A]

private theorem quotient_finrank_le {I J : Ideal A} (h : I ≤ J)
    [Module.Finite K (A ⧸ I)] :
    Module.finrank K (A ⧸ J) ≤ Module.finrank K (A ⧸ I) :=
  LinearMap.finrank_le_finrank_of_surjective (f := (Ideal.Quotient.factorₐ K h).toLinearMap)
    (Ideal.Quotient.factor_surjective h)

private theorem quotient_ideal_eq {I J : Ideal A} (h : I ≤ J)
    [Module.Finite K (A ⧸ I)] (hd : Module.finrank K (A ⧸ I) = Module.finrank K (A ⧸ J)) :
    I = J := by
  let F := (Ideal.Quotient.factorₐ K h).toLinearMap
  have hs : Function.Surjective F := Ideal.Quotient.factor_surjective h
  let : Module.Finite K (A ⧸ J) := Module.Finite.of_surjective F hs
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs
  apply h.antisymm
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hi
  change Ideal.Quotient.mk J x = F 0
  rw [map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

set_option maxHeartbeats 800000 in

theorem exists_truncation_bound (K : Type*) [Field K] [Algebra K A]
    [Nonempty ι] (I : Ideal A) [Module.Finite K (A ⧸ I)]
    (V : ι → Ideal A) (hV : Pairwise fun i j => V i ⊔ V j = ⊤) (c : ℕ)
    (hd : Module.finrank K (A ⧸ I) ≤ c * Fintype.card ι) :
    ∃ i, ∀ M : ℕ, V i ^ c ≤ I ⊔ V i ^ M := by
  classical
  let W (i : ι) := I ⊔ V i ^ (c+1)
  have hW : Pairwise (Function.onFun IsCoprime W) := by
    intro i j hij
    apply Ideal.isCoprime_iff_sup_eq.mpr
    apply top_unique
    rw [← Ideal.pow_sup_pow_eq_top (m := c+1) (n := c+1) (hV hij)]
    exact sup_le_sup le_sup_right le_sup_right
  let F := LinearMap.pi (fun i : ι =>
    (Ideal.Quotient.factorₐ K (show I ≤ W i from le_sup_left)).toLinearMap)
  have hs : Function.Surjective F := by
    intro x
    obtain ⟨y, hy⟩ := Ideal.quotientInfToPiQuotient_surj hW x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk I z, hy⟩
  let (i : ι) : Module.Finite K (A ⧸ W i) :=
    Module.Finite.of_surjective
      (Ideal.Quotient.factorₐ K (show I ≤ W i from le_sup_left)).toLinearMap
      (Ideal.Quotient.factor_surjective le_sup_left)
  have hsum : (∑ i, Module.finrank K (A ⧸ W i)) ≤ c * Fintype.card ι := by
    rw [← Module.finrank_pi_fintype]
    exact (LinearMap.finrank_le_finrank_of_surjective hs).trans hd
  have hi : ∃ i, Module.finrank K (A ⧸ W i) ≤ c := by
    by_contra! hn
    have hb : (∑ _i : ι, (c+1)) ≤ ∑ i, Module.finrank K (A ⧸ W i) :=
      Finset.sum_le_sum (fun i _ => hn i)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hb
    have hc := Fintype.card_pos (α := ι)
    nlinarith
  obtain ⟨i, hi⟩ := hi
  refine ⟨i, ?_⟩
  let Q (n : ℕ) := I ⊔ V i ^ n
  let (n : ℕ) : Module.Finite K (A ⧸ Q n) :=
    Module.Finite.of_surjective
      (Ideal.Quotient.factorₐ K (show I ≤ Q n from le_sup_left)).toLinearMap
      (Ideal.Quotient.factor_surjective le_sup_left)
  let d (n : ℕ) := Module.finrank K (A ⧸ Q n)
  have hstep : ∀ n, Q (n+1) ≤ Q n :=
    fun n => sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_succ n)) I
  have he : ∃ n ≤ c, Q (n+1) = Q n := by
    by_contra! hn
    have hdim : ∀ n ≤ c+1, n ≤ d n := by
      intro n
      induction n with
      | zero => omega
      | succ n ih =>
        intro hnc
        have hm := quotient_finrank_le (K := K) (hstep n)
        have hne : d (n+1) ≠ d n := by
          intro he
          exact hn n (by omega) (quotient_ideal_eq (K := K) (hstep n) he)
        have hil := ih (by omega)
        change d n ≤ d (n+1) at hm
        omega
    exact (Nat.not_succ_le_self c) ((hdim (c+1) le_rfl).trans hi)
  obtain ⟨n, hnc, he⟩ := he
  have hstart : V i ^ n ≤ I ⊔ V i ^ (n+1) :=
    (show V i ^ n ≤ Q n from le_sup_right).trans (le_of_eq he.symm)
  have hall : ∀ d : ℕ, V i ^ n ≤ I ⊔ V i ^ (n+d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have ht := Ideal.mul_mono_left (K := V i) ih
      rw [Ideal.sup_mul, ← pow_succ, ← pow_succ] at ht
      exact hstart.trans (sup_le
        le_sup_left (ht.trans (sup_le (Ideal.mul_le_left.trans le_sup_left) le_sup_right)))
  intro M
  by_cases hm : n ≤ M
  · have ht := hall (M-n)
    rw [Nat.add_sub_of_le hm] at ht
    exact (Ideal.pow_le_pow_right hnc).trans ht
  · exact (Ideal.pow_le_pow_right (show M ≤ c by omega)).trans le_sup_right

end Length
end Singmaster

end Src086
