import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.DirichletSeries.VerticalOrder

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.SieveMethods.SparseCharacterBound (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

open Real Complex Finset
namespace LixiangAnalyticNumberTheory.SieveMethods

def SparseCharacterBound {ι : Type*} (F : Finset ι) (f : ι→ℕ→ℂ) (L : ℕ) (H C : ℝ) : Prop :=
  ∀(S : ι→Finset ℂ) {K : ℝ}, 0≤K →
  (∀i∈F,∀z∈S i,0≤z.im ∧ z.im<L) →
  (∀i∈F,∀j<L,(((S i).filter fun z => ⌊z.im⌋₊=j).card:ℝ)≤K) →
  ∀(u : ℂ→ℂ),(∀i∈F,∀z∈S i,(u z).re∈Set.Icc (0:ℝ) 1 ∧ (u z).im=z.im) →
  ∀{M : ℕ},1≤M → ∀a : ℕ→ℂ,
  (∑i∈F,∑z∈S i,‖∑n∈Icc M (2*M),a n*f i n*(n:ℂ)^(-u z)‖^2) ≤
    C*(K*M+(∑i∈F,((S i).card:ℝ))*Real.sqrt H*(1+Real.log H))*(∑n∈Icc M (2*M),‖a n‖^2)

def SparseCharacterMean {ι : Type*} (F : Finset ι) (f : ι→ℕ→ℂ) (L : ℕ) (H : ℝ) : Prop :=
  ∃ C : ℝ, 0<C ∧ SparseCharacterBound F f L H C

end LixiangAnalyticNumberTheory.SieveMethods
