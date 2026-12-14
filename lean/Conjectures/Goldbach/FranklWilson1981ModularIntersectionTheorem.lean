import Mathlib

namespace FrWi

variable {K : Type*} [Field K] {n : ℕ}

def psi (S : Finset (Fin n)) : Finset (Fin n) → K := fun T => if S ⊆ T then 1 else 0

def G (n k : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.range (k+1)).biUnion (fun i => Finset.powersetCard i Finset.univ)

lemma mem_G {k : ℕ} {S : Finset (Fin n)} : S ∈ G n k ↔ S.card ≤ k := by
  simp [G, Finset.mem_biUnion, Finset.mem_powersetCard]

lemma card_G (k : ℕ) : (G n k).card ≤ ∑ i ∈ Finset.range (k+1), n.choose i := by
  refine (Finset.card_biUnion_le).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Finset.card_powersetCard]

def W (K : Type*) [Field K] (n k : ℕ) : Submodule K (Finset (Fin n) → K) :=
  Submodule.span K (Set.range (fun S : G n k => (psi S.1 : Finset (Fin n) → K)))

def lin (A : Finset (Fin n)) (c : K) : Finset (Fin n) → K := fun T => ((T ∩ A).card : K) - c

lemma step (A : Finset (Fin n)) (c : K) (k : ℕ) (g : Finset (Fin n) → K)
    (hg : g ∈ W K n k) : lin A c * g ∈ W K n (k+1) := by
  have key : W K n k ≤ (W K n (k+1)).comap (LinearMap.mulLeft K (lin A c)) := by
    rw [W, Submodule.span_le]
    rintro _ ⟨⟨S, hS⟩, rfl⟩
    rw [mem_G] at hS
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
    have e : lin A c * psi S = ∑ i ∈ A, psi (insert i S) - c • psi S := by
      funext T
      simp only [Pi.mul_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        lin, psi]
      by_cases h : S ⊆ T
      · simp only [h, ite_true, mul_one, Finset.insert_subset_iff, and_true]
        congr 1
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]
      · have : ∀ i, ¬ insert i S ⊆ T := fun i hi => h ((Finset.subset_insert i S).trans hi)
        simp [h, this]
    rw [e]
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ => ?_) (Submodule.smul_mem _ _ ?_)
    · exact Submodule.subset_span
        ⟨⟨insert i S, mem_G.2 ((Finset.card_insert_le _ _).trans (by omega))⟩, rfl⟩
    · exact Submodule.subset_span ⟨⟨S, mem_G.2 (by omega)⟩, rfl⟩
  exact key hg

lemma one_mem : (1 : Finset (Fin n) → K) ∈ W K n 0 := by
  have e : (1 : Finset (Fin n) → K) = psi ∅ := by
    funext T
    simp [psi]
  rw [e]
  exact Submodule.subset_span ⟨⟨∅, mem_G.2 (by simp)⟩, rfl⟩

lemma prod_mem (A : Finset (Fin n)) (L : Finset ℕ) :
    (∏ r ∈ L, lin A (r : K)) ∈ W K n L.card := by
  induction L using Finset.induction_on with
  | empty => simpa using (one_mem (K := K) (n := n))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    exact step A _ _ _ ih

theorem main (p n : ℕ) [Fact p.Prime] (L : Finset ℕ) (F : Finset (Finset (Fin n)))
    (hL : ∀ r ∈ L, r < p) (hA : ∀ A ∈ F, A.card % p ∉ L)
    (hAB : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card % p ∈ L) :
    F.card ≤ ∑ i ∈ Finset.range (L.card + 1), n.choose i := by
  set phi : Finset (Fin n) → (Finset (Fin n) → ZMod p) :=
    fun A => ∏ r ∈ L, lin A (r : ZMod p) with hphi
  have ev : ∀ A T, phi A T = ∏ r ∈ L, (((T ∩ A).card : ZMod p) - (r : ZMod p)) := by
    intro A T
    simp [hphi, Finset.prod_apply, lin]
  have diag : ∀ B ∈ F, phi B B ≠ 0 := by
    intro B hB
    rw [ev, Finset.inter_self]
    refine Finset.prod_ne_zero_iff.2 (fun r hr => sub_ne_zero.2 (fun h => ?_))
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hL r hr)] at h
    exact hA B hB (h ▸ hr)
  have off : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → phi A B = 0 := by
    intro A hA' B hB' hne
    rw [ev]
    refine Finset.prod_eq_zero (hAB B hB' A hA' (Ne.symm hne)) ?_
    rw [ZMod.natCast_mod, sub_self]
  have hli : LinearIndependent (ZMod p) (fun A : F => phi A.1) := by
    rw [linearIndependent_iff']
    intro s g hsum B hB
    have h1 := congrFun hsum B.1
    rw [Finset.sum_apply, Finset.sum_eq_single B] at h1
    · simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      exact (mul_eq_zero.1 h1).resolve_right (diag B.1 B.2)
    · intro A _ hne
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [off A.1 A.2 B.1 B.2 (fun h => hne (Subtype.ext h)), mul_zero]
    · intro h
      exact absurd hB h
  let v : F → W (ZMod p) n L.card := fun A => ⟨phi A.1, prod_mem A.1 L⟩
  have hv : LinearIndependent (ZMod p) v := LinearIndependent.of_comp (W (ZMod p) n L.card).subtype hli
  have h1 := hv.fintype_card_le_finrank
  have h2 := finrank_range_le_card (R := ZMod p)
    (fun S : G n L.card => (psi S.1 : Finset (Fin n) → ZMod p))
  rw [Fintype.card_coe] at h1 h2
  exact h1.trans (h2.trans (card_G _))

end FrWi

theorem Conjectures.Goldbach.FranklWilson1981ModularIntersectionTheorem : (
letI := Classical.propDecidable;
∀ (p n : ℕ) (L : Finset ℕ) (F : Finset (Finset (Fin n))),
  Nat.Prime p →
  (∀ r ∈ L, r < p) →
  (∀ A ∈ F, A.card % p ∉ L) →
  (∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card % p ∈ L) →
  F.card ≤ Finset.sum (Finset.range (L.card + 1)) (fun i => Nat.choose n i)
) := by
  intro p n L F hp hL hA hAB
  have : Fact p.Prime := ⟨hp⟩
  refine FrWi.main p n L F hL hA ?_
  intro A hA' B hB' hne
  convert hAB A hA' B hB' hne
