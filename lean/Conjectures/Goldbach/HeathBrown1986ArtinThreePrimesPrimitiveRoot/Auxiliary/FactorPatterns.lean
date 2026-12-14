import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.LowerSet
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.SwitchCount
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.BalancedDef

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/FactorPatterns.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# Removing the unwanted factorizations of (p − 1) / 4

Four prime factors, counted with multiplicity, would give a product
at least H. Of the remaining possibilities we remove triples and
semiprimes with both factors below the larger threshold.
-/

noncomputable section
namespace HBFixedSieve
open Finset
open scoped Classical

private theorem take_factor {n : ℕ} (hn : 1 < n) (h : ¬n.Prime) :
    ∃ a b : ℕ, a.Prime ∧ 1 < b ∧ n = a*b := by
  obtain ⟨a,ha,b,he⟩ := Nat.exists_prime_and_dvd hn.ne'
  have hb : 1 < b := by
    rcases b with _ | _ | b
    · simp at he
      omega
    · simp at he
      exact (h (he.symm ▸ ha)).elim
    · omega
  exact ⟨a,b,ha,hb,he⟩

private theorem last_factor {H a b c : ℕ} (hc : 1 < c)
    (hu : a*b*c < H) (ha : (H:ℝ)^((1:ℝ)/4) ≤ a)
    (hb : (H:ℝ)^((1:ℝ)/4) ≤ b)
    (hl : ∀ d : ℕ, d.Prime → d ∣ c → (H:ℝ)^((1:ℝ)/4) ≤ d) : c.Prime := by
  by_contra hn
  obtain ⟨u,v,hu',hv,rfl⟩ := take_factor hc hn
  obtain ⟨w,hw,hvw⟩ := Nat.exists_prime_and_dvd hv.ne'
  have h₁ := hl u hu' (dvd_mul_right _ _)
  have h₂ := (hl w hw (hvw.trans (dvd_mul_left _ _))).trans
    (Nat.cast_le.mpr (Nat.le_of_dvd (by omega) hvw))
  have hH : (H:ℝ) ≤ ((a*b*(u*v):ℕ):ℝ) := calc
    _ = ((H:ℝ)^((1:ℝ)/4))^4 := by
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
    _ = (H:ℝ)^((1:ℝ)/4) * (H:ℝ)^((1:ℝ)/4) *
        ((H:ℝ)^((1:ℝ)/4) * (H:ℝ)^((1:ℝ)/4)) := by ring
    _ ≤ _ := by push_cast; gcongr
  exact hu.not_ge (Nat.cast_le.mp hH)

private theorem semiprime_cases {H p a b : ℕ} {δ : ℝ}
    (hp : p.Prime) (hu : p < H) (hres : p % 120 = 53)
    (ha : a.Prime) (hb : b.Prime) (hab : a ≤ b) (he : (p-1)/4 = a*b)
    (hla : (H:ℝ)^((1:ℝ)/4+δ) ≤ a) :
    p ∈ sieveSet H δ ∪ balanced H δ := by
  have hp₀ : 5 < p := by omega
  by_cases hh : (H:ℝ)^((1:ℝ)/2+δ) ≤ b
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hu.le⟩,
      hp,hp₀,Or.inl hres,a,ha,hla,Or.inr ⟨b,hb,hh,he⟩⟩)
  · refine mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hu.le⟩,
      hp,a,b,ha,hb,hab,lt_of_not_ge hh,?_⟩)
    rw [mul_assoc,← he]
    omega

theorem lower_cover {H : ℕ} {δ : ℝ} (hδ : δ ≤ 1/10000) :
    lowerSet H ⊆ (sieveSet H δ ∪ balanced H δ) ∪ switchSet H := by
  intro p hp
  obtain ⟨hu,hp,hres,hq⟩ := mem_filter.mp hp
  have hlt := mem_range.mp hu
  have hp₀ : 5 < p := by omega
  have hH : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  let m := (p-1)/4
  have hm : 1 < m := by unfold m; omega
  have hrough {d : ℕ} (hd : d.Prime) (h : d ∣ m) :
      (H:ℝ)^((1:ℝ)/4) ≤ d :=
    (Real.rpow_le_rpow_of_exponent_le hH (show (1:ℝ)/4 ≤ 2501/10000 by norm_num)).trans
      (hq d hd h)
  have hsize {d : ℕ} (hd : d.Prime) (h : d ∣ m) :
      (H:ℝ)^((1:ℝ)/4+δ) ≤ d :=
    (Real.rpow_le_rpow_of_exponent_le hH (show (1:ℝ)/4+δ ≤ 2501/10000 by linarith)).trans
      (hq d hd h)
  by_cases hm' : m.Prime
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hp.two_le,hlt.le⟩, hp,hp₀,Or.inl hres,m,hm',hsize hm' dvd_rfl,Or.inl rfl⟩))
  obtain ⟨a,b,ha,hb,he⟩ := take_factor hm hm'
  have had : a ∣ m := ⟨b,he⟩
  have hbd : b ∣ m := ⟨a,he.trans (Nat.mul_comm _ _)⟩
  by_cases hpb : b.Prime
  · apply mem_union_left
    rcases le_total a b with h|h
    · exact semiprime_cases hp hlt hres ha hpb h he (hsize ha had)
    · exact semiprime_cases hp hlt hres hpb ha h (he.trans (Nat.mul_comm _ _)) (hsize hpb hbd)
  obtain ⟨v,w,hv,hw,rfl⟩ := take_factor hb hpb
  have hvd := (dvd_mul_right v w).trans hbd
  have hwd := (dvd_mul_left w v).trans hbd
  have he' : m = a*v*w := he.trans (Nat.mul_assoc a v w).symm
  have hwp := last_factor hw (show a*v*w < H by rw [← he']; unfold m; omega)
    (hrough ha had) (hrough hv hvd) (fun d hd h => hrough hd (h.trans hwd))
  exact mem_union_right _ (mem_filter.mpr
    ⟨hu,hp,hres,a,v,w,ha,hv,hwp,hrough ha had,hrough hv hvd,hrough hwp hwd,he'⟩)

end HBFixedSieve
