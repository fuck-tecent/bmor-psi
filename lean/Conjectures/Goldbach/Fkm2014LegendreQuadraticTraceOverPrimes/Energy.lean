import Mathlib
import Conjectures.Goldbach.Fkm2014LegendreQuadraticTraceOverPrimes.InverseEnergy

/- Interval energy identities adapted from team109, revision 7d940ecc8. -/

namespace Fkm2014.FM
open Finset
variable {p : ℕ} [NeZero p]

noncomputable def mass (s : Finset ℕ) (u : ℕ → ZMod p) (d : ZMod p) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, if u i-u j=d then 1 else 0

lemma collect {R : Type*} [Ring R] (s : Finset ℕ) (u : ℕ → ZMod p) (g : ZMod p → R) :
    ∑ i ∈ s, ∑ j ∈ s, g (u i-u j) =
    ∑ d : ZMod p, (∑ i ∈ s, ∑ j ∈ s, if u i-u j=d then (1:R) else 0)*g d := by
  classical
  symm
  simp_rw [sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  rw [sum_comm]
  simp
end Fkm2014.FM

namespace Fkm2014.FM
open Finset
variable {p : ℕ} [NeZero p]

def quads (s : Finset ℕ) (u : ℕ → ZMod p) :=
  ((s ×ˢ s) ×ˢ (s ×ˢ s)).filter (fun x => u x.1.1-u x.1.2 = u x.2.1-u x.2.2)

lemma energy_card (s : Finset ℕ) (u : ℕ → ZMod p) :
    ∑ d : ZMod p, mass s u d ^2 = ((quads s u).card : ℝ) := by
  classical
  have h := collect s u (mass s u)
  change _ = ∑ d : ZMod p, mass s u d * mass s u d at h
  simp only [pow_two, ← h]
  unfold quads
  rw [← sum_boole]
  simp only [sum_product, mass]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro k _
  apply sum_congr rfl; intro l _
  by_cases hh : u i-u j = u k-u l <;> simp [hh, eq_comm]

omit [NeZero p] in
lemma embed_count (s : Finset ℕ) (u : ℕ → ZMod p) {K : ℕ}
    (v : Fin K → ℕ) (idx : ℕ → Fin K) (hinj : Set.InjOn idx (↑s : Set ℕ))
    (c : ZMod p) (hc : IsUnit c) (hu : ∀ i ∈ s, u i = c*(v (idx i) : ZMod p)) :
    (quads s u).card ≤ (univ.filter (fun f : Fin 4 → Fin K =>
      (v (f 0)+v (f 1)) % p = (v (f 2)+v (f 3)) % p)).card := by
  classical
  let F (x : (ℕ × ℕ) × (ℕ × ℕ)) : Fin 4 → Fin K :=
    ![idx x.1.1,idx x.2.2,idx x.2.1,idx x.1.2]
  apply card_le_card_of_injOn F
  · intro x hx
    have hh : (x.1.1 ∈ s ∧ x.1.2 ∈ s) ∧ x.2.1 ∈ s ∧ x.2.2 ∈ s := by
      simpa only [mem_product] using (mem_filter.mp hx).1
    rcases hh with ⟨⟨h1,h2⟩,h3,h4⟩
    have hd : u x.1.1-u x.1.2 = u x.2.1-u x.2.2 := (mem_filter.mp hx).2
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    change Nat.ModEq p (v (idx x.1.1)+v (idx x.2.2)) (v (idx x.2.1)+v (idx x.1.2))
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast
    rw [hu _ h1,hu _ h2,hu _ h3,hu _ h4, ← mul_sub, ← mul_sub] at hd
    have he := hc.mul_left_cancel hd
    linear_combination he
  · intro x hx y hy he
    have mem (z) (hz : z ∈ quads s u) : (z.1.1 ∈ s ∧ z.1.2 ∈ s) ∧ z.2.1 ∈ s ∧ z.2.2 ∈ s := by
      simpa only [mem_product] using (mem_filter.mp hz).1
    obtain ⟨⟨h1,h2⟩,h3,h4⟩ := mem x hx
    obtain ⟨⟨k1,k2⟩,k3,k4⟩ := mem y hy
    exact Prod.ext (Prod.ext (hinj h1 k1 (congrFun he 0)) (hinj h2 k2 (congrFun he 3)))
      (Prod.ext (hinj h3 k3 (congrFun he 2)) (hinj h4 k4 (congrFun he 1)))
end Fkm2014.FM

namespace Fkm2014.FM
open Finset
def valInv (p k : ℕ) := (k : ZMod p)⁻¹.val

lemma interval_energy {p : ℕ} [Fact p.Prime] {s : Finset ℕ} {M K : ℕ} (hK : 0<K)
    (hM : s ⊆ Ioc M (M+K)) (c : ZMod p) (hc : IsUnit c) :
    ∑ d : ZMod p, mass s (fun m => c*(m : ZMod p)⁻¹) d^2 ≤
      ((univ.filter (fun f : Fin 4 → Fin K =>
        (valInv p (M+1+(f 0).val) + valInv p (M+1+(f 1).val)) % p =
        (valInv p (M+1+(f 2).val) + valInv p (M+1+(f 3).val)) % p)).card : ℝ) := by
  let _ : NeZero K := ⟨hK.ne'⟩
  let idx (m : ℕ) := Fin.ofNat K (m-(M+1))
  have rep (m) (hm : m ∈ s) : M+1+(idx m).val=m := by
    have ⟨h1,h2⟩ := mem_Ioc.mp (hM hm)
    have ht : m-(M+1) < K := by omega
    simp only [idx,Fin.val_ofNat,Nat.mod_eq_of_lt ht]
    omega
  rw [energy_card]
  exact_mod_cast embed_count s _ (fun j : Fin K => (((M+1+j.val:ℕ):ZMod p)⁻¹.val)) idx
    (fun i hi j hj he => (rep i hi).symm.trans ((congrArg (fun k : Fin K => M+1+k.val) he).trans (rep j hj)))
    c hc (by intro i hi; rw [rep i hi,ZMod.natCast_zmod_val])

end Fkm2014.FM

namespace Fkm2014.FM
open Finset

lemma energy_bound (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧
    ∀ (p M K : ℕ) [Fact p.Prime], 3 ≤ p → 0 < K → M+K ≤ p-1 →
    ∀ s ⊆ Ioc M (M+K), ∀ c : ZMod p, IsUnit c →
    ∑ d : ZMod p, mass s (fun m => c*(m:ZMod p)⁻¹) d ^ 2 ≤
      C*(p:ℝ)^ε * ((K:ℝ)^(7/2:ℝ)*(p:ℝ)^(-(1/2:ℝ))+(K:ℝ)^2) := by
  obtain ⟨C,hC,h⟩ := Fkm2014.inverseEnergy ε hε
  refine ⟨C,hC,?_⟩
  intro p M K hp hp3 hK hMK s hs c hc
  have hh := h p M K hp3 hp.out hK hMK
  dsimp only at hh
  have hcard : (Icc (M+1) (M+K)).card = K := by rw [Nat.card_Icc]; omega
  rw [hcard,div_self (by positivity : (K:ℝ) ≠ 0), mul_one] at hh
  apply (interval_energy hK hs c hc).trans
  convert hh using 1
  congr 1
  apply congrArg Finset.card
  ext f
  simp [valInv]

end Fkm2014.FM
