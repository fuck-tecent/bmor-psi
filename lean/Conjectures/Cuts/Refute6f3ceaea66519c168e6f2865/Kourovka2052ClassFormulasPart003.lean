import Conjectures.Cuts.Refute6f3ceaea66519c168e6f2865.Kourovka2052ClassFormulasPart002
import Conjectures.Cuts.Refute6f3ceaea66519c168e6f2865.Kourovka2052Spec
import Mathlib.GroupTheory.CommutingProbability
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-
MIT License

Copyright (c) 2026 Sohaib Ali

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

来源 https://github.com/SohaibAli9/math-research
改动：证明分片、导入重定位、冻结声明桥接。
-/
section
namespace Kourovka2052
universe u
open Subgroup
section NormalSylowDichotomy

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma isMulCommutative_of_card_eq_prime_sq {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card G = p ^ 2) :
    IsMulCommutative G := by
  have : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p G := IsPGroup.of_card hcard
  let Z := Subgroup.center G
  
  have hp_dvd_Z : p ∣ Nat.card Z := by
    let : MulAction G G :=
      { smul := fun g x => g * x * g⁻¹
        one_smul := fun x => by change 1 * x * 1⁻¹ = x; group
        mul_smul := fun a b x => by change (a * b) * x * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹; group }
    have hmod := hpg.card_modEq_card_fixedPoints G
    have hfix : Nat.card (MulAction.fixedPoints G G) = Nat.card Z := by
      apply Nat.card_congr
      exact
        { toFun := fun ⟨x, hx⟩ => ⟨x, Subgroup.mem_center_iff.mpr fun g => by
            have h1 : g * x * g⁻¹ = x := hx g
            calc g * x = (g * x * g⁻¹) * g := by group
              _ = x * g := by rw [h1]⟩
          invFun := fun ⟨x, hx⟩ => ⟨x, fun g => by
            have h1 := Subgroup.mem_center_iff.mp hx g
            calc g * x * g⁻¹ = (x * g) * g⁻¹ := by rw [h1]
              _ = x := by group⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hfix, hcard] at hmod
    have h0 : p ^ 2 ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self p (by norm_num))
    exact Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans h0)
  have hZ_dvd : Nat.card Z ∣ p ^ 2 := hcard ▸ Subgroup.card_subgroup_dvd_card Z
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hZ_dvd
  have hk_ne0 : k ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hk_eq
    exact hp.not_dvd_one (hk_eq ▸ hp_dvd_Z)
  have hquot_cyc : IsCyclic (G ⧸ Z) := by
    have hidx : Nat.card (G ⧸ Z) = p ^ (2 - k) := by
      rw [← Subgroup.index_eq_card]
      have hlag := Subgroup.card_mul_index Z
      rw [hk_eq, hcard] at hlag
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k)
      rw [hlag, ← pow_add, Nat.add_sub_cancel' hk_le]
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · exact isCyclic_of_prime_card (by simpa using hidx)
    · have h1 : Nat.card (G ⧸ Z) = 1 := by simpa using hidx
      have : Subsingleton (G ⧸ Z) := (Nat.card_eq_one_iff_unique.mp h1).1
      exact ⟨⟨1, fun x => ⟨0, Subsingleton.elim _ _⟩⟩⟩
  
  obtain ⟨q₀, hq₀⟩ := hquot_cyc.exists_generator
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q₀
  refine ⟨⟨fun x y => ?_⟩⟩
  obtain ⟨m, hm⟩ := hq₀ (QuotientGroup.mk x)
  obtain ⟨n, hn⟩ := hq₀ (QuotientGroup.mk y)
  have hzm : (g ^ m)⁻¹ * x ∈ Z := QuotientGroup.eq.mp (by rwa [QuotientGroup.mk_zpow])
  have hzn : (g ^ n)⁻¹ * y ∈ Z := QuotientGroup.eq.mp (by rwa [QuotientGroup.mk_zpow])
  set zx := (g ^ m)⁻¹ * x
  set zy := (g ^ n)⁻¹ * y
  have hx : x = g ^ m * zx := by simp [zx]
  have hy : y = g ^ n * zy := by simp [zy]
  have hzx_comm : ∀ a : G, a * zx = zx * a := Subgroup.mem_center_iff.mp hzm
  have hzy_comm : ∀ a : G, a * zy = zy * a := Subgroup.mem_center_iff.mp hzn
  have hg_comm : g ^ m * g ^ n = g ^ n * g ^ m := by rw [← zpow_add, ← zpow_add, add_comm]
  calc x * y = g ^ m * zx * (g ^ n * zy) := by rw [hx, hy]
    _ = g ^ m * (zx * g ^ n) * zy := by group
    _ = g ^ m * (g ^ n * zx) * zy := by rw [← hzx_comm]
    _ = (g ^ m * g ^ n) * (zx * zy) := by group
    _ = (g ^ n * g ^ m) * (zy * zx) := by rw [hg_comm, hzx_comm]
    _ = g ^ n * (g ^ m * zy) * zx := by group
    _ = g ^ n * (zy * g ^ m) * zx := by rw [hzy_comm]
    _ = (g ^ n * zy) * (g ^ m * zx) := by group
    _ = y * x := by rw [hx, hy]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma exists_sq_in_galoisField2 {p : ℕ} [Fact p.Prime] (hp : p.Prime) (hodd : Odd p) (a : ZMod p) :
    ∃ δ : GaloisField p 2, δ ^ 2 = algebraMap (ZMod p) (GaloisField p 2) a := by
  classical
  let K := GaloisField p 2
  let ι : ZMod p →+* K := algebraMap (ZMod p) K
  by_cases ha : a = 0
  · subst ha; exact ⟨0, by simp⟩
  · have hia : ι a ≠ 0 := by
      intro h0
      exact ha ((RingHom.injective ι) (h0.trans (map_zero ι).symm))
    let u : Kˣ := Units.mk0 (ι a) hia
    have hK_card : Nat.card K = p ^ 2 := GaloisField.card p 2 (by norm_num)
    have hKu_card : Nat.card Kˣ = p ^ 2 - 1 := by
      have : Fintype K := Fintype.ofFinite K
      rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hK_card]
    obtain ⟨γ, hγ⟩ := (inferInstance : IsCyclic Kˣ).exists_generator
    have hγ_ord : orderOf γ = p ^ 2 - 1 := by
      rw [← hKu_card, ← Nat.card_zpowers]
      have htop : Subgroup.zpowers γ = ⊤ := by
        rw [eq_top_iff]; intro x _; exact hγ x
      rw [htop, Subgroup.card_top]
    obtain ⟨t, ht⟩ := hγ u
    
    have hex_nat : ∃ k : ℕ, γ ^ k = u := by
      have hord_pos : (0 : ℤ) < orderOf γ := Int.natCast_pos.mpr (orderOf_pos γ)
      let k := (t % (orderOf γ : ℤ)).toNat
      have hmod_nonneg : 0 ≤ t % (orderOf γ : ℤ) := Int.emod_nonneg t (ne_of_gt hord_pos)
      refine ⟨k, ?_⟩
      rw [← zpow_natCast, show (k : ℤ) = t % (orderOf γ : ℤ) from Int.toNat_of_nonneg hmod_nonneg]
      rw [← ht]
      have hdiv := Int.emod_add_mul_ediv t (orderOf γ : ℤ)
      calc γ ^ (t % (orderOf γ : ℤ))
          = γ ^ (t % (orderOf γ : ℤ)) * (γ ^ (orderOf γ : ℤ)) ^ (t / (orderOf γ : ℤ)) := by
            rw [zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
        _ = γ ^ (t % (orderOf γ : ℤ) + (orderOf γ : ℤ) * (t / (orderOf γ : ℤ))) := by
            rw [← zpow_mul, ← zpow_add]
        _ = γ ^ t := by rw [hdiv]
    obtain ⟨k, hk⟩ := hex_nat

    have hu_pow : u ^ (p - 1) = 1 := by
      apply Units.ext
      change (ι a) ^ (p - 1) = 1
      rw [← map_pow, ZMod.pow_card_sub_one_eq_one ha, map_one]
    have hγ_pow : γ ^ (k * (p - 1)) = 1 := by rw [pow_mul, hk, hu_pow]
    have hdvd1 : p ^ 2 - 1 ∣ k * (p - 1) := by
      rw [← hγ_ord]; exact orderOf_dvd_of_pow_eq_one hγ_pow
    have hfact : p ^ 2 - 1 = (p + 1) * (p - 1) := by
      have hp1 : 1 ≤ p := hp.one_le
      zify [hp1, show 1 ≤ p ^ 2 from Nat.one_le_pow 2 p hp.pos]
      ring
    rw [hfact] at hdvd1
    have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have hdvd2 : p + 1 ∣ k := (Nat.mul_dvd_mul_iff_right hp1_pos).mp hdvd1
    have h2_dvd_p1 : 2 ∣ p + 1 := by
      obtain ⟨m, rfl⟩ := hodd
      exact ⟨m + 1, by ring⟩
    obtain ⟨m, hm⟩ := dvd_trans h2_dvd_p1 hdvd2
    refine ⟨(γ ^ m : Kˣ).1, ?_⟩
    have hsq : ((γ ^ m : Kˣ) ^ 2 : Kˣ) = u := by
      rw [← pow_mul, mul_comm, ← hm, hk]
    exact congrArg Units.val hsq

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma galoisField2_pow_p_eq_self_iff {p : ℕ} [Fact p.Prime] (hp : p.Prime) (x : GaloisField p 2) :
    x ^ p = x ↔ ∃ a : ZMod p, algebraMap (ZMod p) (GaloisField p 2) a = x := by
  let K := GaloisField p 2
  let ι : ZMod p →+* K := algebraMap (ZMod p) K
  constructor
  · intro hx
    classical
    have : Fintype K := Fintype.ofFinite K
    let f : Polynomial K := Polynomial.X ^ p - Polynomial.X
    have hf_deg : f.natDegree = p := by
      have hp_gt1 : 1 < p := hp.one_lt
      have hdeg1 : (Polynomial.X ^ p : Polynomial K).natDegree = p := Polynomial.natDegree_X_pow p
      have hdeg2 : (Polynomial.X : Polynomial K).natDegree = 1 := Polynomial.natDegree_X
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [hdeg1, hdeg2]; exact hp_gt1), hdeg1]
    have hf_ne : f ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hf_deg
      exact hp.ne_zero hf_deg.symm
    let S : Finset K := Finset.univ.filter (fun y : K => y ^ p = y)
    let Im : Finset K := Finset.univ.image ι
    have hIm_sub : Im ⊆ S := by
      intro y hy
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← map_pow, ZMod.pow_card]
    have hIm_card : Im.card = p := by
      rw [Finset.card_image_of_injective _ (RingHom.injective ι), Finset.card_univ, ZMod.card]
    have hS_sub_roots : S ⊆ f.roots.toFinset := by
      intro y hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
      have hy' : y ^ p = y := (Finset.mem_filter.mp hy).2
      simp [f, hy']
    have hS_card_le : S.card ≤ p := by
      calc S.card ≤ f.roots.toFinset.card := Finset.card_le_card hS_sub_roots
        _ ≤ f.roots.card := Multiset.toFinset_card_le _
        _ ≤ f.natDegree := Polynomial.card_roots' f
        _ = p := hf_deg
    have hEq : Im = S := Finset.eq_of_subset_of_card_le hIm_sub (by rw [hIm_card]; exact hS_card_le)
    have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    rw [← hEq] at hxS
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hxS
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    rw [← map_pow, ZMod.pow_card]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma odd_group_two_fixed_points_has_two_global_fixed {L α : Type*}
    [Group L] [Finite L] [Finite α] [MulAction L α]
    (hodd : Odd (Nat.card L)) (hgt1 : 1 < Nat.card L)
    (htwo : ∀ g : L, g ≠ 1 → Nat.card { x : α // g • x = x } = 2) :
    ∃ x₁ x₂ : α, x₁ ≠ x₂ ∧ ∀ x : α, (∀ g : L, g • x = x) ↔ x = x₁ ∨ x = x₂ := by
  classical
  have : Fintype L := Fintype.ofFinite L
  have : Fintype α := Fintype.ofFinite α
  let n := Fintype.card L
  have hn_eq : n = Nat.card L := (Nat.card_eq_fintype_card (α := L)).symm
  have hn_gt1 : 1 < n := hn_eq ▸ hgt1
  have hn_odd : Odd n := hn_eq ▸ hodd
  
  let Pairs : Finset (L × α) := Finset.univ.filter (fun p : L × α => p.1 ≠ 1 ∧ p.1 • p.2 = p.2)
  
  have hway1 : Pairs.card = 2 * (n - 1) := by
    have hpairs_eq : Pairs.card = ∑ g : L, if g ≠ 1 then
        (Finset.univ.filter (fun x : α => g • x = x)).card else 0 := by
      calc Pairs.card
          = ∑ p : L × α, if p.1 ≠ 1 ∧ p.1 • p.2 = p.2 then 1 else 0 := by
            rw [Finset.card_filter]
        _ = ∑ g : L, ∑ x : α, if g ≠ 1 ∧ g • x = x then 1 else 0 := Fintype.sum_prod_type _
        _ = ∑ g : L, if g ≠ 1 then (Finset.univ.filter (fun x : α => g • x = x)).card else 0 := by
            refine Finset.sum_congr rfl (fun g _ => ?_)
            by_cases hg : g ≠ 1
            · rw [ite_eq_left_iff.mpr (fun h => absurd hg h), Finset.card_filter]
              refine Finset.sum_congr rfl (fun x _ => by simp [hg])
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hg)]
              refine Finset.sum_eq_zero (fun x _ => by simp [hg])
    rw [hpairs_eq]
    have hterm : ∀ g : L, (if g ≠ 1 then (Finset.univ.filter (fun x : α => g • x = x)).card else 0) =
        if g ≠ 1 then 2 else 0 := by
      intro g
      split_ifs with hg
      · rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, htwo g hg]
      · rfl
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    have hcard_ne1 : (Finset.univ.filter (fun g : L => g ≠ 1)).card = n - 1 := by
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset L)) (p := fun g : L => g ≠ 1)
      have h2 : (Finset.univ.filter (fun g : L => ¬ g ≠ 1)).card = 1 := by
        have : Finset.univ.filter (fun g : L => ¬ g ≠ 1) = {1} := by ext g; simp
        rw [this, Finset.card_singleton]
      rw [h2, Finset.card_univ] at h1
      omega
    rw [hcard_ne1, mul_comm]
  
  let Q := MulAction.orbitRel.Quotient L α
  have : Fintype Q := Fintype.ofFinite Q
  let orbSize (ω : Q) : ℕ := Fintype.card (MulAction.orbit L (Quotient.out ω))
  let stabSize (ω : Q) : ℕ := Fintype.card (MulAction.stabilizer L (Quotient.out ω))
  have horb_stab : ∀ ω : Q, orbSize ω * stabSize ω = n :=
    fun ω => MulAction.card_orbit_mul_card_stabilizer_eq_card_group L (Quotient.out ω)
  have horb_pos : ∀ ω : Q, 0 < orbSize ω := fun ω => Fintype.card_pos_iff.mpr
    ⟨⟨Quotient.out ω, MulAction.mem_orbit_self _⟩⟩
  have hstab_pos : ∀ ω : Q, 0 < stabSize ω := fun ω => Fintype.card_pos_iff.mpr
    ⟨⟨1, one_mem _⟩⟩
  have hway2 : Pairs.card = ∑ ω : Q, (n - orbSize ω) := by
    
    have hx_sum : Pairs.card = ∑ x : α, (Fintype.card (MulAction.stabilizer L x) - 1) := by
      calc Pairs.card
          = ∑ p : L × α, if p.1 ≠ 1 ∧ p.1 • p.2 = p.2 then 1 else 0 := by
            rw [Finset.card_filter]
        _ = ∑ x : α, ∑ g : L, if g ≠ 1 ∧ g • x = x then 1 else 0 := by
            rw [Fintype.sum_prod_type_right]
        _ = ∑ x : α, (Fintype.card (MulAction.stabilizer L x) - 1) := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            have h1 : (∑ g : L, if g ≠ 1 ∧ g • x = x then 1 else 0) + 1 =
                Fintype.card (MulAction.stabilizer L x) := by
              rw [Fintype.card_subtype]
              have hsplit : ∑ g : L, (if g • x = x then 1 else 0) =
                  (∑ g : L, if g ≠ 1 ∧ g • x = x then 1 else 0) +
                  (∑ g : L, if g = 1 ∧ g • x = x then 1 else 0) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl (fun g _ => ?_)
                by_cases hg : g = 1 <;> by_cases hgx : g • x = x <;> simp [hg, hgx]
              have h1term : ∑ g : L, (if g = 1 ∧ g • x = x then 1 else 0) = 1 := by
                rw [Finset.sum_eq_single (1 : L)]
                · simp
                · intro g _ hg; simp [hg]
                · intro h; exact absurd (Finset.mem_univ _) h
              have hcard_eq : (Finset.univ.filter (fun g : L => g ∈ MulAction.stabilizer L x)).card =
                  ∑ g : L, if g • x = x then 1 else 0 := by
                rw [Finset.card_filter]
                refine Finset.sum_congr rfl (fun g _ => by simp [MulAction.mem_stabilizer_iff])
              rw [hcard_eq, hsplit, h1term]
            omega
    rw [hx_sum]
    
    let qmap : α → Q := Quotient.mk''
    have hgroup : ∑ x : α, (Fintype.card (MulAction.stabilizer L x) - 1) =
        ∑ ω : Q, ∑ x ∈ Finset.univ.filter (fun x : α => qmap x = ω),
          (Fintype.card (MulAction.stabilizer L x) - 1) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := qmap) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [hgroup]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    have hconst : ∀ x ∈ Finset.univ.filter (fun x : α => qmap x = ω),
        Fintype.card (MulAction.stabilizer L x) = stabSize ω := by
      intro x hx
      have hrel : MulAction.orbitRel L α x (Quotient.out ω) :=
        Quotient.exact' ((Finset.mem_filter.mp hx).2.trans (Quotient.out_eq' ω).symm)
      obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.mp hrel
      apply Fintype.card_congr
      exact
        { toFun := fun ⟨h, hh⟩ => ⟨g⁻¹ * h * g, by
            rw [MulAction.mem_stabilizer_iff] at hh ⊢
            rw [mul_smul, mul_smul, hh, inv_smul_smul]⟩
          invFun := fun ⟨h, hh⟩ => ⟨g * h * g⁻¹, by
            rw [MulAction.mem_stabilizer_iff] at hh ⊢
            rw [mul_smul, mul_smul, inv_smul_smul, hh]⟩
          left_inv := fun ⟨h, _⟩ => Subtype.ext (by group)
          right_inv := fun ⟨h, _⟩ => Subtype.ext (by group) }
    have hfilt_card : (Finset.univ.filter (fun x : α => qmap x = ω)).card = orbSize ω := by
      rw [← Fintype.card_subtype]
      apply Fintype.card_congr
      exact
        { toFun := fun ⟨x, hx⟩ => ⟨x, MulAction.orbitRel_apply.mp
            (Quotient.exact' (hx.trans (Quotient.out_eq' ω).symm))⟩
          invFun := fun ⟨x, hx⟩ => ⟨x, (Quotient.sound' (MulAction.orbitRel_apply.mpr hx)).trans
            (Quotient.out_eq' ω)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [Finset.sum_congr rfl (fun x hx => congrArg (· - 1) (hconst x hx)),
      Finset.sum_const, hfilt_card, smul_eq_mul, Nat.mul_sub_left_distrib, horb_stab ω, mul_one]
  
  let Ω' : Finset Q := Finset.univ.filter (fun ω : Q => 1 < stabSize ω)
  have hsum_Ω' : 2 * (n - 1) = ∑ ω ∈ Ω', (n - orbSize ω) := by
    rw [← hway1, hway2, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω : Q => 1 < stabSize ω)]
    have hzero : ∑ ω ∈ Finset.univ.filter (fun ω : Q => ¬ 1 < stabSize ω), (n - orbSize ω) = 0 := by
      apply Finset.sum_eq_zero
      intro ω hω
      have hs1 : stabSize ω = 1 := by
        have := hstab_pos ω; have := (Finset.mem_filter.mp hω).2; omega
      have ho : orbSize ω = n := by have := horb_stab ω; rw [hs1, mul_one] at this; exact this
      omega
    rw [hzero, add_zero]

  have hlower : ∀ ω ∈ Ω', 2 * n ≤ 3 * (n - orbSize ω) := by
    intro ω hω
    have hs_gt1 : 1 < stabSize ω := (Finset.mem_filter.mp hω).2
    have hs_dvd : stabSize ω ∣ n := ⟨orbSize ω, by rw [mul_comm]; exact (horb_stab ω).symm⟩
    have hs_odd : Odd (stabSize ω) := hn_odd.of_dvd_nat hs_dvd
    have hs_ge3 : 3 ≤ stabSize ω := by
      obtain ⟨k, hk⟩ := hs_odd; omega
    have h3o : 3 * orbSize ω ≤ n := by
      calc 3 * orbSize ω ≤ stabSize ω * orbSize ω := Nat.mul_le_mul_right _ hs_ge3
        _ = n := by rw [mul_comm]; exact horb_stab ω
    omega
  have hupper : ∀ ω ∈ Ω', n - orbSize ω ≤ n - 1 := by
    intro ω _
    have := horb_pos ω; omega
  have hΩ'_le2 : Ω'.card ≤ 2 := by
    have h1 : Ω'.card * (2 * n) ≤ 3 * (2 * (n - 1)) := by
      calc Ω'.card * (2 * n) = ∑ _ω ∈ Ω', (2 * n) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ ω ∈ Ω', 3 * (n - orbSize ω) := Finset.sum_le_sum hlower
        _ = 3 * ∑ ω ∈ Ω', (n - orbSize ω) := by rw [Finset.mul_sum]
        _ = 3 * (2 * (n - 1)) := by rw [← hsum_Ω']
    by_contra hgt
    have h3 : 3 ≤ Ω'.card := by omega
    have h2 : 3 * (2 * n) ≤ Ω'.card * (2 * n) := Nat.mul_le_mul_right (2 * n) h3
    omega
  have hΩ'_ge2 : 2 ≤ Ω'.card := by
    have h1 : 2 * (n - 1) ≤ Ω'.card * (n - 1) := by
      calc 2 * (n - 1) = ∑ ω ∈ Ω', (n - orbSize ω) := hsum_Ω'
        _ ≤ ∑ _ω ∈ Ω', (n - 1) := Finset.sum_le_sum hupper
        _ = Ω'.card * (n - 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hpos : 0 < n - 1 := by omega
    exact Nat.le_of_mul_le_mul_right h1 hpos
  have hΩ'_card : Ω'.card = 2 := le_antisymm hΩ'_le2 hΩ'_ge2
  obtain ⟨ω₁, ω₂, hωne, hΩ'_eq⟩ := Finset.card_eq_two.mp hΩ'_card
  have hsum2 : 2 * (n - 1) = (n - orbSize ω₁) + (n - orbSize ω₂) := by
    rw [hsum_Ω', hΩ'_eq, Finset.sum_pair hωne]
  have ho1_pos := horb_pos ω₁
  have ho2_pos := horb_pos ω₂
  have ho1_le : orbSize ω₁ ≤ n := by have := horb_stab ω₁; have := hstab_pos ω₁; nlinarith
  have ho2_le : orbSize ω₂ ≤ n := by have := horb_stab ω₂; have := hstab_pos ω₂; nlinarith
  have ho1_eq1 : orbSize ω₁ = 1 := by omega
  have ho2_eq1 : orbSize ω₂ = 1 := by omega
  let x₁ := Quotient.out ω₁
  let x₂ := Quotient.out ω₂
  have hx_ne : x₁ ≠ x₂ := fun h => hωne (by
    have h' : Quotient.out ω₁ = Quotient.out ω₂ := h
    rw [← Quotient.out_eq' ω₁, ← Quotient.out_eq' ω₂, h'])
  have hx1_fix : ∀ g : L, g • x₁ = x₁ := by
    intro g
    have hsub : Subsingleton (MulAction.orbit L x₁) :=
      Fintype.card_le_one_iff_subsingleton.mp (by change orbSize ω₁ ≤ 1; omega)
    exact congrArg Subtype.val (Subsingleton.elim ⟨g • x₁, MulAction.mem_orbit x₁ g⟩ ⟨x₁, MulAction.mem_orbit_self x₁⟩)
  have hx2_fix : ∀ g : L, g • x₂ = x₂ := by
    intro g
    have hsub : Subsingleton (MulAction.orbit L x₂) :=
      Fintype.card_le_one_iff_subsingleton.mp (by change orbSize ω₂ ≤ 1; omega)
    exact congrArg Subtype.val (Subsingleton.elim ⟨g • x₂, MulAction.mem_orbit x₂ g⟩ ⟨x₂, MulAction.mem_orbit_self x₂⟩)
  refine ⟨x₁, x₂, hx_ne, fun x => ⟨fun hxfix => ?_, fun h => by rcases h with rfl | rfl <;> assumption⟩⟩
  
  have hex_g : ∃ g₀ : L, g₀ ≠ 1 := by
    by_contra hall
    push Not at hall
    have : Subsingleton L := ⟨fun a b => by rw [hall a, hall b]⟩
    have : Fintype.card L ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr this
    omega
  obtain ⟨g₀, hg₀⟩ := hex_g
  let Fg : Finset α := Finset.univ.filter (fun y : α => g₀ • y = y)
  have hFg_card : Fg.card = 2 := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact htwo g₀ hg₀
  have hpair_sub : ({x₁, x₂} : Finset α) ⊆ Fg := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hy with rfl | rfl
    · exact hx1_fix g₀
    · exact hx2_fix g₀
  have hpair_card : ({x₁, x₂} : Finset α).card = 2 := Finset.card_pair hx_ne
  have hEq : ({x₁, x₂} : Finset α) = Fg := Finset.eq_of_subset_of_card_le hpair_sub (by omega)
  have hx_in : x ∈ ({x₁, x₂} : Finset α) := by
    rw [hEq, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hxfix g₀⟩
  simpa using hx_in

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
abbrev Vec2NZ (K : Type*) [Field K] := { v : Fin 2 → K // v ≠ 0 }

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def projLineSetoid (K : Type*) [Field K] : Setoid (Vec2NZ K) where
  r u v := u.1 0 * v.1 1 = u.1 1 * v.1 0
  iseqv :=
    { refl := fun u => mul_comm _ _
      symm := fun {u v} h => by linear_combination -h
      trans := fun {u v w} h1 h2 => by
        by_cases hv0 : v.1 0 = 0
        · have hv1 : v.1 1 ≠ 0 := by
            intro hv1
            apply v.2; ext i; fin_cases i <;> assumption
          have hmul : v.1 1 * (u.1 0 * w.1 1) = v.1 1 * (u.1 1 * w.1 0) := by
            calc v.1 1 * (u.1 0 * w.1 1) = (u.1 0 * v.1 1) * w.1 1 := by ring
              _ = (u.1 1 * v.1 0) * w.1 1 := by rw [h1]
              _ = u.1 1 * (v.1 0 * w.1 1) := by ring
              _ = u.1 1 * (v.1 1 * w.1 0) := by rw [h2]
              _ = v.1 1 * (u.1 1 * w.1 0) := by ring
          exact mul_left_cancel₀ hv1 hmul
        · have hmul : v.1 0 * (u.1 0 * w.1 1) = v.1 0 * (u.1 1 * w.1 0) := by
            calc v.1 0 * (u.1 0 * w.1 1) = u.1 0 * (v.1 0 * w.1 1) := by ring
              _ = u.1 0 * (v.1 1 * w.1 0) := by rw [h2]
              _ = (u.1 0 * v.1 1) * w.1 0 := by ring
              _ = (u.1 1 * v.1 0) * w.1 0 := by rw [h1]
              _ = v.1 0 * (u.1 1 * w.1 0) := by ring
          exact mul_left_cancel₀ hv0 hmul }

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
abbrev ProjLine (K : Type*) [Field K] := Quotient (projLineSetoid K)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma projLine_mk_eq_iff {K : Type*} [Field K] (u v : Vec2NZ K) :
    (Quotient.mk (projLineSetoid K) u : ProjLine K) = Quotient.mk (projLineSetoid K) v ↔
      u.1 0 * v.1 1 = u.1 1 * v.1 0 :=
  Quotient.eq (r := projLineSetoid K)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def mulVecNZ {K : Type*} [Field K] (A : GL (Fin 2) K) (v : Vec2NZ K) : Vec2NZ K :=
  ⟨A.1.mulVec v.1, fun h0 => v.2 (by
    have h1 : A.2.mulVec (A.1.mulVec v.1) = A.2.mulVec 0 := congrArg A.2.mulVec h0
    rw [Matrix.mulVec_mulVec, A.inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1)⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
instance projLineMulAction {K : Type*} [Field K] : MulAction (GL (Fin 2) K) (ProjLine K) where
  smul A := Quotient.lift (fun v => Quotient.mk (projLineSetoid K) (mulVecNZ A v)) (fun u v huv => by
    apply Quotient.sound
    change u.1 0 * v.1 1 = u.1 1 * v.1 0 at huv
    change (A.1.mulVec u.1) 0 * (A.1.mulVec v.1) 1 = (A.1.mulVec u.1) 1 * (A.1.mulVec v.1) 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) * huv)
  one_smul q := by
    induction q using Quotient.inductionOn with
    | h v =>
      apply Quotient.sound
      change ((1 : Matrix (Fin 2) (Fin 2) K).mulVec v.1) 0 * v.1 1 =
        ((1 : Matrix (Fin 2) (Fin 2) K).mulVec v.1) 1 * v.1 0
      rw [Matrix.one_mulVec, mul_comm]
  mul_smul A B q := by
    induction q using Quotient.inductionOn with
    | h v =>
      apply Quotient.sound
      change ((A.1 * B.1).mulVec v.1) 0 * (A.1.mulVec (B.1.mulVec v.1)) 1 =
        ((A.1 * B.1).mulVec v.1) 1 * (A.1.mulVec (B.1.mulVec v.1)) 0
      rw [Matrix.mulVec_mulVec, mul_comm]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma projLine_smul_mk {K : Type*} [Field K] (A : GL (Fin 2) K) (v : Vec2NZ K) :
    A • (Quotient.mk (projLineSetoid K) v : ProjLine K) =
      Quotient.mk (projLineSetoid K) (mulVecNZ A v) :=
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma cramer2_decomp {K : Type*} [Field K] (v₁ v₂ w : Fin 2 → K)
    (hΔ : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) :
    w = ((w 0 * v₂ 1 - w 1 * v₂ 0) / (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0)) • v₁ +
        ((v₁ 0 * w 1 - v₁ 1 * w 0) / (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0)) • v₂ := by
  ext i
  rcases fin2_cases i with rfl | rfl <;>
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hΔ]
    ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma projLine_eq_imp_exists_smul {K : Type*} [Field K] {u v : Vec2NZ K}
    (h : u.1 0 * v.1 1 = u.1 1 * v.1 0) :
    ∃ c : Kˣ, c.1 • u.1 = v.1 := by
  by_cases hu0 : u.1 0 = 0
  · have hu1 : u.1 1 ≠ 0 := by
      intro hu1; apply u.2; ext i; fin_cases i <;> assumption
    have hv0 : v.1 0 = 0 := by
      rw [hu0, zero_mul] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hu1
    have hv1 : v.1 1 ≠ 0 := by
      intro hv1; apply v.2; ext i; fin_cases i <;> assumption
    refine ⟨Units.mk0 (v.1 1 / u.1 1) (div_ne_zero hv1 hu1), ?_⟩
    ext i; fin_cases i
    · simp [hu0, hv0]
    · simp [div_mul_cancel₀ _ hu1]
  · have hv0 : v.1 0 ≠ 0 := by
      intro hv0
      rw [hv0, mul_zero] at h
      have hv1 : v.1 1 = 0 := (mul_eq_zero.mp h).resolve_left hu0
      apply v.2; ext i; fin_cases i <;> assumption
    refine ⟨Units.mk0 (v.1 0 / u.1 0) (div_ne_zero hv0 hu0), ?_⟩
    ext i
    rcases fin2_cases i with rfl | rfl
    · simp [div_mul_cancel₀ _ hu0]
    · simp only [Units.val_mk0, Pi.smul_apply, smul_eq_mul]
      field_simp [hu0]
      linear_combination -h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def glMapRingHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    GL (Fin 2) R →* GL (Fin 2) S where
  toFun M :=
    { val := M.val.map f
      inv := M.inv.map f
      val_inv := by
        rw [← Matrix.map_mul, M.val_inv]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      inv_val := by
        rw [← Matrix.map_mul, M.inv_val]
        ext i j; fin_cases i <;> fin_cases j <;> simp }
  map_one' := by
    apply Units.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' A B := by
    apply Units.ext
    change (A.val * B.val).map f = A.val.map f * B.val.map f
    exact Matrix.map_mul

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma projLine_fix_all_iff_scalar {p : ℕ} [Fact p.Prime] (M : GL (Fin 2) (ZMod p)) :
    (∀ q : ProjLine (GaloisField p 2), glMapRingHom (algebraMap (ZMod p) (GaloisField p 2)) M • q = q) ↔
      ∃ s : ZMod p, M.val = s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  let K := GaloisField p 2
  let ι : ZMod p →+* K := algebraMap (ZMod p) K
  let A := glMapRingHom ι M
  constructor
  · intro hall
    let e1 : Vec2NZ K := ⟨![(1 : K), 0], fun h => one_ne_zero (congrFun h 0)⟩
    let e2 : Vec2NZ K := ⟨![(0 : K), 1], fun h => one_ne_zero (congrFun h 1)⟩
    let e12 : Vec2NZ K := ⟨![(1 : K), 1], fun h => one_ne_zero (congrFun h 0)⟩
    have h1 := (projLine_mk_eq_iff _ _).mp (hall (Quotient.mk (projLineSetoid K) e1))
    have h2 := (projLine_mk_eq_iff _ _).mp (hall (Quotient.mk (projLineSetoid K) e2))
    have h12 := (projLine_mk_eq_iff _ _).mp (hall (Quotient.mk (projLineSetoid K) e12))
    simp only [mulVecNZ, glMapRingHom, e1, e2, e12, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add] at h1 h2 h12
    have hc : M.val 1 0 = 0 := RingHom.injective ι (by simpa [map_zero] using h1.symm)
    have hb : M.val 0 1 = 0 := RingHom.injective ι (by simpa [map_zero] using h2)
    have had : M.val 0 0 = M.val 1 1 := RingHom.injective ι (by
      have h12' : ι (M.val 0 0) + ι (M.val 0 1) = ι (M.val 1 0) + ι (M.val 1 1) := h12
      rw [hb, hc, map_zero, add_zero, zero_add] at h12'
      exact h12')
    refine ⟨M.val 0 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, had]
  · rintro ⟨s, hs⟩ q
    induction q using Quotient.inductionOn with
    | h v =>
      apply Quotient.sound
      change (A.val.mulVec v.1) 0 * v.1 1 = (A.val.mulVec v.1) 1 * v.1 0
      have hA : A.val = (ι s) • (1 : Matrix (Fin 2) (Fin 2) K) := by
        change M.val.map ι = _
        rw [hs]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hA, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp [Pi.smul_apply, smul_eq_mul]; ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma projLine_card_fixed_eq_two_of_nonscalar {p : ℕ} [Fact p.Prime] (hp : p.Prime) (hodd : Odd p)
    (M : GL (Fin 2) (ZMod p)) (hcop : Nat.Coprime (orderOf M) p)
    (hnonscalar : ¬ ∃ s : ZMod p, M.val = s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) :
    Nat.card { q : ProjLine (GaloisField p 2) //
      glMapRingHom (algebraMap (ZMod p) (GaloisField p 2)) M • q = q } = 2 := by
  classical
  let K := GaloisField p 2
  let ι : ZMod p →+* K := algebraMap (ZMod p) K
  let A := glMapRingHom ι M
  have h2_ne0 : (2 : K) ≠ 0 := by
    intro h0
    have h2z : (2 : ZMod p) = 0 := RingHom.injective ι (by rw [map_ofNat, map_zero]; exact h0)
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd
    obtain ⟨m, hm⟩ := hodd; omega
  let a : K := ι (M.val 0 0)
  let b : K := ι (M.val 0 1)
  let c : K := ι (M.val 1 0)
  let d : K := ι (M.val 1 1)
  have hA00 : A.val 0 0 = a := rfl
  have hA01 : A.val 0 1 = b := rfl
  have hA10 : A.val 1 0 = c := rfl
  have hA11 : A.val 1 1 = d := rfl
  
  let Δ_z : ZMod p := (M.val 0 0 - M.val 1 1) ^ 2 + 4 * M.val 0 1 * M.val 1 0
  obtain ⟨δ, hδ⟩ := exists_sq_in_galoisField2 hp hodd Δ_z
  have hδ_sq : δ ^ 2 = (a - d) ^ 2 + 4 * b * c := by
    simp only [Δ_z, map_add, map_sub, map_mul, map_pow, map_ofNat] at hδ
    exact hδ

  have hδ_ne0 : δ ≠ 0 := by
    intro hδ0
    rw [hδ0, zero_pow (by norm_num)] at hδ_sq
    let lam : K := (a + d) / 2
    let N : Matrix (Fin 2) (Fin 2) K := A.val - lam • 1
    have hN_sq : N * N = 0 := by
      ext i j
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · simp only [N, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, mul_zero, sub_zero, Matrix.zero_apply,
          hA00, hA01, hA10, lam, ite_true, ite_false, one_ne_zero, zero_ne_one, mul_one]
        field_simp [h2_ne0]; linear_combination -hδ_sq
      · simp only [N, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, mul_zero, sub_zero, Matrix.zero_apply,
          hA00, hA01, hA11, lam, ite_true, ite_false, zero_ne_one, mul_one]
        field_simp [h2_ne0]; ring
      · simp only [N, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, mul_zero, sub_zero, Matrix.zero_apply,
          hA00, hA10, hA11, lam, ite_true, ite_false, one_ne_zero, mul_one]
        field_simp [h2_ne0]; ring
      · simp only [N, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, mul_zero, sub_zero, Matrix.zero_apply,
          hA01, hA10, hA11, lam, ite_true, ite_false, one_ne_zero, zero_ne_one, mul_one]
        field_simp [h2_ne0]; linear_combination -hδ_sq
    have hA_pow : ∀ k : ℕ, A.val ^ k = (lam ^ k) • (1 : Matrix (Fin 2) (Fin 2) K) +
        ((k : K) * lam ^ (k - 1)) • N := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hdecomp : A.val = lam • 1 + N := by simp [N]
        rw [pow_succ, ih, hdecomp]
        cases k with
        | zero => simp
        | succ k' =>
          have hsub1 : k' + 1 - 1 = k' := rfl
          have hsub2 : k' + 1 + 1 - 1 = k' + 1 := rfl
          rw [hsub1, hsub2]
          have h1 : (lam ^ (k' + 1) • (1 : Matrix (Fin 2) (Fin 2) K) +
              ((↑(k' + 1) : K) * lam ^ k') • N) * (lam • 1 + N) =
              (lam ^ (k' + 1) * lam) • (1 : Matrix (Fin 2) (Fin 2) K) +
              (lam ^ (k' + 1) + (↑(k' + 1) : K) * lam ^ k' * lam) • N +
              ((↑(k' + 1) : K) * lam ^ k') • (N * N) := by
            simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
              smul_smul, add_smul]
            rw [mul_comm lam (lam ^ (k' + 1)), mul_comm lam ((↑(k' + 1) : K) * lam ^ k')]
            abel
          rw [h1, hN_sq, smul_zero, add_zero]
          congr 1
          congr 1
          rw [pow_succ]; push_cast; ring
    have hAp_scalar : A.val ^ p = (lam ^ p) • (1 : Matrix (Fin 2) (Fin 2) K) := by
      rw [hA_pow p, CharP.cast_eq_zero K p, zero_mul, zero_smul, add_zero]

    have hMp_fix : ∀ q : ProjLine K, (A ^ p) • q = q := by
      intro q
      induction q using Quotient.inductionOn with
      | h v =>
        apply Quotient.sound
        change ((A ^ p).val.mulVec v.1) 0 * v.1 1 = ((A ^ p).val.mulVec v.1) 1 * v.1 0
        have hval : (A ^ p).val = A.val ^ p := Units.val_pow_eq_pow_val A p
        rw [hval, hAp_scalar, Matrix.smul_mulVec, Matrix.one_mulVec]
        simp [Pi.smul_apply, smul_eq_mul]; ring
    have hMord_fix : ∀ q : ProjLine K, (A ^ orderOf M) • q = q := by
      intro q
      have h1 : A ^ orderOf M = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
      rw [h1, one_smul]
    
    have hA_fix_all : ∀ q : ProjLine K, A • q = q := by
      let m := orderOf M
      have hbez : (m : ℤ) * m.gcdA p + (p : ℤ) * m.gcdB p = 1 := by
        have := Nat.gcd_eq_gcd_ab m p; rw [hcop.gcd_eq_one] at this; push_cast at this; linarith
      have hpow_z : ∀ (B : GL (Fin 2) K), (∀ q : ProjLine K, B • q = q) →
          ∀ (t : ℤ) (q : ProjLine K), (B ^ t) • q = q := by
        intro B hB t
        have hBinv : ∀ q : ProjLine K, B⁻¹ • q = q := fun q => by
          have := congrArg (B⁻¹ • ·) (hB q)
          simpa [inv_smul_smul] using this.symm
        induction t with
        | zero => intro q; simp
        | succ n ih => intro q; rw [zpow_add_one, mul_smul, ih, hB]
        | pred n ih => intro q; rw [zpow_sub_one, mul_smul, ih, hBinv]
      intro q
      calc A • q = (A ^ (1 : ℤ)) • q := by rw [zpow_one]
        _ = (A ^ ((m : ℤ) * m.gcdA p + (p : ℤ) * m.gcdB p)) • q := by rw [hbez]
        _ = ((A ^ m) ^ (m.gcdA p) * (A ^ p) ^ (m.gcdB p)) • q := by
          rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
        _ = q := by rw [mul_smul, hpow_z (A ^ p) hMp_fix _ q, hpow_z (A ^ m) hMord_fix _ q]
    exact hnonscalar ((projLine_fix_all_iff_scalar M).mp hA_fix_all)
  
  let lam1 : K := (a + d + δ) / 2
  let lam2 : K := (a + d - δ) / 2
  have hlam_ne : lam1 ≠ lam2 := by
    intro h
    have : δ = 0 := by
      have h1 : a + d + δ = a + d - δ := by
        have := congrArg (· * 2) h
        simpa [lam1, lam2, div_mul_cancel₀ _ h2_ne0] using this
      have h2 : 2 * δ = 0 := by linear_combination h1
      exact (mul_eq_zero.mp h2).resolve_left h2_ne0
    exact hδ_ne0 this
  have hchar1 : lam1 ^ 2 - (a + d) * lam1 + (a * d - b * c) = 0 := by
    simp only [lam1]; field_simp [h2_ne0]; linear_combination hδ_sq
  have hchar2 : lam2 ^ 2 - (a + d) * lam2 + (a * d - b * c) = 0 := by
    simp only [lam2]; field_simp [h2_ne0]; linear_combination hδ_sq
  
  have hex_eig : ∃ (v₁ v₂ : Vec2NZ K) (μ₁ μ₂ : K), μ₁ ≠ μ₂ ∧
      v₁.1 0 * v₂.1 1 - v₁.1 1 * v₂.1 0 ≠ 0 ∧
      A.val.mulVec v₁.1 = μ₁ • v₁.1 ∧ A.val.mulVec v₂.1 = μ₂ • v₂.1 := by
    by_cases hb : b = 0
    · have had_ne : a - d ≠ 0 := by
        intro h0
        rw [hb, mul_zero, zero_mul, add_zero, h0, zero_pow (by norm_num)] at hδ_sq
        exact hδ_ne0 (sq_eq_zero_iff.mp hδ_sq)
      let v₁ : Vec2NZ K := ⟨![(0 : K), 1], fun h => one_ne_zero (congrFun h 1)⟩
      let v₂ : Vec2NZ K := ⟨![a - d, c], fun h => had_ne (congrFun h 0)⟩
      refine ⟨v₁, v₂, d, a, fun h => had_ne (sub_eq_zero.mpr h.symm), ?_, ?_, ?_⟩
      · simp [v₁, v₂]; exact sub_ne_zero.mpr (fun h => had_ne (sub_eq_zero.mpr h.symm))
      · ext i; fin_cases i <;>
          simp [v₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA00, hA01, hA10, hA11, hb]
      · ext i; fin_cases i
        · simp [v₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA00, hA01, hb]
        · simp [v₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA10, hA11]; ring
    · let v₁ : Vec2NZ K := ⟨![b, lam1 - a], fun h => hb (congrFun h 0)⟩
      let v₂ : Vec2NZ K := ⟨![b, lam2 - a], fun h => hb (congrFun h 0)⟩
      refine ⟨v₁, v₂, lam1, lam2, hlam_ne, ?_, ?_, ?_⟩
      · simp only [v₁, v₂, Matrix.cons_val_zero, Matrix.cons_val_one]
        have h1 : b * (lam2 - a) - (lam1 - a) * b = b * (lam2 - lam1) := by ring
        rw [h1]
        exact mul_ne_zero hb (sub_ne_zero.mpr hlam_ne.symm)
      · ext i; fin_cases i
        · simp [v₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA00, hA01]; ring
        · simp [v₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA10, hA11]
          linear_combination -hchar1
      · ext i; fin_cases i
        · simp [v₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA00, hA01]; ring
        · simp [v₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA10, hA11]
          linear_combination -hchar2
  obtain ⟨v₁, v₂, μ₁, μ₂, hμ_ne, hdet_ne, hv₁_eig, hv₂_eig⟩ := hex_eig
  let q₁ : ProjLine K := Quotient.mk (projLineSetoid K) v₁
  let q₂ : ProjLine K := Quotient.mk (projLineSetoid K) v₂
  have hq_ne : q₁ ≠ q₂ := fun h => hdet_ne (sub_eq_zero.mpr ((projLine_mk_eq_iff v₁ v₂).mp h))
  have hfix_iff : ∀ q : ProjLine K, A • q = q ↔ q = q₁ ∨ q = q₂ := by
    intro q
    induction q using Quotient.inductionOn with
    | h w =>
      constructor
      · intro hfix
        have hrel : (A.val.mulVec w.1) 0 * w.1 1 = (A.val.mulVec w.1) 1 * w.1 0 :=
          (projLine_mk_eq_iff _ _).mp hfix
        obtain ⟨μu, hμu⟩ := projLine_eq_imp_exists_smul (u := w) (v := mulVecNZ A w)
          (by change w.1 0 * (A.val.mulVec w.1) 1 = w.1 1 * (A.val.mulVec w.1) 0; linear_combination -hrel)
        have hμu' : μu.1 • w.1 = A.val.mulVec w.1 := hμu
        
        let Δ := v₁.1 0 * v₂.1 1 - v₁.1 1 * v₂.1 0
        let α := (w.1 0 * v₂.1 1 - w.1 1 * v₂.1 0) / Δ
        let β := (v₁.1 0 * w.1 1 - v₁.1 1 * w.1 0) / Δ
        have hw_comb : w.1 = α • v₁.1 + β • v₂.1 := cramer2_decomp v₁.1 v₂.1 w.1 hdet_ne
        have hAw : A.val.mulVec w.1 = (α * μ₁) • v₁.1 + (β * μ₂) • v₂.1 := by
          rw [hw_comb, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hv₁_eig, hv₂_eig,
            smul_smul, smul_smul]
        have hdiff : (α * (μ₁ - μu.1)) • v₁.1 + (β * (μ₂ - μu.1)) • v₂.1 = 0 := by
          have h1 : (α * μ₁) • v₁.1 + (β * μ₂) • v₂.1 = (α * μu.1) • v₁.1 + (β * μu.1) • v₂.1 := by
            rw [← hAw, ← hμu', hw_comb, smul_add, smul_smul, smul_smul, mul_comm μu.1 α, mul_comm μu.1 β]
          ext i
          have hi := congrFun h1 i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
          linear_combination hi
        have hd0 := congrFun hdiff 0
        have hd1 := congrFun hdiff 1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hd0 hd1
        have hα_zero : α * (μ₁ - μu.1) = 0 := by
          have hmul : α * (μ₁ - μu.1) * Δ = 0 := by
            simp only [Δ]; linear_combination v₂.1 1 * hd0 - v₂.1 0 * hd1
          exact (mul_eq_zero.mp hmul).resolve_right hdet_ne
        have hβ_zero : β * (μ₂ - μu.1) = 0 := by
          have hmul : β * (μ₂ - μu.1) * Δ = 0 := by
            simp only [Δ]; linear_combination v₁.1 0 * hd1 - v₁.1 1 * hd0
          exact (mul_eq_zero.mp hmul).resolve_right hdet_ne
        rcases mul_eq_zero.mp hα_zero with hα0 | hμ1
        · right
          apply Quotient.sound
          change w.1 0 * v₂.1 1 = w.1 1 * v₂.1 0
          rw [hw_comb, hα0, zero_smul, zero_add]
          simp [Pi.smul_apply, smul_eq_mul]; ring
        · left
          have hμ2_ne : μ₂ - μu.1 ≠ 0 := by
            intro h2; exact hμ_ne ((sub_eq_zero.mp hμ1).trans (sub_eq_zero.mp h2).symm)
          have hβ0 : β = 0 := (mul_eq_zero.mp hβ_zero).resolve_right hμ2_ne
          apply Quotient.sound
          change w.1 0 * v₁.1 1 = w.1 1 * v₁.1 0
          rw [hw_comb, hβ0, zero_smul, add_zero]
          simp [Pi.smul_apply, smul_eq_mul]; ring
      · rintro (hq1 | hq2)
        · rw [hq1]
          apply Quotient.sound
          change (A.val.mulVec v₁.1) 0 * v₁.1 1 = (A.val.mulVec v₁.1) 1 * v₁.1 0
          rw [hv₁_eig]; simp [Pi.smul_apply, smul_eq_mul]; ring
        · rw [hq2]
          apply Quotient.sound
          change (A.val.mulVec v₂.1) 0 * v₂.1 1 = (A.val.mulVec v₂.1) 1 * v₂.1 0
          rw [hv₂_eig]; simp [Pi.smul_apply, smul_eq_mul]; ring
  have : Fintype (ProjLine K) := Fintype.ofFinite (ProjLine K)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfilt : Finset.univ.filter (fun q : ProjLine K => A • q = q) = {q₁, q₂} := by
    ext q; simp [hfix_iff]
  rw [hfilt, Finset.card_pair hq_ne]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem normal_sylow_p_or_p2_dichotomy {X : Type*} [Group X] [Finite X]
    (hodd : Odd (Nat.card X)) {p : ℕ} (hp : p.Prime)
    (P : Subgroup X) [hP : P.Normal] (hcop : Nat.Coprime (Nat.card P) P.index)
    (hPcard : Nat.card P = p ∨ Nat.card P = p ^ 2) :
    ∃ (H : Subgroup X), IsComplement' P H ∧ Nat.card H = P.index ∧
      ((∃ (d : ℕ) (A : Subgroup H) (_ : A.Normal), IsCyclic (H ⧸ A) ∧
          Nat.card (H ⧸ A) = d ∧ d ∣ Nat.gcd P.index (Nat.card P - 1) ∧
          classNum X = classNum H + (Nat.card P - 1) / d * classNum A) ∨
       (Nat.card P = p ^ 2 ∧
        ∃ (d e z : ℕ) (A B : Subgroup H) (_ : A.Normal) (_ : B.Normal),
          d ≤ e ∧
          d ∣ Nat.gcd P.index (p - 1) ∧
          e ∣ Nat.gcd P.index (p - 1) ∧
          d ∣ z ∧ e ∣ z ∧ z ∣ Nat.gcd P.index (d * e) ∧
          IsCyclic (H ⧸ A) ∧ Nat.card (H ⧸ A) = d ∧
          IsCyclic (H ⧸ B) ∧ Nat.card (H ⧸ B) = e ∧
          IsCyclic (A ⧸ ((A ⊓ B).subgroupOf A)) ∧ Nat.card (A ⧸ ((A ⊓ B).subgroupOf A)) = z / d ∧
          IsCyclic (B ⧸ ((A ⊓ B).subgroupOf B)) ∧ Nat.card (B ⧸ ((A ⊓ B).subgroupOf B)) = z / e ∧
          classNum X = classNum H + (p - 1) / d * classNum A + (p - 1) / e * classNum B +
            (p - 1) * (p - 1) / z * classNum (A ⊓ B : Subgroup H))) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨H, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hHcard : Nat.card H = P.index := hcomp.symm.index_eq_card.symm
  have hcop_PH : Nat.Coprime (Nat.card P) (Nat.card H) := hHcard.symm ▸ hcop
  have hp_dvd_P : p ∣ Nat.card P := by
    rcases hPcard with h | h
    · rw [h]
    · rw [h]; exact dvd_pow_self p (by norm_num)
  have hp_odd : Odd p := hodd.of_dvd_nat (dvd_trans hp_dvd_P (Subgroup.card_subgroup_dvd_card P))
  have hH_odd : Odd (Nat.card H) := hodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card H)
  have hP_comm : IsMulCommutative P := by
    rcases hPcard with h | h
    · have : IsCyclic P := isCyclic_of_prime_card h; infer_instance
    · exact isMulCommutative_of_card_eq_prime_sq hp h
  refine ⟨H, hcomp, hHcard, ?_⟩
  by_cases hP_cyc : IsCyclic P
  · 
    left
    obtain ⟨g, hg⟩ := hP_cyc.exists_generator
    have hg_ord : orderOf g = Nat.card P := by
      rw [← Nat.card_zpowers, show Subgroup.zpowers g = ⊤ from eq_top_iff.mpr fun x _ => hg x,
        Subgroup.card_top]
    let n := Nat.card P
    have hn_pos : 0 < n := Nat.card_pos
    have hp_dvd_n : p ∣ n := hp_dvd_P
    let g₀ : P := g ^ (n / p)
    have hg0_ord : orderOf g₀ = p := by
      change orderOf (g ^ (n / p)) = p
      rw [orderOf_pow, hg_ord]
      have hdvd : n / p ∣ n := Nat.div_dvd_of_dvd hp_dvd_n
      rw [Nat.gcd_eq_right hdvd]
      exact Nat.div_div_self hp_dvd_n (by omega)
    
    have hex_pow : ∀ h : H, ∃ k : ℕ, (conjAction P H h) g = g ^ k := by
      intro h
      obtain ⟨t, ht⟩ := hg ((conjAction P H h) g)
      have hord_pos : (0 : ℤ) < orderOf g := Int.natCast_pos.mpr (orderOf_pos g)
      let k := (t % (orderOf g : ℤ)).toNat
      refine ⟨k, ?_⟩
      rw [← zpow_natCast, show (k : ℤ) = t % (orderOf g : ℤ) from
        Int.toNat_of_nonneg (Int.emod_nonneg t (ne_of_gt hord_pos)), ← ht]
      have hdiv := Int.emod_add_mul_ediv t (orderOf g : ℤ)
      calc g ^ t = g ^ (t % (orderOf g : ℤ) + (orderOf g : ℤ) * (t / (orderOf g : ℤ))) := by rw [hdiv]
        _ = g ^ (t % (orderOf g : ℤ)) * (g ^ (orderOf g : ℤ)) ^ (t / (orderOf g : ℤ)) := by
          rw [zpow_add, zpow_mul]
        _ = g ^ (t % (orderOf g : ℤ)) := by rw [zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
    have hpow_g0 : ∀ (h : H) (k : ℕ), (conjAction P H h) g = g ^ k →
        (conjAction P H h) g₀ = g₀ ^ k := fun h k hk => by
      change (conjAction P H h) (g ^ (n / p)) = (g ^ (n / p)) ^ k
      rw [map_pow, hk, ← pow_mul, mul_comm, pow_mul]
    have hk_cop : ∀ (h : H) (k : ℕ), (conjAction P H h) g = g ^ k → Nat.Coprime k p := by
      intro h k hk
      have hord1 : orderOf (g₀ ^ k) = p := by
        rw [← hpow_g0 h k hk]
        exact (MulEquiv.orderOf_eq (conjAction P H h) g₀).trans hg0_ord
      rw [orderOf_pow, hg0_ord] at hord1
      have hgcd : Nat.gcd p k = 1 := by
        have hpos : 0 < Nat.gcd p k := Nat.gcd_pos_of_pos_left k hp.pos
        have hdvd : Nat.gcd p k ∣ p := Nat.gcd_dvd_left p k
        have hmul := Nat.mul_div_cancel' hdvd
        rw [hord1] at hmul
        nlinarith [hp.pos]
      exact Nat.coprime_comm.mp hgcd
    let kOf (h : H) : ℕ := Classical.choose (hex_pow h)
    have hkOf_spec (h : H) : (conjAction P H h) g = g ^ (kOf h) := Classical.choose_spec (hex_pow h)
    let ρ : H →* (ZMod p)ˣ :=
      { toFun := fun h => Units.mk0 ((kOf h : ZMod p)) (by
          intro h0
          have hdvd : p ∣ kOf h := (ZMod.natCast_eq_zero_iff (kOf h) p).mp h0
          have hcop_k := hk_cop h (kOf h) (hkOf_spec h)
          exact hp.not_dvd_one (hcop_k.gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl))
        map_one' := by
          apply Units.ext
          change (kOf 1 : ZMod p) = 1
          have h1 : g₀ ^ (kOf 1) = g₀ := by rw [← hpow_g0 1 _ (hkOf_spec 1), map_one]; rfl
          have h2 : g₀ ^ (kOf 1) = g₀ ^ 1 := by simpa using h1
          have hmod' : kOf 1 ≡ 1 [MOD p] := by rw [← hg0_ord]; exact pow_eq_pow_iff_modEq.mp h2
          simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod'
        map_mul' := fun h₁ h₂ => by
          apply Units.ext
          change (kOf (h₁ * h₂) : ZMod p) = (kOf h₁ : ZMod p) * (kOf h₂ : ZMod p)
          rw [← Nat.cast_mul]
          apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
          rw [← hg0_ord, ← pow_eq_pow_iff_modEq]
          rw [← hpow_g0 (h₁ * h₂) _ (hkOf_spec (h₁ * h₂)), map_mul, MulAut.mul_apply,
            hpow_g0 h₂ _ (hkOf_spec h₂), map_pow, hpow_g0 h₁ _ (hkOf_spec h₁), ← pow_mul] }
    
    have hker_eq : ρ.ker = (conjAction P H).ker := by
      ext h
      constructor
      · intro hker
        have hk_mod : kOf h ≡ 1 [MOD p] := by
          have h1 : (kOf h : ZMod p) = (1 : ℕ) := by
            have h0 : ρ h = 1 := hker
            simpa [ρ] using congrArg Units.val h0
          exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
        
        have hk_pow_mod : kOf h ^ p ≡ 1 [MOD n] := by
          rcases hPcard with hn | hn
          · rw [show n = p from hn]
            simpa using hk_mod.pow p
          · rw [show n = p ^ 2 from hn]
            have h1_le : 1 ≤ kOf h := by
              by_contra h0
              have : kOf h = 0 := by omega
              rw [this] at hk_mod
              exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp hk_mod.symm)
            obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' h1_le).mp hk_mod.symm
            have hk_eq : kOf h = 1 + p * c := by omega
            rw [hk_eq]
            
            have hbin : ∀ m : ℕ, (1 + p * c) ^ m ≡ 1 + m * (p * c) [MOD p ^ 2] := by
              intro m
              induction m with
              | zero => simp [Nat.ModEq.refl]
              | succ m ih =>
                rw [pow_succ]
                calc (1 + p * c) ^ m * (1 + p * c)
                    ≡ (1 + m * (p * c)) * (1 + p * c) [MOD p ^ 2] := ih.mul_right _
                  _ = 1 + (m + 1) * (p * c) + (m * c * c) * p ^ 2 := by ring
                  _ ≡ 1 + (m + 1) * (p * c) + 0 [MOD p ^ 2] :=
                    (Nat.ModEq.refl _).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _))
                  _ = 1 + (m + 1) * (p * c) := by rw [add_zero]
            have hbp := hbin p
            have hdiv : p * (p * c) = c * p ^ 2 := by ring
            rw [hdiv] at hbp
            exact hbp.trans (by
              have h0 : 1 + c * p ^ 2 ≡ 1 + 0 [MOD p ^ 2] :=
                (Nat.ModEq.refl 1).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _))
              simp only [add_zero] at h0; exact h0)
        
        have hact_p : (conjAction P H h) ^ p = 1 := by
          have hiter : ∀ m : ℕ, ((conjAction P H h) ^ m) g = g ^ (kOf h ^ m) := by
            intro m
            induction m with
            | zero => simp
            | succ m ih =>
              rw [pow_succ', MulAut.mul_apply, ih, map_pow, hkOf_spec h, ← pow_mul, ← pow_succ']
          have hgp : ((conjAction P H h) ^ p) g = g := by
            rw [hiter p]
            have : g ^ (kOf h ^ p) = g ^ 1 := pow_eq_pow_iff_modEq.mpr (hg_ord.symm ▸ hk_pow_mod)
            simpa using this
          ext x
          obtain ⟨t, rfl⟩ := hg x
          change (((conjAction P H h) ^ p) (g ^ t)).1 = (g ^ t).1
          rw [map_zpow, hgp]
        
        have hord_dvd_p : orderOf (conjAction P H h) ∣ p := orderOf_dvd_of_pow_eq_one hact_p
        have hord_dvd_H : orderOf (conjAction P H h) ∣ Nat.card H := by
          have h1 : (conjAction P H h) ^ Nat.card H = 1 := by
            rw [← map_pow]
            have : Fintype H := Fintype.ofFinite H
            rw [Nat.card_eq_fintype_card, pow_card_eq_one, map_one]
          exact orderOf_dvd_of_pow_eq_one h1
        have hcop_pH : Nat.Coprime p (Nat.card H) := hcop_PH.coprime_dvd_left hp_dvd_P
        have hord1 : orderOf (conjAction P H h) = 1 :=
          Nat.eq_one_of_dvd_one (hcop_pH.gcd_eq_one ▸ Nat.dvd_gcd hord_dvd_p hord_dvd_H)
        exact orderOf_eq_one_iff.mp hord1
      · intro hker
        apply Units.ext
        simp only [ρ, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, Units.val_one]
        have h1 : ((kOf h : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
          apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
          rw [← hg0_ord, ← pow_eq_pow_iff_modEq, pow_one, ← hpow_g0 h _ (hkOf_spec h), hker]
          rfl
        simpa using h1
    
    have hfree : ∀ h : H, h ∉ (conjAction P H).ker → ∀ z : P, h.1 * z.1 * h.1⁻¹ = z.1 → z = 1 := by
      intro h hhA z hfix
      have hne1 : ρ h ≠ 1 := fun h1 => hhA (hker_eq ▸ h1)
      have hk_nmod : ¬ (kOf h ≡ 1 [MOD p]) := by
        intro hmod
        apply hne1
        apply Units.ext
        simp only [ρ, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, Units.val_one]
        simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
      have hcop_k1_p : Nat.Coprime (kOf h - 1) p := by
        have hk_ge1 : 1 ≤ kOf h := by
          by_contra h0
          have hk0 : kOf h = 0 := by omega
          have hcop0 := hk_cop h (kOf h) (hkOf_spec h)
          rw [hk0, Nat.coprime_zero_left] at hcop0
          exact hp.ne_one hcop0
        rw [Nat.coprime_comm]
        exact hp.coprime_iff_not_dvd.mpr (fun hdvd => hk_nmod ((Nat.modEq_iff_dvd' hk_ge1).mpr hdvd).symm)
      have hcop_k1_n : Nat.Coprime (kOf h - 1) n := by
        rcases hPcard with hn | hn
        · rwa [show n = p from hn]
        · rw [show n = p ^ 2 from hn]; exact hcop_k1_p.pow_right 2
      
      obtain ⟨t, rfl⟩ := hg z
      have hord_pos : (0 : ℤ) < orderOf g := Int.natCast_pos.mpr (orderOf_pos g)
      let r := (t % (orderOf g : ℤ)).toNat
      have hz_eq : g ^ t = g ^ r := by
        rw [← zpow_natCast, show (r : ℤ) = t % (orderOf g : ℤ) from
          Int.toNat_of_nonneg (Int.emod_nonneg t (ne_of_gt hord_pos))]
        have hdiv := Int.emod_add_mul_ediv t (orderOf g : ℤ)
        calc g ^ t = g ^ (t % (orderOf g : ℤ) + (orderOf g : ℤ) * (t / (orderOf g : ℤ))) := by rw [hdiv]
          _ = g ^ (t % (orderOf g : ℤ)) * (g ^ (orderOf g : ℤ)) ^ (t / (orderOf g : ℤ)) := by
            rw [zpow_add, zpow_mul]
          _ = g ^ (t % (orderOf g : ℤ)) := by rw [zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
      dsimp only at hfix ⊢
      rw [hz_eq] at hfix ⊢
      have hact : (conjAction P H h) (g ^ r) = g ^ r := Subtype.ext hfix
      rw [map_pow, hkOf_spec h, ← pow_mul] at hact
      have hk_ge1 : 1 ≤ kOf h := by
        by_contra h0
        have hk0 : kOf h = 0 := by omega
        have hcop0 := hk_cop h (kOf h) (hkOf_spec h)
        rw [hk0, Nat.coprime_zero_left] at hcop0
        exact hp.ne_one hcop0
      have hpow1 : g ^ (r * (kOf h - 1)) = 1 := by
        have hmul_eq : kOf h * r = r * (kOf h - 1) + r := by
          zify [hk_ge1]; ring
        rw [hmul_eq, pow_add] at hact
        exact mul_right_cancel (hact.trans (one_mul _).symm)
      have hn_dvd_prod : n ∣ r * (kOf h - 1) := by
        change Nat.card P ∣ _; rw [← hg_ord]; exact orderOf_dvd_of_pow_eq_one hpow1
      have hn_dvd_r : n ∣ r := hcop_k1_n.symm.dvd_of_dvd_mul_right hn_dvd_prod
      have hord_dvd_r : orderOf g ∣ r := by rw [hg_ord]; exact hn_dvd_r
      exact orderOf_dvd_iff_pow_eq_one.mp hord_dvd_r
    
    let A := (conjAction P H).ker
    let d := A.index
    obtain ⟨hd_dvd, hclass⟩ := coprime_semidirect_single_free P H hcomp hcop_PH hfree
    have hcyc_HA : IsCyclic (H ⧸ A) := by
      have hquot : (H ⧸ A) ≃* ρ.range :=
        (QuotientGroup.quotientMulEquivOfEq hker_eq.symm).trans (QuotientGroup.quotientKerEquivRange ρ)
      have : IsCyclic ρ.range := inferInstance
      exact isCyclic_of_surjective hquot.symm.toMonoidHom hquot.symm.surjective
    refine ⟨d, A, inferInstance, hcyc_HA, (Subgroup.index_eq_card A).symm, hHcard ▸ hd_dvd, hclass⟩
  · 
    have hP_sq : Nat.card P = p ^ 2 := hPcard.resolve_left (fun h => hP_cyc (isCyclic_of_prime_card h))
    have hP_exp : ∀ x : P, x ^ p = 1 := by
      intro x
      have hdvd : orderOf x ∣ p ^ 2 := hP_sq ▸ orderOf_dvd_natCard x
      obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      have hk_ne2 : k ≠ 2 := by
        intro h2
        rw [h2] at hk_eq
        apply hP_cyc
        have htop : Subgroup.zpowers x = ⊤ :=
          Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hk_eq, hP_sq])
        exact ⟨⟨x, fun y => Subgroup.mem_zpowers_iff.mp (htop.symm ▸ Subgroup.mem_top y)⟩⟩
      have hdvd_p : orderOf x ∣ p := by
        rw [hk_eq]
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl <;> simp
      exact orderOf_dvd_iff_pow_eq_one.mp hdvd_p
    
    let : CommGroup P := commGroupOfIsMulCommutative hP_comm
    let : Module (ZMod p) (Additive P) := zmodModuleOfExpPrime hp hP_exp
    let W := Additive P
    have : Module.Finite (ZMod p) W := Module.Finite.of_finite
    have hW_finrank : Module.finrank (ZMod p) W = 2 := by
      let bW := Module.finBasis (ZMod p) W
      have h1 : Nat.card W = p ^ Module.finrank (ZMod p) W := by
        have h2 : Nat.card W = Nat.card (Fin (Module.finrank (ZMod p) W) → ZMod p) :=
          Nat.card_congr bW.equivFun.toEquiv
        rwa [Nat.card_fun, Nat.card_zmod, Nat.card_fin] at h2
      have h2 : p ^ Module.finrank (ZMod p) W = p ^ 2 := by
        rw [← h1, ← hP_sq]
        exact Nat.card_congr Additive.toMul
      exact Nat.pow_right_injective hp.two_le h2
    let b : Module.Basis (Fin 2) (ZMod p) W := Module.finBasisOfFinrankEq (ZMod p) W hW_finrank
    
    let autToLin (φ : MulAut P) : W ≃ₗ[ZMod p] W :=
      { toFun := fun v => Additive.ofMul (φ v.toMul)
        invFun := fun v => Additive.ofMul (φ.symm v.toMul)
        left_inv := fun v => by simp
        right_inv := fun v => by simp
        map_add' := fun u v => by
          change Additive.ofMul (φ (u.toMul * v.toMul)) =
            Additive.ofMul (φ u.toMul * φ v.toMul)
          rw [map_mul]
        map_smul' := fun c v => by
          change Additive.ofMul (φ (v.toMul ^ c.val)) =
            Additive.ofMul ((φ v.toMul) ^ c.val)
          rw [map_pow] }
    let mat : H →* GL (Fin 2) (ZMod p) :=
      { toFun := fun h =>
          { val := LinearMap.toMatrix b b (autToLin (conjAction P H h)).toLinearMap
            inv := LinearMap.toMatrix b b (autToLin (conjAction P H h)).symm.toLinearMap
            val_inv := by
              rw [← LinearMap.toMatrix_comp]
              have hcomp_id : (autToLin (conjAction P H h)).toLinearMap.comp
                  (autToLin (conjAction P H h)).symm.toLinearMap = LinearMap.id := by
                ext v; simp
              rw [hcomp_id, LinearMap.toMatrix_id]
            inv_val := by
              rw [← LinearMap.toMatrix_comp]
              have hcomp_id : (autToLin (conjAction P H h)).symm.toLinearMap.comp
                  (autToLin (conjAction P H h)).toLinearMap = LinearMap.id := by
                ext v; simp
              rw [hcomp_id, LinearMap.toMatrix_id] }
        map_one' := by
          apply Units.ext
          change LinearMap.toMatrix b b (autToLin (conjAction P H 1)).toLinearMap = 1
          have h1 : (autToLin (conjAction P H 1)).toLinearMap = LinearMap.id := by
            ext v; simp [autToLin]
          rw [h1, LinearMap.toMatrix_id]
        map_mul' := fun h₁ h₂ => by
          apply Units.ext
          change LinearMap.toMatrix b b (autToLin (conjAction P H (h₁ * h₂))).toLinearMap =
            LinearMap.toMatrix b b (autToLin (conjAction P H h₁)).toLinearMap *
            LinearMap.toMatrix b b (autToLin (conjAction P H h₂)).toLinearMap
          rw [← LinearMap.toMatrix_comp]
          congr 1; apply LinearMap.ext; intro v
          change Additive.ofMul (conjAction P H (h₁ * h₂) v.toMul) =
            Additive.ofMul (conjAction P H h₁ (conjAction P H h₂ v.toMul))
          rw [map_mul]; rfl }
    have hmat_mulVec : ∀ (h : H) (v : W),
        (mat h).val.mulVec (b.equivFun v) = b.equivFun (Additive.ofMul (conjAction P H h v.toMul)) :=
      fun h v => LinearMap.toMatrix_mulVec_repr b b (autToLin (conjAction P H h)).toLinearMap v
    have hmat_ker : mat.ker = (conjAction P H).ker := by
      ext h
      constructor
      · intro hker
        ext z
        have hv : (mat h).val.mulVec (b.equivFun (Additive.ofMul z)) = b.equivFun (Additive.ofMul z) := by
          have h1 : (mat h).val = 1 := congrArg Units.val hker
          rw [h1, Matrix.one_mulVec]
        rw [hmat_mulVec] at hv
        have heq := b.equivFun.injective hv
        exact congrArg (fun w : W => w.toMul.1) heq
      · intro hker
        apply Units.ext
        change LinearMap.toMatrix b b (autToLin (conjAction P H h)).toLinearMap = 1
        have h1 : (autToLin (conjAction P H h)).toLinearMap = LinearMap.id := by
          apply LinearMap.ext; intro v
          change Additive.ofMul (conjAction P H h v.toMul) = v
          rw [hker]; rfl
        rw [h1, LinearMap.toMatrix_id]
    
    let K := GaloisField p 2
    let ι : ZMod p →+* K := algebraMap (ZMod p) K
    let matK : H →* GL (Fin 2) K := (glMapRingHom ι).comp mat
    let actProj : H →* Equiv.Perm (ProjLine K) :=
      (MulAction.toPermHom (GL (Fin 2) K) (ProjLine K)).comp matK
    let S_H : Subgroup H := actProj.ker
    let L := H ⧸ S_H
    have hS_H_mem : ∀ h : H, h ∈ S_H ↔ ∃ s : ZMod p, (mat h).val = s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
      intro h
      rw [← projLine_fix_all_iff_scalar (mat h)]
      constructor
      · intro hker q
        exact congrFun (congrArg DFunLike.coe hker) q
      · intro hall
        ext q; exact hall q
    have hL_odd : Odd (Nat.card L) := hH_odd.of_dvd_nat (Subgroup.card_quotient_dvd_card S_H)
    by_cases hL1 : Nat.card L = 1
    · 
      left
      have hall_scalar : ∀ h : H, ∃ s : ZMod p, (mat h).val = s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        intro h
        have htop : S_H = ⊤ := Subgroup.index_eq_one.mp (by rw [Subgroup.index_eq_card]; exact hL1)
        exact (hS_H_mem h).mp (htop ▸ Subgroup.mem_top h)
      
      let μ : H →* (ZMod p)ˣ :=
        { toFun := fun h => Units.mk0 ((mat h).val 0 0) (by
            obtain ⟨s, hs⟩ := hall_scalar h
            have h00 : (mat h).val 0 0 = s := by simp [hs]
            rw [h00]
            intro hs0
            have hm0 : (mat h).val = 0 := by rw [hs, hs0, zero_smul]
            have h1 := (mat h).val_inv
            rw [hm0, zero_mul] at h1
            exact one_ne_zero (congrFun (congrFun h1 0) 0).symm)
          map_one' := by apply Units.ext; simp
          map_mul' := fun h₁ h₂ => by
            apply Units.ext
            obtain ⟨s₁, hs₁⟩ := hall_scalar h₁
            obtain ⟨s₂, hs₂⟩ := hall_scalar h₂
            simp only [map_mul, Units.val_mk0, Units.val_mul]
            change ((mat h₁).val * (mat h₂).val) 0 0 = (mat h₁).val 0 0 * (mat h₂).val 0 0
            rw [hs₁, hs₂]; simp [mul_comm] }
      have hμ_ker : μ.ker = (conjAction P H).ker := by
        rw [← hmat_ker]
        ext h
        obtain ⟨s, hs⟩ := hall_scalar h
        constructor
        · intro hker
          have hs1 : s = 1 := by
            have := congrArg Units.val hker
            simpa [μ, hs] using this
          apply Units.ext; rw [hs, hs1, one_smul]; rfl
        · intro hker
          apply Units.ext
          have h1 : (mat h).val = 1 := congrArg Units.val hker
          simp [μ, h1]
      have hfree : ∀ h : H, h ∉ (conjAction P H).ker → ∀ z : P, h.1 * z.1 * h.1⁻¹ = z.1 → z = 1 := by
        intro h hhA z hfix
        obtain ⟨s, hs⟩ := hall_scalar h
        have hs_ne1 : s ≠ 1 := by
          intro hs1
          apply hhA
          rw [← hμ_ker]
          apply Units.ext
          simp [μ, hs, hs1]
        have hv : (mat h).val.mulVec (b.equivFun (Additive.ofMul z)) = b.equivFun (Additive.ofMul z) := by
          rw [hmat_mulVec]
          have hcz : (conjAction P H h) z = z := Subtype.ext hfix
          change b.equivFun (Additive.ofMul ((conjAction P H h) z)) = b.equivFun (Additive.ofMul z)
          rw [hcz]
        rw [hs, Matrix.smul_mulVec, Matrix.one_mulVec] at hv
        have hsub : (s - 1) • b.equivFun (Additive.ofMul z) = 0 := by
          rw [sub_smul, one_smul, sub_eq_zero]; exact hv
        have hrepr0 : b.equivFun (Additive.ofMul z) = 0 :=
          (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hs_ne1)
        have hw0 : Additive.ofMul z = 0 :=
          b.equivFun.injective (hrepr0.trans (map_zero _).symm)
        exact hw0
      let A := (conjAction P H).ker
      let d := A.index
      obtain ⟨hd_dvd, hclass⟩ := coprime_semidirect_single_free P H hcomp hcop_PH hfree
      have hcyc_HA : IsCyclic (H ⧸ A) := by
        have hquot : (H ⧸ A) ≃* μ.range :=
          (QuotientGroup.quotientMulEquivOfEq hμ_ker.symm).trans (QuotientGroup.quotientKerEquivRange μ)
        have : IsCyclic μ.range := inferInstance
        exact isCyclic_of_surjective hquot.symm.toMonoidHom hquot.symm.surjective
      refine ⟨d, A, inferInstance, hcyc_HA, (Subgroup.index_eq_card A).symm, hHcard ▸ hd_dvd, hclass⟩
    · 
      have hL_gt1 : 1 < Nat.card L := by
        have hpos : 0 < Nat.card L := Nat.card_pos; omega
      
      let actL : L →* Equiv.Perm (ProjLine K) := QuotientGroup.lift S_H actProj (fun _ h => h)
      let : MulAction L (ProjLine K) :=
        { smul := fun g q => actL g q
          one_smul := fun q => by change actL 1 q = q; rw [map_one]; rfl
          mul_smul := fun g₁ g₂ q => by change actL (g₁ * g₂) q = actL g₁ (actL g₂ q); rw [map_mul]; rfl }
      have htwo : ∀ g : L, g ≠ 1 → Nat.card { q : ProjLine K // g • q = q } = 2 := by
        intro g hg
        obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective g
        have hh_not_S : h ∉ S_H := fun hm => hg ((QuotientGroup.eq_one_iff h).mpr hm)
        have hnonsc : ¬ ∃ s : ZMod p, (mat h).val = s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) :=
          fun hs => hh_not_S ((hS_H_mem h).mpr hs)
        have hcop_ord : Nat.Coprime (orderOf (mat h)) p := by
          have hdvd_H : orderOf (mat h) ∣ Nat.card H := by
            have h1 : (mat h) ^ Nat.card H = 1 := by
              rw [← map_pow]
              have : Fintype H := Fintype.ofFinite H
              rw [Nat.card_eq_fintype_card, pow_card_eq_one, map_one]
            exact orderOf_dvd_of_pow_eq_one h1
          exact ((hcop_PH.symm.coprime_dvd_left hdvd_H).coprime_dvd_right hp_dvd_P)
        exact projLine_card_fixed_eq_two_of_nonscalar hp hp_odd (mat h) hcop_ord hnonsc
      obtain ⟨q₁, q₂, hq_ne, hfix_iff⟩ :=
        odd_group_two_fixed_points_has_two_global_fixed hL_odd hL_gt1 htwo
      
      obtain ⟨v₁, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨v₂, rfl⟩ := Quotient.exists_rep q₂
      have hdet_ne : v₁.1 0 * v₂.1 1 - v₁.1 1 * v₂.1 0 ≠ 0 :=
        sub_ne_zero.mpr (fun h => hq_ne ((projLine_mk_eq_iff v₁ v₂).mpr h))
      have hH_fix : ∀ q : ProjLine K, (∀ h : H, matK h • q = q) ↔
          q = Quotient.mk (projLineSetoid K) v₁ ∨ q = Quotient.mk (projLineSetoid K) v₂ := by
        intro q
        rw [← hfix_iff q]
        constructor
        · intro hall g
          obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective g
          exact hall h
        · intro hall h
          exact hall (QuotientGroup.mk h)
      have hv1_fix : ∀ h : H, ∃ c : Kˣ, (matK h).val.mulVec v₁.1 = c.1 • v₁.1 := by
        intro h
        have h1 : matK h • Quotient.mk (projLineSetoid K) v₁ = Quotient.mk (projLineSetoid K) v₁ :=
          (hH_fix _).mpr (Or.inl rfl) h
        have hrel : ((matK h).val.mulVec v₁.1) 0 * v₁.1 1 = ((matK h).val.mulVec v₁.1) 1 * v₁.1 0 :=
          (projLine_mk_eq_iff _ _).mp h1
        obtain ⟨c, hc⟩ := projLine_eq_imp_exists_smul (u := v₁) (v := mulVecNZ (matK h) v₁)
          (by change v₁.1 0 * ((matK h).val.mulVec v₁.1) 1 = v₁.1 1 * ((matK h).val.mulVec v₁.1) 0
              linear_combination -hrel)
        exact ⟨c, hc.symm⟩
      have hv2_fix : ∀ h : H, ∃ c : Kˣ, (matK h).val.mulVec v₂.1 = c.1 • v₂.1 := by
        intro h
        have h1 : matK h • Quotient.mk (projLineSetoid K) v₂ = Quotient.mk (projLineSetoid K) v₂ :=
          (hH_fix _).mpr (Or.inr rfl) h
        have hrel : ((matK h).val.mulVec v₂.1) 0 * v₂.1 1 = ((matK h).val.mulVec v₂.1) 1 * v₂.1 0 :=
          (projLine_mk_eq_iff _ _).mp h1
        obtain ⟨c, hc⟩ := projLine_eq_imp_exists_smul (u := v₂) (v := mulVecNZ (matK h) v₂)
          (by change v₂.1 0 * ((matK h).val.mulVec v₂.1) 1 = v₂.1 1 * ((matK h).val.mulVec v₂.1) 0
              linear_combination -hrel)
        exact ⟨c, hc.symm⟩
      have hsmul_uniq : ∀ (v : Vec2NZ K) (c₁ c₂ : Kˣ), c₁.1 • v.1 = c₂.1 • v.1 → c₁ = c₂ := by
        intro v c₁ c₂ heq
        apply Units.ext
        by_contra hne
        apply v.2; ext i
        have hi := congrFun heq i
        simp only [Pi.smul_apply, smul_eq_mul] at hi
        have hsub : (c₁.1 - c₂.1) * v.1 i = 0 := by linear_combination hi
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
      let χ₁ : H →* Kˣ :=
        { toFun := fun h => Classical.choose (hv1_fix h)
          map_one' := hsmul_uniq v₁ _ 1 (by
            rw [← Classical.choose_spec (hv1_fix 1)]; simp [Matrix.one_mulVec])
          map_mul' := fun h₁ h₂ => hsmul_uniq v₁ _ _ (by
            set c₁ := Classical.choose (hv1_fix h₁)
            set c₂ := Classical.choose (hv1_fix h₂)
            have hc1 : (matK h₁).val.mulVec v₁.1 = c₁.1 • v₁.1 := Classical.choose_spec (hv1_fix h₁)
            have hc2 : (matK h₂).val.mulVec v₁.1 = c₂.1 • v₁.1 := Classical.choose_spec (hv1_fix h₂)
            rw [← Classical.choose_spec (hv1_fix (h₁ * h₂)), map_mul]
            calc ((matK h₁).val * (matK h₂).val).mulVec v₁.1
                = (matK h₁).val.mulVec ((matK h₂).val.mulVec v₁.1) := (Matrix.mulVec_mulVec _ _ _).symm
              _ = (matK h₁).val.mulVec (c₂.1 • v₁.1) := by rw [hc2]
              _ = c₂.1 • (c₁.1 • v₁.1) := by rw [Matrix.mulVec_smul, hc1]
              _ = (c₁ * c₂).1 • v₁.1 := by rw [smul_smul, Units.val_mul, mul_comm]) }
      let χ₂ : H →* Kˣ :=
        { toFun := fun h => Classical.choose (hv2_fix h)
          map_one' := hsmul_uniq v₂ _ 1 (by
            rw [← Classical.choose_spec (hv2_fix 1)]; simp [Matrix.one_mulVec])
          map_mul' := fun h₁ h₂ => hsmul_uniq v₂ _ _ (by
            set c₁ := Classical.choose (hv2_fix h₁)
            set c₂ := Classical.choose (hv2_fix h₂)
            have hc1 : (matK h₁).val.mulVec v₂.1 = c₁.1 • v₂.1 := Classical.choose_spec (hv2_fix h₁)
            have hc2 : (matK h₂).val.mulVec v₂.1 = c₂.1 • v₂.1 := Classical.choose_spec (hv2_fix h₂)
            rw [← Classical.choose_spec (hv2_fix (h₁ * h₂)), map_mul]
            calc ((matK h₁).val * (matK h₂).val).mulVec v₂.1
                = (matK h₁).val.mulVec ((matK h₂).val.mulVec v₂.1) := (Matrix.mulVec_mulVec _ _ _).symm
              _ = (matK h₁).val.mulVec (c₂.1 • v₂.1) := by rw [hc2]
              _ = c₂.1 • (c₁.1 • v₂.1) := by rw [Matrix.mulVec_smul, hc1]
              _ = (c₁ * c₂).1 • v₂.1 := by rw [smul_smul, Units.val_mul, mul_comm]) }
      have hχ1_spec (h : H) : (matK h).val.mulVec v₁.1 = (χ₁ h).1 • v₁.1 := Classical.choose_spec (hv1_fix h)
      have hχ2_spec (h : H) : (matK h).val.mulVec v₂.1 = (χ₂ h).1 • v₂.1 := Classical.choose_spec (hv2_fix h)
      
      let frobVec (v : Vec2NZ K) : Vec2NZ K :=
        ⟨fun i => (v.1 i) ^ p, fun h0 => v.2 (by
          ext i; exact eq_zero_of_pow_eq_zero (congrFun h0 i))⟩
      have hfrob_comm : ∀ (h : H) (v : Vec2NZ K),
          (matK h).val.mulVec (frobVec v).1 = (frobVec (mulVecNZ (matK h) v)).1 := by
        intro h v
        ext i
        simp only [frobVec, mulVecNZ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [add_pow_char _ _ p, mul_pow, mul_pow]
        have hf0 : (matK h).val i 0 ^ p = (matK h).val i 0 :=
          (galoisField2_pow_p_eq_self_iff hp _).mpr ⟨(mat h).val i 0, rfl⟩
        have hf1 : (matK h).val i 1 ^ p = (matK h).val i 1 :=
          (galoisField2_pow_p_eq_self_iff hp _).mpr ⟨(mat h).val i 1, rfl⟩
        rw [hf0, hf1]
      have hfrob_v1_fixed : ∀ h : H,
          matK h • Quotient.mk (projLineSetoid K) (frobVec v₁) =
            Quotient.mk (projLineSetoid K) (frobVec v₁) := by
        intro h
        apply Quotient.sound
        change ((matK h).val.mulVec (frobVec v₁).1) 0 * (frobVec v₁).1 1 =
          ((matK h).val.mulVec (frobVec v₁).1) 1 * (frobVec v₁).1 0
        rw [hfrob_comm h v₁]
        simp only [frobVec, mulVecNZ, hχ1_spec h, Pi.smul_apply, smul_eq_mul, mul_pow]
        ring
      have hfrob_v2_fixed : ∀ h : H,
          matK h • Quotient.mk (projLineSetoid K) (frobVec v₂) =
            Quotient.mk (projLineSetoid K) (frobVec v₂) := by
        intro h
        apply Quotient.sound
        change ((matK h).val.mulVec (frobVec v₂).1) 0 * (frobVec v₂).1 1 =
          ((matK h).val.mulVec (frobVec v₂).1) 1 * (frobVec v₂).1 0
        rw [hfrob_comm h v₂]
        simp only [frobVec, mulVecNZ, hχ2_spec h, Pi.smul_apply, smul_eq_mul, mul_pow]
        ring
      have hfrob_cases := (hH_fix _).mp hfrob_v1_fixed
      rcases hfrob_cases with hf1_self | hf1_swap
      · 
        right
        
        have hf2_self : Quotient.mk (projLineSetoid K) (frobVec v₂) =
            Quotient.mk (projLineSetoid K) v₂ := by
          rcases (hH_fix _).mp hfrob_v2_fixed with h21 | h22
          · exfalso
            apply hq_ne
            have hrel_frob : (frobVec v₁).1 0 * (frobVec v₂).1 1 =
                (frobVec v₁).1 1 * (frobVec v₂).1 0 :=
              (projLine_mk_eq_iff (frobVec v₁) (frobVec v₂)).mp (hf1_self.trans h21.symm)
            apply Quotient.sound
            change v₁.1 0 * v₂.1 1 = v₁.1 1 * v₂.1 0
            have hpow : (v₁.1 0 * v₂.1 1 - v₁.1 1 * v₂.1 0) ^ p = 0 := by
              rw [sub_pow_char, mul_pow, mul_pow]
              exact sub_eq_zero.mpr hrel_frob
            exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)
          · exact h22
        
        have hdesc : ∀ v : Vec2NZ K,
            Quotient.mk (projLineSetoid K) (frobVec v) = Quotient.mk (projLineSetoid K) v →
            ∃ u : Fin 2 → ZMod p, u ≠ 0 ∧ ι (u 0) * v.1 1 = ι (u 1) * v.1 0 := by
          intro v hv
          by_cases hv1 : v.1 1 = 0
          · refine ⟨![1, 0], fun h => one_ne_zero (congrFun h 0), ?_⟩
            simp [hv1]
          · have hrel : (v.1 0) ^ p * v.1 1 = (v.1 1) ^ p * v.1 0 :=
              (projLine_mk_eq_iff _ _).mp hv
            have hrat : (v.1 0 / v.1 1) ^ p = v.1 0 / v.1 1 := by
              rw [div_pow, div_eq_div_iff (pow_ne_zero p hv1) hv1]
              exact hrel.trans (mul_comm _ _)
            obtain ⟨t, ht⟩ := (galoisField2_pow_p_eq_self_iff hp _).mp hrat
            refine ⟨![t, 1], fun h => one_ne_zero (congrFun h 1), ?_⟩
            change ι t * v.1 1 = ι 1 * v.1 0
            rw [ht, map_one, one_mul, div_mul_cancel₀ _ hv1]
        obtain ⟨u₁, hu₁_ne, hu₁_rel⟩ := hdesc v₁ hf1_self
        obtain ⟨u₂, hu₂_ne, hu₂_rel⟩ := hdesc v₂ hf2_self
        
        have hu_det_ne : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 ≠ 0 := by
          intro h0
          apply hq_ne
          have h1 : ι (u₁ 0) * ι (u₂ 1) = ι (u₁ 1) * ι (u₂ 0) := by
            have := congrArg ι h0; simp only [map_sub, map_mul, map_zero] at this
            exact sub_eq_zero.mp this
          let u₁K : Vec2NZ K := ⟨fun i => ι (u₁ i), fun h => hu₁_ne (by
            ext i; exact RingHom.injective ι (by simpa [map_zero] using congrFun h i))⟩
          let u₂K : Vec2NZ K := ⟨fun i => ι (u₂ i), fun h => hu₂_ne (by
            ext i; exact RingHom.injective ι (by simpa [map_zero] using congrFun h i))⟩
          have eq1 : Quotient.mk (projLineSetoid K) u₁K = Quotient.mk (projLineSetoid K) v₁ :=
            Quotient.sound hu₁_rel
          have eq2 : Quotient.mk (projLineSetoid K) u₂K = Quotient.mk (projLineSetoid K) v₂ :=
            Quotient.sound hu₂_rel
          have eq12 : Quotient.mk (projLineSetoid K) u₁K = Quotient.mk (projLineSetoid K) u₂K :=
            Quotient.sound h1
          exact eq1.symm.trans (eq12.trans eq2)
        have hu_eig : ∀ (u : Fin 2 → ZMod p) (v : Vec2NZ K),
            u ≠ 0 → ι (u 0) * v.1 1 = ι (u 1) * v.1 0 →
            (∀ h : H, matK h • Quotient.mk (projLineSetoid K) v = Quotient.mk (projLineSetoid K) v) →
            ∀ h : H, ∃ c : (ZMod p)ˣ, (mat h).val.mulVec u = c.1 • u := by
          intro u v hu_ne hrel hvfix h
          let uK : Vec2NZ K := ⟨fun i => ι (u i), fun h0 => hu_ne (by
            ext i; exact RingHom.injective ι (by simpa [map_zero] using congrFun h0 i))⟩
          have heq : Quotient.mk (projLineSetoid K) uK = Quotient.mk (projLineSetoid K) v :=
            Quotient.sound hrel
          have huK_fix : matK h • Quotient.mk (projLineSetoid K) uK = Quotient.mk (projLineSetoid K) uK := by
            rw [heq]; exact hvfix h
          have hrelK : ((matK h).val.mulVec uK.1) 0 * uK.1 1 =
              ((matK h).val.mulVec uK.1) 1 * uK.1 0 := (projLine_mk_eq_iff _ _).mp huK_fix
          have hmul_comm_ι : ∀ i, ((matK h).val.mulVec uK.1) i = ι (((mat h).val.mulVec u) i) := by
            intro i
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add, map_mul]
            rfl
          have hrelZ : ((mat h).val.mulVec u) 0 * u 1 = ((mat h).val.mulVec u) 1 * u 0 :=
            RingHom.injective ι (by simpa [hmul_comm_ι, uK, map_mul] using hrelK)
          have hmu_ne : (mat h).val.mulVec u ≠ 0 := fun h0 => hu_ne (by
            have h1 := congrArg (mat h).inv.mulVec h0
            rw [Matrix.mulVec_mulVec, (mat h).inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
            exact h1)
          obtain ⟨c, hc⟩ := projLine_eq_imp_exists_smul (K := ZMod p)
            (u := ⟨u, hu_ne⟩) (v := ⟨(mat h).val.mulVec u, hmu_ne⟩)
            (by change u 0 * ((mat h).val.mulVec u) 1 = u 1 * ((mat h).val.mulVec u) 0
                linear_combination -hrelZ)
          exact ⟨c, hc.symm⟩
        have hu1_eig := hu_eig u₁ v₁ hu₁_ne hu₁_rel (fun h => (hH_fix _).mpr (Or.inl rfl) h)
        have hu2_eig := hu_eig u₂ v₂ hu₂_ne hu₂_rel (fun h => (hH_fix _).mpr (Or.inr rfl) h)
        
        let makeSub (u : Fin 2 → ZMod p) (hu_ne : u ≠ 0)
            (heig : ∀ h : H, ∃ c : (ZMod p)ˣ, (mat h).val.mulVec u = c.1 • u) :
            { Q : Subgroup X // ∃ (_ : Q.Normal), Q ≤ P ∧ Nat.card Q = p ∧
              (∀ z : X, z ∈ Q ↔ ∃ (hz : z ∈ P) (t : ZMod p), b.equivFun (Additive.ofMul ⟨z, hz⟩) = t • u) ∧
              IsCyclic (H ⧸ (conjAction Q H).ker) ∧
              (∀ h : H, h ∉ (conjAction Q H).ker → ∀ z : Q, h.1 * z.1 * h.1⁻¹ = z.1 → z = 1) } := by
          let Q : Subgroup X :=
            { carrier := { z : X | ∃ (hz : z ∈ P) (t : ZMod p), b.equivFun (Additive.ofMul ⟨z, hz⟩) = t • u }
              mul_mem' := fun {x y} ⟨hxP, tx, htx⟩ ⟨hyP, ty, hty⟩ => by
                refine ⟨P.mul_mem hxP hyP, tx + ty, ?_⟩
                change b.equivFun (Additive.ofMul ⟨x, hxP⟩ + Additive.ofMul ⟨y, hyP⟩) = (tx + ty) • u
                rw [map_add, htx, hty, add_smul]
              one_mem' := ⟨P.one_mem, 0, by change b.equivFun 0 = 0 • u; simp⟩
              inv_mem' := fun {x} ⟨hxP, tx, htx⟩ => by
                refine ⟨P.inv_mem hxP, -tx, ?_⟩
                change b.equivFun (-Additive.ofMul ⟨x, hxP⟩) = (-tx) • u
                rw [map_neg, htx, neg_smul] }
          have hQ_le : Q ≤ P := fun _ hz => hz.1
          have hQ_norm : Q.Normal := by
            constructor
            rintro z ⟨hzP, t, ht⟩ x
            obtain ⟨⟨a, h⟩, hax⟩ := (Subgroup.isComplement'_def.mp hcomp).2 x
            have hax' : a.1 * h.1 = x := hax
            have hconj_eq : x * z * x⁻¹ = h.1 * z * h.1⁻¹ := by
              have hcomm : a.1 * (h.1 * z * h.1⁻¹) = (h.1 * z * h.1⁻¹) * a.1 :=
                congrArg Subtype.val (mul_comm' a ⟨h.1 * z * h.1⁻¹, hP.conj_mem z hzP h.1⟩)
              calc x * z * x⁻¹ = a.1 * (h.1 * z * h.1⁻¹) * a.1⁻¹ := by rw [← hax']; group
                _ = (h.1 * z * h.1⁻¹) * a.1 * a.1⁻¹ := by rw [hcomm]
                _ = h.1 * z * h.1⁻¹ := by group
            rw [hconj_eq]
            obtain ⟨c, hc⟩ := heig h
            refine ⟨hP.conj_mem z hzP h.1, t * c.1, ?_⟩
            have h1 := hmat_mulVec h (Additive.ofMul ⟨z, hzP⟩)
            rw [ht, Matrix.mulVec_smul, hc, smul_smul] at h1
            exact h1.symm
          have hQ_card : Nat.card Q = p := by
            rw [← Nat.card_zmod p]
            apply Nat.card_congr
            exact
              { toFun := fun q => Classical.choose q.2.2
                invFun := fun t => ⟨(b.equivFun.symm (t • u)).toMul.1,
                  (b.equivFun.symm (t • u)).toMul.2, t, by rw [ofMul_toMul, b.equivFun.apply_symm_apply]⟩
                left_inv := fun q => by
                  apply Subtype.ext
                  set t := Classical.choose q.2.2
                  have hspec : b.equivFun (Additive.ofMul ⟨q.1, q.2.1⟩) = t • u :=
                    Classical.choose_spec q.2.2
                  have h1 : Additive.ofMul (⟨q.1, q.2.1⟩ : P) = b.equivFun.symm (t • u) := by
                    apply b.equivFun.injective; rw [b.equivFun.apply_symm_apply]; exact hspec
                  exact congrArg (fun w : W => w.toMul.1) h1.symm
                right_inv := fun t => by
                  let q : Q := ⟨(b.equivFun.symm (t • u)).toMul.1,
                    (b.equivFun.symm (t • u)).toMul.2, t, by rw [ofMul_toMul, b.equivFun.apply_symm_apply]⟩
                  change Classical.choose q.2.2 = t
                  set s := Classical.choose q.2.2
                  have hspec : b.equivFun (Additive.ofMul ⟨q.1, q.2.1⟩) = s • u :=
                    Classical.choose_spec q.2.2
                  have hq : b.equivFun (Additive.ofMul ⟨q.1, q.2.1⟩) = t • u := by
                    change b.equivFun (Additive.ofMul (b.equivFun.symm (t • u)).toMul) = t • u
                    rw [ofMul_toMul, b.equivFun.apply_symm_apply]
                  have hts : t • u = s • u := hq.symm.trans hspec
                  by_contra hne
                  apply hu_ne
                  have hsub : (t - s) • u = 0 := by rw [sub_smul, sub_eq_zero]; exact hts
                  exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Ne.symm hne)) }
          
          have hc_uniq : ∀ (c₁ c₂ : (ZMod p)ˣ), c₁.1 • u = c₂.1 • u → c₁ = c₂ := by
            intro c₁ c₂ h1
            apply Units.ext
            by_contra hne
            have hsub : (c₁.1 - c₂.1) • u = 0 := by rw [sub_smul, sub_eq_zero]; exact h1
            exact hu_ne ((smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne))
          let χ : H →* (ZMod p)ˣ :=
            { toFun := fun h => Classical.choose (heig h)
              map_one' := hc_uniq _ 1 (by rw [← Classical.choose_spec (heig 1)]; simp [Matrix.one_mulVec])
              map_mul' := fun h₁ h₂ => hc_uniq _ _ (by
                set c₁ := Classical.choose (heig h₁)
                set c₂ := Classical.choose (heig h₂)
                have hc1 : (mat h₁).val.mulVec u = c₁.1 • u := Classical.choose_spec (heig h₁)
                have hc2 : (mat h₂).val.mulVec u = c₂.1 • u := Classical.choose_spec (heig h₂)
                rw [← Classical.choose_spec (heig (h₁ * h₂)), map_mul]
                calc ((mat h₁).val * (mat h₂).val).mulVec u
                    = (mat h₁).val.mulVec ((mat h₂).val.mulVec u) := (Matrix.mulVec_mulVec _ _ _).symm
                  _ = (mat h₁).val.mulVec (c₂.1 • u) := by rw [hc2]
                  _ = c₂.1 • (c₁.1 • u) := by rw [Matrix.mulVec_smul, hc1]
                  _ = (c₁ * c₂).1 • u := by rw [smul_smul, Units.val_mul, mul_comm]) }
          have hχ_ker : χ.ker = (conjAction Q H).ker := by
            ext h
            constructor
            · intro hker
              have hc1 : (Classical.choose (heig h)).1 = 1 := congrArg Units.val hker
              have hmu : (mat h).val.mulVec u = u := by
                rw [Classical.choose_spec (heig h), hc1, one_smul]
              ext ⟨z, hzQ⟩
              obtain ⟨hzP, t, ht⟩ := hzQ
              have h1 := hmat_mulVec h (Additive.ofMul ⟨z, hzP⟩)
              rw [ht, Matrix.mulVec_smul, hmu, ← ht] at h1
              have heq := b.equivFun.injective h1
              exact congrArg (fun w : W => w.toMul.1) heq.symm
            · intro hker
              let z₀ : Q := ⟨(b.equivFun.symm u).toMul.1, (b.equivFun.symm u).toMul.2, 1, by
                rw [ofMul_toMul, b.equivFun.apply_symm_apply, one_smul]⟩
              have hfix : h.1 * z₀.1 * h.1⁻¹ = z₀.1 :=
                congrArg (fun f : MulAut Q => (f z₀).1) hker
              have h1 := hmat_mulVec h (Additive.ofMul ⟨z₀.1, z₀.2.1⟩)
              have hz_repr : b.equivFun (Additive.ofMul ⟨z₀.1, z₀.2.1⟩) = u := by
                change b.equivFun (Additive.ofMul (b.equivFun.symm u).toMul) = u
                rw [ofMul_toMul, b.equivFun.apply_symm_apply]
              rw [hz_repr, Classical.choose_spec (heig h)] at h1
              have h2 : (conjAction P H h) ⟨z₀.1, z₀.2.1⟩ = ⟨z₀.1, z₀.2.1⟩ := Subtype.ext hfix
              simp only [toMul_ofMul] at h1
              rw [h2, hz_repr] at h1
              exact hc_uniq (χ h) 1 (by
                change (Classical.choose (heig h)).1 • u = (1 : (ZMod p)ˣ).1 • u
                rw [Units.val_one, one_smul]; exact h1)
          have hcyc_Q : IsCyclic (H ⧸ (conjAction Q H).ker) := by
            have hquot : (H ⧸ (conjAction Q H).ker) ≃* χ.range :=
              (QuotientGroup.quotientMulEquivOfEq hχ_ker.symm).trans (QuotientGroup.quotientKerEquivRange χ)
            have : IsCyclic χ.range := inferInstance
            exact isCyclic_of_surjective hquot.symm.toMonoidHom hquot.symm.surjective
          have hfree_Q : ∀ h : H, h ∉ (conjAction Q H).ker → ∀ z : Q, h.1 * z.1 * h.1⁻¹ = z.1 → z = 1 := by
            intro h hh z hfix
            have hc_ne1 : (χ h).1 ≠ 1 := fun h1 => hh (hχ_ker ▸ Units.ext h1)
            obtain ⟨hzP, t, ht⟩ := z.2
            have h1 := hmat_mulVec h (Additive.ofMul ⟨z.1, hzP⟩)
            have h2 : (conjAction P H h) ⟨z.1, hzP⟩ = ⟨z.1, hzP⟩ := Subtype.ext hfix
            simp only [toMul_ofMul] at h1
            rw [h2, ht, Matrix.mulVec_smul, Classical.choose_spec (heig h), smul_smul] at h1
            have hsub : (t * ((χ h).1 - 1)) • u = 0 := by
              rw [mul_sub, mul_one, sub_smul, sub_eq_zero]; exact h1
            have ht0 : t = 0 := (mul_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hu_ne)).resolve_right
              (sub_ne_zero.mpr hc_ne1)
            rw [ht0, zero_smul] at ht
            have hw0 : Additive.ofMul (⟨z.1, hzP⟩ : P) = 0 := b.equivFun.injective (ht.trans (map_zero _).symm)
            exact Subtype.ext (congrArg (fun w : W => w.toMul.1) hw0)
          exact ⟨Q, hQ_norm, hQ_le, hQ_card, fun _ => Iff.rfl, hcyc_Q, hfree_Q⟩
        obtain ⟨P₁, hP1_norm, hP1_le, hP1_card, hP1_mem, hcyc1, hfree1⟩ := makeSub u₁ hu₁_ne hu1_eig
        obtain ⟨P₂, hP2_norm, hP2_le, hP2_card, hP2_mem, hcyc2, hfree2⟩ := makeSub u₂ hu₂_ne hu2_eig
        have hinf12 : P₁ ⊓ P₂ = ⊥ := by
          rw [eq_bot_iff]
          rintro z ⟨hz1, hz2⟩
          obtain ⟨hzP, t₁, ht₁⟩ := (hP1_mem z).mp hz1
          obtain ⟨_, t₂, ht₂⟩ := (hP2_mem z).mp hz2
          have heq : t₁ • u₁ = t₂ • u₂ := ht₁.symm.trans ht₂
          have h0 := congrFun heq 0
          have h1 := congrFun heq 1
          simp only [Pi.smul_apply, smul_eq_mul] at h0 h1
          have ht1_zero : t₁ = 0 := by
            have hmul : t₁ * (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) = 0 := by
              linear_combination u₂ 1 * h0 - u₂ 0 * h1
            exact (mul_eq_zero.mp hmul).resolve_right hu_det_ne
          rw [ht1_zero, zero_smul] at ht₁
          have hw0 : Additive.ofMul (⟨z, hzP⟩ : P) = 0 := b.equivFun.injective (ht₁.trans (map_zero _).symm)
          exact Subgroup.mem_bot.mpr (congrArg (fun w : W => w.toMul.1) hw0)
        have hsup12 : P₁ ⊔ P₂ = P := by
          apply le_antisymm (sup_le hP1_le hP2_le)
          intro z hzP
          let w := b.equivFun (Additive.ofMul ⟨z, hzP⟩)
          let Δ := u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0
          let α := (w 0 * u₂ 1 - w 1 * u₂ 0) / Δ
          let β := (u₁ 0 * w 1 - u₁ 1 * w 0) / Δ
          have hw_eq : w = α • u₁ + β • u₂ := cramer2_decomp u₁ u₂ w hu_det_ne
          let z₁ : P := (b.equivFun.symm (α • u₁)).toMul
          let z₂ : P := (b.equivFun.symm (β • u₂)).toMul
          have hz1_mem : z₁.1 ∈ P₁ := (hP1_mem z₁.1).mpr ⟨z₁.2, α, by
            change b.equivFun (Additive.ofMul (b.equivFun.symm (α • u₁)).toMul) = α • u₁
            rw [ofMul_toMul, b.equivFun.apply_symm_apply]⟩
          have hz2_mem : z₂.1 ∈ P₂ := (hP2_mem z₂.1).mpr ⟨z₂.2, β, by
            change b.equivFun (Additive.ofMul (b.equivFun.symm (β • u₂)).toMul) = β • u₂
            rw [ofMul_toMul, b.equivFun.apply_symm_apply]⟩
          have hz_mul : z = z₁.1 * z₂.1 := by
            have h1 : Additive.ofMul (⟨z, hzP⟩ : P) = Additive.ofMul z₁ + Additive.ofMul z₂ := by
              apply b.equivFun.injective
              rw [map_add]; simp only [z₁, z₂, ofMul_toMul, LinearEquiv.apply_symm_apply]
              exact hw_eq
            exact congrArg (fun w : W => w.toMul.1) h1
          rw [hz_mul]
          exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hz1_mem) (Subgroup.mem_sup_right hz2_mem)
        
        have hfinish : ∀ (Q₁ Q₂ : Subgroup X) [Q₁.Normal] [Q₂.Normal],
            Q₁ ⊓ Q₂ = ⊥ → Q₁ ⊔ Q₂ = P → Nat.card Q₁ = p → Nat.card Q₂ = p →
            IsCyclic (H ⧸ (conjAction Q₁ H).ker) → IsCyclic (H ⧸ (conjAction Q₂ H).ker) →
            (∀ h : H, h ∉ (conjAction Q₁ H).ker → ∀ z : Q₁, h.1 * z.1 * h.1⁻¹ = z.1 → z = 1) →
            (∀ h : H, h ∉ (conjAction Q₂ H).ker → ∀ z : Q₂, h.1 * z.1 * h.1⁻¹ = z.1 → z = 1) →
            (conjAction Q₁ H).ker.index ≤ (conjAction Q₂ H).ker.index →
            Nat.card P = p ^ 2 ∧
              ∃ (d e z : ℕ) (A B : Subgroup H) (_ : A.Normal) (_ : B.Normal),
                d ≤ e ∧
                d ∣ Nat.gcd P.index (p - 1) ∧ e ∣ Nat.gcd P.index (p - 1) ∧
                d ∣ z ∧ e ∣ z ∧ z ∣ Nat.gcd P.index (d * e) ∧
                IsCyclic (H ⧸ A) ∧ Nat.card (H ⧸ A) = d ∧
                IsCyclic (H ⧸ B) ∧ Nat.card (H ⧸ B) = e ∧
                IsCyclic (A ⧸ ((A ⊓ B).subgroupOf A)) ∧ Nat.card (A ⧸ ((A ⊓ B).subgroupOf A)) = z / d ∧
                IsCyclic (B ⧸ ((A ⊓ B).subgroupOf B)) ∧ Nat.card (B ⧸ ((A ⊓ B).subgroupOf B)) = z / e ∧
                classNum X = classNum H + (p - 1) / d * classNum A + (p - 1) / e * classNum B +
                  (p - 1) * (p - 1) / z * classNum (A ⊓ B : Subgroup H) := by
          intro Q₁ Q₂ _ _ hinfQ hsupQ hQ1c hQ2c hcycQ1 hcycQ2 hfreeQ1 hfreeQ2 hle
          obtain ⟨hd_dvd, he_dvd, hdz, hez, hz_dvd, hAC, hBC, hclass8⟩ :=
            coprime_semidirect_double_free P Q₁ Q₂ H hcomp hcop_PH hinfQ hsupQ hfreeQ1 hfreeQ2
          rw [hHcard] at hd_dvd he_dvd hz_dvd
          rw [hQ1c] at hd_dvd hclass8
          rw [hQ2c] at he_dvd hclass8
          obtain ⟨hcycAC, hcardAC⟩ := hAC hcycQ2
          obtain ⟨hcycBC, hcardBC⟩ := hBC hcycQ1
          exact ⟨hP_sq, (conjAction Q₁ H).ker.index, (conjAction Q₂ H).ker.index,
            ((conjAction Q₁ H).ker ⊓ (conjAction Q₂ H).ker).index,
            (conjAction Q₁ H).ker, (conjAction Q₂ H).ker, inferInstance, inferInstance,
            hle, hd_dvd, he_dvd, hdz, hez, hz_dvd,
            hcycQ1, (Subgroup.index_eq_card _).symm,
            hcycQ2, (Subgroup.index_eq_card _).symm,
            hcycAC, hcardAC, hcycBC, hcardBC, hclass8⟩
        by_cases hle : (conjAction P₁ H).ker.index ≤ (conjAction P₂ H).ker.index
        · exact hfinish P₁ P₂ hinf12 hsup12 hP1_card hP2_card hcyc1 hcyc2 hfree1 hfree2 hle
        · exact hfinish P₂ P₁ (by rw [inf_comm]; exact hinf12) (by rw [sup_comm]; exact hsup12)
            hP2_card hP1_card hcyc2 hcyc1 hfree2 hfree1 (by omega)
      · 
        left
        have hχ2_eq : ∀ h : H, χ₂ h = (χ₁ h) ^ p := by
          intro h
          have hrel := (projLine_mk_eq_iff _ _).mp hf1_swap
          obtain ⟨c, hc⟩ := projLine_eq_imp_exists_smul hrel
          
          have hmul : (matK h).val.mulVec v₂.1 = ((χ₁ h) ^ p).1 • v₂.1 := by
            rw [← hc, Matrix.mulVec_smul, hfrob_comm h v₁]
            ext i
            simp only [frobVec, mulVecNZ, hχ1_spec h, Pi.smul_apply, smul_eq_mul, mul_pow,
              Units.val_pow_eq_pow_val]
            ring
          exact hsmul_uniq v₂ (χ₂ h) ((χ₁ h) ^ p) ((hχ2_spec h).symm.trans hmul)
        have hχ1_ker : χ₁.ker = (conjAction P H).ker := by
          rw [← hmat_ker]
          ext h
          constructor
          · intro hker
            have hc1 : (χ₁ h).1 = 1 := congrArg Units.val hker
            have hc2 : (χ₂ h).1 = 1 := by
              rw [hχ2_eq h, Units.val_pow_eq_pow_val, hc1, one_pow]
            have hfix_all : ∀ w : Fin 2 → K, (matK h).val.mulVec w = w := by
              intro w
              let Δ := v₁.1 0 * v₂.1 1 - v₁.1 1 * v₂.1 0
              let α := (w 0 * v₂.1 1 - w 1 * v₂.1 0) / Δ
              let β := (v₁.1 0 * w 1 - v₁.1 1 * w 0) / Δ
              have hw : w = α • v₁.1 + β • v₂.1 := cramer2_decomp v₁.1 v₂.1 w hdet_ne
              rw [hw, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
                hχ1_spec h, hχ2_spec h, hc1, hc2, one_smul, one_smul]
            have hcol0 := hfix_all ![1, 0]
            have hcol1 := hfix_all ![0, 1]
            apply Units.ext
            ext i j
            rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
            · apply RingHom.injective ι
              first
              | simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, matK, glMapRingHom] using congrFun hcol0 0
              | simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, matK, glMapRingHom] using congrFun hcol1 0
              | simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, matK, glMapRingHom] using congrFun hcol0 1
              | simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, matK, glMapRingHom] using congrFun hcol1 1
          · intro hker
            have h1 : (matK h).val = 1 := by
              have hm1 : mat h = 1 := hker
              change (glMapRingHom ι (mat h)).val = 1
              rw [hm1, map_one]; rfl
            have h2 := hχ1_spec h
            rw [h1, Matrix.one_mulVec] at h2
            exact hsmul_uniq v₁ (χ₁ h) 1 (h2.symm.trans (one_smul K v₁.1).symm)
        have hfree : ∀ h : H, h ∉ (conjAction P H).ker → ∀ z : P, h.1 * z.1 * h.1⁻¹ = z.1 → z = 1 := by
          intro h hhA z hfix
          have hc1_ne : (χ₁ h).1 ≠ 1 := fun h1 => hhA (hχ1_ker ▸ Units.ext h1)
          have hc2_ne : (χ₂ h).1 ≠ 1 := by
            rw [hχ2_eq h, Units.val_pow_eq_pow_val]
            intro h1
            apply hc1_ne
            have hsub : ((χ₁ h).1 - 1) ^ p = 0 := by rw [sub_pow_char, one_pow, h1, sub_self]
            exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
          let w : Fin 2 → K := fun i => ι (b.equivFun (Additive.ofMul z) i)
          have hAw : (matK h).val.mulVec w = w := by
            have h1 := hmat_mulVec h (Additive.ofMul z)
            have h2 : (conjAction P H h) z = z := Subtype.ext hfix
            simp only [toMul_ofMul] at h1
            rw [h2] at h1
            ext i
            have hi := congrArg ι (congrFun h1 i)
            simpa [matK, glMapRingHom, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
              Matrix.map_apply, map_add, map_mul] using hi
          
          let Δ := v₁.1 0 * v₂.1 1 - v₁.1 1 * v₂.1 0
          let α := (w 0 * v₂.1 1 - w 1 * v₂.1 0) / Δ
          let β := (v₁.1 0 * w 1 - v₁.1 1 * w 0) / Δ
          have hw : w = α • v₁.1 + β • v₂.1 := cramer2_decomp v₁.1 v₂.1 w hdet_ne
          have hdiff : (α * ((χ₁ h).1 - 1)) • v₁.1 + (β * ((χ₂ h).1 - 1)) • v₂.1 = 0 := by
            have h1 : (α * (χ₁ h).1) • v₁.1 + (β * (χ₂ h).1) • v₂.1 = α • v₁.1 + β • v₂.1 := by
              calc (α * (χ₁ h).1) • v₁.1 + (β * (χ₂ h).1) • v₂.1
                  = (matK h).val.mulVec (α • v₁.1 + β • v₂.1) := by
                    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
                      hχ1_spec h, hχ2_spec h, smul_smul, smul_smul]
                _ = (matK h).val.mulVec w := by rw [← hw]
                _ = w := hAw
                _ = α • v₁.1 + β • v₂.1 := hw
            ext i
            have hi := congrFun h1 i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
            linear_combination hi
          have hd0 := congrFun hdiff 0
          have hd1 := congrFun hdiff 1
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hd0 hd1
          have hα0 : α = 0 := by
            have hmul : α * ((χ₁ h).1 - 1) * Δ = 0 := by
              simp only [Δ]; linear_combination v₂.1 1 * hd0 - v₂.1 0 * hd1
            exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdet_ne)).resolve_right
              (sub_ne_zero.mpr hc1_ne)
          have hβ0 : β = 0 := by
            have hmul : β * ((χ₂ h).1 - 1) * Δ = 0 := by
              simp only [Δ]; linear_combination v₁.1 0 * hd1 - v₁.1 1 * hd0
            exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdet_ne)).resolve_right
              (sub_ne_zero.mpr hc2_ne)
          have hw0 : w = 0 := by rw [hw, hα0, hβ0]; simp
          have hrepr0 : b.equivFun (Additive.ofMul z) = 0 := by
            ext i; exact RingHom.injective ι (by simpa [w, map_zero] using congrFun hw0 i)
          exact b.equivFun.injective (hrepr0.trans (map_zero _).symm)
        let A := (conjAction P H).ker
        let d := A.index
        obtain ⟨hd_dvd, hclass⟩ := coprime_semidirect_single_free P H hcomp hcop_PH hfree
        have hcyc_HA : IsCyclic (H ⧸ A) := by
          have hquot : (H ⧸ A) ≃* χ₁.range :=
            (QuotientGroup.quotientMulEquivOfEq hχ1_ker.symm).trans (QuotientGroup.quotientKerEquivRange χ₁)
          have : IsCyclic χ₁.range := inferInstance
          exact isCyclic_of_surjective hquot.symm.toMonoidHom hquot.symm.surjective
        refine ⟨d, A, inferInstance, hcyc_HA, (Subgroup.index_eq_card A).symm, hHcard ▸ hd_dvd, hclass⟩

end NormalSylowDichotomy


end Kourovka2052
end
