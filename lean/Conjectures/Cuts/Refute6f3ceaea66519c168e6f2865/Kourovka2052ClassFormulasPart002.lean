import Conjectures.Cuts.Refute6f3ceaea66519c168e6f2865.Kourovka2052ClassFormulasPart001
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
section ArrowLemma

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma hasArrow_of_noncentral_action_on_elemAbelian {X : Type*} [Group X] [Finite X]
    {p q t a : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (A : Subgroup X) [hAnorm : A.Normal] [hAcomm : IsMulCommutative A]
    (hAexp : ∀ x : A, x ^ q = 1)
    (P : Subgroup X) (hP : IsPGroup p P)
    (hnoncent : ∃ g ∈ P, ∃ x ∈ A, g * x * g⁻¹ ≠ x)
    (hdiv : Nat.card X ∣ t) (hbound : a * Nat.card X ≤ t * classNum X) :
    HasArrow t a p q := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  
  obtain ⟨g, hgP, x₀, hx₀A, hgx₀⟩ := hnoncent
  let φ : P →* MulAut A := conjAction A P
  have hφg_ne : φ ⟨g, hgP⟩ ≠ 1 := by
    intro h1
    apply hgx₀
    exact congrArg (fun f : MulAut A => (f ⟨x₀, hx₀A⟩).1) h1
  have hφ_pgroup : IsPGroup p φ.range :=
    hP.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have hφg_mem : φ ⟨g, hgP⟩ ∈ φ.range := ⟨⟨g, hgP⟩, rfl⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hφ_pgroup ⟨φ ⟨g, hgP⟩, hφg_mem⟩
  rw [Subgroup.orderOf_mk] at hk
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hk
    exact hφg_ne (orderOf_eq_one_iff.mp hk)
  let h : P := ⟨g, hgP⟩ ^ (p ^ (k - 1))
  have hφh_ord : orderOf (φ h) = p := by
    change orderOf (φ (⟨g, hgP⟩ ^ (p ^ (k - 1)))) = p
    rw [map_pow, orderOf_pow, hk]
    have hdvd : p ^ (k - 1) ∣ p ^ k := Nat.pow_dvd_pow p (by omega)
    rw [Nat.gcd_eq_right hdvd]
    have hpow : p ^ k = p ^ (k - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel hk_pos]
    rw [hpow, Nat.mul_div_cancel_left p (pow_pos hp.pos (k - 1))]
  have hφh_pow : (φ h) ^ p = 1 := hφh_ord ▸ pow_orderOf_eq_one (φ h)
  have hφh_ne1 : φ h ≠ 1 := fun h1 => hp.ne_one (by rw [← hφh_ord, h1, orderOf_one])
  
  let : CommGroup A := commGroupOfIsMulCommutative hAcomm
  let : Module (ZMod q) (Additive A) := zmodModuleOfExpPrime hq hAexp
  let W := Additive A
  let T : W →ₗ[ZMod q] W :=
    { toFun := fun v => Additive.ofMul ((φ h) v.toMul)
      map_add' := fun u v => by
        change Additive.ofMul ((φ h) (u.toMul * v.toMul)) =
          Additive.ofMul ((φ h) u.toMul * (φ h) v.toMul)
        rw [map_mul]
      map_smul' := fun c v => by
        simp only [RingHom.id_apply]
        have hsmul : ∀ (r : ZMod q) (w : W), r • w = r.val • w := fun _ _ => rfl
        rw [hsmul, hsmul]
        change Additive.ofMul ((φ h) (Additive.toMul (c.val • v))) =
          c.val • Additive.ofMul ((φ h) (Additive.toMul v))
        rw [toMul_nsmul, map_pow]; rfl }
  have hT_pow : T ^ p = 1 := by
    ext v
    have hiter : ∀ n : ℕ, (T ^ n) v = Additive.ofMul (((φ h) ^ n) v.toMul) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, pow_succ']
        rfl
    rw [hiter, hφh_pow]; rfl
  
  let D : W →ₗ[ZMod q] W := T - LinearMap.id
  let V : Submodule (ZMod q) W := LinearMap.range D
  have hV_ne_bot : V ≠ ⊥ := by
    intro hbot
    apply hφh_ne1
    ext z
    have hmem : D (Additive.ofMul z) ∈ (⊥ : Submodule (ZMod q) W) :=
      hbot ▸ LinearMap.mem_range_self D _
    rw [Submodule.mem_bot] at hmem
    change T (Additive.ofMul z) - Additive.ofMul z = 0 at hmem
    rw [sub_eq_zero] at hmem
    exact congrArg (fun w : W => w.toMul.1) hmem
  
  have hV_inv : ∀ v ∈ V, T v ∈ V := by
    rintro _ ⟨w, rfl⟩
    refine ⟨T w, ?_⟩
    change T (T w) - T w = T (T w - w)
    rw [map_sub]
  have hV_free : ∀ v ∈ V, T v = v → v = 0 := by
    rintro _ ⟨w, rfl⟩ hfix
    have hTpow_v : ∀ n : ℕ, (T ^ n) (D w) = D w := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, hfix]
    have hsum1 : ∑ n ∈ Finset.range p, (T ^ n) (D w) = (p : ZMod q) • (D w) := by
      rw [Finset.sum_congr rfl (fun n _ => hTpow_v n), Finset.sum_const, Finset.card_range,
        Nat.cast_smul_eq_nsmul]
    have hsum2 : ∑ n ∈ Finset.range p, (T ^ n) (D w) = 0 := by
      have hterm : ∀ n : ℕ, (T ^ n) (D w) = (T ^ (n + 1)) w - (T ^ n) w := by
        intro n
        change (T ^ n) (T w - w) = (T ^ (n + 1)) w - (T ^ n) w
        rw [map_sub, pow_succ]
        rfl
      simp_rw [hterm]
      rw [Finset.sum_range_sub (fun n => (T ^ n) w) p, hT_pow, pow_zero]
      simp
    have hpv : (p : ZMod q) • (D w) = 0 := hsum1.symm.trans hsum2
    have hp_ne0 : (p : ZMod q) ≠ 0 := by
      intro h0
      have hdvd : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp h0
      exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd).symm
    exact (smul_eq_zero.mp hpv).resolve_left hp_ne0
  
  have : Finite V := Subtype.finite
  have : Module.Finite (ZMod q) V := Module.Finite.of_finite
  set i := Module.finrank (ZMod q) V
  have hV_card : Nat.card V = q ^ i := by
    let bV := Module.finBasis (ZMod q) V
    have h1 : Nat.card V = Nat.card (Fin i → ZMod q) := Nat.card_congr bV.equivFun.toEquiv
    rwa [Nat.card_fun, Nat.card_zmod, Nat.card_fin] at h1
  have hi_pos : 1 ≤ i := by
    by_contra h0
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero] at hV_card
    have : Subsingleton V := (Nat.card_eq_one_iff_unique.mp hV_card).1
    apply hV_ne_bot
    rw [eq_bot_iff]
    intro v hv
    exact congrArg Subtype.val (Subsingleton.elim (⟨v, hv⟩ : V) 0)
  let B : Subgroup X :=
    { carrier := { z : X | ∃ hz : z ∈ A, Additive.ofMul (⟨z, hz⟩ : A) ∈ V }
      mul_mem' := fun {u v} ⟨hu, huV⟩ ⟨hv, hvV⟩ =>
        ⟨A.mul_mem hu hv, V.add_mem huV hvV⟩
      one_mem' := ⟨A.one_mem, V.zero_mem⟩
      inv_mem' := fun {u} ⟨hu, huV⟩ =>
        ⟨A.inv_mem hu, V.neg_mem huV⟩ }
  have hB_card : Nat.card B = q ^ i := by
    rw [← hV_card]
    apply Nat.card_congr
    exact
      { toFun := fun x => ⟨Additive.ofMul ⟨x.1, x.2.1⟩, x.2.2⟩
        invFun := fun v => ⟨v.1.toMul.1, v.1.toMul.2, v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  
  have hh_norm_B : ∀ z ∈ B, h.1 * z * h.1⁻¹ ∈ B := by
    rintro z ⟨hzA, hzV⟩
    refine ⟨hAnorm.conj_mem z hzA h.1, ?_⟩
    exact hV_inv _ hzV
  let M : Subgroup X := B ⊔ Subgroup.zpowers h.1
  let B_M : Subgroup M := B.subgroupOf M
  have hB_M_norm : B_M.Normal := by
    constructor
    rintro ⟨z, _⟩ hzB ⟨m, hmM⟩
    change m * z * m⁻¹ ∈ B
    have hM_le : M ≤ Subgroup.normalizer B := by
      apply sup_le Subgroup.le_normalizer
      rw [Subgroup.zpowers_le, Subgroup.mem_normalizer_iff]
      intro w
      constructor
      · exact hh_norm_B w
      · intro hhw
        have hpow : ∀ n : ℕ, ∀ u ∈ B, h.1 ^ n * u * (h.1 ^ n)⁻¹ ∈ B := by
          intro n
          induction n with
          | zero => intro u hu; simpa using hu
          | succ n ih =>
            intro u hu
            rw [pow_succ']
            simpa [mul_assoc] using hh_norm_B _ (ih u hu)
        have hord := orderOf_pos h.1
        have h2 := hpow (orderOf h.1 - 1) (h.1 * w * h.1⁻¹) hhw
        have h3 : h.1 ^ (orderOf h.1 - 1) * (h.1 * w * h.1⁻¹) * (h.1 ^ (orderOf h.1 - 1))⁻¹ = w := by
          have h1 : h.1 ^ (orderOf h.1 - 1) * h.1 = 1 := by
            rw [← pow_succ, Nat.sub_add_cancel hord, pow_orderOf_eq_one]
          calc h.1 ^ (orderOf h.1 - 1) * (h.1 * w * h.1⁻¹) * (h.1 ^ (orderOf h.1 - 1))⁻¹
              = (h.1 ^ (orderOf h.1 - 1) * h.1) * w * (h.1 ^ (orderOf h.1 - 1) * h.1)⁻¹ := by group
            _ = 1 * w * 1⁻¹ := by rw [h1]
            _ = w := by group
        rwa [h3] at h2
    exact (Subgroup.mem_normalizer_iff.mp (hM_le hmM) z).mp hzB
  let h_M : M := ⟨h.1, Subgroup.mem_sup_right (Subgroup.mem_zpowers h.1)⟩
  let N₀ : Subgroup M := Subgroup.zpowers (h_M ^ p)
  have hN₀_central : N₀ ≤ Subgroup.center M := by
    rw [Subgroup.zpowers_le, Subgroup.mem_center_iff]
    rintro ⟨m, hmM⟩
    apply Subtype.ext
    change m * h.1 ^ p = h.1 ^ p * m
    
    have hhp_cent_B : ∀ z ∈ B, h.1 ^ p * z = z * h.1 ^ p := by
      rintro z ⟨hzA, _⟩
      have h1 : (φ h ^ p) ⟨z, hzA⟩ = ⟨z, hzA⟩ := by rw [hφh_pow]; rfl
      rw [← map_pow] at h1
      have hval : h.1 ^ p * z * (h.1 ^ p)⁻¹ = z := congrArg Subtype.val h1
      calc h.1 ^ p * z = (h.1 ^ p * z * (h.1 ^ p)⁻¹) * h.1 ^ p := by group
        _ = z * h.1 ^ p := by rw [hval]
    have hM_le : M ≤ Subgroup.centralizer {h.1 ^ p} := by
      apply sup_le
      · intro z hzB
        rw [Subgroup.mem_centralizer_iff]
        intro t ht; rw [Set.mem_singleton_iff.mp ht]; exact hhp_cent_B z hzB
      · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
        intro t ht; rw [Set.mem_singleton_iff.mp ht]
        exact (Commute.pow_left (Commute.refl h.1) p).eq
    exact (Subgroup.mem_centralizer_iff.mp (hM_le hmM) (h.1 ^ p) (Set.mem_singleton _)).symm
  have : N₀.Normal := Subgroup.normal_of_le_center hN₀_central

  let S := M ⧸ N₀
  let π : M →* S := QuotientGroup.mk' N₀
  let B' : Subgroup S := B_M.map π
  have : B'.Normal := Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective N₀)
  let C' : Subgroup S := (Subgroup.zpowers h_M).map π
  
  have hBN0 : B_M ⊓ N₀ = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨z, _⟩ ⟨hzB, hzN0⟩
    have hz_ord_q : orderOf z ∣ q ^ i := by
      have hzB' : z ∈ B := hzB
      rw [← hB_card, ← Subgroup.orderOf_mk z hzB']
      exact orderOf_dvd_natCard (⟨z, hzB'⟩ : B)
    have hz_ord_p : ∃ k', orderOf z = p ^ k' := by
      have hzP : z ∈ P := by
        obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hzN0
        have ht' : (h.1 ^ p) ^ t = z := congrArg Subtype.val ht
        rw [← ht']
        exact P.zpow_mem (P.pow_mem h.2 p) t
      have := IsPGroup.iff_orderOf.mp hP ⟨z, hzP⟩
      rwa [Subgroup.orderOf_mk] at this
    obtain ⟨k', hk'⟩ := hz_ord_p
    have hk'0 : k' = 0 := by
      by_contra hne0
      have hdvd : p ∣ q ^ i := dvd_trans (hk' ▸ dvd_pow_self p hne0) hz_ord_q
      exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdvd))
    rw [hk'0, pow_zero] at hk'
    exact Subgroup.mem_bot.mpr (Subtype.ext (orderOf_eq_one_iff.mp hk'))
  have hB'_card : Nat.card B' = q ^ i := by
    let πB : B_M →* S := π.comp B_M.subtype
    have hinj : Function.Injective πB := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      rintro ⟨z, hzB⟩ hzker
      have hzN0 : z ∈ N₀ := (QuotientGroup.eq_one_iff z).mp hzker
      have hbot : z ∈ B_M ⊓ N₀ := ⟨hzB, hzN0⟩
      rw [hBN0, Subgroup.mem_bot] at hbot
      exact Subgroup.mem_bot.mpr (Subtype.ext hbot)
    have h1 : Nat.card B' = Nat.card B_M := by
      have heq_range : πB.range = B' := by
        ext s; simp [B', πB, MonoidHom.mem_range, Subgroup.mem_map]
      rw [← heq_range]
      exact Nat.card_congr (MulEquiv.ofBijective _ ⟨fun a b h => hinj (congrArg Subtype.val h),
        πB.rangeRestrict_surjective⟩).symm.toEquiv
    have h2 : Nat.card B_M = Nat.card B := by
      apply Nat.card_congr
      exact
        { toFun := fun ⟨⟨z, _⟩, hz⟩ => ⟨z, hz⟩
          invFun := fun ⟨z, hz⟩ => ⟨⟨z, Subgroup.mem_sup_left hz⟩, hz⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h1, h2, hB_card]
  have hB'_comm : IsMulCommutative B' := by
    refine ⟨⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩⟩
    obtain ⟨⟨a, _⟩, haB, rfl⟩ := hu
    obtain ⟨⟨b, _⟩, hbB, rfl⟩ := hv
    apply Subtype.ext
    change π ⟨a, _⟩ * π ⟨b, _⟩ = π ⟨b, _⟩ * π ⟨a, _⟩
    rw [← map_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    exact congrArg (fun x : A => x.1) (mul_comm' (⟨a, haB.1⟩ : A) ⟨b, hbB.1⟩)
  
  have hC'_card : Nat.card C' = p := by
    have hord_p : orderOf (π h_M) = p := by
      have hpow1 : (π h_M) ^ p = 1 := by
        rw [← map_pow]
        exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers (h_M ^ p))
      have hne1 : π h_M ≠ 1 := by
        intro h1
        have hhN0 : h_M ∈ N₀ := (QuotientGroup.eq_one_iff h_M).mp h1
        have hcent : h_M ∈ Subgroup.center M := hN₀_central hhN0
        
        have hV_bot : V = ⊥ := by
          rw [eq_bot_iff]
          intro v hv
          apply hV_free v hv
          have hzB : v.toMul.1 ∈ B := ⟨v.toMul.2, hv⟩
          have hcomm : v.toMul.1 * h.1 = h.1 * v.toMul.1 :=
            congrArg Subtype.val (Subgroup.mem_center_iff.mp hcent
              ⟨v.toMul.1, Subgroup.mem_sup_left hzB⟩)
          have hconj : h.1 * v.toMul.1 * h.1⁻¹ = v.toMul.1 := by
            rw [← hcomm]; group
          exact congrArg Additive.ofMul (Subtype.ext hconj)
        exact hV_ne_bot hV_bot
      exact (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow1)).resolve_left
        (fun h1 => hne1 (orderOf_eq_one_iff.mp h1))
    have hC'_eq : C' = Subgroup.zpowers (π h_M) := by
      ext s
      simp only [C', Subgroup.mem_map, Subgroup.mem_zpowers_iff]
      constructor
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, map_zpow π h_M t⟩
      · rintro ⟨t, rfl⟩; exact ⟨h_M ^ t, ⟨t, rfl⟩, map_zpow π h_M t⟩
    rw [hC'_eq, Nat.card_zpowers, hord_p]
  have hcomp_S : IsComplement' B' C' := by
    apply isComplement'_of_normal_inf_sup
    · rw [eq_bot_iff]
      rintro s ⟨hsB, hsC⟩
      have h1 : orderOf s ∣ q ^ i := by
        rw [← hB'_card, ← Subgroup.orderOf_mk s hsB]
        exact orderOf_dvd_natCard (⟨s, hsB⟩ : B')
      have h2 : orderOf s ∣ p := by
        rw [← hC'_card, ← Subgroup.orderOf_mk s hsC]
        exact orderOf_dvd_natCard (⟨s, hsC⟩ : C')
      have hcop_pq : Nat.Coprime p (q ^ i) := ((Nat.coprime_primes hp hq).mpr hne).pow_right i
      have hord1 : orderOf s = 1 :=
        Nat.eq_one_of_dvd_one (hcop_pq.gcd_eq_one ▸ Nat.dvd_gcd h2 h1)
      exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp hord1)
    · rw [← Subgroup.map_sup]
      have hsup_M : B_M ⊔ Subgroup.zpowers h_M = ⊤ := by
        rw [eq_top_iff]
        rintro ⟨z, hzM⟩ _
        have hM_le : M ≤ (B_M ⊔ Subgroup.zpowers h_M).map M.subtype := by
          apply sup_le
          · intro b hb
            exact ⟨⟨b, Subgroup.mem_sup_left hb⟩, Subgroup.mem_sup_left hb, rfl⟩
          · rw [Subgroup.zpowers_le]
            exact ⟨h_M, Subgroup.mem_sup_right (Subgroup.mem_zpowers h_M), rfl⟩
        obtain ⟨y, hy, hyz⟩ := hM_le hzM
        have : y = ⟨z, hzM⟩ := Subtype.ext hyz
        exact this ▸ hy
      rw [hsup_M, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N₀)]
  have hcop_S : Nat.Coprime (Nat.card B') (Nat.card C') := by
    rw [hB'_card, hC'_card]
    exact ((Nat.coprime_primes hq hp).mpr hne.symm).pow_left i
  
  have hker_C' : (conjAction B' C').ker = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨c, hc⟩ hker
    by_contra hne1
    have hc_ne1 : c ≠ 1 := fun h => hne1 (Subgroup.mem_bot.mpr (Subtype.ext h))
    
    have hc_ord : orderOf c = p := by
      have hdvd : orderOf c ∣ p := by
        rw [← hC'_card, ← Subgroup.orderOf_mk c hc]
        exact orderOf_dvd_natCard (⟨c, hc⟩ : C')
      exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (fun h1 => hc_ne1 (orderOf_eq_one_iff.mp h1))
    have hc_gen : Subgroup.zpowers (⟨c, hc⟩ : C') = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, Subgroup.orderOf_mk, hc_ord, hC'_card])
    have hh_ker : (⟨π h_M, ⟨h_M, Subgroup.mem_zpowers h_M, rfl⟩⟩ : C') ∈ (conjAction B' C').ker := by
      have hmem : (⟨π h_M, ⟨h_M, Subgroup.mem_zpowers h_M, rfl⟩⟩ : C') ∈ Subgroup.zpowers (⟨c, hc⟩ : C') :=
        hc_gen.symm ▸ Subgroup.mem_top _
      obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hmem
      rw [← ht]
      exact (conjAction B' C').ker.zpow_mem hker t
    
    apply hV_ne_bot
    rw [eq_bot_iff]
    intro v hv
    apply hV_free v hv
    have hzB : v.toMul.1 ∈ B := ⟨v.toMul.2, hv⟩
    let zM : M := ⟨v.toMul.1, Subgroup.mem_sup_left hzB⟩
    have hfix_S : π h_M * π zM * (π h_M)⁻¹ = π zM :=
      congrArg (fun f : MulAut B' => (f ⟨π zM, ⟨zM, hzB, rfl⟩⟩).1) hh_ker
    rw [← map_inv, ← map_mul, ← map_mul] at hfix_S
    have hmem_N0 : zM⁻¹ * (h_M * zM * h_M⁻¹) ∈ N₀ := QuotientGroup.eq.mp hfix_S.symm
    have hmem_BM : zM⁻¹ * (h_M * zM * h_M⁻¹) ∈ B_M :=
      B_M.mul_mem (B_M.inv_mem hzB) (hh_norm_B _ hzB)
    have hbot : zM⁻¹ * (h_M * zM * h_M⁻¹) ∈ B_M ⊓ N₀ := ⟨hmem_BM, hmem_N0⟩
    rw [hBN0, Subgroup.mem_bot] at hbot
    have hconj : h.1 * v.toMul.1 * h.1⁻¹ = v.toMul.1 := by
      have h1 : v.toMul.1⁻¹ * (h.1 * v.toMul.1 * h.1⁻¹) = 1 := congrArg Subtype.val hbot
      calc h.1 * v.toMul.1 * h.1⁻¹ = v.toMul.1 * (v.toMul.1⁻¹ * (h.1 * v.toMul.1 * h.1⁻¹)) := by group
        _ = v.toMul.1 * 1 := by rw [h1]
        _ = v.toMul.1 := mul_one _
    exact congrArg Additive.ofMul (Subtype.ext hconj)
  have hfree_S : ∀ c : C', c ∉ (conjAction B' C').ker → ∀ z : B', c.1 * z.1 * c.1⁻¹ = z.1 → z = 1 := by
    intro c hcK z hzfix
    rw [hker_C', Subgroup.mem_bot] at hcK
    have hc_ne1 : c.1 ≠ 1 := fun h => hcK (Subtype.ext h)
    have hc_ord : orderOf c = p := by
      have hdvd : orderOf c ∣ p := by rw [← hC'_card]; exact orderOf_dvd_natCard c
      exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (fun h1 => hcK (orderOf_eq_one_iff.mp h1))
    have hc_gen : Subgroup.zpowers c = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hc_ord, hC'_card])
    
    have hmem : (⟨π h_M, ⟨h_M, Subgroup.mem_zpowers h_M, rfl⟩⟩ : C') ∈ Subgroup.zpowers c :=
      hc_gen.symm ▸ Subgroup.mem_top _
    obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hh_fix_z : π h_M * z.1 * (π h_M)⁻¹ = z.1 := by
      have h1 : (conjAction B' C' c) z = z := Subtype.ext hzfix
      have hinv : (conjAction B' C' c)⁻¹ z = z := by
        have := congrArg (fun a : B' => (conjAction B' C' c)⁻¹ a) h1
        simpa using this.symm
      have hpow : (conjAction B' C' (c ^ t)) z = z := by
        rw [map_zpow]
        clear ht hmem
        induction t with
        | zero => simp
        | succ n ih => rw [zpow_add_one, MulAut.mul_apply, h1, ih]
        | pred n ih => rw [zpow_sub_one, MulAut.mul_apply, hinv, ih]
      rw [ht] at hpow
      exact congrArg Subtype.val hpow
    obtain ⟨⟨b, hbM⟩, hbB, hbz⟩ := z.2
    have hfix_S : π h_M * π ⟨b, hbM⟩ * (π h_M)⁻¹ = π ⟨b, hbM⟩ := by
      simpa [hbz] using hh_fix_z
    rw [← map_inv, ← map_mul, ← map_mul] at hfix_S
    have hmem_N0 : (⟨b, hbM⟩ : M)⁻¹ * (h_M * ⟨b, hbM⟩ * h_M⁻¹) ∈ N₀ := QuotientGroup.eq.mp hfix_S.symm
    have hmem_BM : (⟨b, hbM⟩ : M)⁻¹ * (h_M * ⟨b, hbM⟩ * h_M⁻¹) ∈ B_M :=
      B_M.mul_mem (B_M.inv_mem hbB) (hh_norm_B b hbB)
    have hbot : (⟨b, hbM⟩ : M)⁻¹ * (h_M * ⟨b, hbM⟩ * h_M⁻¹) ∈ B_M ⊓ N₀ := ⟨hmem_BM, hmem_N0⟩
    rw [hBN0, Subgroup.mem_bot] at hbot
    have hconj : h.1 * b * h.1⁻¹ = b := by
      have h1 : b⁻¹ * (h.1 * b * h.1⁻¹) = 1 := congrArg Subtype.val hbot
      calc h.1 * b * h.1⁻¹ = b * (b⁻¹ * (h.1 * b * h.1⁻¹)) := by group
        _ = b * 1 := by rw [h1]
        _ = b := mul_one _
    have hb_eq1 : (⟨b, hbB.1⟩ : A) = 1 := by
      have := hV_free (Additive.ofMul ⟨b, hbB.1⟩) hbB.2 (congrArg Additive.ofMul (Subtype.ext hconj))
      exact this
    apply Subtype.ext
    rw [← hbz]
    have hb1 : (⟨b, hbM⟩ : M) = 1 := Subtype.ext (congrArg (fun x : A => x.1) hb_eq1)
    rw [hb1, map_one]; rfl
  
  obtain ⟨hd_dvd, hclass_S⟩ := coprime_semidirect_single_free B' C' hcomp_S hcop_S hfree_S
  rw [hker_C', Subgroup.index_bot, hC'_card, hB'_card] at hd_dvd hclass_S
  have hp_dvd_qi : p ∣ q ^ i - 1 := dvd_trans hd_dvd (Nat.gcd_dvd_right _ _)
  have hC'_comm : IsMulCommutative C' :=
    letI : IsCyclic C' := isCyclic_of_prime_card hC'_card
    inferInstance
  have hclass_S_val : classNum S = p + (q ^ i - 1) / p := by
    rw [hclass_S, cf_classNum_eq_card_of_comm C', hC'_card, cf_classNum_eq_card_of_comm,
      Subgroup.card_bot, mul_one]
  have hS_card : Nat.card S = q ^ i * p := by
    rw [← hcomp_S.card_mul_card, hB'_card, hC'_card]
  
  have hsec_M : classNum X * Nat.card M ≤ classNum M * Nat.card X := classNum_subgroup_bound M
  have hsec_S : classNum M * Nat.card S ≤ classNum S * Nat.card M := classNum_quotient_bound N₀
  have hsec_XS : classNum X * Nat.card S ≤ classNum S * Nat.card X := by
    have hMpos : 0 < Nat.card M := Nat.card_pos
    apply Nat.le_of_mul_le_mul_right _ hMpos
    calc classNum X * Nat.card S * Nat.card M
        = (classNum X * Nat.card M) * Nat.card S := by ring
      _ ≤ (classNum M * Nat.card X) * Nat.card S := Nat.mul_le_mul_right _ hsec_M
      _ = (classNum M * Nat.card S) * Nat.card X := by ring
      _ ≤ (classNum S * Nat.card M) * Nat.card X := Nat.mul_le_mul_right _ hsec_S
      _ = classNum S * Nat.card X * Nat.card M := by ring
  have haS : a * Nat.card S ≤ t * classNum S := by
    have hXpos : 0 < Nat.card X := Nat.card_pos
    apply Nat.le_of_mul_le_mul_right _ hXpos
    calc a * Nat.card S * Nat.card X
        = (a * Nat.card X) * Nat.card S := by ring
      _ ≤ (t * classNum X) * Nat.card S := Nat.mul_le_mul_right _ hbound
      _ = t * (classNum X * Nat.card S) := by ring
      _ ≤ t * (classNum S * Nat.card X) := Nat.mul_le_mul_left _ hsec_XS
      _ = t * classNum S * Nat.card X := by ring
  have hineq : a * p ^ 2 * q ^ i ≤ t * (q ^ i + p ^ 2 - 1) := by
    have h1 : p * (a * (q ^ i * p)) ≤ p * (t * (p + (q ^ i - 1) / p)) := by
      rw [← hS_card, ← hclass_S_val]
      exact Nat.mul_le_mul_left p haS
    have h2 : p * (p + (q ^ i - 1) / p) = q ^ i + p ^ 2 - 1 := by
      rw [mul_add, Nat.mul_div_cancel' hp_dvd_qi, ← sq]
      have hq1 : 1 ≤ q ^ i := Nat.one_le_pow i q hq.pos
      omega
    calc a * p ^ 2 * q ^ i = p * (a * (q ^ i * p)) := by ring
      _ ≤ p * (t * (p + (q ^ i - 1) / p)) := h1
      _ = t * (p * (p + (q ^ i - 1) / p)) := by ring
      _ = t * (q ^ i + p ^ 2 - 1) := by rw [h2]
  have hqi_dvd_t : q ^ i ∣ t := dvd_trans (hB_card ▸ Subgroup.card_subgroup_dvd_card B) hdiv
  have hq_dvd_t : q ∣ t := dvd_trans (dvd_pow_self q (by omega)) hqi_dvd_t
  have hp_dvd_t : p ∣ t := by
    have hp_dvd_X : p ∣ Nat.card X := by
      have h1 : p ∣ Nat.card S := by rw [hS_card]; exact dvd_mul_left p _
      have h2 : Nat.card S ∣ Nat.card M := Subgroup.card_quotient_dvd_card N₀
      have h3 : Nat.card M ∣ Nat.card X := Subgroup.card_subgroup_dvd_card M
      exact dvd_trans h1 (dvd_trans h2 h3)
    exact dvd_trans hp_dvd_X hdiv
  exact ⟨hp, hq, hp_dvd_t, hq_dvd_t, hne, i, hi_pos, hqi_dvd_t, hp_dvd_qi, hineq⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma exists_elemAbelian_normal_subgroup {X : Type*} [Group X] [Finite X] [Group.IsSolvable X]
    [Nontrivial X] :
    ∃ (q : ℕ) (A : Subgroup X), q.Prime ∧ A.Normal ∧ A ≠ ⊥ ∧ IsMulCommutative A ∧
      ∀ a : A, a ^ q = 1 := by
  classical
  have hex : ∃ m : ℕ, 1 < m ∧ ∃ A : Subgroup X, A.Normal ∧ Nat.card A = m :=
    ⟨Nat.card X, Finite.one_lt_card, ⊤, inferInstance, Subgroup.card_top⟩
  let m := Nat.find hex
  obtain ⟨hm_gt, A, hAnorm, hAcard⟩ := Nat.find_spec hex
  have hAmin : ∀ K : Subgroup X, K.Normal → K < A → K = ⊥ := by
    intro K hKnorm hKlt
    by_contra hKne
    have hKgt : 1 < Nat.card K := one_lt_card_iff_ne_bot.mpr hKne
    have hKcard_lt : Nat.card K < m := by
      change Nat.card K < Nat.find hex
      rw [← hAcard]
      have hsub_ne : K.subgroupOf A ≠ ⊤ := by
        intro htop
        apply hKlt.ne
        apply le_antisymm hKlt.le
        intro a ha
        have : (⟨a, ha⟩ : A) ∈ K.subgroupOf A := htop ▸ Subgroup.mem_top _
        exact this
      have hidx_gt : 1 < (K.subgroupOf A).index := by
        have hpos : 0 < (K.subgroupOf A).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        have hne1 : (K.subgroupOf A).index ≠ 1 := fun h1 => hsub_ne (Subgroup.index_eq_one.mp h1)
        omega
      have hcard_eq : Nat.card (K.subgroupOf A) = Nat.card K := by
        apply Nat.card_congr
        exact
          { toFun := fun ⟨⟨a, _⟩, haK⟩ => ⟨a, haK⟩
            invFun := fun ⟨a, haK⟩ => ⟨⟨a, hKlt.le haK⟩, haK⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have hlag := Subgroup.card_mul_index (K.subgroupOf A)
      rw [hcard_eq] at hlag
      nlinarith
    exact Nat.find_min hex hKcard_lt ⟨hKgt, K, hKnorm, rfl⟩
  have hAne : A ≠ ⊥ := one_lt_card_iff_ne_bot.mp (hAcard.symm ▸ hm_gt)
  
  have hA_comm : IsMulCommutative A := by
    let D : Subgroup X := (commutator A).map A.subtype
    have hD_norm : D.Normal := by
      have hchar : (commutator A).Characteristic := Subgroup.derivedSeries_characteristic A 1
      constructor
      intro d hd g
      obtain ⟨a, ha, rfl⟩ := hd
      let φ : MulAut A := cf_conjAutNormal A g
      have hmem : φ a ∈ commutator A := by
        have := (Subgroup.characteristic_iff_map_eq.mp hchar φ)
        rw [← this]
        exact ⟨a, ha, rfl⟩
      exact ⟨φ a, hmem, rfl⟩
    have hD_lt : D < A := by
      apply lt_of_le_of_ne (Subgroup.map_subtype_le _)
      intro hDeq
      have htop : commutator A = ⊤ := by
        have := congrArg (Subgroup.comap A.subtype) hDeq
        rw [Subgroup.comap_map_eq_self_of_injective A.subtype_injective] at this
        ext a; simp [this]
      have hall : ∀ n : ℕ, Subgroup.derivedSeries A n = ⊤ := by
        intro n
        induction n with
        | zero => exact Subgroup.derivedSeries_zero A
        | succ n ih =>
          rw [Subgroup.derivedSeries_succ, ih]
          exact htop
      obtain ⟨n, hn⟩ := (inferInstance : Group.IsSolvable A).solvable
      rw [hall n] at hn
      apply hAne
      rw [eq_bot_iff]
      intro a ha
      have : (⟨a, ha⟩ : A) ∈ (⊥ : Subgroup A) := hn ▸ Subgroup.mem_top _
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subgroup.mem_bot.mp this))
    have hD_bot : D = ⊥ := hAmin D hD_norm hD_lt
    refine ⟨⟨fun a b => ?_⟩⟩
    have hmem : a * b * a⁻¹ * b⁻¹ ∈ commutator A :=
      Subgroup.commutator_mem_commutator (mem_top a) (mem_top b)
    have hbot : (a * b * a⁻¹ * b⁻¹ : A).1 ∈ D := ⟨a * b * a⁻¹ * b⁻¹, hmem, rfl⟩
    rw [hD_bot, Subgroup.mem_bot] at hbot
    have h1 : a * b * a⁻¹ * b⁻¹ = 1 := Subtype.ext hbot
    calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
      _ = 1 * (b * a) := by rw [h1]
      _ = b * a := one_mul _
  
  obtain ⟨q, hq, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card A ≠ 1)
  have : Fact q.Prime := ⟨hq⟩
  let Aq_sub : Subgroup A :=
    { carrier := { a : A | a ^ q = 1 }
      mul_mem' := fun {a b} ha hb => by
        change (a * b) ^ q = 1
        rw [(show Commute a b from mul_comm' a b).mul_pow, ha, hb, one_mul]
      one_mem' := one_pow q
      inv_mem' := fun {a} ha => by
        change a⁻¹ ^ q = 1
        rw [inv_pow, ha, inv_one] }
  let Aq : Subgroup X := Aq_sub.map A.subtype
  have hAq_norm : Aq.Normal := by
    constructor
    rintro _ ⟨a, ha, rfl⟩ g
    let φ : MulAut A := cf_conjAutNormal A g
    refine ⟨φ a, ?_, rfl⟩
    change (φ a) ^ q = 1
    rw [← map_pow, ha, map_one]
  have hAq_ne_bot : Aq ≠ ⊥ := by
    have : Fintype A := Fintype.ofFinite A
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card q (Nat.card_eq_fintype_card (α := A) ▸ hq_dvd)
    intro hbot
    have ha_pow : a ^ q = 1 := ha ▸ pow_orderOf_eq_one a
    have hmem : a.1 ∈ Aq := ⟨a, ha_pow, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    have ha1 : a = 1 := Subtype.ext hmem
    rw [ha1, orderOf_one] at ha
    exact hq.ne_one ha.symm
  have hAq_eq : Aq = A := by
    by_contra hne
    exact hAq_ne_bot (hAmin Aq hAq_norm (lt_of_le_of_ne (Subgroup.map_subtype_le _) hne))
  refine ⟨q, A, hq, hAnorm, hAne, hA_comm, fun a => ?_⟩
  have hmem : a.1 ∈ Aq := hAq_eq.symm ▸ a.2
  obtain ⟨b, hb, hba⟩ := hmem
  have hab : b = a := Subtype.ext hba
  exact hab ▸ hb

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem arrow_of_not_normal_sylow_of_bound {X : Type u} [Group X] [Finite X] [Group.IsSolvable X]
    {p t a : ℕ} (hp : p.Prime) (P : Sylow p X) (hP : ¬ (P : Subgroup X).Normal)
    (hdiv : Nat.card X ∣ t) (hbound : a * Nat.card X ≤ t * classNum X) :
    ∃ q, HasArrow t a p q := by
  induction hn : Nat.card X using Nat.strong_induction_on generalizing X with
  | ind m ih =>
    have : Fact p.Prime := ⟨hp⟩
    have hnt : Nontrivial X := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      apply hP
      constructor
      intro g hg x
      exact (Subsingleton.elim (x * g * x⁻¹) g).symm ▸ hg
    obtain ⟨q, A, hq, hAnorm, hAne, hAcomm, hAexp⟩ := exists_elemAbelian_normal_subgroup (X := X)
    let π : X →* X ⧸ A := QuotientGroup.mk' A
    let PA_img : Subgroup (X ⧸ A) := (P : Subgroup X).map π
    have hPA_idx : ¬ p ∣ PA_img.index := by
      intro hdvd
      have h1 : PA_img.index ∣ (P : Subgroup X).index := by
        have hcomap : (PA_img.comap π).index = PA_img.index :=
          Subgroup.index_comap_of_surjective PA_img (QuotientGroup.mk'_surjective A)
        rw [← hcomap]
        exact Subgroup.index_dvd_of_le (Subgroup.le_comap_map π (P : Subgroup X))
      exact P.not_dvd_index (dvd_trans hdvd h1)
    let Pquot : Sylow p (X ⧸ A) := (P.isPGroup.map π).toSylow hPA_idx
    by_cases hnormQ : (Pquot : Subgroup (X ⧸ A)).Normal
    · 
      have hPA_norm : ((P : Subgroup X) ⊔ A).Normal := by
        have heq : (P : Subgroup X) ⊔ A = PA_img.comap π := by
          rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_comm]
        rw [heq]
        have hnorm_img : PA_img.Normal := by
          rwa [IsPGroup.toSylow_coe] at hnormQ
        exact hnorm_img.comap π
      by_cases hqp : q = p
      · 
        subst hqp
        have hA_pgroup : IsPGroup q A := by
          rw [isPGroup_iff_pow_pow_eq_one]
          intro x; exact ⟨1, by rw [pow_one]; exact hAexp x⟩
        obtain ⟨Q, hAQ⟩ := hA_pgroup.exists_le_sylow
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq X Q P
        have hAP : A ≤ (P : Subgroup X) := by
          intro a ha
          have haQ : g⁻¹ * a * g ∈ (Q : Subgroup X) := hAQ (by simpa using hAnorm.conj_mem a ha g⁻¹)
          rw [← hg, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
          exact ⟨g⁻¹ * a * g, haQ, by change g * (g⁻¹ * a * g) * g⁻¹ = a; group⟩
        have hsup_eq : (P : Subgroup X) ⊔ A = (P : Subgroup X) := sup_eq_left.mpr hAP
        exact absurd (hsup_eq ▸ hPA_norm) hP
      · 
        by_cases hcent : ∃ g ∈ (P : Subgroup X), ∃ x ∈ A, g * x * g⁻¹ ≠ x
        · exact ⟨q, hasArrow_of_noncentral_action_on_elemAbelian hp hq (Ne.symm hqp)
            A hAexp (P : Subgroup X) P.isPGroup hcent hdiv hbound⟩
        · push Not at hcent
          exfalso
          apply hP
          have : Fact q.Prime := ⟨hq⟩
          have hA_pgroup : IsPGroup q A := by
            rw [isPGroup_iff_pow_pow_eq_one]
            intro x; exact ⟨1, by rw [pow_one]; exact hAexp x⟩
          have hPA_inf : A ⊓ (P : Subgroup X) = ⊥ := by
            rw [eq_bot_iff]
            intro z ⟨hzA, hzP⟩
            obtain ⟨k₁, hk₁⟩ := IsPGroup.iff_orderOf.mp hA_pgroup ⟨z, hzA⟩
            obtain ⟨k₂, hk₂⟩ := IsPGroup.iff_orderOf.mp P.isPGroup ⟨z, hzP⟩
            rw [Subgroup.orderOf_mk] at hk₁ hk₂
            have hk10 : k₁ = 0 := by
              by_contra hne0
              have hdvd : q ∣ p ^ k₂ := hk₂ ▸ hk₁ ▸ dvd_pow_self q hne0
              exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))
            rw [hk10, pow_zero] at hk₁
            exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp hk₁)
          constructor
          intro x hxP g
          have hgx_mem : g * x * g⁻¹ ∈ (A ⊔ (P : Subgroup X) : Subgroup X) := by
            rw [sup_comm]
            exact hPA_norm.conj_mem x (Subgroup.mem_sup_left hxP) g
          rw [← SetLike.mem_coe, Subgroup.normal_mul A (P : Subgroup X)] at hgx_mem
          obtain ⟨a₀, ha₀, p₀, hp₀, hmul⟩ := hgx_mem
          have hcomm_ap : p₀ * a₀ = a₀ * p₀ := by
            have h1 := hcent p₀ hp₀ a₀ ha₀
            calc p₀ * a₀ = (p₀ * a₀ * p₀⁻¹) * p₀ := by group
              _ = a₀ * p₀ := by rw [h1]
          obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp P.isPGroup ⟨x, hxP⟩
          rw [Subgroup.orderOf_mk] at hk
          have hgx_pow : (g * x * g⁻¹) ^ (p ^ k) = 1 := by
            have h1 : (g * x * g⁻¹) ^ (p ^ k) = g * x ^ (p ^ k) * g⁻¹ := by
              have := (map_pow (MulAut.conj g) x (p ^ k)).symm
              simp only [MulAut.conj_apply] at this
              exact this
            rw [h1, ← hk, pow_orderOf_eq_one]; group
          rw [← hmul, (show Commute a₀ p₀ from hcomm_ap.symm).mul_pow] at hgx_pow
          have ha_pow_mem : a₀ ^ (p ^ k) ∈ A ⊓ (P : Subgroup X) := by
            refine ⟨A.pow_mem ha₀ _, ?_⟩
            have hinv : a₀ ^ (p ^ k) = (p₀ ^ (p ^ k))⁻¹ := eq_inv_of_mul_eq_one_left hgx_pow
            rw [hinv]
            exact P.toSubgroup.inv_mem (P.toSubgroup.pow_mem hp₀ _)
          rw [hPA_inf, Subgroup.mem_bot] at ha_pow_mem
          have ha_pow_q : a₀ ^ q = 1 := congrArg Subtype.val (hAexp ⟨a₀, ha₀⟩)
          have hcop_pq : Nat.Coprime (p ^ k) q :=
            ((Nat.coprime_primes hp hq).mpr (Ne.symm hqp)).pow_left k
          have ha_ord1 : orderOf a₀ = 1 :=
            Nat.eq_one_of_dvd_one (hcop_pq.gcd_eq_one ▸
              Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ha_pow_mem) (orderOf_dvd_of_pow_eq_one ha_pow_q))
          have ha0_eq1 : a₀ = 1 := orderOf_eq_one_iff.mp ha_ord1
          have hmul' : a₀ * p₀ = g * x * g⁻¹ := hmul
          rw [← hmul', ha0_eq1, one_mul]
          exact hp₀
    · 
      have hlt : Nat.card (X ⧸ A) < m := by
        rw [← hn, ← Subgroup.index_eq_card]
        have hlag := Subgroup.card_mul_index A
        have hAgt : 1 < Nat.card A := one_lt_card_iff_ne_bot.mpr hAne
        have hipos : 0 < A.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        nlinarith
      have hdivQ : Nat.card (X ⧸ A) ∣ t := dvd_trans (Subgroup.card_quotient_dvd_card A) hdiv
      have hboundQ : a * Nat.card (X ⧸ A) ≤ t * classNum (X ⧸ A) := by
        have hsec := classNum_quotient_bound A
        have hXpos : 0 < Nat.card X := Nat.card_pos
        apply Nat.le_of_mul_le_mul_right _ hXpos
        calc a * Nat.card (X ⧸ A) * Nat.card X
            = (a * Nat.card X) * Nat.card (X ⧸ A) := by ring
          _ ≤ (t * classNum X) * Nat.card (X ⧸ A) := Nat.mul_le_mul_right _ hbound
          _ = t * (classNum X * Nat.card (X ⧸ A)) := by ring
          _ ≤ t * (classNum (X ⧸ A) * Nat.card X) := Nat.mul_le_mul_left _ hsec
          _ = t * classNum (X ⧸ A) * Nat.card X := by ring
      exact ih (Nat.card (X ⧸ A)) hlt Pquot hnormQ hdivQ hboundQ rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem arrow_of_not_normal_sylow {X : Type*} [Group X] [Finite X] [Group.IsSolvable X]
    {p a : ℕ} (hp : p.Prime) (P : Sylow p X) (hP : ¬ (P : Subgroup X).Normal)
    (ha : a ≤ classNum X) :
    ∃ q, HasArrow (Nat.card X) a p q :=
  arrow_of_not_normal_sylow_of_bound hp P hP dvd_rfl (by
    rw [mul_comm (Nat.card X)]
    exact Nat.mul_le_mul_right (Nat.card X) ha)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem arrow_of_noncentral_abelian_normal_sylow_of_bound {X : Type*} [Group X] [Finite X]
    {q t a : ℕ} (hq : q.Prime) (Q : Sylow q X)
    [hQnorm : (Q : Subgroup X).Normal] [hQcomm : IsMulCommutative Q]
    (hnoncent : ¬ (Q : Subgroup X) ≤ Subgroup.center X)
    (hdiv : Nat.card X ∣ t) (hbound : a * Nat.card X ≤ t * classNum X) :
    ∃ p, HasArrow t a p q := by
  have : Fact q.Prime := ⟨hq⟩
  have hQcop : Nat.Coprime (Nat.card Q) (Q : Subgroup X).index := by
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp Q.isPGroup
    rw [hm]
    exact (hq.coprime_iff_not_dvd.mpr Q.not_dvd_index).pow_left m
  obtain ⟨H, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hQcop
  let ψ : H →* MulAut Q := conjAction (Q : Subgroup X) H
  
  have hψ_nontriv : ψ.range ≠ ⊥ := by
    intro hbot
    apply hnoncent
    intro z hzQ
    rw [Subgroup.mem_center_iff]
    intro x
    obtain ⟨⟨u, h⟩, hxu⟩ := (Subgroup.isComplement'_def.mp hcomp).2 x
    have hxu' : u.1 * h.1 = x := hxu
    have hzu : u.1 * z = z * u.1 := congrArg Subtype.val (mul_comm' u ⟨z, hzQ⟩)
    have hmem : ψ h ∈ (⊥ : Subgroup (MulAut Q)) := hbot ▸ ⟨h, rfl⟩
    rw [Subgroup.mem_bot] at hmem
    have hzh : h.1 * z * h.1⁻¹ = z :=
      congrArg (fun f : MulAut Q => (f ⟨z, hzQ⟩).1) hmem
    have hzh' : h.1 * z = z * h.1 := by
      calc h.1 * z = (h.1 * z * h.1⁻¹) * h.1 := by group
        _ = z * h.1 := by rw [hzh]
    calc x * z = u.1 * (h.1 * z) := by rw [← hxu', mul_assoc]
      _ = u.1 * (z * h.1) := by rw [hzh']
      _ = (u.1 * z) * h.1 := by group
      _ = (z * u.1) * h.1 := by rw [hzu]
      _ = z * x := by rw [← hxu', mul_assoc]
  have : Finite (MulAut Q) := Finite.of_injective (fun f : MulAut Q => (f : Q → Q)) DFunLike.coe_injective
  have hrange_gt1 : 1 < Nat.card ψ.range := one_lt_card_iff_ne_bot.mpr hψ_nontriv
  obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card ψ.range ≠ 1)
  have : Fact p.Prime := ⟨hp⟩
  have hrange_dvd_H : Nat.card ψ.range ∣ Nat.card H := by
    have h1 := Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv
    rw [← h1, ← Subgroup.index_eq_card]
    exact Subgroup.index_dvd_card ψ.ker
  have hp_ne_q : p ≠ q := by
    intro hEq
    subst hEq
    have hHcard : Nat.card H = (Q : Subgroup X).index := hcomp.symm.index_eq_card.symm
    exact Q.not_dvd_index (hHcard ▸ dvd_trans hp_dvd hrange_dvd_H)
  
  obtain ⟨P_H⟩ := Sylow.nonempty (p := p) (G := H)
  have hPH_nontriv : ∃ g ∈ (P_H : Subgroup H), ψ g ≠ 1 := by
    by_contra hall
    push Not at hall
    have hle : (P_H : Subgroup H) ≤ ψ.ker := fun g hg => hall g hg
    have hdvd_idx : ψ.ker.index ∣ (P_H : Subgroup H).index := Subgroup.index_dvd_of_le hle
    have hidx_eq : ψ.ker.index = Nat.card ψ.range := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv
    exact P_H.not_dvd_index (dvd_trans hp_dvd (hidx_eq ▸ hdvd_idx))
  obtain ⟨g₀, hg₀P, hψg₀⟩ := hPH_nontriv
  
  have hfrat_nontriv : autToFrattiniQuot Q (ψ g₀) ≠ 1 := by
    intro h1
    have hker : ψ g₀ ∈ (autToFrattiniQuot Q).ker := h1
    obtain ⟨k₁, hk₁⟩ := IsPGroup.iff_orderOf.mp (isPGroup_ker_autToFrattiniQuot hq Q.isPGroup) ⟨ψ g₀, hker⟩
    rw [Subgroup.orderOf_mk] at hk₁
    have hmem_map : ψ g₀ ∈ (P_H : Subgroup H).map ψ := ⟨g₀, hg₀P, rfl⟩
    obtain ⟨k₂, hk₂⟩ := IsPGroup.iff_orderOf.mp (P_H.isPGroup.map ψ) ⟨ψ g₀, hmem_map⟩
    rw [Subgroup.orderOf_mk] at hk₂
    have hk20 : k₂ = 0 := by
      by_contra hne0
      have hdvd : p ∣ q ^ k₁ := hk₁ ▸ hk₂ ▸ dvd_pow_self p hne0
      exact hp_ne_q ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdvd))
    rw [hk20, pow_zero] at hk₂
    exact hψg₀ (orderOf_eq_one_iff.mp hk₂)
  
  let Φ : Subgroup X := (frattini Q).map (Q : Subgroup X).subtype
  have hΦ_norm : Φ.Normal := by
    constructor
    rintro _ ⟨z, hzΦ, rfl⟩ x
    let cQ : MulAut Q := cf_conjAutNormal (Q : Subgroup X) x
    have hmem : cQ z ∈ frattini Q := by
      have := Subgroup.characteristic_iff_map_eq.mp (inferInstance : (frattini Q).Characteristic) cQ
      rw [← this]
      exact ⟨z, hzΦ, rfl⟩
    exact ⟨cQ z, hmem, rfl⟩
  let π : X →* X ⧸ Φ := QuotientGroup.mk' Φ
  let A : Subgroup (X ⧸ Φ) := (Q : Subgroup X).map π
  have : A.Normal := Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective Φ)
  
  let πQ : Q →* X ⧸ Φ := π.comp (Q : Subgroup X).subtype
  have hQ_ker : πQ.ker = frattini Q := by
    ext z
    change π z.1 = 1 ↔ z ∈ frattini Q
    rw [show π z.1 = QuotientGroup.mk z.1 from rfl, QuotientGroup.eq_one_iff]
    simp only [Φ, Subgroup.mem_map, Subgroup.coe_subtype]
    constructor
    · rintro ⟨w, hw, hwz⟩
      have : w = z := Subtype.ext hwz
      exact this ▸ hw
    · intro hz; exact ⟨z, hz, rfl⟩
  have hA_equiv : (Q ⧸ frattini Q) ≃* A :=
    (QuotientGroup.quotientMulEquivOfEq hQ_ker).symm.trans
      ((QuotientGroup.quotientKerEquivRange πQ).trans
        (MulEquiv.subgroupCongr (by ext s; simp [A, πQ, MonoidHom.mem_range, Subgroup.mem_map])))
  obtain ⟨hQfrat_comm, hQfrat_exp⟩ := frattini_quotient_comm_and_pow_eq_one hq Q.isPGroup
  have hA_comm : IsMulCommutative A :=
    ⟨⟨fun u v => by
      have h1 := mul_comm' (hA_equiv.symm u) (hA_equiv.symm v)
      have h2 := congrArg hA_equiv h1
      simpa using h2⟩⟩
  have hA_exp : ∀ u : A, u ^ q = 1 := fun u => by
    have h1 := hQfrat_exp (hA_equiv.symm u)
    have h2 := congrArg hA_equiv h1
    simpa [map_pow] using h2
  
  let P' : Subgroup (X ⧸ Φ) := ((P_H : Subgroup H).map H.subtype).map π
  have hP'_pgroup : IsPGroup p P' := (P_H.isPGroup.map H.subtype).map π
  have hnoncent_A : ∃ g ∈ P', ∃ u ∈ A, g * u * g⁻¹ ≠ u := by
    
    have hex : ∃ z : Q, autToFrattiniQuot Q (ψ g₀) (QuotientGroup.mk z) ≠ QuotientGroup.mk z := by
      by_contra hall
      push Not at hall
      apply hfrat_nontriv
      ext qz
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective qz
      exact hall z
    obtain ⟨z, hz⟩ := hex
    refine ⟨π g₀.1, ⟨g₀.1, ⟨g₀, hg₀P, rfl⟩, rfl⟩, π z.1, ⟨z.1, z.2, rfl⟩, ?_⟩
    intro heq
    apply hz
    rw [autToFrattiniQuot_apply_mk]
    apply QuotientGroup.eq.mpr
    have h1 : π (g₀.1 * z.1 * g₀.1⁻¹) = π z.1 := by
      simpa [map_mul, map_inv] using heq
    have hmemΦ : (g₀.1 * z.1 * g₀.1⁻¹)⁻¹ * z.1 ∈ Φ := QuotientGroup.eq.mp h1
    obtain ⟨w, hwΦ, hw_eq⟩ := hmemΦ
    have hw_sub : w = ((ψ g₀ z)⁻¹ * z) := Subtype.ext hw_eq
    exact hw_sub ▸ hwΦ
  have hdiv' : Nat.card (X ⧸ Φ) ∣ t := dvd_trans (Subgroup.card_quotient_dvd_card Φ) hdiv
  have hbound' : a * Nat.card (X ⧸ Φ) ≤ t * classNum (X ⧸ Φ) := by
    have hsec := classNum_quotient_bound Φ
    have hXpos : 0 < Nat.card X := Nat.card_pos
    apply Nat.le_of_mul_le_mul_right _ hXpos
    calc a * Nat.card (X ⧸ Φ) * Nat.card X
        = (a * Nat.card X) * Nat.card (X ⧸ Φ) := by ring
      _ ≤ (t * classNum X) * Nat.card (X ⧸ Φ) := Nat.mul_le_mul_right _ hbound
      _ = t * (classNum X * Nat.card (X ⧸ Φ)) := by ring
      _ ≤ t * (classNum (X ⧸ Φ) * Nat.card X) := Nat.mul_le_mul_left _ hsec
      _ = t * classNum (X ⧸ Φ) * Nat.card X := by ring
  exact ⟨p, hasArrow_of_noncentral_action_on_elemAbelian hp hq hp_ne_q A hA_exp P' hP'_pgroup
    hnoncent_A hdiv' hbound'⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem arrow_of_noncentral_abelian_normal_sylow {X : Type*} [Group X] [Finite X]
    {q a : ℕ} (hq : q.Prime) (Q : Sylow q X)
    [hQnorm : (Q : Subgroup X).Normal] [hQcomm : IsMulCommutative Q]
    (hnoncent : ¬ (Q : Subgroup X) ≤ Subgroup.center X)
    (ha : a ≤ classNum X) :
    ∃ p, HasArrow (Nat.card X) a p q :=
  arrow_of_noncentral_abelian_normal_sylow_of_bound hq Q hnoncent dvd_rfl (by
    rw [mul_comm (Nat.card X)]
    exact Nat.mul_le_mul_right (Nat.card X) ha)

end ArrowLemma


end Kourovka2052
end
