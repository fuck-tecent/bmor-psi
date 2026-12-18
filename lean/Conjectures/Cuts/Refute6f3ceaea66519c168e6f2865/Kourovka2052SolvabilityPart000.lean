import Conjectures.Cuts.Refute6f3ceaea66519c168e6f2865.Kourovka2052Spec
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.IsSubnormal
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Push
import Mathlib.Tactic.Group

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


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma subgroup_eq_of_le_of_card_eq {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hle : H ≤ K) (hcard : Nat.card H = Nat.card K) : H = K := by
  classical
  have := Fintype.ofFinite G
  apply SetLike.ext'
  rw [← Set.toFinset_inj]
  refine Finset.eq_of_subset_of_card_le (Set.toFinset_subset_toFinset.mpr hle) ?_
  simpa [Nat.card_eq_fintype_card] using hcard.ge

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma subgroup_card_lt_of_lt {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hlt : H < K) : Nat.card H < Nat.card K := by
  classical
  have := Fintype.ofFinite G
  have hss : (H : Set G).toFinset ⊂ (K : Set G).toFinset :=
    Set.toFinset_ssubset_toFinset.mpr hlt
  have hltc := Finset.card_lt_card hss
  simpa [Nat.card_eq_fintype_card] using hltc

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma prime_le_of_dvd_factorial {p : ℕ} (hp : p.Prime) : ∀ n, p ∣ n.factorial → p ≤ n
  | 0, h => absurd (Nat.dvd_one.mp h) hp.ne_one
  | n + 1, h => by
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact Nat.le_of_dvd (Nat.succ_pos n) h1
    · exact le_trans (prime_le_of_dvd_factorial hp n h2) (Nat.le_succ n)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma subgroup_eq_top_of_card_eq {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hcard : Nat.card H = Nat.card G) : H = ⊤ := by
  apply subgroup_eq_of_le_of_card_eq le_top
  rw [hcard]
  exact (Nat.card_congr Subgroup.topEquiv.toEquiv).symm

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma subgroup_normal_map_of_surjective {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (N : Subgroup G₁) [hN : N.Normal] (f : G₁ →* G₂) (hf : Function.Surjective f) :
    (N.map f).Normal := by
  constructor
  intro y hy g
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
  obtain ⟨u, rfl⟩ := hf g
  refine Subgroup.mem_map.mpr ⟨u * x * u⁻¹, hN.conj_mem x hx u, ?_⟩
  simp

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma isSimpleGroup_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (h1 : IsSimpleGroup G₁) : IsSimpleGroup G₂ := by
  have hnt1 : Nontrivial G₁ := h1.toNontrivial
  obtain ⟨a, b, hab⟩ := hnt1.exists_pair_ne
  have : Nontrivial G₂ := ⟨⟨e a, e b, fun h => hab (e.injective h)⟩⟩
  refine { eq_bot_or_eq_top_of_normal := fun H hH => ?_ }
  have hcomap : (H.comap e.toMonoidHom).Normal := hH.comap e.toMonoidHom
  rcases @IsSimpleGroup.eq_bot_or_eq_top_of_normal _ _ h1 _ hcomap with hbot | htop
  · left
    rw [eq_bot_iff]
    intro y hy
    have hx : e.symm y ∈ H.comap e.toMonoidHom := by
      change e (e.symm y) ∈ H; simpa using hy
    rw [hbot, Subgroup.mem_bot] at hx
    have : y = 1 := by rw [← e.apply_symm_apply y, hx, map_one]
    exact Subgroup.mem_bot.mpr this
  · right
    rw [eq_top_iff]
    intro y _
    have hx : e.symm y ∈ H.comap e.toMonoidHom := htop ▸ Subgroup.mem_top _
    change e (e.symm y) ∈ H at hx
    simpa using hx

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma isSubnormal_normal_of_index_prime {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hsn : H.IsSubnormal) (hp : H.index.Prime) : H.Normal := by
  have hne : H ≠ ⊤ := by
    intro htop
    rw [htop, Subgroup.index_top] at hp
    exact hp.ne_one rfl
  obtain ⟨K, hKnorm, hHK, hKlt⟩ := hsn.exists_normal_and_le_and_lt_top_of_ne hne
  have hKdvd : K.index ∣ H.index := Subgroup.index_dvd_of_le hHK
  have hKne1 : K.index ≠ 1 := fun h1 => hKlt.ne (Subgroup.index_eq_one.mp h1)
  have hKeq : K.index = H.index := (hp.eq_one_or_self_of_dvd K.index hKdvd).resolve_left hKne1
  have hcard_eq : Nat.card H = Nat.card K := by
    have h1 := H.card_mul_index
    have h2 := K.card_mul_index
    rw [hKeq] at h2
    exact Nat.eq_of_mul_eq_mul_right hp.pos (h1.trans h2.symm)
  rw [subgroup_eq_of_le_of_card_eq hHK hcard_eq]
  exact hKnorm

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem exists_subnormal_nonabelian_simple_section
    (G : Type) [Group G] [Finite G] (hns : ¬ Group.IsSolvable G) :
    ∃ (H : Subgroup G) (S : Type) (_ : Group S) (_ : Finite S) (f : H →* S),
      H.IsSubnormal ∧ Function.Surjective f ∧ IsSimpleGroup S ∧ (∃ a b : S, a * b ≠ b * a) := by
  suffices ∀ n (G : Type) [Group G] [Finite G], Nat.card G = n → ¬ Group.IsSolvable G →
      ∃ (H : Subgroup G) (S : Type) (_ : Group S) (_ : Finite S) (f : H →* S),
        H.IsSubnormal ∧ Function.Surjective f ∧ IsSimpleGroup S ∧ (∃ a b : S, a * b ≠ b * a) by
    exact this (Nat.card G) G rfl hns
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hcard hns
    have hnt : Nontrivial G := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact hns (Group.isSolvable_of_comm fun a b => Subsingleton.elim _ _)
    by_cases hsimp : IsSimpleGroup G
    · refine ⟨⊤, G, ‹_›, ‹_›, (⊤ : Subgroup G).subtype, Subgroup.IsSubnormal.top, ?_, hsimp, ?_⟩
      · intro g; exact ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩
      · by_contra hcomm
        push Not at hcomm
        exact hns (IsSimpleGroup.comm_iff_isSolvable.mp hcomm)
    · have hex : ∃ K : Subgroup G, K.Normal ∧ K ≠ ⊥ ∧ K ≠ ⊤ := by
        by_contra hall
        push Not at hall
        apply hsimp
        exact { eq_bot_or_eq_top_of_normal := fun K hK => by
                  by_cases hbot : K = ⊥
                  · exact Or.inl hbot
                  · exact Or.inr (hall K hK hbot) }
      obtain ⟨K, hKnorm, hKbot, hKtop⟩ := hex
      have : K.Normal := hKnorm
      have hK_lt : Nat.card K < n := by
        rw [← hcard]
        have h1 : Nat.card K * K.index = Nat.card G := K.card_mul_index
        have h2 : 1 < K.index := by
          have hpos : 0 < K.index := Subgroup.index_pos
          have hne1 : K.index ≠ 1 := fun h => hKtop (Subgroup.index_eq_one.mp h)
          omega
        have hKpos : 0 < Nat.card K := Nat.card_pos
        nlinarith
      have hQ_lt : Nat.card (G ⧸ K) < n := by
        rw [← hcard]
        have h1 : Nat.card K * Nat.card (G ⧸ K) = Nat.card G := by
          rw [← Subgroup.index_eq_card]; exact K.card_mul_index
        have hKgt1 : 1 < Nat.card K := by
          have hpos : 0 < Nat.card K := Nat.card_pos
          have hne1 : Nat.card K ≠ 1 := fun h => hKbot (Subgroup.card_eq_one.mp h)
          omega
        have hQpos : 0 < Nat.card (G ⧸ K) := Nat.card_pos
        nlinarith
      by_cases hKsolv : Group.IsSolvable K
      · have hQns : ¬ Group.IsSolvable (G ⧸ K) := fun _ =>
          hns (Group.isSolvable_of_subgroup_quotient K)
        obtain ⟨H', S, hSG, hSfin, f', hH'sn, hf'surj, hSsimp, hSnonab⟩ :=
          ih (Nat.card (G ⧸ K)) hQ_lt (G ⧸ K) rfl hQns
        set H : Subgroup G := H'.comap (QuotientGroup.mk' K)
        let proj : H →* H' :=
          { toFun := fun x => ⟨QuotientGroup.mk' K x.1, x.2⟩
            map_one' := by ext; simp
            map_mul' := fun x y => by ext; simp }
        have hproj_surj : Function.Surjective proj := by
          intro y
          obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective K y.1
          refine ⟨⟨g, ?_⟩, ?_⟩
          · change QuotientGroup.mk' K g ∈ H'
            rw [hg]; exact y.2
          · ext; exact hg
        refine ⟨H, S, hSG, hSfin, f'.comp proj, hH'sn.comap _, hf'surj.comp hproj_surj,
          hSsimp, hSnonab⟩
      · obtain ⟨H', S, hSG, hSfin, f', hH'sn, hf'surj, hSsimp, hSnonab⟩ :=
          ih (Nat.card K) hK_lt K rfl hKsolv
        set H : Subgroup G := H'.map K.subtype
        let e := (Subgroup.equivMapOfInjective H' K.subtype K.subtype_injective).symm
        refine ⟨H, S, hSG, hSfin, f'.comp e.toMonoidHom,
          hH'sn.trans' hKnorm.isSubnormal, hf'surj.comp e.surjective, hSsimp, hSnonab⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma solv_classNum_le_card (G : Type*) [Group G] [Finite G] : classNum G ≤ Nat.card G :=
  Nat.card_le_card_of_surjective ConjClasses.mk ConjClasses.mk_surjective

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma not_central_complement
    (G : Type) [Group G] [Finite G]
    (hCop : Nat.Coprime (Nat.card G) (classNum G))
    (hCentralFactor : ∀ (X : Type) [Group X] [Finite X] (Z₀ : Subgroup X),
      Z₀ ≤ Subgroup.center X → Z₀ ⊓ commutator X = ⊥ → Nat.card Z₀ ∣ classNum X)
    (Z₀ K : Subgroup G) (hZ₀ : Z₀ ≤ Subgroup.center G) (hcomp : Z₀.IsComplement' K)
    (hnt : 1 < Nat.card Z₀) : False := by
  have hKnorm : K.Normal := by
    constructor
    intro k hk g
    obtain ⟨⟨⟨z, hz⟩, ⟨x, hx⟩⟩, hzx⟩ := hcomp.2 g
    have hz_comm : ∀ y : G, y * z = z * y := Subgroup.mem_center_iff.mp (hZ₀ hz)
    have hg : g = z * x := hzx.symm
    rw [hg]
    have h1 : z * x * k * (z * x)⁻¹ = x * k * x⁻¹ := by
      have hz_inv : z * (x * k * x⁻¹) = (x * k * x⁻¹) * z := (hz_comm _).symm
      calc z * x * k * (z * x)⁻¹
          = z * (x * k * x⁻¹) * z⁻¹ := by group
        _ = (x * k * x⁻¹) * z * z⁻¹ := by rw [hz_inv]
        _ = x * k * x⁻¹ := by group
    rw [h1]
    exact K.mul_mem (K.mul_mem hx hk) (K.inv_mem hx)
  have : K.Normal := hKnorm
  have hQcomm : ∀ a b : G ⧸ K, a * b = b * a := by
    intro a b
    obtain ⟨g1, rfl⟩ := QuotientGroup.mk'_surjective K a
    obtain ⟨g2, rfl⟩ := QuotientGroup.mk'_surjective K b
    obtain ⟨⟨⟨z1, hz1⟩, ⟨x1, hx1⟩⟩, hzx1⟩ := hcomp.2 g1
    obtain ⟨⟨⟨z2, hz2⟩, ⟨x2, hx2⟩⟩, hzx2⟩ := hcomp.2 g2
    rw [← hzx1, ← hzx2]
    have hx1_1 : QuotientGroup.mk' K x1 = 1 := (QuotientGroup.eq_one_iff x1).mpr hx1
    have hx2_1 : QuotientGroup.mk' K x2 = 1 := (QuotientGroup.eq_one_iff x2).mpr hx2
    simp only [map_mul, hx1_1, hx2_1, mul_one]
    rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.mp (hZ₀ hz1) z2).symm]
  have hcomm_le : commutator G ≤ K := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    change a * b * a⁻¹ * b⁻¹ ∈ K
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' K (a * b * a⁻¹ * b⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [hQcomm (QuotientGroup.mk' K a) (QuotientGroup.mk' K b)]
    group
  have hinf : Z₀ ⊓ commutator G = ⊥ :=
    le_antisymm (le_trans (inf_le_inf_left Z₀ hcomm_le) (disjoint_iff.mp hcomp.disjoint).le) bot_le
  have hdvd_k : Nat.card Z₀ ∣ classNum G := hCentralFactor G Z₀ hZ₀ hinf
  have hdvd_n : Nat.card Z₀ ∣ Nat.card G := Subgroup.card_subgroup_dvd_card Z₀
  have hdvd_1 : Nat.card Z₀ ∣ 1 := hCop.gcd_eq_one ▸ Nat.dvd_gcd hdvd_n hdvd_k
  have := Nat.le_of_dvd zero_lt_one hdvd_1
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma card_conjClass_mul_card_centralizer {G : Type*} [Group G] [Finite G] (x : G) :
    Nat.card (ConjClasses.mk x).carrier * Nat.card (Subgroup.centralizer ({x} : Set G)) =
      Nat.card G := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite (ConjAct G)
  have horb : Nat.card (MulAction.orbit (ConjAct G) x) = Nat.card (ConjClasses.mk x).carrier := by
    rw [ConjAct.orbit_eq_carrier_conjClasses]
  have hstab : Nat.card (MulAction.stabilizer (ConjAct G) x) =
      Nat.card (Subgroup.centralizer ({x} : Set G)) := by
    let e : ↥(Subgroup.centralizer ({x} : Set G)) ≃ ↥(MulAction.stabilizer (ConjAct G) x) :=
      { toFun := fun g => ⟨ConjAct.toConjAct g.1, by
          show g.1 * x * g.1⁻¹ = x
          have h1 : x * g.1 = g.1 * x := Subgroup.mem_centralizer_iff.mp g.2 x rfl
          rw [← h1]; group⟩
        invFun := fun g => ⟨ConjAct.ofConjAct g.1, by
          rw [Subgroup.mem_centralizer_iff]
          intro y hy
          rw [Set.mem_singleton_iff.mp hy]
          have h1 : ConjAct.ofConjAct g.1 * x * (ConjAct.ofConjAct g.1)⁻¹ = x := g.2
          calc x * ConjAct.ofConjAct g.1 =
              ConjAct.ofConjAct g.1 * x * (ConjAct.ofConjAct g.1)⁻¹ * ConjAct.ofConjAct g.1 := by rw [h1]
            _ = ConjAct.ofConjAct g.1 * x := by group⟩
        left_inv := fun g => by ext; rfl
        right_inv := fun g => by ext; rfl }
    exact (Nat.card_congr e).symm
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) x
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    horb, hstab] at h
  have hG : Nat.card (ConjAct G) = Nat.card G := Nat.card_congr ConjAct.ofConjAct.toEquiv
  rwa [hG] at h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma card_conjClass_dvd_card {G : Type*} [Group G] [Finite G] (x : G) :
    Nat.card (ConjClasses.mk x).carrier ∣ Nat.card G :=
  ⟨Nat.card (Subgroup.centralizer ({x} : Set G)), (card_conjClass_mul_card_centralizer x).symm⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma card_dvd_of_free_action {A X : Type*} [Group A] [Finite A] [Finite X] [MulAction A X]
    (hfree : ∀ (x : X) (a : A), a • x = x → a = 1) :
    Nat.card A ∣ Nat.card X := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have heach : ∀ ω : MulAction.orbitRel.Quotient A X,
      Fintype.card (MulAction.orbit A ω.out) = Fintype.card A := by
    intro ω
    have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group A ω.out
    have hstab : Fintype.card (MulAction.stabilizer A ω.out) = 1 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun a b => Subtype.ext ((hfree ω.out a.1 a.2).trans (hfree ω.out b.1 b.2).symm)⟩,
        ⟨1⟩⟩
    rw [hstab, mul_one] at h
    exact h
  have hcard : Fintype.card X = ∑ ω : MulAction.orbitRel.Quotient A X, Fintype.card (MulAction.orbit A ω.out) := by
    let : Setoid X := MulAction.orbitRel A X
    have e : X ≃ Σ ω : MulAction.orbitRel.Quotient A X, { x : X // Quotient.mk' x = ω } :=
      (Equiv.sigmaFiberEquiv (Quotient.mk' (s := MulAction.orbitRel A X))).symm
    rw [Fintype.card_congr e, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun ω _ => ?_
    refine Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ => ⟨x, by
          have : Quotient.mk' x = Quotient.mk' ω.out := hx.trans (Quotient.out_eq ω).symm
          exact Quotient.exact' this⟩
        invFun := fun ⟨x, hx⟩ => ⟨x, (Quotient.sound' hx).trans (Quotient.out_eq ω)⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [hcard]
  simp_rw [heach, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact dvd_mul_left _ _

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma card_mulAut_dvd_of_card_eq_prime_sq {P : Type*} [Group P] [Finite P] {p : ℕ}
    (hp : p.Prime) (hP : Nat.card P = p ^ 2) :
    Nat.card (MulAut P) ∣ p * (p - 1) * (p ^ 2 - 1) := by
  by_cases hcyc : IsCyclic P
  · rw [hcyc.card_mulAut, hP, Nat.totient_prime_pow hp (by norm_num : 0 < 2)]
    simp only [Nat.reduceSub, pow_one]
    exact dvd_mul_right _ _
  · have hord : ∀ x : P, x ≠ 1 → orderOf x = p := by
      intro x hx
      have hdvd : orderOf x ∣ p ^ 2 := hP ▸ orderOf_dvd_natCard x
      obtain ⟨k, hk, hkeq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      have hk012 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk012 with rfl | rfl | rfl
      · rw [pow_zero] at hkeq
        exact absurd (orderOf_eq_one_iff.mp hkeq) hx
      · simpa using hkeq
      · exfalso
        apply hcyc
        have htop : Subgroup.zpowers x = ⊤ :=
          subgroup_eq_top_of_card_eq (by rw [Nat.card_zpowers, hkeq, hP])
        exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, htop⟩
    let X := { ab : P × P // ab.1 ≠ 1 ∧ ab.2 ∉ Subgroup.zpowers ab.1 }
    let : MulAction (MulAut P) X :=
      { smul := fun φ x =>
          ⟨(φ x.1.1, φ x.1.2),
            ⟨fun h => x.2.1 (φ.injective (h.trans (map_one φ).symm)),
             fun h => x.2.2 (by
               obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
               rw [Subgroup.mem_zpowers_iff]
               refine ⟨k, φ.injective ?_⟩
               rw [map_zpow, hk])⟩⟩
        one_smul := fun x => by ext <;> rfl
        mul_smul := fun φ ψ x => by ext <;> rfl }
    have hfree : ∀ (x : X) (φ : MulAut P), φ • x = x → φ = 1 := by
      intro ⟨⟨a, b⟩, ha, hb⟩ φ hfix
      have hfa : φ a = a := congrArg (fun y : X => y.1.1) hfix
      have hfb : φ b = b := congrArg (fun y : X => y.1.2) hfix
      let K : Subgroup P := φ.toMonoidHom.eqLocus (MonoidHom.id P)
      have haK : a ∈ K := hfa
      have hbK : b ∈ K := hfb
      have hzp_le : Subgroup.zpowers a ≤ K := Subgroup.zpowers_le.mpr haK
      have hzp_lt : Subgroup.zpowers a < K := lt_of_le_of_ne hzp_le fun heq => hb (heq ▸ hbK)
      have hzp_card : Nat.card (Subgroup.zpowers a) = p := by
        rw [Nat.card_zpowers, hord a ha]
      have hK_dvd : Nat.card K ∣ p ^ 2 := hP ▸ Subgroup.card_subgroup_dvd_card K
      have hK_gt : p < Nat.card K := by
        rw [← hzp_card]
        exact subgroup_card_lt_of_lt hzp_lt
      obtain ⟨k, hk, hkeq⟩ := (Nat.dvd_prime_pow hp).mp hK_dvd
      have hK_card : Nat.card K = p ^ 2 := by
        have hk012 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hk012 with rfl | rfl | rfl
        · rw [pow_zero] at hkeq; have := hp.two_le; omega
        · rw [pow_one] at hkeq; omega
        · exact hkeq
      have hK_top : K = ⊤ := subgroup_eq_top_of_card_eq (hK_card.trans hP.symm)
      ext g
      have hg : g ∈ K := hK_top ▸ Subgroup.mem_top g
      exact hg
    have hdvd_X : Nat.card (MulAut P) ∣ Nat.card X := card_dvd_of_free_action hfree
    have hcard_X : Nat.card X = p * (p - 1) * (p ^ 2 - 1) := by
      classical
      have := Fintype.ofFinite P
      have hPf : Fintype.card P = p ^ 2 := by rw [← Nat.card_eq_fintype_card, hP]
      let e : X ≃ Σ a : { x : P // x ≠ 1 }, { y : P // y ∉ Subgroup.zpowers a.1 } :=
        { toFun := fun ⟨⟨a, b⟩, ha, hb⟩ => ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
          invFun := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => ⟨⟨a, b⟩, ha, hb⟩
          left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
      have hfiber : ∀ a : { x : P // x ≠ 1 },
          Fintype.card { y : P // y ∉ Subgroup.zpowers a.1 } = p ^ 2 - p := by
        intro a
        have h1 : Fintype.card { y : P // y ∉ Subgroup.zpowers a.1 } +
            Fintype.card { y : P // y ∈ Subgroup.zpowers a.1 } = Fintype.card P := by
          rw [Fintype.card_subtype_compl, Nat.sub_add_cancel (Fintype.card_subtype_le _)]
        have h2 : Fintype.card { y : P // y ∈ Subgroup.zpowers a.1 } = p := by
          change Fintype.card (Subgroup.zpowers a.1) = p
          rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hord a.1 a.2]
        omega
      simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have hbase : Fintype.card { x : P // x ≠ 1 } = p ^ 2 - 1 := by
        rw [Fintype.card_subtype_compl, hPf, Fintype.card_unique]
      rw [hbase]
      have hp1 : 1 ≤ p := hp.one_le
      have hp2 : p ≤ p ^ 2 := by nlinarith
      zify [hp1, hp2, show 1 ≤ p ^ 2 by nlinarith]
      ring
    rwa [hcard_X] at hdvd_X

section SimpleGroupRestrictions

variable {S : Type} [Group S] [Finite S] [IsSimpleGroup S]

omit [Finite S] in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma simple_nonabelian_center_eq_bot (hnonab : ∃ a b : S, a * b ≠ b * a) :
    Subgroup.center S = ⊥ := by
  have hnorm : (Subgroup.center S).Normal := inferInstance
  rcases hnorm.eq_bot_or_eq_top with h | h
  · exact h
  · exfalso
    obtain ⟨a, b, hab⟩ := hnonab
    have ha : a ∈ Subgroup.center S := h ▸ Subgroup.mem_top a
    exact hab (Subgroup.mem_center_iff.mp ha b).symm

omit [IsSimpleGroup S] in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma simple_nonabelian_card_conjClass_ge_15
    (hodd : Odd (Nat.card S))
    (hBurnside : ∀ (x : S), x ≠ 1 → ∀ p i, p.Prime → Nat.card (ConjClasses.mk x).carrier ≠ p ^ i)
    {x : S} (hx : x ≠ 1) :
    15 ≤ Nat.card (ConjClasses.mk x).carrier := by
  set s := Nat.card (ConjClasses.mk x).carrier
  have hs_dvd : s ∣ Nat.card S := card_conjClass_dvd_card x
  have hs_odd : Odd s := hodd.of_dvd_nat hs_dvd
  by_contra hlt
  push Not at hlt
  have h1 : s ≠ 1 := by simpa [s] using hBurnside x hx 2 0 Nat.prime_two
  have h3 : s ≠ 3 := by simpa [s] using hBurnside x hx 3 1 Nat.prime_three
  have h5 : s ≠ 5 := by simpa [s] using hBurnside x hx 5 1 (by norm_num)
  have h7 : s ≠ 7 := by simpa [s] using hBurnside x hx 7 1 (by norm_num)
  have h9 : s ≠ 9 := by simpa [s] using hBurnside x hx 3 2 Nat.prime_three
  have h11 : s ≠ 11 := by simpa [s] using hBurnside x hx 11 1 (by norm_num)
  have h13 : s ≠ 13 := by simpa [s] using hBurnside x hx 13 1 (by norm_num)
  obtain ⟨k, hk⟩ := hs_odd
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma simple_nonabelian_card_conjClass_ge_prime
    (hnonab : ∃ a b : S, a * b ≠ b * a)
    {x : S} (hx : x ≠ 1) {q : ℕ} (hq : q.Prime) (hq_dvd : q ∣ Nat.card S) :
    q ≤ Nat.card (ConjClasses.mk x).carrier := by
  let C := (ConjClasses.mk x).carrier
  let act : S →* Equiv.Perm C :=
    { toFun := fun g =>
        { toFun := fun y => ⟨g * y.1 * g⁻¹, by
            have h1 : ConjClasses.mk y.1 = ConjClasses.mk x :=
              ConjClasses.mem_carrier_iff_mk_eq.mp y.2
            rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
            rw [ConjClasses.mk_eq_mk_iff_isConj] at h1
            exact (isConj_iff.mpr ⟨g, rfl⟩).symm.trans h1⟩
          invFun := fun y => ⟨g⁻¹ * y.1 * g, by
            have h1 : ConjClasses.mk y.1 = ConjClasses.mk x :=
              ConjClasses.mem_carrier_iff_mk_eq.mp y.2
            rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
            rw [ConjClasses.mk_eq_mk_iff_isConj] at h1
            exact (isConj_iff.mpr ⟨g⁻¹, by simp⟩).symm.trans h1⟩
          left_inv := fun y => by ext; group
          right_inv := fun y => by ext; group }
      map_one' := by ext y; simp
      map_mul' := fun g1 g2 => by ext y; simp [mul_assoc] }
  have hker_ne_top : act.ker ≠ ⊤ := by
    intro htop
    have hx_mem : x ∈ C := ConjClasses.mem_carrier_mk
    have hx_center : x ∈ Subgroup.center S := by
      rw [Subgroup.mem_center_iff]
      intro g
      have hg : g ∈ act.ker := htop ▸ Subgroup.mem_top g
      have h1 : act g ⟨x, hx_mem⟩ = ⟨x, hx_mem⟩ := by rw [MonoidHom.mem_ker.mp hg]; rfl
      have h2 : g * x * g⁻¹ = x := congrArg Subtype.val h1
      calc g * x = g * x * g⁻¹ * g := by group
        _ = x * g := by rw [h2]
    rw [simple_nonabelian_center_eq_bot hnonab, Subgroup.mem_bot] at hx_center
    exact hx hx_center
  have hker_bot : act.ker = ⊥ :=
    act.normal_ker.eq_bot_or_eq_top.resolve_right hker_ne_top
  have hinj : Function.Injective act := (MonoidHom.ker_eq_bot_iff act).mp hker_bot
  have hdvd_perm : Nat.card S ∣ Nat.card (Equiv.Perm C) := Subgroup.card_dvd_of_injective act hinj
  have hcard_perm : Nat.card (Equiv.Perm C) = (Nat.card C).factorial := by
    classical
    have := Fintype.ofFinite C
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm]
  rw [hcard_perm] at hdvd_perm
  exact prime_le_of_dvd_factorial hq _ (dvd_trans hq_dvd hdvd_perm)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma simple_nonabelian_three_primeFactors
    (hnonab : ∃ a b : S, a * b ≠ b * a)
    (hBurnside : ∀ (x : S), x ≠ 1 → ∀ p i, p.Prime → Nat.card (ConjClasses.mk x).carrier ≠ p ^ i) :
    3 ≤ (Nat.card S).primeFactors.card := by
  have hcenter : Subgroup.center S = ⊥ := simple_nonabelian_center_eq_bot hnonab
  have hcard_gt1 : 1 < Nat.card S := by
    obtain ⟨a, b, hab⟩ := hnonab
    have : Nontrivial S := ⟨⟨a, b, fun h => hab (by rw [h])⟩⟩
    exact Finite.one_lt_card
  by_contra hlt
  push Not at hlt
  have hpf_pos : 0 < (Nat.card S).primeFactors.card := by
    rw [Finset.card_pos, Nat.nonempty_primeFactors]
    exact hcard_gt1
  have hcase : (Nat.card S).primeFactors.card = 1 ∨ (Nat.card S).primeFactors.card = 2 := by omega
  rcases hcase with h1 | h2
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
    have hp_mem : p ∈ (Nat.card S).primeFactors := hp_eq ▸ Finset.mem_singleton_self p
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have : Fact p.Prime := ⟨hp⟩
    have hPgrp : IsPGroup p S := by
      rw [IsPGroup.iff_card]
      refine ⟨(Nat.card S).factorization p, ?_⟩
      have hprod := Nat.prod_factorization_pow_eq_self (Nat.card_pos (α := S)).ne'
      rw [Finsupp.prod, Nat.support_factorization, hp_eq, Finset.prod_singleton] at hprod
      exact hprod.symm
    have : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp hcard_gt1
    have hnt_c := hPgrp.center_nontrivial
    rw [hcenter] at hnt_c
    exact not_nontrivial (⊥ : Subgroup S) hnt_c
  · obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp h2
    have hp_mem : p ∈ (Nat.card S).primeFactors := hpq_eq ▸ by simp
    have hq_mem : q ∈ (Nat.card S).primeFactors := hpq_eq ▸ by simp
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p S))
    have hPcard : Nat.card P = p ^ (Nat.card S).factorization p := P.card_eq_multiplicity
    have hPpos : 0 < (Nat.card S).factorization p :=
      hp.factorization_pos_of_dvd (Nat.card_pos (α := S)).ne' (Nat.dvd_of_mem_primeFactors hp_mem)
    have hPgt1 : 1 < Nat.card P := by
      rw [hPcard]
      exact one_lt_pow₀ hp.one_lt hPpos.ne'
    have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp hPgt1
    have hP_pgrp : IsPGroup p P := P.isPGroup
    have : Nontrivial (Subgroup.center P) := hP_pgrp.center_nontrivial
    obtain ⟨⟨z, hz⟩, hz_ne1⟩ := exists_ne (1 : Subgroup.center P)
    have hz_ne1_S : (z : S) ≠ 1 := fun h => hz_ne1 (Subtype.ext (Subtype.ext h))
    have hP_le_cent : (P : Subgroup S) ≤ Subgroup.centralizer ({(z : S)} : Set S) := by
      intro g hg
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      simp only [Set.mem_singleton_iff] at hy
      subst hy
      have hcomm := Subgroup.mem_center_iff.mp hz ⟨g, hg⟩
      exact (congrArg Subtype.val hcomm).symm
    have hP_dvd_cent : Nat.card P ∣ Nat.card (Subgroup.centralizer ({(z : S)} : Set S)) :=
      Subgroup.card_dvd_of_le hP_le_cent
    have hmul := card_conjClass_mul_card_centralizer (z : S)
    set ap := (Nat.card S).factorization p
    set aq := (Nat.card S).factorization q
    have hcard_eq : Nat.card S = p ^ ap * q ^ aq := by
      have hprod := Nat.prod_factorization_pow_eq_self (Nat.card_pos (α := S)).ne'
      rw [Finsupp.prod, Nat.support_factorization, hpq_eq, Finset.prod_pair hpq] at hprod
      exact hprod.symm
    obtain ⟨t, ht⟩ := hP_dvd_cent
    rw [ht, hPcard, ← mul_assoc, mul_comm (Nat.card (ConjClasses.mk (z : S)).carrier), mul_assoc,
      hcard_eq] at hmul
    have hdvd_qpow : Nat.card (ConjClasses.mk (z : S)).carrier ∣ q ^ aq :=
      ⟨t, (mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) hmul).symm⟩
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hq).mp hdvd_qpow
    exact hBurnside (z : S) hz_ne1_S q i hq hi

omit [IsSimpleGroup S] in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma simple_nonabelian_classNum_bound {c : ℕ}
    (hc : ∀ x : S, x ≠ 1 → c ≤ Nat.card (ConjClasses.mk x).carrier) :
    c * classNum S ≤ Nat.card S + c - 1 := by
  classical
  have := Fintype.ofFinite S
  have hsum := sum_conjClasses_card_eq_card S
  have h1_card : (ConjClasses.mk (1 : S)).carrier.toFinset.card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨1, ?_⟩
    ext y
    simp [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
  have hsplit : (ConjClasses.mk (1 : S)).carrier.toFinset.card +
      ∑ C ∈ Finset.univ.erase (ConjClasses.mk (1 : S)), C.carrier.toFinset.card =
      Fintype.card S := by
    rw [Finset.add_sum_erase Finset.univ (fun C : ConjClasses S => C.carrier.toFinset.card)
      (Finset.mem_univ _)]
    exact hsum
  rw [h1_card] at hsplit
  have hge : ∑ C ∈ Finset.univ.erase (ConjClasses.mk (1 : S)), c ≤
      ∑ C ∈ Finset.univ.erase (ConjClasses.mk (1 : S)), C.carrier.toFinset.card := by
    apply Finset.sum_le_sum
    intro C hC
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective C
    have hx : x ≠ 1 := fun h => (Finset.ne_of_mem_erase hC) (by rw [h])
    have := hc x hx
    simpa [Nat.card_eq_fintype_card] using this
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    smul_eq_mul] at hge
  have hk_pos : 1 ≤ Fintype.card (ConjClasses S) := Fintype.card_pos
  have hk_eq : classNum S = Fintype.card (ConjClasses S) := Nat.card_eq_fintype_card
  have hS_eq : Nat.card S = Fintype.card S := Nat.card_eq_fintype_card
  rw [hk_eq, hS_eq]
  have hmul_sub : (Fintype.card (ConjClasses S) - 1) * c + c = Fintype.card (ConjClasses S) * c := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk_pos]
  rw [mul_comm c]
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma simple_nonabelian_sylow_cond
    (hnonab : ∃ a b : S, a * b ≠ b * a)
    {p q : ℕ} (hp : p.Prime) (_hp_dvd : p ∣ Nat.card S)
    (ha12 : (Nat.card S).factorization p = 1 ∨ (Nat.card S).factorization p = 2)
    (hq : q.Prime) (hq_dvd : q ∣ Nat.card S) :
    let a := (Nat.card S).factorization p
    ∃ d, d ∣ Nat.card S / p ^ a ∧ d % p = 1 ∧ q ≤ d ∧
      1 < Nat.gcd (Nat.card S / (p ^ a * d))
        (if a = 1 then p - 1 else (p - 1) * (p ^ 2 - 1)) := by
  intro a
  have ha_def : a = (Nat.card S).factorization p := rfl
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p S))
  have hPcard : Nat.card P = p ^ a := P.card_eq_multiplicity
  have hPcomm : IsMulCommutative P := by
    rcases ha12 with h1 | h2
    · have hcard_p : Nat.card P = p := by rw [hPcard, ha_def, h1, pow_one]
      have : IsCyclic P := isCyclic_of_prime_card hcard_p
      infer_instance
    · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) (by rw [hPcard, ha_def, h2])
  
  have hN_not_le_C : ¬ (Subgroup.normalizer (P : Set S) ≤ Subgroup.centralizer (P : Set S)) := by
    intro hle
    have hcomp : (MonoidHom.transferSylow P hle).ker.IsComplement' P :=
      MonoidHom.ker_transferSylow_isComplement' P hle
    rcases (MonoidHom.transferSylow P hle).normal_ker.eq_bot_or_eq_top with hbot | htop
    · rw [hbot, Subgroup.isComplement'_bot_left] at hcomp
      have hScomm : ∀ x y : S, x * y = y * x := by
        intro x y
        have hx : x ∈ (P : Subgroup S) := hcomp ▸ Subgroup.mem_top x
        have hy : y ∈ (P : Subgroup S) := hcomp ▸ Subgroup.mem_top y
        exact congrArg Subtype.val (hPcomm.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
      obtain ⟨x, y, hxy⟩ := hnonab
      exact hxy (hScomm x y)
    · rw [htop, Subgroup.isComplement'_top_left] at hcomp
      have h1 : Nat.card P = 1 := Subgroup.card_eq_one.mpr hcomp
      rw [hPcard] at h1
      have ha_pos : 0 < a := by rw [ha_def]; omega
      have : 1 < p ^ a := one_lt_pow₀ hp.one_lt ha_pos.ne'
      omega
  set N := Subgroup.normalizer (P : Set S)
  set d := N.index
  have hd_eq : d = Nat.card (Sylow p S) := P.card_eq_index_normalizer.symm
  have hd_dvd : d ∣ Nat.card S / p ^ a := by
    have h1 := P.card_dvd_index
    rw [← hd_eq] at h1
    have h2 : P.index = Nat.card S / p ^ a := by
      have hmul := (P : Subgroup S).card_mul_index
      rw [hPcard] at hmul
      exact Nat.eq_div_of_mul_eq_right (pow_ne_zero _ hp.ne_zero) hmul
    rwa [← h2]
  have hd_mod : d % p = 1 := by
    rw [hd_eq]
    have hmod := card_sylow_modEq_one p S
    rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at hmod
    exact hmod
  
  have hq_le_d : q ≤ d := by
    let act : S →* Equiv.Perm (Sylow p S) := MulAction.toPermHom S (Sylow p S)
    have hker_ne_top : act.ker ≠ ⊤ := by
      intro htop
      have hNtop : N = ⊤ := by
        rw [eq_top_iff]
        intro g _
        have hg : g ∈ act.ker := htop ▸ Subgroup.mem_top g
        have hfix : g • P = P := Equiv.Perm.ext_iff.mp (MonoidHom.mem_ker.mp hg) P
        exact Sylow.smul_eq_iff_mem_normalizer.mp hfix
      have hPnorm : (P : Subgroup S).Normal := Subgroup.normalizer_eq_top_iff.mp hNtop
      rcases hPnorm.eq_bot_or_eq_top with hbot | htopP
      · have h1 : Nat.card P = 1 := Subgroup.card_eq_one.mpr hbot
        rw [hPcard] at h1
        have : 1 < p ^ a := one_lt_pow₀ hp.one_lt (by rw [ha_def]; omega)
        omega
      · obtain ⟨x, y, hxy⟩ := hnonab
        have hx : x ∈ (P : Subgroup S) := htopP ▸ Subgroup.mem_top x
        have hy : y ∈ (P : Subgroup S) := htopP ▸ Subgroup.mem_top y
        exact hxy (congrArg Subtype.val (hPcomm.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩))
    have hinj : Function.Injective act :=
      (MonoidHom.ker_eq_bot_iff act).mp (act.normal_ker.eq_bot_or_eq_top.resolve_right hker_ne_top)
    have hdvd_perm : Nat.card S ∣ Nat.card (Equiv.Perm (Sylow p S)) :=
      Subgroup.card_dvd_of_injective act hinj
    have hcard_perm : Nat.card (Equiv.Perm (Sylow p S)) = d.factorial := by
      classical
      have := Fintype.ofFinite (Sylow p S)
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, ← hd_eq]
    rw [hcard_perm] at hdvd_perm
    exact prime_le_of_dvd_factorial hq _ (dvd_trans hq_dvd hdvd_perm)
  set C_N : Subgroup N := P.normalizerMonoidHom.ker
  set m := C_N.index
  have hm_eq_card : m = Nat.card (N ⧸ C_N) := Subgroup.index_eq_card C_N
  have hm_gt_1 : 1 < m := by
    have hpos : 0 < m := Subgroup.index_pos
    have hne1 : m ≠ 1 := by
      intro h1
      have htop : C_N = ⊤ := Subgroup.index_eq_one.mp h1
      apply hN_not_le_C
      intro g hg
      have hmem : (⟨g, hg⟩ : N) ∈ C_N := htop ▸ Subgroup.mem_top _
      dsimp only [C_N] at hmem
      rw [Subgroup.normalizerMonoidHom_ker, Subgroup.mem_subgroupOf] at hmem
      exact hmem
    omega
  have hm_dvd_quot : m ∣ Nat.card S / (p ^ a * d) := by
    have hP_le_C : (P : Subgroup S).subgroupOf N ≤ C_N := by
      intro g hg
      dsimp only [C_N]
      rw [Subgroup.normalizerMonoidHom_ker, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff]
      intro x hx
      exact congrArg Subtype.val (hPcomm.is_comm.comm ⟨x, hx⟩ ⟨g.1, hg⟩)
    have hP_dvd_CN : p ^ a ∣ Nat.card C_N := by
      have hsub := Subgroup.card_dvd_of_le hP_le_C
      have hcard_sub : Nat.card ((P : Subgroup S).subgroupOf N) = p ^ a := by
        rw [← hPcard]
        exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer).toEquiv
      rwa [hcard_sub] at hsub
    obtain ⟨t, ht⟩ := hP_dvd_CN
    have hmul_N : Nat.card C_N * m = Nat.card N := C_N.card_mul_index
    have hmul_S : Nat.card N * d = Nat.card S := N.card_mul_index
    have hfull : p ^ a * d * (m * t) = Nat.card S := by
      calc p ^ a * d * (m * t) = p ^ a * t * m * d := by ring
        _ = Nat.card C_N * m * d := by rw [← ht]
        _ = Nat.card N * d := by rw [hmul_N]
        _ = Nat.card S := hmul_S
    have hdiv : Nat.card S / (p ^ a * d) = m * t := by
      rw [← hfull, Nat.mul_div_cancel_left _ (Nat.mul_pos (pow_pos hp.pos _) Subgroup.index_pos)]
    rw [hdiv]
    exact dvd_mul_right m t
  have hm_cop_p : Nat.Coprime m p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hp_m
    have hp_q : p ∣ Nat.card S / (p ^ a * d) := dvd_trans hp_m hm_dvd_quot
    have hq_dvd_ord : Nat.card S / (p ^ a * d) ∣ Nat.card S / p ^ a := by
      rw [← Nat.div_div_eq_div_mul]
      exact Nat.div_dvd_of_dvd hd_dvd
    have hp_ord : p ∣ Nat.card S / p ^ a := dvd_trans hp_q hq_dvd_ord
    exact Nat.not_dvd_ordCompl hp (Nat.card_pos (α := S)).ne' hp_ord
  have hm_dvd_aut : m ∣ Nat.card (MulAut P) := by
    rw [hm_eq_card]
    exact Subgroup.card_dvd_of_injective _ (QuotientGroup.kerLift_injective P.normalizerMonoidHom)
  have hm_dvd_rhs : m ∣ (if a = 1 then p - 1 else (p - 1) * (p ^ 2 - 1)) := by
    rcases ha12 with h1 | h2
    · have ha1 : a = 1 := ha_def.trans h1
      rw [ite_eq_left_iff.mpr (fun h => absurd ha1 h)]
      have hcard_p : Nat.card P = p := by rw [hPcard, ha1, pow_one]
      have : IsCyclic P := isCyclic_of_prime_card hcard_p
      rw [IsCyclic.card_mulAut, hcard_p, Nat.totient_prime hp] at hm_dvd_aut
      exact hm_dvd_aut
    · have ha2 : a = 2 := ha_def.trans h2
      rw [ite_eq_right_iff.mpr (fun h => by omega)]
      have hcard_sq : Nat.card P = p ^ 2 := by rw [hPcard, ha2]
      have hdvd_full : m ∣ p * ((p - 1) * (p ^ 2 - 1)) := by
        have := dvd_trans hm_dvd_aut (card_mulAut_dvd_of_card_eq_prime_sq hp hcard_sq)
        rwa [mul_assoc] at this
      exact hm_cop_p.dvd_of_dvd_mul_left hdvd_full
  refine ⟨d, hd_dvd, hd_mod, hq_le_d, ?_⟩
  have hm_dvd_gcd : m ∣ Nat.gcd (Nat.card S / (p ^ a * d))
      (if a = 1 then p - 1 else (p - 1) * (p ^ 2 - 1)) :=
    Nat.dvd_gcd hm_dvd_quot hm_dvd_rhs
  have hgcd_pos : 0 < Nat.gcd (Nat.card S / (p ^ a * d))
      (if a = 1 then p - 1 else (p - 1) * (p ^ 2 - 1)) := by
    apply Nat.gcd_pos_of_pos_right
    rcases ha12 with h1 | h2
    · have ha1 : a = 1 := ha_def.trans h1
      rw [ite_eq_left_iff.mpr (fun h => absurd ha1 h)]
      have := hp.two_le; omega
    · have ha2 : a = 2 := ha_def.trans h2
      rw [ite_eq_right_iff.mpr (fun h => by omega)]
      have h2p := hp.two_le
      have hsq : 1 < p ^ 2 := by nlinarith
      exact Nat.mul_pos (by omega) (by omega)
  exact lt_of_lt_of_le hm_gt_1 (Nat.le_of_dvd hgcd_pos hm_dvd_gcd)

end SimpleGroupRestrictions
end Kourovka2052
end
