import Conjectures.Goldbach.F2tChar2StrongGoldbach.Part27b2ABinPackAndRankinFq
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series02
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series04
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series05
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series17
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series18
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series20
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series25
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series33
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series38
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series39
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp

-- Adapted for this bundle from SuperPolyChar2.Part63EvenSquarefreeCRT. See entry for licenses and changes.
section Part63EvenSquarefreeCRT
namespace SuperPolyChar2.Part63

open Finset hiding dvd_gcd_iff normalize_gcd
open Polynomial GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A Part56KloostermanCRT
open UniqueFactorizationMonoid
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
def evenLocalCompleteBound (p a b : K[X]) : ℝ :=
  2 * Real.sqrt ((Fintype.card K:ℝ)^p.natDegree) *
    (if p ∣ a ∧ p ∣ b then Real.sqrt ((Fintype.card K:ℝ)^p.natDegree) else 1)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem evenLocalCompleteBound_nonneg (p a b : K[X]) :
    0 ≤ evenLocalCompleteBound p a b := by
  unfold evenLocalCompleteBound
  split <;> positivity

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem even_scale_dvd_iff {p A B s t x : K[X]}
    (hp : p ∣ A) (bez : s*A+t*B=1) : p ∣ t*x ↔ p ∣ x := by
  refine ⟨fun h => ?_, fun h => dvd_mul_of_dvd_right h t⟩
  have hd : p ∣ (s*A)*x + (t*x)*B :=
    dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp s) x)
      (dvd_mul_of_dvd_left h B)
  have he : (s*A)*x + (t*x)*B = x := by
    calc
      _ = (s*A+t*B)*x := by ring
      _ = _ := by rw [bez, one_mul]
  simpa only [he] using hd

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem even_local_scale {p A B s t a b : K[X]} (hp : p ∣ A)
    (bez : s*A+t*B=1) : evenLocalCompleteBound p (t*a) (t*b) = evenLocalCompleteBound p a b := by
  simp only [evenLocalCompleteBound, even_scale_dvd_iff hp bez]

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem even_complete_one (ft : Fintype (AdjoinRoot (1:K[X]))ˣ)
    (a b : AdjoinRoot (1:K[X])) :
    |@complete (AdjoinRoot (1:K[X])) ℝ _ _ ft (evenPrimePhase monic_one) a b| ≤ 1 := by
  let _ : Fintype (AdjoinRoot (1:K[X]))ˣ := ft
  have hz : (1:AdjoinRoot (1:K[X])) = 0 := by
    simpa only [map_one] using (AdjoinRoot.mk_self : AdjoinRoot.mk (1:K[X]) 1 = 0)
  have ss : Subsingleton (AdjoinRoot (1:K[X])) := by
    constructor
    intro x y
    rw [←one_mul x,←one_mul y,hz,zero_mul,zero_mul]
  let _ : Subsingleton (AdjoinRoot (1:K[X]))ˣ := ⟨fun u v => Units.ext (ss.elim _ _)⟩
  let _ : Unique (AdjoinRoot (1:K[X]))ˣ := uniqueOfSubsingleton 1
  unfold complete
  rw [Fintype.sum_unique]
  simp only [show a*(↑(default : (AdjoinRoot (1:K[X]))ˣ))+b*↑(default : (AdjoinRoot (1:K[X]))ˣ)⁻¹=0
    from ss.elim _ _, evenPrimePhase, map_zero, AddChar.map_zero_eq_one, abs_one, le_refl]

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem even_complete_le_transport {P Q : K[X]} (e : P=Q)
    (hp : P.Monic) (hq : Q.Monic) (C : K[X] → K[X] → ℝ)
    (f : ∀ (u : Fintype (AdjoinRoot P)ˣ) (x y : K[X]),
      |@complete (AdjoinRoot P) ℝ _ _ u (evenPrimePhase hp)
        (AdjoinRoot.mk P x) (AdjoinRoot.mk P y)| ≤ C x y) :
    ∀ (u : Fintype (AdjoinRoot Q)ˣ) (x y : K[X]),
      |@complete (AdjoinRoot Q) ℝ _ _ u (evenPrimePhase hq)
        (AdjoinRoot.mk Q x) (AdjoinRoot.mk Q y)| ≤ C x y := by
  subst Q
  exact f

set_option maxHeartbeats 4000000 in
theorem even_prime_product_bound (S : Finset K[X])
    (hs : ∀ p∈ S, p.Monic ∧ Irreducible p) :
    ∀ (ft : Fintype (AdjoinRoot (∏ p∈ S,p))ˣ) (a b : K[X]),
      |@complete (AdjoinRoot (∏ p∈ S,p)) ℝ _ _ ft
        (evenPrimePhase (monic_prod_of_monic S (fun p => p) (fun p hp => (hs p hp).1)))
        (AdjoinRoot.mk (∏ p∈ S,p) a) (AdjoinRoot.mk (∏ p∈ S,p) b)| ≤
          ∏ p∈ S, evenLocalCompleteBound p a b := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    intro ft a b
    exact even_complete_one ft _ _
  | @insert p S hp ih =>
    obtain ⟨pm,pi⟩ := hs p (mem_insert_self p S)
    have hS (u : K[X]) (hu : u∈ S) := hs u (mem_insert_of_mem hu)
    by_cases hSn : S.Nonempty
    · let D := ∏ u∈ S,u
      have dm : D.Monic := monic_prod_of_monic S (fun u => u) (fun u hu => (hS u hu).1)
      have dpos : 0 < D.natDegree := by
        obtain ⟨q,hq⟩ := hSn
        exact ((hS q hq).2.natDegree_pos).trans_le
          (natDegree_le_of_dvd (Finset.dvd_prod_of_mem (fun v => v) hq) dm.ne_zero)
      have cop : IsCoprime p D := IsCoprime.prod_right (fun u hu =>
        pi.coprime_iff_not_dvd.mpr (fun dv =>
          hp ((monic_prime_dvd_prime_eq pm (hS u hu).1 pi.prime (hS u hu).2.prime dv) ▸ hu)))
      obtain ⟨s,t,bez⟩ := cop
      let cop' : IsCoprime p D := ⟨s,t,bez⟩
      have hmod : (∏ u∈ insert p S,u) = p*D := prod_insert hp
      have U : ∀ (ft : Fintype (AdjoinRoot (p*D))ˣ) (a b : K[X]),
          |@complete (AdjoinRoot (p*D)) ℝ _ _ ft (evenPrimePhase (pm.mul dm))
            (AdjoinRoot.mk (p*D) a) (AdjoinRoot.mk (p*D) b)| ≤
              evenLocalCompleteBound p a b * ∏ u∈ S, evenLocalCompleteBound u a b := by
        intro ft a b
        let _ : Fintype (AdjoinRoot (p*D))ˣ := ft
        let _ : Fintype (AdjoinRoot p) := Part46l4.residueFintype pm
        let _ : Fintype (AdjoinRoot D) := Part46l4.residueFintype dm
        let _ : Fintype (AdjoinRoot p)ˣ := Fintype.ofFinite _
        let _ : Fintype (AdjoinRoot D)ˣ := Fintype.ofFinite _
        rw [even_laurent_complete_crt pm dm pi.natDegree_pos dpos cop' bez,
          evenResidueCRT_mk, evenResidueCRT_mk, abs_mul]
        simp only [← map_mul]
        have H : _ ≤ evenLocalCompleteBound p (t*a) (t*b) :=
          even_prime_complete_bound_all pm pi (t*a) (t*b)
        rw [even_local_scale (dvd_refl p) bez] at H
        have T := ih hS inferInstance (s*a) (s*b)
        have bez' : t*D+s*p=1 := by rw [add_comm,bez]
        rw [Finset.prod_congr rfl (fun u hu => even_local_scale
          (Finset.dvd_prod_of_mem (fun v => v) hu) bez')] at T
        exact mul_le_mul H T (abs_nonneg _) (evenLocalCompleteBound_nonneg _ _ _)
      intro ft a b
      have hr : (∏ u∈ insert p S, evenLocalCompleteBound u a b) =
          evenLocalCompleteBound p a b * ∏ u∈ S, evenLocalCompleteBound u a b :=
        Finset.prod_insert hp
      exact (even_complete_le_transport hmod.symm (pm.mul dm) _
        (fun a b => evenLocalCompleteBound p a b * ∏ u∈ S, evenLocalCompleteBound u a b) U ft a b).trans_eq hr.symm
    · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSn
      subst S
      have hmod : (∏ u∈ insert p (∅ : Finset K[X]),u) = p := by simp
      have U : ∀ (ft : Fintype (AdjoinRoot p)ˣ) (a b : K[X]),
          |@complete (AdjoinRoot p) ℝ _ _ ft (evenPrimePhase pm)
            (AdjoinRoot.mk p a) (AdjoinRoot.mk p b)| ≤ evenLocalCompleteBound p a b := by
        intro ft a b
        let _ : Fintype (AdjoinRoot p)ˣ := ft
        exact even_prime_complete_bound_all pm pi a b
      intro ft a b
      simpa only [Finset.prod_insert hp, Finset.prod_empty, mul_one] using
        (even_complete_le_transport hmod.symm pm _ (evenLocalCompleteBound p) U ft a b)

set_option maxHeartbeats 4000000 in
theorem even_squarefree_complete_bound {M : K[X]} (hm : M.Monic) (hs : Squarefree M)
    [ft : Fintype (AdjoinRoot M)ˣ] (a b : K[X]) :
    |complete (evenPrimePhase hm) (AdjoinRoot.mk M a) (AdjoinRoot.mk M b)| ≤
      ∏ p∈(normalizedFactors M).toFinset, evenLocalCompleteBound p a b := by
  let S := (normalizedFactors M).toFinset
  have n := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs
  have E : (∏ p∈ S,p)=M := by
    unfold S Finset.prod
    rw [Multiset.toFinset_val, Multiset.map_id', Multiset.dedup_eq_self.mpr n]
    exact (UniqueFactorizationMonoid.prod_normalizedFactors_eq hm.ne_zero).trans hm.normalize_eq_self
  have H (p : K[X]) (hp : p∈ S) : p.Monic ∧ Irreducible p := by
    obtain ⟨hi,hp',_⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp
      (Multiset.mem_toFinset.mp hp)
    exact ⟨hp',hi⟩
  let pm := monic_prod_of_monic S (fun p => p) (fun p hp => (H p hp).1)
  have T := even_prime_product_bound S H
  exact even_complete_le_transport E pm hm (fun x y => ∏ p∈ S, evenLocalCompleteBound p x y) T ft a b

set_option maxHeartbeats 4000000 in
def evenCommonFactor (M a b : K[X]) : K[X] :=
  ∏ p ∈ (normalizedFactors M).toFinset.filter (fun p => p ∣ a ∧ p ∣ b), p

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem evenCommonFactor_eq_gcd {M : K[X]} (hm : M.Monic) (hs : Squarefree M)
    (a b : K[X]) : evenCommonFactor M a b = gcd M (gcd a b) := by
  let G := gcd M (gcd a b)
  have Gdvd : G ∣ M := gcd_dvd_left _ _
  have Gn : G ≠ 0 := gcd_ne_zero_of_left hm.ne_zero
  have GnD := (squarefree_iff_nodup_normalizedFactors Gn).mp (Squarefree.squarefree_of_dvd Gdvd hs)
  have E : (normalizedFactors M).toFinset.filter (fun p => p ∣ a ∧ p ∣ b) =
      (normalizedFactors G).toFinset := by
    ext p
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff
      hm.ne_zero, Polynomial.mem_normalizedFactors_iff Gn, G, dvd_gcd_iff]
    tauto
  unfold evenCommonFactor
  rw [E]
  change (∏ p∈(normalizedFactors G).toFinset,p)=G
  unfold Finset.prod
  rw [Multiset.toFinset_val, Multiset.map_id', Multiset.dedup_eq_self.mpr GnD]
  exact (UniqueFactorizationMonoid.prod_normalizedFactors_eq Gn).trans (normalize_gcd _ _)

set_option maxHeartbeats 4000000 in
theorem even_squarefree_complete_bound_gcd {M : K[X]} (hm : M.Monic) (hs : Squarefree M)
    [Fintype (AdjoinRoot M)ˣ] (a b : K[X]) :
    |complete (evenPrimePhase hm) (AdjoinRoot.mk M a) (AdjoinRoot.mk M b)| ≤
      (2:ℝ)^(normalizedFactors M).toFinset.card * Real.sqrt ((Fintype.card K:ℝ)^M.natDegree) *
        Real.sqrt ((Fintype.card K:ℝ)^(gcd M (gcd a b)).natDegree) := by
  let S := (normalizedFactors M).toFinset
  have mon (p : K[X]) (hp : p∈ S) : p.Monic :=
    ((Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp (Multiset.mem_toFinset.mp hp)).2.1
  have prodM : (∏ p∈ S,p)=M := by
    have n := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs
    unfold S Finset.prod
    rw [Multiset.toFinset_val, Multiset.map_id', Multiset.dedup_eq_self.mpr n]
    exact (UniqueFactorizationMonoid.prod_normalizedFactors_eq hm.ne_zero).trans hm.normalize_eq_self
  have hdegM : (∑ p∈ S, p.natDegree) = M.natDegree :=
    (natDegree_prod_of_monic S (fun p => p) mon).symm.trans (congrArg natDegree prodM)
  have hdegG : (∑ p ∈ S.filter (fun p => p ∣ a ∧ p ∣ b), p.natDegree) =
      (gcd M (gcd a b)).natDegree := by
    have h := (natDegree_prod_of_monic (S.filter (fun p => p ∣ a ∧ p ∣ b)) (fun p => p)
      (fun p hp => mon p (Finset.mem_of_mem_filter p hp))).symm
    exact h.trans (congrArg natDegree (evenCommonFactor_eq_gcd hm hs a b))
  have hb := even_squarefree_complete_bound hm hs a b
  change _ ≤ ∏ p∈ S, evenLocalCompleteBound p a b at hb
  unfold evenLocalCompleteBound at hb
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const,
    ← Real.sqrt_prod _ (fun p _ => by positivity),
    ← Real.sqrt_prod _ (fun p _ => by positivity),
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hdegM, hdegG] at hb
  exact hb

end
end SuperPolyChar2.Part63

end Part63EvenSquarefreeCRT

-- Adapted for this bundle from SuperPolyChar2.Part63S94CornerBalanced. See entry for licenses and changes.
section Part63S94CornerBalanced
namespace SuperPolyChar2.Part63.S94Corner
open Polynomial Finset Filter GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2CS Part36b1b Part46f Part46h1
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance localFinite40x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite40x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
theorem divisor_count_le {p : K[X]} (hp : p ≠ 0) :
    reciprocalDivisorCount p ≤ qK K *
      (monicDivisorsK (p * C p.leadingCoeff⁻¹)).card := by
  have restore (d : K[X]) (hd : d ≠ 0) :
      d * C d.leadingCoeff⁻¹ * C d.leadingCoeff = d := by
    rw [mul_assoc, ← map_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hd), map_one, mul_one]
  let code : {d : K[X] // d ∣ p} → K × ↥(monicDivisorsK (p * C p.leadingCoeff⁻¹)) :=
    fun d => (d.val.leadingCoeff, ⟨d.val * C d.val.leadingCoeff⁻¹, by
      have hd := ne_zero_of_dvd_ne_zero hp d.property
      refine (mem_monicDivisorsK (monic_mul_leadingCoeff_inv hp).ne_zero).mpr
        ⟨monic_mul_leadingCoeff_inv hd, dvd_mul_of_dvd_left (dvd_trans ?_ d.property) _⟩
      exact ⟨C d.val.leadingCoeff, (restore d.val hd).symm⟩⟩)
  have inj : Function.Injective code := by
    intro a b h
    have h₁ : a.val.leadingCoeff = b.val.leadingCoeff := congrArg Prod.fst h
    have h₂ : a.val * C a.val.leadingCoeff⁻¹ = b.val * C b.val.leadingCoeff⁻¹ :=
      congrArg (fun t => t.2.val) h
    apply Subtype.ext
    exact (restore a.val (ne_zero_of_dvd_ne_zero hp a.property)).symm.trans
      ((congrArg₂ (· * ·) h₂ (congrArg C h₁)).trans
        (restore b.val (ne_zero_of_dvd_ne_zero hp b.property)))
  simpa only [reciprocalDivisorCount, qK, Fintype.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_coe] using Nat.card_le_card_of_injective code inj

set_option maxHeartbeats 4000000 in
theorem divisor_maximum_eventually (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℕ, u ≤ 4*n →
      (reciprocalDivisorMaximum K u : ℝ) ≤ (qK K : ℝ) ^ (ε * n) := by
  obtain ⟨C₀, hC, ht⟩ := tauK_le_const_mul_rpow (K := K) (ε := ε / 8) (by positivity)
  have hq : 1 < (qK K : ℝ) := by linarith [qK_cast_ge_two (K := K)]
  have hq₀ := (zero_lt_one.trans hq).le
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow hq
    (show 0 < ε/2 by positivity))).eventually (eventually_ge_atTop ((qK K : ℝ)*C₀))]
    with n hn
  rw [← Real.rpow_mul_natCast hq₀] at hn
  intro u hu
  apply le_trans _ (Nat.floor_le (Real.rpow_nonneg hq₀ (ε*n)))
  apply Nat.cast_le.mpr
  apply reciprocal_maximum_le_of_forall
  intro p hp hd
  apply Nat.le_floor
  have hd' : ((p * C p.leadingCoeff⁻¹).natDegree : ℝ) ≤ 4*n := by
    exact_mod_cast (natDegree_mul_le.trans (by rw [natDegree_C, add_zero]; exact hd.trans hu) :
      (p * C p.leadingCoeff⁻¹).natDegree ≤ 4*n)
  have hC' := ht _ (monic_mul_leadingCoeff_inv hp)
  calc
    _ ≤ ((qK K * (monicDivisorsK (p * C p.leadingCoeff⁻¹)).card : ℕ) : ℝ) := by
      exact_mod_cast divisor_count_le hp
    _ ≤ (qK K : ℝ) * (C₀ * (qK K : ℝ) ^ ((ε / 2) * n)) := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (hC'.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hq.le (by nlinarith)) hC.le)) hq₀
    _ ≤ (qK K : ℝ) ^ (ε * n) := by
      rw [← mul_assoc]
      apply le_trans (mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hq₀ _))
      rw [← Real.rpow_add (zero_lt_one.trans hq)]
      apply le_of_eq
      congr 1
      ring

set_option maxHeartbeats 4000000 in
theorem monics_card (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    (monics K n).card = qK K ^ n := by
  simp only [monics, card_image_of_injective _ Subtype.val_injective, card_univ, card_monicDegK]

section
omit [Fintype K]

set_option maxHeartbeats 4000000 in
private theorem exists_reciprocal (E V : K[X]) (em : E.Monic) (hv : IsCoprime V E) :
    ∃ x : degreeLT K E.natDegree, E ∣ V*x.val - 1 := by
  obtain ⟨a,b,h⟩ := hv
  refine ⟨⟨a %ₘ E, mem_degreeLT.mpr ?_⟩, b * (-1) - V * (a /ₘ E), ?_⟩
  · rw [← degree_eq_natDegree em.ne_zero]
    exact degree_modByMonic_lt _ em
  · change V * (a %ₘ E) - 1 = E * (b*(-1) - V*(a /ₘ E))
    linear_combination V * (modByMonic_add_div a E) + h

set_option maxHeartbeats 4000000 in
private def invRep (E V : K[X]) : degreeLT K E.natDegree :=
  if h : E.Monic ∧ IsCoprime V E then (exists_reciprocal E V h.1 h.2).choose else 0

set_option maxHeartbeats 4000000 in
private theorem invRep_spec {E V : K[X]} (em : E.Monic) (hv : IsCoprime V E) :
    E ∣ V * (invRep E V).val - 1 := by
  rw [invRep, dite_eq_left ⟨em,hv⟩]
  exact (exists_reciprocal E V em hv).choose_spec

set_option maxHeartbeats 4000000 in
private theorem mk_mul_invRep {E V : K[X]} (em : E.Monic) (hv : IsCoprime V E) :
    AdjoinRoot.mk E V * AdjoinRoot.mk E (invRep E V).val = 1 := by
  have H := AdjoinRoot.mk_eq_zero.mpr (invRep_spec em hv)
  rw [map_sub, map_mul, map_one, sub_eq_zero] at H
  exact H

end

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
def rowPhase {E : K[X]} (em : E.Monic) (B : AdjoinRoot E) (D : K[X]) : ℝ :=
  if hDE : IsCoprime D E then
    evenPrimePhase em (B * (↑((Part46l5.unit_mk_iff E D).mpr hDE).unit⁻¹ : AdjoinRoot E))
  else 0

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem phase_product {E U V : K[X]} (em : E.Monic)
    (hu : IsCoprime U E) (hv : IsCoprime V E) (η : K[X]) :
    letI : Algebra (ZMod 2) K := ZMod.algebra K 2
    rowPhase em (AdjoinRoot.mk E η) (U*V) =
      residueFTPhase (binaryTraceChar ℝ) E (η * (invRep E U).val) (invRep E V).val := by
  have huv := hu.mul_left hv
  have hunit := (Part46l5.unit_mk_iff E (U*V)).mpr huv
  have e : (↑hunit.unit⁻¹ : AdjoinRoot E) =
      AdjoinRoot.mk E (invRep E U).val * AdjoinRoot.mk E (invRep E V).val := by
    apply hunit.mul_left_cancel
    calc
      _ = 1 := hunit.unit.val_inv
      _ = _ := by
        rw [map_mul, mul_mul_mul_comm, mk_mul_invRep em hu, mk_mul_invRep em hv, mul_one]
  rw [rowPhase, dite_eq_left huv, e, ← mul_assoc, ←map_mul]
  exact even_prime_phase_mk em _ _

set_option maxHeartbeats 4000000 in
def rowSum (E η : K[X]) (u v : ℕ) (α W : K[X] → K[X] → ℝ) : ℝ :=
  if em : E.Monic then
    ∑ V ∈ monics K v, α E V * ∑ U ∈ monics K u,
      W E U * rowPhase em (AdjoinRoot.mk E η) (U * V)
  else 0

set_option maxHeartbeats 4000000 in
theorem row_fourth (S : Finset K[X]) {η : K[X]} {u v j : ℕ} {C B : ℝ}
    (α W : K[X] → K[X] → ℝ)
    (hS : ∀ E ∈ S, E.Monic ∧ E.natDegree = j)
    (hη : η ≠ 0) (hv : v < j) (hB : 0 ≤ B)
    (hα : ∀ E ∈ S, ∀ V ∈ monics K v, |α E V| ≤ C)
    (hW : ∀ E ∈ S, ∀ U ∈ monics K u, |W E U| ≤ B) :
    let D := reciprocalDivisorMaximum K (max (4*u) (η.natDegree + 3*u))
    (∑ E ∈ S, |rowSum E η u v α W| ^ 4) ≤
      ((qK K : ℝ)^v)^3 * C^4 * ((qK K : ℝ)^j * B^4 *
        ((S.card * (qK K ^ u)^2 * (1 + D) + (qK K ^ u)^4 * D : ℕ) : ℝ)) := by
  let : Algebra (ZMod 2) K := ZMod.algebra K 2
  let V := fun E : K[X] => (monics K v).filter fun y => IsCoprime y E
  let W' := fun E x : K[X] => if IsCoprime x E then W E x else 0
  let ι := fun E x : K[X] => (invRep E x).val
  have eq (E : K[X]) (em : E.Monic) :
      rowSum E η u v α W =
        ∑ y ∈ V E, α E y * ∑ x ∈ monics K u,
          W' E x * residueFTPhase (binaryTraceChar ℝ) E (η * ι E x) (invRep E y).val := by
    rw [rowSum, dite_eq_left em, show V E = (monics K v).filter (fun y => IsCoprime y E) from rfl, sum_filter]
    apply sum_congr rfl
    intro y _
    by_cases hy : IsCoprime y E
    · rw [ite_eq_left hy]
      congr 1
      apply sum_congr rfl
      intro x _
      by_cases hx : IsCoprime x E
      · simp only [W', ite_eq_left hx, phase_product em hx hy, ι]
      · have hx' : ¬ IsCoprime (x*y) E := fun t => hx t.of_mul_left_left
        simp only [W', ite_eq_right hx, rowPhase, dite_eq_right hx', zero_mul, mul_zero]
    · rw [ite_eq_right hy]
      have he (x : K[X]) : ¬ IsCoprime (x*y) E := fun t => hy t.of_mul_left_right
      simp only [rowPhase, dite_eq_right (he _), mul_zero, sum_const_zero]
  have h := reciprocal_bilinear_sum_le (monics K u) S V ι W' α invRep
    (binaryTraceChar ℝ) binary_trace_nontrivial (u := u) (j := j) (T := qK K ^ v)
    (C := C) (B := B) hη
    (fun _ hx => ⟨(mem_monic_layer.mp hx).1.ne_zero, (mem_monic_layer.mp hx).2.le⟩)
    (fun E he => ⟨(hS E he).1,(hS E he).2.le⟩)
    (fun E _ => (card_filter_le _ _).trans (monics_card K v).le)
    (fun E he y hy => hα E he y (mem_filter.mp hy).1)
    (fun E he y hy => by rw [(mem_monic_layer.mp (mem_filter.mp hy).1).2,(hS E he).2]; exact hv)
    (fun E he y hy => invRep_spec (hS E he).1 (mem_filter.mp hy).2)
    (fun E he x hx => by
      by_cases h : IsCoprime x E
      · simpa only [W', ite_eq_left h] using hW E he x hx
      · simpa only [W', ite_eq_right h, abs_zero] using hB)
    (fun E he x _ wh => invRep_spec (hS E he).1 (by
      by_contra h
      exact wh (ite_eq_right h)))
  simp only [monics_card, Nat.cast_pow] at h
  refine le_trans (le_of_eq ?_) h
  exact sum_congr rfl (fun E he => by rw [eq E (hS E he).1])

set_option maxHeartbeats 4000000 in
theorem divisor_budget (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℕ, u ≤ 4*n →
      1 + 2 * (reciprocalDivisorMaximum K u : ℝ) ≤ (qK K : ℝ)^(3*(n/10000)) := by
  filter_upwards [divisor_maximum_eventually K (ε := 1/20000) (by norm_num),
    eventually_ge_atTop 20000] with n hn n₀
  intro u hu
  have hq := qK_cast_ge_two (K := K)
  have hq₁ : 1 ≤ (qK K : ℝ) := by linarith
  let m := n/10000
  have hm : 1 ≤ m := by unfold m; omega
  have hnm : (1/20000:ℝ) * n ≤ m := by
    have : (n:ℝ) ≤ 20000 * m := by exact_mod_cast (show n ≤ 20000*m by unfold m; omega)
    linarith
  have hd : (reciprocalDivisorMaximum K u : ℝ) ≤ (qK K : ℝ)^m :=
    (hn u hu).trans (by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hq₁ hnm)
  have h₁ : 1 ≤ (qK K : ℝ)^m := one_le_pow₀ hq₁
  calc
    _ ≤ (qK K : ℝ)^m * 3 := by linarith
    _ ≤ (qK K : ℝ)^m * (qK K : ℝ)^2 := mul_le_mul_of_nonneg_left
      (by nlinarith) (by positivity)
    _ ≤ _ := by
      rw [←pow_add]
      exact pow_le_pow_right₀ hq₁ (show m + 2 ≤ 3*m by omega)

set_option maxHeartbeats 4000000 in
private theorem row_cost {Q B C A D : ℝ} (hq : 1 ≤ Q) (hA : 0 ≤ A) (hD : 0 ≤ D)
    {j u v m : ℕ} (ha : A ≤ Q^j)
    (hd : 1+2*D ≤ Q^(3*m)) (hd₁ : j+1227*m ≤ v+2*u) (hd₂ : 1227*m ≤ v) :
    A^3 * ((Q^v)^3 * C^4 * (Q^j * B^4 *
      (A * (Q^u)^2 * (1+D) + (Q^u)^4 * D))) ≤
      (C * B * Q^(u+v+j-306*m))^4 := by
  have q₀ : 0 < Q := by linarith
  let R := 4*(u+v+j)-1227*m
  have e₁ : 5*j+3*v+2*u ≤ R := by unfold R; omega
  have e₂ : 4*j+3*v+4*u ≤ R := by unfold R; omega
  calc
    _ ≤ (Q^j)^3 * ((Q^v)^3 * C^4 * (Q^j * B^4 *
          (Q^j * (Q^u)^2 * (1+D) + (Q^u)^4 * D))) := by
      gcongr
    _ = (C * B)^4 * (Q^(5*j+3*v+2*u) * (1+D) + Q^(4*j+3*v+4*u) * D) := by
      simp only [pow_add, show 5*j = j*5 by omega, show 3*v = v*3 by omega,
        show 2*u = u*2 by omega, show 4*j = j*4 by omega, show 4*u = u*4 by omega]
      simp only [pow_mul]
      ring
    _ ≤ (C * B)^4 * (Q^R * (1+D) + Q^R * D) := by gcongr
    _ = (C*B)^4 * (Q^R * (1+2*D)) := by ring
    _ ≤ (C*B)^4 * (Q^R * Q^(3*m)) := by gcongr
    _ = _ := by
      rw [←pow_add, mul_pow (C*B) _, ←pow_mul, show R+3*m = (u+v+j-306*m)*4 by unfold R; omega]

set_option maxHeartbeats 4000000 in
theorem balanced_case (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∀ᶠ n : ℕ in atTop, ∀ {u v j : ℕ} {η : K[X]} {B C : ℝ}
      (S : Finset K[X]) (α W : K[X] → K[X] → ℝ),
    (∀ E ∈ S, E.Monic ∧ E.natDegree = j) →
    η ≠ 0 → η.natDegree ≤ 2*n →
    499*n ≤ 1000*(u+v) → 1000*(u+v) ≤ 501*n →
    499*n ≤ 1000*j → 1000*j ≤ 501*n →
    u+v ≤ 4*u → u+v ≤ 4*v → 0 ≤ B → 0 ≤ C →
    (∀ E ∈ S, ∀ y ∈ monics K v, |α E y| ≤ C) →
    (∀ E ∈ S, ∀ x ∈ monics K u, |W E x| ≤ B) →
    (∑ E ∈ S, |rowSum E η u v α W|) ≤ C * B * (qK K : ℝ)^(u+v+j-306*(n/10000)) := by
  filter_upwards [divisor_budget K, eventually_ge_atTop 100] with n hn h₀
  intro u v j η B C S α W hS hη hdeg hi hi' hj hj' hu hv hB hC hα hW
  have hcard : (S.card:ℝ) ≤ (qK K:ℝ)^j := by
    exact_mod_cast (card_le_card (show S ⊆ monics K j from fun _ h =>
      mem_monic_layer.mpr (hS _ h))).trans (monics_card K j).le
  have hq : 1 ≤ (qK K:ℝ) := by linarith [qK_cast_ge_two (K := K)]
  have hD := hn (max (4*u) (η.natDegree+3*u)) (by omega)
  have h₄ := row_fourth (u:=u) (v:=v) S α W hS hη (by omega) hB hα hW
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one] at h₄
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul, ← pow_mul]
  exact (sum_fourth_le_card_cube_mul_sum_fourth S (fun E => |rowSum E η u v α W|)).trans
    ((mul_le_mul_of_nonneg_left h₄ (by positivity)).trans
      (row_cost (u:=u) (v:=v) hq (by positivity) (by positivity) hcard hD (by omega) (by omega)))
end
end SuperPolyChar2.Part63.S94Corner

end Part63S94CornerBalanced

-- Adapted for this bundle from SuperPolyChar2.Part63S94CornerTriple. See entry for licenses and changes.
section Part63S94CornerTriple
namespace SuperPolyChar2.Part63.S94Corner
open Polynomial Finset Filter GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open GoldbachF2tExp2CorrAux.Part27b2C Part36b1b Part46f Part46h1 Part53AdditiveVaughanArithmetic
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
def pairFiber (a b : ℕ) (U : K[X]) : Finset (K[X] × K[X]) :=
  ((monics K a) ×ˢ (monics K b)).filter fun p => p.1*p.2=U

set_option maxHeartbeats 4000000 in
def pairWeight (a b : ℕ) (g k : K[X] → ℝ) (U : K[X]) : ℝ :=
  ∑ p ∈ pairFiber a b U, g p.1 * k p.2

set_option maxHeartbeats 4000000 in
theorem pairWeight_fold (a b : ℕ) (g k F : K[X] → ℝ) :
    (∑ U ∈ monics K (a+b), pairWeight a b g k U * F U) =
      ∑ P ∈ monics K a, ∑ Q ∈ monics K b, g P * k Q * F (P*Q) := by
  have hmaps : Set.MapsTo (fun p : K[X] × K[X] => p.1*p.2)
      ↑((monics K a) ×ˢ (monics K b)) ↑(monics K (a+b)) := by
    intro p hp
    obtain ⟨hP, hQ⟩ := mem_product.mp hp
    obtain ⟨Pm, Pd⟩ := mem_monic_layer.mp hP
    obtain ⟨Qm, Qd⟩ := mem_monic_layer.mp hQ
    exact mem_monic_layer.mpr ⟨Pm.mul Qm,by rw [Pm.natDegree_mul Qm,Pd,Qd]⟩
  rw [← sum_product' (monics K a) (monics K b) (fun P Q => g P * k Q * F (P*Q))]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl (fun U _ => ?_)
  rw [pairWeight, sum_mul]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

set_option maxHeartbeats 4000000 in
theorem pairWeight_bound {a b : ℕ} {g k : K[X] → ℝ} {U : K[X]}
    (hg : ∀ P ∈ monics K a, |g P| ≤ 1) (hk : ∀ Q ∈ monics K b, |k Q| ≤ 1)
    (hU : U ∈ monics K (a+b)) :
    |pairWeight a b g k U| ≤ (reciprocalDivisorMaximum K (a+b) : ℝ) := by
  obtain ⟨um,ud⟩ := mem_monic_layer.mp hU
  let _ := reciprocal_divisors_finite um.ne_zero
  let code : ↥(pairFiber a b U) → {d : K[X] // d ∣ U} :=
    fun p => ⟨p.val.1, p.val.2, (mem_filter.mp p.property).2.symm⟩
  have inj : Function.Injective code := by
    intro p q h
    have e : p.val.1=q.val.1 := congrArg Subtype.val h
    have pm := (mem_monic_layer.mp (mem_product.mp (mem_filter.mp p.property).1).1).1
    exact Subtype.ext (Prod.ext e (mul_left_cancel₀ pm.ne_zero
      ((mem_filter.mp p.property).2.trans (by rw [e];exact (mem_filter.mp q.property).2.symm))))
  have hc : (pairFiber a b U).card ≤ reciprocalDivisorCount U := by
    simpa only [reciprocalDivisorCount,Nat.card_eq_fintype_card,Fintype.card_coe]
      using Nat.card_le_card_of_injective code inj
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (b := ∑ _p ∈ pairFiber a b U, (1:ℝ)) ?_)
  · apply sum_le_sum
    intro p hp
    obtain ⟨P,Q⟩ := mem_product.mp (mem_filter.mp hp).1
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hg _ P) (abs_nonneg _)).trans
      (by rw [one_mul]; exact hk _ Q)
  · rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hc.trans (reciprocal_count_le_maximum um.ne_zero ud.le)

variable [CharP K 2]

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem cut_le (i : ℕ) (P : K[X]) :
    |(cutWeight (i/2) muK P:ℝ)| ≤ 1 := by
  unfold cutWeight
  split
  · exact_mod_cast abs_muK_le_one P
  · norm_num

set_option maxHeartbeats 4000000 in
def gated (E η h D : K[X]) : ℝ :=
  if IsCoprime D h then
    if em : E.Monic then rowPhase em (AdjoinRoot.mk E η) D else 0
  else 0

set_option maxHeartbeats 4000000 in
def tri (E η h : K[X]) (v a b : ℕ) (f g k : K[X] → ℝ) : ℝ :=
  ∑ V ∈ monics K v, ∑ P ∈ monics K a, ∑ Q ∈ monics K b,
    f V * g P * k Q * gated E η h ((P*Q)*V)

set_option maxHeartbeats 4000000 in
theorem tri_rotate (E η h : K[X]) (v a b : ℕ) (f g k : K[X] → ℝ) :
    tri E η h v a b f g k = tri E η h a b v g k f := by
  unfold tri
  rw [sum_comm]
  refine sum_congr rfl fun P _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun Q _ => sum_congr rfl fun V _ => ?_
  rw [show P*Q*V = Q*V*P by ring]
  ring

set_option maxHeartbeats 4000000 in
def sift (h : K[X]) (f : K[X] → ℝ) (x : K[X]) : ℝ :=
  if IsCoprime x h then f x else 0

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem sift_le {h x : K[X]} {C : ℝ} {f : K[X] → ℝ}
    (hf : |f x| ≤ C) : |sift h f x| ≤ C := by
  unfold sift
  split
  · exact hf
  · rw [abs_zero]
    exact (abs_nonneg _).trans hf

set_option maxHeartbeats 4000000 in
theorem tri_fold (E η h : K[X]) (v a b : ℕ) (f g k : K[X] → ℝ) :
    tri E η h v a b f g k =
      rowSum E η (a+b) v (fun _ => sift h f) (fun _ => sift h (pairWeight a b g k)) := by
  by_cases em : E.Monic
  · rw [rowSum, dite_eq_left em, tri]
    refine sum_congr rfl fun V _ => ?_
    have eq (U : K[X]) :
        sift h f V * (sift h (pairWeight a b g k) U *
          rowPhase em (AdjoinRoot.mk E η) (U*V)) =
        pairWeight a b g k U * (f V * gated E η h (U*V)) := by
      by_cases hv : IsCoprime V h
      · by_cases hu : IsCoprime U h
        · simp only [sift, gated, ite_eq_left hv, ite_eq_left hu,
            ite_eq_left (hu.mul_left hv), dite_eq_left em]; ring
        · have hh : ¬IsCoprime (U*V) h := fun t => hu t.of_mul_left_left
          simp only [sift,gated,ite_eq_right hu,ite_eq_right hh,mul_zero,zero_mul]
      · have hh : ¬IsCoprime (U*V) h := fun t => hv t.of_mul_left_right
        simp only [sift,gated,ite_eq_right hv,ite_eq_right hh,mul_zero,zero_mul]
    rw [mul_sum]
    refine Eq.trans ?_ (sum_congr rfl (fun U _ => (eq U).symm))
    rw [pairWeight_fold a b g k (fun U => f V * gated E η h (U*V))]
    exact sum_congr rfl fun P _ => sum_congr rfl fun Q _ => by ring
  · simp only [tri,gated,dite_eq_right em,ite_self,mul_zero,sum_const_zero,rowSum]

set_option maxHeartbeats 4000000 in
def triple (E η h : K[X]) (i a b s : ℕ) : ℝ :=
  let m := cutWeight (i/2) (muK (K:=K))
  ∑ Z ∈ monics K s, ∑ P ∈ monics K a, ∑ Q ∈ monics K b,
    (m P:ℝ) * (m Q:ℝ) * gated E η h ((P*Q)*Z)

set_option maxHeartbeats 4000000 in
theorem balanced_tri (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∀ᶠ n : ℕ in atTop, ∀ {i j v a b : ℕ} {η : K[X]} (S : Finset K[X]) (h : K[X])
      (f g k : K[X] → ℝ),
    (∀ E ∈ S, E.Monic ∧ E.natDegree = j) →
    η ≠ 0 → η.natDegree ≤ 2*n →
    499*n ≤ 1000*i → 1000*i ≤ 501*n →
    499*n ≤ 1000*j → 1000*j ≤ 501*n →
    a+b+v=i → i ≤ 4*v → 4*v ≤ 3*i →
    (∀ V ∈ monics K v, |f V| ≤ 1) → (∀ P ∈ monics K a, |g P| ≤ 1) →
    (∀ Q ∈ monics K b, |k Q| ≤ 1) →
    (∑ E ∈ S, |tri E η h v a b f g k|) ≤ (qK K : ℝ)^(i+j-305*(n/10000)) := by
  filter_upwards [balanced_case K,
    divisor_maximum_eventually K (ε := 1/20000) (by norm_num), eventually_ge_atTop 20000]
    with n hn hn' hn₀
  intro i j v a b η S h f g k hS hη hdeg hi hi' hj hj' he hv hv' hf hg hk
  let m := n/10000
  have hq : 1 ≤ (qK K:ℝ) := by linarith [qK_cast_ge_two (K:=K)]
  have hm : (1/20000:ℝ) * n ≤ m := by
    have : (n:ℝ) ≤ 20000 * m := by exact_mod_cast (show n ≤ 20000*m by unfold m; omega)
    linarith
  have hD : (reciprocalDivisorMaximum K (a+b):ℝ) ≤ (qK K:ℝ)^m :=
    (hn' (a+b) (by omega)).trans (by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hq hm)
  have hb := hn (u:=a+b) (v:=v) (C:=1) (B:=(qK K:ℝ)^m) S
    (fun _ => sift h f) (fun _ => sift h (pairWeight a b g k)) hS hη hdeg
    (by omega) (by omega) hj hj' (by omega) (by omega) (by positivity) (by positivity)
    (fun _ _ y hy => sift_le (hf y hy))
    (fun _ _ x hx => sift_le ((pairWeight_bound hg hk hx).trans hD))
  simp only [tri_fold]
  apply hb.trans
  rw [one_mul, ←pow_add, show m + (a+b+v+j-306*(n/10000)) = i+j-305*(n/10000)
    by unfold m; omega]

set_option maxHeartbeats 4000000 in
theorem balanced_triple (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∀ᶠ n : ℕ in atTop, ∀ {i j a b s : ℕ} {η : K[X]} (S : Finset K[X]) (h : K[X]),
    (∀ E ∈ S, E.Monic ∧ E.natDegree = j) →
    η ≠ 0 → η.natDegree ≤ 2*n →
    499*n ≤ 1000*i → 1000*i ≤ 501*n →
    499*n ≤ 1000*j → 1000*j ≤ 501*n →
    a+b+s=i → 4*s ≤ 3*i →
    (∑ E ∈ S, |triple E η h i a b s|) ≤ (qK K : ℝ)^(i+j-305*(n/10000)) := by
  filter_upwards [balanced_tri K] with n hn
  intro i j a b s η S h hS hη hdeg hi hi' hj hj' he hs
  let m := fun P : K[X] => (cutWeight (i/2) muK P:ℝ)
  let d := fun _ : K[X] => (1:ℝ)
  have hm (r : ℕ) : ∀ P ∈ monics K r, |m P| ≤ 1 := fun P _ => cut_le i P
  have hd : ∀ Z ∈ monics K s, |d Z| ≤ 1 := by simp [d]
  have eq (E : K[X]) : triple E η h i a b s = tri E η h s a b d m m := by
    simp only [triple,tri,m,d,one_mul]
  have tooLong {r : ℕ} (hr : i/2 < r) (P : K[X]) (hp : P ∈ monics K r) : m P = 0 := by
    simp only [m,cutWeight,(mem_monic_layer.mp hp).2,ite_eq_right (not_le.mpr hr),Int.cast_zero]
  by_cases h₁ : i/2 < a ∨ i/2 < b
  · have hz (E : K[X]) : tri E η h s a b d m m = 0 := by
      refine sum_eq_zero (fun Z _ => sum_eq_zero (fun P hp => sum_eq_zero (fun Q hq => ?_)))
      rcases h₁ with h₁ | h₁
      · rw [tooLong h₁ P hp,mul_zero,zero_mul,zero_mul]
      · rw [tooLong h₁ Q hq,mul_zero,zero_mul]
    simp only [eq,hz,abs_zero,sum_const_zero]
    positivity
  simp only [eq]
  by_cases h₂ : i ≤ 4*s
  · exact hn S h d m m hS hη hdeg hi hi' hj hj' he h₂ hs hd (hm a) (hm b)
  simp only [tri_rotate _ _ _ s a b d m m]
  by_cases h₃ : i ≤ 4*a
  · exact hn S h m m d hS hη hdeg hi hi' hj hj' (by omega) h₃ (by omega)
      (hm a) (hm b) hd
  simp only [tri_rotate _ _ _ a b s m m d]
  exact hn S h m d m hS hη hdeg hi hi' hj hj' (by omega) (by omega) (by omega)
    (hm b) hd (hm a)
end
end SuperPolyChar2.Part63.S94Corner

end Part63S94CornerTriple

-- Adapted for this bundle from SuperPolyChar2.Part63MovingPrimePower. See entry for licenses and changes.
section Part63MovingPrimePower
namespace SuperPolyChar2.Part63.MovingPrimePower
open Polynomial Finset Filter GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part46f Part46h1 Part53AdditiveVaughanArithmetic
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
variable {n : ℕ} {h : K[X]}
noncomputable local instance localFinite40x2 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def primeMass (n : ℕ) (F : K[X]) : ℝ := if Irreducible F then n else 0

set_option maxHeartbeats 4000000 in
def Lambda (F : K[X]) : ℝ := mangoldt F

set_option maxHeartbeats 4000000 in
def twins (n : ℕ) (h : K[X]) : Finset K[X] :=
  (monicIrredFinsetK K n).filter fun P => Irreducible (P + h)

set_option maxHeartbeats 4000000 in
def bracket (n : ℕ) (h : K[X]) (J : K[X] → Prop) (A B : K[X] → ℝ) : ℝ :=
  ∑ F ∈ monics K n, if J F then A F * B (F + h) else 0

set_option maxHeartbeats 4000000 in
theorem shift_mem (hd : h.degree < n) {F : K[X]} (hf : F ∈ monics K n) :
    F + h ∈ monics K n :=
  mem_monic_layer.mpr ((monicMovingShift hd) ⟨F, mem_monic_layer.mp hf⟩).property

set_option maxHeartbeats 4000000 in
theorem bracket_comm (hd : h.degree < n) {J : K[X] → Prop}
    (hinv : ∀ F, J (F + h) ↔ J F) (A B : K[X] → ℝ) :
    bracket n h J A B = bracket n h J B A := by
  have inv (F : K[X]) : F + h + h = F := by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  unfold bracket
  refine sum_bij' (fun F _ => F + h) (fun F _ => F + h)
    (fun _ hf => shift_mem hd hf) (fun _ hf => shift_mem hd hf)
    (fun F _ => inv F) (fun F _ => inv F) ?_
  intro F _
  rw [inv, hinv]
  simp only [mul_comm]

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem primeMass_bracket {J : K[X] → Prop}
    (hJ : ∀ P ∈ monicIrredFinsetK K n, J P) :
    bracket n h J (primeMass n) (primeMass n) = (n : ℝ)^2 * (twins n h).card := by
  have e : (monics K n).filter Irreducible = monicIrredFinsetK K n := rfl
  calc
    _ = ∑ _P ∈ twins n h, (n : ℝ) ^ 2 := by
      rw [twins, ← e, sum_filter, sum_filter, bracket]
      apply sum_congr rfl
      intro F hf
      by_cases hp : Irreducible F
      · have hj := hJ F (e ▸ mem_filter.mpr ⟨hf, hp⟩)
        by_cases hph : Irreducible (F + h) <;> simp [primeMass, hj, hp, hph, sq]
      · simp [primeMass, hp]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem Lambda_bound (hn : 0 < n) {F : K[X]} (hf : F ∈ monics K n) :
    |Lambda F| ≤ n := by
  obtain ⟨fm, fd⟩ := mem_monic_layer.mp hf
  obtain ⟨lb, ub⟩ := Part52PrimeVaughan.primePowerWeight_bounds hn fm fd
  rw [Lambda, mangoldt, fd, abs_of_nonneg (by exact_mod_cast lb)]
  exact_mod_cast ub

set_option maxHeartbeats 4000000 in
theorem one_power_error (hn : 0 < n) (hd : h.degree < n) (J : K[X] → Prop)
    (A : K[X] → ℝ) (ha : ∀ F ∈ monics K n, |A F| ≤ n) :
    |bracket n h J Lambda A - bracket n h J (primeMass n) A| ≤
      (n : ℝ)^2 * (Real.sqrt (qK K))^n := by
  let phase (F : K[X]) :=
    if F ∈ monics K n ∧ J F then A (F + h) / (n : ℝ) else 0
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp (F) : |phase F| ≤ 1 := by
    unfold phase
    split
    · rename_i hf
      rw [abs_div, abs_of_pos np, div_le_iff₀ np, one_mul]
      exact ha _ (shift_mem hd hf.1)
    · simp
  have H := GenericPowerTail.additive_proper_prime_power_error phase hp hn
  have e₁ : (n : ℝ) * (∑ F ∈ monics K n, (mangoldt F : ℝ) * phase F) =
      bracket n h J Lambda A := by
    rw [mul_sum, bracket]
    apply sum_congr rfl
    intro F hf
    by_cases hj : J F
    · simp only [phase, ite_eq_left (And.intro hf hj), ite_eq_left hj, Lambda]
      field_simp
    · simp [phase, hj]
  have e₂ : (n : ℝ) * ((n : ℝ) * ∑ P ∈ monicIrredFinsetK K n, phase P) =
      bracket n h J (primeMass n) A := by
    have e : (monics K n).filter Irreducible = monicIrredFinsetK K n := rfl
    rw [← e, sum_filter, mul_sum, mul_sum, bracket]
    apply sum_congr rfl
    intro F hf
    by_cases hi : Irreducible F
    · by_cases hj : J F
      · simp only [phase, ite_eq_left (And.intro hf hj), ite_eq_left hj,
          ite_eq_left hi, primeMass]
        field_simp
      · simp [phase, hj, hi]
    · simp [primeMass, hi]
  rw [← e₁, ← e₂, ← mul_sub, abs_mul, abs_of_pos np, pow_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left H np.le

set_option maxHeartbeats 4000000 in
theorem proper_power_error_mask (hn : 0 < n) (hd : h.degree < n) {J : K[X] → Prop}
    (hinv : ∀ F, J (F + h) ↔ J F)
    (hJ : ∀ P ∈ monicIrredFinsetK K n, J P) :
    |bracket n h J Lambda Lambda - (n : ℝ)^2 * (twins n h).card| ≤
      2 * ((n : ℝ)^2 * (Real.sqrt (qK K))^n) := by
  have ha := one_power_error hn hd J Lambda (fun _ hf => Lambda_bound hn hf)
  have hb := one_power_error hn hd J (primeMass n) (by
    intro F _
    unfold primeMass
    split <;> simp)
  rw [bracket_comm hd hinv Lambda (primeMass n), primeMass_bracket hJ] at hb
  rw [two_mul]
  exact (abs_sub_le _ (bracket n h J (primeMass n) Lambda) _).trans (add_le_add ha hb)

set_option maxHeartbeats 4000000 in
theorem proper_power_error (hn : 0 < n) (hd : h.degree < n) :
    |(∑ F ∈ monics K n, Lambda F * Lambda (F + h)) - (n : ℝ)^2 * (twins n h).card| ≤
      2 * ((n : ℝ)^2 * (Real.sqrt (qK K))^n) := by
  simpa only [bracket, ite_true] using
    proper_power_error_mask hn hd (J := fun _ => True) (fun _ => Iff.rfl) (fun _ _ => trivial)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem prime_is_unit (h0 : h ≠ 0) (hd : h.degree < n)
    {P : K[X]} (hp : P ∈ monicIrredFinsetK K n) : IsCoprime h P := by
  obtain ⟨pm, pi, pd⟩ := mem_monicIrredFinsetK_iff.mp hp
  apply IsCoprime.symm
  apply pi.coprime_iff_not_dvd.mpr
  intro hdiv
  have hle := degree_le_of_dvd hdiv h0
  rw [degree_eq_natDegree pm.ne_zero, pd] at hle
  exact hd.not_ge hle

set_option maxHeartbeats 4000000 in
def gated (n : ℕ) (h : K[X]) : ℝ :=
  bracket n h (IsCoprime h) Lambda Lambda

set_option maxHeartbeats 4000000 in
theorem gated_proper_power_error (hn : 0 < n) (h0 : h ≠ 0) (hd : h.degree < n) :
    |gated n h - (n : ℝ)^2 * (twins n h).card| ≤
      2 * ((n : ℝ)^2 * (Real.sqrt (qK K))^n) :=
  proper_power_error_mask hn hd (J := IsCoprime h)
    (fun _ => shift_unit_self) (fun _ hp => prime_is_unit h0 hd hp)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem gated_as_sum (n : ℕ) (h : K[X]) :
    gated n h = ∑ F : MonicDegK K n, if IsCoprime h F.val then
      (mangoldt F.val : ℝ) * (mangoldt (F.val + h) : ℝ) else 0 := by
  rw [gated, bracket, monics, sum_image Subtype.val_injective.injOn]
  rfl

set_option maxHeartbeats 4000000 in
theorem power_bound_tendsto :
    Tendsto (fun n : ℕ => 2 * ((n : ℝ)^2 * (Real.sqrt (qK K))^n) / (qK K : ℝ)^n)
      atTop (𝓝 0) := by
  have qp := qK_cast_pos (K := K)
  have q2 := qK_cast_ge_two (K := K)
  have rr : Real.sqrt (qK K) / (qK K : ℝ) < 1 :=
    (div_lt_one qp).mpr ((Real.sqrt_lt' qp).mpr (by nlinarith))
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (by positivity) rr).const_mul 2
  rw [mul_zero] at lim
  apply lim.congr
  intro n
  rw [div_pow]
  ring

set_option maxHeartbeats 4000000 in
theorem uniform_gated_power_error {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], h ≠ 0 → h.degree < n →
      ∀ s : ℝ, c ≤ s →
        dist (gated n h / ((qK K : ℝ)^n * s))
          ((n : ℝ)^2 * (twins n h).card / ((qK K : ℝ)^n * s)) < ε := by
  have small := (power_bound_tendsto (K := K)).eventually (gt_mem_nhds (mul_pos he hc))
  filter_upwards [eventually_gt_atTop (0 : ℕ), small] with n hn hb h h0 hd s hs
  have hq := pow_pos (qK_cast_pos (K := K)) n
  have sp := hc.trans_le hs
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (mul_pos hq sp),
    ← div_div, div_lt_iff₀ sp]
  exact (div_le_div_of_nonneg_right (gated_proper_power_error hn h0 hd) hq.le).trans_lt
    (hb.trans_le (mul_le_mul_of_nonneg_left hs he.le))

set_option maxHeartbeats 4000000 in
def Admissible (n : ℕ) (h : K[X]) : Prop :=
  h ≠ 0 ∧ h.degree < n ∧ (qK K = 2 → X * (X + 1) ∣ h)

variable {s : ℕ → K[X] → ℝ} {c : ℝ}

set_option maxHeartbeats 4000000 in
theorem uniform_twins_of_gated (hc : 0 < c)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ h, Admissible n h → c ≤ s n h)
    (hmain : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ h, Admissible n h →
      dist (gated n h / ((qK K : ℝ)^n * s n h)) 1 < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ h, Admissible n h →
      dist ((n : ℝ)^2 * (twins n h).card / ((qK K : ℝ)^n * s n h)) 1 < ε := by
  intro ε he
  have hpow := uniform_gated_power_error (K := K) hc (half_pos he)
  filter_upwards [hs, hmain _ (half_pos he), hpow] with n hn hm hp h hadm
  have hdiff := hp h hadm.1 hadm.2.1 (s n h) (hn h hadm)
  rw [dist_comm] at hdiff
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add hdiff (hm h hadm)).trans_eq (add_halves ε))

set_option maxHeartbeats 4000000 in
theorem eventually_pairs_of_gated (hc : 0 < c)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ h, Admissible n h → c ≤ s n h)
    (hmain : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ h, Admissible n h →
      dist (gated n h / ((qK K : ℝ)^n * s n h)) 1 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ h : K[X], Admissible n h →
      ∃ P Q : K[X], P.Monic ∧ P.natDegree = n ∧ Irreducible P ∧
        Q.Monic ∧ Q.natDegree = n ∧ Irreducible Q ∧ P ≠ Q ∧ Q = P + h ∧ P + Q = h := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (uniform_twins_of_gated hc hs hmain 1 (by norm_num))
  refine ⟨N, fun n hn h hadm => ?_⟩
  have hne : (twins n h).Nonempty := by
    by_contra hempty
    have hh := hN n hn h hadm
    rw [not_nonempty_iff_eq_empty.mp hempty, card_empty, Nat.cast_zero, mul_zero,
      zero_div, Real.dist_eq] at hh
    norm_num at hh
  obtain ⟨P, hp⟩ := hne
  obtain ⟨hp, hph⟩ := mem_filter.mp hp
  obtain ⟨pm, pi, pd⟩ := mem_monicIrredFinsetK_iff.mp hp
  obtain ⟨qm, qd⟩ := mem_monic_layer.mp
    (shift_mem hadm.2.1 (mem_monic_layer.mpr ⟨pm, pd⟩))
  refine ⟨P, P + h, pm, pd, pi, qm, qd, hph, ?_, rfl, ?_⟩
  · intro heq
    exact hadm.1 (add_left_cancel (show P + h = P + 0 by rw [add_zero, ← heq]))
  · rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

end
end SuperPolyChar2.Part63.MovingPrimePower

end Part63MovingPrimePower

-- Adapted for this bundle from SuperPolyChar2.Part64Definitions. See entry for licenses and changes.
section Part64Definitions
namespace SuperPolyChar2.Part64

open Polynomial Filter GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology

noncomputable section

variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
def Admissible (n : ℕ) (H : K[X]) : Prop :=
  H.Monic ∧ H.natDegree = n ∧ (qK K = 2 → (X * (X + 1) : K[X]) ∣ H)

set_option maxHeartbeats 4000000 in
def shortPrimePairs (n : ℕ) (H : K[X]) : Finset K[X] :=
  (Part46f.monics K (n - 1)).filter
    fun Q => Irreducible Q ∧ Q + H ∈ Part46f.monics K n ∧ Irreducible (Q + H)

set_option maxHeartbeats 4000000 in
def count (n : ℕ) (H : K[X]) : ℕ := (shortPrimePairs n H).card

set_option maxHeartbeats 4000000 in
def scale [CharP K 2] (n : ℕ) (H : K[X]) : ℝ :=
  (qK K : ℝ) ^ (n - 1) * Part63.movingSingular H

set_option maxHeartbeats 4000000 in
def UniformLimit (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ H : K[X], Admissible n H →
      dist ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * count n H / scale n H) 1 < ε

set_option maxHeartbeats 4000000 in
theorem witnesses_of_count_pos [CharP K 2] {n : ℕ} {H : K[X]}
    (hc : 0 < count n H) :
    ∃ P Q : K[X], P.Monic ∧ Q.Monic ∧ Irreducible P ∧ Irreducible Q ∧
      P.natDegree = n ∧ Q.natDegree = n - 1 ∧ H = P + Q := by
  obtain ⟨Q, hQ⟩ := Finset.card_pos.mp hc
  unfold shortPrimePairs at hQ
  obtain ⟨hQm, hQi, hPm, hPi⟩ := Finset.mem_filter.mp hQ
  obtain ⟨hQmo, hQd⟩ := Part46h1.mem_monic_layer.mp hQm
  obtain ⟨hPmo, hPd⟩ := Part46h1.mem_monic_layer.mp hPm
  refine ⟨Q + H, Q, hPmo, hQmo, hPi, hQi, hPd, hQd, ?_⟩
  rw [add_comm Q H, add_assoc, CharTwo.add_self_eq_zero, add_zero]

end
end SuperPolyChar2.Part64

end Part64Definitions

-- Adapted for this bundle from SuperPolyChar2.Part64PrimeReduction. See entry for licenses and changes.
section Part64PrimeReduction
namespace SuperPolyChar2.Part64

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part46f Part46h1 Part63.MovingPrimePower
open scoped Classical

noncomputable section

variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
theorem short_add_mem {n : ℕ} (hn : 0 < n) {H Q : K[X]}
    (hm : H.Monic) (hd : H.natDegree = n)
    (hQ : Q ∈ monics K (n - 1)) : Q + H ∈ monics K n := by
  obtain ⟨hq, hqd⟩ := mem_monic_layer.mp hQ
  have hlt : Q.degree < H.degree := by
    rw [degree_eq_natDegree hq.ne_zero, degree_eq_natDegree hm.ne_zero, hqd, hd]
    exact_mod_cast (Nat.sub_lt hn (by decide : 0 < (1 : ℕ)))
  rw [add_comm]
  exact mem_monic_layer.mpr
    ⟨hm.add_of_left hlt, (natDegree_add_eq_left_of_degree_lt hlt).trans hd⟩

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem gate_of_unequal_primes {n : ℕ} (hn : 0 < n) {Q H : K[X]}
    (qm : Q.Monic) (qd : Q.natDegree = n - 1) (qi : Irreducible Q)
    (pm : (Q + H).Monic) (pd : (Q + H).natDegree = n)
    (pi : Irreducible (Q + H)) : IsCoprime H Q := by
  apply IsCoprime.symm
  apply qi.coprime_iff_not_dvd.mpr
  intro hdiv
  have e := eq_of_monic_of_associated qm pm (qi.associated_of_dvd pi (dvd_add dvd_rfl hdiv))
  have hne : n - 1 ≠ n := by omega
  exact hne (qd.symm.trans ((congrArg natDegree e).trans pd))

set_option maxHeartbeats 4000000 in
theorem primeMass_sum_eq_count {n : ℕ} (hn : 0 < n) {H : K[X]}
    (hm : H.Monic) (hd : H.natDegree = n) :
    (∑ Q ∈ monics K (n - 1),
        if IsCoprime H Q then primeMass (n - 1) Q * primeMass n (Q + H) else 0) =
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * SuperPolyChar2.Part64.count n H := by
  calc
    _ = ∑ _Q ∈ shortPrimePairs n H, (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      rw [shortPrimePairs, sum_filter]
      apply sum_congr rfl
      intro Q hQ
      have hP := short_add_mem hn hm hd hQ
      by_cases hq : Irreducible Q <;> by_cases hp : Irreducible (Q + H)
      · obtain ⟨qm, qd⟩ := mem_monic_layer.mp hQ
        obtain ⟨pm, pd⟩ := mem_monic_layer.mp hP
        simp [primeMass, gate_of_unequal_primes hn qm qd hq pm pd hp, hq, hp, hP, mul_comm]
      · simp [primeMass, hq, hp]
      · simp [primeMass, hq, hp]
      · simp [primeMass, hq, hp]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, SuperPolyChar2.Part64.count, mul_comm]

end
end SuperPolyChar2.Part64

end Part64PrimeReduction

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseTwoPairPacking. See entry for licenses and changes.
section Part63S86CaseTwoPairPacking
namespace SuperPolyChar2.Part63.S86CaseTwo

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part52LocalDensity SuperPolyChar2.Part46h1
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite40x3 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def tags (K : Type*) [Field K] [Fintype K] (n z : ℕ) : Finset (Finset K[X]) :=
  (primeBand K (z+1) n).powerset.filter (fun T => (∑ P∈ T,P.natDegree)≤ n/100)

set_option maxHeartbeats 4000000 in
def tagPoly (T : Finset K[X]) : K[X] := ∏ P∈ T,P

set_option maxHeartbeats 4000000 in
def prunedLocal (h : K[X]) (L R : Finset K[X]) (f y : K[X]→ℝ)
    (D M F : K[X]) : ℝ :=
  ∏ P∈(L∪R).filter (fun P => ¬P∣D*M),
    (1-mergedHit h (leftBad h L f) (rightBad h R y) F P)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem tagMembers {n z : ℕ} {T : Finset K[X]} (hT : T ∈ tags K n z) :
    ∀ P∈ T, P.Monic ∧ Irreducible P := by
  intro P hp
  obtain ⟨d,_,hP⟩ := mem_biUnion.mp ((mem_powerset.mp (mem_filter.mp hT).1) hp)
  have H := mem_monicIrredFinsetK_iff.mp hP
  exact ⟨H.1,H.2.1⟩

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem tagPoly_monic {n z : ℕ} {T : Finset K[X]} (hT : T ∈ tags K n z) :
    (tagPoly T).Monic := monic_prod_of_monic _ _ (fun P hp => (tagMembers hT P hp).1)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem tagPoly_degree {n z : ℕ} {T : Finset K[X]} (hT : T ∈ tags K n z) :
    (tagPoly T).natDegree = ∑ P∈ T,P.natDegree := by
  unfold tagPoly
  simpa only [id_eq] using natDegree_prod_of_monic T id (fun P hp => (tagMembers hT P hp).1)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem tagPoly_support {n z : ℕ} {T : Finset K[X]} (hT : T ∈ tags K n z) :
    irredSuppK (tagPoly T) = T := irredSuppK_prod_monic_primes _ (fun P hp =>
      ⟨(tagMembers hT P hp).1,(tagMembers hT P hp).2.prime⟩)

set_option maxHeartbeats 4000000 in
private theorem pack_tags {F : K[X]} (fm : F.Monic) (z : ℕ) (u : K[X]→ℝ)
    {B : ℝ} (hB : 1≤ B) (u0 : ∀ P,0≤ u P) (uB : ∀ P,u P≤ B) :
    ∃ T∈ tags K F.natDegree z, tagPoly T∣F ∧
      (∏ P∈ irredSuppK F,u P) ≤
        B^(qK K+99)*(B^202)^T.card*(∏ P∈ primeBand K 2 z,divFactor u F P) := by
  obtain ⟨T,hTs,hTf,hTdeg,he⟩ := actual_pack_factor fm z u hB u0 uB
  refine ⟨T,mem_filter.mpr ⟨mem_powerset.mpr hTs,?_⟩,hTf,he⟩
  have H (P : K[X]) (hp : P∈ T) : P.Monic := by
    obtain ⟨d,_,hd⟩ := mem_biUnion.mp (hTs hp)
    exact (mem_monicIrredFinsetK_iff.mp hd).1
  have e := natDegree_prod_of_monic T id H
  simp only [id_eq] at e
  rwa [←e]

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem prunedLocal_nonneg (h : K[X]) (L R : Finset K[X]) (f y : K[X]→ℝ)
    (f0 : ∀ P,0≤ f P) (f1 : ∀ P,f P≤1) (y0 : ∀ P,0≤ y P) (y1 : ∀ P,y P≤1)
    (D M F : K[X]) : 0 ≤ prunedLocal h L R f y D M F := by
  apply prod_nonneg
  intro P _
  exact sub_nonneg.mpr (mergedHit_le_one (bad_left_unit L f0 f1 P).2
    (bad_right_unit R y0 y1 P).2 (fun ph => by simp [rightBad,ph]))

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem primeBand_prime {L R : ℕ} {P : K[X]} (hp : P∈ primeBand K L R) : Prime P := by
  obtain ⟨d,_,hd⟩ := mem_biUnion.mp hp
  exact (mem_monicIrredFinsetK_iff.mp hd).2.1.prime

set_option maxHeartbeats 4000000 in
theorem actual_pair_packing {n : ℕ} {h : K[X]} (hh : h.degree< n)
    (zF zY : ℕ) (f y : K[X]→ℝ) {B C : ℝ} (hB : 1≤ B) (hC : 1≤ C)
    (f0 : ∀ P,0≤ f P) (fB : ∀ P,f P≤ B) (y0 : ∀ P,0≤ y P) (yC : ∀ P,y P≤ C)
    (f1 : ∀ P∈ primeBand K 2 zF,f P≤1) (y1 : ∀ P∈ primeBand K 2 zY,y P≤1) :
    let L := primeBand K 2 zF
    let R := primeBand K 2 zY
    let f' := fun P => min 1 (f P)
    let y' := fun P => min 1 (y P)
    (∑ F : MonicDegK K n, if IsCoprime h F.val then
      (∏ P∈ irredSuppK F.val,f P)*(∏ P∈ irredSuppK (F.val+h),y P) else 0) ≤
      (B^(qK K+99)*C^(qK K+99)) *
        ∑ T ∈ tags K n zF, ∑ U ∈ tags K n zY,
          if IsCoprime (tagPoly T) (tagPoly U) then
            ((B^202)^T.card*(C^202)^U.card) *
              ∑ F ∈ compactCRTLayer n (tagPoly T) (tagPoly U) h,
                prunedLocal h L R f' y' (tagPoly T) (tagPoly U) F.val
          else 0 := by
  intro L R f' y'
  let Const := B^(qK K+99)*C^(qK K+99)
  let box (T U : Finset K[X]) (F : MonicDegK K n) :=
    if IsCoprime (tagPoly T) (tagPoly U) ∧ F∈ compactCRTLayer n (tagPoly T) (tagPoly U) h then
      ((B^202)^T.card*(C^202)^U.card) * prunedLocal h L R f' y' (tagPoly T) (tagPoly U) F.val
    else 0
  have B0 : 0≤ B := by linarith only [hB]
  have C0 : 0≤ C := by linarith only [hC]
  have fn (P : K[X]) : 0≤ f' P := le_min (by norm_num) (f0 P)
  have yn (P : K[X]) : 0≤ y' P := le_min (by norm_num) (y0 P)
  have fU (P : K[X]) : f' P≤1 := min_le_left _ _
  have yU (P : K[X]) : y' P≤1 := min_le_left _ _
  have box0 (T U : Finset K[X]) (F : MonicDegK K n) : 0 ≤ box T U F := by
    unfold box
    split
    · exact mul_nonneg (by positivity) (prunedLocal_nonneg h L R f' y' fn fU yn yU _ _ _)
    · exact le_rfl
  have lowF (F : K[X]) : (∏ P∈ L,divFactor f F P)=(∏ P∈ L,divFactor f' F P) := by
    apply prod_congr rfl
    intro P hp
    unfold divFactor
    rw [show f' P=f P from min_eq_right (f1 P hp)]
  have lowY (F : K[X]) : (∏ P∈ R,divFactor y F P)=(∏ P∈ R,divFactor y' F P) := by
    apply prod_congr rfl
    intro P hp
    unfold divFactor
    rw [show y' P=y P from min_eq_right (y1 P hp)]
  have term (F : MonicDegK K n) :
      (if IsCoprime h F.val then
        (∏ P∈ irredSuppK F.val,f P)*(∏ P∈ irredSuppK (F.val+h),y P) else 0) ≤
      Const*∑ T ∈ tags K n zF, ∑ U ∈ tags K n zY, box T U F := by
    by_cases fg : IsCoprime h F.val
    · rw [ite_eq_left fg]
      obtain ⟨T,hm,hT,HT⟩ := pack_tags F.prop.1 zF f hB f0 fB
      have mf := Part63.MovingPrimePower.shift_mem hh (mem_monic_layer.mpr F.prop)
      obtain ⟨U,um,hU,HU⟩ := pack_tags (mem_monic_layer.mp mf).1 zY y hC y0 yC
      rw [F.prop.2] at hm
      rw [(mem_monic_layer.mp mf).2] at um
      have cop := pack_coprime fg hT hU
      have mem : F ∈ compactCRTLayer n (tagPoly T) (tagPoly U) h :=
        mem_compactCRTLayer.mpr ⟨hT,hU⟩
      have loc := actual_low_factor_le (D:=tagPoly T) (M:=tagPoly U) (L:=L) (R:=R) fg
        (fun P hp => (mem_union.mp hp).elim primeBand_prime primeBand_prime) f' y' fn fU yn yU
      rw [←lowF,←lowY] at loc
      have positive : 0≤∏ P∈ irredSuppK (F.val+h),y P := prod_nonneg fun P _ => y0 P
      have HT0 : 0≤ B^(qK K+99)*(B^202)^T.card*(∏ P∈ L,divFactor f F.val P) :=
        mul_nonneg (by positivity) (prod_nonneg fun P _ => by unfold divFactor; split_ifs <;> simp [f0 P])
      calc
        _ ≤ (B^(qK K+99)*(B^202)^T.card*(∏ P∈ L,divFactor f F.val P))*
            (C^(qK K+99)*(C^202)^U.card*(∏ P∈ R,divFactor y (F.val+h) P)) :=
          mul_le_mul HT HU positive HT0
        _ = Const*(((B^202)^T.card*(C^202)^U.card)*
            ((∏ P∈ L,divFactor f F.val P)*(∏ P∈ R,divFactor y (F.val+h) P))) := by unfold Const; ring
        _ ≤ Const*box T U F := by
          rw [show box T U F = _ from ite_eq_left ⟨cop,mem⟩]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left loc (by positivity)) (by unfold Const; positivity)
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by unfold Const; positivity)
          apply (single_le_sum (fun V _ => box0 T V F) um).trans
          exact single_le_sum (fun V _ => sum_nonneg (fun W _ => box0 V W F)) hm
    · rw [ite_eq_right fg]
      exact mul_nonneg (by unfold Const; positivity) (sum_nonneg (fun T _ => sum_nonneg (fun U _ => box0 T U F)))
  apply (sum_le_sum (fun F _ => term F)).trans_eq
  rw [←mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro T _
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  by_cases cop : IsCoprime (tagPoly T) (tagPoly U)
  · rw [ite_eq_left cop]
    unfold box
    simp only [cop,true_and,←sum_filter,←mul_sum,filter_mem_eq_inter,univ_inter]
  · simp [box,cop]

end
end SuperPolyChar2.Part63.S86CaseTwo

end Part63S86CaseTwoPairPacking

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseTwoFrequencyAggregate. See entry for licenses and changes.
section Part63S86CaseTwoFrequencyAggregate
namespace SuperPolyChar2.Part63.S86CaseTwo

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open EulerRelative Part52JointBinBound Part52LocalDensity
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite40x4 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def tagMass (A : ℝ) (T : Finset K[X]) : ℝ := A^T.card * ∏ P∈ T, 1/size P

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem tagMass_nonneg {A : ℝ} (hA : 0≤ A) (T : Finset K[X]) : 0≤ tagMass A T := by
  unfold tagMass size
  positivity

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem tagFactor {n z : ℕ} {T : Finset K[X]} (hT : T∈ tags K n z) :
    (∏ P∈ T, 1/size P) = ((qK K:ℝ)^(tagPoly T).natDegree)⁻¹ := by
  simp_rw [size,one_div,←inv_pow]
  rw [prod_pow_eq_pow_sum,tagPoly_degree hT]

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem tagCoefficient {n zF zY : ℕ} {T U : Finset K[X]}
    (hT : T∈ tags K n zF) (hU : U∈ tags K n zY)
    (B C : ℝ) (deg : (tagPoly T).natDegree+(tagPoly U).natDegree≤ n) :
    ((B^202)^T.card*(C^202)^U.card)*(qK K:ℝ)^(n-((tagPoly T).natDegree+(tagPoly U).natDegree))*
      (2:ℝ)^(T.card+U.card) =
    (qK K:ℝ)^n * tagMass (2*B^202) T * tagMass (2*C^202) U := by
  let q : ℝ := qK K
  have q0 : q ≠ 0 := by dsimp [q]; exact_mod_cast Fintype.card_ne_zero (α:=K)
  let d := (tagPoly T).natDegree
  let m := (tagPoly U).natDegree
  unfold tagMass
  rw [tagFactor hT,tagFactor hU,mul_pow,mul_pow,show (2:ℝ)^(T.card+U.card)=2^T.card*2^U.card from pow_add ..]
  change (B^202)^T.card*(C^202)^U.card*q^(n-(d+m))*(2^T.card*2^U.card) =
    q^n*(2^T.card*(B^202)^T.card*(q^d)⁻¹)*(2^U.card*(C^202)^U.card*(q^m)⁻¹)
  rw [show q^n=q^(n-(d+m))*q^d*q^m by rw [←pow_add,←pow_add]; congr 1; omega]
  field_simp

set_option maxHeartbeats 4000000 in
theorem actual_frequency_bound {n zF zY : ℕ} {h : K[X]}
    (hh : h.degree< n) (h0 : h ≠ 0) (hadm : qK K = 2 → X*(X+1)∣h)
    (cut : 1000*max zF zY≤ n) (f y : K[X]→ℝ) {B C : ℝ} (hB : 1≤ B) (hC : 1≤ C)
    (f0 : ∀ P,0≤ f P) (fB : ∀ P,f P≤ B) (y0 : ∀ P,0≤ y P) (yC : ∀ P,y P≤ C)
    (f1 : ∀ P∈ primeBand K 2 zF,f P≤1) (y1 : ∀ P∈ primeBand K 2 zY,y P≤1)
    (rbud : (∑ P∈ primeBand K 2 zF ∪ primeBand K 2 zY,
      relax h (primeBand K 2 zF) (primeBand K 2 zY)
        (fun P => min 1 (f P)) (fun P => min 1 (y P)) P)≤1/4) :
    let A := 2*B^202
    let E := 2*C^202
    let K0 := (B^(qK K+99)*C^(qK K+99))*(18*(1+rate 4 1)) *
      (2*Real.exp 4)^2 * Real.exp A * Real.exp E
    (∑ F : MonicDegK K n, if IsCoprime h F.val then
      (∏ P∈ irredSuppK F.val,f P)*(∏ P∈ irredSuppK (F.val+h),y P) else 0) /
      (qK K:ℝ)^n ≤
      K0 * movingSingular h / (((zF:ℝ)+1)*((zY:ℝ)+1)) *
        (((n:ℝ)+1)/((zF:ℝ)+1))^A * (((n:ℝ)+1)/((zY:ℝ)+1))^E := by
  intro A E K0
  let L := primeBand K 2 zF
  let R := primeBand K 2 zY
  let f' := fun P => min 1 (f P)
  let y' := fun P => min 1 (y P)
  let q : ℝ := qK K
  let K1 := B^(qK K+99)*C^(qK K+99)
  let V := (18*(1+rate 4 1))*(∏ P∈ L,(1-1/size P))*
      (∏ P∈ R,(1-1/size P))*movingSingular h
  let Z := ∑ T ∈ tags K n zF, ∑ U ∈ tags K n zY,
    if IsCoprime (tagPoly T) (tagPoly U) then ((B^202)^T.card*(C^202)^U.card)*
      ∑ F ∈ compactCRTLayer n (tagPoly T) (tagPoly U) h,
        prunedLocal h L R f' y' (tagPoly T) (tagPoly U) F.val else 0
  have B0 : 0≤ B := by linarith only [hB]
  have C0 : 0≤ C := by linarith only [hC]
  have A0 : 0≤ A := by dsimp [A]; positivity
  have E0 : 0≤ E := by dsimp [E]; positivity
  have q0 : 0< q := by dsimp [q]; exact_mod_cast Fintype.card_pos (α:=K)
  have K10 : 0≤ K1 := by dsimp [K1]; positivity
  have S0 : 0≤ movingSingular h := (by norm_num : (0:ℝ)≤1/9).trans (movingSingular_ge_ninth hadm)
  have m0 (S : Finset K[X]) :
      0≤∏ P∈ S,(1-1/size P) := by
    apply prod_nonneg
    intro P hp
    have q2 : (2:ℝ)≤ q := qK_cast_ge_two
    have hP : (1:ℝ)≤ size P := one_le_pow₀ (by linarith only [q2])
    exact sub_nonneg.mpr ((div_le_one (by unfold size; positivity)).mpr hP)
  have XL (z : ℕ) : ∀ P∈ primeBand K 2 z, 2≤ P.natDegree := by
    intro P hp
    obtain ⟨d,hd,hm⟩ := mem_biUnion.mp hp
    exact (mem_monicIrredFinsetK_iff.mp hm).2.2 ▸ (mem_Icc.mp hd).1
  have V0 : 0≤ V := by
    unfold V
    have hL := m0 L
    have hR := m0 R
    unfold rate
    positivity
  have Zbound : Z ≤ q^n*V*(∑ T∈ tags K n zF,tagMass A T)*(∑ U∈ tags K n zY,tagMass E U) := by
    unfold Z
    conv_rhs =>
      rw [mul_assoc (q^n*V), sum_mul]
      simp only [mul_sum]
    apply sum_le_sum
    intro T hT
    apply sum_le_sum
    intro U hU
    by_cases cop : IsCoprime (tagPoly T) (tagPoly U)
    · rw [ite_eq_left cop]
      have dCap : (tagPoly T).natDegree≤ n/100 := (tagPoly_degree hT).trans_le (mem_filter.mp hT).2
      have mCap : (tagPoly U).natDegree≤ n/100 := (tagPoly_degree hU).trans_le (mem_filter.mp hU).2
      have bud : (tagPoly T).natDegree+(tagPoly U).natDegree+12*max zF zY≤ n := by omega
      have cert := actual_merged_sieve (tagPoly_monic hT) (tagPoly_monic hU) cop h0 hadm
        bud f' y' (fun P=> le_min (by norm_num) (f0 P)) (fun P=> min_le_left _ _)
          (fun P=> le_min (by norm_num) (y0 P)) (fun P=> min_le_left _ _) rbud
      dsimp only at cert
      rw [tagPoly_support hT,tagPoly_support hU] at cert
      have c := mul_le_mul_of_nonneg_left cert
        (show 0≤(B^202)^T.card*(C^202)^U.card by positivity)
      refine c.trans_eq ?_
      have factor := tagCoefficient hT hU B C (by omega)
      calc
        _ = (((B^202)^T.card*(C^202)^U.card) *
            q^(n-((tagPoly T).natDegree+(tagPoly U).natDegree))*(2:ℝ)^(T.card+U.card))*V := by
          unfold V
          ring
        _ = _ := by rw [factor]; dsimp only [A,E]; ring
    · rw [ite_eq_right cop]
      exact mul_nonneg (mul_nonneg (by positivity) V0)
        (mul_nonneg (tagMass_nonneg A0 _) (tagMass_nonneg E0 _))
  have subF : tags K n zF ⊆ (primeBand K (zF+1) n).powerset := filter_subset _ _
  have M_F := (sum_le_sum_of_subset_of_nonneg subF (fun T _ _ => tagMass_nonneg A0 T)).trans
    (packed_tag_euler (K:=K) (n:=n) (z:=zF) (by omega) A0)
  have subY : tags K n zY ⊆ (primeBand K (zY+1) n).powerset := filter_subset _ _
  have M_Y := (sum_le_sum_of_subset_of_nonneg subY (fun T _ _ => tagMass_nonneg E0 T)).trans
    (packed_tag_euler (K:=K) (n:=n) (z:=zY) (by omega) E0)
  have mf := degreeTwo_mertens (K:=K) zF
  have my := degreeTwo_mertens (K:=K) zY
  have w0 : (0:ℝ)≤18*(1+rate 4 1) := by unfold rate; positivity
  have Vf : V ≤ (18*(1+rate 4 1))*
      ((2*Real.exp 4/((zF:ℝ)+1))*(2*Real.exp 4/((zY:ℝ)+1)))*movingSingular h := by
    unfold V
    rw [mul_assoc (18*(1+rate 4 1))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul mf my (m0 R) (by positivity)) w0) S0
  have H := actual_pair_packing hh zF zY f y hB hC f0 fB y0 yC f1 y1
  change _≤ K1*Z at H
  apply (div_le_div_of_nonneg_right H (show 0≤ q^n by positivity)).trans
  have R_F : 0≤∑ T∈ tags K n zF,tagMass A T := sum_nonneg fun T _ => tagMass_nonneg A0 T
  have R_Y : 0≤∑ T∈ tags K n zY,tagMass E T := sum_nonneg fun T _ => tagMass_nonneg E0 T
  have ZZ := Zbound.trans (mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left Vf (show 0≤ q^n by positivity))
      M_F R_F (by positivity))
    M_Y R_Y (by positivity))
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ZZ K10) (show 0≤ q^n by positivity)).trans_eq ?_
  unfold K0 K1
  field_simp

end
end SuperPolyChar2.Part63.S86CaseTwo

end Part63S86CaseTwoFrequencyAggregate

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseTwoHeavyFrequency. See entry for licenses and changes.
section Part63S86CaseTwoHeavyFrequency
namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part52LocalDensity Part52JointBinBound
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite40x5 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def FExp : ℕ := 2*4^202
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def YExp : ℕ := 2*2^202

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def freqConst (K : Type*) [Field K] [Fintype K] : ℝ :=
  ((4:ℝ)^(qK K+99)*(2:ℝ)^(qK K+99))*(18*(1+rate 4 1)) *
    (2*Real.exp 4)^2 * Real.exp (FExp:ℝ) * Real.exp (YExp:ℝ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def freqRHS (K : Type*) [Field K] [Fintype K] [CharP K 2] (n zF zY : ℕ) (h : K[X]) : ℝ :=
  freqConst K * movingSingular h / (((zF:ℝ)+1)*((zY:ℝ)+1)) *
       (((n:ℝ)+1)/((zF:ℝ)+1))^FExp * (((n:ℝ)+1)/((zY:ℝ)+1))^YExp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def heavySmoothRegion (δ : ℝ) (n : ℕ) (F : K[X]) : Prop :=
  ((sqfullPartK F).natDegree:ℝ)≤δ*n ∧
    (2:ℝ)/5*n < ((smoothPart (δ*n) F).natDegree:ℝ)

omit [Fintype K] [CharP K 2] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem rankin_phase_support (F : K[X]) (x t : ℝ) :
    (∏ P ∈ irredSuppK F, rankinFreq x t P.natDegree) =
      (∏ P ∈ smoothSupport x F, Real.exp ((P.natDegree:ℝ)/(10*x))) *
        ∏ P ∈ irredSuppK F, freqWeight x t P.natDegree := by
  unfold rankinFreq smoothSupport
  rw [prod_mul_distrib,prod_filter]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem actual_twisted_frequency {n : ℕ} {h : K[X]} {δ : ℝ}
    (hn : 0< n) (hd : 0<δ) (hd1 : δ≤1)
    (hh : h.degree< n) (h0 : h ≠ 0) (hadm : qK K = 2 → X*(X+1)∣h) (ξ t : ℝ) :
    let zF := freqCut (δ*n) ξ
    let zY := freqCut n t
    (∑ F : MonicDegK K n, if IsCoprime h F.val then
      (∏ P∈ irredSuppK F.val,rankinFreq (δ*n) ξ P.natDegree) *
        (∏ P∈ irredSuppK (F.val+h),freqWeight n t P.natDegree) else 0) /
      (qK K:ℝ)^n ≤ freqRHS K n zF zY h := by
  intro zF zY
  let x := δ*(n:ℝ)
  let N := (n:ℝ)
  have hx : 0< x := by dsimp [x]; exact mul_pos hd (by exact_mod_cast hn)
  have hN : 0< N := by dsimp [N]; exact_mod_cast hn
  let f := fun P : K[X] => rankinFreq x ξ P.natDegree
  let y := fun P : K[X] => freqWeight N t P.natDegree
  have prop {P : K[X]} {z : ℕ} (hp : P∈ primeBand K 2 z) : P.natDegree≤ z := by
    obtain ⟨d,hd,hP⟩ := mem_biUnion.mp hp
    exact (mem_monicIrredFinsetK_iff.mp hP).2.2 ▸ (mem_Icc.mp hd).2
  have lf (P : K[X]) (hp : P∈ primeBand K 2 zF) : f P ≤ 1 :=
    (rankinFreq_small hx (prop hp)).trans (by norm_num)
  have ly (P : K[X]) (hp : P∈ primeBand K 2 zY) : y P ≤ 1 :=
    (freqWeight_small hN (prop hp)).trans (by norm_num)
  have cut : 1000*max zF zY≤ n := freqCut_degrees hd.le hd1 n ξ t
  have budget := (actual_relaxation_budget h hx hN ξ t).trans (by norm_num : (24:ℝ)/1000≤1/4)
  have H := actual_frequency_bound hh h0 hadm cut f y (B:=4) (C:=2) (by norm_num) (by norm_num)
    (fun P => rankinFreq_nonneg x ξ P.natDegree)
    (fun P => rankinFreq_le_four hx ξ P.natDegree)
    (fun P => freqWeight_nonneg N t P.natDegree)
    (fun P => freqWeight_le_two N t P.natDegree) lf ly budget
  have AF : (FExp:ℝ) = 2*4^202 := by simp only [FExp,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have AY : (YExp:ℝ) = 2*2^202 := by simp only [YExp,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  change _ ≤ freqRHS K n zF zY h
  unfold freqRHS freqConst
  rw [←Real.rpow_natCast (((n:ℝ)+1)/((zF:ℝ)+1)) FExp,
    ←Real.rpow_natCast (((n:ℝ)+1)/((zY:ℝ)+1)) YExp,AF,AY]
  exact H

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem actual_heavy_frequency {n : ℕ} {h : K[X]} {δ : ℝ}
    (hn : 0< n) (hd : 0<δ) (hd1 : δ≤1)
    (hh : h.degree< n) (h0 : h ≠ 0) (hadm : qK K = 2 → X*(X+1)∣h) (ξ t : ℝ) :
    let zF := freqCut (δ*n) ξ
    let zY := freqCut n t
    (∑ F : MonicDegK K n, if IsCoprime h F.val ∧ heavySmoothRegion δ n F.val then
      (∏ P∈ irredSuppK F.val,freqWeight (δ*n) ξ P.natDegree) *
        (∏ P∈ irredSuppK (F.val+h),freqWeight n t P.natDegree) else 0) /
      (qK K:ℝ)^n ≤
      (Real.exp (-(1:ℝ)/(25*δ))*Real.exp (1/10))*freqRHS K n zF zY h := by
  intro zF zY
  let q : ℝ := qK K
  let g := Real.exp (-(1:ℝ)/(25*δ))*Real.exp (1/10)
  let f (F : MonicDegK K n) := ∏ P∈ irredSuppK F.val,freqWeight (δ*n) ξ P.natDegree
  let r (F : MonicDegK K n) := ∏ P∈ irredSuppK (F.val+h),freqWeight n t P.natDegree
  let L (F : MonicDegK K n) :=
    if IsCoprime h F.val ∧ heavySmoothRegion δ n F.val then f F*r F else 0
  let R (F : MonicDegK K n) := if IsCoprime h F.val then
      (∏ P∈ irredSuppK F.val,rankinFreq (δ*n) ξ P.natDegree)*r F else 0
  have w (F : MonicDegK K n) : L F ≤ g*R F := by
    by_cases hg : IsCoprime h F.val
    · by_cases hb : heavySmoothRegion δ n F.val
      · simp only [L,R,hg,hb,and_self,ite_true,rankin_phase_support]
        have H := heavy_rankin F.val hn hd hb.1 hb.2
        have f0 : 0≤ f F := prod_nonneg (fun P _ => freqWeight_nonneg _ _ _)
        have r0 : 0≤ r F := prod_nonneg (fun P _ => freqWeight_nonneg _ _ _)
        have he := mul_le_mul_of_nonneg_right H (mul_nonneg f0 r0)
        rw [one_mul] at he
        apply he.trans_eq
        dsimp only [g,f]
        rw [show (10:ℝ)*δ*n=10*(δ*n) by ring]
        ring
      · simp only [L,R,hg,hb,and_false,ite_true,ite_false]
        have A : 0≤∏ P∈ irredSuppK F.val,rankinFreq (δ*n) ξ P.natDegree :=
          prod_nonneg (fun P _ => rankinFreq_nonneg _ _ _)
        have r0 : 0≤ r F := prod_nonneg (fun P _ => freqWeight_nonneg _ _ _)
        exact mul_nonneg (by dsimp [g]; positivity) (mul_nonneg A r0)
    · simp [L,R,hg]
  have S := sum_le_sum (s:=Finset.univ) (fun F _ => w F)
  rw [←mul_sum] at S
  change (∑ F,L F)/q^n ≤ g*freqRHS K n zF zY h
  apply (div_le_div_of_nonneg_right S (by dsimp [q]; positivity)).trans
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (actual_twisted_frequency hn hd hd1 hh h0 hadm ξ t)
    (by dsimp [g]; positivity)

end
end SuperPolyChar2.Part63.S86CaseTwo

end Part63S86CaseTwoHeavyFrequency

