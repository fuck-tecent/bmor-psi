import Conjectures.Goldbach.F2tChar2StrongGoldbach.Part27b2ABinPackAndRankinFq
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series05
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series07
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series09
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series11
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series14
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series15
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Linarith

private theorem normalizePolynomialLCM {L : Type*} [CommMonoidWithZero L] [NormalizedGCDMonoid L] (f g : L) :
    normalize (lcm f g) = lcm f g := normalize_lcm f g

-- Adapted for this bundle from SuperPolyChar2.Part63CompactCRTBrun. See entry for licenses and changes.
section Part63CompactCRTBrun
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical
noncomputable local instance (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

noncomputable section

variable {K : Type*} [Field K] [Fintype K]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def compactCRTLayer (n : ℕ) (A B h : K[X]) : Finset (MonicDegK K n) :=
  univ.filter fun F => A ∣ F.val ∧ B ∣ F.val + h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
@[simp] theorem mem_compactCRTLayer {n : ℕ} {A B h : K[X]} {F : MonicDegK K n} :
    F ∈ compactCRTLayer n A B h ↔ A ∣ F.val ∧ B ∣ F.val + h := by
  simp [compactCRTLayer]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_compactCRTLayer {n : ℕ} {A B : K[X]} (h : K[X])
    (ha : A ≠ 0) (hb : B ≠ 0) (hs : (lcm A B).natDegree ≤ n) :
    (compactCRTLayer n A B h).card =
      if gcd A B ∣ h then qK K ^ (n - (lcm A B).natDegree) else 0 := by
  by_cases hg : gcd A B ∣ h
  · rw [ite_eq_left hg]
    obtain ⟨u,v,he⟩ := (gcd_dvd_iff_exists A B).mp hg
    have hm : (lcm A B).Monic := by
      rw [← normalizePolynomialLCM]
      exact monic_normalize (ne_zero_of_dvd_ne_zero (mul_ne_zero ha hb) (lcm_dvd_mul A B))
    have heq : compactCRTLayer n A B h =
        (univ : Finset (MonicDegK K n)).filter
          (fun F => lcm A B ∣ 1 * F.val + A*u) := by
      ext F
      rw [mem_compactCRTLayer, mem_filter, one_mul, he, ← add_assoc]
      constructor
      · rintro ⟨hA,hB⟩
        exact ⟨mem_univ _, lcm_dvd (dvd_add hA (dvd_mul_right A u))
          ((dvd_add_left (dvd_mul_right B v)).mp hB)⟩
      · rintro ⟨_,hh⟩
        exact ⟨(dvd_add_left (dvd_mul_right A u)).mp ((dvd_lcm_left A B).trans hh),
          dvd_add ((dvd_lcm_right A B).trans hh) (dvd_mul_right B v)⟩
    rw [heq, Part33a.card_monicDegK_ap_dvd hm (isCoprime_one_left) hs]
  · rw [ite_eq_right hg, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro F hF
    obtain ⟨hA,hB⟩ := mem_compactCRTLayer.mp hF
    apply hg
    simpa using dvd_sub ((gcd_dvd_right A B).trans hB) ((gcd_dvd_left A B).trans hA)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_compactCRTLayer_coprime {n : ℕ} {A B : K[X]} (h : K[X])
    (ha : A.Monic) (hb : B.Monic) (hc : IsCoprime A B)
    (hs : A.natDegree + B.natDegree ≤ n) :
    (compactCRTLayer n A B h).card = qK K ^ (n - (A.natDegree + B.natDegree)) := by
  have he : (lcm A B).natDegree = A.natDegree + B.natDegree := by
    rw [← natDegree_mul ha.ne_zero hb.ne_zero]
    apply le_antisymm
    · exact natDegree_le_of_dvd (lcm_dvd_mul A B) (mul_ne_zero ha.ne_zero hb.ne_zero)
    · exact natDegree_le_of_dvd (hc.mul_dvd (dvd_lcm_left _ _) (dvd_lcm_right _ _))
        (ne_zero_of_dvd_ne_zero (mul_ne_zero ha.ne_zero hb.ne_zero) (lcm_dvd_mul A B))
  rw [card_compactCRTLayer h ha.ne_zero hb.ne_zero (he.trans_le hs),
    ite_eq_left (((gcd_isUnit_iff A B).mpr hc).dvd : gcd A B ∣ h), he]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compactBrun_truncated_CRT {n z' : ℕ} {D M : K[X]} (h : K[X])
    (hD : D.Monic) (hM : M.Monic)
    (budget : D.natDegree + M.natDegree + 2*z' ≤ n)
    (S T : Finset K[X]) (α β : K[X] → ℝ)
    (hs : ∀ E ∈ S, E.Monic ∧ E.natDegree ≤ z')
    (ht : ∀ G ∈ T, G.Monic ∧ G.natDegree ≤ z') :
    (∑ F ∈ compactCRTLayer n D M h,
      (∑ E ∈ S, if D * E ∣ F.val then α E else 0) *
      (∑ G ∈ T, if M * G ∣ F.val + h then β G else 0)) =
      ∑ E ∈ S, ∑ G ∈ T, if gcd (D*E) (M*G) ∣ h
        then (qK K : ℝ)^(n - (lcm (D*E) (M*G)).natDegree) * (α E * β G)
        else 0 := by
  simp_rw [sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro E hE
  rw [sum_comm]
  apply sum_congr rfl
  intro G hG
  obtain ⟨em,ed⟩ := hs E hE
  obtain ⟨gm,gd⟩ := ht G hG
  have hA := (hD.mul em).ne_zero
  have hB := (hM.mul gm).ne_zero
  have hd : (lcm (D*E) (M*G)).natDegree ≤ n := by
    have he := natDegree_le_of_dvd (lcm_dvd_mul (D*E) (M*G)) (mul_ne_zero hA hB)
    rw [natDegree_mul hA hB, natDegree_mul hD.ne_zero em.ne_zero,
      natDegree_mul hM.ne_zero gm.ne_zero] at he
    omega
  have heq : (compactCRTLayer n D M h).filter (fun F => D*E ∣ F.val ∧ M*G ∣ F.val+h) =
      compactCRTLayer n (D*E) (M*G) h := by
    ext F
    rw [mem_filter, mem_compactCRTLayer, mem_compactCRTLayer]
    exact ⟨And.right, fun p => ⟨⟨(dvd_mul_right D E).trans p.1,
      (dvd_mul_right M G).trans p.2⟩,p⟩⟩
  calc
    _ = ∑ _F ∈ compactCRTLayer n (D*E) (M*G) h, α E * β G := by
      rw [← heq, sum_filter]
      apply sum_congr rfl
      intro F _
      by_cases hl : D * E ∣ F.val <;> by_cases hr : M * G ∣ F.val + h <;>
        simp [hl, hr]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_compactCRTLayer h hA hB hd]
      split <;> simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def compactBrunHits (n : ℕ) (D M h P : K[X]) : Finset (MonicDegK K n) :=
  compactCRTLayer n (D*P) M h ∪ compactCRTLayer n D (M*P) h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compactBrun_hits_equal {n : ℕ} {D M h P : K[X]} (hp : Prime P)
    (hd : ¬ P ∣ D) (hm : ¬ P ∣ M) (hh : P ∣ h) :
    compactCRTLayer n (D*P) M h = compactCRTLayer n D (M*P) h := by
  ext F
  rw [mem_compactCRTLayer, mem_compactCRTLayer]
  constructor
  · rintro ⟨hf,hg⟩
    have hpf : P ∣ F.val := (dvd_mul_left P D).trans hf
    exact ⟨(dvd_mul_right D P).trans hf,
      (hp.coprime_iff_not_dvd.mpr hm).symm.mul_dvd hg (dvd_add hpf hh)⟩
  · rintro ⟨hf,hg⟩
    have hpg : P ∣ F.val + h := (dvd_mul_left P M).trans hg
    exact ⟨(hp.coprime_iff_not_dvd.mpr hd).symm.mul_dvd hf ((dvd_add_left hh).mp hpg),
      (dvd_mul_right M P).trans hg⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compactBrun_hits_disjoint {n : ℕ} {D M h P : K[X]} (hh : ¬ P ∣ h) :
    Disjoint (compactCRTLayer n (D*P) M h) (compactCRTLayer n D (M*P) h) := by
  apply disjoint_left.mpr
  intro F hF hG
  have hf : P ∣ F.val := (dvd_mul_left P D).trans (mem_compactCRTLayer.mp hF).1
  have hg : P ∣ F.val+h := (dvd_mul_left P M).trans (mem_compactCRTLayer.mp hG).2
  exact hh ((dvd_add_right hf).mp hg)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_compactBrunHits {n : ℕ} {D M h P : K[X]}
    (hD : D.Monic) (hM : M.Monic) (hP : P.Monic) (hp : Prime P)
    (hc : IsCoprime D M) (hu : IsCoprime (D*M) h)
    (budget : D.natDegree + M.natDegree + P.natDegree ≤ n) :
    (compactBrunHits n D M h P).card = (if P ∣ D*M*h then 1 else 2) *
      qK K ^ (n - (D.natDegree + M.natDegree + P.natDegree)) := by
  have hL (hm : ¬ P ∣ M) : (compactCRTLayer n (D*P) M h).card =
      qK K ^ (n - (D.natDegree + M.natDegree + P.natDegree)) := by
    have he : (D*P).natDegree + M.natDegree = D.natDegree + M.natDegree + P.natDegree := by
      rw [natDegree_mul hD.ne_zero hP.ne_zero, add_right_comm]
    rw [card_compactCRTLayer_coprime h (hD.mul hP) hM
      (hc.mul_left (hp.coprime_iff_not_dvd.mpr hm)) (he.trans_le budget), he]
  have hR (hd : ¬ P ∣ D) : (compactCRTLayer n D (M*P) h).card =
      qK K ^ (n - (D.natDegree + M.natDegree + P.natDegree)) := by
    have he : D.natDegree + (M*P).natDegree = D.natDegree + M.natDegree + P.natDegree := by
      rw [natDegree_mul hM.ne_zero hP.ne_zero, add_assoc]
    rw [card_compactCRTLayer_coprime h hD (hM.mul hP)
      (hc.mul_right (hp.coprime_iff_not_dvd.mpr hd).symm) (he.trans_le budget), he]
  unfold compactBrunHits
  by_cases hd : P ∣ D
  · have hm : ¬ P ∣ M := fun hm => hp.not_isUnit (hc.isUnit_of_dvd' hd hm)
    have hh : ¬ P ∣ h := fun hh => hp.not_isUnit (hu.isUnit_of_dvd' (dvd_mul_of_dvd_left hd M) hh)
    have he : compactCRTLayer n D (M*P) h = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro F hF
      obtain ⟨hf,hg⟩ := mem_compactCRTLayer.mp hF
      exact hh ((dvd_add_right (hd.trans hf)).mp ((dvd_mul_left P M).trans hg))
    rw [he, union_empty, hL hm, ite_eq_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd M) h),
      one_mul]
  by_cases hm : P ∣ M
  · have hh : ¬ P ∣ h := fun hh => hp.not_isUnit (hu.isUnit_of_dvd' (dvd_mul_of_dvd_right hm D) hh)
    have he : compactCRTLayer n (D*P) M h = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro F hF
      obtain ⟨hf,hg⟩ := mem_compactCRTLayer.mp hF
      exact hh ((dvd_add_right ((dvd_mul_left P D).trans hf)).mp (hm.trans hg))
    rw [he, empty_union, hR hd, ite_eq_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hm D) h),
      one_mul]
  by_cases hh : P ∣ h
  · rw [compactBrun_hits_equal hp hd hm hh, union_idempotent, hR hd,
      ite_eq_left (dvd_mul_of_dvd_right hh (D*M)), one_mul]
  have hne : ¬ P ∣ D*M*h := fun h0 => (hp.dvd_or_dvd h0).elim
    (fun h1 => (hp.dvd_or_dvd h1).elim hd hm) hh
  rw [card_union_of_disjoint (compactBrun_hits_disjoint hh), hL hm, hR hd, ite_eq_right hne, two_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compactBrun_telescope (D M A B : ℝ) :
    (1-D) + D*(1-M) + D*M*(1-A) + D*M*A*(1-B) + D*M*A*B = 1 := by
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compactBrun_reindex_slack {i j e n u s : ℕ}
    (h₁ : i ≤ j + 6*u^4) (h₂ : j ≤ i + 6*u^4) (he : 30*u^4 ≤ e)
    (hi : 2*i + 2*s ≤ n) (hj : 2*j + 2*s ≤ n) (hs : 2*e ≤ s)
    (hei : e ≤ i) (hej : e ≤ j) :
    i-e + 24*u^4 ≤ j ∧ j-e + 24*u^4 ≤ i ∧
    j + 24*u^4 ≤ i+e ∧ i + 24*u^4 ≤ j+e ∧
    2*(i+e) + s ≤ n ∧ 2*(j+e) + s ≤ n ∧ i+j+2*e ≤ n := by
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compactBrun_seam_card (S : Finset (ℕ × ℕ)) (n u : ℕ)
    (hs : ∀ p ∈ S, p.1 ≤ n ∧ p.1 ≤ p.2 + 6*u^4 ∧ p.2 ≤ p.1 + 6*u^4) :
    S.card ≤ (n+1) * (12*u^4+1) := by
  let f : ℕ × ℕ → ℕ × ℕ := fun p => (p.1,p.2+6*u^4-p.1)
  have hle : S.card ≤ ((range (n+1)) ×ˢ range (12*u^4+1)).card := by
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨hn,h₁,h₂⟩ := hs p hp
      simp only [mem_coe, mem_product, mem_range, f]
      omega
    · intro p hp r hr hh
      obtain ⟨_,h₁,_⟩ := hs p hp
      obtain ⟨_,h₂,_⟩ := hs r hr
      have eq₁ := congrArg Prod.fst hh
      change p.1 = r.1 at eq₁
      have eq₂ : p.2+6*u^4-p.1 = r.2+6*u^4-r.1 := congrArg Prod.snd hh
      exact Prod.ext eq₁ (by omega)
  simpa only [card_product, card_range] using hle

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compactBrun_seam_sum (S : Finset (ℕ × ℕ)) {n u : ℕ}
    (hn : 1 ≤ n) (hu : 1 ≤ u)
    (hs : ∀ p ∈ S, p.1 ≤ n ∧ p.1 ≤ p.2 + 6*u^4 ∧ p.2 ≤ p.1 + 6*u^4)
    (f : ℕ × ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ p ∈ S, |f p| ≤ C * (u:ℝ)^28 / (n:ℝ)^4) :
    (∑ p ∈ S, |f p|) ≤ 26 * C * (u:ℝ)^32 / (n:ℝ)^3 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hu4 : 1 ≤ u^4 := Nat.one_le_pow 4 u hu
  have hcard : (S.card : ℝ) ≤ (2*(n:ℝ)) * (13*(u:ℝ)^4) := by
    exact_mod_cast (compactBrun_seam_card S n u hs).trans
      (Nat.mul_le_mul (show n+1 ≤ 2*n by omega) (show 12*u^4+1 ≤ 13*u^4 by omega))
  calc
    _ ≤ ∑ _p ∈ S, C * (u:ℝ)^28 / (n:ℝ)^4 := sum_le_sum hf
    _ = S.card * (C * (u:ℝ)^28 / (n:ℝ)^4) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2*n * (13*(u:ℝ)^4) * (C * (u:ℝ)^28 / (n:ℝ)^4) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by field_simp; ring

section BrunTail
variable {ι : Type*} [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def compactBrunJoint (I : Finset ι) (a b c : ι → ℝ) (S T : Finset ι) : ℝ :=
  ∏ p ∈ I, if p ∈ S then (if p ∈ T then c p else a p)
    else (if p ∈ T then b p else 1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem compactBrun_select_prod (I : Finset ι) (a b : ι → ℝ) :
    (∑ S ∈ I.powerset, ∏ p ∈ I, if p ∈ S then a p else b p) =
      ∏ p ∈ I, (a p + b p) := by
  rw [prod_add]
  apply sum_congr rfl
  intro S hs
  have hsub := mem_powerset.mp hs
  have he : I.filter (fun p => p ∉ S) = I \ S := by ext; simp
  rw [prod_ite, filter_mem_eq_inter, inter_eq_right.mpr hsub, he]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compactBrun_full_model (I : Finset ι) (a b c : ι → ℝ) :
    (∑ S ∈ I.powerset, ∑ T ∈ I.powerset, compactBrunJoint I a b c S T) =
      ∏ p ∈ I, (c p + a p + (b p + 1)) := by
  rw [← compactBrun_select_prod I (fun p => c p + a p) (fun p => b p + 1)]
  apply sum_congr rfl
  intro S _
  let f := fun p => if p ∈ S then c p else b p
  let g := fun p => if p ∈ S then a p else (1:ℝ)
  calc
    _ = ∑ T ∈ I.powerset, ∏ p ∈ I, if p ∈ T then f p else g p := by
      apply sum_congr rfl
      intro T _
      apply prod_congr rfl
      intro p _
      by_cases hs : p ∈ S <;> by_cases ht : p ∈ T <;> simp [hs, ht, f, g]
    _ = _ := by
      rw [compactBrun_select_prod]
      apply prod_congr rfl
      intro p _
      by_cases hs : p ∈ S <;> simp [hs, f, g]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem compactBrun_rankin_left (I : Finset ι) (a b c : ι → ℝ)
    {ℓ : ι → ℝ} (hb : ∀ p ∈ I, |a p| ≤ ℓ p ∧ |b p| ≤ ℓ p ∧ |c p| ≤ ℓ p) :
    (∑ S ∈ I.powerset, ∑ T ∈ I.powerset,
      (16:ℝ)^S.card * |compactBrunJoint I a b c S T|) ≤
      Real.exp (33 * ∑ p ∈ I, ℓ p) := by
  let a' := fun p => 16 * |a p|
  let b' := fun p => |b p|
  let c' := fun p => 16 * |c p|
  calc
    _ = ∑ S ∈ I.powerset, ∑ T ∈ I.powerset, compactBrunJoint I a' b' c' S T := by
      apply sum_congr rfl
      intro S hs
      apply sum_congr rfl
      intro T _
      have hr : (16:ℝ)^S.card = ∏ p ∈ I, if p ∈ S then (16:ℝ) else 1 := by
        rw [prod_ite_mem I S (fun _ => (16:ℝ)), inter_eq_right.mpr (mem_powerset.mp hs),
          prod_const]
      unfold compactBrunJoint
      rw [hr, abs_prod, ← prod_mul_distrib]
      apply prod_congr rfl
      intro p _
      by_cases hs' : p ∈ S <;> by_cases ht : p ∈ T <;> simp [hs', ht, a', b', c']
    _ ≤ _ := by
      rw [compactBrun_full_model, mul_sum, Real.exp_sum]
      refine prod_le_prod₀ (fun p _ => ?_) (fun p hp => ?_)
      · dsimp [a', b', c']
        positivity
      · obtain ⟨ha,hb',hc⟩ := hb p hp
        dsimp [a',b',c']
        linarith only [ha, hb', hc, Real.add_one_le_exp (33 * ℓ p)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem compactBrun_rankin_right (I : Finset ι) (a b c : ι → ℝ)
    {ℓ : ι → ℝ} (hb : ∀ p ∈ I, |a p| ≤ ℓ p ∧ |b p| ≤ ℓ p ∧ |c p| ≤ ℓ p) :
    (∑ S ∈ I.powerset, ∑ T ∈ I.powerset,
      (16:ℝ)^T.card * |compactBrunJoint I a b c S T|) ≤
      Real.exp (33 * ∑ p ∈ I, ℓ p) := by
  rw [sum_comm]
  apply le_trans _ (compactBrun_rankin_left I b a c
    (ℓ := ℓ) (fun p hp => ⟨(hb p hp).2.1,(hb p hp).1,(hb p hp).2.2⟩))
  apply le_of_eq
  apply sum_congr rfl
  intro T _
  apply sum_congr rfl
  intro S _
  have he : compactBrunJoint I a b c S T = compactBrunJoint I b a c T S := by
    apply prod_congr rfl
    intro p _
    by_cases hs : p ∈ S <;> by_cases ht : p ∈ T <;> simp [hs, ht]
  rw [he]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def compactBrunTrunc (I : Finset ι) (R : ℕ) (a b c : ι → ℝ) : ℝ :=
  ∑ S ∈ I.powerset, ∑ T ∈ I.powerset,
    if S.card ≤ R ∧ T.card ≤ R then compactBrunJoint I a b c S T else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compactBrun_rankin_tail (I : Finset ι) (R : ℕ) (a b c : ι → ℝ)
    {ℓ : ι → ℝ} (hb : ∀ p ∈ I, |a p| ≤ ℓ p ∧ |b p| ≤ ℓ p ∧ |c p| ≤ ℓ p) :
    (16:ℝ)^R * |compactBrunTrunc I R a b c -
      ∏ p ∈ I, (c p + a p + (b p + 1))| ≤
        2 * Real.exp (33 * ∑ p ∈ I, ℓ p) := by
  rw [← compactBrun_full_model]
  let J := compactBrunJoint I a b c
  let E := fun S T => (if S.card ≤ R ∧ T.card ≤ R then J S T else 0) - J S T
  have he : compactBrunTrunc I R a b c -
      (∑ S ∈ I.powerset, ∑ T ∈ I.powerset, J S T) =
      (∑ S ∈ I.powerset, ∑ T ∈ I.powerset, E S T) := by
    simp only [compactBrunTrunc, E, J, sum_sub_distrib]
  rw [he]
  have hp : 0 ≤ (16:ℝ)^R := by positivity
  calc
    _ ≤ (16:ℝ)^R * ∑ S ∈ I.powerset, ∑ T ∈ I.powerset, |E S T| :=
      mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
        (sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _))) hp
    _ ≤ ∑ S ∈ I.powerset, ∑ T ∈ I.powerset,
        ((16:ℝ)^S.card * |J S T| + (16:ℝ)^T.card * |J S T|) := by
      simp_rw [mul_sum]
      apply sum_le_sum
      intro S _
      apply sum_le_sum
      intro T _
      by_cases h : S.card ≤ R ∧ T.card ≤ R
      · simp only [E, ite_eq_left h, sub_self, abs_zero, mul_zero]
        positivity
      · simp only [E, ite_eq_right h, zero_sub, abs_neg]
        rw [← add_mul]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        rcases le_total S.card R with hS | hS
        · exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16)
            (show R ≤ T.card by omega)).trans (le_add_of_nonneg_left (by positivity))
        · exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16) hS).trans
            (le_add_of_nonneg_right (by positivity))
    _ ≤ _ := by
      simp only [sum_add_distrib, two_mul]
      exact add_le_add (compactBrun_rankin_left I a b c hb) (compactBrun_rankin_right I a b c hb)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compactBrun_tail_pow63 (I : Finset ι) (a b c : ι → ℝ)
    {ℓ : ι → ℝ} (hb : ∀ p ∈ I, |a p| ≤ ℓ p ∧ |b p| ≤ ℓ p ∧ |c p| ≤ ℓ p)
    {n u : ℕ} (hn : 1 ≤ n) (hu : n ≤ 2^u)
    (hm : ∑ p ∈ I, ℓ p ≤ Real.log (n:ℝ) + 1) :
    |compactBrunTrunc I (24*u) a b c - ∏ p ∈ I, (c p + a p + (b p + 1))| ≤
      2 * Real.exp 33 / (n:ℝ)^63 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : (n:ℝ)^96 ≤ (16:ℝ)^(24*u) := by
    calc
      _ ≤ ((2:ℝ)^u)^96 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hu) _
      _ = _ := by
        rw [show (16:ℝ) = 2^4 by norm_num, ← pow_mul, ← pow_mul, show u*96 = 4*(24*u) by omega]
  have he : Real.exp (33 * ∑ p ∈ I, ℓ p) ≤ (n:ℝ)^33 * Real.exp 33 := by
    calc
      _ ≤ Real.exp (33 * Real.log (n:ℝ) + 33) :=
        Real.exp_le_exp.mpr (by linarith only [hm])
      _ = _ := by
        rw [Real.exp_add, show (33:ℝ) = ((33:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hn']
  refine (le_div_iff₀ (pow_pos hn' 63)).mpr ?_
  refine (mul_le_mul_iff_left₀ (pow_pos hn' 33)).mp ?_
  rw [mul_assoc, ← pow_add, show 63 + 33 = 96 by decide, mul_comm _ ((n:ℝ)^96)]
  calc
    _ ≤ (16:ℝ)^(24*u) * |compactBrunTrunc I (24*u) a b c -
        ∏ p ∈ I, (c p + a p + (b p + 1))| := mul_le_mul_of_nonneg_right hr (abs_nonneg _)
    _ ≤ 2 * Real.exp (33 * ∑ p ∈ I, ℓ p) := compactBrun_rankin_tail I _ a b c hb
    _ ≤ 2 * ((n:ℝ)^33 * Real.exp 33) := by linarith only [he]
    _ = _ := by ac_rfl

end BrunTail

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def compactBrunNorm (p : K[X]) : ℝ := 1 / (qK K : ℝ)^p.natDegree

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compactBrun_band_mass [CharP K 2] (I : Finset K[X]) {n : ℕ}
    (hn : 1 ≤ n) (hI : I ⊆ smoothPrimesK K n) :
    ∑ p ∈ I, compactBrunNorm p ≤ Real.log (n:ℝ) + 1 := by
  have hq : (0:ℝ) < qK K := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  calc
    _ ≤ ∑ p ∈ smoothPrimesK K n, compactBrunNorm p :=
      sum_le_sum_of_subset_of_nonneg hI (fun p _ _ => by unfold compactBrunNorm; positivity)
    _ = ∑ d ∈ Icc 1 n, ∑ p ∈ monicIrredFinsetK K d, compactBrunNorm p := by
      unfold smoothPrimesK
      exact sum_biUnion (fun _ _ _ _ hne => by
        rw [Function.onFun, disjoint_left]
        intro p h₁ h₂
        exact hne ((mem_monicIrredFinsetK_iff.mp h₁).2.2.symm.trans
          (mem_monicIrredFinsetK_iff.mp h₂).2.2))
    _ ≤ ∑ d ∈ Icc 1 n, (1:ℝ) / d := by
      apply sum_le_sum
      intro d hd
      have hpos := (mem_Icc.mp hd).1
      have hd' : (0:ℝ) < d := by exact_mod_cast hpos
      have hup : (d:ℝ) * Iq K d ≤ (qK K : ℝ)^d := by exact_mod_cast Iq_upper_bound (K := K) hpos
      have he (p : K[X]) (hp : p ∈ monicIrredFinsetK K d) :
          compactBrunNorm p = 1 / (qK K : ℝ)^d := by
        rw [compactBrunNorm, (mem_monicIrredFinsetK_iff.mp hp).2.2]
      rw [sum_congr rfl he, sum_const, nsmul_eq_mul]
      change (Iq K d : ℝ) * (1 / (qK K : ℝ)^d) ≤ 1 / d
      field_simp
      linarith only [hup]
    _ ≤ _ := by simpa using Part32c.sum_inv_Icc_le_log le_rfl hn

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def compactBrunSingle (A p : K[X]) : ℝ := if p ∣ A then 0 else -compactBrunNorm p

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def compactBrunBoth (h p : K[X]) : ℝ := if p ∣ h then compactBrunNorm p else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compactBrun_local_factor {D M h p : K[X]} (hp : Prime p)
    (hc : IsCoprime D M) (hu : IsCoprime (D*M) h) :
    compactBrunBoth h p + compactBrunSingle M p + (compactBrunSingle D p + 1) =
      1 - (if p ∣ D*M*h then 1 else 2) * compactBrunNorm p := by
  have hd : p ∣ D * M * h ↔ (p ∣ D ∨ p ∣ M) ∨ p ∣ h := by rw [hp.dvd_mul, hp.dvd_mul]
  unfold compactBrunBoth compactBrunSingle
  by_cases hD : p ∣ D
  · have hM : ¬ p ∣ M := fun hM => hp.not_isUnit (hc.isUnit_of_dvd' hD hM)
    have hh : ¬ p ∣ h := fun hh => hp.not_isUnit (hu.isUnit_of_dvd' (dvd_mul_of_dvd_left hD M) hh)
    simp [hd,hD,hM,hh]; ring
  by_cases hM : p ∣ M
  · have hh : ¬ p ∣ h := fun hh => hp.not_isUnit (hu.isUnit_of_dvd' (dvd_mul_of_dvd_right hM D) hh)
    simp [hd,hD,hM,hh]; ring
  by_cases hh : p ∣ h <;> simp [hd,hD,hM,hh] <;> ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compactBrun_model_tail [CharP K 2] {D M h : K[X]}
    (hc : IsCoprime D M) (hu : IsCoprime (D*M) h)
    (I : Finset K[X]) {n u : ℕ} (hn : 1 ≤ n) (hut : n ≤ 2^u)
    (hI : I ⊆ smoothPrimesK K n) :
    |compactBrunTrunc I (24*u) (compactBrunSingle M) (compactBrunSingle D)
        (compactBrunBoth h) -
      ∏ p ∈ I, (1 - (if p ∣ D*M*h then 1 else 2) * compactBrunNorm p)| ≤
        2 * Real.exp 33 / (n:ℝ)^63 := by
  have he (p : K[X]) (hp : p ∈ I) :
      compactBrunBoth h p + compactBrunSingle M p + (compactBrunSingle D p + 1) =
        1 - (if p ∣ D*M*h then 1 else 2) * compactBrunNorm p :=
    compactBrun_local_factor
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp (mem_smoothPrimesK_iff.mp (hI hp)).2.1)
      hc hu
  rw [← prod_congr rfl he]
  refine compactBrun_tail_pow63 I _ _ _ ?_ hn hut (compactBrun_band_mass I hn hI)
  intro p _
  have hb : 0 ≤ compactBrunNorm p := by unfold compactBrunNorm; positivity
  unfold compactBrunSingle compactBrunBoth
  split_ifs <;> simp [abs_of_nonneg hb, hb]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def compactBrunCompatible (D M h : K[X]) (S T : Finset K[X]) : Prop :=
  (∀ p ∈ S, ¬ p ∣ M) ∧ (∀ p ∈ T, ¬ p ∣ D) ∧ (∀ p ∈ S ∩ T, p ∣ h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem compactBrunJoint_zero {I S T : Finset K[X]} {D M h : K[X]}
    (hs : S ⊆ I) (ht : T ⊆ I)
    (hp : ∀ p ∈ I, Prime p) (hu : IsCoprime (D*M) h)
    (hbad : ¬ compactBrunCompatible D M h S T) :
    compactBrunJoint I (compactBrunSingle M) (compactBrunSingle D) (compactBrunBoth h) S T = 0 := by
  by_contra hne
  have hn (p : K[X]) (hi : p ∈ I) :
      (if p ∈ S then (if p ∈ T then compactBrunBoth h p else compactBrunSingle M p)
        else (if p ∈ T then compactBrunSingle D p else 1)) ≠ 0 :=
    fun he => hne (prod_eq_zero hi he)
  apply hbad
  refine ⟨?_,?_,?_⟩
  · intro p hS hm
    have hh : ¬ p ∣ h := fun hd =>
      (hp p (hs hS)).not_isUnit (hu.isUnit_of_dvd' (dvd_mul_of_dvd_right hm D) hd)
    apply hn p (hs hS)
    simp [hS,compactBrunBoth,compactBrunSingle,hm,hh]
  · intro p hT hd
    have hh : ¬ p ∣ h := fun he =>
      (hp p (ht hT)).not_isUnit (hu.isUnit_of_dvd' (dvd_mul_of_dvd_left hd M) he)
    apply hn p (ht hT)
    simp [hT,compactBrunBoth,compactBrunSingle,hd,hh]
  · intro p hST
    obtain ⟨hS,hT⟩ := mem_inter.mp hST
    by_contra hh
    apply hn p (hs hS)
    simp [hS,hT,compactBrunBoth,hh]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem compactBrunJoint_eval {I S T : Finset K[X]} {D M h : K[X]}
    (hs : S ⊆ I) (ht : T ⊆ I)
    (hok : compactBrunCompatible D M h S T) :
    compactBrunJoint I (compactBrunSingle M) (compactBrunSingle D) (compactBrunBoth h) S T =
      (-1:ℝ)^S.card * (-1:ℝ)^T.card *
        (1 / (qK K : ℝ)^(∑ p ∈ S ∪ T, p.natDegree)) := by
  calc
    _ = ∏ p ∈ I, ((if p ∈ S then (-1:ℝ) else 1) * (if p ∈ T then (-1:ℝ) else 1) *
        (if p ∈ S ∪ T then compactBrunNorm p else 1)) := by
      apply prod_congr rfl
      intro p _
      by_cases hS : p ∈ S
      · by_cases hT : p ∈ T
        · have hh := hok.2.2 p (mem_inter.mpr ⟨hS,hT⟩)
          simp [hS,hT,compactBrunBoth,hh]
        · simp [hS,hT,compactBrunSingle,hok.1 p hS]
      · by_cases hT : p ∈ T
        · simp [hS,hT,compactBrunSingle,hok.2.1 p hT]
        · simp [hS,hT]
    _ = _ := by
      rw [prod_mul_distrib, prod_mul_distrib,
        prod_ite_mem I S (fun _ => (-1:ℝ)), prod_ite_mem I T (fun _ => (-1:ℝ)),
        prod_ite_mem I (S ∪ T) compactBrunNorm, inter_eq_right.mpr hs, inter_eq_right.mpr ht,
        inter_eq_right.mpr (union_subset hs ht), prod_const, prod_const]
      simp only [compactBrunNorm, prod_div_distrib, prod_const_one, prod_pow_eq_pow_sum]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem compactBrun_layer_empty {I S T : Finset K[X]} {D M h : K[X]} {n : ℕ}
    (hs : S ⊆ I) (ht : T ⊆ I)
    (hp : ∀ p ∈ I, Prime p) (hu : IsCoprime (D*M) h)
    (hbad : ¬ compactBrunCompatible D M h S T) :
    compactCRTLayer n (D * ∏ p ∈ S, p) (M * ∏ p ∈ T, p) h = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro F hF
  obtain ⟨hl,hr⟩ := mem_compactCRTLayer.mp hF
  have hl' (p) (hm : p ∈ S) : p ∣ F.val :=
    (dvd_mul_of_dvd_right (dvd_prod_of_mem (fun p => p) hm) D).trans hl
  have hr' (p) (hm : p ∈ T) : p ∣ F.val+h :=
    (dvd_mul_of_dvd_right (dvd_prod_of_mem (fun p => p) hm) M).trans hr
  apply hbad
  refine ⟨?_,?_,?_⟩
  · intro p hS hm
    have hg := (hm.trans (dvd_mul_right _ _)).trans hr
    exact (hp p (hs hS)).not_isUnit
      (hu.isUnit_of_dvd' (dvd_mul_of_dvd_right hm D) ((dvd_add_right (hl' p hS)).mp hg))
  · intro p hT hd
    have hf := (hd.trans (dvd_mul_right _ _)).trans hl
    exact (hp p (ht hT)).not_isUnit
      (hu.isUnit_of_dvd' (dvd_mul_of_dvd_left hd M) ((dvd_add_right hf).mp (hr' p hT)))
  · intro p hST
    obtain ⟨hS,hT⟩ := mem_inter.mp hST
    exact (dvd_add_right (hl' p hS)).mp (hr' p hT)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem compactBrun_layer_erase {I S T : Finset K[X]} {D M h : K[X]} {n : ℕ}
    (hs : S ⊆ I) (ht : T ⊆ I)
    (hm : ∀ p ∈ I, p.Monic) (hp : ∀ p ∈ I, Prime p)
    (hok : compactBrunCompatible D M h S T) :
    compactCRTLayer n (D * ∏ p ∈ S, p) (M * ∏ p ∈ T, p) h =
      compactCRTLayer n (D * ∏ p ∈ S, p) (M * ∏ p ∈ T \ S, p) h := by
  have hmon (p) (h : p ∈ T ∩ S) := hm p (ht (mem_inter.mp h).1)
  have hpr (p) (h : p ∈ T ∩ S) := hp p (ht (mem_inter.mp h).1)
  have hde : M * (∏ p ∈ T, p) = (∏ p ∈ T ∩ S, p) * (M * ∏ p ∈ T \ S, p) := by
    rw [← prod_inter_mul_prod_sdiff T S (fun p => p)]
    ac_rfl
  rw [hde]
  ext F
  rw [mem_compactCRTLayer,mem_compactCRTLayer]
  constructor
  · exact fun hx => ⟨hx.1, (dvd_mul_left _ _).trans hx.2⟩
  rintro ⟨hf,hg⟩
  refine ⟨hf, IsCoprime.mul_dvd ?_ ?_ hg⟩
  · apply IsCoprime.prod_left
    intro p hTS
    obtain ⟨hT,hS⟩ := mem_inter.mp hTS
    have hx := hpr p hTS
    apply (hx.coprime_iff_not_dvd.mpr (hok.1 p hS)).mul_right
    apply IsCoprime.prod_right
    intro r hr
    obtain ⟨hrT,hrS⟩ := mem_sdiff.mp hr
    apply hx.coprime_iff_not_dvd.mpr
    intro hpr'
    have he := monic_prime_dvd_prime_eq (hm p (hs hS)) (hm r (ht hrT)) hx (hp r (ht hrT)) hpr'
    exact hrS (he ▸ hS)
  · refine (prod_monic_primes_dvd_iff_K hmon hpr _).mpr ?_
    intro p hTS
    obtain ⟨hT,hS⟩ := mem_inter.mp hTS
    exact dvd_add ((dvd_mul_of_dvd_right (dvd_prod_of_mem (fun p => p) hS) D).trans hf)
      (hok.2.2 p (mem_inter.mpr ⟨hS,hT⟩))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem compactBrun_layer_card {I S T : Finset K[X]} {D M h : K[X]} {n : ℕ}
    (hD : D.Monic) (hM : M.Monic) (hc : IsCoprime D M)
    (hs : S ⊆ I) (ht : T ⊆ I)
    (hm : ∀ p ∈ I, p.Monic) (hp : ∀ p ∈ I, Prime p)
    (hok : compactBrunCompatible D M h S T)
    (hdeg : D.natDegree + M.natDegree + (∑ p ∈ S ∪ T, p.natDegree) ≤ n) :
    (compactCRTLayer n (D * ∏ p ∈ S, p) (M * ∏ p ∈ T, p) h).card =
      qK K ^ (n - (D.natDegree + M.natDegree + (∑ p ∈ S ∪ T, p.natDegree))) := by
  rw [compactBrun_layer_erase hs ht hm hp hok]
  have hsm (p) (h : p ∈ S) := hm p (hs h)
  have htm (p) (h : p ∈ T \ S) := hm p (ht (mem_sdiff.mp h).1)
  have hS := monic_prod_of_monic S (fun p => p) hsm
  have hT := monic_prod_of_monic (T \ S) (fun p => p) htm
  have hc' : IsCoprime (D * ∏ p ∈ S, p) (M * ∏ p ∈ T \ S, p) := by
    apply IsCoprime.mul_left
    · apply hc.mul_right
      apply IsCoprime.prod_right
      intro p hpt
      have hT' := (mem_sdiff.mp hpt).1
      exact ((hp p (ht hT')).coprime_iff_not_dvd.mpr (hok.2.1 p hT')).symm
    apply IsCoprime.prod_left
    intro p hps
    have hpr := hp p (hs hps)
    apply (hpr.coprime_iff_not_dvd.mpr (hok.1 p hps)).mul_right
    apply IsCoprime.prod_right
    intro r hr
    obtain ⟨hrT,hrS⟩ := mem_sdiff.mp hr
    apply hpr.coprime_iff_not_dvd.mpr
    intro hdiv
    have he := monic_prime_dvd_prime_eq (hsm p hps) (htm r hr) hpr (hp r (ht hrT)) hdiv
    exact hrS (he ▸ hps)
  have he : (D * ∏ p ∈ S, p).natDegree + (M * ∏ p ∈ T \ S, p).natDegree =
      D.natDegree + M.natDegree + (∑ p ∈ S ∪ T, p.natDegree) := by
    rw [natDegree_mul hD.ne_zero hS.ne_zero, natDegree_mul hM.ne_zero hT.ne_zero,
      natDegree_prod_of_monic S (fun p => p) hsm,
      natDegree_prod_of_monic (T \ S) (fun p => p) htm,
      ← union_sdiff_self_eq_union (s := S) (t := T), sum_union disjoint_sdiff]
    ac_rfl
  rw [card_compactCRTLayer_coprime h (hD.mul hS) (hM.mul hT) hc' (he.trans_le hdeg), he]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compactBrun_monomial {I S T : Finset K[X]} {D M h : K[X]} {n : ℕ}
    (hD : D.Monic) (hM : M.Monic) (hc : IsCoprime D M) (hu : IsCoprime (D*M) h)
    (hs : S ⊆ I) (ht : T ⊆ I)
    (hm : ∀ p ∈ I, p.Monic) (hp : ∀ p ∈ I, Prime p)
    (hdeg : D.natDegree + M.natDegree + (∑ p ∈ S ∪ T, p.natDegree) ≤ n) :
    ((compactCRTLayer n (D * ∏ p ∈ S, p) (M * ∏ p ∈ T, p) h).card : ℝ) *
      ((-1:ℝ)^S.card * (-1:ℝ)^T.card) =
      (compactCRTLayer n D M h).card *
        compactBrunJoint I (compactBrunSingle M) (compactBrunSingle D) (compactBrunBoth h) S T := by
  by_cases hok : compactBrunCompatible D M h S T
  · rw [compactBrunJoint_eval hs ht hok, compactBrun_layer_card hD hM hc hs ht hm hp hok hdeg,
      card_compactCRTLayer_coprime h hD hM hc (by omega)]
    push_cast
    let d := D.natDegree + M.natDegree
    let k := ∑ p ∈ S ∪ T, p.natDegree
    have he : (qK K:ℝ)^(n - d) = (qK K:ℝ)^(n - (d+k)) * (qK K:ℝ)^k := by
      rw [← pow_add, show n - (d+k) + k = n - d by dsimp [d,k]; omega]
    rw [he]
    have hq : (0:ℝ) < qK K := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
    dsimp [d,k]
    field_simp
  · rw [compactBrunJoint_zero hs ht hp hu hok, compactBrun_layer_empty hs ht hp hu hok]
    simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def compactBrunWeight (I : Finset K[X]) (R : ℕ) (D F : K[X]) : ℝ :=
  ∑ S ∈ I.powerset, if S.card ≤ R ∧ (D * ∏ p ∈ S, p) ∣ F then (-1:ℝ)^S.card else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compactBrun_layer_model {D M h : K[X]} {n z R : ℕ} (I : Finset K[X])
    (hD : D.Monic) (hM : M.Monic) (hc : IsCoprime D M) (hu : IsCoprime (D*M) h)
    (hI : I ⊆ smoothPrimesK K z)
    (budget : D.natDegree + M.natDegree + 2*(R*z) ≤ n) :
    (∑ F ∈ compactCRTLayer n D M h,
        compactBrunWeight I R D F.val * compactBrunWeight I R M (F.val+h)) =
      (compactCRTLayer n D M h).card *
        compactBrunTrunc I R (compactBrunSingle M) (compactBrunSingle D) (compactBrunBoth h) := by
  have hm (p) (hp : p ∈ I) := (mem_smoothPrimesK_iff.mp (hI hp)).1
  have hp (p) (hi : p ∈ I) := UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (mem_smoothPrimesK_iff.mp (hI hi)).2.1
  unfold compactBrunWeight compactBrunTrunc
  simp_rw [sum_mul_sum]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro S hS
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro T hT
  have hs := mem_powerset.mp hS
  have ht := mem_powerset.mp hT
  by_cases hsc : S.card ≤ R
  · by_cases htc : T.card ≤ R
    · have hdeg : D.natDegree + M.natDegree + (∑ p ∈ S ∪ T, p.natDegree) ≤ n := by
        have hw : (∑ p ∈ S ∪ T, p.natDegree) ≤ 2*(R*z) := by
          calc
            _ ≤ ∑ _p ∈ S ∪ T, z := sum_le_sum (fun _ hst =>
                (mem_smoothPrimesK_iff.mp (hI (union_subset hs ht hst))).2.2)
            _ = (S ∪ T).card * z := by rw [sum_const, smul_eq_mul]
            _ ≤ (2*R)*z := Nat.mul_le_mul_right z ((card_union_le _ _).trans (by omega))
            _ = _ := mul_assoc _ _ _
        omega
      rw [ite_eq_left (And.intro hsc htc), ← compactBrun_monomial hD hM hc hu hs ht hm hp hdeg]
      let A := D * ∏ p ∈ S, p
      let B := M * ∏ p ∈ T, p
      have he : (compactCRTLayer n D M h).filter (fun F => A ∣ F.val ∧ B ∣ F.val + h) =
          compactCRTLayer n A B h := by
        ext F
        rw [mem_filter, mem_compactCRTLayer, mem_compactCRTLayer]
        exact ⟨And.right, fun a => ⟨⟨(dvd_mul_right D _).trans a.1, (dvd_mul_right M _).trans a.2⟩,a⟩⟩
      rw [← nsmul_eq_mul, ← sum_const, ← he, sum_filter]
      apply sum_congr rfl
      intro F _
      dsimp only [A,B]
      by_cases hd : (D * ∏ p ∈ S, p) ∣ F.val <;>
        by_cases hg : (M * ∏ p ∈ T, p) ∣ F.val+h <;> simp [hsc,htc,hd,hg]
    · simp [htc]
  · simp [hsc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compactBrun_actual_tail [CharP K 2] {D M h : K[X]} {n u z : ℕ} (I : Finset K[X])
    (hD : D.Monic) (hM : M.Monic) (hc : IsCoprime D M) (hu : IsCoprime (D*M) h)
    (hn : 1 ≤ n) (hut : n ≤ 2^u) (hz : z ≤ n) (hI : I ⊆ smoothPrimesK K z)
    (budget : D.natDegree + M.natDegree + 2*((24*u)*z) ≤ n) :
    |(∑ F ∈ compactCRTLayer n D M h,
        compactBrunWeight I (24*u) D F.val * compactBrunWeight I (24*u) M (F.val+h)) -
      (compactCRTLayer n D M h).card *
        ∏ p ∈ I, (1 - (if p ∣ D*M*h then 1 else 2) * compactBrunNorm p)| ≤
      (compactCRTLayer n D M h).card * (2 * Real.exp 33 / (n:ℝ)^63) := by
  have hi : I ⊆ smoothPrimesK K n := by
    intro p hp
    obtain ⟨hm,hir,hd⟩ := mem_smoothPrimesK_iff.mp (hI hp)
    exact mem_smoothPrimesK_iff.mpr ⟨hm,hir,hd.trans hz⟩
  rw [compactBrun_layer_model I hD hM hc hu hI budget, ← mul_sub, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (compactBrun_model_tail hc hu I hn hut hi) (Nat.cast_nonneg _)

end
end SuperPolyChar2.Part63

end Part63CompactCRTBrun

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseTwoMergedCRT. See entry for licenses and changes.
section Part63S86CaseTwoMergedCRT
namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]
variable [Fintype K]
noncomputable local instance (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def mergedHit (h : K[X]) (a b : K[X] → ℝ) (F P : K[X]) : ℝ :=
  (if P ∣ F then a P else 0) + (if P ∣ F+h then b P else 0)

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem mergedHit_le_one {h F P : K[X]} {a b : K[X] → ℝ}
    (ha : a P ≤ 1) (hb : b P ≤ 1) (hh : P ∣ h → b P = 0) :
    mergedHit h a b F P ≤ 1 := by
  by_cases hf : P ∣ F <;> by_cases hg : P ∣ F+h <;> simp [mergedHit,hf,hg,ha,hb]
  have hp : P ∣ h := (dvd_add_right hf).mp hg
  simpa only [hh hp,add_zero] using ha

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem mergedHit_nonneg {h F P : K[X]} {a b : K[X] → ℝ}
    (ha : 0 ≤ a P) (hb : 0 ≤ b P) : 0 ≤ mergedHit h a b F P := by
  unfold mergedHit
  split_ifs <;> positivity

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem products_coprime {S T : Finset K[X]} (disj : Disjoint S T)
    (Sgood : ∀ P ∈ S, P.Monic ∧ Prime P) (Tgood : ∀ P ∈ T, P.Monic ∧ Prime P) :
    IsCoprime (∏ P ∈ S, P) (∏ P ∈ T, P) := by
  apply IsCoprime.prod_left
  intro P hp
  apply IsCoprime.prod_right
  intro Q hq
  refine (Sgood P hp).2.coprime_iff_not_dvd.mpr (fun hd => ?_)
  have e := monic_prime_dvd_prime_eq (Sgood P hp).1 (Tgood Q hq).1
    (Sgood P hp).2 (Tgood Q hq).2 hd
  exact disjoint_left.mp disj hp (e ▸ hq)

set_option maxHeartbeats 4000000 in
theorem merged_moment {n : ℕ} {D M h : K[X]} {S : Finset K[X]}
    (dM : D.Monic) (mM : M.Monic) (dm : IsCoprime D M)
    (sg : ∀ P ∈ S, P.Monic ∧ Prime P ∧ ¬P∣D*M)
    (bud : D.natDegree+M.natDegree+(∑ P ∈ S, P.natDegree) ≤ n)
    (a b : K[X] → ℝ) :
    (∑ F ∈ compactCRTLayer n D M h, ∏ P ∈ S, mergedHit h a b F.val P) =
      (qK K:ℝ) ^ (n-(D.natDegree+M.natDegree+(∑ P ∈ S, P.natDegree))) *
      ∏ P ∈ S, (a P+b P) := by
  simp_rw [mergedHit,prod_add]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro T tS
  have ts := mem_powerset.mp tS
  let U := S \ T
  have us : U ⊆ S := sdiff_subset
  let Dt := ∏ P ∈ T, P
  let Mu := ∏ P ∈ U, P
  have dMt : Dt.Monic := monic_prod_of_monic _ _ (fun _ hp => (sg _ (ts hp)).1)
  have mMu : Mu.Monic := monic_prod_of_monic _ _ (fun _ hp => (sg _ (us hp)).1)
  have pair : IsCoprime (D*Dt) (M*Mu) := by
    have L : IsCoprime D Mu := IsCoprime.prod_right fun P hp =>
      ((sg P (us hp)).2.1.coprime_iff_not_dvd.mpr
        (fun hd => (sg P (us hp)).2.2 (dvd_mul_of_dvd_left hd M))).symm
    have R : IsCoprime Dt M := IsCoprime.prod_left fun P hp =>
      (sg P (ts hp)).2.1.coprime_iff_not_dvd.mpr
        (fun hm => (sg P (ts hp)).2.2 (dvd_mul_of_dvd_right hm D))
    have Tdis : Disjoint T U := disjoint_sdiff
    have V := products_coprime Tdis
      (fun P hp => ⟨(sg P (ts hp)).1,(sg P (ts hp)).2.1⟩)
      (fun P hp => ⟨(sg P (us hp)).1,(sg P (us hp)).2.1⟩)
    exact (dm.mul_right L).mul_left (R.mul_right V)
  have dT : IsCoprime D Dt := IsCoprime.prod_right fun P hp =>
    ((sg P (ts hp)).2.1.coprime_iff_not_dvd.mpr
      (fun hd => (sg P (ts hp)).2.2 (dvd_mul_of_dvd_left hd M))).symm
  have mU : IsCoprime M Mu := IsCoprime.prod_right fun P hp =>
    ((sg P (us hp)).2.1.coprime_iff_not_dvd.mpr
      (fun hm => (sg P (us hp)).2.2 (dvd_mul_of_dvd_right hm D))).symm
  have deg : (D*Dt).natDegree+(M*Mu).natDegree =
      D.natDegree+M.natDegree+(∑ P ∈ S, P.natDegree) := by
    rw [dM.natDegree_mul dMt,mM.natDegree_mul mMu]
    unfold Dt Mu U
    rw [natDegree_prod_of_monic T _ (fun _ hp => (sg _ (ts hp)).1),
      natDegree_prod_of_monic (S\T) _ (fun _ hp => (sg _ (us hp)).1)]
    rw [← sum_sdiff ts]
    omega
  have eA (F : K[X]) :
      (∏ P ∈ T, if P∣F then a P else 0) = if Dt∣F then ∏ P ∈ T, a P else 0 := by
    classical
    rw [prod_monic_primes_dvd_iff_K (fun P hp => (sg P (ts hp)).1)
      (fun P hp => (sg P (ts hp)).2.1) F]
    by_cases H : ∀ P ∈ T, P∣F
    · rw [ite_eq_left H]
      exact prod_congr rfl fun P hp => ite_eq_left (H P hp)
    · rw [ite_eq_right H]
      push Not at H
      obtain ⟨P,hp,H⟩ := H
      exact prod_eq_zero hp (ite_eq_right H)
  have eB (F : K[X]) :
      (∏ P ∈ U, if P∣F then b P else 0) = if Mu∣F then ∏ P ∈ U, b P else 0 := by
    classical
    rw [prod_monic_primes_dvd_iff_K (fun P hp => (sg P (us hp)).1)
      (fun P hp => (sg P (us hp)).2.1) F]
    by_cases H : ∀ P ∈ U, P∣F
    · rw [ite_eq_left H]
      exact prod_congr rfl fun P hp => ite_eq_left (H P hp)
    · rw [ite_eq_right H]
      push Not at H
      obtain ⟨P,hp,H⟩ := H
      exact prod_eq_zero hp (ite_eq_right H)
  have he : (compactCRTLayer n D M h).filter (fun F => Dt∣F.val ∧ Mu∣F.val+h) =
      compactCRTLayer n (D*Dt) (M*Mu) h := by
    ext F
    rw [mem_filter,mem_compactCRTLayer,mem_compactCRTLayer]
    constructor
    · rintro ⟨⟨dl,mr⟩,dtl,mur⟩
      exact ⟨dT.mul_dvd dl dtl,mU.mul_dvd mr mur⟩
    · rintro ⟨dl,mr⟩
      exact ⟨⟨(dvd_mul_right _ _).trans dl,(dvd_mul_right _ _).trans mr⟩,
        (dvd_mul_left _ _).trans dl,(dvd_mul_left _ _).trans mr⟩
  calc
    _ = ∑ F ∈ compactCRTLayer n D M h,
        if Dt∣F.val ∧ Mu∣F.val+h then (∏ P∈ T,a P)*(∏ P∈ U,b P) else 0 := by
      apply sum_congr rfl
      intro F _
      rw [eA,eB]
      by_cases H : Dt∣F.val <;> by_cases J : Mu∣F.val+h <;> simp [H,J]
    _ = _ := by
      rw [← sum_filter,he,sum_const,nsmul_eq_mul,
        card_compactCRTLayer_coprime h (dM.mul dMt) (mM.mul mMu) pair (deg.trans_le bud),deg]
      push_cast
      rfl

end
end SuperPolyChar2.Part63.S86CaseTwo

end Part63S86CaseTwoMergedCRT

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseTwoDensity. See entry for licenses and changes.
section Part63S86CaseTwoDensity
namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open EulerRelative
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
def leftBad (h : K[X]) (F : Finset K[X]) (f : K[X] → ℝ) (P : K[X]) : ℝ :=
  if P∣h then 1 else if P∈ F then 1-f P else 0

set_option maxHeartbeats 4000000 in
def rightBad (h : K[X]) (Y : Finset K[X]) (y : K[X] → ℝ) (P : K[X]) : ℝ :=
  if P∣h then 0 else if P∈ Y then 1-y P else 0

set_option maxHeartbeats 4000000 in
def relax (h : K[X]) (F Y : Finset K[X]) (f y : K[X] → ℝ) (P : K[X]) : ℝ :=
  (if P∣h then 0 else ((if P∈ F then f P else 0) + (if P∈ Y then y P else 0))) / size P

set_option maxHeartbeats 4000000 in
def baseSurvive (h : K[X]) (F Y : Finset K[X]) (P : K[X]) : ℝ :=
  (if P∈ F then 1-1/size P else 1) * (if P∈ Y then 1-1/size P else 1) *
      (if P∈ F∩Y then sigma (size P) (P∣h) else 1)

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem bad_left_unit {h : K[X]} (F : Finset K[X]) {f : K[X]→ℝ}
    (f0 : ∀ P, 0 ≤ f P) (f1 : ∀ P, f P ≤ 1) (P : K[X]) :
    0 ≤ leftBad h F f P ∧ leftBad h F f P ≤ 1 := by
  unfold leftBad
  by_cases hh : P∣h <;> by_cases hf : P∈ F <;> simp [hh,hf,f0 P,f1 P]

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem bad_right_unit {h : K[X]} (Y : Finset K[X]) {y : K[X]→ℝ}
    (y0 : ∀ P, 0 ≤ y P) (y1 : ∀ P, y P ≤ 1) (P : K[X]) :
    0 ≤ rightBad h Y y P ∧ rightBad h Y y P ≤ 1 := by
  unfold rightBad
  by_cases hh : P∣h <;> by_cases hy : P∈ Y <;> simp [hh,hy,y0 P,y1 P]

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem half_baseSurvive {h : K[X]} {F Y : Finset K[X]} {P : K[X]}
    (hQ : 4 ≤ size P) : (1:ℝ)/2 ≤ baseSurvive h F Y P := by
  unfold baseSurvive
  have hQ0 : 0 < size P := by linarith
  have h1 : 1/size P ≤ (1:ℝ)/4 := by
    apply (div_le_iff₀ hQ0).mpr
    linarith
  have h2 : 2/size P ≤ (1:ℝ)/2 := by
    apply (div_le_iff₀ hQ0).mpr
    linarith
  simp only [one_div] at h1
  by_cases hp : P∈ F <;> by_cases hy : P∈ Y
  · simp only [hp,hy,mem_inter, and_self,ite_true]
    rw [← pow_two, ← survive_eq (by linarith : (2:ℝ)≤ size P)]
    by_cases hh : P∣h <;> simp [survive,hh] <;> linarith
  · simp [hp,hy]
    linarith
  · simp [hp,hy]
    linarith
  · norm_num [hp,hy]

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem relaxed_survival {h : K[X]} {F Y : Finset K[X]} {f y : K[X]→ℝ} {P : K[X]}
    (hp : P ∈ F∪Y) (hQ : 2 ≤ size P) :
    1 - (leftBad h F f P + rightBad h Y y P)/size P =
      baseSurvive h F Y P + relax h F Y f y P := by
  unfold leftBad rightBad baseSurvive relax
  by_cases hf : P∈ F <;> by_cases hy : P∈ Y
  · simp only [hf,hy,mem_inter,and_self,ite_true]
    rw [←pow_two,←survive_eq hQ]
    by_cases hh : P∣h <;> simp [survive,hh]
    ring
  · by_cases hh : P∣h <;> simp [hf,hy,hh]; ring
  · by_cases hh : P∣h <;> simp [hf,hy,hh]; ring
  · simp [hf,hy] at hp

set_option maxHeartbeats 4000000 in
theorem finite_sigma_le_actual {h : K[X]} (h0 : h ≠ 0)
    (hadm : qK K = 2 → X*(X+1) ∣ h) {S : Finset K[X]}
    (sp : ∀ P∈ S, P.Monic ∧ Irreducible P) :
    (∏ P∈ S,sigma (size P) (P∣h)) ≤ 9*movingSingular h := by
  apply (div_le_iff₀' (by norm_num : (0:ℝ)<9)).mp
  apply le_ciInf
  intro k
  let g := S.sup natDegree
  let T := movingPrimePrefix K (h.natDegree+(k+g))
  have sub : S ⊆ T := fun P hp => mem_movingPrimePrefix.mpr
    ⟨(sp P hp).1,(sp P hp).2,(le_sup hp).trans (by dsimp [g]; omega)⟩
  have H := prod_sigma_le_nine sub (fun P hp => (mem_movingPrimePrefix.mp hp).1)
    (fun P hp => allowed_of_irreducible (mem_movingPrimePrefix.mp hp).2.1
      (hit_at_two (mem_movingPrimePrefix.mp hp).1 (mem_movingPrimePrefix.mp hp).2.1 hadm))
  have L := movingPrefixProduct_antitone_after h0 hadm (show k≤ k+g by omega)
  apply (div_le_iff₀' (by norm_num : (0:ℝ)<9)).mpr
  exact H.trans (mul_le_mul_of_nonneg_left L (by norm_num))

set_option maxHeartbeats 4000000 in
theorem asymmetric_density {h : K[X]} (h0 : h ≠ 0)
    (hadm : qK K = 2 → X*(X+1) ∣ h) {F Y : Finset K[X]}
    (sp : ∀ P ∈ F∪Y, P.Monic ∧ Irreducible P)
    (hq : ∀ P ∈ F∪Y, (4:ℝ) ≤ size P) {f y : K[X]→ℝ}
    (f0 : ∀ P, 0≤ f P) (y0 : ∀ P, 0≤ y P)
    (sumrel : (∑ P ∈ F∪Y, relax h F Y f y P) ≤ 1/4) :
    (∏ P ∈ (F∪Y), (1-(leftBad h F f P + rightBad h Y y P)/size P)) ≤
      18*(∏ P ∈ F, (1-1/size P))*(∏ P ∈ Y, (1-1/size P))*movingSingular h := by
  rw [prod_congr rfl (fun P hp => relaxed_survival hp (by linarith only [hq P hp]))]
  have r0 (P : K[X]) (hp : P∈ F∪Y) : 0≤ relax h F Y f y P := by
    unfold relax
    apply div_nonneg _ (by linarith only [hq P hp])
    split_ifs <;> linarith only [f0 P,y0 P]
  apply (prod_relax_le_two (fun P hp => half_baseSurvive (hq P hp)) r0 sumrel).trans
  unfold baseSurvive
  rw [prod_mul_distrib,prod_mul_distrib]
  simp only [prod_ite,filter_mem_eq_inter,
    inter_eq_right.mpr (subset_union_left : F⊆ F∪Y),
    inter_eq_right.mpr (subset_union_right : Y⊆ F∪Y),
    inter_eq_right.mpr (inter_subset_left.trans (subset_union_left : F⊆ F∪Y)),
    prod_const_one,mul_one]
  have m0 (S : Finset K[X]) (ss : S⊆ F∪Y) :
      0≤∏ P∈ S, (1-1/size P) := by
    apply prod_nonneg
    intro P hp
    refine sub_nonneg.mpr ((div_le_iff₀ (by linarith only [hq P (ss hp)])).mpr ?_)
    linarith only [hq P (ss hp)]
  have H := finite_sigma_le_actual h0 hadm
    (S:=F∩Y) (fun P hp => sp P (mem_union.mpr (Or.inl (mem_inter.mp hp).1)))
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H
    (mul_nonneg (m0 F subset_union_left) (m0 Y subset_union_right))) (by norm_num)).trans_eq
  ring

end
end SuperPolyChar2.Part63.S86CaseTwo

end Part63S86CaseTwoDensity

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseTwoPhaseBudget. See entry for licenses and changes.
section Part63S86CaseTwoPhaseBudget
namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open EulerRelative Part52LocalDensity
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem sum_relax_linear (h : K[X]) (L R : Finset K[X])
    {zF zY : ℕ} {a b : ℝ}
    (ma : 0≤ a) (mb : 0≤ b)
    (Lp : ∀ P∈ L,P.Monic ∧ Irreducible P ∧ P.natDegree≤ zF)
    (Rp : ∀ P∈ R,P.Monic ∧ Irreducible P ∧ P.natDegree≤ zY)
    (f y : K[X]→ℝ)
    (fL : ∀ P∈ L,f P≤ a*(P.natDegree:ℝ))
    (yR : ∀ P∈ R,y P≤ b*(P.natDegree:ℝ)) :
    (∑ P∈ L∪R,relax h L R f y P)≤ a*zF+b*zY := by
  have hP (P : K[X]) :
      relax h L R f y P ≤ (if P∈ L then bump h a P else 0) + (if P∈ R then bump h b P else 0) := by
    unfold relax bump
    have hQ : 0 < size P := by unfold size; exact pow_pos qK_cast_pos _
    by_cases hh : P∣h
    · simp [hh]
    · by_cases hL : P∈ L <;> by_cases hR : P∈ R
      · simp only [hh,hL,hR,ite_false,ite_true,←add_div]
        exact div_le_div_of_nonneg_right (add_le_add (fL P hL) (yR P hR)) hQ.le
      · simp only [hh,hL,hR,ite_false,ite_true,add_zero]
        exact div_le_div_of_nonneg_right (fL P hL) hQ.le
      · simp only [hh,hL,hR,ite_false,ite_true,zero_add]
        exact div_le_div_of_nonneg_right (yR P hR) hQ.le
      · simp [hh,hL,hR]
  apply (sum_le_sum fun P _ => hP P).trans
  rw [sum_add_distrib, ←sum_filter,←sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,
    inter_eq_right.mpr (subset_union_left : L⊆ L∪R),inter_eq_right.mpr (subset_union_right : R⊆ L∪R)]
  exact add_le_add (sum_bump_le h ma (fun P hp=>(Lp P hp).1)
    (fun P hp=>(Lp P hp).2.1) (fun P hp=>(Lp P hp).2.2))
    (sum_bump_le h mb (fun P hp=>(Rp P hp).1)
    (fun P hp=>(Rp P hp).2.1) (fun P hp=>(Rp P hp).2.2))

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem band_properties {z : ℕ} {P : K[X]} (hp : P∈ primeBand K 2 z) :
    P.Monic ∧ Irreducible P ∧ P.natDegree≤ z := by
  obtain ⟨d,hd,hP⟩ := mem_biUnion.mp hp
  obtain ⟨hm,hi,he⟩ := mem_monicIrredFinsetK_iff.mp hP
  exact ⟨hm,hi,he ▸ (mem_Icc.mp hd).2⟩

set_option maxHeartbeats 4000000 in
private theorem slope_times_cut {x : ℝ} (hx : 0< x) (t : ℝ) :
    (|t|/x)*(freqCut x t:ℝ) ≤ 1/1000 := by
  have H := (le_div_iff₀ (by positivity : 0<(1000:ℝ)*(1+|t|))).mp (freqCut_fit (t:=t) hx.le)
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hx).mpr
  nlinarith only [H,show (0:ℝ)≤ freqCut x t by positivity]

set_option maxHeartbeats 4000000 in
theorem actual_relaxation_budget (h : K[X]) {x N : ℝ} (hx : 0< x) (hN : 0< N) (ξ t : ℝ) :
    let zF := freqCut x ξ
    let zY := freqCut N t
    let L := primeBand K 2 zF
    let R := primeBand K 2 zY
    let f := fun P : K[X] => min 1 (rankinFreq x ξ P.natDegree)
    let y := fun P : K[X] => min 1 (freqWeight N t P.natDegree)
    (∑ P ∈ L∪R,relax h L R f y P) ≤ 24/1000 := by
  intro zF zY L R f y
  have H := sum_relax_linear h L R
    (a:=16*|ξ|/x) (b:=8*|t|/N) (by positivity) (by positivity)
    (fun _ hp => band_properties hp) (fun _ hp => band_properties hp) f y
    (fun P _ => (min_le_right _ _).trans ((rankinFreq_le_linear hx ξ P.natDegree).trans_eq (by ring)))
    (fun P _ => (min_le_right _ _).trans ((freqWeight_le_linear hN t P.natDegree).trans_eq (by ring)))
  apply H.trans
  dsimp [zF,zY]
  have qF := mul_le_mul_of_nonneg_left (slope_times_cut hx ξ) (show (0:ℝ)≤16 by norm_num)
  have qY := mul_le_mul_of_nonneg_left (slope_times_cut hN t) (show (0:ℝ)≤8 by norm_num)
  ring_nf at qF qY ⊢
  linarith only [qF,qY]

end
end SuperPolyChar2.Part63.S86CaseTwo

end Part63S86CaseTwoPhaseBudget

-- Adapted for this bundle from SuperPolyChar2.Part63CompactAxisMask. See entry for licenses and changes.
section Part63CompactAxisMask
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1
open scoped Classical
noncomputable section
noncomputable local instance (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
private theorem axis_mask_sum_bound {I : Type*} (A B : Finset I) (Y Z : I → ℂ)
    (hBA : B ⊆ A) (he : ∀ i ∈ A, i ∉ B → Y i = Z i)
    {R : ℝ} (hR : 0 ≤ R) (hY : ∀ i ∈ A, ‖Y i‖ ≤ R) (hZ : ∀ i ∈ A, ‖Z i‖ ≤ R) :
    ‖∑ i ∈ A, Y i‖^2 ≤ ‖∑ i ∈ A, Z i‖^2 + 4 * A.card * B.card * R^2 := by
  have h1 : ‖∑ i ∈ A, Y i‖ ≤ A.card * R := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hY
  have h2 : ‖∑ i ∈ A, Z i‖ ≤ A.card * R := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hZ
  have hdiff : ‖∑ i ∈ A, Y i‖ - ‖∑ i ∈ A, Z i‖ ≤ B.card * (2 * R) := by
    refine (norm_sub_norm_le _ _).trans ?_
    rw [← sum_sub_distrib, ← sum_subset hBA (by
      intro i hi hni
      exact sub_eq_zero.mpr (he i hi hni))]
    refine (norm_sum_le _ _).trans ?_
    have hu (i : I) (hi : i ∈ B) : ‖Y i - Z i‖ ≤ 2*R := by
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hY i (hBA hi)) (hZ i (hBA hi)))
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hu
  have h := mul_le_mul hdiff (add_le_add h1 h2)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
  linarith only [h]

set_option maxHeartbeats 4000000 in
private theorem axis_mask_offdiag {I : Type*} [DecidableEq I] (A : Finset I) (Y : I → ℂ)
    {R : ℝ} (hY : ∀ i ∈ A, ‖Y i‖ ≤ R) :
    ‖∑ i ∈ A, Y i‖^2 ≤
      (∑ i ∈ A, ∑ j ∈ A.erase i, (Y i * star (Y j)).re) + A.card * R^2 := by
  have hnorm (z : ℂ) : ‖z‖^2 = (z * star z).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rw [hnorm, star_sum, sum_mul_sum, Complex.re_sum]
  simp_rw [Complex.re_sum]
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_erase_add A _ hi, ← hnorm]
  exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (hY i hi) 2)

variable {K : Type*} [Field K] [Fintype K] {D h M F e : K[X]} {r a : ℕ}

set_option maxHeartbeats 4000000 in
private theorem compact_axis_mask_point
    (hD : D ≠ 0) (hM : M ≠ 0) (hh : h ≠ 0) (hF : F ≠ 0) (hr : 0 < r)
    (Z : K[X] → ℂ) {p : ℂ} (hp : ‖p‖ ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    (hZ : ∀ π ∈ monicIrredFinsetK K r, ‖Z π‖ ≤ L) :
    let G := (monicIrredFinsetK K r).filter fun π => ¬ π ∣ D*h*M
    let B := (D.natDegree+h.natDegree+M.natDegree+F.natDegree) / r
    ‖∑ π ∈ monicIrredFinsetK K r, ((if π ∣ D*F*h then 0 else Z π) - p)‖^2 ≤
      (∑ π ∈ G, ∑ τ ∈ G.erase π, ((Z π - p) * star (Z τ - p)).re) +
      (Iq K r : ℝ) * (1 + 4*(B:ℝ)) * (L+1)^2 := by
  intro G B
  let A := monicIrredFinsetK K r
  let bad := A.filter fun π => π ∣ D*h*M*F
  let Y := fun π => (if π ∣ D*F*h then 0 else Z π) - p
  let W := fun π => if ¬ π ∣ D*h*M then Z π - p else 0
  have hbw : bad.card ≤ B := by
    have hx := Part33a.card_irred_dvd_le (mul_ne_zero (mul_ne_zero (mul_ne_zero hD hh) hM) hF) hr
    rw [natDegree_mul (mul_ne_zero (mul_ne_zero hD hh) hM) hF,
      natDegree_mul (mul_ne_zero hD hh) hM, natDegree_mul hD hh] at hx
    exact hx
  have heq (π : K[X]) (hπ : π ∈ A) (hne : π ∉ bad) : Y π = W π := by
    have hx : ¬ π ∣ D*h*M*F := fun hd => hne (mem_filter.mpr ⟨hπ,hd⟩)
    have h1 : ¬ π ∣ D*F*h := fun hd =>
      hx ((hd.trans (dvd_mul_right (D*F*h) M)).trans (dvd_of_eq (by ring)))
    have h2 : ¬ π ∣ D*h*M := fun hd => hx (hd.trans (dvd_mul_right _ _))
    unfold Y W
    rw [ite_eq_right h1, ite_eq_left h2]
  have hy (π) (hπ : π ∈ A) : ‖Y π‖ ≤ L+1 := by
    apply (norm_sub_le _ _).trans
    exact add_le_add (by split; exact (norm_zero.trans_le hL); exact hZ π hπ) hp
  have hz (π) (hπ : π ∈ A) : ‖Z π-p‖ ≤ L+1 :=
    (norm_sub_le _ _).trans (add_le_add (hZ π hπ) hp)
  have hw (π) (hπ : π ∈ A) : ‖W π‖ ≤ L+1 := by
    unfold W
    split
    · exact hz π hπ
    · rw [norm_zero]; positivity
  have hdrop := axis_mask_sum_bound A bad Y W (filter_subset _ _) heq (by positivity) hy hw
  have hsum : (∑ π ∈ A, W π) = ∑ π ∈ G, (Z π-p) := by
    unfold G W A
    rw [sum_filter]
  rw [hsum] at hdrop
  have hdiag := axis_mask_offdiag G (fun π => Z π-p) (fun π hπ => hz π (mem_filter.mp hπ).1)
  have hcount : (G.card:ℝ) ≤ Iq K r := by exact_mod_cast (card_filter_le _ _)
  have hbad : (bad.card:ℝ) ≤ B := by exact_mod_cast hbw
  have ha : (A.card:ℝ) = Iq K r := rfl
  rw [ha] at hdrop
  have h1 := mul_le_mul_of_nonneg_right hcount (sq_nonneg (L+1))
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbad
    (by positivity : 0 ≤ 4*(Iq K r:ℝ))) (sq_nonneg (L+1))
  change ‖∑ π ∈ A, Y π‖^2 ≤ _
  linarith only [hdrop,hdiag,h1,h2]

set_option maxHeartbeats 4000000 in
theorem compact_axis_mask_second
    (hD : D.Monic) (hM : M.Monic) (hh : h ≠ 0)
    (he : e.degree < ((D.natDegree+a : ℕ) : WithBot ℕ)) (hr : 0 < r)
    (Z : K[X] → MonicDegK K a → ℂ) {p : ℂ} (hp : ‖p‖ ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    (hZ : ∀ π ∈ monicIrredFinsetK K r, ∀ X, ‖Z π X‖ ≤ L) :
    let G := (monicIrredFinsetK K r).filter fun π => ¬ π ∣ D*h*M
    let B := (2*D.natDegree+h.natDegree+M.natDegree+a) / r
    (∑ X : MonicDegK K a, ‖∑ π ∈ monicIrredFinsetK K r,
        ((if π ∣ D*(D*X.val+e)*h then 0 else Z π X) - p)‖^2) ≤
      (∑ π ∈ G, ∑ τ ∈ G.erase π, ∑ X : MonicDegK K a,
        ((Z π X - p) * star (Z τ X - p)).re) +
      (qK K:ℝ)^a * (Iq K r : ℝ) * (1 + 4*(B:ℝ)) * (L+1)^2 := by
  intro G B
  have hpt (X : MonicDegK K a) :
      ‖∑ π ∈ monicIrredFinsetK K r, ((if π ∣ D*(D*X.val+e)*h then 0 else Z π X) - p)‖^2 ≤
        (∑ π ∈ G, ∑ τ ∈ G.erase π, ((Z π X-p) * star (Z τ X-p)).re) +
        (Iq K r:ℝ) * (1 + 4*(B:ℝ)) * (L+1)^2 := by
    have hX : (D*X.val).Monic := hD.mul X.property.1
    have hd : (D*X.val).natDegree = D.natDegree+a := by
      rw [hD.natDegree_mul X.property.1, X.property.2]
    have hlt : e.degree < (D*X.val).degree := by rw [degree_eq_natDegree hX.ne_zero, hd]; exact he
    have hF := hX.add_of_left hlt
    have hf : D.natDegree+h.natDegree+M.natDegree+(D*X.val+e).natDegree =
        2*D.natDegree+h.natDegree+M.natDegree+a := by
      rw [natDegree_add_eq_left_of_degree_lt hlt,hd]
      omega
    have hpt' := compact_axis_mask_point hD.ne_zero hM.ne_zero hh hF.ne_zero hr
      (fun π => Z π X) hp hL (fun π hπ => hZ π hπ X)
    dsimp only at hpt'
    rw [hf] at hpt'
    exact hpt'
  refine (sum_le_sum (s := univ) (fun X _ => hpt X)).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_univ, card_monicDegK, nsmul_eq_mul, Nat.cast_pow,
    sum_comm]
  congr 1
  · exact sum_congr rfl fun _ _ => sum_comm
  · ring

end
end SuperPolyChar2.Part63

end Part63CompactAxisMask

-- Adapted for this bundle from SuperPolyChar2.Part63CompactAxisSquare. See entry for licenses and changes.
section Part63CompactAxisSquare
namespace SuperPolyChar2.Part63

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1
open scoped Classical
noncomputable section
noncomputable local instance (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
private theorem compact_axis_cube_pow {u : ℕ} (hu : 10 ≤ u) : u^3 ≤ 2^u := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2]
    have h1 := Nat.mul_le_mul_right n hn
    have h2 := Nat.mul_le_mul_right (n^2) hn
    nlinarith only [hn,h1,h2,ih]

set_option maxHeartbeats 4000000 in
theorem compact_axis_square_cut {n J b m : ℕ} (hJ : 0 < J)
    (hn : 2^(10+J) ≤ n) (hb : b ≤ (Nat.clog 2 n)^2) (hm : 16*n/J ≤ m) :
    8*b ≤ m := by
  let u := Nat.clog 2 n
  have h : 10+J ≤ u :=
    (Nat.le_log_of_pow_le (by decide : 1 < 2) hn).trans (Nat.log_le_clog _ _)
  have hn' : 1 < n := (show 1 < 2^(10+J) from
    one_lt_pow₀ (by decide) (by omega)).trans_le hn
  have hpre : 2^(u-1) < n := Nat.pow_pred_clog_lt_self 2 hn'
  have hp : 2^u ≤ 2*n := by
    rw [show u = u-1+1 by omega, pow_succ]
    omega
  have hmul : b*J ≤ 2*n := calc
    b*J ≤ u^2*u := Nat.mul_le_mul hb (by omega)
    _ = u^3 := (pow_succ u 2).symm
    _ ≤ 2^u := compact_axis_cube_pow (by omega)
    _ ≤ 2*n := hp
  apply le_trans _ hm
  rw [Nat.le_div_iff_mul_le hJ, Nat.mul_assoc]
  omega

variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
def compactAxisBadSquare (K : Type*) [Field K] [Fintype K] (d t : ℕ) :
    Finset (MonicDegK K d) :=
  univ.filter fun D => ∃ s : K[X], s.Monic ∧ t < s.natDegree ∧ s^2 ∣ D.val

set_option maxHeartbeats 4000000 in
theorem compact_axis_bad_square_card (K : Type*) [Field K] [Fintype K] (d t : ℕ) :
    (compactAxisBadSquare K d t).card * qK K^t ≤ (d+1)*qK K^d := by
  let A := (range (d+1)).filter fun j => t < j ∧ 2*j ≤ d
  let B := fun j (s : MonicDegK K j) =>
    (univ : Finset (MonicDegK K d)).filter fun D => s.val^2 ∣ D.val
  let T := fun j => (univ : Finset (MonicDegK K j)).biUnion (B j)
  have hsub : compactAxisBadSquare K d t ⊆ A.biUnion T := by
    intro D hD
    obtain ⟨s,hs,ht,hd⟩ := (mem_filter.mp hD).2
    have hsq := natDegree_le_of_dvd hd D.property.1.ne_zero
    rw [natDegree_pow, D.property.2] at hsq
    refine mem_biUnion.mpr ⟨s.natDegree, mem_filter.mpr ⟨mem_range.mpr (by omega),ht,hsq⟩,
      mem_biUnion.mpr ⟨⟨s,hs,rfl⟩,mem_univ _,mem_filter.mpr ⟨mem_univ _,hd⟩⟩⟩
  have hT (j : ℕ) (hj : j ∈ A) : (T j).card * qK K^t ≤ qK K^d := by
    obtain ⟨ht,hd⟩ := (mem_filter.mp hj).2
    have hB (s : MonicDegK K j) : (B j s).card = qK K ^ (d-2*j) := by
      have he : (s.val^2).natDegree = 2*j := by rw [natDegree_pow, s.property.2]
      have hcount := Part33a.card_monicDegK_ap_dvd
        (N := d) (Q := (1 : K[X])) (C := 0) (s.property.1.pow 2)
        isCoprime_one_left (he.le.trans hd)
      simpa only [one_mul,add_zero,he] using hcount
    have hsum : (T j).card ≤ qK K ^ j * qK K ^ (d-2*j) := by
      refine card_biUnion_le.trans ?_
      simp only [hB, sum_const, card_univ, card_monicDegK, smul_eq_mul, le_refl]
    refine (Nat.mul_le_mul_right _ hsum).trans ?_
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
  have hA : A.card ≤ d+1 := (card_filter_le _ _).trans (card_range _).le
  refine (Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum hT).trans ?_
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ hA

set_option maxHeartbeats 4000000 in
theorem compact_axis_bad_square_cauchy (d a t : ℕ)
    (w : MonicDegK K d → MonicDegK K a → ℂ) :
    ‖∑ D ∈ compactAxisBadSquare K d t, ∑ A, w D A‖^2 * (qK K:ℝ)^t ≤
      ((d:ℝ)+1) * (qK K:ℝ)^(d+a) * ∑ D, ∑ A, ‖w D A‖^2 := by
  let B := compactAxisBadSquare K d t ×ˢ (univ : Finset (MonicDegK K a))
  let f := fun x : MonicDegK K d × MonicDegK K a => w x.1 x.2
  have hcs : (∑ x ∈ B, ‖f x‖)^2 ≤ (∑ _x ∈ B, (1:ℝ)) * ∑ x ∈ B, ‖f x‖^2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul B (fun _ _ => by positivity)
      (fun _ _ => by positivity) (fun _ _ => by rw [one_mul])
  rw [sum_const, nsmul_eq_mul, mul_one] at hcs
  have he : (∑ D ∈ compactAxisBadSquare K d t, ∑ A, w D A) = ∑ x ∈ B, f x := by
    unfold B f
    rw [sum_product]
  have hcard : B.card * qK K^t ≤ (d+1)*qK K^(d+a) := by
    unfold B
    rw [card_product, card_univ, card_monicDegK, mul_right_comm, pow_add, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (compact_axis_bad_square_card K d t)
  have hw : (∑ x ∈ B, ‖f x‖^2) ≤ ∑ D, ∑ A, ‖w D A‖^2 := by
    change (∑ x ∈ B, ‖f x‖^2) ≤ ∑ D, ∑ A, ‖f (D,A)‖^2
    rw [← Fintype.sum_prod_type (fun x => ‖f x‖^2)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  rw [he]
  refine (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hcs) (by positivity)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul (by exact_mod_cast hcard) hw (by positivity) (by positivity)

end
end SuperPolyChar2.Part63

end Part63CompactAxisSquare

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseTwoDyadic. See entry for licenses and changes.
section Part63S86CaseTwoDyadic
namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part52BinMoments Part52JointBinBound Part52BinnedEventPolynomial
open Part52JointEventPolynomial Part52InputBins Part52LocalDensity Part52ActualJointModel
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

set_option maxHeartbeats 4000000 in
noncomputable abbrev collarPolyDecEq : DecidableEq K[X] := Classical.decEq _

set_option maxHeartbeats 4000000 in
theorem merged_poly_eq {n : ℕ} {D M h : K[X]} {S : Finset K[X]}
    (dM : D.Monic) (mM : M.Monic) (dm : IsCoprime D M)
    (sg : ∀ P ∈ S, P.Monic ∧ Prime P ∧ ¬P∣D*M)
    (u : Finset K[X] → ℝ)
    (bud : ∀ A ∈ S.powerset, u A ≠ 0 →
      D.natDegree+M.natDegree+(∑ P ∈ A, P.natDegree) ≤ n)
    (a b : K[X] → ℝ) :
    (∑ F ∈ compactCRTLayer n D M h, modelPoly S u (mergedHit h a b F.val)) =
      (qK K:ℝ)^(n-(D.natDegree+M.natDegree)) *
      modelPoly S u (fun P => (a P+b P)*localProb P) := by
  unfold modelPoly
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro A hA
  rw [←mul_sum]
  by_cases hu : u A = 0
  · simp [hu]
  rw [merged_moment dM mM dm (fun P hp => sg P (mem_powerset.mp hA hp)) (bud A hA hu)]
  rw [prod_mul_distrib]
  unfold localProb
  rw [prod_pow_eq_pow_sum]
  let s := ∑ P ∈ A,P.natDegree
  let d := D.natDegree+M.natDegree
  let q : ℝ := qK K
  have hq : 0 < q := by dsimp [q]; exact_mod_cast Fintype.card_pos (α:=K)
  have hb : d+s≤ n := bud A hA hu
  change u A*(q^(n-(d+s))*(∏ P ∈ A,(a P+b P))) =
      q^(n-d)*(u A*((∏ P ∈ A,(a P+b P))*(q⁻¹)^s))
  rw [show n-d = (n-(d+s))+s by omega,pow_add,inv_pow]
  field_simp

set_option maxHeartbeats 4000000 in
def collarBin (D M : K[X]) (z j : ℕ) : Finset K[X] :=
  (inputBin K z j).filter (fun P => 2 ≤ P.natDegree ∧ ¬ P∣D*M)

set_option maxHeartbeats 4000000 in
private theorem collarBin_cap (D M : K[X]) (z : ℕ) {A : Finset K[X]}
    (asub : A ⊆ (range (z+1)).biUnion (collarBin D M z))
    (cap : ∀ j ∈ range (z+1), (A∩collarBin D M z j).card ≤ 2*(1+j)+2) :
    (∑ P ∈ A, P.natDegree) ≤ 12*z := by
  have asub' : A ⊆ primeBand K 1 z := by
    rw [←bins_partition]
    intro P hp
    obtain ⟨i,hi,hs⟩ := mem_biUnion.mp (asub hp)
    exact mem_biUnion.mpr ⟨i,hi,(mem_filter.mp hs).1⟩
  have cap' (j : ℕ) (hj : j∈ range (z+1)) : (A∩inputBin K z j).card ≤ 2*(1+j)+2 := by
    have eq : A∩inputBin K z j = A∩collarBin D M z j := by
      ext P
      simp only [mem_inter,collarBin,mem_filter]
      constructor
      · rintro ⟨hp,hs⟩
        obtain ⟨i,_,hq⟩ := mem_biUnion.mp (asub hp)
        exact ⟨hp,hs,(mem_filter.mp hq).2⟩
      · exact fun p => ⟨p.1,p.2.1⟩
    rw [eq]
    exact cap j hj
  exact input_support_degree z 1 A asub' cap'

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem merged_dyadic_upper {n z : ℕ} {D M h : K[X]} (dM : D.Monic)
    (mM : M.Monic) (dm : IsCoprime D M) (bud : D.natDegree+M.natDegree+12*z≤ n)
    (a b : K[X] → ℝ) (ha0 : ∀ P, 0 ≤ a P) (hb0 : ∀ P, 0 ≤ b P)
    (ha : ∀ P, a P ≤ 1) (hb : ∀ P, b P ≤ 1) (hh : ∀ P, P∣h → b P = 0) :
    let J := range (z+1)
    let B := collarBin D M z
    let S := J.biUnion B
    (∑ F ∈ compactCRTLayer n D M h, ∏ P ∈ S, (1-mergedHit h a b F.val P)) ≤
      (qK K:ℝ)^(n-(D.natDegree+M.natDegree)) *
      (∏ P ∈ S, (1-(a P+b P)*localProb P)) * (1+rate 4 1) := by
  intro J B S
  let u := binCoeff J B (depth 1)
  let p : K[X] → ℝ := fun P => (a P+b P)*localProb P
  have dj (i : ℕ) (_ : i∈ J) (j : ℕ) (_ : j∈ J) (hne : i≠j) : Disjoint (B i) (B j) :=
    (Part52InputBins.bins_disjoint K z hne).mono (filter_subset ..) (filter_subset ..)
  have sg (P : K[X]) (hp : P ∈ S) : P.Monic ∧ Prime P ∧ ¬P∣D*M := by
    obtain ⟨j,_,hp⟩ := mem_biUnion.mp hp
    have hd := (mem_inter.mp (mem_filter.mp hp).1).1
    obtain ⟨d,_,hd⟩ := mem_biUnion.mp hd
    have ho := mem_monicIrredFinsetK_iff.mp hd
    exact ⟨ho.1,ho.2.1.prime,(mem_filter.mp hp).2.2⟩
  have support (A : Finset K[X]) (hA : A∈ S.powerset) (hcoeff : u A ≠ 0) :
      D.natDegree+M.natDegree+(∑ P ∈ A,P.natDegree) ≤ n := by
    have cap (j : ℕ) (hj : j∈ J) : (A∩B j).card ≤ 2*(1+j)+2 := by
      let c := letI : DecidableEq K[X] := collarPolyDecEq; A ∩ B j
      have e : c = A∩B j := by ext P; simp only [c,mem_inter]
      have H := binCoeff_cap hcoeff hj
      change c.card ≤ 2*(1+j)+2 at H
      rwa [e] at H
    have hAdeg := collarBin_cap D M z (mem_powerset.mp hA) cap
    omega
  have p0 (P : K[X]) : 0 ≤ p P := mul_nonneg (add_nonneg (ha0 P) (hb0 P)) (by unfold localProb; positivity)
  have pp (P : K[X]) : p P ≤ 2*localProb P :=
    mul_le_mul_of_nonneg_right (by linarith only [ha P,hb P]) (by unfold localProb; positivity)
  have half (j : ℕ) (_ : j∈ J) (P : K[X]) (hp : P∈ B j) : p P ≤ 1/2 := by
    have hdeg := (mem_filter.mp hp).2.1
    have q2 : (2:ℝ) ≤ qK K := qK_cast_ge_two
    have q4 : (4:ℝ) ≤ (qK K:ℝ)^P.natDegree := by
      calc
        4 = (2:ℝ)^2 := by norm_num
        _ ≤ (qK K:ℝ)^2 := pow_le_pow_left₀ (by norm_num) q2 2
        _ ≤ _ := pow_le_pow_right₀ (by linarith) hdeg
    apply (pp P).trans
    rw [localProb,inv_pow]
    have h4 : ((qK K:ℝ)^P.natDegree)⁻¹ ≤ (4:ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) q4
    linarith only [h4]
  have mass (j : ℕ) (_ : j∈ J) : (∑ P ∈ B j, p P) ≤ 4 := by
    calc
      _ ≤ ∑ P ∈ B j,2*localProb P := sum_le_sum fun P _ => pp P
      _ ≤ ∑ P ∈ inputBin K z j,2*localProb P :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun P _ _ => by unfold localProb; positivity)
      _ ≤ _ := by rw [←mul_sum]; linarith only [input_mass (K:=K) z j]
  have ph0 (F : K[X]) (P : K[X]) : 0 ≤ mergedHit h a b F P :=
    mergedHit_nonneg (ha0 P) (hb0 P)
  have ph1 (F : K[X]) (P : K[X]) : mergedHit h a b F P ≤ 1 :=
    mergedHit_le_one (ha P) (hb P) (hh P)
  have mc (w : K[X]→ℝ) : modelPoly S u w = modelUpper J B w 1 := by
    let C := letI : DecidableEq K[X] := collarPolyDecEq; J.biUnion B
    have ce : C = S := by ext P; simp only [C,S,mem_biUnion]
    have H := modelCoeff J B dj w 1
    change modelPoly C u w = _ at H
    rwa [ce] at H
  calc
    _ ≤ ∑ F ∈ compactCRTLayer n D M h, modelPoly S u (mergedHit h a b F.val) := by
      apply sum_le_sum
      intro F _
      rw [mc]
      unfold S
      rw [prod_biUnion dj]
      apply prod_le_prod₀
      · intro j _
        exact prod_nonneg (fun P _ => sub_nonneg.mpr (ph1 F.val P))
      · intro j _
        exact (bin_model_spec (B j) (mergedHit h a b F.val) (1+j) (ph0 F.val)
          (fun P _ => ph1 F.val P)).2.1
    _ = (qK K:ℝ)^(n-(D.natDegree+M.natDegree)) * modelPoly S u p :=
      merged_poly_eq dM mM dm sg u support a b
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mc]
      unfold S
      rw [prod_biUnion dj]
      exact upper_le J B p 1 (by norm_num) p0 half mass

end
end SuperPolyChar2.Part63.S86CaseTwo

end Part63S86CaseTwoDyadic

