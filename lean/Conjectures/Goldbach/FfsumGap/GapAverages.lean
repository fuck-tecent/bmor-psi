import Conjectures.Goldbach.FfsumGap.GapTrace

/- Fixed depth sums in characteristic two. Adapted from Changlong Du,
OurGoldbachProofs/char2-twin-primes-goldbach 2e6d1e78, Part64.
Source mapping and MIT and Apache notices accompany the main file. -/

namespace SuperPolyChar2.Gap
variable [Lag]
open Part64 (coeffTrace)

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a2A GoldbachF2tExp2CorrAux.Part27a2B
open GoldbachF2tExp2CorrAux.Part27a3A GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2C
open SuperPolyChar2.Part32a SuperPolyChar2.Part63 SuperPolyChar2.Part39a
open SuperPolyChar2.Part50SwanBridge
open scoped Classical

noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
omit [Fintype K] [CharP K 2] in
private theorem low_mul_degree_lt {f g : K[X]} {a b : ℕ} (hf : f.natDegree ≤ a)
    (hg : g.degree < (b:WithBot ℕ)) : (f*g).degree < ((a+b:ℕ):WithBot ℕ) := by
  by_cases h₀ : f=0
  · simp [h₀]
  by_cases h₁ : g=0
  · simp [h₁]
  rw [degree_eq_natDegree h₁] at hg
  have h : g.natDegree < b := WithBot.coe_lt_coe.mp hg
  have hd : f.natDegree+g.natDegree<a+b := by omega
  rw [degree_eq_natDegree (mul_ne_zero h₀ h₁),natDegree_mul h₀ h₁]
  exact WithBot.coe_lt_coe.mpr hd

set_option maxHeartbeats 4000000 in
omit [Fintype K] [CharP K 2] in
private theorem low_square_fibre_monic {a r m : ℕ} {π Z W : K[X]}
    (hπ : π.IsMonicOfDegree r) (hZ : Z.IsMonicOfDegree a)
    (ha : r+2*m=a+1) (hw : W.degree < (m:WithBot ℕ)) :
    (Z+π*W^2).IsMonicOfDegree a := by
  by_cases hW : W=0
  · simpa [hW] using hZ
  have hwm : W.natDegree < m := by
    rw [degree_eq_natDegree hW] at hw
    exact WithBot.coe_lt_coe.mp hw
  have hh : (π*W^2).degree < Z.degree := by
    rw [degree_eq_natDegree hZ.monic.ne_zero,degree_eq_natDegree
      (mul_ne_zero hπ.monic.ne_zero (pow_ne_zero 2 hW)),
      natDegree_mul hπ.monic.ne_zero (pow_ne_zero 2 hW),natDegree_pow,hZ.natDegree_eq,hπ.natDegree_eq]
    have h' : r+2*W.natDegree < a := by omega
    exact WithBot.coe_lt_coe.mpr h'
  exact ⟨(natDegree_add_eq_left_of_degree_lt hh).trans hZ.natDegree_eq,hZ.monic.add_of_left hh⟩

set_option maxHeartbeats 4000000 in
theorem goldbachLow_odd_shape {a r k : ℕ} {π s Q e Z : K[X]}
    (hπ : π.IsMonicOfDegree r) (hZ : Z.IsMonicOfDegree a)
    (hs : s.Monic) (hQ : Q.Monic) (hk : r+a=2*k+1)
    (he : e.degree < ((2*s.natDegree+Q.natDegree+a:ℕ):WithBot ℕ)) :
    (compactLowOdd π s Q e Z).Monic ∧
      (compactLowOdd π s Q e Z).natDegree=k+s.natDegree+Q.natDegree ∧
      (compactLowEven π s Q e Z).natDegree≤k+s.natDegree+Q.natDegree := by
  have hm := ((hs.pow 2).mul hQ).mul hZ.monic
  have hd : (s^2*Q*Z).natDegree=2*s.natDegree+Q.natDegree+a := by
    rw [((hs.pow 2).mul hQ).natDegree_mul hZ.monic,(hs.pow 2).natDegree_mul hQ,
      natDegree_pow,hZ.natDegree_eq]
  have hlt : e.degree<(s^2*Q*Z).degree := by rwa [degree_eq_natDegree hm.ne_zero,hd]
  have hx : (compactLowActualRow s Q e Z).IsMonicOfDegree (2*s.natDegree+Q.natDegree+a) :=
    ⟨(natDegree_add_eq_left_of_degree_lt hlt).trans hd,hm.add_of_left hlt⟩
  have hπx : ((π*Q)*compactLowActualRow s Q e Z).natDegree=2*(k+s.natDegree+Q.natDegree)+1 := by
    rw [(hπ.monic.mul hQ).natDegree_mul hx.monic,hπ.monic.natDegree_mul hQ,hπ.natDegree_eq,hx.natDegree_eq]
    omega
  exact axisD_monic_and_deg_of_odd_prod (hπ.monic.mul hQ) hx.monic hπx

set_option maxHeartbeats 4000000 in
omit [Fintype K] [CharP K 2] in
private theorem low_true_coprime_row {π s Q e Z W : K[X]} (hπ : Irreducible π)
    (hP : ¬ π ∣ compactLowActualRow s Q e Z) (he : IsCoprime (s^2*Q) e) :
    IsCoprime (π*Q) (compactLowActualRow s Q e (Z+π*W^2)) := by
  let Y := compactLowActualRow s Q e (Z+π*W^2)
  have h₁ : IsCoprime π Y := hπ.coprime_iff_not_dvd.mpr fun hd =>
    hP (by
      have hh : compactLowActualRow s Q e Z=Y-π*(s^2*Q*W^2) := by unfold Y compactLowActualRow; ring
      rw [hh]
      exact dvd_sub hd (dvd_mul_right ..))
  have h₂ := he.of_isCoprime_of_dvd_left (dvd_mul_left Q (s^2))
  obtain ⟨a,b,hh⟩ := h₂
  refine h₁.mul_left ⟨a-b*s^2*(Z+π*W^2),b,?_⟩
  unfold Y compactLowActualRow
  linear_combination hh

set_option maxHeartbeats 4000000 in
omit [Fintype K] [CharP K 2] in
private theorem low_mu_sq {P : K[X]} (hP : Squarefree P) : muK P^2=1 := by
  unfold muK
  rw [ite_eq_left hP,←pow_mul,mul_comm,pow_mul]
  norm_num

set_option maxHeartbeats 4000000 in
theorem longOnClass (C : Fin 2 → K[X]) (U : K[X]) {d : ℕ}
    (hd : 1 ≤ d) (hne : C 1 ≠ 0) (hdeg : (C 1).natDegree=d)
    (hs : U.IsMonicOfDegree (d+1) ∨ ((C 1).Monic ∧ U.natDegree ≤ d)) :
    ∃ γ : ℤ, |γ| ≤ 1 ∧ ∀ S : K[X], S.degree < (d:WithBot ℕ) →
      Part41e.freezeMod C ∣ S →
      muK ((U+S)^2+X*(C 1)^2) =
        γ * ∏ P ∈ irredSuppK (sqfreePartK (C 1)), chiMultiPK (C 1) {0} P (splitPairK (U+S)) := by
  rcases hs with h | ⟨hm,hu⟩
  · refine ⟨infSignK U (C 1) * chiSingleHcanK (oddModulus (C 1)) 0
        (splitPairK (Polynomial.C (C 1).leadingCoeff⁻¹*U)),?_,?_⟩
    · rw [abs_mul,abs_infSignK,one_mul]
      exact abs_chiSingleHcanK_le_one ..
    intro S hS hdiv
    have hf : (sqfullPartK (C 1))^2 ∣ Part41e.freezeMod C := by
      unfold Part41e.freezeMod
      exact dvd_mul_of_dvd_right
        (dvd_prod_of_mem (fun j => (sqfullPartK (C j))^2) (mem_univ 1)) _
    exact Part64.goldbachEvenRow_actual_on_class h (by omega) hne (by omega)
      (by simpa only [Nat.add_sub_cancel] using hS) (hf.trans hdiv)
  · refine ⟨oddInfSignK K d * chiSingleHcanK (C 1) 0 (splitPairK U),?_,?_⟩
    · rw [abs_mul,abs_oddInfSignK,one_mul]
      exact abs_chiSingleHcanK_le_one ..
    rintro S hS ⟨v,rfl⟩
    exact Part41e.odd_row_on_class C 1 U v hm hdeg hd
      ((natDegree_add_le ..).trans (max_le hu (natDegree_le_of_degree_le hS.le)))

set_option maxHeartbeats 4000000 in
theorem goldbachLow_mixed_frozen_product {a r k m : ℕ} {π Z R : K[X]}
    (hπ : π.IsMonicOfDegree r) (hir : Irreducible π)
    (hZ : Z.IsMonicOfDegree a) (ha : r+2*m=a+1) (hk : r+a=2*k+1) (hk₀ : 1≤k)
    (s Q e : Fin 2 → K[X])
    (hs : ∀ i, (s i).Monic) (hQm : ∀ i, (Q i).Monic) (hQsq : ∀ i, Squarefree (Q i))
    (hπQ : ∀ i, ¬ π ∣ Q i)
    (hπA : ∀ i, ¬ π ∣ compactLowActualRow (s i) (Q i) (e i) Z)
    (heC : ∀ i, IsCoprime ((s i)^2*Q i) (e i))
    (he₀ : (e 0).degree < ((2*(s 0).natDegree+(Q 0).natDegree+a:ℕ):WithBot ℕ))
    (he₁ : (e 1).IsMonicOfDegree (2*(s 1).natDegree+(Q 1).natDegree+a+gapN))
    (hTrace : coeffTrace π ≠ lowForbiddenTrace (Q 1) (e 1)) (hR : R.Monic)
    (hFit : (compactLowFreeze (fun i => compactLowOdd π (s i) (Q i) (e i) Z) R).natDegree+1 ≤ m) :
    let C := fun i => compactLowOdd π (s i) (Q i) (e i) Z
    let Rf := compactLowFreeze C R
    let ℓ := m-Rf.natDegree-1
    ∀ (w : degreeLT K Rf.natDegree) (t : K),
    let w₀ := w.val+Rf*(Polynomial.C t*X^ℓ)
    let Z₀ := Z+π*w₀^2
    let U := fun i => compactLowEven π (s i) (Q i) (e i) Z₀
    let L := fun i => (π*s i*Q i)*Rf
    ∃ b : ℤ, |b|≤1 ∧ ∀ x : degreeLT K ℓ,
      (∏ i, muK (compactLowActualRow (s i) (Q i) (e i) (Z+π*(w₀+Rf*x.val)^2))) =
        b * (∏ i, ∏ P ∈ irredSuppK (sqfreePartK (C i)),
          chiMultiPK (C i) {0} P (splitPairK (U i+L i*x.val))) := by
  intro C Rf ℓ w t w₀ Z₀ U L
  let d (i : Fin 2) := k+(s i).natDegree+(Q i).natDegree
  have hFit' : Rf.natDegree+1≤ m := hFit
  have hRm := compactLowFreeze_monic C hR
  have hℓ : Rf.natDegree+(ℓ+1)=m := by unfold ℓ; omega
  have hwd : w.val.degree < (m:WithBot ℕ) := (Polynomial.mem_degreeLT.mp w.2).trans_le
    (by exact_mod_cast (show Rf.natDegree≤ m by omega))
  have ht : (Polynomial.C t*X^ℓ : K[X]).degree < ((ℓ+1:ℕ):WithBot ℕ) :=
    (degree_C_mul_X_pow_le ℓ t).trans_lt (by exact_mod_cast Nat.lt_succ_self ℓ)
  have hw₀ : w₀.degree < (m:WithBot ℕ) := by
    have ht' := low_mul_degree_lt (f := Rf) le_rfl ht
    rw [hℓ] at ht'
    exact (degree_add_le ..).trans_lt (max_lt hwd ht')
  have hZ₀ := low_square_fibre_monic hπ hZ ha hw₀
  have hCr (i : Fin 2) : compactLowOdd π (s i) (Q i) (e i) Z₀ = C i :=
    (compactLow_actual_row_translate π (s i) (Q i) (e i) Z w₀).1
  have hbase₀ := goldbachLow_odd_shape hπ hZ₀ (hs 0) (hQm 0) hk he₀
  change (compactLowOdd π (s 0) (Q 0) (e 0) Z₀).Monic ∧
    (compactLowOdd π (s 0) (Q 0) (e 0) Z₀).natDegree=d 0 ∧ (U 0).natDegree≤d 0 at hbase₀
  rw [hCr 0] at hbase₀
  have hbase₁ := longShape hπ (hs 1) (hQm 1) he₁ hZ₀ hk hTrace
  let d₁ := (s 1).natDegree+(Q 1).natDegree+k+rise
  change compactLowOdd π (s 1) (Q 1) (e 1) Z₀ ≠ 0 ∧
    (compactLowOdd π (s 1) (Q 1) (e 1) Z₀).natDegree=d₁ ∧
    ((U 1).IsMonicOfDegree (d₁+1) ∨
      ((compactLowOdd π (s 1) (Q 1) (e 1) Z₀).Monic ∧ (U 1).natDegree≤d₁)) at hbase₁
  rw [hCr 1] at hbase₁
  obtain ⟨γ₁,hb₁,hclass⟩ := longOnClass C (U 1) (d:=d₁) (by unfold d₁; omega)
    hbase₁.1 hbase₁.2.1 hbase₁.2.2
  let γ₀ := oddInfSignK K (d 0)*chiSingleHcanK (C 0) 0 (splitPairK (U 0))
  let V (i : Fin 2) := π*Q i
  let b := (muK (V 0)*γ₀)*(muK (V 1)*γ₁)
  refine ⟨b,?_,?_⟩
  · have hb₀ : |γ₀| ≤ 1 := by
      unfold γ₀
      rw [abs_mul,abs_oddInfSignK,one_mul]
      exact abs_chiSingleHcanK_le_one ..
    have hb_i (i : Fin 2) (z : ℤ) (hz : |z| ≤ 1) : |muK (V i)*z| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (abs_muK_le_one (V i)) hz (abs_nonneg z) zero_le_one).trans_eq (one_mul _)
    unfold b
    rw [abs_mul]
    exact (mul_le_mul (hb_i 0 γ₀ hb₀) (hb_i 1 γ₁ hb₁)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  intro x
  let W := w₀+Rf*x.val
  let Y i := compactLowActualRow (s i) (Q i) (e i) (Z+π*W^2)
  let D' i := ∏ P ∈ irredSuppK (sqfreePartK (C i)), chiMultiPK (C i) {0} P (splitPairK (U i+L i*x.val))
  have hw : W.degree < (m:WithBot ℕ) := by
    have hx := low_mul_degree_lt (f := Rf) le_rfl (Polynomial.mem_degreeLT.mp x.2)
    have h := show Rf.natDegree+ℓ ≤ m by omega
    exact (degree_add_le ..).trans_lt (max_lt hw₀ (hx.trans_le (by exact_mod_cast h)))
  have hZw := low_square_fibre_monic hπ hZ ha hw
  have hTrans (i : Fin 2) : compactLowEven π (s i) (Q i) (e i) (Z+π*W^2)=U i+L i*x.val := by
    rw [(compactLow_actual_row_translate π (s i) (Q i) (e i) Z W).2]
    have hu : U i=compactLowEven π (s i) (Q i) (e i) Z+π*s i*Q i*w₀ :=
      (compactLow_actual_row_translate π (s i) (Q i) (e i) Z w₀).2
    rw [hu]; unfold W L; ring
  have hFrob (i : Fin 2) : V i*Y i=(U i+L i*x.val)^2+X*(C i)^2 := by
    calc
      _ = (compactLowEven π (s i) (Q i) (e i) (Z+π*W^2))^2 +
          X*(compactLowOdd π (s i) (Q i) (e i) (Z+π*W^2))^2 := axis_frob_identity _ _
      _ = _ := by rw [hTrans i,(compactLow_actual_row_translate π (s i) (Q i) (e i) Z W).1]
  have hMu (i : Fin 2) : muK (Y i)=muK (V i)*muK ((U i+L i*x.val)^2+X*(C i)^2) := by
    rw [←hFrob,muK_mul_coprime (low_true_coprime_row hir (hπA i) (heC i)),
      ←mul_assoc,←pow_two,low_mu_sq (squarefree_mul_of_isCoprime
        (hir.coprime_iff_not_dvd.mpr (hπQ i)) hir.squarefree (hQsq i)),one_mul]
  have hFreeze (i : Fin 2) : Part41e.freezeMod C ∣ L i*x.val :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_lcm_left (Part41e.freezeMod C) R) _) _
  have hOdd : muK ((U 0+L 0*x.val)^2+X*(C 0)^2) = γ₀*D' 0 := by
    have hh := (goldbachLow_odd_shape hπ hZw (hs 0) (hQm 0) hk he₀).2.2
    rw [hTrans 0] at hh
    obtain ⟨v,hv⟩ := hFreeze 0
    unfold γ₀ D'
    rw [hv] at hh ⊢
    exact Part41e.odd_row_on_class C 0 (U 0) v hbase₀.1 hbase₀.2.1
      (by unfold d; omega) hh
  have hEven : muK ((U 1+L 1*x.val)^2+X*(C 1)^2) = γ₁*D' 1 := by
    have hL : (L 1).natDegree = r+(s 1).natDegree+(Q 1).natDegree+Rf.natDegree := by
      unfold L
      rw [((hπ.monic.mul (hs 1)).mul (hQm 1)).natDegree_mul hRm,
        (hπ.monic.mul (hs 1)).natDegree_mul (hQm 1),hπ.monic.natDegree_mul (hs 1),hπ.natDegree_eq]
    have hx := low_mul_degree_lt (f := L 1) hL.le (Polynomial.mem_degreeLT.mp x.2)
    have hJ : r+(s 1).natDegree+(Q 1).natDegree+Rf.natDegree+ℓ ≤ d₁ := by unfold d₁; omega
    exact hclass (L 1*x.val) (hx.trans_le (by exact_mod_cast hJ)) (hFreeze 1)
  change (∏ i, muK (Y i)) = b*(∏ i,D' i)
  rw [Fin.prod_univ_two,Fin.prod_univ_two,hMu 0,hMu 1,hOdd,hEven]
  unfold b
  ring

end
end SuperPolyChar2.Gap

namespace SuperPolyChar2.Gap
variable [Lag]
open Part64 (coeffTrace goldbachLow_top_average goldbachLow_finite_affine_norm goldbachEvenRow_oddModulus_support goldbachEvenRow_dvd_scale)

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a3A GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part63 SuperPolyChar2.Part39a
open SuperPolyChar2.Part50SwanBridge
open scoped Classical

noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance LowGoodCubicfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i

set_option maxHeartbeats 4000000 in
omit [Fintype K] [CharP K 2] in
private theorem goldbachLow_mark_simple {P C : K[X]} (hp : P.Monic) (hir : Irreducible P)
    (hC : C ≠ 0) (hdiv : P ∣ C) (hS : ¬ P^2 ∣ C) :
    P ∈ irredSuppK (sqfreePartK C) := by
  have h0 := (dvd_iff_multK_pos hp hir.prime hC).mp hdiv
  have h1 : ¬ 2 ≤ multK C P := fun hh => hS ((pow_dvd_iff_multK_le hp hir.prime hC 2).mpr hh)
  exact mem_irredSuppK_sqfreePartK.mpr
    ⟨(mem_irredSuppK_iff hC).mpr ⟨hp,hir,hdiv⟩,by omega⟩

set_option maxHeartbeats 4000000 in
theorem goldbachLow_mixed_good_residue {a r k m H : ℕ} {π Z R : K[X]}
    (hp : π.IsMonicOfDegree r) (hπ : Irreducible π)
    (hZ : Z.IsMonicOfDegree a) (ha : r+2*m=a+1) (hk : r+a=2*k+1)
    (hk₀ : 1≤k) (hH : 1≤H)
    (s Q e P : Fin 2 → K[X]) (ρ : Fin 2 → ℕ)
    (hs : ∀ i, (s i).Monic) (hQm : ∀ i, (Q i).Monic) (hQsq : ∀ i, Squarefree (Q i))
    (hπQ : ∀ i, ¬ π ∣ Q i)
    (hπA : ∀ i, ¬ π ∣ compactLowActualRow (s i) (Q i) (e i) Z)
    (heC : ∀ i, IsCoprime ((s i)^2*Q i) (e i))
    (he₀ : (e 0).degree < ((2*(s 0).natDegree+(Q 0).natDegree+a:ℕ):WithBot ℕ))
    (he₁ : (e 1).IsMonicOfDegree (2*(s 1).natDegree+(Q 1).natDegree+a+gapN))
    (ht : coeffTrace π ≠ lowForbiddenTrace (Q 1) (e 1))
    (hPw : ∀ i, P i ∈ compactLowWitnessPool (ρ i) ((s 1)^2*Q 1) ((s 0)^2*Q 0))
    (hρ : Function.Injective ρ)
    (hR : R.Monic) (hRh : R.natDegree≤H)
    (hGood :
      let C := fun i => compactLowOdd π (s i) (Q i) (e i) Z
      (∀ i, P i ∣ C i ∧ ¬(P i)^2 ∣ C i) ∧ ¬ P 0 ∣ C 1 ∧
        (∀ i, (sqfullPartK (C i)).natDegree≤H))
    (hGap : ∀ i, 2*(s i).natDegree+(Q i).natDegree+r+rise+6*H+3≤ρ i)
    (hRoom : 2*ρ 0+5*H+3≤ m) (hOther : ρ 1+6*H+3≤ m) :
    let C := fun i => compactLowOdd π (s i) (Q i) (e i) Z
    let Rf := compactLowFreeze C R
    ∀ w : degreeLT K Rf.natDegree,
    |wAvg (fun x : degreeLT K (m-Rf.natDegree) =>
        ∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) (Z+π*(w.val+Rf*x.val)^2)):ℝ))| ≤
      compactLowCubicRate K (ρ 0) H := by
  intro C Rf w
  obtain ⟨hMarkers,hIso,hFull⟩ := hGood
  have hRf : Rf.natDegree≤5*H+2 := compactLowFreeze_degree C hR hRh hFull
  have hfit : Rf.natDegree+1≤ m := by omega
  let ℓ := m-Rf.natDegree-1
  have hℓ : ℓ+1=m-Rf.natDegree := by unfold ℓ; omega
  let f (W : K[X]) := ∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) (Z+π*W^2)):ℝ)
  have hCdeg (i : Fin 2) : C i ≠ 0 ∧ (C i).natDegree≤k+(s i).natDegree+(Q i).natDegree+rise := by
    fin_cases i
    · have h := goldbachLow_odd_shape hp hZ (hs 0) (hQm 0) hk he₀
      exact ⟨h.1.ne_zero,h.2.1.le.trans (Nat.le_add_right _ _)⟩
    · change C 1 ≠ 0 ∧ (C 1).natDegree≤k+(s 1).natDegree+(Q 1).natDegree+rise
      have h := longShape hp (hs 1) (hQm 1) he₁ hZ hk ht
      refine ⟨h.1,?_⟩
      have hd : (C 1).natDegree=(s 1).natDegree+(Q 1).natDegree+k+rise := h.2.1
      rw [hd]
      omega
  have hPC (i : Fin 2) := compactLowWitnessPool_spec.mp (hPw i)
  have hPi : Function.Injective P := by
    intro i j h
    exact hρ ((hPC i).2.2.1.symm.trans ((congrArg natDegree h).trans (hPC j).2.2.1))
  have hMark (i : Fin 2) : P i ∈ irredSuppK (sqfreePartK (C i)) :=
    goldbachLow_mark_simple (hPC i).1 (hPC i).2.1 (hCdeg i).1 (hMarkers i).1 (hMarkers i).2
  have hIso' (i : Fin 2) (hi : i ≠ 0) : ¬ P 0 ∣ C i := by
    have h : i=1 := by fin_cases i <;> simp_all
    rwa [h]
  let L (i : Fin 2) := (π*s i*Q i)*Rf
  have hpdeg : (P 0).natDegree=ρ 0 := (hPC 0).2.2.1
  have hGap0 := hGap 0
  have hpdegH : H<(P 0).natDegree := by omega
  have hnoRf : ¬ P 0 ∣ Rf := compactLowFreeze_target_unit C (hPC 0).2.1 hH hpdegH hR hRh hFull
  have hnoπ : ¬ P 0 ∣ π := by
    intro hd
    have hn := natDegree_le_of_dvd hd hp.monic.ne_zero
    rw [hp.natDegree_eq,hpdeg] at hn
    omega
  have hnoL₀ : ¬ P 0 ∣ s 0*Q 0 := by
    intro hd
    apply (hPC 0).2.2.2
    exact hd.trans ⟨((s 1)^2*Q 1)*s 0,by ring⟩
  have hUnit : ¬ P 0 ∣ L 0 := by
    intro hL
    rcases (hPC 0).2.1.prime.dvd_or_dvd hL with h | h
    · rw [mul_assoc] at h
      exact ((hPC 0).2.1.prime.dvd_or_dvd h).elim hnoπ hnoL₀
    · exact hnoRf h
  have hGeom (i : Fin 2) : (C i).natDegree+H≤ℓ+(P i).natDegree := by
    have h := hGap i
    have hsize := (hCdeg i).2
    rw [(hPC i).2.2.1]
    unfold ℓ
    omega
  have hErase : (univ : Finset (Fin 2)).erase 0={1} := by decide
  have hTail : (∑ i ∈ univ.erase (0:Fin 2), (P i).natDegree)+H≤ℓ := by
    rw [hErase,sum_singleton,(hPC 1).2.2.1]
    unfold ℓ
    omega
  let g (x : K[X]) := f (w.val+Rf*x)
  change |wAvg (fun x : degreeLT K (m-Rf.natDegree) => g x.val)| ≤ _
  rw [←hℓ]
  refine goldbachLow_top_average (ℓ := ℓ) g ?_
  intro t
  let w₀ := w.val+Rf*(Polynomial.C t*X^ℓ)
  let Z₀ := Z+π*w₀^2
  let U (i : Fin 2) := compactLowEven π (s i) (Q i) (e i) Z₀
  obtain ⟨b,hb,hEq⟩ := goldbachLow_mixed_frozen_product hp hπ hZ ha hk hk₀ s Q e hs hQm hQsq
    hπQ hπA heC he₀ he₁ ht hR hfit w t
  let c (i : Fin 2) := (C i).leadingCoeff⁻¹
  let N (i : Fin 2) := oddModulus (C i)
  let V (i : Fin 2) := Polynomial.C (c i)*U i
  let A (i : Fin 2) := Polynomial.C (c i)*L i
  have hNorm (w : K[X]) :
      (∏ i, ∏ P' ∈ irredSuppK (sqfreePartK (N i)),
        (chiMultiPK (N i) {0} P' (splitPairK (V i+A i*w)):ℝ)) =
      (∏ i, ∏ P' ∈ irredSuppK (sqfreePartK (C i)),
        (chiMultiPK (C i) {0} P' (splitPairK (U i+L i*w)):ℝ)) :=
    goldbachLow_finite_affine_norm C U L (fun i => (hCdeg i).1) w
  let f' (x : degreeLT K ℓ) := ∏ i, ∏ P' ∈ irredSuppK (sqfreePartK (N i)),
    (chiMultiPK (N i) {0} P' (splitPairK (V i+A i*x.val)):ℝ)
  have hx (x : degreeLT K ℓ) : g (Polynomial.C t*X^ℓ+x.val) = (b:ℝ)*f' x := by
    unfold g
    have h : w.val+Rf*(Polynomial.C t*X^ℓ+x.val)=w₀+Rf*x.val := by unfold w₀; ring
    rw [h]
    unfold f'
    rw [hNorm x.val]
    unfold f
    exact_mod_cast hEq x
  have hAvg : wAvg (fun x : degreeLT K ℓ => g (Polynomial.C t*X^ℓ+x.val))=(b:ℝ)*wAvg f' := by
    unfold wAvg
    simp only [hx,←mul_sum,mul_div_assoc]
  have hcn (i : Fin 2) : c i ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr (hCdeg i).1)
  have hN (i : Fin 2) : (N i).Monic := oddModulus_monic (hCdeg i).1
  have hNs (i : Fin 2) : sqfreePartK (N i)=sqfreePartK (C i) :=
    (goldbachEvenRow_oddModulus_support (hCdeg i).1).2.1
  have hNd (i : Fin 2) : (N i).natDegree=(C i).natDegree := by
    change (Polynomial.C (c i)*C i).natDegree=(C i).natDegree
    rw [natDegree_C_mul (hcn i)]
  have hNdiv (i : Fin 2) (q : K[X]) : q ∣ N i ↔ q ∣ C i :=
    goldbachEvenRow_dvd_scale (hcn i)
  have hNMark (i : Fin 2) : P i ∈ irredSuppK (sqfreePartK (N i)) := by
    rw [hNs i]; exact hMark i
  have hNGeom (i : Fin 2) : (N i).natDegree+H≤ℓ+(P i).natDegree := by
    rw [hNd i]; exact hGeom i
  have hA : ¬ P 0 ∣ A 0 := fun hd => hUnit ((goldbachEvenRow_dvd_scale (hcn 0)).mp hd)
  have hLeaf := Part41n.marked_dilated_walsh (m:=ℓ) (J:=H) (0:Fin 2) N P V A
    hN (fun i => (hPC i).1) (fun i => (hPC i).2.1) hPi hNMark
    (fun i hi hd => hIso' i hi ((hNdiv i _).mp hd))
    ((hNdiv 0 _).mpr (hMarkers 0).1) (fun hd => (hMarkers 0).2 ((hNdiv 0 _).mp hd))
    hA hpdegH.le (by rw [hpdeg]; unfold ℓ; omega) hNGeom hTail 0 0
  rw [hpdeg] at hLeaf
  simp only [AddMonoidHom.zero_apply,add_zero,GoldbachF2tExp2CorrAux.Part1.signZ2_zero,Int.cast_one,one_mul] at hLeaf
  have hG : |wAvg f'|^(512:ℕ)≤
      2/Real.sqrt ((qK K:ℝ)^(ρ 0))+511*((qK K:ℝ)^H)⁻¹ := by
    change |wAvg f'|^(512:ℕ) ≤ 2 / Real.sqrt ((qK K:ℝ)^(ρ 0)) +
      ((2:ℝ)^9-1)*((qK K:ℝ)^H)⁻¹ at hLeaf
    rw [show (2:ℝ)^9-1 = 511 by norm_num] at hLeaf
    exact hLeaf
  unfold compactLowCubicRate
  rw [hAvg]
  apply (Real.le_rpow_inv_iff_of_pos (abs_nonneg _) (by positivity) (show (0:ℝ)<512 by norm_num)).2
  rw [show (512:ℝ)=((512:ℕ):ℝ) by norm_num,Real.rpow_natCast,abs_mul]
  have hb' : |(b:ℝ)| ≤ 1 := by exact_mod_cast hb
  have hB : |(b:ℝ)| * |wAvg f'| ≤ |wAvg f'| :=
    (mul_le_mul_of_nonneg_right hb' (abs_nonneg (wAvg f'))).trans_eq (one_mul _)
  exact (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hB _).trans hG

end
end SuperPolyChar2.Gap


/- Source Part64LowGatedCubic -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Part64 (coeffTrace)
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part39a SuperPolyChar2.Part36b1b SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance LowGatedCubicfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i

set_option maxHeartbeats 4000000 in
omit [Fintype K] in
private theorem compactLow_gate_residue {R Rf : K[X]}
    (hR : R ∣ Rf) (π Z s Q e w x : K[X]) :
    R ∣ compactLowActualRow s Q e (Z+π*(w+Rf*x)^2) ↔
    R ∣ compactLowActualRow s Q e (Z+π*w^2) := by
  have h : compactLowActualRow s Q e (Z+π*(w+Rf*x)^2) =
      compactLowActualRow s Q e (Z+π*w^2) + (s^2*Q*π)*(Rf*x)^2 := by
    unfold compactLowActualRow
    rw [CharTwo.add_sq]
    ring
  have hdiv : R ∣ (s^2*Q*π)*(Rf*x)^2 :=
    dvd_mul_of_dvd_right ((hR.trans (dvd_mul_right Rf x)).trans (dvd_pow_self _ (by decide))) _
  rw [h]
  exact ⟨fun hh => by simpa using dvd_sub hh hdiv,fun hh => dvd_add hh hdiv⟩

omit [CharP K 2] in

private theorem compactLow_short_gate_mean_bound {h : K[X]} {H m : ℕ}
    (F : K[X] → K[X]) (f : K[X] → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ R ∈ compactLowShortTags h H,
      |wAvg (fun v : degreeLT K m => if R ∣ F v.val then f v.val else 0)| ≤ B) :
    |wAvg (fun v : degreeLT K m => compactLowShortGate h H (F v.val) * f v.val)| ≤
      ((monicDivisorsK h).card:ℝ)*B := by
  let S := compactLowShortTags h H
  have hEq : wAvg (fun v : degreeLT K m => compactLowShortGate h H (F v.val) * f v.val) =
      ∑ R ∈ S,(muK R:ℝ)*wAvg (fun v : degreeLT K m =>
        if R ∣ F v.val then f v.val else 0) := by
    unfold wAvg compactLowShortGate
    simp only [sum_mul]
    rw [sum_comm,sum_div]
    apply sum_congr rfl
    intro R _
    rw [← mul_div_assoc,mul_sum]
    congr 1
    apply sum_congr rfl
    intro v _
    by_cases h : R ∣ F v.val <;> simp [h]
  rw [hEq]
  calc
    _ ≤ ∑ R ∈ S, |(muK R:ℝ) * wAvg (fun v : degreeLT K m =>
        if R ∣ F v.val then f v.val else 0)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S,B := by
      apply sum_le_sum
      intro R hR
      rw [abs_mul, ← one_mul B]
      exact mul_le_mul (by exact_mod_cast abs_muK_le_one R) (hb R hR)
        (abs_nonneg _) (by norm_num)
    _ ≤ _ := by
      have hsub : S ⊆ monicDivisorsK h := (filter_subset ..).trans (filter_subset ..)
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub) hB

set_option maxHeartbeats 4000000 in
theorem goldbachLow_good_shortgate_full {a r k m H : ℕ} {π Z h : K[X]}
    (hp : IsMonicOfDegree π r) (hπ : Irreducible π)
    (hZ : IsMonicOfDegree Z a) (ha : r+2*m=a+1) (hk : r+a=2*k+1)
    (hk₀ : 1 ≤ k) (hH : 1 ≤ H) (hh : h ≠ 0)
    (s Q e P : Fin 2 → K[X]) (ρ : Fin 2 → ℕ)
    (hs : ∀ i, (s i).Monic) (hQm : ∀ i, (Q i).Monic)
    (hQsq : ∀ i, Squarefree (Q i))
    (hπQ : ∀ i, ¬ π ∣ Q i)
    (hπA : ∀ i, ¬ π ∣ compactLowActualRow (s i) (Q i) (e i) Z)
    (heC : ∀ i, IsCoprime ((s i)^2*Q i) (e i))
    (he₀ : (e 0).degree < ((2*(s 0).natDegree+(Q 0).natDegree+a:ℕ):WithBot ℕ))
    (he₁ : (e 1).IsMonicOfDegree (2*(s 1).natDegree+(Q 1).natDegree+a+gapN))
    (ht : coeffTrace π ≠ lowForbiddenTrace (Q 1) (e 1))
    (hPw : ∀ i, P i ∈ compactLowWitnessPool (ρ i) ((s 1)^2*Q 1) ((s 0)^2*Q 0))
    (hρ : Function.Injective ρ)
    (hGood :
      let C := fun i => compactLowOdd π (s i) (Q i) (e i) Z
      (∀ i, P i ∣ C i ∧ ¬(P i)^2 ∣ C i) ∧ ¬ P 0 ∣ C 1 ∧
        (∀ i, (sqfullPartK (C i)).natDegree ≤ H))
    (hGap : ∀ i, 2*(s i).natDegree+(Q i).natDegree+r+rise+6*H+3 ≤ ρ i)
    (hRoom : 2*ρ 0+5*H+3 ≤ m) (hOther : ρ 1+6*H+3 ≤ m) :
    |wAvg (fun v : degreeLT K m =>
      compactLowShortGate h H (compactLowActualRow (s 0) (Q 0) (e 0) (Z+π*v.val^2)) *
      ∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) (Z+π*v.val^2)):ℝ))| ≤
        ((monicDivisorsK h).card:ℝ)*compactLowCubicRate K (ρ 0) H := by
  let F (w : K[X]) := compactLowActualRow (s 0) (Q 0) (e 0) (Z+π*w^2)
  let g (w : K[X]) := ∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) (Z+π*w^2)):ℝ)
  refine compactLow_short_gate_mean_bound F g (by unfold compactLowCubicRate; positivity) ?_
  intro R hR
  obtain ⟨hS,hRh⟩ := mem_filter.mp hR
  obtain ⟨hR',_⟩ := mem_filter.mp hS
  have hRm := ((mem_monicDivisorsK hh).mp hR').1
  let C := fun i => compactLowOdd π (s i) (Q i) (e i) Z
  let Rf := compactLowFreeze C R
  have hRf : Rf.Monic := compactLowFreeze_monic C hRm
  have hRfD : Rf.natDegree ≤ 5*H+2 := compactLowFreeze_degree C hRm hRh hGood.2.2
  have h := Part41f.abs_box_mean_le_of_residue hRf (show Rf.natDegree ≤ m by omega)
    (fun W => if R ∣ F W then g W else 0) (compactLowCubicRate K (ρ 0) H) (fun w => by
      have hW (x : degreeLT K (m-Rf.natDegree)) : R ∣ F (w.val+Rf*x.val) ↔ R ∣ F w.val :=
        compactLow_gate_residue (dvd_lcm_right (Part41e.freezeMod C) R) π Z
          (s 0) (Q 0) (e 0) w.val x.val
      simp only [hW]
      by_cases hw : R ∣ F w.val
      · simp only [hw,ite_true]
        have hGood' := goldbachLow_mixed_good_residue hp hπ hZ ha hk hk₀ hH s Q e P ρ
          hs hQm hQsq hπQ hπA heC he₀ he₁ ht hPw hρ hRm hRh hGood hGap hRoom hOther w
        simpa only [wAvg,card_degreeLTK,Nat.cast_pow] using hGood'
      · simp only [hw,ite_false,sum_const_zero,zero_div,abs_zero]
        unfold compactLowCubicRate
        positivity)
  simpa only [wAvg,card_degreeLTK,Nat.cast_pow] using h
end
end SuperPolyChar2.Gap

namespace SuperPolyChar2.Gap
variable [Lag]
open Part64 (coeffTrace)
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part39a SuperPolyChar2.Part36b1b SuperPolyChar2.Part63
open scoped Classical BigOperators
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance LowMarkedMainfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance LowMarkedMainfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
private theorem compactLow_individual_witness_cap {D M F : K[X]} {ρ : ℕ}
    (hρ : 0 < ρ) (hF : F ≠ 0) :
    compactLowWitnessCount (compactLowWitnessPool ρ D M) F ≤ ((F.natDegree/ρ:ℕ):ℝ) := by
  rw [compactLow_witness_count_card]
  have hsub : (compactLowWitnessPool ρ D M).filter (· ∣ F) ⊆
      (monicIrredFinsetK K ρ).filter (· ∣ F) := by
    intro P hP
    obtain ⟨hp,hd⟩ := mem_filter.mp hP
    exact mem_filter.mpr ⟨(mem_lowDiagonalWitnessSet.mp hp).1,hd⟩
  exact_mod_cast (card_le_card hsub).trans (Part33a.card_irred_dvd_le hF hρ)

set_option maxHeartbeats 4000000 in
omit [Fintype K] [CharP K 2] in
private theorem compactLow_simple_of_small_squarefull {F P : K[X]}
    (hF : F ≠ 0) (hPm : P.Monic) (hP : Irreducible P)
    (hd : (sqfullPartK F).natDegree < P.natDegree) : ¬ P^2 ∣ F := by
  intro h2
  have hm := (pow_dvd_iff_multK_le hPm hP.prime hF 2).mp h2
  have hi := (mem_irredSuppK_iff hF).mpr
    ⟨hPm,hP,(dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans h2⟩
  have hdiv : P ∣ sqfullPartK F :=
    (dvd_pow_self _ (by omega : multK F P ≠ 0)).trans
      (dvd_prod_of_mem (fun Q => Q^multK F Q) (mem_filter.mpr ⟨hi,hm⟩))
  exact (not_le_of_gt hd) (natDegree_le_of_dvd hdiv (sqfullPartK_monic F).ne_zero)

set_option maxHeartbeats 4000000 in
private theorem compactLow_mark_pair_split {I J : Type*} (S : Finset I) (T : Finset J)
    (bad : Prop) [Decidable bad] (collision : I → Prop) [DecidablePred collision]
    {x A B : ℝ} (_hx : 0 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B) (hxB : x ≤ B)
    (hxA : ∀ p ∈ S, ∀ q ∈ T, ¬ bad → ¬ collision p → x ≤ A) :
    x * S.card * T.card ≤ S.card*T.card*A +
      B*(if bad then (S.card:ℝ)*T.card else 0) +
        B*((S.filter collision).card:ℝ)*T.card := by
  have hcardS : (0:ℝ) ≤ S.card := by positivity
  have hcardT : (0:ℝ) ≤ T.card := by positivity
  have hBT : (0:ℝ) ≤ B*((S.filter collision).card:ℝ)*T.card := by positivity
  by_cases h : bad
  · rw [ite_eq_left h]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxB hcardS) hcardT
    nlinarith only [h1,hBT,show 0 ≤ (S.card:ℝ)*T.card*A by positivity]
  · rw [ite_eq_right h,mul_zero,add_zero]
    let S₀ := S.filter (fun p => ¬ collision p)
    let S₁ := S.filter collision
    have hcard : (S.card:ℝ) = (S₀.card:ℝ)+S₁.card := by
      exact_mod_cast (card_filter_add_card_filter_not collision (s := S)).symm.trans
        (Nat.add_comm ..)
    have hGood : x * S₀.card * T.card ≤ A*S₀.card*T.card := by
      calc
        _ = ∑ p ∈ S₀, ∑ _q ∈ T,x := by simp [mul_comm,mul_left_comm,mul_assoc]
        _ ≤ ∑ _p ∈ S₀, ∑ _q ∈ T,A := by
          apply sum_le_sum
          intro p hp
          apply sum_le_sum
          intro q hq
          exact hxA p (mem_filter.mp hp).1 q hq h (mem_filter.mp hp).2
        _ = _ := by simp [mul_comm,mul_left_comm,mul_assoc]
    have hcoll := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hxB (by positivity : (0:ℝ) ≤ S₁.card)) hcardT
    have hA₀ : (S₀.card:ℝ) ≤ S.card := by exact_mod_cast card_filter_le _ _
    have hA1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hA₀ hcardT) hA
    change x * S.card * T.card ≤ S.card*T.card*A + B*S₁.card*T.card
    calc
      _ = x*S₀.card*T.card+x*S₁.card*T.card := by rw [hcard]; ring
      _ ≤ A*S₀.card*T.card+B*S₁.card*T.card := add_le_add hGood hcoll
      _ ≤ _ := by nlinarith only [hA1]

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
private theorem compactLow_short_product_abs {h : K[X]} (H : ℕ) (A : Fin 2 → K[X]) :
    |compactLowShortGate h H (A 0) * ∏ i, (muK (A i):ℝ)| ≤ ((monicDivisorsK h).card:ℝ) := by
  rw [abs_mul,Finset.abs_prod,← mul_one ((monicDivisorsK h).card:ℝ)]
  exact mul_le_mul (compactLow_short_gate_abs H _) (Finset.prod_le_one₀
    (fun _ _ => abs_nonneg _) (fun i _ => by exact_mod_cast abs_muK_le_one (A i)))
    (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (by positivity)

set_option maxHeartbeats 4000000 in
theorem goldbachLow_marked_short_main_le {a r k m H u : ℕ} {π h : K[X]}
    (hp : IsMonicOfDegree π r) (hir : Irreducible π) (hr : 0 < r)
    (hm : r+2*m=a+1) (hk : r+a=2*k+1) (hk₀ : 1 ≤ k) (hH : 1 ≤ H) (hh : h ≠ 0)
    (s Q e : Fin 2 → K[X]) (ρ : Fin 2 → ℕ)
    (hs : ∀ i, (s i).Monic) (hQm : ∀ i, (Q i).Monic) (hQsq : ∀ i, Squarefree (Q i))
    (he₀ : (e 0).degree < ((2*(s 0).natDegree+(Q 0).natDegree+a:ℕ):WithBot ℕ))
    (he₁ : (e 1).IsMonicOfDegree (2*(s 1).natDegree+(Q 1).natDegree+a+gapN))
    (ht : coeffTrace π ≠ lowForbiddenTrace (Q 1) (e 1))
    (hπ : IsCoprime π (((s 1)^2*Q 1)*((s 0)^2*Q 0)*h))
    (hh₀ : IsCoprime ((s 0)^2*Q 0) h) (hh₁ : IsCoprime ((s 1)^2*Q 1) h)
    (hlift : ((s 0)^2*Q 0)*e 1 = ((s 1)^2*Q 1)*e 0+h)
    (hρ : Function.Injective ρ)
    (hGap : ∀ i, 2*(s i).natDegree+(Q i).natDegree+r+rise+6*H+3 ≤ ρ i)
    (hRoom : 2*ρ 0+5*H+3 ≤ m) (hOther : ρ 1+6*H+3 ≤ m)
    (hsu : ∀ i, (s i).natDegree ≤ u) (hku : 3*u ≤ k) (hHu : 3*u ≤ H)
    (hFit : ∀ i, (s i).natDegree+(Q i).natDegree+rise+2*u ≤ k) :
    let D := (s 1)^2*Q 1
    let M := (s 0)^2*Q 0
    let Δ := compactLowCrossDet π (s 0) (Q 0) (e 0) (s 1) (Q 1) (e 1)
    let B i : ℝ := ((((s i).natDegree+(Q i).natDegree+k+(if i = (0:Fin 2) then 0 else rise))/ρ i:ℕ):ℝ)
    |𝔼 Z : MonicDegK K a,
      (compactLowShortGate h H (M*Z.val+e 0) *
        (∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) Z.val):ℝ))) *
      compactLowMaskedValue (ρ 0) (ρ 1) D M (s 0) (Q 0) (e 0) (s 1) (Q 1) (e 1) π Z| ≤
      ((monicDivisorsK h).card:ℝ) *
        (B 0*B 1*(compactLowCubicRate K (ρ 0) H +
          (((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 0).natDegree) +
           ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 1).natDegree))) +
          B 1 * ((Δ.natDegree/ρ 0:ℕ):ℝ)/(qK K:ℝ)^(min k (ρ 0))) := by
  intro D M Δ B
  let T : ℝ := (monicDivisorsK h).card
  let A (i : Fin 2) (F : K[X]) := compactLowActualRow (s i) (Q i) (e i) F
  let F (z : K[X]) := compactLowShortGate h H (A 0 z) * ∏ i, (muK (A i z):ℝ)
  let C (i : Fin 2) (U : MonicDegK K k) := longConductor π (s i) (Q i) (e i) U.val
  let S (i : Fin 2) := compactLowWitnessPool (ρ i) D M
  let V (i : Fin 2) (U : MonicDegK K k) := compactLowWitnessCount (S i) (C i U)
  let X (U : MonicDegK K k) := compactLowCrossCount (S 0) (C 0 U) (C 1 U)
  let bad (U : MonicDegK K k) := H < (sqfullPartK (C 0 U)).natDegree ∨ H < (sqfullPartK (C 1 U)).natDegree
  let I (U : MonicDegK K k) : ℝ := if bad U then 1 else 0
  let Cgood : ℝ := T*compactLowCubicRate K (ρ 0) H
  have hT : 0 ≤ T := by positivity
  have hG : 0 ≤ Cgood := by unfold Cgood compactLowCubicRate; positivity
  have hB (i : Fin 2) : 0 ≤ B i := by positivity
  have hρpos (i : Fin 2) : 0 < ρ i := by have h := hGap i; omega
  have hCU (i : Fin 2) (U : MonicDegK K k) :
      C i U ≠ 0 ∧ (C i U).natDegree=(s i).natDegree+(Q i).natDegree+k+(if i = (0:Fin 2) then 0 else rise) := by
    fin_cases i
    · have hc := compact_axis_conductor_degree (hs 0) (hQm 0) hp U hk he₀
      exact ⟨hc.monic.ne_zero,hc.natDegree_eq⟩
    · have hc := goldbachLow_even_conductor hp (hs 1) (hQm 1) he₁ hk ht U
      exact ⟨hc.1,hc.2.1⟩
  have hVU (i : Fin 2) (U : MonicDegK K k) : V i U ≤ B i := by
    have hC' := hCU i U
    have hdC : (C i U).natDegree = (s i).natDegree+(Q i).natDegree+k+(if i = (0:Fin 2) then 0 else rise) := hC'.2
    unfold V B
    rw [←hdC]
    exact compactLow_individual_witness_cap (hρpos i) hC'.1
  have hVU₀ (i : Fin 2) (U : MonicDegK K k) : 0 ≤ V i U := by
    unfold V
    rw [compactLow_witness_count_card]
    positivity
  have hX₀ (U : MonicDegK K k) : 0 ≤ X U := by
    unfold X
    rw [compactLow_cross_count_card]
    positivity
  have hπQ (i : Fin 2) : ¬ π ∣ Q i := by
    intro hdiv
    have hmul : Q i ∣ D*M*h := by
      fin_cases i
      · exact ⟨D*(s 0)^2*h,by change D*M*h = Q 0*(D*(s 0)^2*h); unfold M; ring⟩
      · exact ⟨(s 1)^2*M*h,by change D*M*h = Q 1*((s 1)^2*M*h); unfold D; ring⟩
    exact hir.not_isUnit (hπ.isUnit_of_dvd (hdiv.trans hmul))
  have heC (i : Fin 2) : IsCoprime ((s i)^2*Q i) (e i) := by
    obtain ⟨hM,hD⟩ := compactLow_lift_offsets_coprime hh₁ hh₀ hlift
    fin_cases i
    · exact hM
    · exact hD
  obtain ⟨base,hBase,hEq⟩ := compactLow_masked_axis_reindex
    (D := D) (M := M) (s₀ := s 0) (Q₀ := Q 0) (e := e 0)
    (s₁ := s 1) (Q₁ := Q 1) (f := e 1) (ρ := ρ 0) (σ := ρ 1) hp hir hr hm hk
  let g (U : MonicDegK K k) := wAvg (fun w : degreeLT K m => F ((base U).val+π*w.val^2))
  have hmean (U : MonicDegK K k) : (𝔼 w : degreeLT K m, F ((base U).val+π*w.val^2)) = g U := by
    rw [expect_eq_sum_div_card,card_univ]
    rfl
  have hbound (U : MonicDegK K k) : |g U| ≤ T := by
    rw [← hmean]
    refine (abs_expect_le _ _).trans ?_
    rw [← expect_const (s := (univ : Finset (degreeLT K m))) ⟨0,mem_univ _⟩ T]
    exact expect_le_expect fun w _ =>
      compactLow_short_product_abs H (fun i => A i ((base U).val+π*w.val^2))
  have hPoint (U : MonicDegK K k) :
      |g U * (if π ∣ A 0 (base U).val * A 1 (base U).val then 0 else V 0 U * V 1 U)| ≤
        B 0*B 1*Cgood + T*(B 0*B 1*I U) + T*(X U)*B 1 := by
    by_cases hMask : π ∣ A 0 (base U).val * A 1 (base U).val
    · rw [ite_eq_left hMask,mul_zero,abs_zero]
      exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (hB 0) (hB 1)) hG)
        (mul_nonneg hT (mul_nonneg (mul_nonneg (hB 0) (hB 1)) (by unfold I; split_ifs <;> norm_num))))
        (mul_nonneg (mul_nonneg hT (hX₀ U)) (hB 1))
    · rw [ite_eq_right hMask,abs_mul,abs_of_nonneg (mul_nonneg (hVU₀ 0 U) (hVU₀ 1 U)),← mul_assoc]
      let S₀ := (S 0).filter (· ∣ C 0 U)
      let S₁ := (S 1).filter (· ∣ C 1 U)
      have hz0 : (S₀.card:ℝ) = V 0 U := (compactLow_witness_count_card _ _).symm
      have hz1 : (S₁.card:ℝ) = V 1 U := (compactLow_witness_count_card _ _).symm
      have hx' : ((S₀.filter (· ∣ C 1 U)).card:ℝ) = X U := (compactLow_cross_count_card _ _ _).symm
      have hGoodPoint (P₀ : K[X]) (hp₀ : P₀ ∈ S₀) (P₁ : K[X]) (hp₁ : P₁ ∈ S₁)
          (hTgood : ¬bad U) (hColl : ¬P₀ ∣ C 1 U) : |g U| ≤ Cgood := by
        obtain ⟨hp₀,hdiv0⟩ := mem_filter.mp hp₀
        obtain ⟨hp₁,hdiv1⟩ := mem_filter.mp hp₁
        let P (i : Fin 2) := if i = 0 then P₀ else P₁
        have hPw (i : Fin 2) : P i ∈ S i := by
          fin_cases i
          · exact hp₀
          · exact hp₁
        have hPath (i : Fin 2) : compactLowOdd π (s i) (Q i) (e i) (base U).val = C i U := by
          unfold compactLowOdd compactLowActualRow C
          rw [← longConductor_eq_axisD,hBase]
        have hThickness (i : Fin 2) : (sqfullPartK (C i U)).natDegree ≤ H := by
          fin_cases i
          · exact le_of_not_gt (fun h => hTgood (.inl h))
          · exact le_of_not_gt (fun h => hTgood (.inr h))
        have hsimple (i : Fin 2) : ¬ (P i)^2 ∣ C i U := by
          obtain ⟨hpm,hirr,hd,_⟩ := compactLowWitnessPool_spec.mp (hPw i)
          have hdeg : (sqfullPartK (C i U)).natDegree < (P i).natDegree := by
            rw [hd]
            have h0 := hThickness i
            have h1 := hGap i
            omega
          exact compactLow_simple_of_small_squarefull (hCU i U).1 hpm hirr hdeg
        have hdiv (i : Fin 2) : P i ∣ C i U := by
          fin_cases i
          · exact hdiv0
          · exact hdiv1
        have hNoPi (i : Fin 2) : ¬ π ∣ A i (base U).val := by
          fin_cases i
          · exact fun d => hMask (dvd_mul_of_dvd_left d _)
          · exact fun d => hMask (dvd_mul_of_dvd_right d _)
        have hZ : IsMonicOfDegree (base U).val a := ⟨(base U).property.2,(base U).property.1⟩
        have h := goldbachLow_good_shortgate_full hp hir hZ hm hk hk₀ hH hh s Q e P ρ
          hs hQm hQsq hπQ hNoPi heC he₀ he₁ ht hPw hρ
          (by
            dsimp only
            simp only [hPath]
            exact ⟨fun i => ⟨hdiv i,hsimple i⟩,hColl,hThickness⟩)
          hGap hRoom hOther
        exact h
      have Hsplit := compactLow_mark_pair_split S₀ S₁ (bad U) (· ∣ C 1 U)
        (abs_nonneg (g U)) hG hT (hbound U) hGoodPoint
      rw [hz0,hz1,hx'] at Hsplit
      refine Hsplit.trans (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul (hVU 0 U) (hVU 1 U) (hVU₀ 1 U) (hB 0)) hG)
        ?_) ?_)
      · apply mul_le_mul_of_nonneg_left _ hT
        by_cases h : bad U
        · simp only [h,ite_true,I,mul_one]
          exact mul_le_mul (hVU 0 U) (hVU 1 U) (hVU₀ 1 U) (hB 0)
        · simp [h,I]
      · exact mul_le_mul_of_nonneg_left (hVU 1 U) (mul_nonneg hT (hX₀ U))
  obtain ⟨hC₀,hC₁⟩ := compactLow_thick_offset_units (hQsq 0) (hQsq 1) hπ hh₀ hh₁ hlift
  have hThickness : (𝔼 U : MonicDegK K k, I U) ≤
      ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 0).natDegree) +
      ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 1).natDegree) := by
    calc
      _ ≤ 𝔼 U : MonicDegK K k,
          ((if H < (sqfullPartK (C 0 U)).natDegree then (1:ℝ) else 0) +
           (if H < (sqfullPartK (C 1 U)).natDegree then (1:ℝ) else 0)) := by
        apply expect_le_expect
        intro U _
        unfold I bad
        by_cases h0 : H < (sqfullPartK (C 0 U)).natDegree <;>
          by_cases h1 : H < (sqfullPartK (C 1 U)).natDegree <;> simp [h0,h1]
      _ ≤ _ := by
        rw [expect_add_distrib]
        exact add_le_add (compactLow_thick_row_mean hp (hs 0) (hQm 0) hk he₀ hC₀ (hsu 0) hku hHu (by have := hFit 0; omega))
          (goldbachLow_even_thick_mean hp (hs 1) (hQm 1) hk he₁ ht hC₁ (hsu 1) hku hHu (hFit 1))
  have hColl := compactLow_cross_witness_tail (k := k) (hρpos 0) hir hπ hlift
  change |𝔼 Z : MonicDegK K a, F Z.val * compactLowMaskedValue (ρ 0) (ρ 1) D M
    (s 0) (Q 0) (e 0) (s 1) (Q 1) (e 1) π Z| ≤ _
  rw [hEq F]
  simp_rw [hmean]
  change |𝔼 U : MonicDegK K k, g U *
    (if π ∣ A 0 (base U).val * A 1 (base U).val then 0 else V 0 U * V 1 U)| ≤ _
  calc
    _ ≤ 𝔼 U : MonicDegK K k, (B 0*B 1*Cgood + T*(B 0*B 1*I U) + T*X U*B 1) :=
      (abs_expect_le _ _).trans (expect_le_expect fun U _ => hPoint U)
    _ ≤ _ := by
      have hU : (univ : Finset (MonicDegK K k)).Nonempty :=
        ⟨⟨Polynomial.X^k,(monic_X (R:=K)).pow _,by simp⟩,mem_univ _⟩
      simp only [expect_add_distrib,expect_const hU,← mul_expect,← expect_mul]
      have h1 : (𝔼 U : MonicDegK K k, I U) ≤
          ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 0).natDegree) +
            ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 1).natDegree) := hThickness
      have h2 : (𝔼 U : MonicDegK K k, X U) ≤
          ((Δ.natDegree/ρ 0:ℕ):ℝ)/(qK K:ℝ)^(min k (ρ 0)) := hColl
      calc
        _ ≤ B 0*B 1*Cgood +
          T*(B 0*B 1*(((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 0).natDegree) +
            ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 1).natDegree))) +
          T*(((Δ.natDegree/ρ 0:ℕ):ℝ)/(qK K:ℝ)^(min k (ρ 0)))*B 1 := by
            exact add_le_add (add_le_add le_rfl
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h1 (mul_nonneg (hB 0) (hB 1))) hT))
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hT) (hB 1))
        _ = _ := by
          unfold Cgood T
          ring

end
end SuperPolyChar2.Gap


/- Source Part64LowAverageStatement -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Part64 (coeffTrace)
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A Part32a Part39a Part36b1b
open SuperPolyChar2.Part63
open scoped Classical BigOperators
noncomputable section
noncomputable local instance LowAverageStatementfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance LowAverageStatementfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

set_option maxHeartbeats 4000000 in
def GoldbachLowActualAverageStatement (K : Type*) [Field K] [Fintype K] : Prop :=
    ∃ Cq : ℝ, 0 < Cq ∧
    ∀ {n a r k m u : ℕ} {h : K[X]} (_hn : 2000 ≤ n) (_hh : h ≠ 0)
    (_hdeg : h.natDegree ≤ n) (_ha : n/1000 ≤ a) (_hk₀ : 1 ≤ k)
    (_hr : 0 < r) (_hra : r ≤ a) (_hm : r+2*m=a+1) (_hk : r+a=2*k+1)
    (s Q e : Fin 2 → K[X]) (ρ : Fin 2 → ℕ)
    (_hs : ∀ i, (s i).Monic) (_hQm : ∀ i, (Q i).Monic) (_hQsq : ∀ i, Squarefree (Q i))
    (_he₀ : (e 0).degree < ((2*(s 0).natDegree+(Q 0).natDegree+a:ℕ):WithBot ℕ))
    (_he₁ : (e 1).IsMonicOfDegree (2*(s 1).natDegree+(Q 1).natDegree+a+gapN))
    (_hh₀ : IsCoprime ((s 0)^2*Q 0) h) (_hh₁ : IsCoprime ((s 1)^2*Q 1) h)
    (_hlift : ((s 0)^2*Q 0)*e 1 = ((s 1)^2*Q 1)*e 0+h)
    (_hρ : Function.Injective ρ)
    (_hGap : ∀ i, 2*(s i).natDegree+(Q i).natDegree+r+rise+6*(n/1000)+3 ≤ ρ i)
    (_hRoom : 2*ρ 0+5*(n/1000)+3 ≤ m) (_hOther : ρ 1+6*(n/1000)+3 ≤ m)
    (_hρFit : ρ 0+ρ 1 ≤ m)
    (_hsu : ∀ i, (s i).natDegree ≤ u) (_hku : 3*u ≤ k) (_hHu : 3*u ≤ n/1000)
    (_hFit : ∀ i, (s i).natDegree+(Q i).natDegree+rise+2*u ≤ k)
    (Axes : Finset K[X]) (_hAxes : Axes.Nonempty)
    (_hAxis : ∀ π ∈ Axes, IsMonicOfDegree π r ∧ Irreducible π ∧
      IsCoprime π (((s 1)^2*Q 1)*((s 0)^2*Q 0)*h) ∧
      coeffTrace π ≠ lowForbiddenTrace (Q 1) (e 1))
    (_hC : compactLowWitnessDensity (ρ 0) ((s 1)^2*Q 1) ((s 0)^2*Q 0) *
      compactLowWitnessDensity (ρ 1) ((s 1)^2*Q 1) ((s 0)^2*Q 0) ≠ 0),
    let D := (s 1)^2*Q 1
    let M := (s 0)^2*Q 0
    let C := compactLowWitnessDensity (ρ 0) D M * compactLowWitnessDensity (ρ 1) D M
    let B := gapWitnessCap k (ρ 0) (ρ 1) (s 0) (Q 0) (s 1) (Q 1)
    let B₁ := ((((s 1).natDegree+(Q 1).natDegree+k+rise)/ρ 1:ℕ):ℝ)
    let H := n/1000
    let L := (r+(Q 0).natDegree+(Q 1).natDegree+h.natDegree)/2
    |𝔼 Z : MonicDegK K a, if IsCoprime h (D*(M*Z.val+e 0)) then
      (∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) Z.val):ℝ)) else 0| ≤
      √(2*(B+C)^2/((Axes.card:ℝ)*C^2)+4*B^2/(C^2*(qK K:ℝ)^r)) +
      Cq*(B/C)*(qK K:ℝ)^(-(1/4000:ℝ)*(n:ℝ)) +
      ((monicDivisorsK h).card:ℝ) *
        (B*(compactLowCubicRate K (ρ 0) H +
          (((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 0).natDegree) +
           ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 1).natDegree))) +
          B₁ * ((L/ρ 0:ℕ):ℝ)/(qK K:ℝ)^(min k (ρ 0)))/C

end
end SuperPolyChar2.Gap


/- Source Part64LowActualAverage -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Part64 (coeffTrace)
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A Part32a Part39a Part36b1b
open SuperPolyChar2.Part63
open scoped Classical BigOperators
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance LowActualAveragefintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance LowActualAveragefintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

set_option maxHeartbeats 4000000 in
private theorem compactLow_axisWitness_abs_le {I X : Type*}
    (A : Finset I) (hA : A.Nonempty) (p B : ℝ) (hp : 0 ≤ p)
    (W : I → X → ℝ) (Z : X) (hW : ∀ π ∈ A, |W π Z| ≤ B) :
    |axisWitness A p W Z| ≤ B/p := by
  rw [axisWitness,abs_div,abs_of_nonneg hp]
  exact div_le_div_of_nonneg_right
    ((abs_expect_le _ _).trans (by
      rw [← expect_const hA B]
      apply expect_le_expect
      exact hW)) hp

set_option maxHeartbeats 4000000 in
private theorem compactLow_insert_abs_le {I X : Type*}
    (A : Finset I) (S : Finset X) (p : ℝ) (W : I → X → ℝ) (f : X → ℝ) (v : ℝ)
    (hf : ∀ X ∈ S, |f X| ≤ 1)
    (hv : (𝔼 Z ∈ S, (axisWitness A p W Z-1)^2) ≤ v) :
    |(𝔼 Z ∈ S, f Z) - (𝔼 Z ∈ S, f Z*axisWitness A p W Z)| ≤ √v := by
  have hv0 : (0:ℝ) ≤ (𝔼 Z ∈ S, (axisWitness A p W Z-1)^2) :=
    expect_nonneg fun Z _ => sq_nonneg _
  have hf1 : (𝔼 Z ∈ S, (f Z)^2) ≤ 1 := by
    by_cases hS : S.Nonempty
    · rw [← expect_const hS (1:ℝ)]
      apply expect_le_expect
      intro Z hz
      rw [← sq_abs,← one_pow 2]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf Z hz) _
    · simp [not_nonempty_iff_eq_empty.mp hS]
  have h0 := (axisWitness_insert_sq_le A S p W f).trans
    ((mul_le_mul_of_nonneg_right hf1 hv0).trans ((one_mul _).le.trans hv))
  have h := Real.sqrt_le_sqrt h0
  rw [Real.sqrt_sq_eq_abs] at h
  rwa [abs_sub_comm]

set_option maxHeartbeats 4000000 in
theorem goldbachLow_actual_average : GoldbachLowActualAverageStatement K := by
  unfold GoldbachLowActualAverageStatement
  obtain ⟨Cq,hCq,hgate⟩ := compactLow_weighted_gate_floor (K := K)
  refine ⟨Cq,hCq,?_⟩
  intro n a r k m u h hn hh hdeg ha hk₀ hr hra hm hk s Q e ρ hs hQm hQsq he₀ he₁ hh₀ hh₁
    hlift hρ hGap hRoom hOther hρFit hsu hku hHu hFit Axes hAxes hAxis hC D M C B B₁ H L
  let A (Z : K[X]) := M*Z+e 0
  let IsU (Z : MonicDegK K a) := IsCoprime h (D*A Z.val)
  let μ (Z : MonicDegK K a) := ∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) Z.val):ℝ)
  let F (Z : MonicDegK K a) := if IsU Z then μ Z else 0
  let G (Z : MonicDegK K a) := compactLowShortGate h H (A Z.val)*μ Z
  let W := compactLowMaskedValue (a := a) (ρ 0) (ρ 1) D M (s 0) (Q 0) (e 0) (s 1) (Q 1) (e 1)
  let Y := axisWitness Axes C W
  let Rv := 2*(B+C)^2/((Axes.card:ℝ)*C^2)+4*B^2/(C^2*(qK K:ℝ)^r)
  let Rg := Cq*(B/C)*(qK K:ℝ)^(-(1/4000:ℝ)*(n:ℝ))
  let Rt := ((monicDivisorsK h).card:ℝ) *
        (B*(compactLowCubicRate K (ρ 0) H +
          (((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 0).natDegree) +
           ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 1).natDegree))) +
          B₁ * ((L/ρ 0:ℕ):ℝ)/(qK K:ℝ)^(min k (ρ 0)))
  change |𝔼 Z, F Z| ≤ √Rv+Rg+Rt/C
  have hHr : 1 ≤ H := by unfold H; omega
  have hρr (i : Fin 2) : r ≤ ρ i := by have h := hGap i; omega
  have hρpos (i : Fin 2) : 0 < ρ i := hr.trans_le (hρr i)
  have hC0 : 0 ≤ C := by unfold C compactLowWitnessDensity; positivity
  have hB0 : 0 ≤ B := by unfold B gapWitnessCap; positivity
  have hB₁ : 0 ≤ B₁ := by unfold B₁; positivity
  have hμ (Z : MonicDegK K a) : |μ Z| ≤ 1 := by
    unfold μ
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
      (fun i _ => by exact_mod_cast abs_muK_le_one (compactLowActualRow (s i) (Q i) (e i) Z.val))
  have hW (π : K[X]) (hp : π ∈ Axes) (Z : MonicDegK K a) : |W π Z| ≤ B := by
    unfold W compactLowMaskedValue
    split_ifs
    · rw [abs_zero]
      exact hB0
    · exact goldbachLow_two_conductor_raw_cap (hAxis π hp).1 (hAxis π hp).2.2.2 hk
        (hρpos 0) (hρpos 1) (hs 0) (hQm 0) (hs 1) (hQm 1) he₀ he₁ Z
  have hnd {π : K[X]} (hp : π ∈ Axes) : ¬π ∣ D*M :=
    fun h => (hAxis π hp).2.1.not_isUnit ((hAxis π hp).2.2.1.isUnit_of_dvd (dvd_mul_of_dvd_left h _))
  have hV : (𝔼 Z : MonicDegK K a,(Y Z-1)^2) ≤ Rv :=
    goldbachLow_actual_masked_variance Axes hAxes
      (fun π hp => ⟨(hAxis π hp).1,(hAxis π hp).2.1,hnd hp,(hAxis π hp).2.2.2⟩)
      hr hra hm hk (hρr 0) (hρr 1) (fun hz => (by decide : (0:Fin 2) ≠ 1) (hρ hz))
      hρFit (hs 0) (hQm 0) (hs 1) (hQm 1) rfl rfl he₀ he₁ hC
  have hVar := compactLow_insert_abs_le Axes (univ : Finset (MonicDegK K a)) C W F Rv
    (fun Z _ => by unfold F; split_ifs <;> simp [hμ Z]) hV
  have hG : |(𝔼 Z : MonicDegK K a, F Z*Y Z) - (𝔼 Z : MonicDegK K a, G Z*Y Z)| ≤ Rg := by
    have hw (Z : MonicDegK K a) : |μ Z*Y Z| ≤ B/C := by
      rw [abs_mul]
      exact (mul_le_mul (hμ Z) (compactLow_axisWitness_abs_le Axes hAxes C B hC0 W Z
        (fun π hp => hW π hp Z)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hhg := hgate (b := e 0) hn hh hdeg hh₁.symm hh₀ ha (fun Z => μ Z*Y Z) (B/C)
      (div_nonneg hB0 hC0) hw
    rw [← expect_sub_distrib, compactLow_full_expect, abs_div,
      abs_of_nonneg (show (0:ℝ) ≤ (qK K:ℝ)^a by positivity)]
    have hSum : (∑ Z : MonicDegK K a, (F Z*Y Z-G Z*Y Z)) =
        ∑ Z : MonicDegK K a,
          ((if IsCoprime h (D*(M*Z.val+e 0)) then μ Z*Y Z else 0)-
            compactLowShortGate h H (M*Z.val+e 0)*(μ Z*Y Z)) := by
      apply sum_congr rfl
      intro Z _
      simp only [F,G,IsU,A,ite_mul,zero_mul,mul_assoc]
    rwa [hSum]
  have hRT : |𝔼 Z : MonicDegK K a, G Z*Y Z| ≤ Rt/C := by
    rw [compactLow_expect_axisWitness,abs_div,abs_of_nonneg hC0]
    apply div_le_div_of_nonneg_right _ hC0
    refine (abs_expect_le _ _).trans ?_
    rw [← expect_const hAxes Rt]
    apply expect_le_expect
    intro π hp
    obtain ⟨hmπ,hir,hπ,ht⟩ := hAxis π hp
    have h0 := goldbachLow_marked_short_main_le hmπ hir hr hm hk hk₀ hHr hh
      s Q e ρ hs hQm hQsq he₀ he₁ ht hπ hh₀ hh₁ hlift
      hρ hGap hRoom hOther hsu hku hHu hFit
    have hΔ := compactLow_cross_det_degree (π := π) hlift
    have hdl : (compactLowCrossDet π (s 0) (Q 0) (e 0) (s 1) (Q 1) (e 1)).natDegree ≤ L := by
      unfold L
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
      rw [Nat.mul_comm,←hmπ.natDegree_eq]
      exact hΔ
    refine h0.trans ?_
    dsimp only
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.div_le_div_right hdl) hB₁) (by positivity))
  let x := 𝔼 Z : MonicDegK K a, F Z
  let y := 𝔼 Z : MonicDegK K a, F Z*Y Z
  let z := 𝔼 Z : MonicDegK K a, G Z*Y Z
  change |x| ≤ _
  calc
    _ = |(x-y)+(y-z)+z| := by ring_nf
    _ ≤ |x-y|+|y-z|+|z| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add hVar hG) hRT

end
end SuperPolyChar2.Gap
