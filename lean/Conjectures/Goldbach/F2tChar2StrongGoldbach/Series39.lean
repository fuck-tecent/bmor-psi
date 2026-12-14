import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series04
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series05
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series11
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series18
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series20
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series33
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series35
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series37
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series38
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

-- Adapted for this bundle from SuperPolyChar2.Part63LowDiagonalGate. See entry for licenses and changes.
section Part63LowDiagonalGate
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part29b Part36b1b
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance localFinite39x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
theorem compactLow_divisors_normalize {h : K[X]} (he : h ≠ 0) :
    monicDivisorsK (normalize h) = monicDivisorsK h := by
  have hn := monic_normalize he
  ext R
  rw [mem_monicDivisorsK hn.ne_zero,mem_monicDivisorsK he]
  exact and_congr_right fun _ =>
    ⟨fun d => d.trans (associated_normalize h).symm.dvd,
      fun d => d.trans (associated_normalize h).dvd⟩

set_option maxHeartbeats 4000000 in
theorem compactLow_unit_expand {h : K[X]} (he : h ≠ 0) (F : K[X]) :
    (if IsCoprime h F then (1:ℝ) else 0) =
      ∑ R ∈ monicDivisorsK h, if R ∣ F then (muK R:ℝ) else 0 := by
  have hn := monic_normalize he
  have hc : IsCoprime F (normalize h) ↔ IsCoprime h F :=
    ⟨fun g => (g.of_isCoprime_of_dvd_right (associated_normalize h).dvd).symm,
      fun g => g.symm.of_isCoprime_of_dvd_right (associated_normalize h).symm.dvd⟩
  simpa only [Part46l5.unit_mk_iff, hc,compactLow_divisors_normalize he] using
    principal_unit_expansion hn F

set_option maxHeartbeats 4000000 in
def compactLowSquarefreeTags (h : K[X]) : Finset K[X] :=
  (monicDivisorsK h).filter Squarefree

set_option maxHeartbeats 4000000 in
def compactLowShortTags (h : K[X]) (H : ℕ) : Finset K[X] :=
  (compactLowSquarefreeTags h).filter (fun R => R.natDegree ≤ H)

set_option maxHeartbeats 4000000 in
def compactLowLongTags (h : K[X]) (H : ℕ) : Finset K[X] :=
  (compactLowSquarefreeTags h).filter (fun R => H < R.natDegree)

set_option maxHeartbeats 4000000 in
def compactLowShortGate (h : K[X]) (H : ℕ) (F : K[X]) : ℝ :=
  ∑ R ∈ compactLowShortTags h H, if R ∣ F then (muK R:ℝ) else 0

set_option maxHeartbeats 4000000 in
def compactLowLongGate (h : K[X]) (H : ℕ) (F : K[X]) : ℝ :=
  ∑ R ∈ compactLowLongTags h H, if R ∣ F then (muK R:ℝ) else 0

set_option maxHeartbeats 4000000 in
theorem compactLow_real_gate_split {h : K[X]} (he : h ≠ 0) (H : ℕ) (F : K[X]) :
    (if IsCoprime h F then (1:ℝ) else 0) =
      compactLowShortGate h H F + compactLowLongGate h H F := by
  have hfil : compactLowLongTags h H =
      (compactLowSquarefreeTags h).filter (fun R => ¬ R.natDegree ≤ H) := by
    simp only [compactLowLongTags,not_le]
  unfold compactLowShortGate compactLowLongGate
  rw [hfil,compactLowShortTags,sum_filter_add_sum_filter_not,compactLow_unit_expand he]
  symm
  apply sum_subset (filter_subset ..)
  intro R _ hR
  by_cases hg : R ∣ F
  · have hsq : ¬ Squarefree R := fun hsq => hR (mem_filter.mpr ⟨‹_›,hsq⟩)
    simp [hg,muK_of_not_squarefree hsq]
  · simp [hg]

set_option maxHeartbeats 4000000 in
theorem compactLow_affine_count {a : ℕ} {R M b : K[X]}
    (hR : R.Monic) (hM : IsCoprime M R) :
    ((univ : Finset (MonicDegK K a)).filter (fun Z => R ∣ M*Z.val+b)).card ≤
      qK K^(a-min a R.natDegree) := by
  by_cases h : R.natDegree ≤ a
  · rw [min_eq_right h,Part33a.card_monicDegK_ap_dvd hR hM h]
  · rw [min_eq_left (by omega : a ≤ R.natDegree),Nat.sub_self,pow_zero]
    exact Part33a.card_monicDegK_ap_dvd_le_one hR hM (by omega)

set_option maxHeartbeats 4000000 in
theorem compactLow_short_witness_coprime {P D M R h : K[X]} {S : Finset K[X]} {H : ℕ}
    (hP : P ∈ lowDiagonalWitnessSet S D M) (hp : Irreducible P) (hρ : H < P.natDegree)
    (h0 : h ≠ 0) (hR : R ∈ compactLowShortTags h H) :
    IsCoprime P R ∧ ¬ P ∣ D*M := by
  obtain ⟨hRs,hd⟩ := mem_filter.mp hR
  have hm := ((mem_monicDivisorsK h0).mp (mem_filter.mp hRs).1).1
  refine ⟨hp.coprime_iff_not_dvd.mpr ?_,(mem_lowDiagonalWitnessSet.mp hP).2⟩
  intro hdiv
  have hle := natDegree_le_of_dvd hdiv hm.ne_zero
  omega

set_option maxHeartbeats 4000000 in
theorem compactLow_long_gate_bound {a H : ℕ} {h M b : K[X]} (he : h ≠ 0)
    (hM : IsCoprime M h) (ha : H ≤ a) (W : MonicDegK K a → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hW : ∀ Z, |W Z| ≤ C) :
    (∑ Z : MonicDegK K a, |compactLowLongGate h H (M*Z.val+b) * W Z|) ≤
      C*((monicDivisorsK h).card:ℝ)*(qK K:ℝ)^(a-H) := by
  let T := compactLowLongTags h H
  let g (R : K[X]) (Z : MonicDegK K a) := (if R ∣ M*Z.val+b then (muK R:ℝ) else 0)*W Z
  have hTk : T ⊆ monicDivisorsK h :=
    (filter_subset ..).trans (filter_subset ..)
  calc
    _ ≤ ∑ Z : MonicDegK K a, ∑ R ∈ T, |g R Z| := by
      unfold compactLowLongGate
      simp only [sum_mul]
      exact sum_le_sum fun Z _ => abs_sum_le_sum_abs _ _
    _ = ∑ R ∈ T, ∑ Z : MonicDegK K a, |g R Z| := sum_comm
    _ ≤ ∑ _ ∈ T, C*(qK K:ℝ)^(a-H) := by
      apply sum_le_sum
      intro R hR
      obtain ⟨hm,hD⟩ := (mem_monicDivisorsK he).mp (hTk hR)
      have hdeg : H ≤ R.natDegree := le_of_lt (mem_filter.mp hR).2
      let U := (univ : Finset (MonicDegK K a)).filter (fun Z => R ∣ M*Z.val+b)
      have hu : (U.card:ℝ) ≤ (qK K:ℝ)^(a-H) := by
        exact_mod_cast (compactLow_affine_count (b := b) hm (hM.of_isCoprime_of_dvd_right hD)).trans
          (Nat.pow_le_pow_right (by have := Fintype.card_pos (α := K); exact this) (by omega))
      have hg : (∑ Z : MonicDegK K a, |g R Z|) =
          ∑ Z ∈ U, |(muK R:ℝ)*W Z| := by
        rw [show U = (univ : Finset (MonicDegK K a)).filter (fun Z => R ∣ M*Z.val+b) from rfl,
          sum_filter]
        apply sum_congr rfl
        intro Z _
        by_cases hZ : R ∣ M*Z.val+b <;> simp [g,hZ]
      rw [hg, mul_comm]
      calc
        _ ≤ ∑ _ ∈ U,C := by
          apply sum_le_sum
          intro Z _
          rw [abs_mul, ← one_mul C]
          exact mul_le_mul (by exact_mod_cast abs_muK_le_one R) (hW Z)
            (abs_nonneg _) (by norm_num)
        _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hu hC
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hcard : (T.card:ℝ) ≤ ((monicDivisorsK h).card:ℝ) := by exact_mod_cast card_le_card hTk
      exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 4000000 in
theorem compactLow_weighted_gate_error {a H : ℕ} {h D M b : K[X]} (he : h ≠ 0)
    (hD : IsCoprime h D) (hM : IsCoprime M h) (ha : H ≤ a) (W : MonicDegK K a → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hW : ∀ Z, |W Z| ≤ C) :
    |∑ Z : MonicDegK K a, ((if IsCoprime h (D*(M*Z.val+b)) then W Z else 0) -
      compactLowShortGate h H (M*Z.val+b)*W Z)| / (qK K:ℝ)^a ≤
      C*((monicDivisorsK h).card:ℝ)/(qK K:ℝ)^H := by
  have hEq (Z : MonicDegK K a) : (if IsCoprime h (D*(M*Z.val+b)) then W Z else 0) -
      compactLowShortGate h H (M*Z.val+b)*W Z = compactLowLongGate h H (M*Z.val+b)*W Z := by
    have hc : IsCoprime h (D*(M*Z.val+b)) ↔ IsCoprime h (M*Z.val+b) :=
      ⟨fun g => g.of_isCoprime_of_dvd_right (dvd_mul_left _ _),hD.mul_right⟩
    rw [hc,← show (if IsCoprime h (M*Z.val+b) then 1 else 0) * W Z =
      (if IsCoprime h (M*Z.val+b) then W Z else 0) by split_ifs <;> simp,
      compactLow_real_gate_split he H]
    ring
  simp_rw [hEq]
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have h := (abs_sum_le_sum_abs _ _).trans (compactLow_long_gate_bound (b := b) he hM ha W hC hW)
  refine (div_le_div_of_nonneg_right h (by positivity)).trans_eq ?_
  have heq : (qK K:ℝ)^a = (qK K:ℝ)^(a-H)*(qK K:ℝ)^H := by
    rw [←pow_add,Nat.sub_add_cancel ha]
  rw [heq]
  field_simp

set_option maxHeartbeats 4000000 in
theorem compactLow_shift_divisor_bound [CharP K 2] {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : K[X], h ≠ 0 →
      ((monicDivisorsK h).card:ℝ) ≤ C * (qK K:ℝ)^(η*(h.natDegree:ℝ)) := by
  obtain ⟨C,hC,h⟩ := tauK_le_const_mul_rpow (K := K) hη
  refine ⟨C,hC,fun f hf => ?_⟩
  simpa only [compactLow_divisors_normalize hf,natDegree_normalize] using
    h (normalize f) (monic_normalize hf)

set_option maxHeartbeats 4000000 in
theorem compactLow_weighted_gate_exp [CharP K 2] {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {n a H : ℕ} {h D M b : K[X]}, h ≠ 0 → h.natDegree ≤ n →
      IsCoprime h D → IsCoprime M h → H ≤ a → 2*η*n ≤ (H:ℝ) →
      ∀ (W : MonicDegK K a → ℝ) (B : ℝ), 0 ≤ B → (∀ Z, |W Z| ≤ B) →
        |∑ Z : MonicDegK K a, ((if IsCoprime h (D*(M*Z.val+b)) then W Z else 0) -
          compactLowShortGate h H (M*Z.val+b)*W Z)| / (qK K:ℝ)^a ≤
            C*B * (qK K:ℝ)^(-η*(n:ℝ)) := by
  obtain ⟨C,hC,ht⟩ := compactLow_shift_divisor_bound (K := K) hη
  refine ⟨C,hC,?_⟩
  intro n a H h D M b he hdeg hD hM ha hh W B hB hW
  have hq : 0 < (qK K:ℝ) := qK_cast_pos (K := K)
  have hq1 : 1 ≤ (qK K:ℝ) := (by norm_num : (1:ℝ) ≤ 2).trans (qK_cast_ge_two (K := K))
  calc
    _ ≤ B*((monicDivisorsK h).card:ℝ)/(qK K:ℝ)^H :=
      compactLow_weighted_gate_error he hD hM ha W hB hW
    _ ≤ B*(C*(qK K:ℝ)^(η*(h.natDegree:ℝ))) / (qK K:ℝ)^H :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (ht h he) hB) (by positivity)
    _ = C*B * (qK K:ℝ)^(η*(h.natDegree:ℝ)-H) := by
      rw [Real.rpow_sub hq,Real.rpow_natCast]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 ?_) (by positivity)
      have hn' : (h.natDegree:ℝ) ≤ n := by exact_mod_cast hdeg
      linarith [mul_le_mul_of_nonneg_left hn' hη.le]

set_option maxHeartbeats 4000000 in
theorem compactLow_weighted_gate_floor [CharP K 2] :
    ∃ C : ℝ, 0 < C ∧
    ∀ {n a : ℕ} {h D M b : K[X]}, 2000 ≤ n → h ≠ 0 → h.natDegree ≤ n →
      IsCoprime h D → IsCoprime M h → n/1000 ≤ a →
      ∀ (W : MonicDegK K a → ℝ) (B : ℝ), 0 ≤ B → (∀ Z, |W Z| ≤ B) →
        |∑ Z : MonicDegK K a, ((if IsCoprime h (D*(M*Z.val+b)) then W Z else 0) -
          compactLowShortGate h (n/1000) (M*Z.val+b)*W Z)| / (qK K:ℝ)^a ≤
            C*B * (qK K:ℝ)^(-(1/4000:ℝ)*(n:ℝ)) := by
  obtain ⟨C,hC,hE⟩ := compactLow_weighted_gate_exp (K := K)
    (by norm_num : (0:ℝ) < 1/4000)
  refine ⟨C,hC,?_⟩
  intro n a h D M b hn he hdeg hD hM ha W B hB hW
  have hh : (n:ℝ) ≤ 2000*((n/1000:ℕ):ℝ) :=
    by exact_mod_cast (show n ≤ 2000*(n/1000) by omega)
  exact hE he hdeg hD hM ha (by linarith) W B hB hW

set_option maxHeartbeats 4000000 in
theorem compactLow_square_affine_residue [CharP K 2] {R m b : K[X]}
    (hR : R.Monic) (hSq : Squarefree R) (hc : IsCoprime m R) :
    ∃ v : K[X], ∀ X : K[X], R ∣ m*X^2+b ↔ R ∣ X-v := by
  let _ : Fintype (AdjoinRoot R) := Part46l4.residueFintype hR
  have hs : Function.Injective (fun x : AdjoinRoot R => x^2) := by
    intro x y h
    obtain ⟨X,rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨Y,rfl⟩ := AdjoinRoot.mk_surjective y
    dsimp only at h
    have hch : X^2-Y^2 = (X-Y)^2 := by
      rw [CharTwo.sub_eq_add (X^2) (Y^2),CharTwo.sub_eq_add X Y,add_sq,
        show (2:K[X]) = 0 from CharP.cast_eq_zero _ 2,zero_mul,zero_mul,add_zero]
    have hdiv : R ∣ (X-Y)^2 := by
      apply AdjoinRoot.mk_eq_zero.mp
      rw [← hch,map_sub,map_pow,map_pow,h,sub_self]
    rw [← sub_eq_zero,← map_sub]
    exact AdjoinRoot.mk_eq_zero.mpr ((hSq.dvd_pow_iff_dvd (by decide)).mp hdiv)
  let f (x : AdjoinRoot R) := (AdjoinRoot.mk R m)*x^2 + AdjoinRoot.mk R b
  have hu := (Part46l4.unit_mk_iff R m).mpr hc
  have hcan : ((↑(hu.unit⁻¹)):AdjoinRoot R)*AdjoinRoot.mk R m = 1 := by
    calc
      _ = (↑(hu.unit⁻¹):AdjoinRoot R) * (↑hu.unit:AdjoinRoot R) :=
        congrArg ((↑(hu.unit⁻¹):AdjoinRoot R) * ·) hu.unit_spec.symm
      _ = 1 := by rw [← Units.val_mul,inv_mul_cancel,Units.val_one]
  have hf : Function.Injective f := by
    intro x y he
    apply hs
    change AdjoinRoot.mk R m * x^2 + AdjoinRoot.mk R b =
      AdjoinRoot.mk R m * y^2 + AdjoinRoot.mk R b at he
    have hxy := congrArg (fun z : AdjoinRoot R => ((↑(hu.unit⁻¹)):AdjoinRoot R)*z)
      (add_right_cancel he)
    simpa only [← mul_assoc,hcan,one_mul] using hxy
  obtain ⟨r,hr⟩ := Finite.injective_iff_surjective.mp hf 0
  obtain ⟨v,hrv⟩ := AdjoinRoot.mk_surjective r
  refine ⟨v,?_⟩
  intro X
  simp only [← AdjoinRoot.mk_eq_zero,map_add,map_mul,map_pow,map_sub,sub_eq_zero]
  change f (AdjoinRoot.mk R X) = 0 ↔ AdjoinRoot.mk R X = AdjoinRoot.mk R v
  rw [hrv,← hr]
  exact ⟨fun he => hf he,congrArg f⟩

set_option maxHeartbeats 4000000 in
theorem compactLow_short_tag_slice [CharP K 2] {H : ℕ} {h R M π b Z₀ : K[X]}
    (h0 : h ≠ 0) (hR : R ∈ compactLowShortTags h H)
    (hM : IsCoprime M h) (hπ : IsCoprime π h) :
    ∃ v : K[X], ∀ X : K[X], R ∣ M*(Z₀+π*X^2)+b ↔ R ∣ X-v := by
  obtain ⟨hR',_⟩ := mem_filter.mp hR
  obtain ⟨hdiv,hSq⟩ := mem_filter.mp hR'
  obtain ⟨hm,hd⟩ := (mem_monicDivisorsK h0).mp hdiv
  obtain ⟨v,hv⟩ := compactLow_square_affine_residue (b := M*Z₀+b) hm hSq
    ((hM.mul_left hπ).of_isCoprime_of_dvd_right hd)
  exact ⟨v,fun X => by rw [show M*(Z₀+π*X^2)+b = (M*π)*X^2+(M*Z₀+b) by ring,hv]⟩

end
end SuperPolyChar2.Part63

end Part63LowDiagonalGate

-- Adapted for this bundle from SuperPolyChar2.Part63LowDiagonalPhysicalFibres. See entry for licenses and changes.
section Part63LowDiagonalPhysicalFibres
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A Part32a
open scoped Classical BigOperators
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite39x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite39x2 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
private theorem compactLow_aux_axis_det {π : K[X]} (hi : Irreducible π) :
    axisDet π (π+1) ≠ 0 := by
  have hd : IsCoprime π (derivative π) := PerfectField.separable_iff_squarefree.mpr hi.squarefree
  have hs : split1K π ≠ 0 := by
    intro h
    have hz : derivative π = 0 := by
      rw [derivative_eq_split1K_sq,h,zero_pow (by decide : 2 ≠ 0)]
    have hz' : IsCoprime π 0 := hz ▸ hd
    exact hi.not_isUnit (hz'.isUnit_of_dvd (dvd_zero π))
  have he : axisDet π (π+1) = split1K π := by
    have hΔ : axisDet π (π+1) = axisD π (π+1) := (axisD_eq ..).symm
    rw [hΔ,axisD,mul_add,mul_one,split1K_add,← pow_two]
    rw [show split1K (π^2) = 0 by simpa using split1K_frob π 0,zero_add]
  rw [he]
  exact hs

set_option maxHeartbeats 4000000 in
theorem compactLow_axis_fibre_equiv {π : K[X]} {a r m k : ℕ}
    (hp : IsMonicOfDegree π r) (hi : Irreducible π) (hr : 0 < r)
    (hm : r+2*m = a+1) (hk : r+a = 2*k+1) :
    ∃ base : MonicDegK K k → MonicDegK K a,
    ∃ e : MonicDegK K k × degreeLT K m ≃ MonicDegK K a,
    ∀ U w, (e (U,w)).val = (base U).val+π*w.val^2 ∧
      axisD π (e (U,w)).val = U.val := by
  have hlt : (1:K[X]).degree < π.degree := by
    rw [degree_one,degree_eq_natDegree hp.monic.ne_zero,hp.natDegree_eq]
    exact_mod_cast hr
  have ht : IsMonicOfDegree (π+1) r :=
    ⟨(natDegree_add_eq_left_of_degree_lt hlt).trans hp.natDegree_eq,hp.monic.add_of_left hlt⟩
  obtain ⟨z,e,he⟩ := axisD_matched_product hp ht (compactLow_aux_axis_det hi) hr hm
  obtain ⟨row,hrow⟩ := axisD_matched_row_equiv hp hi.squarefree hr hm hk z e
    (fun g u v => (he g u v).1)
  let j : MonicDegK K k × degreeLT K m ≃ MonicDegK K a :=
    ((row.symm.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)).trans e
  refine ⟨fun U => j (U,0),j,?_⟩
  intro U w
  let l := (row.symm U).1
  let v := (row.symm U).2
  change (e (l,v,w)).val = (e (l,v,0)).val+π*w.val^2 ∧
    axisD π (e (l,v,w)).val = U.val
  refine ⟨?_,?_⟩
  · rw [(he l v w).1,(he l v 0).1]
    change (z l).val+((π+1)*v.val^2+π*w.val^2) =
      (z l).val+((π+1)*v.val^2+π*(0:K[X])^2)+π*w.val^2
    ring
  · rw [(he l v w).2.1,← hrow]
    change (row (row.symm U)).val = U.val
    rw [row.apply_symm_apply]

set_option maxHeartbeats 4000000 in
theorem compactLow_axis_expect {π : K[X]} {a r m k : ℕ}
    (hp : IsMonicOfDegree π r) (hi : Irreducible π) (hr : 0 < r)
    (hm : r+2*m = a+1) (hk : r+a = 2*k+1) :
    ∃ base : MonicDegK K k → MonicDegK K a, ∀ f : K[X] → K[X] → ℝ,
    (𝔼 Z : MonicDegK K a, f (axisD π Z.val) Z.val) =
      𝔼 U : MonicDegK K k, 𝔼 w : degreeLT K m, f U.val ((base U).val+π*w.val^2) := by
  obtain ⟨base,e,he⟩ := compactLow_axis_fibre_equiv hp hi hr hm hk
  refine ⟨base,?_⟩
  intro f
  calc
    _ = 𝔼 p : MonicDegK K k × degreeLT K m,
        f p.1.val ((base p.1).val+π*p.2.val^2) := by
      symm
      apply Fintype.expect_equiv e
      rintro ⟨U,w⟩
      rw [(he U w).2,(he U w).1]
    _ = _ := by rw [← univ_product_univ,expect_product]

set_option maxHeartbeats 4000000 in
def compactLowCrossDet (π s₀ Q₀ e s₁ Q₁ f : K[X]) : K[X] :=
  s₁*Q₁*axisD (π*Q₀) e + s₀*Q₀*axisD (π*Q₁) f

set_option maxHeartbeats 4000000 in
def compactLowCrossCount (S : Finset K[X]) (C₀ C₁ : K[X]) : ℝ :=
  ∑ P ∈ S, if P ∣ C₀ ∧ P ∣ C₁ then 1 else 0

set_option maxHeartbeats 4000000 in
theorem compactLow_cross_det_ne {π s₀ Q₀ e s₁ Q₁ f h : K[X]}
    (hir : Irreducible π) (hπ : IsCoprime π ((s₁^2*Q₁)*(s₀^2*Q₀)*h))
    (he : (s₀^2*Q₀)*f = (s₁^2*Q₁)*e+h) :
    compactLowCrossDet π s₀ Q₀ e s₁ Q₁ f ≠ 0 := by
  have hl : s₁^2*Q₁*e + s₀^2*Q₀*f = h := by
    rw [he,← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  exact lowConductor_det_ne hl hir
    (hπ.of_isCoprime_of_dvd_right ⟨s₁^2*s₀^2,by ring⟩)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem compactLow_affine_frequency_le {k : ℕ} {P L b : K[X]}
    (hP : P.Monic) (hc : IsCoprime L P) :
    (𝔼 U : MonicDegK K k, if P ∣ L*U.val+b then (1:ℝ) else 0) ≤
      1/(qK K:ℝ)^(min k P.natDegree) := by
  let u := min k P.natDegree
  have hCount := compactLow_affine_count (a := k) (b := b) hP hc
  rw [expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
    card_univ,card_monicDegK]
  have hq : (0:ℝ) < qK K := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hu : u ≤ k := min_le_left ..
  have h' : (((qK K)^(k-u):ℕ):ℝ)/(qK K:ℝ)^k = 1/(qK K:ℝ)^u := by
    push_cast
    rw [show (qK K:ℝ)^k = (qK K:ℝ)^(k-u)*(qK K:ℝ)^u by
      rw [← pow_add,Nat.sub_add_cancel hu]]
    field_simp
  simp only [Nat.cast_pow]
  change (((univ : Finset (MonicDegK K k)).filter (fun U => P ∣ L*U.val+b)).card:ℝ) /
    (qK K:ℝ)^k ≤ 1/(qK K:ℝ)^u
  rw [← h']
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hCount

set_option maxHeartbeats 4000000 in
theorem compactLow_cross_witness_tail {k ρ : ℕ} {π s₀ Q₀ e s₁ Q₁ f h : K[X]}
    (hρ : 0 < ρ) (hir : Irreducible π)
    (hπ : IsCoprime π ((s₁^2*Q₁)*(s₀^2*Q₀)*h))
    (he : (s₀^2*Q₀)*f = (s₁^2*Q₁)*e+h) :
    let S := compactLowWitnessPool ρ (s₁^2*Q₁) (s₀^2*Q₀)
    let Δ := compactLowCrossDet π s₀ Q₀ e s₁ Q₁ f
    (𝔼 U : MonicDegK K k, compactLowCrossCount S
      (longConductor π s₀ Q₀ e U.val) (longConductor π s₁ Q₁ f U.val)) ≤
      ((Δ.natDegree/ρ:ℕ):ℝ)/(qK K:ℝ)^(min k ρ) := by
  intro S Δ
  have hD : Δ ≠ 0 := compactLow_cross_det_ne hir hπ he
  have hsub : S.filter (· ∣ Δ) ⊆ (monicIrredFinsetK K ρ).filter (· ∣ Δ) := by
    intro P hP
    exact mem_filter.mpr ⟨(mem_lowDiagonalWitnessSet.mp (mem_filter.mp hP).1).1,
      (mem_filter.mp hP).2⟩
  unfold compactLowCrossCount
  rw [expect_sum_comm]
  calc
    _ ≤ ∑ P ∈ S, if P ∣ Δ then 1/(qK K:ℝ)^(min k ρ) else 0 := by
      apply sum_le_sum
      intro P hP
      obtain ⟨hmP,hiP,hdP,huP⟩ := compactLowWitnessPool_spec.mp hP
      by_cases hh : P ∣ Δ
      · rw [ite_eq_left hh,← hdP]
        have hUnit : IsCoprime (s₀*Q₀) P := (hiP.coprime_iff_not_dvd.mpr fun h =>
          huP (h.trans ⟨(s₁^2*Q₁)*s₀,by ring⟩)).symm
        apply le_trans _ (compactLow_affine_frequency_le (b := axisD (π*Q₀) e) hmP hUnit)
        apply expect_le_expect
        intro U _
        change (if P ∣ longConductor π s₀ Q₀ e U.val ∧ P ∣ longConductor π s₁ Q₁ f U.val then (1:ℝ) else 0) ≤
          (if P ∣ longConductor π s₀ Q₀ e U.val then 1 else 0)
        by_cases hc : P ∣ longConductor π s₀ Q₀ e U.val <;>
          by_cases hd : P ∣ longConductor π s₁ Q₁ f U.val <;> simp [hc,hd]
      · rw [ite_eq_right hh]
        refine (expect_eq_zero fun U _ => ?_).le
        exact ite_eq_right (fun hc => hh (lowConductor_shared_dvd hc.1 hc.2))
    _ ≤ _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (card_le_card hsub).trans (Part33a.card_irred_dvd_le hD hρ)

omit [Fintype K] [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem compactLow_lift_offsets_coprime {D M h e f : K[X]}
    (hD : IsCoprime D h) (hM : IsCoprime M h) (he : M*f=D*e+h) :
    IsCoprime M e ∧ IsCoprime D f := by
  obtain ⟨a,b,hh⟩ := hM
  obtain ⟨c,d,hg⟩ := hD
  refine ⟨⟨a+b*f,-b*D,?_⟩,⟨c-d*e,d*M,?_⟩⟩
  · linear_combination hh + b*he
  · linear_combination hg + d*he

set_option maxHeartbeats 4000000 in
theorem compactLow_cross_witness_full {a r k m ρ : ℕ}
    {π s₀ Q₀ e s₁ Q₁ f h : K[X]}
    (hp : IsMonicOfDegree π r) (hir : Irreducible π) (hr : 0 < r)
    (hm : r+2*m=a+1) (hk : r+a=2*k+1) (hρ : 0 < ρ)
    (hπ : IsCoprime π ((s₁^2*Q₁)*(s₀^2*Q₀)*h))
    (he : (s₀^2*Q₀)*f = (s₁^2*Q₁)*e+h) :
    let S := compactLowWitnessPool ρ (s₁^2*Q₁) (s₀^2*Q₀)
    let Δ := compactLowCrossDet π s₀ Q₀ e s₁ Q₁ f
    (𝔼 Z : MonicDegK K a, compactLowCrossCount S
      (longConductor π s₀ Q₀ e (axisD π Z.val))
      (longConductor π s₁ Q₁ f (axisD π Z.val))) ≤
      ((Δ.natDegree/ρ:ℕ):ℝ)/(qK K:ℝ)^(min k ρ) := by
  intro S Δ
  obtain ⟨_,h⟩ := compactLow_axis_expect hp hir hr hm hk
  rw [h (fun U _ => compactLowCrossCount S (longConductor π s₀ Q₀ e U)
      (longConductor π s₁ Q₁ f U))]
  have hne : (univ : Finset (degreeLT K m)).Nonempty := ⟨0,mem_univ _⟩
  simp only [expect_const hne]
  exact compactLow_cross_witness_tail hρ hir hπ he

end
end SuperPolyChar2.Part63

end Part63LowDiagonalPhysicalFibres

-- Adapted for this bundle from SuperPolyChar2.Part63LowDiagonalGatedCubic. See entry for licenses and changes.
section Part63LowDiagonalGatedCubic
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A Part39a Part36b1b
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance localFinite39x3 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i


set_option maxHeartbeats 4000000 in
def compactLowCubicRate (K : Type*) [Field K] [Fintype K] (ρ H : ℕ) : ℝ :=
  (2 / Real.sqrt ((qK K:ℝ)^ρ) + 511 * ((qK K:ℝ)^H)⁻¹)^((512:ℝ)⁻¹)

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem compactLow_gate_residue [CharP K 2] {R Rf : K[X]}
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

set_option maxHeartbeats 4000000 in
private theorem compactLow_box_const_mask_average {Rf : K[X]} {m N : ℕ}
    (hRf : Rf.Monic) (hm : Rf.natDegree ≤ m) (hN : 0 < N) (f : K[X] → ℝ)
    (A : K[X] → Prop) [DecidablePred A] {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ (w : degreeLT K Rf.natDegree) (x : degreeLT K (m-Rf.natDegree)),
      A (w.val+Rf*x.val) ↔ A w.val)
    (hf : ∀ w : degreeLT K Rf.natDegree,
      |wAvg (fun x : degreeLT K (m-Rf.natDegree) => f (w.val+Rf*x.val))|^N ≤ B) :
    |wAvg (fun W : degreeLT K m => if A W.val then f W.val else 0)| ≤ B^((N:ℝ)⁻¹) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h := Part41f.abs_box_mean_le_of_residue hRf hm (fun W => if A W then f W else 0)
    (B^((N:ℝ)⁻¹)) (fun w => by
      simp only [hA]
      by_cases hw : A w.val
      · simp only [hw,ite_true]
        have hR := (Real.le_rpow_inv_iff_of_pos (abs_nonneg _) hB
          hN').mpr (by simpa only [Real.rpow_natCast] using hf w)
        simpa only [wAvg,card_degreeLTK,Nat.cast_pow] using hR
      · simp only [hw,ite_false,sum_const_zero,zero_div,abs_zero]
        positivity)
  simpa only [wAvg,card_degreeLTK,Nat.cast_pow] using h

set_option maxHeartbeats 4000000 in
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
theorem compactLow_good_shortgate_full [CharP K 2] {a r k m H : ℕ} {π Z h : K[X]}
    (hp : IsMonicOfDegree π r) (hπ : Irreducible π)
    (hZ : IsMonicOfDegree Z a) (ha : r+2*m=a+1) (hk : r+a=2*k+1)
    (hk₀ : 1 ≤ k) (hH : 1 ≤ H) (hh : h ≠ 0)
    (s Q e P : Fin 2 → K[X]) (ρ : Fin 2 → ℕ)
    (hs : ∀ i, (s i).Monic) (hQm : ∀ i, (Q i).Monic)
    (hQsq : ∀ i, Squarefree (Q i))
    (hπQ : ∀ i, ¬ π ∣ Q i)
    (hπA : ∀ i, ¬ π ∣ compactLowActualRow (s i) (Q i) (e i) Z)
    (heC : ∀ i, IsCoprime ((s i)^2*Q i) (e i))
    (he : ∀ i, (e i).degree < ((2*(s i).natDegree+(Q i).natDegree+a:ℕ):WithBot ℕ))
    (hPw : ∀ i, P i ∈ compactLowWitnessPool (ρ i) ((s 1)^2*Q 1) ((s 0)^2*Q 0))
    (hρ : Function.Injective ρ)
    (hGood :
      let C := fun i => compactLowOdd π (s i) (Q i) (e i) Z
      (∀ i, P i ∣ C i ∧ ¬(P i)^2 ∣ C i) ∧ ¬ P 0 ∣ C 1 ∧
        (∀ i, (sqfullPartK (C i)).natDegree ≤ H))
    (hGap : ∀ i, 2*(s i).natDegree+(Q i).natDegree+r+6*H+2 ≤ ρ i)
    (hRoom : 2*ρ 0+5*H+2 ≤ m) (hOther : ρ 1+6*H+2 ≤ m) :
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
  unfold compactLowCubicRate
  refine compactLow_box_const_mask_average (m := m) (N := 512) hRf (by omega) (by decide)
    g (fun W => R ∣ F W)
    (B := 2/Real.sqrt ((qK K:ℝ)^(ρ 0))+511*((qK K:ℝ)^H)⁻¹) (by positivity) ?_ ?_
  · intro w x
    exact compactLow_gate_residue (dvd_lcm_right (Part41e.freezeMod C) R) π Z
      (s 0) (Q 0) (e 0) w.val x.val
  · exact compactLow_good_fibre_cubic hp hπ hZ ha hk hk₀ hH s Q e P ρ hs hQm hQsq
      hπQ hπA heC he hPw hρ hRm hRh hGood hGap hRoom hOther

end
end SuperPolyChar2.Part63

end Part63LowDiagonalGatedCubic

-- Adapted for this bundle from SuperPolyChar2.Part63LowDiagonalRateProof. See entry for licenses and changes.
section Part63LowDiagonalRateProof
namespace SuperPolyChar2.Part63
open Part36b1b Polynomial Finset Filter GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology BigOperators
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem compactLow_eventually_poly_exp {q c C : ℝ} (hq : 1 < q)
    (hc : 0 < c) (hC : 0 ≤ C) (B d : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      C*((n:ℝ)+1)^d*q^(-c*(n:ℝ))*(n:ℝ)^B ≤ 1/4 := by
  let a := c*Real.log q
  have ha : 0 < a := mul_pos hc (Real.log_pos hq)
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d+B:ℕ):ℝ) a ha).comp
    tendsto_natCast_atTop_atTop
  have ht' := ht.const_mul (C*2^d)
  rw [mul_zero] at ht'
  filter_upwards [ht'.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),
    eventually_ge_atTop (1:ℕ)] with n hn hn₁
  have hNr : 1 ≤ (n:ℝ) := by exact_mod_cast hn₁
  have he : q^(-c*(n:ℝ)) = Real.exp (-a*(n:ℝ)) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hq)]
    unfold a
    congr 1
    ring
  change (C*2^d) * ((n:ℝ)^((d+B:ℕ):ℝ)*Real.exp (-a*(n:ℝ))) < 1/4 at hn
  rw [Real.rpow_natCast,pow_add] at hn
  rw [he]
  refine le_of_lt (lt_of_le_of_lt ?_ hn)
  calc
    _ ≤ C*(2*(n:ℝ))^d*Real.exp (-a*(n:ℝ))*(n:ℝ)^B := by
      gcongr
      linarith
    _ = _ := by rw [mul_pow]; ring

set_option maxHeartbeats 4000000 in
private theorem compactLow_pow_div_floor {q : ℝ} (hq : 1 < q)
    {n d : ℕ} (_hd : 0 < d) (hn : 2*d ≤ n) :
    1/q^(n/d) ≤ q^(-(1/(2*(d:ℝ)))*(n:ℝ)) := by
  have hn' : n ≤ 2*d*(n/d) := by
    have ht := Nat.mod_lt n _hd
    have he := Nat.mod_add_div n d
    have hprod : d ≤ d*(n/d) := Nat.le_mul_of_pos_right d (Nat.div_pos (by omega) _hd)
    rw [Nat.mul_assoc]
    omega
  rw [one_div, ←Real.rpow_natCast, ←Real.rpow_neg (zero_lt_one.trans hq).le]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  have hD : 0 < 2*(d:ℝ) := by positivity
  have hN : (n:ℝ) ≤ (2*(d:ℝ))*((n/d:ℕ):ℝ) := by exact_mod_cast hn'
  have hle : (n:ℝ)/(2*(d:ℝ)) ≤ ((n/d:ℕ):ℝ) := by
    apply (div_le_iff₀ hD).2
    linarith only [hN,show ((n/d:ℕ):ℝ)*(2*(d:ℝ))=(2*(d:ℝ))*((n/d:ℕ):ℝ) by ring]
  linarith only [hle,show (n:ℝ)/(2*(d:ℝ))=(1/(2*(d:ℝ)))*(n:ℝ) by ring]

set_option maxHeartbeats 4000000 in
private theorem compactLow_cubic_exp {n : ℕ} (hn : 2000 ≤ n) :
    compactLowCubicRate K (n/10) (n/1000) ≤
      (513:ℝ)^((512:ℝ)⁻¹)*(qK K:ℝ)^(-(1/1024000:ℝ)*(n:ℝ)) := by
  let q : ℝ := qK K
  have hq : 1 < q := (by norm_num : (1:ℝ)<2).trans_le (qK_cast_ge_two (K:=K))
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hh : 2*(n/1000) ≤ n/10 := by omega
  have hs : q^(n/1000) ≤ Real.sqrt (q^(n/10)) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    rw [←pow_mul,Nat.mul_comm]
    exact pow_le_pow_right₀ hq.le hh
  have hb : 2/Real.sqrt (q^(n/10)) + 511*(q^(n/1000))⁻¹ ≤ 513 * (1/q^(n/1000)) := by
    refine (add_le_add (div_le_div_of_nonneg_left (by norm_num) (pow_pos hq0 _) hs) le_rfl).trans_eq ?_
    ring
  have hh' := compactLow_pow_div_floor hq (d:=1000) (by decide) (by omega : 2*1000 ≤ n)
  unfold compactLowCubicRate
  change (2/Real.sqrt (q^(n/10)) + 511*(q^(n/1000))⁻¹)^((512:ℝ)⁻¹) ≤ _
  have hB := hb.trans (mul_le_mul_of_nonneg_left hh' (by norm_num))
  refine (Real.rpow_le_rpow (by positivity) hB (by positivity : 0 ≤ (512:ℝ)⁻¹)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_mul hq0.le]
  congr 2
  push_cast
  ring

set_option maxHeartbeats 4000000 in
theorem compactLow_short_rate_exp :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {h : K[X]}, 20000 ≤ n → h ≠ 0 → h.natDegree ≤ n →
      ((monicDivisorsK h).card:ℝ)*(64*((n:ℝ)+1)^4)*
        (compactLowCubicRate K (n/10) (n/1000)+
          ((n+1:ℕ):ℝ)/(qK K:ℝ)^(n/5000)+((n+1:ℕ):ℝ)/(qK K:ℝ)^(n/5000)+
          1/(qK K:ℝ)^(n/10)) ≤
        C*((n:ℝ)+1)^5*(qK K:ℝ)^(-(1/2048000:ℝ)*(n:ℝ)) := by
  obtain ⟨C,hC,hτ⟩ := compactLow_shift_divisor_bound (K:=K) (by norm_num : (0:ℝ) < 1/2048000)
  let R := (513:ℝ)^((512:ℝ)⁻¹)
  refine ⟨64*C*(R+3),by positivity,?_⟩
  intro n h hn hh hd
  let q : ℝ := qK K
  let N : ℝ := (n:ℝ)+1
  let e : ℝ := -(1/1024000:ℝ)*(n:ℝ)
  have hq : 1< q := (by norm_num : (1:ℝ)<2).trans_le (qK_cast_ge_two (K:=K))
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hN : 1 ≤ N := by unfold N; linarith [show (0:ℝ)≤ n by positivity]
  have hT : (monicDivisorsK h).card ≤ C*q^((1/2048000:ℝ)*(n:ℝ)) := by
    refine (hτ h hh).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    exact Real.rpow_le_rpow_of_exponent_le hq.le
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by norm_num))
  have h5000 : 1/q^(n/5000) ≤ q^e :=
    (compactLow_pow_div_floor hq (d:=5000) (by decide) (by omega : 2*5000 ≤ n)).trans
      (Real.rpow_le_rpow_of_exponent_le hq.le (by unfold e; norm_num; linarith [show (0:ℝ)≤ n by positivity]))
  have h10 : 1/q^(n/10) ≤ q^e :=
    (compactLow_pow_div_floor hq (d:=10) (by decide) (by omega : 2*10 ≤ n)).trans
      (Real.rpow_le_rpow_of_exponent_le hq.le (by unfold e; norm_num; linarith [show (0:ℝ)≤ n by positivity]))
  have hRT := compactLow_cubic_exp (K:=K) (by omega : 2000 ≤ n)
  have hR0 : 0 ≤ R := by positivity
  change (monicDivisorsK h).card*(64*N^4)*
      (compactLowCubicRate K (n/10) (n/1000)+
        ((n+1:ℕ):ℝ)/q^(n/5000)+((n+1:ℕ):ℝ)/q^(n/5000)+1/q^(n/10)) ≤ _
  push_cast
  change (monicDivisorsK h).card*(64*N^4)*
      (compactLowCubicRate K (n/10) (n/1000)+N/q^(n/5000)+N/q^(n/5000)+1/q^(n/10)) ≤ _
  have hBound : compactLowCubicRate K (n/10) (n/1000)+
      N/q^(n/5000)+N/q^(n/5000)+1/q^(n/10) ≤ (R+3)*N*q^e := by
    have hNR : R ≤ R*N := by nlinarith only [mul_nonneg hR0 (sub_nonneg.mpr hN)]
    have hE₁ : N/q^(n/5000) ≤ N*q^e := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left h5000 (zero_le_one.trans hN)
    have hE₂ : q^e ≤ N*q^e := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hq0.le _)
    have hE₀ := (show compactLowCubicRate K (n/10) (n/1000) ≤ R*q^e from hRT).trans
      (mul_le_mul_of_nonneg_right hNR (Real.rpow_nonneg hq0.le _))
    exact (add_le_add (add_le_add (add_le_add hE₀ hE₁) hE₁) (h10.trans hE₂)).trans_eq (by ring)
  have hRnn : 0 ≤ compactLowCubicRate K (n/10) (n/1000) := by
    unfold compactLowCubicRate
    positivity
  calc
    _ ≤ (C*q^((1/2048000:ℝ)*(n:ℝ)))*(64*N^4)*((R+3)*N*q^e) := by gcongr
    _ = _ := by
      have he : q^((1/2048000:ℝ)*(n:ℝ))*q^e = q^(-(1/2048000:ℝ)*(n:ℝ)) := by
        rw [←Real.rpow_add hq0]
        congr 1
        unfold e
        ring
      change _ = 64*C*(R+3)*N^5*q^(-(1/2048000:ℝ)*(n:ℝ))
      rw [←he]
      ring

end
end SuperPolyChar2.Part63

end Part63LowDiagonalRateProof

-- Adapted for this bundle from SuperPolyChar2.Part48a2VaughanWeights. See entry for licenses and changes.
section Part48a2VaughanWeights
namespace SuperPolyChar2.Part48a

open Finset Polynomial GoldbachF2tExp2CorrAux.Part27a1 Part36b1b Part36b2b Part46f Part46h1
open Part47c Part47j
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] {m : K[X]}
noncomputable local instance localFinite39x4 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance localFinite39x5 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i


set_option maxHeartbeats 4000000 in
noncomputable def divisorCut (f : K[X]→ℤ) (v : ℕ) (b : K[X]) : ℤ :=
  ∑ a ∈ (monicDegLeFinsetK K v).filter (· ∣ b), f a

set_option maxHeartbeats 4000000 in
theorem divisor_cut_coefficient (χ : PolynomialCharacter m) (f : K[X]→ℤ) (v B : ℕ) :
    PowerSeries.coeff B (SuperPolyChar2.Part47j.LSeries χ * cut v (weightedSeries χ f)) =
      weightedCoeff χ (divisorCut f v) B := by
  classical
  rw [mul_comm,PowerSeries.coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let val (a b : K[X]) := if a ∣ b then χ.value b*(f a:ℂ) else 0
  let W (a : K[X]) := ∑ b ∈ monics K B, val a b
  let S := monicDegLeFinsetK K (min B v)
  have hdeg {a} (ha : a∈ S) : a.natDegree ∈ range (B+1) :=
    mem_range.mpr (by have := (mem_monicDegLeFinsetK.mp ha).2; omega)
  have layer {a : K[X]} (ha : a.Monic) (da : a.natDegree ≤ B) :
      χ.value a*(f a:ℂ)*χ.monicSum (B-a.natDegree) = W a := by
    change _ = ∑ b ∈ monics K B, if a ∣ b then χ.value b*(f a:ℂ) else 0
    rw [←Finset.sum_filter]
    have H : χ.monicSum (B-a.natDegree) = ∑ c ∈ monics K (B-a.natDegree), χ.value c := by
      rw [monics,Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      rfl
    rw [H,Finset.mul_sum]
    refine sum_bij (fun c _ => a*c) ?_ ?_ ?_ ?_
    · intro c hc
      obtain ⟨hm,hd⟩ := mem_monic_layer.mp hc
      exact mem_filter.mpr ⟨mem_monic_layer.mpr ⟨ha.mul hm,by rw [ha.natDegree_mul hm,hd];omega⟩,
        dvd_mul_right ..⟩
    · intro c _ c' _ e; exact mul_left_cancel₀ ha.ne_zero e
    · rintro b hb
      obtain ⟨hh,c,rfl⟩ := mem_filter.mp hb
      obtain ⟨hm,hd⟩ := mem_monic_layer.mp hh
      have hc := ha.of_mul_monic_left hm
      rw [ha.natDegree_mul hc] at hd
      exact ⟨c,mem_monic_layer.mpr ⟨hc,by omega⟩,rfl⟩
    · intro c _
      rw [map_mul]; ring
  calc
    _ = ∑ j ∈ range (B+1), ∑ a ∈ S.filter (fun p => p.natDegree=j), W a := by
      apply sum_congr rfl
      intro j hj
      have hjB := mem_range.mp hj
      rw [coeff_cut]
      by_cases hcut : j≤ v
      · have H : S.filter (fun p => p.natDegree=j) = monics K j := by
          ext x; simp [S,mem_monicDegLeFinsetK,mem_monic_layer]; omega
        rw [ite_eq_left hcut,coeff_weightedSeries,H,weightedCoeff,Finset.sum_mul]
        apply sum_congr rfl
        intro a ha
        obtain ⟨hm,hd⟩ := mem_monic_layer.mp ha
        simpa only [SuperPolyChar2.Part47j.LSeries,PowerSeries.coeff_mk,hd] using layer hm (by omega)
      · have H : S.filter (fun p => p.natDegree=j) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro a ha
          have := (mem_monicDegLeFinsetK.mp ha).2
          omega
        simp [hcut,H]
    _ = ∑ a ∈ S, W a := sum_fiberwise_of_maps_to (fun _ ha => hdeg ha) W
    _ = _ := by
      dsimp only [W,val]
      rw [Finset.sum_comm,weightedCoeff]
      apply sum_congr rfl
      intro b hb
      obtain ⟨hm,hd⟩ := mem_monic_layer.mp hb
      unfold divisorCut
      rw [Int.cast_sum,Finset.mul_sum,←sum_filter]
      congr 1
      ext a
      simp only [S,mem_filter,mem_monicDegLeFinsetK]
      constructor
      · rintro ⟨⟨ham,ha⟩,hab⟩; exact ⟨⟨ham,ha.trans (min_le_right ..)⟩,hab⟩
      · rintro ⟨⟨ham,ha⟩,hab⟩
        exact ⟨⟨ham,le_min ((natDegree_le_of_dvd hab hm.ne_zero).trans_eq hd) ha⟩,hab⟩

set_option maxHeartbeats 4000000 in
noncomputable def squareIndicator (F : K[X]) : ℤ :=
  if ∃ G : K[X], G.Monic ∧ G^2=F then 1 else 0

set_option maxHeartbeats 4000000 in
theorem square_layer [CharP K 2] (χ : PolynomialCharacter m) (B : ℕ) :
    PowerSeries.coeff B (squareSeries χ) = weightedCoeff χ squareIndicator B := by
  classical
  rw [squareSeries,PowerSeries.coeff_expand,weightedCoeff]
  by_cases hb : 2∣B
  · obtain ⟨j,rfl⟩ := hb
    let S := (monics K (2*j)).filter (fun F => ∃ G:K[X], G.Monic ∧ G^2=F)
    have him : S = (monics K j).image (fun G => G^2) := by
      ext F
      constructor
      · intro h
        obtain ⟨hF,G,gm,rfl⟩ := mem_filter.mp h
        have deg := (mem_monic_layer.mp hF).2
        rw [gm.natDegree_pow] at deg
        exact mem_image.mpr ⟨G,mem_monic_layer.mpr ⟨gm,by omega⟩,rfl⟩
      · rintro he; obtain ⟨G,hG,rfl⟩ := mem_image.mp he
        obtain ⟨gm,gd⟩ := mem_monic_layer.mp hG
        exact mem_filter.mpr ⟨mem_monic_layer.mpr ⟨gm.pow _,by rw [gm.natDegree_pow,gd]⟩,G,gm,rfl⟩
    have hinj : Function.Injective (fun G:K[X] => G^2) := frobenius_inj K[X] 2
    simp only [dvd_mul_right,ite_true,Nat.mul_div_cancel_left _ (by decide : 0<2),
      SuperPolyChar2.Part47j.LSeries,PowerSeries.coeff_mk]
    have he : (Part46l.sqChar χ).monicSum j =
        ∑ G ∈ monics K j, χ.value (G^2) := by
      rw [monics,sum_image (fun _ _ _ _ h => Subtype.ext h)]
      simp only [map_pow]
      rfl
    have imval : (∑ F ∈ S,χ.value F) = ∑ G ∈ monics K j, χ.value (G^2) := by
      rw [him,Finset.sum_image hinj.injOn]
    rw [he,←imval]
    simp only [S,sum_filter,squareIndicator,apply_ite,Int.cast_one,Int.cast_zero,mul_one,mul_zero]
  · rw [ite_eq_right hb]
    symm
    apply sum_eq_zero
    intro F hF
    have no : ¬∃ G:K[X], G.Monic ∧ G^2=F := by
      rintro ⟨G,gm,rfl⟩
      apply hb
      exact ⟨G.natDegree,((gm.natDegree_pow (n:=2)).symm.trans (mem_monic_layer.mp hF).2).symm⟩
    simp [squareIndicator,no]

set_option maxHeartbeats 4000000 in
theorem long_weights (χ : PolynomialCharacter m) (B v : ℕ) (hB : 0< B) :
    PowerSeries.coeff B (1-SuperPolyChar2.Part47j.LSeries χ*cut v (weightedSeries χ muK)) =
      weightedCoeff χ (fun b => -(divisorCut muK v b)) B := by
  rw [map_sub,PowerSeries.coeff_one,ite_eq_right (by omega),zero_sub,divisor_cut_coefficient]
  simp [weightedCoeff,Finset.sum_neg_distrib]

set_option maxHeartbeats 4000000 in
theorem lambda_long_weights [CharP K 2] (χ : PolynomialCharacter m) (B v : ℕ) :
    PowerSeries.coeff B (squareSeries χ-SuperPolyChar2.Part47j.LSeries χ*cut v (weightedSeries χ lambdaK)) =
      weightedCoeff χ (fun b => squareIndicator b - divisorCut lambdaK v b) B := by
  rw [map_sub,square_layer,divisor_cut_coefficient]
  simp only [weightedCoeff, Int.cast_sub,mul_sub,Finset.sum_sub_distrib]

set_option maxHeartbeats 4000000 in
theorem divisorCut_bound {b : K[X]} (hb : b ≠ 0) (f : K[X]→ℤ)
    (hf : ∀ a, |f a| ≤ 1) (v : ℕ) :
    |divisorCut f v b| ≤ ((monicDivisorsK b).card : ℤ) := by
  unfold divisorCut
  apply (abs_sum_le_sum_abs ..).trans
  refine (sum_le_sum (fun a _ => hf a)).trans ?_
  simp only [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast Finset.card_le_card (show (monicDegLeFinsetK K v).filter (·∣b) ⊆ monicDivisorsK b from
    fun a ha => (mem_monicDivisorsK hb).mpr ⟨(mem_monicDegLeFinsetK.mp (mem_filter.mp ha).1).1,
      (mem_filter.mp ha).2⟩)

end SuperPolyChar2.Part48a

end Part48a2VaughanWeights

-- Adapted for this bundle from SuperPolyChar2.Part52PrimeVaughan. See entry for licenses and changes.
section Part52PrimeVaughan
namespace SuperPolyChar2.Part52PrimeVaughan

open Polynomial PowerSeries Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part46f Part46h1 Part47c Part47j Part48a
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] {m : K[X]}

set_option maxHeartbeats 4000000 in
noncomputable def traceSeries (χ : PolynomialCharacter m) : PowerSeries ℂ :=
  PowerSeries.mk χ.eulerTrace

set_option maxHeartbeats 4000000 in
noncomputable def degreeSeries (χ : PolynomialCharacter m) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => (n:ℂ)*χ.monicSum n)

set_option maxHeartbeats 4000000 in
private theorem translate_sum (n : ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ Icc 1 n, f j) = ∑ j ∈ range n, f (j+1) := by
  refine sum_bij' (fun j _ => j-1) (fun j _ => j+1) ?_ ?_ ?_ ?_ ?_
  · intro j hj; obtain ⟨_,_⟩ := mem_Icc.mp hj; exact mem_range.mpr (by omega)
  · intro j hj; rw [mem_range] at hj; exact mem_Icc.mpr (by omega)
  · intro j hj; obtain ⟨_,_⟩ := mem_Icc.mp hj; omega
  · intro j _; omega
  · intro j hj; obtain ⟨_,_⟩ := mem_Icc.mp hj; congr 1; omega

set_option maxHeartbeats 4000000 in
theorem trace_mul_L (χ : PolynomialCharacter m) :
    traceSeries χ * SuperPolyChar2.Part47j.LSeries χ = degreeSeries χ := by
  ext n
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [traceSeries, SuperPolyChar2.Part47j.LSeries, degreeSeries, PowerSeries.coeff_mk]
  rw [sum_range_succ']
  have zero : χ.eulerTrace 0 = 0 := by simp [PolynomialCharacter.eulerTrace]
  rw [zero,zero_mul,add_zero,Part47i.monicSum_recurrence,translate_sum]

set_option maxHeartbeats 4000000 in
theorem vaughan_trace (χ : PolynomialCharacter m) (u v : ℕ) :
    let E := traceSeries χ
    let M := weightedSeries χ muK
    let L := SuperPolyChar2.Part47j.LSeries χ
    E = cut u E + cut v M * degreeSeries χ - L*cut v M*cut u E +
      ((M-cut v M)*L)*(E-cut u E) := by
  intro E M L
  have h : M*L=1 := mobius_series_mul_L χ
  have he : E*L=degreeSeries χ := trace_mul_L χ
  have h' : (M-cut v M)*L = 1-L*cut v M := by
    rw [sub_mul,h,mul_comm (cut v M) L]
  rw [←he,h']
  ring

set_option maxHeartbeats 4000000 in
theorem high_trace_coefficient (χ : PolynomialCharacter m) (hm : m.Monic)
    (hχ : ¬χ.IsPrincipal) {u v n : ℕ} (hu : u< n) (budget : m.natDegree+u+v≤ n) :
    χ.eulerTrace n = PowerSeries.coeff n
      (((weightedSeries χ muK-cut v (weightedSeries χ muK))*SuperPolyChar2.Part47j.LSeries χ)*
        (traceSeries χ-cut u (traceSeries χ))) := by
  have T : PowerSeries.coeff n (cut v (weightedSeries χ muK) * degreeSeries χ) = 0 := by
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_eq_zero
    intro i hi
    rw [coeff_cut]
    split_ifs with hiv
    · have hi' := mem_range.mp hi
      rw [degreeSeries, PowerSeries.coeff_mk,
        Part46l.monic_sum_zero hm χ hχ (by omega),mul_zero,mul_zero]
    · rw [zero_mul]
  have V : PowerSeries.coeff n (SuperPolyChar2.Part47j.LSeries χ * cut v (weightedSeries χ muK) *
      cut u (traceSeries χ)) = 0 :=
    nonprincipal_typeI_zero χ hm hχ (by omega : m.natDegree+v+u≤ n) _ _
  have Z := congrArg (PowerSeries.coeff n) (vaughan_trace χ u v)
  simp only [map_add,map_sub] at Z
  rw [T,V,add_zero,sub_zero,coeff_cut,ite_eq_right hu.not_ge,zero_add] at Z
  simpa only [traceSeries, PowerSeries.coeff_mk] using Z

set_option maxHeartbeats 4000000 in
theorem low_coeff_tail_mul (M L : PowerSeries ℂ) {v n : ℕ} (h : n≤ v) :
    PowerSeries.coeff n ((M-cut v M)*L) = 0 := by
  rw [PowerSeries.coeff_mul]
  apply sum_eq_zero
  intro p hp
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  simp only [map_sub, coeff_cut, ite_true, sub_self, zero_mul,
    show p.1≤ v by omega]

set_option maxHeartbeats 4000000 in
theorem high_trace_long_layers (χ : PolynomialCharacter m) (hm : m.Monic)
    (hχ : ¬χ.IsPrincipal) {u v n : ℕ} (hu : u< n) (budget : m.natDegree+u+v≤ n) :
    χ.eulerTrace n =
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).filter (fun p => v< p.1 ∧ u< p.2),
        PowerSeries.coeff p.1 ((weightedSeries χ muK-cut v (weightedSeries χ muK))*SuperPolyChar2.Part47j.LSeries χ) *
          χ.eulerTrace p.2 := by
  classical
  rw [high_trace_coefficient χ hm hχ hu budget, PowerSeries.coeff_mul, sum_filter]
  apply sum_congr rfl
  intro p _
  rw [map_sub, coeff_cut]
  by_cases hv : p.1≤ v
  · rw [low_coeff_tail_mul _ _ hv]
    simp [not_lt.mpr hv]
  · by_cases hu' : p.2≤ u
    · simp [hu', not_lt.mpr hu']
    · simp [hu', Nat.lt_of_not_ge hv, Nat.lt_of_not_ge hu', traceSeries]

set_option maxHeartbeats 4000000 in
theorem prime_left_long_weight (χ : PolynomialCharacter m) (v B : ℕ) (hB : 0< B) :
    PowerSeries.coeff B ((weightedSeries χ muK-cut v (weightedSeries χ muK))*SuperPolyChar2.Part47j.LSeries χ) =
      weightedCoeff χ (fun F => -(divisorCut muK v F)) B := by
  rw [sub_mul,mobius_series_mul_L,mul_comm (cut v (weightedSeries χ muK))]
  exact long_weights χ B v hB

set_option maxHeartbeats 4000000 in
noncomputable def primePowerWeight (n : ℕ) (F : K[X]) : ℤ :=
  ∑ d ∈ n.divisors, ∑ P ∈ monicIrredFinsetK K d, if P^(n/d) ∣ F then (d:ℤ) else 0

set_option maxHeartbeats 4000000 in
theorem primePowerWeight_bounds {n : ℕ} (hn : 0< n) {F : K[X]}
    (hm : F.Monic) (hd : F.natDegree=n) :
    0 ≤ primePowerWeight n F ∧ primePowerWeight n F ≤ (n:ℤ) := by
  let term (j : ℕ) : ℕ :=
    ∑ d ∈ j.divisors, ∑ P ∈ monicIrredFinsetK K d, if P^(j/d) ∣ F then d else 0
  have eq : primePowerWeight n F = (term n:ℤ) := by
    simp only [primePowerWeight, term, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  have total := Part47i.prime_power_degree hm
  rw [hd] at total
  have max : term n ≤ n :=
    (single_le_sum (f:=term) (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨hn,le_rfl⟩)).trans_eq total
  exact ⟨by rw [eq]; positivity, by rw [eq]; exact_mod_cast max⟩

set_option maxHeartbeats 4000000 in
theorem primePowerWeight_trace (χ : PolynomialCharacter m) (n : ℕ) :
    weightedCoeff χ (primePowerWeight n) n = χ.eulerTrace n := by
  classical
  simp only [weightedCoeff, primePowerWeight, PolynomialCharacter.eulerTrace, Int.cast_sum, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [sum_comm]
  apply sum_congr rfl
  intro P hP
  obtain ⟨pm,_,pd⟩ := mem_monicIrredFinsetK_iff.mp hP
  have deg : (P^(n/d)).natDegree=n := by
    rw [pm.natDegree_pow,pd,Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
  have mem : P^(n/d) ∈ monics K n := mem_monic_layer.mpr ⟨pm.pow _,deg⟩
  have iff_f (F) (hF : F∈ monics K n) : P^(n/d) ∣ F ↔ F=P^(n/d) := by
    obtain ⟨Fm,Fd⟩ := mem_monic_layer.mp hF
    exact ⟨fun h => eq_of_monic_of_dvd_of_natDegree_le (pm.pow _) Fm h ((Fd.trans deg.symm).le),
      fun h => h ▸ dvd_refl _⟩
  calc
    _ = ∑ F ∈ monics K n, if F=P^(n/d) then χ.value F*(d:ℂ) else 0 := by
      apply sum_congr rfl
      intro F hF
      simp only [iff_f F hF, Int.cast_ite, Int.cast_natCast, Int.cast_zero, mul_ite, mul_zero]
    _ = _ := by simp [mem, map_pow, mul_comm]

end SuperPolyChar2.Part52PrimeVaughan

end Part52PrimeVaughan

-- Adapted for this bundle from SuperPolyChar2.Part53AdditiveVaughanArithmetic. See entry for licenses and changes.
section Part53AdditiveVaughanArithmetic
namespace SuperPolyChar2.Part53AdditiveVaughanArithmetic

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open GoldbachF2tExp2CorrAux.Part27b2C Part36b1b Part46f Part46h1 Part47j Part52PrimeVaughan
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
def convolution (a b : K[X] → ℤ) (F : K[X]) : ℤ :=
  ∑ D ∈ monicDivisorsK F, a D * b (F /ₘ D)

set_option maxHeartbeats 4000000 in
private theorem quotient_data {F D : K[X]} (hF : F.Monic) (hD : D∈ monicDivisorsK F) :
    D.Monic ∧ (F /ₘ D).Monic ∧ F=D*(F /ₘ D) := by
  obtain ⟨dm,E,eq⟩ := (mem_monicDivisorsK hF.ne_zero).mp hD
  obtain em := Monic.of_mul_monic_left dm (eq ▸ hF)
  refine ⟨dm, ?_, ?_⟩
  · rw [eq, mul_divByMonic_cancel_left _ dm]
    exact em
  · rw [eq, mul_divByMonic_cancel_left _ dm]

set_option maxHeartbeats 4000000 in
private theorem mem_divisors {F D : K[X]} (hF : F.Monic) (hD : D.Monic) (dvd : D∣F) :
    D ∈ monicDivisorsK F :=
  (mem_monicDivisorsK hF.ne_zero).mpr ⟨hD,dvd⟩

set_option maxHeartbeats 4000000 in
theorem convolution_comm (a b : K[X] → ℤ) {F : K[X]} (hF : F.Monic) :
    convolution a b F = convolution b a F := by
  unfold convolution
  refine sum_bij' (fun D _ => F /ₘ D) (fun E _ => F /ₘ E) ?_ ?_ ?_ ?_ ?_
  · intro D hD
    obtain ⟨_,dq,eq⟩ := quotient_data hF hD
    exact mem_divisors hF dq ⟨D,by rw [mul_comm]; exact eq⟩
  · intro E hE
    obtain ⟨_,eqm,eq⟩ := quotient_data hF hE
    exact mem_divisors hF eqm ⟨E,by rw [mul_comm]; exact eq⟩
  · intro D hD
    obtain ⟨_,dq,eq⟩ := quotient_data hF hD
    conv_lhs => enter [1]; rw [eq, mul_comm]
    rw [mul_divByMonic_cancel_left _ dq]
  · intro E hE
    obtain ⟨_,eqm,eq⟩ := quotient_data hF hE
    conv_lhs => enter [1]; rw [eq, mul_comm]
    rw [mul_divByMonic_cancel_left _ eqm]
  · intro D hD
    obtain ⟨_,dq,eq⟩ := quotient_data hF hD
    have qq : F /ₘ (F /ₘ D)=D := by
      conv_lhs => enter [1]; rw [eq, mul_comm]
      rw [mul_divByMonic_cancel_left _ dq]
    rw [qq,mul_comm]

set_option maxHeartbeats 4000000 in
theorem convolution_assoc (a b c : K[X] → ℤ) {F : K[X]} (hF : F.Monic) :
    convolution (convolution a b) c F = convolution a (convolution b c) F := by
  unfold convolution
  simp only [sum_mul,mul_sum,sum_sigma']
  let S := (monicDivisorsK F).sigma (fun D => monicDivisorsK D)
  let T := (monicDivisorsK F).sigma (fun E => monicDivisorsK (F /ₘ E))
  have forward (x : K[X] × K[X]) (hx : Sigma.mk x.1 x.2 ∈ S) :
      Sigma.mk x.2 (x.1 /ₘ x.2) ∈ T := by
    obtain ⟨hD,hE⟩ := mem_sigma.mp hx
    obtain ⟨dm,fq,F_eq⟩ := quotient_data hF hD
    obtain ⟨em,eqm,D_eq⟩ := quotient_data dm hE
    refine mem_sigma.mpr ⟨mem_divisors hF em ⟨(x.1 /ₘ x.2)*(F /ₘ x.1),?_⟩, ?_⟩
    · conv_lhs => rw [F_eq]
      conv_lhs => enter [1]; rw [D_eq]
      exact mul_assoc _ _ _
    · have eq : F /ₘ x.2 = (x.1 /ₘ x.2)*(F /ₘ x.1) := by
        conv_lhs => enter [1]; rw [F_eq]
        conv_lhs => enter [1,1]; rw [D_eq]
        rw [mul_assoc,mul_divByMonic_cancel_left _ em]
      rw [eq]
      exact mem_divisors (eqm.mul fq) eqm (dvd_mul_right _ _)
  have backward (x : K[X] × K[X]) (hx : Sigma.mk x.1 x.2 ∈ T) :
      Sigma.mk (x.1*x.2) x.1 ∈ S := by
    obtain ⟨hE,hV⟩ := mem_sigma.mp hx
    obtain ⟨em,fq,F_eq⟩ := quotient_data hF hE
    obtain ⟨vm,_,fq_eq⟩ := quotient_data fq hV
    refine mem_sigma.mpr ⟨mem_divisors hF (em.mul vm) ⟨(F /ₘ x.1) /ₘ x.2,?_⟩,
      mem_divisors (em.mul vm) em (dvd_mul_right _ _)⟩
    conv_lhs => rw [F_eq]
    conv_lhs => enter [2]; rw [fq_eq]
    exact (mul_assoc _ _ _).symm
  refine sum_bij'
    (fun x _ => (⟨x.2, x.1 /ₘ x.2⟩ : Σ _ : K[X], K[X]))
    (fun y _ => (⟨y.1*y.2, y.1⟩ : Σ _ : K[X], K[X]))
    (fun x hx => forward (x.1,x.2) (by cases x; exact hx))
    (fun y hy => backward (y.1,y.2) (by cases y; exact hy)) ?_ ?_ ?_
  · rintro ⟨D,E⟩ h
    obtain ⟨hD,hE⟩ := mem_sigma.mp h
    obtain ⟨dm,_,_⟩ := quotient_data hF hD
    obtain ⟨_,_,de⟩ := quotient_data dm hE
    rw [← de]
  · rintro ⟨E,V⟩ h
    obtain ⟨hE,_⟩ := mem_sigma.mp h
    obtain ⟨em,_,_⟩ := quotient_data hF hE
    simp only [mul_divByMonic_cancel_left _ em]
  · rintro ⟨D,E⟩ h
    obtain ⟨hD,hE⟩ := mem_sigma.mp h
    obtain ⟨dm,fq,F_eq⟩ := quotient_data hF hD
    obtain ⟨em,eqm,D_eq⟩ := quotient_data dm hE
    have Fq : F /ₘ E = (D /ₘ E)*(F /ₘ D) := by
      conv_lhs => enter [1]; rw [F_eq]
      conv_lhs => enter [1,1]; rw [D_eq]
      rw [mul_assoc,mul_divByMonic_cancel_left _ em]
    change (a E * b (D /ₘ E))*c (F /ₘ D) =
      a E * (b (D /ₘ E)*c ((F /ₘ E) /ₘ (D /ₘ E)))
    rw [Fq,mul_divByMonic_cancel_left _ eqm,mul_assoc]

set_option maxHeartbeats 4000000 in
def mangoldt (F : K[X]) : ℤ := primePowerWeight F.natDegree F

set_option maxHeartbeats 4000000 in
def cutWeight (b : ℕ) (a : K[X] → ℤ) (F : K[X]) : ℤ :=
  if F.natDegree ≤ b then a F else 0

set_option maxHeartbeats 4000000 in
def unitWeight (F : K[X]) : ℤ := if F=1 then 1 else 0

set_option maxHeartbeats 4000000 in
private theorem conv_support_congr {a a' b b' : K[X] → ℤ} {F : K[X]} (hF : F.Monic)
    (ha : ∀ D, D.Monic → a D = a' D) (hb : ∀ D, D.Monic → b D = b' D) :
    convolution a b F = convolution a' b' F := by
  unfold convolution
  apply sum_congr rfl
  intro D hD
  obtain ⟨dm,qm,_⟩ := quotient_data hF hD
  rw [ha _ dm, hb _ qm]

set_option maxHeartbeats 4000000 in
@[simp] theorem convolution_unit_left (a : K[X] → ℤ) {F : K[X]} (hF : F.Monic) :
    convolution unitWeight a F = a F := by
  unfold convolution unitWeight
  rw [sum_eq_single (1:K[X])]
  · simp
  · intro D _ h
    simp [h]
  · intro hn
    exact (hn (mem_divisors hF monic_one (one_dvd _))).elim

set_option maxHeartbeats 4000000 in
theorem convolution_sub_left (a b c : K[X] → ℤ) (F : K[X]) :
    convolution (fun D => a D-b D) c F = convolution a c F-convolution b c F := by
  simp only [convolution, sub_mul, sum_sub_distrib]

set_option maxHeartbeats 4000000 in
theorem convolution_sub_right (a b c : K[X] → ℤ) (F : K[X]) :
    convolution a (fun D => b D-c D) F = convolution a b F-convolution a c F := by
  simp only [convolution, mul_sub, sum_sub_distrib]

set_option maxHeartbeats 4000000 in
theorem convolution_mobius_one {F : K[X]} (hF : F.Monic) :
    convolution muK (fun _=>1) F=unitWeight F := by
  simpa only [convolution,mul_one,unitWeight] using monic_divisor_mobius hF

set_option maxHeartbeats 4000000 in
theorem convolution_mangoldt_one {F : K[X]} (hF : F.Monic) :
    convolution mangoldt (fun _=>1) F = F.natDegree := by
  unfold convolution
  simp only [mul_one]
  let S := (monicDivisorsK F).filter (fun D=>0< D.natDegree)
  have restrict : ∑ D ∈ S, mangoldt D = ∑ D ∈ monicDivisorsK F, mangoldt D := by
    apply sum_subset (filter_subset _ _)
    intro D hm hn
    have z : D.natDegree=0 := by
      by_contra! h
      exact hn (mem_filter.mpr ⟨hm,by omega⟩)
    simp [mangoldt,z,primePowerWeight]
  rw [← restrict]
  have maps (D : K[X]) (hD : D∈ S) : D.natDegree ∈ Icc 1 F.natDegree := by
    obtain ⟨hDv,dp⟩ := mem_filter.mp hD
    have hd := natDegree_le_of_dvd ((mem_monicDivisorsK hF.ne_zero).mp hDv).2 hF.ne_zero
    exact mem_Icc.mpr ⟨dp,hd⟩
  rw [← sum_fiberwise_of_maps_to maps mangoldt]
  have target := congrArg (fun n : ℕ => (n:ℤ)) (Part47i.prime_power_degree hF)
  push_cast at target
  rw [← target]
  apply sum_congr rfl
  intro j hj
  have jpos := (mem_Icc.mp hj).1
  let Sj := S.filter (fun D=> D.natDegree=j)
  have ew (D : K[X]) (hD : D∈ Sj) : mangoldt D=primePowerWeight j D := by
    unfold mangoldt
    rw [(mem_filter.mp hD).2]
  change (∑ D∈ Sj, mangoldt D)=_
  rw [sum_congr rfl ew]
  unfold primePowerWeight
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [sum_comm]
  apply sum_congr rfl
  intro P hP
  obtain ⟨pm,_,pd⟩ := mem_monicIrredFinsetK_iff.mp hP
  let R := P^(j/d)
  have rm : R.Monic := pm.pow _
  have rd : R.natDegree=j := by
    dsimp [R]
    rw [pm.natDegree_pow,pd,Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
  have iffD (D : K[X]) (hD : D∈ Sj) : R∣D ↔ D=R := by
    obtain ⟨⟨dv, _⟩, de⟩ := mem_filter.mp hD |>.imp_left mem_filter.mp
    have dm := ((mem_monicDivisorsK hF.ne_zero).mp dv).1
    exact ⟨fun hdv => (eq_of_monic_of_dvd_of_natDegree_le rm dm hdv
      (by rw [rd,de])), fun eq => eq ▸ dvd_rfl⟩
  have memR : R∈ Sj ↔ R∣F := by
    constructor
    · intro h
      exact (mem_monicDivisorsK hF.ne_zero).mp (mem_filter.mp (mem_filter.mp h).1).1 |>.2
    · intro h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_divisors hF rm h,by rw [rd]; omega⟩,rd⟩
  change (∑ D∈ Sj, if R∣D then (d:ℤ) else 0)= if R∣F then (d:ℤ) else 0
  rw [sum_congr rfl (fun D hD => if_congr (iffD D hD) rfl rfl)]
  by_cases h : R∣F
  · rw [ite_eq_left h,sum_eq_single R]
    · simp
    · intro D _ ne
      simp [ne]
    · intro hn
      exact (hn (memR.mpr h)).elim
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro D hD
    have ne : D≠R := fun eq => h (memR.mp (eq ▸ hD))
    simp [ne]

set_option maxHeartbeats 4000000 in
theorem pointwise_vaughan (u v : ℕ) {F : K[X]} (hF : F.Monic) :
    mangoldt F =
    cutWeight u mangoldt F +
      convolution (cutWeight v muK) (fun D => (D.natDegree:ℤ)) F -
      convolution (convolution (cutWeight v muK) (fun _=>1)) (cutWeight u mangoldt) F +
      convolution (convolution (fun D => muK D-cutWeight v muK D) (fun _=>1))
        (fun D => mangoldt D-cutWeight u mangoldt D) F := by
  let C := cutWeight v (muK (K:=K))
  let V := cutWeight u (mangoldt (K:=K))
  let O : K[X] → ℤ := fun _ => 1
  let E := mangoldt (K:=K)
  let G : K[X] → ℤ := fun D => E D - V D
  have first : convolution (convolution (fun D => muK D-C D) O) G F =
      G F - convolution (convolution C O) G F := by
    rw [conv_support_congr hF (fun D _=> convolution_sub_left muK C O D) (fun _ _=> rfl),
      convolution_sub_left,
      conv_support_congr hF (fun D dm=> convolution_mobius_one dm) (fun _ _=> rfl),
      convolution_unit_left G hF]
  have second : convolution (convolution C O) E F =
      convolution C (fun D => (D.natDegree:ℤ)) F := by
    rw [convolution_assoc C O E hF]
    apply conv_support_congr hF (fun _ _=> rfl)
    intro D dm
    exact (convolution_comm O E dm).trans (convolution_mangoldt_one dm)
  change E F = V F + convolution C (fun D => (D.natDegree:ℤ)) F -
    convolution (convolution C O) V F + convolution (convolution (fun D => muK D-C D) O) G F
  rw [first,← second,show convolution (convolution C O) G F =
    convolution (convolution C O) E F-convolution (convolution C O) V F from
      convolution_sub_right _ E V F]
  dsimp [G]
  ring

set_option maxHeartbeats 4000000 in
private theorem phase_factor_layer {S : Type*} [AddCommMonoid S] {D : K[X]} (hD : D.Monic) {n : ℕ} (dn : D.natDegree≤ n)
    (v : K[X]→S) :
    (∑ G ∈ monics K (n-D.natDegree), v G) =
      ∑ F ∈ monics K n, if D∣F then v (F /ₘ D) else 0 := by
  classical
  rw [←sum_filter]
  refine sum_bij (fun G _ => D*G) ?_ ?_ ?_ ?_
  · intro G hg
    obtain ⟨hm,hd⟩ := mem_monic_layer.mp hg
    exact mem_filter.mpr ⟨mem_monic_layer.mpr ⟨hD.mul hm,by rw [hD.natDegree_mul hm,hd];omega⟩,
      dvd_mul_right ..⟩
  · intro G _ H _ he; exact mul_left_cancel₀ hD.ne_zero he
  · intro F hf
    obtain ⟨hF,G,rfl⟩ := mem_filter.mp hf
    obtain ⟨hm,hd⟩ := mem_monic_layer.mp hF
    have hG := Monic.of_mul_monic_left hD hm
    exact ⟨G,mem_monic_layer.mpr ⟨hG,by rw [hD.natDegree_mul hG] at hd;omega⟩,rfl⟩
  · intro G _; rw [mul_divByMonic_cancel_left _ hD]

set_option maxHeartbeats 4000000 in
theorem pair_layer {S : Type*} [AddCommMonoid S] (v : K[X] → K[X] → S) (n : ℕ) :
    (∑ j ∈ range (n+1), ∑ D ∈ monics K j, ∑ G ∈ monics K (n-j), v D G) =
      ∑ F ∈ monics K n, ∑ D ∈ monicDivisorsK F, v D (F /ₘ D) := by
  let W (D : K[X]) := ∑ F ∈ monics K n, if D ∣ F then v D (F /ₘ D) else 0
  have hdeg (D) (hd : D ∈ monicDegLeFinsetK K n) :
      D.natDegree ∈ range (n+1) := mem_range.mpr (by have := (mem_monicDegLeFinsetK.mp hd).2; omega)
  calc
    _ = ∑ j ∈ range (n+1), ∑ D ∈ (monicDegLeFinsetK K n).filter (fun D => D.natDegree=j), W D := by
      apply sum_congr rfl
      intro j hj
      have he : (monicDegLeFinsetK K n).filter (fun D => D.natDegree=j) = monics K j := by
        ext D; simp only [mem_filter,mem_monicDegLeFinsetK,mem_monic_layer]
        have := mem_range.mp hj
        constructor <;> rintro ⟨h,e⟩
        · exact ⟨h.1,e⟩
        · exact ⟨⟨h,by omega⟩,e⟩
      rw [he]
      apply sum_congr rfl
      intro D hD
      obtain ⟨hm,hd⟩ := mem_monic_layer.mp hD
      have H := phase_factor_layer hm (show D.natDegree≤ n by have := mem_range.mp hj; omega)
        (fun G => v D G)
      rw [hd] at H
      exact H
    _ = ∑ D ∈ monicDegLeFinsetK K n, W D := sum_fiberwise_of_maps_to hdeg W
    _ = _ := by
      dsimp only [W]
      rw [sum_comm]
      apply sum_congr rfl
      intro F hF
      rw [←sum_filter]
      congr 1
      unfold monicDivisorsK
      rw [(mem_monic_layer.mp hF).2]

set_option maxHeartbeats 4000000 in
theorem phase_layer_convolution (a b : K[X] → ℤ) (phase : K[X] → ℝ) (n : ℕ) :
    (∑ F ∈ monics K n, (convolution a b F : ℝ) * phase F) =
      ∑ j ∈ range (n+1), ∑ D ∈ monics K j, ∑ G ∈ monics K (n-j),
        (a D : ℝ) * (b G : ℝ) * phase (D*G) := by
  rw [pair_layer (fun D G => (a D : ℝ) * (b G : ℝ) * phase (D*G))]
  apply sum_congr rfl
  intro F hF
  simp only [convolution, Int.cast_sum, Int.cast_mul, sum_mul]
  apply sum_congr rfl
  intro D hD
  rw [← (quotient_data (mem_monic_layer.mp hF).1 hD).2.2]

end
end SuperPolyChar2.Part53AdditiveVaughanArithmetic

end Part53AdditiveVaughanArithmetic

-- Adapted for this bundle from SuperPolyChar2.Part63GenericPowerTail. See entry for licenses and changes.
section Part63GenericPowerTail
namespace SuperPolyChar2.Part63.GenericPowerTail
open Polynomial Finset SuperPolyChar2.Part46f SuperPolyChar2.Part46h1
open SuperPolyChar2.Part52PrimeVaughan SuperPolyChar2.Part53AdditiveVaughanArithmetic
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical
noncomputable section

set_option maxHeartbeats 4000000 in
theorem mangoldt_phase_prime_powers {K : Type*} [Field K] [Fintype K]
    (phase : K[X] → ℝ) (n : ℕ) :
    (∑ G ∈ monics K n, (mangoldt G : ℝ)*phase G) =
    ∑ d ∈ n.divisors, ∑ P ∈ monicIrredFinsetK K d, (d:ℝ)*phase (P^(n/d)) := by
  have he (G) (hg : G∈ monics K n) : G.natDegree=n := (mem_monic_layer.mp hg).2
  rw [sum_congr rfl (fun G hg => by rw [mangoldt,he G hg])]
  simp only [primePowerWeight,Int.cast_sum,sum_mul,Int.cast_ite,Int.cast_natCast,Int.cast_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [sum_comm]
  apply sum_congr rfl
  intro P hp
  obtain ⟨pm,_,pd⟩ := mem_monicIrredFinsetK_iff.mp hp
  let Q := P^(n/d)
  have qm : Q.Monic := pm.pow _
  have qd : Q.natDegree=n := by
    dsimp [Q]
    rw [pm.natDegree_pow,pd,Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
  change (∑ G ∈ monics K n, (if Q ∣ G then (d:ℝ) else 0)*phase G) = (d:ℝ)*phase Q
  rw [sum_eq_single Q]
  · simp
  · intro G hg hne
    have nd : ¬ Q ∣ G := by
      intro h
      exact hne (eq_of_monic_of_dvd_of_natDegree_le qm (mem_monic_layer.mp hg).1 h
        (by rw [he G hg,qd]))
    simp [nd]
  · intro h
    exact (h (mem_monic_layer.mpr ⟨qm,qd⟩)).elim

set_option maxHeartbeats 4000000 in
theorem additive_proper_prime_power_error {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (phase : K[X] → ℝ) (hp : ∀ G, |phase G|≤1) {n : ℕ} (hn : 0< n) :
    |(∑ G ∈ monics K n, (mangoldt G : ℝ)*phase G) -
        (n:ℝ)*∑ P ∈ monicIrredFinsetK K n, phase P| ≤
        (n:ℝ)*(Real.sqrt (qK K))^n := by
  rw [mangoldt_phase_prime_powers]
  let row (d : ℕ) := ∑ P ∈ monicIrredFinsetK K d,(d:ℝ)*phase (P^(n/d))
  have er : (∑ d ∈ n.divisors,row d) - (n:ℝ)*∑ P ∈ monicIrredFinsetK K n, phase P =
      ∑ d ∈ n.properDivisors, row d := by
    rw [← Nat.insert_self_properDivisors hn.ne',sum_insert Nat.self_notMem_properDivisors]
    simp only [row,Nat.div_self hn,pow_one,←mul_sum]
    ring
  change |(∑ d ∈ n.divisors,row d) - (n:ℝ)*∑ P ∈ monicIrredFinsetK K n, phase P| ≤ _
  rw [er]
  have q0 := (qK_cast_pos (K:=K)).le
  have q1 : (1:ℝ)≤ qK K := by linarith [qK_cast_ge_two (K:=K)]
  have root1 := Real.one_le_sqrt.mpr q1
  have bound (d : ℕ) (hd : d∈ n.properDivisors) : |row d|≤(Real.sqrt (qK K))^n := by
    obtain ⟨hdn,lt⟩ := Nat.mem_properDivisors.mp hd
    have dp := Nat.pos_of_mem_properDivisors hd
    have twice : 2*d≤ n := by
      obtain ⟨k,rfl⟩ := hdn
      by_cases hk : 2≤ k
      · simpa [mul_comm] using Nat.mul_le_mul_left d hk
      · interval_cases k <;> simp_all
    have rowbd : |row d| ≤ d * (Iq K d : ℝ) := by
      apply (abs_sum_le_sum_abs ..).trans
      calc
        _ ≤ ∑ _P ∈ monicIrredFinsetK K d,(d:ℝ) := sum_le_sum fun P _ => by
          rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ))]
          exact mul_le_of_le_one_right (by positivity) (hp _)
        _ = _ := by simp only [sum_const,nsmul_eq_mul,Iq];ring
    calc |row d| ≤ d*(Iq K d:ℝ) := rowbd
         _ ≤ (qK K:ℝ)^d := by exact_mod_cast Iq_upper_bound (K:=K) dp
         _ = (Real.sqrt (qK K))^(2*d) := by rw [pow_mul,Real.sq_sqrt q0]
         _ ≤ _ := pow_le_pow_right₀ root1 twice
  apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum bound).trans ?_)
  have count : n.properDivisors.card ≤ n := by
    simpa using (card_le_card (show n.properDivisors ⊆ range n from
      fun d hd => mem_range.mpr (Nat.mem_properDivisors.mp hd).2))
  simp only [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)

end
end SuperPolyChar2.Part63.GenericPowerTail

end Part63GenericPowerTail

-- Adapted for this bundle from SuperPolyChar2.Part53RayPolynomial. See entry for licenses and changes.
section Part53RayPolynomial
namespace SuperPolyChar2.Part53RayPolynomial
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1
open Part53HayesUnits Part53RaySeries
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

local instance monicFintype (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (MonicDegK F n) := fintypeMonicDegK F n

set_option maxHeartbeats 4000000 in
def rayValue (M : K[X]) (k : ℕ) (chi : Ray M k→*ℂ)
    (P : K[X]) (hP : P.Monic) : ℂ :=
  (point M k P.natDegree ⟨P,hP,rfl⟩).elim 0 chi

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem value_mul (M : K[X]) (k : ℕ) (chi : Ray M k→*ℂ)
    {P Q : K[X]} (hP : P.Monic) (hQ : Q.Monic) :
    rayValue M k chi (P*Q) (hP.mul hQ) =
      rayValue M k chi P hP*rayValue M k chi Q hQ := by
  unfold rayValue point
  by_cases p : IsUnit (AdjoinRoot.mk M P)
  · by_cases q : IsUnit (AdjoinRoot.mk M Q)
    · have pq : IsUnit (AdjoinRoot.mk M (P*Q)) := by rw [map_mul]; exact p.mul q
      simp only [dite_eq_left p,dite_eq_left q,dite_eq_left pq,Option.elim_some,←map_mul]
      congr 1
      apply Prod.ext
      · apply Units.ext
        change (pq.unit : AdjoinRoot M)=
          (p.unit : AdjoinRoot M)*(q.unit : AdjoinRoot M)
        rw [pq.unit_spec,p.unit_spec,q.unit_spec,map_mul]
      · exact reverseUnit_mul k hP hQ
    · have pq : ¬IsUnit (AdjoinRoot.mk M (P*Q)) := by
        rw [map_mul,IsUnit.mul_iff]
        exact fun v => q v.2
      simp only [dite_eq_left p,dite_eq_right q,dite_eq_right pq,Option.elim_some,
        Option.elim_none,mul_zero]
  · have pq : ¬IsUnit (AdjoinRoot.mk M (P*Q)) := by
      rw [map_mul,IsUnit.mul_iff]
      exact fun v => p v.1
    simp only [dite_eq_right p,dite_eq_right pq,Option.elim_none,zero_mul]

set_option maxHeartbeats 4000000 in
def coeffRay (M : K[X]) (k : ℕ) (chi : Ray M k→*ℂ) (n : ℕ) : ℂ :=
  ∑ P : MonicDegK K n,(point M k n P).elim 0 chi

set_option maxHeartbeats 4000000 in
def rayPolynomial (M : K[X]) (k : ℕ) (chi : Ray M k→*ℂ) : ℂ[X] :=
  ∑ m∈ range (M.natDegree+k),monomial m (coeffRay M k chi m)

set_option maxHeartbeats 4000000 in
theorem coeff_rayPolynomial {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi : Ray M k→*ℂ) (non : ∃ g,chi g≠1) (n : ℕ) :
    (rayPolynomial M k chi).coeff n=coeffRay M k chi n := by
  classical
  by_cases h : n< M.natDegree+k
  · unfold rayPolynomial
    simp only [finsetSum_coeff,coeff_monomial]
    rw [sum_eq_single n]
    · simp
    · intro b _ e
      simp [Ne.symm e]
    · intro e
      exact (e (mem_range.mpr h)).elim
  · rw [show coeffRay M k chi n=0 from coefficient_zero hm (le_of_not_gt h) chi non]
    unfold rayPolynomial
    simp only [finsetSum_coeff,coeff_monomial]
    apply sum_eq_zero
    intro b hb
    have e : n≠b := by
      intro E
      exact h (E.symm ▸ mem_range.mp hb)
    simp [e]

end
end SuperPolyChar2.Part53RayPolynomial

end Part53RayPolynomial

