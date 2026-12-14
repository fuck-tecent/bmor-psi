import Conjectures.Goldbach.Anon12Artin.SmallDistribution
import Conjectures.Goldbach.Anon12Artin.Different
import Conjectures.Goldbach.Anon12Artin.RadicalJoin

namespace Conjectures.Goldbach.Anon12Artin_aux.Selberg

open NumberField Module Beal55Split OAI.NumberTheory.Transcendence

def rayTest (either : Bool) (q d p : ℕ) :=
  q ∣ p-1 ∧ ∃ u v : ℕ, Odd u ∧ u^2+v^2 = p ∧ (d ∣ v ∨ either = true ∧ d ∣ u)

def GaussianField (either : Bool) (q d : ℕ) (A : IntermediateField ℚ ℂ) [NumberField A] :=
  quadraticAbelian A ∧ (∀ w : ℂ, IsPrimitiveRoot w q → w ∈ A) ∧
  finrank ℚ A ≤ (q*d)^3 ∧ (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr A → p ∣ 2*(q*d)) ∧
  invDegree A = (if either = true ∧ d ≠ 1 then 2 else 1) * localMass (probability false) d /
    (2*((q : ℝ)-1)) ∧
  ∀ p : ℕ, p.Prime → (q*d)^8 < p → (isSplitPrime A p ↔ rayTest either q d p)

def GaussianFields : Prop := ∀ (q d : ℕ), q.Prime → 7 ≤ q → Squarefree d → d.Coprime q →
  (∀ r ∈ d.primeFactors, 3 < r) → ∀ either : Bool,
    ∃ (A : IntermediateField ℚ ℂ) (_ : NumberField A) (_ : IsGalois ℚ A), GaussianField either q d A

lemma join_galois (A K : IntermediateField ℚ ℂ) [NumberField A] [NumberField K]
    [IsGalois ℚ A] [IsGalois ℚ K] : IsGalois ℚ ↥(A ⊔ K) := by
  rw [← normal_GK_iff,GK_sup]
  infer_instance

lemma log_support (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c : ℕ) (hc : 0 < c)
    (hs : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr L → p ∣ c) :
    logRoot L ≤ (finrank ℚ L : ℝ) * Real.log c := by
  have hle := Different.discr_support L c hc hs
  have hcast : |(discr L : ℝ)| ≤ ((c : ℝ)^finrank ℚ L)^finrank ℚ L := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast hle
  have hn := NumberField.discr_ne_zero L
  have he := Real.log_le_log (by positivity) hcast
  rw [Real.log_pow, Real.log_pow] at he
  rw [logRoot, div_le_iff₀ (Nat.cast_pos.mpr finrank_pos)]
  exact he.trans_eq (mul_comm _ _)

lemma join_discr {A K : IntermediateField ℚ ℂ} [NumberField A] [NumberField K]
    [IsGalois ℚ A] [IsGalois ℚ K] {q d : ℕ} (hq : 7 ≤ q) (hd : 0 < d)
    (ha : finrank ℚ A ≤ (q*d)^3) (hs : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr A → p ∣ 2*(q*d))
    (hk : finrank ℚ K = q*(q-1)) (hk' : Real.log |(discr K : ℝ)| ≤ 6*finrank ℚ K*Real.log q)
    (hdeg : finrank ℚ ↥(A ⊔ K) = q * finrank ℚ A) : logRoot ↥(A ⊔ K) ≤ ((q : ℝ)*d)^8 := by
  have : IsGalois ℚ ↥(A ⊔ K) := join_galois A K
  have hn := Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  let c := 2*(q*d)*(discr K).natAbs
  have hs' : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr ↥(A ⊔ K) → p ∣ c := by
    intro p hp hdiv
    rcases supported_join A K hp hdiv with hA | hK
    · exact dvd_mul_of_dvd_left (hs p hp hA) _
    · exact dvd_mul_of_dvd_right (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hK) _
  have hq0 : 0 < q := by omega
  have hc : 0 < c := by unfold c; positivity
  have hqd := Nat.le_mul_of_pos_right q hd
  have hdeg' : (finrank ℚ ↥(A ⊔ K) : ℝ) ≤ ((q : ℝ)*d)^4 := by
    have hbound : finrank ℚ ↥(A ⊔ K) ≤ (q*d)^4 := by
      rw [hdeg,show (4 : ℕ) = 3+1 by rfl,pow_succ']
      exact Nat.mul_le_mul hqd ha
    exact_mod_cast hbound
  let size := (q : ℝ) * d
  have hbig : 7 ≤ size := by unfold size; exact_mod_cast hq.trans hqd
  have hqle : (q : ℝ) ≤ size := by unfold size; exact_mod_cast hqd
  have hdk : (finrank ℚ K : ℝ) ≤ size^2 := by
    have hle : finrank ℚ K ≤ (q*d)^2 := by rw [hk,sq]; exact Nat.mul_le_mul hqd ((Nat.sub_le _ _).trans hqd)
    unfold size
    exact_mod_cast hle
  have hlog : Real.log c ≤ size^4 := by
    unfold c
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have hlogAbs : ((discr K).natAbs : ℝ) = |(discr K : ℝ)| := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    rw [hlogAbs,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul]
    have he : Real.log q ≤ size := (Real.log_le_self (Nat.cast_nonneg _)).trans hqle
    have hs0 : 0 ≤ size := by linarith
    have hl0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
    have hfirst : Real.log (2*size) ≤ size^3 := by
      refine (Real.log_le_self (by positivity)).trans ?_
      rw [pow_succ']
      nlinarith only [mul_le_mul_of_nonneg_left (by nlinarith : 2 ≤ size^2) hs0]
    have hsecond := hk'.trans (mul_le_mul (mul_le_mul_of_nonneg_left hdk (by norm_num)) he hl0 (by positivity))
    change Real.log (2 * size) + _ ≤ _
    linarith only [hfirst,hsecond,mul_le_mul_of_nonneg_right hbig (pow_nonneg hs0 3)]
  refine (log_support _ c hc hs').trans ?_
  rw [show (8 : ℕ) = 4+4 by rfl,pow_add]
  exact mul_le_mul hdeg' hlog (Real.log_nonneg (by exact_mod_cast hc)) (by positivity)

lemma ray_subtract {q d p : ℕ} (b : ℤ) (hp : p.Prime) (hp2 : 2 < p) (hd : d < p) :
    indicator (detected b q d p) = indicator (rayTest true q d p ∧ offender b q p) -
      correction d * indicator (rayTest false q d p ∧ offender b q p) := by
  classical
  have himp : rayTest false q d p → rayTest true q d p := by
    rintro ⟨hq,u,v,hu,he,hv⟩
    exact ⟨hq,u,v,hu,he,.inl (hv.resolve_right (by simp))⟩
  have hdet : detected b q d p ↔ rayTest true q d p ∧ offender b q p ∧
      (d = 1 ∨ ¬rayTest false q d p) := by
    constructor
    · rintro ⟨ho,u,v,hu,he,hdu⟩
      refine ⟨⟨(order_divisibility hp ho).1,u,v,hu,he,.inr ⟨rfl,hdu⟩⟩,ho,or_iff_not_imp_left.mpr ?_⟩
      rintro hne ⟨_,x,y,hx,he',hy⟩
      obtain ⟨rfl,rfl⟩ := unique_odd hp hp2 hu hx he he'
      have hdv := hy.resolve_right (by simp)
      have hdiv : d ∣ p := he ▸ dvd_add (hdu.trans (dvd_pow_self u (by decide : (2 : ℕ) ≠ 0)))
        (hdv.trans (dvd_pow_self v (by decide : (2 : ℕ) ≠ 0)))
      exact hd.ne ((Nat.dvd_prime hp).mp hdiv |>.resolve_left hne)
    · rintro ⟨⟨hq,u,v,hu,he,hv⟩,ho,hne⟩
      refine ⟨ho,u,v,hu,he,?_⟩
      rcases hne with rfl | hnot
      · exact one_dvd _
      · exact (hv.resolve_left (fun hv => hnot ⟨hq,u,v,hu,he,.inl hv⟩)).2
  unfold indicator correction
  split_ifs <;> norm_num
  all_goals tauto

theorem ray_of_gaussian (hfields : GaussianFields) {b : ℤ} (hb : 1 < b.natAbs) : RayFields b := by
  intro q d hq hlarge hd hc hr
  have hq7 : 7 ≤ q := by omega
  have hd0 : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have hh := hfields q d hq hq7 hd hc hr
  obtain ⟨A,ha,hga,hab,haz,had,has,ham,hat⟩ := hh true
  obtain ⟨B,hb',hgb,hbb,hbz,hbd,hbs,hbm,hbt⟩ := hh false
  obtain ⟨K,hk,hgk,z,x,hz,hx,hgen,hdeg,hdisc⟩ := kummer_subfield hb hq (by omega)
  have hka := radical_join_degree hb hq (by omega) (by omega) hz hx hdeg hab haz
  have hkb := radical_join_degree hb hq (by omega) (by omega) hz hx hdeg hbb hbz
  have : IsGalois ℚ ↥(A ⊔ K) := join_galois A K
  have : IsGalois ℚ ↥(B ⊔ K) := join_galois B K
  refine ⟨↥(A ⊔ K),inferInstance,inferInstance,inferInstance,↥(B ⊔ K),inferInstance,inferInstance,
    inferInstance, join_discr hq7 hd0 had has hdeg hdisc hka, join_discr hq7 hd0 hbd hbs hdeg hdisc hkb,?_,?_⟩
  · unfold invDegree at ham hbm ⊢
    rw [hka,hkb,Nat.cast_mul,Nat.cast_mul,mul_inv,mul_inv,ham,hbm]
    simp only [radicalSize,correction,Bool.false_eq_true,false_and,ite_false,true_and,one_mul]
    split_ifs <;> try contradiction
    all_goals simp only [div_eq_mul_inv,mul_inv]; ring
  · intro p hp hpast
    have ht : q*d < p := lt_of_le_of_lt (Nat.le_self_pow (by decide : (8 : ℕ) ≠ 0) _) hpast
    have hqp := (Nat.le_mul_of_pos_right _ hd0).trans_lt ht
    have hdp := (Nat.le_mul_of_pos_left _ hq.pos).trans_lt ht
    have he : isSplitPrime K p ↔ offender b q p :=
      ⟨offender_of_split hp (by omega) hq (by omega) hb (by omega) hz hx,
       split_of_offender hp (by omega) hq (by omega) hz hx hgen⟩
    rw [split_join A K hp,split_join B K hp,hat p hp hpast,hbt p hp hpast,he]
    exact ray_subtract b hp (by omega) hdp

end Conjectures.Goldbach.Anon12Artin_aux.Selberg
