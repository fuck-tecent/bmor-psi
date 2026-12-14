import Conjectures.Goldbach.OaildGoldRough.FI.MoveCosts
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part019

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/MoveBad.lean, Apache-2.0. -/

/-!
Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 018–019,
ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).
-/
noncomputable section
namespace FIGold
namespace Bad
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical

/- The scale H and the residue L vary independently. The support conditions on
the two weights guarantee the cancellation of common factors with L. -/

def badSCost (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  moveSum H L N Q D (fun q d e => ‖r5Pairs H N R q d e A ell (r5BadS L M (q*d))‖)

def badJoint (H L N R q d e m : ℕ) (A : ℕ → ℝ) :=
  (r5BadCoords H N R q d e A).filter (fun x => m*x.1 ≡ L [MOD q*d*x.2])

def badRs (H L N R q d e m : ℕ) (A : ℕ → ℝ) (n : ℕ) :=
  (r4Rs H R).filter fun r => (n,r) ∈ badJoint H L N R q d e m A

def badSRel (H L m l e : ℕ) (n v : ℕ) : Prop :=
  n.Coprime (l*e) ∧ v.Coprime (l*e) ∧ v ≡ n [MOD l*e] ∧
    (¬v.Coprime n ∨ ∃ p, p ∈ (ablShiftedDivisorArgument L (m*n)).primeFactors ∧
      p ∈ (ablShiftedDivisorArgument L (m*v)).primeFactors ∧
      ablRoughPrimeBound H < p ∧ v ≡ n [MOD l*e*p])

theorem bad_s_symm (H L m l e n v : ℕ) : badSRel H L m l e n v ↔ badSRel H L m l e v n := by
  simp only [badSRel,Nat.ModEq.comm (a := v) (b := n), Nat.coprime_comm (n := v) (m := n)]
  aesop

variable {H L k D N R q d e m n v r s M P J : ℕ} {A B : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}

theorem bad_shift_pos (hp : R4Physical (2^k) P M N B A)
    (hA : ShortUnits L A)
    (m : ℕ) (hn : n ∈ r5BadNs N A) : 0 < ablShiftedDivisorArgument L (m*n) := by
  have h₁ := (mem_Ioc.mp (mem_filter.mp hn).1).1
  have h₂ := hp.short
  have hne : m*n ≠ L := by
    intro he
    have hdn : n ∣ L := ⟨m, he.symm.trans (Nat.mul_comm _ _)⟩
    have hcop := hA n (mem_filter.mp hn).2
    have hnd : n ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hdn (dvd_refl n)
    have := Nat.eq_one_of_dvd_one hnd
    omega
  unfold ablShiftedDivisorArgument
  omega

theorem bad_joint_mem {x : ℕ × ℕ} (hx : x ∈ badJoint H L N R q d e m A) :
    x.1 ∈ r5BadNDiv L N (q*d) m A ∧ x.2 ∈ r4Rs H R ∧
    x.1.Coprime (q*d*e) ∧ x.2.Coprime e ∧ m*x.1 ≡ L [MOD q*d*x.2] := by
  obtain ⟨hx,hm⟩ := mem_filter.mp hx
  obtain ⟨hx,ha⟩ := mem_filter.mp hx
  obtain ⟨hx,he,hr,hc⟩ := mem_filter.mp hx
  obtain ⟨hn,hx⟩ := mem_product.mp hx
  exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hn,ha⟩,(dvd_mul_right _ _).trans (r5_shift_dvd hm)⟩,
    hx,Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_mul_iff_right.mp hc).1,he⟩,
    (Nat.coprime_mul_iff_left.mp hr).2,hm⟩

theorem bad_joint_reindex (H L N R q d e m : ℕ) (A : ℕ → ℝ) (F : ℕ × ℕ → ℂ) :
    (∑ x ∈ badJoint H L N R q d e m A, F x) =
    ∑ n ∈ r5BadNDiv L N (q*d) m A, ∑ r ∈ badRs H L N R q d e m A n, F (n,r) := by
  let U := r5BadNDiv L N (q*d) m A ×ˢ r4Rs H R
  let V := badJoint H L N R q d e m A
  have hu : V ⊆ U := fun x hx => mem_product.mpr
    ⟨(bad_joint_mem hx).1,(bad_joint_mem hx).2.1⟩
  have he : V = U.filter (fun x => x ∈ V) := by
    ext x
    exact ⟨fun h => mem_filter.mpr ⟨hu h,h⟩,fun h => (mem_filter.mp h).2⟩
  change (∑ x ∈ V, F x) = _
  rw [he,sum_filter]
  simp only [U,V,badRs,sum_filter,sum_product]

theorem bad_r_mass (hp : R4Physical (2^k) P M N B A)
    (hA : ShortUnits L A)
    (hℓ : R4Lambda J D R (2^k) ell) (hd : d ∈ r4Ds (2^k) D)
    (hn : n ∈ r5BadNDiv L N (q*d) m A) (e : ℕ) :
    (∑ r ∈ badRs (2^k) L N R q d e m A n, ‖(A n:ℂ)*ell d r‖) ≤ r5BadU L J m A n := by
  let t := ablShiftedDivisorArgument L (m*n)
  have ht : t ≠ 0 := (bad_shift_pos hp hA m (mem_filter.mp hn).1).ne'
  have hd' : d ∣ t := (dvd_mul_left _ _).trans (mem_filter.mp hn).2
  have hh {u : ℕ} (hu : u ∣ t) : (u.divisors.card:ℝ)^J ≤ (t.divisors.card:ℝ)^J :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd ht hu)) _
  have hs : badRs (2^k) L N R q d e m A n ⊆ t.divisors := by
    intro r hr
    have hj := (bad_joint_mem (mem_filter.mp hr).2).2.2.2.2
    exact Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans (r5_shift_dvd hj),ht⟩
  refine le_trans (b := ∑ _ ∈ badRs (2^k) L N R q d e m A n, |A n| *
      ((t.divisors.card:ℝ)^J * (t.divisors.card:ℝ)^J)) ?_ ?_
  · refine sum_le_sum fun r hr => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hℓ d hd r (mem_filter.mp hr).1).trans
      (mul_le_mul (hh hd') (hh (Nat.dvd_of_mem_divisors (hs hr))) (by positivity)
        (by positivity))) (abs_nonneg _)
  · rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)).trans_eq ?_
    change _ = |A n| * (t.divisors.card:ℝ)^(2*J+1)
    rw [pow_succ _ (2*J),Nat.mul_comm 2 J,pow_mul]
    ring

variable {Q a l : ℕ}

theorem bad_s_rel (hp : R4Physical (2^k) P M N B A)
    (hA : ShortUnits L A) (hqd : L.Coprime (q*d)) (hrL : L.Coprime r)
    (hc : (q*d).Coprime e)
    (hr : r ∈ badRs (2^k) L N R q d e m A n) (hs : s ∈ badRs (2^k) L N R q d e m A v)
    (he : n % e = v % e) (hb : ¬r5IsGood (n,r) (v,s)) :
    badSRel (2^k) L m (q*d) e n v := by
  obtain ⟨hn,hr',hnc,hre,h₁⟩ := bad_joint_mem (mem_filter.mp hr).2
  obtain ⟨hv,hs',hvc,_,h₃⟩ := bad_joint_mem (mem_filter.mp hs).2
  have hm : v ≡ n [MOD q*d*e] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    ⟨r5_bad_cancel hqd (h₁.of_dvd (dvd_mul_right _ _))
      (h₃.of_dvd (dvd_mul_right _ _)),he.symm⟩
  refine ⟨hnc,hvc,hm,?_⟩
  by_cases hh : v.Coprime n
  case neg => exact Or.inl hh
  have hbad : r.gcd s ≠ 1 := fun h => hb ⟨hh.symm,h⟩
  obtain ⟨p,hp₁,hpd⟩ := Nat.exists_prime_and_dvd hbad
  have hpr := hpd.trans (Nat.gcd_dvd_left r s)
  have hps := hpd.trans (Nat.gcd_dvd_right r s)
  have hpr' : q*d*p ∣ q*d*r := Nat.mul_dvd_mul_left _ hpr
  have hps' : q*d*p ∣ q*d*s := Nat.mul_dvd_mul_left _ hps
  have hcp : L.Coprime (q*d*p) := hqd.mul_right (Nat.Coprime.of_dvd_right hpr hrL)
  have hmp := r5_bad_cancel hcp (h₁.of_dvd hpr') (h₃.of_dvd hps')
  have ht := bad_shift_pos hp hA m (mem_filter.mp hn).1
  have hu := bad_shift_pos hp hA m (mem_filter.mp hv).1
  exact Or.inr ⟨p,Nat.mem_primeFactors.mpr
    ⟨hp₁,(dvd_mul_left _ _).trans (r5_shift_dvd (h₁.of_dvd hpr')),ht.ne'⟩,
    Nat.mem_primeFactors.mpr
    ⟨hp₁,(dvd_mul_left _ _).trans (r5_shift_dvd (h₃.of_dvd hps')),hu.ne'⟩,
    r5_large_prime hr' hp₁ hpr,
    abl_modEq_join_base_factors (Nat.Coprime.of_dvd_left hpr hre).symm hm hmp⟩

theorem bad_s_fiber (h : R5BadScale (2^k) N Q D R a)
    (hp : R4Physical (2^k) P M N B A)
    (hA : ShortUnits L A) (hLH : L ≤ 2^k)
    (hle : r5Y (2^k) N Q D ≤ l*e) (hm : m ∈ r5MS M)
    (n : ℕ) (hn : n ∈ r5BadNDiv L N l m A) :
    (((r5BadNDiv L N l m A).filter (badSRel (2^k) L m l e n)).card:ℝ) ≤
      4*N/(r5Y (2^k) N Q D:ℝ)*((Real.log ((2^k:ℕ):ℝ))^a)⁻¹ := by
  let H := (2:ℕ)^k
  let z := ablRoughPrimeBound H
  let t := ablShiftedDivisorArgument L (m*n)
  let V := (r5BadNDiv L N l m A).filter (badSRel H L m l e n)
  let U := (r5BadNear N l e n).filter (fun v => ¬v.Coprime n)
  let T (p : ℕ) := (Ioc N (2*N)).filter fun v => z < p ∧ v ≡ n [MOD l*e*p]
  have hlog := Real.log_natCast_nonneg H
  by_cases hnc : n.Coprime (l*e)
  case neg =>
    have hz : V = ∅ := eq_empty_of_forall_notMem fun v hv => hnc (mem_filter.mp hv).2.1
    change (V.card:ℝ) ≤ 4*N/(r5Y H N Q D:ℝ)*((Real.log H)^a)⁻¹
    rw [hz,card_empty,Nat.cast_zero]
    positivity
  have hsub : V ⊆ U ∪ t.primeFactors.biUnion T := by
    intro v hv
    obtain ⟨hv,_,_,hnear,hb⟩ := mem_filter.mp hv
    have hi := (mem_filter.mp (mem_filter.mp hv).1).1
    rcases hb with hb|⟨p,ht,_,hz,heq⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hi,hnear⟩,hb⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,ht,mem_filter.mpr ⟨hi,hz,heq⟩⟩)
  have hT : (t.primeFactors.biUnion T).card ≤ t.primeFactors.card *
      (N / (l*e*(z+1)) + 1) := by
    refine card_biUnion_le.trans ?_
    refine le_trans (b := ∑ _ ∈ t.primeFactors, (N / (l*e*(z+1)) + 1)) ?_ (by simp)
    refine sum_le_sum fun p _ => ?_
    by_cases hz : z < p
    · have hf := abl_card_modEq_fiber_interval_le (c := l*e*p) (T p)
        ((filter_subset _ _).trans (r5_bad_interval N))
        (fun _ hu _ hv => Nat.ModEq.trans (mem_filter.mp hu).2.2
          (Nat.ModEq.symm (mem_filter.mp hv).2.2))
      have hp₀ := h.hY.trans_le hle
      exact hf.trans (Nat.succ_le_succ (Nat.div_le_div_left (Nat.mul_le_mul_left _ hz)
        (Nat.mul_pos hp₀ (Nat.succ_pos z))))
    · simp [T,hz]
  have ht₀ : 0 < t := bad_shift_pos hp hA m (mem_filter.mp hn).1
  have ht₁ : t ≤ 6*H := by
    obtain ⟨_,hu⟩ := (mem_Ioc.mp (r5_bad_product hp hm (mem_filter.mp hn).1))
    have hH : 0 < (2:ℕ)^k := by positivity
    unfold t ablShiftedDivisorArgument H
    omega
  have hcard := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hT _))
  refine (Nat.cast_le (α := ℝ) |>.mpr hcard).trans ?_
  rw [Nat.cast_add]
  exact (add_le_add (h.bad_n hp hle (mem_filter.mp (mem_filter.mp hn).1).2 hnc)
    (h.bad_budget ht₀ ht₁ hle)).trans_eq (by ring)

def badSlice (H L N R q d e m : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) : ℂ :=
  ∑ x ∈ badJoint H L N R q d e m A, ∑ y ∈ badJoint H L N R q d e m A,
    r5BadPiece e d A ell x y

theorem bad_term_sharp (H L N R q d e m : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ)
    (x : ℕ × ℕ) (hx : x ∈ r5BadCoords H N R q d e A) :
    r4ZeroTerm ell (fun n => (A n:ℂ)) d x * r5S L (q*d) m x =
      if m*x.1 ≡ L [MOD q*d*x.2] then (A x.1:ℂ)*ell d x.2 else 0 := by
  have hr := (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).2
  have hc : (x.2:ℂ) ≠ 0 := by exact_mod_cast (r4_zero_r_range hr).1.ne'
  unfold r4ZeroTerm r5S
  by_cases h : m*x.1 ≡ L [MOD q*d*x.2]
  · rw [ite_eq_left h]
    unfold Nat.ModEq at h
    rw [ite_eq_left h,div_mul_cancel₀ _ hc]
  · rw [ite_eq_right h]
    unfold Nat.ModEq at h
    rw [ite_eq_right h,mul_zero]

theorem bad_s_expand (H L M N R q d e : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    r5Pairs H N R q d e A ell (r5BadS L M (q*d)) =
    ∑ m ∈ r5MS M, (r5Weight M m:ℂ) * badSlice H L N R q d e m A ell := by
  rw [r5_bad_coords]
  simp only [badSlice,badJoint,sum_filter,mul_sum]
  rw [sum_comm (s := r5MS M)]
  refine sum_congr rfl fun x hx => ?_
  simp only [mul_ite,mul_zero,mul_sum,ite_sum_zero]
  rw [sum_comm (s := r5MS M)]
  refine sum_congr rfl fun y hy => ?_
  by_cases hc : x.1 % e=y.1 % e ∧ ¬r5IsGood x y
  case neg =>
    by_cases he : x.1 % e=y.1 % e
    · have hg : r5IsGood x y := by tauto
      simp [r5BadPiece,r5BadS,hg]
    · simp [r5BadPiece,he]
  simp only [r5BadPiece,r5BadS,ite_eq_left hc.1,ite_eq_right hc.2,ite_eq_left hc,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  let W := r4ZeroTerm ell (fun n => (A n:ℂ)) d
  let S := r5S L (q*d) m
  trans (r5Weight M m:ℂ) * ((W x * S x) * star (W y * S y))
  · simp only [W,S,star_mul]; ring
  · unfold W S
    rw [bad_term_sharp _ _ _ _ _ _ _ _ _ _ _ hx,bad_term_sharp _ _ _ _ _ _ _ _ _ _ _ hy]
    split_ifs <;> simp_all [hc.1,hc.2]

theorem bad_slice_reindex (H L N R q d e m : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    badSlice H L N R q d e m A ell =
      ∑ n ∈ r5BadNDiv L N (q*d) m A, ∑ v ∈ r5BadNDiv L N (q*d) m A,
      ∑ r ∈ badRs H L N R q d e m A n, ∑ s ∈ badRs H L N R q d e m A v,
        r5BadPiece e d A ell (n,r) (v,s) := by
  simp only [badSlice,bad_joint_reindex]
  exact sum_congr rfl fun _ _ => sum_comm


theorem bad_piece_mass (hp : R4Physical (2^k) P M N B A)
    (hA : ShortUnits L A) (hell : RightUnits L ell) (hqd : L.Coprime (q*d))
    (hℓ : R4Lambda J D R (2^k) ell) (hd : d ∈ r4Ds (2^k) D)
    (hc : (q*d).Coprime e)
    (hn : n ∈ r5BadNDiv L N (q*d) m A) (hv : v ∈ r5BadNDiv L N (q*d) m A) :
    ‖∑ r ∈ badRs (2^k) L N R q d e m A n, ∑ s ∈ badRs (2^k) L N R q d e m A v,
      r5BadPiece e d A ell (n,r) (v,s)‖ ≤
    if badSRel (2^k) L m (q*d) e n v then
      r5BadU L J m A n * r5BadU L J m A v else 0 := by
  split
  · refine le_trans ?_ (mul_le_mul (bad_r_mass hp hA hℓ hd hn e)
      (bad_r_mass hp hA hℓ hd hv e) (sum_nonneg fun _ _ => norm_nonneg _)
      (by unfold r5BadU; positivity))
    rw [sum_mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun r _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_))
    unfold r5BadPiece
    split
    · simp only [norm_mul,norm_star,le_refl]
    · rw [norm_zero]
      positivity
  · rename_i hb
    rw [sum_eq_zero]
    · exact le_of_eq norm_zero
    intro r hr
    refine sum_eq_zero fun s hs => ?_
    by_cases hz : ell d r = 0
    · simp [r5BadPiece,hz]
    exact ite_eq_right (fun h => hb (bad_s_rel hp hA hqd (hell d r hz) hc hr hs h.1 h.2))

theorem bad_s_mass (h : R5BadScale (2^k) N Q D R a)
    (hp : R4Physical (2^k) P M N B A)
    (hA : ShortUnits L A) (hell : RightUnits L ell) (hLH : L ≤ 2^k)
    (hqd : L.Coprime (q*d))
    (hℓ : R4Lambda J D R (2^k) ell) (hq : q ∈ r4Band Q) (hd : d ∈ r4Ds (2^k) D)
    (he : e ∈ r4Aux (2^k) N) (hc : (q*d).Coprime e) (hm : m ∈ r5MS M) :
    ‖badSlice (2^k) L N R q d e m A ell‖ ≤
    (4*N/(r5Y (2^k) N Q D:ℝ)*((Real.log ((2^k:ℕ):ℝ))^a)⁻¹) *
      ∑ n ∈ r5BadNDiv L N (q*d) m A, r5BadU L J m A n ^ 2 := by
  have hsym := r5_symmetric_mass (r5BadNDiv L N (q*d) m A)
    (badSRel (2^k) L m (q*d) e) (bad_s_symm _ _ _ _ _) (r5BadU L J m A)
    (fun _ => 4*N/(r5Y (2^k) N Q D:ℝ)*((Real.log ((2^k:ℕ):ℝ))^a)⁻¹)
    (bad_s_fiber h hp hA hLH (r5_bad_base_aux hq hd he) hm)
  rw [← mul_sum] at hsym
  rw [bad_slice_reindex]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun n hn => ?_) hsym)
  rw [sum_filter]
  exact (norm_sum_le _ _).trans (sum_le_sum fun _ hv => bad_piece_mass hp hA hell hqd hℓ hd hc hn hv)

theorem bad_s_point (h : R5BadScale (2^k) N Q D R a)
    (hp : R4Physical (2^k) P M N B A)
    (hA : ShortUnits L A) (hell : RightUnits L ell) (hLH : L ≤ 2^k)
    (hqd : L.Coprime (q*d))
    (hℓ : R4Lambda J D R (2^k) ell) (hq : q ∈ r4Band Q) (hd : d ∈ r4Ds (2^k) D)
    (he : e ∈ r4Aux (2^k) N) (hc : (q*d).Coprime e) :
    ‖r5Pairs (2^k) N R q d e A ell (r5BadS L M (q*d))‖ ≤
    (4*N/(r5Y (2^k) N Q D:ℝ)*((Real.log ((2^k:ℕ):ℝ))^a)⁻¹) *
      ∑ m ∈ r5MS M, ∑ n ∈ r5BadNDiv L N (q*d) m A, r5BadU L J m A n ^ 2 := by
  rw [bad_s_expand,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (r5_weight_nonneg _ _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (r5DispersionTest_mem_unit _).2).trans
    (bad_s_mass h hp hA hell hLH hqd hℓ hq hd he hc hm)

theorem bad_qd_point (hp : R4Physical (2^k) P M N B A)
    (hA : ShortUnits L A)
    (Q D J m : ℕ) (hn : n ∈ r5BadNs N A) :
    (∑ q ∈ r4Band Q, ∑ d ∈ r4Ds (2^k) D,
      if q*d ∣ ablShiftedDivisorArgument L (m*n) then r5BadU L J m A n ^ 2 else 0) ≤
      (Real.log ((2^k:ℕ):ℝ))^8 * (((ablShiftedDivisorArgument L (m*n)).divisors.card:ℝ)^(4*J+4) *
        (n.divisors.card:ℝ)^8) := by
  have ht := bad_shift_pos hp hA m hn
  rw [← sum_product',← sum_filter,sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (r5_bad_qd_card _ _ _ ht) (sq_nonneg _)).trans ?_
  unfold r5BadU
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (hp.shortWeight n) (by positivity)) 2) (sq_nonneg _)).trans_eq ?_
  ring

theorem bad_qd_sum (hp : R4Physical (2^k) P M N B A)
    (hA : ShortUnits L A)
    (Q D J : ℕ) :
    (∑ q ∈ r4Band Q, ∑ d ∈ r4Ds (2^k) D, ∑ m ∈ r5MS M,
      ∑ n ∈ r5BadNDiv L N (q*d) m A, r5BadU L J m A n ^ 2) ≤
    (Real.log ((2^k:ℕ):ℝ))^8 *
      ∑ p ∈ r5MS M ×ˢ r5BadNs N A,
        ((ablShiftedDivisorArgument L (p.1*p.2)).divisors.card:ℝ)^(4*J+4) *
          (p.2.divisors.card:ℝ)^8 := by
  simp only [r5BadNDiv,sum_filter,sum_product,mul_sum]
  simp_rw [sum_comm (s := r4Ds (2^k) D) (t := r5MS M)]
  rw [sum_comm (s := r4Band Q) (t := r5MS M)]
  refine sum_le_sum fun m _ => ?_
  simp_rw [sum_comm (s := r4Ds (2^k) D) (t := r5BadNs N A)]
  rw [sum_comm (s := r4Band Q) (t := r5BadNs N A)]
  exact sum_le_sum fun n hn => bad_qd_point hp hA Q D J m hn

theorem bad_shift_moment (hp : R4Physical (2^k) P M N B A)
    (hA : ShortUnits L A) (hLH : L ≤ 2^k)
    (J : ℕ) (hl : 6 ≤ Real.log ((2^k:ℕ):ℝ)) :
    (∑ p ∈ r5MS M ×ˢ r5BadNs N A,
        ((ablShiftedDivisorArgument L (p.1*p.2)).divisors.card:ℝ)^(4*J+4) *
          (p.2.divisors.card:ℝ)^8) ≤
      12*((2^k:ℕ):ℝ)*(Real.log ((2^k:ℕ):ℝ))^r5BadSPow J := by
  let H := (2:ℕ)^k
  let K := r5BadSPow J
  let Λ := Real.log H
  have hH : 0 < H := by unfold H; positivity
  have hS : ∀ p ∈ r5MS M ×ˢ r5BadNs N A, p.1*p.2 ∈ (Ioc 0 (6*H)).erase L := by
    intro p hp'
    obtain ⟨hm,hn⟩ := mem_product.mp hp'
    have ht : 0 < ablShiftedDivisorArgument L (p.1*p.2) := bad_shift_pos hp hA p.1 hn
    have hnz : p.1*p.2 ≠ L := by intro he; simp [ablShiftedDivisorArgument,he] at ht
    exact mem_erase.mpr ⟨hnz,r5_bad_product hp hm hn⟩
  have hs := abl_sq_sum_shifted_divisor_factorPairs_le (J := 4*J+4) (K := 8)
    (show L ≤ 6*H by unfold H; omega) (by positivity) _ hS
  have hL : 6 ≤ Λ := hl
  have hl₀ : 0 < Λ := by linarith
  have hl₂ : 1+Real.log ((6*H:ℕ):ℝ) ≤ Λ^2 := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
    change 1+(Real.log 6 + Λ) ≤ Λ^2
    nlinarith only [hL,Real.log_le_sub_one_of_pos (show (0:ℝ) < 6 by norm_num)]
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (pow_nonneg hl₀.le _))
  refine hs.trans ?_
  have hl₃ := Real.log_natCast_nonneg (6*H)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl₂ K)
    (by positivity)).trans ?_
  change 2*((6*H:ℕ):ℝ)^2 * (Λ^2)^K ≤ (12*(H:ℝ)*Λ^K)^2
  rw [Nat.cast_mul,Nat.cast_ofNat,← pow_mul Λ, Nat.mul_comm 2 K,pow_mul]
  nlinarith only [mul_nonneg (sq_nonneg (H:ℝ)) (sq_nonneg (Λ^K))]

private theorem bad_pay {M N Q D E H L : ℝ} (_hM : 0 ≤ M) (hN : 0 ≤ N)
    (hQ : 0 < Q) (hD : 0 < D) (hE : 0 < E) (hL : 0 < L) (K P a : ℕ)
    (h : H ≤ 4*M*N*L^P) :
    (2*E*(4*N/(Q*D*E)*(L^a)⁻¹)) * (L^8*(12*H*L^K)) ≤
      384 * (M*N^2/(Q*D)) * L^(P+8+K) * (L^a)⁻¹ := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 12))
      (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
  rw [pow_add L (P+8) K,pow_add L P 8]
  field_simp
  ring


theorem bad_s_sum (h : R5BadScale (2^k) N Q D R a)
    (hp : R4Physical (2^k) P M N B A)
    (hA : ShortUnits L A) (hell : RightUnits L ell) (hLH : L ≤ 2^k)
    (hℓ : R4Lambda J D R (2^k) ell) (hl : 6 ≤ Real.log ((2^k:ℕ):ℝ)) :
    badSCost (2^k) L M N Q D R A ell ≤
    384 * ((M:ℝ)*N^2/((Q:ℝ)*D)) * (Real.log ((2^k:ℕ):ℝ))^(P+8+r5BadSPow J) *
      ((Real.log ((2^k:ℕ):ℝ))^a)⁻¹ := by
  let H := (2:ℕ)^k
  let Λ := Real.log H
  let E := r4ZeroE H N
  let C := 4*N/(r5Y H N Q D:ℝ)*(Λ^a)⁻¹
  let G (q d : ℕ) := ∑ m ∈ r5MS M, ∑ n ∈ r5BadNDiv L N (q*d) m A, r5BadU L J m A n ^ 2
  have hl₀ : 0 < Λ := by change 6 ≤ Λ at hl; linarith
  have he₀ : 0 < E := r4_zero_e_pos (by unfold H; positivity) N
  have hq₀ := h.hQ
  have hd₀ := h.hD
  have hC : 0 ≤ C := by unfold C; positivity
  refine le_trans (b := 2*(E:ℝ)*C*(∑ q ∈ r4Band Q, ∑ d ∈ r4Ds H D, G q d)) ?_ ?_
  · rw [badSCost,moveSum,mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (Nat.Coprime L) (r4Band Q))
      (fun q _ _ => mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)))
    refine sum_le_sum fun q hq => ?_
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (Nat.Coprime L) (r4Ds H D))
      (fun d _ _ => mul_nonneg (by positivity)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)))
    refine sum_le_sum fun d hd => ?_
    obtain ⟨hq,hqL⟩ := mem_filter.mp hq
    obtain ⟨hd,hdL⟩ := mem_filter.mp hd
    refine (sum_le_sum fun e he =>
      bad_s_point h hp hA hell hLH (hqL.mul_right hdL) hℓ hq hd (mem_filter.mp he).1 (mem_filter.mp he).2).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_assoc (2*(E:ℝ))]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (card_filter_le _ _).trans (r5_bad_aux_card H N))
      (mul_nonneg hC (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  · have hsum := (bad_qd_sum hp hA Q D J).trans
      (mul_le_mul_of_nonneg_left (bad_shift_moment hp hA hLH J hl) (by positivity))
    refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*(E:ℝ)*C)).trans ?_
    unfold C r5Y
    rw [Nat.cast_mul,Nat.cast_mul]
    exact bad_pay (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) (by positivity)
      (by positivity) hl₀ (r5BadSPow J) P a hp.lower

theorem bad_s_bound : MoveBound badSCost := by
  intro J P a
  let b := P+8+r5BadSPow J
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually (r5_bad_scale (b+(a+1))),
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht).eventually_ge_atTop 384]
      with k hu hl H L _ _ hLH M N B A hp hA Q D R hs _ ell hℓ hell
  have h := hu P M N Q D R B A hp hs
  have hQ := h.hQ
  have hD := h.hD
  have hL : 0 < Real.log H := zero_lt_two.trans_le h.hL
  have hL' : 384 ≤ Real.log H := hl
  refine (bad_s_sum h hp hA hell hLH hℓ ((by norm_num : (6:ℝ) ≤ 384).trans hL')).trans
    (le_trans (le_of_eq ?_) (r5_pay (H := H) M N Q D a hL' hL))
  change 384*((M:ℝ)*N^2/((Q:ℝ)*D))*(Real.log H)^b*((Real.log H)^(b+(a+1)))⁻¹ =
    384*((M:ℝ)*N^2/((Q:ℝ)*D*(Real.log H)^(a+1)))
  rw [pow_add (Real.log H) b (a+1)]
  field_simp

private theorem enlarged_sum {H L N Q D : ℕ} (f : ℕ → ℕ → ℕ → ℝ)
    (hf : ∀ q d e, 0 ≤ f q d e) :
    moveSum H L N Q D f ≤ r5Sum H N Q D f := by
  unfold moveSum r5Sum
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (Nat.Coprime L) (r4Band Q))
    (fun q _ _ => sum_nonneg fun d _ => sum_nonneg fun e _ => hf q d e))
  refine sum_le_sum fun q _ => ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset (Nat.Coprime L) (r4Ds H D))
    (fun d _ _ => sum_nonneg fun e _ => hf q d e)

theorem bad_cost_split (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    badCost H L M N Q D R A ell ≤ badSCost H L M N Q D R A ell + r5BadZCost H M N Q D R A ell := by
  refine le_trans ?_ (add_le_add le_rfl
    (enlarged_sum (H := H) (L := L) (N := N) (Q := Q) (D := D)
      (fun q d e => ‖r5Pairs H N R q d e A ell (r5BadZ M (q*d))‖)
      (fun _ _ _ => norm_nonneg _)))
  simp only [badCost, badSCost, moveSum, ← sum_add_distrib]
  refine sum_le_sum fun q _ => sum_le_sum fun d _ => sum_le_sum fun e _ => ?_
  have h : r5BadJJ L M (q*d) = fun x y => r5BadS L M (q*d) x y - r5BadZ M (q*d) x y := by
    funext x y
    unfold r5BadJJ r5BadS r5BadZ r5JJ
    split <;> simp
  rw [h,← r5_pairs_sub]
  exact (Complex.re_le_norm _).trans (norm_sub_le _ _)

end Bad

open Finset Filter Goldbach.Dyadic2k.HighModulus

theorem bad_bound : MoveBound badCost := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [Bad.bad_s_bound J P (a+1),r5_bad_z_bound J P (a+1),
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht).eventually_ge_atTop 2]
      with k hs hz hl H L hE hL hLH M N B A hp hA Q D R h hR ell he hell
  have hl' : 2 ≤ Real.log H := hl
  refine (Bad.bad_cost_split _ _ _ _ _ _ _ _ _).trans
    ((add_le_add (hs L hE hL hLH M N B A hp hA Q D R h hR ell he hell)
      (hz M N B A hp Q D R h ell he)).trans ?_)
  rw [← two_mul]
  exact r5_pay M N Q D a hl' (by linarith)

end FIGold
